use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::unix::pipe::{Receiver, Sender};
use tokio::sync::mpsc;
use virtuoso_policy::{PolicyEvent, UntrustedAction};
use virtuoso_proto as proto;

use crate::policy_actor::ActorHandle;
use crate::pool::ExecutorPool;
use crate::sandbox::Executor;
use crate::scheduler::{compute_deadline_ms, quantize_unix_sec, CoreScheduler};
use crate::server::Config;

const IO_DEADLINE: Duration = Duration::from_secs(30);

pub enum ExecCmd {
    RunStep { invocation_id: u64, fuel: u64, payload: Vec<u8> },
    Resume { invocation_id: u64, fuel: u64 },
    DeliverState { invocation_id: u64, fuel: u64, state: Vec<u8> },
    DeliverInferResult { invocation_id: u64, fuel: u64, ok: bool, response: Vec<u8> },
    Kill,
}

#[allow(clippy::too_many_arguments)]
pub fn spawn_session(
    session_id: u64,
    assigned_core: u32,
    reserved_rate: u64,
    wasm: Vec<u8>,
    cfg: Arc<Config>,
    actor: ActorHandle,
    pool: Arc<ExecutorPool>,
    sched: Arc<CoreScheduler>,
) -> mpsc::Sender<ExecCmd> {
    let (tx, rx) = mpsc::channel::<ExecCmd>(32);
    tokio::spawn(async move {
        run_session(session_id, assigned_core, reserved_rate, wasm, cfg, actor, pool, sched, rx).await;
    });
    tx
}

#[allow(clippy::too_many_arguments)]
async fn run_session(
    session_id: u64,
    assigned_core: u32,
    reserved_rate: u64,
    wasm: Vec<u8>,
    cfg: Arc<Config>,
    actor: ActorHandle,
    pool: Arc<ExecutorPool>,
    sched: Arc<CoreScheduler>,
    mut rx: mpsc::Receiver<ExecCmd>,
) {
    let Ok(mut exec) = pool.claim(assigned_core).await else {
        actor.send_internal(PolicyEvent::ExecutorInitDone { session_id, init_fuel: 0, ok: false }).await;
        return;
    };

    let init_deadline = compute_deadline_ms(
        actor.now_ms(), cfg.policy.open_base_ms, 0, cfg.policy.quantum_fuel, cfg.policy.ipc_overhead_fuel, reserved_rate,
    );
    let init_res = {
        let _permit = sched.acquire(assigned_core, init_deadline).await;
        let (w, r) = exec.pipes();
        load_wasm_stage2(w, r, &wasm).await
    };
    let (init_fuel, ok) = match init_res {
        Ok(f) => (f, true),
        Err(_) => (0, false),
    };
    actor.send_internal(PolicyEvent::ExecutorInitDone { session_id, init_fuel, ok }).await;
    if !ok {
        exec.kill().await;
        return;
    }

    while let Some(cmd) = rx.recv().await {
        match cmd {
            ExecCmd::Kill => break,
            ExecCmd::RunStep { invocation_id, fuel, payload } => {
                let alive = drive_turn(
                    session_id, assigned_core, reserved_rate, invocation_id, fuel, &payload,
                    &cfg, &mut exec, &actor, &sched, &mut rx,
                ).await;
                if !alive { break; }
            }
            ExecCmd::Resume { .. } | ExecCmd::DeliverState { .. } | ExecCmd::DeliverInferResult { .. } => {}
        }
    }

    exec.kill().await;
}

#[allow(clippy::too_many_arguments)]
async fn run_quantum(
    w: &mut Sender,
    r: &mut Receiver,
    tag: u8,
    body: &[u8],
    rx: &mut mpsc::Receiver<ExecCmd>,
    sched: &CoreScheduler,
    core: u32,
    deadline_ms: u64,
) -> Option<Result<(u8, Vec<u8>), ()>> {
    let permit = tokio::select! {
        cmd = rx.recv() => match cmd {
            Some(ExecCmd::Kill) | None => return None,
            _ => sched.acquire(core, deadline_ms).await?,
        },
        p = sched.acquire(core, deadline_ms) => p?,
    };
    if write_frame_async(w, tag, body).await.is_err() {
        drop(permit);
        return Some(Err(()));
    }
    let res = tokio::select! {
        cmd = rx.recv() => match cmd {
            Some(ExecCmd::Kill) | None => { drop(permit); return None; }
            _ => match tokio::time::timeout(IO_DEADLINE, read_frame_async(r)).await {
                Ok(Ok(f)) => Ok(f),
                _ => Err(()),
            },
        },
        res = tokio::time::timeout(IO_DEADLINE, read_frame_async(r)) => match res {
            Ok(Ok(f)) => Ok(f),
            _ => Err(()),
        },
    };
    drop(permit);
    Some(res)
}

#[allow(clippy::too_many_arguments)]
async fn drive_turn(
    session_id: u64,
    assigned_core: u32,
    reserved_rate: u64,
    invocation_id: u64,
    mut fuel: u64,
    payload: &[u8],
    cfg: &Config,
    exec: &mut Executor,
    actor: &ActorHandle,
    sched: &CoreScheduler,
    rx: &mut mpsc::Receiver<ExecCmd>,
) -> bool {
    let _request_time_sec = quantize_unix_sec(
        SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0),
        cfg.time_quantum_secs,
    );
    let mut t_seg = actor.now_ms();
    let mut f_seg = 0u64;
    let mut next_tag = proto::TAG_STEP_S2;
    let mut next_body = proto::encode_step(fuel, &proto::encode_user_request(payload));
    let (w, r) = exec.pipes();

    loop {
        let dl = compute_deadline_ms(t_seg, cfg.policy.turn_base_ms, f_seg, fuel, cfg.policy.ipc_overhead_fuel, reserved_rate);
        let (tag, body) = match run_quantum(w, r, next_tag, &next_body, rx, sched, assigned_core, dl).await {
            None => return false,
            Some(Err(())) => { send_trap(actor, session_id, invocation_id).await; return false; }
            Some(Ok(f)) => f,
        };

        match tag {
            proto::TAG_REPLY_S2 => {
                let Some((fuel_used, reply)) = proto::decode_u64_payload(&body) else {
                    send_trap(actor, session_id, invocation_id).await; return false;
                };
                actor.send_internal(PolicyEvent::ExecutorAction {
                    session_id, invocation_id, now_ms: actor.now_ms(), fuel_used,
                    action: UntrustedAction::Reply(reply.to_vec()),
                }).await;
                return true;
            }
            proto::TAG_DONE => {
                let fuel_used = proto::decode_u64(&body).unwrap_or(0);
                actor.send_internal(PolicyEvent::ExecutorAction {
                    session_id, invocation_id, now_ms: actor.now_ms(), fuel_used,
                    action: UntrustedAction::Done,
                }).await;
                return true;
            }
            proto::TAG_YIELDED => {
                let fuel_used = proto::decode_u64(&body).unwrap_or(0);
                f_seg = f_seg.saturating_add(fuel_used).saturating_add(cfg.policy.ipc_overhead_fuel);
                actor.send_internal(PolicyEvent::ExecutorAction {
                    session_id, invocation_id, now_ms: actor.now_ms(), fuel_used, action: UntrustedAction::Yielded,
                }).await;
                match rx.recv().await {
                    Some(ExecCmd::Resume { invocation_id: cid, fuel: nf }) if cid == invocation_id => {
                        fuel = nf; next_tag = proto::TAG_RESUME; next_body = nf.to_le_bytes().to_vec();
                    }
                    _ => return false,
                }
            }
            proto::TAG_GET_STATE => {
                let fuel_used = proto::decode_u64(&body).unwrap_or(0);
                f_seg = f_seg.saturating_add(fuel_used).saturating_add(cfg.policy.ipc_overhead_fuel);
                actor.send_internal(PolicyEvent::ExecutorAction {
                    session_id, invocation_id, now_ms: actor.now_ms(), fuel_used, action: UntrustedAction::GetState,
                }).await;
                match rx.recv().await {
                    Some(ExecCmd::DeliverState { invocation_id: cid, fuel: nf, state }) if cid == invocation_id => {
                        fuel = nf; next_tag = proto::TAG_STATE_RESULT; next_body = proto::encode_u64_payload(nf, &state);
                    }
                    _ => return false,
                }
            }
            proto::TAG_PUT_STATE => {
                let Some((fuel_used, bytes)) = proto::decode_u64_payload(&body) else {
                    send_trap(actor, session_id, invocation_id).await; return false;
                };
                f_seg = f_seg.saturating_add(fuel_used).saturating_add(cfg.policy.ipc_overhead_fuel);
                actor.send_internal(PolicyEvent::ExecutorAction {
                    session_id, invocation_id, now_ms: actor.now_ms(), fuel_used, action: UntrustedAction::PutState(bytes.to_vec()),
                }).await;
                match rx.recv().await {
                    Some(ExecCmd::Resume { invocation_id: cid, fuel: nf }) if cid == invocation_id => {
                        fuel = nf; next_tag = proto::TAG_RESUME; next_body = nf.to_le_bytes().to_vec();
                    }
                    _ => return false,
                }
            }
            proto::TAG_INFER => {
                let Some((fuel_used, endpoint_id, model_id, max_tokens, prompt)) = proto::decode_infer_tag(&body) else {
                    send_trap(actor, session_id, invocation_id).await; return false;
                };
                actor.send_internal(PolicyEvent::ExecutorAction {
                    session_id, invocation_id, now_ms: actor.now_ms(), fuel_used,
                    action: UntrustedAction::Infer { endpoint_id, model_id, max_tokens, prompt: prompt.to_vec() },
                }).await;
                match rx.recv().await {
                    Some(ExecCmd::DeliverInferResult { invocation_id: cid, fuel: nf, ok, response }) if cid == invocation_id => {
                        t_seg = actor.now_ms();
                        f_seg = 0;
                        fuel = nf;
                        next_tag = proto::TAG_INFER_RESULT;
                        next_body = proto::encode_infer_result_tag(nf, ok, &response);
                    }
                    _ => return false,
                }
            }
            _ => { send_trap(actor, session_id, invocation_id).await; return false; }
        }
    }
}

async fn send_trap(actor: &ActorHandle, session_id: u64, invocation_id: u64) {
    actor.send_internal(PolicyEvent::ExecutorAction {
        session_id, invocation_id, now_ms: actor.now_ms(), fuel_used: 0, action: UntrustedAction::Trap,
    }).await;
}

async fn load_wasm_stage2(w: &mut Sender, r: &mut Receiver, wasm: &[u8]) -> std::io::Result<u64> {
    write_frame_async(w, proto::TAG_LOAD_WASM, wasm).await?;
    let (tag, payload) = tokio::time::timeout(IO_DEADLINE, read_frame_async(r))
        .await.map_err(|_| std::io::Error::new(std::io::ErrorKind::TimedOut, "init timeout"))??;
    if tag != proto::TAG_READY {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "worker init fault"));
    }
    Ok(proto::decode_u64(&payload).unwrap_or(0))
}

async fn write_frame_async(w: &mut Sender, tag: u8, payload: &[u8]) -> std::io::Result<()> {
    let mut buf = Vec::with_capacity(5 + payload.len());
    proto::write_frame(&mut buf, tag, payload)?;
    tokio::time::timeout(IO_DEADLINE, async { w.write_all(&buf).await?; w.flush().await })
        .await.map_err(|_| std::io::Error::new(std::io::ErrorKind::TimedOut, "pipe write timeout"))?
}

async fn read_frame_async(r: &mut Receiver) -> std::io::Result<(u8, Vec<u8>)> {
    let mut hdr = [0u8; 4];
    r.read_exact(&mut hdr).await?;
    let total = u32::from_le_bytes(hdr) as usize;
    if total == 0 || total > proto::MAX_FRAME {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "frame size"));
    }
    let mut buf = vec![0u8; total];
    r.read_exact(&mut buf).await?;
    Ok((buf[0], buf[1..].to_vec()))
}
