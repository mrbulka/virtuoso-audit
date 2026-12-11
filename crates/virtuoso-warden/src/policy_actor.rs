use std::collections::HashMap;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tokio::sync::{mpsc, Mutex};
use virtuoso_gateways::{InferRequest, InferenceGateway};
use virtuoso_policy::{Digest, PolicyConfig, PolicyEffect, PolicyEvent, PolicyState, RejectReason};
use virtuoso_proto as proto;

use crate::pool::ExecutorPool;
use crate::scheduler::{bucket_release_ms, CoreScheduler};
use crate::server::{Config, OutMsg};
use crate::session_io::{self, ExecCmd};

#[derive(Clone)]
pub struct ActorHandle {
    tx: mpsc::Sender<ActorCmd>,
    boot: Instant,
}

enum ActorCmd {
    RegisterConn { conn_id: u64, tx: mpsc::Sender<OutMsg> },
    UnregisterConn { conn_id: u64 },
    DeployWorker {
        conn_id: u64, provider_id: u64, digest: Digest,
        artifact_bytes: u64, max_ram_mb: u64, max_turn_fuel: u64, wasm: Vec<u8>,
    },
    ClientEvent { conn_id: u64, event: PolicyEvent, ttl_secs: u32 },
    InternalEvent { event: PolicyEvent },
}

impl ActorHandle {
    pub fn now_ms(&self) -> u64 { self.boot.elapsed().as_millis() as u64 }
    pub async fn register_conn(&self, conn_id: u64, tx: mpsc::Sender<OutMsg>) { let _ = self.tx.send(ActorCmd::RegisterConn { conn_id, tx }).await; }
    pub async fn unregister_conn(&self, conn_id: u64) { let _ = self.tx.send(ActorCmd::UnregisterConn { conn_id }).await; }

    #[allow(clippy::too_many_arguments)]
    pub async fn deploy_worker(
        &self, conn_id: u64, provider_id: u64, digest: Digest,
        artifact_bytes: u64, max_ram_mb: u64, max_turn_fuel: u64, wasm: Vec<u8>,
    ) {
        let _ = self.tx.send(ActorCmd::DeployWorker {
            conn_id, provider_id, digest, artifact_bytes, max_ram_mb, max_turn_fuel, wasm,
        }).await;
    }

    pub async fn send_client_event(&self, conn_id: u64, event: PolicyEvent) { let _ = self.tx.send(ActorCmd::ClientEvent { conn_id, event, ttl_secs: 0 }).await; }
    pub async fn open_session_with_ttl(&self, conn_id: u64, event: PolicyEvent, ttl_secs: u32) { let _ = self.tx.send(ActorCmd::ClientEvent { conn_id, event, ttl_secs }).await; }
    pub async fn send_internal(&self, event: PolicyEvent) { let _ = self.tx.send(ActorCmd::InternalEvent { event }).await; }
}

pub fn spawn(
    policy_cfg: PolicyConfig,
    srv_cfg: Arc<Config>,
    gateway: Arc<dyn InferenceGateway>,
    pool: Arc<ExecutorPool>,
    sched: Arc<CoreScheduler>,
) -> ActorHandle {
    let (tx, mut rx) = mpsc::channel::<ActorCmd>(512);
    let handle = ActorHandle { tx, boot: Instant::now() };
    let actor_handle = handle.clone();

    tokio::spawn(async move {
        let Some(mut state) = PolicyState::new(policy_cfg) else { return };
        let mut rt = ActorRuntime {
            conns: HashMap::new(),
            workers: HashMap::new(),
            execs: HashMap::new(),
            conn_sessions: HashMap::new(),
            session_quanta: Arc::new(Mutex::new(HashMap::new())),
            srv_cfg,
            handle: actor_handle,
            quantum_fuel: policy_cfg.quantum_fuel,
            turn_base_ms: policy_cfg.turn_base_ms,
            gateway,
            pool,
            sched,
        };

        while let Some(cmd) = rx.recv().await {
            match cmd {
                ActorCmd::RegisterConn { conn_id, tx } => { rt.conns.insert(conn_id, tx); }
                ActorCmd::UnregisterConn { conn_id } => {
                    rt.conns.remove(&conn_id);
                    if let Some(sids) = rt.conn_sessions.remove(&conn_id) {
                        for sid in sids {
                            let eff = state.step(PolicyEvent::ForceCloseSession { session_id: sid });
                            rt.apply_effect(None, eff, 0, 1);
                        }
                    }
                }
                ActorCmd::DeployWorker {
                    conn_id, provider_id, digest, artifact_bytes, max_ram_mb, max_turn_fuel, wasm,
                } => {
                    let eff = state.step(PolicyEvent::DeployWorker {
                        provider_id, digest, artifact_bytes, max_ram_mb, max_turn_fuel,
                    });
                    match eff {
                        PolicyEffect::WorkerDeployed { provider_id, digest } => {
                            rt.workers.insert((provider_id, digest_key(digest)), wasm);
                            rt.send_u64(conn_id, proto::MSG_WORKER_DEPLOYED, provider_id);
                        }
                        PolicyEffect::Rejected(r) => rt.send_error(conn_id, reject_label(r)),
                        other => rt.apply_effect(Some(conn_id), other, 0, 1),
                    }
                }
                ActorCmd::ClientEvent { conn_id, event, ttl_secs } => {
                    let is_close = matches!(event, PolicyEvent::CloseSession { .. });
                    let req_rate = match &event {
                        PolicyEvent::OpenSession { requested_rate, .. } => *requested_rate,
                        _ => 1,
                    };
                    let eff = state.step(event);
                    if is_close {
                        if let PolicyEffect::KillExecutor { session_id } = eff {
                            rt.kill_exec(session_id);
                            rt.send_u64(conn_id, proto::MSG_CLOSED, session_id);
                            continue;
                        }
                    }
                    rt.apply_effect(Some(conn_id), eff, ttl_secs, req_rate);
                }
                ActorCmd::InternalEvent { event } => {
                    let eff = state.step(event);
                    rt.apply_effect(None, eff, 0, 1);
                }
            }
        }
    });

    handle
}

struct ActorRuntime {
    conns: HashMap<u64, mpsc::Sender<OutMsg>>,
    workers: HashMap<(u64, [u64; 4]), Vec<u8>>,
    execs: HashMap<u64, mpsc::Sender<ExecCmd>>,
    conn_sessions: HashMap<u64, Vec<u64>>,
    session_quanta: Arc<Mutex<HashMap<u64, u64>>>,
    srv_cfg: Arc<Config>,
    handle: ActorHandle,
    quantum_fuel: u64,
    turn_base_ms: u64,
    gateway: Arc<dyn InferenceGateway>,
    pool: Arc<ExecutorPool>,
    sched: Arc<CoreScheduler>,
}

impl ActorRuntime {
    fn send_conn(&self, conn_id: u64, frame: Vec<u8>) {
        if let Some(tx) = self.conns.get(&conn_id) { let _ = tx.try_send(OutMsg::App(frame)); }
    }
    fn send_u64(&self, conn_id: u64, tag: u8, id: u64) {
        let mut f = Vec::with_capacity(9); f.push(tag); f.extend_from_slice(&id.to_le_bytes()); self.send_conn(conn_id, f);
    }
    fn send_error(&self, conn_id: u64, msg: &str) {
        let mut f = vec![proto::MSG_ERROR]; f.extend_from_slice(msg.as_bytes()); self.send_conn(conn_id, f);
    }
    fn send_exec(&self, session_id: u64, cmd: ExecCmd) {
        if let Some(tx) = self.execs.get(&session_id) { let _ = tx.try_send(cmd); }
    }

    fn kill_exec(&mut self, session_id: u64) {
        self.gateway.close_session(session_id);
        let qmap = self.session_quanta.clone();
        tokio::spawn(async move { qmap.lock().await.remove(&session_id); });
        if let Some(tx) = self.execs.remove(&session_id) { let _ = tx.try_send(ExecCmd::Kill); }
    }

    fn apply_effect(&mut self, caller_conn: Option<u64>, eff: PolicyEffect, ttl_secs: u32, req_rate: u64) {
        match eff {
            PolicyEffect::Rejected(r) => {
                if let Some(cid) = caller_conn { self.send_error(cid, reject_label(r)); }
            }
            PolicyEffect::WorkerDeployed { .. } => {}
            PolicyEffect::SpawnExecutor { session_id, provider_id, digest, assigned_core, .. } => {
                if let Some(cid) = caller_conn {
                    self.conn_sessions.entry(cid).or_default().push(session_id);
                }
                if ttl_secs > 0 {
                    let h = self.handle.clone();
                    tokio::spawn(async move {
                        tokio::time::sleep(Duration::from_secs(ttl_secs as u64)).await;
                        h.send_internal(PolicyEvent::ForceCloseSession { session_id }).await;
                    });
                }
                let Some(wasm) = self.workers.get(&(provider_id, digest_key(digest))).cloned() else {
                    let h = self.handle.clone();
                    tokio::spawn(async move {
                        h.send_internal(PolicyEvent::ExecutorInitDone { session_id, init_fuel: 0, ok: false }).await;
                    });
                    return;
                };
                let tx = session_io::spawn_session(
                    session_id, assigned_core, req_rate, wasm, self.srv_cfg.clone(),
                    self.handle.clone(), self.pool.clone(), self.sched.clone(),
                );
                self.execs.insert(session_id, tx);
            }
            PolicyEffect::ScheduleOpenRelease { session_id, release_ms } => {
                let h = self.handle.clone();
                tokio::spawn(async move {
                    wait_until(&h, release_ms).await;
                    h.send_internal(PolicyEvent::OpenReleaseTimer { session_id, now_ms: h.now_ms() }).await;
                });
            }
            PolicyEffect::EmitOpenAck { conn_id, session_id } => self.send_u64(conn_id, proto::MSG_OPEN_ACK, session_id),
            PolicyEffect::EmitOpenFailed { conn_id, session_id } => {
                self.kill_exec(session_id);
                self.send_u64(conn_id, proto::MSG_OPEN_FAILED, session_id);
            }
            PolicyEffect::EmitBusy { conn_id, session_id } => self.send_u64(conn_id, proto::MSG_BUSY, session_id),
            PolicyEffect::DispatchStep { session_id, invocation_id, payload, .. } => {
                self.send_exec(session_id, ExecCmd::RunStep { invocation_id, fuel: self.quantum_fuel, payload });
            }
            PolicyEffect::DispatchNextQuantum { session_id, invocation_id, .. } => {
                self.send_exec(session_id, ExecCmd::Resume { invocation_id, fuel: self.quantum_fuel });
            }
            PolicyEffect::DeliverState { session_id, invocation_id, state } => {
                self.send_exec(session_id, ExecCmd::DeliverState { invocation_id, fuel: self.quantum_fuel, state });
            }
            PolicyEffect::DeliverStateOk { session_id, invocation_id } => {
                self.send_exec(session_id, ExecCmd::Resume { invocation_id, fuel: self.quantum_fuel });
            }
            PolicyEffect::ScheduleTurnRelease { session_id, release_ms } => {
                let (h, base, sw, qmap, sched) = (
                    self.handle.clone(), self.turn_base_ms, self.srv_cfg.session_wide_mitigation,
                    self.session_quanta.clone(), self.sched.clone(),
                );
                tokio::spawn(async move {
                    let min_q = if sw { qmap.lock().await.get(&session_id).copied().unwrap_or(0) } else { 0 };
                    let (target, new_q, missed) = bucket_release_ms(release_ms, h.now_ms(), base, min_q);
                    if missed {
                        sched.record_miss();
                        if sw { qmap.lock().await.insert(session_id, new_q); }
                    }
                    wait_until(&h, target).await;
                    h.send_internal(PolicyEvent::TurnReleaseTimer { session_id, now_ms: h.now_ms() }).await;
                });
            }
            PolicyEffect::EmitReply { conn_id, session_id, payload } => {
                let mut frame = vec![proto::MSG_REPLY];
                frame.extend_from_slice(&session_id.to_le_bytes());
                frame.extend_from_slice(&payload);
                self.send_conn(conn_id, frame);
            }
            PolicyEffect::EmitDone { conn_id, session_id } => self.send_u64(conn_id, proto::MSG_DONE, session_id),
            PolicyEffect::EmitFaultAndClose { conn_id, session_id } => {
                self.kill_exec(session_id);
                self.send_error(conn_id, "session fault");
            }
            PolicyEffect::KillExecutor { session_id } => self.kill_exec(session_id),
            PolicyEffect::DispatchInfer { session_id, job_id, endpoint_id, model_id, max_tokens, prompt } => {
                let (gw, h) = (self.gateway.clone(), self.handle.clone());
                tokio::spawn(async move {
                    let resp = gw.infer(InferRequest { session_id, job_id, endpoint_id, model_id, max_tokens, prompt }).await;
                    h.send_internal(PolicyEvent::InferComplete {
                        session_id, job_id, now_ms: h.now_ms(),
                        tokens_consumed: resp.tokens_consumed, ok: resp.ok, response: resp.response,
                    }).await;
                });
            }
            PolicyEffect::DeliverInferResult { session_id, invocation_id, ok, response } => {
                self.send_exec(session_id, ExecCmd::DeliverInferResult { invocation_id, fuel: self.quantum_fuel, ok, response });
            }
        }
    }
}

fn digest_key(d: Digest) -> [u64; 4] { [d.w0, d.w1, d.w2, d.w3] }

async fn wait_until(h: &ActorHandle, target_ms: u64) {
    loop {
        let now = h.now_ms();
        if now >= target_ms { return; }
        tokio::time::sleep(Duration::from_millis(target_ms - now)).await;
    }
}

fn reject_label(r: RejectReason) -> &'static str {
    match r {
        RejectReason::InvalidConfig => "invalid config",
        RejectReason::InvalidInput => "invalid input",
        RejectReason::AlreadyExists => "already exists",
        RejectReason::QuotaExceeded => "quota exceeded",
        RejectReason::NotFound => "not found",
        RejectReason::CapacityFull => "capacity full",
        RejectReason::Unauthorized => "unauthorized",
        RejectReason::InvalidPhase => "invalid phase",
        RejectReason::StaleInvocation => "stale invocation",
        RejectReason::StaleJob => "stale job",
        RejectReason::NotReadyYet => "not ready yet",
        RejectReason::SessionClosed => "session closed",
        RejectReason::Overflow => "overflow",
    }
}
