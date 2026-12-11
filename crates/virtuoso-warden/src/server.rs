use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;
use futures_util::{SinkExt, StreamExt};
use ring::digest::{digest, SHA256};
use tokio::net::TcpListener;
use tokio::sync::mpsc;
use tokio_rustls::TlsAcceptor;
use tokio_tungstenite::tungstenite::{protocol::WebSocketConfig, Message};
use virtuoso_gateways::InferenceGateway;
use virtuoso_platform_tdx::{DevMockAttestor, PlatformAttestor, TdxConfigfsAttestor};
use virtuoso_policy::{PolicyConfig, PolicyEvent};
use virtuoso_proto as proto;
use virtuoso_transport::e2e::{E2eOpener, E2eSealer};

use crate::policy_actor::{self, ActorHandle};
use crate::pool::ExecutorPool;
use crate::s3_handler::{build_tls_acceptor, bytes_to_digest, Stage3State};
use crate::sandbox::Executor;
use crate::scheduler::CoreScheduler;

const MAX_WASM_SIZE: usize = 8 * 1024 * 1024;
const MAX_INPUT_SIZE: usize = 64 * 1024;
const CONN_TIMEOUT: Duration = Duration::from_secs(60);

pub enum OutMsg {
    Plain(Vec<u8>),
    EnableE2e(Box<E2eSealer>),
    App(Vec<u8>),
}

pub struct Config {
    pub listen: String,
    pub executor: String,
    pub minijail: String,
    pub empty_root: String,
    pub exec_user: String,
    pub dev_no_tdx: bool,
    pub require_e2e: bool,
    pub validate_on_deploy: bool,
    pub session_wide_mitigation: bool,
    pub pool_size: usize,
    pub time_quantum_secs: u64,
    pub provider_keys: Vec<(u64, [u8; 32])>,
    pub voucher_issuers: Vec<[u8; 32]>,
    pub policy: PolicyConfig,
}

pub async fn run(cfg: Config, gateway: Arc<dyn InferenceGateway>) {
    let (tls_acceptor, cert_der) = build_tls_acceptor();
    let s3 = Arc::new(Stage3State::init(
        &cfg.policy, cfg.dev_no_tdx, cfg.require_e2e,
        cfg.provider_keys.clone(), cfg.voucher_issuers.clone(),
    ));
    let s1_quote = if cfg.require_e2e {
        s3.s3_quote.clone()
    } else {
        let mut rd = [0u8; 64];
        rd[..32].copy_from_slice(digest(&SHA256, &cert_der).as_ref());
        if cfg.dev_no_tdx { DevMockAttestor.fetch_quote(&rd).expect("mock s1 quote") }
        else { TdxConfigfsAttestor.fetch_quote(&rd).expect("TDX s1 quote failed") }
    };
    eprintln!("TDX quote bytes: {}", s1_quote.len());

    let listener = TcpListener::bind(&cfg.listen).await.expect("bind failed");
    eprintln!("Listening on wss://{}", cfg.listen);

    let (policy_cfg, pool_size) = (cfg.policy, cfg.pool_size);
    let cfg = Arc::new(cfg);
    let (s1_quote, s1_exclusive) = (Arc::new(s1_quote), Arc::new(AtomicBool::new(false)));
    let (pool, sched) = (ExecutorPool::new(pool_size, cfg.clone()), CoreScheduler::new(policy_cfg.num_cores));
    let actor = policy_actor::spawn(policy_cfg, cfg.clone(), gateway, pool.clone(), sched);
    static CONN_SEQ: AtomicU64 = AtomicU64::new(1);
    let mut sigterm = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()).ok();

    loop {
        let accepted = tokio::select! {
            res = listener.accept() => res,
            _ = async { if let Some(s) = sigterm.as_mut() { s.recv().await; } else { std::future::pending::<()>().await; } } => break,
        };
        let Ok((stream, _)) = accepted else { continue };
        if s1_exclusive.load(Ordering::Acquire) { drop(stream); continue; }
        let conn_id = CONN_SEQ.fetch_add(1, Ordering::Relaxed);
        let (acc, c, q, s3c, act, flag) = (
            tls_acceptor.clone(), cfg.clone(), s1_quote.clone(), s3.clone(), actor.clone(), s1_exclusive.clone(),
        );
        tokio::spawn(async move { handle_conn(stream, acc, c, q, s3c, act, flag, conn_id).await; });
    }
    pool.shutdown().await;
}

#[allow(clippy::too_many_arguments)]
async fn handle_conn(
    stream: tokio::net::TcpStream,
    acceptor: TlsAcceptor,
    cfg: Arc<Config>,
    s1_quote: Arc<Vec<u8>>,
    s3: Arc<Stage3State>,
    actor: ActorHandle,
    s1_exclusive: Arc<AtomicBool>,
    conn_id: u64,
) {
    let Ok(Ok(tls)) = tokio::time::timeout(CONN_TIMEOUT, acceptor.accept(stream)).await else { return };
    let ws_cfg = WebSocketConfig::default()
        .max_message_size(Some(MAX_WASM_SIZE + 512))
        .max_frame_size(Some(MAX_WASM_SIZE + 512));
    let Ok(Ok(ws)) = tokio::time::timeout(CONN_TIMEOUT, tokio_tungstenite::accept_async_with_config(tls, Some(ws_cfg))).await else { return };

    let (mut sink, mut rx_ws) = ws.split();
    let (out_tx, mut out_rx) = mpsc::channel::<OutMsg>(64);
    actor.register_conn(conn_id, out_tx.clone()).await;

    let writer_task = tokio::spawn(async move {
        let mut sealer: Option<Box<E2eSealer>> = None;
        while let Some(msg) = out_rx.recv().await {
            let wire = match msg {
                OutMsg::Plain(f) => f,
                OutMsg::EnableE2e(s) => { sealer = Some(s); continue; }
                OutMsg::App(mut f) => match sealer.as_mut() {
                    Some(s) => {
                        if s.seal(b"", &mut f).is_err() { break; }
                        let mut wrapped = Vec::with_capacity(1 + f.len());
                        wrapped.push(proto::MSG_E2E_FRAME);
                        wrapped.extend_from_slice(&f);
                        wrapped
                    }
                    None => f,
                },
            };
            if sink.send(Message::Binary(wire.into())).await.is_err() { break; }
        }
    });

    let mut opener: Option<E2eOpener> = None;
    let mut s1_exec: Option<Executor> = None;
    let mut owns_s1 = false;

    loop {
        let Ok(Some(Ok(msg))) = tokio::time::timeout(CONN_TIMEOUT, rx_ws.next()).await else { break };
        let data = match msg {
            Message::Binary(d) => d,
            Message::Close(_) => break,
            _ => continue,
        };
        if data.is_empty() { break; }
        let (tag, payload) = (data[0], &data[1..]);

        match tag {
            proto::MSG_GET_QUOTE => {
                let mut resp = vec![proto::MSG_QUOTE_RESP];
                resp.extend_from_slice(&s1_quote);
                let _ = out_tx.send(OutMsg::Plain(resp)).await;
            }
            proto::MSG_GET_QUOTE_S3 => { let _ = out_tx.send(OutMsg::Plain(s3.quote_s3_frame())).await; }
            proto::MSG_E2E_INIT => {
                if opener.is_some() {
                    let _ = out_tx.send(OutMsg::App(error_bytes("already initialized"))).await;
                    break;
                }
                match s3.handshake(payload) {
                    Ok((chan, ack)) => {
                        let (sealer, op) = chan.split();
                        opener = Some(op);
                        let _ = out_tx.send(OutMsg::Plain(ack)).await;
                        let _ = out_tx.send(OutMsg::EnableE2e(Box::new(sealer))).await;
                    }
                    Err(e) => { let _ = out_tx.send(OutMsg::Plain(error_bytes(e))).await; break; }
                }
            }
            proto::MSG_E2E_FRAME => {
                let Some(op) = opener.as_mut() else {
                    let _ = out_tx.send(OutMsg::Plain(error_bytes("e2e not initialized"))).await;
                    break;
                };
                let mut ct = payload.to_vec();
                let Ok(plain) = op.open(b"", &mut ct) else {
                    let _ = out_tx.send(OutMsg::App(error_bytes("bad e2e mac"))).await;
                    break;
                };
                if plain.is_empty() { break; }
                if !dispatch_app(plain[0], &plain[1..], true, conn_id, &cfg, &s3, &actor, &out_tx, &s1_exclusive, &mut owns_s1, &mut s1_exec).await {
                    break;
                }
            }
            _ => {
                if s3.require_e2e || opener.is_some() {
                    let _ = out_tx.send(OutMsg::App(error_bytes("e2e required"))).await;
                    break;
                }
                if !dispatch_app(tag, payload, false, conn_id, &cfg, &s3, &actor, &out_tx, &s1_exclusive, &mut owns_s1, &mut s1_exec).await {
                    break;
                }
            }
        }
    }

    if let Some(mut exec) = s1_exec.take() { exec.kill().await; }
    if owns_s1 { s1_exclusive.store(false, Ordering::Release); }
    actor.unregister_conn(conn_id).await;
    drop(out_tx);
    let _ = writer_task.await;
}

#[allow(clippy::too_many_arguments)]
async fn dispatch_app(
    tag: u8, payload: &[u8], is_e2e: bool, conn_id: u64, cfg: &Config, s3: &Stage3State,
    actor: &ActorHandle, out_tx: &mpsc::Sender<OutMsg>, s1_exclusive: &AtomicBool,
    owns_s1: &mut bool, s1_exec: &mut Option<Executor>,
) -> bool {
    match tag {
        proto::MSG_LOAD_WORKER if !is_e2e => {
            if !*owns_s1 && s1_exclusive.compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire).is_err() {
                let _ = out_tx.send(OutMsg::App(error_bytes("busy"))).await;
                return false;
            }
            *owns_s1 = true;
            if payload.len() > MAX_WASM_SIZE { let _ = out_tx.send(OutMsg::App(error_bytes("wasm too large"))).await; return false; }
            if let Some(mut old) = s1_exec.take() { old.kill().await; }
            match Executor::spawn(&cfg.minijail, &cfg.executor, &cfg.empty_root, &cfg.exec_user, cfg.dev_no_tdx).await {
                Ok(mut exec) => match exec.load_wasm(payload).await {
                    Ok(()) => { *s1_exec = Some(exec); let _ = out_tx.send(OutMsg::App(vec![proto::MSG_WORKER_READY])).await; }
                    Err(e) => { exec.kill().await; let _ = out_tx.send(OutMsg::App(error_bytes(&e.to_string()))).await; return false; }
                },
                Err(e) => { let _ = out_tx.send(OutMsg::App(error_bytes(&e.to_string()))).await; return false; }
            }
        }
        proto::MSG_REQUEST if !is_e2e => {
            if payload.len() > MAX_INPUT_SIZE { let _ = out_tx.send(OutMsg::App(error_bytes("input too large"))).await; return false; }
            let Some(exec) = s1_exec.as_mut() else { let _ = out_tx.send(OutMsg::App(error_bytes("no worker loaded"))).await; return false; };
            match exec.step(&proto::encode_user_request(payload)).await {
                Ok(reply) => { let mut r = vec![proto::MSG_REPLY]; r.extend_from_slice(&reply); let _ = out_tx.send(OutMsg::App(r)).await; }
                Err(e) => { let _ = out_tx.send(OutMsg::App(error_bytes(&e.to_string()))).await; return false; }
            }
        }
        proto::MSG_DEPLOY_SEALED => {
            if let Err(e) = s3.handle_deploy_sealed(conn_id, payload, cfg, actor).await { let _ = out_tx.send(OutMsg::App(error_bytes(e))).await; }
        }
        proto::MSG_OPEN_VOUCHER => {
            if let Err(e) = s3.handle_open_voucher(conn_id, payload, actor).await { let _ = out_tx.send(OutMsg::App(error_bytes(e))).await; }
        }
        proto::MSG_DEPLOY_WORKER if !s3.require_e2e => {
            if payload.len() < 64 || payload.len() - 64 > MAX_WASM_SIZE { let _ = out_tx.send(OutMsg::App(error_bytes("bad deploy payload"))).await; return true; }
            let wasm = &payload[64..];
            let artifact_bytes = u64::from_le_bytes(payload[8..16].try_into().unwrap());
            if artifact_bytes != wasm.len() as u64 || digest(&SHA256, wasm).as_ref() != &payload[32..64] {
                let _ = out_tx.send(OutMsg::App(error_bytes("digest or size mismatch"))).await;
                return true;
            }
            if cfg.validate_on_deploy {
                if let Err(e) = crate::validator::validate_wasm_oneshot(wasm, cfg).await { let _ = out_tx.send(OutMsg::App(error_bytes(e))).await; return true; }
            }
            let dig: [u8; 32] = payload[32..64].try_into().unwrap();
            actor.deploy_worker(
                conn_id, u64::from_le_bytes(payload[0..8].try_into().unwrap()), bytes_to_digest(&dig),
                artifact_bytes, u64::from_le_bytes(payload[16..24].try_into().unwrap()),
                u64::from_le_bytes(payload[24..32].try_into().unwrap()), wasm.to_vec(),
            ).await;
        }
        proto::MSG_OPEN_SESSION if !s3.require_e2e => {
            if payload.len() < 68 { let _ = out_tx.send(OutMsg::App(error_bytes("bad open payload"))).await; return true; }
            let dig: [u8; 32] = payload[8..40].try_into().unwrap();
            actor.send_client_event(conn_id, PolicyEvent::OpenSession {
                conn_id, provider_id: u64::from_le_bytes(payload[0..8].try_into().unwrap()), digest: bytes_to_digest(&dig),
                requested_core: u32::from_le_bytes(payload[40..44].try_into().unwrap()),
                requested_rate: u64::from_le_bytes(payload[44..52].try_into().unwrap()),
                requested_ram_mb: u64::from_le_bytes(payload[52..60].try_into().unwrap()),
                requested_tokens: u64::from_le_bytes(payload[60..68].try_into().unwrap()), now_ms: actor.now_ms(),
            }).await;
        }
        proto::MSG_SESSION_REQUEST => {
            if payload.len() < 8 || payload.len() - 8 > MAX_INPUT_SIZE { let _ = out_tx.send(OutMsg::App(error_bytes("bad request payload"))).await; return true; }
            actor.send_client_event(conn_id, PolicyEvent::ClientRequest {
                conn_id, session_id: u64::from_le_bytes(payload[0..8].try_into().unwrap()),
                now_ms: actor.now_ms(), payload: payload[8..].to_vec(),
            }).await;
        }
        proto::MSG_CLOSE_SESSION => {
            if payload.len() < 8 { let _ = out_tx.send(OutMsg::App(error_bytes("bad close payload"))).await; return true; }
            actor.send_client_event(conn_id, PolicyEvent::CloseSession { conn_id, session_id: u64::from_le_bytes(payload[0..8].try_into().unwrap()) }).await;
        }
        _ => { let _ = out_tx.send(OutMsg::App(error_bytes("unknown tag"))).await; return false; }
    }
    true
}

fn error_bytes(s: &str) -> Vec<u8> {
    let mut v = vec![proto::MSG_ERROR];
    v.extend_from_slice(s.as_bytes());
    v
}
