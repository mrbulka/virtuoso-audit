mod common;

use std::time::{Duration, Instant};
use futures_util::{SinkExt, StreamExt};
use ring::digest::{digest, SHA256};
use tokio::io::{AsyncRead, AsyncWrite};
use tokio_tungstenite::tungstenite::Message;
use virtuoso_policy::{Digest, PolicyConfig, PolicyEffect, PolicyEvent, PolicyState, RejectReason, UntrustedAction};
use virtuoso_proto as proto;

use common::{
    assert_no_executors, free_port, hello_wasm_path, spawn_warden_with_args, stateful_wasm_path,
    ws_connect, ws_exchange,
};

fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    digest(&SHA256, data).as_ref().try_into().unwrap()
}

fn encode_deploy(provider_id: u64, artifact_bytes: u64, max_ram_mb: u64, max_turn_fuel: u64, dig: [u8; 32], wasm: &[u8]) -> Vec<u8> {
    let mut m = vec![proto::MSG_DEPLOY_WORKER];
    m.extend_from_slice(&provider_id.to_le_bytes());
    m.extend_from_slice(&artifact_bytes.to_le_bytes());
    m.extend_from_slice(&max_ram_mb.to_le_bytes());
    m.extend_from_slice(&max_turn_fuel.to_le_bytes());
    m.extend_from_slice(&dig);
    m.extend_from_slice(wasm);
    m
}

fn encode_open(provider_id: u64, dig: [u8; 32], rate: u64, ram_mb: u64) -> Vec<u8> {
    let mut m = vec![proto::MSG_OPEN_SESSION];
    m.extend_from_slice(&provider_id.to_le_bytes());
    m.extend_from_slice(&dig);
    m.extend_from_slice(&0u32.to_le_bytes());
    m.extend_from_slice(&rate.to_le_bytes());
    m.extend_from_slice(&ram_mb.to_le_bytes());
    m.extend_from_slice(&0u64.to_le_bytes());
    m
}

fn encode_req(session_id: u64, payload: &[u8]) -> Vec<u8> {
    let mut m = vec![proto::MSG_SESSION_REQUEST];
    m.extend_from_slice(&session_id.to_le_bytes());
    m.extend_from_slice(payload);
    m
}

fn encode_close(session_id: u64) -> Vec<u8> {
    let mut m = vec![proto::MSG_CLOSE_SESSION];
    m.extend_from_slice(&session_id.to_le_bytes());
    m
}

async fn ws_recv<S: AsyncRead + AsyncWrite + Unpin>(
    ws: &mut tokio_tungstenite::WebSocketStream<S>,
) -> (u8, Vec<u8>) {
    loop {
        let frame = tokio::time::timeout(Duration::from_secs(15), ws.next())
            .await
            .expect("ws recv timeout")
            .expect("ws ended")
            .expect("ws err");
        if let Message::Binary(d) = frame {
            assert!(!d.is_empty());
            return (d[0], d[1..].to_vec());
        }
    }
}

async fn open_session<S: AsyncRead + AsyncWrite + Unpin>(
    ws: &mut tokio_tungstenite::WebSocketStream<S>,
    provider_id: u64,
    dig: [u8; 32],
) -> u64 {
    let (tag, body) = ws_exchange(ws, encode_open(provider_id, dig, 1_000_000, 64)).await;
    assert_eq!(tag, proto::MSG_OPEN_ACK, "open failed: {}", String::from_utf8_lossy(&body));
    u64::from_le_bytes(body[..8].try_into().unwrap())
}

fn reply_u64(body: &[u8], expected_sid: u64) -> u64 {
    assert_eq!(body.len(), 16, "unexpected reply len {}", body.len());
    assert_eq!(u64::from_le_bytes(body[..8].try_into().unwrap()), expected_sid);
    u64::from_le_bytes(body[8..16].try_into().unwrap())
}

#[tokio::test]
async fn test5_multi_client_state_isolation_and_holding_busy() {
    let port = free_port().await;
    let _warden = spawn_warden_with_args(port, true, &["--turn-base-ms", "250", "--open-base-ms", "20"]);
    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(stateful_wasm_path()).expect("read stateful_wasm.wasm");
    let dig = sha256_bytes(&wasm);

    let (mut ws_a, _) = ws_connect(&url).await;
    let (mut ws_b, _) = ws_connect(&url).await;

    let (tag, body) = ws_exchange(&mut ws_a, encode_deploy(1, wasm.len() as u64, 128, 100_000_000, dig, &wasm)).await;
    assert_eq!(tag, proto::MSG_WORKER_DEPLOYED, "deploy failed: {}", String::from_utf8_lossy(&body));

    let sid_a = open_session(&mut ws_a, 1, dig).await;
    let sid_b = open_session(&mut ws_b, 1, dig).await;
    assert_ne!(sid_a, sid_b);

    let (t, b) = ws_exchange(&mut ws_a, encode_req(sid_a, &[2])).await;
    assert_eq!(t, proto::MSG_REPLY);
    assert_eq!(reply_u64(&b, sid_a), 2);

    let (t, b) = ws_exchange(&mut ws_b, encode_req(sid_b, &[5])).await;
    assert_eq!(t, proto::MSG_REPLY);
    assert_eq!(reply_u64(&b, sid_b), 5);

    let (t, b) = ws_exchange(&mut ws_a, encode_req(sid_a, &[3])).await;
    assert_eq!(t, proto::MSG_REPLY);
    assert_eq!(reply_u64(&b, sid_a), 5);

    let (t, b) = ws_exchange(&mut ws_a, encode_req(sid_a, &[0xFD])).await;
    assert_eq!(t, proto::MSG_DONE);
    assert_eq!(u64::from_le_bytes(b[..8].try_into().unwrap()), sid_a);

    let (t, b) = ws_exchange(&mut ws_b, encode_req(sid_a, &[1])).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "unauthorized");

    let (t, b) = ws_exchange(&mut ws_a, encode_req(sid_a, &[1])).await;
    assert_eq!(t, proto::MSG_REPLY);
    assert_eq!(reply_u64(&b, sid_a), 6);

    let t0 = Instant::now();
    ws_a.send(Message::Binary(encode_req(sid_a, &[1]).into())).await.unwrap();
    tokio::time::sleep(Duration::from_millis(40)).await;
    ws_a.send(Message::Binary(encode_req(sid_a, &[1]).into())).await.unwrap();

    let (t1, b1) = ws_recv(&mut ws_a).await;
    assert_eq!(t1, proto::MSG_BUSY, "expected BUSY while holding, got tag {}", t1);
    assert_eq!(u64::from_le_bytes(b1[..8].try_into().unwrap()), sid_a);

    let (t2, b2) = ws_recv(&mut ws_a).await;
    let elapsed = t0.elapsed();
    assert_eq!(t2, proto::MSG_REPLY);
    assert_eq!(reply_u64(&b2, sid_a), 7);
    assert!(elapsed >= Duration::from_millis(200), "reply released too early: {:?}", elapsed);

    let (tc_a, _) = ws_exchange(&mut ws_a, encode_close(sid_a)).await;
    assert_eq!(tc_a, proto::MSG_CLOSED);
    let (tc_b, _) = ws_exchange(&mut ws_b, encode_close(sid_b)).await;
    assert_eq!(tc_b, proto::MSG_CLOSED);

    ws_a.close(None).await.ok();
    ws_b.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(200)).await;
    assert_no_executors();
}

#[tokio::test]
async fn test6_adversarial_provider_oversized_state_and_yield_fuel() {
    let port = free_port().await;
    let _warden = spawn_warden_with_args(
        port, true,
        &["--max-workers-per-provider", "1", "--max-turn-fuel", "15000", "--turn-base-ms", "40", "--open-base-ms", "10"],
    );
    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(stateful_wasm_path()).expect("read stateful_wasm.wasm");
    let hello = std::fs::read(hello_wasm_path()).expect("read hello_wasm.wasm");
    let d1 = sha256_bytes(&wasm);
    let d2 = sha256_bytes(&hello);

    let (mut ws, _) = ws_connect(&url).await;

    let (t, _) = ws_exchange(&mut ws, encode_deploy(1, wasm.len() as u64, 128, 15_000, [0xAA; 32], &wasm)).await;
    assert_eq!(t, proto::MSG_ERROR, "spoofed digest must be rejected");

    let (t, b) = ws_exchange(&mut ws, encode_deploy(1, wasm.len() as u64, 128, 15_000, d1, &wasm)).await;
    assert_eq!(t, proto::MSG_WORKER_DEPLOYED, "deploy 1 failed: {}", String::from_utf8_lossy(&b));

    let (t, b) = ws_exchange(&mut ws, encode_deploy(2, wasm.len() as u64, 128, 15_000, d1, &wasm)).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "already exists");

    let (t, b) = ws_exchange(&mut ws, encode_deploy(1, hello.len() as u64, 128, 15_000, d2, &hello)).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "quota exceeded");

    let sid1 = open_session(&mut ws, 1, d1).await;
    let (t, b) = ws_exchange(&mut ws, encode_req(sid1, &[0xFF, 2])).await;
    assert_eq!(t, proto::MSG_REPLY, "cooperative yield failed: {}", String::from_utf8_lossy(&b));
    assert_eq!(reply_u64(&b, sid1), 0xCAFE);

    let (t, b) = ws_exchange(&mut ws, encode_req(sid1, &[0xFE])).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "session fault");

    let (t, b) = ws_exchange(&mut ws, encode_req(sid1, &[1])).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "session closed");

    let sid2 = open_session(&mut ws, 1, d1).await;
    let (t, b) = ws_exchange(&mut ws, encode_req(sid2, &[0xFF, 50])).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "session fault");

    ws.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(200)).await;
    assert_no_executors();
}

#[test]
fn test7_infer_allowlist_budget_and_replay_rejection() {
    let cfg = PolicyConfig {
        num_cores: 1,
        max_sessions: 2,
        max_workers_per_provider: 4,
        max_total_workers: 8,
        max_total_ram_mb: 256,
        max_state_bytes: 1024,
        single_core_rate_cap: 1_000,
        per_core_rate_cap: 1_000,
        open_base_ms: 10,
        turn_base_ms: 20,
        load_bytes_per_ms: 100,
        quantum_fuel: 1_000_000,
        ipc_overhead_fuel: 0,
        max_turn_fuel: 100_000_000,
        max_infer_tokens: 50,
        max_allowed_endpoint_id: 2,
        max_allowed_model_id: 3,
    };
    let dig = Digest { w0: 1, w1: 2, w2: 3, w3: 4 };
    let mut p = PolicyState::new(cfg).unwrap();
    p.step(PolicyEvent::DeployWorker { provider_id: 1, digest: dig, artifact_bytes: 100, max_ram_mb: 64, max_turn_fuel: 100_000_000 });

    let open = p.step(PolicyEvent::OpenSession {
        conn_id: 1, provider_id: 1, digest: dig, requested_core: 0,
        requested_rate: 500, requested_ram_mb: 64, requested_tokens: 50, now_ms: 0,
    });
    let PolicyEffect::SpawnExecutor { session_id: sid, .. } = open else { panic!("spawn expected") };
    let PolicyEffect::ScheduleOpenRelease { release_ms, .. } =
        p.step(PolicyEvent::ExecutorInitDone { session_id: sid, init_fuel: 0, ok: true })
    else { panic!("schedule open expected") };
    assert!(matches!(p.step(PolicyEvent::OpenReleaseTimer { session_id: sid, now_ms: release_ms - 1 }), PolicyEffect::Rejected(RejectReason::NotReadyYet)));
    assert!(matches!(p.step(PolicyEvent::OpenReleaseTimer { session_id: sid, now_ms: release_ms }), PolicyEffect::EmitOpenAck { .. }));

    let PolicyEffect::DispatchStep { invocation_id: inv, .. } =
        p.step(PolicyEvent::ClientRequest { conn_id: 1, session_id: sid, now_ms: release_ms, payload: vec![] })
    else { panic!("dispatch expected") };

    assert!(matches!(
        p.step(PolicyEvent::ExecutorAction { session_id: sid, invocation_id: inv + 9, now_ms: release_ms, fuel_used: 0, action: UntrustedAction::Done }),
        PolicyEffect::Rejected(RejectReason::StaleInvocation)
    ));

    let PolicyEffect::DispatchInfer { job_id, .. } = p.step(PolicyEvent::ExecutorAction {
        session_id: sid, invocation_id: inv, now_ms: release_ms, fuel_used: 0,
        action: UntrustedAction::Infer { endpoint_id: 2, model_id: 3, max_tokens: 30, prompt: vec![] },
    }) else { panic!("dispatch infer expected") };

    assert!(matches!(
        p.step(PolicyEvent::InferComplete { session_id: sid, job_id: job_id + 1, now_ms: release_ms, tokens_consumed: 10, ok: true, response: vec![] }),
        PolicyEffect::Rejected(RejectReason::StaleJob)
    ));
    assert!(matches!(
        p.step(PolicyEvent::InferComplete { session_id: sid, job_id, now_ms: release_ms, tokens_consumed: 30, ok: true, response: vec![] }),
        PolicyEffect::DeliverInferResult { .. }
    ));

    let PolicyEffect::ScheduleTurnRelease { release_ms: fault_ms, .. } = p.step(PolicyEvent::ExecutorAction {
        session_id: sid, invocation_id: inv, now_ms: release_ms, fuel_used: 0,
        action: UntrustedAction::Infer { endpoint_id: 2, model_id: 3, max_tokens: 21, prompt: vec![] },
    }) else { panic!("over-budget infer must fault into holding") };
    assert!(matches!(p.step(PolicyEvent::TurnReleaseTimer { session_id: sid, now_ms: fault_ms }), PolicyEffect::EmitFaultAndClose { .. }));

    let open2 = p.step(PolicyEvent::OpenSession {
        conn_id: 1, provider_id: 1, digest: dig, requested_core: 0,
        requested_rate: 500, requested_ram_mb: 64, requested_tokens: 50, now_ms: fault_ms,
    });
    let PolicyEffect::SpawnExecutor { session_id: sid2, .. } = open2 else { panic!("reopen expected") };
    let PolicyEffect::ScheduleOpenRelease { release_ms: r2, .. } =
        p.step(PolicyEvent::ExecutorInitDone { session_id: sid2, init_fuel: 0, ok: true })
    else { panic!() };
    p.step(PolicyEvent::OpenReleaseTimer { session_id: sid2, now_ms: r2 });
    let PolicyEffect::DispatchStep { invocation_id: inv2, .. } =
        p.step(PolicyEvent::ClientRequest { conn_id: 1, session_id: sid2, now_ms: r2, payload: vec![] })
    else { panic!() };
    let PolicyEffect::ScheduleTurnRelease { release_ms: f2, .. } = p.step(PolicyEvent::ExecutorAction {
        session_id: sid2, invocation_id: inv2, now_ms: r2, fuel_used: 0,
        action: UntrustedAction::Infer { endpoint_id: 3, model_id: 1, max_tokens: 5, prompt: vec![] },
    }) else { panic!("disallowed endpoint must fault into holding") };
    assert!(matches!(p.step(PolicyEvent::TurnReleaseTimer { session_id: sid2, now_ms: f2 }), PolicyEffect::EmitFaultAndClose { .. }));
}
