mod common;

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};
use futures_util::{SinkExt, StreamExt};
use ring::digest::{digest, SHA256};
use tokio::io::{AsyncRead, AsyncWrite};
use tokio_tungstenite::tungstenite::Message;
use virtuoso_proto as proto;

use common::{
    assert_no_executors, free_port, spawn_warden_with_args, thrash_wasm_path, wasm_with_import,
    wasm_with_start, ws_connect, ws_exchange,
};

fn sha256(b: &[u8]) -> [u8; 32] {
    digest(&SHA256, b).as_ref().try_into().unwrap()
}

fn encode_deploy(pid: u64, wasm: &[u8]) -> (Vec<u8>, [u8; 32]) {
    let dig = sha256(wasm);
    let mut m = vec![proto::MSG_DEPLOY_WORKER];
    m.extend_from_slice(&pid.to_le_bytes());
    m.extend_from_slice(&(wasm.len() as u64).to_le_bytes());
    m.extend_from_slice(&128u64.to_le_bytes());
    m.extend_from_slice(&100_000_000u64.to_le_bytes());
    m.extend_from_slice(&dig);
    m.extend_from_slice(wasm);
    (m, dig)
}

fn encode_open(pid: u64, dig: [u8; 32], core: u32, rate: u64) -> Vec<u8> {
    let mut m = vec![proto::MSG_OPEN_SESSION];
    m.extend_from_slice(&pid.to_le_bytes());
    m.extend_from_slice(&dig);
    m.extend_from_slice(&core.to_le_bytes());
    m.extend_from_slice(&rate.to_le_bytes());
    m.extend_from_slice(&64u64.to_le_bytes());
    m.extend_from_slice(&0u64.to_le_bytes());
    m
}

fn encode_req(sid: u64, payload: &[u8]) -> Vec<u8> {
    let mut m = vec![proto::MSG_SESSION_REQUEST];
    m.extend_from_slice(&sid.to_le_bytes());
    m.extend_from_slice(payload);
    m
}

fn encode_close(sid: u64) -> Vec<u8> {
    let mut m = vec![proto::MSG_CLOSE_SESSION];
    m.extend_from_slice(&sid.to_le_bytes());
    m
}

async fn open_sid<S: AsyncRead + AsyncWrite + Unpin>(
    ws: &mut tokio_tungstenite::WebSocketStream<S>, pid: u64, dig: [u8; 32], core: u32, rate: u64,
) -> u64 {
    let (t, b) = ws_exchange(ws, encode_open(pid, dig, core, rate)).await;
    assert_eq!(t, proto::MSG_OPEN_ACK, "open failed: {}", String::from_utf8_lossy(&b));
    u64::from_le_bytes(b[..8].try_into().unwrap())
}

async fn ws_recv<S: AsyncRead + AsyncWrite + Unpin>(
    ws: &mut tokio_tungstenite::WebSocketStream<S>,
) -> (u8, Vec<u8>) {
    loop {
        let frame = tokio::time::timeout(Duration::from_secs(15), ws.next())
            .await.expect("timeout").expect("ended").expect("err");
        if let Message::Binary(d) = frame {
            return (d[0], d[1..].to_vec());
        }
    }
}

#[tokio::test]
async fn test12_deploy_validator_and_partitioned_edf() {
    let port = free_port().await;
    let _w = spawn_warden_with_args(port, true, &[
        "--validate-on-deploy", "--num-cores", "1", "--open-base-ms", "20", "--turn-base-ms", "40",
    ]);
    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(thrash_wasm_path()).expect("read thrash_wasm.wasm");

    let (mut ws_a, _) = ws_connect(&url).await;
    let (mut ws_b, _) = ws_connect(&url).await;

    for bad in [wasm_with_import(), wasm_with_start()] {
        let (msg, _) = encode_deploy(1, &bad);
        let (t, b) = ws_exchange(&mut ws_a, msg).await;
        assert_eq!(t, proto::MSG_ERROR);
        assert_eq!(String::from_utf8_lossy(&b), "worker validation failed");
    }

    let (dep, dig) = encode_deploy(1, &wasm);
    let (t, b) = ws_exchange(&mut ws_a, dep).await;
    assert_eq!(t, proto::MSG_WORKER_DEPLOYED, "deploy failed: {}", String::from_utf8_lossy(&b));

    let sid_fast = open_sid(&mut ws_a, 1, dig, 0, 2_000_000).await;
    let sid_slow = open_sid(&mut ws_b, 1, dig, 0, 200_000).await;

    let fut_a = ws_exchange(&mut ws_a, encode_req(sid_fast, &[2, 3]));
    let fut_b = ws_exchange(&mut ws_b, encode_req(sid_slow, &[2, 3]));
    let ((ta, ba), (tb, bb)) = tokio::join!(fut_a, fut_b);
    assert_eq!(ta, proto::MSG_REPLY);
    assert_eq!(tb, proto::MSG_REPLY);
    assert_eq!(&ba[8..16], &bb[8..16]);

    let (tc, _) = ws_exchange(&mut ws_a, encode_close(sid_fast)).await;
    assert_eq!(tc, proto::MSG_CLOSED);
    let (tc, _) = ws_exchange(&mut ws_b, encode_close(sid_slow)).await;
    assert_eq!(tc, proto::MSG_CLOSED);
    ws_a.close(None).await.ok();
    ws_b.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(200)).await;
    assert_no_executors();
}

#[tokio::test]
async fn test13_prewarmed_pool_and_replenishment() {
    let port = free_port().await;
    let wasm = std::fs::read(thrash_wasm_path()).expect("read thrash_wasm.wasm");
    {
        let mut w = spawn_warden_with_args(port, true, &[
            "--pool-size", "2", "--open-base-ms", "10", "--turn-base-ms", "20",
        ]);
        let url = format!("wss://127.0.0.1:{}", port);
        tokio::time::sleep(Duration::from_millis(250)).await;

        let (mut ws, _) = ws_connect(&url).await;
        let (dep, dig) = encode_deploy(1, &wasm);
        let (t, _) = ws_exchange(&mut ws, dep).await;
        assert_eq!(t, proto::MSG_WORKER_DEPLOYED);

        let mut expected = None;
        for _ in 0..4 {
            let sid = open_sid(&mut ws, 1, dig, 0, 1_000_000).await;
            let (t, b) = ws_exchange(&mut ws, encode_req(sid, &[1, 0])).await;
            assert_eq!(t, proto::MSG_REPLY);
            let sum = u64::from_le_bytes(b[8..16].try_into().unwrap());
            if let Some(exp) = expected {
                assert_eq!(sum, exp);
            } else {
                expected = Some(sum);
            }
            let (tc, _) = ws_exchange(&mut ws, encode_close(sid)).await;
            assert_eq!(tc, proto::MSG_CLOSED);
        }
        ws.close(None).await.ok();
        unsafe { libc::kill(w.0.id() as libc::pid_t, libc::SIGTERM); }
        let _ = w.0.wait();
    }
    tokio::time::sleep(Duration::from_millis(300)).await;
    assert_no_executors();
}

#[tokio::test]
async fn test14_dram_thrashing_timing_calibration() {
    let port = free_port().await;
    let _w = spawn_warden_with_args(port, true, &[
        "--num-cores", "1", "--open-base-ms", "20", "--turn-base-ms", "120",
        "--single-core-rate-cap", "1000000", "--per-core-rate-cap", "1000000",
    ]);
    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(thrash_wasm_path()).expect("read thrash_wasm.wasm");

    let (mut ws_v, _) = ws_connect(&url).await;
    let (mut ws_a, _) = ws_connect(&url).await;

    let (dep, dig) = encode_deploy(1, &wasm);
    let (t, _) = ws_exchange(&mut ws_v, dep).await;
    assert_eq!(t, proto::MSG_WORKER_DEPLOYED);

    let sid_v = open_sid(&mut ws_v, 1, dig, 0, 500_000).await;
    let sid_a = open_sid(&mut ws_a, 1, dig, 0, 500_000).await;

    ws_v.send(Message::Binary(encode_req(sid_v, &[1, 0]).into())).await.unwrap();
    tokio::time::sleep(Duration::from_millis(25)).await;
    ws_v.send(Message::Binary(encode_req(sid_v, &[1, 0]).into())).await.unwrap();
    let (tb, _) = ws_recv(&mut ws_v).await;
    assert_eq!(tb, proto::MSG_BUSY);
    let (tr, _) = ws_recv(&mut ws_v).await;
    assert_eq!(tr, proto::MSG_REPLY);

    let mut idle_ms = Vec::new();
    for _ in 0..5 {
        let t0 = Instant::now();
        let (t, _) = ws_exchange(&mut ws_v, encode_req(sid_v, &[1, 0])).await;
        assert_eq!(t, proto::MSG_REPLY);
        let ms = t0.elapsed().as_millis() as u64;
        assert!(ms >= 100, "idle reply released early: {}ms", ms);
        idle_ms.push(ms);
    }

    let stop = Arc::new(AtomicBool::new(false));
    let stop_c = stop.clone();
    let attacker = tokio::spawn(async move {
        while !stop_c.load(Ordering::Relaxed) {
            let (t, _) = ws_exchange(&mut ws_a, encode_req(sid_a, &[3, 2])).await;
            assert_eq!(t, proto::MSG_REPLY);
        }
        ws_a
    });

    tokio::time::sleep(Duration::from_millis(30)).await;
    let mut contended_ms = Vec::new();
    for _ in 0..5 {
        let t0 = Instant::now();
        let (t, _) = ws_exchange(&mut ws_v, encode_req(sid_v, &[1, 0])).await;
        assert_eq!(t, proto::MSG_REPLY);
        let ms = t0.elapsed().as_millis() as u64;
        assert!(ms >= 100, "contended reply released early: {}ms", ms);
        contended_ms.push(ms);
    }

    stop.store(true, Ordering::Relaxed);
    let mut ws_a = attacker.await.unwrap();

    idle_ms.sort_unstable();
    contended_ms.sort_unstable();
    let idle_p50 = idle_ms[idle_ms.len() / 2];
    let cont_p50 = contended_ms[contended_ms.len() / 2];
    let delta = cont_p50.abs_diff(idle_p50);
    eprintln!(
        "CALIBRATION: idle_p50={}ms idle_max={}ms contended_p50={}ms contended_max={}ms delta={}ms",
        idle_p50, idle_ms[idle_ms.len() - 1], cont_p50, contended_ms[contended_ms.len() - 1], delta,
    );
    assert!(delta <= 50, "timing divergence under DRAM thrash: idle={}ms contended={}ms", idle_p50, cont_p50);

    let (tc, _) = ws_exchange(&mut ws_v, encode_close(sid_v)).await;
    assert_eq!(tc, proto::MSG_CLOSED);
    let (tc, _) = ws_exchange(&mut ws_a, encode_close(sid_a)).await;
    assert_eq!(tc, proto::MSG_CLOSED);
    ws_v.close(None).await.ok();
    ws_a.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(250)).await;
    assert_no_executors();
}
