mod common;

use std::time::Duration;
use virtuoso_admission::keys::generate_ed25519_keypair;
use virtuoso_platform_tdx::verify_tdx_quote_live;
use virtuoso_proto as proto;
use virtuoso_transport::envelope::{envelope_digest, seal_envelope};

use common::s3::{
    e2e_exchange, e2e_handshake, encode_close, encode_open_voucher, encode_req,
    encode_sealed_deploy, make_voucher, now_sec,
};
use common::{
    assert_no_executors, free_port, hello_wasm_path, spawn_warden_with_args, stateful_wasm_path,
    ws_connect, ws_exchange,
};

#[tokio::test]
async fn test8_attested_e2e_channel_and_encrypted_envelope() {
    let (p_sk, p_pk) = generate_ed25519_keypair();
    let (v_sk, v_pk) = generate_ed25519_keypair();
    let p_arg = format!("1:{}", hex::encode(p_pk));
    let v_arg = hex::encode(v_pk);
    let port = free_port().await;
    let _w = spawn_warden_with_args(port, true, &[
        "--require-e2e", "--provider-key", &p_arg, "--voucher-issuer-key", &v_arg,
        "--open-base-ms", "10", "--turn-base-ms", "20",
    ]);
    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(hello_wasm_path()).expect("read hello_wasm.wasm");

    let (mut ws_plain, _) = ws_connect(&url).await;
    let (t, b) = ws_exchange(&mut ws_plain, vec![proto::MSG_DEPLOY_WORKER; 70]).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "e2e required");
    ws_plain.close(None).await.ok();

    let (mut ws_bad, _) = ws_connect(&url).await;
    let (mut c_bad, _, _, _) = e2e_handshake(&mut ws_bad, true).await;
    let mut bad_ct = vec![proto::MSG_CLOSE_SESSION; 16];
    c_bad.seal(b"", &mut bad_ct).unwrap();
    bad_ct[0] ^= 0xFF;
    let mut bad_wire = vec![proto::MSG_E2E_FRAME];
    bad_wire.extend_from_slice(&bad_ct);
    let (t, mut ct) = ws_exchange(&mut ws_bad, bad_wire).await;
    assert_eq!(t, proto::MSG_E2E_FRAME);
    let dec = c_bad.open(b"", &mut ct).unwrap();
    assert_eq!(dec[0], proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&dec[1..]), "bad e2e mac");
    ws_bad.close(None).await.ok();

    let (mut ws, _) = ws_connect(&url).await;
    let (mut chan, _, _, _) = e2e_handshake(&mut ws, true).await;

    let key = [0x33u8; 32];
    let mut bad_env = seal_envelope(&key, [1u8; 12], 128, 100_000_000, &wasm);
    let last = bad_env.len() - 1;
    bad_env[last] ^= 0x55;
    let (bad_msg, _) = encode_sealed_deploy(1, &p_sk, key, [2u8; 16], &bad_env);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, bad_msg).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "envelope decrypt failed");

    let env = seal_envelope(&key, [3u8; 12], 128, 100_000_000, &wasm);
    let (dep_msg, dig) = encode_sealed_deploy(1, &p_sk, key, [4u8; 16], &env);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, dep_msg).await;
    assert_eq!(t, proto::MSG_WORKER_DEPLOYED, "deploy failed: {}", String::from_utf8_lossy(&b));

    let sv = make_voucher(&v_sk, 0, 300, now_sec() + 600, dig, 10);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_open_voucher(1, dig, 1_000_000, 64, 0, &sv)).await;
    assert_eq!(t, proto::MSG_OPEN_ACK, "open failed: {}", String::from_utf8_lossy(&b));
    let sid = u64::from_le_bytes(b[..8].try_into().unwrap());

    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_req(sid, b"pq audit check")).await;
    assert_eq!(t, proto::MSG_REPLY);
    assert_eq!(&b[8..], b"hello pq audit check");

    let (t, _) = e2e_exchange(&mut ws, &mut chan, encode_close(sid)).await;
    assert_eq!(t, proto::MSG_CLOSED);
    ws.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(200)).await;
    assert_no_executors();
}

#[tokio::test]
async fn test9_admission_provider_auth_and_vouchers() {
    let (p_sk, p_pk) = generate_ed25519_keypair();
    let (rogue_sk, _) = generate_ed25519_keypair();
    let (v_sk, v_pk) = generate_ed25519_keypair();
    let p_arg = format!("1:{}", hex::encode(p_pk));
    let v_arg = hex::encode(v_pk);
    let port = free_port().await;
    let _w = spawn_warden_with_args(port, true, &[
        "--require-e2e", "--provider-key", &p_arg, "--voucher-issuer-key", &v_arg,
        "--open-base-ms", "10", "--turn-base-ms", "20",
    ]);
    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(hello_wasm_path()).expect("read hello_wasm.wasm");
    let wasm2 = std::fs::read(stateful_wasm_path()).expect("read stateful_wasm.wasm");

    let (mut ws, _) = ws_connect(&url).await;
    let (mut chan, _, _, _) = e2e_handshake(&mut ws, true).await;

    let env1 = seal_envelope(&[0x44u8; 32], [1u8; 12], 128, 100_000_000, &wasm);
    let (rogue_msg, _) = encode_sealed_deploy(1, &rogue_sk, [0x44u8; 32], [1u8; 16], &env1);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, rogue_msg).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "unauthorized provider");

    let (ok_msg, dig1) = encode_sealed_deploy(1, &p_sk, [0x44u8; 32], [2u8; 16], &env1);
    let (t, _) = e2e_exchange(&mut ws, &mut chan, ok_msg).await;
    assert_eq!(t, proto::MSG_WORKER_DEPLOYED);

    let env2 = seal_envelope(&[0x55u8; 32], [2u8; 12], 128, 100_000_000, &wasm2);
    let dig2 = envelope_digest(&env2);
    let now = now_sec();

    let bad_sig = make_voucher(&rogue_sk, 500, 60, now + 600, dig1, 1);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_open_voucher(1, dig1, 1_000_000, 64, 100, &bad_sig)).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "invalid voucher signature");

    let expired = make_voucher(&v_sk, 500, 60, now.saturating_sub(10), dig1, 2);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_open_voucher(1, dig1, 1_000_000, 64, 100, &expired)).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "voucher expired");

    let wrong_dig = make_voucher(&v_sk, 500, 60, now + 600, dig2, 3);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_open_voucher(1, dig1, 1_000_000, 64, 100, &wrong_dig)).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "voucher digest mismatch");

    let over_q = make_voucher(&v_sk, 100, 60, now + 600, dig1, 4);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_open_voucher(1, dig1, 1_000_000, 64, 500, &over_q)).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "voucher quota exceeded");

    let ttl_v = make_voucher(&v_sk, 100, 1, now + 600, dig1, 5);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_open_voucher(1, dig1, 1_000_000, 64, 100, &ttl_v)).await;
    assert_eq!(t, proto::MSG_OPEN_ACK);
    let sid = u64::from_le_bytes(b[..8].try_into().unwrap());

    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_open_voucher(1, dig1, 1_000_000, 64, 100, &ttl_v)).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "voucher replayed");

    tokio::time::sleep(Duration::from_millis(1300)).await;
    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_req(sid, b"late")).await;
    assert_eq!(t, proto::MSG_ERROR);
    assert_eq!(String::from_utf8_lossy(&b), "session closed");

    ws.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(200)).await;
    assert_no_executors();
}

#[tokio::test]
#[ignore]
async fn test11_live_tdx_dcap_and_e2e_smoke() {
    let (p_sk, p_pk) = generate_ed25519_keypair();
    let (v_sk, v_pk) = generate_ed25519_keypair();
    let p_arg = format!("1:{}", hex::encode(p_pk));
    let v_arg = hex::encode(v_pk);
    let port = free_port().await;
    let _w = spawn_warden_with_args(port, false, &[
        "--require-e2e", "--provider-key", &p_arg, "--voucher-issuer-key", &v_arg,
        "--open-base-ms", "10", "--turn-base-ms", "20",
    ]);
    let url = format!("wss://127.0.0.1:{}", port);
    let wasm = std::fs::read(hello_wasm_path()).expect("read hello_wasm.wasm");

    let (mut ws, _) = ws_connect(&url).await;
    let (mut chan, key_hash, cfg_dig, quote) = e2e_handshake(&mut ws, false).await;
    let mut rd = [0u8; 64];
    rd[..32].copy_from_slice(&key_hash);
    rd[32..64].copy_from_slice(&cfg_dig);
    let verified = verify_tdx_quote_live(&quote, &rd, None, None).await.expect("live DCAP verify failed");
    eprintln!("LIVE DCAP VERIFIED: status={} mr_td={}", verified.status, hex::encode(&verified.mr_td[..8]));

    let env = seal_envelope(&[0x99u8; 32], [9u8; 12], 128, 100_000_000, &wasm);
    let (dep_msg, dig) = encode_sealed_deploy(1, &p_sk, [0x99u8; 32], [9u8; 16], &env);
    let (t, _) = e2e_exchange(&mut ws, &mut chan, dep_msg).await;
    assert_eq!(t, proto::MSG_WORKER_DEPLOYED);

    let sv = make_voucher(&v_sk, 0, 300, now_sec() + 600, dig, 30);
    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_open_voucher(1, dig, 1_000_000, 64, 0, &sv)).await;
    assert_eq!(t, proto::MSG_OPEN_ACK);
    let sid = u64::from_le_bytes(b[..8].try_into().unwrap());

    let (t, b) = e2e_exchange(&mut ws, &mut chan, encode_req(sid, b"tdx live test")).await;
    assert_eq!(t, proto::MSG_REPLY);
    assert_eq!(&b[8..], b"hello tdx live test");

    let (t, _) = e2e_exchange(&mut ws, &mut chan, encode_close(sid)).await;
    assert_eq!(t, proto::MSG_CLOSED);
    ws.close(None).await.ok();
    tokio::time::sleep(Duration::from_millis(300)).await;
    assert_no_executors();
}
