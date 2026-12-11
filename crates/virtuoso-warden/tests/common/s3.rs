#![allow(dead_code)]
use std::time::{SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncRead, AsyncWrite};
use virtuoso_admission::provider::sign_deploy;
use virtuoso_admission::voucher::{sign_voucher, SignedVoucher, VoucherBody};
use virtuoso_platform_tdx::{parse_tdx_report_data, verify_dev_mock_quote};
use virtuoso_proto as proto;
use virtuoso_transport::e2e::{warden_key_hash, ClientE2eState, E2eChannel, MLKEM768_EK_SIZE};
use virtuoso_transport::envelope::envelope_digest;

use crate::common::ws_exchange;

pub fn now_sec() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs()
}

pub async fn e2e_handshake<S: AsyncRead + AsyncWrite + Unpin>(
    ws: &mut tokio_tungstenite::WebSocketStream<S>,
    dev_mock: bool,
) -> (E2eChannel, [u8; 32], [u8; 32], Vec<u8>) {
    let (tag, body) = ws_exchange(ws, vec![proto::MSG_GET_QUOTE_S3]).await;
    assert_eq!(tag, proto::MSG_QUOTE_S3_RESP);
    let w_pub: [u8; 32] = body[..32].try_into().unwrap();
    let cfg_dig: [u8; 32] = body[32..64].try_into().unwrap();
    let mlkem_ek: [u8; MLKEM768_EK_SIZE] = body[64..64 + MLKEM768_EK_SIZE].try_into().unwrap();
    let quote = body[64 + MLKEM768_EK_SIZE..].to_vec();
    let key_hash = warden_key_hash(&w_pub, &mlkem_ek);
    let mut expected_rd = [0u8; 64];
    expected_rd[..32].copy_from_slice(&key_hash);
    expected_rd[32..64].copy_from_slice(&cfg_dig);
    if dev_mock {
        assert!(verify_dev_mock_quote(&quote, &expected_rd));
    } else {
        assert_eq!(parse_tdx_report_data(&quote).expect("parse tdx"), expected_rd);
    }
    let (c_state, hello) = ClientE2eState::new(&mlkem_ek).unwrap();
    let mut init = vec![proto::MSG_E2E_INIT];
    init.extend_from_slice(&hello);
    let (atag, confirm) = ws_exchange(ws, init).await;
    assert_eq!(atag, proto::MSG_E2E_ACK, "e2e ack failed: {}", String::from_utf8_lossy(&confirm));
    let chan = c_state.complete_handshake(&w_pub, &mlkem_ek, &cfg_dig, &confirm).expect("client confirm");
    (chan, key_hash, cfg_dig, quote)
}

pub async fn e2e_exchange<S: AsyncRead + AsyncWrite + Unpin>(
    ws: &mut tokio_tungstenite::WebSocketStream<S>,
    chan: &mut E2eChannel,
    mut plain: Vec<u8>,
) -> (u8, Vec<u8>) {
    chan.seal(b"", &mut plain).unwrap();
    let mut wire = vec![proto::MSG_E2E_FRAME];
    wire.extend_from_slice(&plain);
    let (tag, mut ct) = ws_exchange(ws, wire).await;
    assert_eq!(tag, proto::MSG_E2E_FRAME, "expected E2E_FRAME, got {} ({})", tag, String::from_utf8_lossy(&ct));
    let dec = chan.open(b"", &mut ct).expect("decrypt reply");
    (dec[0], dec[1..].to_vec())
}

pub fn encode_sealed_deploy(
    provider_id: u64,
    provider_pkcs8: &[u8],
    key: [u8; 32],
    nonce: [u8; 16],
    envelope: &[u8],
) -> (Vec<u8>, [u8; 32]) {
    let dig = envelope_digest(envelope);
    let sig = sign_deploy(provider_pkcs8, provider_id, &dig, &nonce);
    let mut m = vec![proto::MSG_DEPLOY_SEALED];
    m.extend_from_slice(&provider_id.to_le_bytes());
    m.extend_from_slice(&key);
    m.extend_from_slice(&nonce);
    m.extend_from_slice(&sig);
    m.extend_from_slice(envelope);
    (m, dig)
}

pub fn encode_open_voucher(
    provider_id: u64, dig: [u8; 32], rate: u64, ram_mb: u64, tokens: u64, sv: &SignedVoucher,
) -> Vec<u8> {
    let mut m = vec![proto::MSG_OPEN_VOUCHER];
    m.extend_from_slice(&provider_id.to_le_bytes());
    m.extend_from_slice(&dig);
    m.extend_from_slice(&0u32.to_le_bytes());
    m.extend_from_slice(&rate.to_le_bytes());
    m.extend_from_slice(&ram_mb.to_le_bytes());
    m.extend_from_slice(&tokens.to_le_bytes());
    m.extend_from_slice(&sv.encode());
    m
}

pub fn encode_req(sid: u64, payload: &[u8]) -> Vec<u8> {
    let mut m = vec![proto::MSG_SESSION_REQUEST];
    m.extend_from_slice(&sid.to_le_bytes());
    m.extend_from_slice(payload);
    m
}

pub fn encode_close(sid: u64) -> Vec<u8> {
    let mut m = vec![proto::MSG_CLOSE_SESSION];
    m.extend_from_slice(&sid.to_le_bytes());
    m
}

pub fn make_voucher(
    issuer_pkcs8: &[u8], infer_tokens: u64, max_session_secs: u32,
    expires_at: u64, allowed_digest: [u8; 32], nonce_byte: u8,
) -> SignedVoucher {
    sign_voucher(issuer_pkcs8, &VoucherBody {
        version: 1, tier: 0, max_ram_mb: 128, fuel_rate: 1_000_000,
        infer_tokens, max_session_secs, expires_at, allowed_digest, nonce: [nonce_byte; 16],
    })
}
