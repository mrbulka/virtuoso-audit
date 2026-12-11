use std::sync::Arc;
use std::time::Duration;
use futures_util::{SinkExt, StreamExt};
use tokio::io::{AsyncRead, AsyncWrite};
use tokio_tungstenite::tungstenite::Message;
use virtuoso_admission::provider::sign_deploy;
use virtuoso_platform_tdx::{verify_dev_mock_quote, verify_tdx_quote_live};
use virtuoso_proto as proto;
use virtuoso_transport::e2e::{warden_key_hash, ClientE2eState, E2eChannel, MLKEM768_EK_SIZE};
use virtuoso_transport::envelope::{envelope_digest, seal_envelope};

pub struct AttestSummary {
    pub status: String,
    pub mr_td: [u8; 48],
    pub warden_pub: [u8; 32],
    pub config_digest: [u8; 32],
}

pub fn install_scrub_panic_hook() {
    std::panic::set_hook(Box::new(|_| {
        let _ = std::io::Write::write_all(&mut std::io::stderr(), b"warden panic\n");
    }));
}

pub fn check_strict_hardening(minijail: &str, dev_no_tdx: bool) -> Result<(), String> {
    if let Ok(swaps) = std::fs::read_to_string("/proc/swaps") {
        if swaps.lines().count() > 1 {
            return Err("swap must be disabled".into());
        }
    }
    if !dev_no_tdx {
        if !std::path::Path::new(minijail).exists() {
            return Err("minijail0 missing".into());
        }
        if !std::path::Path::new("/sys/kernel/config/tsm/report").is_dir() {
            return Err("configfs-tsm unavailable".into());
        }
    }
    Ok(())
}

pub async fn run_attest(url: String, dev_mock: bool, expected_mrtd: Option<String>) {
    let mrtd = expected_mrtd.as_deref().map(parse_hex48);
    let (mut ws, _chan, info) = connect_attested_e2e(&url, dev_mock, mrtd.as_ref())
        .await
        .unwrap_or_else(|e| { eprintln!("attestation failed: {}", e); std::process::exit(1); });
    println!("status:        {}", info.status);
    println!("mr_td:         {}", hex::encode(info.mr_td));
    println!("warden_pub:    {}", hex::encode(info.warden_pub));
    println!("config_digest: {}", hex::encode(info.config_digest));
    ws.close(None).await.ok();
}

#[allow(clippy::too_many_arguments)]
pub async fn run_deploy_sealed(
    url: String, dev_mock: bool, expected_mrtd: Option<String>,
    provider_id: u64, provider_key_hex: String, wasm_path: String,
    max_memory_mb: u32, max_turn_fuel: u64,
) {
    let mrtd = expected_mrtd.as_deref().map(parse_hex48);
    let pkcs8 = hex::decode(&provider_key_hex).expect("valid provider key hex");
    let wasm = std::fs::read(&wasm_path).expect("read wasm");
    let rng = ring::rand::SystemRandom::new();
    let (mut env_key, mut env_nonce, mut dep_nonce) = ([0u8; 32], [0u8; 12], [0u8; 16]);
    ring::rand::SecureRandom::fill(&rng, &mut env_key).unwrap();
    ring::rand::SecureRandom::fill(&rng, &mut env_nonce).unwrap();
    ring::rand::SecureRandom::fill(&rng, &mut dep_nonce).unwrap();

    let envelope = seal_envelope(&env_key, env_nonce, max_memory_mb, max_turn_fuel, &wasm);
    let dig = envelope_digest(&envelope);
    let sig = sign_deploy(&pkcs8, provider_id, &dig, &dep_nonce);

    let mut msg = vec![proto::MSG_DEPLOY_SEALED];
    msg.extend_from_slice(&provider_id.to_le_bytes());
    msg.extend_from_slice(&env_key);
    msg.extend_from_slice(&dep_nonce);
    msg.extend_from_slice(&sig);
    msg.extend_from_slice(&envelope);

    let (mut ws, mut chan, _) = connect_attested_e2e(&url, dev_mock, mrtd.as_ref())
        .await
        .unwrap_or_else(|e| { eprintln!("connect failed: {}", e); std::process::exit(1); });
    let (tag, body) = e2e_rpc(&mut ws, &mut chan, msg).await.expect("deploy rpc");
    if tag != proto::MSG_WORKER_DEPLOYED {
        eprintln!("deploy rejected: {}", String::from_utf8_lossy(&body));
        std::process::exit(1);
    }
    println!("deployed_digest: {}", hex::encode(dig));
    ws.close(None).await.ok();
}

#[allow(clippy::too_many_arguments)]
pub async fn run_session(
    url: String, dev_mock: bool, expected_mrtd: Option<String>,
    provider_id: u64, digest_hex: String, voucher_hex: String,
    rate: u64, ram_mb: u64, infer_tokens: u64, input: String,
) {
    let mrtd = expected_mrtd.as_deref().map(parse_hex48);
    let dig: [u8; 32] = hex::decode(&digest_hex).expect("hex digest").try_into().expect("32-byte digest");
    let voucher = hex::decode(&voucher_hex).expect("hex voucher");

    let (mut ws, mut chan, _) = connect_attested_e2e(&url, dev_mock, mrtd.as_ref())
        .await
        .unwrap_or_else(|e| { eprintln!("connect failed: {}", e); std::process::exit(1); });

    let mut open = vec![proto::MSG_OPEN_VOUCHER];
    open.extend_from_slice(&provider_id.to_le_bytes());
    open.extend_from_slice(&dig);
    open.extend_from_slice(&0u32.to_le_bytes());
    open.extend_from_slice(&rate.to_le_bytes());
    open.extend_from_slice(&ram_mb.to_le_bytes());
    open.extend_from_slice(&infer_tokens.to_le_bytes());
    open.extend_from_slice(&voucher);

    let (tag, body) = e2e_rpc(&mut ws, &mut chan, open).await.expect("open rpc");
    if tag != proto::MSG_OPEN_ACK || body.len() < 8 {
        eprintln!("open failed: {}", String::from_utf8_lossy(&body));
        std::process::exit(1);
    }
    let sid = u64::from_le_bytes(body[..8].try_into().unwrap());

    let mut req = vec![proto::MSG_SESSION_REQUEST];
    req.extend_from_slice(&sid.to_le_bytes());
    req.extend_from_slice(input.as_bytes());
    let (tag, body) = e2e_rpc(&mut ws, &mut chan, req).await.expect("req rpc");
    if tag != proto::MSG_REPLY || body.len() < 8 {
        eprintln!("request failed: {}", String::from_utf8_lossy(&body));
        std::process::exit(1);
    }
    println!("{}", String::from_utf8_lossy(&body[8..]));

    let mut close = vec![proto::MSG_CLOSE_SESSION];
    close.extend_from_slice(&sid.to_le_bytes());
    let _ = e2e_rpc(&mut ws, &mut chan, close).await;
    ws.close(None).await.ok();
}

async fn connect_attested_e2e(
    url: &str,
    dev_mock: bool,
    expected_mrtd: Option<&[u8; 48]>,
) -> Result<(tokio_tungstenite::WebSocketStream<tokio_tungstenite::MaybeTlsStream<tokio::net::TcpStream>>, E2eChannel, AttestSummary), String> {
    let config = rustls::ClientConfig::builder()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(NoTlsAuth))
        .with_no_client_auth();
    let conn = tokio_tungstenite::Connector::Rustls(Arc::new(config));
    let (mut ws, _) = tokio_tungstenite::connect_async_tls_with_config(url, None, false, Some(conn))
        .await
        .map_err(|e| e.to_string())?;

    let (tag, body) = ws_rpc(&mut ws, vec![proto::MSG_GET_QUOTE_S3]).await?;
    if tag != proto::MSG_QUOTE_S3_RESP || body.len() < 64 + MLKEM768_EK_SIZE {
        return Err("invalid quote response".into());
    }
    let w_pub: [u8; 32] = body[..32].try_into().unwrap();
    let cfg_dig: [u8; 32] = body[32..64].try_into().unwrap();
    let mlkem_ek: [u8; MLKEM768_EK_SIZE] = body[64..64 + MLKEM768_EK_SIZE].try_into().unwrap();
    let quote = &body[64 + MLKEM768_EK_SIZE..];
    let mut rd = [0u8; 64];
    rd[..32].copy_from_slice(&warden_key_hash(&w_pub, &mlkem_ek));
    rd[32..64].copy_from_slice(&cfg_dig);

    let summary = if dev_mock {
        if !verify_dev_mock_quote(quote, &rd) {
            return Err("dev mock quote mismatch".into());
        }
        AttestSummary { status: "DevMock".into(), mr_td: [0u8; 48], warden_pub: w_pub, config_digest: cfg_dig }
    } else {
        let v = verify_tdx_quote_live(quote, &rd, expected_mrtd, None)
            .await
            .map_err(|e| format!("{:?}", e))?;
        AttestSummary { status: v.status, mr_td: v.mr_td, warden_pub: w_pub, config_digest: cfg_dig }
    };

    let (c_state, hello) = ClientE2eState::new(&mlkem_ek).map_err(|_| "e2e init".to_string())?;
    let mut init = vec![proto::MSG_E2E_INIT];
    init.extend_from_slice(&hello);
    let (atag, confirm) = ws_rpc(&mut ws, init).await?;
    if atag != proto::MSG_E2E_ACK {
        return Err("e2e handshake rejected".into());
    }
    let chan = c_state.complete_handshake(&w_pub, &mlkem_ek, &cfg_dig, &confirm).map_err(|_| "bad server confirm".to_string())?;
    Ok((ws, chan, summary))
}

async fn e2e_rpc<S: AsyncRead + AsyncWrite + Unpin>(
    ws: &mut tokio_tungstenite::WebSocketStream<S>,
    chan: &mut E2eChannel,
    mut plain: Vec<u8>,
) -> Result<(u8, Vec<u8>), String> {
    chan.seal(b"", &mut plain).map_err(|_| "seal failed".to_string())?;
    let mut wire = vec![proto::MSG_E2E_FRAME];
    wire.extend_from_slice(&plain);
    let (tag, mut ct) = ws_rpc(ws, wire).await?;
    if tag != proto::MSG_E2E_FRAME {
        return Err(format!("expected e2e frame, got {}", tag));
    }
    let dec = chan.open(b"", &mut ct).map_err(|_| "open failed".to_string())?;
    if dec.is_empty() {
        return Err("empty frame".into());
    }
    Ok((dec[0], dec[1..].to_vec()))
}

async fn ws_rpc<S: AsyncRead + AsyncWrite + Unpin>(
    ws: &mut tokio_tungstenite::WebSocketStream<S>,
    msg: Vec<u8>,
) -> Result<(u8, Vec<u8>), String> {
    ws.send(Message::Binary(msg.into())).await.map_err(|e| e.to_string())?;
    loop {
        let frame = tokio::time::timeout(Duration::from_secs(30), ws.next())
            .await
            .map_err(|_| "ws timeout".to_string())?
            .ok_or_else(|| "ws closed".to_string())?
            .map_err(|e| e.to_string())?;
        if let Message::Binary(d) = frame {
            if d.is_empty() { return Err("empty ws frame".into()); }
            return Ok((d[0], d[1..].to_vec()));
        }
    }
}

fn parse_hex48(s: &str) -> [u8; 48] {
    hex::decode(s).expect("valid hex mrtd").try_into().expect("48-byte mrtd")
}

#[derive(Debug)]
struct NoTlsAuth;
impl rustls::client::danger::ServerCertVerifier for NoTlsAuth {
    fn verify_server_cert(&self, _: &rustls::pki_types::CertificateDer, _: &[rustls::pki_types::CertificateDer], _: &rustls::pki_types::ServerName, _: &[u8], _: rustls::pki_types::UnixTime) -> Result<rustls::client::danger::ServerCertVerified, rustls::Error> { Ok(rustls::client::danger::ServerCertVerified::assertion()) }
    fn verify_tls12_signature(&self, _: &[u8], _: &rustls::pki_types::CertificateDer, _: &rustls::DigitallySignedStruct) -> Result<rustls::client::danger::HandshakeSignatureValid, rustls::Error> { Ok(rustls::client::danger::HandshakeSignatureValid::assertion()) }
    fn verify_tls13_signature(&self, _: &[u8], _: &rustls::pki_types::CertificateDer, _: &rustls::DigitallySignedStruct) -> Result<rustls::client::danger::HandshakeSignatureValid, rustls::Error> { Ok(rustls::client::danger::HandshakeSignatureValid::assertion()) }
    fn supported_verify_schemes(&self) -> Vec<rustls::SignatureScheme> {
        vec![rustls::SignatureScheme::ECDSA_NISTP256_SHA256, rustls::SignatureScheme::ECDSA_NISTP384_SHA384, rustls::SignatureScheme::RSA_PSS_SHA256, rustls::SignatureScheme::ED25519]
    }
}
