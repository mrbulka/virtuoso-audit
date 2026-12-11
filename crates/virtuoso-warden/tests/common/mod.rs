#![allow(dead_code)]
pub mod s3;
use std::io::{BufRead, BufReader};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use futures_util::{SinkExt, StreamExt};
use tokio::io::{AsyncRead, AsyncWrite};
use tokio::net::TcpListener;
use tokio_tungstenite::tungstenite::Message;

pub struct Guard(pub Child);
impl Drop for Guard {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

pub fn bin_path(env_key: &str, default: PathBuf) -> PathBuf {
    let p = std::env::var(env_key).map(PathBuf::from).unwrap_or(default);
    assert!(p.exists(), "missing required artifact {}: {}", env_key, p.display());
    p
}

pub fn warden_bin() -> PathBuf {
    bin_path("VIRTUOSO_WARDEN_BIN", PathBuf::from(env!("CARGO_BIN_EXE_virtuoso-warden")))
}

pub fn exec_bin() -> PathBuf {
    bin_path("VIRTUOSO_EXEC_BIN", warden_bin().parent().unwrap().join("virtuoso-exec-wasmi"))
}

pub fn escape_probe_bin() -> PathBuf {
    bin_path("VIRTUOSO_ESCAPE_PROBE_BIN", warden_bin().parent().unwrap().join("virtuoso-escape-probe"))
}

pub fn hello_wasm_path() -> PathBuf {
    let default = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../workers/hello-wasm/target/wasm32-unknown-unknown/release/hello_wasm.wasm");
    bin_path("VIRTUOSO_HELLO_WASM", default)
}

pub fn stateful_wasm_path() -> PathBuf {
    let default = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../workers/stateful-wasm/target/wasm32-unknown-unknown/release/stateful_wasm.wasm");
    bin_path("VIRTUOSO_STATEFUL_WASM", default)
}


pub fn thrash_wasm_path() -> PathBuf {
    let default = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../workers/thrash-wasm/target/wasm32-unknown-unknown/release/thrash_wasm.wasm");
    bin_path("VIRTUOSO_THRASH_WASM", default)
}

pub async fn free_port() -> u16 {
    TcpListener::bind("127.0.0.1:0").await.unwrap().local_addr().unwrap().port()
}

pub fn spawn_warden(port: u16, dev_no_tdx: bool) -> Guard {
    spawn_warden_with_args(port, dev_no_tdx, &[])
}

pub fn spawn_warden_with_args(port: u16, dev_no_tdx: bool, extra_args: &[&str]) -> Guard {
    let mut cmd = Command::new(warden_bin());
    cmd.args([
        "serve",
        "--listen", &format!("127.0.0.1:{}", port),
        "--executor", exec_bin().to_str().unwrap(),
    ]);
    if let Ok(v) = std::env::var("VIRTUOSO_MINIJAIL") { cmd.args(["--minijail", &v]); }
    if let Ok(v) = std::env::var("VIRTUOSO_EMPTY_ROOT") { cmd.args(["--empty-root", &v]); }
    if let Ok(v) = std::env::var("VIRTUOSO_EXEC_USER") { cmd.args(["--exec-user", &v]); }
    if dev_no_tdx { cmd.arg("--dev-no-tdx"); }
    cmd.args(extra_args);
    cmd.stdout(Stdio::null()).stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn virtuoso-warden");
    let stderr = child.stderr.take().unwrap();
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut log = String::new();
        for line in BufReader::new(stderr).lines().map_while(Result::ok) {
            let ready = line.contains("Listening on wss://");
            log.push_str(&line);
            log.push('\n');
            if ready {
                let _ = tx.send(Ok(()));
                return;
            }
        }
        let _ = tx.send(Err(log));
    });
    match rx.recv_timeout(Duration::from_secs(5)) {
        Ok(Ok(())) => Guard(child),
        Ok(Err(log)) => panic!("warden exited before listening:\n{}", log),
        Err(_) => {
            let _ = child.kill();
            panic!("warden did not start listening within 5s");
        }
    }
}

pub fn insecure_connector(slot: Arc<Mutex<Option<Vec<u8>>>>) -> tokio_tungstenite::Connector {
    #[allow(deprecated)]
    let _ = rustls::crypto::ring::default_provider().install_default();
    let config = rustls::ClientConfig::builder()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(CertCapture(slot)))
        .with_no_client_auth();
    tokio_tungstenite::Connector::Rustls(Arc::new(config))
}

pub async fn ws_connect(url: &str) -> (
    tokio_tungstenite::WebSocketStream<impl AsyncRead + AsyncWrite + Unpin>,
    Vec<u8>,
) {
    let slot = Arc::new(Mutex::new(None));
    let (ws, _) = tokio_tungstenite::connect_async_tls_with_config(
        url, None, false, Some(insecure_connector(slot.clone())),
    )
    .await
    .expect("ws connect");
    let cert_der = slot.lock().unwrap().clone().expect("server cert captured");
    (ws, cert_der)
}

pub async fn ws_exchange(
    ws: &mut tokio_tungstenite::WebSocketStream<impl AsyncRead + AsyncWrite + Unpin>,
    msg: Vec<u8>,
) -> (u8, Vec<u8>) {
    ws.send(Message::Binary(msg.into())).await.unwrap();
    loop {
        let frame = tokio::time::timeout(Duration::from_secs(35), ws.next())
            .await
            .expect("ws response timeout")
            .expect("ws stream ended")
            .expect("ws recv error");
        if let Message::Binary(d) = frame {
            assert!(!d.is_empty(), "empty binary frame");
            return (d[0], d[1..].to_vec());
        }
    }
}

pub fn assert_no_executors() {
    let out = Command::new("pgrep").args(["-x", "virtuoso-exec-wasmi"]).output().expect("pgrep");
    assert!(out.stdout.is_empty(), "lingering virtuoso-exec-wasmi: {}", String::from_utf8_lossy(&out.stdout));
}

fn push_sec(out: &mut Vec<u8>, id: u8, body: &[u8]) {
    out.push(id);
    let mut n = body.len();
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        out.push(if n == 0 { b } else { b | 0x80 });
        if n == 0 { break; }
    }
    out.extend_from_slice(body);
}

fn push_export(out: &mut Vec<u8>, name: &str, kind: u8, idx: u8) {
    out.push(name.len() as u8);
    out.extend_from_slice(name.as_bytes());
    out.push(kind);
    out.push(idx);
}

pub fn wasm_with_import() -> Vec<u8> {
    let mut m = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    push_sec(&mut m, 1, &[1, 0x60, 0, 0]);
    push_sec(&mut m, 2, &[1, 3, b'e', b'n', b'v', 1, b'f', 0, 0]);
    push_sec(&mut m, 5, &[1, 0, 1]);
    let mut exp = vec![1];
    push_export(&mut exp, "memory", 2, 0);
    push_sec(&mut m, 7, &exp);
    m
}

pub fn wasm_with_start() -> Vec<u8> {
    let mut m = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    push_sec(&mut m, 1, &[1, 0x60, 0, 0]);
    push_sec(&mut m, 3, &[1, 0]);
    push_sec(&mut m, 5, &[1, 0, 1]);
    let mut exp = vec![1];
    push_export(&mut exp, "memory", 2, 0);
    push_sec(&mut m, 7, &exp);
    push_sec(&mut m, 8, &[0]);
    push_sec(&mut m, 10, &[1, 2, 0, 0x0b]);
    m
}

pub fn wasm_infinite_loop() -> Vec<u8> {
    let mut m = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    push_sec(&mut m, 1, &[
        4,
        0x60, 0, 1, 0x7f,
        0x60, 1, 0x7f, 1, 0x7f,
        0x60, 2, 0x7f, 0x7f, 1, 0x7e,
        0x60, 2, 0x7f, 0x7f, 0,
    ]);
    push_sec(&mut m, 3, &[5, 0, 0, 1, 2, 3]);
    push_sec(&mut m, 5, &[1, 0, 1]);
    let mut exp = vec![6];
    push_export(&mut exp, "memory", 2, 0);
    push_export(&mut exp, "virtuoso_abi_version", 0, 0);
    push_export(&mut exp, "virtuoso_init", 0, 1);
    push_export(&mut exp, "virtuoso_alloc", 0, 2);
    push_export(&mut exp, "virtuoso_react", 0, 3);
    push_export(&mut exp, "virtuoso_dealloc", 0, 4);
    push_sec(&mut m, 7, &exp);
    push_sec(&mut m, 10, &[
        5,
        4, 0, 0x41, 1, 0x0b,
        4, 0, 0x41, 0, 0x0b,
        4, 0, 0x41, 16, 0x0b,
        9, 0, 0x03, 0x40, 0x0c, 0, 0x0b, 0x42, 0, 0x0b,
        2, 0, 0x0b,
    ]);
    m
}

#[derive(Debug)]
struct CertCapture(Arc<Mutex<Option<Vec<u8>>>>);

impl rustls::client::danger::ServerCertVerifier for CertCapture {
    fn verify_server_cert(
        &self, cert: &rustls::pki_types::CertificateDer, _: &[rustls::pki_types::CertificateDer],
        _: &rustls::pki_types::ServerName, _: &[u8], _: rustls::pki_types::UnixTime,
    ) -> Result<rustls::client::danger::ServerCertVerified, rustls::Error> {
        *self.0.lock().unwrap() = Some(cert.as_ref().to_vec());
        Ok(rustls::client::danger::ServerCertVerified::assertion())
    }
    fn verify_tls12_signature(&self, _: &[u8], _: &rustls::pki_types::CertificateDer, _: &rustls::DigitallySignedStruct) -> Result<rustls::client::danger::HandshakeSignatureValid, rustls::Error> {
        Ok(rustls::client::danger::HandshakeSignatureValid::assertion())
    }
    fn verify_tls13_signature(&self, _: &[u8], _: &rustls::pki_types::CertificateDer, _: &rustls::DigitallySignedStruct) -> Result<rustls::client::danger::HandshakeSignatureValid, rustls::Error> {
        Ok(rustls::client::danger::HandshakeSignatureValid::assertion())
    }
    fn supported_verify_schemes(&self) -> Vec<rustls::SignatureScheme> {
        vec![
            rustls::SignatureScheme::ECDSA_NISTP256_SHA256,
            rustls::SignatureScheme::ECDSA_NISTP384_SHA384,
            rustls::SignatureScheme::RSA_PSS_SHA256,
            rustls::SignatureScheme::RSA_PSS_SHA384,
            rustls::SignatureScheme::RSA_PSS_SHA512,
            rustls::SignatureScheme::ED25519,
        ]
    }
}
