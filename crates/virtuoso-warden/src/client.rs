use futures_util::{SinkExt, StreamExt};
use tokio::io::{AsyncRead, AsyncWrite};
use tokio_tungstenite::tungstenite::Message;
use virtuoso_proto as proto;

pub async fn run(url: String, wasm_path: String, input: String, insecure: bool) {
    let wasm = std::fs::read(&wasm_path).expect("read wasm");

    let connector = if insecure {
        Some(build_insecure_connector())
    } else {
        None
    };

    let (mut ws, _) = match connector {
        Some(c) => tokio_tungstenite::connect_async_tls_with_config(&url, None, false, Some(c)).await,
        None => tokio_tungstenite::connect_async(&url).await,
    }.expect("connect failed");

    ws.send(Message::Binary(vec![proto::MSG_GET_QUOTE].into())).await.unwrap();
    let quote = recv_expect(&mut ws, proto::MSG_QUOTE_RESP).await;
    eprintln!("Quote bytes: {}", quote.len());

    let mut load_msg = vec![proto::MSG_LOAD_WORKER];
    load_msg.extend_from_slice(&wasm);
    ws.send(Message::Binary(load_msg.into())).await.unwrap();
    recv_expect(&mut ws, proto::MSG_WORKER_READY).await;
    eprintln!("Worker ready");

    let mut req = vec![proto::MSG_REQUEST];
    req.extend_from_slice(input.as_bytes());
    ws.send(Message::Binary(req.into())).await.unwrap();
    let reply = recv_expect(&mut ws, proto::MSG_REPLY).await;
    eprintln!("Reply: {}", String::from_utf8_lossy(&reply));

    ws.close(None).await.ok();
}

async fn recv_expect<S: AsyncRead + AsyncWrite + Unpin>(
    ws: &mut tokio_tungstenite::WebSocketStream<S>,
    expected_tag: u8,
) -> Vec<u8> {
    loop {
        match ws.next().await {
            Some(Ok(Message::Binary(data))) => {
                if data.is_empty() {
                    panic!("empty message");
                }
                let tag = data[0];
                let payload = data[1..].to_vec();
                if tag == proto::MSG_ERROR {
                    panic!("server error: {}", String::from_utf8_lossy(&payload));
                }
                assert_eq!(tag, expected_tag, "unexpected tag {}", tag);
                return payload;
            }
            Some(Ok(Message::Close(_))) => panic!("server closed connection"),
            Some(Ok(_)) => continue,
            Some(Err(e)) => panic!("ws error: {}", e),
            None => panic!("connection ended"),
        }
    }
}

fn build_insecure_connector() -> tokio_tungstenite::Connector {
    let mut config = rustls::ClientConfig::builder()
        .dangerous()
        .with_custom_certificate_verifier(std::sync::Arc::new(AcceptAll))
        .with_no_client_auth();
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    tokio_tungstenite::Connector::Rustls(std::sync::Arc::new(config))
}

#[derive(Debug)]
struct AcceptAll;

impl rustls::client::danger::ServerCertVerifier for AcceptAll {
    fn verify_server_cert(
        &self, _: &rustls::pki_types::CertificateDer, _: &[rustls::pki_types::CertificateDer],
        _: &rustls::pki_types::ServerName, _: &[u8], _: rustls::pki_types::UnixTime,
    ) -> Result<rustls::client::danger::ServerCertVerified, rustls::Error> {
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
