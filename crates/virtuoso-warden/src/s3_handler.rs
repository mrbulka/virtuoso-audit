use std::sync::Mutex;
use std::time::{SystemTime, UNIX_EPOCH};
use virtuoso_admission::nonce_table::SpentNonceTable;
use virtuoso_admission::provider::ProviderRegistry;
use virtuoso_admission::voucher::{verify_voucher, SignedVoucher, VoucherError, SIGNED_VOUCHER_SIZE};
use virtuoso_platform_tdx::{DevMockAttestor, PlatformAttestor, TdxConfigfsAttestor};
use virtuoso_policy::{Digest, PolicyConfig, PolicyEvent};
use virtuoso_proto as proto;
use virtuoso_transport::digest::{compute_config_digest, DeploymentConfig};
use virtuoso_transport::e2e::{E2eChannel, ServerE2eState};
use virtuoso_transport::envelope::{envelope_digest, open_envelope, EnvelopeError};
use zeroize::Zeroize;

use crate::policy_actor::ActorHandle;

const MAX_ENVELOPE_SIZE: usize = 8 * 1024 * 1024 + 128;

pub struct Stage3State {
    pub e2e: ServerE2eState,
    pub s3_quote: Vec<u8>,
    pub providers: Mutex<ProviderRegistry>,
    pub voucher_issuers: Vec<[u8; 32]>,
    pub spent_nonces: Mutex<SpentNonceTable>,
    pub require_e2e: bool,
    pub max_memory_mb: u32,
    pub max_turn_fuel: u64,
}

impl Stage3State {
    pub fn init(
        policy: &PolicyConfig,
        dev_no_tdx: bool,
        require_e2e: bool,
        provider_keys: Vec<(u64, [u8; 32])>,
        voucher_issuers: Vec<[u8; 32]>,
    ) -> Self {
        let providers = ProviderRegistry::new(provider_keys);
        let provider_pks = providers.pubkey_list();
        let config_digest = compute_config_digest(&DeploymentConfig {
            num_cores: policy.num_cores,
            max_sessions: policy.max_sessions,
            max_state_bytes: policy.max_state_bytes,
            max_turn_fuel: policy.max_turn_fuel,
            max_infer_tokens: policy.max_infer_tokens,
            open_base_ms: policy.open_base_ms,
            turn_base_ms: policy.turn_base_ms,
            max_allowed_endpoint_id: policy.max_allowed_endpoint_id,
            max_allowed_model_id: policy.max_allowed_model_id,
            provider_pubkeys: &provider_pks,
            voucher_issuer_pubkeys: &voucher_issuers,
        });
        let (e2e, _) = ServerE2eState::new(config_digest).expect("e2e init");
        let mut rd = [0u8; 64];
        rd[..32].copy_from_slice(&e2e.key_hash());
        rd[32..64].copy_from_slice(&config_digest);
        let s3_quote = if dev_no_tdx {
            DevMockAttestor.fetch_quote(&rd).expect("mock quote")
        } else {
            TdxConfigfsAttestor.fetch_quote(&rd).expect("TDX s3 quote failed")
        };
        Self {
            e2e,
            s3_quote,
            providers: Mutex::new(providers),
            voucher_issuers,
            spent_nonces: Mutex::new(SpentNonceTable::new()),
            require_e2e,
            max_memory_mb: policy.max_total_ram_mb.min(u32::MAX as u64) as u32,
            max_turn_fuel: policy.max_turn_fuel,
        }
    }

    pub fn quote_s3_frame(&self) -> Vec<u8> {
        let ek = self.e2e.mlkem_ek();
        let mut resp = Vec::with_capacity(1 + 64 + ek.len() + self.s3_quote.len());
        resp.push(proto::MSG_QUOTE_S3_RESP);
        resp.extend_from_slice(&self.e2e.warden_pubkey());
        resp.extend_from_slice(&self.e2e.config_digest());
        resp.extend_from_slice(ek);
        resp.extend_from_slice(&self.s3_quote);
        resp
    }

    pub fn handshake(&self, payload: &[u8]) -> Result<(E2eChannel, Vec<u8>), &'static str> {
        let (chan, confirm) = self.e2e.complete_handshake(payload).map_err(|_| "e2e handshake failed")?;
        let mut ack = Vec::with_capacity(1 + confirm.len());
        ack.push(proto::MSG_E2E_ACK);
        ack.extend_from_slice(&confirm);
        Ok((chan, ack))
    }

    pub async fn handle_deploy_sealed(
        &self,
        conn_id: u64,
        payload: &[u8],
        cfg: &crate::server::Config,
        actor: &ActorHandle,
    ) -> Result<(), &'static str> {
        if payload.len() < 120 || payload.len() - 120 > MAX_ENVELOPE_SIZE {
            return Err("bad sealed deploy");
        }
        let provider_id = u64::from_le_bytes(payload[0..8].try_into().unwrap());
        let mut env_key: [u8; 32] = payload[8..40].try_into().unwrap();
        let deploy_nonce: [u8; 16] = payload[40..56].try_into().unwrap();
        let sig: [u8; 64] = payload[56..120].try_into().unwrap();
        let envelope = &payload[120..];
        let env_dig = envelope_digest(envelope);
        let auth_ok = self.providers.lock().unwrap().verify_deploy(provider_id, &env_dig, &deploy_nonce, &sig);
        if !auth_ok {
            env_key.zeroize();
            return Err("unauthorized provider");
        }
        let (hdr, mut wasm) = open_envelope(&mut env_key, envelope, self.max_memory_mb, self.max_turn_fuel)
            .map_err(|e| match e {
                EnvelopeError::CeilingViolation => "envelope ceiling exceeded",
                EnvelopeError::Crypto => "envelope decrypt failed",
                _ => "bad envelope",
            })?;
        if cfg.validate_on_deploy {
            if let Err(e) = crate::validator::validate_wasm_oneshot(&wasm, cfg).await {
                wasm.zeroize();
                return Err(e);
            }
        }
        actor.deploy_worker(
            conn_id,
            provider_id,
            bytes_to_digest(&env_dig),
            wasm.len() as u64,
            hdr.max_memory_mb as u64,
            hdr.max_turn_fuel,
            wasm,
        ).await;
        Ok(())
    }

    pub async fn handle_open_voucher(
        &self,
        conn_id: u64,
        payload: &[u8],
        actor: &ActorHandle,
    ) -> Result<(), &'static str> {
        if payload.len() != 68 + SIGNED_VOUCHER_SIZE {
            return Err("bad voucher open");
        }
        let provider_id = u64::from_le_bytes(payload[0..8].try_into().unwrap());
        let dig_bytes: [u8; 32] = payload[8..40].try_into().unwrap();
        let requested_core = u32::from_le_bytes(payload[40..44].try_into().unwrap());
        let requested_rate = u64::from_le_bytes(payload[44..52].try_into().unwrap());
        let requested_ram_mb = u64::from_le_bytes(payload[52..60].try_into().unwrap());
        let requested_tokens = u64::from_le_bytes(payload[60..68].try_into().unwrap());
        let Some(sv) = SignedVoucher::decode(&payload[68..]) else {
            return Err("bad voucher encoding");
        };
        let now_sec = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
        verify_voucher(
            &sv, &self.voucher_issuers, now_sec, &dig_bytes,
            requested_ram_mb, requested_rate, requested_tokens,
        ).map_err(|e| match e {
            VoucherError::InvalidSig => "invalid voucher signature",
            VoucherError::Expired => "voucher expired",
            VoucherError::DigestMismatch => "voucher digest mismatch",
            VoucherError::QuotaExceeded => "voucher quota exceeded",
        })?;
        let fresh = self.spent_nonces.lock().unwrap().try_consume(&sv.body.nonce, sv.body.expires_at, now_sec);
        if !fresh {
            return Err("voucher replayed");
        }
        actor.open_session_with_ttl(conn_id, PolicyEvent::OpenSession {
            conn_id,
            provider_id,
            digest: bytes_to_digest(&dig_bytes),
            requested_core,
            requested_rate,
            requested_ram_mb,
            requested_tokens,
            now_ms: actor.now_ms(),
        }, sv.body.max_session_secs).await;
        Ok(())
    }
}

pub fn bytes_to_digest(b: &[u8; 32]) -> Digest {
    Digest {
        w0: u64::from_le_bytes(b[0..8].try_into().unwrap()),
        w1: u64::from_le_bytes(b[8..16].try_into().unwrap()),
        w2: u64::from_le_bytes(b[16..24].try_into().unwrap()),
        w3: u64::from_le_bytes(b[24..32].try_into().unwrap()),
    }
}

pub fn build_tls_acceptor() -> (tokio_rustls::TlsAcceptor, Vec<u8>) {
    let cert = rcgen::generate_simple_self_signed(vec!["localhost".into()]).unwrap();
    let cert_der = cert.cert.der().to_vec();
    let certs = rustls_pemfile::certs(&mut cert.cert.pem().as_bytes()).collect::<Result<Vec<_>, _>>().unwrap();
    let key = rustls_pemfile::private_key(&mut cert.key_pair.serialize_pem().as_bytes()).unwrap().unwrap();
    let config = rustls::ServerConfig::builder().with_no_client_auth().with_single_cert(certs, key).unwrap();
    (tokio_rustls::TlsAcceptor::from(std::sync::Arc::new(config)), cert_der)
}
