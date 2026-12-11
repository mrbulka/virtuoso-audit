use ring::digest::{digest, SHA256};

pub struct DeploymentConfig<'a> {
    pub num_cores: u32,
    pub max_sessions: u32,
    pub max_state_bytes: u32,
    pub max_turn_fuel: u64,
    pub max_infer_tokens: u64,
    pub open_base_ms: u64,
    pub turn_base_ms: u64,
    pub max_allowed_endpoint_id: u32,
    pub max_allowed_model_id: u32,
    pub provider_pubkeys: &'a [[u8; 32]],
    pub voucher_issuer_pubkeys: &'a [[u8; 32]],
}

pub fn compute_config_digest(cfg: &DeploymentConfig<'_>) -> [u8; 32] {
    let mut buf = Vec::with_capacity(256);
    buf.extend_from_slice(&cfg.num_cores.to_le_bytes());
    buf.extend_from_slice(&cfg.max_sessions.to_le_bytes());
    buf.extend_from_slice(&cfg.max_state_bytes.to_le_bytes());
    buf.extend_from_slice(&cfg.max_turn_fuel.to_le_bytes());
    buf.extend_from_slice(&cfg.max_infer_tokens.to_le_bytes());
    buf.extend_from_slice(&cfg.open_base_ms.to_le_bytes());
    buf.extend_from_slice(&cfg.turn_base_ms.to_le_bytes());
    buf.extend_from_slice(&cfg.max_allowed_endpoint_id.to_le_bytes());
    buf.extend_from_slice(&cfg.max_allowed_model_id.to_le_bytes());
    buf.extend_from_slice(&(cfg.provider_pubkeys.len() as u32).to_le_bytes());
    for pk in cfg.provider_pubkeys {
        buf.extend_from_slice(pk);
    }
    buf.extend_from_slice(&(cfg.voucher_issuer_pubkeys.len() as u32).to_le_bytes());
    for pk in cfg.voucher_issuer_pubkeys {
        buf.extend_from_slice(pk);
    }
    let d = digest(&SHA256, &buf);
    d.as_ref().try_into().unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digest_deterministic() {
        let cfg = DeploymentConfig {
            num_cores: 4,
            max_sessions: 64,
            max_state_bytes: 65536,
            max_turn_fuel: 100_000_000,
            max_infer_tokens: 1_000_000,
            open_base_ms: 10,
            turn_base_ms: 20,
            max_allowed_endpoint_id: 4,
            max_allowed_model_id: 4,
            provider_pubkeys: &[],
            voucher_issuer_pubkeys: &[],
        };
        let d1 = compute_config_digest(&cfg);
        let d2 = compute_config_digest(&cfg);
        assert_eq!(d1, d2);
        assert_ne!(d1, [0u8; 32]);
    }

    #[test]
    fn digest_changes_with_config() {
        let base = DeploymentConfig {
            num_cores: 1,
            max_sessions: 1,
            max_state_bytes: 1,
            max_turn_fuel: 1,
            max_infer_tokens: 1,
            open_base_ms: 1,
            turn_base_ms: 1,
            max_allowed_endpoint_id: 1,
            max_allowed_model_id: 1,
            provider_pubkeys: &[],
            voucher_issuer_pubkeys: &[],
        };
        let changed = DeploymentConfig { num_cores: 2, ..base };
        assert_ne!(compute_config_digest(&base), compute_config_digest(&changed));
    }
}
