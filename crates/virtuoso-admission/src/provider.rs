use crate::keys::verify_ed25519;

const DEPLOY_DOMAIN: &[u8] = b"virtuoso-deploy-v1";

pub struct ProviderRegistry {
    pubkeys: Vec<(u64, [u8; 32])>,
    deploy_nonces: Vec<[u8; 16]>,
    max_nonces: usize,
}

impl ProviderRegistry {
    pub fn new(pubkeys: Vec<(u64, [u8; 32])>) -> Self {
        Self { pubkeys, deploy_nonces: Vec::new(), max_nonces: 65536 }
    }

    pub fn get_pubkey(&self, provider_id: u64) -> Option<&[u8; 32]> {
        self.pubkeys.iter().find(|(id, _)| *id == provider_id).map(|(_, pk)| pk)
    }

    pub fn pubkey_list(&self) -> Vec<[u8; 32]> {
        self.pubkeys.iter().map(|(_, pk)| *pk).collect()
    }

    pub fn verify_deploy(
        &mut self,
        provider_id: u64,
        envelope_digest: &[u8; 32],
        deploy_nonce: &[u8; 16],
        sig: &[u8; 64],
    ) -> bool {
        let Some(pk) = self.get_pubkey(provider_id).copied() else {
            return false;
        };
        if self.deploy_nonces.contains(deploy_nonce) || self.deploy_nonces.len() >= self.max_nonces {
            return false;
        }
        let mut msg = Vec::with_capacity(DEPLOY_DOMAIN.len() + 8 + 32 + 16);
        msg.extend_from_slice(DEPLOY_DOMAIN);
        msg.extend_from_slice(&provider_id.to_le_bytes());
        msg.extend_from_slice(envelope_digest);
        msg.extend_from_slice(deploy_nonce);
        if !verify_ed25519(&pk, &msg, sig) {
            return false;
        }
        self.deploy_nonces.push(*deploy_nonce);
        true
    }
}

pub fn sign_deploy(
    pkcs8_der: &[u8],
    provider_id: u64,
    envelope_digest: &[u8; 32],
    deploy_nonce: &[u8; 16],
) -> [u8; 64] {
    let mut msg = Vec::with_capacity(DEPLOY_DOMAIN.len() + 8 + 32 + 16);
    msg.extend_from_slice(DEPLOY_DOMAIN);
    msg.extend_from_slice(&provider_id.to_le_bytes());
    msg.extend_from_slice(envelope_digest);
    msg.extend_from_slice(deploy_nonce);
    crate::keys::sign_ed25519(pkcs8_der, &msg)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::generate_ed25519_keypair;

    #[test]
    fn valid_deploy_auth_accepted() {
        let (pkcs8, pubkey) = generate_ed25519_keypair();
        let mut reg = ProviderRegistry::new(vec![(42, pubkey)]);
        let digest = [0x11u8; 32];
        let nonce = [0x22u8; 16];
        let sig = sign_deploy(&pkcs8, 42, &digest, &nonce);
        assert!(reg.verify_deploy(42, &digest, &nonce, &sig));
    }

    #[test]
    fn replay_nonce_rejected() {
        let (pkcs8, pubkey) = generate_ed25519_keypair();
        let mut reg = ProviderRegistry::new(vec![(1, pubkey)]);
        let digest = [0xAAu8; 32];
        let nonce = [0xBBu8; 16];
        let sig = sign_deploy(&pkcs8, 1, &digest, &nonce);
        assert!(reg.verify_deploy(1, &digest, &nonce, &sig));
        assert!(!reg.verify_deploy(1, &digest, &nonce, &sig));
    }

    #[test]
    fn wrong_provider_rejected() {
        let (pkcs8, pubkey) = generate_ed25519_keypair();
        let mut reg = ProviderRegistry::new(vec![(10, pubkey)]);
        let digest = [0x01u8; 32];
        let nonce = [0x02u8; 16];
        let sig = sign_deploy(&pkcs8, 10, &digest, &nonce);
        assert!(!reg.verify_deploy(99, &digest, &nonce, &sig));
    }
}
