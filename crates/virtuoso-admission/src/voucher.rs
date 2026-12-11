use crate::keys::verify_ed25519;

pub const VOUCHER_VERSION: u8 = 1;
const VOUCHER_DOMAIN: &[u8] = b"virtuoso-voucher-v1";

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VoucherBody {
    pub version: u8,
    pub tier: u8,
    pub max_ram_mb: u64,
    pub fuel_rate: u64,
    pub infer_tokens: u64,
    pub max_session_secs: u32,
    pub expires_at: u64,
    pub allowed_digest: [u8; 32],
    pub nonce: [u8; 16],
}

pub const VOUCHER_BODY_SIZE: usize = 89;

impl VoucherBody {
    pub fn encode(&self) -> [u8; VOUCHER_BODY_SIZE] {
        let mut b = [0u8; VOUCHER_BODY_SIZE];
        b[0] = self.version;
        b[1] = self.tier;
        b[2..10].copy_from_slice(&self.max_ram_mb.to_le_bytes());
        b[10..18].copy_from_slice(&self.fuel_rate.to_le_bytes());
        b[18..26].copy_from_slice(&self.infer_tokens.to_le_bytes());
        b[26..30].copy_from_slice(&self.max_session_secs.to_le_bytes());
        b[30..38].copy_from_slice(&self.expires_at.to_le_bytes());
        b[38..70].copy_from_slice(&self.allowed_digest);
        b[70..86].copy_from_slice(&self.nonce);
        b[86..89].copy_from_slice(&[0u8; 3]);
        b
    }

    pub fn decode(b: &[u8]) -> Option<Self> {
        if b.len() < VOUCHER_BODY_SIZE {
            return None;
        }
        Some(Self {
            version: b[0],
            tier: b[1],
            max_ram_mb: u64::from_le_bytes(b[2..10].try_into().ok()?),
            fuel_rate: u64::from_le_bytes(b[10..18].try_into().ok()?),
            infer_tokens: u64::from_le_bytes(b[18..26].try_into().ok()?),
            max_session_secs: u32::from_le_bytes(b[26..30].try_into().ok()?),
            expires_at: u64::from_le_bytes(b[30..38].try_into().ok()?),
            allowed_digest: b[38..70].try_into().ok()?,
            nonce: b[70..86].try_into().ok()?,
        })
    }
}

pub struct SignedVoucher {
    pub body: VoucherBody,
    pub sig: [u8; 64],
}

pub const SIGNED_VOUCHER_SIZE: usize = VOUCHER_BODY_SIZE + 64;

impl SignedVoucher {
    pub fn encode(&self) -> [u8; SIGNED_VOUCHER_SIZE] {
        let mut out = [0u8; SIGNED_VOUCHER_SIZE];
        out[..VOUCHER_BODY_SIZE].copy_from_slice(&self.body.encode());
        out[VOUCHER_BODY_SIZE..].copy_from_slice(&self.sig);
        out
    }

    pub fn decode(b: &[u8]) -> Option<Self> {
        if b.len() < SIGNED_VOUCHER_SIZE {
            return None;
        }
        let body = VoucherBody::decode(&b[..VOUCHER_BODY_SIZE])?;
        let sig: [u8; 64] = b[VOUCHER_BODY_SIZE..SIGNED_VOUCHER_SIZE].try_into().ok()?;
        Some(Self { body, sig })
    }
}

pub fn sign_voucher(pkcs8_der: &[u8], body: &VoucherBody) -> SignedVoucher {
    let body_bytes = body.encode();
    let mut msg = Vec::with_capacity(VOUCHER_DOMAIN.len() + VOUCHER_BODY_SIZE);
    msg.extend_from_slice(VOUCHER_DOMAIN);
    msg.extend_from_slice(&body_bytes);
    let sig = crate::keys::sign_ed25519(pkcs8_der, &msg);
    SignedVoucher { body: body.clone(), sig }
}

#[derive(Debug, PartialEq, Eq)]
pub enum VoucherError {
    InvalidSig,
    Expired,
    DigestMismatch,
    QuotaExceeded,
}

pub fn verify_voucher(
    voucher: &SignedVoucher,
    issuer_pubkeys: &[[u8; 32]],
    now_unix_sec: u64,
    worker_digest: &[u8; 32],
    requested_ram_mb: u64,
    requested_rate: u64,
    requested_tokens: u64,
) -> Result<(), VoucherError> {
    let body_bytes = voucher.body.encode();
    let mut msg = Vec::with_capacity(VOUCHER_DOMAIN.len() + VOUCHER_BODY_SIZE);
    msg.extend_from_slice(VOUCHER_DOMAIN);
    msg.extend_from_slice(&body_bytes);
    let valid_sig = issuer_pubkeys.iter().any(|pk| verify_ed25519(pk, &msg, &voucher.sig));
    if !valid_sig {
        return Err(VoucherError::InvalidSig);
    }
    if now_unix_sec > voucher.body.expires_at {
        return Err(VoucherError::Expired);
    }
    let allowed = &voucher.body.allowed_digest;
    if allowed != &[0u8; 32] && allowed != worker_digest {
        return Err(VoucherError::DigestMismatch);
    }
    if requested_ram_mb > voucher.body.max_ram_mb
        || requested_rate > voucher.body.fuel_rate
        || requested_tokens > voucher.body.infer_tokens
    {
        return Err(VoucherError::QuotaExceeded);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::generate_ed25519_keypair;

    fn make_voucher() -> (Vec<u8>, [u8; 32], SignedVoucher) {
        let (pkcs8, pubkey) = generate_ed25519_keypair();
        let body = VoucherBody {
            version: 1, tier: 0, max_ram_mb: 128, fuel_rate: 1_000_000,
            infer_tokens: 4000, max_session_secs: 300, expires_at: 9_999_999_999,
            allowed_digest: [0u8; 32], nonce: [0x42u8; 16],
        };
        let sv = sign_voucher(&pkcs8, &body);
        (pkcs8, pubkey, sv)
    }

    #[test]
    fn valid_voucher_accepted() {
        let (_pkcs8, pubkey, sv) = make_voucher();
        let res = verify_voucher(&sv, &[pubkey], 0, &[0u8; 32], 128, 1_000_000, 4000);
        assert!(res.is_ok());
    }

    #[test]
    fn wrong_sig_rejected() {
        let (_pkcs8, _pubkey, mut sv) = make_voucher();
        sv.sig[0] ^= 0xFF;
        let (_, wrong_key) = generate_ed25519_keypair();
        let res = verify_voucher(&sv, &[wrong_key], 0, &[0u8; 32], 128, 1_000_000, 4000);
        assert_eq!(res, Err(VoucherError::InvalidSig));
    }

    #[test]
    fn expired_voucher_rejected() {
        let (_pkcs8, pubkey, sv) = make_voucher();
        let res = verify_voucher(&sv, &[pubkey], 10_000_000_000, &[0u8; 32], 64, 500_000, 1000);
        assert_eq!(res, Err(VoucherError::Expired));
    }

    #[test]
    fn quota_exceeded_rejected() {
        let (_pkcs8, pubkey, sv) = make_voucher();
        let res = verify_voucher(&sv, &[pubkey], 0, &[0u8; 32], 1024, 1_000_000, 4000);
        assert_eq!(res, Err(VoucherError::QuotaExceeded));
    }

    #[test]
    fn digest_pinned_mismatch_rejected() {
        let (pkcs8, pubkey) = generate_ed25519_keypair();
        let body = VoucherBody {
            version: 1, tier: 0, max_ram_mb: 128, fuel_rate: 1_000_000,
            infer_tokens: 1000, max_session_secs: 300, expires_at: 9_999_999_999,
            allowed_digest: [0xABu8; 32], nonce: [1u8; 16],
        };
        let sv = sign_voucher(&pkcs8, &body);
        let res = verify_voucher(&sv, &[pubkey], 0, &[0xCDu8; 32], 128, 1_000_000, 1000);
        assert_eq!(res, Err(VoucherError::DigestMismatch));
    }

    #[test]
    fn encode_decode_round_trip() {
        let body = VoucherBody {
            version: 1, tier: 2, max_ram_mb: 256, fuel_rate: 500_000,
            infer_tokens: 2000, max_session_secs: 600, expires_at: 1_234_567_890,
            allowed_digest: [0x77u8; 32], nonce: [0x88u8; 16],
        };
        let enc = body.encode();
        let dec = VoucherBody::decode(&enc).unwrap();
        assert_eq!(body, dec);
    }
}
