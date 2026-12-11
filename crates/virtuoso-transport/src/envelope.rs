use ring::{
    aead::{self, BoundKey, Nonce, NonceSequence, UnboundKey},
    digest::{digest, SHA256},
};
use zeroize::Zeroize;

pub const VWRK_MAGIC: &[u8; 4] = b"VWRK";
pub const VWRK_ENVELOPE_VER: u16 = 1;
pub const VWRK_ABI_VER: u16 = 1;
pub const VWRK_ENGINE_WASMI: u8 = 1;
pub const HEADER_SIZE: usize = 38;

#[derive(Debug, PartialEq, Eq)]
pub enum EnvelopeError {
    BadMagic,
    BadHeader,
    SizeMismatch,
    Crypto,
    CeilingViolation,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VwrkHeader {
    pub envelope_ver: u16,
    pub abi_ver: u16,
    pub engine_profile: u8,
    pub flags: u8,
    pub max_memory_mb: u32,
    pub max_turn_fuel: u64,
    pub nonce: [u8; 12],
    pub ciphertext_len: u32,
}

struct FixedNonce(Option<[u8; 12]>);

impl NonceSequence for FixedNonce {
    fn advance(&mut self) -> Result<Nonce, ring::error::Unspecified> {
        let n = self.0.take().ok_or(ring::error::Unspecified)?;
        Nonce::try_assume_unique_for_key(&n)
    }
}

pub fn seal_envelope(
    key: &[u8; 32],
    nonce: [u8; 12],
    max_memory_mb: u32,
    max_turn_fuel: u64,
    wasm: &[u8],
) -> Vec<u8> {
    let header = build_header_bytes(max_memory_mb, max_turn_fuel, &nonce, wasm.len() as u32);
    let unbound = UnboundKey::new(&aead::CHACHA20_POLY1305, key).expect("key");
    let mut sealing = aead::SealingKey::new(unbound, FixedNonce(Some(nonce)));
    let mut body = wasm.to_vec();
    let tag = sealing
        .seal_in_place_separate_tag(aead::Aad::from(&header), &mut body)
        .expect("seal");
    let mut out = header;
    out.extend_from_slice(&body);
    out.extend_from_slice(tag.as_ref());
    out
}

pub fn open_envelope(
    key: &mut [u8; 32],
    envelope: &[u8],
    policy_max_memory_mb: u32,
    policy_max_turn_fuel: u64,
) -> Result<(VwrkHeader, Vec<u8>), EnvelopeError> {
    if envelope.len() < HEADER_SIZE + 16 {
        key.zeroize();
        return Err(EnvelopeError::BadHeader);
    }
    let hdr = match parse_header(&envelope[..HEADER_SIZE]) {
        Ok(h) => h,
        Err(e) => {
            key.zeroize();
            return Err(e);
        }
    };
    if hdr.ciphertext_len as usize + 16 != envelope.len() - HEADER_SIZE {
        key.zeroize();
        return Err(EnvelopeError::SizeMismatch);
    }
    if hdr.max_memory_mb > policy_max_memory_mb || hdr.max_turn_fuel > policy_max_turn_fuel {
        key.zeroize();
        return Err(EnvelopeError::CeilingViolation);
    }

    let unbound = UnboundKey::new(&aead::CHACHA20_POLY1305, key)
        .map_err(|_| { key.zeroize(); EnvelopeError::Crypto })?;
    key.zeroize();

    let mut opening = aead::OpeningKey::new(unbound, FixedNonce(Some(hdr.nonce)));
    let mut body = envelope[HEADER_SIZE..].to_vec();
    let plain = opening
        .open_in_place(aead::Aad::from(&envelope[..HEADER_SIZE]), &mut body)
        .map_err(|_| EnvelopeError::Crypto)?;
    Ok((hdr, plain.to_vec()))
}

pub fn envelope_digest(envelope: &[u8]) -> [u8; 32] {
    digest(&SHA256, envelope).as_ref().try_into().unwrap()
}

fn build_header_bytes(max_memory_mb: u32, max_turn_fuel: u64, nonce: &[u8; 12], ciphertext_len: u32) -> Vec<u8> {
    let mut h = Vec::with_capacity(HEADER_SIZE);
    h.extend_from_slice(VWRK_MAGIC);
    h.extend_from_slice(&VWRK_ENVELOPE_VER.to_le_bytes());
    h.extend_from_slice(&VWRK_ABI_VER.to_le_bytes());
    h.push(VWRK_ENGINE_WASMI);
    h.push(0);
    h.extend_from_slice(&max_memory_mb.to_le_bytes());
    h.extend_from_slice(&max_turn_fuel.to_le_bytes());
    h.extend_from_slice(nonce);
    h.extend_from_slice(&ciphertext_len.to_le_bytes());
    h
}

fn parse_header(h: &[u8]) -> Result<VwrkHeader, EnvelopeError> {
    if h.len() < HEADER_SIZE {
        return Err(EnvelopeError::BadHeader);
    }
    if &h[..4] != VWRK_MAGIC {
        return Err(EnvelopeError::BadMagic);
    }
    let envelope_ver = u16::from_le_bytes(h[4..6].try_into().unwrap());
    let abi_ver = u16::from_le_bytes(h[6..8].try_into().unwrap());
    let engine_profile = h[8];
    let flags = h[9];
    if envelope_ver != VWRK_ENVELOPE_VER || abi_ver != VWRK_ABI_VER || engine_profile != VWRK_ENGINE_WASMI || flags != 0 {
        return Err(EnvelopeError::BadHeader);
    }
    let max_memory_mb = u32::from_le_bytes(h[10..14].try_into().unwrap());
    let max_turn_fuel = u64::from_le_bytes(h[14..22].try_into().unwrap());
    let nonce: [u8; 12] = h[22..34].try_into().unwrap();
    let ciphertext_len = u32::from_le_bytes(h[34..38].try_into().unwrap());
    Ok(VwrkHeader { envelope_ver, abi_ver, engine_profile, flags, max_memory_mb, max_turn_fuel, nonce, ciphertext_len })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seal_open_round_trip() {
        let key = [0x77u8; 32];
        let nonce = [0x11u8; 12];
        let wasm = b"fake wasm bytes";
        let envelope = seal_envelope(&key, nonce, 128, 1_000_000, wasm);
        let mut key2 = key;
        let (hdr, plain) = open_envelope(&mut key2, &envelope, 256, 2_000_000).unwrap();
        assert_eq!(hdr.max_memory_mb, 128);
        assert_eq!(plain, wasm);
        assert_eq!(key2, [0u8; 32]);
    }

    #[test]
    fn ceiling_violation_rejected() {
        let key = [0x01u8; 32];
        let nonce = [0x02u8; 12];
        let envelope = seal_envelope(&key, nonce, 512, 1_000_000, b"wasm");
        let mut key2 = key;
        let res = open_envelope(&mut key2, &envelope, 128, 1_000_000);
        assert_eq!(res, Err(EnvelopeError::CeilingViolation));
    }

    #[test]
    fn tampered_envelope_rejected() {
        let key = [0xAAu8; 32];
        let nonce = [0xBBu8; 12];
        let mut envelope = seal_envelope(&key, nonce, 64, 500_000, b"data");
        let last = envelope.len() - 1;
        envelope[last] ^= 0xFF;
        let mut key2 = key;
        let res = open_envelope(&mut key2, &envelope, 128, 1_000_000);
        assert_eq!(res, Err(EnvelopeError::Crypto));
    }
}
