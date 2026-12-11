use fips203::ml_kem_768;
use fips203::traits::{Decaps, Encaps, KeyGen, SerDes};
use ring::{
    aead::{self, BoundKey, Nonce, NonceSequence, OpeningKey, SealingKey, UnboundKey},
    digest::{Context, SHA256},
    hkdf,
    hmac,
    rand::{SecureRandom, SystemRandom},
};
use x25519_dalek::{PublicKey, StaticSecret};
use zeroize::Zeroize;

pub const MSG_E2E_INIT: u8 = 0x20;
pub const MSG_E2E_ACK: u8 = 0x21;
pub const MSG_E2E_FRAME: u8 = 0x22;
pub const MLKEM768_EK_SIZE: usize = 1184;
pub const MLKEM768_CT_SIZE: usize = 1088;

const LABEL_C2S: &[u8] = b"c2s";
const LABEL_S2C: &[u8] = b"s2c";
const LABEL_CONFIRM: &[u8] = b"confirm";
const DOMAIN: &[u8] = b"virtuoso-e2e-pq-v1";
const KEY_HASH_DOMAIN: &[u8] = b"virtuoso-pq-key-v1";
const SERVER_CONFIRM_INFO: &[u8] = b"server-confirm";

#[derive(Debug)]
pub enum E2eError {
    Crypto,
    BadMac,
    Protocol,
}

struct SeqNonce(Option<u64>);

impl NonceSequence for SeqNonce {
    fn advance(&mut self) -> Result<Nonce, ring::error::Unspecified> {
        let n = self.0.ok_or(ring::error::Unspecified)?;
        self.0 = n.checked_add(1);
        let mut b = [0u8; 12];
        b[..8].copy_from_slice(&n.to_le_bytes());
        Nonce::try_assume_unique_for_key(&b)
    }
}

pub fn warden_key_hash(x25519_pub: &[u8; 32], mlkem_ek: &[u8; MLKEM768_EK_SIZE]) -> [u8; 32] {
    let mut ctx = Context::new(&SHA256);
    ctx.update(KEY_HASH_DOMAIN);
    ctx.update(x25519_pub);
    ctx.update(mlkem_ek);
    ctx.finish().as_ref().try_into().unwrap()
}

pub struct ServerE2eState {
    secret: StaticSecret,
    pubkey: [u8; 32],
    mlkem_dk: ml_kem_768::DecapsKey,
    mlkem_ek: [u8; MLKEM768_EK_SIZE],
    config_digest: [u8; 32],
}

pub struct E2eChannel {
    seal: SealingKey<SeqNonce>,
    open: OpeningKey<SeqNonce>,
}

pub struct E2eSealer(SealingKey<SeqNonce>);
pub struct E2eOpener(OpeningKey<SeqNonce>);

impl E2eSealer {
    pub fn seal(&mut self, aad: &[u8], plaintext: &mut Vec<u8>) -> Result<(), E2eError> {
        let tag = self.0.seal_in_place_separate_tag(aead::Aad::from(aad), plaintext).map_err(|_| E2eError::Crypto)?;
        plaintext.extend_from_slice(tag.as_ref());
        Ok(())
    }
}

impl E2eOpener {
    pub fn open<'a>(&mut self, aad: &[u8], ciphertext: &'a mut [u8]) -> Result<&'a [u8], E2eError> {
        self.0.open_in_place(aead::Aad::from(aad), ciphertext).map_err(|_| E2eError::BadMac).map(|s| &*s)
    }
}

fn gen_x25519_secret() -> Result<(StaticSecret, [u8; 32]), E2eError> {
    let rng = SystemRandom::new();
    let mut raw = [0u8; 32];
    rng.fill(&mut raw).map_err(|_| E2eError::Crypto)?;
    let secret = StaticSecret::from(raw);
    raw.zeroize();
    let pubkey = PublicKey::from(&secret).to_bytes();
    Ok((secret, pubkey))
}

impl ServerE2eState {
    pub fn new(config_digest: [u8; 32]) -> Result<(Self, [u8; 32]), E2eError> {
        let (secret, pubkey) = gen_x25519_secret()?;
        let rng = SystemRandom::new();
        let (mut d, mut z) = ([0u8; 32], [0u8; 32]);
        rng.fill(&mut d).map_err(|_| E2eError::Crypto)?;
        rng.fill(&mut z).map_err(|_| E2eError::Crypto)?;
        let (ek, dk) = ml_kem_768::KG::keygen_from_seed(d, z);
        d.zeroize();
        z.zeroize();
        let mlkem_ek = ek.into_bytes();
        Ok((Self { secret, pubkey, mlkem_dk: dk, mlkem_ek, config_digest }, pubkey))
    }

    pub fn warden_pubkey(&self) -> [u8; 32] { self.pubkey }
    pub fn mlkem_ek(&self) -> &[u8; MLKEM768_EK_SIZE] { &self.mlkem_ek }
    pub fn key_hash(&self) -> [u8; 32] { warden_key_hash(&self.pubkey, &self.mlkem_ek) }
    pub fn config_digest(&self) -> [u8; 32] { self.config_digest }

    pub fn complete_handshake(&self, client_hello: &[u8]) -> Result<(E2eChannel, Vec<u8>), E2eError> {
        if client_hello.len() != 48 + MLKEM768_CT_SIZE {
            return Err(E2eError::Protocol);
        }
        let c_pub_bytes: [u8; 32] = client_hello[..32].try_into().map_err(|_| E2eError::Protocol)?;
        let client_nonce = &client_hello[32..48];
        let ct_bytes: [u8; MLKEM768_CT_SIZE] = client_hello[48..].try_into().map_err(|_| E2eError::Protocol)?;
        let ct = ml_kem_768::CipherText::try_from_bytes(ct_bytes).map_err(|_| E2eError::Protocol)?;
        let mut x_ss = self.secret.diffie_hellman(&PublicKey::from(c_pub_bytes)).to_bytes();
        if x_ss.iter().all(|&b| b == 0) {
            return Err(E2eError::Crypto);
        }
        let mut pq_ss = self.mlkem_dk.try_decaps(&ct).map_err(|_| E2eError::Crypto)?.into_bytes();
        let mut ikm = [0u8; 64];
        ikm[..32].copy_from_slice(&x_ss);
        ikm[32..64].copy_from_slice(&pq_ss);
        x_ss.zeroize();
        pq_ss.zeroize();
        let transcript = compute_transcript(&self.pubkey, &self.mlkem_ek, &self.config_digest, &c_pub_bytes, client_nonce, &ct_bytes);
        let res = derive_keys(&ikm, &transcript, true);
        ikm.zeroize();
        let (seal, open, mut confirm_key) = res?;
        let confirm_tag = server_confirm_mac(&confirm_key, &transcript);
        confirm_key.zeroize();
        Ok((E2eChannel { seal, open }, confirm_tag))
    }
}

pub struct ClientE2eState {
    secret: StaticSecret,
    pub_bytes: [u8; 32],
    client_nonce: [u8; 16],
    mlkem_ct: [u8; MLKEM768_CT_SIZE],
    mlkem_ss: [u8; 32],
}

impl Drop for ClientE2eState {
    fn drop(&mut self) {
        self.mlkem_ss.zeroize();
    }
}

impl ClientE2eState {
    pub fn new(mlkem_ek_bytes: &[u8; MLKEM768_EK_SIZE]) -> Result<(Self, Vec<u8>), E2eError> {
        let (secret, pub_bytes) = gen_x25519_secret()?;
        let rng = SystemRandom::new();
        let mut client_nonce = [0u8; 16];
        let mut seed = [0u8; 32];
        rng.fill(&mut client_nonce).map_err(|_| E2eError::Crypto)?;
        rng.fill(&mut seed).map_err(|_| E2eError::Crypto)?;
        let ek = ml_kem_768::EncapsKey::try_from_bytes(*mlkem_ek_bytes).map_err(|_| E2eError::Protocol)?;
        let (ss, ct) = ek.encaps_from_seed(&seed);
        seed.zeroize();
        let mlkem_ss = ss.into_bytes();
        let mlkem_ct = ct.into_bytes();
        let mut hello = Vec::with_capacity(48 + MLKEM768_CT_SIZE);
        hello.extend_from_slice(&pub_bytes);
        hello.extend_from_slice(&client_nonce);
        hello.extend_from_slice(&mlkem_ct);
        Ok((Self { secret, pub_bytes, client_nonce, mlkem_ct, mlkem_ss }, hello))
    }

    pub fn complete_handshake(
        mut self,
        warden_pub: &[u8; 32],
        mlkem_ek: &[u8; MLKEM768_EK_SIZE],
        config_digest: &[u8; 32],
        server_confirm: &[u8],
    ) -> Result<E2eChannel, E2eError> {
        let mut x_ss = self.secret.diffie_hellman(&PublicKey::from(*warden_pub)).to_bytes();
        if x_ss.iter().all(|&b| b == 0) {
            return Err(E2eError::Crypto);
        }
        let mut ikm = [0u8; 64];
        ikm[..32].copy_from_slice(&x_ss);
        ikm[32..64].copy_from_slice(&self.mlkem_ss);
        x_ss.zeroize();
        self.mlkem_ss.zeroize();
        let transcript = compute_transcript(warden_pub, mlkem_ek, config_digest, &self.pub_bytes, &self.client_nonce, &self.mlkem_ct);
        let res = derive_keys(&ikm, &transcript, false);
        ikm.zeroize();
        let (seal, open, mut confirm_key) = res?;
        let ok = verify_server_confirm(&confirm_key, &transcript, server_confirm);
        confirm_key.zeroize();
        if !ok {
            return Err(E2eError::BadMac);
        }
        Ok(E2eChannel { seal, open })
    }
}

impl E2eChannel {
    pub fn split(self) -> (E2eSealer, E2eOpener) { (E2eSealer(self.seal), E2eOpener(self.open)) }
    pub fn seal(&mut self, aad: &[u8], plaintext: &mut Vec<u8>) -> Result<(), E2eError> {
        let tag = self.seal.seal_in_place_separate_tag(aead::Aad::from(aad), plaintext).map_err(|_| E2eError::Crypto)?;
        plaintext.extend_from_slice(tag.as_ref());
        Ok(())
    }
    pub fn open<'a>(&mut self, aad: &[u8], ciphertext: &'a mut [u8]) -> Result<&'a [u8], E2eError> {
        self.open.open_in_place(aead::Aad::from(aad), ciphertext).map_err(|_| E2eError::BadMac).map(|s| &*s)
    }
}

fn compute_transcript(
    warden_pub: &[u8], mlkem_ek: &[u8], config_digest: &[u8], c_pub: &[u8], client_nonce: &[u8], mlkem_ct: &[u8],
) -> [u8; 32] {
    let mut ctx = Context::new(&SHA256);
    ctx.update(DOMAIN);
    ctx.update(warden_pub);
    ctx.update(mlkem_ek);
    ctx.update(config_digest);
    ctx.update(c_pub);
    ctx.update(client_nonce);
    ctx.update(mlkem_ct);
    ctx.finish().as_ref().try_into().unwrap()
}

type DerivedKeys = (SealingKey<SeqNonce>, OpeningKey<SeqNonce>, [u8; 32]);

fn derive_keys(ikm: &[u8; 64], transcript: &[u8; 32], is_server: bool) -> Result<DerivedKeys, E2eError> {
    let salt = hkdf::Salt::new(hkdf::HKDF_SHA256, transcript);
    let prk = salt.extract(ikm);
    let (mut c2s, mut s2c, mut confirm) = ([0u8; 32], [0u8; 32], [0u8; 32]);
    prk.expand(&[LABEL_C2S], hkdf::HKDF_SHA256).map_err(|_| E2eError::Crypto)?.fill(&mut c2s).map_err(|_| E2eError::Crypto)?;
    prk.expand(&[LABEL_S2C], hkdf::HKDF_SHA256).map_err(|_| E2eError::Crypto)?.fill(&mut s2c).map_err(|_| E2eError::Crypto)?;
    prk.expand(&[LABEL_CONFIRM], hkdf::HKDF_SHA256).map_err(|_| E2eError::Crypto)?.fill(&mut confirm).map_err(|_| E2eError::Crypto)?;
    let (seal_raw, open_raw) = if is_server { (&s2c, &c2s) } else { (&c2s, &s2c) };
    let seal_unbound = UnboundKey::new(&aead::CHACHA20_POLY1305, seal_raw).map_err(|_| E2eError::Crypto)?;
    let open_unbound = UnboundKey::new(&aead::CHACHA20_POLY1305, open_raw).map_err(|_| E2eError::Crypto)?;
    c2s.zeroize();
    s2c.zeroize();
    Ok((SealingKey::new(seal_unbound, SeqNonce(Some(0))), OpeningKey::new(open_unbound, SeqNonce(Some(0))), confirm))
}

fn confirm_msg(transcript: &[u8; 32]) -> Vec<u8> {
    let mut msg = Vec::with_capacity(SERVER_CONFIRM_INFO.len() + 32);
    msg.extend_from_slice(SERVER_CONFIRM_INFO);
    msg.extend_from_slice(transcript);
    msg
}

fn server_confirm_mac(key: &[u8; 32], transcript: &[u8; 32]) -> Vec<u8> {
    let k = hmac::Key::new(hmac::HMAC_SHA256, key);
    hmac::sign(&k, &confirm_msg(transcript)).as_ref().to_vec()
}

fn verify_server_confirm(key: &[u8; 32], transcript: &[u8; 32], tag: &[u8]) -> bool {
    let k = hmac::Key::new(hmac::HMAC_SHA256, key);
    hmac::verify(&k, &confirm_msg(transcript), tag).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bidirectional_hybrid_pq_handshake() {
        let config_digest = [0xABu8; 32];
        let (server_state, warden_pub) = ServerE2eState::new(config_digest).unwrap();
        let ek = *server_state.mlkem_ek();
        for _ in 0..2 {
            let (client_state, hello) = ClientE2eState::new(&ek).unwrap();
            let (mut server_chan, confirm) = server_state.complete_handshake(&hello).unwrap();
            let mut client_chan = client_state.complete_handshake(&warden_pub, &ek, &config_digest, &confirm).unwrap();
            let mut c2s = b"from client".to_vec();
            client_chan.seal(b"aad", &mut c2s).unwrap();
            assert_eq!(server_chan.open(b"aad", &mut c2s).unwrap(), b"from client");
            let mut s2c = b"from server".to_vec();
            server_chan.seal(b"aad", &mut s2c).unwrap();
            assert_eq!(client_chan.open(b"aad", &mut s2c).unwrap(), b"from server");
        }
    }

    #[test]
    fn wrong_confirm_rejected() {
        let config_digest = [0x11u8; 32];
        let (server_state, warden_pub) = ServerE2eState::new(config_digest).unwrap();
        let ek = *server_state.mlkem_ek();
        let (client_state, hello) = ClientE2eState::new(&ek).unwrap();
        let (_server_chan, mut confirm) = server_state.complete_handshake(&hello).unwrap();
        confirm[0] ^= 0xFF;
        assert!(matches!(client_state.complete_handshake(&warden_pub, &ek, &config_digest, &confirm), Err(E2eError::BadMac)));
    }
}
