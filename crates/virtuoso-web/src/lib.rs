#![allow(clippy::missing_safety_doc)]

mod dcap;

use std::sync::Mutex;
use chacha20poly1305::aead::AeadInPlace;
use chacha20poly1305::{ChaCha20Poly1305, Key, KeyInit, Nonce};
use fips203::ml_kem_768;
use fips203::traits::{Encaps, SerDes};
use hkdf::Hkdf;
use hmac::{Hmac, Mac};
use sha2::{Digest, Sha256};
use x25519_dalek::{PublicKey, StaticSecret};
use zeroize::Zeroize;

const MSG_E2E_INIT: u8 = 0x20;
const MSG_E2E_ACK: u8 = 0x21;
const MSG_E2E_FRAME: u8 = 0x22;
const MLKEM768_EK_SIZE: usize = 1184;
const MLKEM768_CT_SIZE: usize = 1088;
const DOMAIN: &[u8] = b"virtuoso-e2e-pq-v1";
const KEY_HASH_DOMAIN: &[u8] = b"virtuoso-pq-key-v1";
const SERVER_CONFIRM_INFO: &[u8] = b"server-confirm";

struct PendingHandshake {
    secret: StaticSecret,
    c_pub: [u8; 32],
    nonce: [u8; 16],
    mlkem_ct: [u8; MLKEM768_CT_SIZE],
    mlkem_ss: [u8; 32],
}

impl Drop for PendingHandshake {
    fn drop(&mut self) { self.mlkem_ss.zeroize(); }
}

struct ActiveChannel {
    c2s_key: [u8; 32],
    s2c_key: [u8; 32],
    c2s_seq: u64,
    s2c_seq: u64,
}

impl Drop for ActiveChannel {
    fn drop(&mut self) { self.c2s_key.zeroize(); self.s2c_key.zeroize(); }
}

struct WebState {
    result: Vec<u8>,
    pending: Option<PendingHandshake>,
    channel: Option<ActiveChannel>,
}

static STATE: Mutex<WebState> = Mutex::new(WebState { result: Vec::new(), pending: None, channel: None });

fn set_res(st: &mut WebState, bytes: Vec<u8>, ok: bool) -> i32 {
    st.result = bytes;
    if ok { 1 } else { 0 }
}

fn compute_key_hash(w_pub: &[u8; 32], ek: &[u8; MLKEM768_EK_SIZE]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(KEY_HASH_DOMAIN);
    h.update(w_pub);
    h.update(ek);
    h.finalize().into()
}

fn compute_transcript(
    w_pub: &[u8; 32], ek: &[u8; MLKEM768_EK_SIZE], cfg: &[u8; 32], c_pub: &[u8; 32], nonce: &[u8; 16], ct: &[u8; MLKEM768_CT_SIZE],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(DOMAIN);
    h.update(w_pub);
    h.update(ek);
    h.update(cfg);
    h.update(c_pub);
    h.update(nonce);
    h.update(ct);
    h.finalize().into()
}

fn make_nonce(seq: u64) -> [u8; 12] {
    let mut b = [0u8; 12];
    b[..8].copy_from_slice(&seq.to_le_bytes());
    b
}

#[no_mangle]
pub extern "C" fn alloc(len: usize) -> *mut u8 {
    let mut buf = Vec::<u8>::with_capacity(len);
    let ptr = buf.as_mut_ptr();
    std::mem::forget(buf);
    ptr
}

#[no_mangle]
pub unsafe extern "C" fn dealloc(ptr: *mut u8, len: usize) {
    if !ptr.is_null() { unsafe { drop(Vec::from_raw_parts(ptr, 0, len)); } }
}

#[no_mangle]
pub extern "C" fn result_ptr() -> *const u8 { STATE.lock().unwrap().result.as_ptr() }

#[no_mangle]
pub extern "C" fn result_len() -> usize { STATE.lock().unwrap().result.len() }

#[no_mangle]
pub unsafe extern "C" fn verify_tdx_quote(
    quote_ptr: *const u8, quote_len: usize, coll_ptr: *const u8, coll_len: usize,
    now_sec: u64, w_pub_ptr: *const u8, ek_ptr: *const u8, cfg_ptr: *const u8, dev_mock: u32,
) -> i32 {
    let quote = unsafe { std::slice::from_raw_parts(quote_ptr, quote_len) };
    let coll = if coll_len == 0 || coll_ptr.is_null() { &[] } else { unsafe { std::slice::from_raw_parts(coll_ptr, coll_len) } };
    let w_pub: [u8; 32] = unsafe { std::slice::from_raw_parts(w_pub_ptr, 32) }.try_into().unwrap();
    let ek: [u8; MLKEM768_EK_SIZE] = unsafe { std::slice::from_raw_parts(ek_ptr, MLKEM768_EK_SIZE) }.try_into().unwrap();
    let cfg: [u8; 32] = unsafe { std::slice::from_raw_parts(cfg_ptr, 32) }.try_into().unwrap();
    let mut rd = [0u8; 64];
    rd[..32].copy_from_slice(&compute_key_hash(&w_pub, &ek));
    rd[32..64].copy_from_slice(&cfg);
    let mut st = STATE.lock().unwrap();
    match dcap::verify_quote_inner(quote, coll, now_sec, &rd, dev_mock != 0) {
        Ok(json) => set_res(&mut st, json, true),
        Err(e) => set_res(&mut st, e.into_bytes(), false),
    }
}

#[no_mangle]
pub unsafe extern "C" fn e2e_init(rand80_ptr: *const u8, ek_ptr: *const u8) -> i32 {
    let rand80 = unsafe { std::slice::from_raw_parts(rand80_ptr, 80) };
    let ek_bytes: [u8; MLKEM768_EK_SIZE] = unsafe { std::slice::from_raw_parts(ek_ptr, MLKEM768_EK_SIZE) }.try_into().unwrap();
    let mut st = STATE.lock().unwrap();
    let Ok(ek) = ml_kem_768::EncapsKey::try_from_bytes(ek_bytes) else {
        return set_res(&mut st, b"invalid ml-kem-768 key".to_vec(), false);
    };
    let mut raw: [u8; 32] = rand80[..32].try_into().unwrap();
    let nonce: [u8; 16] = rand80[32..48].try_into().unwrap();
    let mut pq_seed: [u8; 32] = rand80[48..80].try_into().unwrap();
    let secret = StaticSecret::from(raw);
    raw.zeroize();
    let c_pub = PublicKey::from(&secret).to_bytes();
    let (ss, ct) = ek.encaps_from_seed(&pq_seed);
    pq_seed.zeroize();
    let mlkem_ss = ss.into_bytes();
    let mlkem_ct = ct.into_bytes();
    let mut frame = Vec::with_capacity(1 + 48 + MLKEM768_CT_SIZE);
    frame.push(MSG_E2E_INIT);
    frame.extend_from_slice(&c_pub);
    frame.extend_from_slice(&nonce);
    frame.extend_from_slice(&mlkem_ct);
    st.channel = None;
    st.pending = Some(PendingHandshake { secret, c_pub, nonce, mlkem_ct, mlkem_ss });
    set_res(&mut st, frame, true)
}

#[no_mangle]
pub unsafe extern "C" fn e2e_complete(
    w_pub_ptr: *const u8, ek_ptr: *const u8, cfg_ptr: *const u8, ack_ptr: *const u8, ack_len: usize,
) -> i32 {
    let w_pub: [u8; 32] = unsafe { std::slice::from_raw_parts(w_pub_ptr, 32) }.try_into().unwrap();
    let ek: [u8; MLKEM768_EK_SIZE] = unsafe { std::slice::from_raw_parts(ek_ptr, MLKEM768_EK_SIZE) }.try_into().unwrap();
    let cfg: [u8; 32] = unsafe { std::slice::from_raw_parts(cfg_ptr, 32) }.try_into().unwrap();
    let ack = unsafe { std::slice::from_raw_parts(ack_ptr, ack_len) };
    let mut st = STATE.lock().unwrap();
    let Some(mut pending) = st.pending.take() else { return set_res(&mut st, b"no pending handshake".to_vec(), false); };
    if ack.len() != 33 || ack[0] != MSG_E2E_ACK { return set_res(&mut st, b"bad e2e ack frame".to_vec(), false); }
    let mut x_ss = pending.secret.diffie_hellman(&PublicKey::from(w_pub)).to_bytes();
    if x_ss.iter().all(|&b| b == 0) { return set_res(&mut st, b"zero x25519 shared secret".to_vec(), false); }
    let mut ikm = [0u8; 64];
    ikm[..32].copy_from_slice(&x_ss);
    ikm[32..64].copy_from_slice(&pending.mlkem_ss);
    x_ss.zeroize();
    pending.mlkem_ss.zeroize();
    let transcript = compute_transcript(&w_pub, &ek, &cfg, &pending.c_pub, &pending.nonce, &pending.mlkem_ct);
    let hk = Hkdf::<Sha256>::new(Some(&transcript), &ikm);
    ikm.zeroize();
    let (mut c2s, mut s2c, mut confirm) = ([0u8; 32], [0u8; 32], [0u8; 32]);
    if hk.expand(b"c2s", &mut c2s).is_err() || hk.expand(b"s2c", &mut s2c).is_err() || hk.expand(b"confirm", &mut confirm).is_err() {
        c2s.zeroize(); s2c.zeroize(); confirm.zeroize();
        return set_res(&mut st, b"hkdf expand failed".to_vec(), false);
    }
    let mut mac = <Hmac<Sha256> as Mac>::new_from_slice(&confirm).unwrap();
    confirm.zeroize();
    mac.update(SERVER_CONFIRM_INFO);
    mac.update(&transcript);
    if mac.verify_slice(&ack[1..33]).is_err() {
        c2s.zeroize(); s2c.zeroize();
        return set_res(&mut st, b"server confirm MAC mismatch".to_vec(), false);
    }
    st.channel = Some(ActiveChannel { c2s_key: c2s, s2c_key: s2c, c2s_seq: 0, s2c_seq: 0 });
    c2s.zeroize(); s2c.zeroize();
    set_res(&mut st, Vec::new(), true)
}

#[no_mangle]
pub unsafe extern "C" fn e2e_seal(plain_ptr: *const u8, plain_len: usize) -> i32 {
    let plain = unsafe { std::slice::from_raw_parts(plain_ptr, plain_len) };
    let mut st = STATE.lock().unwrap();
    let Some(ch) = st.channel.as_mut() else { return set_res(&mut st, b"e2e not established".to_vec(), false); };
    let nonce_bytes = make_nonce(ch.c2s_seq);
    let Some(next_seq) = ch.c2s_seq.checked_add(1) else { return set_res(&mut st, b"nonce overflow".to_vec(), false); };
    ch.c2s_seq = next_seq;
    let cipher = ChaCha20Poly1305::new(Key::from_slice(&ch.c2s_key));
    let mut buf = plain.to_vec();
    if cipher.encrypt_in_place(Nonce::from_slice(&nonce_bytes), b"", &mut buf).is_err() {
        return set_res(&mut st, b"encrypt failed".to_vec(), false);
    }
    let mut out = Vec::with_capacity(1 + buf.len());
    out.push(MSG_E2E_FRAME);
    out.extend_from_slice(&buf);
    set_res(&mut st, out, true)
}

#[no_mangle]
pub unsafe extern "C" fn e2e_open(frame_ptr: *const u8, frame_len: usize) -> i32 {
    let frame = unsafe { std::slice::from_raw_parts(frame_ptr, frame_len) };
    let mut st = STATE.lock().unwrap();
    if frame.len() < 17 || frame[0] != MSG_E2E_FRAME { return set_res(&mut st, b"bad e2e frame".to_vec(), false); }
    let Some(ch) = st.channel.as_mut() else { return set_res(&mut st, b"e2e not established".to_vec(), false); };
    let nonce_bytes = make_nonce(ch.s2c_seq);
    let Some(next_seq) = ch.s2c_seq.checked_add(1) else { return set_res(&mut st, b"nonce overflow".to_vec(), false); };
    ch.s2c_seq = next_seq;
    let cipher = ChaCha20Poly1305::new(Key::from_slice(&ch.s2c_key));
    let mut buf = frame[1..].to_vec();
    if cipher.decrypt_in_place(Nonce::from_slice(&nonce_bytes), b"", &mut buf).is_err() {
        return set_res(&mut st, b"bad e2e tag".to_vec(), false);
    }
    set_res(&mut st, buf, true)
}

#[no_mangle]
pub extern "C" fn e2e_reset() {
    let mut st = STATE.lock().unwrap();
    st.pending = None;
    st.channel = None;
    st.result.zeroize();
    st.result.clear();
}

#[cfg(test)]
mod tests {
    use super::*;
    use fips203::traits::{Decaps, KeyGen};

    #[test]
    fn hybrid_pq_e2e_roundtrip_and_tamper_rejection() {
        let s_secret = StaticSecret::from([0x22u8; 32]);
        let w_pub = PublicKey::from(&s_secret).to_bytes();
        let (ek_obj, dk_obj) = ml_kem_768::KG::keygen_from_seed([0x44u8; 32], [0x55u8; 32]);
        let ek = ek_obj.into_bytes();
        let cfg = [0xABu8; 32];
        assert_eq!(unsafe { e2e_init([0x33u8; 80].as_ptr(), ek.as_ptr()) }, 1);
        let init = STATE.lock().unwrap().result.clone();
        assert_eq!((init.len(), init[0]), (1 + 48 + MLKEM768_CT_SIZE, MSG_E2E_INIT));
        let c_pub: [u8; 32] = init[1..33].try_into().unwrap();
        let c_nonce: [u8; 16] = init[33..49].try_into().unwrap();
        let ct_bytes: [u8; MLKEM768_CT_SIZE] = init[49..].try_into().unwrap();
        let x_ss = s_secret.diffie_hellman(&PublicKey::from(c_pub)).to_bytes();
        let pq_ss = dk_obj.try_decaps(&ml_kem_768::CipherText::try_from_bytes(ct_bytes).unwrap()).unwrap().into_bytes();
        let mut ikm = [0u8; 64];
        ikm[..32].copy_from_slice(&x_ss);
        ikm[32..64].copy_from_slice(&pq_ss);
        let tr = compute_transcript(&w_pub, &ek, &cfg, &c_pub, &c_nonce, &ct_bytes);
        let hk = Hkdf::<Sha256>::new(Some(&tr), &ikm);
        let (mut c2s, mut s2c, mut conf) = ([0u8; 32], [0u8; 32], [0u8; 32]);
        hk.expand(b"c2s", &mut c2s).unwrap();
        hk.expand(b"s2c", &mut s2c).unwrap();
        hk.expand(b"confirm", &mut conf).unwrap();
        let mut mac = <Hmac<Sha256> as Mac>::new_from_slice(&conf).unwrap();
        mac.update(SERVER_CONFIRM_INFO);
        mac.update(&tr);
        let mut ack = vec![MSG_E2E_ACK];
        ack.extend_from_slice(&mac.finalize().into_bytes());
        assert_eq!(unsafe { e2e_complete(w_pub.as_ptr(), ek.as_ptr(), cfg.as_ptr(), ack.as_ptr(), ack.len()) }, 1);
        let msg = b"pq confidential prompt";
        assert_eq!(unsafe { e2e_seal(msg.as_ptr(), msg.len()) }, 1);
        let mut ct = STATE.lock().unwrap().result[1..].to_vec();
        ChaCha20Poly1305::new(Key::from_slice(&c2s)).decrypt_in_place(Nonce::from_slice(&make_nonce(0)), b"", &mut ct).unwrap();
        assert_eq!(ct, msg);
        let mut reply = b"pq confidential reply".to_vec();
        ChaCha20Poly1305::new(Key::from_slice(&s2c)).encrypt_in_place(Nonce::from_slice(&make_nonce(0)), b"", &mut reply).unwrap();
        let mut s2c_frame = vec![MSG_E2E_FRAME];
        s2c_frame.extend_from_slice(&reply);
        assert_eq!(unsafe { e2e_open(s2c_frame.as_ptr(), s2c_frame.len()) }, 1);
        assert_eq!(STATE.lock().unwrap().result, b"pq confidential reply");
        s2c_frame[5] ^= 0xFF;
        assert_eq!(unsafe { e2e_open(s2c_frame.as_ptr(), s2c_frame.len()) }, 0);
        e2e_reset();
    }
}
