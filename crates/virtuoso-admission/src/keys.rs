use ring::signature::{Ed25519KeyPair, KeyPair};
use ring::rand::SystemRandom;

pub fn generate_ed25519_keypair() -> (Vec<u8>, [u8; 32]) {
    let rng = SystemRandom::new();
    let pkcs8 = Ed25519KeyPair::generate_pkcs8(&rng).expect("keygen");
    let pair = Ed25519KeyPair::from_pkcs8(pkcs8.as_ref()).expect("parse");
    let pub_bytes: [u8; 32] = pair.public_key().as_ref().try_into().expect("pub len");
    (pkcs8.as_ref().to_vec(), pub_bytes)
}

pub fn sign_ed25519(pkcs8_der: &[u8], msg: &[u8]) -> [u8; 64] {
    let pair = Ed25519KeyPair::from_pkcs8(pkcs8_der).expect("parse key");
    pair.sign(msg).as_ref().try_into().expect("sig len")
}

pub fn verify_ed25519(pubkey: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> bool {
    use ring::signature::{self, UnparsedPublicKey};
    let pk = UnparsedPublicKey::new(&signature::ED25519, pubkey);
    pk.verify(msg, sig).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keygen_sign_verify() {
        let (pkcs8, pubkey) = generate_ed25519_keypair();
        let msg = b"test message";
        let sig = sign_ed25519(&pkcs8, msg);
        assert!(verify_ed25519(&pubkey, msg, &sig));
        let mut bad_sig = sig;
        bad_sig[0] ^= 0xFF;
        assert!(!verify_ed25519(&pubkey, msg, &bad_sig));
    }
}
