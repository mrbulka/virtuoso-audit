const MAX_ENTRIES: usize = 65536;

pub struct SpentNonceTable {
    entries: Vec<([u8; 16], u64)>,
}

impl SpentNonceTable {
    pub fn new() -> Self {
        Self { entries: Vec::new() }
    }

    pub fn try_consume(&mut self, nonce: &[u8; 16], expires_at: u64, now_unix_sec: u64) -> bool {
        self.evict_expired(now_unix_sec);
        if self.entries.iter().any(|(n, _)| n == nonce) {
            return false;
        }
        if self.entries.len() >= MAX_ENTRIES {
            return false;
        }
        self.entries.push((*nonce, expires_at));
        true
    }

    fn evict_expired(&mut self, now_unix_sec: u64) {
        self.entries.retain(|(_, exp)| *exp >= now_unix_sec);
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

impl Default for SpentNonceTable {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fresh_nonce_accepted_once() {
        let mut t = SpentNonceTable::new();
        let n = [0x01u8; 16];
        assert!(t.try_consume(&n, 500, 100));
        assert!(!t.try_consume(&n, 500, 100));
    }

    #[test]
    fn longer_expiry_cannot_evict_unexpired_nonce() {
        let mut t = SpentNonceTable::new();
        let n1 = [0x01u8; 16];
        let n2 = [0x02u8; 16];
        assert!(t.try_consume(&n1, 500, 100));
        assert!(t.try_consume(&n2, 9999, 100));
        assert!(!t.try_consume(&n1, 500, 100));
        assert_eq!(t.len(), 2);
    }

    #[test]
    fn expired_nonces_evicted_by_now() {
        let mut t = SpentNonceTable::new();
        let n1 = [0x01u8; 16];
        let n2 = [0x02u8; 16];
        assert!(t.try_consume(&n1, 150, 100));
        assert!(t.try_consume(&n2, 500, 200));
        assert_eq!(t.len(), 1);
    }
}
