use blaze_pqc::{
    aes_gcm::{Aes128Gcm, Aes256Gcm},
    hmac::HmacSha256Key,
};

use crate::crypto::{self, CryptoError};

/// Pure-Rust HMAC-SHA256 key backed by `blaze-pqc`.
pub(crate) struct HmacSha256(HmacSha256Key);

impl HmacSha256 {
    pub(crate) fn new(key: &[u8]) -> Self {
        Self(HmacSha256Key::new(key))
    }
}

impl crypto::HmacKey for HmacSha256 {
    fn sign(&self, data: &[u8], out: &mut [u8]) {
        out.copy_from_slice(&self.0.sign_parts(&[data]));
    }

    fn signature_len(&self) -> usize {
        32
    }

    fn verify(&self, data: &[u8], signature: &[u8]) -> Result<(), CryptoError> {
        let expected = self.0.sign_parts(&[data]);
        if signature.len() == expected.len() && crate::constant_time::eq(&expected, signature) {
            Ok(())
        } else {
            Err(CryptoError)
        }
    }
}

/// Pure-Rust HKDF-SHA256 pseudorandom key for QUIC handshake tokens backed by `blaze-pqc`.
pub(crate) struct HkdfSha256Prk([u8; 32]);

impl HkdfSha256Prk {
    /// RFC 5869 §2.2 HKDF-Extract with empty salt (equivalent to 32 zero bytes).
    pub(crate) fn extract(ikm: &[u8]) -> Self {
        let salt = HmacSha256Key::new(&[0u8; 32]);
        Self(salt.sign_parts(&[ikm]))
    }
}

impl crypto::HandshakeTokenKey for HkdfSha256Prk {
    fn aead_from_hkdf(&self, random_bytes: &[u8]) -> Box<dyn crypto::AeadKey> {
        // RFC 5869 §2.3 HKDF-Expand for L = 32 (single T(1) block: HMAC(PRK, info || 0x01)).
        let key = HmacSha256Key::new(&self.0).sign_parts(&[random_bytes, &[1u8]]);
        Box::new(Aes256GcmKey(Aes256Gcm::new(key)))
    }
}

struct Aes256GcmKey(Aes256Gcm);

impl crypto::AeadKey for Aes256GcmKey {
    fn seal(&self, data: &mut Vec<u8>, additional_data: &[u8]) -> Result<(), CryptoError> {
        let tag = self.0.seal_in_place([0u8; 12], additional_data, data);
        data.extend_from_slice(&tag);
        Ok(())
    }

    fn open<'a>(
        &self,
        data: &'a mut [u8],
        additional_data: &[u8],
    ) -> Result<&'a mut [u8], CryptoError> {
        let payload_len = data.len().checked_sub(16).ok_or(CryptoError)?;
        let (payload, tag_bytes) = data.split_at_mut(payload_len);
        let tag: [u8; 16] = tag_bytes.try_into().map_err(|_| CryptoError)?;
        self.0
            .open_in_place([0u8; 12], additional_data, payload, &tag)
            .map_err(|_| CryptoError)?;
        Ok(payload)
    }
}

/// Verify an RFC 9001 §5.8 Retry Integrity Tag using pure-Rust AES-128-GCM.
pub(crate) fn verify_retry_tag(key: [u8; 16], nonce: [u8; 12], aad: &[u8], tag: &[u8]) -> bool {
    let Ok(tag): Result<[u8; 16], _> = tag.try_into() else {
        return false;
    };
    Aes128Gcm::new(key)
        .open_in_place(nonce, aad, &mut [], &tag)
        .is_ok()
}

/// Compute an RFC 9001 §5.8 Retry Integrity Tag using pure-Rust AES-128-GCM.
pub(crate) fn compute_retry_tag(key: [u8; 16], nonce: [u8; 12], aad: &[u8]) -> [u8; 16] {
    Aes128Gcm::new(key).seal_in_place(nonce, aad, &mut [])
}
