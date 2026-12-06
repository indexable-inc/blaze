//! Pure `#![no_std]`, zero-`unsafe` RFC 2104 HMAC over SHA-256 and SHA-384.
//!
//! Redacts itself in `Debug` and wipes all key pad buffers on `Drop`.

use core::fmt;

use blaze_ed25519::sha512::{self, Sha384};
use blaze_sha256::Sha256;

use crate::ct::zeroize_bytes;

/// SHA-256 block size in bytes.
pub const SHA256_BLOCK_LEN: usize = 64;
/// SHA-256 digest / HMAC-SHA256 tag length in bytes.
pub const SHA256_TAG_LEN: usize = 32;

/// SHA-384 block size in bytes.
pub const SHA384_BLOCK_LEN: usize = 128;
/// SHA-384 digest / HMAC-SHA384 tag length in bytes.
pub const SHA384_TAG_LEN: usize = 48;

/// Reusable HMAC-SHA256 key holding the pre-hashed inner and outer key pads.
#[derive(Clone)]
pub struct HmacSha256Key {
    inner: Sha256,
    outer: Sha256,
}

impl HmacSha256Key {
    /// Derive the inner and outer padded hash states from `key` (RFC 2104 §2).
    #[must_use]
    pub fn new(key: &[u8]) -> Self {
        let mut block = [0u8; SHA256_BLOCK_LEN];
        if key.len() > SHA256_BLOCK_LEN {
            let mut digest = blaze_sha256::digest(key);
            if let Some(dst) = block.get_mut(..SHA256_TAG_LEN) {
                dst.copy_from_slice(&digest);
            }
            zeroize_bytes(&mut digest);
        } else if let Some(dst) = block.get_mut(..key.len()) {
            dst.copy_from_slice(key);
        }

        let mut ipad = [0x36u8; SHA256_BLOCK_LEN];
        let mut opad = [0x5cu8; SHA256_BLOCK_LEN];
        for ((ip, op), &kb) in ipad.iter_mut().zip(opad.iter_mut()).zip(block.iter()) {
            *ip ^= kb;
            *op ^= kb;
        }
        zeroize_bytes(&mut block);

        let mut inner = Sha256::new();
        inner.update(&ipad);
        let mut outer = Sha256::new();
        outer.update(&opad);

        zeroize_bytes(&mut ipad);
        zeroize_bytes(&mut opad);
        Self { inner, outer }
    }

    /// Compute the 32-byte HMAC-SHA256 tag over `first || middle[0] || ... || last`.
    #[must_use]
    pub fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> [u8; SHA256_TAG_LEN] {
        let mut inner = self.inner.clone();
        inner.update(first);
        for &part in middle {
            inner.update(part);
        }
        inner.update(last);
        let mut inner_tag = inner.finish();

        let mut outer = self.outer.clone();
        outer.update(&inner_tag);
        zeroize_bytes(&mut inner_tag);
        outer.finish()
    }

    /// Compute the 32-byte HMAC-SHA256 tag over `parts` concatenated.
    #[must_use]
    pub fn sign_parts(&self, parts: &[&[u8]]) -> [u8; SHA256_TAG_LEN] {
        self.sign_concat(&[], parts, &[])
    }
}

impl fmt::Debug for HmacSha256Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("HmacSha256Key([REDACTED])")
    }
}

/// One-shot HMAC-SHA256 over `parts` concatenated.
#[must_use]
pub fn hmac_sha256_parts(key: &[u8], parts: &[&[u8]]) -> [u8; SHA256_TAG_LEN] {
    HmacSha256Key::new(key).sign_parts(parts)
}

/// Reusable HMAC-SHA384 key holding the pre-hashed inner and outer key pads.
#[derive(Clone)]
pub struct HmacSha384Key {
    inner: Sha384,
    outer: Sha384,
}

impl HmacSha384Key {
    /// Derive the inner and outer padded hash states from `key` (RFC 2104 §2).
    #[must_use]
    pub fn new(key: &[u8]) -> Self {
        let mut block = [0u8; SHA384_BLOCK_LEN];
        if key.len() > SHA384_BLOCK_LEN {
            let mut digest = sha512::hash_384(key);
            if let Some(dst) = block.get_mut(..SHA384_TAG_LEN) {
                dst.copy_from_slice(&digest);
            }
            zeroize_bytes(&mut digest);
        } else if let Some(dst) = block.get_mut(..key.len()) {
            dst.copy_from_slice(key);
        }

        let mut ipad = [0x36u8; SHA384_BLOCK_LEN];
        let mut opad = [0x5cu8; SHA384_BLOCK_LEN];
        for ((ip, op), &kb) in ipad.iter_mut().zip(opad.iter_mut()).zip(block.iter()) {
            *ip ^= kb;
            *op ^= kb;
        }
        zeroize_bytes(&mut block);

        let mut inner = Sha384::new();
        inner.update(&ipad);
        let mut outer = Sha384::new();
        outer.update(&opad);

        zeroize_bytes(&mut ipad);
        zeroize_bytes(&mut opad);
        Self { inner, outer }
    }

    /// Compute the 48-byte HMAC-SHA384 tag over `first || middle[0] || ... || last`.
    #[must_use]
    pub fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> [u8; SHA384_TAG_LEN] {
        let mut inner = self.inner.clone();
        inner.update(first);
        for &part in middle {
            inner.update(part);
        }
        inner.update(last);
        let mut inner_tag = inner.finalize();

        let mut outer = self.outer.clone();
        outer.update(&inner_tag);
        zeroize_bytes(&mut inner_tag);
        outer.finalize()
    }

    /// Compute the 48-byte HMAC-SHA384 tag over `parts` concatenated.
    #[must_use]
    pub fn sign_parts(&self, parts: &[&[u8]]) -> [u8; SHA384_TAG_LEN] {
        self.sign_concat(&[], parts, &[])
    }
}

impl fmt::Debug for HmacSha384Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("HmacSha384Key([REDACTED])")
    }
}

/// One-shot HMAC-SHA384 over `parts` concatenated.
#[must_use]
pub fn hmac_sha384_parts(key: &[u8], parts: &[&[u8]]) -> [u8; SHA384_TAG_LEN] {
    HmacSha384Key::new(key).sign_parts(parts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode_hex;

    #[test]
    fn rfc4231_hmac_sha256_and_sha384_vectors() {
        // RFC 4231 Test Case 1: key = 0x0b * 20, data = "Hi There"
        let k1 = [0x0bu8; 20];
        let d1 = b"Hi There";
        assert_eq!(
            hmac_sha256_parts(&k1, &[d1]),
            decode_hex::<32>(b"b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
        );
        assert_eq!(
            hmac_sha384_parts(&k1, &[d1]),
            decode_hex::<48>(
                b"afd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59cfaea9ea9076ede7f4af152e8b2fa9cb6"
            )
        );

        // RFC 4231 Test Case 2: key = "Jefe", data = "what do ya want for nothing?"
        let k2 = b"Jefe";
        let d2 = b"what do ya want for nothing?";
        assert_eq!(
            hmac_sha256_parts(k2, &[b"what do ya ", b"want for ", b"nothing?"]),
            decode_hex::<32>(b"5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
        );
        assert_eq!(
            hmac_sha384_parts(k2, &[d2]),
            decode_hex::<48>(
                b"af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e8e2240ca5e69e2c78b3239ecfab21649"
            )
        );

        // RFC 4231 Test Case 6: key = 0xaa * 131 (> 128-byte SHA-384 block size!)
        let k6 = [0xaau8; 131];
        let d6 = b"Test Using Larger Than Block-Size Key - Hash Key First";
        assert_eq!(
            hmac_sha256_parts(&k6, &[d6]),
            decode_hex::<32>(b"60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54")
        );
        assert_eq!(
            hmac_sha384_parts(&k6, &[d6]),
            decode_hex::<48>(
                b"4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c60c2ef6ab4030fe8296248df163f44952"
            )
        );
    }
}
