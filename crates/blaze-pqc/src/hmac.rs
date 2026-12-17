//! Pure `#![no_std]`, zero-`unsafe` RFC 2104 HMAC over SHA-256 and SHA-384.
//!
//! Redacts itself in `Debug` and wipes all key pad buffers on `Drop`.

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

#[derive(Clone)]
struct Pads<const BLOCK: usize> {
    ipad: [u8; BLOCK],
    opad: [u8; BLOCK],
}

impl<const BLOCK: usize> Drop for Pads<BLOCK> {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.ipad);
        zeroize_bytes(&mut self.opad);
    }
}

impl<const BLOCK: usize> Pads<BLOCK> {
    fn new<const TAG: usize>(key: &[u8], digest: impl FnOnce(&[u8]) -> [u8; TAG]) -> Self {
        const { assert!(TAG <= BLOCK) }
        // Normalize directly in Drop-protected storage.
        let mut pads = Self { ipad: [0; BLOCK], opad: [0x5c; BLOCK] };
        if key.len() > BLOCK {
            let mut digest = digest(key);
            for (dst, &byte) in pads.ipad.iter_mut().zip(digest.iter()) {
                *dst = byte;
            }
            zeroize_bytes(&mut digest);
        } else {
            for (dst, &byte) in pads.ipad.iter_mut().zip(key.iter()) {
                *dst = byte;
            }
        }

        for (ip, op) in pads.ipad.iter_mut().zip(pads.opad.iter_mut()) {
            *op ^= *ip;
            *ip ^= 0x36;
        }

        pads
    }
}

/// Reusable HMAC key owning both pads so every clone can wipe them on drop.
#[derive(Clone)]
pub struct HmacSha256Key {
    pads: Pads<SHA256_BLOCK_LEN>,
}

impl HmacSha256Key {
    /// Derive the inner and outer key pads from `key` (RFC 2104 §2).
    #[must_use]
    pub fn new(key: &[u8]) -> Self {
        Self { pads: Pads::new(key, blaze_sha256::digest) }
    }

    /// Compute the HMAC tag over `first || middle[0] || ... || last`.
    #[must_use]
    pub fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> [u8; SHA256_TAG_LEN] {
        let mut inner = Sha256::new();
        inner.update(&self.pads.ipad);
        inner.update(first);
        for &part in middle {
            inner.update(part);
        }
        inner.update(last);
        let mut inner_tag = inner.finish();

        let mut outer = Sha256::new();
        outer.update(&self.pads.opad);
        outer.update(&inner_tag);
        zeroize_bytes(&mut inner_tag);
        outer.finish()
    }

    /// Compute the HMAC tag over `parts` concatenated.
    #[must_use]
    pub fn sign_parts(&self, parts: &[&[u8]]) -> [u8; SHA256_TAG_LEN] {
        self.sign_concat(&[], parts, &[])
    }

    /// Verify a full-length tag without branching on individual tag bytes.
    #[must_use]
    pub fn verify_parts(&self, parts: &[&[u8]], tag: &[u8]) -> bool {
        let mut expected = self.sign_parts(parts);
        let verified = crate::ct_eq(&expected, tag);
        zeroize_bytes(&mut expected);
        verified
    }
}

impl core::fmt::Debug for HmacSha256Key {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("HmacSha256Key([REDACTED])")
    }
}

/// Reusable HMAC key owning both pads so every clone can wipe them on drop.
#[derive(Clone)]
pub struct HmacSha384Key {
    pads: Pads<SHA384_BLOCK_LEN>,
}

impl HmacSha384Key {
    /// Derive the inner and outer key pads from `key` (RFC 2104 §2).
    #[must_use]
    pub fn new(key: &[u8]) -> Self {
        Self { pads: Pads::new(key, sha512::hash_384) }
    }

    /// Compute the HMAC tag over `first || middle[0] || ... || last`.
    #[must_use]
    pub fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> [u8; SHA384_TAG_LEN] {
        let mut inner = Sha384::new();
        inner.update(&self.pads.ipad);
        inner.update(first);
        for &part in middle {
            inner.update(part);
        }
        inner.update(last);
        let mut inner_tag = inner.finalize();

        let mut outer = Sha384::new();
        outer.update(&self.pads.opad);
        outer.update(&inner_tag);
        zeroize_bytes(&mut inner_tag);
        outer.finalize()
    }

    /// Compute the HMAC tag over `parts` concatenated.
    #[must_use]
    pub fn sign_parts(&self, parts: &[&[u8]]) -> [u8; SHA384_TAG_LEN] {
        self.sign_concat(&[], parts, &[])
    }

    /// Verify a full-length tag without branching on individual tag bytes.
    #[must_use]
    pub fn verify_parts(&self, parts: &[&[u8]], tag: &[u8]) -> bool {
        let mut expected = self.sign_parts(parts);
        let verified = crate::ct_eq(&expected, tag);
        zeroize_bytes(&mut expected);
        verified
    }
}

impl core::fmt::Debug for HmacSha384Key {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("HmacSha384Key([REDACTED])")
    }
}

/// One-shot HMAC-SHA256 over `parts` concatenated.
#[must_use]
pub fn hmac_sha256_parts(key: &[u8], parts: &[&[u8]]) -> [u8; SHA256_TAG_LEN] {
    HmacSha256Key::new(key).sign_parts(parts)
}

/// One-shot HMAC-SHA384 over `parts` concatenated.
#[must_use]
pub fn hmac_sha384_parts(key: &[u8], parts: &[&[u8]]) -> [u8; SHA384_TAG_LEN] {
    HmacSha384Key::new(key).sign_parts(parts)
}

#[cfg(test)]
mod tests {
    use super::{
        HmacSha256Key, HmacSha384Key, SHA256_TAG_LEN, SHA384_TAG_LEN, hmac_sha256_parts,
        hmac_sha384_parts,
    };
    use crate::decode_hex;

    #[test]
    fn verification_rejects_extended_and_truncated_tags() {
        let parts: &[&[u8]] = &[b"message"];
        let key = HmacSha256Key::new(b"key");
        let mut extended = [0; SHA256_TAG_LEN + 1];
        let [tag @ .., _] = &mut extended;
        *tag = key.sign_parts(parts);
        assert!(!key.verify_parts(parts, &extended));

        let key = HmacSha384Key::new(b"key");
        let mut extended = [0; SHA384_TAG_LEN + 1];
        let [tag @ .., _] = &mut extended;
        *tag = key.sign_parts(parts);
        let [prefix @ .., _] = &*tag;
        assert!(!key.verify_parts(parts, prefix));
        assert!(!key.verify_parts(parts, &extended));
    }

    #[test]
    fn verification_requires_a_complete_matching_tag() {
        assert!(core::mem::needs_drop::<HmacSha256Key>());
        assert!(core::mem::needs_drop::<HmacSha384Key>());
        let key = HmacSha256Key::new(b"key");
        let mut tag = key.sign_parts(&[b"message"]);
        assert!(key.verify_parts(&[b"mes", b"sage"], &tag));
        let [first, rest @ ..] = &mut tag;
        assert!(!key.verify_parts(&[b"message"], rest));
        *first ^= 1;
        assert!(!key.verify_parts(&[b"message"], &tag));

        let key = HmacSha384Key::new(&[0xaa; 131]);
        let mut tag = key.sign_parts(&[]);
        assert!(key.verify_parts(&[], &tag));
        let [.., last] = &mut tag;
        *last ^= 1;
        assert!(!key.verify_parts(&[], &tag));
    }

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
