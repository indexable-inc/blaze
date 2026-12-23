//! Cryptographic digests, MACs, and checksums with zero allocations, zero third-party deps,
//! zero panicking slice indexes, and zero unsafe:
//!
//! - **BLAKE3**: [`Blake3`], [`BLAKE3_LEN`], [`blake3`] (from `blaze-ids`).
//! - **SHA-256**: [`Sha256`], [`SHA256_LEN`], [`sha256`] (from `blaze-sha256`, hardware SHA-NI /
//!   ARMv8 SHA2 when enabled by the target).
//! - **SHA-512**: [`sha512`] (from `blaze-ed25519`).
//! - **SHA-3 & SHAKE (FIPS 202)**: [`Sha3_256`], [`SHA3_256_LEN`], [`sha3_256`], [`Sha3_512`],
//!   [`SHA3_512_LEN`], [`sha3_512`], [`Shake128`], [`Shake256`], [`XofReader`], [`shake128`],
//!   [`shake256`] (from `blaze-pqc`).
//! - **HMAC-SHA256** (RFC 2104): [`HmacSha256`], [`hmac_sha256`], and constant-time comparison
//!   [`ct_eq`].
//! - **Checksums**: [`Crc32`] (IEEE / ISO 3309), [`Adler32`] (from `blaze-deflate`), hardware
//!   accelerated [`crc32c`] / [`crc32c_extend`] (from `blaze-ids`), and fast non-cryptographic
//!   [`Xxh32`] / [`xxh32`] and [`Xxh64`] / [`xxh64`].

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

pub use blaze_deflate::{Adler32, Crc32};
pub use blaze_ed25519::sha512;
pub use blaze_ids::b3::{Hasher as Blake3, OUT_LEN as BLAKE3_LEN, hash as blake3};
pub use blaze_ids::crc32c::{crc32c, extend as crc32c_extend};
pub use blaze_pqc::sha3::{
    SHA3_256_LEN, SHA3_512_LEN, Sha3_256, Sha3_512, Shake128, Shake256, XofReader, sha3_256,
    sha3_512, shake128, shake256,
};
pub use blaze_sha256::{Sha256, digest as sha256};

/// Output length in bytes of SHA-256 and HMAC-SHA256.
pub const SHA256_LEN: usize = 32;

const SHA256_BLOCK: usize = 64;

/// Streaming RFC 2104 HMAC-SHA256 with zero heap allocation.
#[derive(Clone)]
pub struct HmacSha256 {
    inner: Sha256,
    outer_key: [u8; SHA256_BLOCK],
}

impl HmacSha256 {
    /// Initialize HMAC-SHA256 with `key`.
    #[must_use]
    pub fn new(key: &[u8]) -> Self {
        let mut block = [0u8; SHA256_BLOCK];
        if key.len() > SHA256_BLOCK {
            let hashed = sha256(key);
            if let Some(dst) = block.get_mut(..SHA256_LEN) {
                dst.copy_from_slice(&hashed);
            }
        } else if let Some(dst) = block.get_mut(..key.len()) {
            dst.copy_from_slice(key);
        }

        let mut ipad = [0u8; SHA256_BLOCK];
        let mut opad = [0u8; SHA256_BLOCK];
        for ((ip, op), &b) in ipad.iter_mut().zip(opad.iter_mut()).zip(block.iter()) {
            *ip = b ^ 0x36;
            *op = b ^ 0x5c;
        }

        let mut inner = Sha256::new();
        inner.update(&ipad);
        Self { inner, outer_key: opad }
    }

    /// Feed additional message bytes into the HMAC.
    pub fn update(&mut self, bytes: &[u8]) -> &mut Self {
        self.inner.update(bytes);
        self
    }

    /// Finalize and return the 32-byte authentication tag.
    #[must_use]
    pub fn finish(self) -> [u8; SHA256_LEN] {
        let inner_hash = self.inner.finish();
        let mut outer = Sha256::new();
        outer.update(&self.outer_key);
        outer.update(&inner_hash);
        outer.finish()
    }

    /// Finalize and verify against `expected` in constant time.
    #[must_use]
    pub fn verify(self, expected: &[u8; SHA256_LEN]) -> bool {
        let tag = self.finish();
        ct_eq(&tag, expected)
    }
}

/// One-shot RFC 2104 HMAC-SHA256 of `data` under `key`.
#[must_use]
pub fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; SHA256_LEN] {
    let mut mac = HmacSha256::new(key);
    mac.update(data);
    mac.finish()
}

/// Constant-time equality comparison for equal-length byte slices (e.g. MACs and digests).
pub use blaze_secret::ct_eq_bytes as ct_eq;

// ---------------------------------------------------------------------------
// XXH32 & XXH64 (Yann Collet's xxHash specification)
// ---------------------------------------------------------------------------

const XXH32_P1: u32 = 0x9E37_79B1;
const XXH32_P2: u32 = 0x85EB_CA77;
const XXH32_P3: u32 = 0xC2B2_AE3D;
const XXH32_P4: u32 = 0x27D4_EB2F;
const XXH32_P5: u32 = 0x1656_67B1;

#[inline]
const fn xxh32_round(acc: u32, lane: u32) -> u32 {
    acc.wrapping_add(lane.wrapping_mul(XXH32_P2))
        .rotate_left(13)
        .wrapping_mul(XXH32_P1)
}

/// Streaming 32-bit xxHash (`XXH32`, used by LZ4 Frame checksums).
#[derive(Clone, Copy, Debug)]
pub struct Xxh32 {
    seed: u32,
    total_len: u64,
    v1: u32,
    v2: u32,
    v3: u32,
    v4: u32,
    buf: [u8; 16],
    buf_len: usize,
}

impl Xxh32 {
    /// Initialize a streaming `XXH32` hasher with `seed`.
    #[inline]
    #[must_use]
    pub const fn new(seed: u32) -> Self {
        Self {
            seed,
            total_len: 0,
            v1: seed.wrapping_add(XXH32_P1).wrapping_add(XXH32_P2),
            v2: seed.wrapping_add(XXH32_P2),
            v3: seed,
            v4: seed.wrapping_sub(XXH32_P1),
            buf: [0u8; 16],
            buf_len: 0,
        }
    }

    #[inline(always)]
    fn consume_stripes<'a>(&mut self, mut bytes: &'a [u8]) -> &'a [u8] {
        while let &[a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, ref tail @ ..] = bytes {
            self.v1 = xxh32_round(self.v1, u32::from_le_bytes([a, b, c, d]));
            self.v2 = xxh32_round(self.v2, u32::from_le_bytes([e, f, g, h]));
            self.v3 = xxh32_round(self.v3, u32::from_le_bytes([i, j, k, l]));
            self.v4 = xxh32_round(self.v4, u32::from_le_bytes([m, n, o, p]));
            bytes = tail;
        }
        bytes
    }

    #[inline]
    fn merge(&self) -> u32 {
        self.v1
            .rotate_left(1)
            .wrapping_add(self.v2.rotate_left(7))
            .wrapping_add(self.v3.rotate_left(12))
            .wrapping_add(self.v4.rotate_left(18))
    }

    /// Feed `bytes` into the hasher.
    pub fn update(&mut self, mut bytes: &[u8]) -> &mut Self {
        self.total_len = self.total_len.wrapping_add(u64::try_from(bytes.len()).unwrap_or(0));

        if self.buf_len > 0 {
            let need = 16usize.saturating_sub(self.buf_len);
            if bytes.len() < need {
                if let Some(dst) = self.buf.get_mut(self.buf_len..self.buf_len + bytes.len()) {
                    dst.copy_from_slice(bytes);
                }
                self.buf_len += bytes.len();
                return self;
            }
            let (head, tail) = bytes.split_at(need);
            if let Some(dst) = self.buf.get_mut(self.buf_len..16) {
                dst.copy_from_slice(head);
            }
            let stripe = self.buf;
            self.consume_stripes(&stripe);
            self.buf_len = 0;
            bytes = tail;
        }

        let rem = self.consume_stripes(bytes);
        if !rem.is_empty() {
            if let Some(dst) = self.buf.get_mut(..rem.len()) {
                dst.copy_from_slice(rem);
            }
            self.buf_len = rem.len();
        }
        self
    }

    /// Finalize and return the 32-bit `XXH32` hash.
    #[must_use]
    pub fn finish(&self) -> u32 {
        let h = if self.total_len >= 16 { self.merge() } else { self.seed.wrapping_add(XXH32_P5) };
        xxh32_finish(h, self.total_len, self.buf.get(..self.buf_len).unwrap_or(&[]))
    }
}

#[inline(always)]
fn xxh32_finish(mut h: u32, len: u64, mut rem: &[u8]) -> u32 {
    let [l0, l1, l2, l3, ..] = len.to_le_bytes();
    h = h.wrapping_add(u32::from_le_bytes([l0, l1, l2, l3]));
    while let &[a, b, c, d, ref tail @ ..] = rem {
        h = h
            .wrapping_add(u32::from_le_bytes([a, b, c, d]).wrapping_mul(XXH32_P3))
            .rotate_left(17)
            .wrapping_mul(XXH32_P4);
        rem = tail;
    }
    while let &[b, ref tail @ ..] = rem {
        h = h
            .wrapping_add(u32::from(b).wrapping_mul(XXH32_P5))
            .rotate_left(11)
            .wrapping_mul(XXH32_P1);
        rem = tail;
    }
    h ^= h >> 15;
    h = h.wrapping_mul(XXH32_P2);
    h ^= h >> 13;
    h = h.wrapping_mul(XXH32_P3);
    h ^ (h >> 16)
}

/// One-shot 32-bit xxHash (`XXH32`) of `data` with `seed`.
#[inline]
#[must_use]
pub fn xxh32(data: &[u8], seed: u32) -> u32 {
    // Only streaming needs to stage a partial stripe between calls.
    let len = u64::try_from(data.len()).unwrap_or(0);
    if data.len() < 16 {
        return xxh32_finish(seed.wrapping_add(XXH32_P5), len, data);
    }
    let mut state = Xxh32::new(seed);
    let tail = state.consume_stripes(data);
    xxh32_finish(state.merge(), len, tail)
}

pub use blaze_zstd::xxh64::{Xxh64, xxh64};

#[cfg(test)]
mod tests {
    use blaze_own::{Vec as OwnVec, testing::heap};
    use blaze_sim::Config;

    use super::*;

    #[test]
    fn rfc4231_hmac_sha256_vectors() {
        let k1 = [0x0bu8; 20];
        let t1 = hmac_sha256(&k1, b"Hi There");
        let e1 = blaze_hex::decode_array::<32>(
            b"b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7",
        )
        .expect("hex");
        assert!(ct_eq(&t1, &e1));

        let t2 = hmac_sha256(b"Jefe", b"what do ya want for nothing?");
        let e2 = blaze_hex::decode_array::<32>(
            b"5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843",
        )
        .expect("hex");
        assert!(ct_eq(&t2, &e2));

        let k6 = [0xaau8; 131];
        let t6 = hmac_sha256(&k6, b"Test Using Larger Than Block-Size Key - Hash Key First");
        let e6 = blaze_hex::decode_array::<32>(
            b"60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54",
        )
        .expect("hex");
        assert!(ct_eq(&t6, &e6));

        let mut mac = HmacSha256::new(b"Jefe");
        mac.update(b"what do ya ");
        mac.update(b"want for nothing?");
        assert!(mac.verify(&e2));

        let mut flipped = e2;
        flipped[15] ^= 1;
        assert!(!ct_eq(&t2, &flipped));
    }

    #[test]
    fn property_streaming_hmac_matches_oneshot() {
        let h = heap();
        blaze_sim::check(Config::cases(128), |tape| {
            let klen = usize::try_from(tape.int_in(0..=96, "klen")).unwrap_or(0);
            let mlen = usize::try_from(tape.int_in(0..=128, "mlen")).unwrap_or(0);
            let mut key = OwnVec::new_in(h.alloc());
            for _ in 0..klen {
                key.push(u8::try_from(tape.below(256, "k")).unwrap_or(0));
            }
            let mut msg = OwnVec::new_in(h.alloc());
            for _ in 0..mlen {
                msg.push(u8::try_from(tape.below(256, "m")).unwrap_or(0));
            }
            let split = if mlen == 0 {
                0
            } else {
                usize::try_from(tape.below(u64::try_from(mlen).unwrap_or(0) + 1, "split"))
                    .unwrap_or(0)
            };
            let oneshot = hmac_sha256(key.as_slice(), msg.as_slice());
            let mut stream = HmacSha256::new(key.as_slice());
            stream.update(&msg.as_slice()[..split]);
            stream.update(&msg.as_slice()[split..]);
            assert!(stream.verify(&oneshot));
        });
    }

    #[test]
    fn xxh32_every_stripe_split() {
        let bytes = b"abcdefghijklmnoPqrstuvwxyz0123456789ABCDEFGHIJKLMN";
        for len in 0..bytes.len() {
            let input = &bytes[1..1 + len];
            for seed in [0, 0x1234_5678, u32::MAX] {
                let expected = xxh32(input, seed);
                for split in 0..=len {
                    let (head, tail) = input.split_at(split);
                    let mut state = Xxh32::new(seed);
                    state.update(head).update(tail);
                    assert_eq!(state.finish(), expected);
                }
            }
        }
    }

    #[test]
    fn xxh32_xxh64_and_crc32c_reference_vectors() {
        assert_eq!(xxh32(b"", 0), 0x02CC_5D05);
        assert_eq!(xxh32(b"abc", 0), 0x32D1_53FF);
        assert_eq!(xxh32(b"abcdefghijklmnopqrstuvwxyz", 0), 0x63A1_4D5F);
        assert_eq!(xxh64(b"", 0), 0xEF46_DB37_51D8_E999);
        assert_eq!(xxh64(b"hello zstd world!", 0) & 0xFFFF_FFFF, 0xB60C_1CA5);
        assert_eq!(crc32c(b"123456789"), 0xE306_9283);

        // Verify streaming matches one-shot across multi-stripe (>32B) input.
        let sample = b"The quick brown fox jumps over the lazy dog 0123456789!@#$%^&*()";
        let mut h32 = Xxh32::new(0x1234_5678);
        let mut h64 = Xxh64::new(0x1234_5678_9ABC_DEF0);
        for chunk in sample.chunks(7) {
            h32.update(chunk);
            h64.update(chunk);
        }
        assert_eq!(h32.finish(), xxh32(sample, 0x1234_5678));
        assert_eq!(h64.finish(), xxh64(sample, 0x1234_5678_9ABC_DEF0));
    }
}
