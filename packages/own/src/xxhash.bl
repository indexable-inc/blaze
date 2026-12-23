//! 64-bit xxHash (`XXH64`) kernels backing `blaze-zstd`
//! (RFC 8878 content checksums) and `bstd::digest`.
//!
//! Each 32-byte stripe holds four little-endian lanes. Grouping bytes into arrays
//! keeps the four accumulators independent and accepts any input alignment.

use crate::Int;

const PRIME64_1: u64 = 0x9E37_79B1_85EB_CA87;
const PRIME64_2: u64 = 0xC2B2_AE3D_27D4_EB4F;
const PRIME64_3: u64 = 0x1656_67B1_9E37_79F9;
const PRIME64_4: u64 = 0x85EB_CA77_C2B2_AE63;
const PRIME64_5: u64 = 0x27D4_EB2F_1656_67C5;

#[inline(always)]
const fn round(acc: u64, input: u64) -> u64 {
    acc.wrapping_add(input.wrapping_mul(PRIME64_2))
        .rotate_left(31)
        .wrapping_mul(PRIME64_1)
}

#[inline(always)]
const fn merge_round(acc: u64, val: u64) -> u64 {
    let v = round(0, val);
    (acc ^ v).wrapping_mul(PRIME64_1).wrapping_add(PRIME64_4)
}

#[inline(always)]
const fn avalanche(mut h: u64) -> u64 {
    h ^= h >> 33;
    h = h.wrapping_mul(PRIME64_2);
    h ^= h >> 29;
    h = h.wrapping_mul(PRIME64_3);
    h ^= h >> 32;
    h
}

/// Process every complete 32-byte stripe in `data` into the four XXH64 streaming accumulators `v`
/// (`[v1, v2, v3, v4]`), returning the number of bytes consumed (`(data.len() / 32) * 32`).
///
/// Any trailing `< 32` bytes in `data[consumed..]` are left untouched for the caller's streaming
/// tail buffer.
#[inline]
pub fn xxhash64_stripes(v: &mut [u64; 4], data: &[u8]) -> usize {
    let mut stripes = data.chunks_exact(32);
    for stripe in &mut stripes {
        for (acc, lane) in v.iter_mut().zip(stripe.chunks_exact(8)) {
            let mut word = [0; 8];
            word.copy_from_slice(lane);
            *acc = round(*acc, u64::from_le_bytes(word));
        }
    }
    data.len() - stripes.remainder().len()
}

/// Compute the canonical one-shot 64-bit xxHash (`XXH64`) of `data` with `seed`.
#[inline]
#[must_use]
pub fn xxhash64_slice(data: &[u8], seed: u64) -> u64 {
    let len = data.len();
    let mut state = Xxh64::new(seed);
    state.total_len = len.widen_to::<u64>();
    let consumed = xxhash64_stripes(&mut state.v, data);
    state.finish_with_tail(data.get(consumed..).unwrap_or(&[]))
}

/// Streaming 64-bit xxHash (`XXH64`), used by RFC 8878 Zstandard content checksums and
/// `bstd::digest`.
#[derive(Clone, Copy, Debug)]
pub struct Xxh64 {
    seed: u64,
    total_len: u64,
    v: [u64; 4],
    buf: [u8; 32],
    buf_len: usize,
}

impl Xxh64 {
    /// Initialize a streaming `XXH64` hasher with `seed`.
    #[inline]
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            seed,
            total_len: 0,
            v: [
                seed.wrapping_add(PRIME64_1).wrapping_add(PRIME64_2),
                seed.wrapping_add(PRIME64_2),
                seed,
                seed.wrapping_sub(PRIME64_1),
            ],
            buf: [0u8; 32],
            buf_len: 0,
        }
    }

    /// Feed `bytes` into the hasher.
    pub fn update(&mut self, mut bytes: &[u8]) -> &mut Self {
        self.total_len = self.total_len.wrapping_add(bytes.len().widen_to::<u64>());

        if self.buf_len > 0 {
            let need = 32usize.saturating_sub(self.buf_len);
            if bytes.len() < need {
                if let Some(dst) = self.buf.get_mut(self.buf_len..self.buf_len + bytes.len()) {
                    dst.copy_from_slice(bytes);
                }
                self.buf_len += bytes.len();
                return self;
            }
            let (head, tail) = bytes.split_at(need);
            if let Some(dst) = self.buf.get_mut(self.buf_len..) {
                dst.copy_from_slice(head);
            }
            let _ = xxhash64_stripes(&mut self.v, &self.buf);
            self.buf_len = 0;
            bytes = tail;
        }

        let consumed = xxhash64_stripes(&mut self.v, bytes);
        let rem = bytes.get(consumed..).unwrap_or(&[]);
        if !rem.is_empty() {
            if let Some(dst) = self.buf.get_mut(..rem.len()) {
                dst.copy_from_slice(rem);
            }
            self.buf_len = rem.len();
        }
        self
    }

    /// Finalize and return the 64-bit `XXH64` hash without consuming the hasher state.
    #[must_use]
    pub fn finish(&self) -> u64 {
        self.finish_with_tail(self.buf.get(..self.buf_len).unwrap_or(&[]))
    }

    #[inline]
    fn finish_with_tail(&self, tail: &[u8]) -> u64 {
        let [v1, v2, v3, v4] = self.v;
        let mut h = if self.total_len >= 32 {
            let acc = v1
                .rotate_left(1)
                .wrapping_add(v2.rotate_left(7))
                .wrapping_add(v3.rotate_left(12))
                .wrapping_add(v4.rotate_left(18));
            let acc = merge_round(acc, v1);
            let acc = merge_round(acc, v2);
            let acc = merge_round(acc, v3);
            merge_round(acc, v4)
        } else {
            self.seed.wrapping_add(PRIME64_5)
        };
        h = h.wrapping_add(self.total_len);

        let mut lanes = tail.chunks_exact(8);
        for lane in &mut lanes {
            let mut word = [0; 8];
            word.copy_from_slice(lane);
            let k1 = round(0, u64::from_le_bytes(word));
            h = (h ^ k1)
                .rotate_left(27)
                .wrapping_mul(PRIME64_1)
                .wrapping_add(PRIME64_4);
        }
        let mut rem = lanes.remainder();
        if rem.len() >= 4 {
            let (head, rest) = rem.split_at(4);
            let mut word = [0u8; 4];
            word.copy_from_slice(head);
            h = (h ^ u64::from(u32::from_le_bytes(word)).wrapping_mul(PRIME64_1))
                .rotate_left(23)
                .wrapping_mul(PRIME64_2)
                .wrapping_add(PRIME64_3);
            rem = rest;
        }
        for &b in rem {
            h = (h ^ u64::from(b).wrapping_mul(PRIME64_5))
                .rotate_left(11)
                .wrapping_mul(PRIME64_1);
        }

        avalanche(h)
    }
}

/// Compute the canonical one-shot 64-bit xxHash (`XXH64`) of `bytes` with `seed`.
#[inline]
#[must_use]
pub fn xxh64(bytes: &[u8], seed: u64) -> u64 {
    xxhash64_slice(bytes, seed)
}

#[cfg(test)]
mod tests {
    use super::{PRIME64_1, Xxh64, xxh64, xxhash64_slice, xxhash64_stripes};
    use crate::Int;

    fn fill_pattern(buf: &mut [u8]) {
        for (i, slot) in buf.iter_mut().enumerate() {
            *slot = (i.wrapping_mul(31).wrapping_add(7) & 0xFF).truncate_to::<u8>();
        }
    }

    fn stream_xxhash64(data: &[u8], seed: u64, chunk_size: usize) -> u64 {
        let mut hasher = Xxh64::new(seed);
        let step = chunk_size.max(1);
        let mut pos = 0usize;
        while pos < data.len() {
            let end = pos.saturating_add(step).min(data.len());
            let chunk = data.get(pos..end).unwrap_or(&[]);
            hasher.update(chunk);
            pos = end;
        }
        hasher.finish()
    }

    #[test]
    fn xxhash64_standard_and_boundary_vectors() {
        assert_eq!(xxhash64_slice(b"", 0), 0xEF46_DB37_51D8_E999);
        assert_eq!(xxhash64_slice(b"", 2_654_435_761), 0xAC75_FDA2_929B_17EF);
        assert_eq!(xxhash64_slice(b"a", 0), 0xD24E_C4F1_A98C_6E5B);
        assert_eq!(xxhash64_slice(b"hello", 0), 0x26C7_827D_889F_6DA3);
        assert_eq!(
            xxhash64_slice(b"hello", 0x1234_5678_9ABC_DEF0),
            0xF9D3_F097_0DAB_1E3E
        );

        // RFC 8878 / C zstd 1.5.7 low-32-bit content checksum cross-checks.
        assert_eq!(xxhash64_slice(b"hello zstd world!", 0) & 0xFFFF_FFFF, 0xB60C_1CA5);
        let rle_4k = [b'A'; 4_096];
        assert_eq!(xxhash64_slice(&rle_4k, 0) & 0xFFFF_FFFF, 0x6D2B_58C3);

        // Exact stripe boundary vectors: 31B, 32B, 33B, 64B, 1000B.
        let mut pat = [0u8; 1_000];
        fill_pattern(&mut pat);

        assert_eq!(xxhash64_slice(&pat[..31], 0), 0x4A74_F3A1_A39A_D4A1);
        assert_eq!(xxhash64_slice(&pat[..31], PRIME64_1), 0x659E_C2B1_252D_56F5);
        assert_eq!(xxhash64_slice(&pat[..32], 0), 0x8D57_D6A4_671C_C43D);
        assert_eq!(xxhash64_slice(&pat[..32], PRIME64_1), 0xF113_D245_7128_CF6D);
        assert_eq!(xxhash64_slice(&pat[..33], 0), 0x62C9_FD21_ED85_7664);
        assert_eq!(xxhash64_slice(&pat[..33], PRIME64_1), 0x8457_5B86_0242_FE41);
        assert_eq!(xxhash64_slice(&pat[..64], 0), 0x7BBA_BBC4_5729_D17E);
        assert_eq!(xxhash64_slice(&pat[..64], PRIME64_1), 0xEA2D_5E8A_98BE_C153);
        assert_eq!(xxhash64_slice(&pat, 0), 0x9959_4F48_2804_3D35);
        assert_eq!(xxhash64_slice(&pat, PRIME64_1), 0xD79C_60B9_4F81_CBF0);
    }

    #[test]
    fn xxhash64_stripes_leave_every_partial_stripe_unconsumed() {
        let mut raw = [0u8; 64];
        fill_pattern(&mut raw);
        let mut expected = [1, 2, 3, 4];
        assert_eq!(xxhash64_stripes(&mut expected, &raw[1..33]), 32);
        for tail_len in 0..32 {
            let mut v = [1, 2, 3, 4];
            assert_eq!(xxhash64_stripes(&mut v, &raw[1..33 + tail_len]), 32);
            assert_eq!(v, expected);
        }
    }

    #[test]
    fn xxhash64_streaming_and_unaligned_agreement() {
        let mut raw = [0u8; 1_008];
        fill_pattern(&mut raw);

        // Short inputs (< 32B) must leave accumulators unchanged and return 0 consumed.
        let init_v = [1u64, 2, 3, 4];
        for len in 0..32usize {
            let mut v = init_v;
            assert_eq!(xxhash64_stripes(&mut v, &raw[..len]), 0);
            assert_eq!(v, init_v);
        }

        let seeds = [0u64, PRIME64_1, 0xDEAD_BEEF_CAFE_BABE];
        let chunk_sizes = [1usize, 3, 7, 13, 31, 32, 33, 64, 97];
        let lengths = [0usize, 1, 3, 4, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 127, 128, 129, 1_000];

        for &seed in &seeds {
            for &len in &lengths {
                // Test every misalignment offset 0..8 mod 8.
                for align in 0..8usize {
                    let slice = &raw[align..align + len];
                    let oneshot = xxhash64_slice(slice, seed);
                    assert_eq!(xxh64(slice, seed), oneshot);
                    for &chunk in &chunk_sizes {
                        assert_eq!(
                            stream_xxhash64(slice, seed, chunk),
                            oneshot,
                            "mismatch for seed={seed:#x} len={len} align={align} chunk={chunk}"
                        );
                    }
                }
            }
        }
    }
}
