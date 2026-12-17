//! Pure `#![no_std]` 256-bit trigram Bloom filter packing for single-dispatch GPU screening.
//!
//! Each document (text, PDF extract, subtitle, source file) packs into 32 bytes (`[UVec4; 2]`),
//! enabling 500,000+ documents to fit in ~16 MiB of GPU storage memory for one compute pass.

use gpu::prelude::{UVec4, uvec4};

/// Maximum number of query clauses evaluated per `trigram_bloom_filter` dispatch.
///
/// Each clause occupies one bit in the output `u32` match bitmask (bits `0..8`).
pub const MAX_BLOOM_CLAUSES: u32 = 8;

/// Number of `UVec4` words per 256-bit Bloom signature (`2 * 128 = 256` bits).
pub const BLOOM_WORDS_UVEC4: usize = 2;

/// Computes the two independent bit positions in `0..256` for a 3-byte ASCII-lowercased trigram.
///
/// Uses a Murmur3-style 32-bit bijective finalizer over the packed 24-bit trigram.
#[inline]
pub const fn trigram_bits(b0: u8, b1: u8, b2: u8) -> (u32, u32) {
    let tri = u32::from_le_bytes([
        b0.to_ascii_lowercase(),
        b1.to_ascii_lowercase(),
        b2.to_ascii_lowercase(),
        0,
    ]);

    let mut h = tri.wrapping_mul(0x9e37_79b1);
    h ^= h >> 16;
    h = h.wrapping_mul(0x85eb_ca6b);
    h ^= h >> 13;
    h = h.wrapping_mul(0xc2b2_ae35);
    h ^= h >> 16;

    let bit0 = h & 0xff;
    let bit1 = (h >> 8) & 0xff;
    (bit0, bit1)
}

#[inline]
fn set_bit_256(words: &mut [u32; 8], bit: u32) {
    let word_idx = blaze_int::idx(bit >> 5);
    let lane_bit = bit & 31;
    if let Some(slot) = words.get_mut(word_idx) {
        *slot |= 1u32 << lane_bit;
    }
}

#[inline]
const fn words_to_uvec4_pair(w: [u32; 8]) -> [UVec4; 2] {
    let [a, b, c, d, e, f, g, h] = w;
    [uvec4(a, b, c, d), uvec4(e, f, g, h)]
}

#[inline]
fn pack_trigram_words_into(bytes: &[u8], words: &mut [u32; 8]) {
    for window in bytes.windows(3) {
        let &[a, b, c] = window else { return };
        let (bit0, bit1) = trigram_bits(a, b, c);
        set_bit_256(words, bit0);
        set_bit_256(words, bit1);
    }
}

/// Packs all ASCII-case-insensitive byte trigrams of `bytes` into a 256-bit Bloom signature
/// stored as `[UVec4; 2]` (32 bytes, matching the GPU buffer layout of `trigram_bloom_filter`).
///
/// Inputs shorter than 3 bytes contain no trigrams and return an all-zero signature.
pub fn pack_trigram_bloom_256(bytes: &[u8]) -> [UVec4; 2] {
    let mut words = [0u32; 8];
    pack_trigram_words_into(bytes, &mut words);
    words_to_uvec4_pair(words)
}

/// Packs a NUL-separated stream of byte segments (e.g. path + title + content chunks) into one
/// 256-bit Bloom signature without creating spurious cross-boundary trigrams, using SIMD
/// `blaze_memchr` to locate NUL boundaries.
pub fn pack_trigram_bloom_256_nul_separated(bytes: &[u8]) -> [UVec4; 2] {
    let mut words = [0u32; 8];
    let mut start = 0usize;
    // memchr_iter yields strictly increasing indices into this same slice.
    // Thus start <= nul_pos < bytes.len(), including adjacent separators.
    for nul_pos in blaze_memchr::memchr_iter(0, bytes) {
        if let Some(segment) = bytes.get(start..nul_pos) {
            pack_trigram_words_into(segment, &mut words);
        }
        start = nul_pos + 1;
    }
    if let Some(tail) = bytes.get(start..) {
        pack_trigram_words_into(tail, &mut words);
    }
    words_to_uvec4_pair(words)
}

/// Builds a 256-bit conjunctive query clause mask by bitwise-ORing the trigram Bloom signatures
/// of all `terms` in the clause.
///
/// Terms shorter than 3 bytes contribute zero bits, preserving the Bloom filter's zero false
/// negative guarantee for substring matching.
pub fn clause_mask_256(terms: &[&[u8]]) -> [UVec4; 2] {
    let mut acc0 = UVec4::splat(0);
    let mut acc1 = UVec4::splat(0);
    for term in terms {
        let [w0, w1] = pack_trigram_bloom_256(term);
        acc0 |= w0;
        acc1 |= w1;
    }
    [acc0, acc1]
}

/// Exact scalar reference test for whether 256-bit document signature `doc` contains every bit
/// required by `clause_mask`.
#[inline]
pub fn bloom_contains_256(doc: [UVec4; 2], clause_mask: [UVec4; 2]) -> bool {
    let [d0, d1] = doc;
    let [m0, m1] = clause_mask;
    let miss0 = m0 ^ (d0 & m0);
    let miss1 = m1 ^ (d1 & m1);
    let miss = miss0 | miss1;
    ((miss.x | miss.y) | (miss.z | miss.w)) == 0
}
