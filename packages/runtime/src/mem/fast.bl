//! Zero-overhead performance primitives in `blaze_runtime::mem`: `#![no_std]`, zero-`unsafe` primitives
//! (`const fn` O(1) discriminant bitsets, O(log log N) safeguarded interpolation search over
//! uniform digests, native SIMD byte scans, and a portable SIMD prefix sum).

use blaze_int::Int;
use core::cmp::Ordering;
use core::simd::Simd;

// ---------------------------------------------------------------------------------------------
// KindSet: compile-time `const fn` O(1) bitset for enum discriminants and ASCII byte classes.
// ---------------------------------------------------------------------------------------------

/// A fixed-size `const fn` bitset over `W * 64` dense integer kinds (e.g. `KindSet<4>` covers
/// 256 syntax kinds or all byte values). Replaces 15–20-branch `matches!` chains with one shift
/// and one bit test.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct KindSet<const W: usize> {
    words: [u64; W],
}

impl<const W: usize> KindSet<W> {
    /// Empty bitset.
    pub const fn empty() -> Self {
        Self { words: [0u64; W] }
    }

    /// Returns a copy with `bit` set. Panics (compile error in `const`) if `bit >= W * 64`.
    pub const fn with(mut self, bit: usize) -> Self {
        assert!((bit >> 6) < W, "KindSet bit index out of range");
        self.words[bit >> 6] |= 1u64 << (bit & 63);
        self
    }

    /// Returns a copy with every bit in `lo..=hi` set.
    pub const fn with_range(mut self, lo: usize, hi: usize) -> Self {
        assert!(lo <= hi && (hi >> 6) < W, "KindSet range out of bounds");
        let mut b = lo;
        loop {
            self.words[b >> 6] |= 1u64 << (b & 63);
            if b == hi {
                break;
            }
            b += 1;
        }
        self
    }

    /// Bitwise union of two sets.
    pub const fn union(mut self, other: Self) -> Self {
        let mut i = 0;
        while i < W {
            self.words[i] |= other.words[i];
            i += 1;
        }
        self
    }

    /// O(1) membership test (returns `false` for indices `>= W * 64`).
    #[inline(always)]
    pub const fn contains(&self, bit: usize) -> bool {
        let word = bit >> 6;
        if word >= W {
            return false;
        }
        (self.words[word] & (1u64 << (bit & 63))) != 0
    }

    /// Number of bits set, saturated at `u32::MAX`.
    pub const fn count(&self) -> u32 {
        let mut total = 0u32;
        let mut i = 0;
        while i < W {
            total = total.saturating_add(self.words[i].count_ones());
            i += 1;
        }
        total
    }
}

// ---------------------------------------------------------------------------------------------
// Safeguarded Interpolation Search: O(log log N) on uniform hash/BLAKE3 columns, O(log N) worst.
// ---------------------------------------------------------------------------------------------

/// Safeguarded interpolation search over a sorted slice whose keys have a roughly uniform `u64`
/// big-endian prefix (such as BLAKE3 `ContentId` or `Digest` columns).
///
/// - Average complexity on uniform hashes: **`O(log log N)`** (~1–2 cache misses on a 64 KiB page).
/// - Worst-case complexity on adversarial/skewed keys: strictly **`O(log N)`** (falls back to
///   binary search whenever `span <= 8`, prefixes collide, or 3 consecutive probes fail to halve).
/// - Returns `Ok(idx)` when found or `Err(insert_pos)` matching `slice::binary_search_by`.
pub fn interp_search_by_prefix<T>(
    slice: &[T],
    target_prefix: u64,
    mut prefix_of: impl FnMut(&T) -> u64,
    mut cmp: impl FnMut(&T) -> Ordering,
) -> Result<usize, usize> {
    let mut lo = 0usize;
    let mut hi = slice.len();
    let mut stale = 0u8;

    while lo < hi {
        let span = hi - lo;
        let mid = if span <= 8 || stale >= 3 {
            lo + span / 2
        } else {
            let lo_p = prefix_of(&slice[lo]);
            let hi_p = prefix_of(&slice[hi - 1]);
            if target_prefix < lo_p {
                return Err(lo);
            }
            if target_prefix > hi_p {
                return Err(hi);
            }
            if hi_p == lo_p {
                lo + span / 2
            } else {
                let num = u128::from(target_prefix - lo_p) * (span - 1).widen_to::<u128>();
                let den = u128::from(hi_p - lo_p);
                // The target lies between the endpoints, so the quotient is at most span - 1.
                let guess = lo + (num / den).truncate_to::<usize>();
                guess.clamp(lo, hi - 1)
            }
        };

        match cmp(&slice[mid]) {
            Ordering::Equal => return Ok(mid),
            Ordering::Less => {
                let next_lo = mid + 1;
                if hi - next_lo > span / 2 {
                    stale = stale.saturating_add(1);
                } else {
                    stale = 0;
                }
                lo = next_lo;
            }
            Ordering::Greater => {
                if mid - lo > span / 2 {
                    stale = stale.saturating_add(1);
                } else {
                    stale = 0;
                }
                hi = mid;
            }
        }
    }
    Err(lo)
}

/// Finds the first index in `haystack` equal to any of the four delimiter bytes.
#[inline]
pub fn simd_find_byte_any4(haystack: &[u8], b0: u8, b1: u8, b2: u8, b3: u8) -> Option<usize> {
    blaze_memchr::simd::find_byte4(haystack, b0, b1, b2, b3)
}

/// Counts occurrences of `needle` in `haystack`.
#[inline]
pub fn simd_count_byte(haystack: &[u8], needle: u8) -> usize {
    blaze_memchr::simd::count_byte(haystack, needle)
}

/// Returns the index of the first differing byte between `a` and `b` (or `a.len().min(b.len())`
/// if one is a prefix of the other).
#[inline]
pub fn simd_mismatch(a: &[u8], b: &[u8]) -> usize {
    blaze_memchr::simd::common_prefix_len(a, b)
}

/// In-place inclusive wrapping prefix sum over `values` using 8-wide SIMD Hillis-Steele
/// in-register scans (for building CSR offset tables at 8 `u32`s per vector step). Zero `unsafe`.
#[inline]
pub fn simd_prefix_sum_u32(values: &mut [u32]) {
    const LANES: usize = 8;
    let mut carry = 0u32;
    let mut chunks = values.chunks_exact_mut(LANES);
    for chunk in &mut chunks {
        let mut v = Simd::<u32, LANES>::from_slice(chunk);
        // Step 1: shift by 1
        let s1 = Simd::<u32, LANES>::from_array([0, v[0], v[1], v[2], v[3], v[4], v[5], v[6]]);
        v += s1;
        // Step 2: shift by 2
        let s2 = Simd::<u32, LANES>::from_array([0, 0, v[0], v[1], v[2], v[3], v[4], v[5]]);
        v += s2;
        // Step 3: shift by 4
        let s4 = Simd::<u32, LANES>::from_array([0, 0, 0, 0, v[0], v[1], v[2], v[3]]);
        v += s4;
        v += Simd::<u32, LANES>::splat(carry);
        carry = v[LANES - 1];
        chunk.copy_from_slice(&v.to_array());
    }
    for slot in chunks.into_remainder() {
        carry = carry.wrapping_add(*slot);
        *slot = carry;
    }
}
