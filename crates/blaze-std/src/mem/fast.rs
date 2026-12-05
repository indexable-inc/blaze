//! Zero-overhead performance primitives in `bstd::mem`: `#![no_std]`, zero-`unsafe` primitives
//! (`const fn` O(1) discriminant bitsets, O(log log N) safeguarded interpolation search over
//! uniform digests, and portable SIMD scans).

use core::cmp::Ordering;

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
        assert!(bit < W * 64, "KindSet bit index out of range");
        self.words[bit >> 6] |= 1u64 << (bit & 63);
        self
    }

    /// Returns a copy with every bit in `lo..=hi` set.
    pub const fn with_range(mut self, lo: usize, hi: usize) -> Self {
        assert!(lo <= hi && hi < W * 64, "KindSet range out of bounds");
        let mut b = lo;
        while b <= hi {
            self.words[b >> 6] |= 1u64 << (b & 63);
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

    /// Number of bits set.
    pub const fn count(&self) -> u32 {
        let mut total = 0u32;
        let mut i = 0;
        while i < W {
            total += self.words[i].count_ones();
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
                let num = u128::from(target_prefix - lo_p) * u128::from((span - 1) as u64);
                let den = u128::from(hi_p - lo_p);
                let guess = lo + (num / den) as usize;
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

// ---- Portable zero-unsafe SIMD primitives (NEON on Apple Silicon / Graviton, AVX2/AVX-512 on EPYC)

use core::simd::{Select as _, Simd, cmp::SimdPartialEq as _};

/// Finds the first index in `haystack` equal to any of the four delimiter bytes `(b0, b1, b2, b3)`
/// using 32-byte portable SIMD vectors (`core::simd::Simd<u8, 32>`). Zero `unsafe`.
#[inline]
pub fn simd_find_byte_any4(haystack: &[u8], b0: u8, b1: u8, b2: u8, b3: u8) -> Option<usize> {
    const LANES: usize = 32;
    let v0 = Simd::<u8, LANES>::splat(b0);
    let v1 = Simd::<u8, LANES>::splat(b1);
    let v2 = Simd::<u8, LANES>::splat(b2);
    let v3 = Simd::<u8, LANES>::splat(b3);

    let chunks = haystack.chunks_exact(LANES);
    let rem_start = haystack.len() - chunks.remainder().len();
    for (idx, chunk) in chunks.enumerate() {
        let v = Simd::<u8, LANES>::from_slice(chunk);
        let mask = v.simd_eq(v0) | v.simd_eq(v1) | v.simd_eq(v2) | v.simd_eq(v3);
        let bits = mask.to_bitmask();
        if bits != 0 {
            return Some(idx * LANES + bits.trailing_zeros() as usize);
        }
    }
    for (off, &byte) in haystack[rem_start..].iter().enumerate() {
        if byte == b0 || byte == b1 || byte == b2 || byte == b3 {
            return Some(rem_start + off);
        }
    }
    None
}

/// Counts occurrences of `needle` in `haystack` using 32-byte SIMD with 255-block vector
/// accumulation (amortizing horizontal reductions to once per 8,160 bytes). Zero `unsafe`.
#[inline]
pub fn simd_count_byte(haystack: &[u8], needle: u8) -> usize {
    const LANES: usize = 32;
    let target = Simd::<u8, LANES>::splat(needle);
    let ones = Simd::<u8, LANES>::splat(1);
    let zeros = Simd::<u8, LANES>::splat(0);

    let mut total = 0usize;
    let mut chunks = haystack.chunks_exact(LANES);
    loop {
        let mut acc = zeros;
        let mut block = 0usize;
        while block < 255 {
            let Some(chunk) = chunks.next() else {
                break;
            };
            let v = Simd::<u8, LANES>::from_slice(chunk);
            acc += v.simd_eq(target).select(ones, zeros);
            block += 1;
        }
        if block == 0 {
            break;
        }
        // Horizontal sum of 32 lanes (each lane <= 255, total <= 8160).
        let arr = acc.to_array();
        let mut s = 0usize;
        for &x in &arr {
            s += usize::from(x);
        }
        total += s;
        if block < 255 {
            break;
        }
    }
    for &b in chunks.remainder() {
        total += usize::from(b == needle);
    }
    total
}

/// Returns the index of the first differing byte between `a` and `b` (or `a.len().min(b.len())`
/// if one is a prefix of the other) using 32-byte SIMD vectors. Zero `unsafe`.
#[inline]
pub fn simd_mismatch(a: &[u8], b: &[u8]) -> usize {
    const LANES: usize = 32;
    let len = a.len().min(b.len());
    let mut i = 0usize;
    while i + LANES <= len {
        let va = Simd::<u8, LANES>::from_slice(&a[i..i + LANES]);
        let vb = Simd::<u8, LANES>::from_slice(&b[i..i + LANES]);
        let diff = va.simd_ne(vb).to_bitmask();
        if diff != 0 {
            return i + diff.trailing_zeros() as usize;
        }
        i += LANES;
    }
    while i < len {
        if a[i] != b[i] {
            return i;
        }
        i += 1;
    }
    len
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
