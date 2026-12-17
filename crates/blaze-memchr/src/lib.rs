//! Hardware-specific byte scanning and the memchr-compatible search API.
//!
//! The [`simd`] module picks NEON, AVX2, SSE2, or SWAR at compile time. The
//! substring search uses its byte chunks to reject starts whose first or last
//! byte differs before comparing the interior. Dense candidates for long
//! needles switch to linear-time Two-Way search.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![deny(unsafe_code)]
#![cfg_attr(
    not(any(
        target_arch = "x86_64",
        all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"),
    )),
    forbid(unsafe_code)
)]
#![blaze::trust(unsafe, reason = "audited NEON/SSE2/AVX2 SIMD intrinsics isolated inside simd::{neon, x86} with explicit SAFETY invariants")]

#[cfg(test)]
extern crate alloc;

pub mod simd;

#[cfg(test)]
mod tests;

pub use blaze_int;

/// Entry points for comparing the selected backend and portable SWAR.
#[doc(hidden)]
pub mod paths {
    #[inline(never)]
    pub fn native(needle: u8, haystack: &[u8]) -> Option<usize> {
        crate::simd::find_byte(haystack, needle)
    }

    #[inline(never)]
    pub fn word(needle: u8, haystack: &[u8]) -> Option<usize> {
        crate::simd::swar::find_byte(haystack, needle)
    }

    /// Compatibility entry point for the former 16-lane portable search.
    /// Uses the canonical portable SWAR scanner.
    #[inline(never)]
    pub fn portable_16(needle: u8, haystack: &[u8]) -> Option<usize> {
        crate::simd::swar::find_byte(haystack, needle)
    }

    /// Compatibility entry point for the former 32-lane portable search.
    /// Uses the canonical portable SWAR scanner.
    #[inline(never)]
    pub fn portable_32(needle: u8, haystack: &[u8]) -> Option<usize> {
        crate::simd::swar::find_byte(haystack, needle)
    }
}

/// Start and period of the maximal suffix under one of the two byte orders.
/// Both starts advance monotonically. Equal runs reuse the known period.
fn maximal_suffix(needle: &[u8], reverse: bool) -> (usize, usize) {
    let (mut best, mut candidate, mut offset, mut period) = (0, 1, 0, 1);
    while let (Some(&a), Some(&b)) = (needle.get(best + offset), needle.get(candidate + offset)) {
        if a == b {
            offset += 1;
            if offset == period {
                candidate += period;
                offset = 0;
            }
        } else if (a < b) != reverse {
            best = candidate;
            candidate += 1;
            offset = 0;
            period = 1;
        } else {
            candidate += offset + 1;
            offset = 0;
            period = candidate - best;
        }
    }
    (best, period)
}

/// Crochemore–Perrin Two-Way search, with constant auxiliary space.
fn find_two_way(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    let last = haystack.len().checked_sub(needle.len())?;
    // The later maximal suffix gives a critical split. If its period extends
    // across the left half, shifting by it preserves a known prefix. Each
    // suffix period is at most the suffix length, so cut + period fits.
    let forward = maximal_suffix(needle, false);
    let reverse = maximal_suffix(needle, true);
    let (cut, period) = if forward.0 >= reverse.0 { forward } else { reverse };
    let (shift, overlap) = if needle.get(..cut)? == needle.get(period..period + cut)? {
        (period, needle.len() - period)
    } else {
        (cut.max(needle.len() - cut) + 1, 0)
    };

    let mut start = 0;
    let mut known = 0;
    while start <= last {
        let window = haystack.get(start..start + needle.len())?;
        let right = cut.max(known);
        let end = right + simd::common_prefix_len(window.get(right..)?, needle.get(right..)?);
        if end < needle.len() {
            // A right-side mismatch rules out all intervening starts.
            start += end - cut + 1;
            known = 0;
        } else if known >= cut || window.get(known..cut)? == needle.get(known..cut)? {
            return Some(start);
        } else {
            start += shift;
            known = overlap;
        }
    }
    None
}

/// The first start of the needle in the haystack, or 0 for an empty needle.
#[inline]
fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    use simd::ByteChunk;

    let Some(&first) = needle.first() else { return Some(0) };
    if let [byte] = needle {
        return simd::find_byte(haystack, *byte);
    }
    let last = needle.len() - 1;
    let last_byte = *needle.last()?;
    // Each pair of loads classifies one full chunk of candidate starts.
    let firsts = haystack.get(..haystack.len().checked_sub(last)?)?;
    let lasts = haystack.get(last..)?;
    let inner = needle.get(1..last)?;
    let first_byte = ByteChunk::splat(first);
    let last_byte = ByteChunk::splat(last_byte);

    // Short comparisons cost at most one chunk. For longer needles bound
    // failed comparisons to one chunk of candidates plus the current block.
    let mut budget = ByteChunk::WIDTH;
    let mut at = 0;
    for (a, b) in firsts.chunks_exact(ByteChunk::WIDTH).zip(lasts.chunks_exact(ByteChunk::WIDTH)) {
        let a = ByteChunk::load_unaligned(a)?;
        let b = ByteChunk::load_unaligned(b)?;
        let mask = a.eq(first_byte).and(b.eq(last_byte)).to_mask();
        let mut found = None;
        mask.for_each_set(at, |start| {
            if found.is_none() && haystack.get(start + 1..start + last) == Some(inner) {
                found = Some(start);
            }
        });
        if found.is_some() {
            return found;
        }
        at += ByteChunk::WIDTH;
        if needle.len() > ByteChunk::WIDTH {
            budget = budget.saturating_sub(mask.count_ones());
            if budget == 0 {
                return Some(at + find_two_way(haystack.get(at..)?, needle)?);
            }
        }
    }
    (at..firsts.len()).find(|&start| haystack.get(start..start + needle.len()) == Some(needle))
}

/// The first `needle` in `haystack`.
#[inline]
pub fn memchr(needle: u8, haystack: &[u8]) -> Option<usize> {
    simd::find_byte(haystack, needle)
}

/// The first byte of `haystack` that is `a` or `b`.
#[inline]
pub fn memchr2(a: u8, b: u8, haystack: &[u8]) -> Option<usize> {
    simd::find_byte2(haystack, a, b)
}

/// The first byte of `haystack` that is `a`, `b` or `c`.
#[inline]
pub fn memchr3(a: u8, b: u8, c: u8, haystack: &[u8]) -> Option<usize> {
    simd::find_byte3(haystack, a, b, c)
}

/// The last `needle` in `haystack`.
#[inline]
pub fn memrchr(needle: u8, haystack: &[u8]) -> Option<usize> {
    simd::rfind_byte(haystack, needle)
}

/// The last byte of `haystack` that is `a` or `b`.
#[inline]
pub fn memrchr2(a: u8, b: u8, haystack: &[u8]) -> Option<usize> {
    simd::rfind_byte2(haystack, a, b)
}

/// The last byte of `haystack` that is `a`, `b` or `c`.
#[inline]
pub fn memrchr3(a: u8, b: u8, c: u8, haystack: &[u8]) -> Option<usize> {
    simd::rfind_byte3(haystack, a, b, c)
}

/// Every `needle` in `haystack`, by position, from either end.
#[inline]
pub fn memchr_iter(needle: u8, haystack: &[u8]) -> Memchr<'_> {
    Memchr { needle, haystack, start: 0, end: haystack.len() }
}

/// The iterator of [`memchr_iter`]: the positions of one byte in `start..end`, the part not yet
/// yielded from either end.
#[derive(Clone, Debug)]
pub struct Memchr<'h> {
    needle: u8,
    haystack: &'h [u8],
    start: usize,
    end: usize,
}

impl Iterator for Memchr<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        let Some(offset) = memchr(self.needle, self.haystack.get(self.start..self.end)?) else {
            self.start = self.end;
            return None;
        };
        let at = self.start + offset;
        self.start = at + 1;
        Some(at)
    }
}

impl DoubleEndedIterator for Memchr<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<usize> {
        let Some(offset) = memrchr(self.needle, self.haystack.get(self.start..self.end)?) else {
            self.start = self.end;
            return None;
        };
        let at = self.start + offset;
        self.end = at;
        Some(at)
    }
}

impl core::iter::FusedIterator for Memchr<'_> {}

/// Byte strings in byte strings.
pub mod memmem {
    use crate::find_bytes;

    /// The first start of `needle` in `haystack`; an empty needle is at 0.
    #[inline]
    pub fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
        find_bytes(haystack, needle)
    }

    /// The starts of `needle` in `haystack` that do not overlap, first to last; an empty needle
    /// is at every position, the end included.
    #[inline]
    pub fn find_iter<'h, 'n, N: ?Sized + AsRef<[u8]>>(
        haystack: &'h [u8],
        needle: &'n N,
    ) -> FindIter<'h, 'n> {
        FindIter { haystack, needle: needle.as_ref(), at: 0 }
    }

    /// The iterator of [`find_iter`]; `at` is where the next search starts.
    #[derive(Clone, Debug)]
    pub struct FindIter<'h, 'n> {
        haystack: &'h [u8],
        needle: &'n [u8],
        at: usize,
    }

    impl Iterator for FindIter<'_, '_> {
        type Item = usize;

        #[inline]
        fn next(&mut self) -> Option<usize> {
            let rest = self.haystack.get(self.at..)?;
            let Some(offset) = find(rest, self.needle) else {
                // A byte slice is at most isize::MAX bytes long.
                self.at = self.haystack.len() + 1;
                return None;
            };
            let found = self.at + offset;
            self.at = found + self.needle.len().max(1);
            Some(found)
        }
    }

    impl core::iter::FusedIterator for FindIter<'_, '_> {}

    /// One needle, searched for in many haystacks.
    #[derive(Clone, Copy, Debug)]
    pub struct Finder<'n> {
        needle: &'n [u8],
    }

    impl<'n> Finder<'n> {
        #[inline]
        pub fn new<N: ?Sized + AsRef<[u8]>>(needle: &'n N) -> Finder<'n> {
            Finder { needle: needle.as_ref() }
        }

        #[inline]
        pub fn needle(&self) -> &'n [u8] {
            self.needle
        }

        /// The first start of the needle in `haystack`.
        #[inline]
        pub fn find(&self, haystack: &[u8]) -> Option<usize> {
            find(haystack, self.needle)
        }

        #[inline]
        pub fn find_iter<'h>(&self, haystack: &'h [u8]) -> FindIter<'h, 'n> {
            find_iter(haystack, self.needle)
        }
    }
}
