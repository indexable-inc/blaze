//! Hardware-specific byte scanning and the memchr-compatible search API.
//!
//! The [`simd`] module picks NEON, AVX2, SSE2, or SWAR at compile time. The
//! substring search uses its byte chunks to reject starts whose first or last
//! byte differs before comparing the interior.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![deny(unsafe_code)]
#![blaze::trust(unsafe, reason = "audited NEON/SSE2/AVX2 SIMD intrinsics isolated inside simd::{neon, x86} with explicit SAFETY invariants")]

#[cfg(test)]
extern crate std;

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
        let at = self.start + memchr(self.needle, self.haystack.get(self.start..self.end)?)?;
        self.start = at + 1;
        Some(at)
    }
}

impl DoubleEndedIterator for Memchr<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<usize> {
        let at = self.start + memrchr(self.needle, self.haystack.get(self.start..self.end)?)?;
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
            let found = self.at + find(rest, self.needle)?;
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
