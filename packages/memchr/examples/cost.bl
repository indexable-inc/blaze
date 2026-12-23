//! Bytes per nanosecond of a one-needle search for the selected backend,
//! portable SWAR, and the scalar oracle. The needle is at the last byte.
//! Each measurement scans about 256 MiB per round, best of five rounds.

#![forbid(unsafe_code)]

use core::hint::black_box;
use std::time::Instant;

use blaze_memchr::blaze_int::Int;
use blaze_memchr::{paths, simd};

/// About this many haystack bytes per round.
const ROUND_BYTES: usize = 256 << 20;

#[inline(never)]
fn naive(needle: u8, haystack: &[u8]) -> Option<usize> {
    simd::scalar_oracle::find_byte(haystack, needle)
}

/// Bytes per nanosecond, in hundredths, of the best of five rounds of `search`.
fn rate(search: fn(u8, &[u8]) -> Option<usize>, haystack: &[u8]) -> u128 {
    if haystack.is_empty() {
        return 0;
    }
    let reps = (ROUND_BYTES / haystack.len()).max(1);
    let want = Some(haystack.len() - 1);
    let mut best = u128::MAX;
    for _ in 0..5 {
        let start = Instant::now();
        for _ in 0..reps {
            let found = search(black_box(b'z'), black_box(haystack));
            assert_eq!(found, want, "a search that missed the needle");
        }
        best = best.min(start.elapsed().as_nanos().max(1));
    }
    let bytes = (reps * haystack.len()).widen_to::<u128>();
    bytes * 100 / best
}

/// `N - 1` bytes of `a`, then the needle `z`.
fn haystack<const N: usize>() -> [u8; N] {
    let mut bytes = [b'a'; N];
    if let Some(last) = bytes.last_mut() {
        *last = b'z';
    }
    bytes
}

fn main() {
    let searches: [(&str, fn(u8, &[u8]) -> Option<usize>); 3] = [
        (simd::simd_backend_name(), paths::native),
        ("word (swar)", paths::word),
        ("naive loop", naive),
    ];
    println!("{:<16} {:>12} {:>12} {:>12}   (bytes per ns, needle at the last byte)", "search", "16 B", "256 B", "64 KiB");
    let (small, middle, large) = (haystack::<16>(), haystack::<256>(), haystack::<65_536>());
    let haystacks: [&[u8]; 3] = [&small, &middle, &large];
    for (name, search) in searches {
        print!("{name:<16}");
        for haystack in haystacks {
            let hundredths = rate(search, haystack);
            print!(" {:>9}.{:02}", hundredths / 100, hundredths % 100);
        }
        println!();
    }
}
