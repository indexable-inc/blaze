//! The cost of a one-needle search (std.md, "SIMD", rule 5): bytes per nanosecond at haystacks
//! of 16, 256 and 65,536 bytes, the needle absent until the last byte (a whole scan), for the
//! portable vector at 16 and 32 lanes, the word (SWAR) and a naive loop (the NEON intrinsics it
//! was measured against are deleted; their numbers are in the crate's doc). Each is timed over about 256 MiB of haystack, best of five rounds.
//!
//! A measurement tool, not a test: `cargo run --release -p blaze-memchr --example cost`.

use core::hint::black_box;
// The clock is std's: blaze-own depends on blaze-memchr and bstd's facade on both, so an
// example on bstd would link two copies of this crate. Nothing here allocates: the searches
// and haystacks are arrays.
use std::time::Instant;

use blaze_memchr::paths;

/// About this many haystack bytes per round.
const ROUND_BYTES: usize = 256 << 20;

#[inline(never)]
fn naive(needle: u8, haystack: &[u8]) -> Option<usize> {
    haystack.iter().position(|&byte| byte == needle)
}

/// Bytes per nanosecond, in hundredths, of the best of five rounds of `search`.
fn rate(search: fn(u8, &[u8]) -> Option<usize>, haystack: &[u8]) -> u128 {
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
    let bytes = u128::try_from(reps * haystack.len()).expect("a round's bytes fit in u128");
    bytes * 100 / best
}

/// `N - 1` bytes of `a`, then the needle `z`.
fn haystack<const N: usize>() -> [u8; N] {
    let mut bytes = [b'a'; N];
    bytes[N - 1] = b'z';
    bytes
}

fn main() {
    let searches: [(&str, fn(u8, &[u8]) -> Option<usize>); 4] = [
        ("portable 16", paths::portable_16),
        ("portable 32", paths::portable_32),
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
