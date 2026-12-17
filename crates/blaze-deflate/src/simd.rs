//! The crate's vector routines in `core::simd` (docs/plan/design/std.md, "SIMD"), each with
//! its scalar twin, which the tests hold equal on random input at every alignment and which
//! `examples/cost.rs` measures against:
//!
//! - [`match_len`]: how far two positions of the deflater's input agree, 16 bytes a compare;
//! - [`adler_run`]: Adler-32's two sums over a run, 32 bytes a step (the weighted sum
//!   `b += 32 a + sum((32 - i) x_i)` as one widening multiply and two reductions).
//!
//! Both are public only so the cost example can time each against its twin.
//!
//! CRC-32 stays slicing-by-eight here: a vector CRC needs carry-less multiply or the CRC
//! instructions (`core::arch`, rule 2), which is a measured step of its own.

#![blaze::sans_io]

use core::simd::{Simd, cmp::SimdPartialEq, num::SimdUint};

const LANES: usize = 16;

/// The length of the common prefix of `data[a..]` and `data[b..]`, from `from` up to `most`
/// with both limits clipped to the available suffixes. A missing suffix is empty.
#[inline]
pub fn match_len(data: &[u8], a: usize, b: usize, from: usize, most: usize) -> usize {
    let Some((left, right)) = data.get(a..).zip(data.get(b..)) else { return 0 };
    let most = most.min(left.len()).min(right.len());
    let mut l = from.min(most);
    while most - l >= LANES {
        let Some((x, y)) = left.get(l..l + LANES).zip(right.get(l..l + LANES)) else { break };
        let differ = Simd::<u8, LANES>::from_slice(x).simd_ne(Simd::from_slice(y)).to_bitmask();
        if differ != 0 {
            let [lane, ..] = differ.trailing_zeros().to_le_bytes();
            return l + usize::from(lane);
        }
        l += LANES;
    }
    match_len_scalar(data, a, b, l, most)
}

/// [`match_len`]'s scalar twin.
pub fn match_len_scalar(data: &[u8], a: usize, b: usize, from: usize, most: usize) -> usize {
    let Some((left, right)) = data.get(a..).zip(data.get(b..)) else { return 0 };
    let most = most.min(left.len()).min(right.len());
    let start = from.min(most);
    let pairs = left.iter().skip(start).zip(right.iter().skip(start)).take(most - start);
    start + pairs.take_while(|(x, y)| x == y).count()
}

const STEP: usize = 32;

/// The weights of one step's bytes in `b`: 32 for the first, down to 1 for the last.
const WEIGHTS: Simd<u16, STEP> = Simd::from_array([
    32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17,
    16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1,
]);

/// Adler-32's sums `(a, b)` after `run`, unreduced: the caller keeps `run` at most zlib's NMAX
/// (5552) bytes so neither overflows, and reduces after. Outside those bounds sums wrap mod 2^32.
#[inline]
pub fn adler_run(mut a: u32, mut b: u32, run: &[u8]) -> (u32, u32) {
    let mut steps = run.chunks_exact(STEP);
    for step in &mut steps {
        let x: Simd<u16, STEP> = Simd::<u8, STEP>::from_slice(step).cast();
        // Each sum fits: 32 bytes of at most 255 (8160), and weights at most 32 (8160 * 32 / 2
        // < 2^18): reduced in u32.
        let sum = x.cast::<u32>().reduce_sum();
        let weighted = (x.cast::<u32>() * WEIGHTS.cast::<u32>()).reduce_sum();
        b = b.wrapping_add(a.wrapping_mul(32)).wrapping_add(weighted);
        a = a.wrapping_add(sum);
    }
    adler_run_scalar(a, b, steps.remainder())
}

/// [`adler_run`]'s scalar twin.
#[inline]
pub fn adler_run_scalar(mut a: u32, mut b: u32, run: &[u8]) -> (u32, u32) {
    for &byte in run {
        a = a.wrapping_add(u32::from(byte));
        b = b.wrapping_add(a);
    }
    (a, b)
}
