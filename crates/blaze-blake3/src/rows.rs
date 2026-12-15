//! BLAKE3's compression of one block with the state as four rows of four `u32` lanes
//! (`core::simd::u32x4`, one NEON or SSE register a row): [`crate::Single::Rows`].
//!
//! Row 0 is state words 0 to 3, row 1 words 4 to 7, row 2 words 8 to 11, row 3 words 12 to
//! 15, so the four column G functions of a half-round are one G on whole rows. Rotating row 1
//! left by one lane, row 2 by two and row 3 by three puts each diagonal (0, 5, 10, 15), (1, 6,
//! 11, 12), (2, 7, 8, 13), (3, 4, 9, 14) in a column, so the diagonal step is the same G; the
//! rotations by three, two and one undo it. Each half-round packs the even and odd
//! message words into separate rows before mixing.
//!
//! What to expect, and why it is not the default: the scalar form runs each half-round's four G
//! functions side by side on the integer units, a chain of fourteen one-cycle operations a
//! half-round. This form runs them in one register, a chain of about sixteen vector operations
//! a half-round plus the three lane rotations between half-rounds; on Apple's cores a NEON
//! add, xor, shift or table lookup has two cycles of latency where an integer one has one, so
//! the chain is about twice as long and the form is expected SLOWER there. On x86-64 a vector
//! add or shuffle has one cycle of latency and the integer core has fewer ports, which is why
//! the official crate's SSE4.1 and AVX-512 compressions take this form. `examples/cost.rs`
//! prints both columns; the default changes only on its numbers.

use core::simd::Simd;

use blaze_int::Int;

use crate::lanes::rotate;
use crate::IV;

type Row = Simd<u32, 4>;

#[inline(always)]
pub(crate) fn compress(cv: &[u32; 8], block: &[u32; 16], counter: u64, block_len: u32, flags: u32) -> [u32; 16] {
    let [v0, v1, v2, v3, v4, v5, v6, v7] = *cv;
    let [i0, i1, i2, i3, ..] = IV;
    let low = Row::from_array([v0, v1, v2, v3]);
    let high = Row::from_array([v4, v5, v6, v7]);
    let mut a = low;
    let mut b = high;
    let mut c = Row::from_array([i0, i1, i2, i3]);
    let mut d = Row::from_array([
        counter.truncate_to::<u32>(), counter.wrapping_shr(32).truncate_to::<u32>(), block_len, flags,
    ]);
    let [
        mut m0, mut m1, mut m2, mut m3, mut m4, mut m5, mut m6, mut m7,
        mut m8, mut m9, mut m10, mut m11, mut m12, mut m13, mut m14, mut m15,
    ] = *block;
    macro_rules! row_mix {
        ($even:expr, $odd:expr) => {{
            a = a + b + Row::from_array($even);
            d = rotate(d ^ a, 16);
            c = c + d;
            b = rotate(b ^ c, 12);
            a = a + b + Row::from_array($odd);
            d = rotate(d ^ a, 8);
            c = c + d;
            b = rotate(b ^ c, 7);
        }};
    }
    let mut remaining = 7u32;
    loop {
        row_mix!([m0, m2, m4, m6], [m1, m3, m5, m7]);
        b = b.rotate_elements_left::<1>();
        c = c.rotate_elements_left::<2>();
        d = d.rotate_elements_left::<3>();
        row_mix!([m8, m10, m12, m14], [m9, m11, m13, m15]);
        b = b.rotate_elements_right::<1>();
        c = c.rotate_elements_right::<2>();
        d = d.rotate_elements_right::<3>();

        remaining = remaining.wrapping_sub(1);
        if remaining == 0 {
            break;
        }
        permute!(m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15);
    }
    let [r0, r1, r2, r3] = (a ^ c).to_array();
    let [r4, r5, r6, r7] = (b ^ d).to_array();
    let [r8, r9, r10, r11] = (c ^ low).to_array();
    let [r12, r13, r14, r15] = (d ^ high).to_array();
    [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
}
