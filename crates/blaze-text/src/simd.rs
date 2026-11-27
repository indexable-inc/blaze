//! The vector routines, in `core::simd` (docs/v2/plan/design/std.md, "SIMD"), each with its
//! scalar twin; the tests hold the two equal on random input at every alignment.
//!
//! Digit runs are not here: measured on integers of 1 to 20 digits, a vector compare for the
//! run lost to the byte loop below eight digits and to SWAR at 10 and 20 (0.90x, 0.75x), and
//! numbers are short.
//!
//! - [`next_special`]: the next byte an escape rewrites (`"`, `\`, below 0x20, DEL).
//!
//! Bytes as hex digits (`Writes::hex_bytes`) are blaze-hex's vector encode, its one home.

use core::simd::Simd;
use core::simd::cmp::{SimdPartialEq, SimdPartialOrd};

type V16 = Simd<u8, 16>;

#[inline(always)]
fn load16(bytes: &[u8]) -> V16 {
    V16::from_slice(&bytes[..16])
}

/// The 16-byte window's escape bits: bit `i` set when byte `i` is `"`, `\`, below 0x20 or DEL.
#[inline(always)]
fn special16(bytes: &[u8]) -> u64 {
    let v = load16(bytes);
    let special = v.simd_lt(V16::splat(0x20))
        | v.simd_eq(V16::splat(b'"'))
        | v.simd_eq(V16::splat(b'\\'))
        | v.simd_eq(V16::splat(0x7F));
    special.to_bitmask()
}

#[inline(always)]
pub(crate) const fn is_special(b: u8) -> bool {
    b < 0x20 || b == b'"' || b == b'\\' || b == 0x7F
}

/// The index of the first escape byte in `bytes[from..]`, or `bytes.len()`: sixteen at a time,
/// then byte by byte for the tail.
#[inline]
pub(crate) fn next_special(bytes: &[u8], mut from: usize) -> usize {
    // Under one vector, the byte loop: a short string costs no setup (0.75x measured at 4).
    if bytes.len() - from < 16 {
        return next_special_scalar(bytes, from);
    }
    while from + 16 <= bytes.len() {
        let mask = special16(&bytes[from..]);
        if mask != 0 {
            return from + blaze_int::idx(mask.trailing_zeros());
        }
        from += 16;
    }
    next_special_scalar(bytes, from)
}

/// The scalar twin of [`next_special`].
#[inline]
pub(crate) fn next_special_scalar(bytes: &[u8], from: usize) -> usize {
    bytes[from..].iter().position(|&b| is_special(b)).map_or(bytes.len(), |at| from + at)
}
