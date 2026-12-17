//! Pure `#![no_std]` IEEE-754 conversions for GPU data and host measurements.
//!
//! Binary16 uses round-to-nearest-even and handles signed zero, subnormals, normals,
//! infinities, NaNs (quieted with payload preserved), and overflow to infinity.

use bstd::int::Int;
#[cfg(target_os = "macos")]
use bstd::safety::FiniteF32;

use crate::error::{ErrorMsg, SiliconError};

/// Convert both halves exactly and round once, when adding them.
pub(crate) fn counter_f64(value: u64) -> f64 {
    let hi = (value >> 32).truncate_to::<u32>();
    let lo = value.truncate_to::<u32>();
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

/// Reject out-of-range values before dropping the fractional part.
pub(crate) fn trunc_u32(value: f64) -> Option<u32> {
    if !(0.0..=f64::from(u32::MAX)).contains(&value) {
        return None;
    }
    if value < 1.0 {
        return Some(0);
    }
    let bits = value.to_bits();
    let exponent = (bits >> 52) - 1023; // 0..=31
    let significand = (1_u64 << 52) | (bits & ((1_u64 << 52) - 1));
    Some((significand >> (52 - exponent)).saturate::<u32>())
}

/// Round to binary32 with ties to even, rejecting non-finite or overflowing inputs.
#[cfg(target_os = "macos")]
pub(crate) fn finite_f32(value: f64) -> Option<FiniteF32> {
    if !(f64::from(f32::MIN)..=f64::from(f32::MAX)).contains(&value) {
        return None;
    }
    FiniteF32::new(round_f32(value))
}

/// Preserve the side of a binary32 midpoint even beyond binary64's exact integers.
pub(crate) fn counter_f32(value: u64) -> f32 {
    // Above 2^53 every binary32 midpoint is a multiple of 2^29 or more.
    // Keep 53 bits and fold discarded bits into the low bit before rounding.
    let exact = if value < (1_u64 << 53) {
        value
    } else {
        let mask = (1_u64 << 11) - 1;
        (value & !mask) | (u64::from(value & mask != 0) << 11)
    };
    round_f32(counter_f64(exact))
}

/// Input must be finite and within the binary32 range.
fn round_f32(value: f64) -> f32 {
    let sign = if value.is_sign_negative() { 1_u32 << 31 } else { 0 };
    let magnitude = value.to_bits() & (u64::MAX >> 1);
    let bits = if magnitude < f64::from(f32::MIN_POSITIVE).to_bits() {
        // At 2^-97 the binary64 unit in the last place is exactly the
        // binary32 subnormal step (2^-149). Addition rounds once to that step.
        let bias = f64::from_bits((1023_u64 - 97) << 52);
        (bias + f64::from_bits(magnitude)).to_bits() - bias.to_bits()
    } else {
        // Rebase the exponent and discard 29 fraction bits. A carry into
        // the next exponent is part of the same rounding operation.
        let rebased = magnitude - ((1023_u64 - 127) << 52);
        (rebased + ((1_u64 << 28) - 1) + ((rebased >> 29) & 1)) >> 29
    };
    f32::from_bits(sign | bits.saturate::<u32>())
}

/// Converts an IEEE-754 `f32` to IEEE-754 binary16 (`u16` bit pattern) using
/// round-to-nearest-even.
#[inline]
pub fn f32_to_f16(v: f32) -> u16 {
    let bits = v.to_bits();
    let sign = if v.is_sign_negative() { 0x8000u16 } else { 0 };
    let exp = (bits >> 23) & 0xFF;
    let frac = bits & 0x007F_FFFF;

    // Infinity or NaN.
    if exp == 0xFF {
        if frac == 0 {
            return sign | 0x7C00;
        }
        // Quiet NaN, preserving upper payload bits and guaranteeing non-zero payload.
        return sign | 0x7E00 | (frac >> 13).saturate::<u16>();
    }

    // Compare biased exponents directly so no signed conversions are needed.
    // Overflow past max finite binary16 (65504.0, unbiased exp 15).
    if exp > 127 + 15 {
        return sign | 0x7C00;
    }

    // Normal binary16 range: unbiased exponent in -14..=15.
    if exp >= 127 - 14 {
        let h_exp = exp - (127 - 15);
        let h_mant = frac >> 13;
        let rem = frac & 0x1FFF;
        let mut combined = (h_exp << 10) | h_mant;
        if rem > 0x1000 || (rem == 0x1000 && (h_mant & 1) != 0) {
            combined += 1;
        }
        return sign | combined.saturate::<u16>();
    }

    // Subnormal binary16 range: unbiased exponent in -25..=-15.
    // Note: values with unbiased == -25 and frac > 0 round up to smallest subnormal (0x0001).
    if exp >= 127 - 25 {
        let sig = 0x0080_0000 | frac;
        let shift = 126 - exp; // 14..=24
        let mut h_mant = sig >> shift;
        let half = 1u32 << (shift - 1);
        let mask = (1u32 << shift) - 1;
        let rem = sig & mask;
        if rem > half || (rem == half && (h_mant & 1) != 0) {
            h_mant += 1;
        }
        return sign | h_mant.saturate::<u16>();
    }

    // Underflow to signed zero.
    sign
}

/// Converts an IEEE-754 binary16 bit pattern (`u16`) to an exact `f32`.
#[inline]
pub fn f16_to_f32(bits: u16) -> f32 {
    let sign = u32::from(bits & 0x8000) << 16;
    let exp = u32::from((bits >> 10) & 0x1F);
    let mant = u32::from(bits & 0x03FF);

    if exp == 0 {
        if mant == 0 {
            return f32::from_bits(sign);
        }
        // Subnormal binary16: value is `mant * 2^-24`.
        let k = 31 - mant.leading_zeros();
        let f32_exp = k + 103;
        let f32_frac = (mant << (23 - k)) & 0x007F_FFFF;
        return f32::from_bits(sign | (f32_exp << 23) | f32_frac);
    }

    if exp == 31 {
        if mant == 0 {
            return f32::from_bits(sign | 0x7F80_0000);
        }
        return f32::from_bits(sign | 0x7FC0_0000 | (mant << 13));
    }

    let f32_exp = exp + 112;
    f32::from_bits(sign | (f32_exp << 23) | (mant << 13))
}

/// Converts every element of `src` into IEEE-754 binary16 in `dst`.
///
/// Returns an error without writing if the lengths differ.
pub fn f32_slice_to_f16(src: &[f32], dst: &mut [u16]) -> Result<(), SiliconError> {
    if src.len() != dst.len() {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "f32_slice_to_f16 length mismatch",
        )));
    }
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d = f32_to_f16(s);
    }
    Ok(())
}

/// Converts every IEEE-754 binary16 element of `src` into `f32` in `dst`.
///
/// Returns an error without writing if the lengths differ.
pub fn f16_slice_to_f32(src: &[u16], dst: &mut [f32]) -> Result<(), SiliconError> {
    if src.len() != dst.len() {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "f16_slice_to_f32 length mismatch",
        )));
    }
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d = f16_to_f32(s);
    }
    Ok(())
}
