//! Pure `#![no_std]` IEEE-754 binary16 (FP16) conversion helpers.
//!
//! Uses round-to-nearest-even semantics and handles signed zero, subnormals, normals,
//! infinities, NaNs (quieted with payload preserved), and overflow to infinity.

use bstd::int::Int;

use crate::error::{ErrorMsg, SiliconError};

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
