use blaze_own::{Alloc, cap::String};

pub(crate) fn push_u64(out: &mut String, mut v: u64) using alloc: Alloc<'_> {
    // Every u64 fits in twenty decimal places. Emit zero as one digit.
    let mut buf = [0u8; 20];
    for digit in buf.iter_mut().rev() {
        *digit = b'0' | u64_low_u8(v % 10);
        v /= 10;
        if v == 0 {
            break;
        }
    }
    for digit in buf.into_iter().skip_while(|&byte| byte == 0) {
        out.push(char::from(digit));
    }
}

#[inline]
pub(crate) fn push_u32(out: &mut String, v: u32) using alloc: Alloc<'_> {
    push_u64(out, u64::from(v));
}

pub(crate) fn push_i64(out: &mut String, v: i64) using alloc: Alloc<'_> {
    if v < 0 {
        out.push('-');
    }
    push_u64(out, v.unsigned_abs());
}

/// A u8 radius gives a diameter at most 511. Its square fits u32 too.
#[inline]
pub(crate) fn stencil_diameter(radius: u8) -> u32 {
    (u32::from(radius) << 1) | 1
}

/// Lossless on 32-bit and 64-bit targets.
#[inline]
pub(crate) fn usize_to_u64(value: usize) -> u64 {
    let mut bytes = [0u8; 8];
    for (byte, src) in bytes.iter_mut().zip(value.to_le_bytes()) {
        *byte = src;
    }
    u64::from_le_bytes(bytes)
}

/// Lossless widening `u32 -> usize` without `as` casts (blaze targets 32/64-bit platforms).
#[inline]
pub(crate) const fn u32_to_usize(v: u32) -> usize {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    let mut bytes = 0usize.to_le_bytes();
    let [a, b, c, d, ..] = &mut bytes;
    *a = b0;
    *b = b1;
    *c = b2;
    *d = b3;
    usize::from_le_bytes(bytes)
}

#[inline]
pub(crate) const fn u8_to_usize(v: u8) -> usize {
    u32_to_usize(u32::from_le_bytes([v, 0, 0, 0]))
}

/// Saturating `usize -> u16` conversion for small port/parameter indices.
#[inline]
pub(crate) fn usize_to_u16_sat(v: usize) -> u16 {
    let Ok(n) = u16::try_from(v) else { return u16::MAX };
    n
}

/// Saturating `usize -> u32` conversion for table indices/lengths.
#[inline]
pub(crate) fn usize_to_u32_sat(v: usize) -> u32 {
    let Ok(n) = u32::try_from(v) else { return u32::MAX };
    n
}

/// Low 32 bits of a pointer-sized integer on Blaze's 32- and 64-bit targets.
#[inline]
pub(crate) const fn usize_low_u32(value: usize) -> u32 {
    let [b0, b1, b2, b3, ..] = value.to_le_bytes();
    u32::from_le_bytes([b0, b1, b2, b3])
}

/// Low 16 bits of a `u32`.
#[inline]
pub(crate) const fn u32_low_u16(v: u32) -> u16 {
    let [b0, b1, _, _] = v.to_le_bytes();
    u16::from_le_bytes([b0, b1])
}

/// Low 32 bits of a `u64`.
#[inline]
pub(crate) const fn u64_low_u32(v: u64) -> u32 {
    let [b0, b1, b2, b3, _, _, _, _] = v.to_le_bytes();
    u32::from_le_bytes([b0, b1, b2, b3])
}

/// High 32 bits of a `u64`.
#[inline]
pub(crate) const fn u64_high_u32(v: u64) -> u32 {
    let [_, _, _, _, b4, b5, b6, b7] = v.to_le_bytes();
    u32::from_le_bytes([b4, b5, b6, b7])
}

/// Low 8 bits of a `u64`.
#[inline]
pub(crate) const fn u64_low_u8(v: u64) -> u8 {
    let [b0, ..] = v.to_le_bytes();
    b0
}

/// Lossless `const` widening `u32 -> u64`.
#[inline]
pub(crate) const fn u64_from_u32(v: u32) -> u64 {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
}

pub(crate) fn u32_to_f32(value: u32) -> f32 {
    f64_to_f32(f64::from(value))
}

#[cfg(test)]
pub(crate) fn i32_to_f32(value: i32) -> f32 {
    f64_to_f32(f64::from(value))
}

/// Discard low bits with round-to-nearest, ties-to-even.
fn round_shift(value: u64, shift: u32) -> u64 {
    if shift == 0 { return value; }
    if shift >= 64 { return u64::from(shift == 64 && value > 1_u64 << 63); }
    let high = value >> shift;
    let half = 1_u64 << (shift - 1);
    let low = value & !(u64::MAX << shift);
    high.strict_add(u64::from(low > half || (low == half && high & 1 != 0)))
}

/// Round once to binary16 or bfloat16 and widen the result exactly for the f32 evaluator.
pub(crate) fn roundtrip_float16(value: f32, ty: crate::gpu::ScalarTy) -> f32 {
    let bits = value.to_bits();
    let sign = bits & 0x8000_0000;
    let mag = bits & 0x7fff_ffff;
    let half = ty == crate::gpu::ScalarTy::F16;
    let shift = if half { 13 } else { 16 };
    let rounded = if value.is_nan() {
        // Keep the quiet bit even if the entire payload was in discarded bits.
        ((mag | 0x0040_0000) >> shift) << shift
    } else if half && mag >= 0x477f_f000 {
        // 65520 is the midpoint between the largest half and the next power of two.
        0x7f80_0000
    } else if half && mag < 0x3880_0000 {
        // Below 2^-14, round to an integer number of 2^-24 steps. Exponents
        // below -25 are strictly below half a step.
        let exponent = mag >> 23;
        if exponent < 102 {
            0
        } else {
            let significand = (mag & 0x007f_ffff) | 0x0080_0000;
            let steps = round_shift(u64::from(significand), 126 - exponent);
            (u64_to_f32(steps) * f32::from_bits(0x3380_0000)).to_bits()
        }
    } else {
        // bfloat16 shares f32's exponent range, including its subnormal bin.
        u64_low_u32(round_shift(u64::from(mag), shift)) << shift
    };
    f32::from_bits(sign | rounded)
}

/// Encode a positive integer with the given IEEE fraction width and exponent bias.
fn unsigned_float_bits(value: u64, fraction_bits: u32, bias: u32) -> u64 {
    if value == 0 {
        return 0;
    }
    let exponent = value.ilog2();
    let significand = if exponent > fraction_bits {
        round_shift(value, exponent - fraction_bits)
    } else {
        value.strict_shl(fraction_bits - exponent)
    };
    // The significand includes its hidden bit. Addition also propagates a rounding carry.
    u64::from(exponent.strict_add(bias).strict_sub(1)).strict_shl(fraction_bits).strict_add(significand)
}

pub(crate) fn u64_to_f32(value: u64) -> f32 {
    f32::from_bits(u64_low_u32(unsigned_float_bits(value, 23, 127)))
}

pub(crate) fn u64_to_f64(value: u64) -> f64 {
    f64::from_bits(unsigned_float_bits(value, 52, 1023))
}

pub(crate) fn f64_to_f32(value: f64) -> f32 {
    let bits = value.to_bits();
    let sign = u64_high_u32(bits) & 0x8000_0000;
    let fraction = bits & ((1_u64 << 52) - 1);
    let exponent = f64_exponent(bits);
    let magnitude = match exponent {
        1024 if fraction != 0 => 0x7fc0_0000 | u64_low_u32(fraction >> 29),
        128.. => 0x7f80_0000,
        ..=-151 => 0,
        -150..=-127 => {
            let shift = (-exponent - 97).unsigned_abs();
            u64_low_u32(round_shift((1_u64 << 52) | fraction, shift))
        }
        -126..=127 => {
            let biased = (exponent + 127).unsigned_abs();
            (biased << 23).strict_add(u64_low_u32(round_shift(fraction, 29)))
        }
    };
    f32::from_bits(sign | magnitude)
}

fn f64_exponent(bits: u64) -> i32 {
    i32::from(u32_low_u16(u64_high_u32(bits) >> 20 & 0x7ff)).strict_sub(1023)
}

/// Truncate toward zero, mapping NaN to zero and clamping magnitude to the u64 range.
pub(crate) fn f32_trunc_integer(value: f32) -> i128 {
    if value.is_nan() {
        return 0;
    }
    let bits = value.to_bits();
    let exponent = i32::from(u32_low_u16(bits >> 23 & 0xff)).strict_sub(127);
    let significand = u64::from((bits & ((1_u32 << 23) - 1)) | (1_u32 << 23));
    signed_truncated_integer(significand, exponent, 23, value.is_sign_negative())
}

/// Truncate toward zero, mapping NaN to zero and clamping magnitude to the u64 range.
pub(crate) fn f64_trunc_integer(value: f64) -> i128 {
    if value.is_nan() {
        return 0;
    }
    let bits = value.to_bits();
    let significand = (bits & ((1_u64 << 52) - 1)) | (1_u64 << 52);
    signed_truncated_integer(significand, f64_exponent(bits), 52, value.is_sign_negative())
}

fn signed_truncated_integer(
    significand: u64,
    exponent: i32,
    fraction_bits: i32,
    negative: bool,
) -> i128 {
    let magnitude = match exponent {
        ..=-1 => 0,
        64.. => u64::MAX,
        0..=63 if exponent < fraction_bits => significand.strict_shr(fraction_bits.abs_diff(exponent)),
        0..=63 => significand.strict_shl(exponent.abs_diff(fraction_bits)),
    };
    if negative { i128::from(magnitude).strict_neg() } else { i128::from(magnitude) }
}
