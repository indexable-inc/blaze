//! Zero-`as`-cast, `#![no_std]`, deterministic numeric conversion and activation primitives.
//!
//! Every conversion here avoids `as` casts completely (enforced by `#![deny(clippy::as_conversions)]`)
//! and uses Blaze's deterministic `bstd::math` functions so audio synthesis, vocoder inference, and
//! WAV quantization are bit-for-bit identical across machines.

use bstd::math::{expf, roundf, sqrtf};

/// Mathematical constant `pi` in `f32`.
pub const PI_F32: f32 = core::f32::consts::PI;

/// Mathematical constant `2 * pi` in `f32`.
pub const TAU_F32: f32 = core::f32::consts::TAU;

/// `sqrt(2 / pi)` for the tanh-approximation GELU activation.
const SQRT_2_OVER_PI: f32 = 0.797_884_6;

/// Clamps `x` to `[lo, hi]`, mapping NaN safely to `lo`.
#[inline]
pub const fn f32_clamp(x: f32, lo: f32, hi: f32) -> f32 {
    if x.is_nan() {
        lo
    } else if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

/// Map non-finite values, subnormals and both signed zeros to positive zero.
/// Inspect the exponent so the result is independent of hardware denormal modes.
#[inline]
pub const fn f32_sanitize(x: f32) -> f32 {
    let exponent = x.to_bits() & 0x7f80_0000;
    if exponent == 0 || exponent == 0x7f80_0000 {
        0.0
    } else {
        x
    }
}

/// Converts a `u32` to `f32` without any `as` cast.
#[inline]
pub fn u32_to_f32(v: u32) -> f32 {
    let hi = u16::try_from(v >> 16).unwrap_or(0);
    let lo = u16::try_from(v & 0xFFFF).unwrap_or(0);
    f32::from(hi) * 65_536.0 + f32::from(lo)
}

/// Converts an `i32` to `f32` without any `as` cast.
#[inline]
pub fn i32_to_f32(v: i32) -> f32 {
    if v >= 0 {
        u32_to_f32(v.unsigned_abs())
    } else {
        -u32_to_f32(v.unsigned_abs())
    }
}

/// Converts a `usize` (saturated to `u32::MAX`) to `f32` without any `as` cast.
#[inline]
pub fn usize_to_f32(v: usize) -> f32 {
    match u32::try_from(v) {
        Ok(n) => u32_to_f32(n),
        Err(_) => u32_to_f32(u32::MAX),
    }
}

/// Converts a `usize` to `u32` via checked conversion.
#[inline]
pub fn usize_to_u32(v: usize) -> Option<u32> {
    u32::try_from(v).ok()
}

/// Converts a `u32` to `usize` via checked conversion.
#[inline]
pub fn u32_to_usize(v: u32) -> Option<usize> {
    usize::try_from(v).ok()
}

/// Converts a `u16` to `usize` losslessly.
#[inline]
pub fn u16_to_usize(v: u16) -> usize {
    usize::from(v)
}

/// Converts a `u8` to `usize` losslessly.
#[inline]
pub fn u8_to_usize(v: u8) -> usize {
    usize::from(v)
}

/// Extracts an exact non-negative integer floor `floor(x)` clamped to `[0, max_val]` as `u32`
/// purely via IEEE-754 bit decoding (zero `as` casts, zero UB).
#[inline]
pub fn f32_to_u32_floor(x: f32, max_val: u32) -> u32 {
    if !x.is_finite() || x <= 0.0 {
        return 0;
    }
    // The right shift below already discards the fractional part.
    let bits = x.to_bits();
    let exp_raw = (bits >> 23) & 0xFF;
    if exp_raw < 127 {
        return 0;
    }
    let shift = exp_raw - 127;
    if shift >= 32 {
        return max_val;
    }
    let mant = (bits & 0x007F_FFFF) | 0x0080_0000;
    let val = if shift <= 23 {
        mant >> (23 - shift)
    } else {
        mant << (shift - 23)
    };
    val.min(max_val)
}

/// Deterministically quantizes a normalized `f32` audio sample in `[-1.0, 1.0]` to `i16`
/// (`[-32767, 32767]`) using IEEE-754 bit decoding with zero `as` casts.
#[inline]
pub fn f32_to_i16_pcm(sample: f32) -> i16 {
    if !sample.is_finite() {
        return 0;
    }
    let clamped = f32_clamp(sample, -1.0, 1.0);
    let scaled = roundf(clamped * 32_767.0);
    let bits = scaled.to_bits();
    let sign = (bits >> 31) != 0;
    let exp_raw = (bits >> 23) & 0xFF;
    if exp_raw < 127 {
        return 0;
    }
    let shift = exp_raw - 127;
    if shift >= 15 {
        return if sign { -32_767 } else { 32_767 };
    }
    let mant = (bits & 0x007F_FFFF) | 0x0080_0000;
    let mag_u32 = mant >> (23 - shift);
    let clamped_u32 = mag_u32.min(32_767);
    let mag_i16 = i16::try_from(clamped_u32).unwrap_or(32_767);
    if sign {
        -mag_i16
    } else {
        mag_i16
    }
}

/// Deterministic `tanh(x)` in `f32` computed via `bstd::math::expf`, saturating smoothly to
/// `[-1.0, 1.0]` with zero overflow or NaN.
#[inline]
pub fn tanh_f32(x: f32) -> f32 {
    if !x.is_finite() {
        return if x.is_nan() {
            0.0
        } else if x.is_sign_positive() {
            1.0
        } else {
            -1.0
        };
    }
    if x >= 10.0 {
        return 1.0;
    }
    if x <= -10.0 {
        return -1.0;
    }
    if x >= 0.0 {
        let e = expf(-2.0 * x);
        (1.0 - e) / (1.0 + e)
    } else {
        let e = expf(2.0 * x);
        (e - 1.0) / (e + 1.0)
    }
}

/// Deterministic Hendrycks & Gimpel tanh-GELU activation:
/// `0.5 * x * (1 + tanh(sqrt(2 / pi) * (x + 0.044715 * x^3)))`.
#[inline]
pub fn gelu_f32(x: f32) -> f32 {
    let x = f32_sanitize(x);
    // Beyond these limits tanh_f32 already saturates. Avoid cubing large inputs.
    if x >= 10.0 {
        return x;
    }
    if x <= -10.0 {
        return 0.0;
    }
    let inner = SQRT_2_OVER_PI * (x + 0.044_715 * x * x * x);
    0.5 * x * (1.0 + tanh_f32(inner))
}

/// Deterministic `sqrt(x)` returning `0.0` for non-positive or NaN inputs.
#[inline]
pub fn safe_sqrt_f32(x: f32) -> f32 {
    if !x.is_finite() || x <= 0.0 {
        0.0
    } else {
        sqrtf(x)
    }
}

/// Deterministic xorshift32 PRNG (explicitly seeded — Rule 75 `nothing-ambient`) producing
/// white noise in `[-1.0, 1.0]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DeterministicRng {
    state: u32,
}

impl DeterministicRng {
    /// Creates a new deterministic PRNG from `seed` (mapping `0` to a fixed non-zero constant).
    #[inline]
    pub const fn new(seed: u32) -> Self {
        let state = if seed == 0 { 0x6D2B_79F5 } else { seed };
        Self { state }
    }

    /// Advances the PRNG one step and returns the next `u32`.
    #[inline]
    pub const fn next_u32(&mut self) -> u32 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        self.state = x;
        x
    }

    /// Returns a deterministic sample uniformly distributed in `[-1.0, 1.0]`.
    #[inline]
    pub fn next_unit_signed(&mut self) -> f32 {
        let bits = self.next_u32();
        let top16 = u16::try_from(bits >> 16).unwrap_or(0);
        // Map [0, 65535] -> [-1.0, 1.0]
        (f32::from(top16) * (2.0 / 65_535.0)) - 1.0
    }
}
