//! Pure-`core`, deterministic floating-point math for `#![no_std]` BM25 and cosine scoring.
//!
//! Avoids platform `libm` differences so scores and rankings are bit-for-bit deterministic
//! across macOS arm64, Linux arm64, x86_64, and wasm (Rule 25).

/// Natural logarithm of 2 (IEEE-754 double).
const LN_2: f64 = core::f64::consts::LN_2;
/// `sqrt(0.5)` for symmetric range reduction into `[sqrt(0.5), sqrt(2)]`.
const FRAC_1_SQRT_2: f64 = core::f64::consts::FRAC_1_SQRT_2;

/// Deterministic square root in pure `core` via IEEE-754 exponent halving + Newton-Raphson.
pub(crate) fn sqrt_f64(x: f64) -> f64 {
    if x.is_nan() || x < 0.0 {
        return f64::NAN;
    }
    if x == 0.0 || x.is_infinite() {
        return x;
    }
    // Scale subnormals up by 2^54 so exponent extraction is exact.
    let (scaled, scale_back) = if x < f64::MIN_POSITIVE {
        (x * 18_014_398_509_481_984.0, 1.0 / 134_217_728.0)
    } else {
        (x, 1.0)
    };
    let bits = scaled.to_bits();
    // Halve the unbiased exponent and restore the bias in unsigned arithmetic.
    let biased_half = ((bits >> 52) + 1023) >> 1;
    let guess_bits = (biased_half << 52) | ((bits & 0x000F_FFFF_FFFF_FFFF) >> 1);
    let mut y = f64::from_bits(guess_bits);
    // Six Newton-Raphson iterations achieve full 53-bit IEEE-754 precision.
    let mut i = 0;
    while i < 6 {
        y = 0.5 * (y + scaled / y);
        i += 1;
    }
    y * scale_back
}

/// Deterministic natural logarithm in pure `core` via range reduction and `atanh` series.
///
/// Reduces `x = m * 2^e` with `m in [sqrt(0.5), sqrt(2)]`, then computes
/// `ln(m) = 2 * (t + t^3/3 + t^5/5 + ... + t^15/15)` where `t = (m - 1) / (m + 1)`.
/// Since `|t| <= 0.1716`, `t^15 / 15 < 2.2e-13` and `t^17 / 17 < 6e-15` (full double accuracy).
pub(crate) fn ln_f64(x: f64) -> f64 {
    if x.is_nan() || x < 0.0 {
        return f64::NAN;
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x.is_infinite() {
        return f64::INFINITY;
    }
    if x == 1.0 {
        return 0.0;
    }

    let (norm, exp_bias): (f64, i32) = if x < f64::MIN_POSITIVE {
        (x * 18_014_398_509_481_984.0, -54)
    } else {
        (x, 0)
    };
    let bits = norm.to_bits();
    let [hi, lo, ..] = bits.to_be_bytes();
    let mut exp = i32::from(u16::from_be_bytes([hi, lo]) >> 4) - 1023 + exp_bias;
    // Extract mantissa in [1.0, 2.0).
    let mut m = f64::from_bits((bits & 0x000F_FFFF_FFFF_FFFF) | 0x3FF0_0000_0000_0000);
    // Shift into [sqrt(0.5), sqrt(2)] to minimize |t|.
    if m > core::f64::consts::SQRT_2 {
        m *= 0.5;
        exp += 1;
    } else if m < FRAC_1_SQRT_2 {
        m *= 2.0;
        exp -= 1;
    }

    let t = (m - 1.0) / (m + 1.0);
    let t2 = t * t;
    let mut term = t;
    let mut sum = t;
    let mut k = 3u32;
    while k <= 19 {
        term *= t2;
        sum += term / f64::from(k);
        k += 2;
    }

    2.0 * sum + f64::from(exp) * LN_2
}

/// Rounds a non-negative finite score to 3 decimal places for compact tabular rendering.
pub(crate) fn round3(x: f64) -> f64 {
    if !x.is_finite() {
        return 0.0;
    }
    // At 2^43 the spacing between adjacent doubles exceeds 0.001.
    // Preserve large finite scores without scaling them.
    if x.abs() >= 8_796_093_022_208.0 {
        return x;
    }
    let scaled = x * 1000.0;
    // Adding 0.5 directly would move odd integers above 2^52 to their even neighbor.
    // Clear the fractional mantissa bits without a float-to-integer cast or libm.
    let exponent = scaled.abs().to_bits() >> 52;
    let whole = if exponent < 1023 {
        0.0
    } else if exponent >= 1023 + 52 {
        scaled
    } else {
        let fractional_bits = 1023 + 52 - exponent;
        f64::from_bits(scaled.to_bits() & (u64::MAX << fractional_bits))
    };
    let fraction = scaled - whole;
    let rounded = if fraction >= 0.5 {
        whole + 1.0
    } else if fraction <= -0.5 {
        whole - 1.0
    } else {
        whole
    };
    rounded / 1000.0
}
