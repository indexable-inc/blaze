//! Pure `#![no_std]` IEEE-754 floating-point math, sorting, and quantile primitives.
//!
//! Zero `std`, zero `libm`, zero `unsafe`, zero `as` casts, zero heap allocation, and zero
//! recursion.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::cmp::Ordering;
use core::f64::consts::{FRAC_1_SQRT_2, FRAC_PI_2, LN_2, LOG2_E, PI, SQRT_2};

const TWO_POW_32: f64 = 4_294_967_296.0;
const TWO_POW_52: f64 = 4_503_599_627_370_496.0;
const TWO_POW_54: f64 = 18_014_398_509_481_984.0;
const TWO_POW_NEG_27: f64 = 7.450_580_596_923_828e-9;
const TWO_POW_63: f64 = 9_223_372_036_854_775_808.0;
const MIN_NORMAL_F64: f64 = 2.225_073_858_507_201_4e-308;

/// High/low split of `ln(2)` so `x - k * LN_2` retains full double precision during range reduction.
const LN_2_HI: f64 = 0.693_147_180_369_123_8;
const LN_2_LO: f64 = 1.908_214_929_270_587_7e-10;

/// Converts `u64` to `f64` without `as` casts (exact for all `v < 2^53`).
#[inline]
pub fn u64_to_f64(v: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = v.to_le_bytes();
    let lo = u32::from_le_bytes([a, b, c, d]);
    let hi = u32::from_le_bytes([e, f, g, h]);
    f64::from(hi) * TWO_POW_32 + f64::from(lo)
}

/// Converts `usize` to `f64` without `as` casts.
#[inline]
pub fn usize_to_f64(v: usize) -> f64 {
    match u64::try_from(v) {
        Ok(u) => u64_to_f64(u),
        Err(_) => u64_to_f64(u64::MAX),
    }
}

/// Converts `i64` to `f64` without `as` casts (exact for all `|v| < 2^53`, handles `i64::MIN`).
#[inline]
pub fn i64_to_f64(v: i64) -> f64 {
    let mag = u64_to_f64(v.unsigned_abs());
    if v < 0 { -mag } else { mag }
}

/// Branchless absolute value via IEEE-754 sign-bit clear.
#[inline]
pub const fn fabs(x: f64) -> f64 {
    f64::from_bits(x.to_bits() & 0x7fff_ffff_ffff_ffff)
}

/// Truncates a finite non-negative `f64` (`< 2^63`) to `u64` via IEEE-754 bit decoding.
#[inline]
fn trunc_nonneg_to_u64(x: f64) -> u64 {
    if x.is_nan() || x < 1.0 {
        return 0;
    }
    if x >= TWO_POW_63 {
        return 0x8000_0000_0000_0000;
    }
    let bits = x.to_bits();
    let exp_biased = (bits >> 52) & 0x7ff;
    if exp_biased < 1023 {
        return 0;
    }
    let exp = exp_biased - 1023;
    let mant = (bits & 0x000f_ffff_ffff_ffff) | 0x0010_0000_0000_0000;
    if exp >= 52 {
        let shift = exp - 52;
        if shift >= 12 {
            0x8000_0000_0000_0000
        } else {
            mant << shift
        }
    } else {
        mant >> (52 - exp)
    }
}

/// Rounds `x` to the nearest `i64` (half away from zero), saturating at `i64::MIN..=i64::MAX`.
/// Returns `0` for `NaN`.
#[inline]
pub fn f64_to_i64_round(x: f64) -> i64 {
    if x.is_nan() {
        return 0;
    }
    let neg = (x.to_bits() >> 63) != 0;
    let ax = fabs(x);
    if ax >= TWO_POW_63 {
        return if neg { i64::MIN } else { i64::MAX };
    }
    // Extract integer part first so the exact IEEE-754 predecessor of 0.5 does not round to 1.0
    // when adding 0.5, while exact integers >= 2^52 remain untouched.
    let int_part = trunc_nonneg_to_u64(ax);
    let mag = if ax < TWO_POW_52 {
        let frac = ax - u64_to_f64(int_part);
        if frac >= 0.5 {
            int_part.saturating_add(1)
        } else {
            int_part
        }
    } else {
        int_part
    };
    if neg {
        if mag >= 0x8000_0000_0000_0000 {
            i64::MIN
        } else {
            match i64::try_from(mag) {
                Ok(v) => v.strict_neg(),
                Err(_) => i64::MIN,
            }
        }
    } else if mag >= 0x8000_0000_0000_0000 {
        i64::MAX
    } else {
        match i64::try_from(mag) {
            Ok(v) => v,
            Err(_) => i64::MAX,
        }
    }
}

/// Floors a finite `f64` within `[-2^52, 2^52]` to `i64`.
#[inline]
pub fn f64_to_i64_floor(x: f64) -> i64 {
    if x.is_nan() {
        return 0;
    }
    let neg = (x.to_bits() >> 63) != 0;
    let ax = fabs(x);
    if ax >= TWO_POW_63 {
        return if neg { i64::MIN } else { i64::MAX };
    }
    let mag = trunc_nonneg_to_u64(ax);
    let trunc_f = u64_to_f64(mag);
    if neg {
        let adj = if ax > trunc_f { mag.saturating_add(1) } else { mag };
        if adj >= 0x8000_0000_0000_0000 {
            i64::MIN
        } else {
            match i64::try_from(adj) {
                Ok(v) => v.strict_neg(),
                Err(_) => i64::MIN,
            }
        }
    } else if mag >= 0x8000_0000_0000_0000 {
        i64::MAX
    } else {
        match i64::try_from(mag) {
            Ok(v) => v,
            Err(_) => i64::MAX,
        }
    }
}

/// Square root to full IEEE-754 double precision via exponent halving + 7 Newton-Raphson steps.
pub fn sqrt(mut x: f64) -> f64 {
    if x.is_nan() || x < 0.0 {
        return f64::NAN;
    }
    if x == 0.0 || x.is_infinite() {
        return x;
    }
    let mut scale_back = 1.0;
    if x < MIN_NORMAL_F64 {
        x *= TWO_POW_54;
        scale_back = TWO_POW_NEG_27;
    }
    let bits = x.to_bits();
    let mut g = f64::from_bits((bits >> 1).saturating_add(0x1ff8_0000_0000_0000));
    let mut iter = 0u8;
    while iter < 7 {
        g = 0.5 * (g + x / g);
        iter += 1;
    }
    g * scale_back
}

/// Natural logarithm `ln(x)` to full double precision.
pub fn ln(mut x: f64) -> f64 {
    if x.is_nan() || x < 0.0 {
        return f64::NAN;
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x.is_infinite() {
        return f64::INFINITY;
    }
    let mut exp_adjust: i64 = 0;
    if x < MIN_NORMAL_F64 {
        x *= TWO_POW_54;
        exp_adjust = -54;
    }
    let bits = x.to_bits();
    let exp_biased = (bits >> 52) & 0x7ff;
    let mut e = match i64::try_from(exp_biased) {
        Ok(v) => v.strict_sub(1023).strict_add(exp_adjust),
        Err(_) => 0,
    };
    let mut m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000);
    if m > SQRT_2 {
        m *= 0.5;
        e = e.strict_add(1);
    }
    let t = (m - 1.0) / (m + 1.0);
    let t2 = t * t;
    // Horner evaluation of 1 + t2/3 + t2^2/5 + ... + t2^11/23.
    let poly = 1.0
        + t2 * (1.0 / 3.0
            + t2 * (1.0 / 5.0
                + t2 * (1.0 / 7.0
                    + t2 * (1.0 / 9.0
                        + t2 * (1.0 / 11.0
                            + t2 * (1.0 / 13.0
                                + t2 * (1.0 / 15.0
                                    + t2 * (1.0 / 17.0
                                        + t2 * (1.0 / 19.0
                                            + t2 * (1.0 / 21.0 + t2 * (1.0 / 23.0)))))))))));
    2.0 * t * poly + i64_to_f64(e) * LN_2
}

/// Constructs `2^k` for `k` in `-1022..=1023`.
#[inline]
fn pow2_normal(k: i64) -> f64 {
    let biased = k.strict_add(1023);
    match u64::try_from(biased) {
        Ok(b) => f64::from_bits(b << 52),
        Err(_) => 0.0,
    }
}

/// Scales `val` by `2^k`, handling normal and subnormal exponent ranges cleanly.
#[inline]
fn ldexp_f64(val: f64, k: i64) -> f64 {
    if k >= -1022 && k <= 1023 {
        val * pow2_normal(k)
    } else if k > 1023 {
        let half = k / 2;
        let rem = k - half;
        (val * pow2_normal(half)) * pow2_normal(rem)
    } else {
        // k < -1022: split into two valid normal powers of two.
        let first = -1022;
        let rem = k - first;
        if rem < -1022 {
            0.0
        } else {
            (val * pow2_normal(first)) * pow2_normal(rem)
        }
    }
}

/// Exponential `e^x` to full double precision.
pub fn exp(x: f64) -> f64 {
    if x.is_nan() {
        return f64::NAN;
    }
    if x > 709.782_712_893_384 {
        return f64::INFINITY;
    }
    if x < -745.133_219_101_941_2 {
        return 0.0;
    }
    let k = f64_to_i64_round(x * LOG2_E);
    let kf = i64_to_f64(k);
    let r = (x - kf * LN_2_HI) - kf * LN_2_LO;
    // Degree-13 Horner Taylor series for exp(r), |r| <= ln(2)/2.
    let poly = 1.0
        + r * (1.0
            + r * (0.5
                + r * (1.0 / 6.0
                    + r * (1.0 / 24.0
                        + r * (1.0 / 120.0
                            + r * (1.0 / 720.0
                                + r * (1.0 / 5_040.0
                                    + r * (1.0 / 40_320.0
                                        + r * (1.0 / 362_880.0
                                            + r * (1.0 / 3_628_800.0
                                                + r * (1.0 / 39_916_800.0
                                                    + r * (1.0 / 479_001_600.0
                                                        + r * (1.0 / 6_227_020_800.0)))))))))))));
    ldexp_f64(poly, k)
}

/// Sine `sin(x)` for deterministic synthetic drift modeling (pure `#![no_std]`).
pub fn sin(x: f64) -> f64 {
    if !x.is_finite() {
        return f64::NAN;
    }
    let two_pi = 2.0 * PI;
    // Reduce before rounding turns. A saturated integer quotient otherwise
    // leaves an unbounded argument for the drift polynomial.
    let reduced = x % two_pi;
    let turns = i64_to_f64(f64_to_i64_round(reduced / two_pi));
    let mut r = reduced - turns * two_pi;
    if r > FRAC_PI_2 {
        r = PI - r;
    } else if r < -FRAC_PI_2 {
        r = -PI - r;
    }
    let r2 = r * r;
    let estimate = r * (1.0
        - r2 * (1.0 / 6.0
            - r2 * (1.0 / 120.0
                - r2 * (1.0 / 5_040.0
                    - r2 * (1.0 / 362_880.0
                        - r2 * (1.0 / 39_916_800.0 - r2 * (1.0 / 6_227_020_800.0)))))));
    estimate.clamp(-1.0, 1.0)
}

/// Complementary error function `erfc(x)` using Abramowitz & Stegun 7.1.26 (max error `< 1.5e-7`).
pub fn erfc(x: f64) -> f64 {
    if x == 0.0 {
        return 1.0;
    }
    if x.is_nan() {
        return f64::NAN;
    }
    let ax = fabs(x);
    if ax > 27.0 {
        return if x >= 0.0 { 0.0 } else { 2.0 };
    }
    let t = 1.0 / (1.0 + 0.327_591_1 * ax);
    let poly = t
        * (0.254_829_592
            + t * (-0.284_496_736
                + t * (1.421_413_741 + t * (-1.453_152_027 + t * 1.061_405_429))));
    let tail = poly * exp(-(ax * ax));
    let raw = if x >= 0.0 { tail } else { 2.0 - tail };
    raw.clamp(0.0, 2.0)
}

/// Two-sided p-value `P(|Z| >= |z|)` for a standard normal statistic `z`.
#[inline]
pub fn normal_two_sided_p(z: f64) -> f64 {
    if z.is_nan() {
        return 1.0;
    }
    erfc(fabs(z) * FRAC_1_SQRT_2).clamp(0.0, 1.0)
}

/// Iterative in-place `O(N log N)` heapsort over `f64` using `f64::total_cmp`.
/// Zero recursion, zero allocation.
pub fn sort_f64(slice: &mut [f64]) {
    let len = slice.len();
    if len <= 1 {
        return;
    }
    // Build max-heap bottom-up.
    let mut start = len / 2;
    while start > 0 {
        start -= 1;
        sift_down(slice, start, len);
    }
    // Extract max elements into sorted suffix.
    let mut end = len;
    while end > 1 {
        end -= 1;
        slice.swap(0, end);
        sift_down(slice, 0, end);
    }
}

#[inline]
fn sift_down(slice: &mut [f64], mut root: usize, end: usize) {
    while root < end / 2 {
        let left = (root << 1) | 1;
        let (Some(parent), Some(left_value)) = (slice.get(root), slice.get(left)) else {
            break;
        };
        let right = left.strict_add(1);
        let (largest, child) = match slice.get(right) {
            Some(value) if right < end && left_value.total_cmp(value) == Ordering::Less => {
                (right, value)
            }
            Some(_) | None => (left, left_value),
        };
        if parent.total_cmp(child) != Ordering::Less {
            break;
        }
        slice.swap(root, largest);
        root = largest;
    }
}

/// Average without overflowing the sum or prematurely rounding subnormal operands.
#[inline]
pub(crate) fn midpoint(a: f64, b: f64) -> f64 {
    let abs_a = fabs(a);
    let abs_b = fabs(b);
    if abs_a <= f64::MAX * 0.5 && abs_b <= f64::MAX * 0.5 {
        (a + b) * 0.5
    } else if abs_a < MIN_NORMAL_F64 * 2.0 {
        a + b * 0.5
    } else if abs_b < MIN_NORMAL_F64 * 2.0 {
        a * 0.5 + b
    } else {
        a * 0.5 + b * 0.5
    }
}

/// Median of a non-empty sorted `f64` slice (returns `0.0` if empty).
#[inline]
pub fn median_sorted(sorted: &[f64]) -> f64 {
    let n = sorted.len();
    let mid = n / 2;
    match sorted.get(n.saturating_sub(1) / 2..=mid) {
        Some([value]) => *value,
        Some([lower, upper]) => midpoint(*lower, *upper),
        Some(_) | None => 0.0,
    }
}

/// Quantile `p in [0.0, 1.0]` of a non-empty sorted `f64` slice via linear interpolation.
pub fn quantile_sorted(sorted: &[f64], p: f64) -> f64 {
    let n = sorted.len();
    match sorted {
        [] => return 0.0,
        [only] => return *only,
        [_, _, ..] => {}
    }
    let p_clamped = p.clamp(0.0, 1.0);
    let pos = p_clamped * usize_to_f64(n - 1);
    let lo_i = f64_to_i64_floor(pos);
    let lo = match usize::try_from(lo_i) {
        Ok(idx) => idx.min(n - 1),
        Err(_) => 0,
    };
    let Some(&lower) = sorted.get(lo) else { return 0.0 };
    let Some(&upper) = sorted.get(lo.strict_add(1)) else { return lower };
    let frac = pos - usize_to_f64(lo);
    // At an exact rank the adjacent value has zero weight, even if infinite.
    if frac == 0.0 {
        return lower;
    }
    if frac == 0.5 {
        return midpoint(lower, upper);
    }
    let span = upper - lower;
    if !span.is_finite() {
        (1.0 - frac) * lower + frac * upper
    } else {
        lower + frac * span
    }
}
