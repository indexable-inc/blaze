//! The f32 functions: each is its f64 function on the exactly widened argument, rounded once to
//! f32. The f64 result is within its stated bound (at most a few f64 ulp, that is under 2^-27
//! f32 ulp), so the f32 result is the correctly rounded one except when the true value lies
//! within that distance of a halfway point between two f32 values: under 0.5 + 2^-27 ulp. This
//! is musl's own method for most of its f32 functions. The square root and the rounding
//! functions are exact this way (f64 has more than twice f32's precision plus two bits).
//!
//! The vector forms widen with `cast`, run the f64 lane form, and narrow with `cast`: the same
//! two IEEE conversions per lane as the scalar form. Fix NaN bits after narrowing, since
//! conversions can change their payload or sign. Sign operations stay in f32 throughout.

use core::simd::{Select, Simd, num::SimdFloat};

use crate::fns;

const QUIET_NAN: f32 = f32::from_bits(0x7fc0_0000);

#[inline]
fn canonical(x: f32) -> f32 {
    if x.is_nan() { QUIET_NAN } else { x }
}

#[inline]
fn round_to_single<const N: usize>(values: Simd<f64, N>) -> Simd<f32, N> {
    let x = values.cast::<f32>();
    x.is_nan().select(Simd::splat(QUIET_NAN), x)
}

#[inline]
fn round_scalar(x: f64) -> f32 {
    let [value] = round_to_single(Simd::from_array([x])).to_array();
    value
}

/// `sqrt` on f32.
#[inline]
pub fn sqrtf(x: f32) -> f32 {
    round_scalar(fns::sqrt(f64::from(x)))
}

/// `sqrtf` on each lane, the same bits as the scalar form.
#[inline]
pub fn sqrtf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::sqrt(x.cast::<f64>()))
}

/// `floor` on f32.
#[inline]
pub fn floorf(x: f32) -> f32 {
    round_scalar(fns::floor(f64::from(x)))
}

/// `floorf` on each lane, the same bits as the scalar form.
#[inline]
pub fn floorf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::floor(x.cast::<f64>()))
}

/// `ceil` on f32.
#[inline]
pub fn ceilf(x: f32) -> f32 {
    round_scalar(fns::ceil(f64::from(x)))
}

/// `ceilf` on each lane, the same bits as the scalar form.
#[inline]
pub fn ceilf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::ceil(x.cast::<f64>()))
}

/// `round` on f32.
#[inline]
pub fn roundf(x: f32) -> f32 {
    round_scalar(fns::round(f64::from(x)))
}

/// `roundf` on each lane, the same bits as the scalar form.
#[inline]
pub fn roundf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::round(x.cast::<f64>()))
}

/// `trunc` on f32.
#[inline]
pub fn truncf(x: f32) -> f32 {
    round_scalar(fns::trunc(f64::from(x)))
}

/// `truncf` on each lane, the same bits as the scalar form.
#[inline]
pub fn truncf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::trunc(x.cast::<f64>()))
}

/// `sin` on f32.
#[inline]
pub fn sinf(x: f32) -> f32 {
    round_scalar(fns::sin(f64::from(x)))
}

/// `sinf` on each lane, the same bits as the scalar form.
#[inline]
pub fn sinf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::sin(x.cast::<f64>()))
}

/// `cos` on f32.
#[inline]
pub fn cosf(x: f32) -> f32 {
    round_scalar(fns::cos(f64::from(x)))
}

/// `cosf` on each lane, the same bits as the scalar form.
#[inline]
pub fn cosf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::cos(x.cast::<f64>()))
}

/// `tan` on f32.
#[inline]
pub fn tanf(x: f32) -> f32 {
    round_scalar(fns::tan(f64::from(x)))
}

/// `tanf` on each lane, the same bits as the scalar form.
#[inline]
pub fn tanf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::tan(x.cast::<f64>()))
}

/// `asin` on f32.
#[inline]
pub fn asinf(x: f32) -> f32 {
    round_scalar(fns::asin(f64::from(x)))
}

/// `asinf` on each lane, the same bits as the scalar form.
#[inline]
pub fn asinf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::asin(x.cast::<f64>()))
}

/// `acos` on f32.
#[inline]
pub fn acosf(x: f32) -> f32 {
    round_scalar(fns::acos(f64::from(x)))
}

/// `acosf` on each lane, the same bits as the scalar form.
#[inline]
pub fn acosf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::acos(x.cast::<f64>()))
}

/// `atan` on f32.
#[inline]
pub fn atanf(x: f32) -> f32 {
    round_scalar(fns::atan(f64::from(x)))
}

/// `atanf` on each lane, the same bits as the scalar form.
#[inline]
pub fn atanf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::atan(x.cast::<f64>()))
}

/// `exp` on f32.
#[inline]
pub fn expf(x: f32) -> f32 {
    round_scalar(fns::exp(f64::from(x)))
}

/// `expf` on each lane, the same bits as the scalar form.
#[inline]
pub fn expf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::exp(x.cast::<f64>()))
}

/// `exp2` on f32.
#[inline]
pub fn exp2f(x: f32) -> f32 {
    round_scalar(fns::exp2(f64::from(x)))
}

/// `exp2f` on each lane, the same bits as the scalar form.
#[inline]
pub fn exp2f_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::exp2(x.cast::<f64>()))
}

/// `ln` on f32.
#[inline]
pub fn lnf(x: f32) -> f32 {
    round_scalar(fns::ln(f64::from(x)))
}

/// `lnf` on each lane, the same bits as the scalar form.
#[inline]
pub fn lnf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::ln(x.cast::<f64>()))
}

/// `log2` on f32.
#[inline]
pub fn log2f(x: f32) -> f32 {
    round_scalar(fns::log2(f64::from(x)))
}

/// `log2f` on each lane, the same bits as the scalar form.
#[inline]
pub fn log2f_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::log2(x.cast::<f64>()))
}

/// `cbrt` on f32.
#[inline]
pub fn cbrtf(x: f32) -> f32 {
    round_scalar(fns::cbrt(f64::from(x)))
}

/// `cbrtf` on each lane, the same bits as the scalar form.
#[inline]
pub fn cbrtf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::cbrt(x.cast::<f64>()))
}

/// `atan2` on f32.
#[inline]
pub fn atan2f(a: f32, b: f32) -> f32 {
    round_scalar(fns::atan2(f64::from(a), f64::from(b)))
}

/// `atan2f` on each lane, the same bits as the scalar form.
#[inline]
pub fn atan2f_lanes<const N: usize>(a: Simd<f32, N>, b: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::atan2(a.cast::<f64>(), b.cast::<f64>()))
}

/// `pow` on f32.
#[inline]
pub fn powf(a: f32, b: f32) -> f32 {
    round_scalar(fns::pow(f64::from(a), f64::from(b)))
}

/// `powf` on each lane, the same bits as the scalar form.
#[inline]
pub fn powf_lanes<const N: usize>(a: Simd<f32, N>, b: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::pow(a.cast::<f64>(), b.cast::<f64>()))
}

/// `hypot` on f32.
#[inline]
pub fn hypotf(a: f32, b: f32) -> f32 {
    round_scalar(fns::hypot(f64::from(a), f64::from(b)))
}

/// `hypotf` on each lane, the same bits as the scalar form.
#[inline]
pub fn hypotf_lanes<const N: usize>(a: Simd<f32, N>, b: Simd<f32, N>) -> Simd<f32, N> {
    round_to_single(fns::hypot(a.cast::<f64>(), b.cast::<f64>()))
}

/// Clear only the sign bit, including on NaNs.
#[inline]
pub fn absf(x: f32) -> f32 {
    x.abs()
}

/// Clear only the sign bit in each lane.
#[inline]
pub fn absf_lanes<const N: usize>(x: Simd<f32, N>) -> Simd<f32, N> {
    x.abs()
}

/// Copy only the sign bit, including from NaNs.
#[inline]
pub fn copysignf(a: f32, b: f32) -> f32 {
    a.copysign(b)
}

/// Copy only the sign bit in each lane.
#[inline]
pub fn copysignf_lanes<const N: usize>(a: Simd<f32, N>, b: Simd<f32, N>) -> Simd<f32, N> {
    a.copysign(b)
}

/// `x * a + b` rounded once, in f32: IEEE 754's f32 `fusedMultiplyAdd`, only where a caller asks
/// for it by this name.
#[inline]
pub fn mul_addf(x: f32, a: f32, b: f32) -> f32 {
    canonical(core::f32::math::mul_add(x, a, b))
}

/// `(sin x, cos x)` on f32.
#[inline]
pub fn sin_cosf(x: f32) -> (f32, f32) {
    let (s, c) = fns::sin_cos::<f64>(f64::from(x));
    let [s, c] = round_to_single(Simd::from_array([s, c])).to_array();
    (s, c)
}
