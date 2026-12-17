//! The plain geometry this crate needs and nothing more: `[f32; 3]` points as stored, `[f64; 3]`
//! for every sum and product, a box, and `sqrt`. It is ONE module on purpose: blaze-math's
//! vector, box and correctly rounded `sqrt` replace it whole once that crate lands, and nothing
//! outside this file names these helpers' bodies.
//!
//! Every operation is an IEEE basic operation or `sqrt`, each correctly rounded, in the order
//! written (Rust does not contract `a * b + c` into a fused multiply-add), so the same inputs give
//! the same bits on every machine.

#![blaze::sans_io]

/// A stored point or direction.
pub type P3 = [f32; 3];
/// A point or direction being computed with.
pub type D3 = [f64; 3];

/// Truncate the binary significand toward zero. Saturate overflow and map NaN to zero.
#[inline]
pub(crate) fn trunc_i64(value: f64) -> i64 {
    let bits = value.to_bits();
    let exponent = (bits >> 52) & 0x7ff;
    if exponent < 1023 || value.is_nan() {
        return 0;
    }
    if exponent >= 1086 {
        return if value.is_sign_negative() { i64::MIN } else { i64::MAX };
    }
    // The leading bit moves from bit 52 to bit 0..=62.
    let mantissa = (bits & ((1_u64 << 52) - 1)) | (1_u64 << 52);
    let magnitude = if exponent < 1075 { mantissa >> (1075 - exponent) } else { mantissa << (exponent - 1075) };
    let whole = i64::try_from(magnitude).unwrap_or(i64::MAX);
    if value.is_sign_negative() { -whole } else { whole }
}

/// Round binary64 to binary32, ties to even, including gradual underflow.
/// Overflow remains infinite so callers checking representability can reject it.
#[inline]
pub(crate) fn narrow_f32(value: f64) -> f32 {
    let bits = value.to_bits();
    let sign = if value.is_sign_negative() { 1_u32 << 31 } else { 0 };
    let exp = (bits >> 52) & 0x7ff;
    if exp >= 1151 {
        let special = if value.is_nan() { 0x7fc0_0000 } else { 0x7f80_0000 };
        return f32::from_bits(sign | special);
    }
    if exp < 873 {
        return f32::from_bits(sign);
    }
    // For normal results the implicit leading bit contributes one exponent
    // unit. For subnormals each missing exponent bit costs one more shift.
    let sig = (bits & ((1_u64 << 52) - 1)) | (1_u64 << 52);
    let shift = 29 + 897_u64.saturating_sub(exp);
    let half = 1_u64 << (shift - 1);
    let retained = sig >> shift;
    let rounded = (sig + half - 1 + (retained & 1)) >> shift;
    let magnitude = (exp.saturating_sub(897) << 23) + rounded;
    f32::from_bits(sign | u32::try_from(magnitude).unwrap_or(0x7f80_0000))
}

/// The correctly rounded square root, clamping negative radicands to zero.
#[inline]
pub fn sqrt(x: f64) -> f64 {
    blaze_math::sqrt(if x < 0.0 { 0.0 } else { x })
}

/// `x` rounded to the nearest integer, ties to even (IEEE 754 `roundToIntegralTiesToEven`).
#[inline]
pub fn round_even(x: f64) -> f64 {
    blaze_math::round_ties_even(x)
}

/// A distance in metres as a [`Length`](blaze_units::Length) rounded UP to the next whole
/// nanometre, so a bound computed in f64 stays a bound once keyed: `x · 10^9` is rounded once,
/// so the ceiling of the next f64 above it is at or above the true product's ceiling. Negative,
/// NaN and infinite inputs are a caller's bug (a distance is finite and not negative): NaN and
/// negatives give zero, and a value past the `Length` range (9.2 · 10^9 m) saturates at it.
#[inline]
pub fn length_up(x: f64) -> blaze_units::Length {
    if !(x > 0.0) {
        return blaze_units::Length::ZERO;
    }
    let v = x * 1e9;
    // The largest f64 below 2^63. Its successor is out of range, but
    // representable distances above 9.2e9 metres still need their precision.
    if !v.is_finite() || v >= 9_223_372_036_854_774_784.0 {
        return blaze_units::Length::nm(i64::MAX);
    }
    blaze_units::Length::nm(trunc_i64(blaze_math::ceil(next_up(v))))
}

/// The least f64 above a finite positive `x`.
#[inline]
fn next_up(x: f64) -> f64 {
    f64::from_bits(x.to_bits() + 1)
}

/// `x` rounded toward zero; only a planted bug uses it.
#[inline]
pub(crate) fn trunc(x: f64) -> f64 {
    blaze_math::trunc(x)
}

/// The point widened, exactly.
#[inline]
pub fn wide(p: P3) -> D3 {
    p.map(f64::from)
}

/// The point rounded to the nearest `f32` per coordinate (`as` rounds to nearest, ties to even).
#[inline]
pub fn narrow(p: D3) -> P3 {
    p.map(narrow_f32)
}

#[inline]
pub fn add(a: D3, b: D3) -> D3 {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    [ax + bx, ay + by, az + bz]
}

#[inline]
pub fn sub(a: D3, b: D3) -> D3 {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    [ax - bx, ay - by, az - bz]
}

#[inline]
pub fn scale(a: D3, s: f64) -> D3 {
    let [ax, ay, az] = a;
    [ax * s, ay * s, az * s]
}

#[inline]
pub fn dot(a: D3, b: D3) -> f64 {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    ax * bx + ay * by + az * bz
}

#[inline]
pub fn cross(a: D3, b: D3) -> D3 {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    [ay * bz - az * by, az * bx - ax * bz, ax * by - ay * bx]
}

#[inline]
pub fn length(a: D3) -> f64 {
    sqrt(dot(a, a))
}

#[inline]
pub fn distance(a: D3, b: D3) -> f64 {
    length(sub(a, b))
}

/// `a` scaled to length 1, or `None` for a zero or non-finite vector.
#[inline]
pub fn unit(a: D3) -> Option<D3> {
    if !a.iter().all(|x| x.is_finite()) {
        return None;
    }
    let [x, y, z] = a;
    let largest = x.abs().max(y.abs()).max(z.abs());
    if largest == 0.0 {
        return None;
    }
    // Divide directly because the reciprocal of a subnormal can overflow.
    let scaled = a.map(|x| x / largest);
    Some(scale(scaled, 1.0 / length(scaled)))
}

/// Twice the area vector of the triangle `a b c` (its normal, as long as twice its area),
/// counter-clockwise seen from where it points.
#[inline]
pub fn tri_normal(a: D3, b: D3, c: D3) -> D3 {
    cross(sub(b, a), sub(c, a))
}

/// `x` with negative zero made positive zero: the one zero a key or a digest sees.
#[inline]
pub fn plus_zero(x: f32) -> f32 {
    if x == 0.0 { 0.0 } else { x }
}

/// The point with each negative zero made positive.
#[inline]
pub fn plus_zeros(p: P3) -> P3 {
    p.map(plus_zero)
}

/// The total order of points the sorts here use: by `x`, then `y`, then `z`, each by IEEE
/// `totalOrder` (so it is total even where a point is not finite).
#[inline]
pub fn point_order(a: P3, b: P3) -> core::cmp::Ordering {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    ax.total_cmp(&bx).then(ay.total_cmp(&by)).then(az.total_cmp(&bz))
}

/// The least `f32` not below `x` (a radius or a bound rounded up, never down).
#[inline]
pub fn up_f32(x: f64) -> f32 {
    let near = narrow_f32(x);
    if f64::from(near) >= x || !near.is_finite() { near } else { next_up_f32(near) }
}

/// The next `f32` above `x` (IEEE `nextUp`) for finite `x`.
#[inline]
fn next_up_f32(x: f32) -> f32 {
    if x == 0.0 {
        f32::from_bits(1)
    } else if x > 0.0 {
        f32::from_bits(x.to_bits() + 1)
    } else {
        f32::from_bits(x.to_bits() - 1)
    }
}

/// An axis-aligned box. `EMPTY` (min `+inf`, max `-inf`) holds no point and grows to the first
/// point included.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Aabb {
    pub min: P3,
    pub max: P3,
}

impl Aabb {
    pub const EMPTY: Aabb = Aabb { min: [f32::INFINITY; 3], max: [f32::NEG_INFINITY; 3] };

    /// The box grown to hold `p`.
    #[inline]
    pub fn include(&mut self, p: P3) {
        for ((lo, hi), x) in self.min.iter_mut().zip(&mut self.max).zip(p) {
            if x < *lo {
                *lo = x;
            }
            if x > *hi {
                *hi = x;
            }
        }
    }

    /// Whether no point was included.
    #[inline]
    pub fn is_empty(&self) -> bool {
        let [lo, ..] = self.min;
        let [hi, ..] = self.max;
        lo > hi
    }

    /// `max - min` per axis, in `f64` (exact for any two `f32`s within 2^29 of each other's
    /// exponent, and correctly rounded otherwise); zero for an empty box.
    #[inline]
    pub fn extent(&self) -> D3 {
        if self.is_empty() { [0.0; 3] } else { sub(wide(self.max), wide(self.min)) }
    }

    /// The middle of the box, or the origin for an empty box, as for its zero extent.
    #[inline]
    pub fn centre(&self) -> D3 {
        if self.is_empty() { [0.0; 3] } else { scale(add(wide(self.min), wide(self.max)), 0.5) }
    }

    /// Whether `p` is inside or on the box.
    #[inline]
    pub fn contains(&self, p: P3) -> bool {
        self.min.iter().zip(self.max).zip(p).all(|((&lo, hi), x)| lo <= x && x <= hi)
    }

    /// The least of the three extents: how thin the box is.
    #[inline]
    pub fn thinnest(&self) -> f64 {
        let [x, y, z] = self.extent();
        x.min(y).min(z)
    }
}

/// A 3x3 matrix as rows.
pub type M3 = [[f64; 3]; 3];

/// The symmetric 3x3 system `a x = b` solved by Cramer's rule, or `None` where `|det a|` is not
/// above `tiny` (the system is singular for the caller's purpose).
pub fn solve3(a: M3, b: D3, tiny: f64) -> Option<D3> {
    let [r0, r1, r2] = a;
    let det = dot(r0, cross(r1, r2));
    if !(tiny >= 0.0 && det.abs() > tiny) || !det.is_finite() {
        return None;
    }
    let [[xx, xy, xz], [yx, yy, yz], [zx, zy, zz]] = a;
    let (c0, c1, c2) = ([xx, yx, zx], [xy, yy, zy], [xz, yz, zz]);
    let x = dot(b, cross(c1, c2)) / det;
    let y = dot(c0, cross(b, c2)) / det;
    let z = dot(c0, cross(c1, b)) / det;
    let out = [x, y, z];
    if out.iter().all(|v| v.is_finite()) { Some(out) } else { None }
}
