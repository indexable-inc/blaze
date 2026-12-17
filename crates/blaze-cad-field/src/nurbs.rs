//! 3D Rational NURBS and Cubic Bézier curve evaluators with exact Cox-de Boor basis/derivative
//! evaluation and twist-free Rotation-Minimizing (Bishop) frames feeding [`crate::Graph::sweep_frames`]
//! and [`crate::Graph::guided_loft`].
//!
//! Zero `unsafe`, zero `core::fmt`, zero `as` integer casts, zero stored allocators, zero
//! recursion (iterative Cox-de Boor bounded by [`MAX_NURBS_DEGREE`]).

#![blaze::sans_io]

use blaze_math::Vec3;
use blaze_own::{Alloc, LinearGuard, cap::Vec};
use blaze_units::Length;

use crate::error::{CadError, NodeKind, Value, positive};
use crate::graph::{RailPoint, SweepFrame};
use crate::placement::snap_nm;

/// Maximum supported NURBS degree (keeps Cox-de Boor scratch arrays stack-allocated and bounded).
pub const MAX_NURBS_DEGREE: usize = 15;

/// Width of stack-allocated Cox-de Boor basis buffers (`MAX_NURBS_DEGREE + 1`).
const BASIS_CAP: usize = MAX_NURBS_DEGREE + 1;

fn length3_to_vec3(p: [Length; 3]) -> Vec3 {
    let [x, y, z] = p;
    Vec3::new(x.as_m(), y.as_m(), z.as_m())
}

fn vec3_to_length3(v: Vec3) -> [Length; 3] {
    // A convex combination of grid points stays on the representable interval.
    // Its floating-point endpoints may round to 2^63 nm, outside Length::m.
    v.to_array().map(|x| Length::nm(snap_nm(x)))
}

// Scale before squaring. Knot spacings and user hints may be far outside
// the range where a direct dot product is representable.
fn direction(v: Vec3) -> Option<Vec3> {
    let scale = v.abs().max_component();
    if scale > 0.0 && scale.is_finite() {
        Vec3::new(v.x / scale, v.y / scale, v.z / scale).normalized()
    } else {
        None
    }
}

/// Choose an initial unit normal perpendicular to `tangent` using `up_hint` (falling back to a
/// canonical coordinate axis if `up_hint` is zero or collinear with `tangent`).
fn initial_normal(tangent: Vec3, up_hint: Vec3) -> Vec3 {
    if let Some(hint) = direction(up_hint) {
        // Cross twice: projecting an almost collinear hint by subtraction
        // can leave a residual parallel to the tangent.
        if let Some(n) = tangent.cross(hint).cross(tangent).normalized() {
            return n;
        }
    }
    let alt = if tangent.z.abs() < 0.9 {
        Vec3::new(0.0, 0.0, 1.0)
    } else {
        Vec3::new(1.0, 0.0, 0.0)
    };
    (alt - tangent * alt.dot(tangent))
        .normalized()
        .unwrap_or(Vec3::new(0.0, 1.0, 0.0))
}

/// Parallel-transport (Bishop / Rotation-Minimizing Frame) normal update from `(p0, t0, n0)` to
/// `(p1, t1)` via Wang et al.'s double-reflection method (exact, singularity-free at inflections).
fn transport_normal(p0: Vec3, t0: Vec3, n0: Vec3, p1: Vec3, t1: Vec3) -> Vec3 {
    let v1 = p1 - p0;
    let c1 = v1.dot(v1);
    if c1 <= 1e-24 {
        let proj = n0 - t1 * n0.dot(t1);
        return proj.normalized().unwrap_or_else(|| initial_normal(t1, n0));
    }
    let r_l = n0 - v1 * (2.0 / c1 * v1.dot(n0));
    let t_l = t0 - v1 * (2.0 / c1 * v1.dot(t0));
    let v2 = t1 - t_l;
    let c2 = v2.dot(v2);
    let n1 = if c2 > 1e-24 {
        r_l - v2 * (2.0 / c2 * v2.dot(r_l))
    } else {
        r_l
    };
    let orth = n1 - t1 * n1.dot(t1);
    orth.normalized().unwrap_or_else(|| initial_normal(t1, n0))
}

fn bad(arg: &'static str, value: Value, accepted: &'static str) -> CadError {
    CadError::argument(NodeKind::Nurbs, None, arg, value, accepted)
}

fn check_samples(samples: u32) -> Result<(), CadError> {
    if samples < 2 || samples > 4096 {
        return Err(bad("samples", Value::Count(u64::from(samples)), "2 to 4096"));
    }
    Ok(())
}

// Each curve owns its endpoint tangent rule. Subsequent degeneracies use the chord,
// then the last tangent, so transport remains defined through repeated samples.
fn bishop_frames<'a>(
    samples: u32,
    width: Length,
    depth: Length,
    up_hint: Vec3,
    alloc: Alloc<'a>,
    sample: impl Fn(u32, f64) -> Result<(Vec3, Option<Vec3>), CadError>,
) -> Result<Vec<SweepFrame>, CadError> {
    check_samples(samples)?;
    positive(NodeKind::Nurbs, None, "width", width)?;
    positive(NodeKind::Nurbs, None, "depth", depth)?;
    for component in up_hint.to_array() {
        if !component.is_finite() {
            return Err(bad("up_hint", Value::Ratio(component), "finite components"));
        }
    }
    let Ok(cap) = usize::try_from(samples) else {
        return Err(bad("samples", Value::Count(u64::from(samples)), "fits in usize"));
    };
    let mut out = with alloc = alloc { crate::work_vec(cap)? };
    let denom = f64::from(samples - 1);
    let (mut p, first) = sample(0, denom)?;
    let mut t = first.ok_or_else(|| bad("control_points", Value::Count(0), "non-degenerate curve tangent"))?;
    let mut n = initial_normal(t, up_hint);
    for k in 0..samples {
        if k != 0 {
            let (next, tangent) = sample(k, denom)?;
            let tan = tangent.or_else(|| (next - p).normalized()).unwrap_or(t);
            n = transport_normal(p, t, n, next, tan);
            p = next;
            t = tan;
        }
        with alloc = alloc { out.try_push(SweepFrame {
            point: vec3_to_length3(p),
            tangent: t.to_array(),
            normal: n.to_array(),
            width,
            depth,
        }).map_err(|refused| refused.why)? };
    }
    Ok(LinearGuard::dismiss(out))
}

/// A 3D cubic Bézier curve defined by four control points in `blaze_units::Length`.
#[derive(Clone, Copy, PartialEq)]
pub struct BezierCurve3 {
    pub p0: [Length; 3],
    pub p1: [Length; 3],
    pub p2: [Length; 3],
    pub p3: [Length; 3],
}

impl BezierCurve3 {
    fn controls(&self) -> [Vec3; 4] {
        [self.p0, self.p1, self.p2, self.p3].map(length3_to_vec3)
    }

    // Infallible Bézier queries project to the closed domain. NaN has no
    // direction, so use the lower endpoint consistently for all derivatives.
    fn parameter(t: f64) -> f64 {
        if t.is_nan() { 0.0 } else { t.clamp(0.0, 1.0) }
    }

    /// Evaluates the curve position in metres at `t in [0, 1]` (NaN selects the start).
    pub fn eval(&self, t: f64) -> Vec3 {
        let t = Self::parameter(t);
        let u = 1.0 - t;
        let [a, b, c, d] = self.controls();
        a * (u * u * u) + b * (3.0 * u * u * t) + c * (3.0 * u * t * t) + d * (t * t * t)
    }

    /// Evaluates the curve position as `[Length; 3]` at `t in [0, 1]`.
    pub fn eval_length(&self, t: f64) -> [Length; 3] {
        vec3_to_length3(self.eval(t))
    }

    /// Analytical first derivative `dB/dt` (metres per unit `t`).
    pub fn derivative(&self, t: f64) -> Vec3 {
        let t = Self::parameter(t);
        let u = 1.0 - t;
        let [a, b, c, d] = self.controls();
        (b - a) * (3.0 * u * u) + (c - b) * (6.0 * u * t) + (d - c) * (3.0 * t * t)
    }

    /// Analytical second derivative `d²B/dt²` (metres per unit `t²`).
    pub fn second_derivative(&self, t: f64) -> Vec3 {
        let t = Self::parameter(t);
        let u = 1.0 - t;
        let [a, b, c, d] = self.controls();
        (c - b * 2.0 + a) * (6.0 * u) + (d - c * 2.0 + b) * (6.0 * t)
    }

    /// Unit tangent at `t`, using higher derivatives at stationary points.
    pub fn tangent(&self, t: f64) -> Option<Vec3> {
        let t = Self::parameter(t);
        if let Some(v) = self.derivative(t).normalized() {
            return Some(v);
        }
        let d2 = self.second_derivative(t);
        let dir = if t > 0.5 { -d2 } else { d2 };
        dir.normalized().or_else(|| {
            // With three coincident endpoint controls only the cubic term
            // remains. Its derivative has the same direction on either side.
            let [a, b, c, d] = self.controls();
            ((d - c) - (c - b) * 2.0 + (b - a)).normalized()
        })
    }

    /// Approximate arc length by 1 to 2^20 chord segments, saturating at the largest Length.
    pub fn arc_length_approx(&self, steps: u32) -> Length {
        let n = steps.clamp(1, 1 << 20);
        let nf = f64::from(n);
        let mut prev = self.eval(0.0);
        let mut sum = 0.0;
        for k in 1..=n {
            let cur = self.eval(f64::from(k) / nf);
            sum += (cur - prev).length();
            prev = cur;
        }
        Length::nm(snap_nm(sum))
    }

    /// Samples `samples` (`>= 2`) twist-free Rotation-Minimizing (Bishop) [`SweepFrame`]s along
    /// the Bézier curve, ready to pass straight into [`crate::Graph::sweep_frames`].
    /// Release the returned vector with `drop_with(alloc)`.
    pub fn sample_bishop_frames<'a>(
        &self,
        samples: u32,
        width: Length,
        depth: Length,
        up_hint: Vec3,
        alloc: Alloc<'a>,
    ) -> Result<Vec<SweepFrame>, CadError> {
        bishop_frames(samples, width, depth, up_hint, alloc, |k, denom| {
            let t = f64::from(k) / denom;
            Ok((self.eval(t), self.tangent(t)))
        })
    }
}

/// A 3D rational Non-Uniform Rational B-Spline (NURBS) curve (borrowed slices, zero stored
/// allocators).
///
/// For `n = control_points.len()` and degree `p = degree`:
/// - `1 <= p <= MAX_NURBS_DEGREE`
/// - `n >= p + 1`
/// - `weights.len() == n`, all strictly positive and finite
/// - `knots.len() == n + p + 1`, non-decreasing, with `knots[p] < knots[n]`
#[derive(Clone, Copy, PartialEq)]
pub struct NurbsCurve3<'s> {
    pub degree: usize,
    pub control_points: &'s [[Length; 3]],
    pub weights: &'s [f64],
    pub knots: &'s [f64],
}

fn knot_count(n: usize, degree: usize) -> Result<usize, CadError> {
    n.checked_add(degree)
        .and_then(|m| m.checked_add(1))
        .filter(|&m| core::alloc::Layout::array::<f64>(m).is_ok())
        .ok_or_else(|| bad("num_ctrl", Value::Count(u64::try_from(n).unwrap_or(u64::MAX)), "addressable knot array"))
}

/// Builds an open clamped uniform knot vector of length `num_ctrl + degree + 1` on `[0.0, 1.0]`.
/// Generated knot vectors are limited to 2^20 knots (8 MiB).
/// Release the returned vector with `drop_with(alloc)`.
pub fn clamped_uniform_knots<'a>(
    num_ctrl: usize,
    degree: usize,
    alloc: Alloc<'a>,
) -> Result<Vec<f64>, CadError> {
    if degree == 0 || degree > MAX_NURBS_DEGREE {
        let d = u64::try_from(degree).unwrap_or(u64::MAX);
        return Err(bad("degree", Value::Count(d), "1 to MAX_NURBS_DEGREE"));
    }
    if num_ctrl <= degree {
        let n = u64::try_from(num_ctrl).unwrap_or(u64::MAX);
        return Err(bad("num_ctrl", Value::Count(n), "at least degree + 1"));
    }
    let m = knot_count(num_ctrl, degree)?;
    if m > 1 << 20 {
        return Err(bad("num_ctrl", Value::Count(u64::try_from(num_ctrl).unwrap_or(u64::MAX)), "at most 2^20 knots"));
    }
    let Ok(interior) = u32::try_from(num_ctrl - degree) else {
        return Err(bad("num_ctrl", Value::Count(crate::wide(num_ctrl)), "span count fits in u32"));
    };
    let mut knots = with alloc = alloc { crate::work_vec(m)? };
    for _ in 0..=degree {
        with alloc = alloc { knots.try_push(0.0).map_err(|refused| refused.why)? };
    }
    for step in 1..interior {
        with alloc = alloc { knots.try_push(f64::from(step) / f64::from(interior)).map_err(|refused| refused.why)? };
    }
    for _ in 0..=degree {
        with alloc = alloc { knots.try_push(1.0).map_err(|refused| refused.why)? };
    }
    Ok(LinearGuard::dismiss(knots))
}

impl<'s> NurbsCurve3<'s> {
    fn knot(&self, i: usize) -> Result<f64, CadError> {
        self.knots.get(i).copied().ok_or_else(|| bad("knots", Value::Count(crate::wide(i)), "valid knot index"))
    }

    /// Validates degree, control points, positive weights, and non-decreasing knot vector.
    pub fn validate(&self) -> Result<(), CadError> {
        if self.degree == 0 || self.degree > MAX_NURBS_DEGREE {
            let d = u64::try_from(self.degree).unwrap_or(u64::MAX);
            return Err(bad("degree", Value::Count(d), "1 to MAX_NURBS_DEGREE (15)"));
        }
        let n = self.control_points.len();
        if n <= self.degree {
            let nc = u64::try_from(n).unwrap_or(u64::MAX);
            return Err(bad("control_points", Value::Count(nc), "at least degree + 1 control points"));
        }
        if self.weights.len() != n {
            let wl = u64::try_from(self.weights.len()).unwrap_or(u64::MAX);
            return Err(bad("weights", Value::Count(wl), "same length as control_points"));
        }
        for &w in self.weights {
            if !(w > 0.0 && w.is_finite()) {
                return Err(bad("weights", Value::Ratio(w), "strictly positive finite weights"));
            }
        }
        let need_knots = knot_count(n, self.degree)?;
        if self.knots.len() != need_knots {
            let kl = u64::try_from(self.knots.len()).unwrap_or(u64::MAX);
            return Err(bad("knots", Value::Count(kl), "control_points.len() + degree + 1 knots"));
        }
        let mut prev = f64::NEG_INFINITY;
        for &k in self.knots {
            if !k.is_finite() || k < prev {
                return Err(bad("knots", Value::Ratio(k), "finite non-decreasing knots"));
            }
            prev = k;
        }
        let width = self.knot(n)? - self.knot(self.degree)?;
        if !(width > 0.0 && width.is_finite()) {
            return Err(bad("knots", Value::Ratio(width), "positive finite domain width"));
        }
        Ok(())
    }

    /// Valid parameter domain `[u_min, u_max]`.
    pub fn domain(&self) -> Result<(f64, f64), CadError> {
        self.validate()?;
        Ok((self.knot(self.degree)?, self.knot(self.control_points.len())?))
    }

    // On a validated curve, choose the right-hand span at repeated knots,
    // except at the upper endpoint where we want the left-hand limit.
    fn find_span(&self, u: f64) -> Result<usize, CadError> {
        let mut lo = self.degree;
        let mut hi = self.control_points.len();
        let upper = u == self.knot(hi)?;
        // Each bisection at least halves the number of interior knots.
        for _ in 0..usize::BITS {
            if hi - lo <= 1 {
                break;
            }
            let mid = lo + (hi - lo) / 2;
            let knot = self.knot(mid)?;
            if knot < u || (!upper && knot == u) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        Ok(lo)
    }

    // In-place Cox-de Boor recurrence. Every denominator straddles the
    // selected nonempty span. Take ratios first to avoid reciprocal overflow.
    fn basis_and_derivs<const DERIVATIVES: bool>(
        &self,
        u: f64,
        domain: (f64, f64),
    ) -> Result<(usize, [f64; BASIS_CAP], [f64; BASIS_CAP]), CadError> {
        if !u.is_finite() {
            return Err(bad("u", Value::Ratio(u), "finite curve parameter"));
        }
        let u = u.clamp(domain.0, domain.1);
        let span = self.find_span(u)?;
        let mut basis = [0.0f64; BASIS_CAP];
        let mut deriv = [0.0f64; BASIS_CAP];
        let invalid_degree = || bad("degree", Value::Count(crate::wide(self.degree)), "within basis capacity");
        *basis.first_mut().ok_or_else(invalid_degree)? = 1.0;
        let mut degree = 0.0f64;
        for j in 1..=self.degree {
            degree += 1.0;
            let mut saved = 0.0;
            for (r, slot) in basis.iter_mut().take(j).enumerate() {
                let left = u - self.knot(span + 1 - j + r)?;
                let right = self.knot(span + 1 + r)? - u;
                let width = left + right;
                if !(width > 0.0 && width.is_finite()) {
                    return Err(bad("knots", Value::Ratio(width), "positive finite basis denominator"));
                }
                let prev = *slot;
                if DERIVATIVES && j == self.degree {
                    // Each degree p-1 basis contributes to two adjacent derivatives.
                    let term = (degree * prev) / width;
                    if !term.is_finite() {
                        return Err(bad("knots", Value::Ratio(u), "representable basis derivative at u"));
                    }
                    *deriv.get_mut(r).ok_or_else(invalid_degree)? -= term;
                    *deriv.get_mut(r + 1).ok_or_else(invalid_degree)? = term;
                }
                *slot = saved + prev * (right / width);
                saved = prev * (left / width);
            }
            *basis.get_mut(j).ok_or_else(invalid_degree)? = saved;
        }
        Ok((span, basis, deriv))
    }

    /// Evaluates the non-vanishing Cox-de Boor basis functions at `u` (returns `(span, basis)`
    /// where `basis[0..=degree]` sum to `1.0` — partition of unity).
    pub fn eval_basis(&self, u: f64) -> Result<(usize, [f64; BASIS_CAP]), CadError> {
        let (span, basis, _) = self.basis_and_derivs::<false>(u, self.domain()?)?;
        Ok((span, basis))
    }

    /// Evaluates the 3D rational NURBS position `C(u)` and analytical first derivative `C'(u)`
    /// (in metres / metres-per-parameter).
    pub fn eval_and_derivative(&self, u: f64) -> Result<(Vec3, Vec3), CadError> {
        self.sample_validated(u, self.domain()?)
    }

    // Validate once per batch. span >= degree and span < control_points.len(),
    // so the entire local support is in both equally sized input slices.
    fn sample_validated(&self, u: f64, domain: (f64, f64)) -> Result<(Vec3, Vec3), CadError> {
        let (span, basis, deriv) = self.basis_and_derivs::<true>(u, domain)?;
        let start = span - self.degree;
        let support = start..=span;
        let weights = self.weights.get(support.clone())
            .ok_or_else(|| bad("weights", Value::Count(crate::wide(span)), "weights covering the active span"))?;
        let points = self.control_points.get(support)
            .ok_or_else(|| bad("control_points", Value::Count(crate::wide(span)), "points covering the active span"))?;
        let terms = weights.iter().zip(basis.iter()).zip(deriv.iter());
        let mut scale = 0.0f64;
        // At clamped endpoints an inactive control point can have an arbitrarily
        // large weight. It must not scale the active weights down to zero.
        for ((&weight, &b), &d) in terms.clone() {
            if b != 0.0 || d != 0.0 {
                scale = scale.max(weight);
            }
        }
        if !(scale > 0.0 && scale.is_finite()) {
            return Err(bad("weights", Value::Ratio(scale), "positive finite active weight"));
        }
        let mut mass = [0.0f64; BASIS_CAP];
        let mut sum = 0.0;
        for (((&weight, &b), &d), slot) in terms.zip(mass.iter_mut()) {
            if b != 0.0 || d != 0.0 {
                let w = weight / scale;
                if w == 0.0 {
                    return Err(bad("weights", Value::Ratio(weight), "representable relative weight"));
                }
                *slot = w * b;
                sum += *slot;
            }
        }
        if !(sum > 0.0 && sum.is_finite()) {
            return Err(bad("weights", Value::Ratio(sum), "positive finite rational denominator"));
        }
        let mut pos = Vec3::ZERO;
        for (&p, &m) in points.iter().zip(mass.iter()) {
            pos = pos + length3_to_vec3(p) * (m / sum);
        }
        let mut dpos = Vec3::ZERO;
        for ((&p, &weight), &d) in points.iter().zip(weights).zip(deriv.iter()) {
            if d != 0.0 {
                let point = length3_to_vec3(p);
                let w = weight / scale;
                let coefficient = (d * w) / sum;
                if !coefficient.is_finite() {
                    return Err(bad("derivative", Value::Ratio(coefficient), "finite rational derivative coefficient"));
                }
                dpos = dpos + (point - pos) * coefficient;
            }
        }
        for value in dpos.to_array() {
            if !value.is_finite() {
                return Err(bad("derivative", Value::Ratio(value), "finite rational curve derivative"));
            }
        }
        Ok((pos, dpos))
    }

    /// Evaluates the 3D rational NURBS position in metres at `u`.
    pub fn eval(&self, u: f64) -> Result<Vec3, CadError> {
        let (pos, _) = self.eval_and_derivative(u)?;
        Ok(pos)
    }

    /// Evaluates the 3D rational NURBS position as `[Length; 3]` at `u`.
    pub fn eval_length(&self, u: f64) -> Result<[Length; 3], CadError> {
        Ok(vec3_to_length3(self.eval(u)?))
    }

    /// Samples `samples` (`>= 2`) twist-free Rotation-Minimizing (Bishop) [`SweepFrame`]s along
    /// the NURBS curve, ready to pass directly into [`crate::Graph::sweep_frames`].
    /// Release the returned vector with `drop_with(alloc)`.
    pub fn sample_bishop_frames<'a>(
        &self,
        samples: u32,
        width: Length,
        depth: Length,
        up_hint: Vec3,
        alloc: Alloc<'a>,
    ) -> Result<Vec<SweepFrame>, CadError> {
        let (u_min, u_max) = self.domain()?;
        bishop_frames(samples, width, depth, up_hint, alloc, |k, denom| {
            if k == 0 {
                let (p, dp) = self.sample_validated(u_min, (u_min, u_max))?;
                let (next, _) = self.sample_validated(u_min + (u_max - u_min) / denom, (u_min, u_max))?;
                return Ok((p, direction(dp).or_else(|| (next - p).normalized())));
            }
            let u = if k == samples - 1 { u_max } else { u_min + (u_max - u_min) * (f64::from(k) / denom) };
            let (p, dp) = self.sample_validated(u, (u_min, u_max))?;
            Ok((p, direction(dp)))
        })
    }

    /// Samples `samples` (`>= 2`) [`RailPoint`] knots `(z, value, Some(dvalue/dz))` from a NURBS
    /// guide curve whose `z` coordinate is strictly increasing, feeding directly into
    /// [`crate::GuideRail`] / [`crate::Graph::guided_loft`].
    ///
    /// `value_axis`: `0` reads `x` (e.g. `side_rail` / `center_x_rail`), `1` reads `y` (e.g.
    /// `ridge_rail` / `center_y_rail`).
    /// Release the returned vector with `drop_with(alloc)`.
    pub fn sample_guide_rail<'a>(
        &self,
        samples: u32,
        value_axis: usize,
        alloc: Alloc<'a>,
    ) -> Result<Vec<RailPoint>, CadError> {
        let (u_min, u_max) = self.domain()?;
        check_samples(samples)?;
        if value_axis > 1 {
            let ax = u64::try_from(value_axis).unwrap_or(u64::MAX);
            return Err(bad("value_axis", Value::Count(ax), "0 (X) or 1 (Y)"));
        }
        let Ok(cap) = usize::try_from(samples) else {
            return Err(bad("samples", Value::Count(u64::from(samples)), "fits in usize"));
        };
        let mut out = with alloc = alloc { crate::work_vec(cap)? };
        let denom = f64::from(samples - 1);
        let mut prev_z = i64::MIN;
        for k in 0..samples {
            let u = if k == samples - 1 { u_max } else { u_min + (u_max - u_min) * (f64::from(k) / denom) };
            let (p, dp) = self.sample_validated(u, (u_min, u_max))?;
            let z_len = Length::nm(snap_nm(p.z));
            let z_nm = z_len.as_nm();
            if k > 0 && z_nm <= prev_z {
                return Err(bad("knots", Value::Length(z_len), "strictly increasing Z along rail"));
            }
            prev_z = z_nm;
            let (val_m, dval) = if value_axis == 0 { (p.x, dp.x) } else { (p.y, dp.y) };
            let tangent = if dp.z.abs() > 1e-12 {
                let slope = dval / dp.z;
                if !slope.is_finite() {
                    return Err(bad("slope", Value::Ratio(slope), "finite guide rail slope"));
                }
                Some(slope)
            } else {
                None
            };
            with alloc = alloc { out.try_push(RailPoint {
                z: z_len,
                value: Length::nm(snap_nm(val_m)),
                tangent,
            }).map_err(|refused| refused.why)? };
        }
        Ok(LinearGuard::dismiss(out))
    }
}
