//! 3D Rational NURBS and Cubic Bézier curve evaluators with exact Cox-de Boor basis/derivative
//! evaluation and twist-free Rotation-Minimizing (Bishop) frames feeding [`crate::Graph::sweep_frames`]
//! and [`crate::Graph::guided_loft`].
//!
//! Zero `unsafe`, zero `core::fmt`, zero `as` integer casts, zero stored allocators, zero
//! recursion (iterative Cox-de Boor bounded by [`MAX_NURBS_DEGREE`]).

#![blaze::sans_io]

use blaze_math::Vec3;
use blaze_own::{Alloc, Vec};
use blaze_units::Length;

use crate::error::{CadError, NodeKind, Value};
use crate::graph::{RailPoint, SweepFrame};

/// Maximum supported NURBS degree (keeps Cox-de Boor scratch arrays stack-allocated and bounded).
pub const MAX_NURBS_DEGREE: usize = 15;

/// Width of stack-allocated Cox-de Boor basis buffers (`MAX_NURBS_DEGREE + 1`).
const BASIS_CAP: usize = MAX_NURBS_DEGREE + 1;

fn length3_to_vec3(p: [Length; 3]) -> Vec3 {
    Vec3::new(p[0].as_m(), p[1].as_m(), p[2].as_m())
}

fn vec3_to_length3(v: Vec3) -> [Length; 3] {
    [Length::m(v.x), Length::m(v.y), Length::m(v.z)]
}

/// Choose an initial unit normal perpendicular to `tangent` using `up_hint` (falling back to a
/// canonical coordinate axis if `up_hint` is zero or collinear with `tangent`).
fn initial_normal(tangent: Vec3, up_hint: Vec3) -> Vec3 {
    let proj = up_hint - tangent * up_hint.dot(tangent);
    if let Some(n) = proj.normalized() {
        return n;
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

/// A 3D cubic Bézier curve defined by four control points in `blaze_units::Length`.
#[derive(Clone, Copy, PartialEq)]
pub struct BezierCurve3 {
    pub p0: [Length; 3],
    pub p1: [Length; 3],
    pub p2: [Length; 3],
    pub p3: [Length; 3],
}

impl BezierCurve3 {
    /// Evaluates the curve position in metres at `t in [0, 1]`.
    pub fn eval(&self, t: f64) -> Vec3 {
        let t = t.clamp(0.0, 1.0);
        let u = 1.0 - t;
        let a = length3_to_vec3(self.p0);
        let b = length3_to_vec3(self.p1);
        let c = length3_to_vec3(self.p2);
        let d = length3_to_vec3(self.p3);
        a * (u * u * u) + b * (3.0 * u * u * t) + c * (3.0 * u * t * t) + d * (t * t * t)
    }

    /// Evaluates the curve position as `[Length; 3]` at `t in [0, 1]`.
    pub fn eval_length(&self, t: f64) -> [Length; 3] {
        vec3_to_length3(self.eval(t))
    }

    /// Analytical first derivative `dB/dt` (metres per unit `t`).
    pub fn derivative(&self, t: f64) -> Vec3 {
        let t = t.clamp(0.0, 1.0);
        let u = 1.0 - t;
        let a = length3_to_vec3(self.p0);
        let b = length3_to_vec3(self.p1);
        let c = length3_to_vec3(self.p2);
        let d = length3_to_vec3(self.p3);
        (b - a) * (3.0 * u * u) + (c - b) * (6.0 * u * t) + (d - c) * (3.0 * t * t)
    }

    /// Analytical second derivative `d²B/dt²` (metres per unit `t²`).
    pub fn second_derivative(&self, t: f64) -> Vec3 {
        let t = t.clamp(0.0, 1.0);
        let u = 1.0 - t;
        let a = length3_to_vec3(self.p0);
        let b = length3_to_vec3(self.p1);
        let c = length3_to_vec3(self.p2);
        let d = length3_to_vec3(self.p3);
        (c - b * 2.0 + a) * (6.0 * u) + (d - c * 2.0 + b) * (6.0 * t)
    }

    /// Unit tangent at `t` (falls back to L'Hôpital second derivative at degenerate endpoints).
    pub fn tangent(&self, t: f64) -> Option<Vec3> {
        if let Some(v) = self.derivative(t).normalized() {
            return Some(v);
        }
        let d2 = self.second_derivative(t);
        let dir = if t > 0.5 { -d2 } else { d2 };
        dir.normalized()
    }

    /// Approximate arc length by `steps` chord segments.
    pub fn arc_length_approx(&self, steps: u32) -> Length {
        let n = steps.max(1);
        let nf = f64::from(n);
        let mut prev = self.eval(0.0);
        let mut sum = 0.0;
        for k in 1..=n {
            let cur = self.eval(f64::from(k) / nf);
            sum += (cur - prev).length();
            prev = cur;
        }
        Length::m(sum)
    }

    /// Samples `samples` (`>= 2`) twist-free Rotation-Minimizing (Bishop) [`SweepFrame`]s along
    /// the Bézier curve, ready to pass straight into [`crate::Graph::sweep_frames`].
    pub fn sample_bishop_frames<'a>(
        &self,
        samples: u32,
        width: Length,
        depth: Length,
        up_hint: Vec3,
        alloc: Alloc<'a>,
    ) -> Result<Vec<SweepFrame, Alloc<'a>>, CadError> {
        let bad = |arg: &'static str, value: Value, accepted: &'static str| CadError::Argument {
            kind: NodeKind::Nurbs,
            name: None,
            arg,
            value,
            accepted,
        };
        if samples < 2 || samples > 4096 {
            return Err(bad("samples", Value::Count(u64::from(samples)), "2 to 4096"));
        }
        if width.as_nm() <= 0 {
            return Err(bad("width", Value::Length(width), "a length above zero"));
        }
        if depth.as_nm() <= 0 {
            return Err(bad("depth", Value::Length(depth), "a length above zero"));
        }
        let cap = usize::try_from(samples).unwrap_or(2);
        let mut out: Vec<SweepFrame, Alloc<'a>> = Vec::with_capacity_in(cap, alloc);
        let denom = f64::from(samples - 1);
        let p0 = self.eval(0.0);
        let t0 = self
            .tangent(0.0)
            .ok_or_else(|| bad("control_points", Value::Count(0), "non-degenerate curve tangent"))?;
        let mut prev_p = p0;
        let mut prev_t = t0;
        let mut prev_n = initial_normal(t0, up_hint);
        out.push(SweepFrame {
            point: vec3_to_length3(p0),
            tangent: prev_t.to_array(),
            normal: prev_n.to_array(),
            width,
            depth,
        });
        for k in 1..samples {
            let t = f64::from(k) / denom;
            let p = self.eval(t);
            let tan = self
                .tangent(t)
                .or_else(|| (p - prev_p).normalized())
                .unwrap_or(prev_t);
            let n = transport_normal(prev_p, prev_t, prev_n, p, tan);
            out.push(SweepFrame {
                point: vec3_to_length3(p),
                tangent: tan.to_array(),
                normal: n.to_array(),
                width,
                depth,
            });
            prev_p = p;
            prev_t = tan;
            prev_n = n;
        }
        Ok(out)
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

/// Builds an open clamped uniform knot vector of length `num_ctrl + degree + 1` on `[0.0, 1.0]`.
pub fn clamped_uniform_knots<'a>(
    num_ctrl: usize,
    degree: usize,
    alloc: Alloc<'a>,
) -> Result<Vec<f64, Alloc<'a>>, CadError> {
    let bad = |arg: &'static str, value: Value, accepted: &'static str| CadError::Argument {
        kind: NodeKind::Nurbs,
        name: None,
        arg,
        value,
        accepted,
    };
    if degree == 0 || degree > MAX_NURBS_DEGREE {
        let d = u64::try_from(degree).unwrap_or(u64::MAX);
        return Err(bad("degree", Value::Count(d), "1 to MAX_NURBS_DEGREE"));
    }
    if num_ctrl <= degree {
        let n = u64::try_from(num_ctrl).unwrap_or(u64::MAX);
        return Err(bad("num_ctrl", Value::Count(n), "at least degree + 1"));
    }
    let m = num_ctrl + degree + 1;
    let mut knots: Vec<f64, Alloc<'a>> = Vec::with_capacity_in(m, alloc);
    let interior = num_ctrl - degree;
    let interior_u32 = u32::try_from(interior).map_err(|_| {
        bad("num_ctrl", Value::Count(u64::try_from(num_ctrl).unwrap_or(u64::MAX)), "fits in u32")
    })?;
    let interior_f = f64::from(interior_u32);
    for i in 0..m {
        if i <= degree {
            knots.push(0.0);
        } else if i >= num_ctrl {
            knots.push(1.0);
        } else {
            let step = u32::try_from(i - degree).unwrap_or(0);
            knots.push(f64::from(step) / interior_f);
        }
    }
    Ok(knots)
}

impl<'s> NurbsCurve3<'s> {
    /// Validates degree, control points, positive weights, and non-decreasing knot vector.
    pub fn validate(&self) -> Result<(), CadError> {
        let bad = |arg: &'static str, value: Value, accepted: &'static str| CadError::Argument {
            kind: NodeKind::Nurbs,
            name: None,
            arg,
            value,
            accepted,
        };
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
        let need_knots = n + self.degree + 1;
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
        let u_min = self.knots.get(self.degree).copied().unwrap_or(0.0);
        let u_max = self.knots.get(n).copied().unwrap_or(0.0);
        if !(u_max > u_min) {
            return Err(bad("knots", Value::Ratio(u_max - u_min), "knots[n] strictly greater than knots[degree]"));
        }
        Ok(())
    }

    /// Valid parameter domain `[u_min, u_max]`.
    pub fn domain(&self) -> Result<(f64, f64), CadError> {
        self.validate()?;
        let n = self.control_points.len();
        let u_min = self.knots.get(self.degree).copied().unwrap_or(0.0);
        let u_max = self.knots.get(n).copied().unwrap_or(1.0);
        Ok((u_min, u_max))
    }

    /// Binary-search knot span index `i` such that `knots[i] <= u < knots[i + 1]` (or `n - 1`
    /// at the upper endpoint `u == knots[n]`).
    fn find_span(&self, u: f64) -> usize {
        let n = self.control_points.len();
        let p = self.degree;
        let u_max = self.knots.get(n).copied().unwrap_or(1.0);
        if u >= u_max {
            return n - 1;
        }
        let u_min = self.knots.get(p).copied().unwrap_or(0.0);
        if u <= u_min {
            return p;
        }
        let mut low = p;
        let mut high = n;
        let mut mid = (low + high) / 2;
        for _ in 0..64 {
            let km = self.knots.get(mid).copied().unwrap_or(0.0);
            let km1 = self.knots.get(mid + 1).copied().unwrap_or(0.0);
            if u < km {
                high = mid;
            } else if u >= km1 {
                low = mid;
            } else {
                break;
            }
            let next = (low + high) / 2;
            if next == mid {
                break;
            }
            mid = next;
        }
        mid
    }

    /// Iterative Cox-de Boor non-vanishing basis functions `N_{span-p, p}(u) .. N_{span, p}(u)`
    /// and their first derivatives `N'_{span-p, p}(u) .. N'_{span, p}(u)` (Piegl & Tiller A2.3).
    fn basis_and_derivs(&self, span: usize, u: f64) -> ([f64; BASIS_CAP], [f64; BASIS_CAP]) {
        let p = self.degree;
        let mut ndu = [[0.0f64; BASIS_CAP]; BASIS_CAP];
        let mut left = [0.0f64; BASIS_CAP];
        let mut right = [0.0f64; BASIS_CAP];
        ndu[0][0] = 1.0;

        for j in 1..=p {
            let kl = self.knots.get(span + 1 - j).copied().unwrap_or(0.0);
            let kr = self.knots.get(span + j).copied().unwrap_or(0.0);
            if let Some(slot) = left.get_mut(j) {
                *slot = u - kl;
            }
            if let Some(slot) = right.get_mut(j) {
                *slot = kr - u;
            }
            let mut saved = 0.0;
            for r in 0..j {
                let r_r1 = right.get(r + 1).copied().unwrap_or(0.0);
                let l_jr = left.get(j - r).copied().unwrap_or(0.0);
                let denom = r_r1 + l_jr;
                if let Some(row) = ndu.get_mut(j)
                    && let Some(cell) = row.get_mut(r)
                {
                    *cell = denom;
                }
                let prev = ndu.get(r).and_then(|row| row.get(j - 1)).copied().unwrap_or(0.0);
                let temp = if denom.abs() > 0.0 { prev / denom } else { 0.0 };
                if let Some(row) = ndu.get_mut(r)
                    && let Some(cell) = row.get_mut(j)
                {
                    *cell = saved + r_r1 * temp;
                }
                saved = l_jr * temp;
            }
            if let Some(row) = ndu.get_mut(j)
                && let Some(cell) = row.get_mut(j)
            {
                *cell = saved;
            }
        }

        let mut basis = [0.0f64; BASIS_CAP];
        let mut deriv = [0.0f64; BASIS_CAP];
        let pf = f64::from(u32::try_from(p).unwrap_or(1));

        for r in 0..=p {
            let val = ndu.get(r).and_then(|row| row.get(p)).copied().unwrap_or(0.0);
            if let Some(slot) = basis.get_mut(r) {
                *slot = val;
            }
            // First derivative from the degree `p - 1` column of `ndu`:
            // N'_{i-p+r, p}(u) = p * ( N_{i-p+r, p-1} / (u_{i+r} - u_{i-p+r}) - N_{i-p+r+1, p-1} / (u_{i+r+1} - u_{i-p+r+1}) )
            let mut d = 0.0;
            if r > 0 {
                let n_left = ndu.get(r - 1).and_then(|row| row.get(p - 1)).copied().unwrap_or(0.0);
                let denom_left = ndu.get(p).and_then(|row| row.get(r - 1)).copied().unwrap_or(0.0);
                if denom_left.abs() > 0.0 {
                    d += n_left / denom_left;
                }
            }
            if r < p {
                let n_right = ndu.get(r).and_then(|row| row.get(p - 1)).copied().unwrap_or(0.0);
                let denom_right = ndu.get(p).and_then(|row| row.get(r)).copied().unwrap_or(0.0);
                if denom_right.abs() > 0.0 {
                    d -= n_right / denom_right;
                }
            }
            if let Some(slot) = deriv.get_mut(r) {
                *slot = pf * d;
            }
        }
        (basis, deriv)
    }

    /// Evaluates the non-vanishing Cox-de Boor basis functions at `u` (returns `(span, basis)`
    /// where `basis[0..=degree]` sum to `1.0` — partition of unity).
    pub fn eval_basis(&self, u: f64) -> Result<(usize, [f64; BASIS_CAP]), CadError> {
        let (u_min, u_max) = self.domain()?;
        let u = u.clamp(u_min, u_max);
        let span = self.find_span(u);
        let (basis, _) = self.basis_and_derivs(span, u);
        Ok((span, basis))
    }

    /// Evaluates the 3D rational NURBS position `C(u)` and analytical first derivative `C'(u)`
    /// (in metres / metres-per-parameter).
    pub fn eval_and_derivative(&self, u: f64) -> Result<(Vec3, Vec3), CadError> {
        let (u_min, u_max) = self.domain()?;
        let u = u.clamp(u_min, u_max);
        let span = self.find_span(u);
        let (basis, deriv) = self.basis_and_derivs(span, u);

        let mut a = Vec3::ZERO;
        let mut a_d = Vec3::ZERO;
        let mut w_sum = 0.0f64;
        let mut w_d = 0.0f64;
        let p = self.degree;

        for k in 0..=p {
            let idx = span + k - p;
            let pt = self.control_points.get(idx).copied().unwrap_or([Length::ZERO; 3]);
            let w = self.weights.get(idx).copied().unwrap_or(1.0);
            let bk = basis.get(k).copied().unwrap_or(0.0);
            let dk = deriv.get(k).copied().unwrap_or(0.0);
            let pv = length3_to_vec3(pt);
            a = a + pv * (bk * w);
            a_d = a_d + pv * (dk * w);
            w_sum += bk * w;
            w_d += dk * w;
        }
        let inv_w = if w_sum.abs() > 0.0 { 1.0 / w_sum } else { 0.0 };
        let pos = a * inv_w;
        let dpos = (a_d - pos * w_d) * inv_w;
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
    pub fn sample_bishop_frames<'a>(
        &self,
        samples: u32,
        width: Length,
        depth: Length,
        up_hint: Vec3,
        alloc: Alloc<'a>,
    ) -> Result<Vec<SweepFrame, Alloc<'a>>, CadError> {
        let (u_min, u_max) = self.domain()?;
        let bad = |arg: &'static str, value: Value, accepted: &'static str| CadError::Argument {
            kind: NodeKind::Nurbs,
            name: None,
            arg,
            value,
            accepted,
        };
        if samples < 2 || samples > 4096 {
            return Err(bad("samples", Value::Count(u64::from(samples)), "2 to 4096"));
        }
        if width.as_nm() <= 0 {
            return Err(bad("width", Value::Length(width), "a length above zero"));
        }
        if depth.as_nm() <= 0 {
            return Err(bad("depth", Value::Length(depth), "a length above zero"));
        }

        let cap = usize::try_from(samples).unwrap_or(2);
        let mut out: Vec<SweepFrame, Alloc<'a>> = Vec::with_capacity_in(cap, alloc);
        let denom = f64::from(samples - 1);

        let (p0, d0) = self.eval_and_derivative(u_min)?;
        let p_next = self.eval(u_min + (u_max - u_min) / denom)?;
        let t0 = d0
            .normalized()
            .or_else(|| (p_next - p0).normalized())
            .ok_or_else(|| bad("control_points", Value::Count(0), "non-degenerate curve tangent"))?;
        let mut prev_p = p0;
        let mut prev_t = t0;
        let mut prev_n = initial_normal(t0, up_hint);

        out.push(SweepFrame {
            point: vec3_to_length3(p0),
            tangent: prev_t.to_array(),
            normal: prev_n.to_array(),
            width,
            depth,
        });

        for k in 1..samples {
            let frac = f64::from(k) / denom;
            let u = u_min + (u_max - u_min) * frac;
            let (p, dp) = self.eval_and_derivative(u)?;
            let tan = dp
                .normalized()
                .or_else(|| (p - prev_p).normalized())
                .unwrap_or(prev_t);
            let n = transport_normal(prev_p, prev_t, prev_n, p, tan);
            out.push(SweepFrame {
                point: vec3_to_length3(p),
                tangent: tan.to_array(),
                normal: n.to_array(),
                width,
                depth,
            });
            prev_p = p;
            prev_t = tan;
            prev_n = n;
        }
        Ok(out)
    }

    /// Samples `samples` (`>= 2`) [`RailPoint`] knots `(z, value, Some(dvalue/dz))` from a NURBS
    /// guide curve whose `z` coordinate is strictly increasing, feeding directly into
    /// [`crate::GuideRail`] / [`crate::Graph::guided_loft`].
    ///
    /// `value_axis`: `0` reads `x` (e.g. `side_rail` / `center_x_rail`), `1` reads `y` (e.g.
    /// `ridge_rail` / `center_y_rail`).
    pub fn sample_guide_rail<'a>(
        &self,
        samples: u32,
        value_axis: usize,
        alloc: Alloc<'a>,
    ) -> Result<Vec<RailPoint, Alloc<'a>>, CadError> {
        let (u_min, u_max) = self.domain()?;
        let bad = |arg: &'static str, value: Value, accepted: &'static str| CadError::Argument {
            kind: NodeKind::Nurbs,
            name: None,
            arg,
            value,
            accepted,
        };
        if samples < 2 || samples > 4096 {
            return Err(bad("samples", Value::Count(u64::from(samples)), "2 to 4096"));
        }
        if value_axis > 1 {
            let ax = u64::try_from(value_axis).unwrap_or(u64::MAX);
            return Err(bad("value_axis", Value::Count(ax), "0 (X) or 1 (Y)"));
        }
        let cap = usize::try_from(samples).unwrap_or(2);
        let mut out: Vec<RailPoint, Alloc<'a>> = Vec::with_capacity_in(cap, alloc);
        let denom = f64::from(samples - 1);
        let mut prev_z = i64::MIN;
        for k in 0..samples {
            let u = u_min + (u_max - u_min) * (f64::from(k) / denom);
            let (p, dp) = self.eval_and_derivative(u)?;
            let z_len = Length::m(p.z);
            let z_nm = z_len.as_nm();
            if k > 0 && z_nm <= prev_z {
                return Err(bad("knots", Value::Length(z_len), "strictly increasing Z along rail"));
            }
            prev_z = z_nm;
            let (val_m, dval) = if value_axis == 0 { (p.x, dp.x) } else { (p.y, dp.y) };
            let tangent = if dp.z.abs() > 1e-12 {
                let slope = dval / dp.z;
                if slope.is_finite() { Some(slope) } else { None }
            } else {
                None
            };
            out.push(RailPoint {
                z: z_len,
                value: Length::m(val_m),
                tangent,
            });
        }
        Ok(out)
    }
}
