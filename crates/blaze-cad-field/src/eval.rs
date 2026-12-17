//! THE INTERPRETERS over one [`Tape`]: points (one lane, four or eight), boxes (intervals and
//! the choices they decide), simplification by those choices, and gradients.
//!
//! CONTRACTS (each a test in `tests.rs`):
//! - [`eval_points`] gives, at every lane count, the same bits as the one-lane form: every op
//!   is written once over `blaze_math::Real` and the lane forms do the same IEEE operations in
//!   the same order (tables run per lane through the one scalar function).
//! - [`eval_box`] gives an interval holding the value at every point of the box (outward
//!   rounded throughout, by blaze-math's `Interval`), and for each choice site (`min`, `max`,
//!   `select`) which operand the point form takes at EVERY point of the box, where one does.
//! - [`simplify`] with those choices gives a tape whose value at every point of that box has
//!   the same bits as the whole tape's: a chosen site becomes the operand it takes, and the
//!   canonical emitter drops what no longer reaches the root. Outside the box it promises
//!   nothing. Its digest is the region key.
//! - [`eval_grad`] gives the value and the gradient by forward differentiation of the same
//!   ops (a kink takes the side the point form takes).

use core::simd::Simd;

use blaze_math::{Aabb3, Interval, Real, Vec3, next_down, next_up};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec};

use crate::error::{CompileError, EvalError};
use crate::{idx, trunc_u64, wide};
use crate::plant::CadPlant;
use crate::profile::path_field;
use crate::tape::{self, GRID_BLOCK, GRID_SUPER, GridSummary, Instr, Op, Rw, Source, Table, Tape};

/// How many points one pass of the point interpreter takes: a choice the caller makes for its
/// machine (nothing here reads the CPU's features).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lanes {
    One,
    Four,
    Eight,
}

/// Points as three coordinate columns of one length.
#[derive(Clone, Copy, Debug)]
pub struct Points<'p> {
    pub x: &'p [f64],
    pub y: &'p [f64],
    pub z: &'p [f64],
}

/// The registers the interpreters work in, kept between calls so a mesher's millions of
/// calls allocate nothing.
pub struct Scratch<'a> {
    buffers: crate::Buffers<ScratchBuffers<'a>>,
}

struct ScratchBuffers<'a> {
    alloc: Alloc<'a>,
    one: Vec<f64>,
    four: Vec<Simd<f64, 4>>,
    eight: Vec<Simd<f64, 8>>,
    boxes: Vec<Interval>,
    choices: Vec<Choice>,
    grads: Vec<[f64; 4]>,
    grads_four: Vec<[Simd<f64, 4>; 4]>,
    grads_eight: Vec<[Simd<f64, 8>; 4]>,
}

impl<'a> DropWith<Alloc<'a>> for ScratchBuffers<'a> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.one.drop_with(alloc);
        self.four.drop_with(alloc);
        self.eight.drop_with(alloc);
        self.boxes.drop_with(alloc);
        self.choices.drop_with(alloc);
        self.grads.drop_with(alloc);
        self.grads_four.drop_with(alloc);
        self.grads_eight.drop_with(alloc);
    }
}

impl<'a> Scratch<'a> {
    /// Empty registers in `alloc`.
    pub fn new(alloc: Alloc<'a>) -> Scratch<'a> {
        let buffers = ScratchBuffers {
            alloc,
            one: Vec::new(),
            four: Vec::new(),
            eight: Vec::new(),
            boxes: Vec::new(),
            choices: Vec::new(),
            grads: Vec::new(),
            grads_four: Vec::new(),
            grads_eight: Vec::new(),
        };
        Scratch {
            buffers: blaze_own::LinearGuard::new(buffers, |buffers| {
                let alloc = buffers.alloc;
                buffers.drop_with(alloc);
            }),
        }
    }

    /// The allocator the registers live in.
    pub fn alloc(&self) -> Alloc<'a> {
        self.buffers.alloc
    }
}

/// Ensures `v` holds the addressable slots without clearing or zero-filling
/// existing capacity on repeated calls: SSA tapes write every live register before reading it.
#[inline]
fn ensure<T: Copy>(v: &mut Vec<T>, n: u32, zero: T) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    // Register addresses are u16. Never resize from a larger, malformed count.
    let need = idx(n.min(u32::from(u16::MAX) + 1));
    if v.len() < need {
        v.try_resize(need, zero)?;
    }
    Ok(())
}

/// `if b < a { b } else { a }`.
#[inline]
fn min_r<R: Real>(a: R, b: R) -> R {
    R::select(b.lt(a), b, a)
}

/// `if a < b { b } else { a }`.
#[inline]
fn max_r<R: Real>(a: R, b: R) -> R {
    R::select(a.lt(b), b, a)
}

// Keep representable ratios of tiny inputs. Invalid lanes use the same
// non-finite marker that the checked evaluation entry points reject.
#[inline]
fn quotient<R: Real>(a: R, b: R, recip: bool) -> R {
    let one = R::splat(1.0);
    let max = R::splat(f64::MAX);
    let magnitude = b.abs();
    // A valid divisor preserves IEEE overflow and signed empty-field infinities.
    let valid = R::splat(0.0).lt(magnitude) & magnitude.le(max);
    let den = R::select(valid, b, one);
    let value = if recip { a * (one / den) } else { a / den };
    R::select(valid, value, R::splat(f64::NAN))
}

/// One pure op (no pool but `k`, no table) on lanes: the one definition the point interpreters
/// and constant folding share. `recip` is the planted vector bug (division by multiplying by
/// the reciprocal).
#[inline]
pub(crate) fn pure<R: Real>(op: Op, a: R, b: R, c: R, d: R, k: f64, recip: bool) -> R {
    match op {
        Op::Neg => -a,
        Op::Abs => a.abs(),
        Op::Sqrt => a.sqrt(),
        Op::Square => a * a,
        Op::Sin => blaze_math::sin(a),
        Op::Cos => blaze_math::cos(a),
        Op::Round => blaze_math::round(a),
        Op::Add => a + b,
        Op::Sub => a - b,
        Op::Mul => a * b,
        Op::Div => quotient(a, b, recip),
        Op::Min => min_r(a, b),
        Op::Max => max_r(a, b),
        Op::Atan2 => blaze_math::atan2(a, b),
        Op::PowConst => blaze_math::pow(a, R::splat(k)),
        Op::Select => R::select(a.lt(b), c, d),
        Op::X | Op::Y | Op::Z | Op::Const | Op::Row | Op::BoxBound | Op::Path2 | Op::Grid3 => {
            R::splat(f64::NAN)
        }
    }
}

/// Resolve all register addresses and the exact constant window before writing.
/// A malformed instruction invalidates the whole sample, even in an unused branch.
#[inline]
fn operands<'r, T: Copy>(
    t: &Tape<'_>, ri: &tape::RInstr, regs: &'r mut [T],
) -> Option<([T; 4], [f64; 6], &'r mut T)> {
    let regs = regs.get_mut(..idx(t.regs))?;
    let [a, b, c, d] = ri.args;
    let args = [*regs.get(usize::from(a))?, *regs.get(usize::from(b))?, *regs.get(usize::from(c))?, *regs.get(usize::from(d))?];
    let width = ri.op.pool();
    let start = if width == 0 { 0 } else { idx(ri.extra) };
    let constants = match t.buffers.pool.get(start..)?.get(..width)? {
        &[] => [0.0; 6],
        &[a] => [a, 0.0, 0.0, 0.0, 0.0, 0.0],
        &[a, b, c, d] => [a, b, c, d, 0.0, 0.0],
        &[a, b, c, d, e, f] => [a, b, c, d, e, f],
        [..] => return None,
    };
    Some((args, constants, regs.get_mut(usize::from(ri.out))?))
}

#[inline]
fn output<T: Copy>(t: &Tape<'_>, regs: &[T]) -> Option<T> {
    if t.buffers.prog.is_empty() || t.buffers.prog.len() != t.buffers.instrs.len() {
        return None;
    }
    regs.get(..idx(t.regs))?.get(usize::from(t.out)).copied()
}

fn rows<'t>(t: &'t Tape<'_>, ri: &tape::RInstr) -> Option<(&'t Table, &'t [f64])> {
    let tb = t.buffers.tables.get(idx(ri.extra))?;
    let data = t.buffers.data.get(idx(tb.start)..)?.get(..idx(tb.len))?;
    let valid = match tb.kind {
        tape::TableKind::Path2 => ri.op == Op::Path2 && !data.is_empty() && data.len() % crate::profile::SEG_WIDTH == 0,
        tape::TableKind::Grid3 => ri.op == Op::Grid3,
    };
    if valid { Some((tb, data)) } else { None }
}

// Reject fractional, non-finite and out-of-range header values.
#[inline]
pub(super) fn grid_index(value: f64) -> Option<usize> {
    let Ok(index) = u32::try_from(trunc_u64(value)) else { return None };
    if f64::from(index) != value {
        return None;
    }
    match usize::try_from(index) {
        Ok(n) => Some(n),
        Err(_) => None,
    }
}

pub(crate) fn grid_dims(h: &[f64; 8], len: usize) -> Option<[usize; 3]> {
    let [x, y, z, step, _, nx, ny, nz] = *h;
    let axis = |origin, count| {
        let size = grid_index(count)?;
        (size >= 2 && crate::graph::grid_axis_valid(origin, step, count)).then_some(size)
    };
    let (w, h, d) = (axis(x, nx)?, axis(y, ny)?, axis(z, nz)?);
    (w.checked_mul(h)?.checked_mul(d)? == len).then_some([w, h, d])
}

/// The grid field of table head `h` and values `v` at `p`, and its gradient: trilinear inside
/// the grid's box; outside, at distance `e` from it, `max(v(q) - e, e)` with `q` the nearest
/// point of the box (both are at most the distance to a solid inside the box).
pub(crate) fn grid_at(h: &[f64; 8], v: &[f64], p: [f64; 3]) -> (f64, [f64; 3]) {
    let invalid = (f64::NAN, [f64::NAN; 3]);
    let Some([w, height, _]) = grid_dims(h, v.len()) else {
        return invalid;
    };
    if !p.iter().all(|x| x.is_finite()) {
        return invalid;
    }
    let [x, y, z, step, _, nx, ny, nz] = *h;
    let [px, py, pz] = p;
    let axis = |origin: f64, count: f64, coord: f64| {
        let last = count - 1.0;
        let top = origin + last * step;
        let q = coord.clamp(origin, top);
        // Subtracting a nonzero origin can round the last index down.
        let u = if q == top { last } else { (q - origin) / step };
        let f = blaze_math::floor(u).clamp(0.0, last - 1.0);
        Some((coord - q, grid_index(f)?, (u - f).clamp(0.0, 1.0)))
    };
    let [Some((dx, ix, tx)), Some((dy, iy, ty)), Some((dz, iz, tz))] =
        [axis(x, nx, px), axis(y, ny, py), axis(z, nz, pz)]
    else {
        return invalid;
    };
    let d = [dx, dy, dz];
    let e = grid_distance(d);
    if !e.is_finite() {
        return invalid;
    }
    // Each base index is at most count - 2. The checked shape bounds the
    // product, and each row must contain both samples.
    let pair = |j: usize, k: usize| {
        let start = ix + w * (j + height * k);
        v.get(start..)?.get(..2)
    };
    let (Some(&[c000, c100]), Some(&[c010, c110]), Some(&[c001, c101]), Some(&[c011, c111])) =
        (pair(iy, iz), pair(iy + 1, iz), pair(iy, iz + 1), pair(iy + 1, iz + 1))
    else {
        return invalid;
    };
    // Exact endpoints matter: grid_box may only include the last sample there.
    let lerp = |p: f64, q: f64, s: f64| {
        if s == 0.0 {
            p
        } else if s == 1.0 {
            q
        } else if (q - p).is_finite() {
            p + (q - p) * s
        } else {
            (1.0 - s) * p + s * q
        }
    };
    let x00 = lerp(c000, c100, tx);
    let x10 = lerp(c010, c110, tx);
    let x01 = lerp(c001, c101, tx);
    let x11 = lerp(c011, c111, tx);
    let y0 = lerp(x00, x10, ty);
    let y1 = lerp(x01, x11, ty);
    let val = lerp(y0, y1, tz);
    // Opposite finite extremes can overflow a difference before interpolation
    // cancels it. Halve both operands and the step only on that cold path.
    fn slope(step: f64, delta: impl Fn(f64) -> f64) -> f64 {
        let diff = delta(1.0);
        if diff.is_finite() {
            quotient(diff, step, false)
        } else {
            quotient(delta(0.5), step * 0.5, false)
        }
    }
    let gx = slope(step, |s| lerp(
        lerp(c100 * s - c000 * s, c110 * s - c010 * s, ty),
        lerp(c101 * s - c001 * s, c111 * s - c011 * s, ty), tz,
    ));
    let gy = slope(step, |s| lerp(x10 * s - x00 * s, x11 * s - x01 * s, tz));
    let gz = slope(step, |s| y1 * s - y0 * s);
    let inside = |d: f64, g: f64| if d != 0.0 { 0.0 } else { g };
    let g = [inside(dx, gx), inside(dy, gy), inside(dz, gz)];
    let [gx, gy, gz] = g;
    if e > 0.0 {
        let inner = val - e;
        if e < inner {
            (inner, [gx - dx / e, gy - dy / e, gz - dz / e])
        } else {
            (e, d.map(|da| da / e))
        }
    } else {
        (val, g)
    }
}

fn grid_distance(d: [f64; 3]) -> f64 {
    let e2 = d.into_iter().fold(0.0, |acc, da| acc + da * da);
    if e2.is_finite() && (e2 >= f64::MIN_POSITIVE || d == [0.0; 3]) {
        blaze_math::sqrt(e2)
    } else {
        let [x, y, z] = d;
        let xy = blaze_math::hypot(x, y);
        if xy.is_infinite() { xy } else { blaze_math::hypot(xy, z) }
    }
}

/// Runs the register program on lanes, telling `seen` each instruction's value (the shipped
/// callers pass a closure that does nothing, which inlining removes).
#[inline]
fn run<R: Real>(t: &Tape<'_>, regs: &mut [R], x: R, y: R, z: R, recip: bool, seen: &mut impl FnMut(usize, R)) -> R {
    for (j, ri) in t.buffers.prog.iter().enumerate() {
        let Some(([a, b, c, d], [k0, k1, k2, k3, k4, k5], dst)) = operands(t, ri, regs) else {
            return R::splat(f64::NAN);
        };
        let v = match ri.op {
            Op::X => x,
            Op::Y => y,
            Op::Z => z,
            Op::Const => R::splat(k0),
            Op::Row => {
                ((R::splat(k0) * a + R::splat(k1) * b) + R::splat(k2) * c) + R::splat(k3)
            }
            Op::BoxBound => {
                let bx = (a - R::splat(k0)).abs() - R::splat(k3);
                let by = (b - R::splat(k1)).abs() - R::splat(k4);
                let bz = (c - R::splat(k2)).abs() - R::splat(k5);
                max_r(max_r(bx, by), bz)
            }
            Op::Path2 => {
                let Some((_, rows)) = rows(t, ri) else {
                    return R::splat(f64::NAN);
                };
                R::map2(a, b, |u, v| path_field(rows, u, v).0)
            }
            Op::Grid3 => {
                let Some((tb, vals)) = rows(t, ri) else {
                    return R::splat(f64::NAN);
                };
                R::map3(a, b, c, |u, v, w| grid_at(&tb.head, vals, [u, v, w]).0)
            }
            Op::PowConst => pure(Op::PowConst, a, b, c, d, k0, recip),
            Op::Neg | Op::Abs | Op::Sqrt | Op::Square | Op::Sin | Op::Cos | Op::Round
            | Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Min | Op::Max | Op::Atan2
            | Op::Select => pure(ri.op, a, b, c, d, 0.0, recip),
        };
        *dst = v;
        seen(j, v);
    }
    output(t, regs).unwrap_or(R::splat(f64::NAN))
}

/// The field at one point. Use [`try_eval_point`] to reject non-finite samples.
pub fn eval_point(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>) -> Result<f64, AllocFailure> {
    eval_point_each(t, p, s, &mut |_, _| {})
}

fn finite_vec(p: Vec3) -> bool {
    p.x.is_finite() && p.y.is_finite() && p.z.is_finite()
}

fn valid_distance(t: &Tape<'_>, v: f64) -> bool {
    v.is_finite() || (v == f64::INFINITY && t.aabb.is_empty())
}

/// Reject non-finite coordinates and distances, except the empty solid's +infinity.
pub fn try_eval_point(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>) -> Result<f64, EvalError> {
    if !finite_vec(p) {
        return Err(EvalError::NonFinite { index: 0 });
    }
    let value = eval_point(t, p, s).map_err(EvalError::Alloc)?;
    if !valid_distance(t, value) {
        return Err(EvalError::NonFinite { index: 0 });
    }
    Ok(value)
}

fn check_points(pts: Points<'_>) -> Result<(), EvalError> {
    for (i, ((&x, &y), &z)) in pts.x.iter().zip(pts.y).zip(pts.z).enumerate() {
        if !finite_vec(Vec3::new(x, y, z)) {
            return Err(EvalError::NonFinite { index: wide(i) });
        }
    }
    Ok(())
}

/// [`eval_point`], telling `seen` the value of every instruction (the containment oracle
/// checks each one, not only the root, where later widening could hide an inward end).
pub(crate) fn eval_point_each(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>, seen: &mut impl FnMut(usize, f64)) -> Result<f64, AllocFailure> {
    with alloc = s.buffers.alloc { ensure(&mut s.buffers.one, t.regs, 0.0)? };
    Ok(run(t, &mut s.buffers.one, p.x, p.y, p.z, false, seen))
}

/// The field at every point of `pts` into `out` (see the module's contract).
/// Rejects invalid samples as in [`try_eval_point`]. Discard `out` on error.
pub fn eval_points(t: &Tape<'_>, pts: Points<'_>, out: &mut [f64], lanes: Lanes, s: &mut Scratch<'_>) -> Result<(), EvalError> {
    eval_points_with(t, pts, out, lanes, s, NoPlant)
}

fn point_vectors<'p, 'o, const N: usize>(
    t: &Tape<'_>,
    pts: Points<'p>,
    out: &'o mut [f64],
    regs: &mut Vec<Simd<f64, N>>,
    recip: bool,
) -> Result<(Points<'p>, &'o mut [f64]), AllocFailure>
using alloc: Alloc<'_>
where
    Simd<f64, N>: Real,
{
    let n = pts.x.len();
    let (xc, yc, zc) = (pts.x.chunks_exact(N), pts.y.chunks_exact(N), pts.z.chunks_exact(N));
    let tail = Points { x: xc.remainder(), y: yc.remainder(), z: zc.remainder() };
    let mut oc = out.chunks_exact_mut(N);
    if n >= N {
        ensure(regs, t.regs, Simd::splat(0.0))?;
        for (o, (x, (y, z))) in core::iter::zip(&mut oc, core::iter::zip(xc, core::iter::zip(yc, zc))) {
            let (vx, vy, vz) = (Simd::from_slice(x), Simd::from_slice(y), Simd::from_slice(z));
            run(t, regs, vx, vy, vz, recip, &mut |_, _| {}).copy_to_slice(o);
        }
    }
    Ok((tail, oc.into_remainder()))
}

/// [`eval_points`] through the plant seam.
pub fn eval_points_with(t: &Tape<'_>, pts: Points<'_>, out: &mut [f64], lanes: Lanes, s: &mut Scratch<'_>, plant: impl Planted<CadPlant>) -> Result<(), EvalError> {
    let n = out.len();
    if pts.x.len() != n || pts.y.len() != n || pts.z.len() != n {
        return Err(EvalError::Lengths { x: wide(pts.x.len()), y: wide(pts.y.len()), z: wide(pts.z.len()), out: wide(n) });
    }
    check_points(pts)?;
    let recip = plant.has(CadPlant::VectorDivReciprocal);
    let (tail, rem_out) = match lanes {
        Lanes::One => (pts, &mut *out),
        Lanes::Four => with alloc = s.buffers.alloc { point_vectors(t, pts, out, &mut s.buffers.four, recip).map_err(EvalError::Alloc)? },
        Lanes::Eight => with alloc = s.buffers.alloc { point_vectors(t, pts, out, &mut s.buffers.eight, recip).map_err(EvalError::Alloc)? },
    };
    if !rem_out.is_empty() {
        with alloc = s.buffers.alloc { ensure(&mut s.buffers.one, t.regs, 0.0).map_err(EvalError::Alloc)? };
        for (o, (&x, (&y, &z))) in core::iter::zip(
            rem_out.iter_mut(),
            core::iter::zip(tail.x.iter(), core::iter::zip(tail.y.iter(), tail.z.iter())),
        ) {
            *o = run(t, &mut s.buffers.one, x, y, z, false, &mut |_, _| {});
        }
    }
    if let Some(i) = out.iter().position(|&v| !valid_distance(t, v)) {
        return Err(EvalError::NonFinite { index: wide(i) });
    }
    Ok(())
}

/// Which operand a choice site takes over a whole box.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Choice {
    /// Either, by the point.
    Both,
    /// `a` of a min or max; `c` of a select.
    Left,
    /// `b` of a min or max; `d` of a select.
    Right,
}

/// One [`Choice`] per choice site of a tape, in instruction order, held in the scratch that
/// [`eval_box`] wrote them to (a box allocates nothing).
#[derive(Clone, Copy)]
pub struct Choices<'c> {
    of: &'c [Choice],
}

impl<'c> Choices<'c> {
    /// Choices given directly (for a caller that keeps them, and for tests).
    pub fn of(choices: &'c [Choice]) -> Choices<'c> {
        Choices { of: choices }
    }

    /// The choices.
    pub fn as_slice(&self) -> &'c [Choice] {
        self.of
    }

    /// How many sites were decided.
    pub fn decided(&self) -> usize {
        self.of.iter().filter(|c| **c != Choice::Both).count()
    }
}

const ULPS: f64 = 64.0 * f64::EPSILON;

/// The interval of the field over `b`, and the choices it decides.
/// Scratch growth can panic on allocation failure. Use [`eval_box_with`]
/// with [`NoPlant`] to receive the allocation error instead.
pub fn eval_box<'s>(t: &Tape<'_>, b: &Aabb3, s: &'s mut Scratch<'_>) -> (Interval, Choices<'s>) {
    let buffers = &mut *s.buffers;
    let need = idx(t.regs.min(u32::from(u16::MAX) + 1));
    buffers.choices.clear();
    with alloc = buffers.alloc {
        if buffers.boxes.len() < need {
            buffers.boxes.resize(need, Interval::point(0.0));
        }
        buffers.choices.reserve(idx(t.sites));
    }
    run_box(t, b, s, NoPlant, &mut |_, _| {})
}

/// [`eval_box`] through the plant seam.
pub fn eval_box_with<'s>(t: &Tape<'_>, b: &Aabb3, s: &'s mut Scratch<'_>, plant: impl Planted<CadPlant>) -> Result<(Interval, Choices<'s>), AllocFailure> {
    eval_box_each(t, b, s, plant, &mut |_, _| {})
}

/// [`eval_box_with`], telling `seen` the interval of every instruction.
pub(crate) fn eval_box_each<'s>(
    t: &Tape<'_>,
    b: &Aabb3,
    s: &'s mut Scratch<'_>,
    plant: impl Planted<CadPlant>,
    seen: &mut impl FnMut(usize, Interval),
) -> Result<(Interval, Choices<'s>), AllocFailure> {
    let buffers = &mut *s.buffers;
    buffers.choices.clear();
    with alloc = buffers.alloc {
        ensure(&mut buffers.boxes, t.regs, Interval::point(0.0))?;
        buffers.choices.try_reserve(idx(t.sites))?;
    }
    Ok(run_box(t, b, s, plant, seen))
}

// Both entry points reserve exactly one choice per Min, Max or Select.
fn run_box<'s>(
    t: &Tape<'_>,
    b: &Aabb3,
    s: &'s mut Scratch<'_>,
    plant: impl Planted<CadPlant>,
    seen: &mut impl FnMut(usize, Interval),
) -> (Interval, Choices<'s>) {
    let s = &mut *s.buffers;
    let inward = plant.has(CadPlant::IntervalNotOutward);
    let alloc = s.alloc;
    let ch = &mut s.choices;
    let (bx, by, bz) = (Interval::hull_of(b.lo.x, b.hi.x), Interval::hull_of(b.lo.y, b.hi.y), Interval::hull_of(b.lo.z, b.hi.z));
    let regs = &mut s.boxes;
    for (j, ri) in t.buffers.prog.iter().enumerate() {
        let Some(([a, bb, c, d], [k0, k1, k2, k3, k4, k5], dst)) = operands(t, ri, regs) else {
            return (Interval::ENTIRE, Choices::of(&[]));
        };
        let v = match ri.op {
            Op::X => bx,
            Op::Y => by,
            Op::Z => bz,
            Op::Const => Interval::point(k0),
            Op::Neg => a.neg(),
            Op::Abs => a.abs(),
            Op::Sqrt => a.sqrt(),
            Op::Square => a.square(),
            Op::Sin => a.sin(),
            Op::Cos => a.cos(),
            Op::Round => a.round(),
            Op::Add => a.add(bb),
            Op::Sub => {
                if inward {
                    // The planted bug: each end rounded one step inward.
                    Interval::hull_of(next_up(a.lo() - bb.hi()), next_down(a.hi() - bb.lo()))
                } else {
                    a.sub(bb)
                }
            }
            Op::Mul => a.mul(bb),
            Op::Div => a.div(bb),
            Op::Min => {
                let choice = if a.hi() <= bb.lo() {
                    Choice::Left
                } else if bb.hi() < a.lo() {
                    Choice::Right
                } else {
                    Choice::Both
                };
                with alloc = alloc { ch.push(choice) };
                a.min(bb)
            }
            Op::Max => {
                let choice = if a.lo() >= bb.hi() {
                    Choice::Left
                } else if a.hi() < bb.lo() {
                    Choice::Right
                } else {
                    Choice::Both
                };
                with alloc = alloc { ch.push(choice) };
                a.max(bb)
            }
            Op::Select => {
                let choice = if a.hi() < bb.lo() {
                    Choice::Left
                } else if a.lo() >= bb.hi() {
                    Choice::Right
                } else {
                    Choice::Both
                };
                with alloc = alloc { ch.push(choice) };
                Interval::select_lt(a, bb, c, d)
            }
            Op::Atan2 => a.atan2(bb),
            Op::PowConst => a.pow_const(k0),
            Op::Row => {
                a.scale(k0).add(bb.scale(k1)).add(c.scale(k2)).shift(k3)
            }
            Op::BoxBound => {
                let qx = a.shift(-k0).abs().shift(-k3);
                let qy = bb.shift(-k1).abs().shift(-k4);
                let qz = c.shift(-k2).abs().shift(-k5);
                qx.max(qy).max(qz)
            }
            Op::Path2 => {
                let Some((_, rows)) = rows(t, ri) else {
                    return (Interval::ENTIRE, Choices::of(&[]));
                };
                path_box(rows, a, bb)
            }
            Op::Grid3 => {
                let Some((tb, vals)) = rows(t, ri) else {
                    return (Interval::ENTIRE, Choices::of(&[]));
                };
                let Some(sum) = t.buffers.grid_summaries.get(idx(ri.extra)) else {
                    return (Interval::ENTIRE, Choices::of(&[]));
                };
                grid_box(&tb.head, vals, sum, &t.buffers.grid_blocks, [a, bb, c])
            }
        };
        *dst = v;
        seen(j, v);
    }
    match output(t, regs) {
        Some(out) => (out, Choices { of: &s.choices }),
        None => (Interval::ENTIRE, Choices::of(&[])),
    }
}

fn finite(i: Interval) -> bool {
    i.lo().is_finite() && i.hi().is_finite()
}

/// A path's distance over a box: the centre's value, give or take the half-diagonal (the
/// field is 1-Lipschitz), widened by a rounding slack of 64 ulps of the magnitudes involved.
fn path_box(rows: &[f64], u: Interval, v: Interval) -> Interval {
    if !finite(u) || !finite(v) {
        return Interval::ENTIRE;
    }
    let (cu, cv) = (u.mid(), v.mid());
    let f = path_field(rows, cu, cv).0;
    let r = blaze_math::hypot(u.radius(), v.radius());
    let slack = ULPS * (1.0 + f.abs() + r + cu.abs() + cv.abs());
    Interval::hull_of(next_down(f - r - slack), next_up(f + r + slack))
}

/// A grid's field over a box: the least and most grid values the box's clamp touches (the
/// trilinear value is a convex combination of them), and outside the grid's box the range of
/// `max(v - e, e)` over the box's range of distances `e` to it, widened by a rounding slack.
/// Uses the tape's deterministic 2-level coarse min-max block summary (`4^3` / `16^3`) for
/// multi-block queries so coarse octree boxes avoid scanning `O(N^3)` voxels.
fn grid_box(h: &[f64; 8], vals: &[f64], sum: &GridSummary, blocks: &[[f64; 2]], p: [Interval; 3]) -> Interval {
    if !p.iter().all(|i| finite(*i)) {
        return Interval::ENTIRE;
    }
    let Some(n) = grid_dims(h, vals.len()) else {
        return Interval::ENTIRE;
    };
    let [x, y, z, step, _, nx, ny, nz] = *h;
    let [px, py, pz] = p;
    let axis = |origin: f64, count: f64, range: Interval| {
        let last = count - 1.0;
        let top = origin + last * step;
        let (plo, phi) = (range.lo(), range.hi());
        let near = if phi < origin { origin - phi } else if plo > top { plo - top } else { 0.0 };
        let far = (origin - plo).max(phi - top).max(0.0);
        let (qlo, qhi) = (plo.clamp(origin, top), phi.clamp(origin, top));
        let index = |q: f64| if q == top { last } else { ((q - origin) / step).clamp(0.0, last) };
        let lo = grid_index(blaze_math::floor(index(qlo)))?;
        let hi = grid_index(blaze_math::ceil(index(qhi)))?;
        (lo <= hi).then_some((lo, hi, near, far))
    };
    let [Some(ax), Some(ay), Some(az)] = [axis(x, nx, px), axis(y, ny, py), axis(z, nz, pz)] else {
        return Interval::ENTIRE;
    };
    let axes = [ax, ay, az];
    let lo_i = axes.map(|x| x.0);
    let hi_i = axes.map(|x| x.1);
    let e_lo = grid_distance(axes.map(|x| x.2));
    let e_hi = grid_distance(axes.map(|x| x.3));
    if !e_hi.is_finite() || !e_lo.is_finite() || hi_i.iter().zip(n).any(|(&hi, size)| hi >= size) {
        return Interval::ENTIRE;
    }
    let volume = |[x0, y0, z0]: [usize; 3], [x1, y1, z1]: [usize; 3]| {
        (x1 - x0 + 1).saturating_mul(y1 - y0 + 1).saturating_mul(z1 - z0 + 1)
    };
    let (mut vmin, mut vmax) = (f64::INFINITY, f64::NEG_INFINITY);
    if volume(lo_i, hi_i) <= 64 {
        let [x0, y0, z0] = lo_i;
        let [x1, y1, z1] = hi_i;
        let [w, height, _] = n;
        for k in z0..=z1 {
            for j in y0..=y1 {
                let row = w * (j + height * k);
                let Some(values) = vals.get(row + x0..=row + x1) else {
                    return Interval::ENTIRE;
                };
                for &v in values {
                    vmin = vmin.min(v);
                    vmax = vmax.max(v);
                }
            }
        }
    } else {
        let b1_lo = lo_i.map(|v| v / GRID_BLOCK);
        let b1_hi = hi_i.map(|v| v / GRID_BLOCK);
        let (edge, start, dims, first, last) = if volume(b1_lo, b1_hi) <= 256 {
            (GRID_BLOCK, sum.b1_start, sum.b1_dims, b1_lo, b1_hi)
        } else {
            (GRID_SUPER, sum.b2_start, sum.b2_dims, lo_i.map(|i| i / GRID_SUPER), hi_i.map(|i| i / GRID_SUPER))
        };
        // Each axis is bounded by its validated voxel dimension, so the
        // product and every row offset fit in the original voxel count.
        let shape = n.map(|size| size / edge + usize::from(size % edge != 0));
        if shape != dims.map(idx) {
            return Interval::ENTIRE;
        }
        let [w, height, depth] = shape;
        let count = w * height * depth;
        let Some(level) = blocks.get(idx(start)..).and_then(|tail| tail.get(..count)) else {
            return Interval::ENTIRE;
        };
        let [x0, y0, z0] = first;
        let [x1, y1, z1] = last;
        for k in z0..=z1 {
            for j in y0..=y1 {
                let row = w * (j + height * k);
                let Some(bounds) = level.get(row + x0..=row + x1) else {
                    return Interval::ENTIRE;
                };
                for &[lo, hi] in bounds {
                    vmin = vmin.min(lo);
                    vmax = vmax.max(hi);
                }
            }
        }
    }
    let (mut lo, mut hi) = (f64::INFINITY, f64::NEG_INFINITY);
    if e_lo == 0.0 {
        lo = vmin;
        hi = vmax;
    }
    if e_hi > 0.0 {
        lo = lo.min((vmin - e_hi).max(e_lo));
        hi = hi.max((vmax - e_lo).max(e_hi));
    }
    let slack = ULPS * (1.0 + vmin.abs().max(vmax.abs()) + e_hi + step);
    Interval::hull_of(next_down(lo - slack), next_up(hi + slack))
}

/// The tape with each decided site replaced by the operand it takes over the box the choices
/// came from (see the module's contract), in `alloc`.
pub fn simplify<'a>(t: &Tape<'_>, choices: Choices<'_>, alloc: Alloc<'a>) -> Result<Tape<'a>, CompileError> {
    simplify_with(t, choices, alloc, NoPlant)
}

/// [`simplify`] through the plant seam.
pub fn simplify_with<'a>(t: &Tape<'_>, choices: Choices<'_>, alloc: Alloc<'a>, plant: impl Planted<CadPlant>) -> Result<Tape<'a>, CompileError> {
    if wide(choices.of.len()) != u64::from(t.sites) {
        return Err(CompileError::WrongChoices { sites: u64::from(t.sites), given: wide(choices.of.len()) });
    }
    let mut site = with alloc = alloc { crate::work_vec::<Choice>(t.buffers.instrs.len()).map_err(CompileError::Alloc)? };
    let mut choice_iter = choices.of.iter().copied();
    for &Instr { op, .. } in t.buffers.instrs.iter() {
        let value = if op.choice() {
            choice_iter.next().ok_or(CompileError::WrongChoices {
                sites: u64::from(t.sites), given: wide(choices.of.len()),
            })?
        } else {
            Choice::Both
        };
        with alloc = alloc { site.try_push(value).map_err(|err| CompileError::Alloc(err.why))? };
    }
    let wrong = plant.has(CadPlant::SimplifyWrongSide);
    let keep = plant.has(CadPlant::SimplifyKeepsBothSides);
    let rewrite = |at: u32, i: &Instr| -> Rw {
        if keep {
            return Rw::Keep;
        }
        let [a, b, c, d] = i.args;
        let (left, right) = match i.op {
            Op::Min => (if wrong { b } else { a }, b),
            Op::Max => (a, b),
            Op::Select => (c, d),
            Op::X | Op::Y | Op::Z | Op::Const | Op::Neg | Op::Abs | Op::Sqrt | Op::Square
            | Op::Sin | Op::Cos | Op::Round | Op::Add | Op::Sub | Op::Mul | Op::Div
            | Op::Atan2 | Op::PowConst | Op::Row | Op::BoxBound | Op::Path2 | Op::Grid3 => return Rw::Keep,
        };
        match site.get(idx(at)).copied() {
            Some(Choice::Both) | None => Rw::Keep,
            Some(Choice::Left) => Rw::Alias(left),
            Some(Choice::Right) => Rw::Alias(right),
        }
    };
    tape::rebuild(Source::of(t), t.root, rewrite, t.level, t.aabb, t.limits, alloc, plant)
}

/// Per-lane table gradient lookup helper so `run_grad<R>` runs identically for scalar and SIMD.
trait GradLane: Real {
    fn map2_grad(a: Self, b: Self, f: impl Fn(f64, f64) -> (f64, f64, f64)) -> (Self, Self, Self);
    fn map3_grad(a: Self, b: Self, c: Self, f: impl Fn(f64, f64, f64) -> (f64, [f64; 3])) -> (Self, [Self; 3]);
}

impl GradLane for f64 {
    #[inline]
    fn map2_grad(a: f64, b: f64, f: impl Fn(f64, f64) -> (f64, f64, f64)) -> (f64, f64, f64) {
        f(a, b)
    }
    #[inline]
    fn map3_grad(a: f64, b: f64, c: f64, f: impl Fn(f64, f64, f64) -> (f64, [f64; 3])) -> (f64, [f64; 3]) {
        f(a, b, c)
    }
}

impl<const N: usize> GradLane for Simd<f64, N>
where
    Simd<f64, N>: Real,
{
    #[inline]
    fn map2_grad(a: Self, b: Self, f: impl Fn(f64, f64) -> (f64, f64, f64)) -> (Self, Self, Self) {
        let (aa, bb) = (a.to_array(), b.to_array());
        let mut out = [(0.0, 0.0, 0.0); N];
        for (slot, (x, y)) in out.iter_mut().zip(core::iter::zip(aa, bb)) {
            *slot = f(x, y);
        }
        (
            Simd::from_array(out.map(|x| x.0)),
            Simd::from_array(out.map(|x| x.1)),
            Simd::from_array(out.map(|x| x.2)),
        )
    }

    #[inline]
    fn map3_grad(a: Self, b: Self, c: Self, f: impl Fn(f64, f64, f64) -> (f64, [f64; 3])) -> (Self, [Self; 3]) {
        let (aa, bb, cc) = (a.to_array(), b.to_array(), c.to_array());
        let mut out = [(0.0, [0.0; 3]); N];
        for (slot, ((x, y), z)) in out.iter_mut().zip(core::iter::zip(aa, bb).zip(cc)) {
            *slot = f(x, y, z);
        }
        (
            Simd::from_array(out.map(|x| x.0)),
            [
                Simd::from_array(out.map(|(_, [gx, _, _])| gx)),
                Simd::from_array(out.map(|(_, [_, gy, _])| gy)),
                Simd::from_array(out.map(|(_, [_, _, gz])| gz)),
            ],
        )
    }
}

#[inline]
fn lin_r<R: Real>(ka: R, a: [R; 4], kb: R, b: [R; 4]) -> [R; 4] {
    let [_, ax, ay, az] = a;
    let [_, bx, by, bz] = b;
    [R::splat(0.0), ka * ax + kb * bx, ka * ay + kb * by, ka * az + kb * bz]
}

#[inline]
fn select4<R: Real>(m: R::Mask, a: [R; 4], b: [R; 4]) -> [R; 4] {
    let [av, ax, ay, az] = a;
    let [bv, bx, by, bz] = b;
    [R::select(m, av, bv), R::select(m, ax, bx), R::select(m, ay, by), R::select(m, az, bz)]
}

/// Forward-mode AD over `R` (`f64`, `Simd<f64, 4>`, or `Simd<f64, 8>`): bit-equal across all
/// lane widths because every lane executes the exact same IEEE operations in the same order.
#[inline]
fn run_grad<R: GradLane>(t: &Tape<'_>, regs: &mut [[R; 4]], x: R, y: R, z: R, unsigned_abs: bool, recip: bool) -> [R; 4] {
    let zero = R::splat(0.0);
    let one = R::splat(1.0);
    let z4 = [zero; 4];
    for ri in t.buffers.prog.iter() {
        let Some(([a, b, c, d], [k0, k1, k2, k3, k4, k5], dst)) = operands(t, ri, regs) else {
            return [R::splat(f64::NAN); 4];
        };
        let [av, ax, ay, az] = a;
        let [bv, bx, by, bz] = b;
        let [cv, ..] = c;
        let [dv, ..] = d;
        let [value, gx, gy, gz] = match ri.op {
            Op::X => [x, one, zero, zero],
            Op::Y => [y, zero, one, zero],
            Op::Z => [z, zero, zero, one],
            Op::Const => [R::splat(k0), zero, zero, zero],
            Op::Neg => lin_r(-one, a, zero, z4),
            Op::Abs => {
                let sgn = if unsigned_abs { one } else { R::select(av.lt(zero), -one, one) };
                lin_r(sgn, a, zero, z4)
            }
            Op::Sqrt => {
                let r = av.sqrt();
                let pos = zero.lt(r);
                let k = R::select(pos, R::splat(0.5) / R::select(pos, r, one), zero);
                lin_r(k, a, zero, z4)
            }
            Op::Square => lin_r(R::splat(2.0) * av, a, zero, z4),
            Op::Sin => lin_r(blaze_math::cos(av), a, zero, z4),
            Op::Cos => lin_r(-blaze_math::sin(av), a, zero, z4),
            Op::Round => z4,
            Op::Add => lin_r(one, a, one, b),
            Op::Sub => lin_r(one, a, -one, b),
            Op::Mul => lin_r(bv, a, av, b),
            Op::Div => {
                // Avoid squaring b and forming a reciprocal before cancellation.
                let q = quotient(av, bv, false);
                let diff = |da: R, db: R| quotient(da - q * db, bv, false);
                [zero, diff(ax, bx), diff(ay, by), diff(az, bz)]
            }
            Op::Min => select4(bv.lt(av), b, a),
            Op::Max => select4(av.lt(bv), b, a),
            Op::Select => select4(av.lt(bv), c, d),
            Op::Atan2 => {
                // Normalize before squaring so only the origin has a zero norm.
                let limit = R::splat(f64::MAX);
                let finite = av.abs().le(limit) & bv.abs().le(limit);
                let scale = R::select(finite, max_r(av.abs(), bv.abs()), zero);
                let m = zero.lt(scale);
                let den = R::select(m, scale, one);
                let (u, v) = (R::select(m, av, zero) / den, R::select(m, bv, zero) / den);
                let q = R::select(m, u * u + v * v, one);
                let diff = |da: R, db: R| quotient((v * da - u * db) / q, den, false);
                select4(m, [zero, diff(ax, bx), diff(ay, by), diff(az, bz)], z4)
            }
            Op::PowConst => {
                let k = k0;
                let pos = zero.lt(av);
                let safe_a = R::select(pos, av, one);
                let dp = R::select(pos, R::splat(k) * blaze_math::pow(safe_a, R::splat(k - 1.0)), zero);
                lin_r(dp, a, zero, z4)
            }
            Op::Row => {
                let ab = lin_r(R::splat(k0), a, R::splat(k1), b);
                lin_r(one, ab, R::splat(k2), c)
            }
            Op::BoxBound => {
                let mut best = [R::splat(f64::NEG_INFINITY), zero, zero, zero];
                for (q, (ci, hi)) in core::iter::zip([a, b, c], [(k0, k3), (k1, k4), (k2, k5)]) {
                    let [qv, ..] = q;
                    let diff = qv - R::splat(ci);
                    let v = diff.abs() - R::splat(hi);
                    let [prev, ..] = best;
                    let take = prev.lt(v);
                    let sgn = R::select(diff.lt(zero), -one, one);
                    let [_, dx, dy, dz] = lin_r(sgn, q, zero, z4);
                    best = select4(take, [v, dx, dy, dz], best);
                }
                best
            }
            Op::Path2 => {
                let Some((_, rows)) = rows(t, ri) else {
                    return [R::splat(f64::NAN); 4];
                };
                let (val, gx, gy) = R::map2_grad(av, bv, |u, v| path_field(rows, u, v));
                let [_, dx, dy, dz] = lin_r(gx, a, gy, b);
                [val, dx, dy, dz]
            }
            Op::Grid3 => {
                let Some((tb, vals)) = rows(t, ri) else {
                    return [R::splat(f64::NAN); 4];
                };
                let (val, [gx, gy, gz]) = R::map3_grad(av, bv, cv, |u, v, w| grid_at(&tb.head, vals, [u, v, w]));
                let ab = lin_r(gx, a, gy, b);
                let [_, dx, dy, dz] = lin_r(one, ab, gz, c);
                [val, dx, dy, dz]
            }
        };
        // The value is the point form's, bit for bit.
        let value = match ri.op {
            Op::X | Op::Y | Op::Z | Op::Const | Op::Min | Op::Max | Op::Select | Op::BoxBound | Op::Path2 | Op::Grid3 => value,
            Op::Row => {
                ((R::splat(k0) * av + R::splat(k1) * bv) + R::splat(k2) * cv) + R::splat(k3)
            }
            Op::PowConst => pure(ri.op, av, bv, cv, dv, k0, recip),
            Op::Neg | Op::Abs | Op::Sqrt | Op::Square | Op::Sin | Op::Cos | Op::Round
            | Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Atan2 => pure(ri.op, av, bv, cv, dv, 0.0, recip),
        };
        *dst = [value, gx, gy, gz];
    }
    output(t, regs).unwrap_or([R::splat(f64::NAN); 4])
}

/// The field and its gradient at `p`. Use [`try_eval_grad`] to reject non-finite samples.
pub fn eval_grad(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>) -> Result<(f64, Vec3), AllocFailure> {
    eval_grad_with(t, p, s, NoPlant)
}

/// As [`try_eval_point`], also rejecting a non-finite gradient.
pub fn try_eval_grad(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>) -> Result<(f64, Vec3), EvalError> {
    if !finite_vec(p) {
        return Err(EvalError::NonFinite { index: 0 });
    }
    let (value, grad) = eval_grad(t, p, s).map_err(EvalError::Alloc)?;
    if !valid_distance(t, value) || !finite_vec(grad) {
        return Err(EvalError::NonFinite { index: 0 });
    }
    Ok((value, grad))
}

/// [`eval_grad`] through the plant seam.
pub fn eval_grad_with(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>, plant: impl Planted<CadPlant>) -> Result<(f64, Vec3), AllocFailure> {
    let unsigned_abs = plant.has(CadPlant::GradAbsSignIgnored);
    with alloc = s.buffers.alloc { ensure(&mut s.buffers.grads, t.regs, [0.0; 4])? };
    let [value, gx, gy, gz] = run_grad(t, &mut s.buffers.grads, p.x, p.y, p.z, unsigned_abs, false);
    Ok((value, Vec3::new(gx, gy, gz)))
}

/// The field values and forward-mode gradients at every point of `pts`, writing into `vals` and
/// `grads`, bit-equal to scalar [`eval_grad`] at every [`Lanes`] width.
/// Rejects invalid samples as in [`try_eval_grad`]. Discard both outputs on error.
pub fn eval_grads(
    t: &Tape<'_>,
    pts: Points<'_>,
    vals: &mut [f64],
    grads: &mut [Vec3],
    lanes: Lanes,
    s: &mut Scratch<'_>,
) -> Result<(), EvalError> {
    eval_grads_with(t, pts, vals, grads, lanes, s, NoPlant)
}

fn grad_vectors<'p, 'o, const N: usize>(
    t: &Tape<'_>,
    pts: Points<'p>,
    vals: &'o mut [f64],
    grads: &'o mut [Vec3],
    regs: &mut Vec<[Simd<f64, N>; 4]>,
    unsigned_abs: bool,
    recip: bool,
) -> Result<(Points<'p>, &'o mut [f64], &'o mut [Vec3]), AllocFailure>
using alloc: Alloc<'_>
where
    Simd<f64, N>: Real,
{
    let n = pts.x.len();
    let (xc, yc, zc) = (pts.x.chunks_exact(N), pts.y.chunks_exact(N), pts.z.chunks_exact(N));
    let tail = Points { x: xc.remainder(), y: yc.remainder(), z: zc.remainder() };
    let mut vc = vals.chunks_exact_mut(N);
    let mut gc = grads.chunks_exact_mut(N);
    if n >= N {
        ensure(regs, t.regs, [Simd::splat(0.0); 4])?;
        for ((v_out, g_out), (x, (y, z))) in core::iter::zip(
            core::iter::zip(&mut vc, &mut gc),
            core::iter::zip(xc, core::iter::zip(yc, zc)),
        ) {
            let (vx, vy, vz) = (Simd::from_slice(x), Simd::from_slice(y), Simd::from_slice(z));
            let [value, gx, gy, gz] = run_grad(t, regs, vx, vy, vz, unsigned_abs, recip);
            value.copy_to_slice(v_out);
            let lanes = core::iter::zip(gx.to_array(), gy.to_array()).zip(gz.to_array());
            for (slot, ((x, y), z)) in g_out.iter_mut().zip(lanes) {
                *slot = Vec3::new(x, y, z);
            }
        }
    }
    Ok((tail, vc.into_remainder(), gc.into_remainder()))
}

/// [`eval_grads`] through the plant seam.
pub fn eval_grads_with(
    t: &Tape<'_>,
    pts: Points<'_>,
    vals: &mut [f64],
    grads: &mut [Vec3],
    lanes: Lanes,
    s: &mut Scratch<'_>,
    plant: impl Planted<CadPlant>,
) -> Result<(), EvalError> {
    let n = vals.len();
    if pts.x.len() != n || pts.y.len() != n || pts.z.len() != n || grads.len() != n {
        return Err(EvalError::GradLengths {
            x: wide(pts.x.len()),
            y: wide(pts.y.len()),
            z: wide(pts.z.len()),
            vals: wide(n),
            grads: wide(grads.len()),
        });
    }
    check_points(pts)?;
    let unsigned_abs = plant.has(CadPlant::GradAbsSignIgnored);
    let recip = plant.has(CadPlant::VectorDivReciprocal);
    let (tail, rem_vals, rem_grads) = match lanes {
        Lanes::One => (pts, &mut *vals, &mut *grads),
        Lanes::Four => with alloc = s.buffers.alloc { grad_vectors(t, pts, vals, grads, &mut s.buffers.grads_four, unsigned_abs, recip).map_err(EvalError::Alloc)? },
        Lanes::Eight => with alloc = s.buffers.alloc { grad_vectors(t, pts, vals, grads, &mut s.buffers.grads_eight, unsigned_abs, recip).map_err(EvalError::Alloc)? },
    };
    if !rem_vals.is_empty() {
        with alloc = s.buffers.alloc { ensure(&mut s.buffers.grads, t.regs, [0.0; 4]).map_err(EvalError::Alloc)? };
        for ((v_out, g_out), (&x, (&y, &z))) in core::iter::zip(
            core::iter::zip(rem_vals.iter_mut(), rem_grads.iter_mut()),
            core::iter::zip(tail.x.iter(), core::iter::zip(tail.y.iter(), tail.z.iter())),
        ) {
            let [value, gx, gy, gz] = run_grad(t, &mut s.buffers.grads, x, y, z, unsigned_abs, false);
            *v_out = value;
            *g_out = Vec3::new(gx, gy, gz);
        }
    }
    for (i, (&value, &grad)) in vals.iter().zip(grads.iter()).enumerate() {
        if !valid_distance(t, value) || !finite_vec(grad) {
            return Err(EvalError::NonFinite { index: wide(i) });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_units::Length;

    use super::*;
    use crate::level::Bound;
    use crate::{BoxOpts, CompileOpts, Graph, GraphOpts, Placement, SphereOpts, compile};

    fn ref_grid_at(h: &[f64; 8], v: &[f64], p: [f64; 3]) -> (f64, [f64; 3]) {
        let n = [h[5], h[6], h[7]].map(|value| grid_index(value).unwrap());
        let step = h[3];
        let mut d = [0.0; 3];
        let mut i0 = [0usize; 3];
        let mut t = [0.0; 3];
        let mut e2 = 0.0;
        for a in 0..3 {
            let top = h[a] + (h[a + 5] - 1.0) * step;
            let q = p[a].clamp(h[a], top);
            d[a] = p[a] - q;
            e2 += d[a] * d[a];
            let u = (q - h[a]) / step;
            let f = blaze_math::floor(u).clamp(0.0, h[a + 5] - 2.0);
            i0[a] = grid_index(f).unwrap();
            t[a] = (u - f).clamp(0.0, 1.0);
        }
        let at = |a: usize, b: usize, c: usize| v[(i0[0] + a) + n[0] * ((i0[1] + b) + n[1] * (i0[2] + c))];
        let lerp = |p: f64, q: f64, s: f64| if s == 1.0 { q } else { p + (q - p) * s };
        let (c000, c100, c010, c110) = (at(0, 0, 0), at(1, 0, 0), at(0, 1, 0), at(1, 1, 0));
        let (c001, c101, c011, c111) = (at(0, 0, 1), at(1, 0, 1), at(0, 1, 1), at(1, 1, 1));
        let x00 = lerp(c000, c100, t[0]);
        let x10 = lerp(c010, c110, t[0]);
        let x01 = lerp(c001, c101, t[0]);
        let x11 = lerp(c011, c111, t[0]);
        let y0 = lerp(x00, x10, t[1]);
        let y1 = lerp(x01, x11, t[1]);
        let val = lerp(y0, y1, t[2]);
        let gx = lerp(lerp(c100 - c000, c110 - c010, t[1]), lerp(c101 - c001, c111 - c011, t[1]), t[2]) / step;
        let gy = lerp(x10 - x00, x11 - x01, t[2]) / step;
        let gz = (y1 - y0) / step;
        let mut g = [gx, gy, gz];
        for a in 0..3 {
            if d[a] != 0.0 {
                g[a] = 0.0;
            }
        }
        if e2 > 0.0 {
            let e = blaze_math::sqrt(e2);
            let inner = val - e;
            if e < inner {
                (inner, [g[0] - d[0] / e, g[1] - d[1] / e, g[2] - d[2] / e])
            } else {
                (e, [d[0] / e, d[1] / e, d[2] / e])
            }
        } else {
            (val, g)
        }
    }

    #[test]
    fn grid_endpoint_does_not_lose_the_last_sample_to_cancellation() {
        let h = [0.0, 0.0, 0.0, 1.0, 0.0, 2.0, 2.0, 2.0];
        let vals = [1e30, 1.0, 1e30, 1.0, 1e30, 1.0, 1e30, 1.0];
        let p = [1.0, 0.0, 0.0];
        let value = grid_at(&h, &vals, p).0;
        assert_eq!(value, 1.0);
        let summary = GridSummary { b1_start: 0, b1_dims: [0; 3], b2_start: 0, b2_dims: [0; 3] };
        assert!(grid_box(&h, &vals, &summary, &[], p.map(Interval::point)).contains(value));
        let shifted = [1.0, 0.0, 0.0, 0.2, 0.0, 2.0, 2.0, 2.0];
        let end = [1.2, 0.0, 0.0];
        assert_eq!(grid_at(&shifted, &vals, end).0, 1.0);
        assert!(grid_box(&shifted, &vals, &summary, &[], end.map(Interval::point)).hi() < 2.0);
    }

    #[test]
    fn grid_at_and_grid_box_match_reference_bits() {
        let h = [-1.0, -1.0, -1.0, 1.0, 0.0, 3.0, 3.0, 3.0];
        let mut vals = [0.0; 27];
        let coords = [-1.0, 0.0, 1.0];
        for (k, z) in coords.into_iter().enumerate() {
            for (j, y) in coords.into_iter().enumerate() {
                for (i, x) in coords.into_iter().enumerate() {
                    vals[i + 3 * (j + 3 * k)] = blaze_math::sqrt(x * x + y * y + z * z) - 0.5;
                }
            }
        }
        let samples = [
            [0.25, -0.35, 0.40],
            [-0.90, 0.85, -0.10],
            [1.15, -0.20, 0.10],
            [2.50, -0.20, 0.10],
            [-3.00, 2.25, 4.10],
        ];
        for p in samples {
            let got = grid_at(&h, &vals, p);
            let exp = ref_grid_at(&h, &vals, p);
            assert!(got.0.to_bits() == exp.0.to_bits(), "grid_at val mismatch at {p:?}: {got:?} vs {exp:?}");
            assert!(
                got.1.map(f64::to_bits) == exp.1.map(f64::to_bits),
                "grid_at grad mismatch at {p:?}: {got:?} vs {exp:?}"
            );
        }

        // Verify `grid_box` contains every corner and midpoint for both interior and exterior boxes.
        let summary = GridSummary { b1_start: 0, b1_dims: [0, 0, 0], b2_start: 0, b2_dims: [0, 0, 0] };
        let boxes = [
            [Interval::hull_of(-0.4, 0.6), Interval::hull_of(-0.5, 0.3), Interval::hull_of(-0.2, 0.7)],
            [Interval::hull_of(1.2, 2.1), Interval::hull_of(-0.5, 0.5), Interval::hull_of(-0.5, 0.5)],
        ];
        for bx in boxes {
            let iv = grid_box(&h, &vals, &summary, &[], bx);
            for mask in 0..8usize {
                let corner = [
                    if mask & 1 == 0 { bx[0].lo() } else { bx[0].hi() },
                    if mask & 2 == 0 { bx[1].lo() } else { bx[1].hi() },
                    if mask & 4 == 0 { bx[2].lo() } else { bx[2].hi() },
                ];
                let v = grid_at(&h, &vals, corner).0;
                assert!(iv.contains(v), "grid_box {iv:?} must contain corner {corner:?} val {v}");
            }
            let mid = [bx[0].mid(), bx[1].mid(), bx[2].mid()];
            let vm = grid_at(&h, &vals, mid).0;
            assert!(iv.contains(vm), "grid_box {iv:?} must contain mid {mid:?} val {vm}");
        }
    }

    #[test]
    fn chunked_points_grads_and_simplify_match_scalar_bits() {
        let a = blaze_own::testing::heap().alloc();
        let mut g = Graph::new(GraphOpts { alloc: a, .. });
        let s = g.sphere(SphereOpts { radius: Length::nm(10_000_000), .. }).unwrap().weaken::<Bound>();
        let b = g
            .cuboid(BoxOpts {
                size: [Length::nm(14_000_000), Length::nm(12_000_000), Length::nm(16_000_000)],
                round: Length::nm(1_000_000),
                ..
            })
            .unwrap()
            .weaken::<Bound>();
        let b = g.place(b, Placement::shift(Length::nm(25_000_000), Length::nm(0), Length::nm(0))).unwrap();
        let u = g.union(s, b).unwrap();
        let tape = compile(&g, u.id(), CompileOpts { alloc: a, .. }).unwrap();

        // 11 points (non-multiple of 4 and 8) exercises SIMD chunks + scalar remainder tails.
        let xs = [-0.015, -0.008, -0.002, 0.004, 0.009, 0.014, 0.019, 0.024, 0.029, 0.033, 0.041];
        let ys = [-0.011, 0.003, -0.007, 0.012, -0.001, 0.006, -0.009, 0.002, 0.008, -0.004, 0.013];
        let zs = [0.005, -0.006, 0.009, -0.003, 0.011, -0.008, 0.001, 0.007, -0.012, 0.004, -0.002];
        let pts = Points { x: &xs, y: &ys, z: &zs };
        let mut scratch = Scratch::new(a);

        let mut p1 = [0.0; 11];
        let mut p4 = [0.0; 11];
        let mut p8 = [0.0; 11];
        eval_points(&tape, pts, &mut p1, Lanes::One, &mut scratch).unwrap();
        eval_points(&tape, pts, &mut p4, Lanes::Four, &mut scratch).unwrap();
        eval_points(&tape, pts, &mut p8, Lanes::Eight, &mut scratch).unwrap();
        assert!(p1.map(f64::to_bits) == p4.map(f64::to_bits), "Lanes::Four eval_points must match scalar bits");
        assert!(p1.map(f64::to_bits) == p8.map(f64::to_bits), "Lanes::Eight eval_points must match scalar bits");

        let mut v1 = [0.0; 11];
        let mut v4 = [0.0; 11];
        let mut v8 = [0.0; 11];
        let mut g1 = [Vec3::ZERO; 11];
        let mut g4 = [Vec3::ZERO; 11];
        let mut g8 = [Vec3::ZERO; 11];
        eval_grads(&tape, pts, &mut v1, &mut g1, Lanes::One, &mut scratch).unwrap();
        eval_grads(&tape, pts, &mut v4, &mut g4, Lanes::Four, &mut scratch).unwrap();
        eval_grads(&tape, pts, &mut v8, &mut g8, Lanes::Eight, &mut scratch).unwrap();
        assert!(v1.map(f64::to_bits) == v4.map(f64::to_bits), "Lanes::Four grad vals must match scalar bits");
        assert!(v1.map(f64::to_bits) == v8.map(f64::to_bits), "Lanes::Eight grad vals must match scalar bits");
        for i in 0..11 {
            assert!(g1[i].x.to_bits() == g4[i].x.to_bits() && g1[i].y.to_bits() == g4[i].y.to_bits() && g1[i].z.to_bits() == g4[i].z.to_bits());
            assert!(g1[i].x.to_bits() == g8[i].x.to_bits() && g1[i].y.to_bits() == g8[i].y.to_bits() && g1[i].z.to_bits() == g8[i].z.to_bits());
        }

        // Empty and sub-chunk (`n = 3`) slices must also match cleanly.
        let empty = Points { x: &[], y: &[], z: &[] };
        eval_points(&tape, empty, &mut [], Lanes::Eight, &mut scratch).unwrap();
        eval_grads(&tape, empty, &mut [], &mut [], Lanes::Eight, &mut scratch).unwrap();

        let sub = Points { x: &xs[..3], y: &ys[..3], z: &zs[..3] };
        let mut sub_p = [0.0; 3];
        let mut sub_v = [0.0; 3];
        let mut sub_g = [Vec3::ZERO; 3];
        eval_points(&tape, sub, &mut sub_p, Lanes::Eight, &mut scratch).unwrap();
        eval_grads(&tape, sub, &mut sub_v, &mut sub_g, Lanes::Eight, &mut scratch).unwrap();
        assert!(sub_p.map(f64::to_bits) == [p1[0], p1[1], p1[2]].map(f64::to_bits));
        assert!(sub_v.map(f64::to_bits) == [v1[0], v1[1], v1[2]].map(f64::to_bits));

        // Simplify over a box well inside the sphere's side must agree bit-for-bit with full tape.
        let region = Aabb3::new(Vec3::new(-0.005, -0.005, -0.005), Vec3::new(0.005, 0.005, 0.005));
        let (_iv, choices) = eval_box(&tape, &region, &mut scratch);
        let simp = simplify(&tape, choices, a).unwrap();
        let probe = Vec3::new(0.001, -0.002, 0.003);
        let full_v = eval_point(&tape, probe, &mut scratch).unwrap();
        let simp_v = eval_point(&simp, probe, &mut scratch).unwrap();
        assert!(full_v.to_bits() == simp_v.to_bits(), "simplified tape must match full tape bits");
    }
}
