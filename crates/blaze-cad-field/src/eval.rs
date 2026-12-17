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
use blaze_own::{Alloc, cap::Vec};

use crate::error::{CompileError, EvalError};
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

impl ScratchBuffers<'_> {
    fn free(self) {
        with alloc = self.alloc {
            self.one.free();
            self.four.free();
            self.eight.free();
            self.boxes.free();
            self.choices.free();
            self.grads.free();
            self.grads_four.free();
            self.grads_eight.free();
        }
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
            buffers: blaze_own::LinearGuard::new(buffers, ScratchBuffers::free),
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
fn ensure<T: Copy>(v: &mut Vec<T>, n: u32, zero: T) using alloc: Alloc<'_> {
    // Register addresses are u16. Never resize from a larger, malformed count.
    let need = n.min(u32::from(u16::MAX) + 1) as usize;
    if v.len() < need {
        v.resize(need, zero);
    }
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
fn operands<'t, 'r, T: Copy>(
    t: &'t Tape<'_>, ri: &tape::RInstr, regs: &'r mut [T],
) -> Option<([T; 4], &'t [f64], &'r mut T)> {
    let regs = regs.get_mut(..t.regs as usize)?;
    let [a, b, c, d] = ri.args;
    let args = [*regs.get(a as usize)?, *regs.get(b as usize)?, *regs.get(c as usize)?, *regs.get(d as usize)?];
    let width = ri.op.pool();
    let start = if width == 0 { 0 } else { ri.extra as usize };
    let constants = t.buffers.pool.get(start..)?.get(..width)?;
    Some((args, constants, regs.get_mut(ri.out as usize)?))
}

#[inline]
fn output<T: Copy>(t: &Tape<'_>, regs: &[T]) -> Option<T> {
    if t.buffers.prog.is_empty() || t.buffers.prog.len() != t.buffers.instrs.len() {
        return None;
    }
    regs.get(..t.regs as usize)?.get(t.out as usize).copied()
}

fn rows<'t>(t: &'t Tape<'_>, ri: &tape::RInstr) -> Option<(&'t Table, &'t [f64])> {
    let tb = t.buffers.tables.get(ri.extra as usize)?;
    let data = t.buffers.data.get(tb.start as usize..)?.get(..tb.len as usize)?;
    let valid = match tb.kind {
        tape::TableKind::Path2 => ri.op == Op::Path2 && !data.is_empty() && data.len() % crate::profile::SEG_WIDTH == 0,
        tape::TableKind::Grid3 => ri.op == Op::Grid3,
    };
    if valid { Some((tb, data)) } else { None }
}

pub(crate) fn grid_dims(h: &[f64; 8], len: usize) -> Option<[usize; 3]> {
    let mut n = [0; 3];
    for a in 0..3 {
        let count = h[a + 5];
        if !count.is_finite() || count < 2.0 || count > f64::from(u32::MAX)
            || blaze_math::floor(count) != count || !crate::graph::grid_axis_valid(h[a], h[3], count)
        {
            return None;
        }
        n[a] = count as usize;
    }
    if n[0].checked_mul(n[1])?.checked_mul(n[2])? != len {
        return None;
    }
    Some(n)
}

/// The grid field of table head `h` and values `v` at `p`, and its gradient: trilinear inside
/// the grid's box; outside, at distance `e` from it, `max(v(q) - e, e)` with `q` the nearest
/// point of the box (both are at most the distance to a solid inside the box).
pub(crate) fn grid_at(h: &[f64; 8], v: &[f64], p: [f64; 3]) -> (f64, [f64; 3]) {
    let Some(n) = grid_dims(h, v.len()) else {
        return (f64::NAN, [f64::NAN; 3]);
    };
    if !p.iter().all(|x| x.is_finite()) {
        return (f64::NAN, [f64::NAN; 3]);
    }
    let step = h[3];
    let axes: [(f64, usize, f64); 3] = core::array::from_fn(|a| {
        let top = h[a] + (n[a] - 1) as f64 * step;
        let q = p[a].clamp(h[a], top);
        let da = p[a] - q;
        // Subtracting a nonzero origin can round the last index down.
        let u = if q == top { (n[a] - 1) as f64 } else { (q - h[a]) / step };
        let f = blaze_math::floor(u).clamp(0.0, (n[a] - 2) as f64);
        (da, f as usize, (u - f).clamp(0.0, 1.0))
    });
    let d = axes.map(|x| x.0);
    let i0 = axes.map(|x| x.1);
    let t = axes.map(|x| x.2);
    let e = grid_distance(d);
    if !e.is_finite() {
        return (f64::NAN, [f64::NAN; 3]);
    }
    let at = |a: usize, b: usize, c: usize| v[(i0[0] + a) + n[0] * ((i0[1] + b) + n[1] * (i0[2] + c))];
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
    let (c000, c100, c010, c110) = (at(0, 0, 0), at(1, 0, 0), at(0, 1, 0), at(1, 1, 0));
    let (c001, c101, c011, c111) = (at(0, 0, 1), at(1, 0, 1), at(0, 1, 1), at(1, 1, 1));
    let x00 = lerp(c000, c100, t[0]);
    let x10 = lerp(c010, c110, t[0]);
    let x01 = lerp(c001, c101, t[0]);
    let x11 = lerp(c011, c111, t[0]);
    let y0 = lerp(x00, x10, t[1]);
    let y1 = lerp(x01, x11, t[1]);
    let val = lerp(y0, y1, t[2]);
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
        lerp(c100 * s - c000 * s, c110 * s - c010 * s, t[1]),
        lerp(c101 * s - c001 * s, c111 * s - c011 * s, t[1]), t[2],
    ));
    let gy = slope(step, |s| lerp(x10 * s - x00 * s, x11 * s - x01 * s, t[2]));
    let gz = slope(step, |s| y1 * s - y0 * s);
    let raw_g = [gx, gy, gz];
    let g = core::array::from_fn(|a| if d[a] != 0.0 { 0.0 } else { raw_g[a] });
    if e > 0.0 {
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

fn grid_distance(d: [f64; 3]) -> f64 {
    let e2 = d.into_iter().fold(0.0, |acc, da| acc + da * da);
    if e2.is_finite() && (e2 >= f64::MIN_POSITIVE || d == [0.0; 3]) {
        blaze_math::sqrt(e2)
    } else {
        let xy = blaze_math::hypot(d[0], d[1]);
        if xy.is_infinite() { xy } else { blaze_math::hypot(xy, d[2]) }
    }
}

/// Runs the register program on lanes, telling `seen` each instruction's value (the shipped
/// callers pass a closure that does nothing, which inlining removes).
#[inline]
fn run<R: Real>(t: &Tape<'_>, regs: &mut [R], x: R, y: R, z: R, recip: bool, seen: &mut impl FnMut(usize, R)) -> R {
    for (j, ri) in t.buffers.prog.iter().enumerate() {
        let Some(([a, b, c, d], k, dst)) = operands(t, ri, regs) else {
            return R::splat(f64::NAN);
        };
        let v = match ri.op {
            Op::X => x,
            Op::Y => y,
            Op::Z => z,
            Op::Const => R::splat(k[0]),
            Op::Row => {
                ((R::splat(k[0]) * a + R::splat(k[1]) * b) + R::splat(k[2]) * c) + R::splat(k[3])
            }
            Op::BoxBound => {
                let bx = (a - R::splat(k[0])).abs() - R::splat(k[3]);
                let by = (b - R::splat(k[1])).abs() - R::splat(k[4]);
                let bz = (c - R::splat(k[2])).abs() - R::splat(k[5]);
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
            Op::PowConst => pure(Op::PowConst, a, b, c, d, k[0], recip),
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
pub fn eval_point(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>) -> f64 {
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
    let value = eval_point(t, p, s);
    if !valid_distance(t, value) {
        return Err(EvalError::NonFinite { index: 0 });
    }
    Ok(value)
}

fn check_points(pts: Points<'_>) -> Result<(), EvalError> {
    for i in 0..pts.x.len() {
        if !finite_vec(Vec3::new(pts.x[i], pts.y[i], pts.z[i])) {
            return Err(EvalError::NonFinite { index: i as u64 });
        }
    }
    Ok(())
}

/// [`eval_point`], telling `seen` the value of every instruction (the containment oracle
/// checks each one, not only the root, where later widening could hide an inward end).
pub(crate) fn eval_point_each(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>, seen: &mut impl FnMut(usize, f64)) -> f64 {
    with alloc = s.buffers.alloc { ensure(&mut s.buffers.one, t.regs, 0.0) };
    run(t, &mut s.buffers.one, p.x, p.y, p.z, false, seen)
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
) -> (Points<'p>, &'o mut [f64])
using alloc: Alloc<'_>
where
    Simd<f64, N>: Real,
{
    let n = pts.x.len();
    let (xc, yc, zc) = (pts.x.chunks_exact(N), pts.y.chunks_exact(N), pts.z.chunks_exact(N));
    let tail = Points { x: xc.remainder(), y: yc.remainder(), z: zc.remainder() };
    let mut oc = out.chunks_exact_mut(N);
    if n >= N {
        ensure(regs, t.regs, Simd::splat(0.0));
        for (o, (x, (y, z))) in core::iter::zip(&mut oc, core::iter::zip(xc, core::iter::zip(yc, zc))) {
            let (vx, vy, vz) = (Simd::from_slice(x), Simd::from_slice(y), Simd::from_slice(z));
            run(t, regs, vx, vy, vz, recip, &mut |_, _| {}).copy_to_slice(o);
        }
    }
    (tail, oc.into_remainder())
}

/// [`eval_points`] through the plant seam.
pub fn eval_points_with(t: &Tape<'_>, pts: Points<'_>, out: &mut [f64], lanes: Lanes, s: &mut Scratch<'_>, plant: impl Planted<CadPlant>) -> Result<(), EvalError> {
    let n = out.len();
    if pts.x.len() != n || pts.y.len() != n || pts.z.len() != n {
        return Err(EvalError::Lengths { x: pts.x.len() as u64, y: pts.y.len() as u64, z: pts.z.len() as u64, out: n as u64 });
    }
    check_points(pts)?;
    let recip = plant.has(CadPlant::VectorDivReciprocal);
    let (tail, rem_out) = match lanes {
        Lanes::One => (pts, &mut *out),
        Lanes::Four => with alloc = s.buffers.alloc { point_vectors(t, pts, out, &mut s.buffers.four, recip) },
        Lanes::Eight => with alloc = s.buffers.alloc { point_vectors(t, pts, out, &mut s.buffers.eight, recip) },
    };
    if !rem_out.is_empty() {
        with alloc = s.buffers.alloc { ensure(&mut s.buffers.one, t.regs, 0.0) };
        for (o, (&x, (&y, &z))) in core::iter::zip(
            rem_out.iter_mut(),
            core::iter::zip(tail.x.iter(), core::iter::zip(tail.y.iter(), tail.z.iter())),
        ) {
            *o = run(t, &mut s.buffers.one, x, y, z, false, &mut |_, _| {});
        }
    }
    if let Some(i) = out.iter().position(|&v| !valid_distance(t, v)) {
        return Err(EvalError::NonFinite { index: i as u64 });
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
pub fn eval_box<'s>(t: &Tape<'_>, b: &Aabb3, s: &'s mut Scratch<'_>) -> (Interval, Choices<'s>) {
    eval_box_with(t, b, s, NoPlant)
}

/// [`eval_box`] through the plant seam.
pub fn eval_box_with<'s>(t: &Tape<'_>, b: &Aabb3, s: &'s mut Scratch<'_>, plant: impl Planted<CadPlant>) -> (Interval, Choices<'s>) {
    eval_box_each(t, b, s, plant, &mut |_, _| {})
}

/// [`eval_box_with`], telling `seen` the interval of every instruction.
pub(crate) fn eval_box_each<'s>(
    t: &Tape<'_>,
    b: &Aabb3,
    s: &'s mut Scratch<'_>,
    plant: impl Planted<CadPlant>,
    seen: &mut impl FnMut(usize, Interval),
) -> (Interval, Choices<'s>) {
    let s = &mut *s.buffers;
    let inward = plant.has(CadPlant::IntervalNotOutward);
    with alloc = s.alloc { ensure(&mut s.boxes, t.regs, Interval::point(0.0)) };
    s.choices.clear();
    let alloc = s.alloc;
    let ch = &mut s.choices;
    let (bx, by, bz) = (Interval::hull_of(b.lo.x, b.hi.x), Interval::hull_of(b.lo.y, b.hi.y), Interval::hull_of(b.lo.z, b.hi.z));
    let regs = &mut s.boxes;
    for (j, ri) in t.buffers.prog.iter().enumerate() {
        let Some(([a, bb, c, d], k, dst)) = operands(t, ri, regs) else {
            return (Interval::ENTIRE, Choices::of(&[]));
        };
        let v = match ri.op {
            Op::X => bx,
            Op::Y => by,
            Op::Z => bz,
            Op::Const => Interval::point(k[0]),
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
            Op::PowConst => a.pow_const(k[0]),
            Op::Row => {
                a.scale(k[0]).add(bb.scale(k[1])).add(c.scale(k[2])).shift(k[3])
            }
            Op::BoxBound => {
                let qx = a.shift(-k[0]).abs().shift(-k[3]);
                let qy = bb.shift(-k[1]).abs().shift(-k[4]);
                let qz = c.shift(-k[2]).abs().shift(-k[5]);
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
                let Some(sum) = t.buffers.grid_summaries.get(ri.extra as usize) else {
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
    let step = h[3];
    let axes: [(usize, usize, f64, f64); 3] = core::array::from_fn(|a| {
        let top = h[a] + (n[a] - 1) as f64 * step;
        let (plo, phi) = (p[a].lo(), p[a].hi());
        let near = if phi < h[a] { h[a] - phi } else if plo > top { plo - top } else { 0.0 };
        let far = (h[a] - plo).max(phi - top).max(0.0);
        let (qlo, qhi) = (plo.clamp(h[a], top), phi.clamp(h[a], top));
        let last = (n[a] - 1) as f64;
        let index = |q: f64| if q == top { last } else { ((q - h[a]) / step).clamp(0.0, last) };
        let lo = blaze_math::floor(index(qlo)) as usize;
        let hi = blaze_math::ceil(index(qhi)) as usize;
        (lo, hi, near, far)
    });
    let lo_i = axes.map(|x| x.0);
    let hi_i = axes.map(|x| x.1);
    let e_lo = grid_distance(axes.map(|x| x.2));
    let e_hi = grid_distance(axes.map(|x| x.3));
    if !e_hi.is_finite() || !e_lo.is_finite() {
        return Interval::ENTIRE;
    }
    if (0..3).any(|a| lo_i[a] > hi_i[a] || hi_i[a] >= n[a]) {
        return Interval::ENTIRE;
    }
    let vox_count = (hi_i[0] - lo_i[0] + 1)
        .saturating_mul(hi_i[1] - lo_i[1] + 1)
        .saturating_mul(hi_i[2] - lo_i[2] + 1);
    let (mut vmin, mut vmax) = (f64::INFINITY, f64::NEG_INFINITY);
    if vox_count <= 64 {
        for k in lo_i[2]..=hi_i[2] {
            for j in lo_i[1]..=hi_i[1] {
                let row = n[0] * (j + n[1] * k);
                for &v in &vals[row + lo_i[0]..=row + hi_i[0]] {
                    vmin = vmin.min(v);
                    vmax = vmax.max(v);
                }
            }
        }
    } else {
        let b1_lo = [lo_i[0] / GRID_BLOCK, lo_i[1] / GRID_BLOCK, lo_i[2] / GRID_BLOCK];
        let b1_hi = [hi_i[0] / GRID_BLOCK, hi_i[1] / GRID_BLOCK, hi_i[2] / GRID_BLOCK];
        let b1_count = (b1_hi[0] - b1_lo[0] + 1)
            .saturating_mul(b1_hi[1] - b1_lo[1] + 1)
            .saturating_mul(b1_hi[2] - b1_lo[2] + 1);
        let (edge, start, dims, first, last) = if b1_count <= 256 {
            (GRID_BLOCK, sum.b1_start, sum.b1_dims, b1_lo, b1_hi)
        } else {
            (GRID_SUPER, sum.b2_start, sum.b2_dims, lo_i.map(|i| i / GRID_SUPER), hi_i.map(|i| i / GRID_SUPER))
        };
        // Each axis is bounded by its validated voxel dimension, so the
        // product and every row offset fit in the original voxel count.
        let shape = n.map(|size| size / edge + usize::from(size % edge != 0));
        if shape != dims.map(|size| size as usize) {
            return Interval::ENTIRE;
        }
        let count = shape[0] * shape[1] * shape[2];
        let Some(level) = blocks.get(start as usize..).and_then(|tail| tail.get(..count)) else {
            return Interval::ENTIRE;
        };
        for k in first[2]..=last[2] {
            for j in first[1]..=last[1] {
                let row = shape[0] * (j + shape[1] * k);
                for &[lo, hi] in &level[row + first[0]..=row + last[0]] {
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
    if choices.of.len() as u64 != u64::from(t.sites) {
        return Err(CompileError::WrongChoices { sites: u64::from(t.sites), given: choices.of.len() as u64 });
    }
    let mut site = with alloc = alloc { crate::work_vec::<Choice>(t.buffers.instrs.len()) };
    let mut choice_iter = choices.of.iter().copied();
    for &Instr { op, .. } in t.buffers.instrs.iter() {
        let value = if op.choice() {
            choice_iter.next().ok_or(CompileError::WrongChoices {
                sites: u64::from(t.sites), given: choices.of.len() as u64,
            })?
        } else {
            Choice::Both
        };
        with alloc = alloc { site.push(value) };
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
        match site[at as usize] {
            Choice::Both => Rw::Keep,
            Choice::Left => Rw::Alias(left),
            Choice::Right => Rw::Alias(right),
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
        let out: [(f64, f64, f64); N] = core::array::from_fn(|i| f(aa[i], bb[i]));
        (
            Simd::from_array(out.map(|x| x.0)),
            Simd::from_array(out.map(|x| x.1)),
            Simd::from_array(out.map(|x| x.2)),
        )
    }

    #[inline]
    fn map3_grad(a: Self, b: Self, c: Self, f: impl Fn(f64, f64, f64) -> (f64, [f64; 3])) -> (Self, [Self; 3]) {
        let (aa, bb, cc) = (a.to_array(), b.to_array(), c.to_array());
        let out: [(f64, [f64; 3]); N] = core::array::from_fn(|i| f(aa[i], bb[i], cc[i]));
        (
            Simd::from_array(out.map(|x| x.0)),
            [
                Simd::from_array(out.map(|x| x.1[0])),
                Simd::from_array(out.map(|x| x.1[1])),
                Simd::from_array(out.map(|x| x.1[2])),
            ],
        )
    }
}

#[inline]
fn lin_r<R: Real>(ka: R, a: [R; 4], kb: R, b: [R; 4]) -> [R; 4] {
    [R::splat(0.0), ka * a[1] + kb * b[1], ka * a[2] + kb * b[2], ka * a[3] + kb * b[3]]
}

#[inline]
fn select4<R: Real>(m: R::Mask, a: [R; 4], b: [R; 4]) -> [R; 4] {
    [R::select(m, a[0], b[0]), R::select(m, a[1], b[1]), R::select(m, a[2], b[2]), R::select(m, a[3], b[3])]
}

/// Forward-mode AD over `R` (`f64`, `Simd<f64, 4>`, or `Simd<f64, 8>`): bit-equal across all
/// lane widths because every lane executes the exact same IEEE operations in the same order.
#[inline]
fn run_grad<R: GradLane>(t: &Tape<'_>, regs: &mut [[R; 4]], x: R, y: R, z: R, unsigned_abs: bool, recip: bool) -> [R; 4] {
    let zero = R::splat(0.0);
    let one = R::splat(1.0);
    let z4 = [zero; 4];
    for ri in t.buffers.prog.iter() {
        let Some(([a, b, c, d], k, dst)) = operands(t, ri, regs) else {
            return [R::splat(f64::NAN); 4];
        };
        let mut g = match ri.op {
            Op::X => [x, one, zero, zero],
            Op::Y => [y, zero, one, zero],
            Op::Z => [z, zero, zero, one],
            Op::Const => [R::splat(k[0]), zero, zero, zero],
            Op::Neg => lin_r(-one, a, zero, z4),
            Op::Abs => {
                let sgn = if unsigned_abs { one } else { R::select(a[0].lt(zero), -one, one) };
                lin_r(sgn, a, zero, z4)
            }
            Op::Sqrt => {
                let r = a[0].sqrt();
                let pos = zero.lt(r);
                let k = R::select(pos, R::splat(0.5) / R::select(pos, r, one), zero);
                lin_r(k, a, zero, z4)
            }
            Op::Square => lin_r(R::splat(2.0) * a[0], a, zero, z4),
            Op::Sin => lin_r(blaze_math::cos(a[0]), a, zero, z4),
            Op::Cos => lin_r(-blaze_math::sin(a[0]), a, zero, z4),
            Op::Round => z4,
            Op::Add => lin_r(one, a, one, b),
            Op::Sub => lin_r(one, a, -one, b),
            Op::Mul => lin_r(b[0], a, a[0], b),
            Op::Div => {
                // Avoid squaring b and forming a reciprocal before cancellation.
                let q = quotient(a[0], b[0], false);
                let diff = |i: usize| quotient(a[i] - q * b[i], b[0], false);
                [zero, diff(1), diff(2), diff(3)]
            }
            Op::Min => select4(b[0].lt(a[0]), b, a),
            Op::Max => select4(a[0].lt(b[0]), b, a),
            Op::Select => select4(a[0].lt(b[0]), c, d),
            Op::Atan2 => {
                // Normalize before squaring so only the origin has a zero norm.
                let limit = R::splat(f64::MAX);
                let finite = a[0].abs().le(limit) & b[0].abs().le(limit);
                let scale = R::select(finite, max_r(a[0].abs(), b[0].abs()), zero);
                let m = zero.lt(scale);
                let den = R::select(m, scale, one);
                let (u, v) = (R::select(m, a[0], zero) / den, R::select(m, b[0], zero) / den);
                let q = R::select(m, u * u + v * v, one);
                let diff = |i: usize| quotient((v * a[i] - u * b[i]) / q, den, false);
                select4(m, [zero, diff(1), diff(2), diff(3)], z4)
            }
            Op::PowConst => {
                let k = k[0];
                let pos = zero.lt(a[0]);
                let safe_a = R::select(pos, a[0], one);
                let dp = R::select(pos, R::splat(k) * blaze_math::pow(safe_a, R::splat(k - 1.0)), zero);
                lin_r(dp, a, zero, z4)
            }
            Op::Row => {
                let ab = lin_r(R::splat(k[0]), a, R::splat(k[1]), b);
                lin_r(one, ab, R::splat(k[2]), c)
            }
            Op::BoxBound => {
                let mut best = [R::splat(f64::NEG_INFINITY), zero, zero, zero];
                for (q, (ci, hi)) in core::iter::zip([a, b, c], [(k[0], k[3]), (k[1], k[4]), (k[2], k[5])]) {
                    let diff = q[0] - R::splat(ci);
                    let v = diff.abs() - R::splat(hi);
                    let take = best[0].lt(v);
                    let sgn = R::select(diff.lt(zero), -one, one);
                    let mut cand = lin_r(sgn, q, zero, z4);
                    cand[0] = v;
                    best = select4(take, cand, best);
                }
                best
            }
            Op::Path2 => {
                let Some((_, rows)) = rows(t, ri) else {
                    return [R::splat(f64::NAN); 4];
                };
                let (val, gx, gy) = R::map2_grad(a[0], b[0], |u, v| path_field(rows, u, v));
                let mut out = lin_r(gx, a, gy, b);
                out[0] = val;
                out
            }
            Op::Grid3 => {
                let Some((tb, vals)) = rows(t, ri) else {
                    return [R::splat(f64::NAN); 4];
                };
                let (val, gg) = R::map3_grad(a[0], b[0], c[0], |u, v, w| grid_at(&tb.head, vals, [u, v, w]));
                let ab = lin_r(gg[0], a, gg[1], b);
                let mut out = lin_r(one, ab, gg[2], c);
                out[0] = val;
                out
            }
        };
        // The value is the point form's, bit for bit.
        g[0] = match ri.op {
            Op::X | Op::Y | Op::Z | Op::Const | Op::Min | Op::Max | Op::Select | Op::BoxBound | Op::Path2 | Op::Grid3 => g[0],
            Op::Row => {
                ((R::splat(k[0]) * a[0] + R::splat(k[1]) * b[0]) + R::splat(k[2]) * c[0]) + R::splat(k[3])
            }
            Op::PowConst => pure(ri.op, a[0], b[0], c[0], d[0], k[0], recip),
            Op::Neg | Op::Abs | Op::Sqrt | Op::Square | Op::Sin | Op::Cos | Op::Round
            | Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Atan2 => pure(ri.op, a[0], b[0], c[0], d[0], 0.0, recip),
        };
        *dst = g;
    }
    output(t, regs).unwrap_or([R::splat(f64::NAN); 4])
}

/// The field and its gradient at `p`. Use [`try_eval_grad`] to reject non-finite samples.
pub fn eval_grad(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>) -> (f64, Vec3) {
    eval_grad_with(t, p, s, NoPlant)
}

/// As [`try_eval_point`], also rejecting a non-finite gradient.
pub fn try_eval_grad(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>) -> Result<(f64, Vec3), EvalError> {
    if !finite_vec(p) {
        return Err(EvalError::NonFinite { index: 0 });
    }
    let (value, grad) = eval_grad(t, p, s);
    if !valid_distance(t, value) || !finite_vec(grad) {
        return Err(EvalError::NonFinite { index: 0 });
    }
    Ok((value, grad))
}

/// [`eval_grad`] through the plant seam.
pub fn eval_grad_with(t: &Tape<'_>, p: Vec3, s: &mut Scratch<'_>, plant: impl Planted<CadPlant>) -> (f64, Vec3) {
    let unsigned_abs = plant.has(CadPlant::GradAbsSignIgnored);
    with alloc = s.buffers.alloc { ensure(&mut s.buffers.grads, t.regs, [0.0; 4]) };
    let r = run_grad(t, &mut s.buffers.grads, p.x, p.y, p.z, unsigned_abs, false);
    (r[0], Vec3::new(r[1], r[2], r[3]))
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
) -> (Points<'p>, &'o mut [f64], &'o mut [Vec3])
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
        ensure(regs, t.regs, [Simd::splat(0.0); 4]);
        for ((v_out, g_out), (x, (y, z))) in core::iter::zip(
            core::iter::zip(&mut vc, &mut gc),
            core::iter::zip(xc, core::iter::zip(yc, zc)),
        ) {
            let (vx, vy, vz) = (Simd::from_slice(x), Simd::from_slice(y), Simd::from_slice(z));
            let r = run_grad(t, regs, vx, vy, vz, unsigned_abs, recip);
            r[0].copy_to_slice(v_out);
            let (gx, gy, gz) = (r[1].to_array(), r[2].to_array(), r[3].to_array());
            let g_chunk: [Vec3; N] = core::array::from_fn(|lane| Vec3::new(gx[lane], gy[lane], gz[lane]));
            g_out.copy_from_slice(&g_chunk);
        }
    }
    (tail, vc.into_remainder(), gc.into_remainder())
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
            x: pts.x.len() as u64,
            y: pts.y.len() as u64,
            z: pts.z.len() as u64,
            vals: n as u64,
            grads: grads.len() as u64,
        });
    }
    check_points(pts)?;
    let unsigned_abs = plant.has(CadPlant::GradAbsSignIgnored);
    let recip = plant.has(CadPlant::VectorDivReciprocal);
    let (tail, rem_vals, rem_grads) = match lanes {
        Lanes::One => (pts, &mut *vals, &mut *grads),
        Lanes::Four => with alloc = s.buffers.alloc { grad_vectors(t, pts, vals, grads, &mut s.buffers.grads_four, unsigned_abs, recip) },
        Lanes::Eight => with alloc = s.buffers.alloc { grad_vectors(t, pts, vals, grads, &mut s.buffers.grads_eight, unsigned_abs, recip) },
    };
    if !rem_vals.is_empty() {
        with alloc = s.buffers.alloc { ensure(&mut s.buffers.grads, t.regs, [0.0; 4]) };
        for ((v_out, g_out), (&x, (&y, &z))) in core::iter::zip(
            core::iter::zip(rem_vals.iter_mut(), rem_grads.iter_mut()),
            core::iter::zip(tail.x.iter(), core::iter::zip(tail.y.iter(), tail.z.iter())),
        ) {
            let r = run_grad(t, &mut s.buffers.grads, x, y, z, unsigned_abs, false);
            *v_out = r[0];
            *g_out = Vec3::new(r[1], r[2], r[3]);
        }
    }
    for i in 0..n {
        if !valid_distance(t, vals[i]) || !finite_vec(grads[i]) {
            return Err(EvalError::NonFinite { index: i as u64 });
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
        let n = [h[5] as usize, h[6] as usize, h[7] as usize];
        let step = h[3];
        let mut d = [0.0; 3];
        let mut i0 = [0usize; 3];
        let mut t = [0.0; 3];
        let mut e2 = 0.0;
        for a in 0..3 {
            let top = h[a] + (n[a] - 1) as f64 * step;
            let q = p[a].clamp(h[a], top);
            d[a] = p[a] - q;
            e2 += d[a] * d[a];
            let u = (q - h[a]) / step;
            let f = blaze_math::floor(u).clamp(0.0, (n[a] - 2) as f64);
            i0[a] = f as usize;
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
        for k in 0..3 {
            for j in 0..3 {
                for i in 0..3 {
                    let (x, y, z) = (-1.0 + i as f64, -1.0 + j as f64, -1.0 + k as f64);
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
        let full_v = eval_point(&tape, probe, &mut scratch);
        let simp_v = eval_point(&simp, probe, &mut scratch);
        assert!(full_v.to_bits() == simp_v.to_bits(), "simplified tape must match full tape bits");
    }
}
