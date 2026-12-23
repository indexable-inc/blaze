//! THE COMPILER: a graph's root to a [`Tape`].
//!
//! One walk over the DAG with an explicit stack (a left-deep union of 65,536 swept segments
//! needs no thread stack), memoized by `(node, the registers of its coordinates)`: a node
//! reached twice in one frame is lowered once, and two parts at one placement share their
//! coordinate rows. Each node emits its formula (the node table in the README) into the
//! canonical emitter (`tape.rs`), which folds constants and hash-conses as it goes; the result
//! is emitted once more from the root (dead-code removal and the canonical order) and given its
//! register program.
//!
//! COST: linear. Each `(node, frame)` pair is lowered once, with a bounded number of
//! instructions per node (at most about 40, for the cone), one hash probe for each; then one
//! pass to re-emit and one to allocate registers. A graph of `n` nodes reached in `f` distinct
//! frames costs `O(n f)` probes. Nested repeats can multiply frames even when constant
//! folding collapses the resulting instructions, so the walk also budgets expansions.

use blaze_hash::cap::Map;
use blaze_math::{Aabb3, Affine3, Mat3, Vec3};
use blaze_own::planted::Planted;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_units::{Angle, Plain};

use crate::{Limits, i64_f64};
use crate::error::CompileError;
use crate::graph::{CanonProfile, CanonSelect, Graph, SplineSpan, delta_m, m, margin_of};
use crate::node::{Boolean, Detail, Edge, LoftContinuity, Node, NodeId, ProfileId, Shape};
use crate::placement::LINEAR_GRID;
use crate::plant::CadPlant;
use crate::profile::Closed;
use crate::tape::{self, Emit, Instr, Op, Rw, Source, TableKind, Tape};

type R = Result<u32, CompileError>;

/// What [`compile`] takes besides the graph and the root.
#[blaze::args]
#[derive(Clone, Copy)]
pub struct CompileOpts<'a> {
    /// Where the tape lives.
    pub alloc: Alloc<'a>,
    /// Whether detail nodes are included.
    pub detail: Detail = Detail::Full,
    /// The tape's bounds.
    pub limits: Limits = Limits::SHIPPED,
}

/// The tape of `root` (see the module). The tape's level is the root's; its box the root's box.
pub fn compile<'a, P: Planted<CadPlant>>(g: &Graph<'_, P>, root: NodeId, o: CompileOpts<'a>) -> Result<Tape<'a>, CompileError> {
    if !g.has(root) {
        return Err(CompileError::Foreign { id: root.0 });
    }
    let plant = g.plant();
    let mut e = Emit::new(o.alloc, &o.limits);
    let x = e.leaf(Op::X)?;
    let y = e.leaf(Op::Y)?;
    let z = e.leaf(Op::Z)?;
    let alloc = o.alloc;
    let mut memo = LinearGuard::new(Map::new(), move |m: Map<(NodeId, [u32; 3]), u32>| m.drop_with(alloc));
    let mut stack = with alloc = o.alloc { crate::work_vec::<Frame>(0).map_err(CompileError::Alloc)? };
    with alloc = o.alloc { stack.try_push(Frame::new(root, [x, y, z])).map_err(|err| CompileError::Alloc(err.why))? };
    // Charge reachable (node, frame) pairs even if every emitted op folds away.
    let mut expansions = o.limits.most_instrs;
    while let Some(top) = stack.last().copied() {
        let Some(kids) = top.kids() else {
            if memo.get(&(top.id, top.at)).is_some() {
                stack.pop();
                continue;
            }
            expansions = expansions.checked_sub(1).ok_or(CompileError::TooLong { most: u64::from(o.limits.most_instrs) })?;
            let mut f = top;
            pre(g, &mut e, &mut f)?;
            if let Some(t) = stack.last_mut() {
                *t = f;
            }
            let kids = f.kids().ok_or(CompileError::StorageOverflow)?;
            for &kid in kids.iter().rev() {
                if memo.get(&kid).is_none() {
                    with alloc = o.alloc { stack.try_push(Frame::new(kid.0, kid.1)).map_err(|err| CompileError::Alloc(err.why))? };
                }
            }
            continue;
        };
        stack.pop();
        let mut vals = [0u32; 2];
        for (v, kid) in core::iter::zip(&mut vals, kids) {
            // Every kid was pushed above this frame and lowered before it is popped again.
            let child = kid.0;
            *v = *memo.get(kid).ok_or(CompileError::Foreign { id: child.0 })?;
        }
        let v = post(g, &mut e, &top, vals, plant, o.detail)?;
        let _previous = with alloc = alloc { memo.try_insert((top.id, top.at), v).map_err(|err| CompileError::Alloc(err.why))? };
    }
    let r = *memo.get(&(root, [x, y, z])).ok_or(CompileError::Foreign { id: root.0 })?;
    tape::rebuild(Source::of_emit(&e), r, |_, _| Rw::Keep, g.level(root), g.aabb(root), o.limits, o.alloc, plant)
}

/// One node to lower in one frame.
#[derive(Clone, Copy)]
struct Frame {
    id: NodeId,
    at: [u32; 3],
    children: Children,
    aux: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Frame>() == 56);

#[derive(Clone, Copy)]
enum Children {
    Pending,
    Leaf,
    One([(NodeId, [u32; 3]); 1]),
    Two([(NodeId, [u32; 3]); 2]),
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Children>() == 36);

impl Frame {
    fn new(id: NodeId, at: [u32; 3]) -> Frame {
        Frame { id, at, children: Children::Pending, aux: 0 }
    }

    fn kids(&self) -> Option<&[(NodeId, [u32; 3])]> {
        match &self.children {
            Children::Pending => None,
            Children::Leaf => Some(&[]),
            Children::One(keys) => Some(keys),
            Children::Two(keys) => Some(keys),
        }
    }
}

/// The instruction helpers the formulas are written with.
impl Emit<'_> {
    fn leaf(&mut self, op: Op) -> R {
        self.push(Instr { op, args: [0; 4], extra: 0 })
    }
    fn k(&mut self, v: f64) -> R {
        if !v.is_finite() {
            return Err(CompileError::NonFinite);
        }
        self.pooled(Op::Const, [0; 4], &[v])
    }
    fn un(&mut self, op: Op, a: u32) -> R {
        self.push(Instr { op, args: [a, 0, 0, 0], extra: 0 })
    }
    fn bin(&mut self, op: Op, a: u32, b: u32) -> R {
        self.push(Instr { op, args: [a, b, 0, 0], extra: 0 })
    }
    fn sel(&mut self, a: u32, b: u32, c: u32, d: u32) -> R {
        self.push(Instr { op: Op::Select, args: [a, b, c, d], extra: 0 })
    }
    fn row(&mut self, at: [u32; 3], k: [f64; 4]) -> R {
        let [x, y, z] = at;
        if k == [1.0, 0.0, 0.0, 0.0] {
            return Ok(x);
        }
        if k == [0.0, 1.0, 0.0, 0.0] {
            return Ok(y);
        }
        if k == [0.0, 0.0, 1.0, 0.0] {
            return Ok(z);
        }
        self.pooled(Op::Row, [x, y, z, 0], &k)
    }
    fn bbox(&mut self, at: [u32; 3], b: &Aabb3) -> R {
        let [x, y, z] = at;
        let (c, h) = (b.center(), b.half());
        self.pooled(Op::BoxBound, [x, y, z, 0], &[c.x, c.y, c.z, h.x, h.y, h.z])
    }
    fn bin_const(&mut self, op: Op, a: u32, v: f64) -> R {
        let k = self.k(v)?;
        self.bin(op, a, k)
    }
    fn addk(&mut self, a: u32, v: f64) -> R {
        self.bin_const(Op::Add, a, v)
    }
    fn subk(&mut self, a: u32, v: f64) -> R {
        self.bin_const(Op::Sub, a, v)
    }
    fn mulk(&mut self, a: u32, v: f64) -> R {
        self.bin_const(Op::Mul, a, v)
    }
    fn divk(&mut self, a: u32, v: f64) -> R {
        self.bin_const(Op::Div, a, v)
    }
    fn maxk(&mut self, a: u32, v: f64) -> R {
        self.bin_const(Op::Max, a, v)
    }
    fn mink(&mut self, a: u32, v: f64) -> R {
        self.bin_const(Op::Min, a, v)
    }
    fn clampk(&mut self, a: u32, lo: f64, hi: f64) -> R {
        let t = self.mink(a, hi)?;
        self.maxk(t, lo)
    }
    fn len2(&mut self, a: u32, b: u32) -> R {
        let (aa, bb) = (self.un(Op::Square, a)?, self.un(Op::Square, b)?);
        let s = self.bin(Op::Add, aa, bb)?;
        self.un(Op::Sqrt, s)
    }
    fn len3(&mut self, a: u32, b: u32, c: u32) -> R {
        let (aa, bb, cc) = (self.un(Op::Square, a)?, self.un(Op::Square, b)?, self.un(Op::Square, c)?);
        let s = self.bin(Op::Add, aa, bb)?;
        let s = self.bin(Op::Add, s, cc)?;
        self.un(Op::Sqrt, s)
    }
    /// The exact distance of the 2-D corner region `max(dx, dy) <= 0`:
    /// `min(max(dx, dy), 0) + |max((dx, dy), 0)|`.
    fn corner2(&mut self, dx: u32, dy: u32) -> R {
        let inn = self.bin(Op::Max, dx, dy)?;
        let inn = self.mink(inn, 0.0)?;
        let (ox, oy) = (self.maxk(dx, 0.0)?, self.maxk(dy, 0.0)?);
        let out = self.len2(ox, oy)?;
        self.bin(Op::Add, inn, out)
    }
    /// `(|u|^e + |v|^e (+ |w|^e))^(1/e)` divided into the unit form; `e >= 1`.
    fn e_norm(&mut self, parts: &[u32], e: f64) -> R {
        // Factor out the largest magnitude so even a large exponent sees
        // bases in [0, 1]. At the origin the norm is zero at any unit scale.
        let zero = self.k(0.0)?;
        let one = self.k(1.0)?;
        let mut largest = zero;
        for p in parts {
            let a = self.un(Op::Abs, *p)?;
            largest = self.bin(Op::Max, largest, a)?;
        }
        let scale = self.sel(zero, largest, largest, one)?;
        let mut sum = None;
        for p in parts {
            let a = self.un(Op::Abs, *p)?;
            let a = self.bin(Op::Div, a, scale)?;
            // Preserve this bound even when interval evaluation loses the
            // correlation between the numerator and the maximum.
            let a = self.bin(Op::Min, a, one)?;
            let t = self.pooled(Op::PowConst, [a, 0, 0, 0], &[e])?;
            sum = Some(match sum {
                None => t,
                Some(s) => self.bin(Op::Add, s, t)?,
            });
        }
        let s = sum.ok_or(CompileError::NonFinite)?;
        let norm = self.pooled(Op::PowConst, [s, 0, 0, 0], &[1.0 / e])?;
        self.bin(Op::Mul, norm, scale)
    }
}

/// The field of profile `pid` at `(u, v)`.
fn profile2d<P: Planted<CadPlant>>(g: &Graph<'_, P>, e: &mut Emit<'_>, pid: ProfileId, u: u32, v: u32) -> R {
    let rec = *g.profile_rec(pid);
    match rec.closed {
        Closed::Circle { r } => {
            let l = e.len2(u, v)?;
            e.subk(l, m(r))
        }
        Closed::Rect { w, h, round } => {
            let (au, av) = (e.un(Op::Abs, u)?, e.un(Op::Abs, v)?);
            // Reduction proves 0 <= 2 * round <= min(w, h).
            let dx = e.subk(au, m(w - 2 * round) * 0.5)?;
            let dy = e.subk(av, m(h - 2 * round) * 0.5)?;
            let c = e.corner2(dx, dy)?;
            e.subk(c, m(round))
        }
        Closed::Superellipse { w, h, e_ppm } => {
            let ex = i64_f64(e_ppm) / 1e6;
            let (hw, hh) = (m(w) * 0.5, m(h) * 0.5);
            let (su, sv) = (e.divk(u, hw)?, e.divk(v, hh)?);
            let n = e.e_norm(&[su, sv], ex)?;
            let n1 = e.subk(n, 1.0)?;
            let lip = blaze_math::pow(2.0, 1.0 / ex - 0.5).max(1.0);
            e.mulk(n1, hw.min(hh) / lip)
        }
        Closed::Path { start, len } => {
            let rows = g.seg_rows(start, len);
            if rows.is_empty() {
                return Err(CompileError::StorageOverflow);
            }
            let t = e.table(TableKind::Path2, u64::from(pid.0), [0.0; 8], rows)?;
            e.push(Instr { op: Op::Path2, args: [u, v, 0, 0], extra: t })
        }
    }
}

/// The local coordinates under the rows `k` (a rigid or affine inverse).
fn rows3(e: &mut Emit<'_>, at: [u32; 3], k: [[f64; 4]; 3]) -> Result<[u32; 3], CompileError> {
    let [a, b, c] = k;
    Ok([e.row(at, a)?, e.row(at, b)?, e.row(at, c)?])
}

/// The shape's field at local coordinates `l`.
fn shape(e: &mut Emit<'_>, s: &Shape, l: [u32; 3]) -> R {
    let [x, y, z] = l;
    match *s {
        Shape::HalfSpace => Ok(z),
        Shape::Sphere { r } => {
            let d = e.len3(x, y, z)?;
            e.subk(d, m(r))
        }
        Shape::Box { half, round } => {
            let mut q = [0u32; 3];
            for (qi, (&li, &hi)) in core::iter::zip(&mut q, core::iter::zip(&l, &half)) {
                let a = e.un(Op::Abs, li)?;
                *qi = e.subk(a, m(hi - round))?;
            }
            let [qx, qy, qz] = q;
            let (ox, oy, oz) = (e.maxk(qx, 0.0)?, e.maxk(qy, 0.0)?, e.maxk(qz, 0.0)?);
            let out = e.len3(ox, oy, oz)?;
            let inn = e.bin(Op::Max, qy, qz)?;
            let inn = e.bin(Op::Max, qx, inn)?;
            let inn = e.mink(inn, 0.0)?;
            let v = e.bin(Op::Add, out, inn)?;
            e.subk(v, m(round))
        }
        Shape::Cylinder { r, half_h } => {
            let q = e.len2(x, y)?;
            let dx = e.subk(q, m(r))?;
            let az = e.un(Op::Abs, z)?;
            let dz = e.subk(az, m(half_h))?;
            e.corner2(dx, dz)
        }
        Shape::Capsule { r, half_h } => {
            let c = e.clampk(z, -m(half_h), m(half_h))?;
            let zz = e.bin(Op::Sub, z, c)?;
            let d = e.len3(x, y, zz)?;
            e.subk(d, m(r))
        }
        Shape::Cone { r0, r1, half_h } => {
            // The exact capped cone: radius `rb` at `z = -h`, `rt` at `z = h`.
            let (rb, rt, h) = (m(r0), m(r1), m(half_h));
            let q = e.len2(x, y)?;
            let zero = e.k(0.0)?;
            let (kb, kt) = (e.k(rb)?, e.k(rt)?);
            let rsel = e.sel(z, zero, kb, kt)?;
            let mq = e.bin(Op::Min, q, rsel)?;
            let cax = e.bin(Op::Sub, q, mq)?;
            let az = e.un(Op::Abs, z)?;
            let cay = e.subk(az, h)?;
            let (k2x, k2y) = (rt - rb, 2.0 * h);
            let kk = k2x * k2x + k2y * k2y;
            if !kk.is_normal() {
                return Err(CompileError::NonFinite);
            }
            let t = e.row([q, z, z], [-k2x / kk, -k2y / kk, 0.0, (rt * k2x + h * k2y) / kk])?;
            let t = e.clampk(t, 0.0, 1.0)?;
            let tx = e.mulk(t, k2x)?;
            let qx = e.subk(q, rt)?;
            let cbx = e.bin(Op::Add, qx, tx)?;
            let ty = e.mulk(t, k2y)?;
            let zy = e.subk(z, h)?;
            let cby = e.bin(Op::Add, zy, ty)?;
            let (a2, b2) = (e.len2(cax, cay)?, e.len2(cbx, cby)?);
            let d = e.bin(Op::Min, a2, b2)?;
            let nd = e.un(Op::Neg, d)?;
            let inner = e.sel(cay, zero, nd, d)?;
            e.sel(cbx, zero, inner, d)
        }
        Shape::Torus { big, small } => {
            let q = e.len2(x, y)?;
            let qx = e.subk(q, m(big))?;
            let d = e.len2(qx, z)?;
            e.subk(d, m(small))
        }
        Shape::Ellipsoid { radii } => {
            let [rx, ry, rz] = radii;
            let s = [e.divk(x, m(rx))?, e.divk(y, m(ry))?, e.divk(z, m(rz))?];
            let [sx, sy, sz] = s;
            let n = e.len3(sx, sy, sz)?;
            let n1 = e.subk(n, 1.0)?;
            e.mulk(n1, m(rx.min(ry).min(rz)))
        }
        Shape::Superellipsoid { radii, e_ppm } => {
            let ex = i64_f64(e_ppm) / 1e6;
            let [rx, ry, rz] = radii;
            let s = [e.divk(x, m(rx))?, e.divk(y, m(ry))?, e.divk(z, m(rz))?];
            let n = e.e_norm(&s, ex)?;
            let n1 = e.subk(n, 1.0)?;
            let lip = blaze_math::pow(3.0, 1.0 / ex - 0.5).max(1.0);
            e.mulk(n1, m(rx.min(ry).min(rz)) / lip)
        }
        Shape::Gyroid { period, thickness } => {
            // g(x,y,z) = sin(kx)cos(ky) + sin(ky)cos(kz) + sin(kz)cos(kx), k = 2*pi / period.
            // ||grad g|| <= k * sqrt(3) everywhere (exact tight bound by Cauchy-Schwarz), so
            // |g| / (k * sqrt(3)) - thickness / 2 is strictly 1-Lipschitz.
            let k = 2.0 * core::f64::consts::PI / m(period);
            let scale = 1.0 / (k * blaze_math::sqrt(3.0));
            let (kx, ky, kz) = (e.mulk(x, k)?, e.mulk(y, k)?, e.mulk(z, k)?);
            let (sx, cx) = (e.un(Op::Sin, kx)?, e.un(Op::Cos, kx)?);
            let (sy, cy) = (e.un(Op::Sin, ky)?, e.un(Op::Cos, ky)?);
            let (sz, cz) = (e.un(Op::Sin, kz)?, e.un(Op::Cos, kz)?);
            let t0 = e.bin(Op::Mul, sx, cy)?;
            let t1 = e.bin(Op::Mul, sy, cz)?;
            let t2 = e.bin(Op::Mul, sz, cx)?;
            let s = e.bin(Op::Add, t0, t1)?;
            let g = e.bin(Op::Add, s, t2)?;
            let ag = e.un(Op::Abs, g)?;
            let d = e.mulk(ag, scale)?;
            e.subk(d, 0.5 * m(thickness))
        }
    }
}

/// The coordinates the operands are lowered at, emitted.
fn pre<P: Planted<CadPlant>>(g: &Graph<'_, P>, e: &mut Emit<'_>, f: &mut Frame) -> Result<(), CompileError> {
    let at = f.at;
    let [x, y, z] = at;
    let one = |f: &mut Frame, inner: NodeId, c: [u32; 3]| {
        f.children = Children::One([(inner, c)]);
    };
    match *g.get_node(f.id).ok_or(CompileError::Foreign { id: f.id.0 })? {
        Node::Empty
        | Node::Primitive { .. }
        | Node::Extrude { .. }
        | Node::Revolve { .. }
        | Node::Loft { .. }
        | Node::GuidedLoft { .. }
        | Node::Redistance { .. } => {
            f.children = Children::Leaf;
        }
        Node::Placed { inner, placement } => {
            let c = rows3(e, at, placement.local_rows())?;
            one(f, inner, c);
        }
        Node::Scale { inner, factor_pp12 } => {
            let s = i64_f64(factor_pp12) / 1e12;
            let c = [e.divk(x, s)?, e.divk(y, s)?, e.divk(z, s)?];
            one(f, inner, c);
        }
        Node::Affine { inner, key, .. } => {
            let a = affine_of(&key)?;
            let inv = a.inverse_linear();
            let t = (inv.apply(a.shift())).to_array();
            let [a, b, c] = inv.rows;
            let [tx, ty, tz] = t;
            let row = |[r, s, u]: [f64; 3], shift: f64| [r, s, u, -shift];
            let k = [row(a, tx), row(b, ty), row(c, tz)];
            let c = rows3(e, at, k)?;
            one(f, inner, c);
        }
        Node::MirrorFold { inner, axis } => {
            let mut c = at;
            let coord = c.get_mut(axis.index()).ok_or(CompileError::StorageOverflow)?;
            *coord = e.un(Op::Abs, *coord)?;
            one(f, inner, c);
        }
        Node::Repeat { inner, axis, step, count, extent } => {
            let i = axis.index();
            let (s, last) = (m(step), f64::from(count.checked_sub(1).ok_or(CompileError::StorageOverflow)?));
            let u = *at.get(i).ok_or(CompileError::StorageOverflow)?;
            let q = e.divk(u, s)?;
            let r = e.un(Op::Round, q)?;
            let kc = e.clampk(r, 0.0, last)?;
            let ks = e.mulk(kc, s)?;
            let l = e.bin(Op::Sub, u, ks)?;
            let (zero, mone, pone) = (e.k(0.0)?, e.k(-1.0)?, e.k(1.0)?);
            let sg = e.sel(l, zero, mone, pone)?;
            let nb = e.bin(Op::Add, kc, sg)?;
            let nb = e.clampk(nb, 0.0, last)?;
            let ns = e.mulk(nb, s)?;
            let l2 = e.bin(Op::Sub, u, ns)?;
            // Every copy but these two is at least `s + |l| - w` away along the axis.
            let al = e.un(Op::Abs, l)?;
            let far = e.addk(al, s - m(extent))?;
            let (mut c1, mut c2) = (at, at);
            *c1.get_mut(i).ok_or(CompileError::StorageOverflow)? = l;
            *c2.get_mut(i).ok_or(CompileError::StorageOverflow)? = l2;
            f.children = Children::Two([(inner, c1), (inner, c2)]);
            f.aux = far;
        }
        Node::Boolean { a, b, .. } | Node::VariableBoolean { a, b, .. } => {
            f.children = Children::Two([(a, at), (b, at)]);
        }
        Node::Grow { inner, .. }
        | Node::Erode { inner, .. }
        | Node::VariableOffset { inner, .. }
        | Node::Shell { inner, .. }
        | Node::Detail { inner, .. } => one(f, inner, at),
        Node::Twist { inner, rate, .. } => {
            let w = Angle::<Plain>::microarcsec(rate).as_radians();
            let th = e.mulk(z, w)?;
            let (c, s) = (e.un(Op::Cos, th)?, e.un(Op::Sin, th)?);
            let (xc, ys, yc, xs) = (e.bin(Op::Mul, x, c)?, e.bin(Op::Mul, y, s)?, e.bin(Op::Mul, y, c)?, e.bin(Op::Mul, x, s)?);
            let c = [e.bin(Op::Add, xc, ys)?, e.bin(Op::Sub, yc, xs)?, z];
            one(f, inner, c);
        }
        Node::Bend { inner, radius, .. } => {
            let r = m(radius);
            let rz = e.k(r)?;
            let rz = e.bin(Op::Sub, rz, z)?;
            let rho = e.len2(x, rz)?;
            let th = e.bin(Op::Atan2, x, rz)?;
            let u = e.mulk(th, r)?;
            let rk = e.k(r)?;
            let w = e.bin(Op::Sub, rk, rho)?;
            one(f, inner, [u, y, w]);
        }
        Node::Taper { inner, top_ppm, z0, z1, .. } => {
            let span = delta_m(z1, z0);
            let k = if span > 0.0 { (i64_f64(top_ppm) / 1e6 - 1.0) / span } else { 0.0 };
            let t = e.subk(z, m(z0))?;
            let t = e.clampk(t, 0.0, span.max(0.0))?;
            let t = e.mulk(t, k)?;
            let s = e.addk(t, 1.0)?;
            let c = [e.bin(Op::Div, x, s)?, e.bin(Op::Div, y, s)?, z];
            one(f, inner, c);
        }
    }
    Ok(())
}

/// The affine map a node's key holds.
fn affine_of(key: &[i64; 12]) -> Result<Affine3, CompileError> {
    let [a, b, c, d, e, f, g, h, i, x, y, z] = *key;
    let rows = [[a, b, c], [d, e, f], [g, h, i]].map(|row| row.map(|v| i64_f64(v) * LINEAR_GRID));
    let t = Vec3::new(m(x), m(y), m(z));
    Affine3::general(Mat3::new(rows), t).map_err(CompileError::Singular)
}

/// The node's value from its operands' values, emitted.
fn post<P: Planted<CadPlant>>(g: &Graph<'_, P>, e: &mut Emit<'_>, f: &Frame, v: [u32; 2], plant: P, detail: Detail) -> R {
    let at = f.at;
    let [x, y, z] = at;
    let [lhs, rhs] = v;
    let node = *g.get_node(f.id).ok_or(CompileError::Foreign { id: f.id.0 })?;
    match node {
        Node::Empty => e.pooled(Op::Const, [0; 4], &[f64::INFINITY]),
        Node::Primitive { shape: s, frame } => {
            let l = if frame.is_identity() {
                at
            } else {
                let mut k = frame.local_rows();
                if plant.has(CadPlant::PlacementShiftDropped) {
                    for [_, _, _, shift] in k.iter_mut() {
                        *shift = 0.0;
                    }
                }
                rows3(e, at, k)?
            };
            shape(e, &s, l)
        }
        Node::Extrude { profile, half_h } => {
            let d = profile2d(g, e, profile, x, y)?;
            let az = e.un(Op::Abs, z)?;
            let dz = e.subk(az, m(half_h))?;
            e.corner2(d, dz)
        }
        Node::Revolve { profile, offset } => {
            let q = e.len2(x, y)?;
            let u = e.subk(q, m(offset))?;
            profile2d(g, e, profile, u, z)
        }
        Node::Loft { start, len, lipschitz_ppm } => {
            let (z0, p0) = g.station(start);
            let last = len.checked_sub(1).and_then(|i| start.checked_add(i)).ok_or(CompileError::StorageOverflow)?;
            let (zn, _) = g.station(last);
            let zc = e.clampk(z, m(z0), m(zn))?;
            let mut prev_z = z0;
            let mut prev_field = profile2d(g, e, p0, x, y)?;
            let mut acc = None;
            for i in 1..len {
                let (zb, pb) = g.station(start + i);
                let next_field = profile2d(g, e, pb, x, y)?;
                let t = e.subk(zc, m(prev_z))?;
                let t = e.divk(t, delta_m(zb, prev_z))?;
                let dfd = e.bin(Op::Sub, next_field, prev_field)?;
                let dt = e.bin(Op::Mul, dfd, t)?;
                let b = e.bin(Op::Add, prev_field, dt)?;
                acc = Some(match acc {
                    None => b,
                    Some(prev) => {
                        let ka = e.k(m(prev_z))?;
                        e.sel(zc, ka, prev, b)?
                    }
                });
                prev_z = zb;
                prev_field = next_field;
            }
            let v = acc.ok_or(CompileError::StorageOverflow)?;
            let v = e.divk(v, i64_f64(lipschitz_ppm) / 1e6)?;
            let below = e.k(m(z0))?;
            let below = e.bin(Op::Sub, below, z)?;
            let above = e.subk(z, m(zn))?;
            let slab = e.bin(Op::Max, below, above)?;
            e.bin(Op::Max, v, slab)
        }
        Node::GuidedLoft { idx } => lower_guided_loft(g, e, f.id, at, idx),
        Node::Placed { .. } | Node::MirrorFold { .. } => Ok(lhs),
        Node::Scale { factor_pp12, .. } => e.mulk(lhs, i64_f64(factor_pp12) / 1e12),
        Node::Affine { lipschitz_ppm, .. } => e.divk(lhs, i64_f64(lipschitz_ppm) / 1e6),
        Node::Repeat { .. } => {
            let t = e.bin(Op::Min, lhs, rhs)?;
            e.bin(Op::Min, t, f.aux)
        }
        Node::Boolean { op, edge, .. } => {
            let (a, b) = match op {
                Boolean::Difference => (lhs, e.un(Op::Neg, rhs)?),
                Boolean::Union | Boolean::Intersect => (lhs, rhs),
            };
            let union = op == Boolean::Union;
            let sharp = e.bin(if union { Op::Min } else { Op::Max }, a, b)?;
            match edge {
                Edge::Sharp => Ok(sharp),
                Edge::Round { r } => {
                    let r = m(r);
                    // Order `b - a` for `Min` (union) and `a - b` for `Max` (intersect/difference)
                    // so `Abs(0.0)`'s `+1` subgradient matches the tie-break branch of `Min`/`Max`
                    // and yields the exact C1 analytical gradient even on the symmetry surface `a == b`.
                    let d = if union { e.bin(Op::Sub, b, a)? } else { e.bin(Op::Sub, a, b)? };
                    let d = e.un(Op::Abs, d)?;
                    let rk = e.k(r)?;
                    let h = e.bin(Op::Sub, rk, d)?;
                    let h = e.maxk(h, 0.0)?;
                    let h = e.divk(h, r)?;
                    let h2 = e.un(Op::Square, h)?;
                    let bump = e.mulk(h2, r * 0.25)?;
                    let down = union != plant.has(CadPlant::SmoothUnionWrongSign);
                    e.bin(if down { Op::Sub } else { Op::Add }, sharp, bump)
                }
                Edge::Chamfer { r } => {
                    let s = e.bin(Op::Add, a, b)?;
                    let s = e.addk(s, if union { -m(r) } else { m(r) })?;
                    let s = e.mulk(s, 0.5)?;
                    e.bin(if union { Op::Min } else { Op::Max }, sharp, s)
                }
            }
        }
        Node::VariableBoolean { op, chamfer, field, .. } => {
            let (a, b) = match op {
                Boolean::Difference => (lhs, e.un(Op::Neg, rhs)?),
                Boolean::Union | Boolean::Intersect => (lhs, rhs),
            };
            let union = op == Boolean::Union;
            let sharp = e.bin(if union { Op::Min } else { Op::Max }, a, b)?;
            let (r_eff, l_r) = lower_var_radius(g, e, at, field)?;
            if chamfer {
                let sum = e.bin(Op::Add, a, b)?;
                let shifted = if union { e.bin(Op::Sub, sum, r_eff)? } else { e.bin(Op::Add, sum, r_eff)? };
                let diag = e.mulk(shifted, 0.5)?;
                let raw = e.bin(if union { Op::Min } else { Op::Max }, sharp, diag)?;
                e.divk(raw, 1.0 + 0.5 * l_r)
            } else {
                let d = if union { e.bin(Op::Sub, b, a)? } else { e.bin(Op::Sub, a, b)? };
                let d = e.un(Op::Abs, d)?;
                let r_safe = e.maxk(r_eff, 1e-12)?;
                let num = e.bin(Op::Sub, r_eff, d)?;
                let h = e.bin(Op::Div, num, r_safe)?;
                let h = e.clampk(h, 0.0, 1.0)?;
                let h2 = e.un(Op::Square, h)?;
                let bump = e.bin(Op::Mul, r_eff, h2)?;
                let bump = e.mulk(bump, 0.25)?;
                let down = union != plant.has(CadPlant::SmoothUnionWrongSign);
                let raw = e.bin(if down { Op::Sub } else { Op::Add }, sharp, bump)?;
                e.divk(raw, 1.0 + 0.25 * l_r)
            }
        }
        Node::Grow { r, .. } => e.subk(lhs, m(r)),
        Node::Erode { r, .. } => e.addk(lhs, m(r)),
        Node::VariableOffset { erode, field, .. } => {
            let (r_eff, l_r) = lower_var_radius(g, e, at, field)?;
            let raw = if erode { e.bin(Op::Add, lhs, r_eff)? } else { e.bin(Op::Sub, lhs, r_eff)? };
            e.divk(raw, 1.0 + l_r)
        }
        Node::Shell { t, .. } => {
            let n = e.un(Op::Neg, lhs)?;
            let n = e.subk(n, m(t))?;
            e.bin(Op::Max, lhs, n)
        }
        Node::Twist { lipschitz_ppm, .. } | Node::Bend { lipschitz_ppm, .. } | Node::Taper { lipschitz_ppm, .. } => {
            // Inside the grown container the field divided by the map's Lipschitz factor; outside
            // it, the distance bound of the container itself (see `graph::deform`).
            let c = g.aabb(f.id);
            let cg = c.grow(margin_of(&c));
            let scaled = e.divk(lhs, i64_f64(lipschitz_ppm) / 1e6)?;
            let near = e.bbox(at, &cg)?;
            let far = e.bbox(at, &c)?;
            let zero = e.k(0.0)?;
            e.sel(near, zero, scaled, far)
        }
        Node::Detail { amp, period, .. } => {
            if detail == Detail::Shape {
                return Ok(lhs);
            }
            let (a, kk) = (m(amp), 2.0 * core::f64::consts::PI / m(period));
            let sx = e.mulk(x, kk)?;
            let sx = e.un(Op::Sin, sx)?;
            let sy = e.mulk(y, kk)?;
            let sy = e.un(Op::Sin, sy)?;
            let sz = e.mulk(z, kk)?;
            let sz = e.un(Op::Sin, sz)?;
            let p = e.bin(Op::Mul, sx, sy)?;
            let p = e.bin(Op::Mul, p, sz)?;
            let p = e.mulk(p, a)?;
            let s = e.bin(Op::Add, lhs, p)?;
            e.divk(s, 1.0 + a * kk * blaze_math::sqrt(3.0))
        }
        Node::Redistance { .. } => {
            let Some((grid, values)) = g.grid(f.id) else {
                return Err(CompileError::Unsolved { name: g.name(f.id).copied() });
            };
            let [ox, oy, oz] = grid.origin;
            let [nx, ny, nz] = grid.dims.map(f64::from);
            let head = [ox, oy, oz, grid.step, grid.band, nx, ny, nz];
            let t = e.table(TableKind::Grid3, u64::from(f.id.0), head, values)?;
            e.push(Instr { op: Op::Grid3, args: [x, y, z, 0], extra: t })
        }
    }
}

/// Lowers a quantized piecewise-cubic spline at `z_reg` (already clamped to `[z_lo, z_hi]`)
/// using only existing tape ops (`Const`, `Add`, `Sub`, `Mul`, `Div`, `Min`, `Max`, `Select`).
fn lower_spline(e: &mut Emit<'_>, spans: &[SplineSpan], z_reg: u32, z_lo: f64, z_hi: f64, default_val: f64) -> R {
    let (Some(first), Some(last)) = (spans.first(), spans.last()) else {
        return e.k(default_val);
    };
    if let [c, 0, 0, 0] = first.c_pp12 {
        if spans.len() == 1 {
            return e.k(i64_f64(c) / 1e12);
        }
    }
    let rz0 = m(first.z0_nm);
    let rzn = m(last.z1_nm);
    let zs = if rz0 <= z_lo && rzn >= z_hi {
        z_reg
    } else {
        e.clampk(z_reg, rz0, rzn)?
    };
    let mut acc = None;
    for sp in spans {
        let za = m(sp.z0_nm);
        // Match spline_range_on and map the represented upper endpoint to u = 1.
        let h = m(sp.z1_nm) - za;
        if h <= 0.0 {
            return Err(CompileError::NonFinite);
        }
        let u = e.subk(zs, za)?;
        let u = e.divk(u, h)?;
        let u = e.clampk(u, 0.0, 1.0)?;
        let [c0, c1, c2, c3] = sp.c_pp12.map(|c| i64_f64(c) / 1e12);
        let v = if c3 == 0.0 && c2 == 0.0 {
            let t1 = e.mulk(u, c1)?;
            e.addk(t1, c0)?
        } else if c3 == 0.0 {
            let t2 = e.mulk(u, c2)?;
            let t2 = e.addk(t2, c1)?;
            let t2 = e.bin(Op::Mul, t2, u)?;
            e.addk(t2, c0)?
        } else {
            let v = e.mulk(u, c3)?;
            let v = e.addk(v, c2)?;
            let v = e.bin(Op::Mul, v, u)?;
            let v = e.addk(v, c1)?;
            let v = e.bin(Op::Mul, v, u)?;
            e.addk(v, c0)?
        };
        acc = Some(match acc {
            None => v,
            Some(prev) => {
                let ka = e.k(za)?;
                e.sel(zs, ka, prev, v)?
            }
        });
    }
    acc.ok_or(CompileError::StorageOverflow)
}

/// Lowers [`Node::GuidedLoft`] to existing tape ops.
fn lower_guided_loft<P: Planted<CadPlant>>(g: &Graph<'_, P>, e: &mut Emit<'_>, id: NodeId, at: [u32; 3], idx: u32) -> R {
    let gl = *g.guided_loft_rec(idx);
    let [x, y, z] = at;
    let (z0_nm, p0) = g.station(gl.stations_start);
    let last = gl.stations_len.checked_sub(1).and_then(|i| gl.stations_start.checked_add(i))
        .ok_or(CompileError::StorageOverflow)?;
    let (zn_nm, _) = g.station(last);
    let (z0, zn) = (m(z0_nm), m(zn_nm));
    let zc = e.clampk(z, z0, zn)?;

    let [scale_x, scale_y, offset_x, offset_y, twist] = gl.splines;
    let [min_x, min_y] = gl.s_min_pp12;
    // Center offset `(cx(zc), cy(zc))`.
    let dx = if offset_x.1 == 0 {
        x
    } else {
        let cx = lower_spline(e, g.spline_slice(offset_x), zc, z0, zn, 0.0)?;
        e.bin(Op::Sub, x, cx)?
    };
    let dy = if offset_y.1 == 0 {
        y
    } else {
        let cy = lower_spline(e, g.spline_slice(offset_y), zc, z0, zn, 0.0)?;
        e.bin(Op::Sub, y, cy)?
    };

    // Un-twist by `-theta(zc)`.
    let (rx, ry) = if twist.1 == 0 {
        (dx, dy)
    } else {
        let th = lower_spline(e, g.spline_slice(twist), zc, z0, zn, 0.0)?;
        let (cs, sn) = (e.un(Op::Cos, th)?, e.un(Op::Sin, th)?);
        let (xc, ys, yc, xs) = (
            e.bin(Op::Mul, dx, cs)?,
            e.bin(Op::Mul, dy, sn)?,
            e.bin(Op::Mul, dy, cs)?,
            e.bin(Op::Mul, dx, sn)?,
        );
        (e.bin(Op::Add, xc, ys)?, e.bin(Op::Sub, yc, xs)?)
    };

    // Scale `(sx(zc), sy(zc))` with safe lower clamp `0.5 * s_min` (no-op for all points,
    // keeps denominator intervals strictly positive).
    let sx = if scale_x.1 == 0 {
        e.k(1.0)?
    } else {
        let raw = lower_spline(e, g.spline_slice(scale_x), zc, z0, zn, 1.0)?;
        e.maxk(raw, 0.5 * (i64_f64(min_x) / 1e12))?
    };
    let sy = if scale_y.1 == 0 {
        e.k(1.0)?
    } else {
        let raw = lower_spline(e, g.spline_slice(scale_y), zc, z0, zn, 1.0)?;
        e.maxk(raw, 0.5 * (i64_f64(min_y) / 1e12))?
    };
    let u = if scale_x.1 == 0 { rx } else { e.bin(Op::Div, rx, sx)? };
    let v = if scale_y.1 == 0 { ry } else { e.bin(Op::Div, ry, sy)? };

    // Blend station profile fields across each span with requested continuity.
    let mut prev_z = z0_nm;
    let mut prev_field = profile2d(g, e, p0, u, v)?;
    let mut acc = None;
    for i in 1..gl.stations_len {
        let (zb, pb) = g.station(gl.stations_start + i);
        let next_field = profile2d(g, e, pb, u, v)?;
        let t = e.subk(zc, m(prev_z))?;
        let t = e.divk(t, delta_m(zb, prev_z))?;
        let t = e.clampk(t, 0.0, 1.0)?;
        let w = match gl.continuity {
            LoftContinuity::Linear => t,
            LoftContinuity::SmoothC1 => {
                let t2 = e.un(Op::Square, t)?;
                let c = e.mulk(t, -2.0)?;
                let c = e.addk(c, 3.0)?;
                e.bin(Op::Mul, t2, c)?
            }
            LoftContinuity::CurvatureC2 => {
                let t2 = e.un(Op::Square, t)?;
                let t3 = e.bin(Op::Mul, t2, t)?;
                let p = e.mulk(t, 6.0)?;
                let p = e.addk(p, -15.0)?;
                let p = e.bin(Op::Mul, p, t)?;
                let p = e.addk(p, 10.0)?;
                e.bin(Op::Mul, t3, p)?
            }
        };
        let dfd = e.bin(Op::Sub, next_field, prev_field)?;
        let dt = e.bin(Op::Mul, dfd, w)?;
        let b = e.bin(Op::Add, prev_field, dt)?;
        acc = Some(match acc {
            None => b,
            Some(prev) => {
                let ka = e.k(m(prev_z))?;
                e.sel(zc, ka, prev, b)?
            }
        });
        prev_z = zb;
        prev_field = next_field;
    }
    let d = acc.ok_or(CompileError::StorageOverflow)?;

    // Geometric distance preservation by `min(sx, sy)` and division by sound Lipschitz bound.
    let ms = e.bin(Op::Min, sx, sy)?;
    let scaled = e.bin(Op::Mul, d, ms)?;
    let body = e.divk(scaled, i64_f64(gl.lipschitz_ppm) / 1e6)?;

    // Cap at `[z0, zn]`, optionally smooth round-intersected with `cap_round`.
    let below = e.k(z0)?;
    let below = e.bin(Op::Sub, below, z)?;
    let above = e.subk(z, zn)?;
    let slab = e.bin(Op::Max, below, above)?;
    let capped = if gl.cap_round == 0 {
        e.bin(Op::Max, body, slab)?
    } else {
        let r = m(gl.cap_round);
        let sharp = e.bin(Op::Max, body, slab)?;
        let diff = e.bin(Op::Sub, body, slab)?;
        let diff = e.un(Op::Abs, diff)?;
        let rk = e.k(r)?;
        let h = e.bin(Op::Sub, rk, diff)?;
        let h = e.maxk(h, 0.0)?;
        let h = e.divk(h, r)?;
        let h2 = e.un(Op::Square, h)?;
        let bump = e.mulk(h2, r * 0.25)?;
        e.bin(Op::Add, sharp, bump)?
    };

    if gl.guarded {
        let c = g.aabb(id);
        let cg = c.grow(margin_of(&c));
        let near = e.bbox(at, &cg)?;
        let far = e.bbox(at, &c)?;
        let zero = e.k(0.0)?;
        e.sel(near, zero, capped, far)
    } else {
        Ok(capped)
    }
}

/// Lowers `r_eff(p) = profile(p) * mask(p)` and returns `(r_eff_reg, L_r)`.
fn lower_var_radius<P: Planted<CadPlant>>(g: &Graph<'_, P>, e: &mut Emit<'_>, at: [u32; 3], field: u32) -> Result<(u32, f64), CompileError> {
    let [x, y, z] = at;
    let vf = *g.var_field_rec(field);
    let prof_r = match vf.profile {
        CanonProfile::Constant { r_nm } => e.k(m(r_nm))?,
        CanonProfile::Linear { from_nm, to_nm, r0_nm, r1_nm } => {
            let [fx, fy, fz] = from_nm.map(m);
            let [x0, y0, z0] = from_nm;
            let [x1, y1, z1] = to_nm;
            let (dx, dy, dz) = (delta_m(x1, x0), delta_m(y1, y0), delta_m(z1, z0));
            let len2 = dx * dx + dy * dy + dz * dz;
            if !len2.is_normal() {
                return Err(CompileError::NonFinite);
            }
            let inv = 1.0 / len2;
            let t = e.row(at, [dx * inv, dy * inv, dz * inv, -(dx * fx + dy * fy + dz * fz) * inv])?;
            let t = e.clampk(t, 0.0, 1.0)?;
            let dr = e.mulk(t, m(r1_nm - r0_nm))?;
            e.addk(dr, m(r0_nm))?
        }
        CanonProfile::Curve { origin_nm, axis_pp12, start, len } => {
            let [ox, oy, oz] = origin_nm.map(m);
            let [ax, ay, az] = axis_pp12.map(|a| i64_f64(a) / 1e12);
            let alen = blaze_math::sqrt(ax * ax + ay * ay + az * az);
            if !alen.is_normal() {
                return Err(CompileError::NonFinite);
            }
            let (ux, uy, uz) = (ax / alen, ay / alen, az / alen);
            let s = e.row(at, [ux, uy, uz, -(ux * ox + uy * oy + uz * oz)])?;
            let stops = g.radius_stops_slice(start, len);
            let (Some(&(first_at, _)), Some(&(last_at, _))) = (stops.first(), stops.last()) else {
                return Err(CompileError::StorageOverflow);
            };
            let sc = e.clampk(s, m(first_at), m(last_at))?;
            let mut acc = None;
            for pair in stops.windows(2) {
                if let &[(at0, r0), (at1, r1)] = pair {
                    let t = e.subk(sc, m(at0))?;
                    let t = e.divk(t, delta_m(at1, at0))?;
                    let t = e.clampk(t, 0.0, 1.0)?;
                    let t2 = e.un(Op::Square, t)?;
                    let tw = e.mulk(t, -2.0)?;
                    let tw = e.addk(tw, 3.0)?;
                    let w = e.bin(Op::Mul, t2, tw)?;
                    let dr = e.mulk(w, m(r1 - r0))?;
                    let val = e.addk(dr, m(r0))?;
                    acc = Some(match acc {
                        None => val,
                        Some(prev) => {
                            let ka = e.k(m(at0))?;
                            e.sel(sc, ka, prev, val)?
                        }
                    });
                }
            }
            acc.ok_or(CompileError::StorageOverflow)?
        }
    };

    let r_eff = match vf.select {
        CanonSelect::All => prof_r,
        CanonSelect::Box { lo_nm, hi_nm, fade_nm } => {
            let mut q = [0u32; 3];
            for ((qi, &coord), (&lo, &hi)) in core::iter::zip(
                core::iter::zip(&mut q, &at),
                core::iter::zip(&lo_nm, &hi_nm),
            ) {
                let c = 0.5 * (m(lo) + m(hi));
                let h = 0.5 * (m(hi) - m(lo));
                let d = e.subk(coord, c)?;
                let a = e.un(Op::Abs, d)?;
                *qi = e.subk(a, h)?;
            }
            let [qx, qy, qz] = q;
            let (ox, oy, oz) = (e.maxk(qx, 0.0)?, e.maxk(qy, 0.0)?, e.maxk(qz, 0.0)?);
            let out = e.len3(ox, oy, oz)?;
            let inn = e.bin(Op::Max, qy, qz)?;
            let inn = e.bin(Op::Max, qx, inn)?;
            let inn = e.mink(inn, 0.0)?;
            let sd = e.bin(Op::Add, out, inn)?;
            apply_fade_mask(e, prof_r, sd, m(fade_nm))?
        }
        CanonSelect::Ball { center_nm, radius_nm, fade_nm } => {
            let [cx, cy, cz] = center_nm.map(m);
            let dx = e.subk(x, cx)?;
            let dy = e.subk(y, cy)?;
            let dz = e.subk(z, cz)?;
            let dist = e.len3(dx, dy, dz)?;
            let sd = e.subk(dist, m(radius_nm))?;
            apply_fade_mask(e, prof_r, sd, m(fade_nm))?
        }
        CanonSelect::Capsule { a_nm, b_nm, radius_nm, fade_nm } => {
            let [ax, ay, az] = a_nm.map(m);
            let [x0, y0, z0] = a_nm;
            let [x1, y1, z1] = b_nm;
            let (abx, aby, abz) = (delta_m(x1, x0), delta_m(y1, y0), delta_m(z1, z0));
            let ab2 = abx * abx + aby * aby + abz * abz;
            let dist = if ab2 > 0.0 {
                let inv = 1.0 / ab2;
                let t = e.row(at, [abx * inv, aby * inv, abz * inv, -(abx * ax + aby * ay + abz * az) * inv])?;
                let t = e.clampk(t, 0.0, 1.0)?;
                let pax = e.subk(x, ax)?;
                let pay = e.subk(y, ay)?;
                let paz = e.subk(z, az)?;
                let tx = e.mulk(t, abx)?;
                let ty = e.mulk(t, aby)?;
                let tz = e.mulk(t, abz)?;
                let px = e.bin(Op::Sub, pax, tx)?;
                let py = e.bin(Op::Sub, pay, ty)?;
                let pz = e.bin(Op::Sub, paz, tz)?;
                e.len3(px, py, pz)?
            } else {
                let dx = e.subk(x, ax)?;
                let dy = e.subk(y, ay)?;
                let dz = e.subk(z, az)?;
                e.len3(dx, dy, dz)?
            };
            let sd = e.subk(dist, m(radius_nm))?;
            apply_fade_mask(e, prof_r, sd, m(fade_nm))?
        }
    };
    Ok((r_eff, i64_f64(vf.l_r_ppm) / 1e6))
}

fn apply_fade_mask(e: &mut Emit<'_>, prof_r: u32, sd: u32, fade: f64) -> R {
    let u = e.mulk(sd, -1.0 / fade)?;
    let u = e.addk(u, 1.0)?;
    let u = e.clampk(u, 0.0, 1.0)?;
    let u2 = e.un(Op::Square, u)?;
    let w = e.mulk(u, -2.0)?;
    let w = e.addk(w, 3.0)?;
    let mask = e.bin(Op::Mul, u2, w)?;
    e.bin(Op::Mul, prof_r, mask)
}
