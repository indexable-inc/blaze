//! The convex hull of a point set by quickhull (C. B. Barber, D. P. Dobkin and H. Huhdanpaa,
//! "The Quickhull algorithm for convex hulls", ACM TOMS 22(4), 1996), in `f64` on the stored
//! `f32` points.
//!
//! TOLERANCE. `eps = 2^-40 · (max|x| + max|y| + max|z|)` over the input: a point within `eps` of a
//! face's plane is on it, not outside. A face's plane is its unit normal (the normalised cross
//! product of two edge differences, each difference of two `f32`s exact in `f64`) and offset, so a
//! signed distance is accurate to a few `2^-53` of the same scale: `eps` leaves three orders of
//! magnitude for rounding. PROMISE: every input point is at most `eps` outside every face's plane
//! (`Hull::tolerance`), and so is every hull vertex (the hull is convex within `eps`).
//!
//! STEPS. The starting simplex is the farthest pair among the six axis-extreme points (ties to the
//! lower index), the point farthest from their line, the point farthest from their plane; each
//! other point goes to the outside set of the first face it is more than `eps` above. Then, while
//! a face has an outside set: the lowest-numbered such face's farthest point (ties to the lower
//! index) is the eye; the faces it sees are found by a walk from that face over neighbours; the
//! horizon's edges each make a new face with the eye; the seen faces' outside points go to the
//! first new face they are more than `eps` above, or are dropped (they are inside). Each point
//! becomes a vertex at most once, so the steps are bounded by the input.
//!
//! FAILURES, typed: fewer than four points, all points within `eps` of one point, one line or
//! one plane ([`HullError::Degenerate`]), a horizon that is not one loop or a new face of no area
//! (rounding beyond the tolerance: [`HullError::Numerical`]), and the limits.
//!
//! DETERMINISM: a function of the input in its order. The output's vertices are ordered by input
//! index and its triangles sorted, so for points in general position (no four within `eps` of one
//! plane on the hull, no repeated point) the output's positions and triangles are ORDER-FREE;
//! where four hull points are coplanar, which diagonal splits their face follows the input order.

#![blaze::sans_io]

use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};

use crate::MeshLimits;
use crate::geom::{D3, P3, cross, distance, dot, sub, unit, wide};
use crate::plant::HullPlant;
use crate::vecs::{TreeSpan, V, at, filled, len32, push};
use crate::weld::least_first;

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct HullOpts<'a, 's> {
    pub limits: MeshLimits,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// A closed convex triangle mesh: vertices in input order, triangles outward and sorted.
#[derive(Debug)]
#[blaze::linear]
pub struct Hull {
    pub points: Vec<P3>,
    /// The input index of each hull vertex.
    pub sources: Vec<u32>,
    pub triangles: Vec<[u32; 3]>,
    /// The `eps` the hull was built with (module documentation).
    pub tolerance: f64,
}

impl DropWith<Alloc<'_>> for Hull {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.points.drop_with(alloc);
        self.sources.drop_with(alloc);
        self.triangles.drop_with(alloc);
    }
}

impl Hull {
    fn valid_shape(&self) -> bool {
        // A triangulated convex polyhedron has F = 2V - 4 by Euler's formula.
        self.points.len() >= 4
            && self.sources.len() == self.points.len()
            && (self.points.len() - 2).checked_mul(2) == Some(self.triangles.len())
            && self.tolerance.is_finite()
            && self.tolerance >= 0.0
    }

    /// The hull's volume (exact polyhedral sum about its first vertex).
    /// Returns zero for an invalid hull. Use [`Self::checked_volume`] to distinguish invalid input.
    pub fn volume(&self) -> f64 {
        self.checked_volume().unwrap_or(0.0)
    }

    /// Check the buffers and signed volume. This does not reprove convexity.
    pub fn checked_volume(&self) -> Option<f64> {
        let &o = self.points.first()?;
        if !self.valid_shape() || self.points.iter().any(|p| p.iter().any(|x| !x.is_finite())) {
            return None;
        }
        for &[i, j, k] in self.triangles.iter() {
            let a = wide(*self.points.get(at(i))?);
            let b = wide(*self.points.get(at(j))?);
            let c = wide(*self.points.get(at(k))?);
            if cross(sub(b, a), sub(c, a)) == [0.0; 3] {
                return None;
            }
        }
        let volume = crate::measure::signed_volume(&self.points, &self.triangles, wide(o));
        (volume.is_finite() && volume > 0.0).then_some(volume)
    }

    /// The signed distance of `p` above the plane of triangle `t` (positive outside).
    /// Returns `f64::MAX` for invalid queries so a bad face cannot establish containment.
    pub fn height(&self, t: usize, p: P3) -> f64 {
        self.checked_height(t, p).unwrap_or(f64::MAX)
    }

    /// Reject missing, degenerate or non-finite geometry before a containment decision.
    pub fn checked_height(&self, t: usize, p: P3) -> Option<f64> {
        if !self.valid_shape() || !p.iter().all(|x| x.is_finite()) {
            return None;
        }
        let &[i, j, k] = self.triangles.get(t)?;
        let a = wide(*self.points.get(at(i))?);
        let b = wide(*self.points.get(at(j))?);
        let c = wide(*self.points.get(at(k))?);
        let n = unit(cross(sub(b, a), sub(c, a)))?;
        let height = dot(n, sub(wide(p), a));
        height.is_finite().then_some(height)
    }
}

/// What a degenerate input is degenerate as.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Flat {
    /// Every point within `eps` of one point.
    Point,
    Line,
    Plane,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum HullError {
    TooFewPoints { points: usize },
    TooManyPoints { points: usize, most: u32 },
    NonFinite { point: u32, at: P3 },
    Degenerate { flat: Flat },
    /// The hull grew past [`MeshLimits::most_hull_vertices`].
    TooManyVertices { most: u32 },
    TooManyFaces,
    /// Rounding beyond the tolerance at step `step` (with the eye point `eye`).
    Numerical { step: u32, eye: u32 },
    Alloc(AllocFailure),
}

const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
struct Face {
    n: D3,
    d: f64,
    far_dist: f64,
    /// Retired faces release all three vertex IDs. Live IDs are strictly below NONE.
    v: [u32; 3],
    /// The face across edge `k` (`v[k]` to `v[k + 1]`).
    nbr: [u32; 3],
    /// The head of this face's outside list (through `next`) and its farthest point.
    first: u32,
    far: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Face>() == 72);

impl Face {
    fn alive(&self) -> bool {
        self.v != [NONE; 3]
    }
}

/// Contiguous face ranges keep the first-visible-face tie break. For each
/// coordinate the extremal coefficient selected by the sign of p maximizes
/// n·p. Subtracting the smallest offset then bounds every height in the range.
struct PlaneRange {
    lo: D3,
    hi: D3,
    min_d: f64,
    span: TreeSpan,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<PlaneRange>() == 64);

impl PlaneRange {
    fn build(
        nodes: &mut V<'_, Self>, faces: &[Face], start: u32, end: u32, depth: u32, invalid: HullError,
    ) -> Result<(), HullError> {
        let root = nodes.len();
        let group = faces.get(at(start)..at(end)).ok_or(invalid)?;
        let face = group.first().ok_or(invalid)?;
        let mut node = Self { lo: face.n, hi: face.n, min_d: face.d, span: TreeSpan::leaf(start..end) };
        for face in group {
            for ((lo, hi), x) in node.lo.iter_mut().zip(&mut node.hi).zip(face.n) {
                *lo = (*lo).min(x);
                *hi = (*hi).max(x);
            }
            node.min_d = node.min_d.min(face.d);
        }
        push(nodes, node)?;
        if end - start > 8 && depth < u32::BITS {
            let mid = start + (end - start) / 2;
            Self::build(nodes, faces, start, mid, depth + 1, invalid)?;
            Self::build(nodes, faces, mid, end, depth + 1, invalid)?;
            // A split leaves at least four faces on either side, so nodes never outnumber faces.
            let after = u32::try_from(nodes.len()).map_err(|_| HullError::TooManyFaces)?;
            nodes.as_mut_slice().get_mut(root).ok_or(invalid)?.span = TreeSpan::branch(after);
        }
        Ok(())
    }

    fn upper(&self, p: D3) -> f64 {
        let mut n = self.hi;
        for ((hi, lo), x) in n.iter_mut().zip(self.lo).zip(p) {
            if x < 0.0 {
                *hi = lo;
            }
        }
        dot(n, p) - self.min_d
    }
}

struct State<'s, 'p> {
    pts: &'p [P3],
    faces: V<'s, Face>,
    next: V<'s, u32>,
    eps: f64,
}

impl State<'_, '_> {
    fn p(&self, i: u32) -> Option<D3> {
        self.pts.get(at(i)).copied().map(wide)
    }

    fn height(&self, f: u32, p: u32) -> Option<f64> {
        let face = self.faces.as_slice().get(at(f))?;
        Some(dot(face.n, self.p(p)?) - face.d)
    }

    /// A face on `v`, outward, or `None` when it has no area.
    fn face(&self, v: [u32; 3]) -> Option<Face> {
        let [i, j, k] = v;
        let a = self.p(i)?;
        let n = unit(cross(sub(self.p(j)?, a), sub(self.p(k)?, a)))?;
        Some(Face { n, d: dot(n, a), far_dist: 0.0, v, nbr: [NONE; 3], first: NONE, far: NONE })
    }

    /// `p` onto the outside list of the first of `faces` it is above by more than `eps`.
    fn assign(&mut self, p: u32, faces: core::ops::Range<u32>) -> Option<bool> {
        for f in faces {
            let h = self.height(f, p)?;
            if h > self.eps {
                let face = self.faces.as_mut_slice().get_mut(at(f))?;
                *self.next.as_mut_slice().get_mut(at(p))? = face.first;
                face.first = p;
                if face.far == NONE || h > face.far_dist || (h == face.far_dist && p < face.far) {
                    face.far = p;
                    face.far_dist = h;
                }
                return Some(true);
            }
        }
        Some(false)
    }
}

pub fn convex_hull<'a>(points: &[P3], opts: HullOpts<'a, '_>) -> Result<Hull, HullError> {
    convex_hull_planted(points, opts, NoPlant)
}

/// [`convex_hull`] with a planted bug, for the tests' controls.
pub fn convex_hull_planted<'a>(
    points: &[P3],
    opts: HullOpts<'a, '_>,
    plant: impl Planted<HullPlant>,
) -> Result<Hull, HullError> {
    if points.len() > blaze_int::idx(opts.limits.most_hull_points) {
        return Err(HullError::TooManyPoints { points: points.len(), most: opts.limits.most_hull_points });
    }
    if points.len() < 4 {
        return Err(HullError::TooFewPoints { points: points.len() });
    }
    let n = len32(points.len());
    let mut most = [0.0f64; 3];
    for (i, p) in points.iter().enumerate() {
        if !p.iter().all(|x| x.is_finite()) {
            return Err(HullError::NonFinite { point: len32(i), at: *p });
        }
        for (max, &x) in most.iter_mut().zip(p) {
            *max = (*max).max(f64::from(x).abs());
        }
    }
    let [x, y, z] = most;
    let eps = (x + y + z) / 1_099_511_627_776.0;
    let s = opts.scratch;
    let mut st = State { pts: points, faces: V::new_in(s), next: filled(at(n), NONE, s)?, eps };
    let simplex = simplex(&st, n)?;
    if opts.limits.most_hull_vertices < 4 {
        return Err(HullError::TooManyVertices { most: opts.limits.most_hull_vertices });
    }
    let [i0, i1, i2, i3] = simplex;
    for (tri, opposite) in [([i0, i1, i2], i3), ([i0, i1, i3], i2), ([i0, i2, i3], i1), ([i1, i2, i3], i0)] {
        let Some(mut f) = st.face(tri) else {
            return Err(HullError::Degenerate { flat: Flat::Plane });
        };
        if dot(f.n, st.p(opposite).ok_or(HullError::Numerical { step: 0, eye: opposite })?) - f.d > 0.0 {
            let [a, b, c] = tri;
            let Some(flipped) = st.face([a, c, b]) else {
                return Err(HullError::Degenerate { flat: Flat::Plane });
            };
            f = flipped;
        }
        push(&mut st.faces, f)?;
    }
    link(&mut st.faces, 0..4, s, HullError::Numerical { step: 0, eye: i3 })?;
    if st.faces.as_slice().iter().any(|f| f.nbr.contains(&NONE)) {
        return Err(HullError::Numerical { step: 0, eye: i3 });
    }
    let mut skipped = false;
    for p in 0..n {
        if simplex.contains(&p) {
            continue;
        }
        if plant.has(HullPlant::SkipVertex) && !skipped && (0..4).any(|f| st.height(f, p).is_some_and(|h| h > eps)) {
            skipped = true;
            continue;
        }
        st.assign(p, 0..4).ok_or(HullError::Numerical { step: 0, eye: p })?;
    }
    let mut vertices = 4u32;
    let mut cursor = 0u32;
    let mut stamp: V<'_, u32> = filled(4, 0u32, s)?;
    let mut visible: V<'_, u32> = V::new_in(s);
    let mut stack: V<'_, u32> = V::new_in(s);
    let mut horizon: V<'_, (u32, u32, u32)> = V::new_in(s);
    let mut outgoing = filled(at(n), NONE, s)?;
    let mut ranges = V::new_in(s);
    let mut step = 0u32;
    loop {
        while st.faces.as_slice().get(at(cursor)).is_some_and(|f| !f.alive() || f.first == NONE) {
            cursor = cursor.checked_add(1).ok_or(HullError::TooManyFaces)?;
        }
        let Some(face) = st.faces.as_slice().get(at(cursor)) else {
            break;
        };
        let eye = face.far;
        // Each step consumes a distinct non-simplex point.
        if vertices >= n {
            return Err(HullError::Numerical { step, eye });
        }
        if vertices >= opts.limits.most_hull_vertices {
            return Err(HullError::TooManyVertices { most: opts.limits.most_hull_vertices });
        }
        vertices += 1;
        step += 1;
        let invalid = HullError::Numerical { step, eye };
        if eye >= n {
            return Err(invalid);
        }
        // The faces the eye sees, by a walk from the face it was found over.
        visible.clear();
        stack.clear();
        push(&mut stack, cursor)?;
        *stamp.as_mut_slice().get_mut(at(cursor)).ok_or(invalid)? = step;
        while let Some(f) = stack.pop() {
            if visible.len() >= st.faces.len() {
                return Err(invalid);
            }
            push(&mut visible, f)?;
            for g in st.faces.as_slice().get(at(f)).ok_or(invalid)?.nbr {
                let mark = stamp.as_mut_slice().get_mut(at(g)).ok_or(invalid)?;
                if *mark != step && st.height(g, eye).ok_or(invalid)? > eps {
                    *mark = step;
                    push(&mut stack, g)?;
                }
            }
        }
        visible.as_mut_slice().sort_unstable();
        horizon.clear();
        for &f in visible.as_slice().iter() {
            let face = st.faces.as_slice().get(at(f)).ok_or(invalid)?;
            let [a, b, c] = face.v;
            for ((u, v), g) in [(a, b), (b, c), (c, a)].into_iter().zip(face.nbr) {
                if *stamp.as_slice().get(at(g)).ok_or(invalid)? != step {
                    push(&mut horizon, (u, v, g))?;
                }
            }
        }
        if horizon.len() < 3 {
            return Err(invalid);
        }
        let total = st.faces.len().checked_add(horizon.len()).ok_or(HullError::TooManyFaces)?;
        let Ok(end) = u32::try_from(total) else {
            return Err(HullError::TooManyFaces);
        };
        let new_start = len32(st.faces.len());
        for &(a, b, g) in horizon.as_slice().iter() {
            let Some(mut f) = st.face([a, b, eye]) else {
                return Err(invalid);
            };
            let id = len32(st.faces.len());
            let slot = outgoing.as_mut_slice().get_mut(at(a)).ok_or(invalid)?;
            if *slot != NONE {
                return Err(invalid);
            }
            *slot = id;
            f.nbr = [g, NONE, NONE];
            let old = st.faces.as_mut_slice().get_mut(at(g)).ok_or(invalid)?;
            let [x, y, z] = old.v;
            let k = [(x, y), (y, z), (z, x)].iter().position(|&edge| edge == (b, a)).ok_or(invalid)?;
            *old.nbr.get_mut(k).ok_or(invalid)? = id;
            push(&mut st.faces, f)?;
            push(&mut stamp, 0)?;
        }
        // Each new face's edge `b → eye` meets the new face whose `a` is that `b`.
        // Consume each outgoing edge exactly once, in a single loop.
        let mut id = new_start;
        for _ in 0..horizon.len() {
            let face = st.faces.as_mut_slice().get_mut(at(id)).ok_or(invalid)?;
            let [a, b, _] = face.v;
            let other = core::mem::replace(outgoing.as_mut_slice().get_mut(at(b)).ok_or(invalid)?, NONE);
            if other == NONE {
                return Err(invalid);
            }
            let [_, next, _] = &mut face.nbr;
            *next = other;
            let [_, _, prev] = &mut st.faces.as_mut_slice().get_mut(at(other)).ok_or(invalid)?.nbr;
            *prev = id;
            if a == b {
                return Err(invalid);
            }
            id = other;
        }
        if id != new_start {
            return Err(invalid);
        }
        ranges.clear();
        if horizon.len() > 8 {
            PlaneRange::build(&mut ranges, st.faces.as_slice(), new_start, end, 0, invalid)?;
        }
        // Outside lists are disjoint, even when points are reassigned.
        let mut remaining = n;
        for &f in visible.as_slice().iter() {
            let face = st.faces.as_mut_slice().get_mut(at(f)).ok_or(invalid)?;
            face.v = [NONE; 3];
            let mut p = face.first;
            while p != NONE {
                if remaining == 0 || p >= n {
                    return Err(invalid);
                }
                remaining -= 1;
                let next = *st.next.as_slice().get(at(p)).ok_or(invalid)?;
                if p != eye {
                    if ranges.is_empty() {
                        st.assign(p, new_start..end).ok_or(invalid)?;
                    } else {
                        let q = st.p(p).ok_or(invalid)?;
                        let mut i = 0;
                        while let Some(node) = ranges.as_slice().get(i) {
                            if node.upper(q) <= eps {
                                i = node.span.after(i);
                            } else if st.assign(p, node.span.ids()).ok_or(invalid)? {
                                break;
                            } else {
                                i += 1;
                            }
                        }
                    }
                }
                p = next;
            }
        }
    }
    output(&st, opts.alloc, s, step)
}

fn simplex(st: &State<'_, '_>, n: u32) -> Result<[u32; 4], HullError> {
    let eps = st.eps;
    let invalid = HullError::Numerical { step: 0, eye: 0 };
    let mut extreme = [[0u32; 2]; 3];
    let mut lo = *st.pts.first().ok_or(invalid)?;
    let mut hi = lo;
    for (p, q) in st.pts.iter().enumerate() {
        for (((min, max), [low, high]), &x) in lo.iter_mut().zip(&mut hi).zip(&mut extreme).zip(q) {
            if x < *min {
                *min = x;
                *low = len32(p);
            }
            if x > *max {
                *max = x;
                *high = len32(p);
            }
        }
    }
    let (mut i0, mut i1, mut best) = (0, 0, -1.0);
    let mut candidates = extreme.into_iter().flatten();
    while let Some(x) = candidates.next() {
        for y in candidates.clone() {
            let d = distance(st.p(x).ok_or(invalid)?, st.p(y).ok_or(invalid)?);
            if d > best {
                (i0, i1, best) = (x, y, d);
            }
        }
    }
    if !(best > eps) {
        return Err(HullError::Degenerate { flat: Flat::Point });
    }
    let ab_length = best;
    let a = st.p(i0).ok_or(invalid)?;
    let ab = sub(st.p(i1).ok_or(invalid)?, a);
    let (mut i2, mut best) = (0, -1.0);
    for p in 0..n {
        let d = crate::geom::length(cross(ab, sub(st.p(p).ok_or(invalid)?, a))) / ab_length;
        if d > best {
            (i2, best) = (p, d);
        }
    }
    if !(best > eps) {
        return Err(HullError::Degenerate { flat: Flat::Line });
    }
    let Some(nrm) = unit(cross(ab, sub(st.p(i2).ok_or(invalid)?, a))) else {
        return Err(HullError::Degenerate { flat: Flat::Line });
    };
    let (mut i3, mut best) = (0, -1.0);
    for p in 0..n {
        let d = dot(nrm, sub(st.p(p).ok_or(invalid)?, a)).abs();
        if d > best {
            (i3, best) = (p, d);
        }
    }
    if !(best > eps) {
        return Err(HullError::Degenerate { flat: Flat::Plane });
    }
    Ok([i0, i1, i2, i3])
}

/// The neighbours of `faces[ids]` among themselves, by matching each directed edge with its
/// reverse.
fn link(faces: &mut V<'_, Face>, ids: core::ops::Range<u32>, s: Alloc<'_>, invalid: HullError) -> Result<(), HullError> {
    let mut edges: V<'_, (u32, u32, u32, u32)> = V::new_in(s);
    for f in ids {
        let [a, b, c] = faces.as_slice().get(at(f)).ok_or(invalid)?.v;
        for (k, (u, v)) in (0u32..3).zip([(a, b), (b, c), (c, a)]) {
            push(&mut edges, (u, v, f, k))?;
        }
    }
    edges.as_mut_slice().sort_unstable();
    for &(a, b, f, k) in edges.as_slice().iter() {
        if let Ok(j) = edges.as_slice().binary_search_by(|e| (e.0, e.1).cmp(&(b, a))) {
            let face = faces.as_mut_slice().get_mut(at(f)).ok_or(invalid)?;
            *face.nbr.get_mut(at(k)).ok_or(invalid)? = edges.as_slice().get(j).ok_or(invalid)?.2;
        }
    }
    Ok(())
}

fn output<'a>(st: &State<'_, '_>, alloc: Alloc<'a>, s: Alloc<'_>, step: u32) -> Result<Hull, HullError> {
    let n = len32(st.pts.len());
    let mut new_index = filled(at(n), NONE, s)?;
    for f in st.faces.as_slice().iter().filter(|f| f.alive()) {
        for &v in &f.v {
            *new_index.as_mut_slice().get_mut(at(v)).ok_or(HullError::Numerical { step, eye: v })? = 0;
        }
    }
    let mut hull = crate::vecs::guard(
        Hull { points: Vec::new(), sources: Vec::new(), triangles: Vec::new(), tolerance: st.eps },
        alloc,
    );
    for (v, (index, &point)) in new_index.as_mut_slice().iter_mut().zip(st.pts).enumerate() {
        if *index == 0 {
            *index = len32(hull.points.len());
            crate::vecs::append(alloc, &mut hull.points, point)?;
            crate::vecs::append(alloc, &mut hull.sources, len32(v))?;
        }
    }
    for f in st.faces.as_slice().iter().filter(|f| f.alive()) {
        let [a, b, c] = f.v;
        let index = |v| new_index.as_slice().get(at(v)).copied().ok_or(HullError::Numerical { step, eye: v });
        crate::vecs::append(alloc, &mut hull.triangles, least_first([index(a)?, index(b)?, index(c)?]))?;
    }
    hull.triangles.sort_unstable();
    Ok(LinearGuard::dismiss(hull))
}
