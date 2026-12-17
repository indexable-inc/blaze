//! An approximate convex decomposition for colliders: the mesh's box is split by axis-aligned
//! planes into cells, and each piece is the convex hull of the solid within its cell.
//!
//! PIECE. The hull of the solid inside a box is the hull of its extreme points, all of which are
//! among: the mesh's vertices in the box (closed), the crossings of mesh edges with the box's
//! faces, the crossings of mesh triangles with the box's edges, and the box's corners inside the
//! solid (a corner is inside when the triangles above it along `+z` exit the solid once more
//! than they enter it). Each piece's hull is built from those points, so the pieces' union holds
//! the whole solid, every vertex included (up to the hull's tolerance and the `f32` rounding of
//! the crossing points).
//!
//! SPLIT. A piece's concavity is its hull's volume minus the solid's volume in its cell. The
//! solid's volume in a cell is ESTIMATED by a fixed grid of `rays × rays` rays along `+z` over
//! the mesh's box: a ray's length inside the solid between `z0` and `z1` is
//! `Σ sign(n_z) · clamp(z_hit, z0, z1)` over its hits (exits count up, entries down; no sorting,
//! and a closed outward mesh needs no pairing), and a cell's estimate sums the rays whose foot is
//! in the cell's footprint, times each ray's footprint area. While a piece's concavity is above
//! `concavity · V` (`V` the mesh's exact volume), its depth below [`MeshLimits::most_split_depth`] and
//! the piece count below [`MeshLimits::most_pieces`], it is split by the plane, among the three axes
//! at a quarter, half and three quarters of the cell, whose two halves have the least summed
//! concavity (ties to the lower axis, then the lower fraction). No recursion: a stack of cells.
//!
//! LIMITS. A cell whose solid is flat (its points within one plane) or empty is no piece. The
//! cell and corner queries prune disjoint subtrees of the vertex and triangle box hierarchies.
//! Worst-case work still includes all overlapping triangles at every split, so the input
//! should be a simplified level (thousands of triangles), not the render mesh; the estimate's
//! error falls as `1/rays`. No primitive (box, capsule) is fitted.
//!
//! DETERMINISM: a function of the input in its order (the hull's diagonal on coplanar points
//! follows its input order); not order-free.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, Vec};

use crate::MeshLimits;
use crate::check::Verified;
use crate::geom::{Aabb, D3, P3, cross, dot, narrow, sub, tri_normal, wide};
use crate::hull::{Hull, HullError, HullOpts, convex_hull};
use crate::ids::{TriId, VertexId};
use crate::measure::{bounds, mass_properties};
use crate::mesh::MeshView;
use crate::vecs::{V, at, counting, push};

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct DecomposeOpts<'a, 's> {
    /// The most concavity a piece may keep, as a fraction of the mesh's volume (0.01 to 0.05).
    pub concavity: f64,
    /// The side of the estimate's ray grid (32 to 128).
    pub rays: u32,
    pub limits: MeshLimits,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

#[derive(Debug)]
pub struct ConvexPiece<'a> {
    pub hull: Hull<'a>,
    pub cell: Aabb,
    /// The piece's estimated concavity (module documentation).
    pub concavity: f64,
}

#[derive(Debug)]
pub struct Decomposition<'a> {
    pub pieces: Vec<ConvexPiece<'a>, Alloc<'a>>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum DecomposeError {
    /// A concavity that is negative or not finite.
    BadConcavity { concavity: f64 },
    /// A ray grid of no rays, more than 4,096 a side, or more than 2^25 hits.
    BadRays { rays: u32 },
    NoPieceCapacity,
    InvalidHull { cell: Aabb },
    /// The hull of a piece failed for a reason other than a flat or empty cell.
    Hull { cell: Aabb, error: HullError },
    Alloc(AllocFailure),
}

/// The ray grid's hits: `hits[start[r]..start[r + 1]]` are ray `r`'s, as `(z, sign of n_z)`.
struct Rays<'s> {
    side: u32,
    lo: [f64; 2],
    step: [f64; 2],
    start: V<'s, usize>,
    hits: V<'s, (f64, f64)>,
}

/// The barycentric weights of the point `xy` in triangle `abc`'s footprint, when it is inside
/// (half-open, so two adjacent triangles cannot both own a shared diagonal).
fn footprint(tri: [D3; 3], xy: [f64; 2]) -> Option<[f64; 3]> {
    let [a, b, c] = tri;
    let [x, y] = xy;
    let area = (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1]);
    if area == 0.0 {
        return None;
    }
    let edge = |u: D3, v: D3| {
        let (u, v) = if area > 0.0 { (u, v) } else { (v, u) };
        let d = (u[0] - x) * (v[1] - y) - (v[0] - x) * (u[1] - y);
        let owns = v[1] > u[1] || (v[1] == u[1] && v[0] < u[0]);
        if d > 0.0 || (d == 0.0 && owns) { Some(d) } else { None }
    };
    let (wa, wb, wc) = (edge(b, c)?, edge(c, a)?, edge(a, b)?);
    let sum = wa + wb + wc;
    if sum > 0.0 { Some([wa / sum, wb / sum, wc / sum]) } else { None }
}

fn rays<'s>(view: &MeshView<'_>, side: u32, s: Alloc<'s>) -> Result<Rays<'s>, DecomposeError> {
    let total = side.checked_mul(side).ok_or(DecomposeError::BadRays { rays: side })?;
    let box_ = bounds(view);
    let lo = [f64::from(box_.min[0]), f64::from(box_.min[1])];
    let ext = box_.extent();
    let step = [ext[0] / f64::from(side), ext[1] / f64::from(side)];
    if step.iter().any(|&d| !d.is_finite() || d <= 0.0) {
        return Err(DecomposeError::InvalidHull { cell: box_ });
    }
    // Budget 16 crossings per ray on a 4096² grid, bounded by the largest allocation.
    let max_hits = (1usize << 28).min(isize::MAX as usize / core::mem::size_of::<(u32, f64, f64)>());
    let mut tagged: V<'_, (u32, f64, f64)> = Vec::new_in(s);
    for t in 0..view.triangle_count() {
        let c = view.get_corners(TriId(t)).ok_or(DecomposeError::InvalidHull { cell: box_ })?;
        let (a, b, cc) = (wide(c[0]), wide(c[1]), wide(c[2]));
        let nz = tri_normal(a, b, cc)[2];
        if nz == 0.0 {
            continue;
        }
        let sign = if nz > 0.0 { 1.0 } else { -1.0 };
        let index = |v: f64, axis: usize| {
            let x = (v - lo[axis]) / step[axis];
            if !x.is_finite() {
                return Err(DecomposeError::InvalidHull { cell: box_ });
            }
            Ok(x.clamp(0.0, f64::from(side - 1)) as u32)
        };
        let (i0, i1) = (index(a[0].min(b[0]).min(cc[0]), 0)?, index(a[0].max(b[0]).max(cc[0]), 0)?);
        let (j0, j1) = (index(a[1].min(b[1]).min(cc[1]), 1)?, index(a[1].max(b[1]).max(cc[1]), 1)?);
        for i in i0..=i1 {
            for j in j0..=j1 {
                let x = lo[0] + (f64::from(i) + 0.5) * step[0];
                let y = lo[1] + (f64::from(j) + 0.5) * step[1];
                if let Some(w) = footprint([a, b, cc], [x, y]) {
                    if tagged.len() >= max_hits {
                        return Err(DecomposeError::BadRays { rays: side });
                    }
                    push(&mut tagged, (i * side + j, w[0] * a[2] + w[1] * b[2] + w[2] * cc[2], sign))?;
                }
            }
        }
    }
    tagged.sort_unstable_by(|p, q| p.0.cmp(&q.0).then(p.1.total_cmp(&q.1)).then(p.2.total_cmp(&q.2)));
    // Offsets count hits, not rays. Every partial sum is bounded by tagged.len().
    let mut start = crate::vecs::filled(at(total) + 1, 0usize, s)?;
    let mut hits = Vec::try_with_capacity_in(tagged.len(), s)?;
    for &(r, z, sign) in tagged.iter() {
        start[at(r) + 1] += 1;
        push(&mut hits, (z, sign))?;
    }
    for r in 0..at(total) {
        start[r + 1] += start[r];
    }
    Ok(Rays { side, lo, step, start, hits })
}

impl Rays<'_> {
    /// The estimated solid volume inside `cell`.
    fn volume(&self, cell: &Aabb) -> f64 {
        let (z0, z1) = (f64::from(cell.min[2]), f64::from(cell.max[2]));
        let mut total = 0.0;
        for i in 0..self.side {
            let x = self.lo[0] + (f64::from(i) + 0.5) * self.step[0];
            if x < f64::from(cell.min[0]) || x >= f64::from(cell.max[0]) {
                continue;
            }
            for j in 0..self.side {
                let y = self.lo[1] + (f64::from(j) + 0.5) * self.step[1];
                if y < f64::from(cell.min[1]) || y >= f64::from(cell.max[1]) {
                    continue;
                }
                let r = at(i * self.side + j);
                for &(z, sign) in &self.hits[self.start[r]..self.start[r + 1]] {
                    total += sign * (z.clamp(z0, z1) - z0);
                }
            }
        }
        total * self.step[0] * self.step[1]
    }
}

/// Median-split box tree in preorder. A miss jumps to the first node after the
/// subtree. Leaf ranges index a permutation of the original vertex or triangle IDs.
struct SpatialIndex<'s> {
    ids: V<'s, u32>,
    nodes: V<'s, BoxNode>,
}

struct BoxNode {
    bounds: Aabb,
    after: usize,
    leaf: core::ops::Range<usize>,
}

impl<'s> SpatialIndex<'s> {
    fn new(
        count: u32,
        s: Alloc<'s>,
        whole: Aabb,
        bounds: impl Fn(u32) -> Option<Aabb>,
    ) -> Result<Self, DecomposeError> {
        let mut ids = counting(count, s)?;
        let mut nodes = Vec::new_in(s);
        if !ids.is_empty() {
            Self::build(&mut nodes, &mut ids, 0, whole, &bounds, 0)?;
        }
        Ok(Self { ids, nodes })
    }

    // Each child has at most ceil(count/2) IDs, bounding depth by 32.
    fn build(
        nodes: &mut V<'_, BoxNode>,
        ids: &mut [u32],
        first: usize,
        whole: Aabb,
        bounds: &impl Fn(u32) -> Option<Aabb>,
        depth: u32,
    ) -> Result<(), DecomposeError> {
        let mut cell = Aabb::EMPTY;
        for &i in ids.iter() {
            let b = bounds(i).ok_or(DecomposeError::InvalidHull { cell: whole })?;
            cell.include(b.min);
            cell.include(b.max);
        }
        let root = nodes.len();
        let split = ids.len() > 16 && depth < u32::BITS;
        let leaf = if split { 0..0 } else { first..first + ids.len() };
        push(nodes, BoxNode { bounds: cell, after: 0, leaf })?;
        if split {
            let ext = cell.extent();
            let mut axis = 0;
            for k in 1..3 {
                if ext[k] > ext[axis] {
                    axis = k;
                }
            }
            let mid = ids.len() / 2;
            // All IDs were resolved above against the same immutable view.
            ids.select_nth_unstable_by(mid, |&i, &j| {
                match (bounds(i), bounds(j)) {
                    (Some(a), Some(b)) => a.centre()[axis].total_cmp(&b.centre()[axis]).then(i.cmp(&j)),
                    (None, Some(_)) => core::cmp::Ordering::Less,
                    (Some(_), None) => core::cmp::Ordering::Greater,
                    (None, None) => i.cmp(&j),
                }
            });
            let (left, right) = ids.split_at_mut(mid);
            Self::build(nodes, left, first, whole, bounds, depth + 1)?;
            Self::build(nodes, right, first + mid, whole, bounds, depth + 1)?;
        }
        let after = nodes.len();
        nodes[root].after = after;
        Ok(())
    }

    fn overlapping(&self, query: Aabb) -> impl Iterator<Item = u32> + '_ {
        let ids: &[u32] = &self.ids;
        let nodes: &[BoxNode] = &self.nodes;
        let mut cursor = 0usize;
        let mut leaf = 0usize..0;
        core::iter::from_fn(move || {
            while cursor < nodes.len() || !leaf.is_empty() {
                if let Some(i) = leaf.next() {
                    return Some(ids[i]);
                }
                let node = nodes.get(cursor)?;
                let b = node.bounds;
                if (0..3).any(|a| b.min[a] > query.max[a] || b.max[a] < query.min[a]) {
                    cursor = node.after;
                } else {
                    cursor += 1;
                    leaf = node.leaf.clone();
                }
            }
            None
        })
    }
}

/// Whether `p` is inside the solid: the hits above it on a `+z` ray sum to one exit.
fn inside(view: &MeshView<'_>, triangles: &SpatialIndex<'_>, p: D3) -> Option<bool> {
    let mut count = 0.0f64;
    let mut column = Aabb { min: narrow(p), max: narrow(p) };
    column.max[2] = f32::MAX;
    for t in triangles.overlapping(column) {
        let c = view.get_corners(TriId(t))?;
        let (a, b, cc) = (wide(c[0]), wide(c[1]), wide(c[2]));
        let nz = tri_normal(a, b, cc)[2];
        if nz == 0.0 {
            continue;
        }
        if let Some(w) = footprint([a, b, cc], [p[0], p[1]]) {
            if w[0] * a[2] + w[1] * b[2] + w[2] * cc[2] > p[2] {
                count += if nz > 0.0 { 1.0 } else { -1.0 };
            }
        }
    }
    Some(count > 0.5)
}

/// The points whose hull is the solid's hull in `cell` (module documentation).
fn cell_points<'s>(ctx: &Ctx<'_, '_, '_>, cell: &Aabb, s: Alloc<'s>) -> Result<V<'s, P3>, DecomposeError> {
    let view = &ctx.view;
    let mut out: V<'s, P3> = Vec::new_in(s);
    let most = ctx.limits.most_hull_points;
    let mut include = |p: P3| -> Result<(), DecomposeError> {
        if out.len() >= at(most) {
            return Err(DecomposeError::Hull {
                cell: *cell,
                error: HullError::TooManyPoints { points: out.len().saturating_add(1), most },
            });
        }
        push(&mut out, p)?;
        Ok(())
    };
    let (lo, hi) = (wide(cell.min), wide(cell.max));
    let within = |p: D3, skip: usize| (0..3).all(|a| a == skip || (lo[a] <= p[a] && p[a] <= hi[a]));
    for i in ctx.vertices.overlapping(*cell) {
        let p = view.get_position(VertexId(i)).ok_or(DecomposeError::InvalidHull { cell: *cell })?;
        if cell.contains(p) {
            include(p)?;
        }
    }
    for t in ctx.triangles.overlapping(*cell) {
        let c = view.get_corners(TriId(t)).ok_or(DecomposeError::InvalidHull { cell: *cell })?;
        let w = [wide(c[0]), wide(c[1]), wide(c[2])];
        // Edges against the six face planes.
        for k in 0..3 {
            let (a, b) = (w[k], w[(k + 1) % 3]);
            for axis in 0..3 {
                for plane in [lo[axis], hi[axis]] {
                    if (a[axis] < plane && b[axis] > plane) || (a[axis] > plane && b[axis] < plane) {
                        let f = (plane - a[axis]) / (b[axis] - a[axis]);
                        let mut p = [a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f];
                        p[axis] = plane;
                        if within(p, axis) {
                            include(narrow(p))?;
                        }
                    }
                }
            }
        }
        // The triangle against the twelve box edges.
        let n = cross(sub(w[1], w[0]), sub(w[2], w[0]));
        for axis in 0..3 {
            let (u, v) = ((axis + 1) % 3, (axis + 2) % 3);
            if n[axis] == 0.0 {
                continue;
            }
            for cu in [lo[u], hi[u]] {
                for cv in [lo[v], hi[v]] {
                    // The line `x_u = cu, x_v = cv` meets the plane at one `x_axis`.
                    let mut p = [0.0f64; 3];
                    p[u] = cu;
                    p[v] = cv;
                    p[axis] = w[0][axis] - (n[u] * (cu - w[0][u]) + n[v] * (cv - w[0][v])) / n[axis];
                    if p[axis] < lo[axis] || p[axis] > hi[axis] {
                        continue;
                    }
                    if in_triangle(w, p) {
                        include(narrow(p))?;
                    }
                }
            }
        }
    }
    for corner in 0..8u32 {
        let p = [
            if corner & 1 == 0 { lo[0] } else { hi[0] },
            if corner & 2 == 0 { lo[1] } else { hi[1] },
            if corner & 4 == 0 { lo[2] } else { hi[2] },
        ];
        if inside(view, &ctx.triangles, p).ok_or(DecomposeError::InvalidHull { cell: *cell })? {
            include(narrow(p))?;
        }
    }
    Ok(out)
}

/// Whether `p`, on the triangle's plane, is inside it (closed).
fn in_triangle(w: [D3; 3], p: D3) -> bool {
    let n = cross(sub(w[1], w[0]), sub(w[2], w[0]));
    (0..3).all(|k| dot(cross(sub(w[(k + 1) % 3], w[k]), sub(p, w[k])), n) >= 0.0)
}

/// What every piece is made against.
struct Ctx<'v, 'g, 's> {
    view: MeshView<'v>,
    vertices: SpatialIndex<'s>,
    triangles: SpatialIndex<'s>,
    grid: &'g Rays<'s>,
    limits: MeshLimits,
    scratch: Alloc<'s>,
}

impl Ctx<'_, '_, '_> {
    /// A cell's piece in `alloc`, or `None` for a flat or empty one.
    fn piece<'a>(&self, cell: Aabb, alloc: Alloc<'a>) -> Result<Option<ConvexPiece<'a>>, DecomposeError> {
        let points = cell_points(self, &cell, self.scratch)?;
        match convex_hull(&points, HullOpts { limits: self.limits, alloc, scratch: self.scratch }) {
            Ok(hull) => {
                let volume = hull.checked_volume().ok_or(DecomposeError::InvalidHull { cell })?;
                let concavity = volume - self.grid.volume(&cell);
                Ok(Some(ConvexPiece { hull, cell, concavity }))
            }
            Err(HullError::TooFewPoints { .. } | HullError::Degenerate { .. }) => Ok(None),
            Err(error) => Err(DecomposeError::Hull { cell, error }),
        }
    }
}

/// The two halves of `cell` split on `axis` at `fraction`.
fn halves(cell: Aabb, axis: usize, fraction: f64) -> (Aabb, Aabb) {
    let at_ = f64::from(cell.min[axis]) + (f64::from(cell.max[axis]) - f64::from(cell.min[axis])) * fraction;
    let plane = at_ as f32;
    let (mut a, mut b) = (cell, cell);
    a.max[axis] = plane;
    b.min[axis] = plane;
    (a, b)
}

pub fn decompose<'a>(mesh: &Verified<'_>, opts: DecomposeOpts<'a, '_>) -> Result<Decomposition<'a>, DecomposeError> {
    if !(opts.concavity >= 0.0 && opts.concavity.is_finite()) {
        return Err(DecomposeError::BadConcavity { concavity: opts.concavity });
    }
    if opts.rays == 0 || opts.rays > 4096 {
        return Err(DecomposeError::BadRays { rays: opts.rays });
    }
    if opts.limits.most_pieces == 0 {
        return Err(DecomposeError::NoPieceCapacity);
    }
    let view = mesh.view();
    let s = opts.scratch;
    let whole = bounds(&view);
    let grid = rays(&view, opts.rays, s)?;
    let vertices = SpatialIndex::new(view.vertex_count(), s, whole, |i| {
        let p = view.get_position(VertexId(i))?;
        Some(Aabb { min: p, max: p })
    })?;
    let triangles = SpatialIndex::new(view.triangle_count(), s, whole, |i| {
        let mut bounds = Aabb::EMPTY;
        for p in view.get_corners(TriId(i))? {
            bounds.include(p);
        }
        Some(bounds)
    })?;
    let ctx = Ctx { view, vertices, triangles, grid: &grid, limits: opts.limits, scratch: s };
    let volume = mass_properties(mesh).volume.as_m3();
    let allowed = if volume > 1.0 && opts.concavity > f64::MAX / volume {
        f64::MAX
    } else {
        opts.concavity * volume
    };
    let mut done: Vec<ConvexPiece<'a>, Alloc<'a>> = Vec::new_in(opts.alloc);
    let mut stack: V<'_, (ConvexPiece<'a>, u32)> = Vec::new_in(s);
    let root = ctx.piece(whole, opts.alloc)?.ok_or(DecomposeError::InvalidHull { cell: whole })?;
    push(&mut stack, (root, 0))?;
    // A binary split tree with L pieces visits at most 2L - 1 cells.
    let mut remaining = 2 * u64::from(opts.limits.most_pieces) - 1;
    while let Some((current, depth)) = stack.pop() {
        if remaining == 0 {
            return Err(DecomposeError::NoPieceCapacity);
        }
        remaining -= 1;
        let room = done.len().checked_add(stack.len()).and_then(|n| n.checked_add(2))
            .is_some_and(|n| n <= at(opts.limits.most_pieces));
        if current.concavity <= allowed || depth >= opts.limits.most_split_depth || !room {
            push(&mut done, current)?;
            continue;
        }
        let mut best: Option<(f64, usize, f64)> = None;
        for axis in 0..3 {
            if current.cell.min[axis] >= current.cell.max[axis] {
                continue;
            }
            for fraction in [0.25, 0.5, 0.75] {
                let (a, b) = halves(current.cell, axis, fraction);
                if a == current.cell || b == current.cell {
                    continue;
                }
                let mut sum = 0.0;
                let mut pieces = 0;
                for half in [a, b] {
                    if let Some(p) = ctx.piece(half, s)? {
                        pieces += 1;
                        sum += p.concavity;
                    }
                }
                if pieces == 2 && best.map_or(true, |(b_sum, _, _)| sum < b_sum) {
                    best = Some((sum, axis, fraction));
                }
            }
        }
        let Some((_, axis, fraction)) = best else {
            push(&mut done, current)?;
            continue;
        };
        let (a, b) = halves(current.cell, axis, fraction);
        // The second half is pushed first, so the first is split first.
        for half in [b, a] {
            let p = ctx.piece(half, opts.alloc)?.ok_or(DecomposeError::InvalidHull { cell: half })?;
            push(&mut stack, (p, depth + 1))?;
        }
    }
    Ok(Decomposition { pieces: done })
}
