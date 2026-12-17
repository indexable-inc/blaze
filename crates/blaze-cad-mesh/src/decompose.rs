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

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};

use crate::{MeshLimits, item, slot};
use crate::check::Verified;
use crate::geom::{Aabb, D3, P3, add, cross, dot, narrow, narrow_f32, scale, sub, tri_normal, trunc_i64, wide};
use crate::hull::{Hull, HullError, HullOpts, convex_hull};
use crate::ids::{TriId, VertexId};
use crate::measure::{bounds, mass_properties};
use crate::mesh::MeshView;
use crate::vecs::{TreeSpan, V, at, counting, len32, push};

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
#[blaze::linear]
pub struct ConvexPiece {
    pub hull: Hull,
    pub cell: Aabb,
    /// The piece's estimated concavity (module documentation).
    pub concavity: f64,
}

impl DropWith<Alloc<'_>> for ConvexPiece {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.hull.drop_with(alloc);
    }
}

#[derive(Debug)]
#[blaze::linear]
pub struct Decomposition {
    pub pieces: Vec<ConvexPiece>,
}

impl Decomposition {
    fn keep(&mut self, #[blaze::consumes] piece: ConvexPiece, alloc: Alloc<'_>) -> Result<(), AllocFailure> {
        with alloc = alloc { self.pieces.try_push(piece) }.map_err(|refused| {
            refused.value.drop_with(alloc);
            refused.why
        })
    }
}

impl DropWith<Alloc<'_>> for Decomposition {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.pieces.drop_with_alloc_elems(alloc);
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum DecomposeError {
    /// A concavity that is negative or not finite.
    BadConcavity { concavity: f64 },
    /// A ray grid of no rays, more than 4,096 a side, or more than 2^28 hits.
    BadRays { rays: u32 },
    NoPieceCapacity,
    InvalidHull { cell: Aabb },
    /// The hull of a piece failed for a reason other than a flat or empty cell.
    Hull { cell: Aabb, error: HullError },
    Alloc(AllocFailure),
}

/// The ray grid's hits: `hits[start[r]..start[r + 1]]` are ray `r`'s, as `(z, sign of n_z)`.
struct Rays<'s> {
    lo: [f64; 2],
    step: [f64; 2],
    start: V<'s, u32>,
    hits: V<'s, (f64, f64)>,
    side: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Rays<'static>>() == 104);

/// The barycentric weights of the point `xy` in triangle `abc`'s footprint, when it is inside
/// (half-open, so two adjacent triangles cannot both own a shared diagonal).
fn footprint(tri: [D3; 3], xy: [f64; 2]) -> Option<[f64; 3]> {
    let [a, b, c] = tri;
    let [x, y] = xy;
    let [[ax, ay, _], [bx, by, _], [cx, cy, _]] = tri;
    let area = (bx - ax) * (cy - ay) - (cx - ax) * (by - ay);
    if area == 0.0 {
        return None;
    }
    let edge = |u: D3, v: D3| {
        let ([ux, uy, _], [vx, vy, _]) = if area > 0.0 { (u, v) } else { (v, u) };
        let d = (ux - x) * (vy - y) - (vx - x) * (uy - y);
        let owns = vy > uy || (vy == uy && vx < ux);
        if d > 0.0 || (d == 0.0 && owns) { Some(d) } else { None }
    };
    let (wa, wb, wc) = (edge(b, c)?, edge(c, a)?, edge(a, b)?);
    let sum = wa + wb + wc;
    if sum > 0.0 { Some([wa / sum, wb / sum, wc / sum]) } else { None }
}

fn rays<'s>(view: &MeshView<'_>, side: u32, s: Alloc<'s>) -> Result<Rays<'s>, DecomposeError> {
    let total = side.checked_mul(side).ok_or(DecomposeError::BadRays { rays: side })?;
    let box_ = bounds(view);
    let [lx, ly, _] = wide(box_.min);
    let lo = [lx, ly];
    let [dx, dy, _] = box_.extent();
    let step = [dx / f64::from(side), dy / f64::from(side)];
    let [sx, sy] = step;
    if step.iter().any(|&d| !d.is_finite() || d <= 0.0) {
        return Err(DecomposeError::InvalidHull { cell: box_ });
    }
    // Budget 16 crossings per ray on a 4096² grid, bounded by the largest allocation.
    let max_hits = (1usize << 28).min((usize::MAX >> 1) / core::mem::size_of::<(u32, f64, f64)>());
    let mut tagged: V<'_, (u32, f64, f64)> = V::new_in(s);
    for t in 0..view.triangle_count() {
        let c = view.get_corners(TriId(t)).ok_or(DecomposeError::InvalidHull { cell: box_ })?;
        let [a, b, cc] = c.map(wide);
        let [_, _, nz] = tri_normal(a, b, cc);
        if nz == 0.0 {
            continue;
        }
        let sign = if nz > 0.0 { 1.0 } else { -1.0 };
        let index = |v: f64, origin: f64, spacing: f64| {
            let x = (v - origin) / spacing;
            if !x.is_finite() {
                return Err(DecomposeError::InvalidHull { cell: box_ });
            }
            let bounded = x.clamp(0.0, f64::from(side.saturating_sub(1)));
            let Ok(index) = u32::try_from(trunc_i64(bounded)) else {
                return Err(DecomposeError::BadRays { rays: side });
            };
            Ok(index)
        };
        let ([ax, ay, az], [bx, by, bz], [cx, cy, cz]) = (a, b, cc);
        let (i0, i1) = (index(ax.min(bx).min(cx), lx, sx)?, index(ax.max(bx).max(cx), lx, sx)?);
        let (j0, j1) = (index(ay.min(by).min(cy), ly, sy)?, index(ay.max(by).max(cy), ly, sy)?);
        for i in i0..=i1 {
            for j in j0..=j1 {
                let x = lx + (f64::from(i) + 0.5) * sx;
                let y = ly + (f64::from(j) + 0.5) * sy;
                if let Some([wa, wb, wc]) = footprint([a, b, cc], [x, y]) {
                    if tagged.len() >= max_hits {
                        return Err(DecomposeError::BadRays { rays: side });
                    }
                    push(&mut tagged, (i * side + j, wa * az + wb * bz + wc * cz, sign))?;
                }
            }
        }
    }
    tagged.as_mut_slice().sort_unstable_by(|p, q| p.0.cmp(&q.0).then(p.1.total_cmp(&q.1)).then(p.2.total_cmp(&q.2)));
    // Every partial sum is bounded by tagged.len() <= max_hits <= 2^28.
    let mut start = crate::vecs::filled(at(total) + 1, 0u32, s)?;
    let mut hits = V::try_with_capacity_in(tagged.len(), s)?;
    for &(r, z, sign) in tagged.as_slice().iter() {
        *start.as_mut_slice().get_mut(at(r) + 1).ok_or(DecomposeError::BadRays { rays: side })? += 1;
        push(&mut hits, (z, sign))?;
    }
    let mut prefix = 0;
    for count in start.as_mut_slice().iter_mut() {
        prefix += *count;
        *count = prefix;
    }
    Ok(Rays { side, lo, step, start, hits })
}

impl Rays<'_> {
    /// The estimated solid volume inside `cell`.
    fn volume(&self, cell: &Aabb) -> Option<f64> {
        let [x0, y0, z0] = wide(cell.min);
        let [x1, y1, z1] = wide(cell.max);
        if !(z0 <= z1) {
            return None;
        }
        let [lx, ly] = self.lo;
        let [sx, sy] = self.step;
        let mut total = 0.0;
        for i in 0..self.side {
            let x = lx + (f64::from(i) + 0.5) * sx;
            if x < x0 || x >= x1 {
                continue;
            }
            for j in 0..self.side {
                let y = ly + (f64::from(j) + 0.5) * sy;
                if y < y0 || y >= y1 {
                    continue;
                }
                let r = at(i * self.side + j);
                let range = at(*self.start.as_slice().get(r)?)..at(*self.start.as_slice().get(r + 1)?);
                for &(z, sign) in self.hits.as_slice().get(range)? {
                    total += sign * (z.clamp(z0, z1) - z0);
                }
            }
        }
        Some(total * sx * sy)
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
    span: TreeSpan,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<BoxNode>() == 32);

impl<'s> SpatialIndex<'s> {
    fn new(
        count: u32,
        s: Alloc<'s>,
        whole: Aabb,
        bounds: impl Fn(u32) -> Option<Aabb>,
    ) -> Result<Self, DecomposeError> {
        let mut ids = counting(count, s)?;
        let mut nodes = V::new_in(s);
        if !ids.is_empty() {
            Self::build(&mut nodes, ids.as_mut_slice(), 0, whole, &bounds, 0)?;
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
        // Both endpoints lie in the original permutation of count: u32 IDs.
        let span = TreeSpan::leaf(len32(first)..len32(first + ids.len()));
        push(nodes, BoxNode { bounds: cell, span })?;
        if split {
            let [x, y, z] = cell.extent();
            let coordinate: fn(D3) -> f64 = if z > x && z > y {
                |[_, _, v]: D3| v
            } else if y > x {
                |[_, v, _]: D3| v
            } else {
                |[v, _, _]: D3| v
            };
            let mid = ids.len() / 2;
            // All IDs were resolved above against the same immutable view.
            ids.sort_unstable_by(|&i, &j| {
                match (bounds(i), bounds(j)) {
                    (Some(a), Some(b)) => coordinate(a.centre()).total_cmp(&coordinate(b.centre())).then(i.cmp(&j)),
                    (None, Some(_)) => core::cmp::Ordering::Less,
                    (Some(_), None) => core::cmp::Ordering::Greater,
                    (None, None) => i.cmp(&j),
                }
            });
            let (left, right) = ids.split_at_mut(mid);
            Self::build(nodes, left, first, whole, bounds, depth + 1)?;
            Self::build(nodes, right, first + mid, whole, bounds, depth + 1)?;
            // Each split leaves at least eight IDs per child, so nodes never outnumber IDs.
            let after = u32::try_from(nodes.len()).map_err(|_| DecomposeError::InvalidHull { cell })?;
            nodes.as_mut_slice().get_mut(root).ok_or(DecomposeError::InvalidHull { cell })?.span = TreeSpan::branch(after);
        }
        Ok(())
    }

    fn overlapping(&self, query: Aabb) -> impl Iterator<Item = u32> + '_ {
        let ids: &[u32] = self.ids.as_slice();
        let nodes: &[BoxNode] = self.nodes.as_slice();
        let mut cursor = 0usize;
        let mut leaf = 0u32..0;
        core::iter::from_fn(move || {
            while cursor < nodes.len() || !leaf.is_empty() {
                if let Some(i) = leaf.next() {
                    return ids.get(at(i)).copied();
                }
                let node = nodes.get(cursor)?;
                let b = node.bounds;
                if b.min.iter().zip(query.max).any(|(&lo, hi)| lo > hi)
                    || b.max.iter().zip(query.min).any(|(&hi, lo)| hi < lo)
                {
                    cursor = node.span.after(cursor);
                } else {
                    cursor += 1;
                    leaf = node.span.ids();
                }
            }
            None
        })
    }
}

/// Whether `p` is inside the solid: the hits above it on a `+z` ray sum to one exit.
fn inside(view: &MeshView<'_>, triangles: &SpatialIndex<'_>, p: D3) -> Option<bool> {
    let mut count = 0.0f64;
    let [x, y, z] = p;
    let min = narrow(p);
    let [cx, cy, _] = min;
    let column = Aabb { min, max: [cx, cy, f32::MAX] };
    for t in triangles.overlapping(column) {
        let c = view.get_corners(TriId(t))?;
        let [a, b, cc] = c.map(wide);
        let [_, _, nz] = tri_normal(a, b, cc);
        if nz == 0.0 {
            continue;
        }
        if let Some(weights) = footprint([a, b, cc], [x, y]) {
            let [[_, _, az], [_, _, bz], [_, _, cz]] = [a, b, cc];
            if dot(weights, [az, bz, cz]) > z {
                count += if nz > 0.0 { 1.0 } else { -1.0 };
            }
        }
    }
    Some(count > 0.5)
}

/// The points whose hull is the solid's hull in `cell` (module documentation).
fn cell_points<'s>(ctx: &Ctx<'_, '_, '_>, cell: &Aabb, s: Alloc<'s>) -> Result<V<'s, P3>, DecomposeError> {
    let view = &ctx.view;
    let mut out: V<'s, P3> = V::new_in(s);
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
    let within = |p: D3, skip: usize| {
        lo.iter().zip(hi).zip(p).enumerate().all(|(axis, ((&l, h), x))| axis == skip || (l <= x && x <= h))
    };
    for i in ctx.vertices.overlapping(*cell) {
        let p = view.get_position(VertexId(i)).ok_or(DecomposeError::InvalidHull { cell: *cell })?;
        if cell.contains(p) {
            include(p)?;
        }
    }
    for t in ctx.triangles.overlapping(*cell) {
        let c = view.get_corners(TriId(t)).ok_or(DecomposeError::InvalidHull { cell: *cell })?;
        let [a, b, d] = c.map(wide);
        // Edges against the six face planes.
        for (start, end) in [(a, b), (b, d), (d, a)] {
            for (axis, ((&l, h), (x, y))) in lo.iter().zip(hi).zip(start.into_iter().zip(end)).enumerate() {
                for plane in [l, h] {
                    if (x < plane && y > plane) || (x > plane && y < plane) {
                        let f = (plane - x) / (y - x);
                        let mut p = add(start, scale(sub(end, start), f));
                        *slot(&mut p, axis)? = plane;
                        if within(p, axis) {
                            include(narrow(p))?;
                        }
                    }
                }
            }
        }
        // The triangle against the twelve box edges.
        let n = cross(sub(b, a), sub(d, a));
        for [axis, u, v] in [[0, 1, 2], [1, 2, 0], [2, 0, 1]] {
            let normal = item(&n, axis)?;
            if normal == 0.0 {
                continue;
            }
            for cu in [item(&lo, u)?, item(&hi, u)?] {
                for cv in [item(&lo, v)?, item(&hi, v)?] {
                    // The line `x_u = cu, x_v = cv` meets the plane at one `x_axis`.
                    let offset = item(&n, u)? * (cu - item(&a, u)?) + item(&n, v)? * (cv - item(&a, v)?);
                    let x = item(&a, axis)? - offset / normal;
                    if x < item(&lo, axis)? || x > item(&hi, axis)? {
                        continue;
                    }
                    let mut p = [0.0f64; 3];
                    *slot(&mut p, u)? = cu;
                    *slot(&mut p, v)? = cv;
                    *slot(&mut p, axis)? = x;
                    if in_triangle([a, b, d], p) {
                        include(narrow(p))?;
                    }
                }
            }
        }
    }
    let ([x0, y0, z0], [x1, y1, z1]) = (lo, hi);
    for corner in 0..8u32 {
        let p = [
            if corner & 1 == 0 { x0 } else { x1 },
            if corner & 2 == 0 { y0 } else { y1 },
            if corner & 4 == 0 { z0 } else { z1 },
        ];
        if inside(view, &ctx.triangles, p).ok_or(DecomposeError::InvalidHull { cell: *cell })? {
            include(narrow(p))?;
        }
    }
    Ok(out)
}

/// Whether `p`, on the triangle's plane, is inside it (closed).
fn in_triangle(w: [D3; 3], p: D3) -> bool {
    let [a, b, c] = w;
    let n = cross(sub(b, a), sub(c, a));
    [(a, b), (b, c), (c, a)].into_iter().all(|(u, v)| dot(cross(sub(v, u), sub(p, u)), n) >= 0.0)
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
    fn piece<'a>(&self, cell: Aabb, alloc: Alloc<'a>) -> Result<Option<ConvexPiece>, DecomposeError> {
        let points = cell_points(self, &cell, self.scratch)?;
        match convex_hull(points.as_slice(), HullOpts { limits: self.limits, alloc, scratch: self.scratch }) {
            Ok(hull) => {
                let Some(concavity) = hull.checked_volume().and_then(|volume| {
                    self.grid.volume(&cell).map(|inside| volume - inside)
                }) else {
                    hull.drop_with(alloc);
                    return Err(DecomposeError::InvalidHull { cell });
                };
                Ok(Some(ConvexPiece { hull, cell, concavity }))
            }
            Err(HullError::TooFewPoints { .. } | HullError::Degenerate { .. }) => Ok(None),
            Err(error) => Err(DecomposeError::Hull { cell, error }),
        }
    }
}

/// The two halves of `cell` split on `axis` at `fraction`.
fn halves(cell: Aabb, axis: usize, fraction: f64) -> Result<(Aabb, Aabb), DecomposeError> {
    let lo = f64::from(item(&cell.min, axis)?);
    let hi = f64::from(item(&cell.max, axis)?);
    let plane = narrow_f32(lo + (hi - lo) * fraction);
    let (mut a, mut b) = (cell, cell);
    *slot(&mut a.max, axis)? = plane;
    *slot(&mut b.min, axis)? = plane;
    Ok((a, b))
}

pub fn decompose<'a>(mesh: &Verified<'_>, opts: DecomposeOpts<'a, '_>) -> Result<Decomposition, DecomposeError> {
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
    let mut done = crate::vecs::guard(Decomposition { pieces: Vec::new() }, opts.alloc);
    let mut stack = V::new_in(s);
    let root = ctx.piece(whole, opts.alloc)?.ok_or(DecomposeError::InvalidHull { cell: whole })?;
    push(&mut stack, (crate::vecs::guard(root, opts.alloc), 0u32))?;
    // A binary split tree with L pieces visits at most 2L - 1 cells.
    let mut remaining = 2 * u64::from(opts.limits.most_pieces) - 1;
    while let Some((current, depth)) = stack.pop() {
        if remaining == 0 {
            return Err(DecomposeError::NoPieceCapacity);
        }
        remaining -= 1;
        let room = done.pieces.len().checked_add(stack.len()).and_then(|n| n.checked_add(2))
            .is_some_and(|n| n <= at(opts.limits.most_pieces));
        if current.concavity <= allowed || depth >= opts.limits.most_split_depth || !room {
            done.keep(LinearGuard::dismiss(current), opts.alloc)?;
            continue;
        }
        let mut best: Option<(f64, usize, f64)> = None;
        for (axis, (&lo, hi)) in current.cell.min.iter().zip(current.cell.max).enumerate() {
            if lo >= hi {
                continue;
            }
            for fraction in [0.25, 0.5, 0.75] {
                let (a, b) = halves(current.cell, axis, fraction)?;
                if a == current.cell || b == current.cell {
                    continue;
                }
                let mut sum = 0.0;
                let mut pieces = 0;
                for half in [a, b] {
                    if let Some(p) = ctx.piece(half, s)? {
                        pieces += 1;
                        sum += p.concavity;
                        p.drop_with(s);
                    }
                }
                if pieces == 2 && best.map_or(true, |(b_sum, _, _)| sum < b_sum) {
                    best = Some((sum, axis, fraction));
                }
            }
        }
        let Some((_, axis, fraction)) = best else {
            done.keep(LinearGuard::dismiss(current), opts.alloc)?;
            continue;
        };
        let (a, b) = halves(current.cell, axis, fraction)?;
        // The second half is pushed first, so the first is split first.
        for half in [b, a] {
            let p = ctx.piece(half, opts.alloc)?.ok_or(DecomposeError::InvalidHull { cell: half })?;
            push(&mut stack, (crate::vecs::guard(p, opts.alloc), depth + 1))?;
        }
    }
    Ok(LinearGuard::dismiss(done))
}
