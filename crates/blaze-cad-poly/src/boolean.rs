//! BVH-localized mesh-arrangement CSG booleans ([`union`], [`difference`], [`intersection`]).
//!
//! Pipeline:
//! 1. Triangulate both input [`PolyMesh`] operands in `f64` preserving [`FaceMeta`].
//! 2. Build flat deterministic binary AABB-BVHs iteratively (zero recursion).
//! 3. Broadphase partition into `A_far`/`B_far` (fast path) and `A_hit`/`B_hit` (local plane-clipping).
//! 4. BVH signed ray crossings for closed-solid winding + coplanar classification.
//! 5. Deterministic BVH vertex welding, degenerate/duplicate/twin flap cleanup, and
//!    BVH-accelerated iterative T-junction edge splitting to guarantee watertight manifold output.

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::abs;
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, AllocFailure, DropWith};

use crate::PolyError;
use crate::mesh::{FaceMeta, FaceTag, OpId, PolyMesh, dsu_find};
use crate::vec3::{
    add, cross, dist_sq, dot, is_finite_p3, item, len, len_sq, lerp, plus_zero_p3, push_cap, scale, sub, total_cmp_p3, u32_len,
    triangulate_face_3d, unit,
};

const PLANE_EPS: f64 = 1e-8;
const COPLANAR_COS: f64 = 1.0 - 1e-8;
const AREA_EPS_SQ: f64 = 1e-20;
const WELD_EPS: f64 = 1e-8;
const TJUNC_EPS: f64 = 1e-7;
const MAX_TJUNC_PASSES: usize = 32;
const BVH_LEAF_SIZE: usize = 4;
// Each retained triangle also needs three weld points and their BVH nodes.
const MAX_CSG_TRIS: usize = 1 << 20;
const MAX_CUT_PLANES: usize = 4096;
const MAX_CLIP_POINTS: usize = 1 << 18;

/// CSG boolean operation kind.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BoolOp {
    Union,
    Difference,
    Intersection,
}

#[derive(Clone, Copy)]
struct WorkTri {
    p: [[f64; 3]; 3],
    normal: [f64; 3],
    aabb_min: [f64; 3],
    aabb_max: [f64; 3],
    meta: FaceMeta,
}

#[derive(Clone, Copy)]
struct BvhNode {
    min: [f64; 3],
    max: [f64; 3],
    left_or_start: u32,
    count_or_right: u32,
    is_leaf: bool,
}

#[blaze::linear]
struct Bvh {
    nodes: CompactVec<BvhNode>,
    indices: CompactVec<u32>,
}

impl<'a> DropWith<Alloc<'a>> for Bvh {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.nodes.drop_with(alloc);
        self.indices.drop_with(alloc);
    }
}

impl Bvh {
    fn root_aabb(&self) -> Option<([f64; 3], [f64; 3])> {
        self.nodes.as_slice().first().map(|node| (node.min, node.max))
    }

    /// Appends candidate item indices from leaves intersecting the query box.
    fn query_aabb(
        &self,
        qmin: [f64; 3],
        qmax: [f64; 3],
        out: &mut CompactVec<u32>,
        alloc: Alloc<'_>,
    ) -> Result<(), PolyError> {
        if self.nodes.is_empty() {
            return Ok(());
        }
        with alloc = alloc {
            // Median splits halve a u32 count (rounded up). DFS retains at most
            // one sibling per level plus the current node, even on an arena.
            let mut stack = [0u32; 33];
            let mut depth = 1usize;
            // Each node is visited at most once, even for a full-box query.
            for _ in 0..self.nodes.len() {
                if depth == 0 {
                    break;
                }
                depth -= 1;
                let id = *stack.get(depth).ok_or(PolyError::InvalidParameter)?;
                let node = self.nodes.as_slice().get(idx(id)).ok_or(PolyError::InvalidParameter)?;
                if !aabb_overlaps(node.min, node.max, qmin, qmax) {
                    continue;
                }
                if node.is_leaf {
                    let start = idx(node.left_or_start);
                    let end = start.checked_add(idx(node.count_or_right)).ok_or(PolyError::InvalidParameter)?;
                    let leaf = self.indices.as_slice().get(start..end).ok_or(PolyError::InvalidParameter)?;
                    for &item in leaf {
                        push_cap(out, item)?;
                    }
                } else {
                    let Some([left, right, ..]) = stack.get_mut(depth..) else {
                        return Err(PolyError::InvalidParameter);
                    };
                    *left = node.left_or_start;
                    *right = node.count_or_right;
                    depth = depth.checked_add(2).ok_or(PolyError::InvalidParameter)?;
                }
            }
            if depth != 0 {
                return Err(PolyError::InvalidParameter);
            }
        }
        Ok(())
    }
}

#[inline]
fn aabb_overlaps(amin: [f64; 3], amax: [f64; 3], bmin: [f64; 3], bmax: [f64; 3]) -> bool {
    amin.iter().zip(bmax).all(|(&lo, hi)| lo <= hi) && bmin.iter().zip(amax).all(|(&lo, hi)| lo <= hi)
}

#[inline]
fn tri_aabb(p: [[f64; 3]; 3]) -> ([f64; 3], [f64; 3]) {
    let [first, second, third] = p;
    let mut lo = first;
    let mut hi = first;
    for point in [second, third] {
        for ((min, max), x) in lo.iter_mut().zip(&mut hi).zip(point) {
            if x < *min {
                *min = x;
            }
            if x > *max {
                *max = x;
            }
        }
    }
    (lo, hi)
}

#[inline]
fn expand_aabb(lo: [f64; 3], hi: [f64; 3], eps: f64) -> ([f64; 3], [f64; 3]) {
    (lo.map(|x| x - eps), hi.map(|x| x + eps))
}

/// Builds a flat deterministic binary AABB-BVH over precomputed bounds or points.
fn build_bvh<T>(
    items: &[T],
    bounds: impl Fn(&T) -> Option<([f64; 3], [f64; 3])>,
    alloc: Alloc<'_>,
) -> Result<Bvh, PolyError> {
    let n = items.len();
    // The largest build is over one point per retained triangle corner.
    if n > 3 * MAX_CSG_TRIS {
        return Err(PolyError::InvalidParameter);
    }
    with alloc = alloc {
        let mut indices: CompactVec<u32> = CompactVec::try_with_capacity(n)?;
        // A split has at least five items, so each child gets at least two.
        // With L leaves we have 2L - 1 <= n nodes, including the singleton case.
        let mut nodes: CompactVec<BvhNode> = match CompactVec::try_with_capacity(n) {
            Ok(v) => v,
            Err(e) => {
                indices.free();
                return Err(PolyError::Alloc(e));
            }
        };
        let mut work: CompactVec<(u32, usize, usize)> = CompactVec::new();
        let built = (|| -> Result<(), PolyError> {
            if n == 0 {
                return Ok(());
            }
            // At most one pending sibling per median split, plus the current node.
            work.try_reserve_exact(33)?;
            for i in 0..n {
                push_cap(&mut indices, u32_len(i))?;
            }
            let placeholder = BvhNode {
                min: [0.0; 3],
                max: [0.0; 3],
                left_or_start: 0,
                count_or_right: 0,
                is_leaf: true,
            };
            push_cap(&mut nodes, placeholder)?;
            push_cap(&mut work, (0, 0, n))?;
            let item_bounds = |id| items.get(idx(id)).and_then(&bounds);
            for _ in 0..n {
                let Some((node_idx, start, end)) = work.pop() else {
                    return Ok(());
                };
                let range = indices.as_mut_slice().get_mut(start..end).ok_or(PolyError::InvalidParameter)?;
                let count = range.len();
                let mut bmin = [f64::INFINITY; 3];
                let mut bmax = [f64::NEG_INFINITY; 3];
                for &id in range.iter() {
                    let (lo, hi) = item_bounds(id).ok_or(PolyError::InvalidVertexIndex)?;
                    for (min, x) in bmin.iter_mut().zip(lo) {
                        if x < *min {
                            *min = x;
                        }
                    }
                    for (max, x) in bmax.iter_mut().zip(hi) {
                        if x > *max {
                            *max = x;
                        }
                    }
                }

                if count <= BVH_LEAF_SIZE {
                    // Visit leaf items in index order regardless of the split axis.
                    range.sort_unstable();
                    *nodes.as_mut_slice().get_mut(idx(node_idx)).ok_or(PolyError::InvalidParameter)? = BvhNode {
                        min: bmin,
                        max: bmax,
                        left_or_start: u32_len(start),
                        count_or_right: u32_len(count),
                        is_leaf: true,
                    };
                    continue;
                }

                // Pick longest axis for deterministic median split.
                let [ex, ey, ez] = sub(bmax, bmin);
                let axis = if ex >= ey && ex >= ez {
                    0usize
                } else if ey >= ez {
                    1usize
                } else {
                    2usize
                };

                let center = |id| {
                    let (lo, hi) = item_bounds(id)?;
                    Some((*lo.get(axis)? + *hi.get(axis)?) * 0.5)
                };
                range.sort_unstable_by(|&a, &b| {
                    // Every item was checked in the bounds pass above.
                    let (Some(ca), Some(cb)) = (center(a), center(b)) else {
                        return a.cmp(&b);
                    };
                    ca.total_cmp(&cb).then_with(|| a.cmp(&b))
                });

                let mid = start.checked_add(count / 2).ok_or(PolyError::InvalidParameter)?;
                let left_idx = u32_len(nodes.len());
                push_cap(&mut nodes, placeholder)?;
                let right_idx = u32_len(nodes.len());
                push_cap(&mut nodes, placeholder)?;
                *nodes.as_mut_slice().get_mut(idx(node_idx)).ok_or(PolyError::InvalidParameter)? = BvhNode {
                    min: bmin,
                    max: bmax,
                    left_or_start: left_idx,
                    count_or_right: right_idx,
                    is_leaf: false,
                };
                push_cap(&mut work, (right_idx, mid, end))?;
                push_cap(&mut work, (left_idx, start, mid))?;
            }
            if !work.is_empty() {
                return Err(PolyError::InvalidParameter);
            }
            Ok(())
        })();
        work.free();
        if let Err(e) = built {
            nodes.free();
            indices.free();
            return Err(e);
        }
        Ok(Bvh { nodes, indices })
    }
}

/// Triangulates a [`PolyMesh`] into `WorkTri` records (preserving metadata).
fn extract_work_tris(mesh: &PolyMesh, default_tag: FaceTag, alloc: Alloc<'_>) -> Result<CompactVec<WorkTri>, PolyError> {
    let fc = mesh.face_count();
    if idx(fc) > MAX_CSG_TRIS || mesh.vertices().len() > 3 * MAX_CSG_TRIS {
        return Err(PolyError::InvalidParameter);
    }
    // Bound both the adjacency scratch in check_solid and the triangulated output.
    let mut triangle_count = 0usize;
    for f in 0..fc {
        let count = mesh.face_vertices(f).len().saturating_sub(2);
        triangle_count = triangle_count.checked_add(count).ok_or(PolyError::InvalidParameter)?;
        if triangle_count > MAX_CSG_TRIS {
            return Err(PolyError::InvalidParameter);
        }
    }
    // A squared area is fourth order in length. Reserve headroom even for
    // polygon area vectors accumulated over up to u32::MAX edges before squaring.
    for &p in mesh.vertices() {
        if !is_finite_p3(p) {
            return Err(PolyError::NonFiniteCoordinate);
        }
        if p.iter().any(|&x| abs(x) > 1e70) {
            return Err(PolyError::InvalidParameter);
        }
    }
    check_solid(mesh, alloc)?;
    with alloc = alloc {
        let mut out: CompactVec<WorkTri> = CompactVec::try_with_capacity(triangle_count)?;
        let mut f_tris: CompactVec<[u32; 3]> = CompactVec::new();
        let mut f = 0u32;
        while f < fc {
            f_tris.clear();
            if let Err(e) = triangulate_face_3d(mesh.vertices(), mesh.face_vertices(f), &mut f_tris, alloc) {
                f_tris.free();
                out.free();
                return Err(e);
            }
            let Some(mut meta) = mesh.face_metas().get(idx(f)).copied() else {
                f_tris.free();
                out.free();
                return Err(PolyError::InvalidParameter);
            };
            if meta.tag == FaceTag::NONE {
                meta.tag = default_tag;
            }
            for &t in f_tris.as_slice() {
                let p = match mesh.triangle_points(t) {
                    Ok(points) => points,
                    Err(err) => {
                        f_tris.free();
                        out.free();
                        return Err(err);
                    }
                };
                let [a, b, c] = p;
                let nvec = cross(sub(b, a), sub(c, a));
                let nrm = match unit(nvec) {
                    Some(n) if len_sq(nvec) > AREA_EPS_SQ => n,
                    Some(_) | None => {
                        f_tris.free();
                        out.free();
                        return Err(PolyError::DegenerateFace);
                    }
                };
                let (aabb_min, aabb_max) = tri_aabb(p);
                let wt = WorkTri {
                    p,
                    normal: nrm,
                    aabb_min,
                    aabb_max,
                    meta,
                };
                if let Err(e) = push_cap(&mut out, wt) {
                    f_tris.free();
                    out.free();
                    return Err(PolyError::Alloc(e));
                }
            }
            f += 1;
        }
        f_tris.free();
        Ok(out)
    }
}

/// Splits a convex 3D polygon `poly` against plane `(plane_p, plane_n)` into its negative side
/// (`dot(x - plane_p, plane_n) <= 0`) and positive side (`>= 0`). Returns `(has_neg, has_pos)`.
fn split_convex_polygon_by_plane(
    poly: &[[f64; 3]],
    plane_p: [f64; 3],
    plane_n: [f64; 3],
    neg_out: &mut CompactVec<[f64; 3]>,
    pos_out: &mut CompactVec<[f64; 3]>,
    alloc: Alloc<'_>,
) -> Result<(bool, bool), AllocFailure> {
    neg_out.clear();
    pos_out.clear();
    let n = poly.len();
    if n < 3 {
        return Ok((false, false));
    }

    let mut any_neg = false;
    let mut any_pos = false;
    for &point in poly {
        let d = dot(sub(point, plane_p), plane_n);
        if d < -PLANE_EPS {
            any_neg = true;
        } else if d > PLANE_EPS {
            any_pos = true;
        }
    }

    with alloc = alloc {
        if !any_neg || !any_pos {
            // No straddle: entire polygon stays intact on one side.
            if any_neg {
                for &pt in poly {
                    push_cap(neg_out, pt)?;
                }
                return Ok((true, false));
            }
            if any_pos {
                for &pt in poly {
                    push_cap(pos_out, pt)?;
                }
                return Ok((false, true));
            }
            // Coplanar: emit on negative side untouched.
            for &pt in poly {
                push_cap(neg_out, pt)?;
            }
            return Ok((true, false));
        }

        for (&a, &b) in poly.iter().zip(poly.iter().cycle().skip(1)) {
            let da = dot(sub(a, plane_p), plane_n);
            let db = dot(sub(b, plane_p), plane_n);

            if da <= PLANE_EPS {
                push_unique_p3(neg_out, a, alloc)?;
            }
            if da >= -PLANE_EPS {
                push_unique_p3(pos_out, a, alloc)?;
            }
            if (da < -PLANE_EPS && db > PLANE_EPS) || (da > PLANE_EPS && db < -PLANE_EPS) {
                let t = da / (da - db);
                let hit = plus_zero_p3(lerp(a, b, t));
                push_unique_p3(neg_out, hit, alloc)?;
                push_unique_p3(pos_out, hit, alloc)?;
            }
        }
    }

    for side in [&mut *neg_out, &mut *pos_out] {
        if let [first, .., last] = side.as_slice() {
            if dist_sq(*first, *last) <= 1e-18 {
                let _ = side.pop();
            }
        }
    }
    Ok((neg_out.len() >= 3, pos_out.len() >= 3))
}

fn push_unique_p3(v: &mut CompactVec<[f64; 3]>, p: [f64; 3], alloc: Alloc<'_>) -> Result<(), AllocFailure> {
    if v.as_slice().last().is_some_and(|&last| dist_sq(last, p) <= 1e-18) {
        return Ok(());
    }
    with alloc = alloc {
        push_cap(v, p)
    }
}

/// Splits triangle `tri` by the supporting planes (and edge planes for coplanar overlaps) of all
/// candidate cutter triangles referenced by `candidates`, appending the resulting
/// non-degenerate sub-triangles into `out_subtris`.
fn split_tri_against_cutters(
    tri: WorkTri,
    other_tris: &[WorkTri],
    candidates: &[u32],
    out_subtris: &mut CompactVec<([[f64; 3]; 3], FaceMeta)>,
    alloc: Alloc<'_>,
) -> Result<(), PolyError> {
    with alloc = alloc {
        if candidates.is_empty() {
            push_cap(out_subtris, (tri.p, tri.meta))?;
            return Ok(());
        }

        // Flat polygon list storage: `polys_pts` + `polys_ends`.
        let mut cur_pts: CompactVec<[f64; 3]> = CompactVec::try_with_capacity(32)?;
        let mut cur_ends: CompactVec<u32> = match CompactVec::try_with_capacity(8) {
            Ok(v) => v,
            Err(e) => {
                cur_pts.free();
                return Err(PolyError::Alloc(e));
            }
        };
        let [a, b, c] = tri.p;
        if let Err(e) = push_cap(&mut cur_pts, a)
            .and_then(|()| push_cap(&mut cur_pts, b))
            .and_then(|()| push_cap(&mut cur_pts, c))
            .and_then(|()| push_cap(&mut cur_ends, 3u32))
        {
            cur_ends.free();
            cur_pts.free();
            return Err(PolyError::Alloc(e));
        }

        let mut next_pts: CompactVec<[f64; 3]> = CompactVec::new();
        let mut next_ends: CompactVec<u32> = CompactVec::new();
        let mut neg_buf: CompactVec<[f64; 3]> = CompactVec::new();
        let mut pos_buf: CompactVec<[f64; 3]> = CompactVec::new();

        // Collect unique cutting planes `(origin, normal)` from overlapping candidates.
        let mut planes: CompactVec<([f64; 3], [f64; 3])> = CompactVec::new();
        let mut err_opt: Option<PolyError> = None;

        for &ci in candidates {
            let Some(&u) = other_tris.get(idx(ci)) else {
                err_opt = Some(PolyError::InvalidVertexIndex);
                break;
            };
            let [u0, u1, u2] = u.p;
            // The BVH returns entire leaves. Irrelevant *infinite* supporting
            // planes can otherwise split the source even for disjoint boxes.
            let (lo, hi) = expand_aabb(u.aabb_min, u.aabb_max, PLANE_EPS);
            if !aabb_overlaps(tri.aabb_min, tri.aabb_max, lo, hi) {
                continue;
            }
            let cos_n = abs(dot(tri.normal, u.normal));

            if cos_n >= COPLANAR_COS && on_plane(tri.p, u) && on_plane(u.p, tri) {
                // Coplanar overlap: add `u`'s 3 inward edge planes so coplanar faces are split cleanly.
                for (a, b) in [(u0, u1), (u1, u2), (u2, u0)] {
                    if let Some(en) = unit(cross(u.normal, sub(b, a))) {
                        if let Err(e) = push_unique_plane(&mut planes, tri.p, a, en, alloc) {
                            err_opt = Some(e);
                            break;
                        }
                    }
                }
            } else {
                // Non-coplanar: only cut if `u` actually touches or straddles `tri`'s plane.
                let [d0, d1, d2] = u.p.map(|point| dot(sub(point, a), tri.normal));
                let all_pos = d0 > PLANE_EPS && d1 > PLANE_EPS && d2 > PLANE_EPS;
                let all_neg = d0 < -PLANE_EPS && d1 < -PLANE_EPS && d2 < -PLANE_EPS;
                if !all_pos && !all_neg {
                    if let Err(e) = push_unique_plane(&mut planes, tri.p, u0, u.normal, alloc) {
                        err_opt = Some(e);
                    }
                }
            }
            if err_opt.is_some() {
                break;
            }
        }

        // Apply each unique cutting plane to all active convex sub-polygons.
        if err_opt.is_none() {
            for &(pl_p, pl_n) in planes.as_slice() {
                next_pts.clear();
                next_ends.clear();
                let mut start = 0;
                for &end in cur_ends.as_slice() {
                    let Some(poly) = cur_pts.as_slice().get(start..idx(end)) else {
                        err_opt = Some(PolyError::InvalidParameter);
                        break;
                    };
                    start = idx(end);
                    let (has_neg, has_pos) =
                        match split_convex_polygon_by_plane(poly, pl_p, pl_n, &mut neg_buf, &mut pos_buf, alloc) {
                            Ok(r) => r,
                            Err(err) => {
                                err_opt = Some(PolyError::Alloc(err));
                                break;
                            }
                        };
                    let size = next_pts.len().checked_add(neg_buf.len())
                        .and_then(|n| n.checked_add(pos_buf.len()));
                    if size.is_none_or(|n| n > MAX_CLIP_POINTS) {
                        err_opt = Some(PolyError::InvalidParameter);
                        break;
                    }
                    if has_neg {
                        for &pt in neg_buf.as_slice() {
                            if let Err(err) = push_cap(&mut next_pts, pt) {
                                err_opt = Some(PolyError::Alloc(err));
                                break;
                            }
                        }
                        if err_opt.is_none() {
                            if let Err(err) = push_cap(&mut next_ends, u32_len(next_pts.len())) {
                                err_opt = Some(PolyError::Alloc(err));
                            }
                        }
                    }
                    if err_opt.is_none() && has_pos {
                        for &pt in pos_buf.as_slice() {
                            if let Err(err) = push_cap(&mut next_pts, pt) {
                                err_opt = Some(PolyError::Alloc(err));
                                break;
                            }
                        }
                        if err_opt.is_none() {
                            if let Err(err) = push_cap(&mut next_ends, u32_len(next_pts.len())) {
                                err_opt = Some(PolyError::Alloc(err));
                            }
                        }
                    }
                    if err_opt.is_some() {
                        break;
                    }
                }
                if err_opt.is_some() {
                    break;
                }
                blaze_own::swap_linear(&mut cur_pts, &mut next_pts);
                blaze_own::swap_linear(&mut cur_ends, &mut next_ends);
            }
        }

        // Fan-triangulate every resulting convex sub-polygon.
        if err_opt.is_none() {
            let mut start = 0;
            for &end in cur_ends.as_slice() {
                let Some((&p0, rest)) = cur_pts.as_slice().get(start..idx(end)).and_then(|poly| poly.split_first()) else {
                    err_opt = Some(PolyError::InvalidParameter);
                    break;
                };
                start = idx(end);
                for (&p1, &p2) in rest.iter().zip(rest.iter().skip(1)) {
                    let nv = cross(sub(p1, p0), sub(p2, p0));
                    if len_sq(nv) > AREA_EPS_SQ {
                        if let Err(err) = push_cap(out_subtris, ([p0, p1, p2], tri.meta)) {
                            err_opt = Some(PolyError::Alloc(err));
                            break;
                        }
                    }
                }
                if err_opt.is_some() {
                    break;
                }
            }
        }

        planes.free();
        pos_buf.free();
        neg_buf.free();
        next_ends.free();
        next_pts.free();
        cur_ends.free();
        cur_pts.free();

        match err_opt {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
}

fn push_unique_plane(
    planes: &mut CompactVec<([f64; 3], [f64; 3])>,
    source: [[f64; 3]; 3],
    origin: [f64; 3],
    normal: [f64; 3],
    alloc: Alloc<'_>,
) -> Result<(), PolyError> {
    // Subsequent pieces are convex subsets of the original triangle. A plane
    // that doesn't separate its vertices cannot split any of those pieces.
    let distances = source.map(|p| dot(sub(p, origin), normal));
    if !distances.iter().any(|&d| d < -PLANE_EPS) || !distances.iter().any(|&d| d > PLANE_EPS) {
        return Ok(());
    }
    for &(op, on) in planes.as_slice() {
        // Signed distance is affine. Agreement on all three vertices bounds
        // the difference over the whole triangle, even for planes sharing a pivot.
        let cos = dot(on, normal);
        let sign = if cos < 0.0 { -1.0 } else { 1.0 };
        if abs(cos) >= COPLANAR_COS
            && source.iter().zip(distances).all(|(&p, d)| abs(dot(sub(p, op), on) - sign * d) <= PLANE_EPS)
        {
            return Ok(());
        }
    }
    if planes.len() >= MAX_CUT_PLANES {
        return Err(PolyError::InvalidParameter);
    }
    with alloc = alloc {
        push_cap(planes, (origin, normal))?;
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TriClass {
    Outside,
    Inside,
    CoplanarSame,
    CoplanarOpposite,
}

fn on_plane(points: [[f64; 3]; 3], u: WorkTri) -> bool {
    let [origin, ..] = u.p;
    points.iter().all(|&p| abs(dot(sub(p, origin), u.normal)) <= PLANE_EPS)
}

/// Signed edge distances avoid cancellation in the Gram determinant for thin faces.
fn point_on_triangle(p: [f64; 3], u: WorkTri) -> bool {
    let [a, b, c] = u.p;
    for (from, to) in [(a, b), (b, c), (c, a)] {
        let edge = sub(to, from);
        if dot(cross(edge, sub(p, from)), u.normal) < -PLANE_EPS * len(edge) {
            return false;
        }
    }
    true
}

/// Signed intersection of the +X ray with a YZ-projected triangle. Orient the
/// projection CCW and include just one direction of each shared edge (top-left
/// rule). Reversing an edge negates the same two products, including at a seam.
fn crossing(p: [f64; 3], tri: WorkTri) -> i64 {
    let [nx, ..] = tri.normal;
    if nx == 0.0 {
        return 0;
    }
    let [a, b, c] = tri.p;
    let ([a, b, c], sign) = if nx > 0.0 { ([a, b, c], 1) } else { ([a, c, b], -1) };
    let [px, py, pz] = p;
    let mut weighted_x = 0.0;
    for ([_, uy, uz], [_, vy, vz], [wx, ..]) in [(a, b, c), (b, c, a), (c, a, b)] {
        let weight = (uy - py) * (vz - pz) - (uz - pz) * (vy - py);
        if weight < 0.0 || (weight == 0.0 && (uz > vz || (uz == vz && uy >= vy))) {
            return 0;
        }
        weighted_x += weight * (wx - px);
    }
    if weighted_x > 0.0 { sign } else { 0 }
}

/// Classifies triangle `tri_p` against a closed solid via BVH point and ray queries.
fn classify_triangle(
    tri_p: [[f64; 3]; 3],
    tri_n: [f64; 3],
    other_tris: &[WorkTri],
    other_bvh: &Bvh,
    query_buf: &mut CompactVec<u32>,
    alloc: Alloc<'_>,
) -> Result<TriClass, PolyError> {
    let [p0, p1, p2] = tri_p;
    let c = scale(add(add(p0, p1), p2), 1.0 / 3.0);

    // Fast AABB outside rejection (`A_far` / `B_far` fast path!).
    if let Some((rmin, rmax)) = other_bvh.root_aabb() {
        let (emin, emax) = expand_aabb(rmin, rmax, 1e-6);
        if !aabb_overlaps(c, c, emin, emax) {
            return Ok(TriClass::Outside);
        }
    } else {
        return Ok(TriClass::Outside);
    }

    // Check coplanar contact via BVH point query around centroid `c`.
    query_buf.clear();
    let (qmin, qmax) = expand_aabb(c, c, 1e-6);
    other_bvh.query_aabb(qmin, qmax, query_buf, alloc)?;
    for &oi in query_buf.as_slice() {
        let u = item(other_tris, idx(oi))?;
        if abs(dot(tri_n, u.normal)) >= COPLANAR_COS && on_plane(tri_p, u) && point_on_triangle(c, u) {
            return if dot(tri_n, u.normal) > 0.0 {
                Ok(TriClass::CoplanarSame)
            } else {
                Ok(TriClass::CoplanarOpposite)
            };
        }
    }

    // For a closed oriented surface each exit adds one and each entry
    // subtracts one. Only triangles intersecting this half-line contribute.
    query_buf.clear();
    let [_, y, z] = c;
    other_bvh.query_aabb(c, [f64::MAX, y, z], query_buf, alloc)?;
    let mut winding = 0i64;
    for &oi in query_buf.as_slice() {
        winding = winding.checked_add(crossing(c, item(other_tris, idx(oi))?))
            .ok_or(PolyError::InvalidParameter)?;
    }
    if winding > 0 {
        Ok(TriClass::Inside)
    } else {
        Ok(TriClass::Outside)
    }
}

/// Rotate triangle vertex indices to start at the minimum vertex index, preserving orientation.
#[inline]
fn canonical_tri(t: [u32; 3]) -> [u32; 3] {
    let [a, b, c] = t;
    if a <= b && a <= c {
        t
    } else if b <= a && b <= c {
        [b, c, a]
    } else {
        [c, a, b]
    }
}

fn triangle_items<T: Copy>(slice: &[T], [a, b, c]: [u32; 3]) -> Result<[T; 3], PolyError> {
    Ok([item(slice, idx(a))?, item(slice, idx(b))?, item(slice, idx(c))?])
}

/// Welds vertices within `WELD_EPS` via deterministic spatial queries, removes
/// degenerate/duplicate/opposite-twin triangles, resolves all T-junctions iteratively via BVH,
/// compacts unused vertices, and builds the final watertight [`PolyMesh`].
fn assemble_watertight_mesh(
    raw_tris: &[([[f64; 3]; 3], FaceMeta)],
    next_lineage: u64,
    next_op: u32,
    op: OpId,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    let n_raw = raw_tris.len();
    if n_raw == 0 {
        let mut empty = PolyMesh::new();
        empty.set_counters(next_lineage, next_op);
        return Ok(empty);
    }

    with alloc = scratch {
        if n_raw > MAX_CSG_TRIS {
            return Err(PolyError::InvalidParameter);
        }
        let mut corner_pts = CompactVec::new();
        let mut order = CompactVec::new();
        let mut parent = CompactVec::new();
        let mut root_to_vid = CompactVec::new();
        let mut welded_pts = CompactVec::new();
        let mut tris: CompactVec<([u32; 3], FaceMeta)> = CompactVec::new();
        let welded = (|| -> Result<(), PolyError> {
            let n_corners = n_raw.checked_mul(3).ok_or(PolyError::InvalidParameter)?;
            corner_pts.try_reserve_exact(n_corners)?;
            order.try_reserve_exact(n_corners)?;
            parent.try_reserve_exact(n_corners)?;
            for &(tri, _) in raw_tris {
                for point in tri {
                    let ci = u32_len(corner_pts.len());
                    push_cap(&mut corner_pts, plus_zero_p3(point))?;
                    push_cap(&mut order, ci)?;
                    push_cap(&mut parent, ci)?;
                }
            }

            // Deterministic total order by (x, y, z, corner_id).
            let point = |id| item(corner_pts.as_slice(), idx(id));
            order.sort_unstable_by(|&a, &b| {
                let (Ok(pa), Ok(pb)) = (point(a), point(b)) else {
                    return a.cmp(&b);
                };
                total_cmp_p3(pa, pb).then_with(|| a.cmp(&b))
            });

            // Collapse identical corners before querying.
            let mut unique = 0usize;
            let mut previous = None;
            for i in 0..n_corners {
                let a = item(order.as_slice(), i)?;
                let pa = point(a)?;
                if let Some((b, pb)) = previous {
                    if pa == pb {
                        *parent.as_mut_slice().get_mut(idx(a)).ok_or(PolyError::InvalidVertexIndex)? = b;
                        continue;
                    }
                }
                *order.as_mut_slice().get_mut(unique).ok_or(PolyError::InvalidVertexIndex)? = a;
                previous = Some((a, pa));
                unique = unique.checked_add(1).ok_or(PolyError::InvalidParameter)?;
            }
            order.truncate(unique);
            let bvh = build_bvh(
                order.as_slice(),
                |&a| corner_pts.as_slice().get(idx(a)).map(|&p| (p, p)),
                scratch,
            )?;
            let mut neighbors = CompactVec::new();
            let joined = (|| -> Result<(), PolyError> {
                for (i, &a) in order.as_slice().iter().enumerate() {
                    let pa = point(a)?;
                    neighbors.clear();
                    let (lo, hi) = expand_aabb(pa, pa, WELD_EPS);
                    bvh.query_aabb(lo, hi, &mut neighbors, scratch)?;
                    for &j in neighbors.as_slice() {
                        let b = item(order.as_slice(), idx(j))?;
                        if idx(j) > i && dist_sq(pa, point(b)?) <= WELD_EPS * WELD_EPS {
                            let ra = dsu_find(parent.as_mut_slice(), a)?;
                            let rb = dsu_find(parent.as_mut_slice(), b)?;
                            if ra != rb {
                                // Canonical root is the lexicographically least position.
                                let cmp = total_cmp_p3(point(ra)?, point(rb)?).then_with(|| ra.cmp(&rb));
                                let (root, child) = if cmp.is_lt() { (ra, rb) } else { (rb, ra) };
                                *parent.as_mut_slice().get_mut(idx(child)).ok_or(PolyError::InvalidVertexIndex)? = root;
                            }
                        }
                    }
                }
                Ok(())
            })();
            neighbors.free();
            bvh.drop_with(scratch);
            joined?;

            // Assign compact welded vertex IDs in deterministic position order.
            root_to_vid.try_reserve_exact(n_corners)?;
            for _ in 0..n_corners {
                push_cap(&mut root_to_vid, u32::MAX)?;
            }
            for &c in order.as_slice() {
                let r = dsu_find(parent.as_mut_slice(), c)?;
                let id = root_to_vid.as_mut_slice().get_mut(idx(r)).ok_or(PolyError::InvalidVertexIndex)?;
                if *id == u32::MAX {
                    *id = u32_len(welded_pts.len());
                    push_cap(&mut welded_pts, point(r)?)?;
                }
            }

            tris.try_reserve_exact(n_raw)?;
            for (ti, &(_, mut meta)) in raw_tris.iter().enumerate() {
                let mut vertex = |i: usize| {
                    let corner = ti.checked_mul(3).and_then(|base| base.checked_add(i))
                        .ok_or(PolyError::InvalidVertexIndex)?;
                    let r = dsu_find(parent.as_mut_slice(), u32_len(corner))?;
                    item(root_to_vid.as_slice(), idx(r))
                };
                let t = [vertex(0)?, vertex(1)?, vertex(2)?];
                let [a, b, c] = t;
                if a != b && b != c && a != c {
                    let [p0, p1, p2] = triangle_items(welded_pts.as_slice(), t)?;
                    if len_sq(cross(sub(p1, p0), sub(p2, p0))) > AREA_EPS_SQ {
                        meta.op = op;
                        push_cap(&mut tris, (canonical_tri(t), meta))?;
                    }
                }
            }
            Ok(())
        })();
        root_to_vid.free();
        parent.free();
        order.free();
        corner_pts.free();

        let mut out = PolyMesh::new();
        out.set_counters(next_lineage, next_op);
        let mut remap = CompactVec::new();
        let assembled = (|| -> Result<(), PolyError> {
            welded?;
            dedup_and_drop_twins(&mut tris, scratch)?;
            let mut pass = 0;
            while pass < MAX_TJUNC_PASSES {
                if resolve_tjunctions_pass(welded_pts.as_slice(), &mut tris, scratch)? == 0 {
                    break;
                }
                dedup_and_drop_twins(&mut tris, scratch)?;
                pass += 1;
            }
            if pass == MAX_TJUNC_PASSES {
                return Err(PolyError::NonManifoldEdge);
            }

            // Compact unused vertices and build the final mesh.
            remap.try_reserve_exact(welded_pts.len())?;
            for _ in 0..welded_pts.len() {
                push_cap(&mut remap, u32::MAX)?;
            }
            for &(tri, _) in tris.as_slice() {
                for id in tri {
                    *remap.as_mut_slice().get_mut(idx(id)).ok_or(PolyError::InvalidVertexIndex)? = 0;
                }
            }
            for (id, &p) in remap.as_mut_slice().iter_mut().zip(welded_pts.as_slice()) {
                if *id == 0 {
                    *id = out.add_vertex(p, alloc)?;
                }
            }
            for &(tri, meta) in tris.as_slice() {
                let mapped = triangle_items(remap.as_slice(), tri)?;
                out.add_face(&mapped, meta, alloc)?;
            }
            Ok(())
        })();
        remap.free();
        tris.free();
        welded_pts.free();
        if let Err(e) = assembled.and_then(|()| check_solid(&out, scratch)) {
            out.drop_with(alloc);
            return Err(e);
        }
        Ok(out)
    }
}

/// Removes duplicate oriented triangles and opposite-twin pairs from `tris`.
fn dedup_and_drop_twins(tris: &mut CompactVec<([u32; 3], FaceMeta)>, scratch: Alloc<'_>) -> Result<(), PolyError> {
    if tris.is_empty() {
        return Ok(());
    }
    // Independent operands can reuse lineage IDs. Break ties on the remaining
    // metadata so the retained face never depends on the unstable sort order.
    tris.sort_unstable_by_key(|(vertices, meta)| (*vertices, meta.lineage, meta.tag, meta.op, meta.mat));
    // Dedup exact same `(v0, v1, v2)` in place.
    let mut previous = None;
    tris.retain_mut(|(vertices, _)| previous.replace(*vertices) != Some(*vertices));

    // After deduplication there can be at most two orientations per vertex set.
    let n = tris.len();
    with alloc = scratch {
        let mut keys = CompactVec::new();
        let mut keep = CompactVec::new();
        let result = (|| -> Result<(), PolyError> {
            keys.try_reserve_exact(n)?;
            keep.try_reserve_exact(n)?;
            for (i, &(mut vertices, _)) in tris.as_slice().iter().enumerate() {
                vertices.sort_unstable();
                push_cap(&mut keys, (vertices, u32_len(i)))?;
                push_cap(&mut keep, true)?;
            }
            keys.sort_unstable();
            for (&(a, i), &(b, j)) in keys.as_slice().iter().zip(keys.as_slice().iter().skip(1)) {
                if a == b {
                    *keep.as_mut_slice().get_mut(idx(i)).ok_or(PolyError::InvalidVertexIndex)? = false;
                    *keep.as_mut_slice().get_mut(idx(j)).ok_or(PolyError::InvalidVertexIndex)? = false;
                }
            }
            let mut flags = keep.as_slice().iter();
            tris.retain_mut(|_| flags.next() == Some(&true));
            Ok(())
        })();
        keep.free();
        keys.free();
        result
    }
}

/// One BVH-accelerated pass detecting any vertex lying strictly on an open triangle edge and
/// splitting that triangle into two cleanly conforming sub-triangles. Returns number of splits.
fn resolve_tjunctions_pass(
    verts: &[[f64; 3]],
    tris: &mut CompactVec<([u32; 3], FaceMeta)>,
    scratch: Alloc<'_>,
) -> Result<usize, PolyError> {
    let nt = tris.len();
    if nt == 0 {
        return Ok(0);
    }

    with alloc = scratch {
        let mut boxes = CompactVec::try_with_capacity(nt)?;
        let built = (|| -> Result<Bvh, PolyError> {
            for &(t, _) in tris.as_slice() {
                let (lo, hi) = tri_aabb(triangle_items(verts, t)?);
                push_cap(&mut boxes, expand_aabb(lo, hi, TJUNC_EPS))?;
            }
            build_bvh(boxes.as_slice(), |&bounds| Some(bounds), scratch)
        })();
        boxes.free();
        let bvh = built?;

        // Keep the best split per triangle as (distance from midpoint, vertex, edge).
        let mut best: CompactVec<(f64, u32, u8)> = CompactVec::new();
        let mut active = CompactVec::new();
        let mut candidates = CompactVec::new();
        let detected = (|| -> Result<(), PolyError> {
            best.try_reserve_exact(nt)?;
            for _ in 0..nt {
                push_cap(&mut best, (2.0, u32::MAX, u8::MAX))?;
            }
            active.try_reserve_exact(verts.len())?;
            for _ in 0..verts.len() {
                push_cap(&mut active, false)?;
            }
            for &(tri, _) in tris.as_slice() {
                for id in tri {
                    *active.as_mut_slice().get_mut(idx(id)).ok_or(PolyError::InvalidVertexIndex)? = true;
                }
            }

            for (vi, (&p, &used)) in verts.iter().zip(active.as_slice()).enumerate() {
                if !used {
                    continue;
                }
                let vid = u32_len(vi);
                candidates.clear();
                let (qmin, qmax) = expand_aabb(p, p, TJUNC_EPS);
                bvh.query_aabb(qmin, qmax, &mut candidates, scratch)?;
                for &id in candidates.as_slice() {
                    let ti = idx(id);
                    let tri = item(tris.as_slice(), ti)?.0;
                    if tri.contains(&vid) {
                        continue;
                    }
                    let [a, b, c] = triangle_items(verts, tri)?;
                    let split = best.as_mut_slice().get_mut(ti).ok_or(PolyError::InvalidVertexIndex)?;
                    for (slot, u, w) in [(0, a, b), (1, b, c), (2, c, a)] {
                        let d = sub(w, u);
                        let l2 = len_sq(d);
                        if l2 > 1e-20 {
                            let param = dot(sub(p, u), d) / l2;
                            if param > 1e-6 && param < 1.0 - 1e-6 {
                                let proj = add(u, scale(d, param));
                                let score = abs(param - 0.5);
                                if score < split.0 && dist_sq(p, proj) <= TJUNC_EPS * TJUNC_EPS {
                                    *split = (score, vid, slot);
                                }
                            }
                        }
                    }
                }
            }
            Ok(())
        })();
        candidates.free();
        active.free();
        bvh.drop_with(scratch);

        let mut next_tris = CompactVec::new();
        let result = (|| -> Result<usize, PolyError> {
            detected?;
            let splits = best.as_slice().iter().filter(|split| split.2 < 3).count();
            if splits == 0 {
                return Ok(0);
            }
            let count = nt.checked_add(splits).ok_or(PolyError::InvalidParameter)?;
            if count > MAX_CSG_TRIS {
                return Err(PolyError::InvalidParameter);
            }
            next_tris.try_reserve_exact(count)?;
            for (&(t, meta), &(_, sv, slot)) in tris.as_slice().iter().zip(best.as_slice()) {
                let [a, b, c] = t;
                let [a, b, c] = match slot {
                    0 => t,
                    1 => [b, c, a],
                    2 => [c, a, b],
                    u8::MAX => {
                        push_cap(&mut next_tris, (t, meta))?;
                        continue;
                    }
                    _ => return Err(PolyError::InvalidParameter),
                };
                push_cap(&mut next_tris, (canonical_tri([a, sv, c]), meta))?;
                push_cap(&mut next_tris, (canonical_tri([sv, b, c]), meta))?;
            }
            blaze_own::swap_linear(tris, &mut next_tris);
            Ok(splits)
        })();
        next_tris.free();
        best.free();
        result
    }
}

/// The signed crossing count requires closed, consistently oriented surfaces.
/// Empty solids are valid, including disjoint intersections.
fn check_solid(mesh: &PolyMesh, scratch: Alloc<'_>) -> Result<(), PolyError> {
    if mesh.face_count() != 0 {
        let inv = mesh.invariants(scratch)?;
        if !inv.is_watertight {
            return Err(PolyError::NonManifoldEdge);
        }
        if !inv.is_manifold {
            return Err(PolyError::NonManifoldVertex);
        }
        // A globally reversed shell still pairs every edge, but its ray
        // crossings sum to -1 inside and would silently classify it as empty.
        if !inv.signed_volume.is_finite() || inv.signed_volume <= 0.0 {
            return Err(PolyError::InvalidParameter);
        }
    }
    Ok(())
}

/// Core BVH-localized mesh-arrangement CSG boolean engine.
pub fn boolean_op(
    a: &PolyMesh,
    b: &PolyMesh,
    op_kind: BoolOp,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    let op = OpId(a.next_op_counter().max(b.next_op_counter()));
    let next_op = op.0.checked_add(1).ok_or(PolyError::OperationExhausted)?;
    let tris_a = extract_work_tris(a, FaceTag::BOOLEAN_A, scratch)?;
    let tris_b = match extract_work_tris(b, FaceTag::BOOLEAN_B, scratch) {
        Ok(v) => v,
        Err(e) => {
            with alloc = scratch {
                tris_a.free();
            }
            return Err(e);
        }
    };

    // Build flat deterministic AABB-BVHs for A and B.
    let bounds = |t: &WorkTri| Some(expand_aabb(t.aabb_min, t.aabb_max, PLANE_EPS));
    let bvh_a = match build_bvh(tris_a.as_slice(), bounds, scratch) {
        Ok(v) => v,
        Err(e) => {
            with alloc = scratch {
                tris_b.free();
                tris_a.free();
            }
            return Err(e);
        }
    };
    let bvh_b = match build_bvh(tris_b.as_slice(), bounds, scratch) {
        Ok(v) => v,
        Err(e) => {
            bvh_a.drop_with(scratch);
            with alloc = scratch {
                tris_b.free();
                tris_a.free();
            }
            return Err(e);
        }
    };

    // Collect kept raw triangles from A and B.
    let mut kept: CompactVec<([[f64; 3]; 3], FaceMeta)> = CompactVec::new();
    let mut cand_buf: CompactVec<u32> = CompactVec::new();
    let mut sub_buf: CompactVec<([[f64; 3]; 3], FaceMeta)> = CompactVec::new();
    let mut query_buf: CompactVec<u32> = CompactVec::new();
    // A owns coplanar ties. Only B's contribution to A − B has reversed winding.
    let clipped = (|| -> Result<(), PolyError> {
        for (source, cutters, bvh, from_a) in [
            (tris_a.as_slice(), tris_b.as_slice(), &bvh_b, true),
            (tris_b.as_slice(), tris_a.as_slice(), &bvh_a, false),
        ] {
            for &tri in source {
                cand_buf.clear();
                let (qmin, qmax) = expand_aabb(tri.aabb_min, tri.aabb_max, PLANE_EPS);
                bvh.query_aabb(qmin, qmax, &mut cand_buf, scratch)?;
                sub_buf.clear();
                split_tri_against_cutters(tri, cutters, cand_buf.as_slice(), &mut sub_buf, scratch)?;
                for &(points, meta) in sub_buf.as_slice() {
                    let class = classify_triangle(points, tri.normal, cutters, bvh, &mut query_buf, scratch)?;
                    let take = match (op_kind, from_a) {
                        (BoolOp::Union, true) => matches!(class, TriClass::Outside | TriClass::CoplanarSame),
                        (BoolOp::Difference, true) => matches!(class, TriClass::Outside | TriClass::CoplanarOpposite),
                        (BoolOp::Intersection, true) => matches!(class, TriClass::Inside | TriClass::CoplanarSame),
                        (BoolOp::Union, false) => class == TriClass::Outside,
                        (BoolOp::Difference | BoolOp::Intersection, false) => class == TriClass::Inside,
                    };
                    if take {
                        if kept.len() >= MAX_CSG_TRIS {
                            return Err(PolyError::InvalidParameter);
                        }
                        let oriented = if !from_a && op_kind == BoolOp::Difference {
                            let [a, b, c] = points;
                            [a, c, b]
                        } else {
                            points
                        };
                        with alloc = scratch {
                            push_cap(&mut kept, (oriented, meta))?;
                        }
                    }
                }
            }
        }
        Ok(())
    })();

    with alloc = scratch {
        query_buf.free();
        sub_buf.free();
        cand_buf.free();
        tris_b.free();
        tris_a.free();
    }
    bvh_b.drop_with(scratch);
    bvh_a.drop_with(scratch);

    if let Err(e) = clipped {
        with alloc = scratch {
            kept.free();
        }
        return Err(e);
    }

    let next_lin = a.next_lineage_counter().max(b.next_lineage_counter());
    let res = assemble_watertight_mesh(kept.as_slice(), next_lin, next_op, op, alloc, scratch);
    with alloc = scratch {
        kept.free();
    }
    res
}

/// Computes the watertight manifold CSG union `A ∪ B`.
#[inline]
pub fn union(a: &PolyMesh, b: &PolyMesh, alloc: Alloc<'_>, scratch: Alloc<'_>) -> Result<PolyMesh, PolyError> {
    boolean_op(a, b, BoolOp::Union, alloc, scratch)
}

/// Computes the watertight manifold CSG difference `A \ B`.
#[inline]
pub fn difference(a: &PolyMesh, b: &PolyMesh, alloc: Alloc<'_>, scratch: Alloc<'_>) -> Result<PolyMesh, PolyError> {
    boolean_op(a, b, BoolOp::Difference, alloc, scratch)
}

/// Computes the watertight manifold CSG intersection `A ∩ B`.
#[inline]
pub fn intersection(a: &PolyMesh, b: &PolyMesh, alloc: Alloc<'_>, scratch: Alloc<'_>) -> Result<PolyMesh, PolyError> {
    boolean_op(a, b, BoolOp::Intersection, alloc, scratch)
}
