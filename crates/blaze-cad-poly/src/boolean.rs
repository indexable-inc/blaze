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
use blaze_own::{Alloc, AllocFailure};

use crate::PolyError;
use crate::mesh::{FaceMeta, FaceTag, OpId, PolyMesh, dsu_find};
use crate::vec3::{
    add, cross, dist_sq, dot, is_finite_p3, len, len_sq, lerp, plus_zero_p3, push_cap, scale, sub, total_cmp_p3, u32_len,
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

impl Bvh {
    #[blaze::consumes]
    fn free(self, alloc: Alloc<'_>) {
        let Self { nodes, indices } = self;
        with alloc = alloc {
            nodes.free();
            indices.free();
        }
    }

    fn root_aabb(&self) -> Option<([f64; 3], [f64; 3])> {
        if self.nodes.is_empty() {
            None
        } else {
            Some((self.nodes[0].min, self.nodes[0].max))
        }
    }

    /// Appends candidate item indices from leaves intersecting the query box.
    fn query_aabb(
        &self,
        qmin: [f64; 3],
        qmax: [f64; 3],
        out: &mut CompactVec<u32>,
        alloc: Alloc<'_>,
    ) -> Result<(), AllocFailure> {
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
                let node = self.nodes[idx(stack[depth])];
                if !aabb_overlaps(node.min, node.max, qmin, qmax) {
                    continue;
                }
                if node.is_leaf {
                    let start = idx(node.left_or_start);
                    let end = start + idx(node.count_or_right);
                    let mut k = start;
                    while k < end {
                        push_cap(out, self.indices[k])?;
                        k += 1;
                    }
                } else {
                    stack[depth] = node.left_or_start;
                    stack[depth + 1] = node.count_or_right;
                    depth += 2;
                }
            }
        }
        Ok(())
    }
}

#[inline]
fn aabb_overlaps(amin: [f64; 3], amax: [f64; 3], bmin: [f64; 3], bmax: [f64; 3]) -> bool {
    amin[0] <= bmax[0]
        && amax[0] >= bmin[0]
        && amin[1] <= bmax[1]
        && amax[1] >= bmin[1]
        && amin[2] <= bmax[2]
        && amax[2] >= bmin[2]
}

#[inline]
fn tri_aabb(p: [[f64; 3]; 3]) -> ([f64; 3], [f64; 3]) {
    let mut lo = p[0];
    let mut hi = p[0];
    let mut k = 1usize;
    while k < 3 {
        let mut a = 0usize;
        while a < 3 {
            if p[k][a] < lo[a] {
                lo[a] = p[k][a];
            }
            if p[k][a] > hi[a] {
                hi[a] = p[k][a];
            }
            a += 1;
        }
        k += 1;
    }
    (lo, hi)
}

#[inline]
fn expand_aabb(lo: [f64; 3], hi: [f64; 3], eps: f64) -> ([f64; 3], [f64; 3]) {
    ([lo[0] - eps, lo[1] - eps, lo[2] - eps], [hi[0] + eps, hi[1] + eps, hi[2] + eps])
}

/// Builds a flat deterministic binary AABB-BVH over precomputed bounds or points.
fn build_bvh<T>(
    items: &[T],
    bounds: impl Fn(&T) -> ([f64; 3], [f64; 3]),
    alloc: Alloc<'_>,
) -> Result<Bvh, AllocFailure> {
    let n = items.len();
    with alloc = alloc {
        let mut indices: CompactVec<u32> = CompactVec::try_with_capacity(n)?;
        let mut i = 0usize;
        while i < n {
            if let Err(e) = push_cap(&mut indices, u32_len(i)) {
                indices.free();
                return Err(e);
            }
            i += 1;
        }
        // A split has at least five items, so each child gets at least two.
        // With L leaves we have 2L - 1 <= n nodes, including the singleton case.
        let mut nodes: CompactVec<BvhNode> = match CompactVec::try_with_capacity(n) {
            Ok(v) => v,
            Err(e) => {
                indices.free();
                return Err(e);
            }
        };
        if n == 0 {
            return Ok(Bvh { nodes, indices });
        }

        // Push root placeholder node 0.
        if let Err(e) = push_cap(
            &mut nodes,
            BvhNode {
                min: [0.0; 3],
                max: [0.0; 3],
                left_or_start: 0,
                count_or_right: u32_len(n),
                is_leaf: true,
            },
        ) {
            nodes.free();
            indices.free();
            return Err(e);
        }

        // Explicit iterative worklist: `(node_idx, range_start, range_end)`.
        let mut work: CompactVec<(u32, usize, usize)> = match CompactVec::try_with_capacity(64) {
            Ok(v) => v,
            Err(e) => {
                nodes.free();
                indices.free();
                return Err(e);
            }
        };
        if let Err(e) = push_cap(&mut work, (0u32, 0usize, n)) {
            work.free();
            nodes.free();
            indices.free();
            return Err(e);
        }

        for _ in 0..n {
            let Some((node_idx, start, end)) = work.pop() else {
                break;
            };
            let count = end - start;
            let mut bmin = [f64::INFINITY; 3];
            let mut bmax = [f64::NEG_INFINITY; 3];
            let mut k = start;
            while k < end {
                let (lo, hi) = bounds(&items[idx(indices[k])]);
                let mut a = 0usize;
                while a < 3 {
                    if lo[a] < bmin[a] {
                        bmin[a] = lo[a];
                    }
                    if hi[a] > bmax[a] {
                        bmax[a] = hi[a];
                    }
                    a += 1;
                }
                k += 1;
            }

            if count <= BVH_LEAF_SIZE {
                // Selection fixes the partition, not its internal order.
                indices.as_mut_slice()[start..end].sort_unstable();
                nodes.as_mut_slice()[idx(node_idx)] = BvhNode {
                    min: bmin,
                    max: bmax,
                    left_or_start: u32_len(start),
                    count_or_right: u32_len(count),
                    is_leaf: true,
                };
                continue;
            }

            // Pick longest axis for deterministic median split.
            let ex = bmax[0] - bmin[0];
            let ey = bmax[1] - bmin[1];
            let ez = bmax[2] - bmin[2];
            let axis = if ex >= ey && ex >= ez {
                0usize
            } else if ey >= ez {
                1usize
            } else {
                2usize
            };

            indices.as_mut_slice()[start..end].select_nth_unstable_by(count / 2, |&a, &b| {
                let (alo, ahi) = bounds(&items[idx(a)]);
                let (blo, bhi) = bounds(&items[idx(b)]);
                let ca = (alo[axis] + ahi[axis]) * 0.5;
                let cb = (blo[axis] + bhi[axis]) * 0.5;
                ca.total_cmp(&cb).then_with(|| a.cmp(&b))
            });

            let mid = start + count / 2;
            let left_idx = u32_len(nodes.len());
            let right_idx = left_idx + 1;
            let placeholder = BvhNode {
                min: [0.0; 3],
                max: [0.0; 3],
                left_or_start: 0,
                count_or_right: 0,
                is_leaf: true,
            };
            if let Err(e) = push_cap(&mut nodes, placeholder).and_then(|()| push_cap(&mut nodes, placeholder)) {
                work.free();
                nodes.free();
                indices.free();
                return Err(e);
            }
            nodes.as_mut_slice()[idx(node_idx)] = BvhNode {
                min: bmin,
                max: bmax,
                left_or_start: left_idx,
                count_or_right: right_idx,
                is_leaf: false,
            };
            if let Err(e) =
                push_cap(&mut work, (right_idx, mid, end)).and_then(|()| push_cap(&mut work, (left_idx, start, mid)))
            {
                work.free();
                nodes.free();
                indices.free();
                return Err(e);
            }
        }
        work.free();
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
        if count > MAX_CSG_TRIS - triangle_count {
            return Err(PolyError::InvalidParameter);
        }
        triangle_count += count;
    }
    // A squared area is fourth order in length. Reserve headroom even for
    // polygon area vectors accumulated over up to u32::MAX edges before squaring.
    for &p in mesh.vertices() {
        if !is_finite_p3(p) {
            return Err(PolyError::NonFiniteCoordinate);
        }
        if abs(p[0]) > 1e70 || abs(p[1]) > 1e70 || abs(p[2]) > 1e70 {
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
                let nvec = cross(sub(p[1], p[0]), sub(p[2], p[0]));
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
    let mut i = 0usize;
    while i < n {
        let d = dot(sub(poly[i], plane_p), plane_n);
        if d < -PLANE_EPS {
            any_neg = true;
        } else if d > PLANE_EPS {
            any_pos = true;
        }
        i += 1;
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

        let mut i = 0usize;
        while i < n {
            let a = poly[i];
            let b = poly[(i + 1) % n];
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
            i += 1;
        }
    }

    if neg_out.len() >= 2 && dist_sq(neg_out[0], neg_out[neg_out.len() - 1]) <= 1e-18 {
        let _ = neg_out.pop();
    }
    if pos_out.len() >= 2 && dist_sq(pos_out[0], pos_out[pos_out.len() - 1]) <= 1e-18 {
        let _ = pos_out.pop();
    }
    Ok((neg_out.len() >= 3, pos_out.len() >= 3))
}

fn push_unique_p3(v: &mut CompactVec<[f64; 3]>, p: [f64; 3], alloc: Alloc<'_>) -> Result<(), AllocFailure> {
    if !v.is_empty() && dist_sq(v[v.len() - 1], p) <= 1e-18 {
        return Ok(());
    }
    with alloc = alloc {
        push_cap(v, p)
    }
}

/// Splits triangle `tri` by the supporting planes (and edge planes for coplanar overlaps) of all
/// candidate cutter triangles `other_tris[c]` for `c` in `candidates`, appending the resulting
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
        if let Err(e) = push_cap(&mut cur_pts, tri.p[0])
            .and_then(|()| push_cap(&mut cur_pts, tri.p[1]))
            .and_then(|()| push_cap(&mut cur_pts, tri.p[2]))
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
            let u = other_tris[idx(ci)];
            // The BVH returns entire leaves. Irrelevant *infinite* supporting
            // planes can otherwise split the source even for disjoint boxes.
            let (lo, hi) = expand_aabb(u.aabb_min, u.aabb_max, PLANE_EPS);
            if !aabb_overlaps(tri.aabb_min, tri.aabb_max, lo, hi) {
                continue;
            }
            let cos_n = abs(dot(tri.normal, u.normal));

            if cos_n >= COPLANAR_COS && on_plane(tri.p, u) && on_plane(u.p, tri) {
                // Coplanar overlap: add `u`'s 3 inward edge planes so coplanar faces are split cleanly.
                let mut k = 0usize;
                while k < 3 {
                    let a = u.p[k];
                    let b = u.p[(k + 1) % 3];
                    if let Some(en) = unit(cross(u.normal, sub(b, a))) {
                        if let Err(e) = push_unique_plane(&mut planes, tri.p, a, en, alloc) {
                            err_opt = Some(e);
                            break;
                        }
                    }
                    k += 1;
                }
            } else {
                // Non-coplanar: only cut if `u` actually touches or straddles `tri`'s plane.
                let d0 = dot(sub(u.p[0], tri.p[0]), tri.normal);
                let d1 = dot(sub(u.p[1], tri.p[0]), tri.normal);
                let d2 = dot(sub(u.p[2], tri.p[0]), tri.normal);
                let all_pos = d0 > PLANE_EPS && d1 > PLANE_EPS && d2 > PLANE_EPS;
                let all_neg = d0 < -PLANE_EPS && d1 < -PLANE_EPS && d2 < -PLANE_EPS;
                if !all_pos && !all_neg {
                    if let Err(e) = push_unique_plane(&mut planes, tri.p, u.p[0], u.normal, alloc) {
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
                let npolys = cur_ends.len();
                let mut pi = 0usize;
                while pi < npolys {
                    let s = if pi == 0 { 0 } else { idx(cur_ends[pi - 1]) };
                    let e = idx(cur_ends[pi]);
                    let poly = &cur_pts.as_slice()[s..e];
                    let (has_neg, has_pos) =
                        match split_convex_polygon_by_plane(poly, pl_p, pl_n, &mut neg_buf, &mut pos_buf, alloc) {
                            Ok(r) => r,
                            Err(err) => {
                                err_opt = Some(PolyError::Alloc(err));
                                break;
                            }
                        };
                    let added = neg_buf.len() + pos_buf.len();
                    if added > MAX_CLIP_POINTS - next_pts.len() {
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
                    pi += 1;
                }
                if err_opt.is_some() {
                    break;
                }
                (cur_pts, next_pts) = (next_pts, cur_pts);
                (cur_ends, next_ends) = (next_ends, cur_ends);
            }
        }

        // Fan-triangulate every resulting convex sub-polygon.
        if err_opt.is_none() {
            let npolys = cur_ends.len();
            let mut pi = 0usize;
            while pi < npolys {
                let s = if pi == 0 { 0 } else { idx(cur_ends[pi - 1]) };
                let e = idx(cur_ends[pi]);
                let poly = &cur_pts.as_slice()[s..e];
                if poly.len() >= 3 {
                    let p0 = poly[0];
                    let mut k = 1usize;
                    while k + 1 < poly.len() {
                        let p1 = poly[k];
                        let p2 = poly[k + 1];
                        let nv = cross(sub(p1, p0), sub(p2, p0));
                        if len_sq(nv) > AREA_EPS_SQ {
                            if let Err(err) = push_cap(out_subtris, ([p0, p1, p2], tri.meta)) {
                                err_opt = Some(PolyError::Alloc(err));
                                break;
                            }
                        }
                        k += 1;
                    }
                }
                if err_opt.is_some() {
                    break;
                }
                pi += 1;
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
            && (0..3).all(|i| abs(dot(sub(source[i], op), on) - sign * distances[i]) <= PLANE_EPS)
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
    points.iter().all(|&p| abs(dot(sub(p, u.p[0]), u.normal)) <= PLANE_EPS)
}

/// Signed edge distances avoid cancellation in the Gram determinant for thin faces.
fn point_on_triangle(p: [f64; 3], u: WorkTri) -> bool {
    for i in 0..3 {
        let edge = sub(u.p[(i + 1) % 3], u.p[i]);
        if dot(cross(edge, sub(p, u.p[i])), u.normal) < -PLANE_EPS * len(edge) {
            return false;
        }
    }
    true
}

/// Signed intersection of the +X ray with a YZ-projected triangle. Orient the
/// projection CCW and include just one direction of each shared edge (top-left
/// rule). Reversing an edge negates the same two products, including at a seam.
fn crossing(p: [f64; 3], tri: WorkTri) -> i64 {
    if tri.normal[0] == 0.0 {
        return 0;
    }
    let [a, b, c] = tri.p;
    let (verts, sign) = if tri.normal[0] > 0.0 { ([a, b, c], 1) } else { ([a, c, b], -1) };
    let mut weighted_x = 0.0;
    for i in 0..3 {
        let u = verts[i];
        let v = verts[(i + 1) % 3];
        let weight = (u[1] - p[1]) * (v[2] - p[2]) - (u[2] - p[2]) * (v[1] - p[1]);
        if weight < 0.0 || (weight == 0.0 && (u[2] > v[2] || (u[2] == v[2] && u[1] >= v[1]))) {
            return 0;
        }
        weighted_x += weight * (verts[(i + 2) % 3][0] - p[0]);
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
) -> Result<TriClass, AllocFailure> {
    let c = scale(add(add(tri_p[0], tri_p[1]), tri_p[2]), 1.0 / 3.0);

    // Fast AABB outside rejection (`A_far` / `B_far` fast path!).
    if let Some((rmin, rmax)) = other_bvh.root_aabb() {
        let (emin, emax) = expand_aabb(rmin, rmax, 1e-6);
        if c[0] < emin[0]
            || c[0] > emax[0]
            || c[1] < emin[1]
            || c[1] > emax[1]
            || c[2] < emin[2]
            || c[2] > emax[2]
        {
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
        let u = other_tris[idx(oi)];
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
    other_bvh.query_aabb(c, [f64::MAX, c[1], c[2]], query_buf, alloc)?;
    let mut winding = 0i64;
    for &oi in query_buf.as_slice() {
        winding += crossing(c, other_tris[idx(oi)]);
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
    if t[0] <= t[1] && t[0] <= t[2] {
        t
    } else if t[1] <= t[0] && t[1] <= t[2] {
        [t[1], t[2], t[0]]
    } else {
        [t[2], t[0], t[1]]
    }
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
        // 1. Collect all `3 * n_raw` corner positions and weld within `WELD_EPS`.
        // CompactVec checks the u32 corner domain before the first ID is assigned.
        let n_corners = n_raw.checked_mul(3).ok_or(PolyError::InvalidParameter)?;
        let mut corner_pts: CompactVec<[f64; 3]> = CompactVec::try_with_capacity(n_corners)?;
        let mut order: CompactVec<u32> = match CompactVec::try_with_capacity(n_corners) {
            Ok(v) => v,
            Err(e) => {
                corner_pts.free();
                return Err(PolyError::Alloc(e));
            }
        };
        let mut parent: CompactVec<u32> = match CompactVec::try_with_capacity(n_corners) {
            Ok(v) => v,
            Err(e) => {
                order.free();
                corner_pts.free();
                return Err(PolyError::Alloc(e));
            }
        };

        let mut ci = 0u32;
        for &(tri, _) in raw_tris {
            let mut k = 0usize;
            while k < 3 {
                if let Err(e) = push_cap(&mut corner_pts, plus_zero_p3(tri[k]))
                    .and_then(|()| push_cap(&mut order, ci))
                    .and_then(|()| push_cap(&mut parent, ci))
                {
                    parent.free();
                    order.free();
                    corner_pts.free();
                    return Err(PolyError::Alloc(e));
                }
                ci += 1;
                k += 1;
            }
        }

        // Deterministic total order by `(x, y, z, corner_id)`.
        order.sort_unstable_by(|&a, &b| total_cmp_p3(corner_pts[idx(a)], corner_pts[idx(b)]).then_with(|| a.cmp(&b)));

        // Collapse identical corners before querying. A single-axis sweep
        // compares every pair in a planar grid perpendicular to that axis.
        let mut unique = 0usize;
        for i in 0..n_corners {
            let a = order[i];
            if unique != 0 && corner_pts[idx(a)] == corner_pts[idx(order[unique - 1])] {
                parent.as_mut_slice()[idx(a)] = order[unique - 1];
            } else {
                order.as_mut_slice()[unique] = a;
                unique += 1;
            }
        }
        order.truncate(unique);
        let bvh = match build_bvh(
            order.as_slice(),
            |&a| {
                let p = corner_pts[idx(a)];
                (p, p)
            },
            scratch,
        ) {
            Ok(v) => v,
            Err(e) => {
                parent.free();
                order.free();
                corner_pts.free();
                return Err(PolyError::Alloc(e));
            }
        };
        let mut neighbors = CompactVec::new();
        let eps_sq = WELD_EPS * WELD_EPS;
        for i in 0..unique {
            let a = order[i];
            let pa = corner_pts[idx(a)];
            neighbors.clear();
            let (lo, hi) = expand_aabb(pa, pa, WELD_EPS);
            if let Err(e) = bvh.query_aabb(lo, hi, &mut neighbors, scratch) {
                neighbors.free();
                bvh.free(scratch);
                parent.free();
                order.free();
                corner_pts.free();
                return Err(PolyError::Alloc(e));
            }
            for &j in neighbors.as_slice() {
                let b = order[idx(j)];
                if idx(j) > i && dist_sq(pa, corner_pts[idx(b)]) <= eps_sq {
                    let ra = dsu_find(parent.as_mut_slice(), a);
                    let rb = dsu_find(parent.as_mut_slice(), b);
                    if ra != rb {
                        // Canonical root is the lexicographically least position.
                        let cmp = total_cmp_p3(corner_pts[idx(ra)], corner_pts[idx(rb)]).then_with(|| ra.cmp(&rb));
                        if cmp == core::cmp::Ordering::Less {
                            parent.as_mut_slice()[idx(rb)] = ra;
                        } else {
                            parent.as_mut_slice()[idx(ra)] = rb;
                        }
                    }
                }
            }
        }
        neighbors.free();
        bvh.free(scratch);

        // Assign compact welded vertex IDs in deterministic position order.
        let mut root_to_vid: CompactVec<u32> = match CompactVec::try_with_capacity(n_corners) {
            Ok(v) => v,
            Err(e) => {
                parent.free();
                order.free();
                corner_pts.free();
                return Err(PolyError::Alloc(e));
            }
        };
        let mut k = 0usize;
        while k < n_corners {
            if let Err(e) = push_cap(&mut root_to_vid, u32::MAX) {
                root_to_vid.free();
                parent.free();
                order.free();
                corner_pts.free();
                return Err(PolyError::Alloc(e));
            }
            k += 1;
        }

        let mut welded_pts: CompactVec<[f64; 3]> = CompactVec::new();
        for &c in order.as_slice() {
            let r = dsu_find(parent.as_mut_slice(), c);
            if root_to_vid[idx(r)] == u32::MAX {
                let vid = u32_len(welded_pts.len());
                if let Err(e) = push_cap(&mut welded_pts, corner_pts[idx(r)]) {
                    welded_pts.free();
                    root_to_vid.free();
                    parent.free();
                    order.free();
                    corner_pts.free();
                    return Err(PolyError::Alloc(e));
                }
                root_to_vid.as_mut_slice()[idx(r)] = vid;
            }
        }

        // Build welded triangle list.
        let mut tris: CompactVec<([u32; 3], FaceMeta)> = match CompactVec::try_with_capacity(n_raw) {
            Ok(v) => v,
            Err(e) => {
                welded_pts.free();
                root_to_vid.free();
                parent.free();
                order.free();
                corner_pts.free();
                return Err(PolyError::Alloc(e));
            }
        };

        let mut ti = 0usize;
        while ti < n_raw {
            let r0 = dsu_find(parent.as_mut_slice(), u32_len(ti * 3));
            let r1 = dsu_find(parent.as_mut_slice(), u32_len(ti * 3 + 1));
            let r2 = dsu_find(parent.as_mut_slice(), u32_len(ti * 3 + 2));
            let v0 = root_to_vid[idx(r0)];
            let v1 = root_to_vid[idx(r1)];
            let v2 = root_to_vid[idx(r2)];
            if v0 != v1 && v1 != v2 && v0 != v2 {
                let p0 = welded_pts[idx(v0)];
                let p1 = welded_pts[idx(v1)];
                let p2 = welded_pts[idx(v2)];
                if len_sq(cross(sub(p1, p0), sub(p2, p0))) > AREA_EPS_SQ {
                    let mut meta = raw_tris[ti].1;
                    meta.op = op;
                    if let Err(e) = push_cap(&mut tris, (canonical_tri([v0, v1, v2]), meta)) {
                        tris.free();
                        welded_pts.free();
                        root_to_vid.free();
                        parent.free();
                        order.free();
                        corner_pts.free();
                        return Err(PolyError::Alloc(e));
                    }
                }
            }
            ti += 1;
        }

        root_to_vid.free();
        parent.free();
        order.free();
        corner_pts.free();

        // 2. Remove exact duplicates and opposite-twin pairs.
        if let Err(e) = dedup_and_drop_twins(&mut tris, scratch) {
            tris.free();
            welded_pts.free();
            return Err(PolyError::Alloc(e));
        }

        // 3. BVH-accelerated iterative T-junction resolution loop!
        let mut pass = 0usize;
        while pass < MAX_TJUNC_PASSES {
            let splits = match resolve_tjunctions_pass(welded_pts.as_slice(), &mut tris, scratch) {
                Ok(n) => n,
                Err(e) => {
                    tris.free();
                    welded_pts.free();
                    return Err(PolyError::Alloc(e));
                }
            };
            if splits == 0 {
                break;
            }
            // One pass can at most double the previous triangle count.
            if tris.len() > MAX_CSG_TRIS {
                tris.free();
                welded_pts.free();
                return Err(PolyError::InvalidParameter);
            }
            if let Err(e) = dedup_and_drop_twins(&mut tris, scratch) {
                tris.free();
                welded_pts.free();
                return Err(PolyError::Alloc(e));
            }
            pass += 1;
        }
        if pass == MAX_TJUNC_PASSES {
            tris.free();
            welded_pts.free();
            return Err(PolyError::NonManifoldEdge);
        }

        // 4. Compact unused vertices and build final `PolyMesh` in `alloc`.
        let nw = welded_pts.len();
        let mut v_remap: CompactVec<u32> = match CompactVec::try_with_capacity(nw) {
            Ok(v) => v,
            Err(e) => {
                tris.free();
                welded_pts.free();
                return Err(PolyError::Alloc(e));
            }
        };
        let mut k = 0usize;
        while k < nw {
            if let Err(e) = push_cap(&mut v_remap, u32::MAX) {
                v_remap.free();
                tris.free();
                welded_pts.free();
                return Err(PolyError::Alloc(e));
            }
            k += 1;
        }
        for &(t, _) in tris.as_slice() {
            v_remap.as_mut_slice()[idx(t[0])] = 0;
            v_remap.as_mut_slice()[idx(t[1])] = 0;
            v_remap.as_mut_slice()[idx(t[2])] = 0;
        }

        let mut out = PolyMesh::new();
        out.set_counters(next_lineage, next_op);

        let mut vi = 0usize;
        while vi < nw {
            if v_remap[vi] == 0 {
                let new_v = match out.add_vertex(welded_pts[vi], alloc) {
                    Ok(id) => id,
                    Err(e) => {
                        v_remap.free();
                        tris.free();
                        welded_pts.free();
                        out.free(alloc);
                        return Err(e);
                    }
                };
                v_remap.as_mut_slice()[vi] = new_v;
            }
            vi += 1;
        }

        for &(t, meta) in tris.as_slice() {
            let mapped = [v_remap[idx(t[0])], v_remap[idx(t[1])], v_remap[idx(t[2])]];
            if let Err(e) = out.add_face(&mapped, meta, alloc) {
                v_remap.free();
                tris.free();
                welded_pts.free();
                out.free(alloc);
                return Err(e);
            }
        }

        v_remap.free();
        tris.free();
        welded_pts.free();
        if let Err(e) = check_solid(&out, scratch) {
            out.free(alloc);
            return Err(e);
        }
        Ok(out)
    }
}

/// Removes duplicate oriented triangles and opposite-twin pairs from `tris`.
fn dedup_and_drop_twins(tris: &mut CompactVec<([u32; 3], FaceMeta)>, scratch: Alloc<'_>) -> Result<(), AllocFailure> {
    if tris.is_empty() {
        return Ok(());
    }
    // Independent operands can reuse lineage IDs. Break ties on the remaining
    // metadata so the retained face never depends on the unstable sort order.
    tris.sort_unstable_by_key(|(vertices, meta)| (*vertices, meta.lineage, meta.tag, meta.op, meta.mat));
    // Dedup exact same `(v0, v1, v2)` in place.
    let mut write = 1usize;
    let mut read = 1usize;
    while read < tris.len() {
        if tris[read].0 != tris[write - 1].0 {
            tris.as_mut_slice()[write] = tris[read];
            write += 1;
        }
        read += 1;
    }
    tris.truncate(write);

    // Detect opposite twins by sorting sorted-vertex-set keys `([s0, s1, s2], tri_idx)`.
    let n = tris.len();
    with alloc = scratch {
        let mut keys: CompactVec<([u32; 3], u32)> = CompactVec::try_with_capacity(n)?;
        let mut i = 0usize;
        while i < n {
            let mut s = tris[i].0;
            s.sort_unstable();
            if let Err(e) = push_cap(&mut keys, (s, u32_len(i))) {
                keys.free();
                return Err(e);
            }
            i += 1;
        }
        keys.sort_unstable();

        let mut keep: CompactVec<u8> = match CompactVec::try_with_capacity(n) {
            Ok(v) => v,
            Err(e) => {
                keys.free();
                return Err(e);
            }
        };
        let mut i = 0usize;
        while i < n {
            if let Err(e) = push_cap(&mut keep, 1u8) {
                keep.free();
                keys.free();
                return Err(e);
            }
            i += 1;
        }

        let mut k = 0usize;
        while k + 1 < n {
            if keys[k].0 == keys[k + 1].0 {
                keep.as_mut_slice()[idx(keys[k].1)] = 0;
                keep.as_mut_slice()[idx(keys[k + 1].1)] = 0;
                k += 2;
            } else {
                k += 1;
            }
        }
        keys.free();

        let mut w = 0usize;
        let mut r = 0usize;
        while r < n {
            if keep[r] != 0 {
                tris.as_mut_slice()[w] = tris[r];
                w += 1;
            }
            r += 1;
        }
        tris.truncate(w);
        keep.free();
    }
    Ok(())
}

/// One BVH-accelerated pass detecting any vertex lying strictly on an open triangle edge and
/// splitting that triangle into two cleanly conforming sub-triangles. Returns number of splits.
fn resolve_tjunctions_pass(
    verts: &[[f64; 3]],
    tris: &mut CompactVec<([u32; 3], FaceMeta)>,
    scratch: Alloc<'_>,
) -> Result<usize, AllocFailure> {
    let nt = tris.len();
    if nt == 0 {
        return Ok(0);
    }

    with alloc = scratch {
        // Build BVH over triangle AABBs.
        let mut boxes: CompactVec<([f64; 3], [f64; 3])> = CompactVec::try_with_capacity(nt)?;
        let mut i = 0usize;
        while i < nt {
            let t = tris[i].0;
            let (lo, hi) = tri_aabb([verts[idx(t[0])], verts[idx(t[1])], verts[idx(t[2])]]);
            if let Err(e) = push_cap(&mut boxes, expand_aabb(lo, hi, TJUNC_EPS)) {
                boxes.free();
                return Err(e);
            }
            i += 1;
        }
        let bvh = match build_bvh(boxes.as_slice(), |&bounds| bounds, scratch) {
            Ok(b) => b,
            Err(e) => {
                boxes.free();
                return Err(e);
            }
        };
        boxes.free();

        // For each triangle, record at most one best split `(edge_slot: u8, split_vid: u32, dist_from_mid: f64)`.
        let mut split_slot: CompactVec<u8> = match CompactVec::try_with_capacity(nt) {
            Ok(v) => v,
            Err(e) => {
                bvh.free(scratch);
                return Err(e);
            }
        };
        let mut split_vid: CompactVec<u32> = match CompactVec::try_with_capacity(nt) {
            Ok(v) => v,
            Err(e) => {
                split_slot.free();
                bvh.free(scratch);
                return Err(e);
            }
        };
        let mut split_score: CompactVec<f64> = match CompactVec::try_with_capacity(nt) {
            Ok(v) => v,
            Err(e) => {
                split_vid.free();
                split_slot.free();
                bvh.free(scratch);
                return Err(e);
            }
        };
        let mut i = 0usize;
        while i < nt {
            if let Err(e) = push_cap(&mut split_slot, 255u8)
                .and_then(|()| push_cap(&mut split_vid, u32::MAX))
                .and_then(|()| push_cap(&mut split_score, 2.0))
            {
                split_score.free();
                split_vid.free();
                split_slot.free();
                bvh.free(scratch);
                return Err(e);
            }
            i += 1;
        }

        // Collect active vertices used by current triangles.
        let nv = verts.len();
        let mut v_active: CompactVec<u8> = match CompactVec::try_with_capacity(nv) {
            Ok(v) => v,
            Err(e) => {
                split_score.free();
                split_vid.free();
                split_slot.free();
                bvh.free(scratch);
                return Err(e);
            }
        };
        let mut vi = 0usize;
        while vi < nv {
            if let Err(e) = push_cap(&mut v_active, 0u8) {
                v_active.free();
                split_score.free();
                split_vid.free();
                split_slot.free();
                bvh.free(scratch);
                return Err(e);
            }
            vi += 1;
        }
        for &(t, _) in tris.as_slice() {
            v_active.as_mut_slice()[idx(t[0])] = 1;
            v_active.as_mut_slice()[idx(t[1])] = 1;
            v_active.as_mut_slice()[idx(t[2])] = 1;
        }

        let mut cand_tris: CompactVec<u32> = CompactVec::new();
        let eps_sq = TJUNC_EPS * TJUNC_EPS;
        let mut err_opt: Option<AllocFailure> = None;

        let mut vi = 0usize;
        while vi < nv {
            if v_active[vi] == 0 {
                vi += 1;
                continue;
            }
            let vid = u32_len(vi);
            let p = verts[vi];
            cand_tris.clear();
            let (qmin, qmax) = expand_aabb(p, p, TJUNC_EPS);
            if let Err(e) = bvh.query_aabb(qmin, qmax, &mut cand_tris, scratch) {
                err_opt = Some(e);
                break;
            }
            for &ti_u32 in cand_tris.as_slice() {
                let ti = idx(ti_u32);
                let t = tris[ti].0;
                if vid == t[0] || vid == t[1] || vid == t[2] {
                    continue;
                }
                let mut slot = 0u8;
                while slot < 3 {
                    let s_idx = usize::from(slot);
                    let u = verts[idx(t[s_idx])];
                    let w = verts[idx(t[(s_idx + 1) % 3])];
                    let d = sub(w, u);
                    let l2 = len_sq(d);
                    if l2 > 1e-20 {
                        let param = dot(sub(p, u), d) / l2;
                        if param > 1e-6 && param < 1.0 - 1e-6 {
                            let proj = add(u, scale(d, param));
                            if dist_sq(p, proj) <= eps_sq {
                                let score = abs(param - 0.5);
                                if score < split_score[ti] {
                                    split_score.as_mut_slice()[ti] = score;
                                    split_slot.as_mut_slice()[ti] = slot;
                                    split_vid.as_mut_slice()[ti] = vid;
                                }
                            }
                        }
                    }
                    slot += 1;
                }
            }
            vi += 1;
        }

        cand_tris.free();
        v_active.free();
        bvh.free(scratch);

        if let Some(e) = err_opt {
            split_score.free();
            split_vid.free();
            split_slot.free();
            return Err(e);
        }

        let mut splits = 0usize;
        let mut next_tris: CompactVec<([u32; 3], FaceMeta)> = match CompactVec::try_with_capacity(nt) {
            Ok(v) => v,
            Err(e) => {
                split_score.free();
                split_vid.free();
                split_slot.free();
                return Err(e);
            }
        };

        let mut ti = 0usize;
        while ti < nt {
            let (t, meta) = tris[ti];
            let slot = split_slot[ti];
            if slot < 3 {
                let sv = split_vid[ti];
                let s0 = usize::from(slot);
                let s1 = (s0 + 1) % 3;
                let s2 = (s0 + 2) % 3;
                let a = t[s0];
                let b = t[s1];
                let c = t[s2];
                // Split `(a, b, c)` along edge `a -> b` at `sv` into `(a, sv, c)` and `(sv, b, c)`.
                let t1 = canonical_tri([a, sv, c]);
                let t2 = canonical_tri([sv, b, c]);
                if let Err(e) = push_cap(&mut next_tris, (t1, meta)).and_then(|()| push_cap(&mut next_tris, (t2, meta))) {
                    next_tris.free();
                    split_score.free();
                    split_vid.free();
                    split_slot.free();
                    return Err(e);
                }
                splits += 1;
            } else if let Err(e) = push_cap(&mut next_tris, (t, meta)) {
                next_tris.free();
                split_score.free();
                split_vid.free();
                split_slot.free();
                return Err(e);
            }
            ti += 1;
        }

        split_score.free();
        split_vid.free();
        split_slot.free();

        if splits > 0 {
            tris.clear();
            for &item in next_tris.as_slice() {
                if let Err(e) = push_cap(tris, item) {
                    next_tris.free();
                    return Err(e);
                }
            }
        }
        next_tris.free();
        Ok(splits)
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
    let next_op = op.0.checked_add(1).ok_or(PolyError::InvalidParameter)?;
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
    let bounds = |t: &WorkTri| expand_aabb(t.aabb_min, t.aabb_max, PLANE_EPS);
    let bvh_a = match build_bvh(tris_a.as_slice(), bounds, scratch) {
        Ok(v) => v,
        Err(e) => {
            with alloc = scratch {
                tris_b.free();
                tris_a.free();
            }
            return Err(PolyError::Alloc(e));
        }
    };
    let bvh_b = match build_bvh(tris_b.as_slice(), bounds, scratch) {
        Ok(v) => v,
        Err(e) => {
            bvh_a.free(scratch);
            with alloc = scratch {
                tris_b.free();
                tris_a.free();
            }
            return Err(PolyError::Alloc(e));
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
                            [points[0], points[2], points[1]]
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
    bvh_b.free(scratch);
    bvh_a.free(scratch);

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
