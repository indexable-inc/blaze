//! Deterministic IEEE-754 `f64` 2D/3D geometry helpers, polygon ear-clipping with hole
//! bridging. Zero `as` casts, zero recursion, zero `core::fmt`.

#![blaze::sans_io]

use core::cmp::Ordering;
use crate::PolyError;

use blaze_int::idx;
use blaze_math::{abs, atan2, sqrt};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, AllocFailure};

/// Ear clipping is quadratic in the ring size, including repeated bridge endpoints.
pub(crate) const MAX_RING_VERTICES: usize = 16_384;

/// Validate the largest intermediate ring and return (input points, cap triangles).
pub(crate) fn polygon_size<T>(outer_len: usize, holes: &[&[T]]) -> Result<(usize, usize), PolyError> {
    if !(3..=MAX_RING_VERTICES).contains(&outer_len) {
        return Err(PolyError::InvalidParameter);
    }
    // A bridge adds two copies of existing vertices to the ear-clipping ring.
    let bridges = holes.len().checked_mul(2).ok_or(PolyError::InvalidParameter)?;
    let mut total = outer_len;
    for hole in holes {
        total = total.checked_add(hole.len()).ok_or(PolyError::InvalidParameter)?;
        if hole.len() < 3 || total.saturating_add(bridges) > MAX_RING_VERTICES {
            return Err(PolyError::InvalidParameter);
        }
    }
    let triangles = total.checked_add(bridges).and_then(|n| n.checked_sub(2)).ok_or(PolyError::InvalidParameter)?;
    Ok((total, triangles))
}

/// Converts a bounded mesh/polygon length into `u32` (zero `as` casts).
#[inline]
pub(crate) fn u32_len(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// Adjacent slots in a cyclic face or clipping ring.
#[inline]
pub(crate) fn ring_neighbors(k: usize, n: usize) -> Result<(usize, usize), PolyError> {
    if k >= n {
        return Err(PolyError::InvalidVertexIndex);
    }
    let prev = (if k == 0 { n } else { k }).checked_sub(1).ok_or(PolyError::InvalidVertexIndex)?;
    let next = k.checked_add(1).ok_or(PolyError::InvalidVertexIndex)?;
    Ok((prev, if next == n { 0 } else { next }))
}

/// Resolve a local mesh index before copying the element.
#[inline]
pub(crate) fn item<T: Copy>(slice: &[T], index: usize) -> Result<T, PolyError> {
    slice.get(index).copied().ok_or(PolyError::InvalidVertexIndex)
}

/// Push into a `CompactVec` returning `AllocFailure` on refusal.
#[inline]
pub(crate) fn push_cap<T: Copy>(v: &mut CompactVec<T>, x: T) -> Result<(), AllocFailure>
using alloc: Alloc<'_>
{
    match v.try_push(x) {
        Ok(()) => Ok(()),
        Err(refused) => Err(refused.why),
    }
}

/// Canonical positive zero for a single `f64`.
#[inline]
pub(crate) fn plus_zero(x: f64) -> f64 {
    if x == 0.0 { 0.0 } else { x }
}

/// Canonical positive zero for a 3D point.
#[inline]
pub(crate) fn plus_zero_p3(p: [f64; 3]) -> [f64; 3] {
    p.map(plus_zero)
}

/// Deterministic total ordering on `[f64; 3]` (lexicographic IEEE `totalOrder`).
#[inline]
pub(crate) fn total_cmp_p3(a: [f64; 3], b: [f64; 3]) -> Ordering {
    let [ax, ay, az] = plus_zero_p3(a);
    let [bx, by, bz] = plus_zero_p3(b);
    ax.total_cmp(&bx)
        .then_with(|| ay.total_cmp(&by))
        .then_with(|| az.total_cmp(&bz))
}

#[inline]
pub(crate) fn add(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    [ax + bx, ay + by, az + bz]
}

#[inline]
pub(crate) fn sub(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    [ax - bx, ay - by, az - bz]
}

#[inline]
pub(crate) fn scale(a: [f64; 3], s: f64) -> [f64; 3] {
    a.map(|v| v * s)
}

#[inline]
pub(crate) fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    ax * bx + ay * by + az * bz
}

#[inline]
pub(crate) fn cross(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    [
        ay * bz - az * by,
        az * bx - ax * bz,
        ax * by - ay * bx,
    ]
}

#[inline]
pub(crate) fn len_sq(a: [f64; 3]) -> f64 {
    dot(a, a)
}

#[inline]
pub(crate) fn len(a: [f64; 3]) -> f64 {
    let squared = len_sq(a);
    if squared.is_normal() || !is_finite_p3(a) {
        return sqrt(squared);
    }
    // Area vectors can be finite even when their squared norm overflows.
    let [x, y, z] = a;
    let m = abs(x).max(abs(y)).max(abs(z));
    if m == 0.0 {
        return 0.0;
    }
    m * sqrt(len_sq(a.map(|v| v / m)))
}

#[inline]
pub(crate) fn dist_sq(a: [f64; 3], b: [f64; 3]) -> f64 {
    len_sq(sub(a, b))
}

#[inline]
pub(crate) fn lerp(a: [f64; 3], b: [f64; 3], t: f64) -> [f64; 3] {
    let [ax, ay, az] = a;
    let [bx, by, bz] = b;
    [
        ax + (bx - ax) * t,
        ay + (by - ay) * t,
        az + (bz - az) * t,
    ]
}

#[inline]
pub(crate) fn unit(a: [f64; 3]) -> Option<[f64; 3]> {
    let squared = len_sq(a);
    if squared.is_normal() {
        return Some(scale(a, 1.0 / sqrt(squared)));
    }
    if !is_finite_p3(a) {
        return None;
    }
    let [x, y, z] = a;
    let m = abs(x).max(abs(y)).max(abs(z));
    if m == 0.0 {
        return None;
    }
    // Divide directly since the reciprocal of a subnormal may overflow.
    let scaled = a.map(|v| v / m);
    Some(scale(scaled, 1.0 / len(scaled)))
}

#[inline]
pub(crate) fn is_finite_p3(p: [f64; 3]) -> bool {
    p.into_iter().all(f64::is_finite)
}

/// Newell's method for an n-gon's area-weighted normal vector (twice the area vector).
pub(crate) fn polygon_area_vec(verts: &[[f64; 3]], face: &[u32]) -> [f64; 3] {
    let &[first, _, _, ..] = face else {
        return [0.0; 3];
    };
    // Translate before accumulating products so a distant origin cannot
    // dominate the differences that determine the face normal.
    let Some(&origin) = verts.get(idx(first)) else {
        return [0.0; 3];
    };
    let (mut x, mut y, mut z) = (0.0, 0.0, 0.0);
    let mut p = [0.0; 3];
    for &vi in face.iter().skip(1).chain(core::iter::once(&first)) {
        let Some(&vertex) = verts.get(idx(vi)) else {
            return [0.0; 3];
        };
        let [px, py, pz] = p;
        let q = sub(vertex, origin);
        let [qx, qy, qz] = q;
        x += (py - qy) * (pz + qz);
        y += (pz - qz) * (px + qx);
        z += (px - qx) * (py + qy);
        p = q;
    }
    [x, y, z]
}

/// Unit normal of a polygon face via Newell's method.
pub(crate) fn polygon_normal(verts: &[[f64; 3]], face: &[u32]) -> Option<[f64; 3]> {
    unit(polygon_area_vec(verts, face))
}

/// Centroid of a polygon face (average of vertices).
pub(crate) fn polygon_centroid(verts: &[[f64; 3]], face: &[u32]) -> [f64; 3] {
    let n = face.len();
    if n == 0 {
        return [0.0, 0.0, 0.0];
    }
    let mut s = [0.0; 3];
    for &vi in face {
        let Some(&p) = verts.get(idx(vi)) else {
            return [0.0; 3];
        };
        s = add(s, p);
    }
    let count = f64::from(u32_len(n));
    if is_finite_p3(s) {
        return scale(s, 1.0 / count);
    }
    // Accumulate in a bounded interval even if the unscaled sum overflows.
    let mut magnitude = [0.0_f64; 3];
    for &vi in face {
        let Some(&p) = verts.get(idx(vi)) else {
            return [0.0; 3];
        };
        for (m, v) in magnitude.iter_mut().zip(p) {
            *m = (*m).max(abs(v));
        }
    }
    s = [0.0; 3];
    for &vi in face {
        let Some(&p) = verts.get(idx(vi)) else {
            return [0.0; 3];
        };
        for ((sum, v), m) in s.iter_mut().zip(p).zip(magnitude) {
            if m > 0.0 {
                *sum += v / m;
            }
        }
    }
    for (sum, m) in s.iter_mut().zip(magnitude) {
        *sum = (*sum / count) * m;
    }
    s
}

/// Right-handed orthonormal basis `(u, v)` in the plane perpendicular to unit normal `n`,
/// such that `cross(u, v) == n`.
pub(crate) fn plane_basis(n: [f64; 3]) -> ([f64; 3], [f64; 3]) {
    let [nx, _, _] = n;
    let helper = if abs(nx) < 0.9 { [1.0, 0.0, 0.0] } else { [0.0, 1.0, 0.0] };
    // The helper's absolute dot with the unit normal is at most 0.9,
    // so the squared cross length is at least 1 - 0.9².
    let axis = cross(helper, n);
    let u = scale(axis, 1.0 / len(axis));
    let v = cross(n, u);
    (u, v)
}

/// 2D cross product `(b - a) x (c - a)`.
#[inline]
pub(crate) fn cross2(a: [f64; 2], b: [f64; 2], c: [f64; 2]) -> f64 {
    let [ax, ay] = a;
    let [bx, by] = b;
    let [cx, cy] = c;
    (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
}

/// Twice the signed area of a 2D polygon (positive for CCW, negative for CW).
pub(crate) fn signed_area2(pts: &[[f64; 2]]) -> f64 {
    let &[origin, _, _, ..] = pts else {
        return 0.0;
    };
    let mut sum = 0.0;
    for (&a, &b) in pts.iter().zip(pts.iter().cycle().skip(1)) {
        sum += cross2(origin, a, b);
    }
    sum
}

/// Point-in-triangle test in 2D (inclusive of edges, assuming CCW triangle `a, b, c`).
#[inline]
pub(crate) fn point_in_tri2(p: [f64; 2], a: [f64; 2], b: [f64; 2], c: [f64; 2]) -> bool {
    let eps = -1e-12;
    cross2(a, b, p) >= eps && cross2(b, c, p) >= eps && cross2(c, a, p) >= eps
}

/// Both ray tests bracket y, bounding the ratio even on subnormal spans.
fn crossing_x(a: [f64; 2], b: [f64; 2], y: f64) -> Option<f64> {
    let [ax, ay] = a;
    let [bx, by] = b;
    let dy = by - ay;
    if dy == 0.0 || !dy.is_finite() {
        return None;
    }
    let t = (y - ay) / dy;
    if !(0.0..=1.0).contains(&t) {
        return None;
    }
    let x = ax + t * (bx - ax);
    x.is_finite().then_some(x)
}

/// Point-in-polygon test in 2D via ray-crossing parity.
pub(crate) fn point_in_poly2(p: [f64; 2], poly: &[[f64; 2]]) -> bool {
    let &[_, _, .., mut prev] = poly else {
        return false;
    };
    let [x, y] = p;
    let mut inside = false;
    for &current in poly {
        let [_, cy] = current;
        let [_, py] = prev;
        if (cy > y) != (py > y) {
            let Some(x_int) = crossing_x(prev, current, y) else {
                return false;
            };
            if x < x_int {
                inside = !inside;
            }
        }
        prev = current;
    }
    inside
}

/// Ear clipping of a CCW ring. Only the two neighbours of a cut change
/// triangles. Other ears lose at most one blocker, giving O(n²) total work.
fn ear_clip_2d(
    pts2: &[[f64; 2]],
    ring_ids: &[u32],
    out: &mut CompactVec<[u32; 3]>,
    alloc: Alloc<'_>,
) -> Result<(), PolyError> {
    if pts2.len() != ring_ids.len() || ring_ids.len() < 3 {
        return Err(PolyError::DegenerateFace);
    }
    if ring_ids.len() > MAX_RING_VERTICES {
        return Err(PolyError::InvalidParameter);
    }
    // Keep coordinates and IDs together as cuts move the remaining vertices.
    #[derive(Clone, Copy)]
    struct Ear {
        p: [f64; 2],
        id: u32,
        blockers: Option<usize>,
    }
    with alloc = alloc {
        let mut active: CompactVec<Ear> = CompactVec::try_with_capacity(ring_ids.len())?;
        let result = (|| -> Result<(), PolyError> {
            for (&p, &id) in pts2.iter().zip(ring_ids) {
                push_cap(&mut active, Ear { p, id, blockers: None })?;
            }
            let mut removed: Option<Ear> = None;
            for _ in 3..ring_ids.len() {
                let m = active.len();
                if m < 4 {
                    return Err(PolyError::DegenerateFace);
                }
                let mut best = None;
                let mut best_score = -1.0;
                for k in 0..m {
                    let (prev, next) = ring_neighbors(k, m)?;
                    let left = item(active.as_slice(), prev)?;
                    let center = item(active.as_slice(), k)?;
                    let right = item(active.as_slice(), next)?;
                    let (a, b, c) = (left.p, center.p, right.p);
                    let area = cross2(a, b, c);
                    if !area.is_finite() {
                        return Err(PolyError::NonFiniteCoordinate);
                    }
                    if area > 0.0 {
                        // A bridge repeats its endpoints. They are the same
                        // vertices, whereas distinct collinear points block a cut.
                        let blocks = |v: Ear| {
                            v.id != left.id && v.id != center.id && v.id != right.id
                                && cross2(a, b, v.p) >= 0.0
                                && cross2(b, c, v.p) >= 0.0
                                && cross2(c, a, v.p) >= 0.0
                        };
                        let blockers = match (center.blockers, removed) {
                            (Some(count), Some(v)) => count.checked_sub(usize::from(blocks(v)))
                                .ok_or(PolyError::DegenerateFace)?,
                            (None, None) | (None, Some(_)) | (Some(_), None) => {
                                active.as_slice().iter().filter(|&&v| blocks(v)).count()
                            }
                        };
                        active.as_mut_slice().get_mut(k).ok_or(PolyError::DegenerateFace)?.blockers = Some(blockers);
                        if blockers == 0 {
                            let squared = |[px, py]: [f64; 2], [qx, qy]: [f64; 2]| {
                                let dx = px - qx;
                                let dy = py - qy;
                                dx * dx + dy * dy
                            };
                            let perimeter = squared(a, b) + squared(b, c) + squared(c, a);
                            if !perimeter.is_finite() || perimeter == 0.0 {
                                return Err(PolyError::NonFiniteCoordinate);
                            }
                            let score = area / perimeter;
                            if score > best_score {
                                best = Some((k, prev, [left.id, center.id, right.id]));
                                best_score = score;
                            }
                        }
                    }
                }
                let (cut, prev, triangle) = best.ok_or(PolyError::DegenerateFace)?;
                push_cap(out, triangle)?;
                for pos in [prev, ring_neighbors(cut, m)?.1] {
                    active.as_mut_slice().get_mut(pos).ok_or(PolyError::DegenerateFace)?.blockers = None;
                }
                // `cut` was resolved in this iteration, before any removal.
                removed = Some(active.remove_shift(cut));
            }
            let [a, b, c] = active.as_slice() else {
                return Err(PolyError::DegenerateFace);
            };
            let area = cross2(a.p, b.p, c.p);
            if !area.is_finite() || area <= 0.0 {
                return Err(PolyError::DegenerateFace);
            }
            push_cap(out, [a.id, b.id, c.id])?;
            Ok(())
        })();
        active.free();
        result
    }
}

/// Find the outer endpoint of a mutually visible bridge from a hole's rightmost vertex.
fn bridge_position(
    points: &[[f64; 2]],
    ring: &[usize],
    hole_vertex: usize,
) -> Result<usize, PolyError> {
    let m = item(points, hole_vertex)?;
    let [mx, my] = m;
    let mut best_x = f64::INFINITY;
    let mut hit = None;
    for (i, (&a_id, &b_id)) in ring.iter().zip(ring.iter().cycle().skip(1)).enumerate() {
        let a = item(points, a_id)?;
        let b = item(points, b_id)?;
        let [ax, ay] = a;
        let [bx, by] = b;
        if ay < by && my >= ay && my <= by {
            let x = crossing_x(a, b, my).ok_or(PolyError::NonFiniteCoordinate)?;
            if x >= mx - 1e-12 && x < best_x {
                best_x = x;
                hit = Some(if ax >= bx { i } else { ring_neighbors(i, ring.len())?.1 });
            }
        }
    }
    let mut bridge = hit.ok_or(PolyError::DegenerateFace)?;
    let endpoint = item(ring, bridge)?;
    let p = item(points, endpoint)?;
    let intersection = [best_x, my];
    let area = cross2(m, intersection, p);
    if !area.is_finite() {
        return Err(PolyError::NonFiniteCoordinate);
    }
    if abs(area) > 1e-13 {
        let (b, c) = if area > 0.0 { (intersection, p) } else { (p, intersection) };
        let mut best_angle = f64::INFINITY;
        let mut best_dist = f64::INFINITY;
        for (k, &id) in ring.iter().enumerate() {
            if id != endpoint && id != hole_vertex {
                let q = item(points, id)?;
                if point_in_tri2(q, m, b, c) {
                    let (prev, next) = ring_neighbors(k, ring.len())?;
                    let prev_q = item(points, item(ring, prev)?)?;
                    let next_q = item(points, item(ring, next)?)?;
                    if cross2(prev_q, q, next_q) <= 1e-12 {
                        let [qx, qy] = q;
                        let dx = qx - mx;
                        let dy = qy - my;
                        let ang = abs(atan2(dy, dx));
                        let d = dx * dx + dy * dy;
                        if ang < best_angle - 1e-12 || (abs(ang - best_angle) <= 1e-12 && d < best_dist) {
                            best_angle = ang;
                            best_dist = d;
                            bridge = k;
                        }
                    }
                }
            }
        }
    }
    Ok(bridge)
}

/// Bridges an outer CCW 2D polygon with zero or more CW 2D hole polygons into a single
/// simple 2D polygon using Eberly's rightmost-vertex mutually-visible bridge algorithm,
/// then ear-clips it into triangles over `local_to_global`.
pub(crate) fn triangulate_polygon_with_holes(
    all_pts2: &[[f64; 2]],
    outer_local: &[usize],
    holes_local: &[&[usize]],
    local_to_global: &[u32],
    out: &mut CompactVec<[u32; 3]>,
    alloc: Alloc<'_>,
) -> Result<(), PolyError> {
    let (_, triangles) = polygon_size(outer_local.len(), holes_local)?;
    let ring_len = triangles.checked_add(2).ok_or(PolyError::InvalidParameter)?;
    if all_pts2.len() != local_to_global.len() {
        return Err(PolyError::InvalidVertexIndex);
    }
    for &i in outer_local.iter().chain(holes_local.iter().flat_map(|h| h.iter())) {
        let [x, y] = item(all_pts2, i)?;
        if !x.is_finite() || !y.is_finite() {
            return Err(PolyError::NonFiniteCoordinate);
        }
    }
    with alloc = alloc {
        let mut combined = CompactVec::try_with_capacity(ring_len)?;
        let mut next = CompactVec::new();
        let mut hole_order = CompactVec::new();
        let mut ring_pts2 = CompactVec::new();
        let mut ring_global = CompactVec::new();
        let result = (|| -> Result<(), PolyError> {
            combined.try_extend_from_slice(outer_local)?;
            if !holes_local.is_empty() {
                next.try_reserve_exact(ring_len)?;
            }
            hole_order.try_reserve_exact(holes_local.len())?;
            for (hi, &hole) in holes_local.iter().enumerate() {
                let mut max_pos = 0usize;
                let [mut bx, mut by] = item(all_pts2, *hole.first().ok_or(PolyError::DegenerateFace)?)?;
                for (k, &v) in hole.iter().enumerate().skip(1) {
                    let [x, y] = item(all_pts2, v)?;
                    if x.total_cmp(&bx).then_with(|| y.total_cmp(&by)) == Ordering::Greater {
                        max_pos = k;
                        bx = x;
                        by = y;
                    }
                }
                push_cap(&mut hole_order, (hi, max_pos, bx, by))?;
            }
            hole_order.as_mut_slice().sort_unstable_by(|&(a, _, ax, ay), &(b, _, bx, by)| {
                bx.total_cmp(&ax).then_with(|| by.total_cmp(&ay)).then_with(|| a.cmp(&b))
            });

            for &(hi, start, _, _) in hole_order.as_slice() {
                let hole = item(holes_local, hi)?;
                let bridge = bridge_position(all_pts2, combined.as_slice(), item(hole, start)?)?;
                let ring = combined.as_slice();
                // Repeat both endpoints when returning from the hole to the outer ring.
                next.clear();
                next.try_extend_from_slice(ring.get(..=bridge).ok_or(PolyError::DegenerateFace)?)?;
                next.try_extend_from_slice(hole.get(start..).ok_or(PolyError::DegenerateFace)?)?;
                next.try_extend_from_slice(hole.get(..=start).ok_or(PolyError::DegenerateFace)?)?;
                next.try_extend_from_slice(ring.get(bridge..).ok_or(PolyError::DegenerateFace)?)?;
                blaze_own::swap_linear(&mut combined, &mut next);
            }
            ring_pts2.try_reserve_exact(ring_len)?;
            ring_global.try_reserve_exact(ring_len)?;
            for &loc in combined.as_slice() {
                push_cap(&mut ring_pts2, item(all_pts2, loc)?)?;
                push_cap(&mut ring_global, item(local_to_global, loc)?)?;
            }
            ear_clip_2d(ring_pts2.as_slice(), ring_global.as_slice(), out, alloc)
        })();
        ring_pts2.free();
        ring_global.free();
        hole_order.free();
        next.free();
        combined.free();
        result
    }
}

/// Triangulate a single 3D planar (possibly concave) n-gon face into `[u32; 3]` triangles.
pub(crate) fn triangulate_face_3d(
    verts: &[[f64; 3]],
    face: &[u32],
    out: &mut CompactVec<[u32; 3]>,
    alloc: Alloc<'_>,
) -> Result<(), PolyError> {
    let n = face.len();
    if n < 3 {
        return Err(PolyError::DegenerateFace);
    }
    if n > MAX_RING_VERTICES {
        return Err(PolyError::InvalidParameter);
    }
    if face.iter().any(|&v| idx(v) >= verts.len()) {
        return Err(PolyError::InvalidVertexIndex);
    }
    let normal = polygon_normal(verts, face).ok_or(PolyError::DegenerateFace)?;
    if let &[a, b, c] = face {
        with alloc = alloc {
            push_cap(out, [a, b, c])?;
        }
        return Ok(());
    }
    let origin = item(verts, idx(*face.first().ok_or(PolyError::DegenerateFace)?))?;
    let (u, v) = plane_basis(normal);
    with alloc = alloc {
        let mut pts2: CompactVec<[f64; 2]> = CompactVec::try_with_capacity(n)?;
        let result = (|| -> Result<(), PolyError> {
            for &id in face {
                let rel = sub(item(verts, idx(id))?, origin);
                push_cap(&mut pts2, [dot(rel, u), dot(rel, v)])?;
            }
            ear_clip_2d(pts2.as_slice(), face, out, alloc)
        })();
        pts2.free();
        result
    }
}
