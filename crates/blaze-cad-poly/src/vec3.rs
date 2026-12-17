//! Deterministic IEEE-754 `f64` 2D/3D geometry helpers, polygon ear-clipping with hole
//! bridging. Zero `as` casts, zero recursion, zero `core::fmt`.

#![blaze::sans_io]

use core::cmp::Ordering;
use crate::PolyError;

use blaze_int::{Int, idx};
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
    Ok((total, total + bridges - 2))
}

/// Converts a bounded mesh/polygon length into `u32` (zero `as` casts).
#[inline]
pub(crate) fn u32_len(n: usize) -> u32 {
    n.narrow_or_stop::<u32>()
}

/// Push into a `CompactVec` returning `AllocFailure` on refusal.
#[inline]
pub(crate) fn push_cap<T>(v: &mut CompactVec<T>, x: T) -> Result<(), AllocFailure>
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
    [plus_zero(p[0]), plus_zero(p[1]), plus_zero(p[2])]
}

/// Deterministic total ordering on `[f64; 3]` (lexicographic IEEE `totalOrder`).
#[inline]
pub(crate) fn total_cmp_p3(a: [f64; 3], b: [f64; 3]) -> Ordering {
    let a = plus_zero_p3(a);
    let b = plus_zero_p3(b);
    a[0].total_cmp(&b[0])
        .then_with(|| a[1].total_cmp(&b[1]))
        .then_with(|| a[2].total_cmp(&b[2]))
}

#[inline]
pub(crate) fn add(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
}

#[inline]
pub(crate) fn sub(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}

#[inline]
pub(crate) fn scale(a: [f64; 3], s: f64) -> [f64; 3] {
    [a[0] * s, a[1] * s, a[2] * s]
}

#[inline]
pub(crate) fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

#[inline]
pub(crate) fn cross(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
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
    let m = abs(a[0]).max(abs(a[1])).max(abs(a[2]));
    if m == 0.0 {
        return 0.0;
    }
    m * sqrt(len_sq([a[0] / m, a[1] / m, a[2] / m]))
}

#[inline]
pub(crate) fn dist_sq(a: [f64; 3], b: [f64; 3]) -> f64 {
    len_sq(sub(a, b))
}

#[inline]
pub(crate) fn lerp(a: [f64; 3], b: [f64; 3], t: f64) -> [f64; 3] {
    [
        a[0] + (b[0] - a[0]) * t,
        a[1] + (b[1] - a[1]) * t,
        a[2] + (b[2] - a[2]) * t,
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
    let m = abs(a[0]).max(abs(a[1])).max(abs(a[2]));
    if m == 0.0 {
        return None;
    }
    // Divide directly since the reciprocal of a subnormal may overflow.
    let scaled = [a[0] / m, a[1] / m, a[2] / m];
    Some(scale(scaled, 1.0 / len(scaled)))
}

#[inline]
pub(crate) fn is_finite_p3(p: [f64; 3]) -> bool {
    p[0].is_finite() && p[1].is_finite() && p[2].is_finite()
}

/// Newell's method for an n-gon's area-weighted normal vector (twice the area vector).
pub(crate) fn polygon_area_vec(verts: &[[f64; 3]], face: &[u32]) -> [f64; 3] {
    let n = face.len();
    if n < 3 {
        return [0.0, 0.0, 0.0];
    }
    // Translate before accumulating products so a distant origin cannot
    // dominate the differences that determine the face normal.
    let origin = verts[idx(face[0])];
    let mut sum = [0.0, 0.0, 0.0];
    let mut i = 0usize;
    while i < n {
        let p = sub(verts[idx(face[i])], origin);
        let q = sub(verts[idx(face[(i + 1) % n])], origin);
        sum[0] += (p[1] - q[1]) * (p[2] + q[2]);
        sum[1] += (p[2] - q[2]) * (p[0] + q[0]);
        sum[2] += (p[0] - q[0]) * (p[1] + q[1]);
        i += 1;
    }
    sum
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
    let mut s = [0.0, 0.0, 0.0];
    for &vi in face {
        s = add(s, verts[idx(vi)]);
    }
    if is_finite_p3(s) {
        return scale(s, 1.0 / f64::from(u32_len(n)));
    }
    // Accumulate in a bounded interval even if the unscaled sum overflows.
    for axis in 0..3 {
        let mut magnitude = 0.0_f64;
        for &vi in face {
            magnitude = magnitude.max(abs(verts[idx(vi)][axis]));
        }
        s[axis] = 0.0;
        if magnitude > 0.0 {
            for &vi in face {
                s[axis] += verts[idx(vi)][axis] / magnitude;
            }
            s[axis] = (s[axis] / f64::from(u32_len(n))) * magnitude;
        }
    }
    s
}

/// Right-handed orthonormal basis `(u, v)` in the plane perpendicular to unit normal `n`,
/// such that `cross(u, v) == n`.
pub(crate) fn plane_basis(n: [f64; 3]) -> ([f64; 3], [f64; 3]) {
    let helper = if abs(n[0]) < 0.9 { [1.0, 0.0, 0.0] } else { [0.0, 1.0, 0.0] };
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
    (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
}

/// Twice the signed area of a 2D polygon (positive for CCW, negative for CW).
pub(crate) fn signed_area2(pts: &[[f64; 2]]) -> f64 {
    let n = pts.len();
    if n < 3 {
        return 0.0;
    }
    let mut sum = 0.0;
    let mut i = 0usize;
    while i < n {
        let a = pts[i];
        let b = pts[(i + 1) % n];
        sum += cross2(pts[0], a, b);
        i += 1;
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
    let dy = b[1] - a[1];
    if dy == 0.0 || !dy.is_finite() {
        return None;
    }
    let t = (y - a[1]) / dy;
    if !(0.0..=1.0).contains(&t) {
        return None;
    }
    let x = a[0] + t * (b[0] - a[0]);
    x.is_finite().then_some(x)
}

/// Point-in-polygon test in 2D via ray-crossing parity.
pub(crate) fn point_in_poly2(p: [f64; 2], poly: &[[f64; 2]]) -> bool {
    let n = poly.len();
    if n < 3 {
        return false;
    }
    let mut inside = false;
    let mut i = 0usize;
    let mut j = n - 1;
    while i < n {
        let pi = poly[i];
        let pj = poly[j];
        let crosses_y = (pi[1] > p[1]) != (pj[1] > p[1]);
        if crosses_y {
            let Some(x_int) = crossing_x(pj, pi, p[1]) else {
                return false;
            };
            if p[0] < x_int {
                inside = !inside;
            }
        }
        j = i;
        i += 1;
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
    with alloc = alloc {
        let mut active: CompactVec<(usize, Option<usize>)> = CompactVec::try_with_capacity(ring_ids.len())?;
        let result = (|| -> Result<(), PolyError> {
            for i in 0..ring_ids.len() {
                push_cap(&mut active, (i, None))?;
            }
            let mut removed: Option<usize> = None;
            for _ in 0..ring_ids.len() - 3 {
                let m = active.len();
                let mut best = None;
                let mut best_score = -1.0;
                for k in 0..m {
                    let prev = if k == 0 { m - 1 } else { k - 1 };
                    let ia = active[prev].0;
                    let ib = active[k].0;
                    let ic = active[(k + 1) % m].0;
                    let a = pts2[ia];
                    let b = pts2[ib];
                    let c = pts2[ic];
                    let area = cross2(a, b, c);
                    if !area.is_finite() {
                        return Err(PolyError::NonFiniteCoordinate);
                    }
                    if area > 0.0 {
                        // A bridge repeats its endpoints. They are the same
                        // vertices, whereas distinct collinear points block a cut.
                        let blocks = |j: usize| {
                            let id = ring_ids[j];
                            id != ring_ids[ia] && id != ring_ids[ib] && id != ring_ids[ic]
                                && cross2(a, b, pts2[j]) >= 0.0
                                && cross2(b, c, pts2[j]) >= 0.0
                                && cross2(c, a, pts2[j]) >= 0.0
                        };
                        let blockers = match (active[k].1, removed) {
                            (Some(count), Some(j)) => count.checked_sub(usize::from(blocks(j)))
                                .ok_or(PolyError::DegenerateFace)?,
                            (None, None) | (None, Some(_)) | (Some(_), None) => {
                                active.as_slice().iter().filter(|entry| blocks(entry.0)).count()
                            }
                        };
                        active.as_mut_slice()[k].1 = Some(blockers);
                        if blockers == 0 {
                            let squared = |p: [f64; 2], q: [f64; 2]| {
                                let dx = p[0] - q[0];
                                let dy = p[1] - q[1];
                                dx * dx + dy * dy
                            };
                            let perimeter = squared(a, b) + squared(b, c) + squared(c, a);
                            if !perimeter.is_finite() || perimeter == 0.0 {
                                return Err(PolyError::NonFiniteCoordinate);
                            }
                            let score = area / perimeter;
                            if score > best_score {
                                best = Some((k, prev, [ring_ids[ia], ring_ids[ib], ring_ids[ic]]));
                                best_score = score;
                            }
                        }
                    }
                }
                let (cut, prev, triangle) = best.ok_or(PolyError::DegenerateFace)?;
                push_cap(out, triangle)?;
                removed = Some(active[cut].0);
                active.as_mut_slice()[prev].1 = None;
                active.as_mut_slice()[(cut + 1) % m].1 = None;
                let _ = active.remove_shift(cut);
            }
            let a = active[0].0;
            let b = active[1].0;
            let c = active[2].0;
            let area = cross2(pts2[a], pts2[b], pts2[c]);
            if !area.is_finite() || area <= 0.0 {
                return Err(PolyError::DegenerateFace);
            }
            push_cap(out, [ring_ids[a], ring_ids[b], ring_ids[c]])?;
            Ok(())
        })();
        active.free();
        result
    }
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
    polygon_size(outer_local.len(), holes_local)?;
    if all_pts2.len() != local_to_global.len() {
        return Err(PolyError::InvalidVertexIndex);
    }
    for &i in outer_local.iter().chain(holes_local.iter().flat_map(|h| h.iter())) {
        let p = all_pts2.get(i).ok_or(PolyError::InvalidVertexIndex)?;
        if !p[0].is_finite() || !p[1].is_finite() {
            return Err(PolyError::NonFiniteCoordinate);
        }
    }
    with alloc = alloc {
        let mut combined: CompactVec<usize> = CompactVec::try_with_capacity(outer_local.len())?;
        for &v in outer_local {
            if let Err(e) = push_cap(&mut combined, v) {
                combined.free();
                return Err(PolyError::Alloc(e));
            }
        }

        let mut hole_order: CompactVec<(usize, usize)> = match CompactVec::try_with_capacity(holes_local.len()) {
            Ok(v) => v,
            Err(e) => {
                combined.free();
                return Err(PolyError::Alloc(e));
            }
        };
        let mut hi = 0usize;
        while hi < holes_local.len() {
            let hole = holes_local[hi];
            let mut max_pos = 0usize;
            let mut k = 1usize;
            while k < hole.len() {
                let cur = all_pts2[hole[k]];
                let best = all_pts2[hole[max_pos]];
                let cmp = cur[0].total_cmp(&best[0]).then_with(|| cur[1].total_cmp(&best[1]));
                if cmp == Ordering::Greater {
                    max_pos = k;
                }
                k += 1;
            }
            if let Err(e) = push_cap(&mut hole_order, (hi, max_pos)) {
                hole_order.free();
                combined.free();
                return Err(PolyError::Alloc(e));
            }
            hi += 1;
        }

        hole_order.sort_unstable_by(|&(a_hi, a_pos), &(b_hi, b_pos)| {
            let pa = all_pts2[holes_local[a_hi][a_pos]];
            let pb = all_pts2[holes_local[b_hi][b_pos]];
            pb[0]
                .total_cmp(&pa[0])
                .then_with(|| pb[1].total_cmp(&pa[1]))
                .then_with(|| a_hi.cmp(&b_hi))
        });

        let mut oi = 0usize;
        while oi < hole_order.len() {
            let (h_idx, max_pos) = hole_order[oi];
            let hole = holes_local[h_idx];
            let m_local = hole[max_pos];
            let m_pt = all_pts2[m_local];

            let clen = combined.len();
            let mut best_x = f64::INFINITY;
            let mut hit_edge_start = 0usize;
            let mut found_hit = false;

            let mut i = 0usize;
            while i < clen {
                let a_idx = combined[i];
                let b_idx = combined[(i + 1) % clen];
                let a = all_pts2[a_idx];
                let b = all_pts2[b_idx];
                let min_y = if a[1] < b[1] { a[1] } else { b[1] };
                let max_y = if a[1] > b[1] { a[1] } else { b[1] };
                if m_pt[1] >= min_y && m_pt[1] <= max_y && a[1] < b[1] {
                    let Some(x_int) = crossing_x(a, b, m_pt[1]) else {
                        hole_order.free();
                        combined.free();
                        return Err(PolyError::NonFiniteCoordinate);
                    };
                    if x_int >= m_pt[0] - 1e-12 && x_int < best_x {
                        best_x = x_int;
                        hit_edge_start = i;
                        found_hit = true;
                    }
                }
                i += 1;
            }

            if !found_hit {
                hole_order.free();
                combined.free();
                return Err(PolyError::DegenerateFace);
            }
            let i0 = hit_edge_start;
            let i1 = (hit_edge_start + 1) % clen;
            let p0 = all_pts2[combined[i0]];
            let p1 = all_pts2[combined[i1]];
            let mut bridge_pos = if p0[0] >= p1[0] { i0 } else { i1 };
            {
                let i_pt = [best_x, m_pt[1]];
                let p_pt = all_pts2[combined[bridge_pos]];
                let tri_area = cross2(m_pt, i_pt, p_pt);
                if abs(tri_area) > 1e-13 {
                    let (ta, tb, tc) = if tri_area > 0.0 { (m_pt, i_pt, p_pt) } else { (m_pt, p_pt, i_pt) };
                    let mut best_angle = f64::INFINITY;
                    let mut best_dist = f64::INFINITY;
                    let mut refined: Option<usize> = None;
                    let mut k = 0usize;
                    while k < clen {
                        let vk = combined[k];
                        if vk != combined[bridge_pos] && vk != m_local {
                            let q = all_pts2[vk];
                            if point_in_tri2(q, ta, tb, tc) {
                                let prev_q = all_pts2[combined[if k == 0 { clen - 1 } else { k - 1 }]];
                                let next_q = all_pts2[combined[(k + 1) % clen]];
                                if cross2(prev_q, q, next_q) <= 1e-12 {
                                    let dx = q[0] - m_pt[0];
                                    let dy = q[1] - m_pt[1];
                                    let ang = abs(atan2(dy, dx));
                                    let d = dx * dx + dy * dy;
                                    if ang < best_angle - 1e-12 || (abs(ang - best_angle) <= 1e-12 && d < best_dist) {
                                        best_angle = ang;
                                        best_dist = d;
                                        refined = Some(k);
                                    }
                                }
                            }
                        }
                        k += 1;
                    }
                    if let Some(rk) = refined {
                        bridge_pos = rk;
                    }
                }
            }

            let mut next_combined: CompactVec<usize> = match CompactVec::try_with_capacity(clen + hole.len() + 2) {
                Ok(v) => v,
                Err(e) => {
                    hole_order.free();
                    combined.free();
                    return Err(PolyError::Alloc(e));
                }
            };
            let mut k = 0usize;
            while k <= bridge_pos {
                if let Err(e) = push_cap(&mut next_combined, combined[k]) {
                    next_combined.free();
                    hole_order.free();
                    combined.free();
                    return Err(PolyError::Alloc(e));
                }
                k += 1;
            }
            let hlen = hole.len();
            let mut hk = 0usize;
            while hk <= hlen {
                let hv = hole[(max_pos + hk) % hlen];
                if let Err(e) = push_cap(&mut next_combined, hv) {
                    next_combined.free();
                    hole_order.free();
                    combined.free();
                    return Err(PolyError::Alloc(e));
                }
                hk += 1;
            }
            if let Err(e) = push_cap(&mut next_combined, combined[bridge_pos]) {
                next_combined.free();
                hole_order.free();
                combined.free();
                return Err(PolyError::Alloc(e));
            }
            let mut tail = bridge_pos + 1;
            while tail < clen {
                if let Err(e) = push_cap(&mut next_combined, combined[tail]) {
                    next_combined.free();
                    hole_order.free();
                    combined.free();
                    return Err(PolyError::Alloc(e));
                }
                tail += 1;
            }
            combined.free();
            combined = next_combined;
            oi += 1;
        }
        hole_order.free();

        let m = combined.len();
        let mut ring_pts2: CompactVec<[f64; 2]> = match CompactVec::try_with_capacity(m) {
            Ok(v) => v,
            Err(e) => {
                combined.free();
                return Err(PolyError::Alloc(e));
            }
        };
        let mut ring_global: CompactVec<u32> = match CompactVec::try_with_capacity(m) {
            Ok(v) => v,
            Err(e) => {
                ring_pts2.free();
                combined.free();
                return Err(PolyError::Alloc(e));
            }
        };
        let mut i = 0usize;
        while i < m {
            let loc = combined[i];
            if let Err(e) = push_cap(&mut ring_pts2, all_pts2[loc]) {
                ring_pts2.free();
                ring_global.free();
                combined.free();
                return Err(PolyError::Alloc(e));
            }
            if let Err(e) = push_cap(&mut ring_global, local_to_global[loc]) {
                ring_pts2.free();
                ring_global.free();
                combined.free();
                return Err(PolyError::Alloc(e));
            }
            i += 1;
        }
        combined.free();

        let res = ear_clip_2d(ring_pts2.as_slice(), ring_global.as_slice(), out, alloc);
        ring_pts2.free();
        ring_global.free();
        res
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
    if n == 3 {
        with alloc = alloc {
            push_cap(out, [face[0], face[1], face[2]])?;
        }
        return Ok(());
    }
    let origin = verts[idx(face[0])];
    let (u, v) = plane_basis(normal);
    with alloc = alloc {
        let mut pts2: CompactVec<[f64; 2]> = CompactVec::try_with_capacity(n)?;
        let mut i = 0usize;
        while i < n {
            let rel = sub(verts[idx(face[i])], origin);
            if let Err(e) = push_cap(&mut pts2, [dot(rel, u), dot(rel, v)]) {
                pts2.free();
                return Err(PolyError::Alloc(e));
            }
            i += 1;
        }
        let res = ear_clip_2d(pts2.as_slice(), face, out, alloc);
        pts2.free();
        res
    }
}
