//! Deterministic IEEE-754 `f64` 2D/3D geometry helpers, polygon ear-clipping with hole
//! bridging, and solid-angle math. Zero `as` casts, zero recursion, zero `core::fmt`.

#![blaze::sans_io]

use core::cmp::Ordering;

use blaze_int::{Int, idx};
use blaze_math::{abs, atan2, sqrt};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, AllocFailure};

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
pub(crate) fn neg(a: [f64; 3]) -> [f64; 3] {
    [-a[0], -a[1], -a[2]]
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
    sqrt(len_sq(a))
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
    let l = len(a);
    if l > 0.0 && l.is_finite() {
        Some(scale(a, 1.0 / l))
    } else {
        None
    }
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
    let mut sum = [0.0, 0.0, 0.0];
    let mut i = 0usize;
    while i < n {
        let p = verts[idx(face[i])];
        let q = verts[idx(face[(i + 1) % n])];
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
    scale(s, 1.0 / f64::from(u32_len(n)))
}

/// Right-handed orthonormal basis `(u, v)` in the plane perpendicular to unit normal `n`,
/// such that `cross(u, v) == n`.
pub(crate) fn plane_basis(n: [f64; 3]) -> ([f64; 3], [f64; 3]) {
    let helper = if abs(n[0]) < 0.9 { [1.0, 0.0, 0.0] } else { [0.0, 1.0, 0.0] };
    let u = match unit(cross(helper, n)) {
        Some(v) => v,
        None => [1.0, 0.0, 0.0],
    };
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
        sum += a[0] * b[1] - b[0] * a[1];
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
            let x_int = pj[0] + (p[1] - pj[1]) * (pi[0] - pj[0]) / (pi[1] - pj[1]);
            if p[0] < x_int {
                inside = !inside;
            }
        }
        j = i;
        i += 1;
    }
    inside
}

/// Exact solid angle subtended by oriented triangle `(a, b, c)` at query point `p`
/// (Van Oosterom & Strackee 1983). Divided by `4*pi`, summing over a closed outward
/// surface yields `1.0` inside and `0.0` outside.
pub(crate) fn tri_solid_angle(p: [f64; 3], a: [f64; 3], b: [f64; 3], c: [f64; 3]) -> f64 {
    let ra = sub(a, p);
    let rb = sub(b, p);
    let rc = sub(c, p);
    let la = len(ra);
    let lb = len(rb);
    let lc = len(rc);
    if la == 0.0 || lb == 0.0 || lc == 0.0 {
        return 0.0;
    }
    let num = dot(ra, cross(rb, rc));
    let den = la * lb * lc + dot(ra, rb) * lc + dot(rb, rc) * la + dot(rc, ra) * lb;
    2.0 * atan2(num, den)
}

/// Ear-clipping triangulation of a simple 2D CCW polygon whose vertices have associated 3D
/// indices `ring_ids` and 2D coordinates `pts2`. Appends `[u32; 3]` triangles into `out`.
/// Completely iterative, O(n^2) bounded, zero recursion.
pub(crate) fn ear_clip_2d(
    pts2: &[[f64; 2]],
    ring_ids: &[u32],
    out: &mut CompactVec<[u32; 3]>,
    alloc: Alloc<'_>,
) -> Result<(), AllocFailure> {
    let n = ring_ids.len();
    if n < 3 {
        return Ok(());
    }
    with alloc = alloc {
        if n == 3 {
            if ring_ids[0] != ring_ids[1] && ring_ids[1] != ring_ids[2] && ring_ids[0] != ring_ids[2] {
                push_cap(out, [ring_ids[0], ring_ids[1], ring_ids[2]])?;
            }
            return Ok(());
        }

        let mut active: CompactVec<usize> = CompactVec::try_with_capacity(n)?;
        let mut i = 0usize;
        while i < n {
            if let Err(e) = push_cap(&mut active, i) {
                active.free();
                return Err(e);
            }
            i += 1;
        }

        let max_iters = n.saturating_mul(2);
        let mut iters = 0usize;
        while active.len() > 3 && iters < max_iters {
            iters += 1;
            let m = active.len();
            let mut best_ear: Option<usize> = None;
            let mut best_score = -1.0;

            let mut k = 0usize;
            while k < m {
                let prev_k = if k == 0 { m - 1 } else { k - 1 };
                let next_k = if k + 1 == m { 0 } else { k + 1 };
                let ia = active[prev_k];
                let ib = active[k];
                let ic = active[next_k];
                let a = pts2[ia];
                let b = pts2[ib];
                let c = pts2[ic];
                let area2 = cross2(a, b, c);
                if area2 > 1e-13 {
                    let mut has_inside = false;
                    let mut j = 0usize;
                    while j < m {
                        let ij = active[j];
                        if ij != ia && ij != ib && ij != ic {
                            let pj = pts2[ij];
                            let same_a = abs(pj[0] - a[0]) < 1e-12 && abs(pj[1] - a[1]) < 1e-12;
                            let same_b = abs(pj[0] - b[0]) < 1e-12 && abs(pj[1] - b[1]) < 1e-12;
                            let same_c = abs(pj[0] - c[0]) < 1e-12 && abs(pj[1] - c[1]) < 1e-12;
                            if !same_a && !same_b && !same_c && point_in_tri2(pj, a, b, c) {
                                has_inside = true;
                                break;
                            }
                        }
                        j += 1;
                    }
                    if !has_inside {
                        let dx1 = b[0] - a[0];
                        let dy1 = b[1] - a[1];
                        let dx2 = c[0] - b[0];
                        let dy2 = c[1] - b[1];
                        let dx3 = a[0] - c[0];
                        let dy3 = a[1] - c[1];
                        let perim_sq = dx1 * dx1 + dy1 * dy1 + dx2 * dx2 + dy2 * dy2 + dx3 * dx3 + dy3 * dy3;
                        let score = if perim_sq > 0.0 { area2 / perim_sq } else { 0.0 };
                        if best_ear.is_none() || score > best_score {
                            best_ear = Some(k);
                            best_score = score;
                        }
                    }
                }
                k += 1;
            }

            let cut = match best_ear {
                Some(idx_ear) => idx_ear,
                None => {
                    let mut fallback = 0usize;
                    let mut best_a = f64::NEG_INFINITY;
                    let mut idx_scan = 0usize;
                    while idx_scan < m {
                        let prev_k = if idx_scan == 0 { m - 1 } else { idx_scan - 1 };
                        let next_k = if idx_scan + 1 == m { 0 } else { idx_scan + 1 };
                        let area2 = cross2(pts2[active[prev_k]], pts2[active[idx_scan]], pts2[active[next_k]]);
                        if area2 > best_a {
                            best_a = area2;
                            fallback = idx_scan;
                        }
                        idx_scan += 1;
                    }
                    fallback
                }
            };

            let prev_k = if cut == 0 { m - 1 } else { cut - 1 };
            let next_k = if cut + 1 == m { 0 } else { cut + 1 };
            let tri = [ring_ids[active[prev_k]], ring_ids[active[cut]], ring_ids[active[next_k]]];
            if tri[0] != tri[1] && tri[1] != tri[2] && tri[0] != tri[2] {
                if let Err(e) = push_cap(out, tri) {
                    active.free();
                    return Err(e);
                }
            }
            let _ = active.remove_shift(cut);
        }

        if active.len() == 3 {
            let tri = [ring_ids[active[0]], ring_ids[active[1]], ring_ids[active[2]]];
            if tri[0] != tri[1] && tri[1] != tri[2] && tri[0] != tri[2] {
                if let Err(e) = push_cap(out, tri) {
                    active.free();
                    return Err(e);
                }
            }
        }
        active.free();
    }
    Ok(())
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
) -> Result<(), AllocFailure> {
    with alloc = alloc {
        let mut combined: CompactVec<usize> = CompactVec::try_with_capacity(outer_local.len() + holes_local.len() * 8)?;
        for &v in outer_local {
            if let Err(e) = push_cap(&mut combined, v) {
                combined.free();
                return Err(e);
            }
        }

        let mut hole_order: CompactVec<(usize, usize)> = match CompactVec::try_with_capacity(holes_local.len()) {
            Ok(v) => v,
            Err(e) => {
                combined.free();
                return Err(e);
            }
        };
        let mut hi = 0usize;
        while hi < holes_local.len() {
            let hole = holes_local[hi];
            if hole.len() >= 3 {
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
                    return Err(e);
                }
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
                if m_pt[1] >= min_y && m_pt[1] <= max_y && abs(b[1] - a[1]) > 1e-14 && a[1] < b[1] {
                    let t = (m_pt[1] - a[1]) / (b[1] - a[1]);
                    if t >= 0.0 && t <= 1.0 {
                        let x_int = a[0] + t * (b[0] - a[0]);
                        if x_int >= m_pt[0] - 1e-12 && x_int < best_x {
                            best_x = x_int;
                            hit_edge_start = i;
                            found_hit = true;
                        }
                    }
                }
                i += 1;
            }

            let mut bridge_pos = if found_hit {
                let i0 = hit_edge_start;
                let i1 = (hit_edge_start + 1) % clen;
                let p0 = all_pts2[combined[i0]];
                let p1 = all_pts2[combined[i1]];
                if p0[0] >= p1[0] { i0 } else { i1 }
            } else {
                let mut best_pos = 0usize;
                let mut best_d = f64::INFINITY;
                let mut scan = 0usize;
                while scan < clen {
                    let q = all_pts2[combined[scan]];
                    let dx = q[0] - m_pt[0];
                    let dy = q[1] - m_pt[1];
                    let d = dx * dx + dy * dy;
                    if d < best_d {
                        best_d = d;
                        best_pos = scan;
                    }
                    scan += 1;
                }
                best_pos
            };

            if found_hit {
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
                    return Err(e);
                }
            };
            let mut k = 0usize;
            while k <= bridge_pos {
                if let Err(e) = push_cap(&mut next_combined, combined[k]) {
                    next_combined.free();
                    hole_order.free();
                    combined.free();
                    return Err(e);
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
                    return Err(e);
                }
                hk += 1;
            }
            if let Err(e) = push_cap(&mut next_combined, combined[bridge_pos]) {
                next_combined.free();
                hole_order.free();
                combined.free();
                return Err(e);
            }
            let mut tail = bridge_pos + 1;
            while tail < clen {
                if let Err(e) = push_cap(&mut next_combined, combined[tail]) {
                    next_combined.free();
                    hole_order.free();
                    combined.free();
                    return Err(e);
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
                return Err(e);
            }
        };
        let mut ring_global: CompactVec<u32> = match CompactVec::try_with_capacity(m) {
            Ok(v) => v,
            Err(e) => {
                ring_pts2.free();
                combined.free();
                return Err(e);
            }
        };
        let mut i = 0usize;
        while i < m {
            let loc = combined[i];
            if let Err(e) = push_cap(&mut ring_pts2, all_pts2[loc]) {
                ring_pts2.free();
                ring_global.free();
                combined.free();
                return Err(e);
            }
            if let Err(e) = push_cap(&mut ring_global, local_to_global[loc]) {
                ring_pts2.free();
                ring_global.free();
                combined.free();
                return Err(e);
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
) -> Result<(), AllocFailure> {
    let n = face.len();
    if n < 3 {
        return Ok(());
    }
    if n == 3 {
        with alloc = alloc {
            if face[0] != face[1] && face[1] != face[2] && face[0] != face[2] {
                push_cap(out, [face[0], face[1], face[2]])?;
            }
        }
        return Ok(());
    }
    let normal = match polygon_normal(verts, face) {
        Some(nrm) => nrm,
        None => return Ok(()),
    };
    let origin = verts[idx(face[0])];
    let (u, v) = plane_basis(normal);
    with alloc = alloc {
        let mut pts2: CompactVec<[f64; 2]> = CompactVec::try_with_capacity(n)?;
        let mut i = 0usize;
        while i < n {
            let rel = sub(verts[idx(face[i])], origin);
            if let Err(e) = push_cap(&mut pts2, [dot(rel, u), dot(rel, v)]) {
                pts2.free();
                return Err(e);
            }
            i += 1;
        }
        let res = ear_clip_2d(pts2.as_slice(), face, out, alloc);
        pts2.free();
        res
    }
}
