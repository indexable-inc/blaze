//! Codimensional Incremental Potential Contact (C-IPC, Li et al. 2021) smooth barrier &
//! Continuous Collision Detection (CCD) module for multi-layer cloth self-contact.
//!
//! Operates 100% deterministically in `#![no_std]` with explicit `Alloc<'_>` scratch buffers and
//! zero hash-map iteration:
//! - Smooth $C^2$ IPC logarithmic barrier potential $b(d) = -(d - \hat{d})^2 \ln(d / \hat{d})$
//!   with exact analytical gradient [`barrier_grad`] and Hessian [`barrier_hess`] using
//!   `blaze_math::ln`.
//! - Deterministic spatial-hash broadphase over welded `ClothMesh` geometry detecting both
//!   **Vertex-Triangle (VT)** and **Edge-Edge (EE)** codimensional proximity pairs while
//!   excluding topologically adjacent elements (shared welded vertices or within $2.5 \hat{d}$ in
//!   2D `rest_uv_m` on the same panel).
//! - Exact Voronoi-region Vertex-Triangle closest point ([`closest_point_on_triangle`]) and
//!   Lumelsky/Ericson analytical clamped Edge-Edge closest points
//!   ([`closest_points_segment_segment`]).
//! - Inverse-mass barycentric CCD step clamping (`max_step_fraction`) plus Newton-normalized
//!   smooth barrier repulsion. This local projection does not certify collision-free trajectories.

#![blaze::sans_io]

use blaze_cad_mesh::{ClosestTrianglePoint, TriangleRegion};
use blaze_int::idx;
use blaze_math::{Vec2, Vec3, floor, ln};
use blaze_own::Alloc;
use blaze_units::Length;

use crate::mesh2d::{ClothColumns, ClothMesh, Mesh2DError, at, at_mut};
use crate::{Scratch, push};

/// Tuning options for Codimensional IPC barrier projection and CCD clamping.
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct IpcOpts {
    /// Active barrier activation distance $\hat{d}$ (default `3.0 mm`).
    pub d_hat: Length = Length::nm(3_000_000),
    /// Smooth barrier repulsion stiffness weight (`0.0..=1.0`, default `0.45`).
    pub stiffness: f64 = 0.45,
    /// Maximum fraction of initial separation distance a relative substep motion may consume
    /// before CCD clamping engages (`0.1..=0.95`, default `0.80`).
    pub max_step_fraction: f64 = 0.80,
}

/// Summary telemetry returned by [`project_ipc_barriers`].
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct IpcStats {
    /// Number of active Vertex-Triangle barrier or CCD contacts resolved.
    pub vt_contacts: u32,
    /// Number of active Edge-Edge barrier or CCD contacts resolved.
    pub ee_contacts: u32,
    /// Minimum separation distance (metres) observed across evaluated non-adjacent pairs.
    pub min_dist_m: f64,
}

#[inline]
fn barrier_distance(d: f64, d_hat: f64) -> Option<(f64, f64)> {
    if !d.is_finite() || !d_hat.is_finite() || d_hat < f64::MIN_POSITIVE || d >= d_hat {
        return None;
    }
    // Keep the log argument positive and the squared inverse-distance ratio finite.
    let d_eff = d.max(d_hat * 1e-9).max(f64::MIN_POSITIVE).min(d_hat);
    Some((d_eff, d_eff - d_hat))
}

/// Smooth $C^2$ IPC cubic-log barrier energy:
/// $b(d) = -(d - \hat{d})^2 \ln(d / \hat{d})$ for $0 < d < \hat{d}$, and $0$ for $d \ge \hat{d}$.
#[inline]
pub fn barrier_energy(d: f64, d_hat: f64) -> f64 {
    let Some((d_eff, diff)) = barrier_distance(d, d_hat) else { return 0.0 };
    (diff * (diff * -ln(d_eff / d_hat))).min(f64::MAX)
}

/// First derivative of the smooth $C^2$ IPC barrier energy with respect to distance $d$:
/// $b'(d) = -\left(2(d - \hat{d})\ln(d / \hat{d}) + (d - \hat{d})^2 / d\right)$ for
/// $0 < d < \hat{d}$ (strictly negative, driving separation), and $0$ for $d \ge \hat{d}$.
#[inline]
pub fn barrier_grad(d: f64, d_hat: f64) -> f64 {
    let Some((d_eff, diff)) = barrier_distance(d, d_hat) else { return 0.0 };
    -(diff * (2.0 * ln(d_eff / d_hat) + diff / d_eff)).min(f64::MAX)
}

/// Second derivative (Hessian) of the smooth $C^2$ IPC barrier energy with respect to $d$:
/// $b''(d) = -2\ln(d / \hat{d}) - 4(d - \hat{d})/d + (d - \hat{d})^2 / d^2 > 0$ for $0 < d < \hat{d}$.
#[inline]
pub fn barrier_hess(d: f64, d_hat: f64) -> f64 {
    let Some((d_eff, diff)) = barrier_distance(d, d_hat) else { return 0.0 };
    let ratio = diff / d_eff;
    -2.0 * ln(d_eff / d_hat) - 4.0 * ratio + ratio * ratio
}

// Leave headroom for fourth powers of differences in Voronoi and segment predicates.
pub(crate) fn contact_point_valid(p: Vec3) -> bool {
    p.x.abs() <= 1e60 && p.y.abs() <= 1e60 && p.z.abs() <= 1e60
}

// For a collapsed face project onto all three closed segments, preserving corner indices
// so the collider uses the correct vertex pseudonormal for an endpoint hit.
pub(crate) fn triangle_hit(p: Vec3, a: Vec3, b: Vec3, c: Vec3) -> ClosestTrianglePoint {
    let area = (b - a).cross(c - a);
    if area.dot(area) > 0.0 {
        // Rescale sub-micrometre faces before evaluating fourth-order products.
        let scale = if area.dot(area) <= 1e-24 { 1e12 } else { 1.0 };
        let mut hit = blaze_cad_mesh::closest_point_on_triangle(p * scale, a * scale, b * scale, c * scale);
        hit.point = hit.point * (1.0 / scale);
        let [u, v, w] = hit.bary;
        if contact_point_valid(hit.point) && (u + v + w - 1.0).abs() <= 1e-12 && u >= 0.0 && v >= 0.0 && w >= 0.0 {
            return hit;
        }
    }
    let mut best = ClosestTrianglePoint { point: a, bary: [1.0, 0.0, 0.0], region: TriangleRegion::VertA };
    let mut best_d2 = (p - a).dot(p - a);
    use TriangleRegion::{EdgeAB, EdgeBC, EdgeCA, VertA, VertB, VertC};
    for (start, end, from, to, region, corner) in [
        (a, b, VertA, VertB, EdgeAB, 0),
        (b, c, VertB, VertC, EdgeBC, 1),
        (c, a, VertC, VertA, EdgeCA, 2),
    ] {
        let ab = end - start;
        let length2 = ab.dot(ab);
        if length2.is_finite() && length2 > 0.0 {
            let t = (p - start).dot(ab).clamp(0.0, length2) / length2;
            let point = start + ab * t;
            let d2 = (p - point).dot(p - point);
            if d2 < best_d2 {
                let bary = match corner {
                    0 => [1.0 - t, t, 0.0],
                    1 => [0.0, 1.0 - t, t],
                    _ => [t, 0.0, 1.0 - t],
                };
                let region = if t == 0.0 { from } else if t == 1.0 { to } else { region };
                best = ClosestTrianglePoint { point, bary, region };
                best_d2 = d2;
            }
        }
    }
    best
}

/// Exact Voronoi-region closest point on triangle `(a, b, c)` to query point `p`
/// (Ericson, *Real-Time Collision Detection*, §5.1.5), returning `(closest_point, [w_a, w_b, w_c])`
/// with non-negative barycentric weights summing to `1.0`. Invalid inputs return the origin and unit A weight.
#[inline]
pub fn closest_point_on_triangle(p: Vec3, a: Vec3, b: Vec3, c: Vec3) -> (Vec3, [f64; 3]) {
    if ![p, a, b, c].iter().copied().all(contact_point_valid) {
        return (Vec3::ZERO, [1.0, 0.0, 0.0]);
    }
    let hit = triangle_hit(p, a, b, c);
    (hit.point, hit.bary)
}

/// Exact analytical clamped closest points between 3D line segments `P(s) = p0 + s*(p1 - p0)`
/// and `Q(t) = q0 + t*(q1 - q0)` (Lumelsky 1985 / Ericson, *Real-Time Collision Detection*,
/// §5.1.9), returning `(s, t, c1, c2)` with `s, t in [0, 1]`. Invalid inputs return a zero tuple.
pub fn closest_points_segment_segment(p0: Vec3, p1: Vec3, q0: Vec3, q1: Vec3) -> (f64, f64, Vec3, Vec3) {
    if ![p0, p1, q0, q1].iter().copied().all(contact_point_valid) {
        return (0.0, 0.0, Vec3::ZERO, Vec3::ZERO);
    }
    let d1 = p1 - p0;
    let d2 = q1 - q0;
    let r = p0 - q0;
    let a = d1.dot(d1);
    let e = d2.dot(d2);
    let f = d2.dot(r);

    const EPS: f64 = f64::MIN_POSITIVE;
    let (s, t) = if a <= EPS && e <= EPS {
        (0.0, 0.0)
    } else if a <= EPS {
        (0.0, f.clamp(0.0, e) / e)
    } else {
        let c = d1.dot(r);
        if e <= EPS {
            ((-c).clamp(0.0, a) / a, 0.0)
        } else {
            let b = d1.dot(d2);
            let denom = a * e - b * b;
            let mut s = if denom.is_finite() && denom > f64::EPSILON * a * e {
                (b * f - c * e).clamp(0.0, denom) / denom
            } else {
                0.0
            };
            let t_nom = b * s + f;
            let t = if t_nom < 0.0 {
                s = (-c).clamp(0.0, a) / a;
                0.0
            } else if t_nom > e {
                s = (b - c).clamp(0.0, a) / a;
                1.0
            } else {
                t_nom / e
            };
            (s, t)
        }
    };

    let c1 = p0 + d1 * s;
    let c2 = q0 + d2 * t;
    (s, t, c1, c2)
}

#[inline]
pub(crate) fn pack_cell(cx: i64, cy: i64, cz: i64) -> i64 {
    let bx = cx.wrapping_add(524_288) & 0xFFFFF;
    let by = cy.wrapping_add(524_288) & 0xFFFFF;
    let bz = cz.wrapping_add(524_288) & 0xFFFFF;
    (bx << 40) | (by << 20) | bz
}

#[inline]
pub(crate) fn cell_coord(x: f64, inv_cell: f64) -> Result<i64, Mesh2DError> {
    // Beyond 2^53 adjacent cells alias in f64. Reject before rounding or casting.
    let coord = x * inv_cell;
    if !coord.is_finite() || coord.abs() >= 9_007_199_254_740_992.0 {
        return Err(Mesh2DError::InvalidInput { what: "collision grid coordinate" });
    }
    Ok(crate::trunc_i64(floor(coord)))
}

#[inline]
fn swept_aabb(p_prev: Vec3, p_curr: Vec3, pad: f64) -> (Vec3, Vec3) {
    let lo = Vec3::new(p_prev.x.min(p_curr.x) - pad, p_prev.y.min(p_curr.y) - pad, p_prev.z.min(p_curr.z) - pad);
    let hi = Vec3::new(p_prev.x.max(p_curr.x) + pad, p_prev.y.max(p_curr.y) + pad, p_prev.z.max(p_curr.z) + pad);
    (lo, hi)
}

#[inline]
fn prev_at(mesh: &ClothColumns, prev_pos: &[Vec3], index: usize) -> Result<Vec3, Mesh2DError> {
    at(if prev_pos.is_empty() { &mesh.pos } else { prev_pos }, index)
}

/// Squared distance from point `p` to 2D segment `(a, b)` in rest-pattern UV space.
#[inline]
fn point_seg_dist2_2d(p: Vec2, a: Vec2, b: Vec2) -> f64 {
    let ab = b - a;
    let len2 = ab.dot(ab);
    if len2 <= 1e-18 {
        let d = p - a;
        return d.dot(d);
    }
    let t = ((p - a).dot(ab) / len2).clamp(0.0, 1.0);
    let proj = a + ab * t;
    let d = p - proj;
    d.dot(d)
}

/// Exact squared distance from 2D point `p` to 2D triangle `(a, b, c)`.
#[inline]
fn point_tri_dist2_2d(p: Vec2, a: Vec2, b: Vec2, c: Vec2) -> f64 {
    // Check if inside triangle using signed edge cross products.
    let e0 = (b - a).cross(p - a);
    let e1 = (c - b).cross(p - b);
    let e2 = (a - c).cross(p - c);
    if (b - a).cross(c - a) != 0.0 && ((e0 >= 0.0 && e1 >= 0.0 && e2 >= 0.0) || (e0 <= 0.0 && e1 <= 0.0 && e2 <= 0.0)) {
        return 0.0;
    }
    point_seg_dist2_2d(p, a, b)
        .min(point_seg_dist2_2d(p, b, c))
        .min(point_seg_dist2_2d(p, c, a))
}

/// Minimum squared distance between two 2D segments `(a0, b0)` and `(a1, b1)` (approximate check
/// via endpoint-to-segment distances plus segment-intersection test).
#[inline]
fn seg_seg_dist2_2d(a0: Vec2, b0: Vec2, a1: Vec2, b1: Vec2) -> f64 {
    let d0 = b0 - a0;
    let d1 = b1 - a1;
    let denom = d0.cross(d1);
    if denom.abs() > 1e-15 {
        let diff = a1 - a0;
        let s = diff.cross(d1) / denom;
        let t = diff.cross(d0) / denom;
        if (0.0..=1.0).contains(&s) && (0.0..=1.0).contains(&t) {
            return 0.0;
        }
    }
    point_seg_dist2_2d(a0, a1, b1)
        .min(point_seg_dist2_2d(b0, a1, b1))
        .min(point_seg_dist2_2d(a1, a0, b0))
        .min(point_seg_dist2_2d(b1, a0, b0))
}

// Cover every swept box without discarding fast motion or long edges.
fn grid_inverse(mesh: &ClothColumns, prev: &[Vec3], pad: f64) -> Result<f64, Mesh2DError> {
    let mut width = (pad * 2.5).max(0.012);
    for (i, &p) in mesh.pos.iter().enumerate() {
        // The solver advances only representatives. A slave's previous position
        // can still be from sewing and must not inflate the broadphase cells.
        if idx(at(&mesh.weld_rep, i)?) != i {
            continue;
        }
        let d = p - prev_at(mesh, prev, i)?;
        width = width.max(d.x.abs().max(d.y.abs()).max(d.z.abs()) / 6.0);
    }
    for tri in mesh.triangles.iter() {
        let &[first, _, _] = tri;
        let origin = at(&mesh.pos, idx(at(&mesh.weld_rep, idx(first))?))?;
        for &id in tri {
            let v = idx(at(&mesh.weld_rep, idx(id))?);
            for p in [at(&mesh.pos, v)?, prev_at(mesh, prev, v)?] {
                let d = p - origin;
                width = width.max((d.x.abs().max(d.y.abs()).max(d.z.abs()) + pad) / 3.0);
            }
        }
    }
    Ok(1.0 / width)
}

fn cell_span(lo: f64, hi: f64, inv: f64) -> Result<(i64, i64), Mesh2DError> {
    let a = cell_coord(lo, inv)?;
    let b = cell_coord(hi, inv)?;
    if b.abs_diff(a) > 8 {
        return Err(Mesh2DError::InvalidInput { what: "IPC grid precision" });
    }
    Ok((a, b))
}

/// Apply smooth $C^2$ Codimensional IPC barriers (Vertex-Triangle and Edge-Edge) with
/// inverse-mass barycentric CCD step clamping (`max_step_fraction`) to `mesh`.
///
/// Bit-for-bit deterministic: all spatial cells, candidate VT/EE pairs, and repulsion updates are
/// processed in canonical sorted index order with zero hash-map iteration.
pub fn project_ipc_barriers(
    mesh: &mut ClothMesh<'_>,
    prev_pos: &[Vec3],
    opts: IpcOpts,
    scratch: Alloc<'_>,
) -> Result<IpcStats, Mesh2DError> {
    let mesh = mesh.columns_mut();
    let d_hat = opts.d_hat.as_m();
    let n_verts = mesh.pos.len();
    let n_tris = mesh.triangles.len();
    if d_hat <= 1e-9 || n_tris == 0 {
        return Ok(IpcStats { vt_contacts: 0, ee_contacts: 0, min_dist_m: d_hat.max(0.0) });
    }

    let adjacency = n_tris.checked_mul(3).and_then(|n| n.checked_add(mesh.internal_stitches.len()));
    if n_verts > crate::MAX_ELEMENTS || !adjacency.is_some_and(|n| n <= crate::MAX_ELEMENTS) {
        return Err(Mesh2DError::SizeOverflow);
    }
    if mesh.weld_rep.len() != n_verts || mesh.inv_mass.len() != n_verts
        || mesh.vert_panel.len() != n_verts || mesh.rest_uv_m.len() != n_verts
        || mesh.tri_panel.len() != n_tris || (!prev_pos.is_empty() && prev_pos.len() != n_verts)
        || mesh.triangles.iter().any(|tri| tri.iter().any(|&i| idx(i) >= n_verts))
        || mesh.internal_stitches.iter().any(|s| idx(s.host_vert) >= n_verts || idx(s.sub_vert) >= n_verts)
        || mesh.weld_rep.iter().any(|&r| mesh.weld_rep.get(idx(r)) != Some(&r))
    {
        return Err(Mesh2DError::InvalidInput { what: "IPC mesh topology" });
    }
    if !opts.stiffness.is_finite() || !opts.max_step_fraction.is_finite()
        || !mesh.pos.iter().chain(prev_pos.iter()).copied().all(contact_point_valid)
        || !mesh.rest_uv_m.iter().all(|p| p.x.abs() <= 1e60 && p.y.abs() <= 1e60)
        || !mesh.inv_mass.iter().all(|&w| (0.0..=1e60).contains(&w))
    {
        return Err(Mesh2DError::InvalidInput { what: "IPC geometry, mass or tuning" });
    }

    let stiffness = opts.stiffness.clamp(0.0, 1.0);
    let max_frac = opts.max_step_fraction.clamp(0.10, 0.98);
    let rest_excl = 2.5 * d_hat;
    let rest_excl2 = rest_excl * rest_excl;
    // Spatial cell width balances cell occupancy vs per-primitive cell span.
    let inv_cell = grid_inverse(mesh, prev_pos, d_hat)?;
    // Bound broadphase work linearly. Report exhaustion instead of losing dense contacts.
    let mut pair_budget = n_verts.saturating_add(n_tris).saturating_mul(1024);

    let mut vt_contacts = 0u32;
    let mut ee_contacts = 0u32;
    let mut min_dist = f64::INFINITY;

    // Build deterministic sorted 1-ring welded adjacency table (triangle edges + internal stitches)
    // so adjacent rings across welded seams or internal bar-tacks are NEVER falsely repelled!
    let mut adj_pairs = Scratch::<(u32, u32)>::new(scratch);
    for &[ia, ib, ic] in mesh.triangles.iter() {
        let ra = at(&mesh.weld_rep, idx(ia))?;
        let rb = at(&mesh.weld_rep, idx(ib))?;
        let rc = at(&mesh.weld_rep, idx(ic))?;
        for (u, v) in [(ra, rb), (rb, rc), (rc, ra)] {
            if u != v {
                push(&mut adj_pairs, if u < v { (u, v) } else { (v, u) })?;
            }
        }
    }
    for st in mesh.internal_stitches.iter() {
        let u = at(&mesh.weld_rep, idx(st.host_vert))?;
        let v = at(&mesh.weld_rep, idx(st.sub_vert))?;
        if u != v {
            push(&mut adj_pairs, if u < v { (u, v) } else { (v, u) })?;
        }
    }
    adj_pairs.as_mut_slice().sort_unstable();
    adj_pairs.dedup();
    let is_adj = |u: u32, v: u32| -> bool {
        let key = if u < v { (u, v) } else { (v, u) };
        adj_pairs.as_slice().binary_search(&key).is_ok()
    };

    // --------------------------------------------------------------------------------------------
    // 1. VERTEX-TRIANGLE (VT) SPATIAL HASH & BARRIER / CCD PROJECTION
    // --------------------------------------------------------------------------------------------
    let mut vert_cells = Scratch::<(i64, u32)>::new(scratch);
    for v in 0..n_verts {
        if idx(at(&mesh.weld_rep, v)?) != v {
            continue;
        }
        let p0 = prev_at(mesh, prev_pos, v)?;
        let p1 = at(&mesh.pos, v)?;
        let vertex = u32::try_from(v)?;
        let (lo, hi) = swept_aabb(p0, p1, 0.0);
        let (x0, x1) = cell_span(lo.x, hi.x, inv_cell)?;
        let (y0, y1) = cell_span(lo.y, hi.y, inv_cell)?;
        let (z0, z1) = cell_span(lo.z, hi.z, inv_cell)?;
        for cx in x0..=x1 {
            for cy in y0..=y1 {
                for cz in z0..=z1 {
                    if vert_cells.len() >= crate::MAX_ELEMENTS {
                        return Err(Mesh2DError::SizeOverflow);
                    }
                    push(&mut vert_cells, (pack_cell(cx, cy, cz), vertex))?;
                }
            }
        }
    }
    vert_cells.as_mut_slice().sort_unstable();
    vert_cells.dedup();

    let mut vt_candidates = Scratch::<(u32, u32)>::new(scratch);
    for ti in 0..n_tris {
        let [ia, ib, ic] = at(&mesh.triangles, ti)?;
        let ra = at(&mesh.weld_rep, idx(ia))?;
        let rb = at(&mesh.weld_rep, idx(ib))?;
        let rc = at(&mesh.weld_rep, idx(ic))?;
        if ra == rb || rb == rc || rc == ra {
            continue;
        }
        let triangle = u32::try_from(ti)?;
        let pa0 = prev_at(mesh, prev_pos, idx(ra))?;
        let pb0 = prev_at(mesh, prev_pos, idx(rb))?;
        let pc0 = prev_at(mesh, prev_pos, idx(rc))?;
        let pa1 = at(&mesh.pos, idx(ra))?;
        let pb1 = at(&mesh.pos, idx(rb))?;
        let pc1 = at(&mesh.pos, idx(rc))?;

        let lo = Vec3::new(
            pa0.x.min(pb0.x).min(pc0.x).min(pa1.x).min(pb1.x).min(pc1.x) - d_hat,
            pa0.y.min(pb0.y).min(pc0.y).min(pa1.y).min(pb1.y).min(pc1.y) - d_hat,
            pa0.z.min(pb0.z).min(pc0.z).min(pa1.z).min(pb1.z).min(pc1.z) - d_hat,
        );
        let hi = Vec3::new(
            pa0.x.max(pb0.x).max(pc0.x).max(pa1.x).max(pb1.x).max(pc1.x) + d_hat,
            pa0.y.max(pb0.y).max(pc0.y).max(pa1.y).max(pb1.y).max(pc1.y) + d_hat,
            pa0.z.max(pb0.z).max(pc0.z).max(pa1.z).max(pb1.z).max(pc1.z) + d_hat,
        );
        let (x0, x1) = cell_span(lo.x, hi.x, inv_cell)?;
        let (y0, y1) = cell_span(lo.y, hi.y, inv_cell)?;
        let (z0, z1) = cell_span(lo.z, hi.z, inv_cell)?;

        for cx in x0..=x1 {
            for cy in y0..=y1 {
                for cz in z0..=z1 {
                    let key = pack_cell(cx, cy, cz);
                    let start = vert_cells.as_slice().partition_point(|&(k, _)| k < key);
                    let cells = vert_cells.as_slice().get(start..).ok_or(Mesh2DError::InvalidTopology)?;
                    for &(cell, v) in cells {
                        if cell != key {
                            break;
                        }
                        pair_budget = pair_budget.checked_sub(1)
                            .ok_or(Mesh2DError::InvalidInput { what: "IPC vertex pair budget" })?;
                        if v != ra && v != rb && v != rc
                            && !is_adj(v, ra) && !is_adj(v, rb) && !is_adj(v, rc)
                        {
                            if vt_candidates.len() >= crate::MAX_ELEMENTS {
                                return Err(Mesh2DError::SizeOverflow);
                            }
                            push(&mut vt_candidates, (triangle, v))?;
                        }
                    }
                }
            }
        }
    }
    vt_candidates.as_mut_slice().sort_unstable();
    vt_candidates.dedup();

    for &(ti, v_u32) in vt_candidates.as_slice().iter() {
        let v = idx(v_u32);
        let [ia, ib, ic] = at(&mesh.triangles, idx(ti))?;
        let ra = idx(at(&mesh.weld_rep, idx(ia))?);
        let rb = idx(at(&mesh.weld_rep, idx(ib))?);
        let rc = idx(at(&mesh.weld_rep, idx(ic))?);
        let wv = at(&mesh.inv_mass, v)?;
        let wa = at(&mesh.inv_mass, ra)?;
        let wb = at(&mesh.inv_mass, rb)?;
        let wc = at(&mesh.inv_mass, rc)?;
        if wv + wa + wb + wc <= 1e-12 {
            continue;
        }

        // Skip topologically close pairs in 2D flat pattern space on the same panel.
        let tri_panel = at(&mesh.tri_panel, idx(ti))?;
        if at(&mesh.vert_panel, v)? == tri_panel {
            let uv_v = at(&mesh.rest_uv_m, v)?;
            let uv_a = at(&mesh.rest_uv_m, idx(ia))?;
            let uv_b = at(&mesh.rest_uv_m, idx(ib))?;
            let uv_c = at(&mesh.rest_uv_m, idx(ic))?;
            if point_tri_dist2_2d(uv_v, uv_a, uv_b, uv_c) < rest_excl2 {
                continue;
            }
        }

        let mut pv = at(&mesh.pos, v)?;
        let mut pa = at(&mesh.pos, ra)?;
        let mut pb = at(&mesh.pos, rb)?;
        let mut pc = at(&mesh.pos, rc)?;

        let pv0 = prev_at(mesh, prev_pos, v)?;
        let pa0 = prev_at(mesh, prev_pos, ra)?;
        let pb0 = prev_at(mesh, prev_pos, rb)?;
        let pc0 = prev_at(mesh, prev_pos, rc)?;

        let (q_curr, _) = closest_point_on_triangle(pv, pa, pb, pc);
        let (q_prev_near, [prev_a, prev_b, prev_c]) = closest_point_on_triangle(pv0, pa0, pb0, pc0);
        let diff_prev = pv0 - q_prev_near;
        let d_prev = diff_prev.length();
        let diff_curr = pv - q_curr;
        let d_curr = diff_curr.length();

        // Check both current proximity and CCD tunneling along the substep trajectory.
        let mut active = false;
        let mut sep_dir = if d_curr > 1e-12 {
            diff_curr * (1.0 / d_curr)
        } else if d_prev > 1e-12 {
            diff_prev * (1.0 / d_prev)
        } else {
            (pb - pa).cross(pc - pa).normalized().unwrap_or(Vec3::new(0.0, 1.0, 0.0))
        };

        if d_prev > 1e-9 && (d_curr < d_hat || d_prev < d_hat * 2.0) {
            let n_prev = diff_prev * (1.0 / d_prev);
            let q_curr_at_prev_bary = pa * prev_a + pb * prev_b + pc * prev_c;
            let signed_curr = (pv - q_curr_at_prev_bary).dot(n_prev);
            let min_allowed = (1.0 - max_frac) * d_prev;
            // CCD clamping: prevent relative motion from consuming more than `max_step_fraction`
            // of the initial separation (which also catches full sign-flip tunneling!).
            if signed_curr < min_allowed {
                let delta = (min_allowed - signed_curr).min(d_hat * 0.45);
                let w_denom = wv
                    + wa * prev_a * prev_a
                    + wb * prev_b * prev_b
                    + wc * prev_c * prev_c;
                if w_denom > 1e-12 {
                    let s = delta / w_denom;
                    pv = pv + n_prev * (s * wv);
                    pa = pa - n_prev * (s * wa * prev_a);
                    pb = pb - n_prev * (s * wb * prev_b);
                    pc = pc - n_prev * (s * wc * prev_c);
                    sep_dir = n_prev;
                    active = true;
                }
            }
        }

        // Re-evaluate closest point after any CCD clamp and apply smooth C^2 IPC barrier.
        let (q_after, [after_a, after_b, after_c]) = closest_point_on_triangle(pv, pa, pb, pc);
        let diff_after = pv - q_after;
        let d_after = diff_after.length();
        if d_after < d_hat {
            if d_after > 1e-12 {
                sep_dir = diff_after * (1.0 / d_after);
            }
            let g = barrier_grad(d_after, d_hat);
            let h = barrier_hess(d_after, d_hat);
            let newton_step = if h > 1e-12 { (-g) / h } else { d_hat - d_after };
            let push_dist = (newton_step * stiffness).min((d_hat - d_after) * 0.40).max(0.0);
            if push_dist > 1e-12 {
                let w_denom = wv
                    + wa * after_a * after_a
                    + wb * after_b * after_b
                    + wc * after_c * after_c;
                if w_denom > 1e-12 {
                    let s = push_dist / w_denom;
                    pv = pv + sep_dir * (s * wv);
                    pa = pa - sep_dir * (s * wa * after_a);
                    pb = pb - sep_dir * (s * wb * after_b);
                    pc = pc - sep_dir * (s * wc * after_c);
                    active = true;
                }
            }
        }

        if active {
            if ![pv, pa, pb, pc].iter().copied().all(contact_point_valid) {
                return Err(Mesh2DError::InvalidInput { what: "IPC projection overflow" });
            }
            *at_mut(&mut mesh.pos, v)? = pv;
            *at_mut(&mut mesh.pos, ra)? = pa;
            *at_mut(&mut mesh.pos, rb)? = pb;
            *at_mut(&mut mesh.pos, rc)? = pc;
            vt_contacts = vt_contacts.checked_add(1).ok_or(Mesh2DError::InvalidInput { what: "IPC contact count" })?;
            let (q_final, _) = closest_point_on_triangle(pv, pa, pb, pc);
            let d_final = (pv - q_final).length();
            if d_final < min_dist {
                min_dist = d_final;
            }
        } else if d_after < min_dist {
            min_dist = d_after;
        }
    }

    // --------------------------------------------------------------------------------------------
    // 2. EDGE-EDGE (EE) SPATIAL HASH & BARRIER / CCD PROJECTION
    // --------------------------------------------------------------------------------------------
    #[derive(Clone, Copy)]
    struct WeldedEdge {
        a: u32,
        b: u32,
        raw_a: u32,
        raw_b: u32,
        panel: u16,
    }

    let mut raw_edges = Scratch::<WeldedEdge>::new(scratch);
    for (ti, &[ia, ib, ic]) in mesh.triangles.iter().enumerate() {
        let ra = at(&mesh.weld_rep, idx(ia))?;
        let rb = at(&mesh.weld_rep, idx(ib))?;
        let rc = at(&mesh.weld_rep, idx(ic))?;
        if ra == rb || rb == rc || rc == ra {
            continue;
        }
        let panel = at(&mesh.tri_panel, ti)?;
        for ((r0, raw0), (r1, raw1)) in [
            ((ra, ia), (rb, ib)),
            ((rb, ib), (rc, ic)),
            ((rc, ic), (ra, ia)),
        ] {
            let (a, b, raw_a, raw_b) = if r0 < r1 { (r0, r1, raw0, raw1) } else { (r1, r0, raw1, raw0) };
            push(&mut raw_edges, WeldedEdge { a, b, raw_a, raw_b, panel })?;
        }
    }
    raw_edges.as_mut_slice().sort_unstable_by_key(|e| (e.a, e.b, e.panel, e.raw_a, e.raw_b));
    // Deduplicate to one canonical entry per welded edge (a, b).
    let mut edges = Scratch::<WeldedEdge>::new(scratch);
    for e in raw_edges.as_slice().iter().copied() {
        let dup = edges.as_slice().last().is_some_and(|prev| prev.a == e.a && prev.b == e.b);
        if !dup {
            push(&mut edges, e)?;
        }
    }

    let inv_cell = grid_inverse(mesh, prev_pos, d_hat)?;
    let half_pad = 0.5 * d_hat;
    let mut edge_cells = Scratch::<(i64, u32)>::new(scratch);
    for (ei, e) in edges.as_slice().iter().enumerate() {
        let edge = u32::try_from(ei)?;
        let a = idx(e.a);
        let b = idx(e.b);
        let pa0 = prev_at(mesh, prev_pos, a)?;
        let pb0 = prev_at(mesh, prev_pos, b)?;
        let pa1 = at(&mesh.pos, a)?;
        let pb1 = at(&mesh.pos, b)?;
        let lo = Vec3::new(
            pa0.x.min(pb0.x).min(pa1.x).min(pb1.x) - half_pad,
            pa0.y.min(pb0.y).min(pa1.y).min(pb1.y) - half_pad,
            pa0.z.min(pb0.z).min(pa1.z).min(pb1.z) - half_pad,
        );
        let hi = Vec3::new(
            pa0.x.max(pb0.x).max(pa1.x).max(pb1.x) + half_pad,
            pa0.y.max(pb0.y).max(pa1.y).max(pb1.y) + half_pad,
            pa0.z.max(pb0.z).max(pa1.z).max(pb1.z) + half_pad,
        );
        let (x0, x1) = cell_span(lo.x, hi.x, inv_cell)?;
        let (y0, y1) = cell_span(lo.y, hi.y, inv_cell)?;
        let (z0, z1) = cell_span(lo.z, hi.z, inv_cell)?;
        for cx in x0..=x1 {
            for cy in y0..=y1 {
                for cz in z0..=z1 {
                    if edge_cells.len() >= crate::MAX_ELEMENTS {
                        return Err(Mesh2DError::SizeOverflow);
                    }
                    push(&mut edge_cells, (pack_cell(cx, cy, cz), edge))?;
                }
            }
        }
    }
    edge_cells.as_mut_slice().sort_unstable();
    edge_cells.dedup();

    let mut ee_candidates = Scratch::<(u32, u32)>::new(scratch);
    let mut remaining = edge_cells.as_slice();
    while let Some(&(key, _)) = remaining.first() {
        let cap = remaining.partition_point(|&(cell, _)| cell == key);
        let group = remaining.get(..cap).ok_or(Mesh2DError::InvalidTopology)?;
        remaining = remaining.get(cap..).ok_or(Mesh2DError::InvalidTopology)?;
        let pairs = cap.checked_mul(cap.checked_sub(1).ok_or(Mesh2DError::InvalidTopology)?).map(|n| n / 2)
            .ok_or(Mesh2DError::InvalidInput { what: "IPC edge pair count" })?;
        pair_budget = pair_budget.checked_sub(pairs)
            .ok_or(Mesh2DError::InvalidInput { what: "IPC edge pair budget" })?;
        let mut cells = group.iter();
        while let Some(&(_, e0)) = cells.next() {
            let ed0 = at(edges.as_slice(), idx(e0))?;
            for &(_, e1) in cells.clone() {
                let ed1 = at(edges.as_slice(), idx(e1))?;
                if ed0.a == ed1.a || ed0.a == ed1.b || ed0.b == ed1.a || ed0.b == ed1.b
                    || is_adj(ed0.a, ed1.a) || is_adj(ed0.a, ed1.b)
                    || is_adj(ed0.b, ed1.a) || is_adj(ed0.b, ed1.b)
                {
                    continue;
                }
                if ee_candidates.len() >= crate::MAX_ELEMENTS {
                    return Err(Mesh2DError::SizeOverflow);
                }
                let pair = if e0 < e1 { (e0, e1) } else { (e1, e0) };
                push(&mut ee_candidates, pair)?;
            }
        }
    }
    ee_candidates.as_mut_slice().sort_unstable();
    ee_candidates.dedup();

    for &(ei0, ei1) in ee_candidates.as_slice().iter() {
        let ed0 = at(edges.as_slice(), idx(ei0))?;
        let ed1 = at(edges.as_slice(), idx(ei1))?;
        let a0 = idx(ed0.a);
        let b0 = idx(ed0.b);
        let a1 = idx(ed1.a);
        let b1 = idx(ed1.b);
        let wa0 = at(&mesh.inv_mass, a0)?;
        let wb0 = at(&mesh.inv_mass, b0)?;
        let wa1 = at(&mesh.inv_mass, a1)?;
        let wb1 = at(&mesh.inv_mass, b1)?;
        if wa0 + wb0 + wa1 + wb1 <= 1e-12 {
            continue;
        }

        // Exclude topologically adjacent edges within `2.5 * d_hat` in 2D `rest_uv_m` on the same panel.
        if ed0.panel == ed1.panel {
            let u0 = at(&mesh.rest_uv_m, idx(ed0.raw_a))?;
            let v0 = at(&mesh.rest_uv_m, idx(ed0.raw_b))?;
            let u1 = at(&mesh.rest_uv_m, idx(ed1.raw_a))?;
            let v1 = at(&mesh.rest_uv_m, idx(ed1.raw_b))?;
            if seg_seg_dist2_2d(u0, v0, u1, v1) < rest_excl2 {
                continue;
            }
        }

        let mut pa0 = at(&mesh.pos, a0)?;
        let mut pb0 = at(&mesh.pos, b0)?;
        let mut pa1 = at(&mesh.pos, a1)?;
        let mut pb1 = at(&mesh.pos, b1)?;

        let pa0_prev = prev_at(mesh, prev_pos, a0)?;
        let pb0_prev = prev_at(mesh, prev_pos, b0)?;
        let pa1_prev = prev_at(mesh, prev_pos, a1)?;
        let pb1_prev = prev_at(mesh, prev_pos, b1)?;

        let (s_prev, t_prev, c1_prev, c2_prev) = closest_points_segment_segment(pa0_prev, pb0_prev, pa1_prev, pb1_prev);
        let (_, _, c1_curr, c2_curr) = closest_points_segment_segment(pa0, pb0, pa1, pb1);
        let diff_prev = c1_prev - c2_prev;
        let d_prev = diff_prev.length();
        let diff_curr = c1_curr - c2_curr;
        let d_curr = diff_curr.length();

        let mut active = false;
        let mut sep_dir = if d_curr > 1e-12 {
            diff_curr * (1.0 / d_curr)
        } else if d_prev > 1e-12 {
            diff_prev * (1.0 / d_prev)
        } else {
            (pb0 - pa0).cross(pb1 - pa1).normalized().unwrap_or(Vec3::new(0.0, 1.0, 0.0))
        };

        // CCD step clamp along initial edge-edge separation direction.
        if d_prev > 1e-9 && (d_curr < d_hat || d_prev < d_hat * 2.0) {
            let n_prev = diff_prev * (1.0 / d_prev);
            let p_curr_at = pa0 * (1.0 - s_prev) + pb0 * s_prev;
            let q_curr_at = pa1 * (1.0 - t_prev) + pb1 * t_prev;
            let signed_curr = (p_curr_at - q_curr_at).dot(n_prev);
            let min_allowed = (1.0 - max_frac) * d_prev;
            if signed_curr < min_allowed {
                let delta = (min_allowed - signed_curr).min(d_hat * 0.45);
                let u0 = 1.0 - s_prev;
                let u1 = s_prev;
                let v0 = 1.0 - t_prev;
                let v1 = t_prev;
                let w_denom = wa0 * u0 * u0 + wb0 * u1 * u1 + wa1 * v0 * v0 + wb1 * v1 * v1;
                if w_denom > 1e-12 {
                    let scale = delta / w_denom;
                    pa0 = pa0 + n_prev * (scale * wa0 * u0);
                    pb0 = pb0 + n_prev * (scale * wb0 * u1);
                    pa1 = pa1 - n_prev * (scale * wa1 * v0);
                    pb1 = pb1 - n_prev * (scale * wb1 * v1);
                    sep_dir = n_prev;
                    active = true;
                }
            }
        }

        // Smooth C^2 IPC barrier repulsion on post-CCD segment-segment proximity.
        let (s_a, t_a, c1_a, c2_a) = closest_points_segment_segment(pa0, pb0, pa1, pb1);
        let diff_a = c1_a - c2_a;
        let d_a = diff_a.length();
        if d_a < d_hat {
            if d_a > 1e-12 {
                sep_dir = diff_a * (1.0 / d_a);
            }
            let g = barrier_grad(d_a, d_hat);
            let h = barrier_hess(d_a, d_hat);
            let newton_step = if h > 1e-12 { (-g) / h } else { d_hat - d_a };
            let push_dist = (newton_step * stiffness).min((d_hat - d_a) * 0.40).max(0.0);
            if push_dist > 1e-12 {
                let u0 = 1.0 - s_a;
                let u1 = s_a;
                let v0 = 1.0 - t_a;
                let v1 = t_a;
                let w_denom = wa0 * u0 * u0 + wb0 * u1 * u1 + wa1 * v0 * v0 + wb1 * v1 * v1;
                if w_denom > 1e-12 {
                    let scale = push_dist / w_denom;
                    pa0 = pa0 + sep_dir * (scale * wa0 * u0);
                    pb0 = pb0 + sep_dir * (scale * wb0 * u1);
                    pa1 = pa1 - sep_dir * (scale * wa1 * v0);
                    pb1 = pb1 - sep_dir * (scale * wb1 * v1);
                    active = true;
                }
            }
        }

        if active {
            if ![pa0, pb0, pa1, pb1].iter().copied().all(contact_point_valid) {
                return Err(Mesh2DError::InvalidInput { what: "IPC projection overflow" });
            }
            *at_mut(&mut mesh.pos, a0)? = pa0;
            *at_mut(&mut mesh.pos, b0)? = pb0;
            *at_mut(&mut mesh.pos, a1)? = pa1;
            *at_mut(&mut mesh.pos, b1)? = pb1;
            ee_contacts = ee_contacts.checked_add(1).ok_or(Mesh2DError::InvalidInput { what: "IPC contact count" })?;
            let (_, _, c1_f, c2_f) = closest_points_segment_segment(pa0, pb0, pa1, pb1);
            let d_f = (c1_f - c2_f).length();
            if d_f < min_dist {
                min_dist = d_f;
            }
        } else if d_a < min_dist {
            min_dist = d_a;
        }
    }

    // Keep welded slave vertices strictly synchronized with their canonical representatives.
    for i in 0..n_verts {
        let r = idx(at(&mesh.weld_rep, i)?);
        let position = at(&mesh.pos, r)?;
        *at_mut(&mut mesh.pos, i)? = position;
    }

    Ok(IpcStats {
        vt_contacts,
        ee_contacts,
        min_dist_m: if min_dist.is_finite() { min_dist } else { d_hat },
    })
}
