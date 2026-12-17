//! ARCSim-style curvature- and compression-driven adaptive remeshing + fold-ridge edge flips
//! (Narain, Samii & O'Brien 2012) in deterministic `#![no_std]` sans-IO Rust.
//!
//! 1. **Fold-Ridge Edge Flips ([`flip_fold_edges`])**: flips interior manifold same-panel edges
//!    `(v0, v1)` to `(v2, v3)` when the opposite diagonal aligns better with the local 3D drapery
//!    fold ridge (lower dihedral bend angle or markedly improved 2D triangle aspect quality) while
//!    strictly preserving 2D `rest_uv_m` quad convexity, positive oriented area, and manifoldness.
//! 2. **Adaptive Conformal Refinement ([`adaptive_refine_cloth`])**: scores interior edges by
//!    dihedral curvature and Green-Lagrange / engineering compression strain
//!    `1.0 - |e_3d| / |e_2d|`, then executes deterministic conformal 1-to-2, 1-to-3, and 1-to-4
//!    red-green triangle splits with zero T-junctions, cleanly interpolating all vertex attributes
//!    and rebuilding `tri_dm_inv`, `tri_rest_area`, pin-preserving lumped `inv_mass`, bending
//!    hinges, and smooth normals.

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::{Vec2, Vec3, atan2};
use blaze_own::Alloc;
use blaze_units::Length;

use crate::mesh2d::{
    ClothMesh, HalfEdge, Mesh2DError, at, at_mut, collect_half_edges, manifold_pairs, rebuild_bending_hinges,
    recompute_normals,
};
use crate::pattern::PatternSet;
use crate::{Scratch, push, push_in};

/// Parameters controlling ARCSim-style adaptive cloth refinement and fold-ridge edge flips.
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct RemeshOpts {
    /// Minimum allowed 2D rest edge length eligible for splitting (default `5.0 mm`).
    pub min_edge_len: Length = Length::nm(5_000_000),
    /// Dihedral bend angle threshold in radians above which an edge is refined (default `0.28 rad`).
    pub curvature_rad_threshold: f64 = 0.28,
    /// Compression strain threshold `1.0 - |e_3d| / |e_2d|` above which an edge is refined
    /// (default `0.06` = 6% buckling compression).
    pub compression_threshold: f64 = 0.06,
    /// Maximum number of interior edges split in one refinement pass (default `256`).
    pub max_splits: u32 = 256,
    /// Whether to run deterministic fold-ridge edge flipping alongside refinement (default `true`).
    pub enable_fold_flips: bool = true,
}

/// Summary report returned by [`adaptive_refine_cloth`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct RemeshReport {
    /// Number of interior manifold edges flipped to align with fold ridges.
    pub edges_flipped: u32,
    /// Number of interior edges split.
    pub edges_split: u32,
    /// Number of newly created midpoint vertices appended to `mesh`.
    pub new_verts: u32,
    /// Net number of newly added triangles in `mesh.get().triangles`.
    pub new_tris: u32,
}

fn validate_remesh(mesh: &ClothMesh<'_>, patterns: &PatternSet<'_>) -> Result<(), Mesh2DError> {
    let columns = mesh.get();
    columns.validate_topology(patterns)?;
    // Bound fourth-order squared cross products, including accumulation at a welded root.
    if columns.pos.iter().chain(columns.init_pos.iter()).any(|&p| !(p.dot(p) <= 1e140))
        || columns.normals.iter().any(|&p| !p.dot(p).is_finite())
        || columns.rest_uv_m.iter().chain(columns.panel_st.iter()).any(|&p| !(p.dot(p) <= 1e140))
        || columns.seam_depth_m.iter().any(|&d| !d.is_finite())
        || columns.inv_mass.iter().any(|&m| !m.is_finite() || m < 0.0)
    {
        return Err(Mesh2DError::InvalidInput { what: "remesh geometry or mass" });
    }
    for (ti, &[a, b, c]) in columns.triangles.iter().enumerate() {
        let uv = at(&columns.rest_uv_m, idx(a))?;
        let det = (at(&columns.rest_uv_m, idx(b))? - uv).cross(at(&columns.rest_uv_m, idx(c))? - uv);
        let fabric = usize::from(at(&columns.tri_fabric, ti)?);
        let density = patterns.get().fabrics.get(fabric).ok_or(Mesh2DError::InvalidTopology)?.density_kg_m2();
        // Keep the smallest accepted child mass positive and the largest welded sum finite.
        if det.abs() <= 1e-12 || !(density >= 1e-140 && density <= 1e140) {
            return Err(Mesh2DError::InvalidInput { what: "remesh rest triangle or fabric density" });
        }
    }
    // Splitting preserves triangle order, so panel ranges can be rebuilt with a prefix sum.
    let mut cursor = 0usize;
    for (index, panel) in columns.panels.iter().enumerate() {
        if idx(panel.tri_start) != cursor {
            return Err(Mesh2DError::InvalidTopology);
        }
        let end = cursor.checked_add(idx(panel.tri_count)).ok_or(Mesh2DError::SizeOverflow)?;
        let ids = columns.tri_panel.get(cursor..end).ok_or(Mesh2DError::InvalidTopology)?;
        if ids.iter().any(|&id| usize::from(id) != index) {
            return Err(Mesh2DError::InvalidTopology);
        }
        cursor = end;
    }
    if cursor != columns.triangles.len() {
        return Err(Mesh2DError::InvalidTopology);
    }
    Ok(())
}

/// Unsigned dihedral bend angle in `[0, pi]` between triangles `(p0, p1, p2)` and `(p1, p0, p3)`.
#[inline]
fn dihedral_angle_abs(p0: Vec3, p1: Vec3, p2: Vec3, p3: Vec3) -> f64 {
    let e = p1 - p0;
    let elen = e.length();
    if elen <= 1e-12 {
        return 0.0;
    }
    let e_hat = e * (1.0 / elen);
    let n1 = e.cross(p2 - p0);
    let n2 = (p3 - p0).cross(e);
    let l1 = n1.length();
    let l2 = n2.length();
    if l1 <= 1e-14 || l2 <= 1e-14 {
        return 0.0;
    }
    let n1_hat = n1 * (1.0 / l1);
    let n2_hat = n2 * (1.0 / l2);
    let sin_t = n1_hat.cross(n2_hat).dot(e_hat);
    let cos_t = n1_hat.dot(n2_hat).clamp(-1.0, 1.0);
    atan2(sin_t, cos_t).abs()
}

/// Scale-invariant 2D triangle aspect distortion (`1.0` for equilateral, larger for skinny).
#[inline]
fn tri_aspect_distortion_2d(a: Vec2, b: Vec2, c: Vec2) -> f64 {
    let e0 = b - a;
    let e1 = c - b;
    let e2 = a - c;
    let area2 = e0.cross(c - a).abs();
    if area2 <= 1e-14 {
        return 1e9;
    }
    let perim_sq = e0.dot(e0) + e1.dot(e1) + e2.dot(e2);
    // For an equilateral triangle of side s: perim_sq = 3 s^2, area2 = sqrt(3)/2 s^2 -> ratio = 2*sqrt(3).
    perim_sq / (area2 * 3.464_101_615_137_754_4)
}

/// Recompute `tri_dm_inv`, `tri_rest_area`, and welded lumped `inv_mass` while strictly preserving
/// all pinned (`inv_mass == 0.0`) vertices.
fn recompute_rest_mechanics_preserving_pins(
    mesh: &mut ClothMesh<'_>,
    patterns: &PatternSet<'_>,
    scratch: Alloc<'_>,
) -> Result<(), Mesh2DError> {
    let n_verts = mesh.get().pos.len();
    let mut root_pinned = Scratch::<bool>::new(scratch);
    let mut root_mass = Scratch::<f64>::new(scratch);
    for _ in 0..n_verts {
        push(&mut root_pinned, false)?;
        push(&mut root_mass, 0.0f64)?;
    }
    for (&mass, &root) in mesh.get().inv_mass.iter().zip(mesh.get().weld_rep.iter()) {
        if mass <= 0.0 {
            *at_mut(root_pinned.as_mut_slice(), idx(root))? = true;
        }
    }

    let alloc = mesh.alloc();
    let mesh = mesh.columns_mut();
    mesh.tri_dm_inv.clear();
    mesh.tri_rest_area.clear();

    for ti in 0..mesh.triangles.len() {
        let [a, b, c] = at(&mesh.triangles, ti)?;
        let v_mass = mesh.append_rest_triangle(ti, patterns, alloc)?;
        for vertex in [a, b, c] {
            let root = at(&mesh.weld_rep, idx(vertex))?;
            let mass = at_mut(root_mass.as_mut_slice(), idx(root))?;
            *mass += v_mass;
            if !mass.is_finite() {
                return Err(Mesh2DError::InvalidInput { what: "welded remesh mass" });
            }
        }
    }

    for (inv, &root) in mesh.inv_mass.iter_mut().zip(mesh.weld_rep.iter()) {
        let mass = at(root_mass.as_slice(), idx(root))?;
        *inv = if at(root_pinned.as_slice(), idx(root))? || mass <= 1e-12 { 0.0 } else { 1.0 / mass };
    }
    Ok(())
}

#[inline]
fn raw_edge_exists(edges: &[HalfEdge], u: u32, v: u32) -> bool {
    let key = if u < v { (u, v) } else { (v, u) };
    edges.binary_search_by_key(&key, |e| (e.lo, e.hi)).is_ok()
}

fn welded_position(mesh: &ClothMesh<'_>, vertex: u32) -> Result<Vec3, Mesh2DError> {
    let root = at(&mesh.get().weld_rep, idx(vertex))?;
    at(&mesh.get().pos, idx(root))
}

/// Deterministically flip interior manifold edges `(v0, v1)` shared by two same-panel, same-fabric
/// triangles `(v0, v1, v2)` and `(v1, v0, v3)` when the opposite diagonal `(v2, v3)` aligns better
/// with the local fold ridge or significantly improves 2D aspect distortion while keeping a
/// strictly convex 2D `rest_uv_m` quad with positive oriented area.
/// Discard the mesh on allocation failure during the post-flip mechanics rebuild.
pub fn flip_fold_edges(
    mesh: &mut ClothMesh<'_>,
    patterns: &PatternSet<'_>,
    scratch: Alloc<'_>,
) -> Result<u32, Mesh2DError> {
    validate_remesh(mesh, patterns)?;
    let n_tris = mesh.get().triangles.len();
    if n_tris < 2 {
        return Ok(0);
    }

    let edges = collect_half_edges(&mesh.get().triangles, None, scratch)?;
    let mut tri_touched = Scratch::<bool>::new(scratch);
    for _ in 0..n_tris {
        push(&mut tri_touched, false)?;
    }

    let mut flipped = 0u32;
    for (e0, e1) in manifold_pairs(edges.as_slice()) {
        let t0 = idx(e0.tri);
        let t1 = idx(e1.tri);
        if !at(tri_touched.as_slice(), t0)?
            && !at(tri_touched.as_slice(), t1)?
            && e0.v0 == e1.v1
            && e0.v1 == e1.v0
            && e0.opp != e1.opp
            && at(&mesh.get().tri_panel, t0)? == at(&mesh.get().tri_panel, t1)?
            && at(&mesh.get().tri_fabric, t0)? == at(&mesh.get().tri_fabric, t1)?
        {
            let v0 = e0.v0;
            let v1 = e0.v1;
            let v2 = e0.opp;
            let v3 = e1.opp;

            // Never introduce a duplicate edge that already exists in the mesh.
            if !raw_edge_exists(edges.as_slice(), v2, v3) {
                let u0 = at(&mesh.get().rest_uv_m, idx(v0))?;
                let u1 = at(&mesh.get().rest_uv_m, idx(v1))?;
                let u2 = at(&mesh.get().rest_uv_m, idx(v2))?;
                let u3 = at(&mesh.get().rest_uv_m, idx(v3))?;

                // Preserve exact panel winding orientation (`flip_normal` panels have negative 2D det).
                let area_old0 = (u1 - u0).cross(u2 - u0);
                let area_old1 = (u0 - u1).cross(u3 - u1);
                let sign = if area_old0 >= 0.0 { 1.0 } else { -1.0 };
                let total_area = area_old0.abs() + area_old1.abs();

                if area_old0 * sign > 1e-12 && area_old1 * sign > 1e-12 {
                    // Proposed flipped triangles: [v0, v3, v2] and [v1, v2, v3].
                    let area_new0 = (u3 - u0).cross(u2 - u0);
                    let area_new1 = (u2 - u1).cross(u3 - u1);
                    let min_area = (0.15 * total_area).max(1e-12);
                    if area_new0 * sign > min_area && area_new1 * sign > min_area {
                        let p0 = welded_position(mesh, v0)?;
                        let p1 = welded_position(mesh, v1)?;
                        let p2 = welded_position(mesh, v2)?;
                        let p3 = welded_position(mesh, v3)?;

                        let theta_cur = dihedral_angle_abs(p0, p1, p2, p3);
                        let theta_new = dihedral_angle_abs(p2, p3, p1, p0);

                        let aspect_old = tri_aspect_distortion_2d(u0, u1, u2).max(tri_aspect_distortion_2d(u1, u0, u3));
                        let aspect_new = tri_aspect_distortion_2d(u0, u3, u2).max(tri_aspect_distortion_2d(u1, u2, u3));

                        let fold_better = theta_cur > 0.16 && (theta_new + 0.06 < theta_cur) && aspect_new < 3.5;
                        let shape_better = (aspect_new < aspect_old * 0.80) && (theta_new <= theta_cur + 0.12);

                        if fold_better || shape_better {
                            let mesh = mesh.columns_mut();
                            *at_mut(&mut mesh.triangles, t0)? = [v0, v3, v2];
                            *at_mut(&mut mesh.triangles, t1)? = [v1, v2, v3];
                            *at_mut(tri_touched.as_mut_slice(), t0)? = true;
                            *at_mut(tri_touched.as_mut_slice(), t1)? = true;
                            flipped += 1;
                        }
                    }
                }
            }
        }
    }

    if flipped > 0 {
        recompute_rest_mechanics_preserving_pins(mesh, patterns, scratch)?;
        rebuild_bending_hinges(mesh, patterns)?;
        recompute_normals(mesh)?;
    }

    Ok(flipped)
}

/// ARCSim-style curvature- and compression-driven adaptive cloth refinement with conformal
/// red-green 1-to-2, 1-to-3, and 1-to-4 triangle splits and optional fold-ridge edge flips.
///
/// Appends new midpoint vertices after existing panel grid vertices so `PanelSlice::grid_vertex`
/// and boundary seam topology remain intact, then rebuilds rest mechanics (`tri_dm_inv`,
/// `tri_rest_area`, pin-preserving lumped `inv_mass`), bending hinges, and smooth normals.
/// Discard the mesh on allocation failure during the post-split mechanics rebuild.
pub fn adaptive_refine_cloth(
    mesh: &mut ClothMesh<'_>,
    patterns: &PatternSet<'_>,
    opts: RemeshOpts,
    scratch: Alloc<'_>,
) -> Result<RemeshReport, Mesh2DError> {
    validate_remesh(mesh, patterns)?;
    if !opts.curvature_rad_threshold.is_finite() || !opts.compression_threshold.is_finite() {
        return Err(Mesh2DError::InvalidInput { what: "remesh thresholds" });
    }
    let orig_verts = u32::try_from(mesh.get().pos.len())?;
    let orig_tris = u32::try_from(mesh.get().triangles.len())?;

    if orig_tris == 0 {
        return Ok(RemeshReport::default());
    }

    let min_len = opts.min_edge_len.as_m().max(1e-5);
    let curv_thr = opts.curvature_rad_threshold.max(1e-4);
    let comp_thr = opts.compression_threshold.max(1e-4);

    let mut edges_split = 0u32;
    let mut new_verts = 0u32;
    let mut new_tris = 0u32;

    if opts.max_splits > 0 {
        let half_edges = collect_half_edges(&mesh.get().triangles, None, scratch)?;

        #[derive(Clone, Copy)]
        struct SplitCandidate {
            lo: u32,
            hi: u32,
            score: f64,
        }

        let mut candidates = Scratch::<SplitCandidate>::new(scratch);

        for (e0, e1) in manifold_pairs(half_edges.as_slice()) {
            // Only split interior manifold intra-panel edges (preserves 1-to-1 welded seam pairs
            // and open border grid loops without T-junctions).
            let t0 = idx(e0.tri);
            let t1 = idx(e1.tri);
            let lo = idx(e0.lo);
            let hi = idx(e0.hi);
            let panel = at(&mesh.get().tri_panel, t0)?;
            let same_panel = panel == at(&mesh.get().tri_panel, t1)?
                && at(&mesh.get().vert_panel, lo)? == panel
                && at(&mesh.get().vert_panel, hi)? == panel;
            let pslice = at(&mesh.get().panels, usize::from(panel))?;
            let is_narrow_band = pslice.nu.min(pslice.nv) <= 6;
            let is_border_edge = at(&mesh.get().is_open_border, lo)? && at(&mesh.get().is_open_border, hi)?;
            if same_panel && !is_narrow_band && !is_border_edge && e0.v0 == e1.v1 && e0.v1 == e1.v0 && e0.opp != e1.opp
            {
                let len_2d = (at(&mesh.get().rest_uv_m, hi)? - at(&mesh.get().rest_uv_m, lo)?).length();
                if len_2d > min_len {
                    let p0 = welded_position(mesh, e0.v0)?;
                    let p1 = welded_position(mesh, e0.v1)?;
                    let p2 = welded_position(mesh, e0.opp)?;
                    let p3 = welded_position(mesh, e1.opp)?;

                    let len_3d = (p1 - p0).length();
                    let compression = 1.0 - (len_3d / len_2d);
                    let theta = dihedral_angle_abs(p0, p1, p2, p3);

                    if theta > curv_thr || compression > comp_thr {
                        // Longest-edge-weighted curvature/compression priority.
                        let metric = (theta / curv_thr).max(compression / comp_thr);
                        let score = metric * len_2d;
                        push(&mut candidates, SplitCandidate { lo: e0.lo, hi: e0.hi, score })?;
                    }
                }
            }
        }

        // Deterministic sort: highest score first, ties broken canonically by (lo, hi).
        candidates.as_mut_slice().sort_unstable_by(|a, b| b.score.total_cmp(&a.score).then_with(|| (a.lo, a.hi).cmp(&(b.lo, b.hi))));
        let split_count = candidates.len().min(idx(opts.max_splits));
        candidates.truncate(split_count);

        if !candidates.as_slice().is_empty() {
            // One midpoint and exactly two additional faces per selected manifold edge.
            let splits = u32::try_from(split_count)?;
            let added = splits.checked_mul(2).ok_or(Mesh2DError::SizeOverflow)?;
            if idx(orig_verts.checked_add(splits).ok_or(Mesh2DError::SizeOverflow)?) > crate::MAX_ELEMENTS
                || idx(orig_tris.checked_add(added).ok_or(Mesh2DError::SizeOverflow)?) > crate::MAX_ELEMENTS
            {
                return Err(Mesh2DError::SizeOverflow);
            }
            let alloc = mesh.alloc();
            let owner = &mut *mesh;
            let mesh = owner.columns_mut();
            with alloc = alloc {
                mesh.pos.try_reserve(split_count)?;
                mesh.init_pos.try_reserve(split_count)?;
                mesh.normals.try_reserve(split_count)?;
                mesh.rest_uv_m.try_reserve(split_count)?;
                mesh.panel_st.try_reserve(split_count)?;
                mesh.vert_panel.try_reserve(split_count)?;
                mesh.inv_mass.try_reserve(split_count)?;
                mesh.vert_fabric.try_reserve(split_count)?;
                mesh.weld_rep.try_reserve(split_count)?;
                mesh.seam_depth_m.try_reserve(split_count)?;
                mesh.is_open_border.try_reserve(split_count)?;
                mesh.triangles.try_reserve(idx(added))?;
                mesh.tri_panel.try_reserve(idx(added))?;
                mesh.tri_fabric.try_reserve(idx(added))?;
                mesh.tri_dm_inv.try_reserve(idx(added))?;
                mesh.tri_rest_area.try_reserve(idx(added))?;
            }
            // Sort selected edges by (lo, hi) for deterministic O(log E) binary lookup.
            candidates.as_mut_slice().sort_unstable_by(|a, b| (a.lo, a.hi).cmp(&(b.lo, b.hi)));

            // Plan child faces against virtual midpoints before publishing any vertex.
            let rest_uv = |id: u32| -> Result<Vec2, Mesh2DError> {
                if id < orig_verts {
                    at(&mesh.rest_uv_m, idx(id))
                } else {
                    let edge = at(candidates.as_slice(), idx(id - orig_verts))?;
                    Ok((at(&mesh.rest_uv_m, idx(edge.lo))? + at(&mesh.rest_uv_m, idx(edge.hi))?) * 0.5)
                }
            };
            let find_mid = |u: u32, v: u32| -> Result<Option<u32>, Mesh2DError> {
                let key = if u < v { (u, v) } else { (v, u) };
                match candidates.as_slice().binary_search_by(|e| (e.lo, e.hi).cmp(&key)) {
                    Ok(i) => {
                        let offset = u32::try_from(i)?;
                        Ok(Some(orig_verts.checked_add(offset).ok_or(Mesh2DError::SizeOverflow)?))
                    }
                    Err(_) => Ok(None),
                }
            };

            // Rebuild triangle arrays conformally (1-to-1, 1-to-2 green, 1-to-3 conformal, or 1-to-4 red).
            let mut out_tris = Scratch::<[u32; 3]>::new(scratch);
            let mut out_panel = Scratch::<u16>::new(scratch);
            let mut out_fabric = Scratch::<u16>::new(scratch);

            let mut emit = |tri: [u32; 3], p: u16, f: u16| -> Result<(), Mesh2DError> {
                let [a, b, c] = tri;
                let ua = rest_uv(a)?;
                let det = (rest_uv(b)? - ua).cross(rest_uv(c)? - ua);
                if det.abs() <= 1e-12 {
                    return Err(Mesh2DError::InvalidInput { what: "singular refinement child" });
                }
                push(&mut out_tris, tri)?;
                push(&mut out_panel, p)?;
                push(&mut out_fabric, f)?;
                Ok(())
            };

            for ti in 0..mesh.triangles.len() {
                let [a, b, c] = at(&mesh.triangles, ti)?;
                let p = at(&mesh.tri_panel, ti)?;
                let f = at(&mesh.tri_fabric, ti)?;
                let mab = find_mid(a, b)?;
                let mbc = find_mid(b, c)?;
                let mca = find_mid(c, a)?;

                match (mab, mbc, mca) {
                    (None, None, None) => {
                        emit([a, b, c], p, f)?;
                    }
                    // 1-to-2 green split
                    (Some(m), None, None) => {
                        emit([a, m, c], p, f)?;
                        emit([m, b, c], p, f)?;
                    }
                    (None, Some(m), None) => {
                        emit([a, b, m], p, f)?;
                        emit([a, m, c], p, f)?;
                    }
                    (None, None, Some(m)) => {
                        emit([a, b, m], p, f)?;
                        emit([b, c, m], p, f)?;
                    }
                    // 1-to-3 conformal split (corner triangle + shorter-diagonal split of remaining quad)
                    (Some(m0), Some(m1), None) => {
                        emit([m0, b, m1], p, f)?;
                        emit_conformal_quad(&rest_uv, [a, m0, m1, c], p, f, &mut emit)?;
                    }
                    (None, Some(m1), Some(m2)) => {
                        emit([m1, c, m2], p, f)?;
                        emit_conformal_quad(&rest_uv, [a, b, m1, m2], p, f, &mut emit)?;
                    }
                    (Some(m0), None, Some(m2)) => {
                        emit([a, m0, m2], p, f)?;
                        emit_conformal_quad(&rest_uv, [m0, b, c, m2], p, f, &mut emit)?;
                    }
                    // 1-to-4 red split
                    (Some(m0), Some(m1), Some(m2)) => {
                        emit([a, m0, m2], p, f)?;
                        emit([m0, b, m1], p, f)?;
                        emit([m1, c, m2], p, f)?;
                        emit([m0, m1, m2], p, f)?;
                    }
                }
            }

            // Create midpoint vertices cleanly interpolating all ClothMesh vertex attributes.
            for cand in candidates.as_slice().iter() {
                let lo = idx(cand.lo);
                let hi = idx(cand.hi);
                let r_lo = idx(at(&mesh.weld_rep, lo)?);
                let r_hi = idx(at(&mesh.weld_rep, hi)?);

                let mid_id = u32::try_from(mesh.pos.len())?;
                let p_mid = (at(&mesh.pos, r_lo)? + at(&mesh.pos, r_hi)?) * 0.5;
                let init_mid = (at(&mesh.init_pos, lo)? + at(&mesh.init_pos, hi)?) * 0.5;
                let n_mid = (at(&mesh.normals, r_lo)? + at(&mesh.normals, r_hi)?)
                    .normalized()
                    .unwrap_or(at(&mesh.normals, r_lo)?);
                let uv_mid = (at(&mesh.rest_uv_m, lo)? + at(&mesh.rest_uv_m, hi)?) * 0.5;
                let st_mid = (at(&mesh.panel_st, lo)? + at(&mesh.panel_st, hi)?) * 0.5;
                let panel = at(&mesh.vert_panel, lo)?;
                let fabric = at(&mesh.vert_fabric, lo)?;
                let seam_depth = at(&mesh.seam_depth_m, lo)? * 0.5 + at(&mesh.seam_depth_m, hi)? * 0.5;
                let open_border = at(&mesh.is_open_border, lo)? && at(&mesh.is_open_border, hi)?;
                let inv_m =
                    if at(&mesh.inv_mass, r_lo)? <= 0.0 && at(&mesh.inv_mass, r_hi)? <= 0.0 { 0.0 } else { 1.0 };

                push_in(&mut mesh.pos, p_mid, alloc)?;
                push_in(&mut mesh.init_pos, init_mid, alloc)?;
                push_in(&mut mesh.normals, n_mid, alloc)?;
                push_in(&mut mesh.rest_uv_m, uv_mid, alloc)?;
                push_in(&mut mesh.panel_st, st_mid, alloc)?;
                push_in(&mut mesh.vert_panel, panel, alloc)?;
                push_in(&mut mesh.inv_mass, inv_m, alloc)?;
                push_in(&mut mesh.vert_fabric, fabric, alloc)?;
                push_in(&mut mesh.weld_rep, mid_id, alloc)?;
                push_in(&mut mesh.seam_depth_m, seam_depth, alloc)?;
                push_in(&mut mesh.is_open_border, open_border, alloc)?;
            }

            mesh.triangles.clear();
            mesh.tri_panel.clear();
            mesh.tri_fabric.clear();
            for panel in mesh.panels.iter_mut() {
                panel.tri_count = 0;
            }
            for ((&tri, &panel), &fabric) in out_tris.as_slice().iter().zip(out_panel.as_slice().iter()).zip(out_fabric.as_slice().iter()) {
                push_in(&mut mesh.triangles, tri, alloc)?;
                push_in(&mut mesh.tri_panel, panel, alloc)?;
                push_in(&mut mesh.tri_fabric, fabric, alloc)?;
                at_mut(&mut mesh.panels, usize::from(panel))?.tri_count += 1;
            }
            let mut start = 0;
            for panel in mesh.panels.iter_mut() {
                panel.tri_start = start;
                start += panel.tri_count;
            }

            edges_split = splits;
            new_verts = splits;
            new_tris = added;

            recompute_rest_mechanics_preserving_pins(owner, patterns, scratch)?;
            rebuild_bending_hinges(owner, patterns)?;
            recompute_normals(owner)?;
        }
    }

    let edges_flipped = if opts.enable_fold_flips { flip_fold_edges(mesh, patterns, scratch)? } else { 0 };

    Ok(RemeshReport { edges_flipped, edges_split, new_verts, new_tris })
}

/// Split convex quad `(q0, q1, q2, q3)` (CCW order) along the shorter 2D rest-UV diagonal so
/// 1-to-3 conformal splits never create degenerate slivers.
fn emit_conformal_quad<F>(
    rest_uv: &impl Fn(u32) -> Result<Vec2, Mesh2DError>,
    [q0, q1, q2, q3]: [u32; 4],
    panel: u16,
    fabric: u16,
    emit: &mut F,
) -> Result<(), Mesh2DError>
where
    F: FnMut([u32; 3], u16, u16) -> Result<(), Mesh2DError>,
{
    let d02 = rest_uv(q2)? - rest_uv(q0)?;
    let d13 = rest_uv(q3)? - rest_uv(q1)?;
    if d02.dot(d02) <= d13.dot(d13) {
        emit([q0, q1, q2], panel, fabric)?;
        emit([q0, q2, q3], panel, fabric)?;
    } else {
        emit([q0, q1, q3], panel, fabric)?;
        emit([q1, q2, q3], panel, fabric)?;
    }
    Ok(())
}
