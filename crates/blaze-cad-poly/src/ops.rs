//! Direct polyhedral B-Rep modeling operations:
//! - [`extrude_faces`] — topological region extrusion preserving lineage & tags
//! - [`inset_faces`] — exact mitered face-region inset with optional depth
//! - [`bevel_edges`] — sharp chamfer (`segments == 1`) & smooth circular fillet (`segments >= 2`)
//! - [`subsurf`] — crease-aware Catmull-Clark subdivision (DeRose-Kass-Truong rules)
//! - [`bisect_mesh`] — exact plane slicing with optional multi-loop / hole-aware planar cap
//! - [`deform_lattice`] — trilinear 2x2x2 Free-Form Deformation (FFD)

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::{abs, cos, sin, sqrt};
use blaze_own::cap::CompactVec;
use blaze_own::Alloc;
use blaze_units::Length;

use crate::PolyError;
use crate::mesh::{EdgeAdjacency, FaceMeta, FaceTag, MAX_MESH_ITEMS, MatId, PolyMesh};
use crate::selector::{EdgeSelector, FaceSelector, edge_mask, face_mask};
use crate::vec3::{
    add, cross, dot, is_finite_p3, item, len, u32_len, lerp, plane_basis, plus_zero_p3, point_in_poly2, polygon_area_vec,
    push_cap, scale, signed_area2, sub, triangulate_face_3d, triangulate_polygon_with_holes, unit, MAX_RING_VERTICES,
};

#[derive(Clone, Copy)]
struct VCorner {
    v: u32,
    face: u32,
    slot: u32,
    corner_id: u32,
    in_edge: u32,
    out_edge: u32,
    prev_v: u32,
    next_v: u32,
}

const EPS: f64 = 1e-9;

// ============================================================================
// 1. extrude_faces
// ============================================================================

/// Extrudes all faces matching `selector` along the selected region's area-weighted average
/// unit normal by `dist`, cleanly preserving face [`LineageId`](crate::LineageId) and
/// [`FaceTag`] on the extruded cap faces while creating watertight quad side walls.
pub fn extrude_faces(
    mesh: &PolyMesh,
    selector: &FaceSelector<'_>,
    dist: Length,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    let d = dist.as_m();
    let fc = mesh.face_count();
    let vc = mesh.vertex_count();
    let fmask = face_mask(mesh, selector, scratch)?;

    let mut selected_count = 0u32;
    let mut avg_n = [0.0, 0.0, 0.0];
    for (face, &selected) in fmask.as_slice().iter().enumerate() {
        if selected != 0 {
            selected_count += 1;
            avg_n = add(avg_n, polygon_area_vec(mesh.vertices(), mesh.face_vertices(u32_len(face))));
        }
    }

    if selected_count == 0 || dist.as_nm() == 0 {
        with alloc = scratch {
            fmask.free();
        }
        return mesh.clone_in(alloc);
    }

    let extrude_dir = match unit(avg_n) {
        Some(n) => n,
        None => {
            with alloc = scratch {
                fmask.free();
            }
            return Err(PolyError::DegenerateFace);
        }
    };
    let delta = scale(extrude_dir, d);

    let adj = match mesh.build_adjacency(scratch) {
        Ok(a) => a,
        Err(e) => {
            with alloc = scratch {
                fmask.free();
            }
            return Err(e);
        }
    };
    let mut v_role: CompactVec<u8> = CompactVec::new();
    let mut top_map: CompactVec<u32> = CompactVec::new();
    let mut tmp_ring: CompactVec<u32> = CompactVec::new();
    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();

    // Keep all scratch buffers outside the fallible walk so every exit frees them.
    let result = (|| -> Result<(), PolyError> {
        with alloc = scratch {
            v_role.try_resize(idx(vc), 0)?;
            top_map.try_reserve_exact(idx(vc))?;
        }
        // Bit 0 marks selected faces, bit 1 unselected faces and open boundaries.
        for f in 0..fc {
            let bit = if item(&fmask, idx(f))? != 0 { 1u8 } else { 2u8 };
            for &v in mesh.face_vertices(f) {
                *v_role.get_mut(idx(v)).ok_or(PolyError::InvalidVertexIndex)? |= bit;
            }
        }
        for pe in adj.edges() {
            if pe.half_count == 1 {
                *v_role.get_mut(idx(pe.v0)).ok_or(PolyError::InvalidVertexIndex)? |= 2;
                *v_role.get_mut(idx(pe.v1)).ok_or(PolyError::InvalidVertexIndex)? |= 2;
            }
        }

        // Shift interior vertices in place and duplicate boundary vertices after all originals.
        for (&orig_p, &role) in mesh.vertices().iter().zip(v_role.as_slice()) {
            let p = if role == 1 { add(orig_p, delta) } else { orig_p };
            let new_id = out.add_vertex(p, alloc)?;
            with alloc = scratch {
                push_cap(&mut top_map, new_id)?;
            }
        }
        for ((&p, &role), top) in mesh.vertices().iter().zip(v_role.as_slice()).zip(top_map.as_mut_slice()) {
            if role == 3 {
                *top = out.add_vertex(add(p, delta), alloc)?;
            }
        }

        for (face, &source_meta) in mesh.face_metas().iter().enumerate() {
            let fv = mesh.face_vertices(u32_len(face));
            let mut meta = source_meta;
            if item(&fmask, face)? != 0 {
                tmp_ring.clear();
                with alloc = scratch {
                    for &v in fv {
                        push_cap(&mut tmp_ring, item(&top_map, idx(v))?)?;
                    }
                }
                meta.op = op;
                out.add_face(tmp_ring.as_slice(), meta, alloc)?;
            } else {
                out.add_face(fv, meta, alloc)?;
            }
        }

        // Emit side walls along every boundary half-edge of the selected region.
        for e in 0..adj.edge_count() {
            let hs = adj.edge_halves(e);
            for h in hs {
                if item(&fmask, idx(h.face))? == 0 {
                    continue;
                }
                let mut twin_selected = false;
                for other in hs {
                    if other.face != h.face && item(&fmask, idx(other.face))? != 0 {
                        twin_selected = true;
                        break;
                    }
                }
                if !twin_selected {
                    let (u, v) = (h.origin, h.target);
                    let u_top = item(&top_map, idx(u))?;
                    let v_top = item(&top_map, idx(v))?;
                    let lineage = out.alloc_lineage();
                    let mat = item(mesh.face_metas(), idx(h.face))?.mat;
                    out.add_face(
                        &[u, v, v_top, u_top],
                        FaceMeta { lineage, tag: FaceTag::SIDE, op, mat },
                        alloc,
                    )?;
                }
            }
        }
        Ok(())
    })();
    with alloc = scratch {
        tmp_ring.free();
        top_map.free();
        v_role.free();
        fmask.free();
    }
    adj.free(scratch);
    if let Err(err) = result {
        out.free(alloc);
        return Err(err);
    }
    Ok(out)
}

// ============================================================================
// 2. inset_faces
// ============================================================================

/// Insets each face matching `selector` inward by exact perpendicular miter distance
/// `inset_dist` and offsets the inset face along its unit normal by `depth`.
///
/// The inset inner face preserves the source face's [`LineageId`](crate::LineageId) and
/// receives [`FaceTag::INSET`]; surrounding skirt quads inherit the source face's tag when
/// `depth == 0` or [`FaceTag::SIDE`] when `depth != 0`.
pub fn inset_faces(
    mesh: &PolyMesh,
    selector: &FaceSelector<'_>,
    inset_dist: Length,
    depth: Length,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    if !inset_dist.is_positive() {
        return Err(PolyError::InvalidParameter);
    }
    let d_in = inset_dist.as_m();
    let d_depth = depth.as_m();
    let fmask = face_mask(mesh, selector, scratch)?;
    if !fmask.as_slice().iter().any(|&selected| selected != 0) {
        with alloc = scratch {
            fmask.free();
        }
        return mesh.clone_in(alloc);
    }

    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();

    let mut inset_ring: CompactVec<u32> = CompactVec::new();
    let result = (|| -> Result<(), PolyError> {
        for &p in mesh.vertices() {
            out.add_vertex(p, alloc)?;
        }
        for (face, &orig_meta) in mesh.face_metas().iter().enumerate() {
            let f = u32_len(face);
            let fv = mesh.face_vertices(f);
            if item(&fmask, face)? == 0 {
                out.add_face(fv, orig_meta, alloc)?;
                continue;
            }
            let nrm = mesh.face_normal(f).ok_or(PolyError::DegenerateFace)?;
            let n = fv.len();
            inset_ring.clear();
            let depth_vec = scale(nrm, d_depth);
            for i in 0..n {
                let inset = face_corner_miter(mesh, fv, nrm, i, d_in).ok_or(PolyError::DegenerateFace)?;
                let qid = out.add_vertex(add(inset, depth_vec), alloc)?;
                with alloc = scratch {
                    push_cap(&mut inset_ring, qid)?;
                }
            }

            // Offsetting past a square's centre reverses every edge but preserves winding.
            let area = dot(polygon_area_vec(out.vertices(), inset_ring.as_slice()), nrm);
            if !area.is_finite() || area <= 1e-12 {
                return Err(PolyError::InsetTooLarge);
            }
            for k in 0..n {
                let next = (k + 1) % n;
                let edge = sub(item(mesh.vertices(), idx(item(fv, next)?))?, item(mesh.vertices(), idx(item(fv, k)?))?);
                let inner = sub(item(out.vertices(), idx(item(&inset_ring, next)?))?, item(out.vertices(), idx(item(&inset_ring, k)?))?);
                let advance = dot(edge, inner);
                if !advance.is_finite() || advance <= 0.0 {
                    return Err(PolyError::InsetTooLarge);
                }
            }

            out.add_face(
                inset_ring.as_slice(),
                FaceMeta { lineage: orig_meta.lineage, tag: FaceTag::INSET, op, mat: orig_meta.mat },
                alloc,
            )?;
            let tag = if depth.as_nm() == 0 { orig_meta.tag } else { FaceTag::SIDE };
            for i in 0..n {
                let next = (i + 1) % n;
                let quad = [item(fv, i)?, item(fv, next)?, item(&inset_ring, next)?, item(&inset_ring, i)?];
                let lineage = out.alloc_lineage();
                out.add_face(&quad, FaceMeta { lineage, tag, op, mat: orig_meta.mat }, alloc)?;
            }
        }
        Ok(())
    })();
    with alloc = scratch {
        inset_ring.free();
        fmask.free();
    }
    if let Err(err) = result {
        out.free(alloc);
        return Err(err);
    }
    Ok(out)
}

// ============================================================================
// 3. bevel_edges
// ============================================================================

/// Computes a smooth circular-fillet arc point at parameter `k / segments` (`0 <= k <= segments`)
/// between endpoint `a` (tangent to `a - corner_v`) and endpoint `b` (tangent to `b - corner_v`).
fn bevel_arc_point(corner_v: [f64; 3], a: [f64; 3], b: [f64; 3], k: u32, segments: u32) -> [f64; 3] {
    if k == 0 {
        return a;
    }
    if k == segments {
        return b;
    }
    // Center `C = a + b - corner_v`: exact inscribed circular/elliptical fillet tangent to
    // both planes (`q(0) = a` with `q'(0) || (corner_v - a)`, `q(pi/2) = b` with `q'(pi/2) || (b - corner_v)`).
    let center = sub(add(a, b), corner_v);
    let u = sub(a, center);
    let v = sub(b, center);
    let theta = (core::f64::consts::FRAC_PI_2 * f64::from(k)) / f64::from(segments);
    add(center, add(scale(u, cos(theta)), scale(v, sin(theta))))
}

/// Computes the point at `slot` offset inward by `w` from both incident edges.
fn face_corner_miter(mesh: &PolyMesh, fv: &[u32], nrm: [f64; 3], slot: usize, w: f64) -> Option<[f64; 3]> {
    let n = fv.len();
    let p_cur = *mesh.vertices().get(idx(*fv.get(slot)?))?;
    let p_prev = *mesh.vertices().get(idx(*fv.get(if slot == 0 { n - 1 } else { slot - 1 })?))?;
    let p_next = *mesh.vertices().get(idx(*fv.get((slot + 1) % n)?))?;
    let e_in = unit(sub(p_cur, p_prev))?;
    let e_out = unit(sub(p_next, p_cur))?;
    let in_prev = cross(nrm, e_in);
    let in_next = cross(nrm, e_out);
    let bis = add(in_prev, in_next);
    let denom = dot(bis, in_next);
    if !denom.is_finite() || denom <= 1e-9 {
        return None;
    }
    Some(add(p_cur, scale(bis, w / denom)))
}

/// Slides `p_cur` along edge `p_cur -> p_other` so that its perpendicular distance from the
/// adjacent beveled edge `p_cur -> p_bev` in the face plane equals `w`.
fn slide_along_edge(p_cur: [f64; 3], p_other: [f64; 3], p_bev: [f64; 3], w: f64) -> Option<[f64; 3]> {
    let dir_slide = unit(sub(p_other, p_cur))?;
    let dir_bev = unit(sub(p_bev, p_cur))?;
    let c = dot(dir_slide, dir_bev);
    let sin_sq = 1.0 - c * c;
    if !sin_sq.is_finite() || sin_sq <= 1e-12 {
        return None;
    }
    let slide_dist = w / sqrt(sin_sq);
    let edge_len = len(sub(p_other, p_cur));
    if !edge_len.is_finite() || slide_dist >= edge_len {
        return None;
    }
    Some(add(p_cur, scale(dir_slide, slide_dist)))
}

/// Bevels all manifold edges matching `edge_selector` by offset `width` with `segments`
/// profile subdivisions (`segments == 1` produces a sharp chamfer; `segments >= 2` produces
/// a smooth circular fillet). Preserves manifold watertightness across valence-1, valence-2
/// (e.g. `TopRim` loops), and valence-3+ bevel junctions (e.g. all 12 cube edges).
pub fn bevel_edges(
    mesh: &PolyMesh,
    edge_selector: &EdgeSelector<'_>,
    width: Length,
    segments: u32,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    if !width.is_positive() || segments == 0 {
        return Err(PolyError::InvalidParameter);
    }
    let w = width.as_m();
    let fc = mesh.face_count();
    let adj = mesh.build_adjacency(scratch)?;
    let ec = adj.edge_count();
    let emask = match edge_mask(mesh, &adj, edge_selector, scratch) {
        Ok(m) => m,
        Err(e) => {
            adj.free(scratch);
            return Err(e);
        }
    };

    let mut selected_edges = 0u32;
    for (edge, &selected) in emask.as_slice().iter().enumerate() {
        if selected != 0 {
            let hs = adj.edge_halves(u32_len(edge));
            if !matches!(hs, [a, b] if a.origin == b.target && a.face != b.face) {
                with alloc = scratch {
                    emask.free();
                }
                adj.free(scratch);
                return Err(PolyError::NonManifoldEdge);
            }
            selected_edges += 1;
        }
    }

    if selected_edges == 0 {
        with alloc = scratch {
            emask.free();
        }
        adj.free(scratch);
        return mesh.clone_in(alloc);
    }

    let mut face_corner_start: CompactVec<u32> = CompactVec::new();
    let mut vcorners: CompactVec<VCorner> = CompactVec::new();
    let mut corner_vid: CompactVec<u32> = CompactVec::new();
    let mut extra_range: CompactVec<(u32, u32)> = CompactVec::new();
    let mut edge_arc_v0: CompactVec<u32> = CompactVec::new();
    let mut edge_arc_v1: CompactVec<u32> = CompactVec::new();

    // All tables share the same lifetime and cleanup on allocation failure.
    let setup = with alloc = scratch {
        (|| -> Result<(), PolyError> {
            // Budget the ribbon corners before building either endpoint's profile.
            let strips = idx(selected_edges).checked_mul(idx(segments)).ok_or(PolyError::InvalidParameter)?;
            if strips > MAX_MESH_ITEMS / 4 {
                return Err(PolyError::InvalidParameter);
            }
            face_corner_start.try_reserve_exact(idx(fc) + 1)?;
            let mut total_corners = 0u32;
            for f in 0..fc {
                push_cap(&mut face_corner_start, total_corners)?;
                total_corners += u32_len(mesh.face_vertices(f).len());
            }
            push_cap(&mut face_corner_start, total_corners)?;
            vcorners.try_reserve_exact(idx(total_corners))?;
            // Adjacency omits zero-length steps between repeated vertex IDs.
            let edge_id = |a, b| adj.find_edge(a, b).ok_or(PolyError::DegenerateFace);
            for f in 0..fc {
                let fv = mesh.face_vertices(f);
                let n = fv.len();
                let base = item(&face_corner_start, idx(f))?;
                for slot in 0..n {
                    let prev_v = item(fv, if slot == 0 { n - 1 } else { slot - 1 })?;
                    let cur_v = item(fv, slot)?;
                    let next_v = item(fv, (slot + 1) % n)?;
                    let corner = VCorner {
                        v: cur_v,
                        face: f,
                        slot: u32_len(slot),
                        corner_id: base + u32_len(slot),
                        in_edge: edge_id(prev_v, cur_v)?,
                        out_edge: edge_id(cur_v, next_v)?,
                        prev_v,
                        next_v,
                    };
                    push_cap(&mut vcorners, corner)?;
                }
            }
            vcorners.sort_unstable_by(|a, b| a.v.cmp(&b.v).then_with(|| a.face.cmp(&b.face)).then_with(|| a.slot.cmp(&b.slot)));

            // A corner maps to a vertex or a slice of extra vertices at bevel endpoints.
            corner_vid.try_reserve_exact(idx(total_corners))?;
            corner_vid.try_resize(idx(total_corners), u32::MAX)?;
            extra_range.try_reserve_exact(idx(total_corners))?;
            extra_range.try_resize(idx(total_corners), (0, 0))?;

            // Endpoint profile offsets in arc_verts, ordered from f_fwd to f_bwd.
            for offsets in [&mut edge_arc_v0, &mut edge_arc_v1] {
                offsets.try_reserve_exact(idx(ec))?;
                offsets.try_resize(idx(ec), u32::MAX)?;
            }
            Ok(())
        })()
    };

    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();
    let mut extra_verts: CompactVec<u32> = CompactVec::new();
    let mut arc_verts: CompactVec<u32> = CompactVec::new();

    // Deferred corner cap faces (flat list of faces to append after vertex processing).
    let mut cap_verts: CompactVec<u32> = CompactVec::new();
    let mut cap_ends: CompactVec<u32> = CompactVec::new();

    // Process each vertex `v` in `vcorners`.
    let vclen = vcorners.len();
    let mut run_start = 0usize;
    let mut fan: CompactVec<VCorner> = CompactVec::new();
    let mut ordered_fan: CompactVec<VCorner> = CompactVec::new();
    let mut sector_starts: CompactVec<usize> = CompactVec::new();
    let mut sector_vid: CompactVec<u32> = CompactVec::new();
    let mut cap_ring: CompactVec<u32> = CompactVec::new();

    let prepared = (|| -> Result<(), PolyError> {
        setup?;
        while run_start < vclen {
            let v = item(&vcorners, run_start)?.v;
            // VCorner stores IDs from add_face-validated rings and find_edge on this adjacency.
            let pv = item(mesh.vertices(), idx(v))?;
            let mut run_end = run_start + 1;
            while run_end < vclen && item(&vcorners, run_end)?.v == v {
                run_end += 1;
            }
            let deg = run_end - run_start;

            // Check how many incident edges at `v` are beveled.
            let mut bev_count = 0usize;
            let mut i = run_start;
            while i < run_end {
                if item(&emask, idx(item(&vcorners, i)?.in_edge))? != 0 {
                    bev_count += 1;
                }
                i += 1;
            }

            if bev_count == 0 {
                // Untouched vertex: copy once and assign to all incident corners.
                let new_v = out.add_vertex(pv, alloc)?;
                let incident = vcorners.get(run_start..run_end).ok_or(PolyError::NonManifoldVertex)?;
                for corner in incident {
                    *corner_vid.get_mut(idx(corner.corner_id)).ok_or(PolyError::InvalidVertexIndex)? = new_v;
                }
                run_start = run_end;
                continue;
            }

            // Order incident corners in CW cyclic order around `v` (`ordered[m].in_edge == ordered[m+1].out_edge`,
            // matching our proved orientation where moving `m -> m+1` crosses `ordered[m].in_edge`).
            fan.clear();
            ordered_fan.clear();
            with alloc = scratch {
                let mut k = run_start;
                while k < run_end {
                    push_cap(&mut fan, item(&vcorners, k)?)?;
                    k += 1;
                }
            }

            // Pick a starting corner whose `out_edge` IS beveled (so sector 0 starts cleanly right after a beveled edge!).
            let mut start_pos = 0usize;
            let mut k = 0usize;
            while k < deg {
                if item(&emask, idx(item(&fan, k)?.out_edge))? != 0 {
                    start_pos = k;
                    break;
                }
                k += 1;
            }

            // Require one unique successor per corner and a single closed cycle.
            // A disconnected fan would leave some endpoint arc offsets at u32::MAX.
            let start_edge = item(&fan, start_pos)?.out_edge;
            fan.as_mut_slice().sort_unstable_by_key(|c| c.out_edge);
            if item(&emask, idx(start_edge))? == 0 || fan.as_slice().windows(2).any(|w| matches!(w, [a, b] if a.out_edge == b.out_edge)) {
                return Err(PolyError::NonManifoldVertex);
            }
            let mut target_edge = start_edge;
            let mut steps = 0usize;
            while steps < deg {
                let cur_idx = match fan.as_slice().binary_search_by_key(&target_edge, |c| c.out_edge) {
                    Ok(i) => i,
                    Err(_) => {
                        return Err(PolyError::NonManifoldVertex);
                    }
                };
                let cur_c = item(&fan, cur_idx)?;
                with alloc = scratch {
                    push_cap(&mut ordered_fan, cur_c)?;
                }
                target_edge = cur_c.in_edge;
                steps += 1;
                if target_edge == start_edge {
                    break;
                }
            }
            if target_edge != start_edge || ordered_fan.len() != deg {
                return Err(PolyError::NonManifoldVertex);
            }

            // Partition `ordered_fan` into `M = bev_count` sectors separated by beveled edges.
            // Sector `s` consists of contiguous corners `ordered_fan[sector_starts[s] .. sector_end]`.
            // The last corner of sector `s` has beveled `in_edge`, which equals the `out_edge` of the first corner of sector `(s+1) % M`.
            sector_starts.clear();
            sector_vid.clear();
            with alloc = scratch {
                push_cap(&mut sector_starts, 0usize)?;
            }
            let mut k = 0usize;
            while k + 1 < deg {
                if item(&emask, idx(item(&ordered_fan, k)?.in_edge))? != 0 {
                    with alloc = scratch {
                        push_cap(&mut sector_starts, k + 1)?;
                    }
                }
                k += 1;
            }

            let num_sectors = sector_starts.len();

            if num_sectors == 1 {
                // Case 1: Single beveled edge terminating at `v`!
                // `ordered_fan[0]` has beveled `out_edge` (f_out); `ordered_fan[deg-1]` has beveled `in_edge` (f_in).
                // Wait: in CW order `ordered_fan[0].out_edge == ordered_fan[deg-1].in_edge == beveled edge e`!
                let c_out = item(&ordered_fan, 0)?;
                let c_in = item(&ordered_fan, deg - 1)?;
                let bev_e = c_out.out_edge;
                let bev_other = item(mesh.vertices(), idx(c_out.next_v))?;

                // Slide `p_out` along `c_out.in_edge` (`v -> c_out.prev_v`) and `p_in` along `c_in.out_edge` (`v -> c_in.next_v`).
                let p_out = match slide_along_edge(pv, item(mesh.vertices(), idx(c_out.prev_v))?, bev_other, w) {
                    Some(p) => p,
                    None => {
                        return Err(PolyError::DegenerateFace);
                    }
                };
                let p_in = match slide_along_edge(pv, item(mesh.vertices(), idx(c_in.next_v))?, bev_other, w) {
                    Some(p) => p,
                    None => {
                        return Err(PolyError::DegenerateFace);
                    }
                };

                let vid_out = out.add_vertex(p_out, alloc)?;
                let vid_in = out.add_vertex(p_in, alloc)?;

                *corner_vid.get_mut(idx(c_out.corner_id)).ok_or(PolyError::InvalidVertexIndex)? = vid_out;
                *corner_vid.get_mut(idx(c_in.corner_id)).ok_or(PolyError::InvalidVertexIndex)? = vid_in;

                // Build profile arc from `vid_in` (f_in) to `vid_out` (f_out) OR `vid_out` to `vid_in`:
                // Check canonical direction of `bev_e`:
                // `c_out` has `v -> bev_other`. If `v == pe.v0`, `c_out` is `f_fwd` and `c_in` is `f_bwd`!
                // If `v == pe.v1`, `c_in` is `f_fwd` and `c_out` is `f_bwd`!
                let pe = item(adj.edges(), idx(bev_e))?;
                let arc_start = u32_len(arc_verts.len());
                let (a_pt, b_pt, a_id, b_id) = if v == pe.v0 {
                    (p_out, p_in, vid_out, vid_in)
                } else {
                    (p_in, p_out, vid_in, vid_out)
                };

                let mut seg_k = 0u32;
                while seg_k <= segments {
                    let vid = if seg_k == 0 {
                        a_id
                    } else if seg_k == segments {
                        b_id
                    } else {
                        let pt = bevel_arc_point(pv, a_pt, b_pt, seg_k, segments);
                        out.add_vertex(pt, alloc)?
                    };
                    with alloc = scratch {
                        push_cap(&mut arc_verts, vid)?;
                    }
                    seg_k += 1;
                }
                if v == pe.v0 {
                    *edge_arc_v0.get_mut(idx(bev_e)).ok_or(PolyError::InvalidVertexIndex)? = arc_start;
                } else {
                    *edge_arc_v1.get_mut(idx(bev_e)).ok_or(PolyError::InvalidVertexIndex)? = arc_start;
                }

                // Handle the remaining `deg - 2` non-beveled faces `ordered_fan[1 .. deg - 1]`.
                if deg == 3 {
                    // Single middle face `ordered_fan[1]` sits between `c_out` (incoming `c_out.prev_v -> v`)
                    // and `c_in` (outgoing `v -> c_in.next_v`): wait, in CW order:
                    // `ordered_fan[1].out_edge == c_out.in_edge` (`v -> c_out.prev_v`, where `vid_out` sits!)
                    // `ordered_fan[1].in_edge == c_in.out_edge` (`c_in.next_v -> v`, where `vid_in` sits!)
                    // So `ordered_fan[1]` replaces `v` with `[vid_in -> ... -> vid_out]`!
                    let mid = item(&ordered_fan, 1)?;
                    let ex_start = u32_len(extra_verts.len());
                    let mut sk = 0u32;
                    while sk <= segments {
                        let vid = if v == pe.v0 {
                            // arc runs out -> in, so reverse to get in -> out
                            item(&arc_verts, idx(arc_start + segments - sk))?
                        } else {
                            // arc runs in -> out
                            item(&arc_verts, idx(arc_start + sk))?
                        };
                        with alloc = scratch {
                            push_cap(&mut extra_verts, vid)?;
                        }
                        sk += 1;
                    }
                    let ex_end = u32_len(extra_verts.len());
                    *extra_range.get_mut(idx(mid.corner_id)).ok_or(PolyError::InvalidVertexIndex)? = (ex_start, ex_end);
                } else if deg >= 4 {
                    // Keep original vertex `v` for the interior non-beveled faces and cap the end with triangles!
                    let vid_orig = out.add_vertex(pv, alloc)?;
                    // `ordered_fan[1]` shares `out_edge` with `c_out.in_edge` (`vid_out`), so it replaces `v` with `[vid_orig, vid_out]`.
                    let c1 = item(&ordered_fan, 1)?;
                    let ex1_s = u32_len(extra_verts.len());
                    with alloc = scratch {
                        push_cap(&mut extra_verts, vid_orig).and_then(|()| push_cap(&mut extra_verts, vid_out))?;
                    }
                    *extra_range.get_mut(idx(c1.corner_id)).ok_or(PolyError::InvalidVertexIndex)? = (ex1_s, u32_len(extra_verts.len()));

                    // `ordered_fan[deg - 2]` shares `in_edge` with `c_in.out_edge` (`vid_in`), so it replaces `v` with `[vid_in, vid_orig]`.
                    let c_last = item(&ordered_fan, deg - 2)?;
                    let ex2_s = u32_len(extra_verts.len());
                    with alloc = scratch {
                        push_cap(&mut extra_verts, vid_in).and_then(|()| push_cap(&mut extra_verts, vid_orig))?;
                    }
                    *extra_range.get_mut(idx(c_last.corner_id)).ok_or(PolyError::InvalidVertexIndex)? = (ex2_s, u32_len(extra_verts.len()));

                    // Middle faces strictly between keep `vid_orig`.
                    let mut m = 2usize;
                    while m + 2 < deg {
                        *corner_vid.get_mut(idx(item(&ordered_fan, m)?.corner_id)).ok_or(PolyError::InvalidVertexIndex)? = vid_orig;
                        m += 1;
                    }

                    // Cap triangles `(vid_orig, arc_in_to_out[k], arc_in_to_out[k+1])`!
                    let mut sk = 0u32;
                    while sk < segments {
                        let va = if v == pe.v0 {
                            item(&arc_verts, idx(arc_start + segments - sk))?
                        } else {
                            item(&arc_verts, idx(arc_start + sk))?
                        };
                        let vb = if v == pe.v0 {
                            item(&arc_verts, idx(arc_start + segments - (sk + 1)))?
                        } else {
                            item(&arc_verts, idx(arc_start + sk + 1))?
                        };
                        with alloc = scratch {
                            push_cap(&mut cap_verts, vid_orig)
                                .and_then(|()| push_cap(&mut cap_verts, va))
                                .and_then(|()| push_cap(&mut cap_verts, vb))
                                .and_then(|()| push_cap(&mut cap_ends, u32_len(cap_verts.len())))?;
                        }
                        sk += 1;
                    }
                }
                run_start = run_end;
                continue;
            }

            // Cases 2 and 3+ (`num_sectors >= 2`):
            // Compute one corner vertex per sector!
            let mut s = 0usize;
            while s < num_sectors {
                let s_start = item(&sector_starts, s)?;
                let s_end = if s + 1 < num_sectors { item(&sector_starts, s + 1)? } else { deg };
                let s_len = s_end - s_start;
                let pt = if s_len == 1 {
                    // Single-face sector: both its edges at `v` are beveled -> exact inward miter point!
                    let c = item(&ordered_fan, s_start)?;
                    match mesh.face_normal(c.face).and_then(|nrm| {
                        face_corner_miter(mesh, mesh.face_vertices(c.face), nrm, idx(c.slot), w)
                    }) {
                        Some(p) => p,
                        None => {
                            return Err(PolyError::DegenerateFace);
                        }
                    }
                } else {
                    // Multi-face sector: bordered by two beveled edges, with non-beveled interior edge(s)
                    // between `ordered_fan[s_start]` and `ordered_fan[s_end - 1]`.
                    // Slide along the interior non-beveled edge(s) by exact offset `w / sin(angle)`.
                    let c_first = item(&ordered_fan, s_start)?;
                    let c_last = item(&ordered_fan, s_end - 1)?;
                    // Interior edge between `c_first` and `ordered_fan[s_start + 1]` is `c_first.in_edge` (`v -> c_first.prev_v`).
                    let p1 = slide_along_edge(
                        pv, item(mesh.vertices(), idx(c_first.prev_v))?, item(mesh.vertices(), idx(c_first.next_v))?, w,
                    );
                    let p_slide = if s_len == 2 {
                        // Single non-beveled edge between the two faces (exact cube `TopRim` corner!).
                        p1
                    } else {
                        // Average slide across the two boundary faces of the sector.
                        let p2 = slide_along_edge(
                            pv, item(mesh.vertices(), idx(c_last.next_v))?, item(mesh.vertices(), idx(c_last.prev_v))?, w,
                        );
                        match (p1, p2) {
                            (Some(a), Some(b)) => Some(lerp(a, b, 0.5)),
                            (Some(_), None) | (None, Some(_)) | (None, None) => None,
                        }
                    };
                    match p_slide {
                        Some(p) => p,
                        None => {
                            return Err(PolyError::DegenerateFace);
                        }
                    }
                };

                let svid = out.add_vertex(pt, alloc)?;
                with alloc = scratch {
                    push_cap(&mut sector_vid, svid)?;
                }
                let mut k = s_start;
                while k < s_end {
                    *corner_vid.get_mut(idx(item(&ordered_fan, k)?.corner_id)).ok_or(PolyError::InvalidVertexIndex)? = svid;
                    k += 1;
                }
                s += 1;
            }

            // One successful add_vertex per sector. Neither sector nor cap IDs
            // are read until all their pushes have succeeded.
            if num_sectors == 2 {
                // Case 2 (e.g. `TopRim` corner): 2 beveled edges share ONE profile arc between `sector_vid[0]` and `sector_vid[1]`!
                let s0_vid = item(&sector_vid, 0)?;
                let s1_vid = item(&sector_vid, 1)?;
                let p0 = item(out.vertices(), idx(s0_vid))?;
                let p1 = item(out.vertices(), idx(s1_vid))?;

                // Create the single arc `0 -> 1` (segments + 1 vertices).
                let shared_start = u32_len(arc_verts.len());
                let mut sk = 0u32;
                while sk <= segments {
                    let vid = if sk == 0 {
                        s0_vid
                    } else if sk == segments {
                        s1_vid
                    } else {
                        let pt = bevel_arc_point(pv, p0, p1, sk, segments);
                        out.add_vertex(pt, alloc)?
                    };
                    with alloc = scratch {
                        push_cap(&mut arc_verts, vid)?;
                    }
                    sk += 1;
                }

                // Also store reversed copy `1 -> 0` so each beveled edge can index its exact `f_fwd -> f_bwd` order!
                let rev_start = u32_len(arc_verts.len());
                let mut sk = 0u32;
                while sk <= segments {
                    let vid = item(&arc_verts, idx(shared_start + segments - sk))?;
                    with alloc = scratch {
                        push_cap(&mut arc_verts, vid)?;
                    }
                    sk += 1;
                }

                // Assign arcs to the two beveled edges:
                // Edge `e_0` sits between sector 0 (incoming `c_in`) and sector 1 (outgoing `c_out`).
                // Edge `e_1` sits between sector 1 (incoming) and sector 0 (outgoing).
                let mut si = 0usize;
                while si < 2 {
                    let next_si = (si + 1) % 2;
                    let s_end = if si + 1 < num_sectors { item(&sector_starts, si + 1)? } else { deg };
                    let c_in = item(&ordered_fan, s_end - 1)?;
                    let bev_e = c_in.in_edge;
                    let pe = item(adj.edges(), idx(bev_e))?;
                    // If `v == pe.v0`: `f_fwd` is `next_si` (outgoing `v0 -> v1`), `f_bwd` is `si` (incoming `v1 -> v0`).
                    // So `f_fwd -> f_bwd` runs `next_si -> si`!
                    // If `v == pe.v1`: `f_fwd` is `si` (incoming `v0 -> v1`), `f_bwd` is `next_si` (outgoing `v1 -> v0`).
                    // So `f_fwd -> f_bwd` runs `si -> next_si`!
                    let fwd_is_0_to_1 = if v == pe.v0 {
                        next_si == 0
                    } else {
                        si == 0
                    };
                    let chosen = if fwd_is_0_to_1 { shared_start } else { rev_start };
                    if v == pe.v0 {
                        *edge_arc_v0.get_mut(idx(bev_e)).ok_or(PolyError::InvalidVertexIndex)? = chosen;
                    } else {
                        *edge_arc_v1.get_mut(idx(bev_e)).ok_or(PolyError::InvalidVertexIndex)? = chosen;
                    }
                    si += 1;
                }
            } else {
                // Case 3+ (`num_sectors >= 3`, e.g. cube corner with 3 beveled edges!):
                // Build an arc for each beveled edge `e_s` between `sector[s]` and `sector[(s+1) % M]`,
                // and build a closed corner cap walking `sector[0] -> sector[1] -> ... -> sector[M-1] -> sector[0]`!
                cap_ring.clear();
                let mut si = 0usize;
                while si < num_sectors {
                    let next_si = (si + 1) % num_sectors;
                    let s_end = if si + 1 < num_sectors { item(&sector_starts, si + 1)? } else { deg };
                    let c_in = item(&ordered_fan, s_end - 1)?;
                    let bev_e = c_in.in_edge;
                    let pe = item(adj.edges(), idx(bev_e))?;

                    let v_from = item(&sector_vid, si)?;
                    let v_to = item(&sector_vid, next_si)?;
                    let p_from = item(out.vertices(), idx(v_from))?;
                    let p_to = item(out.vertices(), idx(v_to))?;

                    // Create vertices along `si -> next_si` (`segments + 1` points).
                    let arc_start_forward = u32_len(arc_verts.len());
                    let mut sk = 0u32;
                    while sk <= segments {
                        let vid = if sk == 0 {
                            v_from
                        } else if sk == segments {
                            v_to
                        } else {
                            let pt = bevel_arc_point(pv, p_from, p_to, sk, segments);
                            out.add_vertex(pt, alloc)?
                        };
                        with alloc = scratch {
                            push_cap(&mut arc_verts, vid)?;
                        }
                        if sk < segments {
                            with alloc = scratch {
                                push_cap(&mut cap_ring, vid)?;
                            }
                        }
                        sk += 1;
                    }

                    // Determine whether `f_fwd -> f_bwd` is `si -> next_si` (`v == pe.v1`) or `next_si -> si` (`v == pe.v0`).
                    if v == pe.v1 {
                        *edge_arc_v1.get_mut(idx(bev_e)).ok_or(PolyError::InvalidVertexIndex)? = arc_start_forward;
                    } else {
                        let rev_start = u32_len(arc_verts.len());
                        let mut sk = 0u32;
                        while sk <= segments {
                            let vid = item(&arc_verts, idx(arc_start_forward + segments - sk))?;
                            with alloc = scratch {
                                push_cap(&mut arc_verts, vid)?;
                            }
                            sk += 1;
                        }
                        *edge_arc_v0.get_mut(idx(bev_e)).ok_or(PolyError::InvalidVertexIndex)? = rev_start;
                    }

                    si += 1;
                }

                // Emit the corner cap from `cap_ring`.
                let rlen = cap_ring.len();
                if segments == 1 {
                    // Single M-gon corner face (e.g., exact chamfer triangle at a cube corner).
                    with alloc = scratch {
                        for &vid in cap_ring.as_slice() {
                            push_cap(&mut cap_verts, vid)?;
                        }
                        push_cap(&mut cap_ends, u32_len(cap_verts.len()))?;
                    }
                } else {
                    // Smooth fillet corner patch: push a smooth center vertex toward the fillet dome
                    // and emit `rlen` outward-CCW triangles around the ring.
                    let mut avg = [0.0, 0.0, 0.0];
                    for &vid in cap_ring.as_slice() {
                        avg = add(avg, item(out.vertices(), idx(vid))?);
                    }
                    let ring_center = scale(avg, 1.0 / f64::from(u32_len(rlen)));
                    // Gently lift center slightly toward the original corner `pv` for smooth spherical curvature.
                    let dome = lerp(ring_center, pv, 0.25);
                    let center_vid = out.add_vertex(dome, alloc)?;
                    let mut ri = 0usize;
                    while ri < rlen {
                        let a = item(&cap_ring, ri)?;
                        let b = item(&cap_ring, (ri + 1) % rlen)?;
                        with alloc = scratch {
                            push_cap(&mut cap_verts, center_vid)
                                .and_then(|()| push_cap(&mut cap_verts, a))
                                .and_then(|()| push_cap(&mut cap_verts, b))
                                .and_then(|()| push_cap(&mut cap_ends, u32_len(cap_verts.len())))?;
                        }
                        ri += 1;
                    }
                }
            }

            run_start = run_end;
        }

        Ok(())
    })();
    with alloc = scratch {
        fan.free();
        ordered_fan.free();
        sector_starts.free();
        sector_vid.free();
        cap_ring.free();
        vcorners.free();
    }

    // Release the fan tables before allocating faces, ribbons and corner caps.
    let mut ring_buf: CompactVec<u32> = CompactVec::new();
    let result = (|| -> Result<(), PolyError> {
        prepared?;
        for (face, &source_meta) in mesh.face_metas().iter().enumerate() {
            let f = u32_len(face);
            let base = item(&face_corner_start, idx(f))?;
            let fv = mesh.face_vertices(f);
            let n = fv.len();
            ring_buf.clear();
            let mut slot = 0usize;
            while slot < n {
                let cid = idx(base + u32_len(slot));
                let (ex_s, ex_e) = item(&extra_range, cid)?;
                // The profile may replace a corner with an arc. Compare the
                // last point of this arc to the first point of the next one.
                let next = (slot + 1) % n;
                let next_id = idx(base + u32_len(next));
                let (ns, ne) = item(&extra_range, next_id)?;
                let a = if ex_e > ex_s { item(&extra_verts, idx(ex_e - 1))? } else { item(&corner_vid, cid)? };
                let b = if ne > ns { item(&extra_verts, idx(ns))? } else { item(&corner_vid, next_id)? };
                if a >= out.vertex_count() || b >= out.vertex_count() {
                    return Err(PolyError::NonManifoldVertex);
                }
                let edge = sub(item(mesh.vertices(), idx(item(fv, next)?))?, item(mesh.vertices(), idx(item(fv, slot)?))?);
                let advance = dot(edge, sub(item(out.vertices(), idx(b))?, item(out.vertices(), idx(a))?));
                if !advance.is_finite() || advance <= 0.0 {
                    return Err(PolyError::InvalidParameter);
                }
                if ex_e > ex_s {
                    let mut k = ex_s;
                    while k < ex_e {
                        with alloc = scratch {
                            push_cap(&mut ring_buf, item(&extra_verts, idx(k))?)?;
                        }
                        k += 1;
                    }
                } else {
                    with alloc = scratch {
                        push_cap(&mut ring_buf, item(&corner_vid, cid)?)?;
                    }
                }
                slot += 1;
            }
            let mut meta = source_meta;
            meta.op = op;
            out.add_face(ring_buf.as_slice(), meta, alloc)?;
        }

        let mut e = 0u32;
        while e < ec {
            if item(&emask, idx(e))? != 0 {
                let a0 = item(&edge_arc_v0, idx(e))?;
                let a1 = item(&edge_arc_v1, idx(e))?;
                // Each endpoint must have a complete inclusive profile in arc_verts.
                let arc_len = u32_len(arc_verts.len());
                if a0.checked_add(segments).map_or(true, |last| last >= arc_len)
                    || a1.checked_add(segments).map_or(true, |last| last >= arc_len)
                {
                    return Err(PolyError::NonManifoldVertex);
                }
                let hs = adj.edge_halves(e);
                let mat = match hs.first().and_then(|h| mesh.face_metas().get(idx(h.face))) {
                    Some(meta) => meta.mat,
                    None => {
                        return Err(PolyError::NonManifoldEdge);
                    }
                };
                let mut sk = 0u32;
                while sk < segments {
                    let p0_k = item(&arc_verts, idx(a0 + sk))?;
                    let p0_k1 = item(&arc_verts, idx(a0 + sk + 1))?;
                    let p1_k = item(&arc_verts, idx(a1 + sk))?;
                    let p1_k1 = item(&arc_verts, idx(a1 + sk + 1))?;
                    let lin = out.alloc_lineage();
                    out.add_face(
                        &[p1_k, p0_k, p0_k1, p1_k1],
                        FaceMeta {
                            lineage: lin,
                            tag: FaceTag::BEVEL,
                            op,
                            mat,
                        },
                        alloc,
                    )?;
                    sk += 1;
                }
            }
            e += 1;
        }
        let mut start = 0;
        for &end in cap_ends.as_slice() {
            let ring = cap_verts.as_slice().get(start..idx(end)).ok_or(PolyError::NonManifoldVertex)?;
            let lineage = out.alloc_lineage();
            out.add_face(ring, FaceMeta { lineage, tag: FaceTag::BEVEL, op, mat: MatId(0) }, alloc)?;
            start = idx(end);
        }
        Ok(())
    })();
    with alloc = scratch {
        ring_buf.free();
        cap_ends.free();
        cap_verts.free();
        arc_verts.free();
        edge_arc_v1.free();
        edge_arc_v0.free();
        extra_range.free();
        extra_verts.free();
        corner_vid.free();
        face_corner_start.free();
        emask.free();
    }
    adj.free(scratch);

    if let Err(err) = result {
        out.free(alloc);
        return Err(err);
    }
    Ok(out)
}

// ============================================================================
// 4. Crease-aware Catmull-Clark subsurf
// ============================================================================

/// Crease sharpness weight on an undirected mesh edge `(v0, v1)` in `[0.0, 1.0]`.
/// `0.0` is fully smooth Catmull-Clark; `1.0` is infinitely sharp.
#[derive(Clone, Copy, PartialEq)]
pub struct EdgeCrease {
    pub v0: u32,
    pub v1: u32,
    pub weight: f64,
}

/// Builds a list of [`EdgeCrease`] records for all edges matching `selector`.
pub fn creases_from_selector(
    mesh: &PolyMesh,
    adj: &EdgeAdjacency,
    selector: &EdgeSelector<'_>,
    weight: f64,
    alloc: Alloc<'_>,
) -> Result<CompactVec<EdgeCrease>, PolyError> {
    if !weight.is_finite() || weight < 0.0 || weight > 1.0 {
        return Err(PolyError::InvalidParameter);
    }
    let emask = edge_mask(mesh, adj, selector, alloc)?;
    let ec = adj.edge_count();
    with alloc = alloc {
        let mut out: CompactVec<EdgeCrease> = match CompactVec::try_with_capacity(idx(ec)) {
            Ok(v) => v,
            Err(e) => {
                emask.free();
                return Err(PolyError::Alloc(e));
            }
        };
        for (pe, &selected) in adj.edges().iter().zip(emask.as_slice()) {
            if selected != 0 {
                if let Err(err) = push_cap(&mut out, EdgeCrease { v0: pe.v0, v1: pe.v1, weight }) {
                    out.free();
                    emask.free();
                    return Err(PolyError::Alloc(err));
                }
            }
        }
        emask.free();
        Ok(out)
    }
}

#[derive(Clone, Copy, Default)]
struct VertexSums {
    faces: [f64; 3],
    face_count: u32,
    midpoints: [f64; 3],
    edge_count: u32,
    crease_count: u32,
    weights: f64,
    creases: [f64; 3],
    boundary_count: u32,
    boundary: [f64; 3],
}

/// One level of crease-aware Catmull-Clark subdivision, returning the subdivided mesh and the
/// propagated child edge creases for the next level.
fn subsurf_one_level(
    mesh: &PolyMesh,
    in_creases: &[EdgeCrease],
    out_creases: &mut CompactVec<EdgeCrease>,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    let vc = mesh.vertex_count();
    let fc = mesh.face_count();
    let adj = mesh.build_adjacency(scratch)?;
    let ec = adj.edge_count();

    // New vertex IDs are laid out as old vertices, edge points, then face points.
    if vc.checked_add(ec).and_then(|n| n.checked_add(fc)).map_or(true, |n| idx(n) > MAX_MESH_ITEMS) {
        adj.free(scratch);
        return Err(PolyError::InvalidParameter);
    }
    // Map input creases onto canonical edge indices `0..ec`.
    let mut e_weight: CompactVec<f64> = CompactVec::new();
    let mut face_pts: CompactVec<[f64; 3]> = CompactVec::new();
    let mut edge_pts: CompactVec<[f64; 3]> = CompactVec::new();
    let mut sums: CompactVec<VertexSums> = CompactVec::new();
    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();
    let result = (|| -> Result<(), PolyError> {
        with alloc = scratch {
            e_weight.try_resize(idx(ec), 0.0)?;
            for c in in_creases {
                let eid = adj.find_edge(c.v0, c.v1).ok_or(PolyError::InvalidParameter)?;
                let weight = e_weight.get_mut(idx(eid)).ok_or(PolyError::InvalidParameter)?;
                if c.weight > *weight {
                    *weight = c.weight;
                }
            }
            face_pts.try_reserve_exact(idx(fc))?;
            sums.try_resize(idx(vc), VertexSums::default())?;
            for f in 0..fc {
                let fp = mesh.face_centroid(f);
                push_cap(&mut face_pts, fp)?;
                for &v in mesh.face_vertices(f) {
                    let sum = sums.get_mut(idx(v)).ok_or(PolyError::InvalidVertexIndex)?;
                    sum.faces = add(sum.faces, fp);
                    sum.face_count += 1;
                }
            }

            // Each face slot and edge contributes once, bounded by MAX_MESH_ITEMS.
            edge_pts.try_reserve_exact(idx(ec))?;
            for (e, pe) in adj.edges().iter().enumerate() {
                let p0 = item(mesh.vertices(), idx(pe.v0))?;
                let p1 = item(mesh.vertices(), idx(pe.v1))?;
                let mid = scale(add(p0, p1), 0.5);
                let w = item(&e_weight, e)?;
                let pt = if let [a, b] = adj.edge_halves(u32_len(e)) {
                    let f0 = item(&face_pts, idx(a.face))?;
                    let f1 = item(&face_pts, idx(b.face))?;
                    let smooth = scale(add(add(p0, p1), add(f0, f1)), 0.25);
                    lerp(smooth, mid, w)
                } else {
                    mid
                };
                push_cap(&mut edge_pts, pt)?;
                for (v, neighbor) in [(pe.v0, p1), (pe.v1, p0)] {
                    let sum = sums.get_mut(idx(v)).ok_or(PolyError::InvalidVertexIndex)?;
                    sum.midpoints = add(sum.midpoints, mid);
                    sum.edge_count += 1;
                    if adj.is_boundary(u32_len(e)) {
                        sum.boundary_count += 1;
                        sum.boundary = add(sum.boundary, neighbor);
                    } else if w > 0.0 {
                        sum.crease_count += 1;
                        sum.weights += w;
                        sum.creases = add(sum.creases, neighbor);
                    }
                }
            }
        }

        // Output layout is updated originals, then edge points, then face points.
        for (&p, sum) in mesh.vertices().iter().zip(sums.as_slice()) {
            let new_p = if sum.boundary_count == 2 {
                add(scale(p, 0.75), scale(sum.boundary, 0.125))
            } else if sum.boundary_count >= 3 {
                p
            } else {
                let nf = sum.face_count;
                let ne = sum.edge_count;
                let v_smooth = if nf > 0 && ne > 0 {
                    let n = f64::from(nf);
                    let q = scale(sum.faces, 1.0 / n);
                    let r = scale(sum.midpoints, 1.0 / f64::from(ne));
                    scale(add(add(q, scale(r, 2.0)), scale(p, n - 3.0)), 1.0 / n)
                } else {
                    p
                };

                let cc = sum.crease_count;
                if cc >= 3 {
                    let w_avg = sum.weights / f64::from(cc);
                    lerp(v_smooth, p, w_avg)
                } else if cc == 2 {
                    let w_avg = sum.weights * 0.5;
                    let v_crease = add(scale(p, 0.75), scale(sum.creases, 0.125));
                    lerp(v_smooth, v_crease, w_avg)
                } else {
                    v_smooth
                }
            };
            out.add_vertex(new_p, alloc)?;
        }
        for &point in edge_pts.as_slice().iter().chain(face_pts.as_slice()) {
            out.add_vertex(point, alloc)?;
        }

        for (face, &source_meta) in mesh.face_metas().iter().enumerate() {
            let f = u32_len(face);
            let fv = mesh.face_vertices(f);
            let n = fv.len();
            let f_vid = vc + ec + f;
            let mut meta = source_meta;
            meta.op = op;
            let mut k = 0usize;
            while k < n {
                let v_prev = item(fv, if k == 0 { n - 1 } else { k - 1 })?;
                let v_cur = item(fv, k)?;
                let v_next = item(fv, (k + 1) % n)?;
                let e_prev = vc + adj.find_edge(v_prev, v_cur).ok_or(PolyError::DegenerateFace)?;
                let e_next = vc + adj.find_edge(v_cur, v_next).ok_or(PolyError::DegenerateFace)?;
                out.add_face(&[v_cur, e_next, f_vid, e_prev], meta, alloc)?;
                k += 1;
            }
        }
        out_creases.clear();
        with alloc = scratch {
            for (e, pe) in adj.edges().iter().enumerate() {
                let w = item(&e_weight, e)?;
                if w > 0.0 {
                    let e_vid = vc + u32_len(e);
                    push_cap(out_creases, EdgeCrease { v0: pe.v0, v1: e_vid, weight: w })?;
                    push_cap(out_creases, EdgeCrease { v0: pe.v1, v1: e_vid, weight: w })?;
                }
            }
        }
        Ok(())
    })();
    with alloc = scratch {
        sums.free();
        edge_pts.free();
        face_pts.free();
        e_weight.free();
    }
    adj.free(scratch);

    if let Err(err) = result {
        out.free(alloc);
        return Err(err);
    }
    Ok(out)
}

/// Applies `levels` iterations of crease-aware Catmull-Clark subdivision (`levels == 0` returns
/// a clone). Every crease must have valid endpoints and weight in `[0.0, 1.0]`.
/// Subdivision rejects creases that do not refer to an edge in the mesh.
pub fn subsurf(
    mesh: &PolyMesh,
    levels: u32,
    edge_creases: &[EdgeCrease],
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    for c in edge_creases {
        if c.v0 >= mesh.vertex_count() || c.v1 >= mesh.vertex_count() {
            return Err(PolyError::InvalidVertexIndex);
        }
        if !c.weight.is_finite() || c.weight < 0.0 || c.weight > 1.0 {
            return Err(PolyError::InvalidParameter);
        }
    }
    if levels == 0 || mesh.face_count() == 0 {
        if !edge_creases.is_empty() {
            if mesh.face_count() == 0 {
                return Err(PolyError::InvalidParameter);
            }
            let adj = mesh.build_adjacency(scratch)?;
            for c in edge_creases {
                if adj.find_edge(c.v0, c.v1).is_none() {
                    adj.free(scratch);
                    return Err(PolyError::InvalidParameter);
                }
            }
            adj.free(scratch);
        }
        return mesh.clone_in(alloc);
    }

    // Each corner produces a quad. Reject impossible requests before
    // allocating exponentially growing intermediate meshes.
    // These disjoint slices partition the mesh's bounded corner buffer.
    let corners: usize = (0..mesh.face_count()).map(|f| mesh.face_vertices(f).len()).sum();
    let final_corners = 4usize.checked_pow(levels).and_then(|factor| corners.checked_mul(factor));
    if final_corners.map_or(true, |n| n > MAX_MESH_ITEMS) {
        return Err(PolyError::InvalidParameter);
    }

    let mut cur_creases: CompactVec<EdgeCrease> = CompactVec::new();
    let mut next_creases: CompactVec<EdgeCrease> = CompactVec::new();

    let mut cur_mesh = match subsurf_one_level(
        mesh,
        edge_creases,
        &mut next_creases,
        if levels == 1 { alloc } else { scratch },
        scratch,
    ) {
        Ok(m) => m,
        Err(e) => {
            with alloc = scratch {
                cur_creases.free();
                next_creases.free();
            }
            return Err(e);
        }
    };

    let mut lvl = 1u32;
    while lvl < levels {
        (cur_creases, next_creases) = (next_creases, cur_creases);
        let dst_alloc = if lvl + 1 == levels { alloc } else { scratch };
        let next_mesh = match subsurf_one_level(&cur_mesh, cur_creases.as_slice(), &mut next_creases, dst_alloc, scratch) {
            Ok(m) => m,
            Err(e) => {
                cur_mesh.free(scratch);
                with alloc = scratch {
                    cur_creases.free();
                    next_creases.free();
                }
                return Err(e);
            }
        };
        cur_mesh.free(scratch);
        cur_mesh = next_mesh;
        lvl += 1;
    }

    with alloc = scratch {
        cur_creases.free();
        next_creases.free();
    }
    Ok(cur_mesh)
}

// ============================================================================
// 5. bisect_mesh
// ============================================================================

/// Returns `true` if the 3D planar face `fv` is convex along its unit normal `nrm`.
fn is_face_convex(verts: &[[f64; 3]], fv: &[u32], nrm: [f64; 3]) -> Result<bool, PolyError> {
    let n = fv.len();
    if n <= 3 {
        return Ok(true);
    }
    let mut i = 0usize;
    while i < n {
        let a = item(verts, idx(item(fv, i)?))?;
        let b = item(verts, idx(item(fv, (i + 1) % n)?))?;
        let c = item(verts, idx(item(fv, (i + 2) % n)?))?;
        let turn = dot(cross(sub(b, a), sub(c, b)), nrm);
        if !turn.is_finite() || turn < -1e-12 {
            return Ok(false);
        }
        i += 1;
    }
    Ok(true)
}

/// Slices `mesh` by the plane `(plane_origin, plane_normal)`, keeping the half-space
/// `dot(p - plane_origin, unit(plane_normal)) <= 0` so that the planar cut faces outward
/// along `+plane_normal`. When `cap` is `true`, all open boundary loops on the cut plane
/// (including multi-component cuts and cuts with interior holes) are capped cleanly into a
/// watertight manifold mesh.
pub fn bisect_mesh(
    mesh: &PolyMesh,
    plane_origin: [f64; 3],
    plane_normal: [f64; 3],
    cap: bool,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    if !is_finite_p3(plane_origin) || !is_finite_p3(plane_normal) {
        return Err(PolyError::NonFiniteCoordinate);
    }
    let n_unit = match unit(plane_normal) {
        Some(n) => n,
        None => return Err(PolyError::InvalidParameter),
    };

    let vc = mesh.vertex_count();
    let fc = mesh.face_count();

    // Signed distance per original vertex (`<= EPS` kept, `> EPS` discarded).
    let mut dists: CompactVec<f64> = with alloc = scratch {
        CompactVec::try_with_capacity(idx(vc))?
    };
    let mut keep_map: CompactVec<u32> = with alloc = scratch {
        match CompactVec::try_with_capacity(idx(vc)) {
            Ok(v) => v,
            Err(e) => {
                dists.free();
                return Err(PolyError::Alloc(e));
            }
        }
    };

    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();

    for &p in mesh.vertices() {
        let d = dot(sub(p, plane_origin), n_unit);
        if !d.is_finite() {
            with alloc = scratch {
                dists.free();
                keep_map.free();
            }
            out.free(alloc);
            return Err(PolyError::NonFiniteCoordinate);
        }
        let mapped = if d <= EPS {
            // Snap vertices within EPS onto the exact plane.
            let q = if abs(d) <= EPS { sub(p, scale(n_unit, d)) } else { p };
            match out.add_vertex(q, alloc) {
                Ok(id) => id,
                Err(e) => {
                    with alloc = scratch {
                        dists.free();
                        keep_map.free();
                    }
                    out.free(alloc);
                    return Err(e);
                }
            }
        } else {
            u32::MAX
        };
        with alloc = scratch {
            if let Err(e) = push_cap(&mut dists, d).and_then(|()| push_cap(&mut keep_map, mapped)) {
                dists.free();
                keep_map.free();
                out.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        }
    }

    // Both original edges and triangulation diagonals use the same crossing
    // rule. Opposite finite distances can overflow when subtracted directly.
    let cut_vertex = |dst: &mut PolyMesh, a: u32, b: u32| -> Result<u32, PolyError> {
        let da = abs(*dists.as_slice().get(idx(a)).ok_or(PolyError::InvalidVertexIndex)?);
        let db = abs(*dists.as_slice().get(idx(b)).ok_or(PolyError::InvalidVertexIndex)?);
        let longest = if da > db { da } else { db };
        // Only strict crossings reach here. Both distances exceed EPS and
        // are finite, so one weight is exactly 1 and their sum is in [1, 2].
        let wa = db / longest;
        let wb = da / longest;
        let sum = wa + wb;
        let pa = *mesh.vertices().get(idx(a)).ok_or(PolyError::InvalidVertexIndex)?;
        let pb = *mesh.vertices().get(idx(b)).ok_or(PolyError::InvalidVertexIndex)?;
        let p = add(scale(pa, wa / sum), scale(pb, wb / sum));
        let drift = dot(sub(p, plane_origin), n_unit);
        dst.add_vertex(sub(p, scale(n_unit, drift)), alloc)
    };

    // Build deterministic edge-cut lookup for straddling edges `(lo, hi) -> cut_vid`.
    let adj = match mesh.build_adjacency(scratch) {
        Ok(a) => a,
        Err(e) => {
            with alloc = scratch {
                dists.free();
                keep_map.free();
            }
            out.free(alloc);
            return Err(e);
        }
    };
    let ec = adj.edge_count();
    let mut edge_cut_vid: CompactVec<u32> = with alloc = scratch {
        match CompactVec::try_with_capacity(idx(ec)) {
            Ok(v) => v,
            Err(e) => {
                adj.free(scratch);
                dists.free();
                keep_map.free();
                out.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        }
    };
    let mut clipped: CompactVec<u32> = CompactVec::new();
    let mut tris_buf: CompactVec<[u32; 3]> = CompactVec::new();
    let mut diagonal_cuts: CompactVec<((u32, u32), u32)> = CompactVec::new();
    let result = (|| -> Result<(), PolyError> {
        for pe in adj.edges() {
            let d0 = item(&dists, idx(pe.v0))?;
            let d1 = item(&dists, idx(pe.v1))?;
            let cut_id = if (d0 < -EPS && d1 > EPS) || (d0 > EPS && d1 < -EPS) {
                cut_vertex(&mut out, pe.v0, pe.v1)?
            } else {
                u32::MAX
            };
            with alloc = scratch {
                push_cap(&mut edge_cut_vid, cut_id)?;
            }
        }

        let mut f = 0u32;
        while f < fc {
            let fv = mesh.face_vertices(f);
            let orig_meta = item(mesh.face_metas(), idx(f))?;

            let mut has_neg = false;
            let mut has_pos = false;
            for &v in fv {
                let d = item(&dists, idx(v))?;
                if d < -EPS {
                    has_neg = true;
                } else if d > EPS {
                    has_pos = true;
                }
            }

            if has_neg && !has_pos {
                // Entirely inside or touching plane from inside: keep verbatim.
                clipped.clear();
                with alloc = scratch {
                    for &v in fv {
                        push_cap(&mut clipped, item(&keep_map, idx(v))?)?;
                    }
                }
                out.add_face(clipped.as_slice(), orig_meta, alloc)?;
            } else if !has_neg && has_pos {
                // Entirely outside: discard.
            } else if !has_neg && !has_pos {
                // Keep coplanar faces bounding the retained solid. Their edges
                // are already paired and will not be capped a second time.
                if let Some(fnrm) = mesh.face_normal(f) {
                    if dot(fnrm, n_unit) > 0.0 {
                        clipped.clear();
                        with alloc = scratch {
                            for &v in fv {
                                push_cap(&mut clipped, item(&keep_map, idx(v))?)?;
                            }
                        }
                        out.add_face(clipped.as_slice(), orig_meta, alloc)?;
                    }
                }
            } else {
                // Straddling face!
                let is_convex = match mesh.face_normal(f) {
                    Some(fnrm) => is_face_convex(mesh.vertices(), fv, fnrm)?,
                    None => false,
                };
                let mut meta = orig_meta;
                meta.op = op;

                if is_convex {
                    clipped.clear();
                    let n = fv.len();
                    let mut i = 0usize;
                    while i < n {
                        let a = item(fv, i)?;
                        let b = item(fv, (i + 1) % n)?;
                        let da = item(&dists, idx(a))?;
                        let db = item(&dists, idx(b))?;
                        let a_in = da <= EPS;

                        if a_in {
                            let ka = item(&keep_map, idx(a))?;
                            if clipped.last() != Some(&ka) {
                                with alloc = scratch {
                                    push_cap(&mut clipped, ka)?;
                                }
                            }
                        }
                        if (da < -EPS && db > EPS) || (da > EPS && db < -EPS) {
                            let cut_v = match adj.find_edge(a, b) {
                                Some(eid) => item(&edge_cut_vid, idx(eid))?,
                                None => u32::MAX,
                            };
                            if cut_v == u32::MAX {
                                return Err(PolyError::DegenerateFace);
                            }
                            if clipped.last() != Some(&cut_v) {
                                with alloc = scratch {
                                    push_cap(&mut clipped, cut_v)?;
                                }
                            }
                        }
                        i += 1;
                    }
                    let len = clipped.len();
                    if len >= 2 && clipped.first() == clipped.last() {
                        clipped.truncate(len - 1);
                    }
                    if clipped.len() >= 3 {
                        out.add_face(clipped.as_slice(), meta, alloc)?;
                    }
                } else {
                    // Concave straddling face: triangulate first so every sub-triangle is convex.
                    tris_buf.clear();
                    if let Err(e) = triangulate_face_3d(mesh.vertices(), fv, &mut tris_buf, scratch) {
                        return Err(e);
                    } else {
                        // Each interior diagonal occurs in both directions. Create
                        // one cut ID and reuse it on the other triangle to avoid
                        // introducing a crack on the clipped face.
                        diagonal_cuts.clear();
                        for &tri in tris_buf.as_slice() {
                            for i in 0..3 {
                                let a = item(&tri, i)?;
                                let b = item(&tri, (i + 1) % 3)?;
                                let da = item(&dists, idx(a))?;
                                let db = item(&dists, idx(b))?;
                                let crosses = (da < -EPS && db > EPS) || (da > EPS && db < -EPS);
                                if a < b && crosses && adj.find_edge(a, b).is_none() {
                                    let id = cut_vertex(&mut out, a, b)?;
                                    with alloc = scratch {
                                        push_cap(&mut diagonal_cuts, ((a, b), id))?;
                                    }
                                }
                            }
                        }
                        diagonal_cuts.sort_unstable();
                        for &tri in tris_buf.as_slice() {
                            clipped.clear();
                            let mut i = 0usize;
                            while i < 3 {
                                let a = item(&tri, i)?;
                                let b = item(&tri, (i + 1) % 3)?;
                                let da = item(&dists, idx(a))?;
                                let db = item(&dists, idx(b))?;
                                if da <= EPS {
                                    let ka = item(&keep_map, idx(a))?;
                                    if clipped.last() != Some(&ka) {
                                        with alloc = scratch {
                                            push_cap(&mut clipped, ka)?;
                                        }
                                    }
                                }
                                if (da < -EPS && db > EPS) || (da > EPS && db < -EPS) {
                                    let cut_v = match adj.find_edge(a, b) {
                                        Some(eid) => item(&edge_cut_vid, idx(eid))?,
                                        None => {
                                            let key = if a < b { (a, b) } else { (b, a) };
                                            match diagonal_cuts.as_slice().binary_search_by_key(&key, |entry| entry.0) {
                                                Ok(pos) => item(&diagonal_cuts, pos)?.1,
                                                Err(_) => {
                                                    return Err(PolyError::DegenerateFace);
                                                }
                                            }
                                        }
                                    };
                                    if cut_v == u32::MAX {
                                        return Err(PolyError::DegenerateFace);
                                    }
                                    if clipped.last() != Some(&cut_v) {
                                        with alloc = scratch {
                                            push_cap(&mut clipped, cut_v)?;
                                        }
                                    }
                                }
                                i += 1;
                            }
                            let len = clipped.len();
                            if len >= 2 && clipped.first() == clipped.last() {
                                clipped.truncate(len - 1);
                            }
                            if clipped.len() >= 3 {
                                out.add_face(clipped.as_slice(), meta, alloc)?;
                            }
                        }
                    }
                }
            }
            f += 1;
        }
        Ok(())
    })();
    with alloc = scratch {
        diagonal_cuts.free();
        tris_buf.free();
        clipped.free();
        edge_cut_vid.free();
        dists.free();
        keep_map.free();
    }
    adj.free(scratch);

    if let Err(err) = result {
        out.free(alloc);
        return Err(err);
    }

    // Cap the planar cut if requested.
    if cap && out.face_count() > 0 {
        if let Err(err) = cap_planar_boundaries(&mut out, plane_origin, n_unit, op, alloc, scratch) {
            out.free(alloc);
            return Err(err);
        }
    }

    Ok(out)
}

/// Finds all open boundary edges of `mesh` lying on `(plane_origin, n_unit)`, traces closed
/// loops in opposite orientation (`target -> origin`), handles outer loops + interior holes,
/// and adds exact cap face(s) tagged [`FaceTag::CAP`].
fn cap_planar_boundaries(
    mesh: &mut PolyMesh,
    plane_origin: [f64; 3],
    n_unit: [f64; 3],
    op: crate::mesh::OpId,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<(), PolyError> {
    let adj = mesh.build_adjacency(scratch)?;
    let ec = adj.edge_count();

    // Collect directed cap edges `(from, to) = (he.target, he.origin)` for every boundary half-edge on plane.
    let mut cap_edges: CompactVec<(u32, u32)> = CompactVec::new();
    let collected = with alloc = scratch {
        (|| -> Result<(), PolyError> {
            for e in 0..ec {
                if adj.is_boundary(e) {
                    let he = adj.edge_halves(e).first().ok_or(PolyError::NonManifoldEdge)?;
                    let d0 = abs(dot(sub(item(mesh.vertices(), idx(he.origin))?, plane_origin), n_unit));
                    let d1 = abs(dot(sub(item(mesh.vertices(), idx(he.target))?, plane_origin), n_unit));
                    if !d0.is_finite() || !d1.is_finite() {
                        return Err(PolyError::NonFiniteCoordinate);
                    }
                    if d0 <= 1e-6 && d1 <= 1e-6 {
                        push_cap(&mut cap_edges, (he.target, he.origin))?;
                    }
                }
            }
            Ok(())
        })()
    };
    adj.free(scratch);
    if collected.is_err() || cap_edges.is_empty() {
        with alloc = scratch {
            cap_edges.free();
        }
        return collected;
    }

    // Each boundary edge is consumed at most once, bounding all loop buffers.
    cap_edges.sort_unstable();
    let num_e = cap_edges.len();
    let mut used: CompactVec<u8> = CompactVec::new();
    let mut loop_verts: CompactVec<u32> = CompactVec::new();
    let mut loop_ends: CompactVec<u32> = CompactVec::new();
    let traced = with alloc = scratch {
        (|| -> Result<(), PolyError> {
            used.try_resize(num_e, 0)?;
            for (start_i, &(loop_start_v, _)) in cap_edges.as_slice().iter().enumerate() {
                if item(&used, start_i)? != 0 {
                    continue;
                }
                let before_len = loop_verts.len();
                let mut cur_e = start_i;
                loop {
                    *used.get_mut(cur_e).ok_or(PolyError::InvalidVertexIndex)? = 1;
                    let (from_v, to_v) = item(&cap_edges, cur_e)?;
                    push_cap(&mut loop_verts, from_v)?;
                    if to_v == loop_start_v {
                        break;
                    }
                    let mut scan = cap_edges.as_slice().partition_point(|&(a, _)| a < to_v);
                    while scan < num_e && item(&cap_edges, scan)?.0 == to_v && item(&used, scan)? != 0 {
                        scan += 1;
                    }
                    if scan == num_e || item(&cap_edges, scan)?.0 != to_v {
                        return Err(PolyError::NonManifoldEdge);
                    }
                    cur_e = scan;
                }
                if loop_verts.len() - before_len < 3 {
                    return Err(PolyError::NonManifoldEdge);
                }
                push_cap(&mut loop_ends, u32_len(loop_verts.len()))?;
            }
            Ok(())
        })()
    };
    with alloc = scratch {
        used.free();
        cap_edges.free();
    }

    let mut pts2: CompactVec<[f64; 2]> = CompactVec::new();
    let mut loop_area: CompactVec<f64> = CompactVec::new();
    let mut hole_owner: CompactVec<usize> = CompactVec::new();
    let mut local_idx: CompactVec<usize> = CompactVec::new();
    let mut cap_tris: CompactVec<[u32; 3]> = CompactVec::new();
    let result = (|| -> Result<(), PolyError> {
        traced?;
        let (u_ax, v_ax) = plane_basis(n_unit);
        let total_lv = loop_verts.len();
        let num_loops = loop_ends.len();
        let bounds = |i: usize| -> Result<core::ops::Range<usize>, PolyError> {
            let start = if i == 0 { 0 } else { idx(item(&loop_ends, i - 1)?) };
            Ok(start..idx(item(&loop_ends, i)?))
        };
        with alloc = scratch {
            pts2.try_reserve_exact(total_lv)?;
            for &vid in loop_verts.as_slice() {
                let rel = sub(item(mesh.vertices(), idx(vid))?, plane_origin);
                push_cap(&mut pts2, [dot(rel, u_ax), dot(rel, v_ax)])?;
            }
            loop_area.try_reserve_exact(num_loops)?;
            for i in 0..num_loops {
                let ring = pts2.as_slice().get(bounds(i)?).ok_or(PolyError::NonManifoldEdge)?;
                let area = signed_area2(ring);
                if !area.is_finite() {
                    return Err(PolyError::NonFiniteCoordinate);
                }
                if area == 0.0 {
                    return Err(PolyError::DegenerateFace);
                }
                push_cap(&mut loop_area, area)?;
            }
            if loop_area.as_slice().iter().any(|&area| area < 0.0) {
                if num_loops.checked_mul(total_lv).map_or(true, |work| work > MAX_RING_VERTICES * MAX_RING_VERTICES) {
                    return Err(PolyError::InvalidParameter);
                }
                // Assign holes to the smallest containing outer loop.
                hole_owner.try_reserve_exact(num_loops)?;
                for (i, &area) in loop_area.as_slice().iter().enumerate() {
                    let mut owner = usize::MAX;
                    if area < 0.0 {
                        let probe = item(&pts2, bounds(i)?.start)?;
                        let mut best_area = f64::INFINITY;
                        for (oi, &outer_area) in loop_area.as_slice().iter().enumerate() {
                            if outer_area > 0.0 && outer_area < best_area {
                                let outer = pts2.as_slice().get(bounds(oi)?).ok_or(PolyError::NonManifoldEdge)?;
                                if point_in_poly2(probe, outer) {
                                    owner = oi;
                                    best_area = outer_area;
                                }
                            }
                        }
                        if owner == usize::MAX {
                            return Err(PolyError::NonManifoldEdge);
                        }
                    }
                    push_cap(&mut hole_owner, owner)?;
                }
                local_idx.try_reserve_exact(total_lv)?;
                for i in 0..total_lv {
                    push_cap(&mut local_idx, i)?;
                }
            }
        }

        let indices = local_idx.as_slice();
        let mut holes: CompactVec<&[usize]> = CompactVec::new();
        let emitted = (|| -> Result<(), PolyError> {
            for (oi, &area) in loop_area.as_slice().iter().enumerate() {
                if area < 0.0 {
                    continue;
                }
                holes.clear();
                with alloc = scratch {
                    for (hi, &owner) in hole_owner.as_slice().iter().enumerate() {
                        if owner == oi {
                            let hole = indices.get(bounds(hi)?).ok_or(PolyError::NonManifoldEdge)?;
                            push_cap(&mut holes, hole)?;
                        }
                    }
                }
                let lineage = mesh.alloc_lineage();
                let meta = FaceMeta { lineage, tag: FaceTag::CAP, op, mat: MatId(0) };
                if holes.is_empty() {
                    let ring = loop_verts.as_slice().get(bounds(oi)?).ok_or(PolyError::NonManifoldEdge)?;
                    mesh.add_face(ring, meta, alloc)?;
                } else {
                    cap_tris.clear();
                    triangulate_polygon_with_holes(
                        pts2.as_slice(),
                        indices.get(bounds(oi)?).ok_or(PolyError::NonManifoldEdge)?,
                        holes.as_slice(),
                        loop_verts.as_slice(),
                        &mut cap_tris,
                        scratch,
                    )?;
                    for t in cap_tris.as_slice() {
                        mesh.add_face(t, meta, alloc)?;
                    }
                }
            }
            Ok(())
        })();
        with alloc = scratch {
            holes.free();
        }
        emitted
    })();
    with alloc = scratch {
        cap_tris.free();
        local_idx.free();
        hole_owner.free();
        loop_area.free();
        pts2.free();
        loop_verts.free();
        loop_ends.free();
    }
    result
}

// ============================================================================
// 6. deform_lattice (2x2x2 trilinear FFD)
// ============================================================================

/// Builds the identity 2x2x2 lattice control cage matching an axis-aligned box `(min, max)`.
pub fn identity_lattice(aabb_min: [f64; 3], aabb_max: [f64; 3]) -> [[[[f64; 3]; 2]; 2]; 2] {
    let [x0, y0, z0] = aabb_min;
    let [x1, y1, z1] = aabb_max;
    [x0, x1].map(|x| [y0, y1].map(|y| [z0, z1].map(|z| [x, y, z])))
}

/// Applies trilinear 2x2x2 Free-Form Deformation (FFD) over `mesh`'s axis-aligned bounding
/// box using `control_points_2x2x2[ix][iy][iz]`. Preserves 100% of mesh topology,
/// watertightness, lineage, tags, and material IDs.
/// Requires positive Bernstein coefficients of the Jacobian determinant.
/// This conservative test can reject valid cages with mixed coefficients.
pub fn deform_lattice(
    mesh: &PolyMesh,
    control_points_2x2x2: &[[[[f64; 3]; 2]; 2]; 2],
    alloc: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    for &point in control_points_2x2x2.iter().flatten().flatten() {
        if !is_finite_p3(point) {
            return Err(PolyError::NonFiniteCoordinate);
        }
    }
    let (aabb_min, aabb_max) = match mesh.aabb() {
        Some(b) => b,
        None => return mesh.clone_in(alloc),
    };

    // Each derivative blends four parallel-axis cage edges bilinearly.
    // Expand the scalar triple product in the degree (2,2,2) Bernstein
    // basis. Summing by paired indices omits only positive binomial
    // divisors, so the signs certify orientation across the whole cage.
    let [left, right] = control_points_2x2x2;
    let mut sums = [[[0.0f64; 3]; 3]; 3];
    for (y0, (lo, hi)) in left.iter().zip(right).enumerate() {
        for (z0, (&a, &b)) in lo.iter().zip(hi).enumerate() {
            let ex = sub(b, a);
            for (x0, [bottom, top]) in control_points_2x2x2.iter().enumerate() {
                for (z1, (&c, &d)) in bottom.iter().zip(top).enumerate() {
                    let ey = sub(d, c);
                    for (x1, plane) in control_points_2x2x2.iter().enumerate() {
                        for (y1, &[p, q]) in plane.iter().enumerate() {
                            let sum = sums.get_mut(x0 + x1)
                                .and_then(|plane| plane.get_mut(y0 + y1))
                                .and_then(|row| row.get_mut(z0 + z1))
                                .ok_or(PolyError::InvalidParameter)?;
                            *sum += dot(ex, cross(ey, sub(q, p)));
                        }
                    }
                }
            }
        }
    }
    for plane in sums {
        for row in plane {
            for coefficient in row {
                if !coefficient.is_finite() {
                    return Err(PolyError::NonFiniteCoordinate);
                }
                if coefficient <= 0.0 {
                    return Err(PolyError::InvertedLattice);
                }
            }
        }
    }

    let [dx, dy, dz] = sub(aabb_max, aabb_min);
    let [min_x, min_y, min_z] = aabb_min;
    if !is_finite_p3([dx, dy, dz]) {
        return Err(PolyError::NonFiniteCoordinate);
    }

    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();

    for &[x, y, z] in mesh.vertices() {
        // Each numerator is in [0, extent], even for a subnormal extent.
        // Divide directly so an overflowing reciprocal cannot enter the weights.
        let u = if dx > 0.0 { (x - min_x) / dx } else { 0.5 };
        let v = if dy > 0.0 { (y - min_y) / dy } else { 0.5 };
        let w = if dz > 0.0 { (z - min_z) / dz } else { 0.5 };
        let wx = [1.0 - u, u];
        let wy = [1.0 - v, v];
        let wz = [1.0 - w, w];

        let mut q = [0.0, 0.0, 0.0];
        for (plane, x_weight) in control_points_2x2x2.iter().zip(wx) {
            for (row, y_weight) in plane.iter().zip(wy) {
                for (&point, z_weight) in row.iter().zip(wz) {
                    q = add(q, scale(point, x_weight * y_weight * z_weight));
                }
            }
        }
        if let Err(e) = out.add_vertex(plus_zero_p3(q), alloc) {
            out.free(alloc);
            return Err(e);
        }
    }

    for (face, &source_meta) in mesh.face_metas().iter().enumerate() {
        let f = u32_len(face);
        let mut meta = source_meta;
        meta.op = op;
        if let Err(e) = out.add_face(mesh.face_vertices(f), meta, alloc) {
            out.free(alloc);
            return Err(e);
        }
    }

    Ok(out)
}
