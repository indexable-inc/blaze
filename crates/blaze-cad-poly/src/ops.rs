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
    add, cross, dot, is_finite_p3, len, u32_len, lerp, plane_basis, plus_zero_p3, point_in_poly2, polygon_area_vec,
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
    let mut f = 0u32;
    while f < fc {
        if fmask[idx(f)] != 0 {
            selected_count += 1;
            avg_n = add(avg_n, polygon_area_vec(mesh.vertices(), mesh.face_vertices(f)));
        }
        f += 1;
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

    // Classify every vertex:
    // bit 0 = used by a selected face, bit 1 = used by an unselected face.
    let mut v_role: CompactVec<u8> = with alloc = scratch {
        match CompactVec::try_with_capacity(idx(vc)) {
            Ok(v) => v,
            Err(e) => {
                adj.free(scratch);
                fmask.free();
                return Err(PolyError::Alloc(e));
            }
        }
    };
    with alloc = scratch {
        let mut vi = 0u32;
        while vi < vc {
            if let Err(e) = push_cap(&mut v_role, 0u8) {
                v_role.free();
                adj.free(scratch);
                fmask.free();
                return Err(PolyError::Alloc(e));
            }
            vi += 1;
        }
    }
    let mut f = 0u32;
    while f < fc {
        let bit = if fmask[idx(f)] != 0 { 1u8 } else { 2u8 };
        for &v in mesh.face_vertices(f) {
            v_role.as_mut_slice()[idx(v)] |= bit;
        }
        f += 1;
    }

    // An open boundary needs both original and extruded endpoints.
    for pe in adj.edges() {
        if pe.half_count == 1 {
            v_role.as_mut_slice()[idx(pe.v0)] |= 2;
            v_role.as_mut_slice()[idx(pe.v1)] |= 2;
        }
    }
    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();

    // Copy all original vertices; interior-only selected vertices are shifted in place,
    // while boundary vertices keep their original position and get a duplicate extruded vertex.
    let mut top_map: CompactVec<u32> = with alloc = scratch {
        match CompactVec::try_with_capacity(idx(vc)) {
            Ok(v) => v,
            Err(e) => {
                v_role.free();
                adj.free(scratch);
                fmask.free();
                out.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        }
    };

    for (vi, &orig_p) in mesh.vertices().iter().enumerate() {
        let role = v_role[vi];
        let p = if role == 1 { add(orig_p, delta) } else { orig_p };
        let new_id = match out.add_vertex(p, alloc) {
            Ok(id) => id,
            Err(e) => {
                with alloc = scratch {
                    top_map.free();
                    v_role.free();
                }
                adj.free(scratch);
                with alloc = scratch {
                    fmask.free();
                }
                out.free(alloc);
                return Err(e);
            }
        };
        with alloc = scratch {
            if let Err(e) = push_cap(&mut top_map, new_id) {
                top_map.free();
                v_role.free();
                adj.free(scratch);
                fmask.free();
                out.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        }
    }

    // Create duplicated top vertices for boundary vertices (role == 3).
    for (vi, &p) in mesh.vertices().iter().enumerate() {
        if v_role[vi] == 3 {
            let p_top = add(p, delta);
            let top_id = match out.add_vertex(p_top, alloc) {
                Ok(id) => id,
                Err(e) => {
                    with alloc = scratch {
                        top_map.free();
                        v_role.free();
                    }
                    adj.free(scratch);
                    with alloc = scratch {
                        fmask.free();
                    }
                    out.free(alloc);
                    return Err(e);
                }
            };
            top_map.as_mut_slice()[vi] = top_id;
        }
    }

    // Emit all faces: unselected verbatim, selected mapped through `top_map` preserving lineage & tag.
    let mut tmp_ring: CompactVec<u32> = CompactVec::new();
    for (face, &source_meta) in mesh.face_metas().iter().enumerate() {
        let f = u32_len(face);
        let fv = mesh.face_vertices(f);
        let mut meta = source_meta;
        if fmask[idx(f)] != 0 {
            tmp_ring.clear();
            with alloc = scratch {
                for &v in fv {
                    if let Err(e) = push_cap(&mut tmp_ring, top_map[idx(v)]) {
                        tmp_ring.free();
                        top_map.free();
                        v_role.free();
                        adj.free(scratch);
                        fmask.free();
                        out.free(alloc);
                        return Err(PolyError::Alloc(e));
                    }
                }
            }
            meta.op = op;
            if let Err(e) = out.add_face(tmp_ring.as_slice(), meta, alloc) {
                with alloc = scratch {
                    tmp_ring.free();
                    top_map.free();
                    v_role.free();
                    fmask.free();
                }
                adj.free(scratch);
                out.free(alloc);
                return Err(e);
            }
        } else if let Err(e) = out.add_face(fv, meta, alloc) {
            with alloc = scratch {
                tmp_ring.free();
                top_map.free();
                v_role.free();
                fmask.free();
            }
            adj.free(scratch);
            out.free(alloc);
            return Err(e);
        }
    }
    with alloc = scratch {
        tmp_ring.free();
    }

    // Emit side walls along every boundary half-edge of the selected region.
    let ec = adj.edge_count();
    let mut e = 0u32;
    while e < ec {
        let hs = adj.edge_halves(e);
        for h in hs {
            if fmask[idx(h.face)] != 0 {
                let mut twin_selected = false;
                for other in hs {
                    if other.face != h.face && fmask[idx(other.face)] != 0 {
                        twin_selected = true;
                        break;
                    }
                }
                if !twin_selected {
                    let u = h.origin;
                    let v = h.target;
                    let u_top = top_map[idx(u)];
                    let v_top = top_map[idx(v)];
                    let lin = out.alloc_lineage();
                    // Each half-edge carries the originating face from this same mesh.
                    let mat = mesh.face_metas()[idx(h.face)].mat;
                    if let Err(err) = out.add_face(
                        &[u, v, v_top, u_top],
                        FaceMeta {
                            lineage: lin,
                            tag: FaceTag::SIDE,
                            op,
                            mat,
                        },
                        alloc,
                    ) {
                        with alloc = scratch {
                            top_map.free();
                            v_role.free();
                            fmask.free();
                        }
                        adj.free(scratch);
                        out.free(alloc);
                        return Err(err);
                    }
                }
            }
        }
        e += 1;
    }

    with alloc = scratch {
        top_map.free();
        v_role.free();
        fmask.free();
    }
    adj.free(scratch);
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
    let fc = mesh.face_count();
    let fmask = face_mask(mesh, selector, scratch)?;

    let mut any_selected = false;
    let mut f = 0u32;
    while f < fc {
        if fmask[idx(f)] != 0 {
            any_selected = true;
            break;
        }
        f += 1;
    }
    if !any_selected {
        with alloc = scratch {
            fmask.free();
        }
        return mesh.clone_in(alloc);
    }

    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();

    // Copy original vertices.
    for &p in mesh.vertices() {
        if let Err(e) = out.add_vertex(p, alloc) {
            with alloc = scratch {
                fmask.free();
            }
            out.free(alloc);
            return Err(e);
        }
    }

    let mut inset_ring: CompactVec<u32> = CompactVec::new();
    for (face, &orig_meta) in mesh.face_metas().iter().enumerate() {
        let f = u32_len(face);
        let fv = mesh.face_vertices(f);
        if fmask[idx(f)] == 0 {
            if let Err(e) = out.add_face(fv, orig_meta, alloc) {
                with alloc = scratch {
                    inset_ring.free();
                    fmask.free();
                }
                out.free(alloc);
                return Err(e);
            }
            continue;
        }

        let nrm = match mesh.face_normal(f) {
            Some(n) => n,
            None => {
                with alloc = scratch {
                    inset_ring.free();
                    fmask.free();
                }
                out.free(alloc);
                return Err(PolyError::DegenerateFace);
            }
        };

        let n = fv.len();
        inset_ring.clear();
        let depth_vec = scale(nrm, d_depth);
        let mut i = 0usize;
        while i < n {
            let inset = match face_corner_miter(mesh, fv, nrm, i, d_in) {
                Some(p) => p,
                None => {
                    with alloc = scratch {
                        inset_ring.free();
                        fmask.free();
                    }
                    out.free(alloc);
                    return Err(PolyError::DegenerateFace);
                }
            };
            let q = add(inset, depth_vec);
            let qid = match out.add_vertex(q, alloc) {
                Ok(id) => id,
                Err(e) => {
                    with alloc = scratch {
                        inset_ring.free();
                        fmask.free();
                    }
                    out.free(alloc);
                    return Err(e);
                }
            };
            with alloc = scratch {
                if let Err(e) = push_cap(&mut inset_ring, qid) {
                    inset_ring.free();
                    fmask.free();
                    out.free(alloc);
                    return Err(PolyError::Alloc(e));
                }
            }
            i += 1;
        }

        // Validate that the inset polygon did not invert (area normal must agree with `nrm`).
        let inset_area_vec = polygon_area_vec(out.vertices(), inset_ring.as_slice());
        // Offsetting past a square's centre reverses every edge but preserves winding.
        let area = dot(inset_area_vec, nrm);
        if !area.is_finite() || area <= 1e-12 || (0..n).any(|k| {
            let next = (k + 1) % n;
            // add_face validated fv. Each inset ID came from a successful add_vertex above.
            let edge = sub(mesh.vertices()[idx(fv[next])], mesh.vertices()[idx(fv[k])]);
            let inner = sub(out.vertices()[idx(inset_ring[next])], out.vertices()[idx(inset_ring[k])]);
            let advance = dot(edge, inner);
            !advance.is_finite() || advance <= 0.0
        }) {
            with alloc = scratch {
                inset_ring.free();
                fmask.free();
            }
            out.free(alloc);
            return Err(PolyError::InsetTooLarge);
        }

        // Emit inner inset face (preserving source lineage, tagged INSET).
        if let Err(e) = out.add_face(
            inset_ring.as_slice(),
            FaceMeta {
                lineage: orig_meta.lineage,
                tag: FaceTag::INSET,
                op,
                mat: orig_meta.mat,
            },
            alloc,
        ) {
            with alloc = scratch {
                inset_ring.free();
                fmask.free();
            }
            out.free(alloc);
            return Err(e);
        }

        // Emit surrounding skirt quads.
        let skirt_tag = if depth.as_nm() == 0 { orig_meta.tag } else { FaceTag::SIDE };
        let mut i = 0usize;
        while i < n {
            let next = (i + 1) % n;
            let quad = [fv[i], fv[next], inset_ring[next], inset_ring[i]];
            let lin = out.alloc_lineage();
            if let Err(e) = out.add_face(
                &quad,
                FaceMeta {
                    lineage: lin,
                    tag: skirt_tag,
                    op,
                    mat: orig_meta.mat,
                },
                alloc,
            ) {
                with alloc = scratch {
                    inset_ring.free();
                    fmask.free();
                }
                out.free(alloc);
                return Err(e);
            }
            i += 1;
        }

    }

    with alloc = scratch {
        inset_ring.free();
        fmask.free();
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
    let p_prev = *mesh.vertices().get(idx(fv[if slot == 0 { n - 1 } else { slot - 1 }]))?;
    let p_next = *mesh.vertices().get(idx(fv[(slot + 1) % n]))?;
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
    let mut e = 0u32;
    while e < ec {
        if emask[idx(e)] != 0 {
            let hs = adj.edge_halves(e);
            if hs.len() != 2 || hs[0].origin != hs[1].target || hs[0].face == hs[1].face {
                with alloc = scratch {
                    emask.free();
                }
                adj.free(scratch);
                return Err(PolyError::NonManifoldEdge);
            }
            selected_edges += 1;
        }
        e += 1;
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
                let base = face_corner_start[idx(f)];
                for slot in 0..n {
                    let prev_v = fv[if slot == 0 { n - 1 } else { slot - 1 }];
                    let cur_v = fv[slot];
                    let next_v = fv[(slot + 1) % n];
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

    let mut failed = setup.err();

    while run_start < vclen && failed.is_none() {
        let v = vcorners[run_start].v;
        // VCorner stores IDs from add_face-validated rings and find_edge on this adjacency.
        let pv = mesh.vertices()[idx(v)];
        let mut run_end = run_start + 1;
        while run_end < vclen && vcorners[run_end].v == v {
            run_end += 1;
        }
        let deg = run_end - run_start;

        // Check how many incident edges at `v` are beveled.
        let mut bev_count = 0usize;
        let mut i = run_start;
        while i < run_end {
            if emask[idx(vcorners[i].in_edge)] != 0 {
                bev_count += 1;
            }
            i += 1;
        }

        if bev_count == 0 {
            // Untouched vertex: copy once and assign to all incident corners.
            match out.add_vertex(pv, alloc) {
                Ok(new_v) => {
                    let mut k = run_start;
                    while k < run_end {
                        corner_vid.as_mut_slice()[idx(vcorners[k].corner_id)] = new_v;
                        k += 1;
                    }
                }
                Err(e) => {
                    failed = Some(e);
                }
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
                if let Err(e) = push_cap(&mut fan, vcorners[k]) {
                    failed = Some(PolyError::Alloc(e));
                    break;
                }
                k += 1;
            }
        }
        if failed.is_some() {
            break;
        }

        // Pick a starting corner whose `out_edge` IS beveled (so sector 0 starts cleanly right after a beveled edge!).
        let mut start_pos = 0usize;
        let mut k = 0usize;
        while k < deg {
            if emask[idx(fan[k].out_edge)] != 0 {
                start_pos = k;
                break;
            }
            k += 1;
        }

        // Require one unique successor per corner and a single closed cycle.
        // A disconnected fan would leave some endpoint arc offsets at u32::MAX.
        let start_edge = fan[start_pos].out_edge;
        fan.as_mut_slice().sort_unstable_by_key(|c| c.out_edge);
        if emask[idx(start_edge)] == 0 || fan.as_slice().windows(2).any(|w| w[0].out_edge == w[1].out_edge) {
            failed = Some(PolyError::NonManifoldVertex);
            break;
        }
        let mut target_edge = start_edge;
        let mut steps = 0usize;
        while steps < deg {
            let cur_idx = match fan.as_slice().binary_search_by_key(&target_edge, |c| c.out_edge) {
                Ok(i) => i,
                Err(_) => {
                    failed = Some(PolyError::NonManifoldVertex);
                    break;
                }
            };
            let cur_c = fan[cur_idx];
            with alloc = scratch {
                if let Err(e) = push_cap(&mut ordered_fan, cur_c) {
                    failed = Some(PolyError::Alloc(e));
                }
            }
            if failed.is_some() {
                break;
            }
            target_edge = cur_c.in_edge;
            steps += 1;
            if target_edge == start_edge {
                break;
            }
        }
        if failed.is_some() {
            break;
        }
        if target_edge != start_edge || ordered_fan.len() != deg {
            failed = Some(PolyError::NonManifoldVertex);
            break;
        }

        // Partition `ordered_fan` into `M = bev_count` sectors separated by beveled edges.
        // Sector `s` consists of contiguous corners `ordered_fan[sector_starts[s] .. sector_end]`.
        // The last corner of sector `s` has beveled `in_edge`, which equals the `out_edge` of the first corner of sector `(s+1) % M`.
        sector_starts.clear();
        sector_vid.clear();
        with alloc = scratch {
            if let Err(e) = push_cap(&mut sector_starts, 0usize) {
                failed = Some(PolyError::Alloc(e));
            }
        }
        if failed.is_some() {
            break;
        }
        let mut k = 0usize;
        while k + 1 < deg {
            if emask[idx(ordered_fan[k].in_edge)] != 0 {
                with alloc = scratch {
                    if let Err(e) = push_cap(&mut sector_starts, k + 1) {
                        failed = Some(PolyError::Alloc(e));
                    }
                }
                if failed.is_some() {
                    break;
                }
            }
            k += 1;
        }
        if failed.is_some() {
            break;
        }

        let num_sectors = sector_starts.len();

        if num_sectors == 1 {
            // Case 1: Single beveled edge terminating at `v`!
            // `ordered_fan[0]` has beveled `out_edge` (f_out); `ordered_fan[deg-1]` has beveled `in_edge` (f_in).
            // Wait: in CW order `ordered_fan[0].out_edge == ordered_fan[deg-1].in_edge == beveled edge e`!
            let c_out = ordered_fan[0];
            let c_in = ordered_fan[deg - 1];
            let bev_e = c_out.out_edge;
            let bev_other = mesh.vertices()[idx(c_out.next_v)];

            // Slide `p_out` along `c_out.in_edge` (`v -> c_out.prev_v`) and `p_in` along `c_in.out_edge` (`v -> c_in.next_v`).
            let p_out = match slide_along_edge(pv, mesh.vertices()[idx(c_out.prev_v)], bev_other, w) {
                Some(p) => p,
                None => {
                    failed = Some(PolyError::DegenerateFace);
                    break;
                }
            };
            let p_in = match slide_along_edge(pv, mesh.vertices()[idx(c_in.next_v)], bev_other, w) {
                Some(p) => p,
                None => {
                    failed = Some(PolyError::DegenerateFace);
                    break;
                }
            };

            let vid_out = match out.add_vertex(p_out, alloc) {
                Ok(id) => id,
                Err(e) => {
                    failed = Some(e);
                    break;
                }
            };
            let vid_in = match out.add_vertex(p_in, alloc) {
                Ok(id) => id,
                Err(e) => {
                    failed = Some(e);
                    break;
                }
            };

            corner_vid.as_mut_slice()[idx(c_out.corner_id)] = vid_out;
            corner_vid.as_mut_slice()[idx(c_in.corner_id)] = vid_in;

            // Build profile arc from `vid_in` (f_in) to `vid_out` (f_out) OR `vid_out` to `vid_in`:
            // Check canonical direction of `bev_e`:
            // `c_out` has `v -> bev_other`. If `v == pe.v0`, `c_out` is `f_fwd` and `c_in` is `f_bwd`!
            // If `v == pe.v1`, `c_in` is `f_fwd` and `c_out` is `f_bwd`!
            let pe = adj.edges()[idx(bev_e)];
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
                    match out.add_vertex(pt, alloc) {
                        Ok(id) => id,
                        Err(e) => {
                            failed = Some(e);
                            break;
                        }
                    }
                };
                with alloc = scratch {
                    if let Err(e) = push_cap(&mut arc_verts, vid) {
                        failed = Some(PolyError::Alloc(e));
                    }
                }
                if failed.is_some() {
                    break;
                }
                seg_k += 1;
            }
            if failed.is_some() {
                break;
            }
            if v == pe.v0 {
                edge_arc_v0.as_mut_slice()[idx(bev_e)] = arc_start;
            } else {
                edge_arc_v1.as_mut_slice()[idx(bev_e)] = arc_start;
            }

            // Handle the remaining `deg - 2` non-beveled faces `ordered_fan[1 .. deg - 1]`.
            if deg == 3 {
                // Single middle face `ordered_fan[1]` sits between `c_out` (incoming `c_out.prev_v -> v`)
                // and `c_in` (outgoing `v -> c_in.next_v`): wait, in CW order:
                // `ordered_fan[1].out_edge == c_out.in_edge` (`v -> c_out.prev_v`, where `vid_out` sits!)
                // `ordered_fan[1].in_edge == c_in.out_edge` (`c_in.next_v -> v`, where `vid_in` sits!)
                // So `ordered_fan[1]` replaces `v` with `[vid_in -> ... -> vid_out]`!
                let mid = ordered_fan[1];
                let ex_start = u32_len(extra_verts.len());
                let mut sk = 0u32;
                while sk <= segments {
                    let vid = if v == pe.v0 {
                        // arc runs out -> in, so reverse to get in -> out
                        arc_verts[idx(arc_start + segments - sk)]
                    } else {
                        // arc runs in -> out
                        arc_verts[idx(arc_start + sk)]
                    };
                    with alloc = scratch {
                        if let Err(e) = push_cap(&mut extra_verts, vid) {
                            failed = Some(PolyError::Alloc(e));
                        }
                    }
                    if failed.is_some() {
                        break;
                    }
                    sk += 1;
                }
                if failed.is_some() {
                    break;
                }
                let ex_end = u32_len(extra_verts.len());
                extra_range.as_mut_slice()[idx(mid.corner_id)] = (ex_start, ex_end);
            } else if deg >= 4 {
                // Keep original vertex `v` for the interior non-beveled faces and cap the end with triangles!
                let vid_orig = match out.add_vertex(pv, alloc) {
                    Ok(id) => id,
                    Err(e) => {
                        failed = Some(e);
                        break;
                    }
                };
                // `ordered_fan[1]` shares `out_edge` with `c_out.in_edge` (`vid_out`), so it replaces `v` with `[vid_orig, vid_out]`.
                let c1 = ordered_fan[1];
                let ex1_s = u32_len(extra_verts.len());
                with alloc = scratch {
                    if let Err(e) = push_cap(&mut extra_verts, vid_orig).and_then(|()| push_cap(&mut extra_verts, vid_out)) {
                        failed = Some(PolyError::Alloc(e));
                        break;
                    }
                }
                extra_range.as_mut_slice()[idx(c1.corner_id)] = (ex1_s, u32_len(extra_verts.len()));

                // `ordered_fan[deg - 2]` shares `in_edge` with `c_in.out_edge` (`vid_in`), so it replaces `v` with `[vid_in, vid_orig]`.
                let c_last = ordered_fan[deg - 2];
                let ex2_s = u32_len(extra_verts.len());
                with alloc = scratch {
                    if let Err(e) = push_cap(&mut extra_verts, vid_in).and_then(|()| push_cap(&mut extra_verts, vid_orig)) {
                        failed = Some(PolyError::Alloc(e));
                        break;
                    }
                }
                extra_range.as_mut_slice()[idx(c_last.corner_id)] = (ex2_s, u32_len(extra_verts.len()));

                // Middle faces strictly between keep `vid_orig`.
                let mut m = 2usize;
                while m + 2 < deg {
                    corner_vid.as_mut_slice()[idx(ordered_fan[m].corner_id)] = vid_orig;
                    m += 1;
                }

                // Cap triangles `(vid_orig, arc_in_to_out[k], arc_in_to_out[k+1])`!
                let mut sk = 0u32;
                while sk < segments {
                    let va = if v == pe.v0 {
                        arc_verts[idx(arc_start + segments - sk)]
                    } else {
                        arc_verts[idx(arc_start + sk)]
                    };
                    let vb = if v == pe.v0 {
                        arc_verts[idx(arc_start + segments - (sk + 1))]
                    } else {
                        arc_verts[idx(arc_start + sk + 1)]
                    };
                    with alloc = scratch {
                        if let Err(e) = push_cap(&mut cap_verts, vid_orig)
                            .and_then(|()| push_cap(&mut cap_verts, va))
                            .and_then(|()| push_cap(&mut cap_verts, vb))
                            .and_then(|()| push_cap(&mut cap_ends, u32_len(cap_verts.len())))
                        {
                            failed = Some(PolyError::Alloc(e));
                            break;
                        }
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
            let s_start = sector_starts[s];
            let s_end = if s + 1 < num_sectors { sector_starts[s + 1] } else { deg };
            let s_len = s_end - s_start;
            let pt = if s_len == 1 {
                // Single-face sector: both its edges at `v` are beveled -> exact inward miter point!
                let c = ordered_fan[s_start];
                match mesh.face_normal(c.face).and_then(|nrm| {
                    face_corner_miter(mesh, mesh.face_vertices(c.face), nrm, idx(c.slot), w)
                }) {
                    Some(p) => p,
                    None => {
                        failed = Some(PolyError::DegenerateFace);
                        break;
                    }
                }
            } else {
                // Multi-face sector: bordered by two beveled edges, with non-beveled interior edge(s)
                // between `ordered_fan[s_start]` and `ordered_fan[s_end - 1]`.
                // Slide along the interior non-beveled edge(s) by exact offset `w / sin(angle)`.
                let c_first = ordered_fan[s_start];
                let c_last = ordered_fan[s_end - 1];
                // Interior edge between `c_first` and `ordered_fan[s_start + 1]` is `c_first.in_edge` (`v -> c_first.prev_v`).
                let p1 = slide_along_edge(
                    pv, mesh.vertices()[idx(c_first.prev_v)], mesh.vertices()[idx(c_first.next_v)], w,
                );
                let p_slide = if s_len == 2 {
                    // Single non-beveled edge between the two faces (exact cube `TopRim` corner!).
                    p1
                } else {
                    // Average slide across the two boundary faces of the sector.
                    let p2 = slide_along_edge(
                        pv, mesh.vertices()[idx(c_last.next_v)], mesh.vertices()[idx(c_last.prev_v)], w,
                    );
                    match (p1, p2) {
                        (Some(a), Some(b)) => Some(lerp(a, b, 0.5)),
                        (Some(_), None) | (None, Some(_)) | (None, None) => None,
                    }
                };
                match p_slide {
                    Some(p) => p,
                    None => {
                        failed = Some(PolyError::DegenerateFace);
                        break;
                    }
                }
            };

            let svid = match out.add_vertex(pt, alloc) {
                Ok(id) => id,
                Err(e) => {
                    failed = Some(e);
                    break;
                }
            };
            with alloc = scratch {
                if let Err(e) = push_cap(&mut sector_vid, svid) {
                    failed = Some(PolyError::Alloc(e));
                    break;
                }
            }
            let mut k = s_start;
            while k < s_end {
                corner_vid.as_mut_slice()[idx(ordered_fan[k].corner_id)] = svid;
                k += 1;
            }
            s += 1;
        }
        if failed.is_some() {
            break;
        }

        // One successful add_vertex per sector. Neither sector nor cap IDs
        // are read until all their pushes have succeeded.
        if num_sectors == 2 {
            // Case 2 (e.g. `TopRim` corner): 2 beveled edges share ONE profile arc between `sector_vid[0]` and `sector_vid[1]`!
            let s0_vid = sector_vid[0];
            let s1_vid = sector_vid[1];
            let p0 = out.vertices()[idx(s0_vid)];
            let p1 = out.vertices()[idx(s1_vid)];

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
                    match out.add_vertex(pt, alloc) {
                        Ok(id) => id,
                        Err(e) => {
                            failed = Some(e);
                            break;
                        }
                    }
                };
                with alloc = scratch {
                    if let Err(e) = push_cap(&mut arc_verts, vid) {
                        failed = Some(PolyError::Alloc(e));
                    }
                }
                if failed.is_some() {
                    break;
                }
                sk += 1;
            }
            if failed.is_some() {
                break;
            }

            // Also store reversed copy `1 -> 0` so each beveled edge can index its exact `f_fwd -> f_bwd` order!
            let rev_start = u32_len(arc_verts.len());
            let mut sk = 0u32;
            while sk <= segments {
                let vid = arc_verts[idx(shared_start + segments - sk)];
                with alloc = scratch {
                    if let Err(e) = push_cap(&mut arc_verts, vid) {
                        failed = Some(PolyError::Alloc(e));
                    }
                }
                if failed.is_some() {
                    break;
                }
                sk += 1;
            }
            if failed.is_some() {
                break;
            }

            // Assign arcs to the two beveled edges:
            // Edge `e_0` sits between sector 0 (incoming `c_in`) and sector 1 (outgoing `c_out`).
            // Edge `e_1` sits between sector 1 (incoming) and sector 0 (outgoing).
            let mut si = 0usize;
            while si < 2 {
                let next_si = (si + 1) % 2;
                let s_end = if si + 1 < num_sectors { sector_starts[si + 1] } else { deg };
                let c_in = ordered_fan[s_end - 1];
                let bev_e = c_in.in_edge;
                let pe = adj.edges()[idx(bev_e)];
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
                    edge_arc_v0.as_mut_slice()[idx(bev_e)] = chosen;
                } else {
                    edge_arc_v1.as_mut_slice()[idx(bev_e)] = chosen;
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
                let s_end = if si + 1 < num_sectors { sector_starts[si + 1] } else { deg };
                let c_in = ordered_fan[s_end - 1];
                let bev_e = c_in.in_edge;
                let pe = adj.edges()[idx(bev_e)];

                let v_from = sector_vid[si];
                let v_to = sector_vid[next_si];
                let p_from = out.vertices()[idx(v_from)];
                let p_to = out.vertices()[idx(v_to)];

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
                        match out.add_vertex(pt, alloc) {
                            Ok(id) => id,
                            Err(e) => {
                                failed = Some(e);
                                break;
                            }
                        }
                    };
                    with alloc = scratch {
                        if let Err(e) = push_cap(&mut arc_verts, vid) {
                            failed = Some(PolyError::Alloc(e));
                        }
                    }
                    if failed.is_some() {
                        break;
                    }
                    if sk < segments {
                        with alloc = scratch {
                            if let Err(e) = push_cap(&mut cap_ring, vid) {
                                failed = Some(PolyError::Alloc(e));
                            }
                        }
                        if failed.is_some() {
                            break;
                        }
                    }
                    sk += 1;
                }
                if failed.is_some() {
                    break;
                }

                // Determine whether `f_fwd -> f_bwd` is `si -> next_si` (`v == pe.v1`) or `next_si -> si` (`v == pe.v0`).
                if v == pe.v1 {
                    edge_arc_v1.as_mut_slice()[idx(bev_e)] = arc_start_forward;
                } else {
                    let rev_start = u32_len(arc_verts.len());
                    let mut sk = 0u32;
                    while sk <= segments {
                        let vid = arc_verts[idx(arc_start_forward + segments - sk)];
                        with alloc = scratch {
                            if let Err(e) = push_cap(&mut arc_verts, vid) {
                                failed = Some(PolyError::Alloc(e));
                            }
                        }
                        if failed.is_some() {
                            break;
                        }
                        sk += 1;
                    }
                    if failed.is_some() {
                        break;
                    }
                    edge_arc_v0.as_mut_slice()[idx(bev_e)] = rev_start;
                }

                si += 1;
            }
            if failed.is_some() {
                break;
            }

            // Emit the corner cap from `cap_ring`.
            let rlen = cap_ring.len();
            if segments == 1 {
                // Single M-gon corner face (e.g., exact chamfer triangle at a cube corner).
                with alloc = scratch {
                    for &vid in cap_ring.as_slice() {
                        if let Err(e) = push_cap(&mut cap_verts, vid) {
                            failed = Some(PolyError::Alloc(e));
                            break;
                        }
                    }
                    if failed.is_none() {
                        if let Err(e) = push_cap(&mut cap_ends, u32_len(cap_verts.len())) {
                            failed = Some(PolyError::Alloc(e));
                        }
                    }
                }
            } else {
                // Smooth fillet corner patch: push a smooth center vertex toward the fillet dome
                // and emit `rlen` outward-CCW triangles around the ring.
                let mut avg = [0.0, 0.0, 0.0];
                for &vid in cap_ring.as_slice() {
                    avg = add(avg, out.vertices()[idx(vid)]);
                }
                let ring_center = scale(avg, 1.0 / f64::from(u32_len(rlen)));
                // Gently lift center slightly toward the original corner `pv` for smooth spherical curvature.
                let dome = lerp(ring_center, pv, 0.25);
                let center_vid = match out.add_vertex(dome, alloc) {
                    Ok(id) => id,
                    Err(e) => {
                        failed = Some(e);
                        break;
                    }
                };
                let mut ri = 0usize;
                while ri < rlen {
                    let a = cap_ring[ri];
                    let b = cap_ring[(ri + 1) % rlen];
                    with alloc = scratch {
                        if let Err(e) = push_cap(&mut cap_verts, center_vid)
                            .and_then(|()| push_cap(&mut cap_verts, a))
                            .and_then(|()| push_cap(&mut cap_verts, b))
                            .and_then(|()| push_cap(&mut cap_ends, u32_len(cap_verts.len())))
                        {
                            failed = Some(PolyError::Alloc(e));
                            break;
                        }
                    }
                    ri += 1;
                }
            }
        }

        run_start = run_end;
    }

    with alloc = scratch {
        fan.free();
        ordered_fan.free();
        sector_starts.free();
        sector_vid.free();
        cap_ring.free();
        vcorners.free();
    }

    if let Some(err) = failed {
        with alloc = scratch {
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
        out.free(alloc);
        return Err(err);
    }

    // 1. Emit all shrunk original faces (preserving lineage, tag, mat).
    let mut ring_buf: CompactVec<u32> = CompactVec::new();
    for (face, &source_meta) in mesh.face_metas().iter().enumerate() {
        let f = u32_len(face);
        let base = face_corner_start[idx(f)];
        let fv = mesh.face_vertices(f);
        let n = fv.len();
        ring_buf.clear();
        let mut slot = 0usize;
        while slot < n {
            let cid = idx(base + u32_len(slot));
            let (ex_s, ex_e) = extra_range[cid];
            // The profile may replace a corner with an arc. Compare the
            // last point of this arc to the first point of the next one.
            let next = (slot + 1) % n;
            let next_id = idx(base + u32_len(next));
            let (ns, ne) = extra_range[next_id];
            let a = if ex_e > ex_s { extra_verts[idx(ex_e - 1)] } else { corner_vid[cid] };
            let b = if ne > ns { extra_verts[idx(ns)] } else { corner_vid[next_id] };
            if a >= out.vertex_count() || b >= out.vertex_count() {
                failed = Some(PolyError::NonManifoldVertex);
                break;
            }
            let edge = sub(mesh.vertices()[idx(fv[next])], mesh.vertices()[idx(fv[slot])]);
            let advance = dot(edge, sub(out.vertices()[idx(b)], out.vertices()[idx(a)]));
            if !advance.is_finite() || advance <= 0.0 {
                failed = Some(PolyError::InvalidParameter);
                break;
            }
            if ex_e > ex_s {
                let mut k = ex_s;
                while k < ex_e {
                    with alloc = scratch {
                        if let Err(e) = push_cap(&mut ring_buf, extra_verts[idx(k)]) {
                            failed = Some(PolyError::Alloc(e));
                        }
                    }
                    if failed.is_some() {
                        break;
                    }
                    k += 1;
                }
            } else {
                with alloc = scratch {
                    if let Err(e) = push_cap(&mut ring_buf, corner_vid[cid]) {
                        failed = Some(PolyError::Alloc(e));
                    }
                }
            }
            if failed.is_some() {
                break;
            }
            slot += 1;
        }
        if failed.is_some() {
            break;
        }
        let mut meta = source_meta;
        meta.op = op;
        if let Err(e) = out.add_face(ring_buf.as_slice(), meta, alloc) {
            failed = Some(e);
            break;
        }
    }
    with alloc = scratch {
        ring_buf.free();
    }

    // 2. Emit bevel ribbon quads for every selected edge `e`.
    if failed.is_none() {
        let mut e = 0u32;
        while e < ec {
            if emask[idx(e)] != 0 {
                let a0 = edge_arc_v0[idx(e)];
                let a1 = edge_arc_v1[idx(e)];
                // Each endpoint must have a complete inclusive profile in arc_verts.
                let arc_len = u32_len(arc_verts.len());
                if a0.checked_add(segments).map_or(true, |last| last >= arc_len)
                    || a1.checked_add(segments).map_or(true, |last| last >= arc_len)
                {
                    failed = Some(PolyError::NonManifoldVertex);
                    break;
                }
                let hs = adj.edge_halves(e);
                let mat = match hs.first().and_then(|h| mesh.face_metas().get(idx(h.face))) {
                    Some(meta) => meta.mat,
                    None => {
                        failed = Some(PolyError::NonManifoldEdge);
                        break;
                    }
                };
                let mut sk = 0u32;
                while sk < segments {
                    let p0_k = arc_verts[idx(a0 + sk)];
                    let p0_k1 = arc_verts[idx(a0 + sk + 1)];
                    let p1_k = arc_verts[idx(a1 + sk)];
                    let p1_k1 = arc_verts[idx(a1 + sk + 1)];
                    let lin = out.alloc_lineage();
                    if let Err(err) = out.add_face(
                        &[p1_k, p0_k, p0_k1, p1_k1],
                        FaceMeta {
                            lineage: lin,
                            tag: FaceTag::BEVEL,
                            op,
                            mat,
                        },
                        alloc,
                    ) {
                        failed = Some(err);
                        break;
                    }
                    sk += 1;
                }
                if failed.is_some() {
                    break;
                }
            }
            e += 1;
        }
    }

    // 3. Emit corner cap faces.
    if failed.is_none() {
        let num_caps = cap_ends.len();
        let mut ci = 0usize;
        while ci < num_caps {
            let start = if ci == 0 { 0 } else { idx(cap_ends[ci - 1]) };
            let end = idx(cap_ends[ci]);
            let lin = out.alloc_lineage();
            if let Err(err) = out.add_face(
                &cap_verts.as_slice()[start..end],
                FaceMeta {
                    lineage: lin,
                    tag: FaceTag::BEVEL,
                    op,
                    mat: MatId(0),
                },
                alloc,
            ) {
                failed = Some(err);
                break;
            }
            ci += 1;
        }
    }

    with alloc = scratch {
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

    match failed {
        Some(err) => {
            out.free(alloc);
            Err(err)
        }
        None => Ok(out),
    }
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
        for (e, pe) in adj.edges().iter().enumerate() {
            if emask[e] != 0 {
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
    let mut e_weight: CompactVec<f64> = with alloc = scratch {
        match CompactVec::try_with_capacity(idx(ec)) {
            Ok(v) => v,
            Err(e) => {
                adj.free(scratch);
                return Err(PolyError::Alloc(e));
            }
        }
    };
    with alloc = scratch {
        let mut e = 0u32;
        while e < ec {
            if let Err(err) = push_cap(&mut e_weight, 0.0) {
                e_weight.free();
                adj.free(scratch);
                return Err(PolyError::Alloc(err));
            }
            e += 1;
        }
    }
    for c in in_creases {
        let eid = match adj.find_edge(c.v0, c.v1) {
            Some(id) => id,
            None => {
                with alloc = scratch {
                    e_weight.free();
                }
                adj.free(scratch);
                return Err(PolyError::InvalidParameter);
            }
        };
        if c.weight > e_weight[idx(eid)] {
            e_weight.as_mut_slice()[idx(eid)] = c.weight;
        }
    }

    // 1. Face points `F_f` (average of face vertices).
    let mut face_pts: CompactVec<[f64; 3]> = with alloc = scratch {
        match CompactVec::try_with_capacity(idx(fc)) {
            Ok(v) => v,
            Err(e) => {
                e_weight.free();
                adj.free(scratch);
                return Err(PolyError::Alloc(e));
            }
        }
    };
    with alloc = scratch {
        let mut f = 0u32;
        while f < fc {
            if let Err(e) = push_cap(&mut face_pts, mesh.face_centroid(f)) {
                face_pts.free();
                e_weight.free();
                adj.free(scratch);
                return Err(PolyError::Alloc(e));
            }
            f += 1;
        }
    }

    // 2. Edge points `E_e` (DeRose-Kass-Truong crease blend).
    let mut edge_pts: CompactVec<[f64; 3]> = with alloc = scratch {
        match CompactVec::try_with_capacity(idx(ec)) {
            Ok(v) => v,
            Err(e) => {
                face_pts.free();
                e_weight.free();
                adj.free(scratch);
                return Err(PolyError::Alloc(e));
            }
        }
    };
    with alloc = scratch {
        let mut e = 0u32;
        while e < ec {
            // The adjacency was built from this mesh's validated vertex IDs.
            let pe = adj.edges()[idx(e)];
            let p0 = mesh.vertices()[idx(pe.v0)];
            let p1 = mesh.vertices()[idx(pe.v1)];
            let e_sharp = scale(add(p0, p1), 0.5);
            let hs = adj.edge_halves(e);
            let pt = if hs.len() == 2 {
                let f0 = face_pts[idx(hs[0].face)];
                let f1 = face_pts[idx(hs[1].face)];
                let e_smooth = scale(add(add(p0, p1), add(f0, f1)), 0.25);
                let w = e_weight[idx(e)];
                lerp(e_smooth, e_sharp, w)
            } else {
                e_sharp
            };
            if let Err(err) = push_cap(&mut edge_pts, pt) {
                edge_pts.free();
                face_pts.free();
                e_weight.free();
                adj.free(scratch);
                return Err(PolyError::Alloc(err));
            }
            e += 1;
        }
    }

    // 3. Vertex points `V_v` (smooth / crease / corner rules).
    let mut q_sum: CompactVec<[f64; 3]> = CompactVec::new();
    let mut q_cnt: CompactVec<u32> = CompactVec::new();
    let mut r_sum: CompactVec<[f64; 3]> = CompactVec::new();
    let mut r_cnt: CompactVec<u32> = CompactVec::new();
    let mut crease_cnt: CompactVec<u32> = CompactVec::new();
    let mut crease_w_sum: CompactVec<f64> = CompactVec::new();
    let mut crease_nb_sum: CompactVec<[f64; 3]> = CompactVec::new();
    let mut bound_cnt: CompactVec<u32> = CompactVec::new();
    let mut bound_nb_sum: CompactVec<[f64; 3]> = CompactVec::new();

    let mut init_err: Option<PolyError> = None;
    with alloc = scratch {
        let mut vi = 0u32;
        while vi < vc {
            if let Err(e) = push_cap(&mut q_sum, [0.0, 0.0, 0.0])
                .and_then(|()| push_cap(&mut q_cnt, 0u32))
                .and_then(|()| push_cap(&mut r_sum, [0.0, 0.0, 0.0]))
                .and_then(|()| push_cap(&mut r_cnt, 0u32))
                .and_then(|()| push_cap(&mut crease_cnt, 0u32))
                .and_then(|()| push_cap(&mut crease_w_sum, 0.0))
                .and_then(|()| push_cap(&mut crease_nb_sum, [0.0, 0.0, 0.0]))
                .and_then(|()| push_cap(&mut bound_cnt, 0u32))
                .and_then(|()| push_cap(&mut bound_nb_sum, [0.0, 0.0, 0.0]))
            {
                init_err = Some(PolyError::Alloc(e));
                break;
            }
            vi += 1;
        }
    }
    if let Some(err) = init_err {
        with alloc = scratch {
            q_sum.free();
            q_cnt.free();
            r_sum.free();
            r_cnt.free();
            crease_cnt.free();
            crease_w_sum.free();
            crease_nb_sum.free();
            bound_cnt.free();
            bound_nb_sum.free();
            edge_pts.free();
            face_pts.free();
            e_weight.free();
        }
        adj.free(scratch);
        return Err(err);
    }

    // Accumulate face points `Q`.
    let mut f = 0u32;
    while f < fc {
        let fp = face_pts[idx(f)];
        for &v in mesh.face_vertices(f) {
            let vi = idx(v);
            q_sum.as_mut_slice()[vi] = add(q_sum[vi], fp);
            q_cnt.as_mut_slice()[vi] += 1;
        }
        f += 1;
    }

    // Accumulate edge midpoints `R`, creased neighbors, and boundary neighbors.
    let mut e = 0u32;
    while e < ec {
        let pe = adj.edges()[idx(e)];
        let i0 = idx(pe.v0);
        let i1 = idx(pe.v1);
        let p0 = mesh.vertices()[i0];
        let p1 = mesh.vertices()[i1];
        let mid = scale(add(p0, p1), 0.5);
        r_sum.as_mut_slice()[i0] = add(r_sum[i0], mid);
        r_cnt.as_mut_slice()[i0] += 1;
        r_sum.as_mut_slice()[i1] = add(r_sum[i1], mid);
        r_cnt.as_mut_slice()[i1] += 1;

        if adj.is_boundary(e) {
            bound_cnt.as_mut_slice()[i0] += 1;
            bound_nb_sum.as_mut_slice()[i0] = add(bound_nb_sum[i0], p1);
            bound_cnt.as_mut_slice()[i1] += 1;
            bound_nb_sum.as_mut_slice()[i1] = add(bound_nb_sum[i1], p0);
        } else {
            let w = e_weight[idx(e)];
            if w > 0.0 {
                crease_cnt.as_mut_slice()[i0] += 1;
                crease_w_sum.as_mut_slice()[i0] += w;
                crease_nb_sum.as_mut_slice()[i0] = add(crease_nb_sum[i0], p1);
                crease_cnt.as_mut_slice()[i1] += 1;
                crease_w_sum.as_mut_slice()[i1] += w;
                crease_nb_sum.as_mut_slice()[i1] = add(crease_nb_sum[i1], p0);
            }
        }
        e += 1;
    }

    // Construct output mesh:
    // vertices `0..vc` = updated old vertices,
    // vertices `vc .. vc+ec` = edge points,
    // vertices `vc+ec .. vc+ec+fc` = face points.
    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();

    let mut build_err: Option<PolyError> = None;

    for (i, &p) in mesh.vertices().iter().enumerate() {
        let new_p = if bound_cnt[i] == 2 {
            add(scale(p, 0.75), scale(bound_nb_sum[i], 0.125))
        } else if bound_cnt[i] >= 3 {
            p
        } else {
            let nf = q_cnt[i];
            let ne = r_cnt[i];
            let v_smooth = if nf > 0 && ne > 0 {
                let n = f64::from(nf);
                let q = scale(q_sum[i], 1.0 / n);
                let r = scale(r_sum[i], 1.0 / f64::from(ne));
                scale(add(add(q, scale(r, 2.0)), scale(p, n - 3.0)), 1.0 / n)
            } else {
                p
            };

            let cc = crease_cnt[i];
            if cc >= 3 {
                let w_avg = crease_w_sum[i] / f64::from(cc);
                lerp(v_smooth, p, w_avg)
            } else if cc == 2 {
                let w_avg = crease_w_sum[i] * 0.5;
                let v_crease = add(scale(p, 0.75), scale(crease_nb_sum[i], 0.125));
                lerp(v_smooth, v_crease, w_avg)
            } else {
                v_smooth
            }
        };
        if let Err(e) = out.add_vertex(new_p, alloc) {
            build_err = Some(e);
            break;
        }
    }

    if build_err.is_none() {
        let mut e = 0u32;
        while e < ec {
            if let Err(err) = out.add_vertex(edge_pts[idx(e)], alloc) {
                build_err = Some(err);
                break;
            }
            e += 1;
        }
    }

    if build_err.is_none() {
        let mut f = 0u32;
        while f < fc {
            if let Err(err) = out.add_vertex(face_pts[idx(f)], alloc) {
                build_err = Some(err);
                break;
            }
            f += 1;
        }
    }

    // Emit `k` quad subfaces for each old `k`-gon face, preserving lineage/tag/mat!
    if build_err.is_none() {
        for (face, &source_meta) in mesh.face_metas().iter().enumerate() {
            let f = u32_len(face);
            let fv = mesh.face_vertices(f);
            let n = fv.len();
            let f_vid = vc + ec + f;
            let mut meta = source_meta;
            meta.op = op;
            let mut k = 0usize;
            while k < n {
                let v_prev = fv[if k == 0 { n - 1 } else { k - 1 }];
                let v_cur = fv[k];
                let v_next = fv[(k + 1) % n];
                let e_prev = match adj.find_edge(v_prev, v_cur) {
                    Some(id) => vc + id,
                    None => {
                        build_err = Some(PolyError::DegenerateFace);
                        break;
                    }
                };
                let e_next = match adj.find_edge(v_cur, v_next) {
                    Some(id) => vc + id,
                    None => {
                        build_err = Some(PolyError::DegenerateFace);
                        break;
                    }
                };
                if let Err(err) = out.add_face(&[v_cur, e_next, f_vid, e_prev], meta, alloc) {
                    build_err = Some(err);
                    break;
                }
                k += 1;
            }
            if build_err.is_some() {
                break;
            }
        }
    }

    // Propagate edge creases onto the two child sub-edges `(v0, e_vid)` and `(e_vid, v1)`.
    out_creases.clear();
    if build_err.is_none() {
        with alloc = scratch {
            let mut e = 0u32;
            while e < ec {
                let w = e_weight[idx(e)];
                if w > 0.0 {
                    let pe = adj.edges()[idx(e)];
                    let e_vid = vc + e;
                    let c0 = EdgeCrease { v0: pe.v0, v1: e_vid, weight: w };
                    let c1 = EdgeCrease { v0: pe.v1, v1: e_vid, weight: w };
                    if let Err(err) = push_cap(out_creases, c0).and_then(|()| push_cap(out_creases, c1)) {
                        build_err = Some(PolyError::Alloc(err));
                        break;
                    }
                }
                e += 1;
            }
        }
    }

    with alloc = scratch {
        q_sum.free();
        q_cnt.free();
        r_sum.free();
        r_cnt.free();
        crease_cnt.free();
        crease_w_sum.free();
        crease_nb_sum.free();
        bound_cnt.free();
        bound_nb_sum.free();
        edge_pts.free();
        face_pts.free();
        e_weight.free();
    }
    adj.free(scratch);

    match build_err {
        Some(err) => {
            out.free(alloc);
            Err(err)
        }
        None => Ok(out),
    }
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
fn is_face_convex(verts: &[[f64; 3]], fv: &[u32], nrm: [f64; 3]) -> bool {
    let n = fv.len();
    if n <= 3 {
        return true;
    }
    let mut i = 0usize;
    while i < n {
        let a = verts[idx(fv[i])];
        let b = verts[idx(fv[(i + 1) % n])];
        let c = verts[idx(fv[(i + 2) % n])];
        let turn = dot(cross(sub(b, a), sub(c, b)), nrm);
        if !turn.is_finite() || turn < -1e-12 {
            return false;
        }
        i += 1;
    }
    true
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
    for pe in adj.edges() {
        let d0 = dists[idx(pe.v0)];
        let d1 = dists[idx(pe.v1)];
        let cut_id = if (d0 < -EPS && d1 > EPS) || (d0 > EPS && d1 < -EPS) {
            match cut_vertex(&mut out, pe.v0, pe.v1) {
                Ok(id) => id,
                Err(err) => {
                    with alloc = scratch {
                        edge_cut_vid.free();
                        dists.free();
                        keep_map.free();
                    }
                    adj.free(scratch);
                    out.free(alloc);
                    return Err(err);
                }
            }
        } else {
            u32::MAX
        };
        with alloc = scratch {
            if let Err(err) = push_cap(&mut edge_cut_vid, cut_id) {
                edge_cut_vid.free();
                dists.free();
                keep_map.free();
                adj.free(scratch);
                out.free(alloc);
                return Err(PolyError::Alloc(err));
            }
        }
    }

    // Clip every face against the half-space.
    let mut clipped: CompactVec<u32> = CompactVec::new();
    let mut tris_buf: CompactVec<[u32; 3]> = CompactVec::new();
    let mut diagonal_cuts: CompactVec<((u32, u32), u32)> = CompactVec::new();
    let mut clip_err: Option<PolyError> = None;

    let mut f = 0u32;
    while f < fc && clip_err.is_none() {
        let fv = mesh.face_vertices(f);
        let orig_meta = mesh.face_metas()[idx(f)];

        let mut has_neg = false;
        let mut has_pos = false;
        for &v in fv {
            let d = dists[idx(v)];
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
                    if let Err(e) = push_cap(&mut clipped, keep_map[idx(v)]) {
                        clip_err = Some(PolyError::Alloc(e));
                        break;
                    }
                }
            }
            if clip_err.is_none() {
                if let Err(e) = out.add_face(clipped.as_slice(), orig_meta, alloc) {
                    clip_err = Some(e);
                }
            }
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
                            if let Err(e) = push_cap(&mut clipped, keep_map[idx(v)]) {
                                clip_err = Some(PolyError::Alloc(e));
                                break;
                            }
                        }
                    }
                    if clip_err.is_none() {
                        if let Err(e) = out.add_face(clipped.as_slice(), orig_meta, alloc) {
                            clip_err = Some(e);
                        }
                    }
                }
            }
        } else {
            // Straddling face!
            let is_convex = match mesh.face_normal(f) {
                Some(fnrm) => is_face_convex(mesh.vertices(), fv, fnrm),
                None => false,
            };
            let mut meta = orig_meta;
            meta.op = op;

            if is_convex {
                clipped.clear();
                let n = fv.len();
                let mut i = 0usize;
                while i < n {
                    let a = fv[i];
                    let b = fv[(i + 1) % n];
                    let da = dists[idx(a)];
                    let db = dists[idx(b)];
                    let a_in = da <= EPS;

                    if a_in {
                        let ka = keep_map[idx(a)];
                        if clipped.is_empty() || clipped[clipped.len() - 1] != ka {
                            with alloc = scratch {
                                if let Err(e) = push_cap(&mut clipped, ka) {
                                    clip_err = Some(PolyError::Alloc(e));
                                }
                            }
                            if clip_err.is_some() {
                                break;
                            }
                        }
                    }
                    if (da < -EPS && db > EPS) || (da > EPS && db < -EPS) {
                        let cut_v = match adj.find_edge(a, b) {
                            Some(eid) => edge_cut_vid[idx(eid)],
                            None => u32::MAX,
                        };
                        if cut_v == u32::MAX {
                            clip_err = Some(PolyError::DegenerateFace);
                            break;
                        }
                        if clipped.is_empty() || clipped[clipped.len() - 1] != cut_v {
                            with alloc = scratch {
                                if let Err(e) = push_cap(&mut clipped, cut_v) {
                                    clip_err = Some(PolyError::Alloc(e));
                                }
                            }
                            if clip_err.is_some() {
                                break;
                            }
                        }
                    }
                    i += 1;
                }
                if clipped.len() >= 2 && clipped[0] == clipped[clipped.len() - 1] {
                    let _ = clipped.pop();
                }
                if clip_err.is_none() && clipped.len() >= 3 {
                    if let Err(e) = out.add_face(clipped.as_slice(), meta, alloc) {
                        clip_err = Some(e);
                    }
                }
            } else {
                // Concave straddling face: triangulate first so every sub-triangle is convex.
                tris_buf.clear();
                if let Err(e) = triangulate_face_3d(mesh.vertices(), fv, &mut tris_buf, scratch) {
                    clip_err = Some(e);
                } else {
                    // Each interior diagonal occurs in both directions. Create
                    // one cut ID and reuse it on the other triangle to avoid
                    // introducing a crack on the clipped face.
                    diagonal_cuts.clear();
                    for &tri in tris_buf.as_slice() {
                        for i in 0..3 {
                            let a = tri[i];
                            let b = tri[(i + 1) % 3];
                            let da = dists[idx(a)];
                            let db = dists[idx(b)];
                            let crosses = (da < -EPS && db > EPS) || (da > EPS && db < -EPS);
                            if a < b && crosses && adj.find_edge(a, b).is_none() {
                                let id = match cut_vertex(&mut out, a, b) {
                                    Ok(id) => id,
                                    Err(err) => {
                                        clip_err = Some(err);
                                        break;
                                    }
                                };
                                with alloc = scratch {
                                    if let Err(err) = push_cap(&mut diagonal_cuts, ((a, b), id)) {
                                        clip_err = Some(PolyError::Alloc(err));
                                        break;
                                    }
                                }
                            }
                        }
                        if clip_err.is_some() {
                            break;
                        }
                    }
                    diagonal_cuts.sort_unstable();
                    for &tri in tris_buf.as_slice() {
                        if clip_err.is_some() {
                            break;
                        }
                        clipped.clear();
                        let mut i = 0usize;
                        while i < 3 {
                            let a = tri[i];
                            let b = tri[(i + 1) % 3];
                            let da = dists[idx(a)];
                            let db = dists[idx(b)];
                            if da <= EPS {
                                let ka = keep_map[idx(a)];
                                if clipped.is_empty() || clipped[clipped.len() - 1] != ka {
                                    with alloc = scratch {
                                        if let Err(e) = push_cap(&mut clipped, ka) {
                                            clip_err = Some(PolyError::Alloc(e));
                                        }
                                    }
                                    if clip_err.is_some() {
                                        break;
                                    }
                                }
                            }
                            if (da < -EPS && db > EPS) || (da > EPS && db < -EPS) {
                                let cut_v = match adj.find_edge(a, b) {
                                    Some(eid) => edge_cut_vid[idx(eid)],
                                    None => {
                                        let key = if a < b { (a, b) } else { (b, a) };
                                        match diagonal_cuts.as_slice().binary_search_by_key(&key, |entry| entry.0) {
                                            Ok(pos) => diagonal_cuts[pos].1,
                                            Err(_) => {
                                                clip_err = Some(PolyError::DegenerateFace);
                                                break;
                                            }
                                        }
                                    }
                                };
                                if cut_v == u32::MAX {
                                    clip_err = Some(PolyError::DegenerateFace);
                                    break;
                                }
                                if clipped.is_empty() || clipped[clipped.len() - 1] != cut_v {
                                    with alloc = scratch {
                                        if let Err(e) = push_cap(&mut clipped, cut_v) {
                                            clip_err = Some(PolyError::Alloc(e));
                                        }
                                    }
                                    if clip_err.is_some() {
                                        break;
                                    }
                                }
                            }
                            i += 1;
                        }
                        if clipped.len() >= 2 && clipped[0] == clipped[clipped.len() - 1] {
                            let _ = clipped.pop();
                        }
                        if clip_err.is_none() && clipped.len() >= 3 {
                            if let Err(e) = out.add_face(clipped.as_slice(), meta, alloc) {
                                clip_err = Some(e);
                                break;
                            }
                        }
                    }
                }
            }
        }
        f += 1;
    }

    with alloc = scratch {
        diagonal_cuts.free();
        tris_buf.free();
        clipped.free();
        edge_cut_vid.free();
        dists.free();
        keep_map.free();
    }
    adj.free(scratch);

    if let Some(err) = clip_err {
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
    let mut err_opt: Option<PolyError> = None;

    with alloc = scratch {
        let mut e = 0u32;
        while e < ec {
            if adj.is_boundary(e) {
                let he = match adj.edge_halves(e).first() {
                    Some(h) => h,
                    None => {
                        err_opt = Some(PolyError::NonManifoldEdge);
                        break;
                    }
                };
                // Only boundary IDs from this mesh's adjacency reach cap_edges and loop_verts.
                let d0 = abs(dot(sub(mesh.vertices()[idx(he.origin)], plane_origin), n_unit));
                let d1 = abs(dot(sub(mesh.vertices()[idx(he.target)], plane_origin), n_unit));
                if !d0.is_finite() || !d1.is_finite() {
                    err_opt = Some(PolyError::NonFiniteCoordinate);
                    break;
                }
                if d0 <= 1e-6 && d1 <= 1e-6 {
                    if let Err(err) = push_cap(&mut cap_edges, (he.target, he.origin)) {
                        err_opt = Some(PolyError::Alloc(err));
                        break;
                    }
                }
            }
            e += 1;
        }
    }
    adj.free(scratch);

    if let Some(err) = err_opt {
        with alloc = scratch {
            cap_edges.free();
        }
        return Err(err);
    }
    if cap_edges.is_empty() {
        with alloc = scratch {
            cap_edges.free();
        }
        return Ok(());
    }

    // Sort directed edges by `(from, to)` for deterministic loop tracing.
    cap_edges.sort_unstable();
    let num_e = cap_edges.len();
    let mut used: CompactVec<u8> = with alloc = scratch {
        match CompactVec::try_with_capacity(num_e) {
            Ok(v) => v,
            Err(e) => {
                cap_edges.free();
                return Err(PolyError::Alloc(e));
            }
        }
    };
    with alloc = scratch {
        let mut i = 0usize;
        while i < num_e {
            if let Err(e) = push_cap(&mut used, 0u8) {
                used.free();
                cap_edges.free();
                return Err(PolyError::Alloc(e));
            }
            i += 1;
        }
    }

    // Trace all closed loops into flat `(loop_verts, loop_ends)`.
    let mut loop_verts: CompactVec<u32> = CompactVec::new();
    let mut loop_ends: CompactVec<u32> = CompactVec::new();

    let mut start_i = 0usize;
    while start_i < num_e && err_opt.is_none() {
        if used[start_i] != 0 {
            start_i += 1;
            continue;
        }
        let loop_start_v = cap_edges[start_i].0;
        let mut cur_e = start_i;
        let mut steps = 0usize;
        let mut closed = false;

        let before_len = loop_verts.len();
        while steps < num_e {
            steps += 1;
            used.as_mut_slice()[cur_e] = 1;
            let (from_v, to_v) = cap_edges[cur_e];
            with alloc = scratch {
                if let Err(e) = push_cap(&mut loop_verts, from_v) {
                    err_opt = Some(PolyError::Alloc(e));
                }
            }
            if err_opt.is_some() {
                break;
            }
            if to_v == loop_start_v {
                closed = true;
                break;
            }
            // Binary search for an unused outgoing edge from `to_v`.
            let pos = cap_edges.as_slice().partition_point(|&(a, _)| a < to_v);
            let mut found_next: Option<usize> = None;
            let mut scan = pos;
            while scan < num_e && cap_edges[scan].0 == to_v {
                if used[scan] == 0 {
                    found_next = Some(scan);
                    break;
                }
                scan += 1;
            }
            match found_next {
                Some(ne) => cur_e = ne,
                None => break,
            }
        }

        if err_opt.is_none() && closed && loop_verts.len() - before_len >= 3 {
            with alloc = scratch {
                if let Err(e) = push_cap(&mut loop_ends, u32_len(loop_verts.len())) {
                    err_opt = Some(PolyError::Alloc(e));
                }
            }
        } else if err_opt.is_none() {
            err_opt = Some(PolyError::NonManifoldEdge);
        }
        start_i += 1;
    }

    with alloc = scratch {
        used.free();
        cap_edges.free();
    }

    if let Some(err) = err_opt {
        with alloc = scratch {
            loop_verts.free();
            loop_ends.free();
        }
        return Err(err);
    }

    let num_loops = loop_ends.len();
    if num_loops == 0 {
        with alloc = scratch {
            loop_verts.free();
            loop_ends.free();
        }
        return Ok(());
    }

    // Project all loop vertices onto the 2D cut plane basis `(u, v)` where `cross(u, v) == n_unit`.
    let (u_ax, v_ax) = plane_basis(n_unit);
    let total_lv = loop_verts.len();
    let mut pts2: CompactVec<[f64; 2]> = with alloc = scratch {
        match CompactVec::try_with_capacity(total_lv) {
            Ok(v) => v,
            Err(e) => {
                loop_verts.free();
                loop_ends.free();
                return Err(PolyError::Alloc(e));
            }
        }
    };
    with alloc = scratch {
        for &vid in loop_verts.as_slice() {
            let rel = sub(mesh.vertices()[idx(vid)], plane_origin);
            if let Err(e) = push_cap(&mut pts2, [dot(rel, u_ax), dot(rel, v_ax)]) {
                pts2.free();
                loop_verts.free();
                loop_ends.free();
                return Err(PolyError::Alloc(e));
            }
        }
    }

    // Classify each loop by 2D signed area: positive = outer boundary, negative = hole.
    let mut loop_area: CompactVec<f64> = with alloc = scratch {
        match CompactVec::try_with_capacity(num_loops) {
            Ok(v) => v,
            Err(e) => {
                pts2.free();
                loop_verts.free();
                loop_ends.free();
                return Err(PolyError::Alloc(e));
            }
        }
    };
    let mut has_holes = false;
    with alloc = scratch {
        let mut li = 0usize;
        while li < num_loops {
            let s = if li == 0 { 0 } else { idx(loop_ends[li - 1]) };
            let e = idx(loop_ends[li]);
            let a = signed_area2(&pts2.as_slice()[s..e]);
            if !a.is_finite() || a == 0.0 {
                loop_area.free();
                pts2.free();
                loop_verts.free();
                loop_ends.free();
                return Err(if a.is_finite() {
                    PolyError::DegenerateFace
                } else {
                    PolyError::NonFiniteCoordinate
                });
            }
            if a < 0.0 {
                has_holes = true;
            }
            if let Err(err) = push_cap(&mut loop_area, a) {
                loop_area.free();
                pts2.free();
                loop_verts.free();
                loop_ends.free();
                return Err(PolyError::Alloc(err));
            }
            li += 1;
        }
    }

    if !has_holes {
        // Every loop is a clean outer polygon: emit each as a single n-gon cap face!
        let mut li = 0usize;
        while li < num_loops {
            let s = if li == 0 { 0 } else { idx(loop_ends[li - 1]) };
            let e = idx(loop_ends[li]);
            let lin = mesh.alloc_lineage();
            if let Err(err) = mesh.add_face(
                &loop_verts.as_slice()[s..e],
                FaceMeta {
                    lineage: lin,
                    tag: FaceTag::CAP,
                    op,
                    mat: MatId(0),
                },
                alloc,
            ) {
                err_opt = Some(err);
                break;
            }
            li += 1;
        }
    } else {
        // Assign each hole to the smallest-area outer loop containing its first vertex,
        // then triangulate each outer loop with its holes via `triangulate_polygon_with_holes`.
        let mut hole_owner: CompactVec<usize> = with alloc = scratch {
            // Containment may visit every boundary vertex for each hole. Budget
            // the same quadratic work as triangulating one maximum-size ring.
            if num_loops.checked_mul(total_lv).map_or(true, |work| work > MAX_RING_VERTICES * MAX_RING_VERTICES) {
                loop_area.free();
                pts2.free();
                loop_verts.free();
                loop_ends.free();
                return Err(PolyError::InvalidParameter);
            }
            match CompactVec::try_with_capacity(num_loops) {
                Ok(v) => v,
                Err(e) => {
                    loop_area.free();
                    pts2.free();
                    loop_verts.free();
                    loop_ends.free();
                    return Err(PolyError::Alloc(e));
                }
            }
        };
        with alloc = scratch {
            let mut li = 0usize;
            while li < num_loops {
                let owner = if loop_area[li] < 0.0 {
                    let hs = if li == 0 { 0 } else { idx(loop_ends[li - 1]) };
                    let probe = pts2[hs];
                    let mut best_outer = usize::MAX;
                    let mut best_area = f64::INFINITY;
                    let mut oi = 0usize;
                    while oi < num_loops {
                        if loop_area[oi] > 0.0 {
                            let os = if oi == 0 { 0 } else { idx(loop_ends[oi - 1]) };
                            let oe = idx(loop_ends[oi]);
                            if point_in_poly2(probe, &pts2.as_slice()[os..oe]) && loop_area[oi] < best_area {
                                best_area = loop_area[oi];
                                best_outer = oi;
                            }
                        }
                        oi += 1;
                    }
                    if best_outer == usize::MAX {
                        hole_owner.free();
                        loop_area.free();
                        pts2.free();
                        loop_verts.free();
                        loop_ends.free();
                        return Err(PolyError::NonManifoldEdge);
                    }
                    best_outer
                } else {
                    usize::MAX
                };
                if let Err(err) = push_cap(&mut hole_owner, owner) {
                    hole_owner.free();
                    loop_area.free();
                    pts2.free();
                    loop_verts.free();
                    loop_ends.free();
                    return Err(PolyError::Alloc(err));
                }
                li += 1;
            }
        }

        let mut local_idx: CompactVec<usize> = with alloc = scratch {
            match CompactVec::try_with_capacity(total_lv) {
                Ok(v) => v,
                Err(e) => {
                    hole_owner.free();
                    loop_area.free();
                    pts2.free();
                    loop_verts.free();
                    loop_ends.free();
                    return Err(PolyError::Alloc(e));
                }
            }
        };
        with alloc = scratch {
            let mut k = 0usize;
            while k < total_lv {
                if let Err(e) = push_cap(&mut local_idx, k) {
                    local_idx.free();
                    hole_owner.free();
                    loop_area.free();
                    pts2.free();
                    loop_verts.free();
                    loop_ends.free();
                    return Err(PolyError::Alloc(e));
                }
                k += 1;
            }
        }

        let mut oi = 0usize;
        while oi < num_loops && err_opt.is_none() {
            if loop_area[oi] > 0.0 {
                let os = if oi == 0 { 0 } else { idx(loop_ends[oi - 1]) };
                let oe = idx(loop_ends[oi]);
                let mut my_holes: CompactVec<&[usize]> = CompactVec::new();
                let li_slice = local_idx.as_slice();
                with alloc = scratch {
                    let mut hi = 0usize;
                    while hi < num_loops {
                        if hole_owner[hi] == oi {
                            let hs = if hi == 0 { 0 } else { idx(loop_ends[hi - 1]) };
                            let he = idx(loop_ends[hi]);
                            if let Err(e) = push_cap(&mut my_holes, &li_slice[hs..he]) {
                                err_opt = Some(PolyError::Alloc(e));
                                break;
                            }
                        }
                        hi += 1;
                    }
                }
                if err_opt.is_none() {
                    if my_holes.is_empty() {
                        let lin = mesh.alloc_lineage();
                        if let Err(e) = mesh.add_face(
                            &loop_verts.as_slice()[os..oe],
                            FaceMeta {
                                lineage: lin,
                                tag: FaceTag::CAP,
                                op,
                                mat: MatId(0),
                            },
                            alloc,
                        ) {
                            err_opt = Some(e);
                        }
                    } else {
                        let mut cap_tris: CompactVec<[u32; 3]> = CompactVec::new();
                        if let Err(e) = triangulate_polygon_with_holes(
                            pts2.as_slice(),
                            &li_slice[os..oe],
                            my_holes.as_slice(),
                            loop_verts.as_slice(),
                            &mut cap_tris,
                            scratch,
                        ) {
                            err_opt = Some(e);
                        } else {
                            let lin = mesh.alloc_lineage();
                            for &t in cap_tris.as_slice() {
                                if let Err(e) = mesh.add_face(
                                    &t,
                                    FaceMeta {
                                        lineage: lin,
                                        tag: FaceTag::CAP,
                                        op,
                                        mat: MatId(0),
                                    },
                                    alloc,
                                ) {
                                    err_opt = Some(e);
                                    break;
                                }
                            }
                        }
                        with alloc = scratch {
                            cap_tris.free();
                        }
                    }
                }
                with alloc = scratch {
                    my_holes.free();
                }
            }
            oi += 1;
        }

        with alloc = scratch {
            local_idx.free();
            hole_owner.free();
        }
    }

    with alloc = scratch {
        loop_area.free();
        pts2.free();
        loop_verts.free();
        loop_ends.free();
    }

    match err_opt {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

// ============================================================================
// 6. deform_lattice (2x2x2 trilinear FFD)
// ============================================================================

/// Builds the identity 2x2x2 lattice control cage matching an axis-aligned box `(min, max)`.
pub fn identity_lattice(aabb_min: [f64; 3], aabb_max: [f64; 3]) -> [[[[f64; 3]; 2]; 2]; 2] {
    let xs = [aabb_min[0], aabb_max[0]];
    let ys = [aabb_min[1], aabb_max[1]];
    let zs = [aabb_min[2], aabb_max[2]];
    let mut cp = [[[[0.0; 3]; 2]; 2]; 2];
    let mut ix = 0usize;
    while ix < 2 {
        let mut iy = 0usize;
        while iy < 2 {
            let mut iz = 0usize;
            while iz < 2 {
                cp[ix][iy][iz] = [xs[ix], ys[iy], zs[iz]];
                iz += 1;
            }
            iy += 1;
        }
        ix += 1;
    }
    cp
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
    let mut ix = 0usize;
    while ix < 2 {
        let mut iy = 0usize;
        while iy < 2 {
            let mut iz = 0usize;
            while iz < 2 {
                if !is_finite_p3(control_points_2x2x2[ix][iy][iz]) {
                    return Err(PolyError::NonFiniteCoordinate);
                }
                iz += 1;
            }
            iy += 1;
        }
        ix += 1;
    }

    let (aabb_min, aabb_max) = match mesh.aabb() {
        Some(b) => b,
        None => return mesh.clone_in(alloc),
    };

    // Each derivative blends four parallel-axis cage edges bilinearly.
    // Expand the scalar triple product in the degree (2,2,2) Bernstein
    // basis. Summing by paired indices omits only positive binomial
    // divisors, so the signs certify orientation across the whole cage.
    let cp = control_points_2x2x2;
    let pairs = [(0usize, 0usize), (0, 1), (1, 0), (1, 1)];
    let mut sums = [[[0.0f64; 3]; 3]; 3];
    for (y0, z0) in pairs {
        let ex = sub(cp[1][y0][z0], cp[0][y0][z0]);
        for (x0, z1) in pairs {
            let ey = sub(cp[x0][1][z1], cp[x0][0][z1]);
            for (x1, y1) in pairs {
                let ez = sub(cp[x1][y1][1], cp[x1][y1][0]);
                sums[x0 + x1][y0 + y1][z0 + z1] += dot(ex, cross(ey, ez));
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

    let dx = aabb_max[0] - aabb_min[0];
    let dy = aabb_max[1] - aabb_min[1];
    let dz = aabb_max[2] - aabb_min[2];
    if !is_finite_p3([dx, dy, dz]) {
        return Err(PolyError::NonFiniteCoordinate);
    }

    let mut out = PolyMesh::new();
    out.set_counters(mesh.next_lineage_counter(), mesh.next_op_counter());
    let op = out.alloc_op();

    for &p in mesh.vertices() {
        // Each numerator is in [0, extent], even for a subnormal extent.
        // Divide directly so an overflowing reciprocal cannot enter the weights.
        let u = if dx > 0.0 { (p[0] - aabb_min[0]) / dx } else { 0.5 };
        let v = if dy > 0.0 { (p[1] - aabb_min[1]) / dy } else { 0.5 };
        let w = if dz > 0.0 { (p[2] - aabb_min[2]) / dz } else { 0.5 };
        let wx = [1.0 - u, u];
        let wy = [1.0 - v, v];
        let wz = [1.0 - w, w];

        let mut q = [0.0, 0.0, 0.0];
        let mut ix = 0usize;
        while ix < 2 {
            let mut iy = 0usize;
            while iy < 2 {
                let mut iz = 0usize;
                while iz < 2 {
                    let weight = wx[ix] * wy[iy] * wz[iz];
                    q = add(q, scale(control_points_2x2x2[ix][iy][iz], weight));
                    iz += 1;
                }
                iy += 1;
            }
            ix += 1;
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
