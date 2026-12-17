use blaze_cad_field::Scratch;
use blaze_math::Vec3;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_units::Length;

use crate::{
    CHEST_BEACON_DEFAULT, COBRA_BUCKLE_DEFAULT, COLLAR_CLASP_DEFAULT, Curve2D, Fabric, GarmentIntegrityFinding,
    GarmentIntegrityOpts, GarmentMesh, GrainPlant, InternalSeamSpec, IpcOpts, JointDef, KneeGatherOpts, LoadedGlb,
    MeshCollider, MorphTarget, PanelKind, PanelSpec, PatternSet, PinSpec, PoseSweepOpts, PoseSweepPlant, RemeshOpts,
    SeamEaseFinding, SeamSpec, SkinnedWeights, SolverOpts, StudioAngle, SubEdge, SurfacePatchSpec, SweepFailureKind,
    SweepMotion, UnifiedCollider, Wrap3D, adaptive_refine_cloth, append_cad_solid_to_garment, barrier_energy,
    barrier_grad, barrier_hess, body_clearance_check, build_chest_beacon_tape, build_cloth_mesh,
    build_cobra_buckle_tape, build_collar_clasp_tape, export_pattern_svg, inspect_garment_ray, measure_cloth_strain,
    measure_cloth_strain_planted, pose_sweep_check, pose_sweep_check_planted, project_ipc_barriers,
    read_glb_panel_metadata, read_glb_skeleton_mesh, relax_compression_zones, render_studio_preview_png,
    seam_ease_check, set_garment_texture_uv_transform, simulate_garment, subdivide_cloth_loop,
    verify_garment_integrity, write_skinned_glb, write_skinned_glb_with_morphs,
};

#[track_caller]
fn must_succeed<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("cloth operation failed: {error:?}"),
    }
}

fn guarded<'a, T: DropWith<Alloc<'a>>>(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> LinearGuard<T, impl FnOnce(T) + 'a> {
    LinearGuard::new(value, move |value| value.drop_with(alloc))
}

fn v1<'a>(alloc: Alloc<'a>, e: SubEdge) -> Result<crate::PanelEdge<'a>, blaze_own::AllocFailure> {
    crate::PanelEdge::new(alloc, &[e])
}

fn cylinder(radius: f64, y_origin: f64, angle_center: f64) -> Wrap3D {
    Wrap3D::VerticalCylinder {
        center_x: 0.0,
        center_z: 0.0,
        y_origin,
        radius_x: radius,
        radius_z: radius,
        taper_x: 0.0,
        taper_z: 0.0,
        u_center: 0.0,
        angle_center,
        arc_radius: radius,
    }
}

fn rect_panel<'a>(
    alloc: Alloc<'a>,
    name: &'static str,
    (layer, fabric_idx, lining_fabric_idx): (u8, usize, Option<usize>),
    [bottom, right, top, left]: [&'static str; 4],
    [hw, h]: [f64; 2],
    [cols, rows]: [u32; 2],
    wrap: Wrap3D,
) -> Result<PanelSpec<'a>, blaze_own::AllocFailure> {
    Ok(PanelSpec {
        name,
        layer,
        fabric_idx,
        lining_fabric_idx,
        bottom: v1(alloc, SubEdge::new(bottom, Curve2D::line([-hw, 0.0], [hw, 0.0]), cols))?,
        right: v1(alloc, SubEdge::new(right, Curve2D::line([hw, 0.0], [hw, h]), rows))?,
        top: v1(alloc, SubEdge::new(top, Curve2D::line([-hw, h], [hw, h]), cols))?,
        left: v1(alloc, SubEdge::new(left, Curve2D::line([-hw, 0.0], [-hw, h]), rows))?,
        wrap,
        flip_normal: matches!(wrap, Wrap3D::VerticalCylinder { .. }),
        ..
    })
}

#[test]
fn pattern_and_garment_release_partial_columns_on_every_failure() {
    use blaze_own::{AllocFailure, Erased, testing::{every_failure, heap}};

    let events = must_succeed(every_failure(&heap().alloc(), |allocator| -> Result<(), AllocFailure> {
        let erased = Erased::new(allocator);
        let alloc = erased.handle();
        let mut patterns = PatternSet::new(alloc);
        patterns.push_fabric(Fabric::COTTON_CANVAS)?;
        patterns.push_panel(rect_panel(
            alloc, "front", (0, 0, None), ["b", "r", "t", "l"],
            [0.05, 0.10], [4, 4], cylinder(0.075, 0.0, 0.0),
        )?)?;
        let mut garment = GarmentMesh::new(alloc);
        let uv = blaze_math::Vec2::new(0.0, 0.0);
        for (id, point) in (0u32..).zip([
            Vec3::new(-0.05, 1.4, 0.0), Vec3::new(0.05, 1.4, 0.0),
            Vec3::new(0.0, 1.5, 0.0), Vec3::new(0.0, 1.45, 0.0),
        ]) {
            garment.append_vertex(point, Vec3::ZERO, (uv, uv), [0; 4], None, id)?;
        }
        garment.append_triangle([0, 1, 2], 0, 0, Some(0))?;
        garment.append_triangle([0, 1, 3], 1, 0, Some(1))?;
        garment.append_triangle([0, 1, 2], 2, 1, Some(2))?;
        assert_eq!(crate::cull_occluded_inner_layer(&mut garment, 0, 1.3, -1.0, 0.1, 1.45), 1);
        let columns = garment.get();
        assert_eq!(columns.triangles.as_slice(), &[[0, 1, 3], [0, 1, 2]]);
        assert_eq!(columns.tri_fabric.as_slice(), &[1, 2]);
        assert_eq!(columns.tri_layer.as_slice(), &[0, 1]);
        assert_eq!(columns.tri_panel.as_slice(), &[1, 2]);
        Ok(())
    }));
    assert!(events > 0);
}

/// Build a simple 2-panel cylindrical sleeve tube wrapped around a cylinder collider to verify
/// sewing, seam ease check, topological welding, continuum membrane + bending stability,
/// determinism, studio preview PNG, and GLB round-trip!
fn make_test_tube_pattern<'a>(alloc: Alloc<'a>, mismatch_ease: bool) -> PatternSet<'a> {
    let mut ps = PatternSet::new(alloc);
    must_succeed(ps.push_fabric(Fabric::COTTON_CANVAS));
    must_succeed(ps.push_fabric(Fabric::BALLISTIC_CORDURA));

    let back_width = if mismatch_ease { 0.36 } else { 0.2356 };
    for (name, width, edges, angle) in [
        ("front", 0.2356, ["hem_f", "side_r", "top_f", "side_l"], 0.0),
        ("back", back_width, ["hem_b", "side_l", "top_b", "side_r"], core::f64::consts::PI),
    ] {
        must_succeed(ps.push_panel(must_succeed(rect_panel(
            alloc, name, (0, 0, Some(1)), edges,
            [width * 0.5, 0.30], [8, 10], cylinder(0.075, 0.0, angle),
        ))));
    }

    // Sew left and right side seams (and check ease on top/side seams).
    let mut s_r = SeamSpec::flat("seam_r", "front", "side_r", "back", "side_r");
    s_r.max_ease = 0.05;
    let mut s_l = SeamSpec::flat("seam_l", "front", "side_l", "back", "side_l");
    s_l.max_ease = 0.05;
    must_succeed(ps.push_seam(s_r));
    must_succeed(ps.push_seam(s_l));

    if mismatch_ease {
        let mut bad = SeamSpec::flat("seam_top_bad", "front", "top_f", "back", "top_b");
        bad.max_ease = 0.10;
        must_succeed(ps.push_seam(bad));
    }

    must_succeed(ps.push_pin(PinSpec { panel: "front", edge: "top_f", stiffness: 0.9, sewing_only: false }));
    must_succeed(ps.push_pin(PinSpec { panel: "back", edge: "top_b", stiffness: 0.9, sewing_only: false }));
    must_succeed(ps.push_patch(SurfacePatchSpec {
        name: "test_pocket",
        panel: "front",
        s_min: 0.25,
        s_max: 0.75,
        t_min: 0.30,
        t_max: 0.70,
        depth: Length::mm(10.0),
        crown: Length::mm(3.0),
        edge_bevel: 0.2,
        flap_fraction: 0.30,
        bottom_chamfer: 0.15,
        fabric_idx: 0,
        flap_fabric_idx: Some(1),
        box_pleat: true,
    }));
    ps
}

fn make_cylinder_mesh<'a>(radius: f64, y0: f64, y1: f64, alloc: Alloc<'a>) -> (crate::Scratch<'a, Vec3>, crate::Scratch<'a, [u32; 3]>) {
    let segs = 24u32;
    let rings = 12u32;
    let mut pos = crate::Scratch::new(alloc);
    let mut tris = crate::Scratch::new(alloc);
    for j in 0..=rings {
        let y = y0 + (y1 - y0) * f64::from(j) / f64::from(rings);
        for i in 0..segs {
            let a = f64::from(i) * core::f64::consts::TAU / f64::from(segs);
            must_succeed(crate::push(&mut pos, Vec3::new(radius * blaze_math::sin(a), y, -radius * blaze_math::cos(a))));
        }
    }
    for j in 0..rings {
        for i in 0..segs {
            let i1 = (i + 1) % segs;
            let v00 = j * segs + i;
            let v10 = j * segs + i1;
            let v01 = (j + 1) * segs + i;
            let v11 = (j + 1) * segs + i1;
            must_succeed(crate::push(&mut tris, [v00, v11, v10]));
            must_succeed(crate::push(&mut tris, [v00, v01, v11]));
        }
    }
    (pos, tris)
}

#[test]
fn seam_ease_check_catches_mismatch() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let good = make_test_tube_pattern(alloc, false);
    assert_eq!(seam_ease_check(&good), Ok(()));

    let bad = make_test_tube_pattern(alloc, true);
    let res = seam_ease_check(&bad);
    assert!(matches!(res, Err(SeamEaseFinding::ExcessiveEase { seam: "seam_top_bad", .. })), "got {res:?}");
}

#[test]
fn simulate_weld_clearance_determinism_glb_and_preview() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    let patterns = make_test_tube_pattern(alloc, false);
    assert_eq!(seam_ease_check(&patterns), Ok(()));

    let svg = must_succeed(export_pattern_svg(&patterns, alloc));
    let svg_str = must_succeed(core::str::from_utf8(&svg));
    assert!(svg_str.contains("<svg") && svg_str.contains("front") && svg_str.contains("back"));

    let (cyl_p, cyl_t) = make_cylinder_mesh(0.062, -0.05, 0.35, alloc);
    let cyl_col = must_succeed(MeshCollider::build(cyl_p.as_slice(), cyl_t.as_slice(), false, alloc));
    let meshes = [&cyl_col];
    let offsets = [0.001];
    let unified = UnifiedCollider { meshes: &meshes, cad_tapes: &[], mesh_offsets: &offsets };

    let opts = SolverOpts { sewing_frames: 20, settle_frames: 25, substeps: 3, iterations: 3, .. };

    // Run twice to prove bit-for-bit determinism!
    let mut mesh1 = must_succeed(build_cloth_mesh(&patterns, Some(0), alloc));
    let mut cad_scratch = Scratch::new(alloc);
    let rep1 = must_succeed(simulate_garment(&mut mesh1, &patterns, &unified, opts, alloc, &mut cad_scratch));

    let mut mesh2 = must_succeed(build_cloth_mesh(&patterns, Some(0), alloc));
    let rep2 = must_succeed(simulate_garment(&mut mesh2, &patterns, &unified, opts, alloc, &mut cad_scratch));

    assert_eq!(rep1, rep2, "simulation must be bit-for-bit deterministic");
    assert!(rep1.welded_pairs >= 20, "expected welded seam pairs, got {}", rep1.welded_pairs);
    assert!(rep1.max_pre_weld_gap.as_mm() < 8.0, "seams should pull close before welding: {:?}", rep1.max_pre_weld_gap);
    for i in 0..mesh1.get().pos.len() {
        assert_eq!(mesh1.get().pos[i].x.to_bits(), mesh2.get().pos[i].x.to_bits());
        assert_eq!(mesh1.get().pos[i].y.to_bits(), mesh2.get().pos[i].y.to_bits());
        assert_eq!(mesh1.get().pos[i].z.to_bits(), mesh2.get().pos[i].z.to_bits());
    }

    // Post-drape tailoring + rim solidify + 3D pocket.
    let mut garment = GarmentMesh::new(alloc);
    must_succeed(garment.append_draped_layer(&mesh1, &patterns, 2, alloc));
    garment.recompute_smooth_normals();

    // Verify zero body penetration against raw cylinder!
    let clear = body_clearance_check(&garment, &cyl_col, Length::mm(-0.5));
    assert!(clear.is_ok(), "garment penetrated body collider: {clear:?}");

    // Export deterministic GLB and read it back via our own sans-IO reader!
    let glb1 = guarded(must_succeed(write_skinned_glb(&garment, &patterns.get().fabrics, &[], &[], &[], alloc, alloc)), alloc);
    let glb2 = must_succeed(write_skinned_glb(&garment, &patterns.get().fabrics, &[], &[], &[], alloc, alloc));
    let identical = glb1.as_slice() == glb2.as_slice();
    glb2.drop_with(alloc);
    assert!(identical, "GLB export must be byte-identical");

    let parsed = must_succeed(read_glb_skeleton_mesh(&glb1, Some(0), alloc, alloc));
    assert!(parsed.get().positions.len() >= garment.get().positions.len());
    assert_eq!(parsed.get().triangles.len(), garment.get().triangles.len());

    // Render deterministic studio preview PNG via blaze-cad-picture!
    let png_bytes = must_succeed(render_studio_preview_png(
        cyl_p.as_slice(),
        cyl_t.as_slice(),
        &[],
        &[],
        &garment,
        &patterns.get().fabrics,
        StudioAngle::FrontFull,
        160,
        240,
        alloc,
        alloc,
    ));
    assert!(png_bytes.starts_with(b"\x89PNG\r\n\x1a\n"));
}

#[test]
fn c_ipc_barrier_math_and_vt_repulsion() {
    let d_hat = 0.004;
    // Barrier energy, gradient, Hessian sanity + C2 smoothness at d_hat.
    assert_eq!(barrier_energy(d_hat, d_hat), 0.0);
    assert_eq!(barrier_energy(d_hat * 2.0, d_hat), 0.0);
    assert!(barrier_energy(0.001, d_hat) > barrier_energy(0.002, d_hat));
    assert!(barrier_grad(0.001, d_hat) < 0.0);
    assert!(barrier_hess(0.001, d_hat) > 0.0);

    // Two parallel cloth sheets separated by 1.2 mm (< d_hat = 4.0 mm) must repel apart!
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut ps = PatternSet::new(alloc);
    must_succeed(ps.push_fabric(Fabric::COTTON_CANVAS));
    for (name, z_off) in [("sheet_a", 0.0), ("sheet_b", 0.0012)] {
        let wrap = Wrap3D::Planar {
            origin: Vec3::new(0.0, 0.0, z_off),
            u_axis: Vec3::new(1.0, 0.0, 0.0),
            v_axis: Vec3::new(0.0, 1.0, 0.0),
        };
        must_succeed(ps.push_panel(must_succeed(rect_panel(alloc, name, (0, 0, None), ["b", "r", "t", "l"], [0.05, 0.10], [4, 4], wrap))));
    }
    let mut mesh = must_succeed(build_cloth_mesh(&ps, Some(0), alloc));
    let mut prev = crate::Scratch::new(alloc);
    for &p in mesh.get().pos.iter() {
        must_succeed(crate::push(&mut prev, p));
    }
    let stats = must_succeed(project_ipc_barriers(&mut mesh, prev.as_slice(), IpcOpts { d_hat: Length::mm(4.0), .. }, alloc));
    assert!(stats.vt_contacts > 0, "expected active VT barrier contacts, got {stats:?}");
    let z_a = mesh.get().pos[0].z;
    let z_b = mesh.get().pos[blaze_int::idx(mesh.get().panels[1].vert_start)].z;
    assert!((z_b - z_a).abs() > 0.0012, "sheets should separate under C-IPC barrier: z_a={z_a}, z_b={z_b}");
}

#[test]
fn adaptive_remesh_and_internal_seam_and_cad_gear_and_morph_glb() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    // 1. Pattern with a hanging flap attached via InternalSeamSpec + adaptive remeshing.
    let mut ps = make_test_tube_pattern(alloc, false);
    must_succeed(ps.push_panel(must_succeed(rect_panel(
        alloc, "flap", (0, 1, None), ["fb", "fr", "ft", "fl"],
        [0.04, 0.05], [4, 2], cylinder(0.082, 0.14, 0.0),
    ))));
    must_succeed(ps.push_internal_seam(InternalSeamSpec {
        name: "flap_attach",
        sub_panel: "flap",
        sub_edge: "ft",
        host_panel: "front",
        host_s0: 0.30,
        host_t0: 0.65,
        host_s1: 0.70,
        host_t1: 0.65,
        reversed: false,
        normal_offset: Length::mm(2.0),
        fold_angle_rad: 0.0,
        topstitch_depth: Length::mm(0.8),
    }));

    let mut mesh = must_succeed(build_cloth_mesh(&ps, Some(0), alloc));
    assert_eq!(mesh.get().internal_stitches.len(), 5);

    // Induce a sharp bend in the front panel and verify ARCSim adaptive refinement splits & flips!
    for i in 0..mesh.get().pos.len() {
        if mesh.get().vert_panel[i] == 0 && mesh.get().panel_st[i].y > 0.45 && mesh.get().panel_st[i].y < 0.55 {
            mesh.columns_mut().pos[i].z -= 0.014;
        }
    }
    let rem_rep = must_succeed(adaptive_refine_cloth(&mut mesh, &ps, RemeshOpts { max_splits: 32, .. }, alloc));
    assert!(rem_rep.edges_split > 0, "expected adaptive splits on creased cloth: {rem_rep:?}");
    assert!(rem_rep.new_verts > 0 && rem_rep.new_tris > 0);
    // Verify EVERY refined triangle preserves its panel's exact 2D winding sign (zero inverted tris!).
    for (ti, &[a, b, c]) in mesh.get().triangles.iter().enumerate() {
        let ua = mesh.get().rest_uv_m[blaze_int::idx(a)];
        let ub = mesh.get().rest_uv_m[blaze_int::idx(b)];
        let uc = mesh.get().rest_uv_m[blaze_int::idx(c)];
        let det = (ub - ua).cross(uc - ua);
        let expect_neg = mesh.get().panels[usize::from(mesh.get().tri_panel[ti])].flip_normal;
        if expect_neg {
            assert!(det < -1e-10, "inverted refined tri {ti} on flipped panel: det={det}");
        } else {
            assert!(det > 1e-10, "inverted refined tri {ti} on normal panel: det={det}");
        }
    }

    // 2. Direct blaze-cad-field tactical hardware -> GarmentMesh + COLOR_0 curvature baking.
    let mut garment = GarmentMesh::new(alloc);
    must_succeed(garment.append_draped_layer(&mesh, &ps, 2, alloc));
    let buckle = must_succeed(build_cobra_buckle_tape(
        COBRA_BUCKLE_DEFAULT[0],
        COBRA_BUCKLE_DEFAULT[1],
        COBRA_BUCKLE_DEFAULT[2],
        alloc,
        alloc,
    ));
    let beacon = must_succeed(build_chest_beacon_tape(
        CHEST_BEACON_DEFAULT[0],
        CHEST_BEACON_DEFAULT[1],
        CHEST_BEACON_DEFAULT[2],
        alloc,
        alloc,
    ));
    let clasp = must_succeed(build_collar_clasp_tape(
        COLLAR_CLASP_DEFAULT[0],
        COLLAR_CLASP_DEFAULT[1],
        COLLAR_CLASP_DEFAULT[2],
        alloc,
        alloc,
    ));

    let mut added_tris = 0u32;
    for (tape, y) in [(&buckle, 0.10), (&beacon, 0.20), (&clasp, 0.28)] {
        added_tris += must_succeed(append_cad_solid_to_garment(
            tape,
            1,
            Vec3::new(0.0, y, -0.09),
            Vec3::new(1.0, 0.0, 0.0),
            Vec3::new(0.0, 1.0, 0.0),
            Vec3::new(0.0, 0.0, -1.0),
            Vec3::new(0.0, y, -0.08),
            Length::mm(1.2),
            &mut garment,
            alloc,
        ));
    }
    assert!(added_tris > 100, "expected manifold CAD gear triangles, got {added_tris}");
    assert_eq!(garment.get().colors.len(), garment.get().positions.len());

    garment.recompute_smooth_normals();
    must_succeed(garment.bake_curvature_wear_and_ao(alloc));

    // 3. glTF 2.0 export with COLOR_0 + dual PSD morph targets (deterministic round-trip!).
    let mut d_rifle = crate::Scratch::new(alloc);
    let mut d_crouch = crate::Scratch::new(alloc);
    for i in 0..garment.get().positions.len() {
        must_succeed(crate::push(&mut d_rifle, Vec3::new(0.001, f64::from(must_succeed(u8::try_from(i % 3))) * 0.0005, 0.0)));
        must_succeed(crate::push(&mut d_crouch, Vec3::new(0.0, -0.001, 0.0005)));
    }
    let morphs = [
        MorphTarget { name: "rifle_aim", position_deltas: d_rifle.as_slice() },
        MorphTarget { name: "crouch", position_deltas: d_crouch.as_slice() },
    ];
    let glb1 = must_succeed(write_skinned_glb_with_morphs(&garment, &ps.get().fabrics, &[], &[], &[], &morphs, alloc, alloc));
    let glb2 = must_succeed(write_skinned_glb_with_morphs(&garment, &ps.get().fabrics, &[], &[], &[], &morphs, alloc, alloc));
    assert_eq!(glb1.as_slice(), glb2.as_slice(), "morph GLB export must be byte-identical");
    // Verify JSON chunk advertises COLOR_0, targets, and targetNames!
    let json_len = blaze_int::idx(u32::from_le_bytes([glb1[12], glb1[13], glb1[14], glb1[15]]));
    let json_str = must_succeed(core::str::from_utf8(&glb1[20..20 + json_len]));
    assert!(json_str.contains("\"COLOR_0\""), "missing COLOR_0 in GLB JSON");
    assert!(json_str.contains("\"targets\""), "missing morph targets in GLB JSON");
    assert!(json_str.contains("\"rifle_aim\"") && json_str.contains("\"crouch\""), "missing targetNames");
}

#[test]
fn garment_integrity_passes_subdivided_seams_and_catches_planted_tears_and_spikes() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    let patterns = make_test_tube_pattern(alloc, false);
    let (cyl_p, cyl_t) = make_cylinder_mesh(0.062, -0.05, 0.35, alloc);
    let cyl_col = must_succeed(MeshCollider::build(cyl_p.as_slice(), cyl_t.as_slice(), false, alloc));
    let meshes = [&cyl_col];
    let offsets = [0.001];
    let unified = UnifiedCollider { meshes: &meshes, cad_tapes: &[], mesh_offsets: &offsets };
    let opts = SolverOpts { sewing_frames: 18, settle_frames: 20, substeps: 3, iterations: 3, .. };

    let mut cloth = must_succeed(build_cloth_mesh(&patterns, Some(0), alloc));
    let mut cad_scratch = Scratch::new(alloc);
    must_succeed(simulate_garment(&mut cloth, &patterns, &unified, opts, alloc, &mut cad_scratch));

    let mut garment = GarmentMesh::new(alloc);
    must_succeed(garment.append_draped_layer(&cloth, &patterns, 1, alloc));
    let mut subdiv = must_succeed(subdivide_cloth_loop(&garment, 2, 0.72, alloc, alloc));

    // 1. Subdivided UV-split welded garment MUST pass with 0.000 mm seam crack!
    let rep = must_succeed(verify_garment_integrity(&subdiv, None, &[], GarmentIntegrityOpts::default()));
    assert!(rep.welded_seam_pairs_checked > 0, "expected checked welded seam pairs");
    assert!(rep.max_seam_crack_mm < 1e-6, "expected bit-exact 0.000 mm seam crack, got {}", rep.max_seam_crack_mm);

    // 2. Plant a 1.5 mm seam tear -> MUST FAIL with SeamSplitCrack!
    let Some(twin) = (0..subdiv.get().positions.len())
        .find(|&i| blaze_int::idx(subdiv.weld_of(must_succeed(u32::try_from(i)))) != i)
    else {
        panic!("missing welded seam twin");
    };
    let orig_p = subdiv.get().positions[twin];
    subdiv.columns_mut().positions[twin] = orig_p + Vec3::new(0.0015, 0.0, 0.0);
    let err_crack = verify_garment_integrity(&subdiv, None, &[], GarmentIntegrityOpts::default());
    assert!(matches!(err_crack, Err(GarmentIntegrityFinding::SeamSplitCrack { .. })), "expected SeamSplitCrack, got {err_crack:?}");
    subdiv.columns_mut().positions[twin] = orig_p;

    // 3. Plant a 2.0 mm morph-target seam split -> MUST FAIL with SeamMorphSplit!
    let mut bad_deltas = crate::Scratch::new(alloc);
    for _ in 0..subdiv.get().positions.len() {
        must_succeed(crate::push(&mut bad_deltas, Vec3::ZERO));
    }
    bad_deltas.as_mut_slice()[twin] = Vec3::new(0.0, 0.002, 0.0);
    let err_morph = verify_garment_integrity(&subdiv, None, &[bad_deltas.as_slice()], GarmentIntegrityOpts::default());
    assert!(matches!(err_morph, Err(GarmentIntegrityFinding::SeamMorphSplit { .. })), "expected SeamMorphSplit, got {err_morph:?}");

    // 4. Plant a 140 mm stray vertex spike -> MUST FAIL with MeshSpikeDetected!
    let root = blaze_int::idx(subdiv.weld_of(must_succeed(u32::try_from(twin))));
    subdiv.columns_mut().positions[root] = subdiv.get().positions[root] + Vec3::new(0.0, -0.14, 0.0);
    subdiv.columns_mut().positions[twin] = subdiv.get().positions[root];
    let err_spike = verify_garment_integrity(&subdiv, None, &[], GarmentIntegrityOpts::default());
    assert!(matches!(err_spike, Err(GarmentIntegrityFinding::MeshSpikeDetected { .. })), "expected MeshSpikeDetected, got {err_spike:?}");
}

fn spine_weights(count: usize, alloc: Alloc<'_>) -> crate::skin::SkinColumns {
    let mut joints_0 = crate::Scratch::new(alloc);
    let mut weights_0 = crate::Scratch::new(alloc);
    for _ in 0..count {
        must_succeed(crate::push(&mut joints_0, [1, 0, 0, 0]));
        must_succeed(crate::push(&mut weights_0, [1.0, 0.0, 0.0, 0.0]));
    }
    crate::skin::SkinColumns { joints_0: joints_0.into_vec(), weights_0: weights_0.into_vec() }
}

/// Build a synthetic rigged mannequin GLB with standard MetaHuman joint names and exact bind-pose
/// inverseBindMatrices so pose-sweep tests exercise real articulated LBS transforms.
fn make_rigged_test_mannequin<'a>(radius: f64, y0: f64, y1: f64, alloc: Alloc<'a>) -> LoadedGlb<'a> {
    let (positions, triangles) = make_cylinder_mesh(radius, y0, y1, alloc);

    let joint_specs: [(&str, Option<u32>, [f64; 3]); 12] = [
        ("pelvis", None, [0.0, 0.0, 0.0]),
        ("spine_01", Some(0), [0.0, 0.10, 0.0]),
        ("spine_02", Some(1), [0.0, 0.10, 0.0]),
        ("clavicle_l", Some(2), [-0.04, 0.08, 0.0]),
        ("upperarm_l", Some(3), [-0.10, 0.0, 0.0]),
        ("lowerarm_l", Some(4), [-0.22, 0.0, 0.0]),
        ("clavicle_r", Some(2), [0.04, 0.08, 0.0]),
        ("upperarm_r", Some(6), [0.10, 0.0, 0.0]),
        ("lowerarm_r", Some(7), [0.22, 0.0, 0.0]),
        ("thigh_l", Some(0), [-0.08, -0.04, 0.0]),
        ("calf_l", Some(9), [0.0, -0.35, 0.0]),
        ("foot_l", Some(10), [0.0, -0.35, 0.0]),
    ];

    let mut world_pos = [[0.0f64; 3]; 12];
    let mut joints = crate::Scratch::new(alloc);
    for (idx, &(jname, parent, trans)) in joint_specs.iter().enumerate() {
        let wp = match parent {
            Some(p) => {
                let pp = world_pos[blaze_int::idx(p)];
                [pp[0] + trans[0], pp[1] + trans[1], pp[2] + trans[2]]
            }
            None => trans,
        };
        world_pos[idx] = wp;
        let mut name = crate::Scratch::new(alloc);
        for &b in jname.as_bytes() {
            must_succeed(crate::push(&mut name, b));
        }
        let ibm = [
            1.0, 0.0, 0.0, 0.0,
            0.0, 1.0, 0.0, 0.0,
            0.0, 0.0, 1.0, 0.0,
            -crate::narrow_f32(wp[0]), -crate::narrow_f32(wp[1]), -crate::narrow_f32(wp[2]), 1.0,
        ];
        must_succeed(crate::push(&mut joints, JointDef {
            name: crate::owned(name.into_vec(), alloc),
            parent,
            translation: trans,
            rotation: [0.0, 0.0, 0.0, 1.0],
            scale: [1.0, 1.0, 1.0],
            inverse_bind: ibm,
        }));
    }

    // Bind all torso cylinder vertices to `spine_01` (index 1) so Sitting/Crouching/DeepSquat
    // articulate the mannequin cleanly without tearing the synthetic cylinder.
    let crate::skin::SkinColumns { joints_0, weights_0 } = spine_weights(positions.len(), alloc);

    LoadedGlb(crate::owned(crate::gltf_io::GlbColumns {
        positions: positions.into_vec(),
        triangles: triangles.into_vec(),
        joints_0,
        weights_0,
        joints: joints.into_vec(),
    }, alloc))
}

/// Build a 2-layer front garment (layer 0 inner undershirt + layer 2 outer jacket + chest pocket).
fn make_layered_front_garment<'a>(alloc: Alloc<'a>) -> (PatternSet<'a>, GarmentMesh<'a>) {
    let mut ps = PatternSet::new(alloc);
    must_succeed(ps.push_fabric(Fabric::COTTON_CANVAS)); // 0: mat_jacket
    must_succeed(ps.push_fabric(Fabric::BALLISTIC_CORDURA)); // 1: mat_cordura
    must_succeed(ps.push_fabric(Fabric::RIB_JERSEY)); // 2: mat_undershirt

    // The jacket sits 10 mm outside the undershirt.
    for (name, material, edges, radius) in [
        ("undershirt_front", (0, 2, None), ["u_b", "u_r", "u_t", "u_l"], 0.072),
        ("jacket_front", (2, 0, Some(1)), ["j_b", "j_r", "j_t", "j_l"], 0.082),
    ] {
        must_succeed(ps.push_panel(must_succeed(rect_panel(alloc, name, material, edges, [0.06, 0.28], [8, 8], cylinder(radius, 0.02, 0.0)))));
    }

    // Attached chest cargo pocket on `jacket_front` (upper half: t in [0.40, 0.78])
    must_succeed(ps.push_patch(SurfacePatchSpec {
        name: "chest_cargo_pocket",
        panel: "jacket_front",
        s_min: 0.25,
        s_max: 0.75,
        t_min: 0.40,
        t_max: 0.78,
        depth: Length::mm(8.0),
        crown: Length::mm(1.5),
        edge_bevel: 0.15,
        flap_fraction: 0.0,
        bottom_chamfer: 0.0,
        fabric_idx: 1,
        flap_fabric_idx: None,
        box_pleat: false,
    }));

    let cloth_inner = must_succeed(build_cloth_mesh(&ps, Some(0), alloc));
    let cloth_outer = must_succeed(build_cloth_mesh(&ps, Some(2), alloc));

    let mut garment = GarmentMesh::new(alloc);
    must_succeed(garment.append_draped_layer(&cloth_inner, &ps, 0, alloc));
    must_succeed(garment.append_draped_layer(&cloth_outer, &ps, 0, alloc));
    garment.recompute_smooth_normals();
    (ps, garment)
}

#[test]
fn cloth_readers_reject_incompatible_asset_inside_glb_v2() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let (ps, garment) = make_layered_front_garment(alloc);
    let mut glb = guarded(must_succeed(write_skinned_glb(&garment, &ps.get().fabrics, &[], &[], &[], alloc, alloc)), alloc);
    let version = b"\"version\":\"2.0\"";
    let Some(start) = glb.windows(version.len()).position(|s| s == version) else {
        panic!("missing GLB asset version");
    };
    glb[start + version.len() - 4] = b'1';
    assert!(matches!(read_glb_skeleton_mesh(&glb, None, alloc, alloc), Err(crate::GltfIoError::BadHeader)));
    let metadata = read_glb_panel_metadata(&glb, alloc, alloc).map(|map| map.drop_with(alloc));
    assert!(matches!(metadata, Err(crate::GltfIoError::BadHeader)));
}

#[test]
fn glb_attachment_winding_follows_both_panel_orientations() {
    use crate::{HardwareKind, HardwareMount};

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let (mut ps, _) = make_layered_front_garment(alloc);
    ps.panels_mut()[1].wrap = Wrap3D::Planar {
        origin: Vec3::ZERO,
        u_axis: Vec3::new(1.0, 0.0, 0.0),
        v_axis: Vec3::new(0.0, 1.0, 0.0),
    };
    for (name, kind) in [
        ("snap", HardwareKind::SnapButton { radius: Length::mm(5.0), height: Length::mm(2.0) }),
        ("buckle", HardwareKind::Buckle {
            width: Length::mm(20.0), height: Length::mm(10.0), thickness: Length::mm(3.0),
        }),
    ] {
        must_succeed(ps.push_hardware(HardwareMount {
            name, panel: "jacket_front", s: 0.5, t: 0.2, normal_offset: Length::mm(1.0), kind, fabric_idx: 0,
        }));
    }
    for flip in [false, true] {
        ps.panels_mut()[1].flip_normal = flip;
        let cloth = must_succeed(build_cloth_mesh(&ps, Some(2), alloc));
        let mut garment = GarmentMesh::new(alloc);
        must_succeed(garment.append_draped_layer(&cloth, &ps, 0, alloc));
        let glb = guarded(must_succeed(write_skinned_glb(&garment, &ps.get().fabrics, &[], &[], &[], alloc, alloc)), alloc);
        let mesh = must_succeed(read_glb_skeleton_mesh(&glb, Some(0), alloc, alloc));
        let panels = guarded(must_succeed(read_glb_panel_metadata(&glb, alloc, alloc)), alloc);
        let mut walls = 0;
        let mut hardware = 0;
        for (i, &[a, b, c]) in mesh.get().triangles.iter().enumerate() {
            let p = mesh.get().positions[blaze_int::idx(a)];
            let face = (mesh.get().positions[blaze_int::idx(b)] - p).cross(mesh.get().positions[blaze_int::idx(c)] - p);
            let Some(panel) = panels.panel_for_triangle(i) else {
                panic!("missing panel for triangle {i}");
            };
            if panel.kind == PanelKind::Hardware {
                hardware += 1;
                for v in [a, b, c] {
                    assert!(face.dot(garment.get().normals[blaze_int::idx(v)]) > 0.0);
                }
            } else if panel.kind == PanelKind::SurfacePatch && face.z == 0.0 {
                walls += 1;
                // Pocket centre is on the inside of each vertical wall.
                assert!(face.dot(p - Vec3::new(0.0, 0.16, 0.0)) > 0.0);
            }
        }
        assert!(walls > 0 && hardware > 0);
    }
}

#[test]
fn pose_sweep_flags_first_lining_breakthrough_and_pocket_pull_away_and_catches_plants() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    let body = make_rigged_test_mannequin(0.060, 0.0, 0.32, alloc);
    let (_ps, garment) = make_layered_front_garment(alloc);

    let weights = SkinnedWeights(crate::owned(spine_weights(garment.get().positions.len(), alloc), alloc));

    let panel_id = |name: &str| match garment.get().panels.iter().find(|p| p.name == name) {
        Some(panel) => panel.id,
        None => panic!("missing panel {name}"),
    };
    let inner_pid = panel_id("undershirt_front");
    let outer_pid = panel_id("jacket_front");
    let pocket_pid = panel_id("chest_cargo_pocket");

    // 1. Clean layered garment MUST pass all 5 articulated motions!
    let motions = [
        SweepMotion::Sitting,
        SweepMotion::Reaching,
        SweepMotion::Walking,
        SweepMotion::Crouching,
        SweepMotion::DeepSquat,
    ];
    let sweep = |motions: &[SweepMotion], deltas: &[(&[Vec3], f64)]| {
        guarded(must_succeed(pose_sweep_check(
            &garment, &weights, &body, deltas,
            PoseSweepOpts { motions, frames_per_motion: 8, alloc, scratch: alloc, .. },
        )), alloc)
    };
    let planted = |motion: SweepMotion, deltas: &[Vec3], plant: PoseSweepPlant| {
        let report = must_succeed(pose_sweep_check_planted(
            &garment, &weights, &body, &[(deltas, 1.0)],
            PoseSweepOpts { motions: &[motion], frames_per_motion: 8, alloc, scratch: alloc, .. },
            plant,
        ));
        let passed = report.passed;
        report.drop_with(alloc);
        passed
    };
    let clean = sweep(&motions, &[]);
    assert!(clean.passed, "clean garment failed sweep: {:?}", clean.first_failure);
    assert!(clean.first_failure.is_none());
    assert_eq!(clean.summaries.len(), 5);
    assert!(clean.summaries.iter().all(|s| s.passed && s.frames_checked == 8));

    // Helper: mark vertices owned by a given panel ID.
    let mut is_inner_vert = crate::Scratch::new(alloc);
    let mut is_pocket_vert = crate::Scratch::new(alloc);
    for _ in 0..garment.get().positions.len() {
        must_succeed(crate::push(&mut is_inner_vert, false));
        must_succeed(crate::push(&mut is_pocket_vert, false));
    }
    for (ti, &[a, b, c]) in garment.get().triangles.iter().enumerate() {
        if garment.get().tri_panel[ti] == inner_pid {
            for v in [blaze_int::idx(a), blaze_int::idx(b), blaze_int::idx(c)] {
                is_inner_vert.as_mut_slice()[v] = true;
            }
        }
        if garment.get().tri_panel[ti] == pocket_pid {
            for v in [blaze_int::idx(a), blaze_int::idx(b), blaze_int::idx(c)] {
                is_pocket_vert.as_mut_slice()[v] = true;
            }
        }
    }

    let panel_deltas = |mask: &[bool], dz: f64| {
        let mut deltas = crate::Scratch::new(alloc);
        for &on_panel in mask {
            let d = if on_panel { Vec3::new(0.0, 0.0, dz) } else { Vec3::ZERO };
            must_succeed(crate::push(&mut deltas, d));
        }
        deltas
    };

    // 2. Planted lining breakthrough: inner undershirt pushes outward -Z by 24 mm * phase
    //    (10 mm gap -> frame 3 = 9.0 mm still inside, frame 4 = 12.0 mm -> +2.0 mm breakthrough!).
    let bt_deltas = panel_deltas(is_inner_vert.as_slice(), -0.024);
    let rep_bt = sweep(&[SweepMotion::Sitting], &[(bt_deltas.as_slice(), 1.0)]);
    assert!(!rep_bt.passed, "expected LayerBreakthrough failure");
    let Some(hit_bt) = rep_bt.first_failure else { panic!("first breakthrough hit") };
    assert_eq!(hit_bt.motion, SweepMotion::Sitting);
    assert_eq!(hit_bt.frame, 4, "expected exact first failing frame 4, got {hit_bt:?}");
    match hit_bt.kind {
        SweepFailureKind::LayerBreakthrough {
            inner_layer,
            outer_layer,
            inner_panel,
            outer_panel,
            breakthrough,
            ..
        } => {
            assert_eq!(inner_layer, 0);
            assert_eq!(outer_layer, 2);
            assert_eq!(inner_panel, inner_pid);
            assert_eq!(outer_panel, outer_pid);
            assert!(breakthrough.as_mm() > 0.5, "breakthrough={:?}", breakthrough);
        }
        SweepFailureKind::BodyPenetration { .. } | SweepFailureKind::PocketPullAway { .. } => {
            panic!("expected LayerBreakthrough, got {:?}", hit_bt.kind);
        }
    }
    // Plant control: IgnoreLayerBreakthrough MUST miss this planted breakthrough!
    let planted_bt = planted(SweepMotion::Sitting, bt_deltas.as_slice(), PoseSweepPlant::IgnoreLayerBreakthrough);
    assert!(planted_bt, "IgnoreLayerBreakthrough control should mask breakthrough");

    // 3. Planted pocket pull-away: pocket pulls outward -Z by 9.6 mm * phase
    //    (max_pocket_pull_away = 2.5 mm -> frame 2 = 2.4 mm clean, frame 3 = 3.6 mm fails!).
    let pk_deltas = panel_deltas(is_pocket_vert.as_slice(), -0.0096);
    let rep_pk = sweep(&[SweepMotion::Reaching], &[(pk_deltas.as_slice(), 1.0)]);
    assert!(!rep_pk.passed, "expected PocketPullAway failure");
    let Some(hit_pk) = rep_pk.first_failure else { panic!("first pocket pull-away hit") };
    assert_eq!(hit_pk.motion, SweepMotion::Reaching);
    assert_eq!(hit_pk.frame, 3, "expected exact first failing frame 3, got {hit_pk:?}");
    match hit_pk.kind {
        SweepFailureKind::PocketPullAway {
            gap,
            rest_gap,
            pocket_panel,
            host_panel,
            ..
        } => {
            assert_eq!(pocket_panel, pocket_pid);
            assert_eq!(host_panel, outer_pid);
            assert!((gap.as_mm() - rest_gap.as_mm()) > 2.5, "gap={gap:?} rest={rest_gap:?}");
        }
        SweepFailureKind::BodyPenetration { .. } | SweepFailureKind::LayerBreakthrough { .. } => {
            panic!("expected PocketPullAway, got {:?}", hit_pk.kind);
        }
    }
    // Plant control: IgnorePocketPullAway MUST miss this planted pull-away!
    let planted_pk = planted(SweepMotion::Reaching, pk_deltas.as_slice(), PoseSweepPlant::IgnorePocketPullAway);
    assert!(planted_pk, "IgnorePocketPullAway control should mask pull-away");

    // 4. Planted body penetration: inner undershirt pushes inward +Z by 28 mm * phase
    //    (12 mm clearance -> frame 3 = 10.5 mm clean, frame 4 = 14.0 mm -> 2.0 mm penetration!).
    let pen_deltas = panel_deltas(is_inner_vert.as_slice(), 0.028);
    let rep_pen = sweep(&[SweepMotion::Crouching], &[(pen_deltas.as_slice(), 1.0)]);
    assert!(!rep_pen.passed, "expected BodyPenetration failure");
    let Some(hit_pen) = rep_pen.first_failure else { panic!("first penetration hit") };
    assert_eq!(hit_pen.motion, SweepMotion::Crouching);
    assert_eq!(hit_pen.frame, 4, "expected exact first failing frame 4, got {hit_pen:?}");
    assert!(matches!(
        hit_pen.kind,
        SweepFailureKind::BodyPenetration { panel_id, .. } if panel_id == inner_pid
    ));
    // Plant control: IgnoreBodyPenetration MUST miss this planted penetration!
    let planted_pen = planted(SweepMotion::Crouching, pen_deltas.as_slice(), PoseSweepPlant::IgnoreBodyPenetration);
    assert!(planted_pen, "IgnoreBodyPenetration control should mask body penetration");
}

#[test]
fn named_panels_ray_click_inspector_and_glb_round_trip() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    let (ps, garment) = make_layered_front_garment(alloc);

    // 1. Click below the pocket (y = 0.08): hits outer `jacket_front` (layer 2) first, then
    //    `undershirt_front` (layer 0) ~10 mm underneath -> no layer inversion.
    let click_clean = guarded(must_succeed(inspect_garment_ray(
        &garment,
        None,
        &ps.get().fabrics,
        Vec3::new(0.0, 0.08, -0.50),
        Vec3::new(0.0, 0.0, 1.0),
        alloc,
    )), alloc);
    let Some(vis) = click_clean.visible else { panic!("visible outer hit") };
    let Some(under) = click_clean.underneath else { panic!("underneath inner hit") };
    assert_eq!(vis.panel_name, "jacket_front");
    assert_eq!(vis.fabric_name, "mat_jacket");
    assert_eq!(vis.kind, PanelKind::PatternPiece);
    assert_eq!(vis.layer, 2);
    assert_eq!(under.panel_name, "undershirt_front");
    assert_eq!(under.fabric_name, "mat_undershirt");
    assert_eq!(under.layer, 0);
    let Some(separation) = click_clean.separation else { panic!("missing separation") };
    let sep_mm = separation.as_mm();
    assert!((sep_mm - 10.0).abs() < 1.0, "expected ~10 mm separation, got {sep_mm}");
    assert!(!click_clean.layer_inversion);
    assert_eq!(click_clean.source_pattern_piece, Some("jacket_front"));

    // 2. Click directly on the chest pocket (y = 0.18): visible is `chest_cargo_pocket`
    //    (`mat_cordura`), underneath is `jacket_front`, and `source_pattern_piece` jumps straight
    //    to the host CAD pattern piece `"jacket_front"`!
    let click_pkt = guarded(must_succeed(inspect_garment_ray(
        &garment,
        None,
        &ps.get().fabrics,
        Vec3::new(0.0, 0.18, -0.50),
        Vec3::new(0.0, 0.0, 1.0),
        alloc,
    )), alloc);
    let Some(vis_p) = click_pkt.visible else { panic!("pocket hit") };
    assert_eq!(vis_p.panel_name, "chest_cargo_pocket");
    assert_eq!(vis_p.kind, PanelKind::SurfacePatch);
    assert_eq!(vis_p.fabric_name, "mat_cordura");
    assert_eq!(vis_p.host_panel, Some("jacket_front"));
    assert_eq!(click_pkt.source_pattern_piece, Some("jacket_front"));

    // 3. Breakthrough / layer-inversion case: pose undershirt 4 mm in front of outer jacket!
    let Some(inner) = garment.get().panels.iter().find(|p| p.name == "undershirt_front") else {
        panic!("missing undershirt front panel");
    };
    let inner_pid = inner.id;
    let mut posed = crate::Scratch::new(alloc);
    for &p in garment.get().positions.iter() {
        must_succeed(crate::push(&mut posed, p));
    }
    let mut moved = crate::Scratch::new(alloc);
    for _ in 0..garment.get().positions.len() {
        must_succeed(crate::push(&mut moved, false));
    }
    for (ti, &[a, b, c]) in garment.get().triangles.iter().enumerate() {
        if garment.get().tri_panel[ti] == inner_pid {
            for v in [blaze_int::idx(a), blaze_int::idx(b), blaze_int::idx(c)] {
                if !moved.as_slice()[v] {
                    moved.as_mut_slice()[v] = true;
                    posed.as_mut_slice()[v].z -= 0.014; // -0.072 -> -0.086 (4 mm in front of -0.082 jacket!)
                }
            }
        }
    }
    let click_inv = guarded(must_succeed(inspect_garment_ray(
        &garment,
        Some(posed.as_slice()),
        &ps.get().fabrics,
        Vec3::new(0.0, 0.08, -0.50),
        Vec3::new(0.0, 0.0, 1.0),
        alloc,
    )), alloc);
    let Some(vis_inv) = click_inv.visible else { panic!("inverted visible hit") };
    let Some(under_inv) = click_inv.underneath else { panic!("inverted underneath hit") };
    assert_eq!(vis_inv.panel_name, "undershirt_front");
    assert_eq!(vis_inv.fabric_name, "mat_undershirt");
    assert_eq!(under_inv.panel_name, "jacket_front");
    assert_eq!(under_inv.fabric_name, "mat_jacket");
    assert!(click_inv.layer_inversion, "expected layer_inversion == true");
    let Some(inv_separation) = click_inv.separation else { panic!("missing inverted separation") };
    let inv_sep_mm = inv_separation.as_mm();
    assert!((inv_sep_mm - 4.0).abs() < 1.0, "expected ~4 mm separation, got {inv_sep_mm}");

    // 4. GLB export + `read_glb_panel_metadata` round-trip verification!
    let glb = must_succeed(write_skinned_glb_with_morphs(&garment, &ps.get().fabrics, &[], &[], &[], &[], alloc, alloc));
    let panel_map = guarded(must_succeed(read_glb_panel_metadata(&glb, alloc, alloc)), alloc);
    assert_eq!(panel_map.panels.len(), garment.get().panels.len());
    assert_eq!(panel_map.tri_panel.len(), garment.get().triangles.len());
    for (orig, loaded) in garment.get().panels.iter().zip(panel_map.panels.iter()) {
        assert_eq!(orig.id, loaded.id);
        assert_eq!(Ok(orig.name), loaded.name_str());
        assert_eq!(orig.kind, loaded.kind);
        assert_eq!(orig.layer, loaded.layer);
        assert_eq!(orig.fabric_idx, loaded.fabric_idx);
        assert_eq!(Ok(orig.host_panel), loaded.host_panel_str());
    }
    for tri_idx in 0..panel_map.tri_panel.len() {
        assert!(panel_map.panel_for_triangle(tri_idx).is_some());
    }
}

#[test]
fn fabric_grain_rest_strain_independent_of_texture_uvs_and_knee_gather() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    // Build a 2-panel knee trouser cylinder (`front_knee` + `back_knee`, radius = 0.070 m, height = 0.32 m).
    let mut ps = PatternSet::new(alloc);
    must_succeed(ps.push_fabric(Fabric::MILITARY_TWILL));
    let half_circ = core::f64::consts::PI * 0.070;
    let h = 0.32;
    for (name, ang) in [("front_knee", 0.0), ("back_knee", core::f64::consts::PI)] {
        must_succeed(ps.push_panel(must_succeed(rect_panel(
            alloc, name, (1, 0, None), ["b", "r", "t", "l"],
            [half_circ * 0.5, h], [8, 12], cylinder(0.070, 0.0, ang),
        ))));
    }
    let cloth = must_succeed(build_cloth_mesh(&ps, Some(1), alloc));
    let mut garment = GarmentMesh::new(alloc);
    must_succeed(garment.append_draped_layer(&cloth, &ps, 0, alloc));
    garment.recompute_smooth_normals();

    // Smoothly bend a knee cylinder by 70° around the knee hinge at y = 0.16 (front = -Z stretches
    // taut over patella, back = +Z compresses behind the knee!).
    let bend_knee = |p: Vec3, rear_bulge_m: f64| -> Vec3 {
        let knee_y = 0.16;
        let band = 0.12;
        let s = ((p.y - knee_y) / band).clamp(-1.0, 1.0);
        // Smooth bend angle: 0 at y >= 0.28, bends calf backward (+Z) below y = 0.16!
        let frac = 0.5 * (1.0 - s);
        let theta = 1.22 * frac * frac;
        let dy = p.y - knee_y;
        // Rotate (dy, z) backward around +X by -theta so front (-Z) arcs longer and back (+Z) compresses!
        let c = blaze_math::cos(theta);
        let sn = blaze_math::sin(theta);
        let mut out = Vec3::new(p.x, knee_y + dy * c + p.z * sn, -dy * sn + p.z * c);
        if rear_bulge_m > 0.0 && p.z > 0.02 {
            let bell = (1.0 - s * s).max(0.0);
            let rear_w = ((p.z - 0.02) / 0.05).clamp(0.0, 1.0);
            out.z += rear_bulge_m * bell * rear_w;
        }
        out
    };

    // Build bent knee body cylinder collider (radius = 0.052 m) and bent trouser positions.
    let (raw_body_p, body_t) = make_cylinder_mesh(0.052, 0.0, 0.32, alloc);
    let mut bent_body_p = crate::Scratch::new(alloc);
    for &p in raw_body_p.as_slice().iter() {
        must_succeed(crate::push(&mut bent_body_p, bend_knee(p, 0.0)));
    }
    let bent_body_col = must_succeed(MeshCollider::build(bent_body_p.as_slice(), body_t.as_slice(), false, alloc));

    let mut bent_pos = crate::Scratch::new(alloc);
    for &p in garment.get().positions.iter() {
        must_succeed(crate::push(&mut bent_pos, bend_knee(p, 0.012)));
    }

    // 1. Measure baseline cloth strain from grain-aligned physical `rest_pos_m`.
    let rep1 = guarded(must_succeed(measure_cloth_strain(&garment, Some(bent_pos.as_slice()), 1.03, 0.95, alloc)), alloc);
    assert!(rep1.taut_count > 0, "expected taut front-of-knee triangles, got {rep1:?}", rep1 = (rep1.taut_count, rep1.max_warp_stretch));
    assert!(rep1.compressed_count > 0, "expected compressed rear-of-knee triangles");
    assert!(rep1.max_warp_stretch > 1.05, "expected taut warp_stretch > 1.05, got {}", rep1.max_warp_stretch);
    assert!(rep1.min_principal_stretch < 0.90, "expected compressed principal_min < 0.90, got {}", rep1.min_principal_stretch);

    let Some(front_sum) = rep1.panels.iter().find(|p| p.panel_name == "front_knee") else {
        panic!("missing front knee strain summary");
    };
    let Some(back_sum) = rep1.panels.iter().find(|p| p.panel_name == "back_knee") else {
        panic!("missing back knee strain summary");
    };
    assert!(front_sum.max_warp_stretch > 1.05, "front of knee must pull taut: {front_sum:?}");
    assert!(back_sum.min_principal_stretch < 0.90, "back of knee must compress: {back_sum:?}");

    // 2. Wildly transform texture UVs (7.5x scale + 37° rotation + offset) and prove
    //    `measure_cloth_strain` is BIT-FOR-BIT IDENTICAL!
    must_succeed(set_garment_texture_uv_transform(
        &mut garment,
        None,
        [7.5, 7.5],
        37.0 * core::f64::consts::PI / 180.0,
        [1.25, -0.75],
    ));
    let rep2 = guarded(must_succeed(measure_cloth_strain(&garment, Some(bent_pos.as_slice()), 1.03, 0.95, alloc)), alloc);
    assert_eq!(rep1.triangles.len(), rep2.triangles.len());
    assert_eq!(rep1.taut_count, rep2.taut_count);
    assert_eq!(rep1.compressed_count, rep2.compressed_count);
    assert_eq!(rep1.max_warp_stretch.to_bits(), rep2.max_warp_stretch.to_bits());
    assert_eq!(rep1.min_principal_stretch.to_bits(), rep2.min_principal_stretch.to_bits());
    for (t1, t2) in rep1.triangles.iter().zip(rep2.triangles.iter()) {
        assert_eq!(t1.warp_stretch.to_bits(), t2.warp_stretch.to_bits());
        assert_eq!(t1.weft_stretch.to_bits(), t2.weft_stretch.to_bits());
        assert_eq!(t1.bias_shear.to_bits(), t2.bias_shear.to_bits());
        assert_eq!(t1.principal_max.to_bits(), t2.principal_max.to_bits());
        assert_eq!(t1.principal_min.to_bits(), t2.principal_min.to_bits());
        assert_eq!(t1.area_ratio.to_bits(), t2.area_ratio.to_bits());
        assert_eq!(t1.compression_dir_world.x.to_bits(), t2.compression_dir_world.x.to_bits());
        assert_eq!(t1.compression_dir_world.y.to_bits(), t2.compression_dir_world.y.to_bits());
        assert_eq!(t1.compression_dir_world.z.to_bits(), t2.compression_dir_world.z.to_bits());
    }

    // 3. Planted-bug control: `GrainPlant::UseTextureUvsInsteadOfRest` MUST be caught!
    let rep_planted = must_succeed(measure_cloth_strain_planted(
        &garment,
        Some(bent_pos.as_slice()),
        1.03,
        0.95,
        alloc,
        GrainPlant::UseTextureUvsInsteadOfRest,
    ));
    let planted_stretch = rep_planted.max_warp_stretch;
    rep_planted.drop_with(alloc);
    assert!(
        (planted_stretch - rep1.max_warp_stretch).abs() > 0.25,
        "planted UV bug must dramatically corrupt strain: clean={}, planted={}",
        rep1.max_warp_stretch,
        planted_stretch
    );

    // 4. Verify `_REST_POS_M` is emitted in exported `.glb` JSON!
    let glb = must_succeed(write_skinned_glb_with_morphs(&garment, &ps.get().fabrics, &[], &[], &[], &[], alloc, alloc));
    let json_len = blaze_int::idx(u32::from_le_bytes([glb[12], glb[13], glb[14], glb[15]]));
    let json_str = must_succeed(core::str::from_utf8(&glb[20..20 + json_len]));
    assert!(json_str.contains("\"_REST_POS_M\""), "missing _REST_POS_M attribute in exported GLB");

    // 5. Verify `relax_compression_zones` reduces rear-knee bulk while keeping front taut & body-clear!
    let relaxed = guarded(must_succeed(relax_compression_zones(
        &garment,
        bent_pos.as_slice(),
        Some(&bent_body_col),
        KneeGatherOpts {
            iterations: 14,
            alloc,
            scratch: alloc,
            ..
        },
    )), alloc);
    let mut before_rear_bulk = 0.0;
    let mut after_rear_bulk = 0.0;
    let mut rear_cnt = 0u32;
    for i in 0..garment.get().positions.len() {
        let p0 = garment.get().positions[i];
        if p0.z > 0.04 && (p0.y - 0.16).abs() < 0.06 {
            before_rear_bulk += bent_body_col.query(bent_pos.as_slice()[i]).signed_dist;
            after_rear_bulk += bent_body_col.query(relaxed[i]).signed_dist;
            rear_cnt += 1;
        }
        // Every relaxed vertex MUST clear the bent knee body collider!
        let sd = bent_body_col.query(relaxed[i]).signed_dist;
        assert!(sd >= -1e-4, "relaxed vertex {i} penetrated bent knee body: sd={sd}");
    }
    assert!(rear_cnt > 0);
    assert!(
        after_rear_bulk < before_rear_bulk,
        "expected rear-knee bulk to decrease after gathering: before={}, after={}",
        before_rear_bulk / f64::from(rear_cnt),
        after_rear_bulk / f64::from(rear_cnt)
    );
}
