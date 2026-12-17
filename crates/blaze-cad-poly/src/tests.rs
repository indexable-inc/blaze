//! Comprehensive deterministic unit, topological invariant, analytical volume,
//! `blaze_cad_mesh::Verified` bridge, and double-run bit-determinism tests for `blaze-cad-poly`.

use blaze_math::{abs, sin};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_units::Length;

use crate::PolyError;
use crate::boolean::{difference, intersection, union};
use crate::mesh::{
    FaceTag, PolyMesh, box_poly, cone_poly, cylinder_poly, extrude_polygon_2d,
    prism_poly,
};
use crate::ops::{
    bevel_edges, bisect_mesh, creases_from_selector, deform_lattice, extrude_faces, identity_lattice,
    inset_faces, subsurf,
};
use crate::selector::{Axis, EdgeSelector, FaceSelector, select_edges, select_faces};

fn heap_alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn approx(a: f64, b: f64, tol: f64) -> bool {
    abs(a - b) <= tol
}

fn checked<T>(r: Result<T, PolyError>, msg: &str) -> T {
    match r {
        Ok(value) => value,
        Err(_) => panic!("{msg}: PolyError"),
    }
}

fn owned<'a, T: DropWith<Alloc<'a>> + 'a>(
    alloc: Alloc<'a>,
    result: Result<T, PolyError>,
    label: &'static str,
) -> LinearGuard<T, impl FnOnce(T) + 'a> {
    LinearGuard::new(checked(result, label), move |value| value.drop_with(alloc))
}

fn cube_fixture<'a>(alloc: Alloc<'a>, label: &'static str) -> LinearGuard<PolyMesh, impl FnOnce(PolyMesh) + 'a> {
    let side = Length::m(2.0);
    owned(alloc, box_poly(side, side, side, alloc), label)
}

fn assert_watertight_manifold(mesh: &PolyMesh, expected_genus: i64, label: &str) {
    let alloc = heap_alloc();
    let inv = checked(mesh.invariants(alloc), label);
    assert!(
        inv.is_watertight,
        "{label}: expected watertight (boundary={}, non_manifold_e={}, inconsistent={})",
        inv.boundary_edges,
        inv.non_manifold_edges,
        inv.inconsistent_edges
    );
    assert!(
        inv.is_manifold,
        "{label}: expected manifold (non_manifold_e={}, non_manifold_v={})",
        inv.non_manifold_edges,
        inv.non_manifold_vertices
    );
    assert!(
        inv.genus == Some(expected_genus),
        "{label}: expected genus {expected_genus}, got {:?} (V={}, E={}, F={}, chi={})",
        inv.genus,
        inv.vertex_count,
        inv.edge_count,
        inv.face_count,
        inv.euler_characteristic
    );
    assert!(
        inv.signed_volume > 0.0,
        "{label}: expected positive signed volume, got {}",
        inv.signed_volume
    );

    // Also verify lossless bridge straight into `blaze_cad_mesh::Soup` -> `Verified`!
    let verified = mesh.to_verified_mesh(alloc, alloc);
    assert!(verified.is_ok(), "{label}: blaze_cad_mesh::Verified check failed");
}

#[test]
fn verified_bridge_rejects_faces_merged_by_f32_rounding() {
    let alloc = heap_alloc();
    let mut mesh = cube_fixture(alloc, "cube");
    let mut top = [0u32; 4];
    for (slot, vertex) in top.iter_mut().zip([4, 5, 6, 7]) {
        let [x, y, z] = mesh.vertex(vertex);
        *slot = checked(mesh.add_vertex([x, y, z + 1e-9], alloc), "offset corner");
    }
    let mut meta = mesh.face_meta(1);
    meta.mat = crate::MatId(1);
    checked(mesh.add_face(&top, meta, alloc), "offset face");
    assert!(matches!(mesh.to_verified_mesh(alloc, alloc), Err(PolyError::NonManifoldEdge)));
}

#[test]
fn primitives_exact_invariants_and_verified_bridge() {
    let alloc = heap_alloc();

    // 1. Box 2m x 3m x 4m -> exact volume 24 m^3, area 52 m^2, V=8, E=12, F=6, chi=2, genus=0.
    let b = owned(alloc, box_poly(Length::m(2.0), Length::m(3.0), Length::m(4.0), alloc), "box_poly");
    let inv = checked(b.invariants(alloc), "box inv");
    assert!(inv.vertex_count == 8);
    assert!(inv.edge_count == 12);
    assert!(inv.face_count == 6);
    assert!(inv.euler_characteristic == 2);
    assert!(inv.genus == Some(0));
    assert!(approx(inv.signed_volume, 24.0, 1e-12));
    assert!(approx(inv.surface_area, 52.0, 1e-12));
    assert_watertight_manifold(&b, 0, "box_poly");
    drop(b);

    // 2. Cylinder (32-gon) -> exact polygonal area * height.
    let segs = 32u32;
    let r = 1.5;
    let h = 2.0;
    let cyl = owned(alloc, cylinder_poly(Length::m(r), Length::m(h), segs, alloc), "cyl");
    let expected_cyl_vol = 0.5 * f64::from(segs) * r * r * sin(2.0 * core::f64::consts::PI / f64::from(segs)) * h;
    let cyl_inv = checked(cyl.invariants(alloc), "cyl inv");
    assert!(approx(cyl_inv.signed_volume, expected_cyl_vol, 1e-11));
    assert!(cyl_inv.face_count == segs + 2);
    assert_watertight_manifold(&cyl, 0, "cylinder_poly");
    drop(cyl);

    // 3. Pointed cone (top_radius == 0) & frustum (top_radius > 0).
    let cone = owned(alloc, cone_poly(Length::m(1.0), Length::ZERO, Length::m(3.0), 24, alloc), "cone");
    let base_area = 0.5 * 24.0 * 1.0 * 1.0 * sin(2.0 * core::f64::consts::PI / 24.0);
    let cone_inv = checked(cone.invariants(alloc), "cone inv");
    assert!(approx(cone_inv.signed_volume, base_area * 3.0 / 3.0, 1e-11));
    assert_watertight_manifold(&cone, 0, "cone_poly_pointed");
    drop(cone);

    let frust = owned(alloc, cone_poly(Length::m(2.0), Length::m(1.0), Length::m(3.0), 24, alloc), "frust");
    let a0 = 0.5 * 24.0 * 4.0 * sin(2.0 * core::f64::consts::PI / 24.0);
    let a1 = 0.5 * 24.0 * 1.0 * sin(2.0 * core::f64::consts::PI / 24.0);
    let expected_frust = (3.0 / 3.0) * (a0 + a1 + blaze_math::sqrt(a0 * a1));
    let frust_inv = checked(frust.invariants(alloc), "frust inv");
    assert!(approx(frust_inv.signed_volume, expected_frust, 1e-10));
    assert_watertight_manifold(&frust, 0, "cone_poly_frustum");
    drop(frust);

    // 4. Prism (hexagonal)
    let hex = owned(alloc, prism_poly(Length::m(1.0), Length::m(2.0), 6, alloc), "hex");
    assert_watertight_manifold(&hex, 0, "prism_poly");
    drop(hex);

    // 5. extrude_polygon_2d with a square hole -> genus == 1, exact hollow volume!
    let outer = [[0.0, 0.0], [4.0, 0.0], [4.0, 4.0], [0.0, 4.0]];
    let hole = [[1.0, 1.0], [3.0, 1.0], [3.0, 3.0], [1.0, 3.0]];
    let plate = owned(alloc, extrude_polygon_2d(&outer, &[&hole], Length::m(2.0), alloc), "plate");
    let plate_inv = checked(plate.invariants(alloc), "plate inv");
    assert!(approx(plate_inv.signed_volume, 24.0, 1e-11), "got vol {}", plate_inv.signed_volume);
    assert_watertight_manifold(&plate, 1, "extrude_polygon_2d_with_hole");
}

#[test]
fn box_inset_extrude_bevel_pipeline_exact_volume_and_watertight() {
    let alloc = heap_alloc();

    // Start: 2m x 2m x 2m box (V = 8.0 m^3).
    let m0 = cube_fixture(alloc, "m0");
    let top_faces = owned(alloc, select_faces(&m0, &FaceSelector::Top, alloc), "top_faces");
    assert!(top_faces.len() == 1);
    let top_lineage = m0.face_meta(top_faces[0]).lineage;
    drop(top_faces);

    // Step 1: inset Top by 0.25m, depth 0.0m -> inner face 1.5m x 1.5m, preserves `top_lineage`, tag `INSET`.
    let m1 = owned(
        alloc,
        inset_faces(&m0, &FaceSelector::Top, Length::m(0.25), Length::ZERO, alloc, alloc),
        "m1",
    );
    assert_watertight_manifold(&m1, 0, "after_inset");
    let inv1 = checked(m1.invariants(alloc), "inv1");
    assert!(approx(inv1.signed_volume, 8.0, 1e-12));

    let by_lineage = owned(alloc, select_faces(&m1, &FaceSelector::Lineage(top_lineage), alloc), "lin1");
    assert!(by_lineage.len() == 1);
    assert!(m1.face_meta(by_lineage[0]).tag == FaceTag::INSET);
    drop(by_lineage);

    // Step 2: extrude the inset face upward by 1.0m -> V = 8.0 + 1.5*1.5*1.0 = 10.25 m^3.
    let m2 = owned(
        alloc,
        extrude_faces(&m1, &FaceSelector::Tag(FaceTag::INSET), Length::m(1.0), alloc, alloc),
        "m2",
    );
    assert_watertight_manifold(&m2, 0, "after_extrude");
    let inv2 = checked(m2.invariants(alloc), "inv2");
    assert!(approx(inv2.signed_volume, 10.25, 1e-12), "expected 10.25, got {}", inv2.signed_volume);

    let by_lineage2 = owned(alloc, select_faces(&m2, &FaceSelector::Lineage(top_lineage), alloc), "lin2");
    assert!(by_lineage2.len() == 1);
    assert!(approx(m2.face_centroid(by_lineage2[0])[2], 2.0, 1e-12));
    drop(by_lineage2);

    // Step 3a: bevel TopRim with sharp chamfer (`segments = 1`, `width = 0.2m`).
    let w = 0.2;
    let m3_chamfer = owned(alloc, bevel_edges(&m2, &EdgeSelector::TopRim, Length::m(w), 1, alloc, alloc), "m3_chamfer");
    assert_watertight_manifold(&m3_chamfer, 0, "after_toprim_chamfer");
    let inv3c = checked(m3_chamfer.invariants(alloc), "inv3c");
    let a0 = 1.5 * 1.5;
    let a1 = (1.5 - 2.0 * w) * (1.5 - 2.0 * w);
    let expected_chamfer_vol = 10.25 - a0 * w + (w / 3.0) * (a0 + a1 + blaze_math::sqrt(a0 * a1));
    assert!(
        approx(inv3c.signed_volume, expected_chamfer_vol, 1e-11),
        "expected chamfer vol {}, got {}",
        expected_chamfer_vol,
        inv3c.signed_volume
    );

    // Step 3b: bevel TopRim with smooth circular fillet (`segments = 4`, `width = 0.2m`).
    let m3_fillet = owned(alloc, bevel_edges(&m2, &EdgeSelector::TopRim, Length::m(w), 4, alloc, alloc), "m3_fillet");
    assert_watertight_manifold(&m3_fillet, 0, "after_toprim_fillet_seg4");
    let inv3f = checked(m3_fillet.invariants(alloc), "inv3f");
    assert!(
        inv3f.signed_volume > inv3c.signed_volume && inv3f.signed_volume < 10.25,
        "fillet vol {} should lie strictly between chamfer {} and un-beveled 10.25",
        inv3f.signed_volume,
        inv3c.signed_volume
    );

    // Step 3c: 3-way corner beveling (ALL 12 edges of a cube!) at segments=1 and segments=3.
    let all_sharp = EdgeSelector::Sharp { min_angle_deg: 45.0 };
    let cube_chamfer = owned(alloc, bevel_edges(&m0, &all_sharp, Length::m(0.2), 1, alloc, alloc), "cube_chamfer");
    assert_watertight_manifold(&cube_chamfer, 0, "cube_all12_chamfer");
    let cube_fillet = owned(alloc, bevel_edges(&m0, &all_sharp, Length::m(0.2), 3, alloc, alloc), "cube_fillet");
    assert_watertight_manifold(&cube_fillet, 0, "cube_all12_fillet");
}

#[test]
fn bevel_rejects_a_corner_without_an_edge() {
    let alloc = heap_alloc();
    let mut cube = cube_fixture(alloc, "cube");
    let meta = cube.face_meta(0);
    checked(cube.add_face(&[0, 0, 0], meta, alloc), "collapsed face");
    let result = bevel_edges(&cube, &EdgeSelector::Vertical, Length::m(0.1), 1, alloc, alloc);
    drop(cube);
    match result {
        Err(PolyError::DegenerateFace) => {}
        Err(_) => panic!("expected a degenerate face"),
        Ok(mesh) => {
            mesh.drop_with(alloc);
            panic!("bevel accepted a collapsed face");
        }
    }
}

#[test]
fn composable_selectors_algebra() {
    let alloc = heap_alloc();
    let b = cube_fixture(alloc, "b");
    let adj = owned(alloc, b.build_adjacency(alloc), "adj");

    let top_or_bot = FaceSelector::Or(&FaceSelector::Top, &FaceSelector::Bottom);
    let s_tb = owned(alloc, select_faces(&b, &top_or_bot, alloc), "s_tb");
    assert!(s_tb.len() == 2);

    let not_sides = FaceSelector::Not(&FaceSelector::Sides);
    let s_ns = owned(alloc, select_faces(&b, &not_sides, alloc), "s_ns");
    assert!(s_ns.len() == 2);
    assert!(s_tb.as_slice() == s_ns.as_slice());

    let pos_x = FaceSelector::And(
        &FaceSelector::Sides,
        &FaceSelector::CoordGt { axis: Axis::X, val: 0.5 },
    );
    let s_px = owned(alloc, select_faces(&b, &pos_x, alloc), "s_px");
    assert!(s_px.len() == 1);

    let norm_sel = FaceSelector::Normal { dir: [1.0, 0.0, 0.0], tol_cos: 0.99 };
    let s_nx = owned(alloc, select_faces(&b, &norm_sel, alloc), "s_nx");
    assert!(s_nx.as_slice() == s_px.as_slice());

    let e_vert = owned(alloc, select_edges(&b, &adj, &EdgeSelector::Vertical, alloc), "e_vert");
    let e_horiz = owned(alloc, select_edges(&b, &adj, &EdgeSelector::Horizontal, alloc), "e_horiz");
    let e_top = owned(alloc, select_edges(&b, &adj, &EdgeSelector::TopRim, alloc), "e_top");
    let e_bot = owned(alloc, select_edges(&b, &adj, &EdgeSelector::BottomRim, alloc), "e_bot");
    let e_sharp = owned(alloc, select_edges(&b, &adj, &EdgeSelector::Sharp { min_angle_deg: 80.0 }, alloc), "e_sharp");
    let e_bound = owned(alloc, select_edges(&b, &adj, &EdgeSelector::Boundary, alloc), "e_bound");
    let e_between = owned(
        alloc,
        select_edges(&b, &adj, &EdgeSelector::Between(FaceSelector::Top, FaceSelector::Sides), alloc),
        "e_between",
    );
    let e_on_top = owned(alloc, select_edges(&b, &adj, &EdgeSelector::OnFaces(FaceSelector::Top), alloc), "e_on_top");

    assert!(e_vert.len() == 4);
    assert!(e_horiz.len() == 8);
    assert!(e_top.len() == 4);
    assert!(e_bot.len() == 4);
    assert!(e_sharp.len() == 12);
    assert!(e_bound.is_empty());
    assert!(e_between.as_slice() == e_top.as_slice());
    assert!(e_on_top.as_slice() == e_top.as_slice());
}

#[test]
fn catmull_clark_subsurf_smooth_and_creased() {
    let alloc = heap_alloc();
    let cube = cube_fixture(alloc, "cube");

    // 1. Uncreased smooth Catmull-Clark converges smoothly.
    let s1 = owned(alloc, subsurf(&cube, 1, &[], alloc, alloc), "s1");
    let s2 = owned(alloc, subsurf(&cube, 2, &[], alloc, alloc), "s2");
    let s3 = owned(alloc, subsurf(&cube, 3, &[], alloc, alloc), "s3");
    assert_watertight_manifold(&s1, 0, "subsurf_smooth_l1");
    assert_watertight_manifold(&s2, 0, "subsurf_smooth_l2");
    assert_watertight_manifold(&s3, 0, "subsurf_smooth_l3");

    let i1 = checked(s1.invariants(alloc), "i1");
    let i2 = checked(s2.invariants(alloc), "i2");
    let i3 = checked(s3.invariants(alloc), "i3");
    assert!(i1.face_count == 24);
    assert!(i2.face_count == 96);
    assert!(i3.face_count == 384);
    assert!(i1.signed_volume < 8.0 && i2.signed_volume < i1.signed_volume && i3.signed_volume < i2.signed_volume);
    assert!(abs(i3.signed_volume - i2.signed_volume) < abs(i2.signed_volume - i1.signed_volume));

    // 2. Full sharp creases (weight = 1.0) on ALL 12 cube edges preserve EXACT box geometry & volume (8.0)!
    let adj = owned(alloc, cube.build_adjacency(alloc), "adj");
    let all_creases = owned(
        alloc,
        creases_from_selector(&cube, &adj, &EdgeSelector::Sharp { min_angle_deg: 45.0 }, 1.0, alloc),
        "all_creases",
    );
    let sharp2 = owned(alloc, subsurf(&cube, 2, all_creases.as_slice(), alloc, alloc), "sharp2");
    assert_watertight_manifold(&sharp2, 0, "subsurf_all_creased_l2");
    let sharp_inv = checked(sharp2.invariants(alloc), "sharp_inv");
    assert!(sharp_inv.face_count == 96);
    assert!(approx(sharp_inv.signed_volume, 8.0, 1e-11), "expected exact 8.0, got {}", sharp_inv.signed_volume);
    let (lo, hi) = sharp2.aabb().unwrap();
    assert!(approx(lo[0], -1.0, 1e-12) && approx(hi[0], 1.0, 1e-12));
    assert!(approx(lo[2], -1.0, 1e-12) && approx(hi[2], 1.0, 1e-12));

    // 3. Partial crease: crease ONLY TopRim at weight = 1.0 -> top rim stays crisp at z = +1.0,
    // while bottom smooths inward (min_z > -0.95)!
    let top_creases = owned(
        alloc,
        creases_from_selector(&cube, &adj, &EdgeSelector::TopRim, 1.0, alloc),
        "top_creases",
    );
    let half_sharp = owned(alloc, subsurf(&cube, 2, top_creases.as_slice(), alloc, alloc), "half_sharp");
    assert_watertight_manifold(&half_sharp, 0, "subsurf_toprim_creased_l2");
    let (hlo, hhi) = half_sharp.aabb().unwrap();
    assert!(approx(hhi[2], 1.0, 1e-12), "creased top rim should stay at z=1.0, got {}", hhi[2]);
    assert!(hlo[2] > -0.95, "uncreased bottom should smooth inward, got z={}", hlo[2]);
}

#[test]
fn bisect_mesh_exact_half_volume_and_watertight_cap() {
    let alloc = heap_alloc();
    let cube = cube_fixture(alloc, "cube");

    let half_z = owned(alloc, bisect_mesh(&cube, [0.0, 0.0, 0.0], [0.0, 0.0, 1.0], true, alloc, alloc), "half_z");
    assert_watertight_manifold(&half_z, 0, "bisect_cube_horizontal_capped");
    let iz = checked(half_z.invariants(alloc), "iz");
    assert!(approx(iz.signed_volume, 4.0, 1e-12), "expected 4.0, got {}", iz.signed_volume);

    let half_diag = owned(alloc, bisect_mesh(&cube, [0.0, 0.0, 0.0], [1.0, 1.0, 1.0], true, alloc, alloc), "half_diag");
    assert_watertight_manifold(&half_diag, 0, "bisect_cube_diagonal_capped");
    let id = checked(half_diag.invariants(alloc), "id");
    assert!(approx(id.signed_volume, 4.0, 1e-11), "expected 4.0, got {}", id.signed_volume);

    let open = owned(alloc, bisect_mesh(&cube, [0.0, 0.0, 0.0], [0.0, 0.0, 1.0], false, alloc, alloc), "open");
    let iopen = checked(open.invariants(alloc), "iopen");
    assert!(!iopen.is_watertight);
    assert!(iopen.boundary_edges == 4);

    let outer = [[0.0, 0.0], [4.0, 0.0], [4.0, 4.0], [0.0, 4.0]];
    let hole = [[1.0, 1.0], [3.0, 1.0], [3.0, 3.0], [1.0, 3.0]];
    let plate = owned(alloc, extrude_polygon_2d(&outer, &[&hole], Length::m(2.0), alloc), "plate");
    let half_plate = owned(alloc, bisect_mesh(&plate, [0.0, 0.0, 1.0], [0.0, 0.0, 1.0], true, alloc, alloc), "half_plate");
    assert_watertight_manifold(&half_plate, 1, "bisect_hollow_plate");
    let ihp = checked(half_plate.invariants(alloc), "ihp");
    assert!(approx(ihp.signed_volume, 12.0, 1e-11), "expected 12.0, got {}", ihp.signed_volume);
}

#[test]
fn deform_lattice_preserves_topology_and_watertightness() {
    let alloc = heap_alloc();
    let cyl = owned(alloc, cylinder_poly(Length::m(1.0), Length::m(2.0), 16, alloc), "cyl");
    let (lo, hi) = cyl.aabb().unwrap();
    let mut cp = identity_lattice(lo, hi);

    let mut ix = 0usize;
    while ix < 2 {
        let mut iy = 0usize;
        while iy < 2 {
            cp[ix][iy][1][0] = cp[ix][iy][1][0] * 0.5 + 0.5;
            cp[ix][iy][1][1] = cp[ix][iy][1][1] * 0.5;
            iy += 1;
        }
        ix += 1;
    }

    let deformed = owned(alloc, deform_lattice(&cyl, &cp, alloc), "deformed");
    assert_watertight_manifold(&deformed, 0, "deform_lattice_cylinder");
    assert!(deformed.vertex_count() == cyl.vertex_count());
    assert!(deformed.face_count() == cyl.face_count());
    let v_orig = checked(cyl.invariants(alloc), "v_orig").signed_volume;
    let v_def = checked(deformed.invariants(alloc), "v_def").signed_volume;
    assert!(
        approx(v_def, v_orig * (7.0 / 12.0), 1e-10),
        "expected {}, got {}",
        v_orig * 7.0 / 12.0,
        v_def
    );
}

#[test]
fn boolean_csg_exact_volumes_and_watertight_manifold() {
    let alloc = heap_alloc();

    // Case 1: 3D offset overlapping boxes: V_A = 8, V_B = 8, V_inter = 1.
    let a = cube_fixture(alloc, "a");
    let b = owned(alloc, a.translated([1.0, 1.0, 1.0], alloc), "b");

    let u = owned(alloc, union(&a, &b, alloc, alloc), "union");
    let d = owned(alloc, difference(&a, &b, alloc, alloc), "diff");
    let i = owned(alloc, intersection(&a, &b, alloc, alloc), "inter");

    assert_watertight_manifold(&u, 0, "bool_union_offset_boxes");
    assert_watertight_manifold(&d, 0, "bool_diff_offset_boxes");
    assert_watertight_manifold(&i, 0, "bool_inter_offset_boxes");

    let vu = checked(u.invariants(alloc), "vu").signed_volume;
    let vd = checked(d.invariants(alloc), "vd").signed_volume;
    let vi = checked(i.invariants(alloc), "vi").signed_volume;
    assert!(approx(vu, 15.0, 1e-9), "union vol expected 15.0, got {vu}");
    assert!(approx(vd, 7.0, 1e-9), "diff vol expected 7.0, got {vd}");
    assert!(approx(vi, 1.0, 1e-9), "inter vol expected 1.0, got {vi}");

    drop(i);
    drop(d);
    drop(u);
    drop(b);

    // Case 2: Coplanar overlapping boxes: V_A = 8, V_B = 8, overlap = 4.
    let b_cop = owned(alloc, a.translated([1.0, 0.0, 0.0], alloc), "b_cop");
    let u_cop = owned(alloc, union(&a, &b_cop, alloc, alloc), "u_cop");
    let d_cop = owned(alloc, difference(&a, &b_cop, alloc, alloc), "d_cop");
    let i_cop = owned(alloc, intersection(&a, &b_cop, alloc, alloc), "i_cop");

    assert_watertight_manifold(&u_cop, 0, "bool_union_coplanar");
    assert_watertight_manifold(&d_cop, 0, "bool_diff_coplanar");
    assert_watertight_manifold(&i_cop, 0, "bool_inter_coplanar");

    assert!(approx(checked(u_cop.invariants(alloc), "uc").signed_volume, 12.0, 1e-9));
    assert!(approx(checked(d_cop.invariants(alloc), "dc").signed_volume, 4.0, 1e-9));
    assert!(approx(checked(i_cop.invariants(alloc), "ic").signed_volume, 4.0, 1e-9));

    drop(i_cop);
    drop(d_cop);
    drop(u_cop);
    drop(b_cop);

    // Case 3: Through-hole difference -> genus == 1 solid, exact volume 60.0!
    let block = owned(alloc, box_poly(Length::m(4.0), Length::m(4.0), Length::m(4.0), alloc), "block");
    let cutter = owned(alloc, box_poly(Length::m(1.0), Length::m(1.0), Length::m(6.0), alloc), "cutter");
    let holed = owned(alloc, difference(&block, &cutter, alloc, alloc), "holed");
    assert_watertight_manifold(&holed, 1, "bool_diff_through_hole_genus1");
    let v_holed = checked(holed.invariants(alloc), "vh").signed_volume;
    assert!(approx(v_holed, 60.0, 1e-9), "expected 60.0, got {v_holed}");
}

#[test]
fn double_run_bit_for_bit_determinism() {
    let alloc = heap_alloc();

    let run_pipeline = || -> ([u8; 32], [u8; 32], [u8; 32]) {
        let b0 = cube_fixture(alloc, "b0");
        let b1 = owned(alloc, inset_faces(&b0, &FaceSelector::Top, Length::m(0.25), Length::ZERO, alloc, alloc), "b1");
        let b2 = owned(alloc, extrude_faces(&b1, &FaceSelector::Tag(FaceTag::INSET), Length::m(1.0), alloc, alloc), "b2");
        let b3 = owned(alloc, bevel_edges(&b2, &EdgeSelector::TopRim, Length::m(0.15), 3, alloc, alloc), "b3");
        let d_model = b3.canonical_digest();

        let adj = owned(alloc, b0.build_adjacency(alloc), "adj");
        let creases = owned(alloc, creases_from_selector(&b0, &adj, &EdgeSelector::TopRim, 0.8, alloc), "creases");
        let sub = owned(alloc, subsurf(&b0, 2, creases.as_slice(), alloc, alloc), "sub");
        let d_sub = sub.canonical_digest();

        let shifted = owned(alloc, b0.translated([0.75, 0.75, 0.75], alloc), "shifted");
        let csg = owned(alloc, difference(&b0, &shifted, alloc, alloc), "csg");
        let d_csg = csg.canonical_digest();

        (d_model, d_sub, d_csg)
    };

    let run1 = run_pipeline();
    let run2 = run_pipeline();
    assert!(run1.0 == run2.0, "modeling pipeline digest must be bit-for-bit identical");
    assert!(run1.1 == run2.1, "subsurf digest must be bit-for-bit identical");
    assert!(run1.2 == run2.2, "boolean CSG digest must be bit-for-bit identical");
}

#[test]
fn single_edge_bevel_and_pocket_extrusion() {
    let alloc = heap_alloc();
    let cube = cube_fixture(alloc, "cube");

    // Single edge (valence-1 endpoints): edge between Top (+Z) and +X side face!
    let pos_x_face = FaceSelector::Normal { dir: [1.0, 0.0, 0.0], tol_cos: 0.99 };
    let single_edge = EdgeSelector::Between(FaceSelector::Top, pos_x_face);
    let adj = owned(alloc, cube.build_adjacency(alloc), "adj");
    let matched = owned(alloc, select_edges(&cube, &adj, &single_edge, alloc), "matched");
    assert!(matched.len() == 1);
    drop(matched);
    drop(adj);

    // Chamfer single edge by 0.25m: removes exact triangular prism of area (0.25*0.25/2) * length 2.0 = 0.0625!
    let cham = owned(alloc, bevel_edges(&cube, &single_edge, Length::m(0.25), 1, alloc, alloc), "cham1");
    assert_watertight_manifold(&cham, 0, "single_edge_chamfer");
    let v_cham = checked(cham.invariants(alloc), "v_cham").signed_volume;
    assert!(approx(v_cham, 8.0 - 0.0625, 1e-11), "expected {}, got {v_cham}", 8.0 - 0.0625);

    // Smooth circular fillet on single edge (segments = 4): strictly between chamfer and 8.0.
    let fil = owned(alloc, bevel_edges(&cube, &single_edge, Length::m(0.25), 4, alloc, alloc), "fil1");
    assert_watertight_manifold(&fil, 0, "single_edge_fillet");
    let v_fil = checked(fil.invariants(alloc), "v_fil").signed_volume;
    assert!(v_fil > v_cham && v_fil < 8.0);

    // Negative-distance pocket extrusion: inset Top by 0.25m (1.5x1.5 = 2.25 m^2), extrude by -0.5m!
    // Exact volume = 8.0 - 2.25 * 0.5 = 6.875 m^3!
    let inset = owned(alloc, inset_faces(&cube, &FaceSelector::Top, Length::m(0.25), Length::ZERO, alloc, alloc), "inset");
    let pocket = owned(
        alloc,
        extrude_faces(&inset, &FaceSelector::Tag(FaceTag::INSET), Length::m(-0.5), alloc, alloc),
        "pocket",
    );
    assert_watertight_manifold(&pocket, 0, "pocket_extrude");
    let v_pocket = checked(pocket.invariants(alloc), "v_pocket").signed_volume;
    assert!(approx(v_pocket, 6.875, 1e-11), "expected 6.875, got {v_pocket}");
}

#[test]
fn boolean_disjoint_and_nested_cases() {
    let alloc = heap_alloc();
    let a = cube_fixture(alloc, "a");

    // Disjoint boxes (pure A_far / B_far fast path):
    let far = owned(alloc, a.translated([10.0, 0.0, 0.0], alloc), "far");
    let u_disj = owned(alloc, union(&a, &far, alloc, alloc), "u_disj");
    let d_disj = owned(alloc, difference(&a, &far, alloc, alloc), "d_disj");
    let i_disj = owned(alloc, intersection(&a, &far, alloc, alloc), "i_disj");

    let iu = checked(u_disj.invariants(alloc), "iu");
    assert!(iu.is_watertight && iu.is_manifold && iu.connected_components == 2);
    assert!(approx(iu.signed_volume, 16.0, 1e-9));
    assert_watertight_manifold(&d_disj, 0, "disjoint_diff");
    assert!(approx(checked(d_disj.invariants(alloc), "id").signed_volume, 8.0, 1e-9));
    assert!(i_disj.face_count() == 0);

    drop(i_disj);
    drop(d_disj);
    drop(u_disj);
    drop(far);

    // Nested box B strictly inside A (V_A = 8.0, V_B = 1.0):
    let inner = owned(alloc, box_poly(Length::m(1.0), Length::m(1.0), Length::m(1.0), alloc), "inner");
    let u_nest = owned(alloc, union(&a, &inner, alloc, alloc), "u_nest");
    let i_nest = owned(alloc, intersection(&a, &inner, alloc, alloc), "i_nest");
    assert_watertight_manifold(&u_nest, 0, "nested_union");
    assert_watertight_manifold(&i_nest, 0, "nested_inter");
    assert!(approx(checked(u_nest.invariants(alloc), "un").signed_volume, 8.0, 1e-9));
    assert!(approx(checked(i_nest.invariants(alloc), "in").signed_volume, 1.0, 1e-9));
}

#[test]
fn exhausted_ids_do_not_alias_or_leak_partial_operations() {
    let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
    let erased = blaze_own::Erased::new(&counting);
    let alloc = erased.handle();
    {
        let mut cube = cube_fixture(alloc, "cube");
        cube.set_counters(u64::MAX - 1, u32::MAX - 1);
        assert!(cube.alloc_op() == Ok(crate::OpId(u32::MAX - 1)));
        assert!(cube.alloc_lineage() == Ok(crate::LineageId(u64::MAX - 1)));
        for _ in 0..2 {
            assert!(cube.alloc_op() == Err(PolyError::OperationExhausted));
            assert!(cube.alloc_lineage() == Err(PolyError::LineageExhausted));
        }
        let extrusion = extrude_faces(&cube, &FaceSelector::Top, Length::m(1.0), alloc, alloc);
        let extrusion = LinearGuard::new(extrusion, |result| result.drop_with(alloc));
        assert!(matches!(&*extrusion, Err(PolyError::OperationExhausted)));

        // Allow the first side quad, then exhaust lineage during face emission.
        cube.set_counters(u64::MAX - 1, 2);
        let inset = inset_faces(&cube, &FaceSelector::Top, Length::m(0.25), Length::ZERO, alloc, alloc);
        let inset = LinearGuard::new(inset, |result| result.drop_with(alloc));
        assert!(matches!(&*inset, Err(PolyError::LineageExhausted)));
    }
    assert!(counting.check().is_ok());
}

#[test]
fn zero_leaks_under_counting_allocator() {
    let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
    let erased = blaze_own::Erased::new(&counting);
    let alloc = erased.handle();

    let b0 = cube_fixture(alloc, "b0");
    let b1 = owned(alloc, inset_faces(&b0, &FaceSelector::Top, Length::m(0.25), Length::ZERO, alloc, alloc), "b1");
    let b2 = owned(alloc, extrude_faces(&b1, &FaceSelector::Tag(FaceTag::INSET), Length::m(0.5), alloc, alloc), "b2");
    let b3 = owned(alloc, bevel_edges(&b2, &EdgeSelector::TopRim, Length::m(0.1), 2, alloc, alloc), "b3");
    let adj = owned(alloc, b0.build_adjacency(alloc), "adj");
    let creases = owned(alloc, creases_from_selector(&b0, &adj, &EdgeSelector::TopRim, 1.0, alloc), "creases");
    let sub = owned(alloc, subsurf(&b0, 1, creases.as_slice(), alloc, alloc), "sub");
    let bis = owned(alloc, bisect_mesh(&b0, [0.0, 0.0, 0.0], [0.0, 0.0, 1.0], true, alloc, alloc), "bis");
    let (lo, hi) = b0.aabb().unwrap();
    let cp = identity_lattice(lo, hi);
    let ffd = owned(alloc, deform_lattice(&b0, &cp, alloc), "ffd");
    let shifted = owned(alloc, b0.translated([1.0, 1.0, 1.0], alloc), "shifted");
    let csg = owned(alloc, union(&b0, &shifted, alloc, alloc), "csg");
    let soup = owned(alloc, csg.to_soup_buffers(alloc, alloc), "soup");
    assert!(soup.len() > 0);
    let _inv = checked(csg.invariants(alloc), "inv");

    drop(soup);
    drop(csg);
    drop(shifted);
    drop(ffd);
    drop(bis);
    drop(sub);
    drop(creases);
    drop(adj);
    drop(b3);
    drop(b2);
    drop(b1);
    drop(b0);

    assert!(counting.check().is_ok(), "counting allocator detected memory leak or misuse");
}
