use core::fmt;

use blaze_cad::{Model, ModelOpts, PartOpts};
use blaze_cad_field::BoxOpts;
use blaze_cad_mesh::{CheckOpts, Columns, MaterialRole, MeshLimits, MeshView, PartId, check as verify_mesh};
use blaze_cad_out::decode_png;
use blaze_math::Mat3;
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap::Vec, testing::every_failure};
use blaze_text::Shown;
use blaze_units::Length;

use crate::*;

impl fmt::Debug for PrintError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Shown(self))
    }
}

impl fmt::Debug for DfmSeverity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Shown(self))
    }
}

impl fmt::Debug for PrintProcess {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Shown(self))
    }
}

impl fmt::Debug for FaceIssue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Shown(self))
    }
}

fn x1c_pla() -> DfmOpts<'static, 'static> {
    DfmOpts {
        printer: printer_profile(PrinterId::BambuX1C),
        material: material_profile(MaterialId::Pla),
        ..
    }
}

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

type HeapGuard<T> = LinearGuard<T, fn(T)>;

fn on_heap<T: DropWith<Alloc<'static>>>(#[blaze::consumes] value: T) -> HeapGuard<T> {
    LinearGuard::new(value, |item: T| item.drop_with(heap()))
}

struct TestMesh {
    positions: HeapGuard<Vec<[f32; 3]>>,
    normals: HeapGuard<Vec<[f32; 3]>>,
    triangles: HeapGuard<Vec<[u32; 3]>>,
    parts: HeapGuard<Vec<PartId>>,
    roles: HeapGuard<Vec<MaterialRole>>,
}

impl Default for TestMesh {
    fn default() -> Self {
        Self {
            positions: on_heap(Vec::new()),
            normals: on_heap(Vec::new()),
            triangles: on_heap(Vec::new()),
            parts: on_heap(Vec::new()),
            roles: on_heap(Vec::new()),
        }
    }
}

impl TestMesh {
    fn box_mm([x, y, z]: [f32; 3]) -> Self {
        let mut mesh = Self::default();
        mesh.add_box_mm(0.0, 0.0, 0.0, x, y, z, 0, 0);
        mesh
    }

    /// Append a closed, outward-oriented axis-aligned box `[x0..x1] x [y0..y1] x [z0..z1]` in mm.
    fn add_box_mm(&mut self, x0: f32, y0: f32, z0: f32, x1: f32, y1: f32, z1: f32, part: u32, role: u32) {
        let s = 1e-3f32;
        let (x0, y0, z0, x1, y1, z1) = (x0 * s, y0 * s, z0 * s, x1 * s, y1 * s, z1 * s);
        let verts = [
            [x0, y0, z0], // 0
            [x1, y0, z0], // 1
            [x1, y1, z0], // 2
            [x0, y1, z0], // 3
            [x0, y0, z1], // 4
            [x1, y0, z1], // 5
            [x1, y1, z1], // 6
            [x0, y1, z1], // 7
        ];
        self.add_hexahedron(verts, part, role);
    }

    fn add_hexahedron(&mut self, verts: [[f32; 3]; 8], part: u32, role: u32) {
        let base = u32::try_from(self.positions.len()).expect("fixture vertex index");
        for v in verts {
            push(heap(), &mut self.positions, v).expect("fixture positions");
            push(heap(), &mut self.normals, [0.0, 0.0, 1.0]).expect("fixture normals");
        }
        // Outward-facing CCW triangles for all 6 faces.
        let tris = [
            // -Z bottom
            [0, 2, 1],
            [0, 3, 2],
            // +Z top
            [4, 5, 6],
            [4, 6, 7],
            // -Y front
            [0, 1, 5],
            [0, 5, 4],
            // +Y back
            [2, 3, 7],
            [2, 7, 6],
            // -X left
            [0, 4, 7],
            [0, 7, 3],
            // +X right
            [1, 2, 6],
            [1, 6, 5],
        ];
        for t in tris {
            push(heap(), &mut self.triangles, [base + t[0], base + t[1], base + t[2]]).expect("fixture triangles");
            push(heap(), &mut self.parts, PartId(part)).expect("fixture parts");
            push(heap(), &mut self.roles, MaterialRole(role)).expect("fixture roles");
        }
    }

    /// Build a closed watertight voxelized mesh from a list of `(ix, iy, iz)` integer cells
    /// scaled by `(sx_mm, sy_mm, sz_mm)`, emitting ONLY exterior boundary faces so glued blocks
    /// form a single closed manifold solid!
    fn from_voxels_mm(cells: &[(i16, i16, i16)], sx_mm: f32, sy_mm: f32, sz_mm: f32, part: u32, role: u32) -> Self {
        let mut mesh = Self::default();
        let has = |x, y, z| cells.contains(&(x, y, z));
        let s = 1e-3f32;
        for &(cx, cy, cz) in cells {
            let x0 = f32::from(cx) * sx_mm * s;
            let x1 = f32::from(cx + 1) * sx_mm * s;
            let y0 = f32::from(cy) * sy_mm * s;
            let y1 = f32::from(cy + 1) * sy_mm * s;
            let z0 = f32::from(cz) * sz_mm * s;
            let z1 = f32::from(cz + 1) * sz_mm * s;

            let mut push_quad = |q: [[f32; 3]; 4], n: [f32; 3]| {
                let b = u32::try_from(mesh.positions.len()).expect("fixture vertex index");
                for v in q {
                    push(heap(), &mut mesh.positions, v).expect("fixture positions");
                    push(heap(), &mut mesh.normals, n).expect("fixture normals");
                }
                push(heap(), &mut mesh.triangles, [b, b + 1, b + 2]).expect("fixture triangles");
                push(heap(), &mut mesh.triangles, [b, b + 2, b + 3]).expect("fixture triangles");
                push(heap(), &mut mesh.parts, PartId(part)).expect("fixture parts");
                push(heap(), &mut mesh.parts, PartId(part)).expect("fixture parts");
                push(heap(), &mut mesh.roles, MaterialRole(role)).expect("fixture roles");
                push(heap(), &mut mesh.roles, MaterialRole(role)).expect("fixture roles");
            };

            if !has(cx, cy, cz - 1) {
                push_quad([[x0, y0, z0], [x0, y1, z0], [x1, y1, z0], [x1, y0, z0]], [0.0, 0.0, -1.0]);
            }
            if !has(cx, cy, cz + 1) {
                push_quad([[x0, y0, z1], [x1, y0, z1], [x1, y1, z1], [x0, y1, z1]], [0.0, 0.0, 1.0]);
            }
            if !has(cx, cy - 1, cz) {
                push_quad([[x0, y0, z0], [x1, y0, z0], [x1, y0, z1], [x0, y0, z1]], [0.0, -1.0, 0.0]);
            }
            if !has(cx, cy + 1, cz) {
                push_quad([[x1, y1, z0], [x0, y1, z0], [x0, y1, z1], [x1, y1, z1]], [0.0, 1.0, 0.0]);
            }
            if !has(cx - 1, cy, cz) {
                push_quad([[x0, y1, z0], [x0, y0, z0], [x0, y0, z1], [x0, y1, z1]], [-1.0, 0.0, 0.0]);
            }
            if !has(cx + 1, cy, cz) {
                push_quad([[x1, y0, z0], [x1, y1, z0], [x1, y1, z1], [x1, y0, z1]], [1.0, 0.0, 0.0]);
            }
        }
        mesh
    }

    fn view(&self) -> MeshView<'_> {
        MeshView::new(Columns {
            positions: &self.positions,
            normals: &self.normals,
            tangents: &[],
            uvs: &[],
            colours: &[],
            triangles: &self.triangles,
            parts: &self.parts,
            roles: &self.roles,
            creases: &[],
        })
        .expect("valid test mesh view")
    }
}

/// Build an inverted L-bracket (single watertight manifold solid):
/// - vertical stem: x=0..10mm, y=0..20mm, z=0..30mm
/// - horizontal cantilevered arm: x=10..40mm, y=0..20mm, z=20..30mm (huge unsupported flat ceiling at z=20!)
fn inverted_l_bracket() -> TestMesh {
    let cells = [
        // vertical stem (3 cells tall, 1 cell wide, 2 deep)
        (0, 0, 0),
        (0, 1, 0),
        (0, 0, 1),
        (0, 1, 1),
        (0, 0, 2),
        (0, 1, 2),
        // horizontal top cantilever arm (3 cells out along +X at z=2)
        (1, 0, 2),
        (1, 1, 2),
        (2, 0, 2),
        (2, 1, 2),
        (3, 0, 2),
        (3, 1, 2),
    ];
    TestMesh::from_voxels_mm(&cells, 10.0, 10.0, 10.0, 0, 0)
}

#[test]
fn profiles_tables_are_complete_and_consistent() {
    assert!(PRINTERS.len() >= 16, "expected 16+ printers, got {}", PRINTERS.len());
    for p in &PRINTERS {
        assert_eq!(printer_profile(p.id).name, p.name);
        assert!(p.build_volume[0].is_positive());
        assert!(p.build_volume[1].is_positive());
        assert!(p.build_volume[2].is_positive());
        assert!(p.default_nozzle.is_positive());
        assert!(p.default_layer_height.is_positive());
        assert!(p.max_volumetric_flow_mm3_s > 0.0);
    }
    let x1c = printer_profile(PrinterId::BambuX1C);
    assert_eq!(x1c.build_volume[0], Length::mm(256.0));
    assert!(!x1c.exclusion_zones.is_empty());
    assert!(find_printer("x1-carbon").is_some());
    assert!(find_printer("form 4").is_some());
    assert_eq!(printer_profile(PrinterId::FormlabsForm4).process, PrintProcess::Sla);
    assert_eq!(printer_profile(PrinterId::FormlabsFuse1Plus).process, PrintProcess::Sls);

    assert!(MATERIALS.len() >= 8);
    for m in &MATERIALS {
        assert_eq!(material_profile(m.id).name, m.name);
        assert!(m.min_wall.is_positive());
        assert!(m.density_g_cm3 > 0.5);
        assert!(m.max_bridge_span.is_positive());
    }
    assert!(material_profile(MaterialId::Nylon12Sls).self_supporting_powder);
    assert!(!material_profile(MaterialId::Pla).self_supporting_powder);
    assert!(find_material("pla").is_some());
    assert!(find_material("pa-cf").is_some());

    assert_eq!(HEAT_SET_INSERTS.len(), 6);
    for ins in &HEAT_SET_INSERTS {
        assert_eq!(heat_set_insert(ins.size).name, ins.name);
        assert!(ins.hole_diameter < ins.insert_od);
        assert!(ins.hole_depth > ins.insert_length);
        assert_eq!(ins.min_boss_od, ins.hole_diameter + ins.min_boss_wall + ins.min_boss_wall);
    }
    let m3 = heat_set_insert(InsertSize::M3);
    assert_eq!(m3.hole_diameter, Length::mm(4.0));
    assert_eq!(m3.min_boss_wall, Length::mm(1.6));
}

#[test]
fn clean_cube_passes_all_9_dfm_checks_and_verified_reuse() {
    let m = TestMesh::box_mm([20.0; 3]);
    let view = m.view();

    let rep = audit_dfm(view, x1c_pla(), heap()).expect("dfm audit succeeds");
    assert!(rep.passed(), "expected clean cube to pass: {}", Shown(&rep));
    assert_eq!(rep.fail_count(), 0);
    assert_eq!(rep.warn_count(), 0);
    assert!(rep.watertight.watertight);
    assert!(rep.build_volume.fits_volume);
    assert_eq!(rep.overhang.overhang_faces, 0);
    assert_eq!(rep.floating_islands.island_count, 0);
    assert_eq!(rep.bridges.unsupported_ceilings, 0);
    assert!(rep.stability.com_inside_base);
    assert!((rep.stability.tip_over_ratio - 1.0).abs() < 1e-3);
    assert_eq!(rep.clearance.violations, 0);
    assert_eq!(rep.ams.filament_swaps, 0);
    assert!(rep.ams.solid_volume.as_mm3() > 7990.0 && rep.ams.solid_volume.as_mm3() < 8010.0);
    assert!(rep.ams.estimated_print_time_s > 60.0);

    // Verify-once entry point agrees identically.
    let verified = verify_mesh(view, CheckOpts { limits: MeshLimits::SHIPPED, scratch: heap() }).expect("verified");
    let rep2 = audit_dfm_verified(&verified, x1c_pla(), heap()).expect("verified audit succeeds");
    assert_eq!(rep.overall, rep2.overall);
    assert_eq!(rep.watertight.components, rep2.watertight.components);
    assert_eq!(rep.ams.filament_swaps, rep2.ams.filament_swaps);
}

#[test]
fn unused_vertex_cannot_lift_the_part_or_shrink_its_heatmap() {
    let mut mesh = TestMesh::box_mm([20.0; 3]);
    let opts = HeatmapOpts { width: 64, height: 64, .. };
    let faces = on_heap(classify_faces(mesh.view(), x1c_pla(), heap(), heap()).expect("cube faces"));
    let before = on_heap(render_heatmap_rgba(mesh.view(), &faces, opts, heap(), heap()).expect("cube"));
    push(heap(), &mut mesh.positions, [1e20, 0.0, -1.0]).expect("fixture positions");
    push(heap(), &mut mesh.normals, [0.0, 0.0, 1.0]).expect("fixture normals");
    let report = audit_dfm(mesh.view(), x1c_pla(), heap()).expect("indexed cube");
    assert!(report.build_volume.fits_volume);
    assert_eq!(report.stability.bed_contact_faces, 2);
    let after = on_heap(render_heatmap_rgba(mesh.view(), &faces, opts, heap(), heap()).expect("indexed cube"));
    assert_eq!(before.as_slice(), after.as_slice());
}

#[test]
fn audit_does_not_misreport_allocator_refusal_as_a_mesh_defect() {
    let mesh = TestMesh::box_mm([20.0; 3]);
    let events = every_failure(&heap(), |allocator| {
        let erased = Erased::new(allocator);
        audit_dfm(mesh.view(), x1c_pla(), erased.handle())
    })
    .expect("every audit allocation must propagate refusal without leaking");
    assert!(events > 0);
}

#[test]
fn check1_non_watertight_mesh_is_caught() {
    let mut m = TestMesh::box_mm([20.0; 3]);
    // Plant an open hole by removing one triangle.
    assert!(m.triangles.pop().is_some());
    assert!(m.parts.pop().is_some());
    assert!(m.roles.pop().is_some());

    let rep = audit_dfm(m.view(), x1c_pla(), heap()).expect("dfm audit succeeds even on open mesh");

    assert_eq!(rep.watertight.severity, DfmSeverity::Fail);
    assert!(!rep.watertight.watertight);
    assert!(rep.watertight.defect.is_some());
    assert_eq!(rep.overall, DfmSeverity::Fail);
}

#[test]
fn check2_build_volume_and_exclusion_zone_caught() {
    // 1) Exceeds Bambu X1C 256 mm build volume.
    let big = TestMesh::box_mm([280.0, 50.0, 50.0]);
    let rep_big = audit_dfm(big.view(), x1c_pla(), heap()).expect("audit");
    assert_eq!(rep_big.build_volume.severity, DfmSeverity::Fail);
    assert!(!rep_big.build_volume.fits_volume);
    assert!(rep_big.build_volume.overflow[0] >= Length::mm(23.9));

    // 2) Placed inside Bambu X1C front-left filament cutter exclusion zone (0..18 x 0..28 mm).
    let mut excl = TestMesh::default();
    excl.add_box_mm(2.0, 2.0, 0.0, 15.0, 15.0, 15.0, 0, 0);
    let rep_excl = audit_dfm(excl.view(), DfmOpts { bed_placement: BedPlacement::AsPlaced, ..x1c_pla() }, heap()).expect("audit");
    assert_eq!(rep_excl.build_volume.severity, DfmSeverity::Fail);
    assert!(rep_excl.build_volume.exclusion_hits > 0);
    assert_eq!(rep_excl.build_volume.first_exclusion, Some("front-left filament cutter"));

    let score = |out_of_volume| {
        auto_orient(
            excl.view(),
            OrientOpts {
                dfm: DfmOpts { bed_placement: BedPlacement::AsPlaced, ..x1c_pla() },
                weights: OrientWeights { out_of_volume, .. },
                ..
            },
            heap(),
        )
        .expect("score excluded placement")
        .original_score
    };
    assert!((score(100.0) - score(0.0) - 100.0).abs() < 1e-9);
}

#[test]
fn check3_excessive_overhang_caught_and_planted_bug_control() {
    // Build a flared trapezoidal prism whose side walls overhang at ~63.4° from vertical (2:1 flare).
    let mut m = TestMesh::default();
    let s = 1e-3f32;
    let verts = [
        // Bottom 10x10 mm at z=0
        [-5.0 * s, -5.0 * s, 0.0],
        [5.0 * s, -5.0 * s, 0.0],
        [5.0 * s, 5.0 * s, 0.0],
        [-5.0 * s, 5.0 * s, 0.0],
        // Top 50x50 mm at z=10 mm (dx = 20 mm, dz = 10 mm -> overhang angle atan(2) = 63.4°)
        [-25.0 * s, -25.0 * s, 10.0 * s],
        [25.0 * s, -25.0 * s, 10.0 * s],
        [25.0 * s, 25.0 * s, 10.0 * s],
        [-25.0 * s, 25.0 * s, 10.0 * s],
    ];
    m.add_hexahedron(verts, 0, 0);
    let rep = audit_dfm(m.view(), x1c_pla(), heap()).expect("audit");
    assert_eq!(rep.overhang.severity, DfmSeverity::Fail);
    assert!(rep.overhang.severe_overhang_faces >= 8);
    assert!(rep.overhang.worst_angle.as_degrees() > 60.0);

    // Planted-bug control: skipping overhang audit misses the 63.4° flare.
    let planted = audit_dfm_planted(m.view(), Mat3::IDENTITY, None, x1c_pla(), heap(), DfmPlant::SkipOverhangs).expect("planted");
    assert_eq!(planted.overhang.severity, DfmSeverity::Pass);

    // SLS powder bed supports overhangs natively.
    let sls = audit_dfm(
        m.view(),
        DfmOpts {
            printer: printer_profile(PrinterId::FormlabsFuse1Plus),
            material: material_profile(MaterialId::Nylon12Sls),
            ..
        },
        heap(),
    )
    .expect("sls");
    assert_eq!(sls.overhang.severity, DfmSeverity::Pass);
}

#[test]
fn check4_planted_floating_island_and_hanging_jhook_caught() {
    // 1) Disconnected floating cube hovering at z = 20..30 mm above a base at z = 0..10 mm.
    let mut floating = TestMesh::box_mm([20.0, 20.0, 10.0]);
    floating.add_box_mm(5.0, 5.0, 20.0, 15.0, 15.0, 30.0, 0, 0);

    let rep = audit_dfm(floating.view(), x1c_pla(), heap()).expect("audit");
    assert_eq!(rep.floating_islands.severity, DfmSeverity::Fail);
    assert_eq!(rep.floating_islands.island_count, 1);
    let iz = rep.floating_islands.first_island_z.expect("island z");
    assert!(iz.as_mm() > 19.0 && iz.as_mm() < 21.0, "expected ~20 mm, got {}", iz.as_mm());

    // Planted-bug control: SkipFloatingIslands misses it.
    let planted =
        audit_dfm_planted(floating.view(), Mat3::IDENTITY, None, x1c_pla(), heap(), DfmPlant::SkipFloatingIslands).expect("planted");
    assert_eq!(planted.floating_islands.severity, DfmSeverity::Pass);

    // 2) Single watertight manifold upside-down J-hook whose hanging tip starts in mid-air at z = 10 mm!
    let jhook_cells = [
        // main column x=0, z=0..3
        (0, 0, 0),
        (0, 0, 1),
        (0, 0, 2),
        (0, 0, 3),
        // top bridge x=1..2, z=3
        (1, 0, 3),
        (2, 0, 3),
        // downward hanging prong x=2, z=2 down to z=1 (starts in mid-air at z=10 mm!)
        (2, 0, 2),
        (2, 0, 1),
    ];
    let jhook = TestMesh::from_voxels_mm(&jhook_cells, 10.0, 10.0, 10.0, 0, 0);
    let rep_j = audit_dfm(jhook.view(), x1c_pla(), heap()).expect("jhook audit");
    assert!(rep_j.watertight.watertight, "J-hook is one closed manifold solid");
    assert_eq!(rep_j.floating_islands.severity, DfmSeverity::Fail);
    assert_eq!(rep_j.floating_islands.island_count, 1);
}

#[test]
fn check5_bridge_span_vs_unsupported_flat_ceiling() {
    // 1) Short 10 mm bridge between two pillars (PLA max bridge = 25 mm -> Pass).
    let arch = |right: i16| {
        let mut cells = on_heap(Vec::new());
        for x in [0, right] {
            for z in 0..=2 {
                push(heap(), &mut cells, (x, 0, z)).expect("arch pillar");
            }
        }
        for x in 1..right {
            push(heap(), &mut cells, (x, 0, 2)).expect("arch span");
        }
        TestMesh::from_voxels_mm(&cells, 10.0, 10.0, 10.0, 0, 0)
    };
    let short_arch = arch(2);
    let rep_short = audit_dfm(short_arch.view(), x1c_pla(), heap()).expect("short arch");
    assert_eq!(rep_short.bridges.bridge_patches, 1);
    assert_eq!(rep_short.bridges.unsupported_ceilings, 0);
    assert_eq!(rep_short.bridges.severity, DfmSeverity::Pass);

    // 2) Long 40 mm bridge (exceeds PLA 25 mm limit -> Fail).
    let long_arch = arch(5);
    let rep_long = audit_dfm(long_arch.view(), x1c_pla(), heap()).expect("long arch");
    assert_eq!(rep_long.bridges.bridge_patches, 1);
    assert_eq!(rep_long.bridges.unsupported_ceilings, 0);
    assert!(rep_long.bridges.max_bridge_span > Length::mm(25.0));
    assert_eq!(rep_long.bridges.severity, DfmSeverity::Fail);

    // 3) Cantilevered inverted L-bracket -> unsupported flat ceiling (Fail).
    let l = inverted_l_bracket();
    let rep_l = audit_dfm(l.view(), x1c_pla(), heap()).expect("inverted L");
    assert_eq!(rep_l.bridges.unsupported_ceilings, 1);
    assert_eq!(rep_l.bridges.severity, DfmSeverity::Fail);
}

#[test]
fn check6_thin_wall_mesh_and_sdf_integration() {
    // 1) Mesh check: 0.4 mm thin plate vs PLA 0.8 mm min_wall.
    let thin = TestMesh::box_mm([20.0, 0.4, 20.0]);
    let rep = audit_dfm(thin.view(), x1c_pla(), heap()).expect("thin wall audit");
    assert_eq!(rep.min_wall.severity, DfmSeverity::Fail);
    assert!(rep.min_wall.min_measured_wall.expect("measured") < Length::mm(0.5));

    let planted = audit_dfm_planted(thin.view(), Mat3::IDENTITY, None, x1c_pla(), heap(), DfmPlant::SkipMinWall).expect("planted");
    assert_eq!(planted.min_wall.severity, DfmSeverity::Pass);

    // 2) Direct blaze_cad::min_wall SDF integration.
    let mut model = Model::new(ModelOpts { alloc: heap(), .. });
    for (width, name, expected) in [(0.4, "thin_fin", DfmSeverity::Fail), (10.0, "thick_block", DfmSeverity::Pass)] {
        let solid = model
            .graph()
            .cuboid(BoxOpts { size: [Length::mm(20.0), Length::mm(width), Length::mm(20.0)], .. })
            .expect("cuboid");
        let (_, part) = model.add(PartOpts { solid, name }).expect("add");
        let sdf = audit_min_wall_sdf(model.graph_ref(), &part, material_profile(MaterialId::Pla), heap()).expect("sdf");
        assert_eq!(sdf.severity, expected, "{name}");
    }
}

#[test]
fn wall_sampling_respects_the_ray_budget() {
    let cube = TestMesh::box_mm([20.0; 3]);
    for most_wall_samples in [0, 5, 12, 20] {
        let limits = PrintLimits { most_wall_samples, ..PrintLimits::SHIPPED };
        let report = audit_dfm(cube.view(), DfmOpts { limits, ..x1c_pla() }, heap()).expect("cube audit");
        assert_eq!(report.min_wall.samples_cast, most_wall_samples.min(12));
    }
}

#[test]
fn check7_tip_over_com_stability_caught_and_planted_control() {
    // Tall slender tower: 4x4 mm base, 100 mm tall -> com_height = 50 mm, margin = 2 mm, ratio = 25.0!
    let tower = TestMesh::box_mm([4.0, 4.0, 100.0]);
    let rep = audit_dfm(tower.view(), x1c_pla(), heap()).expect("tower");
    assert_eq!(rep.stability.severity, DfmSeverity::Fail);
    assert!(rep.stability.tip_over_ratio > 20.0);

    // Unbalanced overhanging L-block whose COM projects strictly outside its base footprint!
    let l = inverted_l_bracket();
    let rep_l = audit_dfm(l.view(), x1c_pla(), heap()).expect("unbalanced L");
    assert!(!rep_l.stability.com_inside_base, "COM of inverted L overhangs outside 0..10 mm stem");
    assert_eq!(rep_l.stability.severity, DfmSeverity::Fail);

    // Planted-bug control: SkipStability misses it.
    let planted = audit_dfm_planted(l.view(), Mat3::IDENTITY, None, x1c_pla(), heap(), DfmPlant::SkipStability).expect("planted");
    assert_eq!(planted.stability.severity, DfmSeverity::Pass);
}

#[test]
fn check8_multi_part_clearance_catches_tight_gap() {
    // Too tight: 0.05 mm gap between part 0 and part 1.
    let mut tight = TestMesh::box_mm([20.0; 3]);
    tight.add_box_mm(20.05, 0.0, 0.0, 40.05, 20.0, 20.0, 1, 0);
    let rep_tight = audit_dfm(tight.view(), x1c_pla(), heap()).expect("tight");
    assert_eq!(rep_tight.clearance.part_count, 2);
    assert_eq!(rep_tight.clearance.violations, 1);
    assert_eq!(rep_tight.clearance.severity, DfmSeverity::Fail);
    assert!(rep_tight.clearance.min_gap.expect("gap") < Length::mm(0.1));

    // Ample gap: 2.0 mm between part 0 and part 1.
    let mut loose = TestMesh::box_mm([20.0; 3]);
    loose.add_box_mm(22.0, 0.0, 0.0, 42.0, 20.0, 20.0, 1, 0);
    let rep_loose = audit_dfm(loose.view(), x1c_pla(), heap()).expect("loose");
    assert_eq!(rep_loose.clearance.violations, 0);
    assert_eq!(rep_loose.clearance.severity, DfmSeverity::Pass);

    // Also test multi-mesh `audit_assembly_dfm`.
    let a = TestMesh::box_mm([10.0; 3]);
    let mut b = TestMesh::default();
    b.add_box_mm(10.05, 0.0, 0.0, 20.05, 10.0, 10.0, 0, 0);
    let asm_clr = audit_assembly_dfm(&[a.view(), b.view()], x1c_pla(), heap()).expect("assembly clearance");
    assert_eq!(asm_clr.violations, 1);
    assert_eq!(asm_clr.severity, DfmSeverity::Fail);
}

#[test]
fn check9_ams_multicolor_swaps_purge_mass_and_time() {
    // Vertical color split (left half role 0, right half role 1 across 10 mm height = 50 layers -> ~50 swaps).
    let mut vert = TestMesh::box_mm([10.0, 20.0, 10.0]);
    vert.add_box_mm(12.0, 0.0, 0.0, 22.0, 20.0, 10.0, 1, 1);

    let rep_vert = audit_dfm(vert.view(), x1c_pla(), heap()).expect("vert ams");
    assert_eq!(rep_vert.ams.color_count, 2);
    assert!(rep_vert.ams.filament_swaps >= 49, "expected >=49 swaps, got {}", rep_vert.ams.filament_swaps);
    assert!(rep_vert.ams.purge_mass.as_g() > 4.0);
    assert!(rep_vert.ams.swap_time_s > 4000.0);
    assert!(rep_vert.ams.estimated_print_time_s > rep_vert.ams.extrusion_time_s);

    // Horizontal color stack (bottom role 0, top role 1) -> dramatically fewer swaps!
    let mut horiz = TestMesh::box_mm([20.0, 20.0, 5.0]);
    horiz.add_box_mm(0.0, 0.0, 5.2, 20.0, 20.0, 10.2, 1, 1);
    let rep_horiz = audit_dfm(horiz.view(), x1c_pla(), heap()).expect("horiz ams");
    assert_eq!(rep_horiz.ams.color_count, 2);
    assert!(rep_horiz.ams.filament_swaps <= 2, "expected <=2 swaps, got {}", rep_horiz.ams.filament_swaps);
    assert!(rep_horiz.ams.purge_mass.as_g() < rep_vert.ams.purge_mass.as_g());

    // Single-extruder printer refuses multi-color job.
    let rep_mono = audit_dfm(
        vert.view(),
        DfmOpts { printer: printer_profile(PrinterId::Voron02), material: material_profile(MaterialId::Pla), .. },
        heap(),
    )
    .expect("mono");
    assert_eq!(rep_mono.ams.severity, DfmSeverity::Fail);
}

#[test]
fn auto_orient_strictly_improves_inverted_l_bracket() {
    let l = inverted_l_bracket();

    let res = auto_orient(l.view(), OrientOpts { dfm: x1c_pla(), .. }, heap()).expect("auto_orient");
    assert!(res.candidates_evaluated >= 6);
    assert!(res.improved(), "auto_orient must improve inverted L: {}", Shown(&res));
    assert!(res.best_score < res.original_score);
    assert!(res.original_overhang_area.as_mm2() > 500.0);
    assert!(
        res.best_overhang_area.as_mm2() < 1.0,
        "expected ~0 overhang area after auto_orient, got {} mm^2",
        res.best_overhang_area.as_mm2()
    );
    assert_eq!(res.original_unsupported_ceilings, 1);
    assert_eq!(res.best_unsupported_ceilings, 0);

    // Re-auditing under `best_rotation` passes overhangs, ceilings, islands, and stability!
    let oriented_rep = audit_dfm_oriented(l.view(), res.best_rotation, x1c_pla(), heap()).expect("oriented audit");
    assert_eq!(oriented_rep.overhang.severity, DfmSeverity::Pass);
    assert_eq!(oriented_rep.bridges.severity, DfmSeverity::Pass);
    assert_eq!(oriented_rep.floating_islands.severity, DfmSeverity::Pass);
    assert_eq!(oriented_rep.stability.severity, DfmSeverity::Pass);

    // Planted-bug control: IdentityOnly fails to improve.
    let planted = auto_orient_planted(l.view(), OrientOpts { dfm: x1c_pla(), .. }, heap(), OrientPlant::IdentityOnly).expect("planted");
    assert!(!planted.improved());
    assert_eq!(planted.best_unsupported_ceilings, 1);
}

#[test]
fn heatmap_releases_buffers_on_allocation_failure() {
    let mesh = TestMesh::box_mm([20.0; 3]);
    let opts = HeatmapOpts { width: 16, height: 16, .. };
    let events = every_failure(&heap(), |allocator| -> Result<(), PrintError> {
        let erased = Erased::new(allocator);
        let alloc = erased.handle();
        let faces = classify_faces(mesh.view(), x1c_pla(), alloc, heap())?;
        let faces = LinearGuard::new(faces, |v| v.drop_with(alloc));
        face_colors_rgb(&faces, alloc)?.drop_with(alloc);
        face_colors_rgba(&faces, alloc)?.drop_with(alloc);
        render_heatmap_png(mesh.view(), &faces, opts, alloc, alloc)?.drop_with(alloc);
        Ok(())
    })
    .expect("all refusals propagate without leaking a heatmap buffer");
    assert!(events >= 5);
}

#[test]
fn heatmap_classification_and_png_determinism() {
    let l = inverted_l_bracket();
    let audits = on_heap(classify_faces(l.view(), x1c_pla(), heap(), heap()).expect("classify_faces"));
    assert_eq!(audits.len(), l.triangles.len());
    assert!(audits.iter().any(|a| a.severity == DfmSeverity::Pass && a.rgba == COLOR_PASS));
    assert!(
        audits
            .iter()
            .any(|a| a.severity == DfmSeverity::Fail && a.issue == FaceIssue::UnsupportedCeiling && a.rgba == COLOR_FAIL)
    );

    let rgb = on_heap(face_colors_rgb(&audits, heap()).expect("rgb"));
    let rgba = on_heap(face_colors_rgba(&audits, heap()).expect("rgba"));
    assert_eq!(rgb.len(), audits.len());
    assert_eq!(rgba.len(), audits.len());

    // Render from slightly below (+X, -Y, -Z) so the red unsupported underside AND green side walls are both visible.
    let render = || {
        render_heatmap_png(
            l.view(),
            &audits,
            HeatmapOpts { width: 96, height: 96, camera_dir: [1.0, -1.0, -0.6], .. },
            heap(),
            heap(),
        )
    };
    let png_a = on_heap(render().expect("png a"));
    let png_b = on_heap(render().expect("png b"));

    // Byte-for-byte deterministic PNG encoding!
    assert_eq!(png_a.as_slice(), png_b.as_slice());
    assert_eq!(&png_a[..8], &[0x89, b'P', b'N', b'G', 0x0D, 0x0A, 0x1A, 0x0A]);

    let decoded = on_heap(decode_png(&png_a, blaze_cad_out::Limits::SHIPPED, heap(), heap()).expect("valid PNG"));
    assert_eq!(decoded.width, 96);
    assert_eq!(decoded.height, 96);
    // Verify rendered image contains distinct green-dominant (pass) and red-dominant (fail) pixels!
    let mut green_px = 0u32;
    let mut red_px = 0u32;
    for px in decoded.pixels.chunks_exact(4) {
        if px[1] > px[0].saturating_add(40) && px[1] > px[2].saturating_add(20) {
            green_px += 1;
        }
        if px[0] > px[1].saturating_add(60) && px[0] > px[2].saturating_add(60) {
            red_px += 1;
        }
    }
    assert!(green_px > 50, "expected green pass pixels in heatmap, got {green_px}");
    assert!(red_px > 50, "expected red fail pixels in heatmap, got {red_px}");
}
