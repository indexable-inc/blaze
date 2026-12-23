//! Round-trip, validation, error-handling, and determinism tests for STEP AP214, 3MF OPC ZIP,
//! Wavefront OBJ read/write, Binary+ASCII STL reader, and 1200×900 4-View Blueprint SVG.

use blaze_cad_mesh::geom::P3;
use blaze_cad_mesh::{
    CheckOpts, MaterialRole, Mesh, MeshLimits, PartId, Soup, Twins, Verified, WeldOpts, check, mass_properties, weld,
};
use blaze_deflate::{InflateInto, Level, Limits as InflateLimits, MAX_RATIO, crc32};
use blaze_int::Int;
use blaze_own::{DropWith, LinearGuard, cap};

use crate::tests::{checked, discard, heap};
use crate::{
    Anisotropy, BlueprintError, BlueprintOpts, BlueprintUnit, DETERMINISTIC_TIMESTAMP, Encoding,
    GlbOpts, GlbReadError, GlbReadOpts, Limits, Material, MaterialTextures, Matrix, NormalBits,
    ObjOpts, ObjPart, ObjReadError, ObjReadOpts, ObjUnit, Part, Scene, Sheen, StepAxis, StepError,
    StepNamedShape, StepOpts, StepPrimitive, StepShape, StepUnit, StlFormat, StlOpts, StlReadError,
    StlReadOpts, StlUnit, ThreeMfCompression, ThreeMfError, ThreeMfOpts, ThreeMfPart, ThreeMfUnit,
    Transform, Transmission, Up, blueprint, glb, obj, read_glb, read_obj, read_obj_welded, read_stl,
    read_stl_ascii, read_stl_binary, read_stl_welded, step, step_mesh, step_primitive, stl, threemf,
    threemf_mesh,
};

#[test]
fn glb_preview_materials_keep_sparse_extensions_on_their_own_roles() {
    let base = Material { name: "paint", base_colour: [1.0; 4], metallic: 0.0, roughness: 0.5, .. };
    let materials = [
        base,
        Material {
            name: "glass",
            transmission: Some(Transmission {
                factor: 0.875,
                ior: 1.625,
                thickness: 0.125,
                attenuation_colour: [0.25, 0.5, 1.0],
                attenuation_distance: 2.0,
            }),
            ..base
        },
        Material { name: "plain", ..base },
        Material {
            name: "fabric",
            sheen: Some(Sheen { colour: [0.25, 0.5, 0.75], roughness: 0.625 }),
            anisotropy: Some(Anisotropy { strength: 0.5, rotation: -0.125 }),
            ..base
        },
    ];
    let scene = Scene { parts: &[], materials: &materials, .. };
    let limits = Limits::SHIPPED;
    let opts = GlbOpts { encoding: Encoding::Float, up: Up::Z, limits, alloc: heap(), scratch: heap() };
    let bytes = crate::guard(checked(glb(&scene, opts), "glb"), heap());
    let read = GlbReadOpts { up: Up::Z, limits, alloc: heap(), scratch: heap() };
    let loaded = crate::guard(checked(crate::glb_read::read_glb_with_materials(&bytes, read), "read materials"), heap());
    assert!(loaded.materials().eq(materials.iter().copied()));
}

#[test]
fn glb_nonuniform_grid_preserves_tangent_frame_and_linear_rgba() {
    use blaze_cad_mesh::{Columns, MeshView};

    let colours = [[0, 1, 2, 3], [127, 128, 129, 0], [255, 254, 253, 255]];
    let view = checked(MeshView::new(Columns {
        positions: &[[0.0; 3], [4.0, 0.0, 0.0], [0.0, 1.0, 0.0]],
        normals: &[[0.0, 0.0, 1.0]; 3],
        tangents: &[[0.6, 0.8, 0.0, -1.0]; 3],
        uvs: &[],
        colours: &colours,
        triangles: &[[0, 1, 2]],
        parts: &[PartId(0)],
        roles: &[MaterialRole(0)],
        creases: &[],
    }), "MeshView::new");
    let parts = [Part {
        name: "sheet",
        parent: None,
        transform: Transform::IDENTITY,
        mesh: Some(view),
        lods: &[],
        mass: None,
        joint: None,
        collider: None,
        ..
    }];
    let materials = [Material { name: "paint", base_colour: [1.0; 4], metallic: 0.0, roughness: 1.0, .. }];
    let scene = Scene { parts: &parts, materials: &materials, .. };
    let limits = Limits::SHIPPED;
    let encoding = Encoding::Quantized { normals: NormalBits::Eight };
    let bytes = crate::guard(checked(glb(&scene, GlbOpts { encoding, up: Up::Y, limits, alloc: heap(), scratch: heap() }), "glb"), heap());
    // Inspect the encoded direction independently of our reader. The BIN starts with three
    // 8-byte positions and three 4-byte normals. Applying the node scale must recover T.
    let json_len = u32::from_le_bytes(checked(bytes[12..16].try_into(), "four-byte field"));
    let at = 28 + blaze_int::idx(json_len) + 3 * (8 + 4);
    let tx = f32::from_le_bytes(checked(bytes[at..at + 4].try_into(), "four-byte field"));
    let ty = f32::from_le_bytes(checked(bytes[at + 4..at + 8].try_into(), "four-byte field"));
    assert!((4.0 * tx / ty - 0.75).abs() < 1e-6);

    let opts = GlbReadOpts { up: Up::Y, limits, alloc: heap(), scratch: heap() };
    let loaded = crate::guard(checked(read_glb(&bytes, opts), "read_glb"), heap());
    let Some(mesh) = loaded.parts[0].mesh.as_ref() else { panic!("missing sheet mesh") };
    let mesh = mesh.view();
    assert_eq!(mesh.colours(), Some(&colours[..]));
    let Some(tangents) = mesh.tangents() else { panic!("missing tangents") };
    for &[x, y, z, w] in tangents {
        assert!((x - 0.6).abs() < 1e-6 && (y - 0.8).abs() < 1e-6);
        assert_eq!([z, w], [0.0, -1.0]);
    }

    // An omitted material uses glTF defaults. Explicit indices still refer to the file palette.
    let json = checked(core::str::from_utf8(&bytes[20..20 + blaze_int::idx(json_len)]), "valid UTF-8");
    assert!(!json.contains("\"alphaMode\":\"BLEND\""));
    let copy = || crate::guard(checked(with alloc = heap() { bytes.try_clone_in() }, "copy GLB"), heap());
    let mut bad_tangent = copy();
    bad_tangent[at + 12..at + 16].fill(0);
    assert!(matches!(discard(read_glb(&bad_tangent, opts)), Err(GlbReadError::BadMesh { .. })));
    let material_key = "\"material\":";
    let Some(offset) = json.find(material_key) else { panic!("missing material key") };
    let material_at = 20 + offset;
    let mut implicit = copy();
    implicit[material_at + 1] = b'X';
    let implicit = crate::guard(checked(read_glb(&implicit, opts), "read_glb"), heap());
    assert_eq!(implicit.materials.len(), 2);
    let Some(mesh) = implicit.parts[0].mesh.as_ref() else { panic!("missing implicit material mesh") };
    assert_eq!(mesh.view().roles(), &[MaterialRole(1)]);
    assert_eq!(implicit.materials[0].metallic, 0.0);
    assert_eq!(implicit.materials[1].metallic, 1.0);
    assert_eq!(implicit.materials[1].textures, MaterialTextures::NONE);
    let mut bad_index = copy();
    bad_index[material_at + material_key.len()] = b'1';
    assert!(matches!(discard(read_glb(&bad_index, opts)), Err(GlbReadError::OutOfRange { .. })));

    // A reflected child can have the same name but cannot be folded as a positive grid.
    let key = "\"scale\":[";
    let Some(scale) = json.rfind(key) else { panic!("missing scale") };
    let first = scale + key.len();
    let Some(comma) = json[first..].find(',') else { panic!("missing scale separator") };
    let end = first + comma;
    let mut reflected = copy();
    reflected[20 + first..20 + end].fill(b' ');
    reflected[20 + first..22 + first].copy_from_slice(b"-1");
    let reflected = crate::guard(checked(read_glb(&reflected, opts), "read_glb"), heap());
    assert_eq!(reflected.parts.len(), 2);
    assert!(reflected.world_matrix(1).det() < 0.0);

    let mut unsupported = copy();
    let Some(extension) = json.rfind("KHR_mesh_quantization") else { panic!("missing quantization extension") };
    unsupported[20 + extension] = b'X';
    assert!(matches!(discard(read_glb(&unsupported, opts)), Err(GlbReadError::InvalidStructure { .. })));

    let mut invalid = copy();
    let factor = "\"roughnessFactor\":";
    let Some(offset) = json.find(factor) else { panic!("missing roughness factor") };
    invalid[20 + offset + factor.len()] = b'2';
    assert!(matches!(discard(read_glb(&invalid, opts)), Err(GlbReadError::InvalidStructure { .. })));
}

/// Build an exact verified closed box mesh `[0..dx] x [0..dy] x [0..dz]` in metres.
fn make_box_mesh(dx: f32, dy: f32, dz: f32) -> Mesh<'static> {
    let p: [P3; 8] = [
        [0.0, 0.0, 0.0],
        [dx, 0.0, 0.0],
        [dx, dy, 0.0],
        [0.0, dy, 0.0],
        [0.0, 0.0, dz],
        [dx, 0.0, dz],
        [dx, dy, dz],
        [0.0, dy, dz],
    ];
    let tris: [[usize; 3]; 12] = [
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
        [3, 7, 6],
        [3, 6, 2],
        // -X left
        [0, 4, 7],
        [0, 7, 3],
        // +X right
        [1, 2, 6],
        [1, 6, 5],
    ];
    let corners = tris.map(|[a, b, c]| [p[a], p[b], p[c]]);
    let roles = core::array::from_fn(|i| MaterialRole(if i < 6 { 0 } else { 1 }));
    weld_fixture(&corners, &roles, "box weld")
}

/// Build an exact verified regular-ish tetrahedron in metres.
fn make_tet_mesh() -> Mesh<'static> {
    let p: [P3; 4] = [
        [0.0, 0.0, 0.0],
        [0.02, 0.0, 0.0],
        [0.0, 0.02, 0.0],
        [0.0, 0.0, 0.02],
    ];
    let corners = [
        [p[0], p[2], p[1]],
        [p[0], p[1], p[3]],
        [p[1], p[2], p[3]],
        [p[2], p[0], p[3]],
    ];
    weld_fixture(&corners, &[MaterialRole(0); 4], "tet weld")
}

fn weld_fixture<const N: usize>(corners: &[[P3; 3]; N], roles: &[MaterialRole; N], label: &str) -> Mesh<'static> {
    checked(weld(
        Soup { corners, parts: &[PartId(0); N], roles },
        WeldOpts { twins: Twins::Keep, limits: MeshLimits::SHIPPED, alloc: heap(), scratch: heap() },
    ), label)
    .mesh
}

fn verify<'m>(mesh: &'m Mesh<'_>) -> Verified<'m> {
    checked(check(
        mesh.view(),
        CheckOpts { limits: MeshLimits::SHIPPED, scratch: heap() },
    ), "mesh should verify as closed manifold")
}

/// Validate ISO 10303-21 STEP AP214 grammar and sequential entity IDs `#1..=#N`.
fn assert_valid_step_ap214(bytes: &[u8]) -> &str {
    let text = checked(core::str::from_utf8(bytes), "STEP must be UTF-8");
    assert!(text.starts_with("ISO-10303-21;\nHEADER;\n"), "missing STEP header");
    assert!(text.ends_with("ENDSEC;\nEND-ISO-10303-21;\n"), "missing STEP footer");
    assert!(text.contains("AUTOMOTIVE_DESIGN"), "missing AP214 schema");
    assert!(text.contains(DETERMINISTIC_TIMESTAMP), "missing deterministic epoch timestamp");
    assert!(text.contains("ADVANCED_BREP_SHAPE_REPRESENTATION"), "missing B-Rep shape representation");
    assert!(text.contains("SHAPE_DEFINITION_REPRESENTATION"), "missing shape definition representation");

    let Some(header) = text.find("DATA;\n") else { panic!("missing DATA section") };
    let data_start = header + 6;
    let Some(end) = text[data_start..].find("ENDSEC;\n") else { panic!("missing DATA ENDSEC") };
    let data_end = data_start + end;
    let mut expected_id = 1u64;
    for line in text[data_start..data_end].lines() {
        assert!(line.starts_with('#'), "expected entity line: {line}");
        assert!(line.ends_with(';'), "entity line missing semicolon: {line}");
        let Some(eq) = line.find('=') else { panic!("missing '=' in entity") };
        let id: u64 = checked(line[1..eq].parse(), "entity id integer");
        assert_eq!(id, expected_id, "entity IDs must be strictly sequential");
        expected_id += 1;
    }
    assert!(expected_id > 10, "STEP DATA section unexpectedly sparse");
    text
}

// =========================================================================
// 1. STEP AP214 (Analytic + Faceted B-Rep)
// =========================================================================

fn step_opts(unit: StepUnit, name: &str) -> StepOpts<'static, 'static, '_> {
    StepOpts { unit, name, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. }
}

#[test]
fn step_analytic_primitives_all_five_surfaces_and_units() {
    let primitives = [
        ("box", StepPrimitive::Box { origin: [0.0, 0.0, 0.0], size: [0.04, 0.025, 0.015] }, "PLANE("),
        (
            "cyl",
            StepPrimitive::Cylinder { axis: StepAxis::STANDARD, radius: 0.01, height: 0.05 },
            "CYLINDRICAL_SURFACE(",
        ),
        ("sph", StepPrimitive::Sphere { center: [0.01, 0.02, 0.03], radius: 0.015 }, "SPHERICAL_SURFACE("),
        (
            "cone",
            StepPrimitive::Cone { axis: StepAxis::STANDARD, bottom_radius: 0.02, top_radius: 0.005, height: 0.03 },
            "CONICAL_SURFACE(",
        ),
        (
            "torus",
            StepPrimitive::Torus { axis: StepAxis::STANDARD, major_radius: 0.03, minor_radius: 0.008 },
            "TOROIDAL_SURFACE(",
        ),
    ];

    for (name, prim, expected_entity) in primitives {
        for unit in [StepUnit::Millimeter, StepUnit::Meter, StepUnit::Inch] {
            let write = || step_primitive(prim, step_opts(unit, name));
            let a = crate::guard(checked(write(), "step_primitive"), heap());
            let b = crate::guard(checked(write(), "step_primitive repeat"), heap());
            assert_eq!(a.as_slice(), b.as_slice(), "STEP output must be bit-identical");

            let text = assert_valid_step_ap214(&a);
            assert!(text.contains(expected_entity), "{name} missing {expected_entity}");
            assert!(text.contains("MANIFOLD_SOLID_BREP("), "{name} missing MANIFOLD_SOLID_BREP");
            assert!(text.contains("CLOSED_SHELL("), "{name} missing CLOSED_SHELL");
            match unit {
                StepUnit::Millimeter => assert!(text.contains("SI_UNIT(.MILLI.,.METRE.)")),
                StepUnit::Meter => assert!(text.contains("SI_UNIT($,.METRE.)")),
                StepUnit::Inch => assert!(text.contains("CONVERSION_BASED_UNIT('INCH'")),
            }
        }
    }
}

#[test]
fn step_faceted_verified_mesh_and_mixed_assembly() {
    let cube = make_box_mesh(0.04, 0.025, 0.015);
    let cube_v = verify(&cube);
    let tet = make_tet_mesh();
    let tet_v = verify(&tet);

    let tet_stp = crate::guard(checked(step_mesh(&tet_v, step_opts(StepUnit::Millimeter, "tetra")), "step_mesh tet"), heap());
    let text = assert_valid_step_ap214(&tet_stp);
    assert_eq!(text.matches("VERTEX_POINT(").count(), 4);
    assert_eq!(text.matches("EDGE_CURVE(").count(), 6);
    assert_eq!(text.matches("ADVANCED_FACE(").count(), 4);

    // Mixed multi-body assembly combining analytic surfaces and a verified faceted mesh.
    let shapes = [
        StepNamedShape {
            name: "shaft",
            shape: StepShape::Analytic(StepPrimitive::Cylinder {
                axis: StepAxis::STANDARD,
                radius: 0.006,
                height: 0.04,
            }),
        },
        StepNamedShape {
            name: "ring",
            shape: StepShape::Analytic(StepPrimitive::Torus {
                axis: StepAxis::STANDARD,
                major_radius: 0.02,
                minor_radius: 0.004,
            }),
        },
        StepNamedShape { name: "housing", shape: StepShape::Mesh(&cube_v) },
    ];
    let asm = crate::guard(checked(step(&shapes, step_opts(StepUnit::Millimeter, "assembly")), "step assembly"), heap());
    let asm_text = assert_valid_step_ap214(&asm);
    assert_eq!(asm_text.matches("MANIFOLD_SOLID_BREP(").count(), 3);
    assert!(asm_text.contains("CYLINDRICAL_SURFACE("));
    assert!(asm_text.contains("TOROIDAL_SURFACE("));
    assert_eq!(asm_text.matches("ADVANCED_FACE(").count(), 3 + 1 + 12);
}

#[test]
fn step_refuses_invalid_inputs() {
    assert_eq!(discard(step(&[], step_opts(StepUnit::Millimeter, "x"))), Err(StepError::EmptyShapes));
    for (name, primitive) in [
        ("c", StepPrimitive::Cone { axis: StepAxis::STANDARD, bottom_radius: 0.01, top_radius: 0.01, height: 0.02 }),
        ("t", StepPrimitive::Torus { axis: StepAxis::STANDARD, major_radius: 0.005, minor_radius: 0.01 }),
    ] {
        assert!(matches!(
            discard(step_primitive(primitive, step_opts(StepUnit::Millimeter, name))),
            Err(StepError::InvalidPrimitive { shape: 0, .. })
        ));
    }
    assert!(matches!(
        discard(step_primitive(
            StepPrimitive::Sphere { center: [0.0; 3], radius: 0.01 },
            StepOpts {
                name: "s",
                unit: StepUnit::Millimeter,
                limits: Limits::SHIPPED,
                max_bytes: 64,
                alloc: heap(),
                scratch: heap(),
            },
        )),
        Err(StepError::TooLarge { .. })
    ));
}

// =========================================================================
// 2. 3MF OPC ZIP + XML (Multi-Part & AMS Colors)
// =========================================================================

struct GuardedDecodedEntry<'a, F: FnOnce(cap::Vec<u8>)> {
    name: &'a str,
    data: LinearGuard<cap::Vec<u8>, F>,
}

/// Independent strict ZIP reader verifying LFH, CDH, EOCD, fixed DOS timestamps == 0, and CRC-32.
fn parse_and_verify_zip(zip: &[u8]) -> [GuardedDecodedEntry<'_, impl FnOnce(cap::Vec<u8>)>; 3] {
    assert!(zip.len() >= 22, "ZIP too short for EOCD");
    let eocd = zip.len() - 22;
    assert_eq!(u32::from_le_bytes([zip[eocd], zip[eocd + 1], zip[eocd + 2], zip[eocd + 3]]), 0x0605_4b50);
    let total_entries = u16::from_le_bytes([zip[eocd + 10], zip[eocd + 11]]);
    let cd_size = blaze_int::idx(u32::from_le_bytes([zip[eocd + 12], zip[eocd + 13], zip[eocd + 14], zip[eocd + 15]]));
    let cd_off = blaze_int::idx(u32::from_le_bytes([zip[eocd + 16], zip[eocd + 17], zip[eocd + 18], zip[eocd + 19]]));
    assert_eq!(cd_off + cd_size, eocd, "CD must end exactly at EOCD");

    assert_eq!(total_entries, 3, "3MF archive entry count");
    let mut cd_pos = cd_off;
    let out = core::array::from_fn(|_| {
        assert_eq!(u32::from_le_bytes([zip[cd_pos], zip[cd_pos + 1], zip[cd_pos + 2], zip[cd_pos + 3]]), 0x0201_4b50);
        let method = u16::from_le_bytes([zip[cd_pos + 10], zip[cd_pos + 11]]);
        let mod_time = u16::from_le_bytes([zip[cd_pos + 12], zip[cd_pos + 13]]);
        let mod_date = u16::from_le_bytes([zip[cd_pos + 14], zip[cd_pos + 15]]);
        assert_eq!(mod_time, 0, "CDH DOS mod time must be 0");
        assert_eq!(mod_date, 0, "CDH DOS mod date must be 0");
        let want_crc = u32::from_le_bytes([zip[cd_pos + 16], zip[cd_pos + 17], zip[cd_pos + 18], zip[cd_pos + 19]]);
        let comp_len = blaze_int::idx(u32::from_le_bytes([zip[cd_pos + 20], zip[cd_pos + 21], zip[cd_pos + 22], zip[cd_pos + 23]]));
        let uncomp_len = blaze_int::idx(u32::from_le_bytes([zip[cd_pos + 24], zip[cd_pos + 25], zip[cd_pos + 26], zip[cd_pos + 27]]));
        let name_len = usize::from(u16::from_le_bytes([zip[cd_pos + 28], zip[cd_pos + 29]]));
        let lfh_off = blaze_int::idx(u32::from_le_bytes([zip[cd_pos + 42], zip[cd_pos + 43], zip[cd_pos + 44], zip[cd_pos + 45]]));
        let name = checked(core::str::from_utf8(&zip[cd_pos + 46..cd_pos + 46 + name_len]), "valid UTF-8");
        cd_pos += 46 + name_len;

        // Verify matching Local File Header.
        assert_eq!(u32::from_le_bytes([zip[lfh_off], zip[lfh_off + 1], zip[lfh_off + 2], zip[lfh_off + 3]]), 0x0403_4b50);
        assert_eq!(u16::from_le_bytes([zip[lfh_off + 10], zip[lfh_off + 11]]), 0, "LFH DOS time must be 0");
        assert_eq!(u16::from_le_bytes([zip[lfh_off + 12], zip[lfh_off + 13]]), 0, "LFH DOS date must be 0");
        let lfh_name_len = usize::from(u16::from_le_bytes([zip[lfh_off + 26], zip[lfh_off + 27]]));
        assert_eq!(&zip[lfh_off + 30..lfh_off + 30 + lfh_name_len], name.as_bytes());
        let payload = &zip[lfh_off + 30 + lfh_name_len..lfh_off + 30 + lfh_name_len + comp_len];

        let decoded = match method {
            0 => crate::guard(checked(with alloc = heap() { cap::Vec::try_from_slice(payload) }, "copy ZIP entry"), heap()),
            8 => {
                let limits = InflateLimits { most_out: 1 << 24, most_ratio: MAX_RATIO, most_header: 0 };
                assert!(uncomp_len.widen_to::<u64>() <= limits.most_out);
                let mut data = crate::guard(
                    checked(with alloc = heap() { cap::Vec::try_from_elem(0u8, uncomp_len) }, "ZIP entry"),
                    heap(),
                );
                let mut decoder = InflateInto::new(limits);
                let fed = checked(decoder.feed(payload, &mut data), "inflate ZIP entry");
                checked(decoder.finish(), "finish ZIP entry");
                assert_eq!(fed.consumed, payload.len(), "trailing ZIP bytes");
                assert!(decoder.tail().is_empty(), "trailing ZIP bytes in decoder");
                assert_eq!(decoder.written(), uncomp_len.widen_to::<u64>());
                data
            }
            other => panic!("unexpected ZIP compression method {other}"),
        };
        assert_eq!(decoded.len(), uncomp_len, "uncompressed length mismatch for {name}");
        assert_eq!(crc32(&decoded), want_crc, "CRC-32 mismatch for {name}");
        GuardedDecodedEntry { name, data: decoded }
    });
    assert_eq!(cd_pos, eocd, "extra bytes in CD");
    out
}

fn threemf_opts(unit: ThreeMfUnit, title: &str) -> ThreeMfOpts<'static, 'static, '_> {
    ThreeMfOpts { unit, title, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. }
}

#[test]
fn threemf_multipart_ams_colors_zip_crc_xml_and_determinism() {
    let cube = make_box_mesh(0.02, 0.02, 0.02);
    let cube_v = verify(&cube);
    let tet = make_tet_mesh();
    let tet_v = verify(&tet);

    let role_palette = [[0x11, 0x22, 0x33, 0xFF], [0xAA, 0xBB, 0xCC, 0x80]];
    let shifted = Matrix { linear: Matrix::IDENTITY.linear, translation: [0.03, 0.0, 0.0] };
    let parts = [
        ThreeMfPart {
            name: "base_plate",
            mesh: &cube_v,
            color: Some([0xFF, 0x00, 0x00, 0xFF]),
            role_colors: &role_palette,
            transform: None,
        },
        ThreeMfPart {
            name: "accent_cap",
            mesh: &tet_v,
            color: Some([0x00, 0xAA, 0xFF, 0xCC]),
            role_colors: &[],
            transform: Some(shifted),
        },
    ];

    for compression in [ThreeMfCompression::Deflate(Level::Fast), ThreeMfCompression::Stored] {
        let write = || {
            threemf(&parts, ThreeMfOpts { compression, ..threemf_opts(ThreeMfUnit::Millimeter, "AMS Dual Plate") })
        };
        let a = crate::guard(checked(write(), "threemf"), heap());
        let b = crate::guard(checked(write(), "threemf repeat"), heap());
        assert_eq!(a.as_slice(), b.as_slice(), "3MF archive must be bit-identical");

        let entries = parse_and_verify_zip(&a);
        assert_eq!(entries.len(), 3);
        assert_eq!(entries[0].name, "[Content_Types].xml");
        assert_eq!(entries[1].name, "_rels/.rels");
        assert_eq!(entries[2].name, "3D/3dmodel.model");

        let model = checked(core::str::from_utf8(&entries[2].data), "model xml utf8");
        assert!(model.contains("unit=\"millimeter\""));
        assert!(model.contains("xmlns:m=\"http://schemas.microsoft.com/3dmanufacturing/material/2015/02\""));
        assert!(model.contains("<m:colorgroup id=\"1\">"));
        assert!(model.contains("<m:color color=\"#FF0000\"/>"));
        assert!(model.contains("<m:color color=\"#00AAFFCC\"/>"));
        assert!(model.contains("<m:color color=\"#112233\"/>"));
        assert!(model.contains("<m:color color=\"#AABBCC80\"/>"));
        assert!(model.contains("name=\"base_plate\""));
        assert!(model.contains("name=\"accent_cap\""));
        assert!(model.contains("transform=\"1 0 0 0 1 0 0 0 1 30 0 0\""));
    }
}

#[test]
fn threemf_inch_and_error_cases() {
    let tet = make_tet_mesh();
    let tet_v = verify(&tet);
    let zip = crate::guard(checked(threemf_mesh(&tet_v, threemf_opts(ThreeMfUnit::Inch, "Inch Part")), "threemf inch"), heap());
    let entries = parse_and_verify_zip(&zip);
    let model = checked(core::str::from_utf8(&entries[2].data), "valid UTF-8");
    assert!(model.contains("unit=\"inch\""));

    assert_eq!(discard(threemf(&[], threemf_opts(ThreeMfUnit::Millimeter, ""))), Err(ThreeMfError::EmptyParts));
    let singular = Matrix { linear: [[0.0; 3]; 3], translation: [0.0; 3] };
    assert_eq!(
        discard(threemf(
            &[ThreeMfPart { name: "bad", mesh: &tet_v, color: None, role_colors: &[], transform: Some(singular) }],
            threemf_opts(ThreeMfUnit::Millimeter, ""),
        )),
        Err(ThreeMfError::SingularTransform { part: 0 })
    );
}

// =========================================================================
// 3. Wavefront OBJ Writer & Reader
// =========================================================================

fn obj_read_opts(unit: ObjUnit) -> ObjReadOpts<'static, 'static> {
    ObjReadOpts { unit, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. }
}

#[test]
fn obj_roundtrip_verified_mesh_and_materials() {
    let cube = make_box_mesh(0.04, 0.025, 0.015);
    let cube_v = verify(&cube);
    let orig_props = mass_properties(&cube_v);

    for unit in [ObjUnit::Meter, ObjUnit::Millimeter, ObjUnit::Inch] {
        let parts = [ObjPart {
            name: "chassis",
            mesh: cube_v.view(),
            material_names: &["anodized_black", "brushed_steel"],
        }];
        let write = || {
            obj(
                &parts,
                ObjOpts { title: "Chassis Test", unit, mtllib: "chassis.mtl", limits: Limits::SHIPPED, alloc: heap(), .. },
            )
        };
        let bytes_a = crate::guard(checked(write(), "obj write"), heap());
        let bytes_b = crate::guard(checked(write(), "obj write repeat"), heap());
        assert_eq!(bytes_a.as_slice(), bytes_b.as_slice(), "OBJ export must be bit-identical");

        let text = checked(core::str::from_utf8(&bytes_a), "valid UTF-8");
        assert!(text.contains("mtllib chassis.mtl\n"));
        assert!(text.contains("usemtl anodized_black\n"));
        assert!(text.contains("usemtl brushed_steel\n"));

        let loaded = checked(read_obj(&bytes_a, obj_read_opts(unit)), "obj read");
        let counts = (loaded.corners.len(), loaded.role_count);
        loaded.drop_with(heap());
        assert_eq!(counts, (12, 2));

        let welded = checked(read_obj_welded(&bytes_a, obj_read_opts(unit)), "obj read welded");
        let round_v = verify(&welded.mesh);
        let round_props = mass_properties(&round_v);
        assert_eq!(round_v.view().triangle_count(), 12);
        assert!((round_props.volume.as_m3() - orig_props.volume.as_m3()).abs() < 1e-9);
        assert!((round_props.area.as_m2() - orig_props.area.as_m2()).abs() < 1e-8);
    }
}

#[test]
fn obj_reader_supports_negative_indices_quads_uvs_and_rejects_corrupt() {
    let quad_obj = b"# Quad face + negative indices + UVs\r\n\
v 0 0 0\r\n\
v 1 0 0\r\n\
v 1 1 0\r\n\
v 0 1 0\r\n\
vt 0 0\r\n\
vt 1 0\r\n\
vt 1 1\r\n\
vt 0 1\r\n\
vn 0 0 1\r\n\
f -4/-4/-1 -3/-3/-1 -2/-2/-1 -1/-1/-1\r\n";

    let loaded = crate::guard(checked(read_obj(quad_obj, obj_read_opts(ObjUnit::Meter)), "read quad obj"), heap());
    assert_eq!(loaded.corners.len(), 2, "quad fan-triangulates to 2 triangles");
    assert!(loaded.corner_uvs[0].is_some());
    assert!(loaded.corner_normals[0].is_some());

    // Error handling: zero index, out of range, degenerate face, NaN, oversized.
    assert_eq!(
        discard(read_obj(b"v 0 0 0\nv 1 0 0\nv 0 1 0\nf 0 1 2\n", obj_read_opts(ObjUnit::Meter))),
        Err(ObjReadError::ZeroIndex { line: 4 })
    );
    assert!(matches!(
        discard(read_obj(b"v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 99\n", obj_read_opts(ObjUnit::Meter))),
        Err(ObjReadError::IndexOutOfRange { line: 4, index: 99, len: 3 })
    ));
    assert_eq!(
        discard(read_obj(b"v 0 0 0\nv 1 0 0\nf 1 2\n", obj_read_opts(ObjUnit::Meter))),
        Err(ObjReadError::DegenerateFace { line: 3, corners: 2 })
    );
    assert_eq!(
        discard(read_obj(b"v NaN 0 0\n", obj_read_opts(ObjUnit::Meter))),
        Err(ObjReadError::BadFloat { line: 1 })
    );
    assert!(matches!(
        discard(read_obj(quad_obj, ObjReadOpts { max_triangles: 1, ..obj_read_opts(ObjUnit::Meter) })),
        Err(ObjReadError::TooManyTriangles { triangles: 2, most: 1 })
    ));
}

// =========================================================================
// 4. Binary & ASCII STL Reader
// =========================================================================

fn stl_read_opts(unit: StlUnit) -> StlReadOpts<'static> {
    StlReadOpts { unit, limits: Limits::SHIPPED, alloc: heap(), .. }
}

#[test]
fn stl_binary_and_ascii_roundtrip() {
    let cube = make_box_mesh(0.04, 0.025, 0.015);
    let cube_v = verify(&cube);
    let orig_props = mass_properties(&cube_v);

    for unit in [StlUnit::Millimetres, StlUnit::Metres] {
        let bin = crate::guard(checked(stl(
            &cube_v,
            StlOpts { title: "cube", unit, limits: Limits::SHIPPED, alloc: heap() },
        ), "binary stl write"), heap());
        let loaded = checked(read_stl(&bin, stl_read_opts(unit)), "binary stl read");
        let details = (loaded.format, loaded.corners.len());
        loaded.drop_with(heap());
        assert_eq!(details, (StlFormat::Binary, 12));

        let welded = checked(read_stl_welded(&bin, stl_read_opts(unit), heap()), "binary stl weld");
        let round_v = verify(&welded.mesh);
        let props = mass_properties(&round_v);
        assert!((props.volume.as_m3() - orig_props.volume.as_m3()).abs() < 1e-9);
    }

    // Binary STL whose 80-byte header starts with "solid " must STILL decode as Binary!
    let mut tricky_bin = crate::guard(checked(stl(
        &cube_v,
        StlOpts { title: "tricky", unit: StlUnit::Metres, limits: Limits::SHIPPED, alloc: heap() },
    ), "stl write"), heap());
    tricky_bin[0..6].copy_from_slice(b"solid ");
    let loaded_tricky = checked(read_stl(&tricky_bin, stl_read_opts(StlUnit::Metres)), "tricky binary stl");
    let tricky_details = (loaded_tricky.format, loaded_tricky.corners.len());
    loaded_tricky.drop_with(heap());
    assert_eq!(tricky_details, (StlFormat::Binary, 12));

    // ASCII STL round-trip of a tetrahedron (with scientific notation + leading '+' + CRLF).
    let ascii = b"solid tetra\r\n\
  facet normal 0 0 -1\r\n\
    outer loop\r\n\
      vertex +0.0 0.0 0.0\r\n\
      vertex 0.0 2.0e+1 0.0\r\n\
      vertex 20.0 0.0 0.0\r\n\
    endloop\r\n\
  endfacet\r\n\
  facet normal 0 -1 0\r\n\
    outer loop\r\n\
      vertex 0 0 0\r\n\
      vertex 20 0 0\r\n\
      vertex 0 0 20\r\n\
    endloop\r\n\
  endfacet\r\n\
  facet normal 0.57735 0.57735 0.57735\r\n\
    outer loop\r\n\
      vertex 20 0 0\r\n\
      vertex 0 20 0\r\n\
      vertex 0 0 20\r\n\
    endloop\r\n\
  endfacet\r\n\
  facet normal -1 0 0\r\n\
    outer loop\r\n\
      vertex 0 20 0\r\n\
      vertex 0 0 0\r\n\
      vertex 0 0 20\r\n\
    endloop\r\n\
  endfacet\r\n\
endsolid tetra\r\n";

    let loaded_ascii = checked(read_stl(ascii, stl_read_opts(StlUnit::Millimetres)), "ascii stl read");
    let ascii_details = (loaded_ascii.format, loaded_ascii.corners.len());
    loaded_ascii.drop_with(heap());
    assert_eq!(ascii_details, (StlFormat::Ascii, 4));

    let welded_ascii = checked(read_stl_welded(ascii, stl_read_opts(StlUnit::Millimetres), heap()), "ascii stl weld");
    let v_ascii = verify(&welded_ascii.mesh);
    let tet_vol = mass_properties(&v_ascii).volume.as_mm3();
    let expected_vol = (20.0 * 20.0 * 20.0) / 6.0;
    assert!((tet_vol - expected_vol).abs() < 1e-3, "got {tet_vol}, want {expected_vol}");
}

#[test]
fn stl_reader_rejects_corrupt_and_oversized() {
    assert!(matches!(
        discard(read_stl_binary(b"short", stl_read_opts(StlUnit::Metres))),
        Err(StlReadError::Truncated { want: 84, got: 5 })
    ));
    let mut bad_len = [0u8; 84];
    bad_len[80..84].copy_from_slice(&5u32.to_le_bytes());
    assert_eq!(
        discard(read_stl_binary(&bad_len, stl_read_opts(StlUnit::Metres))),
        Err(StlReadError::LengthMismatch { declared: 5, actual_bytes: 84 })
    );
    assert_eq!(
        discard(read_stl_ascii(
            b"solid broken\nfacet normal 0 0 1\nouter loop\nvertex 0 0 0\nendloop\nendfacet\nendsolid\n",
            stl_read_opts(StlUnit::Metres),
        )),
        Err(StlReadError::Syntax { line: 5, expected: "vertex" })
    );
    assert!(matches!(
        discard(read_stl_ascii(
            b"solid empty\nendsolid empty\n",
            stl_read_opts(StlUnit::Metres),
        )),
        Err(StlReadError::Empty)
    ));
}

// =========================================================================
// 5. 1200x900 4-View Dimensioned Engineering Blueprint SVG
// =========================================================================

fn blueprint_opts(unit: BlueprintUnit, part_name: &str) -> BlueprintOpts<'static, 'static, '_> {
    BlueprintOpts { unit, part_name, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. }
}

#[test]
fn blueprint_four_view_dimensions_title_block_and_determinism() {
    let prism = make_box_mesh(0.04, 0.025, 0.015);
    let prism_v = verify(&prism);

    let write = || {
        blueprint(&prism_v, blueprint_opts(BlueprintUnit::Millimeter, "Bracket <A&B>\u{fffe}\u{ffff}X"))
    };
    let svg_a = crate::guard(checked(write(), "blueprint mm"), heap());
    let svg_b = crate::guard(checked(write(), "blueprint mm repeat"), heap());
    assert_eq!(svg_a.as_slice(), svg_b.as_slice(), "Blueprint SVG must be bit-identical on double emit");

    let text = checked(core::str::from_utf8(&svg_a), "blueprint utf8");
    assert!(text.starts_with("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"));
    assert!(text.contains("width=\"1200\" height=\"900\" viewBox=\"0 0 1200 900\""));
    assert!(text.ends_with("</svg>\n"));

    // All 4 views present with non-empty visible edge geometry.
    for view_id in ["id=\"view-top\"", "id=\"view-iso\"", "id=\"view-front\"", "id=\"view-right\""] {
        assert!(text.contains(view_id), "missing {view_id}");
    }
    assert_eq!(text.matches("class=\"visible-edges\" d=\"M ").count(), 4, "all 4 views must emit visible edges");

    // Dimension arrows & exact W x D x H values (40 x 25 x 15 mm).
    assert!(text.contains("marker-start=\"url(#arrow-start)\""));
    assert!(text.contains("marker-end=\"url(#arrow-end)\""));
    assert!(text.contains("40.00 mm"));
    assert!(text.contains("25.00 mm"));
    assert!(text.contains("15.00 mm"));

    // ISO Title Block contents: escaped name, verified status, dims, exact volume (15000 mm^3), area (3950 mm^2), 12 tris.
    assert!(text.contains("id=\"title-block\""));
    assert!(text.contains("Bracket &lt;A&amp;B&gt;  X"));
    assert!(text.contains("VERIFIED (MANIFOLD SOLID)"));
    assert!(text.contains("40.00 x 25.00 x 15.00 mm"));
    assert!(text.contains("15000.00 mm^3"));
    assert!(text.contains("3950.00 mm^2"));
    assert!(text.contains(">12</text>"));

    // Imperial inches mode.
    let svg_in = crate::guard(checked(blueprint(
        &prism_v,
        blueprint_opts(BlueprintUnit::Inch, "Imperial Block"),
    ), "blueprint inch"), heap());
    let text_in = checked(core::str::from_utf8(&svg_in), "valid UTF-8");
    assert!(text_in.contains("IMPERIAL INCHES"));
    assert!(text_in.contains("in^3"));
    assert!(text_in.contains("in^2"));

    // Refusals.
    assert_eq!(
        discard(blueprint(&prism_v, BlueprintOpts { crease_cos: 1.5, ..blueprint_opts(BlueprintUnit::Millimeter, "bad") })),
        Err(BlueprintError::BadCreaseThreshold)
    );
    assert!(matches!(
        discard(blueprint(&prism_v, BlueprintOpts { max_bytes: 100, ..blueprint_opts(BlueprintUnit::Millimeter, "cap") })),
        Err(BlueprintError::TooLarge { .. })
    ));
}
