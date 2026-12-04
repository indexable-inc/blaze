//! Round-trip, validation, error-handling, and determinism tests for STEP AP214, 3MF OPC ZIP,
//! Wavefront OBJ read/write, Binary+ASCII STL reader, and 1200×900 4-View Blueprint SVG.

use std::string::String;
use std::vec;
use std::vec::Vec as StdVec;

use blaze_cad_mesh::geom::P3;
use blaze_cad_mesh::{
    CheckOpts, MaterialRole, Mesh, MeshLimits, PartId, Soup, Twins, Verified, WeldOpts, check, mass_properties, weld,
};
use blaze_deflate::{Level, Limits as InflateLimits, MAX_RATIO, crc32, inflate};
use blaze_own::Alloc;

use crate::*;

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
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
    let mut corners: StdVec<[P3; 3]> = StdVec::new();
    let mut parts: StdVec<PartId> = StdVec::new();
    let mut roles: StdVec<MaterialRole> = StdVec::new();
    for (i, &[a, b, c]) in tris.iter().enumerate() {
        corners.push([p[a], p[b], p[c]]);
        parts.push(PartId(0));
        roles.push(MaterialRole(if i < 6 { 0 } else { 1 }));
    }
    let soup = Soup { corners: &corners, parts: &parts, roles: &roles };
    let welded = weld(
        soup,
        WeldOpts { twins: Twins::Keep, limits: MeshLimits::SHIPPED, alloc: heap(), scratch: heap() },
    )
    .expect("box weld");
    welded.mesh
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
    let parts = [PartId(0); 4];
    let roles = [MaterialRole(0); 4];
    let soup = Soup { corners: &corners, parts: &parts, roles: &roles };
    let welded = weld(
        soup,
        WeldOpts { twins: Twins::Keep, limits: MeshLimits::SHIPPED, alloc: heap(), scratch: heap() },
    )
    .expect("tet weld");
    welded.mesh
}

fn verify<'m>(mesh: &'m Mesh<'_>) -> Verified<'m> {
    check(
        mesh.view(),
        CheckOpts { limits: MeshLimits::SHIPPED, scratch: heap() },
    )
    .expect("mesh should verify as closed manifold")
}

/// Validate ISO 10303-21 STEP AP214 grammar and sequential entity IDs `#1..=#N`.
fn assert_valid_step_ap214(bytes: &[u8]) -> &str {
    let text = core::str::from_utf8(bytes).expect("STEP must be UTF-8");
    assert!(text.starts_with("ISO-10303-21;\nHEADER;\n"), "missing STEP header");
    assert!(text.ends_with("ENDSEC;\nEND-ISO-10303-21;\n"), "missing STEP footer");
    assert!(text.contains("AUTOMOTIVE_DESIGN"), "missing AP214 schema");
    assert!(text.contains(DETERMINISTIC_TIMESTAMP), "missing deterministic epoch timestamp");
    assert!(text.contains("ADVANCED_BREP_SHAPE_REPRESENTATION"), "missing B-Rep shape representation");
    assert!(text.contains("SHAPE_DEFINITION_REPRESENTATION"), "missing shape definition representation");

    let data_start = text.find("DATA;\n").expect("missing DATA section") + 6;
    let data_end = text[data_start..].find("ENDSEC;\n").expect("missing DATA ENDSEC") + data_start;
    let mut expected_id = 1u64;
    for line in text[data_start..data_end].lines() {
        assert!(line.starts_with('#'), "expected entity line: {line}");
        assert!(line.ends_with(';'), "entity line missing semicolon: {line}");
        let eq = line.find('=').expect("missing '=' in entity");
        let id: u64 = line[1..eq].parse().expect("entity id integer");
        assert_eq!(id, expected_id, "entity IDs must be strictly sequential");
        expected_id += 1;
    }
    assert!(expected_id > 10, "STEP DATA section unexpectedly sparse");
    text
}

// =========================================================================
// 1. STEP AP214 (Analytic + Faceted B-Rep)
// =========================================================================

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
            let a = step_primitive(
                prim,
                StepOpts { name, unit, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
            )
            .expect("step_primitive");
            let b = step_primitive(
                prim,
                StepOpts { name, unit, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
            )
            .expect("step_primitive repeat");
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

    let tet_stp = step_mesh(
        &tet_v,
        StepOpts {
            name: "tetra",
            unit: StepUnit::Millimeter,
            limits: Limits::SHIPPED,
            alloc: heap(),
            scratch: heap(),
            ..
        },
    )
    .expect("step_mesh tet");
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
    let asm = step(
        &shapes,
        StepOpts {
            name: "assembly",
            unit: StepUnit::Millimeter,
            limits: Limits::SHIPPED,
            alloc: heap(),
            scratch: heap(),
            ..
        },
    )
    .expect("step assembly");
    let asm_text = assert_valid_step_ap214(&asm);
    assert_eq!(asm_text.matches("MANIFOLD_SOLID_BREP(").count(), 3);
    assert!(asm_text.contains("CYLINDRICAL_SURFACE("));
    assert!(asm_text.contains("TOROIDAL_SURFACE("));
    assert_eq!(asm_text.matches("ADVANCED_FACE(").count(), 3 + 1 + 12);
}

#[test]
fn step_refuses_invalid_inputs() {
    let empty: [StepNamedShape<'_>; 0] = [];
    assert_eq!(
        step(
            &empty,
            StepOpts { name: "x", unit: StepUnit::Millimeter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        ),
        Err(StepError::EmptyShapes)
    );
    assert!(matches!(
        step_primitive(
            StepPrimitive::Cone { axis: StepAxis::STANDARD, bottom_radius: 0.01, top_radius: 0.01, height: 0.02 },
            StepOpts { name: "c", unit: StepUnit::Millimeter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        ),
        Err(StepError::InvalidPrimitive { shape: 0, .. })
    ));
    assert!(matches!(
        step_primitive(
            StepPrimitive::Torus { axis: StepAxis::STANDARD, major_radius: 0.005, minor_radius: 0.01 },
            StepOpts { name: "t", unit: StepUnit::Millimeter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        ),
        Err(StepError::InvalidPrimitive { shape: 0, .. })
    ));
    assert!(matches!(
        step_primitive(
            StepPrimitive::Sphere { center: [0.0; 3], radius: 0.01 },
            StepOpts {
                name: "s",
                unit: StepUnit::Millimeter,
                limits: Limits::SHIPPED,
                max_bytes: 64,
                alloc: heap(),
                scratch: heap(),
            },
        ),
        Err(StepError::TooLarge { .. })
    ));
}

// =========================================================================
// 2. 3MF OPC ZIP + XML (Multi-Part & AMS Colors)
// =========================================================================

struct ZipDecodedEntry {
    name: String,
    data: StdVec<u8>,
}

/// Independent strict ZIP reader verifying LFH, CDH, EOCD, fixed DOS timestamps == 0, and CRC-32.
fn parse_and_verify_zip(zip: &[u8]) -> StdVec<ZipDecodedEntry> {
    assert!(zip.len() >= 22, "ZIP too short for EOCD");
    let eocd = zip.len() - 22;
    assert_eq!(u32::from_le_bytes([zip[eocd], zip[eocd + 1], zip[eocd + 2], zip[eocd + 3]]), 0x0605_4b50);
    let total_entries = u16::from_le_bytes([zip[eocd + 10], zip[eocd + 11]]);
    let cd_size = usize::try_from(u32::from_le_bytes([zip[eocd + 12], zip[eocd + 13], zip[eocd + 14], zip[eocd + 15]])).unwrap();
    let cd_off = usize::try_from(u32::from_le_bytes([zip[eocd + 16], zip[eocd + 17], zip[eocd + 18], zip[eocd + 19]])).unwrap();
    assert_eq!(cd_off + cd_size, eocd, "CD must end exactly at EOCD");

    let mut out = StdVec::new();
    let mut cd_pos = cd_off;
    for _ in 0..total_entries {
        assert_eq!(u32::from_le_bytes([zip[cd_pos], zip[cd_pos + 1], zip[cd_pos + 2], zip[cd_pos + 3]]), 0x0201_4b50);
        let method = u16::from_le_bytes([zip[cd_pos + 10], zip[cd_pos + 11]]);
        let mod_time = u16::from_le_bytes([zip[cd_pos + 12], zip[cd_pos + 13]]);
        let mod_date = u16::from_le_bytes([zip[cd_pos + 14], zip[cd_pos + 15]]);
        assert_eq!(mod_time, 0, "CDH DOS mod time must be 0");
        assert_eq!(mod_date, 0, "CDH DOS mod date must be 0");
        let want_crc = u32::from_le_bytes([zip[cd_pos + 16], zip[cd_pos + 17], zip[cd_pos + 18], zip[cd_pos + 19]]);
        let comp_len = usize::try_from(u32::from_le_bytes([zip[cd_pos + 20], zip[cd_pos + 21], zip[cd_pos + 22], zip[cd_pos + 23]])).unwrap();
        let uncomp_len = usize::try_from(u32::from_le_bytes([zip[cd_pos + 24], zip[cd_pos + 25], zip[cd_pos + 26], zip[cd_pos + 27]])).unwrap();
        let name_len = usize::from(u16::from_le_bytes([zip[cd_pos + 28], zip[cd_pos + 29]]));
        let lfh_off = usize::try_from(u32::from_le_bytes([zip[cd_pos + 42], zip[cd_pos + 43], zip[cd_pos + 44], zip[cd_pos + 45]])).unwrap();
        let name = core::str::from_utf8(&zip[cd_pos + 46..cd_pos + 46 + name_len]).unwrap();
        cd_pos += 46 + name_len;

        // Verify matching Local File Header.
        assert_eq!(u32::from_le_bytes([zip[lfh_off], zip[lfh_off + 1], zip[lfh_off + 2], zip[lfh_off + 3]]), 0x0403_4b50);
        assert_eq!(u16::from_le_bytes([zip[lfh_off + 10], zip[lfh_off + 11]]), 0, "LFH DOS time must be 0");
        assert_eq!(u16::from_le_bytes([zip[lfh_off + 12], zip[lfh_off + 13]]), 0, "LFH DOS date must be 0");
        let lfh_name_len = usize::from(u16::from_le_bytes([zip[lfh_off + 26], zip[lfh_off + 27]]));
        assert_eq!(&zip[lfh_off + 30..lfh_off + 30 + lfh_name_len], name.as_bytes());
        let payload = &zip[lfh_off + 30 + lfh_name_len..lfh_off + 30 + lfh_name_len + comp_len];

        let decoded: StdVec<u8> = match method {
            0 => payload.to_vec(),
            8 => {
                let mut buf = blaze_own::Vec::new_in(heap());
                inflate(
                    payload,
                    InflateLimits { most_out: 1 << 24, most_ratio: MAX_RATIO, most_header: 0 },
                    heap(),
                    &mut buf,
                )
                .expect("inflate ZIP entry");
                buf.as_slice().to_vec()
            }
            other => panic!("unexpected ZIP compression method {other}"),
        };
        assert_eq!(decoded.len(), uncomp_len, "uncompressed length mismatch for {name}");
        assert_eq!(crc32(&decoded), want_crc, "CRC-32 mismatch for {name}");
        out.push(ZipDecodedEntry { name: String::from(name), data: decoded });
    }
    assert_eq!(cd_pos, eocd, "extra bytes in CD");
    out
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
        let a = threemf(
            &parts,
            ThreeMfOpts {
                title: "AMS Dual Plate",
                unit: ThreeMfUnit::Millimeter,
                compression,
                limits: Limits::SHIPPED,
                alloc: heap(),
                scratch: heap(),
                ..
            },
        )
        .expect("threemf");
        let b = threemf(
            &parts,
            ThreeMfOpts {
                title: "AMS Dual Plate",
                unit: ThreeMfUnit::Millimeter,
                compression,
                limits: Limits::SHIPPED,
                alloc: heap(),
                scratch: heap(),
                ..
            },
        )
        .expect("threemf repeat");
        assert_eq!(a.as_slice(), b.as_slice(), "3MF archive must be bit-identical");

        let entries = parse_and_verify_zip(&a);
        assert_eq!(entries.len(), 3);
        assert_eq!(entries[0].name, "[Content_Types].xml");
        assert_eq!(entries[1].name, "_rels/.rels");
        assert_eq!(entries[2].name, "3D/3dmodel.model");

        let model = core::str::from_utf8(&entries[2].data).expect("model xml utf8");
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
    let zip = threemf_mesh(
        &tet_v,
        ThreeMfOpts {
            title: "Inch Part",
            unit: ThreeMfUnit::Inch,
            limits: Limits::SHIPPED,
            alloc: heap(),
            scratch: heap(),
            ..
        },
    )
    .expect("threemf inch");
    let entries = parse_and_verify_zip(&zip);
    let model = core::str::from_utf8(&entries[2].data).unwrap();
    assert!(model.contains("unit=\"inch\""));

    let empty: [ThreeMfPart<'_>; 0] = [];
    assert_eq!(
        threemf(
            &empty,
            ThreeMfOpts { title: "", unit: ThreeMfUnit::Millimeter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        ),
        Err(ThreeMfError::EmptyParts)
    );
    let singular = Matrix { linear: [[0.0; 3]; 3], translation: [0.0; 3] };
    assert_eq!(
        threemf(
            &[ThreeMfPart { name: "bad", mesh: &tet_v, color: None, role_colors: &[], transform: Some(singular) }],
            ThreeMfOpts { title: "", unit: ThreeMfUnit::Millimeter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        ),
        Err(ThreeMfError::SingularTransform { part: 0 })
    );
}

// =========================================================================
// 3. Wavefront OBJ Writer & Reader
// =========================================================================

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
        let bytes_a = obj(
            &parts,
            ObjOpts {
                title: "Chassis Test",
                unit,
                mtllib: "chassis.mtl",
                limits: Limits::SHIPPED,
                alloc: heap(),
                ..
            },
        )
        .expect("obj write");
        let bytes_b = obj(
            &parts,
            ObjOpts {
                title: "Chassis Test",
                unit,
                mtllib: "chassis.mtl",
                limits: Limits::SHIPPED,
                alloc: heap(),
                ..
            },
        )
        .expect("obj write repeat");
        assert_eq!(bytes_a.as_slice(), bytes_b.as_slice(), "OBJ export must be bit-identical");

        let text = core::str::from_utf8(&bytes_a).unwrap();
        assert!(text.contains("mtllib chassis.mtl\n"));
        assert!(text.contains("usemtl anodized_black\n"));
        assert!(text.contains("usemtl brushed_steel\n"));

        let loaded = read_obj(
            &bytes_a,
            ObjReadOpts { unit, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        )
        .expect("obj read");
        assert_eq!(loaded.corners.len(), 12);
        assert_eq!(loaded.role_count, 2);

        let welded = read_obj_welded(
            &bytes_a,
            ObjReadOpts { unit, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        )
        .expect("obj read welded");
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

    let loaded = read_obj(
        quad_obj,
        ObjReadOpts { unit: ObjUnit::Meter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
    )
    .expect("read quad obj");
    assert_eq!(loaded.corners.len(), 2, "quad fan-triangulates to 2 triangles");
    assert!(loaded.corner_uvs[0].is_some());
    assert!(loaded.corner_normals[0].is_some());

    // Error handling: zero index, out of range, degenerate face, NaN, oversized.
    assert_eq!(
        read_obj(
            b"v 0 0 0\nv 1 0 0\nv 0 1 0\nf 0 1 2\n",
            ObjReadOpts { unit: ObjUnit::Meter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        )
        .unwrap_err(),
        ObjReadError::ZeroIndex { line: 4 }
    );
    assert!(matches!(
        read_obj(
            b"v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 99\n",
            ObjReadOpts { unit: ObjUnit::Meter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        ),
        Err(ObjReadError::IndexOutOfRange { line: 4, index: 99, len: 3 })
    ));
    assert_eq!(
        read_obj(
            b"v 0 0 0\nv 1 0 0\nf 1 2\n",
            ObjReadOpts { unit: ObjUnit::Meter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        )
        .unwrap_err(),
        ObjReadError::DegenerateFace { line: 3, corners: 2 }
    );
    assert_eq!(
        read_obj(
            b"v NaN 0 0\n",
            ObjReadOpts { unit: ObjUnit::Meter, limits: Limits::SHIPPED, alloc: heap(), scratch: heap(), .. },
        )
        .unwrap_err(),
        ObjReadError::BadFloat { line: 1 }
    );
    assert!(matches!(
        read_obj(
            quad_obj,
            ObjReadOpts {
                unit: ObjUnit::Meter,
                limits: Limits::SHIPPED,
                max_triangles: 1,
                alloc: heap(),
                scratch: heap(),
                ..
            },
        ),
        Err(ObjReadError::TooManyTriangles { triangles: 2, most: 1 })
    ));
}

// =========================================================================
// 4. Binary & ASCII STL Reader
// =========================================================================

#[test]
fn stl_binary_and_ascii_roundtrip() {
    let cube = make_box_mesh(0.04, 0.025, 0.015);
    let cube_v = verify(&cube);
    let orig_props = mass_properties(&cube_v);

    for unit in [StlUnit::Millimetres, StlUnit::Metres] {
        let bin = stl(
            &cube_v,
            StlOpts { title: "cube", unit, limits: Limits::SHIPPED, alloc: heap() },
        )
        .expect("binary stl write");
        let loaded = read_stl(
            &bin,
            StlReadOpts { unit, limits: Limits::SHIPPED, alloc: heap(), .. },
        )
        .expect("binary stl read");
        assert_eq!(loaded.format, StlFormat::Binary);
        assert_eq!(loaded.corners.len(), 12);

        let welded = read_stl_welded(
            &bin,
            StlReadOpts { unit, limits: Limits::SHIPPED, alloc: heap(), .. },
            heap(),
        )
        .expect("binary stl weld");
        let round_v = verify(&welded.mesh);
        let props = mass_properties(&round_v);
        assert!((props.volume.as_m3() - orig_props.volume.as_m3()).abs() < 1e-9);
    }

    // Binary STL whose 80-byte header starts with "solid " must STILL decode as Binary!
    let mut tricky_bin = stl(
        &cube_v,
        StlOpts { title: "tricky", unit: StlUnit::Metres, limits: Limits::SHIPPED, alloc: heap() },
    )
    .expect("stl write");
    tricky_bin[0..6].copy_from_slice(b"solid ");
    let loaded_tricky = read_stl(
        &tricky_bin,
        StlReadOpts { unit: StlUnit::Metres, limits: Limits::SHIPPED, alloc: heap(), .. },
    )
    .expect("tricky binary stl");
    assert_eq!(loaded_tricky.format, StlFormat::Binary);
    assert_eq!(loaded_tricky.corners.len(), 12);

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

    let loaded_ascii = read_stl(
        ascii,
        StlReadOpts { unit: StlUnit::Millimetres, limits: Limits::SHIPPED, alloc: heap(), .. },
    )
    .expect("ascii stl read");
    assert_eq!(loaded_ascii.format, StlFormat::Ascii);
    assert_eq!(loaded_ascii.corners.len(), 4);

    let welded_ascii = read_stl_welded(
        ascii,
        StlReadOpts { unit: StlUnit::Millimetres, limits: Limits::SHIPPED, alloc: heap(), .. },
        heap(),
    )
    .expect("ascii stl weld");
    let v_ascii = verify(&welded_ascii.mesh);
    let tet_vol = mass_properties(&v_ascii).volume.as_mm3();
    let expected_vol = (20.0 * 20.0 * 20.0) / 6.0;
    assert!((tet_vol - expected_vol).abs() < 1e-3, "got {tet_vol}, want {expected_vol}");
}

#[test]
fn stl_reader_rejects_corrupt_and_oversized() {
    assert!(matches!(
        read_stl_binary(b"short", StlReadOpts { unit: StlUnit::Metres, limits: Limits::SHIPPED, alloc: heap(), .. }),
        Err(StlReadError::Truncated { want: 84, got: 5 })
    ));
    let mut bad_len = vec![0u8; 84];
    bad_len[80..84].copy_from_slice(&5u32.to_le_bytes());
    assert_eq!(
        read_stl_binary(&bad_len, StlReadOpts { unit: StlUnit::Metres, limits: Limits::SHIPPED, alloc: heap(), .. })
            .unwrap_err(),
        StlReadError::LengthMismatch { declared: 5, actual_bytes: 84 }
    );
    assert_eq!(
        read_stl_ascii(
            b"solid broken\nfacet normal 0 0 1\nouter loop\nvertex 0 0 0\nendloop\nendfacet\nendsolid\n",
            StlReadOpts { unit: StlUnit::Metres, limits: Limits::SHIPPED, alloc: heap(), .. },
        )
        .unwrap_err(),
        StlReadError::Syntax { line: 5, expected: "vertex" }
    );
    assert!(matches!(
        read_stl_ascii(
            b"solid empty\nendsolid empty\n",
            StlReadOpts { unit: StlUnit::Metres, limits: Limits::SHIPPED, alloc: heap(), .. },
        ),
        Err(StlReadError::Empty)
    ));
}

// =========================================================================
// 5. 1200x900 4-View Dimensioned Engineering Blueprint SVG
// =========================================================================

#[test]
fn blueprint_four_view_dimensions_title_block_and_determinism() {
    let prism = make_box_mesh(0.04, 0.025, 0.015);
    let prism_v = verify(&prism);

    let svg_a = blueprint(
        &prism_v,
        BlueprintOpts {
            part_name: "Bracket <A&B>",
            unit: BlueprintUnit::Millimeter,
            limits: Limits::SHIPPED,
            alloc: heap(),
            scratch: heap(),
            ..
        },
    )
    .expect("blueprint mm");
    let svg_b = blueprint(
        &prism_v,
        BlueprintOpts {
            part_name: "Bracket <A&B>",
            unit: BlueprintUnit::Millimeter,
            limits: Limits::SHIPPED,
            alloc: heap(),
            scratch: heap(),
            ..
        },
    )
    .expect("blueprint mm repeat");
    assert_eq!(svg_a.as_slice(), svg_b.as_slice(), "Blueprint SVG must be bit-identical on double emit");

    let text = core::str::from_utf8(&svg_a).expect("blueprint utf8");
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
    assert!(text.contains("Bracket &lt;A&amp;B&gt;"));
    assert!(text.contains("VERIFIED (MANIFOLD SOLID)"));
    assert!(text.contains("40.00 x 25.00 x 15.00 mm"));
    assert!(text.contains("15000.00 mm^3"));
    assert!(text.contains("3950.00 mm^2"));
    assert!(text.contains(">12</text>"));

    // Imperial inches mode.
    let svg_in = blueprint(
        &prism_v,
        BlueprintOpts {
            part_name: "Imperial Block",
            unit: BlueprintUnit::Inch,
            limits: Limits::SHIPPED,
            alloc: heap(),
            scratch: heap(),
            ..
        },
    )
    .expect("blueprint inch");
    let text_in = core::str::from_utf8(&svg_in).unwrap();
    assert!(text_in.contains("IMPERIAL INCHES"));
    assert!(text_in.contains("in^3"));
    assert!(text_in.contains("in^2"));

    // Refusals.
    assert_eq!(
        blueprint(
            &prism_v,
            BlueprintOpts {
                part_name: "bad",
                unit: BlueprintUnit::Millimeter,
                crease_cos: 1.5,
                limits: Limits::SHIPPED,
                alloc: heap(),
                scratch: heap(),
                ..
            },
        ),
        Err(BlueprintError::BadCreaseThreshold)
    );
    assert!(matches!(
        blueprint(
            &prism_v,
            BlueprintOpts {
                part_name: "cap",
                unit: BlueprintUnit::Millimeter,
                limits: Limits::SHIPPED,
                max_bytes: 100,
                alloc: heap(),
                scratch: heap(),
                ..
            },
        ),
        Err(BlueprintError::TooLarge { .. })
    ));
}
