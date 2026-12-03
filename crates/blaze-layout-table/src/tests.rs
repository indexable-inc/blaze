//! Unit tests proving layout-polymorphic compute equivalence, lossless layout migration,
//! contiguous SIMD/warp strides, and PGO-driven layout selection.

use blaze_own::{AVec, Alloc};

use crate::{
    AccessProfile, AoSoA, Aos, FieldDesc, LayoutKind, PhysicalLayout, PolyTable, Soa, Swizzled2D,
    TableFull, TableSchema, select_optimal_layout,
};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

const PARTICLE_FIELDS: [FieldDesc; 4] = [
    FieldDesc::of::<f32>("x"),
    FieldDesc::of::<f32>("y"),
    FieldDesc::of::<f32>("vx"),
    FieldDesc::of::<f32>("vy"),
];
const PARTICLE_SCHEMA: TableSchema = TableSchema::new(&PARTICLE_FIELDS);

/// One layout-polymorphic compute kernel operating identically over any [`PhysicalLayout`].
fn integrate_positions<L: PhysicalLayout>(t: &mut PolyTable<'_, L>, dt: f32) {
    for row in 0..t.len() {
        let x = t.read_f32(row, 0).expect("x field");
        let y = t.read_f32(row, 1).expect("y field");
        let vx = t.read_f32(row, 2).expect("vx field");
        let vy = t.read_f32(row, 3).expect("vy field");
        assert!(t.write_f32(row, 0, x + vx * dt));
        assert!(t.write_f32(row, 1, y + vy * dt));
    }
}

fn populate_particles<L: PhysicalLayout>(t: &mut PolyTable<'_, L>, count: usize) {
    for i in 0..count {
        let row = t.push_zeroed().expect("particle row fits capacity");
        assert_eq!(row, i);
        let idx = u32::try_from(i).expect("index fits u32");
        let x = f32::from_bits(0x3f80_0000 + idx * 0x0001_0000);
        let y = -12.5 + (f32::from(u16::try_from(i).expect("fits u16")) * 0.25);
        let vx = 1.5 - (f32::from(u16::try_from(i % 7).expect("fits u16")) * 0.5);
        let vy = -0.75 + (f32::from(u16::try_from(i % 11).expect("fits u16")) * 0.125);
        assert!(t.write_f32(row, 0, x));
        assert!(t.write_f32(row, 1, y));
        assert!(t.write_f32(row, 2, vx));
        assert!(t.write_f32(row, 3, vy));
    }
}

/// Test 1: ONE polymorphic kernel `integrate_positions` produces byte-identical results across
/// `Aos`, `Soa`, `AoSoA<8>`, and `Swizzled2D<8, 8>`.
#[test]
fn layout_polymorphic_integrate_positions_byte_identical() {
    let alloc = heap();
    let count = 73; // intentionally not a multiple of 8 or 64 to exercise partial chunks/tiles
    let cap = 80;

    let mut aos = PolyTable::<Aos>::with_capacity_in(PARTICLE_SCHEMA, cap, alloc);
    let mut soa = PolyTable::<Soa>::with_capacity_in(PARTICLE_SCHEMA, cap, alloc);
    let mut aosoa = PolyTable::<AoSoA<8>>::with_capacity_in(PARTICLE_SCHEMA, cap, alloc);
    let mut swiz = PolyTable::<Swizzled2D<8, 8>>::with_capacity_in(PARTICLE_SCHEMA, cap, alloc);

    populate_particles(&mut aos, count);
    populate_particles(&mut soa, count);
    populate_particles(&mut aosoa, count);
    populate_particles(&mut swiz, count);

    for step in 0..5 {
        let dt = if step % 2 == 0 { 0.016_666_668 } else { 0.031_25 };
        integrate_positions(&mut aos, dt);
        integrate_positions(&mut soa, dt);
        integrate_positions(&mut aosoa, dt);
        integrate_positions(&mut swiz, dt);
    }

    for row in 0..count {
        for field in 0..PARTICLE_SCHEMA.field_count() {
            let b_aos = aos.read_bytes(row, field).expect("aos bytes");
            let b_soa = soa.read_bytes(row, field).expect("soa bytes");
            let b_aosoa = aosoa.read_bytes(row, field).expect("aosoa bytes");
            let b_swiz = swiz.read_bytes(row, field).expect("swiz bytes");
            assert_eq!(b_aos, b_soa, "Aos vs Soa mismatch at row={row} field={field}");
            assert_eq!(b_aos, b_aosoa, "Aos vs AoSoA<8> mismatch at row={row} field={field}");
            assert_eq!(b_aos, b_swiz, "Aos vs Swizzled2D<8,8> mismatch at row={row} field={field}");
        }
    }
}

/// Test 2: Lossless `convert_layout` round-trip `Aos -> Soa -> AoSoA<8> -> Swizzled2D<8, 8> -> Aos`
/// preserves every single byte of every field of every row across mixed sizes and alignments.
#[test]
fn lossless_convert_layout_round_trip() {
    const MIXED_FIELDS: [FieldDesc; 5] = [
        FieldDesc::of::<u32>("id"),
        FieldDesc::of::<u8>("flags"),
        FieldDesc::of::<f32>("pos_x"),
        FieldDesc::of::<f32>("pos_y"),
        FieldDesc::of::<u16>("tag"),
    ];
    const MIXED_SCHEMA: TableSchema = TableSchema::new(&MIXED_FIELDS);

    let alloc = heap();
    let cap = 50;
    let count = 37;

    let mut orig = PolyTable::<Aos>::with_capacity_in(MIXED_SCHEMA, cap, alloc);
    for i in 0..count {
        let row = orig.push_zeroed().expect("fits");
        let idx = u32::try_from(i).expect("fits u32");
        let id = 0xDEAD_0000 ^ idx.wrapping_mul(2654435761);
        let flag = u8::try_from((i * 37 + 13) & 0xFF).expect("masked to u8");
        let px = f32::from_bits(0x4049_0fdb ^ idx.wrapping_mul(0x0101_0101));
        let py = -f32::from(u16::try_from(i).expect("fits u16")) * 0.375;
        let tag = u16::try_from((i * 257 + 9) & 0xFFFF).expect("masked to u16");

        assert!(orig.write_u32(row, 0, id));
        assert!(orig.write_bytes(row, 1, &[flag]));
        assert!(orig.write_f32(row, 2, px));
        assert!(orig.write_f32(row, 3, py));
        assert!(orig.write_bytes(row, 4, &tag.to_le_bytes()));
    }

    let as_soa: PolyTable<'_, Soa> = orig.convert_layout(alloc);
    let as_aosoa: PolyTable<'_, AoSoA<8>> = as_soa.convert_layout(alloc);
    let as_swiz: PolyTable<'_, Swizzled2D<8, 8>> = as_aosoa.convert_layout(alloc);
    let back_aos: PolyTable<'_, Aos> = as_swiz.convert_layout(alloc);

    assert_eq!(as_soa.len(), count);
    assert_eq!(as_soa.capacity(), cap);
    assert_eq!(as_aosoa.len(), count);
    assert_eq!(as_aosoa.capacity(), cap);
    assert_eq!(as_swiz.len(), count);
    assert_eq!(as_swiz.capacity(), cap);
    assert_eq!(back_aos.len(), count);
    assert_eq!(back_aos.capacity(), cap);

    for row in 0..count {
        for field in 0..MIXED_SCHEMA.field_count() {
            let expected = orig.read_bytes(row, field).expect("orig");
            assert_eq!(as_soa.read_bytes(row, field), Some(expected));
            assert_eq!(as_aosoa.read_bytes(row, field), Some(expected));
            assert_eq!(as_swiz.read_bytes(row, field), Some(expected));
            assert_eq!(back_aos.read_bytes(row, field), Some(expected));
        }
    }
}

/// Test 3: `Soa` and `AoSoA<8>` place adjacent rows of field 0 at exact `size_of::<f32>()` (4-byte)
/// contiguous strides whereas `Aos` strides by `record_size()`.
#[test]
fn contiguous_field_strides_soa_and_aosoa_vs_aos() {
    let cap = 32;
    let f32_size = core::mem::size_of::<f32>();
    let rec_size = PARTICLE_SCHEMA.record_size();
    assert_eq!(f32_size, 4);
    assert_eq!(rec_size, 16);

    assert!(Soa::is_field_contiguous(f32_size));
    assert!(AoSoA::<8>::is_field_contiguous(f32_size));
    assert!(!Aos::is_field_contiguous(f32_size));
    assert!(!Swizzled2D::<8, 8>::is_field_contiguous(f32_size));

    // Soa: every adjacent pair across the entire column strides by exact 4 bytes.
    for row in 0..(cap - 1) {
        let a = Soa::byte_offset(&PARTICLE_SCHEMA, cap, row, 0).expect("soa row");
        let b = Soa::byte_offset(&PARTICLE_SCHEMA, cap, row + 1, 0).expect("soa next");
        assert_eq!(b - a, f32_size, "Soa adjacent rows must stride by size_of::<f32>()");
    }

    // AoSoA<8>: every adjacent pair inside each 8-wide lane chunk strides by exact 4 bytes.
    for chunk in 0..4 {
        let base_row = chunk * 8;
        for lane in 0..7 {
            let a = AoSoA::<8>::byte_offset(&PARTICLE_SCHEMA, cap, base_row + lane, 0)
                .expect("aosoa lane");
            let b = AoSoA::<8>::byte_offset(&PARTICLE_SCHEMA, cap, base_row + lane + 1, 0)
                .expect("aosoa next lane");
            assert_eq!(b - a, f32_size, "AoSoA<8> intra-chunk rows must stride by size_of::<f32>()");
        }
    }

    // Aos: every adjacent pair strides by full record_size (16 bytes).
    for row in 0..(cap - 1) {
        let a = Aos::byte_offset(&PARTICLE_SCHEMA, cap, row, 0).expect("aos row");
        let b = Aos::byte_offset(&PARTICLE_SCHEMA, cap, row + 1, 0).expect("aos next");
        assert_eq!(b - a, rec_size, "Aos adjacent rows must stride by record_size()");
    }

    // Swizzled2D<8, 8>: a 2x2 quad in an 8x8 grid sits inside one 64-byte cache line (4 records).
    let grid_cap = 64;
    let q00 = Swizzled2D::<8, 8>::byte_offset(&PARTICLE_SCHEMA, grid_cap, 0, 0).expect("0,0");
    let q10 = Swizzled2D::<8, 8>::byte_offset(&PARTICLE_SCHEMA, grid_cap, 1, 0).expect("1,0");
    let q01 = Swizzled2D::<8, 8>::byte_offset(&PARTICLE_SCHEMA, grid_cap, 8, 0).expect("0,1");
    let q11 = Swizzled2D::<8, 8>::byte_offset(&PARTICLE_SCHEMA, grid_cap, 9, 0).expect("1,1");
    let max_off = q00.max(q10).max(q01).max(q11);
    let min_off = q00.min(q10).min(q01).min(q11);
    assert!(
        max_off - min_off < 4 * rec_size,
        "2x2 quad in Swizzled2D<8,8> must fit within 4 consecutive record slots"
    );
}

/// Test 4: `select_optimal_layout` selects `Soa` for single-field sequential scan of a 64-byte
/// struct, `AoSoa` for a 3-field sequential SIMD/warp loop, `Aos` for 100%-random full-record
/// lookup, and `Swizzled2D` for a 2D spatial stencil.
#[test]
fn select_optimal_layout_chooses_provably_cheapest() {
    // 1. Single-field sequential scan of a 64-byte struct -> Soa
    let single_field_scan = select_optimal_layout(AccessProfile {
        hot_fields_touched: 1,
        total_fields: 16,
        hot_field_bytes: 4,
        record_bytes: 64,
        random_row_access_pct: 0,
        is_2d_spatial: false,
        target_line_bytes: 64,
        simd_or_warp_lanes: 8,
    });
    assert_eq!(single_field_scan.chosen, LayoutKind::Soa);
    assert!(single_field_scan.chosen_lines_per_lane < single_field_scan.aos_lines_per_lane);
    assert!(single_field_scan.cache_line_reduction_pct >= 80);

    // 2. 3-field sequential SIMD/warp loop -> AoSoa
    let multi_field_simd = select_optimal_layout(AccessProfile {
        hot_fields_touched: 3,
        total_fields: 16,
        hot_field_bytes: 12,
        record_bytes: 64,
        random_row_access_pct: 0,
        is_2d_spatial: false,
        target_line_bytes: 64,
        simd_or_warp_lanes: 8,
    });
    assert_eq!(multi_field_simd.chosen, LayoutKind::AoSoa { lane_width: 8 });
    assert!(multi_field_simd.chosen_lines_per_lane < multi_field_simd.aos_lines_per_lane);
    assert!(multi_field_simd.cache_line_reduction_pct >= 70);

    // 3. 100%-random full-record lookup -> Aos
    let random_full_record = select_optimal_layout(AccessProfile {
        hot_fields_touched: 8,
        total_fields: 8,
        hot_field_bytes: 64,
        record_bytes: 64,
        random_row_access_pct: 100,
        is_2d_spatial: false,
        target_line_bytes: 64,
        simd_or_warp_lanes: 8,
    });
    assert_eq!(random_full_record.chosen, LayoutKind::Aos);
    assert_eq!(random_full_record.chosen_lines_per_lane, random_full_record.aos_lines_per_lane);
    assert_eq!(random_full_record.cache_line_reduction_pct, 0);

    // 4. 2D spatial stencil -> Swizzled2D
    let spatial_2d_stencil = select_optimal_layout(AccessProfile {
        hot_fields_touched: 4,
        total_fields: 4,
        hot_field_bytes: 16,
        record_bytes: 16,
        random_row_access_pct: 10,
        is_2d_spatial: true,
        target_line_bytes: 64,
        simd_or_warp_lanes: 8,
    });
    assert_eq!(spatial_2d_stencil.chosen, LayoutKind::Swizzled2D { tile_w: 8, tile_h: 8 });
    assert!(spatial_2d_stencil.chosen_lines_per_lane < spatial_2d_stencil.aos_lines_per_lane);
    assert!(spatial_2d_stencil.cache_line_reduction_pct >= 60);
}

/// Verifies capacity bounds, `TableFull`, `clear` re-zeroing, and bijective non-overlapping
/// slot coverage across rectangular and non-power-of-two `Swizzled2D` tiles.
#[test]
fn table_bounds_clear_and_swizzle_bijection() {
    let alloc = heap();
    let mut tbl = PolyTable::<AoSoA<4>>::with_capacity_in(PARTICLE_SCHEMA, 2, alloc);
    assert_eq!(tbl.layout_kind(), LayoutKind::AoSoa { lane_width: 4 });
    assert!(tbl.is_empty());

    assert_eq!(tbl.push_zeroed(), Ok(0));
    assert_eq!(tbl.push_zeroed(), Ok(1));
    assert_eq!(tbl.push_zeroed(), Err(TableFull { capacity: 2 }));

    assert!(tbl.write_u32(0, 0, 0x1234_5678));
    assert_eq!(tbl.read_u32(0, 0), Some(0x1234_5678));
    assert_eq!(tbl.read_u32(2, 0), None);
    assert_eq!(tbl.read_u32(0, 99), None);
    assert!(!tbl.write_bytes(0, 0, &[1, 2])); // wrong byte length

    tbl.clear();
    assert!(tbl.is_empty());
    assert_eq!(tbl.push_zeroed(), Ok(0));
    assert_eq!(tbl.read_u32(0, 0), Some(0)); // reused slot was re-zeroed

    // Bijection check for rectangular power-of-two (4x8) and non-power-of-two (3x5) tiles.
    let cap = 61;
    let total_4x8 = Swizzled2D::<4, 8>::total_bytes(&PARTICLE_SCHEMA, cap);
    let mut seen_4x8 = AVec::from_elem_in(false, total_4x8, alloc);
    for row in 0..cap {
        for field in 0..PARTICLE_SCHEMA.field_count() {
            let off = Swizzled2D::<4, 8>::byte_offset(&PARTICLE_SCHEMA, cap, row, field)
                .expect("valid offset");
            let sz = usize::from(PARTICLE_SCHEMA.fields[field].size);
            for byte_idx in off..(off + sz) {
                assert!(!seen_4x8[byte_idx], "Swizzled2D<4,8> overlap at byte {byte_idx}");
                seen_4x8[byte_idx] = true;
            }
        }
    }

    let total_3x5 = Swizzled2D::<3, 5>::total_bytes(&PARTICLE_SCHEMA, cap);
    let mut seen_3x5 = AVec::from_elem_in(false, total_3x5, alloc);
    for row in 0..cap {
        for field in 0..PARTICLE_SCHEMA.field_count() {
            let off = Swizzled2D::<3, 5>::byte_offset(&PARTICLE_SCHEMA, cap, row, field)
                .expect("valid offset");
            let sz = usize::from(PARTICLE_SCHEMA.fields[field].size);
            for byte_idx in off..(off + sz) {
                assert!(!seen_3x5[byte_idx], "Swizzled2D<3,5> overlap at byte {byte_idx}");
                seen_3x5[byte_idx] = true;
            }
        }
    }
}
