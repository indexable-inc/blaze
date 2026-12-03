//! Apple Neural Engine (ANE) native 4D `NCHW` (`[1, C, 1, S]`) 64-byte channel-aligned
//! physical layout ([`AneNchw64`]).
//!
//! Matches Apple Silicon `IOSurface` unified-memory alignment requirements so a single backing
//! buffer can be shared zero-copy across CPU, Metal GPU, and ANE without re-packing.

use crate::layout::{LayoutKind, PhysicalLayout, TableSchema};

/// Mandatory `IOSurface` channel-row alignment in bytes for Apple Neural Engine (ANE).
pub const ANE_ROW_ALIGN: usize = 64;

/// Rounds `bytes` up to the next multiple of [`ANE_ROW_ALIGN`] (`64` bytes).
#[inline]
pub const fn align_up_64(bytes: usize) -> usize {
    let rem = bytes % ANE_ROW_ALIGN;
    if rem == 0 { bytes } else { bytes + (ANE_ROW_ALIGN - rem) }
}

/// Checked variant of [`align_up_64`] returning `None` on `usize` overflow.
#[inline]
fn checked_align_up_64(bytes: usize) -> Option<usize> {
    let rem = bytes % ANE_ROW_ALIGN;
    if rem == 0 { Some(bytes) } else { bytes.checked_add(ANE_ROW_ALIGN - rem) }
}

/// Apple Neural Engine native 4D `NCHW` (`[1, C, 1, S]`) channel-major layout with strict
/// 64-byte (`ANE_ROW_ALIGN`) plane alignment.
///
/// Each field/channel plane stores `capacity` contiguous elements (`row * field.size`) and is
/// padded up to a multiple of 64 bytes (`align_up_64(capacity * field.size)`), guaranteeing that
/// every channel plane starts on a 64-byte boundary compatible with zero-copy `IOSurface` sharing
/// across CPU, Metal GPU, and ANE.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct AneNchw64;

impl AneNchw64 {
    /// Mandatory ANE channel-plane alignment in bytes (`64`).
    pub const ROW_ALIGN: usize = ANE_ROW_ALIGN;

    /// Stride in bytes reserved for one channel plane holding `capacity` elements of `field_size`
    /// bytes, rounded up to a multiple of 64 bytes.
    ///
    /// # Panics
    ///
    /// Panics if `field_size * capacity` or 64-byte alignment overflows `usize`.
    #[inline]
    pub fn plane_stride_bytes(field_size: usize, capacity: usize) -> usize {
        let raw = field_size.checked_mul(capacity).expect("AneNchw64 plane_stride_bytes overflow");
        checked_align_up_64(raw).expect("AneNchw64 plane_stride_bytes align overflow")
    }

    /// Checked version of [`Self::plane_stride_bytes`] returning `None` on overflow.
    #[inline]
    pub fn checked_plane_stride_bytes(field_size: usize, capacity: usize) -> Option<usize> {
        let raw = field_size.checked_mul(capacity)?;
        checked_align_up_64(raw)
    }

    /// Returns the starting byte offset of channel plane `field` for a table of `capacity` rows.
    ///
    /// Always a multiple of [`Self::ROW_ALIGN`] (`64` bytes).
    pub fn plane_base_offset(schema: &TableSchema, capacity: usize, field: usize) -> Option<usize> {
        if field >= schema.field_count() {
            return None;
        }
        let mut offset = 0usize;
        for f in &schema.fields[..field] {
            let stride = Self::checked_plane_stride_bytes(usize::from(f.size), capacity)?;
            offset = offset.checked_add(stride)?;
        }
        Some(offset)
    }

    /// Returns the 4D `NCHW` (`[N=1, C=fields, H=1, W=capacity]`) tensor dimensions for `schema`
    /// and `capacity`.
    #[inline]
    pub const fn nchw_dims(schema: &TableSchema, capacity: usize) -> [usize; 4] {
        [1, schema.field_count(), 1, capacity]
    }
}

impl PhysicalLayout for AneNchw64 {
    const KIND: LayoutKind = LayoutKind::Soa;

    fn total_bytes(schema: &TableSchema, capacity: usize) -> usize {
        if capacity == 0 {
            return 0;
        }
        let mut total = 0usize;
        for f in schema.fields {
            let stride = Self::plane_stride_bytes(usize::from(f.size), capacity);
            total = total.checked_add(stride).expect("AneNchw64 total_bytes overflow");
        }
        total
    }

    #[inline]
    fn byte_offset(schema: &TableSchema, capacity: usize, row: usize, field: usize) -> Option<usize> {
        if row >= capacity || field >= schema.field_count() {
            return None;
        }
        let plane_base = Self::plane_base_offset(schema, capacity, field)?;
        let field_size = usize::from(schema.fields[field].size);
        plane_base.checked_add(row.checked_mul(field_size)?)
    }

    #[inline]
    fn is_field_contiguous(field_size: usize) -> bool {
        field_size > 0
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use crate::ane::{ANE_ROW_ALIGN, AneNchw64, align_up_64};
    use crate::layout::{Aos, FieldDesc, PhysicalLayout, Soa, TableSchema};
    use crate::table::PolyTable;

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

    const MIXED_FIELDS: [FieldDesc; 5] = [
        FieldDesc::of::<u32>("id"),
        FieldDesc::of::<u8>("flags"),
        FieldDesc::of::<f32>("pos_x"),
        FieldDesc::of::<f32>("pos_y"),
        FieldDesc::of::<u16>("tag"),
    ];
    const MIXED_SCHEMA: TableSchema = TableSchema::new(&MIXED_FIELDS);

    fn integrate_step<L: PhysicalLayout>(t: &mut PolyTable<'_, L>, dt: f32) {
        for row in 0..t.len() {
            let x = t.read_f32(row, 0).expect("x");
            let y = t.read_f32(row, 1).expect("y");
            let vx = t.read_f32(row, 2).expect("vx");
            let vy = t.read_f32(row, 3).expect("vy");
            assert!(t.write_f32(row, 0, x + vx * dt));
            assert!(t.write_f32(row, 1, y + vy * dt));
        }
    }

    fn populate_particles<L: PhysicalLayout>(t: &mut PolyTable<'_, L>, count: usize) {
        for i in 0..count {
            let row = t.push_zeroed().expect("fits");
            let idx = u16::try_from(i).expect("fits u16");
            assert!(t.write_f32(row, 0, f32::from(idx) * 0.5 - 3.25));
            assert!(t.write_f32(row, 1, f32::from(idx) * -0.125 + 9.0));
            assert!(t.write_f32(row, 2, 1.25 - f32::from(idx % 5) * 0.25));
            assert!(t.write_f32(row, 3, -0.5 + f32::from(idx % 7) * 0.125));
        }
    }

    #[test]
    fn every_field_plane_starts_on_64_byte_boundary_and_rows_are_contiguous() {
        assert_eq!(AneNchw64::ROW_ALIGN, 64);
        assert_eq!(ANE_ROW_ALIGN, 64);
        assert_eq!(align_up_64(0), 0);
        assert_eq!(align_up_64(1), 64);
        assert_eq!(align_up_64(64), 64);
        assert_eq!(align_up_64(65), 128);
        assert!(AneNchw64::is_field_contiguous(4));
        assert!(!AneNchw64::is_field_contiguous(0));

        for cap in [1usize, 3, 15, 16, 17, 73] {
            let total_mixed = AneNchw64::total_bytes(&MIXED_SCHEMA, cap);
            assert_eq!(total_mixed % 64, 0, "total_bytes must be 64-byte aligned for cap={cap}");
            assert_eq!(AneNchw64::nchw_dims(&MIXED_SCHEMA, cap), [1, 5, 1, cap]);

            let mut expected_base = 0usize;
            for (field_idx, f) in MIXED_SCHEMA.fields.iter().enumerate() {
                let base = AneNchw64::byte_offset(&MIXED_SCHEMA, cap, 0, field_idx)
                    .expect("row 0 in bounds");
                assert_eq!(
                    base % 64,
                    0,
                    "channel plane {field_idx} base {base} must be 64-byte aligned (cap={cap})"
                );
                assert_eq!(base, expected_base);
                assert_eq!(
                    AneNchw64::plane_base_offset(&MIXED_SCHEMA, cap, field_idx),
                    Some(base)
                );

                // Adjacent rows inside each channel plane are contiguous by `field.size`.
                let fsize = usize::from(f.size);
                for row in 0..cap {
                    let off = AneNchw64::byte_offset(&MIXED_SCHEMA, cap, row, field_idx)
                        .expect("row in bounds");
                    assert_eq!(off, base + row * fsize);
                }
                expected_base += AneNchw64::plane_stride_bytes(fsize, cap);
            }
            assert_eq!(expected_base, total_mixed);
            assert_eq!(AneNchw64::byte_offset(&MIXED_SCHEMA, cap, cap, 0), None);
            assert_eq!(
                AneNchw64::byte_offset(&MIXED_SCHEMA, cap, 0, MIXED_SCHEMA.field_count()),
                None
            );
        }

        assert_eq!(AneNchw64::total_bytes(&MIXED_SCHEMA, 0), 0);
    }

    #[test]
    fn polymorphic_kernel_on_ane_nchw64_matches_aos_and_soa_byte_for_byte() {
        let alloc = heap();
        let cap = 80;
        let count = 73;

        let mut aos = PolyTable::<Aos>::with_capacity_in(PARTICLE_SCHEMA, cap, alloc);
        let mut soa = PolyTable::<Soa>::with_capacity_in(PARTICLE_SCHEMA, cap, alloc);
        let mut ane = PolyTable::<AneNchw64>::with_capacity_in(PARTICLE_SCHEMA, cap, alloc);

        populate_particles(&mut aos, count);
        populate_particles(&mut soa, count);
        populate_particles(&mut ane, count);

        for step in 0..4 {
            let dt = if step % 2 == 0 { 0.015_625 } else { 0.031_25 };
            integrate_step(&mut aos, dt);
            integrate_step(&mut soa, dt);
            integrate_step(&mut ane, dt);
        }

        for row in 0..count {
            for field in 0..PARTICLE_SCHEMA.field_count() {
                let b_aos = aos.read_bytes(row, field).expect("aos");
                let b_soa = soa.read_bytes(row, field).expect("soa");
                let b_ane = ane.read_bytes(row, field).expect("ane");
                assert_eq!(b_ane, b_aos, "AneNchw64 vs Aos mismatch at row={row} field={field}");
                assert_eq!(b_ane, b_soa, "AneNchw64 vs Soa mismatch at row={row} field={field}");
            }
        }
    }

    #[test]
    fn lossless_convert_layout_round_trip_aos_ane_soa_aos() {
        let alloc = heap();
        let cap = 50;
        let count = 37;

        let mut orig = PolyTable::<Aos>::with_capacity_in(MIXED_SCHEMA, cap, alloc);
        for i in 0..count {
            let row = orig.push_zeroed().expect("fits");
            let idx = u32::try_from(i).expect("fits u32");
            let id = 0xCAFE_0000 ^ idx.wrapping_mul(2_654_435_761);
            let flag = u8::try_from((i * 29 + 7) & 0xFF).expect("masked");
            let px = f32::from_bits(0x3f80_0000 ^ idx.wrapping_mul(0x0101_0101));
            let py = f32::from(u16::try_from(i).expect("fits u16")) * -0.25;
            let tag = u16::try_from((i * 131 + 5) & 0xFFFF).expect("masked");

            assert!(orig.write_u32(row, 0, id));
            assert!(orig.write_bytes(row, 1, &[flag]));
            assert!(orig.write_f32(row, 2, px));
            assert!(orig.write_f32(row, 3, py));
            assert!(orig.write_bytes(row, 4, &tag.to_le_bytes()));
        }

        let as_ane: PolyTable<'_, AneNchw64> = orig.convert_layout(alloc);
        let as_soa: PolyTable<'_, Soa> = as_ane.convert_layout(alloc);
        let back_aos: PolyTable<'_, Aos> = as_soa.convert_layout(alloc);

        assert_eq!(as_ane.len(), count);
        assert_eq!(as_ane.capacity(), cap);
        assert_eq!(as_ane.backing_bytes() % 64, 0);
        assert_eq!(as_soa.len(), count);
        assert_eq!(back_aos.len(), count);

        for row in 0..count {
            for field in 0..MIXED_SCHEMA.field_count() {
                let expected = orig.read_bytes(row, field).expect("orig");
                assert_eq!(as_ane.read_bytes(row, field), Some(expected));
                assert_eq!(as_soa.read_bytes(row, field), Some(expected));
                assert_eq!(back_aos.read_bytes(row, field), Some(expected));
            }
        }
    }
}
