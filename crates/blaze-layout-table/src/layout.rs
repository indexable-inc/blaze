//! Table schema description and physical memory layouts (`Aos`, `Soa`, `AoSoA`, `Swizzled2D`).

/// Description of one typed column/field in a [`TableSchema`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldDesc {
    pub name: &'static str,
    pub size: u16,
    pub align: u16,
}

impl FieldDesc {
    /// Creates a field descriptor with an explicit byte size and alignment.
    pub const fn new(name: &'static str, size: u16, align: u16) -> Self {
        Self { name, size, align }
    }

    /// Creates a field descriptor matching the size and alignment of `T`.
    #[expect(
        blaze::as_cast,
        reason = "size_of::<T>() and align_of::<T>() are bounds-checked against u16::MAX before narrowing in const fn"
    )]
    pub const fn of<T>(name: &'static str) -> Self {
        let size = core::mem::size_of::<T>();
        let align = core::mem::align_of::<T>();
        assert!(size <= u16::MAX as usize, "FieldDesc::of size exceeds u16::MAX");
        assert!(align <= u16::MAX as usize, "FieldDesc::of align exceeds u16::MAX");
        Self { name, size: size as u16, align: align as u16 }
    }
}

/// Rounds `offset` up to the next multiple of `align` (treating `0` as `1`).
#[inline]
const fn align_up(offset: usize, align: usize) -> usize {
    let a = if align == 0 { 1 } else { align };
    let rem = offset % a;
    if rem == 0 { offset } else { offset + (a - rem) }
}

/// Checked variant of [`align_up`] returning `None` on `usize` overflow.
#[inline]
fn checked_align_up(offset: usize, align: usize) -> Option<usize> {
    let a = if align == 0 { 1 } else { align };
    let rem = offset % a;
    if rem == 0 { Some(offset) } else { offset.checked_add(a - rem) }
}

/// Fixed compile-time schema describing the fields of a [`crate::PolyTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TableSchema {
    pub fields: &'static [FieldDesc],
}

impl TableSchema {
    /// Constructs a schema from a static slice of field descriptors.
    pub const fn new(fields: &'static [FieldDesc]) -> Self {
        Self { fields }
    }

    /// Number of fields in each record.
    #[inline]
    pub const fn field_count(&self) -> usize {
        self.fields.len()
    }

    /// Returns the descriptor for `field_idx`, or `None` if out of bounds.
    #[inline]
    pub const fn field(&self, field_idx: usize) -> Option<FieldDesc> {
        if field_idx < self.fields.len() { Some(self.fields[field_idx]) } else { None }
    }

    /// Maximum field alignment across the schema (at least `1`).
    #[expect(blaze::as_cast, reason = "widening u16 alignment to usize in const fn")]
    pub const fn record_align(&self) -> usize {
        let mut max_align = 1usize;
        let mut i = 0;
        while i < self.fields.len() {
            let a = self.fields[i].align as usize;
            if a > max_align {
                max_align = a;
            }
            i += 1;
        }
        max_align
    }

    /// Byte offset of `field_idx` inside a single `AoS` record, respecting field alignments.
    ///
    /// # Panics
    ///
    /// Panics if `field_idx >= self.field_count()`.
    #[expect(blaze::as_cast, reason = "widening u16 size and alignment to usize in const fn")]
    pub const fn field_offset_aos(&self, field_idx: usize) -> usize {
        assert!(field_idx < self.fields.len(), "field_idx out of bounds for TableSchema");
        let mut offset = 0usize;
        let mut i = 0;
        while i < field_idx {
            let f = self.fields[i];
            offset = align_up(offset, f.align as usize) + (f.size as usize);
            i += 1;
        }
        align_up(offset, self.fields[field_idx].align as usize)
    }

    /// Byte size of one aligned `AoS` record, padded up to [`TableSchema::record_align`].
    #[expect(blaze::as_cast, reason = "widening u16 size and alignment to usize in const fn")]
    pub const fn record_size(&self) -> usize {
        let mut offset = 0usize;
        let mut i = 0;
        while i < self.fields.len() {
            let f = self.fields[i];
            offset = align_up(offset, f.align as usize) + (f.size as usize);
            i += 1;
        }
        align_up(offset, self.record_align())
    }

    /// Sum of raw field sizes without inter-field padding.
    #[expect(blaze::as_cast, reason = "widening u16 size to usize in const fn")]
    pub const fn unpadded_field_bytes(&self) -> usize {
        let mut total = 0usize;
        let mut i = 0;
        while i < self.fields.len() {
            total += self.fields[i].size as usize;
            i += 1;
        }
        total
    }
}

/// Runtime tag identifying a concrete physical memory layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LayoutKind {
    Aos,
    Soa,
    AoSoa { lane_width: u16 },
    Swizzled2D { tile_w: u16, tile_h: u16 },
}

/// Physical storage mapping from `(row, field)` to byte offsets inside a flat buffer.
pub trait PhysicalLayout: Copy + 'static {
    /// Static tag naming this layout and its tiling/lane parameters.
    const KIND: LayoutKind;

    /// Total backing bytes required to store `capacity` rows of `schema`.
    fn total_bytes(schema: &TableSchema, capacity: usize) -> usize;

    /// Byte offset of `(row, field)` inside a table of `capacity` rows, or `None` if out of
    /// bounds or on address overflow.
    fn byte_offset(schema: &TableSchema, capacity: usize, row: usize, field: usize) -> Option<usize>;

    /// Whether adjacent rows of a field of size `field_size` occupy contiguous strides of
    /// `field_size` bytes (ideal for SIMD vector loads and coalesced GPU warps).
    fn is_field_contiguous(field_size: usize) -> bool;
}

/// Standard Array-of-Structures layout: `[row0_f0, row0_f1, row1_f0, row1_f1, ...]`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Aos;

impl PhysicalLayout for Aos {
    const KIND: LayoutKind = LayoutKind::Aos;

    #[inline]
    fn total_bytes(schema: &TableSchema, capacity: usize) -> usize {
        schema.record_size().checked_mul(capacity).expect("Aos total_bytes overflow")
    }

    #[inline]
    fn byte_offset(schema: &TableSchema, capacity: usize, row: usize, field: usize) -> Option<usize> {
        if row >= capacity || field >= schema.field_count() {
            return None;
        }
        let rec = schema.record_size();
        let field_off = schema.field_offset_aos(field);
        row.checked_mul(rec)?.checked_add(field_off)
    }

    #[inline]
    fn is_field_contiguous(_field_size: usize) -> bool {
        false
    }
}

/// Pure Structure-of-Arrays columnar layout: `[f0_row0..f0_rowN, f1_row0..f1_rowN, ...]`.
///
/// Adjacent rows of any field sit at exact `field_size`-byte strides, giving 100% coalesced
/// single-field GPU loads and unit-stride CPU SIMD streams.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Soa;

impl Soa {
    /// Returns the starting byte offset of column `field` for a table of `capacity` rows.
    fn column_offset(schema: &TableSchema, capacity: usize, field: usize) -> Option<usize> {
        if field >= schema.field_count() {
            return None;
        }
        let mut offset = 0usize;
        for f in &schema.fields[..field] {
            let align = usize::from(f.align);
            let size = usize::from(f.size);
            offset = checked_align_up(offset, align)?;
            offset = offset.checked_add(size.checked_mul(capacity)?)?;
        }
        checked_align_up(offset, usize::from(schema.fields[field].align))
    }
}

impl PhysicalLayout for Soa {
    const KIND: LayoutKind = LayoutKind::Soa;

    fn total_bytes(schema: &TableSchema, capacity: usize) -> usize {
        if capacity == 0 {
            return 0;
        }
        let mut offset = 0usize;
        for f in schema.fields {
            let align = usize::from(f.align);
            let size = usize::from(f.size);
            offset = checked_align_up(offset, align).expect("Soa column align overflow");
            let col_bytes = size.checked_mul(capacity).expect("Soa column size overflow");
            offset = offset.checked_add(col_bytes).expect("Soa total_bytes overflow");
        }
        offset
    }

    #[inline]
    fn byte_offset(schema: &TableSchema, capacity: usize, row: usize, field: usize) -> Option<usize> {
        if row >= capacity || field >= schema.field_count() {
            return None;
        }
        let col_base = Self::column_offset(schema, capacity, field)?;
        let field_size = usize::from(schema.fields[field].size);
        col_base.checked_add(row.checked_mul(field_size)?)
    }

    #[inline]
    fn is_field_contiguous(field_size: usize) -> bool {
        field_size > 0
    }
}

/// Array-of-Structures-of-Arrays layout blocked into SIMD/warp chunks of `LANE_WIDTH` rows:
/// `[f0[0..W], f1[0..W], ..., f0[W..2W], f1[W..2W], ...]`.
///
/// Combines unit-stride SIMD/warp coalescing within each chunk with single-stream spatial
/// locality across hot fields of the same chunk.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct AoSoA<const LANE_WIDTH: usize>;

impl<const LANE_WIDTH: usize> AoSoA<LANE_WIDTH> {
    /// Byte offset of `field`'s `LANE_WIDTH`-element slice inside a single chunk.
    fn chunk_field_offset(schema: &TableSchema, field: usize) -> Option<usize> {
        if field >= schema.field_count() {
            return None;
        }
        let mut offset = 0usize;
        for f in &schema.fields[..field] {
            offset = checked_align_up(offset, usize::from(f.align))?;
            let lane_bytes = usize::from(f.size).checked_mul(LANE_WIDTH)?;
            offset = offset.checked_add(lane_bytes)?;
        }
        checked_align_up(offset, usize::from(schema.fields[field].align))
    }

    /// Total byte size of one `LANE_WIDTH`-row chunk, aligned to [`TableSchema::record_align`].
    pub fn chunk_bytes(schema: &TableSchema) -> usize {
        let _ = Self::KIND;
        let mut offset = 0usize;
        for f in schema.fields {
            offset = checked_align_up(offset, usize::from(f.align)).expect("AoSoA chunk align overflow");
            let lane_bytes = usize::from(f.size).checked_mul(LANE_WIDTH).expect("AoSoA lane_bytes overflow");
            offset = offset.checked_add(lane_bytes).expect("AoSoA chunk_bytes overflow");
        }
        checked_align_up(offset, schema.record_align()).expect("AoSoA chunk tail align overflow")
    }
}

impl<const LANE_WIDTH: usize> PhysicalLayout for AoSoA<LANE_WIDTH> {
    #[expect(
        blaze::as_cast,
        reason = "LANE_WIDTH is statically asserted to lie in 1..=u16::MAX before narrowing"
    )]
    const KIND: LayoutKind = LayoutKind::AoSoa {
        lane_width: const {
            assert!(LANE_WIDTH >= 1, "AoSoA LANE_WIDTH must be at least 1");
            assert!(LANE_WIDTH <= u16::MAX as usize, "AoSoA LANE_WIDTH must fit in u16");
            LANE_WIDTH as u16
        },
    };

    fn total_bytes(schema: &TableSchema, capacity: usize) -> usize {
        let _ = Self::KIND;
        if capacity == 0 {
            return 0;
        }
        let chunks = capacity.div_ceil(LANE_WIDTH);
        chunks.checked_mul(Self::chunk_bytes(schema)).expect("AoSoA total_bytes overflow")
    }

    #[inline]
    fn byte_offset(schema: &TableSchema, capacity: usize, row: usize, field: usize) -> Option<usize> {
        let _ = Self::KIND;
        if row >= capacity || field >= schema.field_count() {
            return None;
        }
        let chunk = row / LANE_WIDTH;
        let lane = row % LANE_WIDTH;
        let chunk_base = chunk.checked_mul(Self::chunk_bytes(schema))?;
        let field_base = Self::chunk_field_offset(schema, field)?;
        let elem_off = lane.checked_mul(usize::from(schema.fields[field].size))?;
        chunk_base.checked_add(field_base)?.checked_add(elem_off)
    }

    #[inline]
    fn is_field_contiguous(field_size: usize) -> bool {
        LANE_WIDTH > 1 && field_size > 0
    }
}

/// 2D tiled Morton/XOR-swizzled layout (`TILE_W × TILE_H`) for 2D stencil, image, and GPU
/// tile locality.
///
/// Logical row indices `0..capacity` are mapped onto a 2D tile grid whose width is a multiple
/// of `TILE_W` near `isqrt(capacity)`. For power-of-two tiles, in-tile coordinates
/// `(local_x, local_y)` undergo an invertible XOR bank swizzle (`local_x ^ (local_y & (TILE_W - 1))`)
/// followed by bit-interleaved Morton Z-order, keeping every aligned `2^k × 2^k` quad
/// contiguous in memory while avoiding bank conflicts. Non-power-of-two tiles use exact
/// tile-local row-major indexing.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Swizzled2D<const TILE_W: usize, const TILE_H: usize>;

impl<const TILE_W: usize, const TILE_H: usize> Swizzled2D<TILE_W, TILE_H> {
    /// Returns `(tiles_x, tiles_y, grid_w)` covering `capacity` logical rows.
    #[inline]
    pub fn grid_dims(capacity: usize) -> (usize, usize, usize) {
        let _ = Self::KIND;
        if capacity == 0 {
            return (0, 0, 0);
        }
        let approx_side = capacity.isqrt().max(1);
        let tiles_x = approx_side.div_ceil(TILE_W).max(1);
        let grid_w = tiles_x.checked_mul(TILE_W).expect("Swizzled2D grid_w overflow");
        let rows_y = capacity.div_ceil(grid_w);
        let tiles_y = rows_y.div_ceil(TILE_H).max(1);
        (tiles_x, tiles_y, grid_w)
    }

    /// Invertible in-tile swizzle mapping `(local_x, local_y)` into `0..(TILE_W * TILE_H)`.
    #[inline]
    pub const fn swizzle_in_tile(local_x: usize, local_y: usize) -> usize {
        if TILE_W.is_power_of_two() && TILE_H.is_power_of_two() {
            let bw = TILE_W.trailing_zeros();
            let bh = TILE_H.trailing_zeros();
            let swizzled_x = local_x ^ (local_y & (TILE_W - 1));
            let shared = if bw < bh { bw } else { bh };
            let mut out = 0usize;
            let mut bit = 0u32;
            while bit < shared {
                let bx = (swizzled_x >> bit) & 1;
                let by = (local_y >> bit) & 1;
                out |= bx << (2 * bit);
                out |= by << (2 * bit + 1);
                bit += 1;
            }
            if bw > shared {
                out |= (swizzled_x >> shared) << (2 * shared);
            } else if bh > shared {
                out |= (local_y >> shared) << (2 * shared);
            }
            out
        } else {
            local_y * TILE_W + local_x
        }
    }

    /// Maps a logical row index `row < capacity` to its physical swizzled record slot.
    #[inline]
    pub fn physical_slot(capacity: usize, row: usize) -> Option<usize> {
        let _ = Self::KIND;
        if row >= capacity {
            return None;
        }
        let (tiles_x, _tiles_y, grid_w) = Self::grid_dims(capacity);
        let tile_area = TILE_W.checked_mul(TILE_H)?;
        let x = row % grid_w;
        let y = row / grid_w;
        let tile_x = x / TILE_W;
        let tile_y = y / TILE_H;
        let local_x = x % TILE_W;
        let local_y = y % TILE_H;
        let tile_idx = tile_y.checked_mul(tiles_x)?.checked_add(tile_x)?;
        let in_tile = Self::swizzle_in_tile(local_x, local_y);
        tile_idx.checked_mul(tile_area)?.checked_add(in_tile)
    }
}

impl<const TILE_W: usize, const TILE_H: usize> PhysicalLayout for Swizzled2D<TILE_W, TILE_H> {
    #[expect(
        blaze::as_cast,
        reason = "TILE_W and TILE_H are statically asserted to lie in 1..=u16::MAX before narrowing"
    )]
    const KIND: LayoutKind = LayoutKind::Swizzled2D {
        tile_w: const {
            assert!(TILE_W >= 1, "Swizzled2D TILE_W must be at least 1");
            assert!(TILE_W <= u16::MAX as usize, "Swizzled2D TILE_W must fit in u16");
            TILE_W as u16
        },
        tile_h: const {
            assert!(TILE_H >= 1, "Swizzled2D TILE_H must be at least 1");
            assert!(TILE_H <= u16::MAX as usize, "Swizzled2D TILE_H must fit in u16");
            TILE_H as u16
        },
    };

    fn total_bytes(schema: &TableSchema, capacity: usize) -> usize {
        let _ = Self::KIND;
        if capacity == 0 {
            return 0;
        }
        let (tiles_x, tiles_y, _) = Self::grid_dims(capacity);
        let tile_area = TILE_W.checked_mul(TILE_H).expect("Swizzled2D tile_area overflow");
        let total_tiles = tiles_x.checked_mul(tiles_y).expect("Swizzled2D total_tiles overflow");
        let padded_slots = total_tiles.checked_mul(tile_area).expect("Swizzled2D padded_slots overflow");
        padded_slots.checked_mul(schema.record_size()).expect("Swizzled2D total_bytes overflow")
    }

    #[inline]
    fn byte_offset(schema: &TableSchema, capacity: usize, row: usize, field: usize) -> Option<usize> {
        let _ = Self::KIND;
        if row >= capacity || field >= schema.field_count() {
            return None;
        }
        let phys_slot = Self::physical_slot(capacity, row)?;
        let rec = schema.record_size();
        let field_off = schema.field_offset_aos(field);
        phys_slot.checked_mul(rec)?.checked_add(field_off)
    }

    #[inline]
    fn is_field_contiguous(_field_size: usize) -> bool {
        false
    }
}
