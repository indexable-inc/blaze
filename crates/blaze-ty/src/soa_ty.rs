//! Comptime-reflected `Soa<T>` column layout planner with automatic `bool` bit-packing.
//!
//! Replaces fixed-arity `soa!` macros (capped at 12 fields) and manual `NodeFlags` bitmasks by
//! planning an arbitrary-arity `Soa<T>` directly from `#[comptime] fields_of(T)`:
//!
//! 1. **Arbitrary field counts**: no macro arity cap (`> 12` fields supported seamlessly).
//! 2. **Automatic `bool` bit-packing**: all `bool` fields are packed into 1-bit [`BitPackSlot`]s
//!    inside packed byte (`u8`, 8 bools/column — 8× smaller than `Vec<bool>`) or 64-bit word
//!    (`u64`, 64 bools/column) physical columns, eliminating hand-written flag bitmasks.
//! 3. **Zero-sized field elision**: zero-sized non-`bool` fields occupy no physical slab column
//!    ([`SoaColStorage::ZeroSized`]).
//! 4. **Alignment-sorted single-slab layout**: physical columns are ordered by descending
//!    alignment (ties broken deterministically), so for any capacity `cap`, every column starts at
//!    `row_prefix * cap` aligned to `elem_align` with **zero inter-column padding**.
//! 5. **Physical disjointness proofs**: [`SoaLayoutPlan::are_fields_disjoint`] proves when two
//!    fields can be mutably borrowed simultaneously — flagging two `bool`s packed into the same
//!    `word_col` as conflicting while permitting disjoint `Direct` columns, `bool`s in distinct
//!    `word_col`s, and arbitrary concurrent immutable reads.

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;

use blaze_int::Cast;
use blaze_own::Vec;

/// Comptime-reflected layout descriptor for one field of `T` in `Soa<T>`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SoaFieldDesc {
    /// Zero-based declaration field identifier from `fields_of(T)`.
    pub field_id: u16,
    /// Size of the field type in bytes (`0` for ZSTs, `1` for `bool`).
    pub size: u32,
    /// Natural alignment of the field type in bytes (power of two, `>= 1`).
    pub align: u32,
    /// Whether the field has type `bool` and should be automatically bit-packed.
    pub is_bool: bool,
    /// Whether dropping elements of this field runs drop glue.
    pub needs_drop: bool,
}

impl SoaFieldDesc {
    /// Constructs a general field descriptor.
    #[inline]
    pub const fn new(
        field_id: u16,
        size: u32,
        align: u32,
        is_bool: bool,
        needs_drop: bool,
    ) -> Self {
        Self { field_id, size, align, is_bool, needs_drop }
    }

    /// Constructs a `bool` field descriptor (size 1, align 1, auto bit-packed, no drop glue).
    #[inline]
    pub const fn bool_field(field_id: u16) -> Self {
        Self { field_id, size: 1, align: 1, is_bool: true, needs_drop: false }
    }

    /// Constructs a zero-sized field descriptor (size 0, align 1).
    #[inline]
    pub const fn zst(field_id: u16, needs_drop: bool) -> Self {
        Self { field_id, size: 0, align: 1, is_bool: false, needs_drop }
    }
}

/// Packing granularity for automatic `bool` bit-pack physical columns.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BitPackWord {
    /// Pack 8 `bool` fields into each 1-byte (`u8`, align 1) physical column (default).
    U8,
    /// Pack 64 `bool` fields into each 8-byte (`u64`, align 8) physical column.
    U64,
}

impl BitPackWord {
    /// Number of 1-bit `bool` slots carried by each packed column word.
    #[inline]
    pub const fn bits_per_word(self) -> u8 {
        match self {
            Self::U8 => 8,
            Self::U64 => 64,
        }
    }

    /// Byte size of one packed word element.
    #[inline]
    pub const fn byte_size(self) -> u32 {
        match self {
            Self::U8 => 1,
            Self::U64 => 8,
        }
    }

    /// Natural alignment in bytes of one packed word element.
    #[inline]
    pub const fn align(self) -> u32 {
        self.byte_size()
    }
}

/// Location of a single bit-packed `bool` field inside its physical word column.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BitPackSlot {
    /// Physical column index (`PhysicalCol::col_idx`) holding this packed word column.
    pub word_col: u16,
    /// Bit position within the packed word (`0..8` for `U8`, `0..64` for `U64`).
    pub bit_idx: u8,
}

impl BitPackSlot {
    /// Single-bit mask in a `u64` word (`1u64 << bit_idx`, or `0` if `bit_idx >= 64`).
    #[inline]
    pub const fn bit_mask(self) -> u64 {
        if self.bit_idx < 64 {
            1u64 << Cast::<u8, u32>::widen(self.bit_idx)
        } else {
            0
        }
    }
}

/// Physical storage strategy chosen for one logical field of `Soa<T>`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SoaColStorage {
    /// Dedicated contiguous array column in the single slab allocation.
    Direct { col_idx: u16, size: u32, align: u32 },
    /// 1-bit slot packed inside a shared bit-pack byte/word column.
    BitPacked(BitPackSlot),
    /// Zero-sized field requiring no slab storage.
    ZeroSized,
}

/// Mapping from a logical `field_id` of `T` to its computed [`SoaColStorage`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ColumnPlace {
    pub field_id: u16,
    pub storage: SoaColStorage,
}

/// Origin of a physical column inside the alignment-sorted single slab.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PhysicalColKind {
    /// Direct column storing logical field `field_id`.
    Direct { field_id: u16 },
    /// Packed `bool` word column #`word_idx` carrying `bit_count` active `bool` fields.
    BitPackWord { word_idx: u16, bit_count: u8 },
}

/// One physical column in the single-slab layout, sorted by descending alignment.
///
/// For any capacity `cap`, this column starts at byte offset `row_prefix * cap` from the slab
/// base. Because physical columns are sorted by descending power-of-two alignment and every
/// element size is a multiple of its alignment, `row_prefix * cap` is always aligned to
/// `elem_align` with **zero inter-column padding**.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PhysicalCol {
    /// Zero-based index of this physical column in [`SoaLayoutPlan::physical_cols`].
    pub col_idx: u16,
    /// Size of one element in this physical column (in bytes).
    pub elem_size: u32,
    /// Alignment of one element in this physical column (power of two, in bytes).
    pub elem_align: u32,
    /// Sum of `elem_size` of all preceding physical columns (bytes per element before this column).
    pub row_prefix: u64,
    /// Whether this column is a direct field column or a packed `bool` word column.
    pub kind: PhysicalColKind,
}

/// Typed validation or allocation failure when computing a [`SoaLayoutPlan`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SoaLayoutError {
    /// Two descriptors shared the same `field_id`.
    DuplicateFieldId { field_id: u16 },
    /// Field alignment was zero or not a power of two.
    InvalidAlign { field_id: u16, align: u32 },
    /// Non-zero field size was not an exact multiple of its alignment.
    SizeNotMultipleOfAlign { field_id: u16, size: u32, align: u32 },
    /// Total physical column count exceeded `u16::MAX`.
    TooManyColumns { count: usize },
    /// Row stride byte sum overflowed `u64`.
    LayoutOverflow,
    /// Caller's allocator refused memory while building the layout plan.
    AllocFailed,
}

impl fmt::Display for SoaLayoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::DuplicateFieldId { field_id } => {
                write!(f, "duplicate field_id {field_id} in Soa<T> layout")
            }
            Self::InvalidAlign { field_id, align } => {
                write!(
                    f,
                    "field {field_id} has invalid alignment {align} (must be a non-zero power of two)"
                )
            }
            Self::SizeNotMultipleOfAlign { field_id, size, align } => {
                write!(
                    f,
                    "field {field_id} size {size} is not a multiple of alignment {align}"
                )
            }
            Self::TooManyColumns { count } => {
                write!(f, "Soa<T> physical column count {count} exceeds {}", u16::MAX)
            }
            Self::LayoutOverflow => write!(f, "Soa<T> row stride overflowed u64"),
            Self::AllocFailed => write!(f, "allocator refused memory for SoaLayoutPlan"),
        }
    }
}

impl core::error::Error for SoaLayoutError {}

#[derive(Clone, Copy)]
struct PendingCol {
    elem_size: u32,
    elem_align: u32,
    kind: PhysicalColKind,
}

impl PendingCol {
    /// Total deterministic ordering: descending alignment, then Direct before BitPackWord,
    /// then ascending logical id.
    fn cmp_layout(&self, other: &Self) -> Ordering {
        other
            .elem_align
            .cmp(&self.elem_align)
            .then_with(|| match (self.kind, other.kind) {
                (PhysicalColKind::Direct { field_id: a }, PhysicalColKind::Direct { field_id: b }) => {
                    a.cmp(&b)
                }
                (PhysicalColKind::Direct { .. }, PhysicalColKind::BitPackWord { .. }) => {
                    Ordering::Less
                }
                (PhysicalColKind::BitPackWord { .. }, PhysicalColKind::Direct { .. }) => {
                    Ordering::Greater
                }
                (
                    PhysicalColKind::BitPackWord { word_idx: a, .. },
                    PhysicalColKind::BitPackWord { word_idx: b, .. },
                ) => a.cmp(&b),
            })
    }
}

/// Computed single-slab physical layout plan for `Soa<T>` with arbitrary field counts and
/// automatic `bool` bit-packing.
#[derive(Debug)]
pub struct SoaLayoutPlan<A: Allocator> {
    places: Vec<ColumnPlace, A>,
    physical_cols: Vec<PhysicalCol, A>,
    bitpack_word: BitPackWord,
    direct_col_count: u16,
    bitpack_word_count: u16,
    bool_field_count: u16,
    zst_field_count: u16,
    row_stride: u64,
    slab_align: u32,
    any_needs_drop: bool,
}

impl<A: Allocator + Copy> SoaLayoutPlan<A> {
    /// Plans a single-slab `Soa<T>` layout using default 8-bit (`u8`) `bool` bit-packing.
    pub fn compute_in(fields: &[SoaFieldDesc], alloc: A) -> Result<Self, SoaLayoutError> {
        Self::compute_with_word_in(fields, BitPackWord::U8, alloc)
    }

    /// Plans a single-slab `Soa<T>` layout with explicit [`BitPackWord`] width (`U8` or `U64`).
    pub fn compute_with_word_in(
        fields: &[SoaFieldDesc],
        bitpack_word: BitPackWord,
        alloc: A,
    ) -> Result<Self, SoaLayoutError> {
        // 1. Validate descriptors & detect duplicate field_ids without recursion or stops.
        for (i, fi) in fields.iter().enumerate() {
            if fi.align == 0 || !fi.align.is_power_of_two() {
                return Err(SoaLayoutError::InvalidAlign {
                    field_id: fi.field_id,
                    align: fi.align,
                });
            }
            if !fi.is_bool && fi.size > 0 && !fi.size.is_multiple_of(fi.align) {
                return Err(SoaLayoutError::SizeNotMultipleOfAlign {
                    field_id: fi.field_id,
                    size: fi.size,
                    align: fi.align,
                });
            }
            for fj in fields.get(i + 1..).unwrap_or(&[]) {
                if fi.field_id == fj.field_id {
                    return Err(SoaLayoutError::DuplicateFieldId { field_id: fi.field_id });
                }
            }
        }

        // 2. Partition fields into Direct columns, BitPacked bools, and ZeroSized fields.
        let mut pending: Vec<PendingCol, A> =
            Vec::try_with_capacity_in(fields.len(), alloc).map_err(|_| SoaLayoutError::AllocFailed)?;
        // Track provisional `(field_id, word_idx, bit_idx)` for bools before alignment sort.
        let mut bool_assignments: Vec<(u16, u16, u8), A> = Vec::new_in(alloc);

        let bits_per_word = bitpack_word.bits_per_word();
        let mut direct_count: u16 = 0;
        let mut bool_count: u16 = 0;
        let mut zst_count: u16 = 0;
        let mut any_needs_drop = false;

        for &f in fields {
            if f.needs_drop {
                any_needs_drop = true;
            }
            if f.is_bool {
                let bpw_u16 = u16::from(bits_per_word);
                let word_idx = bool_count / bpw_u16;
                let bit_idx = u8::try_from(bool_count % bpw_u16)
                    .map_err(|_| SoaLayoutError::LayoutOverflow)?;
                bool_assignments
                    .try_push((f.field_id, word_idx, bit_idx))
                    .map_err(|_| SoaLayoutError::AllocFailed)?;
                bool_count = bool_count
                    .checked_add(1)
                    .ok_or(SoaLayoutError::TooManyColumns { count: fields.len() })?;
            } else if f.size == 0 {
                zst_count = zst_count
                    .checked_add(1)
                    .ok_or(SoaLayoutError::TooManyColumns { count: fields.len() })?;
            } else {
                pending
                    .try_push(PendingCol {
                        elem_size: f.size,
                        elem_align: f.align,
                        kind: PhysicalColKind::Direct { field_id: f.field_id },
                    })
                    .map_err(|_| SoaLayoutError::AllocFailed)?;
                direct_count = direct_count
                    .checked_add(1)
                    .ok_or(SoaLayoutError::TooManyColumns { count: fields.len() })?;
            }
        }

        let bpw_u16 = u16::from(bits_per_word);
        let bitpack_word_count = if bool_count == 0 {
            0
        } else {
            let full = bool_count / bpw_u16;
            let rem = bool_count % bpw_u16;
            if rem == 0 { full } else { full.saturating_add(1) }
        };

        for word_idx in 0..bitpack_word_count {
            let remaining = bool_count.saturating_sub(word_idx.saturating_mul(bpw_u16));
            let bit_count_u16 = if remaining >= bpw_u16 { bpw_u16 } else { remaining };
            let bit_count = u8::try_from(bit_count_u16)
                .map_err(|_| SoaLayoutError::LayoutOverflow)?;
            pending
                .try_push(PendingCol {
                    elem_size: bitpack_word.byte_size(),
                    elem_align: bitpack_word.align(),
                    kind: PhysicalColKind::BitPackWord { word_idx, bit_count },
                })
                .map_err(|_| SoaLayoutError::AllocFailed)?;
        }

        if pending.len() > usize::from(u16::MAX) {
            return Err(SoaLayoutError::TooManyColumns { count: pending.len() });
        }

        // 3. Sort all physical columns by descending alignment for zero inter-column padding.
        pending.as_mut_slice().sort_unstable_by(PendingCol::cmp_layout);

        // 4. Finalize physical columns, prefix byte sums, and slab alignment.
        let mut physical_cols: Vec<PhysicalCol, A> =
            Vec::try_with_capacity_in(pending.len(), alloc)
                .map_err(|_| SoaLayoutError::AllocFailed)?;
        let mut row_stride: u64 = 0;
        let mut slab_align: u32 = 1;

        for (idx, col) in pending.as_slice().iter().enumerate() {
            let col_idx = u16::try_from(idx)
                .map_err(|_| SoaLayoutError::TooManyColumns { count: pending.len() })?;
            if col.elem_align > slab_align {
                slab_align = col.elem_align;
            }
            physical_cols
                .try_push(PhysicalCol {
                    col_idx,
                    elem_size: col.elem_size,
                    elem_align: col.elem_align,
                    row_prefix: row_stride,
                    kind: col.kind,
                })
                .map_err(|_| SoaLayoutError::AllocFailed)?;
            row_stride = row_stride
                .checked_add(u64::from(col.elem_size))
                .ok_or(SoaLayoutError::LayoutOverflow)?;
        }

        // 5. Build logical `ColumnPlace` table in declaration order pointing into final `col_idx`s.
        let mut places: Vec<ColumnPlace, A> = Vec::try_with_capacity_in(fields.len(), alloc)
            .map_err(|_| SoaLayoutError::AllocFailed)?;

        for &f in fields {
            let storage = if f.is_bool {
                let mut found_slot = None;
                for &(bfid, word_idx, bit_idx) in bool_assignments.as_slice() {
                    if bfid == f.field_id {
                        for pcol in physical_cols.as_slice() {
                            if matches!(
                                pcol.kind,
                                PhysicalColKind::BitPackWord { word_idx: wi, .. } if wi == word_idx
                            ) {
                                found_slot = Some(BitPackSlot {
                                    word_col: pcol.col_idx,
                                    bit_idx,
                                });
                                break;
                            }
                        }
                        break;
                    }
                }
                let Some(slot) = found_slot else {
                    return Err(SoaLayoutError::LayoutOverflow);
                };
                SoaColStorage::BitPacked(slot)
            } else if f.size == 0 {
                SoaColStorage::ZeroSized
            } else {
                let mut found_col = None;
                for pcol in physical_cols.as_slice() {
                    if matches!(
                        pcol.kind,
                        PhysicalColKind::Direct { field_id: fid } if fid == f.field_id
                    ) {
                        found_col = Some(pcol.col_idx);
                        break;
                    }
                }
                let Some(col_idx) = found_col else {
                    return Err(SoaLayoutError::LayoutOverflow);
                };
                SoaColStorage::Direct { col_idx, size: f.size, align: f.align }
            };
            places
                .try_push(ColumnPlace { field_id: f.field_id, storage })
                .map_err(|_| SoaLayoutError::AllocFailed)?;
        }

        Ok(Self {
            places,
            physical_cols,
            bitpack_word,
            direct_col_count: direct_count,
            bitpack_word_count,
            bool_field_count: bool_count,
            zst_field_count: zst_count,
            row_stride,
            slab_align,
            any_needs_drop,
        })
    }
}

impl<A: Allocator> SoaLayoutPlan<A> {
    /// All logical field places in original declaration order.
    #[inline]
    pub fn places(&self) -> &[ColumnPlace] {
        self.places.as_slice()
    }

    /// Looks up the storage [`ColumnPlace`] for `field_id`.
    #[inline]
    pub fn place_of(&self, field_id: u16) -> Option<ColumnPlace> {
        self.places.as_slice().iter().copied().find(|p| p.field_id == field_id)
    }

    /// All physical slab columns sorted by descending alignment.
    #[inline]
    pub fn physical_cols(&self) -> &[PhysicalCol] {
        self.physical_cols.as_slice()
    }

    /// Looks up a physical slab column by its `col_idx`.
    #[inline]
    pub fn physical_col(&self, col_idx: u16) -> Option<PhysicalCol> {
        let idx = usize::from(col_idx);
        self.physical_cols.as_slice().get(idx).copied()
    }

    /// Bit-packing word width configured for this layout.
    #[inline]
    pub const fn bitpack_word(&self) -> BitPackWord {
        self.bitpack_word
    }

    /// Total number of logical fields in `T`.
    #[inline]
    pub fn field_count(&self) -> usize {
        self.places.len()
    }

    /// Number of direct (non-ZST, non-`bool`) physical columns.
    #[inline]
    pub const fn direct_col_count(&self) -> u16 {
        self.direct_col_count
    }

    /// Number of bit-packed `bool` byte/word physical columns.
    #[inline]
    pub const fn bitpack_word_count(&self) -> u16 {
        self.bitpack_word_count
    }

    /// Number of logical `bool` fields packed across the bit-pack columns.
    #[inline]
    pub const fn bool_field_count(&self) -> u16 {
        self.bool_field_count
    }

    /// Number of elided zero-sized logical fields.
    #[inline]
    pub const fn zst_field_count(&self) -> u16 {
        self.zst_field_count
    }

    /// Total bytes per row across all physical columns (with all `bool`s bit-packed).
    #[inline]
    pub const fn row_stride(&self) -> u64 {
        self.row_stride
    }

    /// Required alignment of the single slab allocation (power of two, `>= 1`).
    #[inline]
    pub const fn slab_align(&self) -> u32 {
        self.slab_align
    }

    /// Whether any logical field in `T` requires drop glue.
    #[inline]
    pub const fn any_needs_drop(&self) -> bool {
        self.any_needs_drop
    }

    /// Total single-slab byte size for `cap` rows (`row_stride * cap`), checked for overflow.
    #[inline]
    pub fn slab_bytes_for_cap(&self, cap: usize) -> Option<u64> {
        let cap_u64 = u64::try_from(cap).ok()?;
        self.row_stride.checked_mul(cap_u64)
    }

    /// Exact byte offset of physical column `col_idx` within a slab of capacity `cap`.
    #[inline]
    pub fn slab_offset_for_cap(&self, col_idx: u16, cap: usize) -> Option<u64> {
        let col = self.physical_col(col_idx)?;
        let cap_u64 = u64::try_from(cap).ok()?;
        col.row_prefix.checked_mul(cap_u64)
    }

    /// Exact byte offset of logical field `field_id`'s backing physical column for capacity `cap`
    /// (`Some(0)` for [`SoaColStorage::ZeroSized`]).
    #[inline]
    pub fn field_slab_offset_for_cap(&self, field_id: u16, cap: usize) -> Option<u64> {
        let place = self.place_of(field_id)?;
        match place.storage {
            SoaColStorage::Direct { col_idx, .. } => self.slab_offset_for_cap(col_idx, cap),
            SoaColStorage::BitPacked(slot) => self.slab_offset_for_cap(slot.word_col, cap),
            SoaColStorage::ZeroSized => Some(0),
        }
    }

    /// Proves whether logical fields `a` and `b` occupy physically disjoint storage for
    /// simultaneous exclusive (`&mut`) borrowing.
    ///
    /// - Returns `false` if `a == b` or either field is absent from the plan.
    /// - Returns `false` if both `a` and `b` are bit-packed `bool`s sharing the same `word_col`
    ///   (mutating one bit performs a read-modify-write on the shared byte/word).
    /// - Returns `true` for distinct `Direct` fields, a `Direct` field vs a `BitPacked` `bool`,
    ///   two `BitPacked` `bool`s in **different** `word_col`s, or a distinct `ZeroSized` field.
    #[inline]
    pub fn are_fields_disjoint(&self, a: u16, b: u16) -> bool {
        if a == b {
            return false;
        }
        let (Some(pa), Some(pb)) = (self.place_of(a), self.place_of(b)) else {
            return false;
        };
        match (pa.storage, pb.storage) {
            (SoaColStorage::ZeroSized, _) | (_, SoaColStorage::ZeroSized) => true,
            (
                SoaColStorage::Direct { col_idx: ca, .. },
                SoaColStorage::Direct { col_idx: cb, .. },
            ) => ca != cb,
            (SoaColStorage::Direct { .. }, SoaColStorage::BitPacked(_))
            | (SoaColStorage::BitPacked(_), SoaColStorage::Direct { .. }) => true,
            (SoaColStorage::BitPacked(sa), SoaColStorage::BitPacked(sb)) => {
                sa.word_col != sb.word_col
            }
        }
    }

    /// Permission-aware simultaneous borrow check for fields `a` and `b`:
    ///
    /// - Concurrent immutable reads (`!a_mut && !b_mut`) always succeed for any two valid fields
    ///   (including the same field or two `bool`s packed into the same `word_col`).
    /// - Any borrow pair where at least one side is mutable requires
    ///   [`Self::are_fields_disjoint`].
    #[inline]
    pub fn can_borrow_simultaneously(
        &self,
        a: u16,
        a_mut: bool,
        b: u16,
        b_mut: bool,
    ) -> bool {
        if self.place_of(a).is_none() || self.place_of(b).is_none() {
            return false;
        }
        if !a_mut && !b_mut {
            return true;
        }
        self.are_fields_disjoint(a, b)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::*;

    #[test]
    fn twenty_field_struct_exceeds_macro_cap_and_packs_bools_with_zero_padding() {
        let h = heap();
        let alloc = h.alloc();

        // 20-field struct (> 12 old macro cap): mixed alignments, 4 bools, 2 ZSTs.
        let fields = [
            SoaFieldDesc::new(0, 1, 1, false, false),   // u8
            SoaFieldDesc::bool_field(1),                // bool 0
            SoaFieldDesc::new(2, 4, 4, false, false),   // u32
            SoaFieldDesc::new(3, 8, 8, false, true),    // Ptr/Handle (needs_drop)
            SoaFieldDesc::zst(4, false),                // PhantomData
            SoaFieldDesc::new(5, 16, 16, false, false), // u128
            SoaFieldDesc::new(6, 2, 2, false, false),   // u16
            SoaFieldDesc::bool_field(7),                // bool 1
            SoaFieldDesc::new(8, 8, 8, false, false),   // u64
            SoaFieldDesc::new(9, 4, 4, false, false),   // u32
            SoaFieldDesc::bool_field(10),               // bool 2
            SoaFieldDesc::new(11, 2, 2, false, false),  // u16
            SoaFieldDesc::new(12, 1, 1, false, false),  // u8
            SoaFieldDesc::new(13, 16, 16, false, false), // u128
            SoaFieldDesc::zst(14, false),               // ()
            SoaFieldDesc::new(15, 4, 4, false, false),  // u32
            SoaFieldDesc::new(16, 8, 8, false, false),  // u64
            SoaFieldDesc::bool_field(17),               // bool 3
            SoaFieldDesc::new(18, 4, 4, false, false),  // u32
            SoaFieldDesc::new(19, 2, 2, false, false),  // u16
        ];

        let Ok(plan) = SoaLayoutPlan::compute_in(&fields, alloc) else {
            panic!("20-field SoaLayoutPlan must succeed");
        };

        assert_eq!(plan.field_count(), 20);
        assert_eq!(plan.direct_col_count(), 14);
        assert_eq!(plan.bool_field_count(), 4);
        assert_eq!(plan.bitpack_word_count(), 1); // all 4 bools fit in 1 byte column!
        assert_eq!(plan.zst_field_count(), 2);
        assert_eq!(plan.physical_cols().len(), 15);
        assert_eq!(plan.slab_align(), 16);
        assert!(plan.any_needs_drop());

        // Row stride = 2*16 + 3*8 + 4*4 + 3*2 + 2*1 (direct) + 1 (bitpack byte) = 32+24+16+6+2+1 = 81 bytes.
        // Unpacked Vec<bool> would cost 84 bytes (+3 bytes/row); bitpack saves 3 bytes/row immediately.
        assert_eq!(plan.row_stride(), 81);

        // Verify descending alignment sort across ALL 15 physical columns.
        let cols = plan.physical_cols();
        for pair in cols.windows(2) {
            let (Some(a), Some(b)) = (pair.first(), pair.get(1)) else {
                panic!("window of 2 must have 2 elements");
            };
            assert!(a.elem_align >= b.elem_align);
        }

        // Verify ZERO inter-column padding and exact alignment for arbitrary odd capacities!
        for cap in [1usize, 3, 7, 13, 127] {
            let Some(total) = plan.slab_bytes_for_cap(cap) else {
                panic!("slab_bytes_for_cap must not overflow");
            };
            let mut expected_cursor: u64 = 0;
            for col in cols {
                let Some(off) = plan.slab_offset_for_cap(col.col_idx, cap) else {
                    panic!("slab_offset_for_cap must succeed");
                };
                assert_eq!(off, expected_cursor);
                assert_eq!(off % u64::from(col.elem_align), 0);
                let col_bytes = u64::from(col.elem_size) * u64::try_from(cap).unwrap_or(0);
                expected_cursor += col_bytes;
            }
            assert_eq!(expected_cursor, total);
        }
    }

    #[test]
    fn nine_bools_pack_into_two_byte_columns_and_disjoint_proofs_catch_same_word_conflicts() {
        let h = heap();
        let alloc = h.alloc();

        // 1 direct u64 field + 9 bool fields (ids 1..=9) + 1 ZST field (id 10).
        let fields = [
            SoaFieldDesc::new(0, 8, 8, false, false),
            SoaFieldDesc::bool_field(1),
            SoaFieldDesc::bool_field(2),
            SoaFieldDesc::bool_field(3),
            SoaFieldDesc::bool_field(4),
            SoaFieldDesc::bool_field(5),
            SoaFieldDesc::bool_field(6),
            SoaFieldDesc::bool_field(7),
            SoaFieldDesc::bool_field(8),
            SoaFieldDesc::bool_field(9), // 9th bool -> 2nd byte column!
            SoaFieldDesc::zst(10, false),
        ];

        let Ok(plan) = SoaLayoutPlan::compute_in(&fields, alloc) else {
            panic!("9-bool layout plan must succeed");
        };

        assert_eq!(plan.direct_col_count(), 1);
        assert_eq!(plan.bool_field_count(), 9);
        assert_eq!(plan.bitpack_word_count(), 2);
        assert_eq!(plan.zst_field_count(), 1);
        assert_eq!(plan.row_stride(), 10); // 8 (u64) + 2 (9 bit-packed bools) vs 17 unpacked!
        assert!(!plan.any_needs_drop());

        // Check exact BitPackSlot assignments: bools 1..=8 in word_col 1 (bits 0..8), bool 9 in word_col 2 (bit 0).
        let Some(p1) = plan.place_of(1) else { panic!("field 1 missing") };
        let Some(p8) = plan.place_of(8) else { panic!("field 8 missing") };
        let Some(p9) = plan.place_of(9) else { panic!("field 9 missing") };
        let Some(pz) = plan.place_of(10) else { panic!("field 10 missing") };

        assert_eq!(p1.storage, SoaColStorage::BitPacked(BitPackSlot { word_col: 1, bit_idx: 0 }));
        assert_eq!(p8.storage, SoaColStorage::BitPacked(BitPackSlot { word_col: 1, bit_idx: 7 }));
        assert_eq!(p9.storage, SoaColStorage::BitPacked(BitPackSlot { word_col: 2, bit_idx: 0 }));
        assert_eq!(pz.storage, SoaColStorage::ZeroSized);

        // Disjointness proofs:
        // - Direct (0) vs any BitPacked (1 or 9) -> DISJOINT!
        assert!(plan.are_fields_disjoint(0, 1));
        assert!(plan.are_fields_disjoint(0, 9));
        // - Two bools in the SAME word_col (1 and 8) -> CONFLICT for mutable borrow!
        assert!(!plan.are_fields_disjoint(1, 8));
        assert!(!plan.can_borrow_simultaneously(1, true, 8, true));
        assert!(!plan.can_borrow_simultaneously(1, true, 8, false));
        // - Immutable reads of two bools in the SAME word_col -> ALLOWED!
        assert!(plan.can_borrow_simultaneously(1, false, 8, false));
        assert!(plan.can_borrow_simultaneously(1, false, 1, false));
        // - Two bools in DIFFERENT word_cols (1 and 9) -> DISJOINT even for simultaneous &mut!
        assert!(plan.are_fields_disjoint(1, 9));
        assert!(plan.can_borrow_simultaneously(1, true, 9, true));
        // - Same field -> NOT disjoint for &mut!
        assert!(!plan.are_fields_disjoint(0, 0));
        assert!(!plan.can_borrow_simultaneously(0, true, 0, true));
        // - ZST vs distinct field -> DISJOINT; ZST vs itself -> NOT disjoint for &mut.
        assert!(plan.are_fields_disjoint(10, 0));
        assert!(!plan.are_fields_disjoint(10, 10));
        // - Unknown field -> NOT disjoint.
        assert!(!plan.are_fields_disjoint(0, 99));
    }

    #[test]
    fn u64_bitpack_packs_65_bools_into_two_word_columns_and_zst_only_elides_slab() {
        let h = heap();
        let alloc = h.alloc();

        // 65 bools with BitPackWord::U64 -> 2 u64 word columns (64 + 1 bits).
        let mut bools: Vec<SoaFieldDesc, _> = Vec::new_in(alloc);
        for i in 0u16..65 {
            bools.push(SoaFieldDesc::bool_field(i));
        }
        let Ok(plan64) = SoaLayoutPlan::compute_with_word_in(bools.as_slice(), BitPackWord::U64, alloc) else {
            panic!("65-bool u64 plan must succeed");
        };
        assert_eq!(plan64.bitpack_word(), BitPackWord::U64);
        assert_eq!(plan64.bitpack_word_count(), 2);
        assert_eq!(plan64.row_stride(), 16); // 2 * 8 bytes vs 65 bytes unpacked!
        assert_eq!(plan64.slab_align(), 8);
        assert!(!plan64.are_fields_disjoint(0, 63)); // same u64 word
        assert!(plan64.are_fields_disjoint(0, 64));  // different u64 words!

        // Pure ZST struct -> 0 physical columns, 0 row stride, slab_align = 1.
        let zsts = [SoaFieldDesc::zst(0, false), SoaFieldDesc::zst(1, false)];
        let Ok(zst_plan) = SoaLayoutPlan::compute_in(&zsts, alloc) else {
            panic!("all-ZST plan must succeed");
        };
        assert_eq!(zst_plan.physical_cols().len(), 0);
        assert_eq!(zst_plan.zst_field_count(), 2);
        assert_eq!(zst_plan.row_stride(), 0);
        assert_eq!(zst_plan.slab_align(), 1);
        assert_eq!(zst_plan.slab_bytes_for_cap(1024), Some(0));
        assert_eq!(zst_plan.field_slab_offset_for_cap(0, 1024), Some(0));
    }

    #[test]
    fn rejects_duplicate_fields_bad_align_and_unaligned_size() {
        let h = heap();
        let alloc = h.alloc();

        assert_eq!(
            SoaLayoutPlan::compute_in(
                &[
                    SoaFieldDesc::new(5, 4, 4, false, false),
                    SoaFieldDesc::new(5, 8, 8, false, false),
                ],
                alloc
            )
            .err(),
            Some(SoaLayoutError::DuplicateFieldId { field_id: 5 })
        );

        assert_eq!(
            SoaLayoutPlan::compute_in(&[SoaFieldDesc::new(0, 6, 3, false, false)], alloc).err(),
            Some(SoaLayoutError::InvalidAlign { field_id: 0, align: 3 })
        );

        assert_eq!(
            SoaLayoutPlan::compute_in(&[SoaFieldDesc::new(2, 6, 4, false, false)], alloc).err(),
            Some(SoaLayoutError::SizeNotMultipleOfAlign { field_id: 2, size: 6, align: 4 })
        );
    }
}
