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
use blaze_own::cap::Vec;
use blaze_own::{AllocFailure, Erased};

use crate::guarded::GuardedVec;

use crate::quant_ty::{NumericTy, SmallFloat, SubByteInt};

/// Comptime-reflected layout descriptor for one field of `T` in `Soa<T>`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SoaFieldDesc {
    /// Zero-based declaration field identifier from `fields_of(T)`.
    pub field_id: u16,
    /// Size of the field type in bytes (`0` for ZSTs, `1` for `bool` / FP8 / sub-byte storage).
    pub size: u32,
    /// Natural alignment of the field type in bytes (power of two, `>= 1`).
    pub align: u32,
    /// Whether the field has type `bool` and should be automatically bit-packed across fields.
    pub is_bool: bool,
    /// Whether dropping elements of this field runs drop glue.
    pub needs_drop: bool,
    /// Sub-byte element width in bits (`1..=7`) for automatic row-wise bit-granularity column
    /// packing (`u1`, `u2`, `u4`, `i4`, ...), or `0` for normal byte-addressed / `bool` fields.
    pub bits_per_elem: u8,
    /// Signedness for sub-byte packed numeric fields (`true` for `i4`, `false` for `u1`/`u4`).
    pub signed: bool,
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
        Self { field_id, size, align, is_bool, needs_drop, bits_per_elem: 0, signed: false }
    }

    /// Constructs a `bool` field descriptor (size 1, align 1, auto bit-packed, no drop glue).
    #[inline]
    pub const fn bool_field(field_id: u16) -> Self {
        Self {
            field_id,
            size: 1,
            align: 1,
            is_bool: true,
            needs_drop: false,
            bits_per_elem: 0,
            signed: false,
        }
    }

    /// Constructs a zero-sized field descriptor (size 0, align 1).
    #[inline]
    pub const fn zst(field_id: u16, needs_drop: bool) -> Self {
        Self {
            field_id,
            size: 0,
            align: 1,
            is_bool: false,
            needs_drop,
            bits_per_elem: 0,
            signed: false,
        }
    }

    /// Constructs a field descriptor for a [`SubByteInt`] (`u1`, `u2`, `u4`, `i4`, `u12`, `u24`, ...).
    ///
    /// - Sub-byte widths (`1..=7` bits) automatically pack tightly at bit granularity across rows
    ///   (`u1` -> 8 elems/byte, `u2` -> 4 elems/byte, `u4`/`i4` -> 2 elems/byte).
    /// - Wider odd-width integers (`u12` -> 2 B, `u24` -> 4 B) use aligned direct columns.
    #[inline]
    pub const fn sub_byte_int(field_id: u16, sb: SubByteInt) -> Self {
        if sb.is_sub_byte() {
            Self {
                field_id,
                size: 1,
                align: 1,
                is_bool: false,
                needs_drop: false,
                bits_per_elem: sb.bits,
                signed: sb.signed,
            }
        } else {
            Self {
                field_id,
                size: sb.storage_bytes(),
                align: sb.align(),
                is_bool: false,
                needs_drop: false,
                bits_per_elem: 0,
                signed: sb.signed,
            }
        }
    }

    /// Constructs a field descriptor for a [`SmallFloat`] (`f8e4m3`/`f8e5m2` at 1 B, `f16`/`bf16` at 2 B).
    #[inline]
    pub const fn small_float(field_id: u16, sf: SmallFloat) -> Self {
        Self {
            field_id,
            size: sf.storage_bytes(),
            align: sf.align(),
            is_bool: false,
            needs_drop: false,
            bits_per_elem: 0,
            signed: false,
        }
    }

    /// Constructs a field descriptor for any primitive [`NumericTy`].
    #[inline]
    pub const fn from_numeric(field_id: u16, ty: NumericTy, ptr_bits: u8) -> Self {
        match ty {
            NumericTy::SubByteInt(sb) => Self::sub_byte_int(field_id, sb),
            NumericTy::SmallFloat(sf) => Self::small_float(field_id, sf),
            NumericTy::Int(_) | NumericTy::Uint(_) | NumericTy::Float(_) => Self::new(
                field_id,
                ty.storage_bytes(ptr_bits),
                ty.align(ptr_bits),
                false,
                false,
            ),
        }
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

/// Exact byte and bit address of one element inside a sub-byte bit-packed `Soa<T>` column
/// (shared source of truth for CPU codegen, NEON vector lowering, and GPU IR, Rule 30).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SubByteElemAddr {
    /// Byte offset from the column base (or from the slab base when returned by
    /// [`SoaLayoutPlan::sub_byte_elem_addr`]).
    pub byte_offset: u64,
    /// Bit offset within the byte at `byte_offset` (`0..8`).
    pub bit_offset: u8,
    /// Logical width of the element in bits (`1..=7`).
    pub bits_per_elem: u8,
    /// Whether the element is sign-extended (`i4`) or zero-extended (`u1`, `u2`, `u4`).
    pub signed: bool,
    /// `true` iff `bit_offset + bits_per_elem > 8` (only possible for non-power-of-two widths
    /// `3, 5, 6, 7`; always `false` for `1, 2, 4`).
    pub crosses_byte: bool,
}

/// Physical bit-packed column descriptor for a sub-byte numeric field (`u1`, `u2`, `u4`, `i4`, ...).
///
/// Elements pack tightly across rows inside a dedicated byte-aligned column with zero wasted
/// padding: `bits_per_elem = 1 -> 8 elems/byte`, `2 -> 4 elems/byte`, `4 -> 2 elems/byte`, and
/// general `1..=7` uses exact `ceil(cap * bits_per_elem / 8)` bytes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SubByteColSpec {
    /// Physical column index (`PhysicalCol::col_idx`) holding this packed byte stream.
    pub col_idx: u16,
    /// Exact logical width of each element in bits (`1..=7`).
    pub bits_per_elem: u8,
    /// Whether elements are signed (`i4`) or unsigned (`u1`, `u2`, `u4`).
    pub signed: bool,
}

impl SubByteColSpec {
    /// Elements packed into one byte when `bits_per_elem` divides `8` (`1 -> 8`, `2 -> 4`, `4 -> 2`).
    #[inline]
    pub const fn elems_per_byte(self) -> Option<u8> {
        match self.bits_per_elem {
            1 => Some(8),
            2 => Some(4),
            4 => Some(2),
            _ => None,
        }
    }

    /// Log2 of [`Self::elems_per_byte`] for shift-based indexing (`1 -> 3`, `2 -> 2`, `4 -> 1`).
    #[inline]
    pub const fn pack_stride_shift(self) -> Option<u8> {
        match self.bits_per_elem {
            1 => Some(3),
            2 => Some(2),
            4 => Some(1),
            _ => None,
        }
    }

    /// Number of packed elements loaded by one 128-bit ARM64 NEON `ldr q` (`1 -> 128`, `2 -> 64`,
    /// `4 -> 32`); `None` for non-power-of-two widths.
    #[inline]
    pub const fn neon_elems_per_vec128(self) -> Option<u16> {
        match self.bits_per_elem {
            1 => Some(128),
            2 => Some(64),
            4 => Some(32),
            _ => None,
        }
    }

    /// Low `bits_per_elem`-bit mask (`(1 << bits_per_elem) - 1`).
    #[inline]
    pub const fn elem_mask(self) -> u8 {
        if self.bits_per_elem >= 8 {
            u8::MAX
        } else {
            (1u8 << self.bits_per_elem) - 1
        }
    }

    /// Exact byte length of this column for `cap` rows: `ceil(cap * bits_per_elem / 8)`.
    #[inline]
    pub fn bytes_for_cap(self, cap: usize) -> Option<u64> {
        if !(1..=7).contains(&self.bits_per_elem) {
            return None;
        }
        let rows = Cast::<usize, u64>::widen(cap);
        let width = u64::from(self.bits_per_elem);
        // Eight rows occupy exactly width bytes, even for non-power-of-two widths.
        Some((rows / 8) * width + ((rows % 8) * width + 7) / 8)
    }

    /// Exact byte + bit offset of element `elem_idx` relative to this column's base pointer.
    #[inline]
    pub const fn elem_addr(self, elem_idx: u64) -> Option<SubByteElemAddr> {
        if self.bits_per_elem == 0 || self.bits_per_elem > 7 {
            return None;
        }
        let width = Cast::<u8, u64>::widen(self.bits_per_elem);
        let tail = (elem_idx % 8) * width;
        let byte_offset = (elem_idx / 8) * width + tail / 8;
        let bit_offset = Cast::<u64, u8>::truncate(tail % 8);
        let crosses_byte = bit_offset + self.bits_per_elem > 8;
        Some(SubByteElemAddr {
            byte_offset,
            bit_offset,
            bits_per_elem: self.bits_per_elem,
            signed: self.signed,
            crosses_byte,
        })
    }
}

/// Physical storage strategy chosen for one logical field of `Soa<T>`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SoaColStorage {
    /// Dedicated contiguous array column in the single slab allocation.
    Direct { col_idx: u16, size: u32, align: u32 },
    /// 1-bit `bool` slot packed inside a shared bit-pack byte/word column.
    BitPacked(BitPackSlot),
    /// Dedicated row-wise bit-packed column for a sub-byte numeric field (`u1`, `u2`, `u4`, `i4`, ...).
    SubBytePacked(SubByteColSpec),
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
    /// Dedicated row-wise bit-packed sub-byte column storing logical field `field_id` at
    /// `bits_per_elem` (`1..=7`) bits per element (`ceil(cap * bits_per_elem / 8)` bytes).
    SubBytePacked { field_id: u16, bits_per_elem: u8, signed: bool },
}

/// One physical column in the single-slab layout, sorted by descending alignment.
///
/// For direct / `bool` word columns, `elem_size * cap` bytes are occupied; for sub-byte packed
/// columns (`u1`, `u2`, `u4`, `i4`, ...), `ceil(cap * bits_per_elem / 8)` bytes are occupied with
/// alignment `1`. Because columns are sorted by descending alignment and all sub-byte columns have
/// alignment `1` (placed after all `align > 1` columns), every column starts aligned to
/// `elem_align` with **zero inter-column padding** for any capacity `cap`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PhysicalCol {
    /// Zero-based index of this physical column in [`SoaLayoutPlan::physical_cols`].
    pub col_idx: u16,
    /// Size of one element in this physical column (in bytes; `0` for `SubBytePacked` where byte
    /// size is sub-byte fractional and computed via [`Self::bytes_for_cap`]).
    pub elem_size: u32,
    /// Alignment of one element in this physical column (power of two, in bytes).
    pub elem_align: u32,
    /// Sum of `elem_size` of all preceding byte-addressed physical columns.
    pub row_prefix: u64,
    /// Whether this column is a direct field column, a packed `bool` word column, or a row-wise
    /// sub-byte bit-packed column.
    pub kind: PhysicalColKind,
}

impl PhysicalCol {
    /// Exact byte size occupied by this physical column for `cap` rows.
    #[inline]
    pub fn bytes_for_cap(self, cap: usize) -> Option<u64> {
        match self.kind {
            PhysicalColKind::Direct { .. } | PhysicalColKind::BitPackWord { .. } => {
                let cap_u64 = u64::try_from(cap).ok()?;
                u64::from(self.elem_size).checked_mul(cap_u64)
            }
            PhysicalColKind::SubBytePacked { bits_per_elem, signed, .. } => {
                SubByteColSpec { col_idx: self.col_idx, bits_per_elem, signed }.bytes_for_cap(cap)
            }
        }
    }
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
    /// Sub-byte `bits_per_elem` was invalid, or packed storage was not a drop-free byte.
    InvalidSubByteBits { field_id: u16, bits: u8 },
    /// Total physical column count exceeded `u16::MAX`.
    TooManyColumns { count: usize },
    /// A layout dimension or allocation size exceeded its representable range.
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
            Self::InvalidSubByteBits { field_id, bits } => {
                write!(
                    f,
                    "field {field_id} has invalid packed storage (bits={bits}, expected a drop-free byte with bool or 1..=7 bits)"
                )
            }
            Self::TooManyColumns { count } => {
                write!(f, "Soa<T> physical column count {count} exceeds {}", u16::MAX)
            }
            Self::LayoutOverflow => write!(f, "Soa<T> layout exceeds representable bounds"),
            Self::AllocFailed => write!(f, "allocator refused memory for SoaLayoutPlan"),
        }
    }
}

impl core::error::Error for SoaLayoutError {}

impl SoaLayoutError {
    fn allocation(cause: AllocFailure) -> Self {
        match cause {
            AllocFailure::CapacityOverflow { .. } => Self::LayoutOverflow,
            AllocFailure::Refused { .. } => Self::AllocFailed,
        }
    }

    fn overflow(_: core::num::TryFromIntError) -> Self {
        Self::LayoutOverflow
    }
}

#[derive(Clone, Copy)]
struct PendingCol {
    elem_size: u32,
    elem_align: u32,
    kind: PhysicalColKind,
}

impl PendingCol {
    /// Total deterministic ordering: descending alignment, then Direct before BitPackWord before
    /// SubBytePacked, then ascending logical id.
    fn cmp_layout(&self, other: &Self) -> Ordering {
        fn rank(kind: PhysicalColKind) -> (u8, u16) {
            match kind {
                PhysicalColKind::Direct { field_id } => (0, field_id),
                PhysicalColKind::BitPackWord { word_idx, .. } => (1, word_idx),
                PhysicalColKind::SubBytePacked { field_id, .. } => (2, field_id),
            }
        }
        other
            .elem_align
            .cmp(&self.elem_align)
            .then_with(|| rank(self.kind).cmp(&rank(other.kind)))
    }
}

/// Computed single-slab physical layout plan for `Soa<T>` with arbitrary field counts, automatic
/// `bool` bit-packing, and row-wise sub-byte numeric column packing (`u1`, `u2`, `u4`, `i4`, ...).
#[derive(Debug)]
pub struct SoaLayoutPlan<A: Allocator> {
    alloc: Erased<A>,
    places: Vec<ColumnPlace>,
    by_id: Vec<(u16, usize)>,
    physical_cols: Vec<PhysicalCol>,
    bitpack_word: BitPackWord,
    direct_col_count: u16,
    bitpack_word_count: u16,
    sub_byte_col_count: u16,
    bool_field_count: u16,
    zst_field_count: u16,
    row_stride: u64,
    slab_align: u32,
    any_needs_drop: bool,
}

impl<A: Allocator> Drop for SoaLayoutPlan<A> {
    fn drop(&mut self) {
        let alloc = self.alloc.handle();
        let _by_id = crate::GuardedVec::take_from(&mut self.by_id, alloc);
        let _physical_cols = crate::GuardedVec::take_from(&mut self.physical_cols, alloc);
        let _places = crate::GuardedVec::take_from(&mut self.places, alloc);
    }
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
        // Own the buffers before the first allocation so every early return frees them.
        let mut plan = Self {
            alloc: Erased::new(alloc),
            places: Vec::new(),
            by_id: Vec::new(),
            physical_cols: Vec::new(),
            bitpack_word,
            direct_col_count: 0,
            bitpack_word_count: 0,
            sub_byte_col_count: 0,
            bool_field_count: 0,
            zst_field_count: 0,
            row_stride: 0,
            slab_align: 1,
            any_needs_drop: false,
        };
        let handle = plan.alloc.handle();
        // 1. Validate descriptors & detect duplicate field_ids without recursion or stops.
        with alloc = handle {
            plan.by_id.try_reserve_exact(fields.len()).map_err(SoaLayoutError::allocation)?;
        }
        for (i, fi) in fields.iter().enumerate() {
            if fi.bits_per_elem > 7 || (fi.bits_per_elem > 0 && fi.is_bool) {
                return Err(SoaLayoutError::InvalidSubByteBits {
                    field_id: fi.field_id,
                    bits: fi.bits_per_elem,
                });
            }
            if fi.align == 0 || !fi.align.is_power_of_two() {
                return Err(SoaLayoutError::InvalidAlign {
                    field_id: fi.field_id,
                    align: fi.align,
                });
            }
            if !fi.is_bool && fi.bits_per_elem == 0 && fi.size > 0 && fi.size % fi.align != 0 {
                return Err(SoaLayoutError::SizeNotMultipleOfAlign {
                    field_id: fi.field_id,
                    size: fi.size,
                    align: fi.align,
                });
            }
            if (fi.is_bool || fi.bits_per_elem != 0)
                && (fi.size != 1 || fi.align != 1 || fi.needs_drop)
            {
                return Err(SoaLayoutError::InvalidSubByteBits {
                    field_id: fi.field_id,
                    bits: fi.bits_per_elem,
                });
            }
            with alloc = handle {
                plan.by_id.try_push((fi.field_id, i)).map_err(|err| SoaLayoutError::allocation(err.why))?;
            }
        }
        plan.by_id.as_mut_slice().sort_unstable();
        for pair in plan.by_id.as_slice().windows(2) {
            if let [(left, _), (right, _)] = pair {
                if left == right {
                    return Err(SoaLayoutError::DuplicateFieldId { field_id: *left });
                }
            }
        }

        // 2. Partition fields into Direct columns, BitPacked bools, SubBytePacked columns, and ZSTs.
        let mut pending = GuardedVec::try_with_capacity_in(fields.len(), handle)
            .map_err(SoaLayoutError::allocation)?;
        let bits_per_word = bitpack_word.bits_per_word();

        for &f in fields {
            plan.any_needs_drop |= f.needs_drop;
            if f.is_bool {
                plan.bool_field_count = plan.bool_field_count
                    .checked_add(1)
                    .ok_or(SoaLayoutError::TooManyColumns { count: fields.len() })?;
            } else if f.bits_per_elem > 0 {
                pending
                    .try_push(PendingCol {
                        elem_size: 0,
                        elem_align: 1,
                        kind: PhysicalColKind::SubBytePacked {
                            field_id: f.field_id,
                            bits_per_elem: f.bits_per_elem,
                            signed: f.signed,
                        },
                    })
                    .map_err(|err| SoaLayoutError::allocation(err.why))?;
                plan.sub_byte_col_count = plan.sub_byte_col_count
                    .checked_add(1)
                    .ok_or(SoaLayoutError::TooManyColumns { count: fields.len() })?;
            } else if f.size == 0 {
                // Elided fields still use the slab base as their address at offset zero.
                plan.slab_align = plan.slab_align.max(f.align);
                plan.zst_field_count = plan.zst_field_count
                    .checked_add(1)
                    .ok_or(SoaLayoutError::TooManyColumns { count: fields.len() })?;
            } else {
                pending
                    .try_push(PendingCol {
                        elem_size: f.size,
                        elem_align: f.align,
                        kind: PhysicalColKind::Direct { field_id: f.field_id },
                    })
                    .map_err(|err| SoaLayoutError::allocation(err.why))?;
                plan.direct_col_count = plan.direct_col_count
                    .checked_add(1)
                    .ok_or(SoaLayoutError::TooManyColumns { count: fields.len() })?;
            }
        }

        let bpw_u16 = u16::from(bits_per_word);
        let bool_count = plan.bool_field_count;
        plan.bitpack_word_count = if bool_count == 0 {
            0
        } else {
            let full = bool_count / bpw_u16;
            let rem = bool_count % bpw_u16;
            if rem == 0 { full } else { full.saturating_add(1) }
        };

        for word_idx in 0..plan.bitpack_word_count {
            let remaining = bool_count.saturating_sub(word_idx.saturating_mul(bpw_u16));
            let bit_count_u16 = if remaining >= bpw_u16 { bpw_u16 } else { remaining };
            let bit_count = u8::try_from(bit_count_u16).map_err(SoaLayoutError::overflow)?;
            pending
                .try_push(PendingCol {
                    elem_size: bitpack_word.byte_size(),
                    elem_align: bitpack_word.align(),
                    kind: PhysicalColKind::BitPackWord { word_idx, bit_count },
                })
                .map_err(|err| SoaLayoutError::allocation(err.why))?;
        }

        if pending.len() > usize::from(u16::MAX) {
            return Err(SoaLayoutError::TooManyColumns { count: pending.len() });
        }

        // 3. Sort all physical columns by descending alignment for zero inter-column padding.
        pending.as_mut_slice().sort_unstable_by(PendingCol::cmp_layout);

        // 4. Finalize physical columns, prefix byte sums, and slab alignment.
        with alloc = handle {
            plan.physical_cols.try_reserve_exact(pending.len())
                .map_err(SoaLayoutError::allocation)?;
        }

        for (idx, col) in pending.as_slice().iter().enumerate() {
            let Ok(col_idx) = u16::try_from(idx) else {
                return Err(SoaLayoutError::TooManyColumns { count: pending.len() });
            };
            plan.slab_align = plan.slab_align.max(col.elem_align);
            with alloc = handle {
                plan.physical_cols.try_push(PhysicalCol {
                    col_idx,
                    elem_size: col.elem_size,
                    elem_align: col.elem_align,
                    row_prefix: plan.row_stride,
                    kind: col.kind,
                })
                .map_err(|err| SoaLayoutError::allocation(err.why))?;
            }
            plan.row_stride = plan.row_stride
                .checked_add(u64::from(col.elem_size))
                .ok_or(SoaLayoutError::LayoutOverflow)?;
        }

        // 5. Build logical `ColumnPlace` table in declaration order pointing into final `col_idx`s.
        with alloc = handle {
            plan.places.try_reserve_exact(fields.len()).map_err(SoaLayoutError::allocation)?;
        }

        // cmp_layout ignores element size and orders columns by (alignment, kind, id).
        let column = |elem_align, kind| {
            let key = PendingCol { elem_size: 0, elem_align, kind };
            let Ok(idx) = pending.as_slice().binary_search_by(|p| p.cmp_layout(&key)) else {
                return Err(SoaLayoutError::LayoutOverflow);
            };
            u16::try_from(idx).map_err(SoaLayoutError::overflow)
        };
        let mut next_bool = 0u16;
        for &f in fields {
            let field_id = f.field_id;
            let storage = if f.is_bool {
                let word_idx = next_bool / bpw_u16;
                let bit_idx = u8::try_from(next_bool % bpw_u16)
                    .map_err(SoaLayoutError::overflow)?;
                next_bool += 1; // bounded by the checked bool_count above
                let word_col = column(bitpack_word.align(), PhysicalColKind::BitPackWord {
                    word_idx, bit_count: 0,
                })?;
                SoaColStorage::BitPacked(BitPackSlot { word_col, bit_idx })
            } else if f.bits_per_elem > 0 {
                let bits_per_elem = f.bits_per_elem;
                let signed = f.signed;
                let col_idx = column(1, PhysicalColKind::SubBytePacked { field_id, bits_per_elem, signed })?;
                SoaColStorage::SubBytePacked(SubByteColSpec { col_idx, bits_per_elem, signed })
            } else if f.size == 0 {
                SoaColStorage::ZeroSized
            } else {
                let col_idx = column(f.align, PhysicalColKind::Direct { field_id })?;
                SoaColStorage::Direct { col_idx, size: f.size, align: f.align }
            };
            with alloc = handle {
                plan.places.try_push(ColumnPlace { field_id, storage })
                    .map_err(|err| SoaLayoutError::allocation(err.why))?;
            }
        }

        drop(pending);
        Ok(plan)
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
        let index = self.by_id.as_slice();
        match index.binary_search_by_key(&field_id, |entry| entry.0) {
            Ok(pos) => Some(self.places.as_slice()[index[pos].1]),
            Err(_) => None,
        }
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

    /// Number of dedicated row-wise sub-byte bit-packed columns (`u1`, `u2`, `u4`, `i4`, ...).
    #[inline]
    pub const fn sub_byte_col_count(&self) -> u16 {
        self.sub_byte_col_count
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

    /// Total whole bytes per row across all byte-addressed physical columns (direct + `bool`
    /// bit-pack words). For slabs with sub-byte packed columns, use [`Self::slab_bytes_for_cap`].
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

    /// Exact byte size of physical column `col_idx` for `cap` rows.
    #[inline]
    pub fn col_bytes_for_cap(&self, col_idx: u16, cap: usize) -> Option<u64> {
        self.physical_col(col_idx)?.bytes_for_cap(cap)
    }

    /// Exact byte size of logical field `field_id`'s backing column for `cap` rows (`Some(0)`
    /// for ZSTs; for sub-byte packed fields, `ceil(cap * bits_per_elem / 8)`).
    #[inline]
    pub fn field_bytes_for_cap(&self, field_id: u16, cap: usize) -> Option<u64> {
        let place = self.place_of(field_id)?;
        match place.storage {
            SoaColStorage::Direct { col_idx, .. } => self.col_bytes_for_cap(col_idx, cap),
            SoaColStorage::BitPacked(slot) => self.col_bytes_for_cap(slot.word_col, cap),
            SoaColStorage::SubBytePacked(spec) => spec.bytes_for_cap(cap),
            SoaColStorage::ZeroSized => Some(0),
        }
    }

    /// Total single-slab byte size for `cap` rows across all physical columns (direct, `bool`
    /// bit-pack words, and row-wise sub-byte packed columns), checked for overflow.
    #[inline]
    pub fn slab_bytes_for_cap(&self, cap: usize) -> Option<u64> {
        if self.sub_byte_col_count == 0 {
            let cap_u64 = u64::try_from(cap).ok()?;
            return self.row_stride.checked_mul(cap_u64);
        }
        let mut total: u64 = 0;
        for &col in self.physical_cols.as_slice() {
            let bytes = col.bytes_for_cap(cap)?;
            total = total.checked_add(bytes)?;
        }
        Some(total)
    }

    /// Exact byte offset of physical column `col_idx` within a slab of capacity `cap`.
    #[inline]
    pub fn slab_offset_for_cap(&self, col_idx: u16, cap: usize) -> Option<u64> {
        let col = self.physical_col(col_idx)?;
        if self.sub_byte_col_count == 0 {
            let cap_u64 = u64::try_from(cap).ok()?;
            return col.row_prefix.checked_mul(cap_u64);
        }
        let mut offset: u64 = 0;
        for &prev in self.physical_cols.as_slice().get(..usize::from(col_idx))? {
            let bytes = prev.bytes_for_cap(cap)?;
            offset = offset.checked_add(bytes)?;
        }
        Some(offset)
    }

    /// Exact byte offset of logical field `field_id`'s backing physical column for capacity `cap`
    /// (`Some(0)` for [`SoaColStorage::ZeroSized`]).
    #[inline]
    pub fn field_slab_offset_for_cap(&self, field_id: u16, cap: usize) -> Option<u64> {
        let place = self.place_of(field_id)?;
        match place.storage {
            SoaColStorage::Direct { col_idx, .. } => self.slab_offset_for_cap(col_idx, cap),
            SoaColStorage::BitPacked(slot) => self.slab_offset_for_cap(slot.word_col, cap),
            SoaColStorage::SubBytePacked(spec) => self.slab_offset_for_cap(spec.col_idx, cap),
            SoaColStorage::ZeroSized => Some(0),
        }
    }

    /// Exact slab-relative byte + bit offset for element `elem_idx` of a sub-byte bit-packed
    /// field (`u1`, `u2`, `u4`, `i4`, ...), or `None` if `field_id` is not sub-byte packed or
    /// `elem_idx >= cap`.
    #[inline]
    pub fn sub_byte_elem_addr(
        &self,
        field_id: u16,
        cap: usize,
        elem_idx: u64,
    ) -> Option<SubByteElemAddr> {
        let cap_u64 = u64::try_from(cap).ok()?;
        if elem_idx >= cap_u64 {
            return None;
        }
        let place = self.place_of(field_id)?;
        let SoaColStorage::SubBytePacked(spec) = place.storage else {
            return None;
        };
        let col_base = self.slab_offset_for_cap(spec.col_idx, cap)?;
        // A representable start alone does not prove the column fits in the slab.
        col_base.checked_add(spec.bytes_for_cap(cap)?)?;
        let mut addr = spec.elem_addr(elem_idx)?;
        addr.byte_offset = col_base.checked_add(addr.byte_offset)?;
        Some(addr)
    }

    /// Proves whether logical fields `a` and `b` occupy physically disjoint storage for
    /// simultaneous exclusive (`&mut`) borrowing.
    ///
    /// - Returns `false` if `a == b` or either field is absent from the plan.
    /// - Returns `false` if both `a` and `b` are bit-packed `bool`s sharing the same `word_col`
    ///   (mutating one bit performs a read-modify-write on the shared byte/word).
    /// - Returns `true` for distinct `Direct` fields, `SubBytePacked` fields (each owns its own
    ///   physical column), a `Direct`/`SubBytePacked` field vs a `BitPacked` `bool`, two
    ///   `BitPacked` `bool`s in **different** `word_col`s, or a distinct `ZeroSized` field.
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
            (SoaColStorage::BitPacked(sa), SoaColStorage::BitPacked(sb)) => {
                sa.word_col != sb.word_col
            }
            (
                SoaColStorage::Direct { col_idx: ca, .. },
                SoaColStorage::Direct { col_idx: cb, .. },
            ) => ca != cb,
            (SoaColStorage::SubBytePacked(sa), SoaColStorage::SubBytePacked(sb)) => {
                sa.col_idx != sb.col_idx
            }
            (SoaColStorage::Direct { .. } | SoaColStorage::SubBytePacked(_), _)
            | (_, SoaColStorage::Direct { .. } | SoaColStorage::SubBytePacked(_)) => true,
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

    use super::{
        BitPackSlot, BitPackWord, SmallFloat, SoaColStorage, SoaFieldDesc, SoaLayoutError,
        SoaLayoutPlan, SubByteColSpec, SubByteInt,
    };

    #[test]
    fn elided_fields_keep_the_slab_base_aligned() {
        let h = heap();
        let zst = SoaFieldDesc::new(1, 0, 64, false, true);
        let byte = SoaFieldDesc::new(2, 1, 1, false, false);
        let fields = [zst, byte];
        for (descs, bytes) in [(&fields[..1], 0), (&fields[..], 3)] {
            let Ok(plan) = SoaLayoutPlan::compute_in(descs, h.alloc()) else {
                panic!("valid aligned ZST layout")
            };
            assert_eq!(plan.slab_align(), 64);
            assert_eq!(plan.slab_bytes_for_cap(3), Some(bytes));
            assert_eq!(plan.field_slab_offset_for_cap(1, 3), Some(0));
        }
    }

    #[test]
    fn packed_dimensions_are_exact_at_the_address_limit() {
        let spec = SubByteColSpec { col_idx: 0, bits_per_elem: 7, signed: false };
        let Some(last) = spec.elem_addr(u64::MAX) else { panic!("last address must fit") };
        assert_eq!(last.byte_offset, (u64::MAX / 8) * 7 + 6);
        assert_eq!(last.bit_offset, 1);
        if usize::BITS == 64 {
            assert_eq!(spec.bytes_for_cap(usize::MAX), Some((u64::MAX / 8) * 7 + 7));
            let h = heap();
            let fields = [
                SoaFieldDesc::new(0, 1, 1, false, false),
                SoaFieldDesc::sub_byte_int(1, SubByteInt::U1),
            ];
            let Ok(plan) = SoaLayoutPlan::compute_in(&fields, h.alloc()) else { panic!("valid layout") };
            assert_eq!(plan.slab_bytes_for_cap(usize::MAX), None);
            assert_eq!(plan.sub_byte_elem_addr(1, usize::MAX, 0), None);
        }
        for bits_per_elem in [0, 8, 255] {
            let bad = SubByteColSpec { bits_per_elem, ..spec };
            assert_eq!(bad.bytes_for_cap(1), None);
            assert_eq!(bad.elem_addr(1), None);
        }
    }

    #[test]
    fn sparse_ids_preserve_order_and_reject_incompatible_packed_storage() {
        let h = heap();
        let fields = [
            SoaFieldDesc::bool_field(u16::MAX),
            SoaFieldDesc::new(31, 4, 4, false, false),
            SoaFieldDesc::bool_field(2),
        ];
        let Ok(plan) = SoaLayoutPlan::compute_in(&fields, h.alloc()) else { panic!("valid layout") };
        for (field, place) in fields.iter().zip(plan.places()) {
            assert_eq!(plan.place_of(field.field_id), Some(*place));
        }
        assert!(!plan.are_fields_disjoint(2, u16::MAX));
        for bad in [
            SoaFieldDesc::new(0, 4, 4, true, false),
            SoaFieldDesc { needs_drop: true, ..SoaFieldDesc::sub_byte_int(0, SubByteInt::I4) },
        ] {
            assert!(SoaLayoutPlan::compute_in(&[bad], h.alloc()).is_err());
        }
    }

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
        let mut bools = [SoaFieldDesc::bool_field(0); 65];
        for (field, id) in bools.iter_mut().zip(0u16..) {
            *field = SoaFieldDesc::bool_field(id);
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

    #[test]
    fn quant_block_soa_packs_u1_i4_bf16_at_bit_granularity_zero_padding() {
        let h = heap();
        let alloc = h.alloc();

        // `Soa<QuantBlock>` with `u1` flags + `i4` weights + `bf16` scales:
        // N = 1024 elements -> 128 B (u1) + 512 B (i4) + 2048 B (bf16) = 2688 B total!
        let fields = [
            SoaFieldDesc::sub_byte_int(0, SubByteInt::U1),    // flags: u1 (1 bit -> 8/byte)
            SoaFieldDesc::sub_byte_int(1, SubByteInt::I4),    // weights: i4 (4 bits -> 2/byte)
            SoaFieldDesc::small_float(2, SmallFloat::Bf16),   // scales: bf16 (2 B, align 2)
        ];

        let Ok(plan) = SoaLayoutPlan::compute_in(&fields, alloc) else {
            panic!("QuantBlock SoaLayoutPlan must succeed");
        };

        assert_eq!(plan.direct_col_count(), 1);
        assert_eq!(plan.sub_byte_col_count(), 2);
        assert_eq!(plan.slab_align(), 2);

        const N: usize = 1024;
        assert_eq!(plan.field_bytes_for_cap(0, N), Some(128));
        assert_eq!(plan.field_bytes_for_cap(1, N), Some(512));
        assert_eq!(plan.field_bytes_for_cap(2, N), Some(2048));
        assert_eq!(plan.slab_bytes_for_cap(N), Some(128 + 512 + 2048));

        // Alignment-sorted single slab: bf16 (align 2) at 0..2048, u1 (align 1) at 2048..2176,
        // i4 (align 1) at 2176..2688 -> ZERO inter-column padding!
        assert_eq!(plan.field_slab_offset_for_cap(2, N), Some(0));
        assert_eq!(plan.field_slab_offset_for_cap(0, N), Some(2048));
        assert_eq!(plan.field_slab_offset_for_cap(1, N), Some(2048 + 128));

        // Exact element bit-address helpers (one source of truth for codegen & GPU IR).
        let Some(flag_addr) = plan.sub_byte_elem_addr(0, N, 13) else {
            panic!("flag elem 13 addr missing");
        };
        assert_eq!(flag_addr.byte_offset, 2048 + 1); // 13 >> 3 == 1
        assert_eq!(flag_addr.bit_offset, 5);         // 13 & 7 == 5
        assert_eq!(flag_addr.bits_per_elem, 1);
        assert!(!flag_addr.signed);
        assert!(!flag_addr.crosses_byte);

        let Some(wt_addr) = plan.sub_byte_elem_addr(1, N, 7) else {
            panic!("weight elem 7 addr missing");
        };
        assert_eq!(wt_addr.byte_offset, 2176 + 3);   // 7 >> 1 == 3
        assert_eq!(wt_addr.bit_offset, 4);           // (7 & 1) * 4 == 4
        assert_eq!(wt_addr.bits_per_elem, 4);
        assert!(wt_addr.signed);
        assert!(!wt_addr.crosses_byte);

        // All three columns are physically disjoint -> simultaneous `&mut` borrows are safe!
        assert!(plan.are_fields_disjoint(0, 1));
        assert!(plan.are_fields_disjoint(0, 2));
        assert!(plan.are_fields_disjoint(1, 2));
        assert!(!plan.are_fields_disjoint(1, 1));

        // Check FP8 (1 B) + f16 (2 B) + u2 (2 bits -> 4/byte) + u12 (2 B) + u24 (4 B) too.
        let mixed = [
            SoaFieldDesc::sub_byte_int(0, SubByteInt::U2),
            SoaFieldDesc::small_float(1, SmallFloat::F8E4M3),
            SoaFieldDesc::small_float(2, SmallFloat::F8E5M2),
            SoaFieldDesc::small_float(3, SmallFloat::F16),
            SoaFieldDesc::sub_byte_int(4, SubByteInt::U12),
            SoaFieldDesc::sub_byte_int(5, SubByteInt::U24),
        ];
        let Ok(mplan) = SoaLayoutPlan::compute_in(&mixed, alloc) else {
            panic!("mixed quantized plan must succeed");
        };
        assert_eq!(mplan.field_bytes_for_cap(0, N), Some(256));  // u2: 1024*2/8
        assert_eq!(mplan.field_bytes_for_cap(1, N), Some(1024)); // f8e4m3: 1 B
        assert_eq!(mplan.field_bytes_for_cap(2, N), Some(1024)); // f8e5m2: 1 B
        assert_eq!(mplan.field_bytes_for_cap(3, N), Some(2048)); // f16: 2 B
        assert_eq!(mplan.field_bytes_for_cap(4, N), Some(2048)); // u12: 2 B container
        assert_eq!(mplan.field_bytes_for_cap(5, N), Some(4096)); // u24: 4 B container
        assert_eq!(mplan.slab_bytes_for_cap(N), Some(256 + 1024 + 1024 + 2048 + 2048 + 4096));
    }

    #[test]
    fn sim_sub_byte_soa_zero_padding_and_disjoint_element_bits() {
        use blaze_sim::{Broke, Config};
        blaze_sim::check(Config::cases(128), |t| -> Result<(), Broke> {
            let h = heap();
            let alloc = h.alloc();
            let cap = usize::try_from(t.range(1..2049, "cap")).unwrap_or(1);
            let bits = [1u8, 2, 4][usize::try_from(t.range(0..3, "bits_idx")).unwrap_or(0)];
            let signed = t.coin("signed");
            let sb = SubByteInt::new(bits, signed).unwrap_or(SubByteInt::U4);
            let fields = [
                SoaFieldDesc::sub_byte_int(0, sb),
                SoaFieldDesc::small_float(1, SmallFloat::Bf16),
                SoaFieldDesc::small_float(2, SmallFloat::F8E4M3),
            ];
            let Ok(plan) = SoaLayoutPlan::compute_in(&fields, alloc) else {
                return Err(Broke::Oracle(std::format!("plan failed for bits={bits}")));
            };
            let Some(total) = plan.slab_bytes_for_cap(cap) else {
                return Err(Broke::Oracle(std::format!("slab_bytes overflow cap={cap}")));
            };
            let mut cursor = 0u64;
            for col in plan.physical_cols() {
                let Some(off) = plan.slab_offset_for_cap(col.col_idx, cap) else {
                    return Err(Broke::Oracle(std::format!("offset failed col={}", col.col_idx)));
                };
                if off != cursor || off % u64::from(col.elem_align) != 0 {
                    return Err(Broke::Oracle(std::format!(
                        "padding/align mismatch off={off} cursor={cursor} align={}",
                        col.elem_align
                    )));
                }
                let Some(sz) = col.bytes_for_cap(cap) else {
                    return Err(Broke::Oracle(std::format!("col bytes failed")));
                };
                cursor += sz;
            }
            if cursor != total {
                return Err(Broke::Oracle(std::format!("total {total} != cursor {cursor}")));
            }
            // Spot-check element addressing stays within the sub-byte column's exact byte span.
            let elem_idx = t.range(0..u64::try_from(cap).unwrap_or(1), "elem");
            let Some(addr) = plan.sub_byte_elem_addr(0, cap, elem_idx) else {
                return Err(Broke::Oracle(std::format!("elem addr failed")));
            };
            let col_start = plan.field_slab_offset_for_cap(0, cap).unwrap_or(0);
            let col_len = plan.field_bytes_for_cap(0, cap).unwrap_or(0);
            if addr.byte_offset < col_start || addr.byte_offset >= col_start + col_len || addr.crosses_byte {
                return Err(Broke::Oracle(std::format!("elem addr out of column bounds: {addr:?}")));
            }
            Ok(())
        });
    }
}
