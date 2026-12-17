//! `#[repr(blaze_record)]` static layout & soundness checker.
//!
//! Verifies every field of a `#[repr(blaze_record)]` struct is a canonical fixed-width
//! little-endian POD scalar (`u8`, `u16`, `u32`, `u64`, `u128`, `i8`..`i128`, `[u8; N]`,
//! padding-free nested POD) or an aligned trailing slice descriptor (`Bytes`, `Str`,
//! `Rows<RowTy>`, `SortedRows<RowTy>`):
//!
//! - Refuses platform-dependent integers (`usize`, `isize`).
//! - Refuses pointers, references, and function pointers (`*const T`, `*mut T`, `&T`, `&mut T`, `fn(..)`).
//! - Refuses `#[blaze::capability]` types (directly or transitively).
//! - Refuses implicit or explicit padding holes and trailing padding (non-zero padding traps).
//! - Refuses unaligned, zero-width, or non-power-of-two slice layouts.
//! - Computes exact canonical byte offsets, total `header_stride`, `VerifiedSliceBounds` proof
//!   tokens (consumed by LIR to hoist all slice bounds, alignment, UTF-8, and sort-order checks
//!   to the `open()` verification boundary, Rule 74), and a deterministic 256-bit BLAKE3
//!   [`SchemaHash`] under [`SCHEMA_DOMAIN`].
#![forbid(unsafe_code)]

use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

use crate::error::{CheckError, Stop};
use crate::ids::{FloatTy, IntTy, ItemKey, Mutbl, Name, UintTy};
use crate::portable::{PNode, PTy, PTys};
use crate::world::{AdtKind, Field, Reads, World};

/// BLAKE3 key-derivation domain shared bit-for-bit with `blaze_format_core::SCHEMA_DOMAIN`.
pub use blaze_format_core::SCHEMA_DOMAIN;

/// Fixed byte length of the `#[repr(blaze_record)]` preamble
/// (`magic[8] + version[4] + flags[4] + total_len[8] + schema_hash[32]`).
pub const RECORD_PREAMBLE_LEN: u64 = 56;

/// Natural alignment of the record preamble (`total_len: u64`).
pub const RECORD_PREAMBLE_ALIGN: u32 = 8;

/// Fixed byte length of one trailing slice descriptor (`offset: u64`, `count: u64`).
pub const SLICE_DESCRIPTOR_LEN: u64 = 16;

/// Natural alignment of one trailing slice descriptor (`offset: u64`, `count: u64`).
pub const SLICE_DESCRIPTOR_ALIGN: u32 = 8;

/// Maximum supported alignment for a `#[repr(blaze_record)]` header or row slice (matches `blaze_format_core::ALIGN`).
pub const MAX_RECORD_ALIGNMENT: u32 = 16;

/// Maximum nesting depth when checking nested POD ADTs (Rule 18).
const MAX_NESTED_DEPTH: usize = 32;

/// Maximum total visit steps when checking nested POD ADTs (Rule 18).
const MAX_NESTED_STEPS: usize = 4096;

/// Deterministic 256-bit BLAKE3 schema hash of a `#[repr(blaze_record)]` layout or POD type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(transparent)]
pub struct SchemaHash(pub ContentId);

impl SchemaHash {
    /// Computes the BLAKE3 schema hash of a primitive or named scalar descriptor under [`SCHEMA_DOMAIN`].
    pub fn of_name(name: &str) -> SchemaHash {
        SchemaHash(ContentId::of(SCHEMA_DOMAIN, name.as_bytes()))
    }

    /// Computes the BLAKE3 schema hash of a fixed-width byte array `[u8; len]`.
    pub fn of_byte_array(len: u32) -> SchemaHash {
        let mut h = Hasher::new(SCHEMA_DOMAIN);
        h.part(b"bytes_array");
        h.part(&u64::from(len).to_le_bytes());
        SchemaHash(h.finish())
    }
}

/// Kind of forbidden pointer/reference encountered inside a `#[repr(blaze_record)]` field.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PointerKind {
    SharedRef,
    MutRef,
    ConstPtr,
    MutPtr,
    FnPtr,
}

impl PointerKind {
    pub const fn description(self) -> &'static str {
        match self {
            PointerKind::SharedRef => "shared reference `&T`",
            PointerKind::MutRef => "mutable reference `&mut T`",
            PointerKind::ConstPtr => "raw const pointer `*const T`",
            PointerKind::MutPtr => "raw mut pointer `*mut T`",
            PointerKind::FnPtr => "function pointer `fn(..)`",
        }
    }
}

/// Canonical classification of one field inside a `#[repr(blaze_record)]` struct.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RecordFieldKind {
    // --- Canonical fixed-width LE POD scalars ---
    U8,
    U16,
    U32,
    U64,
    U128,
    I8,
    I16,
    I32,
    I64,
    I128,
    /// Fixed-length byte array `[u8; len]` (size `len`, align `1`).
    ByteArray { len: u32 },
    /// Nested concrete padding-free LE POD struct.
    NestedPod { size: u32, align: u32, schema: SchemaHash },

    // --- Trailing offset+count slice descriptors (16 bytes, align 8 in header) ---
    /// Trailing raw byte slice `Bytes`.
    Bytes,
    /// Trailing UTF-8 string slice `Str` (UTF-8 verified once at `open()`).
    Str,
    /// Trailing contiguous POD row slice `Rows<RowTy>`.
    Rows { row_size: u32, row_align: u32, row_schema: SchemaHash },
    /// Trailing ascending-sorted POD row slice `SortedRows<RowTy>`.
    SortedRows { row_size: u32, row_align: u32, row_schema: SchemaHash },

    // --- Forbidden / rejected field kinds ---
    /// Platform-dependent integer (`usize` or `isize`).
    PlatformInt { signed: bool },
    /// Pointer, reference, or function pointer.
    Pointer { kind: PointerKind },
    /// A `#[blaze::capability]` type (directly or transitively).
    Capability { item: ItemKey },
    /// Non-POD or otherwise unsupported field type.
    Unsupported { what: &'static str },
}

/// Input specification of one field passed to [`check_blaze_record_layout`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordFieldInput<'a> {
    pub name: &'a str,
    pub kind: RecordFieldKind,
    /// Optional explicit byte offset (from record start) to cross-check against canonical layout.
    pub declared_offset: Option<u64>,
    /// Optional declared payload alignment override for trailing slices (validated against `row_align`).
    pub slice_align_override: Option<u32>,
}

impl<'a> RecordFieldInput<'a> {
    /// Creates a standard field input with automatic canonical offset computation.
    pub const fn new(name: &'a str, kind: RecordFieldKind) -> Self {
        RecordFieldInput {
            name,
            kind,
            declared_offset: None,
            slice_align_override: None,
        }
    }
}

/// Input specification of a `#[repr(blaze_record)]` struct passed to [`check_blaze_record_layout`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordLayoutInput<'a> {
    pub name: &'a str,
    pub magic: [u8; 8],
    pub version: u32,
    /// When `true` (default for C-ABI / mmap-aligned `#[repr(blaze_record)]` headers), every field
    /// must sit at its natural alignment with zero implicit padding holes and zero trailing padding.
    /// When `false`, header slots are packed sequentially (little-endian unaligned wire header),
    /// while explicit `declared_offset` gaps and unaligned trailing slices are still rejected.
    pub require_natural_alignment: bool,
    pub fields: &'a [RecordFieldInput<'a>],
}

/// Verification obligation proven once at `open()` for a trailing slice field.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SliceVerificationKind {
    /// Raw byte slice: `offset + len <= payload_end`.
    RawBytes,
    /// UTF-8 string slice: `offset + len <= payload_end` and valid UTF-8 checked once at `open()`.
    Utf8Str,
    /// Fixed-width POD rows: `offset % elem_align == 0` and `offset + count * elem_stride <= payload_end`.
    PodRows,
    /// Sorted fixed-width POD rows: `PodRows` plus non-decreasing ascending key order checked at `open()`.
    SortedPodRows,
}

/// Hoisted slice-bounds proof token produced by [`check_blaze_record_layout`].
///
/// LIR consumes these tokens to emit one hoisted bounds/alignment/UTF-8/sort verification block at
/// the `open()` boundary and elide redundant per-access checks on `View<'b>` getters (Rule 74).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct VerifiedSliceBounds {
    /// Index of this field in the record's field list.
    pub field_index: u32,
    /// Exact byte offset of the 16-byte `(offset: u64, count: u64)` descriptor inside the header.
    pub descriptor_offset: u64,
    /// Minimum valid payload byte offset (`== header_stride`).
    pub min_payload_offset: u64,
    /// Exact element byte stride (`1` for `Bytes`/`Str`, `row_size` for `Rows`/`SortedRows`).
    pub elem_stride: u32,
    /// Guaranteed power-of-two byte alignment of the slice payload offset.
    pub elem_align: u32,
    /// Verification obligation hoisted to `open()`.
    pub verification: SliceVerificationKind,
}

/// Verified header slot layout of one field inside a `#[repr(blaze_record)]` record.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct VerifiedFieldLayout {
    pub field_index: u32,
    pub offset: u64,
    pub size: u64,
    pub align: u32,
    pub kind: RecordFieldKind,
}

/// Soundness and layout proof returned by [`check_blaze_record_layout`].
#[derive(Debug, PartialEq, Eq)]
#[blaze::linear]
pub struct VerifiedRecordLayout {
    pub magic: [u8; 8],
    pub version: u32,
    /// Byte offset where header fields start (`RECORD_PREAMBLE_LEN = 56`).
    pub fields_start: u64,
    /// Total fixed header stride in bytes (preamble + all header slots, zero padding holes).
    pub header_stride: u64,
    /// Overall natural alignment of the record header (power of two, `8..=16`).
    pub header_align: u32,
    /// Deterministic 256-bit BLAKE3 schema hash (`SCHEMA_DOMAIN`).
    pub schema_hash: SchemaHash,
    /// Verified layout of every field in declaration order.
    pub fields: Vec<VerifiedFieldLayout>,
    /// Hoisted slice-bounds proof tokens for every trailing slice field (consumed by LIR).
    pub slice_bounds: Vec<VerifiedSliceBounds>,
}

impl DropWith<Alloc<'_>> for VerifiedRecordLayout {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.fields.drop_with(alloc);
        self.slice_bounds.drop_with(alloc);
    }
}

impl VerifiedRecordLayout {
    /// Looks up the verified byte offset of field `field_index` in O(1).
    pub fn field_offset(&self, field_index: u32) -> Option<u64> {
        self.fields.get(crate::u32_to_usize(field_index)).map(|f| f.offset)
    }

    /// Looks up the hoisted [`VerifiedSliceBounds`] proof token for `field_index`, if it is a slice.
    pub fn slice_proof(&self, field_index: u32) -> Option<VerifiedSliceBounds> {
        self.slice_bounds
            .iter()
            .copied()
            .find(|proof| proof.field_index == field_index)
    }
}

/// Typed soundness or layout error emitted when a `#[repr(blaze_record)]` struct is rejected.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RecordLayoutError {
    /// Platform-dependent integer (`usize` or `isize`) is forbidden in canonical records.
    PlatformDependentInt { field_index: u32, signed: bool },
    /// Raw pointer, reference, or function pointer cannot cross record/mmap boundaries.
    PointerField { field_index: u32, kind: PointerKind },
    /// A `#[blaze::capability]` type cannot be stored in a data record.
    CapabilityField { field_index: u32, item: ItemKey },
    /// Implicit or explicit padding hole between fields (non-zero padding trap).
    PaddingHole { field_index: u32, prev_end: u64, next_offset: u64, hole_bytes: u64 },
    /// Trailing padding required to round header size up to `header_align` (non-zero padding trap).
    TrailingPadding { fields_end: u64, aligned_stride: u64, hole_bytes: u64 },
    /// A trailing slice or nested POD has an invalid or unaligned row stride/alignment.
    UnalignedSlice { field_index: u32, row_size: u32, row_align: u32, reason: &'static str },
    /// A field's explicit `declared_offset` is misaligned or overlaps the preceding field.
    InvalidDeclaredOffset { field_index: u32, declared: u64, expected: u64 },
    /// Duplicate field name inside the record.
    DuplicateFieldName { first_index: u32, duplicate_index: u32 },
    /// Non-POD or otherwise unsupported field type.
    UnsupportedField { field_index: u32, what: &'static str },
    /// Offset or header stride calculation overflowed `u64` / `u32`.
    LayoutOverflow { field_index: u32 },
    /// `#[repr(blaze_record)]` applied to an enum, union, or generic ADT.
    NotConcreteStruct { adt: ItemKey, reason: &'static str },
    /// Nested POD ADT exceeded cycle or depth/step limits (Rule 18).
    RecursionLimit { field_index: u32 },
    /// Caller's allocator refused memory while building layout proof tables.
    AllocFailed,
    Allocation(crate::AllocationCause),
    FieldIndexOverflow { index: usize },
}

impl fmt::Display for RecordLayoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            RecordLayoutError::PlatformDependentInt { field_index, signed } => {
                let ty = if signed { "isize" } else { "usize" };
                write!(
                    f,
                    "#[repr(blaze_record)] field #{field_index} has platform-dependent integer type `{ty}`; use fixed-width LE integers"
                )
            }
            RecordLayoutError::PointerField { field_index, kind } => {
                write!(
                    f,
                    "#[repr(blaze_record)] field #{field_index} holds a {} which is forbidden in portable zero-copy records",
                    kind.description()
                )
            }
            RecordLayoutError::CapabilityField { field_index, item } => {
                write!(
                    f,
                    "#[repr(blaze_record)] field #{field_index} stores #[blaze::capability] item {:?}, which cannot be persisted",
                    item
                )
            }
            RecordLayoutError::PaddingHole { field_index, prev_end, next_offset, hole_bytes } => {
                write!(
                    f,
                    "#[repr(blaze_record)] field #{field_index} introduces a {hole_bytes}-byte padding hole ({prev_end}..{next_offset}); reorder fields by descending alignment or add explicit `[u8; {hole_bytes}]` padding"
                )
            }
            RecordLayoutError::TrailingPadding { fields_end, aligned_stride, hole_bytes } => {
                write!(
                    f,
                    "#[repr(blaze_record)] header ends at byte {fields_end} leaving a {hole_bytes}-byte trailing padding hole to stride {aligned_stride}"
                )
            }
            RecordLayoutError::UnalignedSlice { field_index, row_size, row_align, reason } => {
                write!(
                    f,
                    "#[repr(blaze_record)] slice field #{field_index} (row_size={row_size}, row_align={row_align}) is invalid: {reason}"
                )
            }
            RecordLayoutError::InvalidDeclaredOffset { field_index, declared, expected } => {
                write!(
                    f,
                    "#[repr(blaze_record)] field #{field_index} declared offset {declared} conflicts with canonical offset {expected}"
                )
            }
            RecordLayoutError::DuplicateFieldName { first_index, duplicate_index } => {
                write!(
                    f,
                    "#[repr(blaze_record)] duplicate field name at field #{duplicate_index} (first declared at #{first_index})"
                )
            }
            RecordLayoutError::UnsupportedField { field_index, what } => {
                write!(
                    f,
                    "#[repr(blaze_record)] field #{field_index} has unsupported non-POD type: {what}"
                )
            }
            RecordLayoutError::LayoutOverflow { field_index } => {
                write!(f, "#[repr(blaze_record)] field #{field_index} overflowed layout bounds")
            }
            RecordLayoutError::NotConcreteStruct { adt, reason } => {
                write!(f, "#[repr(blaze_record)] item {:?} is not a concrete struct: {reason}", adt)
            }
            RecordLayoutError::RecursionLimit { field_index } => {
                write!(
                    f,
                    "#[repr(blaze_record)] field #{field_index} hit nested ADT cycle or recursion limit"
                )
            }
            RecordLayoutError::FieldIndexOverflow { index } => write!(f, "record field index {index} exceeds u32"),
            RecordLayoutError::Allocation(cause) => write!(f, "record layout allocation failed: {cause}"),
            RecordLayoutError::AllocFailed => {
                write!(f, "allocator refused memory while computing #[repr(blaze_record)] layout")
            }
        }
    }
}

impl core::error::Error for RecordLayoutError {}

#[derive(Clone, Copy)]
struct FieldMetrics {
    slot_size: u64,
    slot_align: u32,
    schema: SchemaHash,
    slice_info: Option<(u32, u32, SliceVerificationKind)>,
}

fn validate_row_alignment(
    field_index: u32,
    row_size: u32,
    row_align: u32,
    slice_align_override: Option<u32>,
) -> Result<u32, RecordLayoutError> {
    if row_size == 0 {
        return Err(RecordLayoutError::UnalignedSlice {
            field_index,
            row_size,
            row_align,
            reason: "zero-sized POD row is forbidden",
        });
    }
    if row_align == 0 || !row_align.is_power_of_two() {
        return Err(RecordLayoutError::UnalignedSlice {
            field_index,
            row_size,
            row_align,
            reason: "row alignment must be a non-zero power of two",
        });
    }
    if row_align > MAX_RECORD_ALIGNMENT {
        return Err(RecordLayoutError::UnalignedSlice {
            field_index,
            row_size,
            row_align,
            reason: "row alignment exceeds MAX_RECORD_ALIGNMENT (16 bytes)",
        });
    }
    if row_size % row_align != 0 {
        return Err(RecordLayoutError::UnalignedSlice {
            field_index,
            row_size,
            row_align,
            reason: "row_size must be an exact multiple of row_align (tail padding trap)",
        });
    }
    match slice_align_override {
        None => Ok(row_align),
        Some(ov) => {
            if ov == 0 || !ov.is_power_of_two() || ov > MAX_RECORD_ALIGNMENT || ov < row_align {
                return Err(RecordLayoutError::UnalignedSlice {
                    field_index,
                    row_size,
                    row_align: ov,
                    reason: "slice alignment override is weaker than row_align or not a valid power of two",
                });
            }
            Ok(ov)
        }
    }
}

fn schema_of_wrapped(tag: &[u8], inner: SchemaHash) -> SchemaHash {
    let mut h = Hasher::new(SCHEMA_DOMAIN);
    h.part(tag);
    h.part(&inner.0.0);
    SchemaHash(h.finish())
}

fn classify_field_metrics(
    field_index: u32,
    kind: RecordFieldKind,
    slice_align_override: Option<u32>,
) -> Result<FieldMetrics, RecordLayoutError> {
    match kind {
        RecordFieldKind::U8 => Ok(FieldMetrics {
            slot_size: 1,
            slot_align: 1,
            schema: SchemaHash::of_name("u8"),
            slice_info: None,
        }),
        RecordFieldKind::U16 => Ok(FieldMetrics {
            slot_size: 2,
            slot_align: 2,
            schema: SchemaHash::of_name("u16"),
            slice_info: None,
        }),
        RecordFieldKind::U32 => Ok(FieldMetrics {
            slot_size: 4,
            slot_align: 4,
            schema: SchemaHash::of_name("u32"),
            slice_info: None,
        }),
        RecordFieldKind::U64 => Ok(FieldMetrics {
            slot_size: 8,
            slot_align: 8,
            schema: SchemaHash::of_name("u64"),
            slice_info: None,
        }),
        RecordFieldKind::U128 => Ok(FieldMetrics {
            slot_size: 16,
            slot_align: 16,
            schema: SchemaHash::of_name("u128"),
            slice_info: None,
        }),
        RecordFieldKind::I8 => Ok(FieldMetrics {
            slot_size: 1,
            slot_align: 1,
            schema: SchemaHash::of_name("i8"),
            slice_info: None,
        }),
        RecordFieldKind::I16 => Ok(FieldMetrics {
            slot_size: 2,
            slot_align: 2,
            schema: SchemaHash::of_name("i16"),
            slice_info: None,
        }),
        RecordFieldKind::I32 => Ok(FieldMetrics {
            slot_size: 4,
            slot_align: 4,
            schema: SchemaHash::of_name("i32"),
            slice_info: None,
        }),
        RecordFieldKind::I64 => Ok(FieldMetrics {
            slot_size: 8,
            slot_align: 8,
            schema: SchemaHash::of_name("i64"),
            slice_info: None,
        }),
        RecordFieldKind::I128 => Ok(FieldMetrics {
            slot_size: 16,
            slot_align: 16,
            schema: SchemaHash::of_name("i128"),
            slice_info: None,
        }),
        RecordFieldKind::ByteArray { len } => Ok(FieldMetrics {
            slot_size: u64::from(len),
            slot_align: 1,
            schema: SchemaHash::of_byte_array(len),
            slice_info: None,
        }),
        RecordFieldKind::NestedPod { size, align, schema } => {
            if align == 0 || !align.is_power_of_two() || align > MAX_RECORD_ALIGNMENT {
                return Err(RecordLayoutError::UnalignedSlice {
                    field_index,
                    row_size: size,
                    row_align: align,
                    reason: "nested POD alignment must be a power of two in 1..=16",
                });
            }
            if size % align != 0 {
                return Err(RecordLayoutError::UnalignedSlice {
                    field_index,
                    row_size: size,
                    row_align: align,
                    reason: "nested POD size must be an exact multiple of its alignment",
                });
            }
            Ok(FieldMetrics {
                slot_size: u64::from(size),
                slot_align: align,
                schema,
                slice_info: None,
            })
        }
        RecordFieldKind::Bytes => {
            let align = validate_row_alignment(field_index, 1, 1, slice_align_override)?;
            Ok(FieldMetrics {
                slot_size: SLICE_DESCRIPTOR_LEN,
                slot_align: SLICE_DESCRIPTOR_ALIGN,
                schema: SchemaHash::of_name("Bytes"),
                slice_info: Some((1, align, SliceVerificationKind::RawBytes)),
            })
        }
        RecordFieldKind::Str => {
            let align = validate_row_alignment(field_index, 1, 1, slice_align_override)?;
            Ok(FieldMetrics {
                slot_size: SLICE_DESCRIPTOR_LEN,
                slot_align: SLICE_DESCRIPTOR_ALIGN,
                schema: SchemaHash::of_name("Str"),
                slice_info: Some((1, align, SliceVerificationKind::Utf8Str)),
            })
        }
        RecordFieldKind::Rows { row_size, row_align, row_schema } => {
            let align =
                validate_row_alignment(field_index, row_size, row_align, slice_align_override)?;
            Ok(FieldMetrics {
                slot_size: SLICE_DESCRIPTOR_LEN,
                slot_align: SLICE_DESCRIPTOR_ALIGN,
                schema: schema_of_wrapped(b"Rows", row_schema),
                slice_info: Some((row_size, align, SliceVerificationKind::PodRows)),
            })
        }
        RecordFieldKind::SortedRows { row_size, row_align, row_schema } => {
            let align =
                validate_row_alignment(field_index, row_size, row_align, slice_align_override)?;
            Ok(FieldMetrics {
                slot_size: SLICE_DESCRIPTOR_LEN,
                slot_align: SLICE_DESCRIPTOR_ALIGN,
                schema: schema_of_wrapped(b"SortedRows", row_schema),
                slice_info: Some((row_size, align, SliceVerificationKind::SortedPodRows)),
            })
        }
        RecordFieldKind::PlatformInt { signed } => {
            Err(RecordLayoutError::PlatformDependentInt { field_index, signed })
        }
        RecordFieldKind::Pointer { kind } => {
            Err(RecordLayoutError::PointerField { field_index, kind })
        }
        RecordFieldKind::Capability { item } => {
            Err(RecordLayoutError::CapabilityField { field_index, item })
        }
        RecordFieldKind::Unsupported { what } => {
            Err(RecordLayoutError::UnsupportedField { field_index, what })
        }
    }
}

#[inline]
fn align_up_u64(value: u64, align: u32, field_index: u32) -> Result<u64, RecordLayoutError> {
    let a = u64::from(align);
    if a <= 1 {
        return Ok(value);
    }
    let rem = value % a;
    if rem == 0 {
        Ok(value)
    } else {
        value
            .checked_add(a - rem)
            .ok_or(RecordLayoutError::LayoutOverflow { field_index })
    }
}

fn record_index(index: usize) -> Result<u32, RecordLayoutError> {
    u32::try_from(index).map_err(|_: core::num::TryFromIntError| RecordLayoutError::FieldIndexOverflow { index })
}

/// Checks the static layout and soundness of a `#[repr(blaze_record)]` record specification.
///
/// Validates every field is canonical fixed-width LE POD or a valid aligned trailing slice,
/// rejects `usize`/`isize`, pointers, `#[blaze::capability]` fields, padding holes, trailing
/// padding, duplicate names, and unaligned slices, and returns [`VerifiedRecordLayout`] containing
/// exact offsets, `header_stride`, hoisted [`VerifiedSliceBounds`] proof tokens for LIR, and a
/// deterministic BLAKE3 [`SchemaHash`].
pub fn check_blaze_record_layout<'a>(
    input: &RecordLayoutInput<'_>,
) -> Result<VerifiedRecordLayout, RecordLayoutError> using alloc: Alloc<'a> {
    // Reject duplicate field names.
    for (i, fi) in input.fields.iter().enumerate() {
        for (off, fj) in input.fields.get(i + 1..).unwrap_or(&[]).iter().enumerate() {
            if fi.name == fj.name {
                let j = i + 1 + off;
                let first_index = record_index(i)?;
                let duplicate_index = record_index(j)?;
                return Err(RecordLayoutError::DuplicateFieldName { first_index, duplicate_index });
            }
        }
    }

    let mut verified_fields = crate::scratch_vec::<VerifiedFieldLayout>(alloc);
    verified_fields.try_reserve(input.fields.len().min(super::MAX_INITIAL_CAPACITY))
        .map_err(|cause| RecordLayoutError::Allocation(cause.into()))?;
    let mut pending_slices = crate::scratch_vec::<(u32, u64, u32, u32, SliceVerificationKind)>(alloc);

    let mut schema_hasher = Hasher::new(SCHEMA_DOMAIN);
    schema_hasher.part(b"blaze_record");
    schema_hasher.part(input.name.as_bytes());
    schema_hasher.part(&u64::from_le_bytes(input.magic).to_le_bytes());
    schema_hasher.part(&u64::from(input.version).to_le_bytes());

    let mut cursor: u64 = RECORD_PREAMBLE_LEN;
    let mut header_align: u32 = RECORD_PREAMBLE_ALIGN;

    for (idx, &field) in input.fields.iter().enumerate() {
        let field_index = record_index(idx)?;
        let metrics =
            classify_field_metrics(field_index, field.kind, field.slice_align_override)?;

        if metrics.slot_align > header_align {
            header_align = metrics.slot_align;
        }

        if input.require_natural_alignment {
            let aligned = align_up_u64(cursor, metrics.slot_align, field_index)?;
            if aligned != cursor {
                return Err(RecordLayoutError::PaddingHole {
                    field_index,
                    prev_end: cursor,
                    next_offset: aligned,
                    hole_bytes: aligned - cursor,
                });
            }
        }

        if let Some(declared) = field.declared_offset {
            if declared > cursor {
                return Err(RecordLayoutError::PaddingHole {
                    field_index,
                    prev_end: cursor,
                    next_offset: declared,
                    hole_bytes: declared - cursor,
                });
            }
            if declared < cursor {
                return Err(RecordLayoutError::InvalidDeclaredOffset {
                    field_index,
                    declared,
                    expected: cursor,
                });
            }
        }

        let field_offset = cursor;
        let next_cursor = cursor
            .checked_add(metrics.slot_size)
            .ok_or(RecordLayoutError::LayoutOverflow { field_index })?;

        schema_hasher.part(field.name.as_bytes());
        schema_hasher.part(&field_offset.to_le_bytes());
        schema_hasher.part(&metrics.schema.0.0);

        verified_fields
            .try_push(VerifiedFieldLayout {
                field_index,
                offset: field_offset,
                size: metrics.slot_size,
                align: metrics.slot_align,
                kind: field.kind,
            })
            .map_err(|r| RecordLayoutError::Allocation(r.why.into()))?;

        if let Some((elem_stride, elem_align, verification)) = metrics.slice_info {
            pending_slices.try_push((field_index, field_offset, elem_stride, elem_align, verification))
                .map_err(|r| RecordLayoutError::Allocation(r.why.into()))?;
        }

        cursor = next_cursor;
    }

    if input.require_natural_alignment {
        let last_field_index = record_index(input.fields.len())?;
        let aligned_stride = align_up_u64(cursor, header_align, last_field_index)?;
        if aligned_stride != cursor {
            return Err(RecordLayoutError::TrailingPadding {
                fields_end: cursor,
                aligned_stride,
                hole_bytes: aligned_stride - cursor,
            });
        }
    }

    let header_stride = cursor;
    let mut slice_bounds = crate::scratch_vec::<VerifiedSliceBounds>(alloc);
    slice_bounds.try_reserve(pending_slices.len().min(super::MAX_INITIAL_CAPACITY))
        .map_err(|cause| RecordLayoutError::Allocation(cause.into()))?;

    for &(field_index, descriptor_offset, elem_stride, elem_align, verification) in
        pending_slices.as_slice()
    {
        slice_bounds
            .try_push(VerifiedSliceBounds {
                field_index,
                descriptor_offset,
                min_payload_offset: header_stride,
                elem_stride,
                elem_align,
                verification,
            })
            .map_err(|r| RecordLayoutError::Allocation(r.why.into()))?;
    }

    Ok(VerifiedRecordLayout {
        magic: input.magic,
        version: input.version,
        fields_start: RECORD_PREAMBLE_LEN,
        header_stride,
        header_align,
        schema_hash: SchemaHash(schema_hasher.finish()),
        fields: LinearGuard::dismiss(verified_fields),
        slice_bounds: LinearGuard::dismiss(slice_bounds),
    })
}

/// Canonical 8-byte magic tag for `#[repr(wire(vN))]` wire-format schemas.
pub const WIRE_MAGIC: [u8; 8] = *b"BLZWIRE\0";

/// Checks a concrete `blaze-typeck` ADT annotated with `#[repr(wire(vN))]` through [`World`],
/// validating zero interior/trailing padding holes, fixed-width LE fields (no `usize`/`isize`,
/// pointers, references, fn pointers, or `#[blaze::capability]` fields), and computing a
/// deterministic 256-bit BLAKE3 [`SchemaHash`] starting at byte offset `0`.
pub fn check_adt_wire_layout<'a, W: World>(
    world: &W,
    adt: ItemKey,
    wire_version: u16,
) -> Result<Result<VerifiedRecordLayout, RecordLayoutError>, CheckError> using alloc: Alloc<'a> {
    let mut reads = Reads::new_in(world, alloc);
    match check_adt_wire_layout_in(&mut reads, adt, wire_version) {
        Ok(verdict) => Ok(verdict),
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Need(_)) => Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "ADT definition not yet available in world",
        })),
    }
}

/// Shared sans-IO core validating `#[repr(wire(vN))]` ADTs through [`Reads`].
pub fn check_adt_wire_layout_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    wire_version: u16,
) -> Result<Result<VerifiedRecordLayout, RecordLayoutError>, Stop> using alloc: Alloc<'a> {
    if wire_version == 0 {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "#[repr(wire(vN))] version must be >= 1",
        }));
    }
    check_adt_layout_core(
        reads,
        adt,
        WIRE_MAGIC,
        u32::from(wire_version),
        0,
        1,
        b"blaze_wire_adt",
        true,
    )
}

/// Checks a concrete `blaze-typeck` ADT annotated with `#[repr(blaze_record)]` through [`World`],
/// recording every `Question::Adt` and `Question::Attrs` dependency cleanly via [`Reads`].
pub fn check_adt_blaze_record_layout<'a, W: World>(
    world: &W,
    adt: ItemKey,
    magic: [u8; 8],
    version: u32,
    require_natural_alignment: bool,
) -> Result<Result<VerifiedRecordLayout, RecordLayoutError>, CheckError> using alloc: Alloc<'a> {
    let mut reads = Reads::new_in(world, alloc);
    match check_adt_blaze_record_layout_in(
        &mut reads,
        adt,
        magic,
        version,
        require_natural_alignment,
    ) {
        Ok(verdict) => Ok(verdict),
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Need(_)) => Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "ADT definition not yet available in world",
        })),
    }
}

/// Shared sans-IO core driven by [`check_adt_blaze_record_layout`] and typeck ADT validation passes.
pub fn check_adt_blaze_record_layout_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    magic: [u8; 8],
    version: u32,
    require_natural_alignment: bool,
) -> Result<Result<VerifiedRecordLayout, RecordLayoutError>, Stop> using alloc: Alloc<'a> {
    check_adt_layout_core(
        reads,
        adt,
        magic,
        version,
        RECORD_PREAMBLE_LEN,
        RECORD_PREAMBLE_ALIGN,
        b"blaze_record_adt",
        require_natural_alignment,
    )
}

#[expect(clippy::too_many_arguments, reason = "internal shared core for blaze_record and wire(vN)")]
fn check_adt_layout_core<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    magic: [u8; 8],
    version: u32,
    fields_start: u64,
    initial_align: u32,
    domain_tag: &[u8],
    require_natural_alignment: bool,
) -> Result<Result<VerifiedRecordLayout, RecordLayoutError>, Stop> using alloc: Alloc<'a> {
    let Some(def) = reads.adt(adt)? else {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "unknown ADT key",
        }));
    };
    if def.kind != AdtKind::Struct {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "enums and unions cannot carry #[repr(blaze_record)] or #[repr(wire(vN))]",
        }));
    }
    if def.generics != 0 {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "generic structs must be monomorphized before #[repr(blaze_record)] / #[repr(wire(vN))] layout verification",
        }));
    }
    let Some(variant) = def.variants.first() else {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "struct has no variant",
        }));
    };
    let Ok(fields) = def.checked_fields(variant) else {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "struct field range is out of bounds",
        }));
    };

    let mut verified_fields = crate::scratch_vec::<VerifiedFieldLayout>(alloc);
    let reserve = verified_fields.try_reserve(fields.len().min(super::MAX_INITIAL_CAPACITY));
    if let Err(cause) = reserve {
        return Ok(Err(RecordLayoutError::Allocation(cause.into())));
    }

    let mut schema_hasher = Hasher::new(SCHEMA_DOMAIN);
    schema_hasher.part(domain_tag);
    schema_hasher.part(&adt.0.to_le_bytes());
    schema_hasher.part(&u64::from_le_bytes(magic).to_le_bytes());
    schema_hasher.part(&u64::from(version).to_le_bytes());

    let mut cursor: u64 = fields_start;
    let mut header_align: u32 = initial_align;

    for (idx, &field) in fields.iter().enumerate() {
        let field_index = match record_index(idx) {
            Ok(v) => v,
            Err(error) => return Ok(Err(error)),
        };
        let kind = match classify_pty_field(reads, def.types, field.ty, field_index, alloc)? {
            Ok(k) => k,
            Err(err) => return Ok(Err(err)),
        };
        let metrics = match classify_field_metrics(field_index, kind, None) {
            Ok(m) => m,
            Err(err) => return Ok(Err(err)),
        };

        if metrics.slot_align > header_align {
            header_align = metrics.slot_align;
        }
        if require_natural_alignment {
            let aligned = match align_up_u64(cursor, metrics.slot_align, field_index) {
                Ok(v) => v,
                Err(err) => return Ok(Err(err)),
            };
            if aligned != cursor {
                return Ok(Err(RecordLayoutError::PaddingHole {
                    field_index,
                    prev_end: cursor,
                    next_offset: aligned,
                    hole_bytes: aligned - cursor,
                }));
            }
        }
        let field_offset = cursor;
        let Some(next_cursor) = cursor.checked_add(metrics.slot_size) else {
            return Ok(Err(RecordLayoutError::LayoutOverflow { field_index }));
        };

        schema_hasher.part(&field.name.0.to_le_bytes());
        schema_hasher.part(&field_offset.to_le_bytes());
        schema_hasher.part(&metrics.schema.0.0);

        if let Err(r) = verified_fields.try_push(VerifiedFieldLayout {
            field_index,
            offset: field_offset,
            size: metrics.slot_size,
            align: metrics.slot_align,
            kind,
        }) {
            return Ok(Err(RecordLayoutError::Allocation(r.why.into())));
        }

        cursor = next_cursor;
    }

    if require_natural_alignment {
        let last_index = match record_index(fields.len()) {
            Ok(v) => v,
            Err(error) => return Ok(Err(error)),
        };
        let aligned_stride = match align_up_u64(cursor, header_align, last_index) {
            Ok(v) => v,
            Err(err) => return Ok(Err(err)),
        };
        if aligned_stride != cursor {
            return Ok(Err(RecordLayoutError::TrailingPadding {
                fields_end: cursor,
                aligned_stride,
                hole_bytes: aligned_stride - cursor,
            }));
        }
    }

    Ok(Ok(VerifiedRecordLayout {
        magic,
        version,
        fields_start,
        header_stride: cursor,
        header_align,
        schema_hash: SchemaHash(schema_hasher.finish()),
        fields: LinearGuard::dismiss(verified_fields),
        slice_bounds: Vec::new(),
    }))
}

struct NestedFrame<'w> {
    adt: ItemKey,
    fields: &'w [Field],
    types: PTys<'w>,
    next_field: usize,
    offset: u64,
    max_align: u32,
    hasher: Hasher,
}

fn classify_leaf_pnode(
    types: PTys<'_>,
    node: PNode,
) -> Result<Option<RecordFieldKind>, &'static str> {
    match node {
        PNode::Uint(uint_ty) => Ok(Some(match uint_ty {
            UintTy::U8 => RecordFieldKind::U8,
            UintTy::U16 => RecordFieldKind::U16,
            UintTy::U32 => RecordFieldKind::U32,
            UintTy::U64 => RecordFieldKind::U64,
            UintTy::U128 => RecordFieldKind::U128,
            UintTy::Usize => RecordFieldKind::PlatformInt { signed: false },
            UintTy::Bits(w) => match UintTy::Bits(w).storage_bits(64) {
                8 => RecordFieldKind::U8,
                16 => RecordFieldKind::U16,
                32 => RecordFieldKind::U32,
                64 => RecordFieldKind::U64,
                _ => RecordFieldKind::U128,
            },
        })),
        PNode::Int(int_ty) => Ok(Some(match int_ty {
            IntTy::I8 => RecordFieldKind::I8,
            IntTy::I16 => RecordFieldKind::I16,
            IntTy::I32 => RecordFieldKind::I32,
            IntTy::I64 => RecordFieldKind::I64,
            IntTy::I128 => RecordFieldKind::I128,
            IntTy::Isize => RecordFieldKind::PlatformInt { signed: true },
            IntTy::Bits(w) => match IntTy::Bits(w).storage_bits(64) {
                8 => RecordFieldKind::I8,
                16 => RecordFieldKind::I16,
                32 => RecordFieldKind::I32,
                64 => RecordFieldKind::I64,
                _ => RecordFieldKind::I128,
            },
        })),
        PNode::Ref(mutbl, _) => Ok(Some(RecordFieldKind::Pointer {
            kind: match mutbl {
                Mutbl::Not => PointerKind::SharedRef,
                Mutbl::Mut => PointerKind::MutRef,
            },
        })),
        PNode::OutRef(_) => Ok(Some(RecordFieldKind::Pointer { kind: PointerKind::MutRef })),
        PNode::Ptr(mutbl, _) => Ok(Some(RecordFieldKind::Pointer {
            kind: match mutbl {
                Mutbl::Not => PointerKind::ConstPtr,
                Mutbl::Mut => PointerKind::MutPtr,
            },
        })),
        PNode::FnPtr(_, _) => Ok(Some(RecordFieldKind::Pointer { kind: PointerKind::FnPtr })),
        PNode::Array(elem_ty, len_ty) => {
            let Ok(elem_node) = types.node(elem_ty) else {
                return Err("malformed array element type");
            };
            if !matches!(elem_node, PNode::Uint(UintTy::U8)) {
                return Err("only fixed-length `[u8; N]` arrays are canonical POD scalars");
            }
            let Ok(PNode::ConstValue { bits, .. }) = types.node(len_ty) else {
                return Err("array length must be a concrete constant");
            };
            let Ok(len) = u32::try_from(bits) else {
                return Err("byte array length exceeds u32::MAX");
            };
            Ok(Some(RecordFieldKind::ByteArray { len }))
        }
        PNode::Adt(_, _) => Ok(None),
        PNode::Bool => Err("`bool` requires restricted 0/1 bit validation; use `u8` flags"),
        PNode::Char => Err("`char` has invalid surrogate bit patterns; use `u32`"),
        PNode::Float(float_ty) => match float_ty {
            FloatTy::F16 | FloatTy::F32 | FloatTy::F64 | FloatTy::F128 => {
                Err("floating-point types have non-canonical NaN payloads; store canonical bit representations")
            }
        },
        PNode::Str => Err("unsized `str` cannot appear inline; use trailing `Str`"),
        PNode::Slice(_) => Err("unsized `[T]` cannot appear inline; use trailing `Bytes`/`Rows`"),
        PNode::Never => Err("uninhabited `!` type cannot appear in a record"),
        PNode::Tuple(_) => Err("tuples have unspecified Rust layout; use a named POD struct"),
        PNode::Record(_, _) => Err("anonymous structural records have unspecified ABI layout"),
        PNode::Union(_) => Err("unions may contain uninitialized padding or invalid bit patterns"),
        PNode::Pat(_, _) => Err("pattern types require runtime discriminant validation"),
        PNode::FnDef(_, _) => Err("zero-sized fn item cannot appear in a binary record"),
        PNode::Closure { .. } => Err("closures have compiler-private layout"),
        PNode::Future(_, _, _) | PNode::Coroutine { .. } => {
            Err("async futures/coroutines have compiler-private layout")
        }
        PNode::Param(_) | PNode::ConstParam(_) => Err("unresolved generic parameter"),
        PNode::Alias { .. } => Err("unnormalized associated type projection"),
        PNode::Opaque(_, _) => Err("opaque `impl Trait` type has hidden layout"),
        PNode::Infer => Err("unresolved inference hole"),
        PNode::Error => Err("type error"),
        PNode::ConstValue { .. } => Err("const value is not a field type"),
        PNode::Dynamic(_) | PNode::ExTrait(_, _) | PNode::ExProj { .. } | PNode::ExAuto(_) => {
            Err("trait object `dyn Trait` contains a vtable pointer")
        }
        PNode::Foreign(_) => Err("unsized extern type cannot appear in a record"),
    }
}

/// Iteratively classifies a `PTy` (handling arbitrarily nested concrete POD structs via an
/// explicit work stack with zero direct self-recursion, bounded by `MAX_NESTED_DEPTH` and
/// `MAX_NESTED_STEPS`).
fn classify_pty_field<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    root_types: PTys<'w>,
    root_ty: PTy,
    field_index: u32,
    alloc: Alloc<'a>,
) -> Result<Result<RecordFieldKind, RecordLayoutError>, Stop> {
    let Ok(root_node) = root_types.node(root_ty) else {
        return Ok(Err(RecordLayoutError::UnsupportedField {
            field_index,
            what: "malformed portable type node",
        }));
    };
    match classify_leaf_pnode(root_types, root_node) {
        Ok(Some(kind)) => return Ok(Ok(kind)),
        Err(what) => return Ok(Err(RecordLayoutError::UnsupportedField { field_index, what })),
        Ok(None) => {}
    }

    let PNode::Adt(root_adt, root_args) = root_node else {
        return Ok(Err(RecordLayoutError::UnsupportedField {
            field_index,
            what: "unexpected non-ADT node",
        }));
    };
    if root_args.len != 0 {
        return Ok(Err(RecordLayoutError::UnsupportedField {
            field_index,
            what: "generic nested ADT in #[repr(blaze_record)]",
        }));
    }

    const { assert!(MAX_NESTED_DEPTH <= 64); }
    let mut stack = crate::scratch_vec::<NestedFrame<'w>>(alloc);
    let mut steps: usize = 0;

    // Seed initial nested ADT frame.
    let seed = match open_nested_frame(reads, root_adt, field_index)? {
        Ok(frame) => frame,
        Err(err) => return Ok(Err(err)),
    };
    if let Err(r) = (with alloc = alloc { stack.try_push(seed) }) {
        return Ok(Err(RecordLayoutError::Allocation(r.why.into())));
    }

    let mut completed: Option<RecordFieldKind> = None;

    while !stack.is_empty() {
        steps += 1;
        if steps > MAX_NESTED_STEPS {
            return Ok(Err(RecordLayoutError::RecursionLimit { field_index }));
        }

        if let Some(child_kind) = completed.take() {
            let metrics = match classify_field_metrics(field_index, child_kind, None) {
                Ok(m) => m,
                Err(err) => return Ok(Err(err)),
            };
            let Some(frame) = stack.last_mut() else {
                break;
            };
            if metrics.slot_align > frame.max_align {
                frame.max_align = metrics.slot_align;
            }
            let aligned = match align_up_u64(frame.offset, metrics.slot_align, field_index) {
                Ok(v) => v,
                Err(err) => return Ok(Err(err)),
            };
            if aligned != frame.offset {
                return Ok(Err(RecordLayoutError::PaddingHole {
                    field_index,
                    prev_end: frame.offset,
                    next_offset: aligned,
                    hole_bytes: aligned - frame.offset,
                }));
            }
            let Some(prev_field) =
                frame.next_field.checked_sub(1).and_then(|i| frame.fields.get(i))
            else {
                return Ok(Err(RecordLayoutError::LayoutOverflow { field_index }));
            };
            let field_name = prev_field.name;
            frame.hasher.part(&field_name.0.to_le_bytes());
            frame.hasher.part(&frame.offset.to_le_bytes());
            frame.hasher.part(&metrics.schema.0.0);
            let Some(next_off) = frame.offset.checked_add(metrics.slot_size) else {
                return Ok(Err(RecordLayoutError::LayoutOverflow { field_index }));
            };
            frame.offset = next_off;
            continue;
        }

        let next_step: Option<(PTys<'w>, PTy)> = match stack.last_mut() {
            Some(frame) => {
                if let Some(&f) = frame.fields.get(frame.next_field) {
                    frame.next_field += 1;
                    Some((frame.types, f.ty))
                } else {
                    None
                }
            }
            None => None,
        };

        let Some((frame_types, field_ty)) = next_step else {
            // Frame finished all fields: check trailing padding and pop.
            let Some(done) = stack.pop() else {
                break;
            };
            let aligned_size = match align_up_u64(done.offset, done.max_align, field_index) {
                Ok(v) => v,
                Err(err) => return Ok(Err(err)),
            };
            if aligned_size != done.offset {
                return Ok(Err(RecordLayoutError::TrailingPadding {
                    fields_end: done.offset,
                    aligned_stride: aligned_size,
                    hole_bytes: aligned_size - done.offset,
                }));
            }
            let Ok(size_u32) = u32::try_from(done.offset) else {
                return Ok(Err(RecordLayoutError::LayoutOverflow { field_index }));
            };
            let kind = RecordFieldKind::NestedPod {
                size: size_u32,
                align: done.max_align,
                schema: SchemaHash(done.hasher.finish()),
            };
            if stack.is_empty() {
                return Ok(Ok(kind));
            }
            completed = Some(kind);
            continue;
        };

        let Ok(node) = frame_types.node(field_ty) else {
            return Ok(Err(RecordLayoutError::UnsupportedField {
                field_index,
                what: "malformed portable type node in nested POD",
            }));
        };
        match classify_leaf_pnode(frame_types, node) {
            Ok(Some(leaf_kind)) => {
                completed = Some(leaf_kind);
            }
            Err(what) => {
                return Ok(Err(RecordLayoutError::UnsupportedField { field_index, what }));
            }
            Ok(None) => {
                let PNode::Adt(child_adt, child_args) = node else {
                    return Ok(Err(RecordLayoutError::UnsupportedField {
                        field_index,
                        what: "unexpected non-ADT node in nested POD",
                    }));
                };
                if child_args.len != 0 {
                    return Ok(Err(RecordLayoutError::UnsupportedField {
                        field_index,
                        what: "generic nested ADT in #[repr(blaze_record)]",
                    }));
                }
                if stack.len() >= MAX_NESTED_DEPTH
                    || stack.iter().any(|active| active.adt == child_adt)
                {
                    return Ok(Err(RecordLayoutError::RecursionLimit { field_index }));
                }
                let child_frame = match open_nested_frame(reads, child_adt, field_index)? {
                    Ok(f) => f,
                    Err(err) => return Ok(Err(err)),
                };
                if let Err(r) = (with alloc = alloc { stack.try_push(child_frame) }) {
                    return Ok(Err(RecordLayoutError::Allocation(r.why.into())));
                }
            }
        }
    }

    Ok(Err(RecordLayoutError::UnsupportedField {
        field_index,
        what: "empty nested POD walk",
    }))
}

fn open_nested_frame<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    field_index: u32,
) -> Result<Result<NestedFrame<'w>, RecordLayoutError>, Stop> {
    let attrs = reads.attrs(adt)?;
    if attrs.is_capability() {
        return Ok(Err(RecordLayoutError::CapabilityField { field_index, item: adt }));
    }
    let Some(def) = reads.adt(adt)? else {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "unknown nested ADT key",
        }));
    };
    if def.kind != AdtKind::Struct || def.generics != 0 {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "nested ADT inside #[repr(blaze_record)] must be a concrete struct",
        }));
    }
    let Some(variant) = def.variants.first() else {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "nested struct has no variant",
        }));
    };
    let Ok(fields) = def.checked_fields(variant) else {
        return Ok(Err(RecordLayoutError::NotConcreteStruct {
            adt,
            reason: "nested struct field range is out of bounds",
        }));
    };
    let mut hasher = Hasher::new(SCHEMA_DOMAIN);
    hasher.part(b"nested_pod");
    hasher.part(&adt.0.to_le_bytes());
    Ok(Ok(NestedFrame {
        adt,
        fields,
        types: def.types,
        next_field: 0,
        offset: 0,
        max_align: 1,
        hasher,
    }))
}

/// Checks if a [`Name`] list inside an ADT has any duplicate names (helper for tests/callers).
pub const fn name_eq(a: Name, b: Name) -> bool {
    a.0 == b.0
}

#[cfg(test)]
mod tests {
    use blaze_ids::ContentId;
    use blaze_own::DropWith;

    use crate::fixture::Fx;
    use crate::ids::{ItemKey, Mutbl, UintTy};
    use crate::portable::PNode;
    use crate::world::TypeAttrs;

    use super::{
        PointerKind, RECORD_PREAMBLE_LEN, RecordFieldInput, RecordFieldKind, RecordLayoutError,
        RecordLayoutInput, SLICE_DESCRIPTOR_LEN, SchemaHash, SliceVerificationKind,
        VerifiedSliceBounds, check_adt_blaze_record_layout, check_blaze_record_layout,
    };

    #[test]
    fn valid_record_computes_exact_offsets_stride_hoisted_bounds_and_schema_hash() {
        let alloc = blaze_own::testing::heap().alloc();
        let row_schema = SchemaHash::of_name("SymRow:16");
        let fields = [
            RecordFieldInput::new("crate_id", RecordFieldKind::U64),
            RecordFieldInput::new("flags", RecordFieldKind::U32),
            RecordFieldInput::new("count", RecordFieldKind::U32),
            RecordFieldInput::new("digest_hint", RecordFieldKind::ByteArray { len: 8 }),
            RecordFieldInput::new("module_name", RecordFieldKind::Str),
            RecordFieldInput::new("raw_blob", RecordFieldKind::Bytes),
            RecordFieldInput::new(
                "entries",
                RecordFieldKind::Rows { row_size: 16, row_align: 8, row_schema },
            ),
            RecordFieldInput::new(
                "sorted_index",
                RecordFieldKind::SortedRows { row_size: 16, row_align: 8, row_schema },
            ),
        ];
        let input = RecordLayoutInput {
            name: "SymbolTable",
            magic: *b"BZSYMTBL",
            version: 1,
            require_natural_alignment: true,
            fields: &fields,
        };

        let result = with alloc = alloc { check_blaze_record_layout(&input) };
        let layout = match result {
            Ok(l) => l,
            Err(err) => panic!("expected valid record layout, got: {err}"),
        };
        let layout = crate::zir::Guarded::new(layout, alloc);

        assert_eq!(layout.fields_start, RECORD_PREAMBLE_LEN);
        assert_eq!(layout.header_align, 8);
        // Exact field byte offsets: 56, 64, 68, 72, 80, 96, 112, 128 -> stride 144.
        assert_eq!(layout.field_offset(0), Some(56));
        assert_eq!(layout.field_offset(1), Some(64));
        assert_eq!(layout.field_offset(2), Some(68));
        assert_eq!(layout.field_offset(3), Some(72));
        assert_eq!(layout.field_offset(4), Some(80));
        assert_eq!(layout.field_offset(5), Some(96));
        assert_eq!(layout.field_offset(6), Some(112));
        assert_eq!(layout.field_offset(7), Some(128));
        assert_eq!(layout.header_stride, 128 + SLICE_DESCRIPTOR_LEN);

        // Hoisted slice bounds proof tokens for LIR.
        assert_eq!(layout.slice_bounds.len(), 4);
        assert_eq!(
            layout.slice_proof(4),
            Some(VerifiedSliceBounds {
                field_index: 4,
                descriptor_offset: 80,
                min_payload_offset: 144,
                elem_stride: 1,
                elem_align: 1,
                verification: SliceVerificationKind::Utf8Str,
            })
        );
        assert_eq!(
            layout.slice_proof(5),
            Some(VerifiedSliceBounds {
                field_index: 5,
                descriptor_offset: 96,
                min_payload_offset: 144,
                elem_stride: 1,
                elem_align: 1,
                verification: SliceVerificationKind::RawBytes,
            })
        );
        assert_eq!(
            layout.slice_proof(6),
            Some(VerifiedSliceBounds {
                field_index: 6,
                descriptor_offset: 112,
                min_payload_offset: 144,
                elem_stride: 16,
                elem_align: 8,
                verification: SliceVerificationKind::PodRows,
            })
        );
        assert_eq!(
            layout.slice_proof(7),
            Some(VerifiedSliceBounds {
                field_index: 7,
                descriptor_offset: 128,
                min_payload_offset: 144,
                elem_stride: 16,
                elem_align: 8,
                verification: SliceVerificationKind::SortedPodRows,
            })
        );
        assert_eq!(layout.slice_proof(0), None);

        // Schema hash is deterministic and sensitive to version changes.
        assert_ne!(layout.schema_hash.0, ContentId([0u8; 32]));
        let result = with alloc = alloc { check_blaze_record_layout(&input) };
        let layout_again = match result {
            Ok(l) => l,
            Err(err) => panic!("repeat check failed: {err}"),
        };
        let layout_again = crate::zir::Guarded::new(layout_again, alloc);
        assert_eq!(layout.schema_hash, layout_again.schema_hash);

        let v2_input = RecordLayoutInput { version: 2, ..input };
        let result = with alloc = alloc { check_blaze_record_layout(&v2_input) };
        let v2_layout = match result {
            Ok(l) => l,
            Err(err) => panic!("v2 check failed: {err}"),
        };
        let v2_layout = crate::zir::Guarded::new(v2_layout, alloc);
        assert_ne!(layout.schema_hash, v2_layout.schema_hash);
    }

    #[test]
    fn rejects_usize_isize_pointers_and_capabilities() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. usize rejected
        let usize_fields = [RecordFieldInput::new("len", RecordFieldKind::PlatformInt { signed: false })];
        let input = RecordLayoutInput {
            name: "BadUsize",
            magic: *b"BADUSIZE",
            version: 1,
            require_natural_alignment: true,
            fields: &usize_fields,
        };
        assert_eq!(
            with alloc = alloc { check_blaze_record_layout(&input) }.map(|layout| layout.drop_with(alloc)),
            Err(RecordLayoutError::PlatformDependentInt { field_index: 0, signed: false })
        );

        // 2. isize rejected
        let isize_fields = [
            RecordFieldInput::new("head", RecordFieldKind::U64),
            RecordFieldInput::new("delta", RecordFieldKind::PlatformInt { signed: true }),
        ];
        let input = RecordLayoutInput { fields: &isize_fields, ..input };
        assert_eq!(
            with alloc = alloc { check_blaze_record_layout(&input) }.map(|layout| layout.drop_with(alloc)),
            Err(RecordLayoutError::PlatformDependentInt { field_index: 1, signed: true })
        );

        // 3. Raw pointers, references, and fn pointers rejected
        for kind in [
            PointerKind::SharedRef,
            PointerKind::MutRef,
            PointerKind::ConstPtr,
            PointerKind::MutPtr,
            PointerKind::FnPtr,
        ] {
            let ptr_fields = [RecordFieldInput::new("p", RecordFieldKind::Pointer { kind })];
            let ptr_input = RecordLayoutInput { fields: &ptr_fields, ..input };
            assert_eq!(
                with alloc = alloc { check_blaze_record_layout(&ptr_input) }.map(|layout| layout.drop_with(alloc)),
                Err(RecordLayoutError::PointerField { field_index: 0, kind })
            );
        }

        // 4. #[blaze::capability] rejected
        let cap_fields = [RecordFieldInput::new("fs", RecordFieldKind::Capability { item: ItemKey(77) })];
        let cap_input = RecordLayoutInput { fields: &cap_fields, ..input };
        assert_eq!(
            with alloc = alloc { check_blaze_record_layout(&cap_input) }.map(|layout| layout.drop_with(alloc)),
            Err(RecordLayoutError::CapabilityField { field_index: 0, item: ItemKey(77) })
        );
    }

    #[test]
    fn rejects_padding_holes_trailing_padding_and_unaligned_slices() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Implicit interior padding hole: u8 (56..57) followed by u64 (needs align 8 -> 64).
        let hole_fields = [
            RecordFieldInput::new("tag", RecordFieldKind::U8),
            RecordFieldInput::new("id", RecordFieldKind::U64),
        ];
        let input = RecordLayoutInput {
            name: "HoleRec",
            magic: *b"HOLEREC1",
            version: 1,
            require_natural_alignment: true,
            fields: &hole_fields,
        };
        assert_eq!(
            with alloc = alloc { check_blaze_record_layout(&input) }.map(|layout| layout.drop_with(alloc)),
            Err(RecordLayoutError::PaddingHole {
                field_index: 1,
                prev_end: 57,
                next_offset: 64,
                hole_bytes: 7,
            })
        );

        // 2. Trailing padding trap: u64 (56..64) followed by u8 (64..65), header_align=8 -> 7-byte tail hole.
        let tail_fields = [
            RecordFieldInput::new("id", RecordFieldKind::U64),
            RecordFieldInput::new("tag", RecordFieldKind::U8),
        ];
        let tail_input = RecordLayoutInput { fields: &tail_fields, ..input };
        assert_eq!(
            with alloc = alloc { check_blaze_record_layout(&tail_input) }.map(|layout| layout.drop_with(alloc)),
            Err(RecordLayoutError::TrailingPadding {
                fields_end: 65,
                aligned_stride: 72,
                hole_bytes: 7,
            })
        );

        // 3. Explicit padding `[u8; 7]` closes the trailing padding trap cleanly.
        let closed_fields = [
            RecordFieldInput::new("id", RecordFieldKind::U64),
            RecordFieldInput::new("tag", RecordFieldKind::U8),
            RecordFieldInput::new("_pad", RecordFieldKind::ByteArray { len: 7 }),
        ];
        let closed_input = RecordLayoutInput { fields: &closed_fields, ..input };
        let result = with alloc = alloc { check_blaze_record_layout(&closed_input) };
        let closed = match result {
            Ok(l) => l,
            Err(err) => panic!("explicit padding should succeed, got: {err}"),
        };
        let closed = crate::zir::Guarded::new(closed, alloc);
        assert_eq!(closed.header_stride, 72);

        // 4. Unaligned slice: row_size not a multiple of row_align (tail padding trap inside row).
        let bad_slice_fields = [RecordFieldInput::new(
            "rows",
            RecordFieldKind::Rows {
                row_size: 12,
                row_align: 8,
                row_schema: SchemaHash::of_name("BadRow"),
            },
        )];
        let bad_slice_input = RecordLayoutInput { fields: &bad_slice_fields, ..input };
        assert!(matches!(
            with alloc = alloc { check_blaze_record_layout(&bad_slice_input) }.map(|layout| layout.drop_with(alloc)),
            Err(RecordLayoutError::UnalignedSlice { field_index: 0, row_size: 12, row_align: 8, .. })
        ));

        // 5. Non-power-of-two slice alignment rejected.
        let bad_align_fields = [RecordFieldInput::new(
            "rows",
            RecordFieldKind::SortedRows {
                row_size: 6,
                row_align: 3,
                row_schema: SchemaHash::of_name("BadAlignRow"),
            },
        )];
        let bad_align_input = RecordLayoutInput { fields: &bad_align_fields, ..input };
        assert!(matches!(
            with alloc = alloc { check_blaze_record_layout(&bad_align_input) }.map(|layout| layout.drop_with(alloc)),
            Err(RecordLayoutError::UnalignedSlice { field_index: 0, row_size: 6, row_align: 3, .. })
        ));
    }

    #[test]
    fn world_adt_check_accepts_valid_pod_and_rejects_usize_ptrs_padding_and_capabilities() {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let u32_ = fx.u32();
        let u64_ = fx.ty(PNode::Uint(UintTy::U64));
        let usize_ = fx.usize();
        let ptr_u8 = fx.ty(PNode::Ptr(Mutbl::Not, u8_));
        let pad8 = fx.array(u8_, 8);

        // Nested valid POD struct: { a: u32, b: u32 } -> size 8, align 4, zero padding.
        let nested_ok = fx.strukt("NestedPod", 0, &[("a", u32_), ("b", u32_)]);
        let nested_ok_ty = fx.adt(nested_ok, &[]);

        // Capability struct marked #[blaze::capability].
        let cap = fx.strukt("FsCap", 0, &[("fd", u32_)]);
        fx.set_attrs(cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let cap_ty = fx.adt(cap, &[]);

        let good_rec = fx.strukt(
            "GoodRecord",
            0,
            &[("id", u64_), ("nested", nested_ok_ty), ("hash_prefix", pad8)],
        );
        let bad_usize = fx.strukt("BadUsizeRec", 0, &[("n", usize_)]);
        let bad_ptr = fx.strukt("BadPtrRec", 0, &[("p", ptr_u8)]);
        let bad_hole = fx.strukt("BadHoleRec", 0, &[("tag", u8_), ("id", u64_)]);
        let bad_cap = fx.strukt("BadCapRec", 0, &[("id", u64_), ("fs", cap_ty)]);
        let (bad_enum, _) = fx.enum_("BadEnumRec", 0, &[("A", &[]), ("B", &[u32_])]);
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();

        // Valid ADT produces exact offsets (56, 64, 72) and stride 80.
        let result = with alloc = alloc { check_adt_blaze_record_layout(&fx, good_rec, *b"BZGOOD01", 1, true) };
        let ok_res = match result {
            Ok(Ok(layout)) => layout,
            other => panic!("expected valid ADT layout, got: {other:?}"),
        };
        let ok_res = crate::zir::Guarded::new(ok_res, alloc);
        assert_eq!(ok_res.field_offset(0), Some(56));
        assert_eq!(ok_res.field_offset(1), Some(64));
        assert_eq!(ok_res.field_offset(2), Some(72));
        assert_eq!(ok_res.header_stride, 80);

        // Invalid ADTs rejected with exact typed errors.
        assert_eq!(
            with alloc = alloc { check_adt_blaze_record_layout(&fx, bad_usize, *b"BZBAD001", 1, true) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::PlatformDependentInt { field_index: 0, signed: false }))
        );
        assert_eq!(
            with alloc = alloc { check_adt_blaze_record_layout(&fx, bad_ptr, *b"BZBAD002", 1, true) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::PointerField { field_index: 0, kind: PointerKind::ConstPtr }))
        );
        assert_eq!(
            with alloc = alloc { check_adt_blaze_record_layout(&fx, bad_hole, *b"BZBAD003", 1, true) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::PaddingHole {
                field_index: 1,
                prev_end: 57,
                next_offset: 64,
                hole_bytes: 7,
            }))
        );
        assert_eq!(
            with alloc = alloc { check_adt_blaze_record_layout(&fx, bad_cap, *b"BZBAD004", 1, true) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::CapabilityField { field_index: 1, item: cap }))
        );
        assert!(matches!(
            with alloc = alloc { check_adt_blaze_record_layout(&fx, bad_enum, *b"BZBAD005", 1, true) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::NotConcreteStruct { adt, .. })) if adt == bad_enum
        ));
    }

    #[test]
    fn repr_wire_v1_validates_zero_padding_fixed_le_fields_no_ptrs_caps_and_schema_hash() {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let u32_ = fx.u32();
        let u64_ = fx.ty(PNode::Uint(UintTy::U64));
        let u128_ = fx.ty(PNode::Uint(UintTy::U128));
        let usize_ = fx.usize();
        let ptr_u8 = fx.ty(PNode::Ptr(Mutbl::Not, u8_));

        let cap = fx.strukt("NetCap", 0, &[("sock", u32_)]);
        fx.set_attrs(cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let cap_ty = fx.adt(cap, &[]);

        // Clean `#[repr(wire(v1))]` structs starting at offset 0 (including 16-byte aligned u128!).
        let wire_ok = fx.strukt("WirePacket", 0, &[("id", u64_), ("flags", u32_), ("count", u32_)]);
        let wire_u128 = fx.strukt("Wire128", 0, &[("trace_id", u128_), ("ts", u64_), ("seq", u64_)]);
        let wire_hole = fx.strukt("WireHole", 0, &[("tag", u8_), ("id", u64_)]);
        let wire_tail = fx.strukt("WireTail", 0, &[("id", u64_), ("tag", u8_)]);
        let wire_usize = fx.strukt("WireUsize", 0, &[("n", usize_)]);
        let wire_ptr = fx.strukt("WirePtr", 0, &[("p", ptr_u8)]);
        let wire_cap = fx.strukt("WireCap", 0, &[("id", u64_), ("net", cap_ty)]);
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();

        // 1. Valid `#[repr(wire(v1))]` starts at offset 0 with deterministic BLAKE3 SchemaHash.
        let result = with alloc = alloc { super::check_adt_wire_layout(&fx, wire_ok, 1) };
        let v1_a = match result {
            Ok(Ok(l)) => l,
            other => panic!("expected valid wire(v1) layout, got: {other:?}"),
        };
        let v1_a = crate::zir::Guarded::new(v1_a, alloc);
        let result = with alloc = alloc { super::check_adt_wire_layout(&fx, wire_ok, 1) };
        let v1_b = match result {
            Ok(Ok(l)) => l,
            other => panic!("expected repeat valid wire(v1) layout, got: {other:?}"),
        };
        let v1_b = crate::zir::Guarded::new(v1_b, alloc);
        assert_eq!(v1_a.fields_start, 0);
        assert_eq!(v1_a.field_offset(0), Some(0));
        assert_eq!(v1_a.field_offset(1), Some(8));
        assert_eq!(v1_a.field_offset(2), Some(12));
        assert_eq!(v1_a.header_stride, 16);
        assert_eq!(v1_a.header_align, 8);
        assert_eq!(v1_a.schema_hash, v1_b.schema_hash);
        assert_ne!(v1_a.schema_hash.0, ContentId([0u8; 32]));

        // Version bump changes SchemaHash deterministically.
        let result = with alloc = alloc { super::check_adt_wire_layout(&fx, wire_ok, 2) };
        let v2 = match result {
            Ok(Ok(l)) => l,
            other => panic!("expected valid wire(v2) layout, got: {other:?}"),
        };
        let v2 = crate::zir::Guarded::new(v2, alloc);
        assert_ne!(v1_a.schema_hash, v2.schema_hash);

        // 16-byte aligned u128 at offset 0 succeeds without preamble misalignment.
        let result = with alloc = alloc { super::check_adt_wire_layout(&fx, wire_u128, 1) };
        let w128 = match result {
            Ok(Ok(l)) => l,
            other => panic!("expected valid 128-bit wire(v1) layout, got: {other:?}"),
        };
        let w128 = crate::zir::Guarded::new(w128, alloc);
        assert_eq!(w128.field_offset(0), Some(0));
        assert_eq!(w128.field_offset(1), Some(16));
        assert_eq!(w128.field_offset(2), Some(24));
        assert_eq!(w128.header_stride, 32);
        assert_eq!(w128.header_align, 16);

        // 2. Rejects interior hole, trailing padding, usize, pointer, capability, and v0.
        assert_eq!(
            with alloc = alloc { super::check_adt_wire_layout(&fx, wire_hole, 1) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::PaddingHole {
                field_index: 1,
                prev_end: 1,
                next_offset: 8,
                hole_bytes: 7,
            }))
        );
        assert_eq!(
            with alloc = alloc { super::check_adt_wire_layout(&fx, wire_tail, 1) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::TrailingPadding {
                fields_end: 9,
                aligned_stride: 16,
                hole_bytes: 7,
            }))
        );
        assert_eq!(
            with alloc = alloc { super::check_adt_wire_layout(&fx, wire_usize, 1) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::PlatformDependentInt { field_index: 0, signed: false }))
        );
        assert_eq!(
            with alloc = alloc { super::check_adt_wire_layout(&fx, wire_ptr, 1) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::PointerField { field_index: 0, kind: PointerKind::ConstPtr }))
        );
        assert_eq!(
            with alloc = alloc { super::check_adt_wire_layout(&fx, wire_cap, 1) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::CapabilityField { field_index: 1, item: cap }))
        );
        assert!(matches!(
            with alloc = alloc { super::check_adt_wire_layout(&fx, wire_ok, 0) }
                .map(|verdict| verdict.map(|layout| layout.drop_with(alloc))),
            Ok(Err(RecordLayoutError::NotConcreteStruct { adt, .. })) if adt == wire_ok
        ));
    }
}
