//! Little-endian record primitives. [`FieldSpec`] describes header slots and payloads.
//! [`verify_preamble`] checks the fixed header before full or segment field validation.
//! [`compute_schema_hash`] hashes the layout under [`crate::SCHEMA_DOMAIN`].
//!
//! # Wire layout (100% deterministic little-endian, zero uninitialized padding)
//!
//! ```text
//! [0..8]    magic:       [u8; 8]
//! [8..12]   version:     u32 (LE)
//! [12..16]  flags:       u32 (LE)  (bit 0: FLAG_HAS_DIGEST; all other bits must be 0)
//! [16..24]  total_len:   u64 (LE)  (exact byte length of the full record including optional digest)
//! [24..56]  schema_hash: [u8; 32]  (BLAKE3 under crate::SCHEMA_DOMAIN)
//! [56..HEADER_LEN]
//!           header field slots in declaration order:
//!             - scalars (`u8`, `u16`, `u32`, `u64`, `u128`, `i8`..`i128`, `[u8; N]`): fixed LE bytes
//!             - trailing sections (`Bytes`, `Str`, `Rows<R>`, `SortedRows<R>`): 16-byte `(offset: u64, count: u64)` LE descriptor
//! [HEADER_LEN..payload_end]
//!           trailing section payloads in declaration order, each zero-padded to its alignment
//! [payload_end..total_len]
//!           optional 32-byte BLAKE3 content digest over `bytes[..payload_end]` under `DIGEST_DOMAIN`
//! ```
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use core::fmt;
use core::marker::PhantomData;

pub use blaze_ids::ContentId;
pub use blaze_own::{Alloc, cap::Vec as ByteVec};

use crate::{Part, SchemaHash, schema, schema_of};

/// Fixed byte length of the record preamble (`magic + version + flags + total_len + schema_hash`).
pub const PREAMBLE_LEN: usize = 8 + 4 + 4 + 8 + 32;

/// Fixed byte length of one trailing slice descriptor (`offset: u64`, `count: u64`).
pub const DESCRIPTOR_LEN: usize = 16;

/// Byte length of the optional trailing BLAKE3 content digest.
pub const DIGEST_LEN: usize = 32;

/// Header flag bit 0: a 32-byte BLAKE3 content digest is appended after the payload.
pub const FLAG_HAS_DIGEST: u32 = 1 << 0;

/// Bitmask of all recognized header flag bits; [`verify_preamble`] rejects any other bit.
pub const KNOWN_FLAGS_MASK: u32 = FLAG_HAS_DIGEST;

/// BLAKE3 key-derivation domain for optional record content digests.
pub const DIGEST_DOMAIN: &str = "blaze v2 derive-record digest 1";

/// Maximum number of fields supported by record compile-time schema hashing.
pub const MAX_RECORD_FIELDS: usize = 64;

const MAX_SCHEMA_PARTS: usize = 4 + 3 * MAX_RECORD_FIELDS;

/// Typed error returned by record encoding and opening operations (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeriveRecordError {
    /// Buffer shorter than required header or digest trailer.
    Truncated { needed: usize, actual: usize },
    /// Magic bytes did not match the record's `MAGIC`.
    BadMagic { expected: [u8; 8], found: [u8; 8] },
    /// Wire format version did not match the record's `VERSION`.
    BadVersion { expected: u32, found: u32 },
    /// Header flags contained unrecognized bits.
    UnknownFlags { flags: u32 },
    /// Header `total_len` did not match the input buffer length.
    LengthMismatch { declared: u64, actual: u64 },
    /// Header `schema_hash` did not match `SCHEMA_HASH`.
    SchemaMismatch { expected: SchemaHash, found: SchemaHash },
    /// The caller required a content digest trailer, but `FLAG_HAS_DIGEST` was unset.
    MissingDigest,
    /// Trailing BLAKE3 content digest did not match the record body bytes.
    DigestMismatch { expected: ContentId, computed: ContentId },
    /// A trailing slice descriptor pointed outside the record body or overflowed `usize`.
    InvalidRange { field: &'static str, offset: u64, len: u64 },
    /// A trailing row slice offset was not aligned to `RowTy::ALIGN`.
    MisalignedSlice { field: &'static str, offset: usize, align: usize },
    /// A trailing slice offset was not contiguous with the preceding section.
    NonCanonicalOffset { field: &'static str, expected: usize, found: usize },
    /// Alignment padding bytes between sections contained a non-zero byte.
    NonZeroPadding { at: usize },
    /// Unaccounted trailing bytes appeared after the final section.
    TrailingBytes { expected_end: usize, actual_end: usize },
    /// A `Str` section contained invalid UTF-8 bytes.
    InvalidUtf8 { field: &'static str, valid_up_to: usize },
    /// A `SortedRows` section was not in non-decreasing ascending key order.
    UnsortedRows { field: &'static str, index: usize },
    /// A `PodRow` type declared an invalid `WIRE_SIZE` or `ALIGN`.
    InvalidRowLayout { field: &'static str, wire_size: usize, align: usize },
    /// A row encoder did not emit exactly `WIRE_SIZE` bytes.
    RowEncodeLengthMismatch { field: &'static str, expected: usize, actual: usize },
    /// Offset or length arithmetic overflowed `usize` / `u64`.
    LengthOverflow { field: &'static str },
    /// The caller's allocator refused memory during encoding.
    AllocFailed(blaze_own::AllocFailure),
}

impl fmt::Display for DeriveRecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DeriveRecordError::Truncated { needed, actual } => {
                write!(f, "record truncated: needed at least {needed} bytes, found {actual}")
            }
            DeriveRecordError::BadMagic { expected, found } => {
                write!(f, "record magic mismatch: expected {expected:02x?}, found {found:02x?}")
            }
            DeriveRecordError::BadVersion { expected, found } => {
                write!(f, "record version mismatch: expected {expected}, found {found}")
            }
            DeriveRecordError::UnknownFlags { flags } => {
                write!(f, "record has unrecognized header flags {flags:#010x}")
            }
            DeriveRecordError::LengthMismatch { declared, actual } => {
                write!(f, "record length mismatch: header declared {declared} bytes, buffer has {actual}")
            }
            DeriveRecordError::SchemaMismatch { expected, found } => {
                write!(f, "record schema mismatch: expected {}, found {}", expected.0, found.0)
            }
            DeriveRecordError::MissingDigest => {
                write!(f, "record does not carry a BLAKE3 content digest trailer")
            }
            DeriveRecordError::DigestMismatch { expected, computed } => {
                write!(f, "record content digest mismatch: expected {expected}, computed {computed}")
            }
            DeriveRecordError::InvalidRange { field, offset, len } => {
                write!(f, "record field `{field}` range (offset={offset}, len={len}) is out of bounds")
            }
            DeriveRecordError::MisalignedSlice { field, offset, align } => {
                write!(f, "record field `{field}` offset {offset} is not aligned to {align} bytes")
            }
            DeriveRecordError::NonCanonicalOffset { field, expected, found } => {
                write!(f, "record field `{field}` offset {found} is not canonical (expected {expected})")
            }
            DeriveRecordError::NonZeroPadding { at } => {
                write!(f, "record alignment padding at byte {at} is non-zero")
            }
            DeriveRecordError::TrailingBytes { expected_end, actual_end } => {
                write!(f, "record has trailing bytes past payload end: expected {expected_end}, found {actual_end}")
            }
            DeriveRecordError::InvalidUtf8 { field, valid_up_to } => {
                write!(f, "record string field `{field}` contains invalid UTF-8 at byte {valid_up_to}")
            }
            DeriveRecordError::UnsortedRows { field, index } => {
                write!(f, "record sorted field `{field}` is out of ascending order at row {index}")
            }
            DeriveRecordError::InvalidRowLayout { field, wire_size, align } => {
                write!(f, "record row field `{field}` has invalid layout (wire_size={wire_size}, align={align})")
            }
            DeriveRecordError::RowEncodeLengthMismatch { field, expected, actual } => {
                write!(f, "record row field `{field}` encoded {actual} bytes instead of {expected}")
            }
            DeriveRecordError::LengthOverflow { field } => {
                write!(f, "record field `{field}` overflowed length or offset bounds")
            }
            DeriveRecordError::AllocFailed(cause) => {
                write!(f, "record encoding failed: {cause}")
            }
        }
    }
}

impl core::error::Error for DeriveRecordError {}

/// Lossless `const fn` widening of `usize` to `u64` with zero `as`-casts.
#[inline]
pub const fn usize_to_u64(n: usize) -> u64 {
    blaze_own::blaze_int::Cast::<usize, u64>::widen(n)
}

/// Compile-time metadata for one field of a record.
#[derive(Clone, Copy, Debug)]
pub struct FieldMeta {
    pub name: &'static str,
    pub slot_size: usize,
    pub schema: SchemaHash,
}

pub(crate) const fn bytes_eq(mut a: &[u8], mut b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    while let ([x, rest_a @ ..], [y, rest_b @ ..]) = (a, b) {
        if *x != *y {
            return false;
        }
        a = rest_a;
        b = rest_b;
    }
    true
}

/// Computes the deterministic BLAKE3 [`SchemaHash`] under [`crate::SCHEMA_DOMAIN`] from a
/// record's name, magic, version, and field table. Returns the zero sentinel for
/// unsupported field counts or unrepresentable header lengths.
pub const fn compute_schema_hash(
    record_name: &str,
    magic: [u8; 8],
    version: u32,
    fields: &[FieldMeta],
) -> SchemaHash {
    if fields.len() > MAX_RECORD_FIELDS {
        return SchemaHash(ContentId([0; 32]));
    }
    let mut parts: [Part<'_>; MAX_SCHEMA_PARTS] = [Part::U64(0); MAX_SCHEMA_PARTS];
    let [tag, name, id, rev, ..] = &mut parts;
    *tag = Part::Str("blaze_record");
    *name = Part::Str(record_name);
    *id = Part::U64(u64::from_le_bytes(magic));
    *rev = Part::U64(blaze_own::blaze_int::Cast::<u32, u64>::widen(version));
    let mut count = 4usize;
    let mut offset = PREAMBLE_LEN;
    let mut rem_fields = fields;
    while let [f, tail_fields @ ..] = rem_fields {
        let (_, tail) = parts.split_at_mut(count);
        if let [p0, p1, p2, ..] = tail {
            *p0 = Part::Str(f.name);
            *p1 = Part::U64(usize_to_u64(offset));
            *p2 = Part::Schema(f.schema);
        }
        count += 3;
        let Some(next) = offset.checked_add(f.slot_size) else {
            return SchemaHash(ContentId([0; 32]));
        };
        offset = next;
        rem_fields = tail_fields;
    }
    let (used, _) = parts.split_at(count);
    schema_of(used)
}

/// Computes the compile-time byte offset of `field_name` inside the fixed record header.
/// An absent field or overflowing offset yields `usize::MAX`.
pub const fn field_offset_by_name(fields: &[FieldMeta], field_name: &str) -> usize {
    let mut offset = PREAMBLE_LEN;
    let mut rem = fields;
    while let [f, tail @ ..] = rem {
        if bytes_eq(f.name.as_bytes(), field_name.as_bytes()) {
            return offset;
        }
        offset = offset.saturating_add(f.slot_size);
        rem = tail;
    }
    usize::MAX
}

/// Reads an `N`-byte array from `bytes[offset..offset + N]`, returning `None` if out of bounds.
#[inline]
pub fn read_le_array<const N: usize>(bytes: &[u8], offset: usize) -> Option<[u8; N]> {
    let end = offset.checked_add(N)?;
    let slice = bytes.get(offset..end)?;
    let mut out = [0u8; N];
    out.copy_from_slice(slice);
    Some(out)
}

/// Reads an `N`-byte array from a verified header offset (infallible fallback to zeros if out of bounds).
#[inline]
fn read_verified_array<const N: usize>(bytes: &[u8], offset: usize) -> [u8; N] {
    read_le_array::<N>(bytes, offset).unwrap_or([0u8; N])
}

#[inline]
pub fn read_le_u8(bytes: &[u8], offset: usize) -> Option<u8> {
    bytes.get(offset).copied()
}

#[inline]
pub fn read_le_u16(bytes: &[u8], offset: usize) -> Option<u16> {
    read_le_array::<2>(bytes, offset).map(u16::from_le_bytes)
}

#[inline]
pub fn read_le_u32(bytes: &[u8], offset: usize) -> Option<u32> {
    read_le_array::<4>(bytes, offset).map(u32::from_le_bytes)
}

#[inline]
pub fn read_le_u64(bytes: &[u8], offset: usize) -> Option<u64> {
    read_le_array::<8>(bytes, offset).map(u64::from_le_bytes)
}

#[inline]
pub fn read_le_u128(bytes: &[u8], offset: usize) -> Option<u128> {
    read_le_array::<16>(bytes, offset).map(u128::from_le_bytes)
}

#[inline]
pub fn read_le_i8(bytes: &[u8], offset: usize) -> Option<i8> {
    read_le_array::<1>(bytes, offset).map(i8::from_le_bytes)
}

#[inline]
pub fn read_le_i16(bytes: &[u8], offset: usize) -> Option<i16> {
    read_le_array::<2>(bytes, offset).map(i16::from_le_bytes)
}

#[inline]
pub fn read_le_i32(bytes: &[u8], offset: usize) -> Option<i32> {
    read_le_array::<4>(bytes, offset).map(i32::from_le_bytes)
}

#[inline]
pub fn read_le_i64(bytes: &[u8], offset: usize) -> Option<i64> {
    read_le_array::<8>(bytes, offset).map(i64::from_le_bytes)
}

#[inline]
pub fn read_le_i128(bytes: &[u8], offset: usize) -> Option<i128> {
    read_le_array::<16>(bytes, offset).map(i128::from_le_bytes)
}

#[inline]
fn extend_checked(
    out: &mut ByteVec<u8>,
    bytes: &[u8],
) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
    out.try_extend_from_slice(bytes).map_err(DeriveRecordError::AllocFailed)
}

#[inline]
fn pad_zeros_to(
    out: &mut ByteVec<u8>,
    record_start: usize,
    target_rel_offset: usize,
    payload_len: usize,
    field: &'static str,
) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
    let current_rel = out
        .len()
        .checked_sub(record_start)
        .ok_or(DeriveRecordError::LengthOverflow { field })?;
    let pad = target_rel_offset
        .checked_sub(current_rel)
        .ok_or(DeriveRecordError::NonCanonicalOffset {
            field,
            expected: target_rel_offset,
            found: current_rel,
        })?;
    let additional = pad.checked_add(payload_len)
        .ok_or(DeriveRecordError::LengthOverflow { field })?;
    // Reserve both parts before publishing any padding.
    out.try_reserve(additional).map_err(DeriveRecordError::AllocFailed)?;
    if pad == 0 {
        return Ok(());
    }
    const ZEROS: [u8; 16] = [0u8; 16];
    let mut rem = pad;
    while rem > 0 {
        let chunk = rem.min(ZEROS.len());
        if let Some(slice) = ZEROS.get(..chunk) {
            extend_checked(out, slice)?;
        }
        rem -= chunk;
    }
    Ok(())
}

#[inline]
fn align_up(value: usize, align: usize, field: &'static str) -> Result<usize, DeriveRecordError> {
    if align <= 1 {
        return Ok(value);
    }
    let rem = value % align;
    if rem == 0 {
        Ok(value)
    } else {
        value.checked_add(align - rem).ok_or(DeriveRecordError::LengthOverflow { field })
    }
}

/// Verified preamble metadata returned by [`verify_preamble`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedPreamble {
    pub payload_end: usize,
    pub flags: u32,
    pub has_digest: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<VerifiedPreamble>() == 16);

/// Writes the 56-byte canonical LE preamble into `out`.
pub fn write_preamble(
    out: &mut ByteVec<u8>,
    magic: [u8; 8],
    version: u32,
    flags: u32,
    total_len: u64,
    schema_hash: SchemaHash,
) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
    out.try_reserve(PREAMBLE_LEN).map_err(DeriveRecordError::AllocFailed)?;
    extend_checked(out, &magic)?;
    extend_checked(out, &version.to_le_bytes())?;
    extend_checked(out, &flags.to_le_bytes())?;
    extend_checked(out, &total_len.to_le_bytes())?;
    extend_checked(out, &schema_hash.0.0)?;
    Ok(())
}

/// Appends the 32-byte BLAKE3 content digest of `out[start..start + body_len]` under [`DIGEST_DOMAIN`].
pub fn append_digest(
    out: &mut ByteVec<u8>,
    start: usize,
    body_len: usize,
) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
    let end = start
        .checked_add(body_len)
        .ok_or(DeriveRecordError::LengthOverflow { field: "digest" })?;
    let body = out
        .as_slice()
        .get(start..end)
        .ok_or(DeriveRecordError::Truncated { needed: end, actual: out.len() })?;
    let digest = ContentId::of(DIGEST_DOMAIN, body);
    extend_checked(out, &digest.0)
}

/// Verifies the fixed 56-byte record preamble in O(1) without touching payload bytes.
pub fn verify_preamble(
    bytes: &[u8],
    expected_magic: [u8; 8],
    expected_version: u32,
    expected_schema: SchemaHash,
    header_len: usize,
) -> Result<VerifiedPreamble, DeriveRecordError> {
    if bytes.len() < header_len || header_len < PREAMBLE_LEN {
        return Err(DeriveRecordError::Truncated { needed: header_len, actual: bytes.len() });
    }
    let found_magic = read_verified_array::<8>(bytes, 0);
    if found_magic != expected_magic {
        return Err(DeriveRecordError::BadMagic { expected: expected_magic, found: found_magic });
    }
    let found_version = u32::from_le_bytes(read_verified_array::<4>(bytes, 8));
    if found_version != expected_version {
        return Err(DeriveRecordError::BadVersion {
            expected: expected_version,
            found: found_version,
        });
    }
    let flags = u32::from_le_bytes(read_verified_array::<4>(bytes, 12));
    if (flags & !KNOWN_FLAGS_MASK) != 0 {
        return Err(DeriveRecordError::UnknownFlags { flags });
    }
    let declared_len = u64::from_le_bytes(read_verified_array::<8>(bytes, 16));
    let actual_len = usize_to_u64(bytes.len());
    if declared_len != actual_len {
        return Err(DeriveRecordError::LengthMismatch { declared: declared_len, actual: actual_len });
    }
    let found_schema = SchemaHash(ContentId(read_verified_array::<32>(bytes, 24)));
    if found_schema != expected_schema {
        return Err(DeriveRecordError::SchemaMismatch {
            expected: expected_schema,
            found: found_schema,
        });
    }
    let has_digest = (flags & FLAG_HAS_DIGEST) != 0;
    let payload_end = if has_digest {
        let end = bytes.len().checked_sub(DIGEST_LEN).ok_or(DeriveRecordError::Truncated {
            needed: header_len.saturating_add(DIGEST_LEN),
            actual: bytes.len(),
        })?;
        if end < header_len {
            return Err(DeriveRecordError::Truncated {
                needed: header_len.saturating_add(DIGEST_LEN),
                actual: bytes.len(),
            });
        }
        end
    } else {
        bytes.len()
    };
    Ok(VerifiedPreamble { payload_end, flags, has_digest })
}

/// Verifies the trailing 32-byte BLAKE3 content digest over `bytes[..payload_end]`.
pub fn verify_digest(bytes: &[u8], payload_end: usize) -> Result<(), DeriveRecordError> {
    let body = bytes
        .get(..payload_end)
        .ok_or(DeriveRecordError::Truncated { needed: payload_end, actual: bytes.len() })?;
    let expected = ContentId(read_le_array::<32>(bytes, payload_end).ok_or(
        DeriveRecordError::Truncated {
            needed: payload_end.saturating_add(DIGEST_LEN),
            actual: bytes.len(),
        },
    )?);
    // The successful read proves this sum fits. No bytes may follow the digest.
    let expected_end = payload_end + DIGEST_LEN;
    if bytes.len() != expected_end {
        return Err(DeriveRecordError::TrailingBytes { expected_end, actual_end: bytes.len() });
    }
    let computed = ContentId::of(DIGEST_DOMAIN, body);
    if computed != expected {
        return Err(DeriveRecordError::DigestMismatch { expected, computed });
    }
    Ok(())
}

/// Reads the header flags from an already-opened record buffer in O(1).
#[inline]
pub fn header_flags(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(read_verified_array::<4>(bytes, 12))
}

/// Reads the trailer in O(1) only if the declared record is complete and the
/// digest fits after the preamble. This does not recompute the digest.
#[inline]
pub fn read_content_digest(bytes: &[u8]) -> Option<ContentId> {
    if bytes.len() < PREAMBLE_LEN + DIGEST_LEN
        || header_flags(bytes) != FLAG_HAS_DIGEST
        || read_le_u64(bytes, 16)? != usize_to_u64(bytes.len())
    {
        return None;
    }
    let start = bytes.len().checked_sub(DIGEST_LEN)?;
    read_le_array::<32>(bytes, start).map(ContentId)
}

/// Marker type for a trailing length-prefixed / offset-indexed raw byte slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bytes;

/// Marker type for a trailing UTF-8 string slice (verified by [`FieldSpec::open_full`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Str;

/// Marker type for a trailing contiguous POD row slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rows<R: PodRow>(PhantomData<fn() -> R>);

/// Marker type for a trailing ascending-sorted POD row slice (verified by [`FieldSpec::open_full`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SortedRows<R: SortedPodRow>(PhantomData<fn() -> R>);

/// Zero-copy string accessor for [`Str`] fields.
///
/// - When opened via [`FieldSpec::open_full`], UTF-8 was verified once at the boundary (`StrField::Verified`) and
///   [`StrField::as_str`] returns `Ok(s)` in O(1) with zero scanning (Rule 74).
/// - When opened via [`FieldSpec::open_segment_o1`], construction is strictly O(1) without touching
///   payload bytes (`StrField::Segment`), [`StrField::as_bytes`] is O(1), and [`StrField::as_str`]
///   checks UTF-8 safely on demand without `unsafe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrField<'b> {
    Verified(&'b str),
    Segment { field: &'static str, bytes: &'b [u8] },
}

impl<'b> StrField<'b> {
    /// Returns the UTF-8 string slice (O(1) when opened via [`FieldSpec::open_full`]).
    #[inline]
    pub fn as_str(&self) -> Result<&'b str, DeriveRecordError> {
        match *self {
            StrField::Verified(text) => Ok(text),
            StrField::Segment { field, bytes } => core::str::from_utf8(bytes).map_err(|err| {
                DeriveRecordError::InvalidUtf8 { field, valid_up_to: err.valid_up_to() }
            }),
        }
    }

    /// Returns the raw underlying UTF-8 bytes in O(1).
    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        match *self {
            StrField::Verified(text) => text.as_bytes(),
            StrField::Segment { bytes, .. } => bytes,
        }
    }

    /// Byte length of the string in O(1).
    #[inline]
    pub const fn len(&self) -> usize {
        self.as_bytes().len()
    }

    /// Whether the string is empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.as_bytes().is_empty()
    }

    /// `true` when UTF-8 was already verified during full validation.
    #[inline]
    pub const fn is_verified(&self) -> bool {
        matches!(*self, StrField::Verified(_))
    }
}

/// Fixed-width canonical little-endian POD row stored inside [`Rows`] or [`SortedRows`].
pub trait PodRow: Copy + Sized + 'static {
    /// Exact encoded byte width of one row (non-zero, multiple of [`Self::ALIGN`]).
    const WIRE_SIZE: usize;
    /// Required power-of-two byte alignment within the record buffer (`>= 1`).
    const ALIGN: usize;
    /// Deterministic BLAKE3 [`SchemaHash`] of this row type.
    const SCHEMA: SchemaHash;
    /// Set to `true` if any full-width bit pattern can fail to decode or needs validation.
    /// All-bit-patterns-valid rows keep O(1) slice validation and size hints.
    const NEEDS_ROW_VALIDATION: bool = false;

    /// Encodes `self` into `out` in canonical little-endian order (must append `Self::WIRE_SIZE` bytes).
    fn encode_row(
        &self,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_>;

    /// Deterministically decodes one row from `bytes` (which has length `Self::WIRE_SIZE`).
    fn decode_row(bytes: &[u8]) -> Option<Self>;

    /// Optional per-row invariant check executed once during full validation when [`Self::NEEDS_ROW_VALIDATION`] is `true`.
    fn validate_row(bytes: &[u8]) -> Result<(), DeriveRecordError> {
        Self::decode_row(bytes).map(|_| ()).ok_or(DeriveRecordError::InvalidRowLayout {
            field: "rows", wire_size: Self::WIRE_SIZE, align: Self::ALIGN,
        })
    }
}

/// A [`PodRow`] with a canonical total order for [`SortedRows`].
pub trait SortedPodRow: PodRow {
    /// Ordering key checked in non-decreasing ascending order during full validation.
    type Key: Ord;

    /// Extracts the ordering key from a decoded row.
    fn sort_key(&self) -> Self::Key;

    /// Extracts the ordering key directly from raw wire bytes (`bytes.len() == Self::WIRE_SIZE`).
    fn key_from_wire(bytes: &[u8]) -> Option<Self::Key> {
        Self::decode_row(bytes).map(|row| row.sort_key())
    }
}

/// Zero-copy, bounds-checked view over a contiguous slice of [`PodRow`] elements inside a record.
pub struct RowSlice<'b, R: PodRow> {
    // Every constructor checks a nonzero wire size and an exact whole-row extent.
    bytes: &'b [u8],
    marker: PhantomData<fn() -> R>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RowSlice<'static, u32>>() == 16);

impl<'b, R: PodRow> Clone for RowSlice<'b, R> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<'b, R: PodRow> Copy for RowSlice<'b, R> {}

impl<'b, R: PodRow> PartialEq for RowSlice<'b, R> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl<'b, R: PodRow> Eq for RowSlice<'b, R> {}

impl<'b, R: PodRow> fmt::Debug for RowSlice<'b, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RowSlice")
            .field("count", &self.len())
            .field("wire_size", &R::WIRE_SIZE)
            .finish()
    }
}

impl<'b, R: PodRow> RowSlice<'b, R> {
    /// Checks that the entire buffer consists of exactly `count` valid rows.
    pub fn new(bytes: &'b [u8], count: usize) -> Result<Self, DeriveRecordError> {
        let rows = Self::extent(bytes, count)?;
        validate_rows_if_needed::<R>(bytes)?;
        Ok(rows)
    }

    fn extent(bytes: &'b [u8], count: usize) -> Result<Self, DeriveRecordError> {
        let field = "rows";
        check_row_layout(field, R::WIRE_SIZE, R::ALIGN)?;
        if count.checked_mul(R::WIRE_SIZE) != Some(bytes.len()) {
            return Err(DeriveRecordError::InvalidRange {
                field, offset: 0, len: usize_to_u64(count),
            });
        }
        Ok(RowSlice { bytes, marker: PhantomData })
    }

    /// Number of rows in O(1).
    #[inline]
    pub const fn len(&self) -> usize {
        self.bytes.len() / R::WIRE_SIZE
    }

    /// Whether the row slice is empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Raw contiguous wire bytes of all rows in O(1).
    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.bytes
    }

    /// Returns the raw wire bytes of row `index` in O(1), or `None` if out of bounds.
    #[inline]
    pub fn row_bytes(&self, index: usize) -> Option<&'b [u8]> {
        let start = index.checked_mul(R::WIRE_SIZE)?;
        let end = start.checked_add(R::WIRE_SIZE)?;
        self.bytes.get(start..end)
    }

    /// Decodes row `index` in O(1), or returns `None` if out of bounds.
    #[inline]
    pub fn get(&self, index: usize) -> Option<R> {
        let raw = self.row_bytes(index)?;
        R::decode_row(raw)
    }

    /// Iterates up to the first undecodable row without allocating.
    #[inline]
    pub const fn iter(&self) -> RowIter<'b, R> {
        RowIter { rows: *self }
    }
}

/// Zero-allocation iterator over [`RowSlice`] or [`SortedRowSlice`].
pub struct RowIter<'b, R: PodRow> {
    rows: RowSlice<'b, R>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RowIter<'static, u32>>() == 16);

impl<'b, R: PodRow> Clone for RowIter<'b, R> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<'b, R: PodRow> Copy for RowIter<'b, R> {}

impl<'b, R: PodRow> Iterator for RowIter<'b, R> {
    type Item = R;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let bytes = core::mem::take(&mut self.rows.bytes);
        let raw = bytes.get(..R::WIRE_SIZE)?;
        let rest = bytes.get(R::WIRE_SIZE..)?;
        let row = R::decode_row(raw)?;
        self.rows.bytes = rest;
        Some(row)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        // Segment opens skip validation. Count only what next() can yield.
        let rem = if R::NEEDS_ROW_VALIDATION {
            self.rows.bytes.chunks_exact(R::WIRE_SIZE)
                .position(|raw| R::decode_row(raw).is_none())
                .unwrap_or(self.rows.len())
        } else {
            self.rows.len()
        };
        (rem, Some(rem))
    }
}

impl<'b, R: PodRow> ExactSizeIterator for RowIter<'b, R> {}

impl<'b, R: PodRow> IntoIterator for RowSlice<'b, R> {
    type Item = R;
    type IntoIter = RowIter<'b, R>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Zero-copy view over a sorted [`SortedPodRow`] slice supporting O(log N) key lookup.
pub struct SortedRowSlice<'b, R: SortedPodRow> {
    rows: RowSlice<'b, R>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SortedRowSlice<'static, u32>>() == 16);

impl<'b, R: SortedPodRow> Clone for SortedRowSlice<'b, R> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<'b, R: SortedPodRow> Copy for SortedRowSlice<'b, R> {}

impl<'b, R: SortedPodRow> PartialEq for SortedRowSlice<'b, R> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.rows == other.rows
    }
}

impl<'b, R: SortedPodRow> Eq for SortedRowSlice<'b, R> {}

impl<'b, R: SortedPodRow> fmt::Debug for SortedRowSlice<'b, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SortedRowSlice")
            .field("count", &self.len())
            .field("wire_size", &R::WIRE_SIZE)
            .finish()
    }
}

impl<'b, R: SortedPodRow> SortedRowSlice<'b, R> {
    /// Checks the row extent, row invariants and non-decreasing key order.
    pub fn new(bytes: &'b [u8], count: usize) -> Result<Self, DeriveRecordError> {
        Self::check_order("rows", RowSlice::extent(bytes, count)?)
    }

    fn check_order(field: &'static str, rows: RowSlice<'b, R>) -> Result<Self, DeriveRecordError> {
        let mut prev_key: Option<R::Key> = None;
        for (index, raw) in rows.bytes.chunks_exact(R::WIRE_SIZE).enumerate() {
            if R::NEEDS_ROW_VALIDATION {
                R::validate_row(raw)?;
            }
            let key = R::key_from_wire(raw).ok_or(DeriveRecordError::InvalidRowLayout {
                field, wire_size: R::WIRE_SIZE, align: R::ALIGN,
            })?;
            if let Some(ref prev) = prev_key {
                if *prev > key {
                    return Err(DeriveRecordError::UnsortedRows { field, index });
                }
            }
            prev_key = Some(key);
        }
        Ok(SortedRowSlice { rows })
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.rows.len()
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.rows.as_bytes()
    }

    #[inline]
    pub const fn as_rows(&self) -> RowSlice<'b, R> {
        self.rows
    }

    #[inline]
    pub fn row_bytes(&self, index: usize) -> Option<&'b [u8]> {
        self.rows.row_bytes(index)
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<R> {
        self.rows.get(index)
    }

    #[inline]
    pub const fn iter(&self) -> RowIter<'b, R> {
        self.rows.iter()
    }

    /// O(log N) binary search by canonical [`SortedPodRow::Key`] with zero heap allocation.
    pub fn binary_search_by_key(&self, target: &R::Key) -> Result<usize, usize> {
        let mut lo = 0usize;
        let mut hi = self.rows.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let Some(raw) = self.rows.row_bytes(mid) else {
                return Err(lo);
            };
            let Some(key) = R::key_from_wire(raw) else {
                return Err(lo);
            };
            match key.cmp(target) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Ok(mid),
            }
        }
        Err(lo)
    }

    /// Finds and decodes a row matching `target` in O(log N).
    #[inline]
    pub fn find(&self, target: &R::Key) -> Option<R> {
        let idx = self.binary_search_by_key(target).ok()?;
        self.rows.get(idx)
    }
}

impl<'b, R: SortedPodRow> IntoIterator for SortedRowSlice<'b, R> {
    type Item = R;
    type IntoIter = RowIter<'b, R>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Planned payload placement returned by [`FieldSpec::plan_encode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncodePlan {
    pub offset: usize,
    pub count: usize,
}

/// Unified compile-time field specification implemented for fixed-width LE scalars
/// (`u8`, `u16`, `u32`, `u64`, `u128`, `i8`..`i128`, `[u8; N]`) and trailing slice sections
/// (`Bytes`, `Str`, `Rows<R>`, `SortedRows<R>`).
pub trait FieldSpec {
    /// Field type stored on the owned/borrowed input builder struct.
    type Input<'a>;
    /// Field state in a borrowed view (`()` for scalars; zero-copy slices for trailing sections).
    type ViewField<'b>: Copy + PartialEq + Eq;
    /// Return type of a field getter.
    type GetterOut<'b>;

    /// Exact byte width of this field's fixed slot in the record header.
    const HEADER_SLOT_SIZE: usize;
    /// Deterministic BLAKE3 schema hash of this field's type.
    const SCHEMA: SchemaHash;

    /// Computes trailing payload offset and advances `payload_cursor`.
    fn plan_encode(
        field: &'static str,
        input: &Self::Input<'_>,
        payload_cursor: &mut usize,
    ) -> Result<EncodePlan, DeriveRecordError>;

    /// Writes this field's fixed header slot (scalar LE bytes or 16-byte descriptor).
    fn write_header_slot(
        field: &'static str,
        input: &Self::Input<'_>,
        plan: EncodePlan,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_>;

    /// Writes any trailing payload bytes (with canonical zero alignment padding).
    fn write_payload(
        field: &'static str,
        input: &Self::Input<'_>,
        plan: EncodePlan,
        record_start: usize,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_>;

    /// Checks the field and advances the header and payload cursors.
    fn open_full<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        payload_cursor: &mut usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError>;

    /// Checks the header in O(1) for a previously verified segment.
    fn open_segment_o1<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        header_len: usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError>;

    /// Reads a field from its slot in O(1).
    fn get_field<'b>(
        bytes: &'b [u8],
        header_offset: usize,
        slot: Self::ViewField<'b>,
    ) -> Self::GetterOut<'b>;
}

/// Canonical fixed-width little-endian scalar helper trait.
pub trait RecordScalar: Copy + Sized + 'static {
    type Bytes: AsRef<[u8]>;
    const WIRE_SIZE: usize = core::mem::size_of::<Self::Bytes>();
    const SCHEMA: SchemaHash;

    fn le_bytes(self) -> Self::Bytes;
    fn decode_le(bytes: &[u8], offset: usize) -> Self;

    #[inline]
    fn encode_le(&self, out: &mut ByteVec<u8>) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        extend_checked(out, self.le_bytes().as_ref())
    }
}

impl<T: RecordScalar> FieldSpec for T {
    type Input<'a> = T;
    type ViewField<'b> = ();
    type GetterOut<'b> = T;

    const HEADER_SLOT_SIZE: usize = T::WIRE_SIZE;
    const SCHEMA: SchemaHash = <T as RecordScalar>::SCHEMA;

    #[inline]
    fn plan_encode(
        _field: &'static str,
        _input: &Self::Input<'_>,
        _payload_cursor: &mut usize,
    ) -> Result<EncodePlan, DeriveRecordError> {
        Ok(EncodePlan { offset: 0, count: 0 })
    }

    #[inline]
    fn write_header_slot(
        _field: &'static str,
        input: &Self::Input<'_>,
        _plan: EncodePlan,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        input.encode_le(out)
    }

    #[inline]
    fn write_payload(
        _field: &'static str,
        _input: &Self::Input<'_>,
        _plan: EncodePlan,
        _record_start: usize,
        _out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        Ok(())
    }

    #[inline]
    fn open_full<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        payload_cursor: &mut usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        Self::open_segment_o1(field, bytes, header_cursor, *payload_cursor, payload_end)
    }

    #[inline]
    fn open_segment_o1<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        header_len: usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        let next = header_cursor
            .checked_add(T::WIRE_SIZE)
            .ok_or(DeriveRecordError::LengthOverflow { field })?;
        let available = header_len.min(payload_end).min(bytes.len());
        if next > available {
            return Err(DeriveRecordError::Truncated { needed: next, actual: available });
        }
        *header_cursor = next;
        Ok(())
    }

    #[inline]
    fn get_field<'b>(
        bytes: &'b [u8],
        header_offset: usize,
        _slot: Self::ViewField<'b>,
    ) -> Self::GetterOut<'b> {
        T::decode_le(bytes, header_offset)
    }
}

impl RecordScalar for u8 {
    type Bytes = [u8; 1];
    const SCHEMA: SchemaHash = schema("u8");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl RecordScalar for u16 {
    type Bytes = [u8; 2];
    const SCHEMA: SchemaHash = schema("u16");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl RecordScalar for u32 {
    type Bytes = [u8; 4];
    const SCHEMA: SchemaHash = schema("u32");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl RecordScalar for u64 {
    type Bytes = [u8; 8];
    const SCHEMA: SchemaHash = schema("u64");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl RecordScalar for u128 {
    type Bytes = [u8; 16];
    const SCHEMA: SchemaHash = schema("u128");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl RecordScalar for i8 {
    type Bytes = [u8; 1];
    const SCHEMA: SchemaHash = schema("i8");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl RecordScalar for i16 {
    type Bytes = [u8; 2];
    const SCHEMA: SchemaHash = schema("i16");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl RecordScalar for i32 {
    type Bytes = [u8; 4];
    const SCHEMA: SchemaHash = schema("i32");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl RecordScalar for i64 {
    type Bytes = [u8; 8];
    const SCHEMA: SchemaHash = schema("i64");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl RecordScalar for i128 {
    type Bytes = [u8; 16];
    const SCHEMA: SchemaHash = schema("i128");

    fn le_bytes(self) -> Self::Bytes { self.to_le_bytes() }
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        Self::from_le_bytes(read_verified_array(bytes, offset))
    }
}

impl<const N: usize> RecordScalar for [u8; N] {
    type Bytes = Self;
    const SCHEMA: SchemaHash = schema_of(&[Part::Str("bytes_array"), Part::U64(usize_to_u64(N))]);

    fn le_bytes(self) -> Self::Bytes { self }

    #[inline]
    fn encode_le(&self, out: &mut ByteVec<u8>) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        extend_checked(out, self)
    }

    #[inline]
    fn decode_le(bytes: &[u8], offset: usize) -> Self {
        read_verified_array::<N>(bytes, offset)
    }
}

// Only these scalar types have a canonical row layout. In particular, a zero-width
// byte array can be a header field but must never be a row.
trait ScalarRow: RecordScalar + Ord {
    const ROW_ALIGN: usize = <Self as RecordScalar>::WIRE_SIZE;
}

impl ScalarRow for u8 {}
impl ScalarRow for u16 {}
impl ScalarRow for u32 {}
impl ScalarRow for u64 {}
impl ScalarRow for u128 {}
impl ScalarRow for i8 {}
impl ScalarRow for i16 {}
impl ScalarRow for i32 {}
impl ScalarRow for i64 {}
impl ScalarRow for i128 {}
impl ScalarRow for [u8; 4] { const ROW_ALIGN: usize = 1; }
impl ScalarRow for [u8; 8] { const ROW_ALIGN: usize = 1; }
impl ScalarRow for [u8; 16] { const ROW_ALIGN: usize = 1; }
impl ScalarRow for [u8; 32] { const ROW_ALIGN: usize = 1; }

impl<T: ScalarRow> PodRow for T {
    const WIRE_SIZE: usize = <T as RecordScalar>::WIRE_SIZE;
    const ALIGN: usize = T::ROW_ALIGN;
    const SCHEMA: SchemaHash = <T as RecordScalar>::SCHEMA;

    #[inline]
    fn encode_row(&self, out: &mut ByteVec<u8>) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        self.encode_le(out)
    }

    #[inline]
    fn decode_row(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != <T as RecordScalar>::WIRE_SIZE {
            return None;
        }
        Some(T::decode_le(bytes, 0))
    }
}

impl<T: ScalarRow> SortedPodRow for T {
    type Key = T;

    #[inline]
    fn sort_key(&self) -> Self::Key {
        *self
    }
}

#[inline]
fn write_descriptor(plan: EncodePlan, out: &mut ByteVec<u8>) -> Result<(), DeriveRecordError>
using alloc: Alloc<'_> {
    out.try_reserve(DESCRIPTOR_LEN).map_err(DeriveRecordError::AllocFailed)?;
    extend_checked(out, &usize_to_u64(plan.offset).to_le_bytes())?;
    extend_checked(out, &usize_to_u64(plan.count).to_le_bytes())
}

#[inline]
fn read_descriptor(
    field: &'static str,
    bytes: &[u8],
    header_cursor: &mut usize,
) -> Result<(u64, u64), DeriveRecordError> {
    let offset = read_le_u64(bytes, *header_cursor).ok_or(DeriveRecordError::Truncated {
        needed: header_cursor.saturating_add(DESCRIPTOR_LEN),
        actual: bytes.len(),
    })?;
    let count_at = header_cursor
        .checked_add(8)
        .ok_or(DeriveRecordError::LengthOverflow { field })?;
    let count = read_le_u64(bytes, count_at).ok_or(DeriveRecordError::Truncated {
        needed: header_cursor.saturating_add(DESCRIPTOR_LEN),
        actual: bytes.len(),
    })?;
    *header_cursor = header_cursor
        .checked_add(DESCRIPTOR_LEN)
        .ok_or(DeriveRecordError::LengthOverflow { field })?;
    Ok((offset, count))
}

#[inline]
fn verify_zero_padding(
    bytes: &[u8],
    from: usize,
    to: usize,
) -> Result<(), DeriveRecordError> {
    if from == to {
        return Ok(());
    }
    let pad = bytes
        .get(from..to)
        .ok_or(DeriveRecordError::Truncated { needed: to, actual: bytes.len() })?;
    for (i, &b) in pad.iter().enumerate() {
        if b != 0 {
            return Err(DeriveRecordError::NonZeroPadding { at: from + i });
        }
    }
    Ok(())
}

fn check_row_layout(
    field: &'static str,
    wire_size: usize,
    align: usize,
) -> Result<(), DeriveRecordError> {
    if wire_size == 0 || !align.is_power_of_two() || wire_size % align != 0 {
        return Err(DeriveRecordError::InvalidRowLayout { field, wire_size, align });
    }
    Ok(())
}

/// A complete descriptor, its whole-row extent and the two successor positions.
/// Commit only after validating the field contents so a failed open consumes nothing.
struct CheckedSlice<'b> {
    bytes: &'b [u8],
    header_next: usize,
    payload_next: usize,
}

impl<'b> CheckedSlice<'b> {
    fn open(
        field: &'static str,
        bytes: &'b [u8],
        mut header: usize,
        lower: usize,
        payload_end: usize,
        elem_size: usize,
        elem_align: usize,
    ) -> Result<Self, DeriveRecordError> {
        check_row_layout(field, elem_size, elem_align)?;
        let (raw_offset, raw_count) = read_descriptor(field, bytes, &mut header)?;
        let invalid = || DeriveRecordError::InvalidRange {
            field, offset: raw_offset, len: raw_count,
        };
        let offset = usize::try_from(raw_offset).map_err(|_| invalid())?;
        let count = usize::try_from(raw_count).map_err(|_| invalid())?;
        if offset % elem_align != 0 {
            return Err(DeriveRecordError::MisalignedSlice { field, offset, align: elem_align });
        }
        let len = count.checked_mul(elem_size).ok_or_else(invalid)?;
        let end = offset.checked_add(len).ok_or_else(invalid)?;
        if header > lower || offset < lower || end > payload_end || payload_end > bytes.len() {
            return Err(invalid());
        }
        let slice = bytes.get(offset..end).ok_or_else(invalid)?;
        Ok(Self { bytes: slice, header_next: header, payload_next: end })
    }

    fn full(
        field: &'static str,
        bytes: &'b [u8],
        header: usize,
        payload: usize,
        payload_end: usize,
        elem_size: usize,
        elem_align: usize,
    ) -> Result<Self, DeriveRecordError> {
        let checked = Self::open(field, bytes, header, payload, payload_end, elem_size, elem_align)?;
        let expected = align_up(payload, elem_align, field)?;
        let found = checked.payload_next - checked.bytes.len();
        if found != expected {
            return Err(DeriveRecordError::NonCanonicalOffset { field, expected, found });
        }
        verify_zero_padding(bytes, payload, found)?;
        Ok(checked)
    }

    fn commit(self, header: &mut usize, payload: &mut usize) {
        *header = self.header_next;
        *payload = self.payload_next;
    }
}

fn open_slice_o1<'b>(
    field: &'static str,
    bytes: &'b [u8],
    header_cursor: &mut usize,
    header_len: usize,
    payload_end: usize,
    elem_size: usize,
    elem_align: usize,
) -> Result<&'b [u8], DeriveRecordError> {
    let checked = CheckedSlice::open(
        field, bytes, *header_cursor, header_len, payload_end, elem_size, elem_align,
    )?;
    *header_cursor = checked.header_next;
    Ok(checked.bytes)
}

impl FieldSpec for Bytes {
    type Input<'a> = &'a [u8];
    type ViewField<'b> = &'b [u8];
    type GetterOut<'b> = &'b [u8];

    const HEADER_SLOT_SIZE: usize = DESCRIPTOR_LEN;
    const SCHEMA: SchemaHash = schema("Bytes");

    fn plan_encode(
        field: &'static str,
        input: &Self::Input<'_>,
        payload_cursor: &mut usize,
    ) -> Result<EncodePlan, DeriveRecordError> {
        let offset = *payload_cursor;
        let len = input.len();
        *payload_cursor = offset
            .checked_add(len)
            .ok_or(DeriveRecordError::LengthOverflow { field })?;
        Ok(EncodePlan { offset, count: len })
    }

    fn write_header_slot(
        _field: &'static str,
        _input: &Self::Input<'_>,
        plan: EncodePlan,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        write_descriptor(plan, out)
    }

    fn write_payload(
        field: &'static str,
        input: &Self::Input<'_>,
        plan: EncodePlan,
        record_start: usize,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        pad_zeros_to(out, record_start, plan.offset, input.len(), field)?;
        extend_checked(out, input)
    }

    fn open_full<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        payload_cursor: &mut usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        let checked = CheckedSlice::full(field, bytes, *header_cursor, *payload_cursor, payload_end, 1, 1)?;
        let slice = checked.bytes;
        checked.commit(header_cursor, payload_cursor);
        Ok(slice)
    }

    fn open_segment_o1<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        header_len: usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        open_slice_o1(field, bytes, header_cursor, header_len, payload_end, 1, 1)
    }

    #[inline]
    fn get_field<'b>(
        _bytes: &'b [u8],
        _header_offset: usize,
        slot: Self::ViewField<'b>,
    ) -> Self::GetterOut<'b> {
        slot
    }
}

impl FieldSpec for Str {
    type Input<'a> = &'a str;
    type ViewField<'b> = StrField<'b>;
    type GetterOut<'b> = StrField<'b>;

    const HEADER_SLOT_SIZE: usize = DESCRIPTOR_LEN;
    const SCHEMA: SchemaHash = schema("Str");

    fn plan_encode(
        field: &'static str,
        input: &Self::Input<'_>,
        payload_cursor: &mut usize,
    ) -> Result<EncodePlan, DeriveRecordError> {
        let offset = *payload_cursor;
        let len = input.len();
        *payload_cursor = offset
            .checked_add(len)
            .ok_or(DeriveRecordError::LengthOverflow { field })?;
        Ok(EncodePlan { offset, count: len })
    }

    fn write_header_slot(
        _field: &'static str,
        _input: &Self::Input<'_>,
        plan: EncodePlan,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        write_descriptor(plan, out)
    }

    fn write_payload(
        field: &'static str,
        input: &Self::Input<'_>,
        plan: EncodePlan,
        record_start: usize,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        pad_zeros_to(out, record_start, plan.offset, input.len(), field)?;
        extend_checked(out, input.as_bytes())
    }

    fn open_full<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        payload_cursor: &mut usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        let checked = CheckedSlice::full(field, bytes, *header_cursor, *payload_cursor, payload_end, 1, 1)?;
        let text = core::str::from_utf8(checked.bytes).map_err(|err| DeriveRecordError::InvalidUtf8 {
            field,
            valid_up_to: err.valid_up_to(),
        })?;
        checked.commit(header_cursor, payload_cursor);
        Ok(StrField::Verified(text))
    }

    fn open_segment_o1<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        header_len: usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        let slice = open_slice_o1(field, bytes, header_cursor, header_len, payload_end, 1, 1)?;
        Ok(StrField::Segment { field, bytes: slice })
    }

    #[inline]
    fn get_field<'b>(
        _bytes: &'b [u8],
        _header_offset: usize,
        slot: Self::ViewField<'b>,
    ) -> Self::GetterOut<'b> {
        slot
    }
}

fn plan_rows<R: PodRow>(
    field: &'static str,
    rows: &[R],
    payload_cursor: &mut usize,
) -> Result<EncodePlan, DeriveRecordError> {
    check_row_layout(field, R::WIRE_SIZE, R::ALIGN)?;
    let offset = align_up(*payload_cursor, R::ALIGN, field)?;
    let byte_len = rows
        .len()
        .checked_mul(R::WIRE_SIZE)
        .ok_or(DeriveRecordError::LengthOverflow { field })?;
    *payload_cursor = offset
        .checked_add(byte_len)
        .ok_or(DeriveRecordError::LengthOverflow { field })?;
    Ok(EncodePlan { offset, count: rows.len() })
}

fn write_rows_payload<R: PodRow>(
    field: &'static str,
    rows: &[R],
    plan: EncodePlan,
    record_start: usize,
    out: &mut ByteVec<u8>,
) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
    check_row_layout(field, R::WIRE_SIZE, R::ALIGN)?;
    let payload_len = rows.len().checked_mul(R::WIRE_SIZE)
        .ok_or(DeriveRecordError::LengthOverflow { field })?;
    let start = out.len();
    pad_zeros_to(out, record_start, plan.offset, payload_len, field)?;
    for row in rows {
        let before = out.len();
        if let Err(error) = row.encode_row(out) {
            out.truncate(start);
            return Err(error);
        }
        let written = out.len().saturating_sub(before);
        if written != R::WIRE_SIZE {
            out.truncate(start);
            return Err(DeriveRecordError::RowEncodeLengthMismatch {
                field,
                expected: R::WIRE_SIZE,
                actual: written,
            });
        }
    }
    Ok(())
}

fn validate_rows_if_needed<R: PodRow>(slice: &[u8]) -> Result<(), DeriveRecordError> {
    if !R::NEEDS_ROW_VALIDATION {
        return Ok(());
    }
    for raw in slice.chunks_exact(R::WIRE_SIZE) {
        R::validate_row(raw)?;
    }
    Ok(())
}

impl<R: PodRow> FieldSpec for Rows<R> {
    type Input<'a> = &'a [R];
    type ViewField<'b> = RowSlice<'b, R>;
    type GetterOut<'b> = RowSlice<'b, R>;

    const HEADER_SLOT_SIZE: usize = DESCRIPTOR_LEN;
    const SCHEMA: SchemaHash = schema_of(&[Part::Str("Rows"), Part::Schema(R::SCHEMA)]);

    fn plan_encode(
        field: &'static str,
        input: &Self::Input<'_>,
        payload_cursor: &mut usize,
    ) -> Result<EncodePlan, DeriveRecordError> {
        plan_rows::<R>(field, input, payload_cursor)
    }

    fn write_header_slot(
        _field: &'static str,
        _input: &Self::Input<'_>,
        plan: EncodePlan,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        write_descriptor(plan, out)
    }

    fn write_payload(
        field: &'static str,
        input: &Self::Input<'_>,
        plan: EncodePlan,
        record_start: usize,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        write_rows_payload::<R>(field, input, plan, record_start, out)
    }

    fn open_full<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        payload_cursor: &mut usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        let checked = CheckedSlice::full(
            field,
            bytes,
            *header_cursor,
            *payload_cursor,
            payload_end,
            R::WIRE_SIZE,
            R::ALIGN,
        )?;
        let slice = checked.bytes;
        validate_rows_if_needed::<R>(slice)?;
        checked.commit(header_cursor, payload_cursor);
        Ok(RowSlice { bytes: slice, marker: PhantomData })
    }

    fn open_segment_o1<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        header_len: usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        let slice = open_slice_o1(
            field,
            bytes,
            header_cursor,
            header_len,
            payload_end,
            R::WIRE_SIZE,
            R::ALIGN,
        )?;
        Ok(RowSlice { bytes: slice, marker: PhantomData })
    }

    #[inline]
    fn get_field<'b>(
        _bytes: &'b [u8],
        _header_offset: usize,
        slot: Self::ViewField<'b>,
    ) -> Self::GetterOut<'b> {
        slot
    }
}

impl<R: SortedPodRow> FieldSpec for SortedRows<R> {
    type Input<'a> = &'a [R];
    type ViewField<'b> = SortedRowSlice<'b, R>;
    type GetterOut<'b> = SortedRowSlice<'b, R>;

    const HEADER_SLOT_SIZE: usize = DESCRIPTOR_LEN;
    const SCHEMA: SchemaHash = schema_of(&[Part::Str("SortedRows"), Part::Schema(R::SCHEMA)]);

    fn plan_encode(
        field: &'static str,
        input: &Self::Input<'_>,
        payload_cursor: &mut usize,
    ) -> Result<EncodePlan, DeriveRecordError> {
        for (i, pair) in input.windows(2).enumerate() {
            if let [prev, curr] = pair {
                if prev.sort_key() > curr.sort_key() {
                    return Err(DeriveRecordError::UnsortedRows { field, index: i + 1 });
                }
            }
        }
        plan_rows::<R>(field, input, payload_cursor)
    }

    fn write_header_slot(
        _field: &'static str,
        _input: &Self::Input<'_>,
        plan: EncodePlan,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        write_descriptor(plan, out)
    }

    fn write_payload(
        field: &'static str,
        input: &Self::Input<'_>,
        plan: EncodePlan,
        record_start: usize,
        out: &mut ByteVec<u8>,
    ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
        write_rows_payload::<R>(field, input, plan, record_start, out)
    }

    fn open_full<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        payload_cursor: &mut usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        let checked = CheckedSlice::full(
            field, bytes, *header_cursor, *payload_cursor, payload_end, R::WIRE_SIZE, R::ALIGN,
        )?;
        let rows = RowSlice { bytes: checked.bytes, marker: PhantomData };
        let sorted = SortedRowSlice::check_order(field, rows)?;
        checked.commit(header_cursor, payload_cursor);
        Ok(sorted)
    }

    fn open_segment_o1<'b>(
        field: &'static str,
        bytes: &'b [u8],
        header_cursor: &mut usize,
        header_len: usize,
        payload_end: usize,
    ) -> Result<Self::ViewField<'b>, DeriveRecordError> {
        let rows = Rows::<R>::open_segment_o1(field, bytes, header_cursor, header_len, payload_end)?;
        Ok(SortedRowSlice { rows })
    }

    #[inline]
    fn get_field<'b>(
        _bytes: &'b [u8],
        _header_offset: usize,
        slot: Self::ViewField<'b>,
    ) -> Self::GetterOut<'b> {
        slot
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{Alloc, AllocFailure, Erased, Inline};

    use crate::{Part, SCHEMA_DOMAIN, SchemaHash, schema_of};

    use super::{
        ByteVec, Bytes, ContentId, DIGEST_LEN, DeriveRecordError, FLAG_HAS_DIGEST, PREAMBLE_LEN,
        FieldMeta, FieldSpec, PodRow, Rows, SortedPodRow, SortedRows, Str, read_le_u32, read_le_u64,
    };

    /// Custom 16-byte LE POD row with 8-byte alignment.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct SymRow {
        key: u64,
        offset: u32,
        flags: u32,
    }

    impl PodRow for SymRow {
        const NEEDS_ROW_VALIDATION: bool = true;
        const WIRE_SIZE: usize = 16;
        const ALIGN: usize = 8;
        const SCHEMA: SchemaHash = schema_of(&[
            Part::Str("SymRow"),
            Part::Str("key:u64"),
            Part::Str("offset:u32"),
            Part::Str("flags:u32"),
        ]);

        fn encode_row(
            &self,
            out: &mut ByteVec<u8>,
        ) -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
            out.try_extend_from_slice(&self.key.to_le_bytes())
                .map_err(DeriveRecordError::AllocFailed)?;
            // Inject both explicit failure and a short write after the key.
            if self.flags == u32::MAX {
                return Err(DeriveRecordError::LengthOverflow { field: "offset" });
            }
            if self.flags == u32::MAX - 1 {
                return Ok(());
            }
            out.try_extend_from_slice(&self.offset.to_le_bytes())
                .map_err(DeriveRecordError::AllocFailed)?;
            out.try_extend_from_slice(&self.flags.to_le_bytes())
                .map_err(DeriveRecordError::AllocFailed)?;
            Ok(())
        }

        fn decode_row(bytes: &[u8]) -> Option<Self> {
            if bytes.len() != Self::WIRE_SIZE {
                return None;
            }
            let flags = read_le_u32(bytes, 12)?;
            if flags == u32::MAX {
                return None;
            }
            Some(SymRow {
                key: read_le_u64(bytes, 0)?,
                offset: read_le_u32(bytes, 8)?,
                flags,
            })
        }
    }

    impl SortedPodRow for SymRow {
        type Key = u64;

        fn sort_key(&self) -> Self::Key {
            self.key
        }

        fn key_from_wire(bytes: &[u8]) -> Option<Self::Key> {
            if bytes.len() != Self::WIRE_SIZE {
                return None;
            }
            read_le_u64(bytes, 0)
        }
    }

    const fn meta<F: FieldSpec>(name: &'static str) -> FieldMeta {
        FieldMeta { name, slot_size: F::HEADER_SLOT_SIZE, schema: F::SCHEMA }
    }

    const fn header_len(mut fields: &[FieldMeta]) -> usize {
        let mut len = PREAMBLE_LEN;
        while let [field, tail @ ..] = fields {
            len += field.slot_size;
            fields = tail;
        }
        len
    }

    trait Fixture {
        const MAGIC: [u8; 8];
        const VERSION: u32;
        const FIELDS: &'static [FieldMeta];
        const NAME: &'static str;
        const HEADER_LEN: usize = header_len(Self::FIELDS);
        const SCHEMA_HASH: SchemaHash =
            super::compute_schema_hash(Self::NAME, Self::MAGIC, Self::VERSION, Self::FIELDS);

        fn append(&self, out: &mut ByteVec<u8>, digest: bool, start: usize)
            -> Result<(), DeriveRecordError> using alloc: Alloc<'_>;

        fn encode(&self, out: &mut ByteVec<u8>, digest: bool)
            -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
            let start = out.len();
            let result = self.append(out, digest, start);
            if result.is_err() {
                out.truncate(start);
            }
            result
        }

        fn begin(out: &mut ByteVec<u8>, body: usize, digest: bool)
            -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
            let total = body.checked_add(if digest { DIGEST_LEN } else { 0 })
                .ok_or(DeriveRecordError::LengthOverflow { field: Self::NAME })?;
            out.try_reserve(total)
                .or_else(|_| out.try_reserve_exact(total))
                .map_err(DeriveRecordError::AllocFailed)?;
            let flags = if digest { FLAG_HAS_DIGEST } else { 0 };
            super::write_preamble(out, Self::MAGIC, Self::VERSION, flags, super::usize_to_u64(total), Self::SCHEMA_HASH)
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Check {
        Full,
        RequireDigest,
        Segment,
    }

    struct Reader<'b> {
        bytes: &'b [u8],
        header: usize,
        payload: usize,
        end: usize,
        check: Check,
    }

    impl<'b> Reader<'b> {
        fn new<F: Fixture>(bytes: &'b [u8], check: Check) -> Result<Self, DeriveRecordError> {
            let preamble = super::verify_preamble(bytes, F::MAGIC, F::VERSION, F::SCHEMA_HASH, F::HEADER_LEN)?;
            if check == Check::RequireDigest && !preamble.has_digest {
                return Err(DeriveRecordError::MissingDigest);
            }
            if check != Check::Segment && preamble.has_digest {
                super::verify_digest(bytes, preamble.payload_end)?;
            }
            Ok(Self { bytes, header: PREAMBLE_LEN, payload: F::HEADER_LEN, end: preamble.payload_end, check })
        }

        fn field<F: FieldSpec>(&mut self, name: &'static str) -> Result<F::GetterOut<'b>, DeriveRecordError> {
            let offset = self.header;
            let slot = match self.check {
                Check::Full | Check::RequireDigest =>
                    F::open_full(name, self.bytes, &mut self.header, &mut self.payload, self.end)?,
                Check::Segment =>
                    F::open_segment_o1(name, self.bytes, &mut self.header, self.payload, self.end)?,
            };
            Ok(F::get_field(self.bytes, offset, slot))
        }

        fn finish(self) -> Result<(), DeriveRecordError> {
            if self.check != Check::Segment && self.payload != self.end {
                return Err(DeriveRecordError::TrailingBytes { expected_end: self.payload, actual_end: self.end });
            }
            Ok(())
        }
    }

    struct FullRecord<'a> {
        tag: u8,
        kind: u16,
        flags: u32,
        crate_id: u64,
        fingerprint: u128,
        digest_hint: [u8; 16],
        module_name: <Str as FieldSpec>::Input<'a>,
        raw_blob: <Bytes as FieldSpec>::Input<'a>,
        entries: <Rows<SymRow> as FieldSpec>::Input<'a>,
        sorted_index: <SortedRows<SymRow> as FieldSpec>::Input<'a>,
    }

    impl Fixture for FullRecord<'_> {
        const MAGIC: [u8; 8] = *b"BZTEST01";
        const VERSION: u32 = 7;
        const NAME: &'static str = "FullRecord";
        const FIELDS: &'static [FieldMeta] = &[
            meta::<u8>("tag"),
            meta::<u16>("kind"),
            meta::<u32>("flags"),
            meta::<u64>("crate_id"),
            meta::<u128>("fingerprint"),
            meta::<[u8; 16]>("digest_hint"),
            meta::<Str>("module_name"),
            meta::<Bytes>("raw_blob"),
            meta::<Rows<SymRow>>("entries"),
            meta::<SortedRows<SymRow>>("sorted_index"),
        ];

        fn append(&self, out: &mut ByteVec<u8>, digest: bool, start: usize)
            -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
            let mut body = Self::HEADER_LEN;
            let tag = u8::plan_encode("tag", &self.tag, &mut body)?;
            let kind = u16::plan_encode("kind", &self.kind, &mut body)?;
            let flags = u32::plan_encode("flags", &self.flags, &mut body)?;
            let crate_id = u64::plan_encode("crate_id", &self.crate_id, &mut body)?;
            let fingerprint = u128::plan_encode("fingerprint", &self.fingerprint, &mut body)?;
            let digest_hint = <[u8; 16]>::plan_encode("digest_hint", &self.digest_hint, &mut body)?;
            let module_name = Str::plan_encode("module_name", &self.module_name, &mut body)?;
            let raw_blob = Bytes::plan_encode("raw_blob", &self.raw_blob, &mut body)?;
            let entries = Rows::<SymRow>::plan_encode("entries", &self.entries, &mut body)?;
            let sorted_index = SortedRows::<SymRow>::plan_encode("sorted_index", &self.sorted_index, &mut body)?;
            Self::begin(out, body, digest)?;
            u8::write_header_slot("tag", &self.tag, tag, out)?;
            u16::write_header_slot("kind", &self.kind, kind, out)?;
            u32::write_header_slot("flags", &self.flags, flags, out)?;
            u64::write_header_slot("crate_id", &self.crate_id, crate_id, out)?;
            u128::write_header_slot("fingerprint", &self.fingerprint, fingerprint, out)?;
            <[u8; 16]>::write_header_slot("digest_hint", &self.digest_hint, digest_hint, out)?;
            Str::write_header_slot("module_name", &self.module_name, module_name, out)?;
            Bytes::write_header_slot("raw_blob", &self.raw_blob, raw_blob, out)?;
            Rows::<SymRow>::write_header_slot("entries", &self.entries, entries, out)?;
            SortedRows::<SymRow>::write_header_slot("sorted_index", &self.sorted_index, sorted_index, out)?;
            Str::write_payload("module_name", &self.module_name, module_name, start, out)?;
            Bytes::write_payload("raw_blob", &self.raw_blob, raw_blob, start, out)?;
            Rows::<SymRow>::write_payload("entries", &self.entries, entries, start, out)?;
            SortedRows::<SymRow>::write_payload("sorted_index", &self.sorted_index, sorted_index, start, out)?;
            if digest {
                super::append_digest(out, start, body)?;
            }
            Ok(())
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    struct FullRecordView<'b> {
        bytes: &'b [u8],
        check: Check,
        tag: u8,
        kind: u16,
        flags: u32,
        crate_id: u64,
        fingerprint: u128,
        digest_hint: [u8; 16],
        module_name: <Str as FieldSpec>::GetterOut<'b>,
        raw_blob: <Bytes as FieldSpec>::GetterOut<'b>,
        entries: <Rows<SymRow> as FieldSpec>::GetterOut<'b>,
        sorted_index: <SortedRows<SymRow> as FieldSpec>::GetterOut<'b>,
    }

    impl FullRecord<'_> {
        fn open(bytes: &[u8], check: Check) -> Result<FullRecordView<'_>, DeriveRecordError> {
            let mut reader = Reader::new::<Self>(bytes, check)?;
            let view = FullRecordView {
                bytes,
                check,
                tag: reader.field::<u8>("tag")?,
                kind: reader.field::<u16>("kind")?,
                flags: reader.field::<u32>("flags")?,
                crate_id: reader.field::<u64>("crate_id")?,
                fingerprint: reader.field::<u128>("fingerprint")?,
                digest_hint: reader.field::<[u8; 16]>("digest_hint")?,
                module_name: reader.field::<Str>("module_name")?,
                raw_blob: reader.field::<Bytes>("raw_blob")?,
                entries: reader.field::<Rows<SymRow>>("entries")?,
                sorted_index: reader.field::<SortedRows<SymRow>>("sorted_index")?,
            };
            reader.finish()?;
            Ok(view)
        }
    }

    struct Versioned<'a, const V: u32> {
        id: u64,
        nums: <Rows<u32> as FieldSpec>::Input<'a>,
        keys: <SortedRows<u64> as FieldSpec>::Input<'a>,
    }

    impl<const V: u32> Fixture for Versioned<'_, V> {
        const MAGIC: [u8; 8] = *b"BZVERS01";
        const VERSION: u32 = V;
        const NAME: &'static str = "Versioned";
        const FIELDS: &'static [FieldMeta] = &[
            meta::<u64>("id"),
            meta::<Rows<u32>>("nums"),
            meta::<SortedRows<u64>>("keys"),
        ];

        fn append(&self, out: &mut ByteVec<u8>, digest: bool, start: usize)
            -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
            let mut body = Self::HEADER_LEN;
            let id = u64::plan_encode("id", &self.id, &mut body)?;
            let nums = Rows::<u32>::plan_encode("nums", &self.nums, &mut body)?;
            let keys = SortedRows::<u64>::plan_encode("keys", &self.keys, &mut body)?;
            Self::begin(out, body, digest)?;
            u64::write_header_slot("id", &self.id, id, out)?;
            Rows::<u32>::write_header_slot("nums", &self.nums, nums, out)?;
            SortedRows::<u64>::write_header_slot("keys", &self.keys, keys, out)?;
            Rows::<u32>::write_payload("nums", &self.nums, nums, start, out)?;
            SortedRows::<u64>::write_payload("keys", &self.keys, keys, start, out)?;
            if digest {
                super::append_digest(out, start, body)?;
            }
            Ok(())
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    struct VersionedView<'b> {
        bytes: &'b [u8],
        check: Check,
        id: u64,
        nums: <Rows<u32> as FieldSpec>::GetterOut<'b>,
        keys: <SortedRows<u64> as FieldSpec>::GetterOut<'b>,
    }

    impl<const V: u32> Versioned<'_, V> {
        fn open(bytes: &[u8], check: Check) -> Result<VersionedView<'_>, DeriveRecordError> {
            let mut reader = Reader::new::<Self>(bytes, check)?;
            let view = VersionedView {
                bytes,
                check,
                id: reader.field::<u64>("id")?,
                nums: reader.field::<Rows<u32>>("nums")?,
                keys: reader.field::<SortedRows<u64>>("keys")?,
            };
            reader.finish()?;
            Ok(view)
        }
    }

    struct SingleRecord<'a> {
        id: u64,
        label: <Str as FieldSpec>::Input<'a>,
    }

    impl Fixture for SingleRecord<'_> {
        const MAGIC: [u8; 8] = *b"BZSING01";
        const VERSION: u32 = 1;
        const NAME: &'static str = "SingleRecord";
        const FIELDS: &'static [FieldMeta] = &[
            meta::<u64>("id"),
            meta::<Str>("label"),
        ];

        fn append(&self, out: &mut ByteVec<u8>, digest: bool, start: usize)
            -> Result<(), DeriveRecordError> using alloc: Alloc<'_> {
            let mut body = Self::HEADER_LEN;
            let id = u64::plan_encode("id", &self.id, &mut body)?;
            let label = Str::plan_encode("label", &self.label, &mut body)?;
            Self::begin(out, body, digest)?;
            u64::write_header_slot("id", &self.id, id, out)?;
            Str::write_header_slot("label", &self.label, label, out)?;
            Str::write_payload("label", &self.label, label, start, out)?;
            if digest {
                super::append_digest(out, start, body)?;
            }
            Ok(())
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    struct SingleRecordView<'b> {
        bytes: &'b [u8],
        check: Check,
        id: u64,
        label: <Str as FieldSpec>::GetterOut<'b>,
    }

    impl SingleRecord<'_> {
        fn open(bytes: &[u8], check: Check) -> Result<SingleRecordView<'_>, DeriveRecordError> {
            let mut reader = Reader::new::<Self>(bytes, check)?;
            let view = SingleRecordView {
                bytes,
                check,
                id: reader.field::<u64>("id")?,
                label: reader.field::<Str>("label")?,
            };
            reader.finish()?;
            Ok(view)
        }
    }

    fn sample_entries() -> [SymRow; 2] {
        [
            SymRow { key: 99, offset: 40, flags: 1 },
            SymRow { key: 12, offset: 80, flags: 2 },
        ]
    }

    fn sample_sorted() -> [SymRow; 3] {
        [
            SymRow { key: 10, offset: 1, flags: 0 },
            SymRow { key: 42, offset: 2, flags: 3 },
            SymRow { key: 900, offset: 3, flags: 7 },
        ]
    }

    fn encode_sample(
        entries: &[SymRow],
        sorted: &[SymRow],
        with_digest: bool,
    ) -> ByteVec<u8> using alloc: Alloc<'_> {
        let rec = FullRecord {
            tag: 0xAB,
            kind: 0x1234,
            flags: 0xDEAD_BEEF,
            crate_id: 0x0102_0304_0506_0708,
            fingerprint: 0xF0E1_D2C3_B4A5_9687_7869_5A4B_3C2D_1E0F,
            digest_hint: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
            module_name: "blaze::core::format",
            raw_blob: b"\x00\xffhello-blob",
            entries,
            sorted_index: sorted,
        };
        let mut buf = ByteVec::new();
        assert_eq!(rec.encode(&mut buf, with_digest), Ok(()));
        buf
    }

    #[test]
    fn round_trip_full_and_with_digest() {
        let entries = sample_entries();
        let sorted = sample_sorted();
        let inline = Inline::<4096>::new();
        let inline = Erased::new(&inline);

        with alloc = inline.handle() {
            for with_digest in [false, true] {
                let buf = encode_sample(&entries, &sorted, with_digest);
                let view = match FullRecord::open(buf.as_slice(), Check::Full) {
                    Ok(v) => v,
                    Err(err) => panic!("open failed (with_digest={with_digest}): {err}"),
                };
                assert_eq!(view.check, Check::Full);
                assert_eq!(super::header_flags(view.bytes) & FLAG_HAS_DIGEST != 0, with_digest);
                assert_eq!(super::read_content_digest(view.bytes).is_some(), with_digest);
                assert_eq!(view.bytes, buf.as_slice());

                assert_eq!(view.tag, 0xAB);
                assert_eq!(view.kind, 0x1234);
                assert_eq!(view.flags, 0xDEAD_BEEF);
                assert_eq!(view.crate_id, 0x0102_0304_0506_0708);
                assert_eq!(view.fingerprint, 0xF0E1_D2C3_B4A5_9687_7869_5A4B_3C2D_1E0F);
                assert_eq!(
                    view.digest_hint,
                    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
                );

                assert!(view.module_name.is_verified());
                assert_eq!(view.module_name.as_str(), Ok("blaze::core::format"));
                assert_eq!(view.raw_blob, b"\x00\xffhello-blob");

                assert_eq!(view.entries.len(), 2);
                assert_eq!(view.entries.get(0), Some(entries[0]));
                assert_eq!(view.entries.get(1), Some(entries[1]));
                assert_eq!(view.entries.get(2), None);

                assert_eq!(view.sorted_index.len(), 3);
                assert_eq!(view.sorted_index.binary_search_by_key(&42), Ok(1));
                assert_eq!(view.sorted_index.binary_search_by_key(&50), Err(2));
                assert_eq!(view.sorted_index.find(&900), Some(sorted[2]));
                assert_eq!(view.sorted_index.find(&901), None);

                if with_digest {
                    assert!(FullRecord::open(buf.as_slice(), Check::RequireDigest).is_ok());
                } else {
                    assert_eq!(
                        FullRecord::open(buf.as_slice(), Check::RequireDigest),
                        Err(DeriveRecordError::MissingDigest)
                    );
                }
            }
        }
    }

    #[test]
    fn constants_and_schema_hash_are_deterministic_and_sensitive() {
        assert_eq!(FullRecord::MAGIC, *b"BZTEST01");
        assert_eq!(FullRecord::VERSION, 7);
        // Preamble (56) + u8(1) + u16(2) + u32(4) + u64(8) + u128(16) + [u8;16](16) + 4*16(64) = 167.
        assert_eq!(FullRecord::HEADER_LEN, PREAMBLE_LEN + 1 + 2 + 4 + 8 + 16 + 16 + 64);
        assert_eq!(
            super::field_offset_by_name(FullRecord::FIELDS, "sorted_index"),
            FullRecord::HEADER_LEN - super::DESCRIPTOR_LEN
        );
        assert_ne!(Versioned::<1>::SCHEMA_HASH, Versioned::<2>::SCHEMA_HASH);
        assert_ne!(FullRecord::SCHEMA_HASH, Versioned::<1>::SCHEMA_HASH);
        assert_ne!(FullRecord::SCHEMA_HASH.0, ContentId([0u8; 32]));
        assert_eq!(SCHEMA_DOMAIN, "blaze v2 schema 1");
    }

    #[test]
    fn row_views_reject_forged_counts_partial_rows_and_unsorted_keys() {
        use super::{RowSlice, SortedRowSlice};

        for count in [0, 2, usize::MAX] {
            assert!(matches!(
                RowSlice::<u32>::new(&[0; 4], count),
                Err(DeriveRecordError::InvalidRange { .. })
            ));
            assert!(matches!(
                SortedRowSlice::<u32>::new(&[0; 4], count),
                Err(DeriveRecordError::InvalidRange { .. })
            ));
        }
        assert!(RowSlice::<u32>::new(&[0; 3], 1).is_err());
        assert_eq!(
            SortedRowSlice::<u8>::new(&[2, 1], 2),
            Err(DeriveRecordError::UnsortedRows { field: "rows", index: 1 })
        );
        assert_eq!(SortedRowSlice::<u8>::new(&[1, 1], 2).map(|rows| rows.iter().len()), Ok(2));
    }

    #[test]
    fn segment_iterator_counts_only_the_decodable_prefix() -> Result<(), DeriveRecordError> {
        let words = [
            16u64.to_le_bytes(), 3u64.to_le_bytes(),
            1u64.to_le_bytes(), [0; 8],
            2u64.to_le_bytes(), [0xff; 8],
            3u64.to_le_bytes(), [0; 8],
        ];
        let bytes = words.as_flattened();
        let mut header = 0;
        let rows = Rows::<SymRow>::open_segment_o1(
            "entries", bytes, &mut header, super::DESCRIPTOR_LEN, bytes.len(),
        )?;
        assert_eq!(rows.len(), 3);
        assert!(super::RowSlice::<SymRow>::new(rows.as_bytes(), 3).is_err());
        let mut sorted_header = 0;
        let sorted = SortedRows::<SymRow>::open_segment_o1(
            "entries", bytes, &mut sorted_header, super::DESCRIPTOR_LEN, bytes.len(),
        )?;
        assert_eq!(sorted.iter().len(), 1);
        let mut iter = rows.iter();
        assert_eq!(iter.size_hint(), (1, Some(1)));
        assert_eq!(iter.next().map(|row| row.key), Some(1));
        assert_eq!(iter.len(), 0);
        assert_eq!(iter.next(), None);
        assert_eq!(iter.size_hint(), (0, Some(0)));
        assert_eq!(iter.next(), None);
        Ok(())
    }

    #[test]
    fn row_iterator_tracks_remaining_whole_rows() -> Result<(), DeriveRecordError> {
        let rows = super::SortedRowSlice::<u32>::new(&[1, 0, 0, 0, 2, 0, 0, 0], 2)?;
        let mut iter = rows.iter();
        assert_eq!(iter.len(), 2);
        assert_eq!(iter.next(), Some(1));
        assert_eq!(iter.len(), 1);
        assert_eq!(iter.next(), Some(2));
        assert_eq!(iter.len(), 0);
        assert_eq!(iter.next(), None);
        assert_eq!(rows.len(), 2);
        Ok(())
    }

    #[test]
    fn digest_reader_rejects_truncated_records_and_overlapping_trailers() {
        let inline = Inline::<1024>::new();
        let inline = Erased::new(&inline);
        with alloc = inline.handle() {
            let mut out = ByteVec::<u8>::new();
            let record = Versioned::<1> { id: 7, nums: &[], keys: &[] };
            assert_eq!(record.encode(&mut out, true), Ok(()));
            assert!(super::read_content_digest(out.as_slice()).is_some());
            assert_eq!(super::read_content_digest(&out[..out.len() - 1]), None);
            out[16..24].copy_from_slice(&super::usize_to_u64(PREAMBLE_LEN).to_le_bytes());
            assert_eq!(super::read_content_digest(&out[..PREAMBLE_LEN]), None);
        }
    }

    #[test]
    fn primitive_rows_version_mismatch_and_string_view() {
        let inline = Inline::<4096>::new();
        let inline = Erased::new(&inline);

        with alloc = inline.handle() {
            // Exercise primitive rows under both schema versions.
            let nums = [10u32, 20, 30];
            let keys = [1u64, 50, 999];
            let v1 = Versioned::<1> { id: 77, nums: &nums, keys: &keys };
            let mut buf_v1 = ByteVec::<u8>::new();
            assert_eq!(v1.encode(&mut buf_v1, false), Ok(()));
            let mut buf_v1_dig = ByteVec::<u8>::new();
            assert_eq!(v1.encode(&mut buf_v1_dig, true), Ok(()));

            let view_v1 = match Versioned::<1>::open(buf_v1.as_slice(), Check::Full) {
                Ok(v) => v,
                Err(err) => panic!("VersionV1 open failed: {err}"),
            };
            assert_eq!(view_v1.id, 77);
            assert_eq!(view_v1.nums.len(), 3);
            assert_eq!(view_v1.nums.get(1), Some(20));
            assert_eq!(view_v1.keys.binary_search_by_key(&50), Ok(1));
            assert_eq!(view_v1.keys.find(&999), Some(999));
            assert_eq!(view_v1.check, Check::Full);
            assert_eq!(super::header_flags(view_v1.bytes) & FLAG_HAS_DIGEST, 0);
            assert_eq!(super::read_content_digest(view_v1.bytes), None);
            assert_eq!(view_v1.bytes, buf_v1.as_slice());
            assert!(Versioned::<1>::open(buf_v1_dig.as_slice(), Check::RequireDigest).is_ok());
            assert!(Versioned::<1>::open(buf_v1.as_slice(), Check::Segment).is_ok());

            // Version 2 must reject version 1 bytes.
            assert_eq!(
                Versioned::<2>::open(buf_v1.as_slice(), Check::Full),
                Err(DeriveRecordError::BadVersion { expected: 2, found: 1 })
            );

            let v2 = Versioned::<2> { id: 88, nums: &nums, keys: &keys };
            let mut buf_v2 = ByteVec::<u8>::new();
            assert_eq!(v2.encode(&mut buf_v2, false), Ok(()));
            let mut buf_v2_dig = ByteVec::<u8>::new();
            assert_eq!(v2.encode(&mut buf_v2_dig, true), Ok(()));
            let view_v2 = match Versioned::<2>::open(buf_v2.as_slice(), Check::Full) {
                Ok(v) => v,
                Err(err) => panic!("VersionV2 open failed: {err}"),
            };
            assert_eq!(view_v2.id, 88);
            assert_eq!(view_v2.nums.get(2), Some(30));
            assert_eq!(view_v2.keys.get(0), Some(1));
            assert_eq!(view_v2.check, Check::Full);
            assert_eq!(super::header_flags(view_v2.bytes) & FLAG_HAS_DIGEST, 0);
            assert_eq!(super::read_content_digest(view_v2.bytes), None);
            assert_eq!(view_v2.bytes, buf_v2.as_slice());
            assert!(Versioned::<2>::open(buf_v2_dig.as_slice(), Check::RequireDigest).is_ok());
            assert!(Versioned::<2>::open(buf_v2.as_slice(), Check::Segment).is_ok());

            let single = SingleRecord { id: 1234, label: "single-view" };
            let mut single_buf = ByteVec::<u8>::new();
            assert_eq!(single.encode(&mut single_buf, false), Ok(()));
            let mut single_dig = ByteVec::<u8>::new();
            assert_eq!(single.encode(&mut single_dig, true), Ok(()));
            let single_view: SingleRecordView<'_> =
                match SingleRecord::open(single_buf.as_slice(), Check::Full) {
                    Ok(v) => v,
                    Err(err) => panic!("SingleRecord open failed: {err}"),
                };
            assert_eq!(single_view.id, 1234);
            assert_eq!(single_view.label.as_str(), Ok("single-view"));
            assert_eq!(single_view.check, Check::Full);
            assert_eq!(super::header_flags(single_view.bytes) & FLAG_HAS_DIGEST, 0);
            assert_eq!(super::read_content_digest(single_view.bytes), None);
            assert_eq!(single_view.bytes, single_buf.as_slice());
            assert!(SingleRecord::open(single_dig.as_slice(), Check::RequireDigest).is_ok());
            assert!(
                SingleRecord::open(single_buf.as_slice(), Check::Segment).is_ok()
            );
        }
    }

    #[test]
    fn encoding_is_byte_for_byte_deterministic_across_allocators() {
        let entries = sample_entries();
        let sorted = sample_sorted();
        let inline_a = Inline::<4096>::new();
        let inline_a = Erased::new(&inline_a);
        let heap = blaze_own::testing::heap().alloc();

        with alloc = inline_a.handle() {
            let bytes_inline = encode_sample(&entries, &sorted, true);
            with alloc = heap {
                let bytes_heap = encode_sample(&entries, &sorted, true);
                assert_eq!(bytes_inline.as_slice(), bytes_heap.as_slice());
            }
        }
    }

    #[test]
    fn open_verified_segment_is_o1_header_only_and_skips_payload_scans() {
        let entries = sample_entries();
        let sorted = sample_sorted();
        let inline = Inline::<4096>::new();
        let inline = Erased::new(&inline);
        with alloc = inline.handle() {
            let mut buf = encode_sample(&entries, &sorted, true);

            // A full check rejects a corrupt digest. Segment mode checks only header and descriptor bounds.
            let last = buf.len() - 1;
            buf[last] ^= 0xFF;

            assert!(matches!(
                FullRecord::open(buf.as_slice(), Check::Full),
                Err(DeriveRecordError::DigestMismatch { .. })
            ));
            let seg_view = match FullRecord::open(buf.as_slice(), Check::Segment) {
                Ok(v) => v,
                Err(err) => panic!("open_verified_segment failed: {err}"),
            };
            assert_eq!(seg_view.check, Check::Segment);
            assert!(!seg_view.module_name.is_verified());
            assert_eq!(seg_view.crate_id, 0x0102_0304_0506_0708);
            assert_eq!(seg_view.module_name.as_bytes(), b"blaze::core::format");
            assert_eq!(seg_view.module_name.as_str(), Ok("blaze::core::format"));
            assert_eq!(seg_view.entries.len(), 2);
            assert_eq!(seg_view.sorted_index.len(), 3);
        }
    }

    #[test]
    fn rejects_truncation_bad_magic_bad_version_bad_flags_and_schema_mismatch() {
        let entries = sample_entries();
        let sorted = sample_sorted();
        let inline = Inline::<4096>::new();
        let inline = Erased::new(&inline);
        with alloc = inline.handle() {
            let valid = encode_sample(&entries, &sorted, true);

            // 1. Truncated header
            assert!(matches!(
                FullRecord::open(&valid.as_slice()[..16], Check::Full),
                Err(DeriveRecordError::Truncated { .. })
            ));

            // 2. Truncated body (declared total_len > actual)
            assert!(matches!(
                FullRecord::open(&valid.as_slice()[..valid.len() - 1], Check::Full),
                Err(DeriveRecordError::LengthMismatch { .. })
            ));

            // 3. Bad magic
            let mut bad_magic = ByteVec::<u8>::new();
            assert_eq!(bad_magic.try_extend_from_slice(valid.as_slice()), Ok(()));
            bad_magic[0] = b'X';
            assert!(matches!(
                FullRecord::open(bad_magic.as_slice(), Check::Full),
                Err(DeriveRecordError::BadMagic { .. })
            ));

            // 4. Bad version
            let mut bad_ver = ByteVec::<u8>::new();
            assert_eq!(bad_ver.try_extend_from_slice(valid.as_slice()), Ok(()));
            bad_ver[8..12].copy_from_slice(&99u32.to_le_bytes());
            assert_eq!(
                FullRecord::open(bad_ver.as_slice(), Check::Full),
                Err(DeriveRecordError::BadVersion { expected: 7, found: 99 })
            );

            // 5. Unknown header flags
            let mut bad_flags = ByteVec::<u8>::new();
            assert_eq!(bad_flags.try_extend_from_slice(valid.as_slice()), Ok(()));
            bad_flags[12..16].copy_from_slice(&(FLAG_HAS_DIGEST | 0x80).to_le_bytes());
            assert_eq!(
                FullRecord::open(bad_flags.as_slice(), Check::Full),
                Err(DeriveRecordError::UnknownFlags { flags: FLAG_HAS_DIGEST | 0x80 })
            );

            // 6. Schema mismatch
            let mut bad_schema = ByteVec::<u8>::new();
            assert_eq!(bad_schema.try_extend_from_slice(valid.as_slice()), Ok(()));
            bad_schema[24] ^= 0x01;
            assert!(matches!(
                FullRecord::open(bad_schema.as_slice(), Check::Full),
                Err(DeriveRecordError::SchemaMismatch { .. })
            ));
        }
    }

    #[test]
    fn rejects_invalid_utf8_unsorted_rows_nonzero_padding_and_digest_corruption() {
        let entries = sample_entries();
        let sorted = sample_sorted();
        let inline = Inline::<8192>::new();
        let inline = Erased::new(&inline);

        with alloc = inline.handle() {
            // 1. Encoding unsorted SortedRows is rejected immediately.
            let unsorted = [
                SymRow { key: 50, offset: 0, flags: 0 },
                SymRow { key: 10, offset: 1, flags: 0 },
            ];
            let bad_rec = FullRecord {
                tag: 1,
                kind: 2,
                flags: 3,
                crate_id: 4,
                fingerprint: 5,
                digest_hint: [0; 16],
                module_name: "ok",
                raw_blob: b"x",
                entries: &entries,
                sorted_index: &unsorted,
            };
            let mut tmp = ByteVec::<u8>::new();
            assert_eq!(
                bad_rec.encode(&mut tmp, false),
                Err(DeriveRecordError::UnsortedRows { field: "sorted_index", index: 1 })
            );

            // 2. Corrupting payload bytes of `Str` to invalid UTF-8 is rejected on `open()`.
            let valid = encode_sample(&entries, &sorted, false);
            let mut bad_utf8 = ByteVec::<u8>::new();
            assert_eq!(bad_utf8.try_extend_from_slice(valid.as_slice()), Ok(()));
            // `module_name` starts immediately at `HEADER_LEN`.
            bad_utf8[FullRecord::HEADER_LEN] = 0xFF;
            assert_eq!(
                FullRecord::open(bad_utf8.as_slice(), Check::Full),
                Err(DeriveRecordError::InvalidUtf8 { field: "module_name", valid_up_to: 0 })
            );

            // 3. Corrupting a `SortedRows` key on disk to break ascending order is rejected on `open()`.
            let mut bad_sort = ByteVec::<u8>::new();
            assert_eq!(bad_sort.try_extend_from_slice(valid.as_slice()), Ok(()));
            let sorted_offset = match read_le_u64(bad_sort.as_slice(), FullRecord::HEADER_LEN - 16) {
                Some(off) => match usize::try_from(off) {
                    Ok(v) => v,
                    Err(_) => panic!("offset overflow"),
                },
                None => panic!("missing sorted descriptor"),
            };
            // Set row 0's key to 500 while row 1's key is 42.
            bad_sort[sorted_offset..sorted_offset + 8].copy_from_slice(&500u64.to_le_bytes());
            assert_eq!(
                FullRecord::open(bad_sort.as_slice(), Check::Full),
                Err(DeriveRecordError::UnsortedRows { field: "sorted_index", index: 1 })
            );

            // 4. Corrupting alignment padding before `entries` is rejected as NonZeroPadding.
            let entries_offset = match read_le_u64(valid.as_slice(), FullRecord::HEADER_LEN - 32) {
                Some(off) => match usize::try_from(off) {
                    Ok(v) => v,
                    Err(_) => panic!("offset overflow"),
                },
                None => panic!("missing entries descriptor"),
            };
            let blob_end = FullRecord::HEADER_LEN + "blaze::core::format".len() + b"\x00\xffhello-blob".len();
            assert!(entries_offset > blob_end, "expected alignment padding before 8-byte aligned entries");
            let mut bad_pad = ByteVec::<u8>::new();
            assert_eq!(bad_pad.try_extend_from_slice(valid.as_slice()), Ok(()));
            bad_pad[blob_end] = 0x42;
            assert_eq!(
                FullRecord::open(bad_pad.as_slice(), Check::Full),
                Err(DeriveRecordError::NonZeroPadding { at: blob_end })
            );

            // 5. Corrupting `entries` descriptor offset to a misaligned address is rejected as MisalignedSlice.
            let mut bad_align = ByteVec::<u8>::new();
            assert_eq!(bad_align.try_extend_from_slice(valid.as_slice()), Ok(()));
            let bad_off_u64 = match u64::try_from(entries_offset + 1) {
                Ok(v) => v,
                Err(_) => panic!("offset overflow"),
            };
            bad_align[FullRecord::HEADER_LEN - 32..FullRecord::HEADER_LEN - 24]
                .copy_from_slice(&bad_off_u64.to_le_bytes());
            assert_eq!(
                FullRecord::open(bad_align.as_slice(), Check::Full),
                Err(DeriveRecordError::MisalignedSlice {
                    field: "entries",
                    offset: entries_offset + 1,
                    align: 8,
                })
            );

            // 6. Digest corruption on a digested record is caught by `open()`.
            let digested = encode_sample(&entries, &sorted, true);
            let mut bad_body = ByteVec::<u8>::new();
            assert_eq!(bad_body.try_extend_from_slice(digested.as_slice()), Ok(()));
            let body_byte = digested.len() - DIGEST_LEN - 1;
            bad_body[body_byte] ^= 0x01;
            assert!(matches!(
                FullRecord::open(bad_body.as_slice(), Check::Full),
                Err(DeriveRecordError::DigestMismatch { .. })
            ));
        }
    }

    #[test]
    fn appended_records_grow_geometrically_and_each_digest_covers_one_record() {
        let inline = Inline::<8192>::new();
        let inline = Erased::new(&inline);
        with alloc = inline.handle() {
            let mut out = ByteVec::<u8>::new();
            let record = Versioned::<1> { id: 77, nums: &[], keys: &[] };
            let mut growths = 0;
            for _ in 0..16 {
                let start = out.len();
                let capacity = out.capacity();
                assert_eq!(record.encode(&mut out, true), Ok(()));
                if capacity != out.capacity() {
                    growths += 1;
                }
                assert!(Versioned::<1>::open(&out[start..], Check::RequireDigest).is_ok());
            }
            assert!(growths <= 5);
            let tight = Inline::<{ 3 * (Versioned::<1>::HEADER_LEN + DIGEST_LEN) }>::new();
            let tight = Erased::new(&tight);
            with alloc = tight.handle() {
                let mut limited = ByteVec::<u8>::new();
                for _ in 0..3 {
                    assert_eq!(record.encode(&mut limited, true), Ok(()));
                }
                assert_eq!(limited.as_slice(), &out[..limited.len()]);
            }
            let first_end = out.len() / 16;
            assert_eq!(
                super::verify_digest(out.as_slice(), first_end - DIGEST_LEN),
                Err(DeriveRecordError::TrailingBytes { expected_end: first_end, actual_end: out.len() })
            );
        }
    }

    #[test]
    fn failed_row_append_preserves_the_previous_bytes_in_both_digest_modes() {
        let inline = Inline::<1024>::new();
        let inline = Erased::new(&inline);
        with alloc = inline.handle() {
            let mut out = ByteVec::<u8>::new();
            assert_eq!(out.try_extend_from_slice(b"prefix"), Ok(()));
            for (flags, error) in [
                (u32::MAX, DeriveRecordError::LengthOverflow { field: "offset" }),
                (u32::MAX - 1, DeriveRecordError::RowEncodeLengthMismatch {
                    field: "entries", expected: 16, actual: 8,
                }),
            ] {
                let entries = [SymRow { key: 5, offset: 0, flags }];
                let record = FullRecord {
                    tag: 1, kind: 2, flags: 0, crate_id: 0, fingerprint: 0, digest_hint: [0; 16],
                    module_name: "", raw_blob: &[], entries: &entries, sorted_index: &[],
                };
                assert_eq!(record.encode(&mut out, false), Err(error));
                assert_eq!(out.as_slice(), b"prefix");
                assert_eq!(record.encode(&mut out, true), Err(error));
                assert_eq!(out.as_slice(), b"prefix");
            }
        }
    }

    #[test]
    fn allocator_refusal_returns_alloc_failed_without_panicking() {
        let entries = sample_entries();
        let sorted = sample_sorted();
        let tiny = Inline::<32>::new();
        let tiny = Erased::new(&tiny);
        let rec = FullRecord {
            tag: 1,
            kind: 2,
            flags: 3,
            crate_id: 4,
            fingerprint: 5,
            digest_hint: [0; 16],
            module_name: "too-big-for-32-bytes",
            raw_blob: b"payload",
            entries: &entries,
            sorted_index: &sorted,
        };
        with alloc = tiny.handle() {
            let mut buf = ByteVec::<u8>::new();
            assert!(matches!(
                rec.encode(&mut buf, false),
                Err(DeriveRecordError::AllocFailed(AllocFailure::Refused { .. }))
            ));
            assert!(buf.is_empty());
        }
    }
}
