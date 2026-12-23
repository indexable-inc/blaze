//! Zero-copy verify-once `rkyv`-style binary archives (`bstd::archive`).
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` relative-pointer wire
//! format with deterministic zeroed padding and zero proc macros:
//! - Little-endian unaligned wire primitives ([`LeU16`], [`LeU32`], [`LeU64`], [`LeI16`],
//!   [`LeI32`], [`LeI64`], [`LeF32`], [`LeF64`]) with lossless `from_native` / `to_native`
//!   (zero `as` casts).
//! - Compact relative references: [`RelPtr<T>`] (4 B), [`RelSlice<T>`] (8 B), [`RelStr`] (8 B).
//! - Single-pass [`ArchiveWriter`] / [`ArchiveBuf`] emitting a 24-byte `BZAR01` header with
//!   optional 64-bit BLAKE3 integrity digest and deterministic zeroed alignment padding.
//! - Verify-once [`verify_archive`] / [`access`]: validates header, digest, alignment, strictly
//!   forward non-overlapping relative pointer targets (defeating negative, cyclic, OOB, and
//!   DAG-overlap attacks in O(1) stack space), UTF-8 on [`RelStr`], and
//!   [`blaze_enum_int::EnumInt`] discriminants ONCE on open, returning a zero-copy
//!   [`VerifiedArchive<'a, T>`] with ZERO allocations.
//! - O(1) fast path (`ArchiveValidate::IS_POD == true`) for plain fixed-size `#[repr(wire)]`
//!   structs with no relative pointers or invalid bit patterns.
//! - Opt-in [`ArchiveDecode`] / [`VerifiedArchive::materialize`] when an owned copy is needed.

#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]
#![blaze::sans_io]
#![blaze::wire_codec_impl]

use core::fmt;
use core::hash::{Hash, Hasher};
use core::iter::FusedIterator;
use core::marker::PhantomData;
use core::mem::{align_of, size_of};
use core::num::TryFromIntError;

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use blaze_ids::b3::Hasher as Blake3;
use blaze_enum_int::{DiscriminantInt, EnumInt};

/// 6-byte magic identifying a Blaze zero-copy archive (`BZAR01`).
pub const ARCHIVE_MAGIC: [u8; 6] = *b"BZAR01";

/// Fixed byte length of the `BZAR01` archive header (8-byte aligned).
pub const ARCHIVE_HEADER_LEN: usize = 24;

/// Header flag bit indicating the 64-bit BLAKE3 digest in bytes `16..24` is populated and
/// verified by [`verify_archive`] / [`access`].
pub const FLAG_HAS_DIGEST: u16 = 1 << 0;

/// Bitmask of all header flags understood by `BZAR01`.
const KNOWN_FLAGS_MASK: u16 = FLAG_HAS_DIGEST;

/// BLAKE3 domain separator for archive integrity digests.
const DIGEST_DOMAIN: &str = "blaze.archive.bzar01.digest64";

/// Maximum nested relative-pointer traversal depth permitted during validation.
pub const MAX_ARCHIVE_DEPTH: usize = 32;

// ---------------------------------------------------------------------------
// Lossless errors
// ---------------------------------------------------------------------------

/// Typed error returned when writing, verifying, or reading a `bstd::archive` buffer fails.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArchiveError {
    /// Leading 6 bytes did not match [`ARCHIVE_MAGIC`] (`BZAR01`).
    BadMagic,
    /// Header carried unknown flag bits.
    UnsupportedFlags { flags: u16 },
    /// Buffer ended before the required byte range.
    Truncated { needed: usize, available: usize },
    /// 64-bit BLAKE3 digest in header did not match the archive contents.
    DigestMismatch { expected: u64, actual: u64 },
    /// Root or relative-pointer target offset violated required wire alignment.
    MisalignedTarget { offset: usize, align: usize },
    /// Relative pointer carried a negative offset (backward pointer attack).
    NegativeRelOffset { field_pos: usize, rel_offset: i32 },
    /// Relative pointer carried a zero self-offset on a non-empty target (cyclic pointer).
    CyclicPointer { field_pos: usize },
    /// Target byte range overlapped an already-claimed region (overlap / DAG aliasing attack).
    OverlappingRegion { field_pos: usize, target_start: usize, high_water: usize },
    /// Computed byte range exceeded archive payload bounds or overflowed `usize`.
    OutOfBounds { offset: usize, len: usize, limit: usize },
    /// [`RelStr`] target bytes were not valid UTF-8 (carrying the exact `valid_up_to` byte index).
    InvalidUtf8 { offset: usize, len: usize, valid_up_to: usize },
    /// Wire `bool` byte was neither `0` nor `1`.
    InvalidBool { offset: usize, raw: u8 },
    /// Wire [`ArchivedEnum`] discriminant did not match any variant of `enum_name`.
    InvalidDiscriminant { offset: usize, raw: i128, enum_name: &'static str },
    /// Nested relative-pointer chain exceeded [`MAX_ARCHIVE_DEPTH`].
    DepthExceeded { max_depth: usize },
    /// Archive payload size or relative offset overflowed arithmetic or 32-bit wire range.
    OffsetOverflow,
    /// Checked integer range conversion failed (attaching the `TryFromIntError` cause).
    IntRange(TryFromIntError),
    /// Explicit allocator refused buffer growth.
    AllocFailed,
}

impl From<AllocFailure> for ArchiveError {
    #[inline]
    fn from(_: AllocFailure) -> Self {
        Self::AllocFailed
    }
}

impl From<TryFromIntError> for ArchiveError {
    #[inline]
    fn from(err: TryFromIntError) -> Self {
        Self::IntRange(err)
    }
}

impl fmt::Display for ArchiveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::BadMagic => f.write_str("archive magic mismatch (expected BZAR01)"),
            Self::UnsupportedFlags { flags } => {
                write!(f, "unsupported BZAR01 archive flags 0x{flags:04x}")
            }
            Self::Truncated { needed, available } => {
                write!(f, "truncated archive: needed {needed} bytes, only {available} available")
            }
            Self::DigestMismatch { expected, actual } => write!(
                f,
                "archive BLAKE3 digest mismatch: header 0x{expected:016x} != computed 0x{actual:016x}"
            ),
            Self::MisalignedTarget { offset, align } => {
                write!(f, "archive offset {offset} is not aligned to {align} bytes")
            }
            Self::NegativeRelOffset { field_pos, rel_offset } => write!(
                f,
                "negative relative pointer offset {rel_offset} at byte {field_pos}"
            ),
            Self::CyclicPointer { field_pos } => {
                write!(f, "zero/cyclic relative pointer offset at byte {field_pos}")
            }
            Self::OverlappingRegion { field_pos, target_start, high_water } => write!(
                f,
                "overlapping archive target at {target_start} (field {field_pos}, high water {high_water})"
            ),
            Self::OutOfBounds { offset, len, limit } => write!(
                f,
                "archive range [{offset}..+{len}] exceeds payload limit {limit}"
            ),
            Self::InvalidUtf8 { offset, len, valid_up_to } => write!(
                f,
                "invalid UTF-8 in RelStr at offset {offset} ({len} bytes, valid up to {valid_up_to})"
            ),
            Self::InvalidBool { offset, raw } => {
                write!(f, "invalid bool byte 0x{raw:02x} at offset {offset}")
            }
            Self::InvalidDiscriminant { offset, raw, enum_name } => write!(
                f,
                "invalid discriminant {raw} for `{enum_name}` at offset {offset}"
            ),
            Self::DepthExceeded { max_depth } => {
                write!(f, "archive nesting depth exceeded limit {max_depth}")
            }
            Self::OffsetOverflow => {
                f.write_str("archive size or relative offset overflowed 32-bit wire range")
            }
            Self::IntRange(err) => write!(f, "archive integer offset range error: {err}"),
            Self::AllocFailed => f.write_str("allocator refused archive buffer growth"),
        }
    }
}

impl core::error::Error for ArchiveError {}

// ---------------------------------------------------------------------------
// Little-endian unaligned wire primitives (align = 1, zero `as` casts)
// ---------------------------------------------------------------------------

/// An unaligned little-endian wire value. Equality and hashing compare the encoded
/// bytes, preserving floating-point NaN payloads and the sign of zero.
#[derive(PartialEq)]
#[repr(transparent)]
pub struct Le<T, const N: usize> {
    bytes: [u8; N],
    _prim: PhantomData<T>,
}

/// Unaligned little-endian `u16` wire primitive (2 bytes, align 1).
pub type LeU16 = Le<u16, 2>;
/// Unaligned little-endian `u32` wire primitive (4 bytes, align 1).
pub type LeU32 = Le<u32, 4>;
/// Unaligned little-endian `u64` wire primitive (8 bytes, align 1).
pub type LeU64 = Le<u64, 8>;
/// Unaligned little-endian `i16` wire primitive (2 bytes, align 1).
pub type LeI16 = Le<i16, 2>;
/// Unaligned little-endian `i32` wire primitive (4 bytes, align 1).
pub type LeI32 = Le<i32, 4>;
/// Unaligned little-endian `i64` wire primitive (8 bytes, align 1).
pub type LeI64 = Le<i64, 8>;
/// Unaligned little-endian IEEE-754 `f32` wire primitive (4 bytes, align 1).
pub type LeF32 = Le<f32, 4>;
/// Unaligned little-endian IEEE-754 `f64` wire primitive (8 bytes, align 1).
pub type LeF64 = Le<f64, 8>;

// Only this module can associate a primitive with its exact wire width.
// The concrete conversions below also work in const contexts.
trait LePrim<const N: usize>: Copy + fmt::Debug + fmt::Display + From<Le<Self, N>> {
    fn encode(self) -> Le<Self, N>;
}

impl<T, const N: usize> Le<T, N> {
    /// Constructs from exact little-endian wire bytes.
    #[must_use]
    pub const fn from_le_bytes(bytes: [u8; N]) -> Self {
        Self { bytes, _prim: PhantomData }
    }

    /// Returns the exact little-endian wire bytes.
    #[must_use]
    pub const fn to_le_bytes(self) -> [u8; N] {
        self.bytes
    }
}

impl<T, const N: usize> Copy for Le<T, N> {}

impl<T, const N: usize> Clone for Le<T, N> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: PartialEq, const N: usize> Eq for Le<T, N> {}

impl<T, const N: usize> Hash for Le<T, N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.bytes.hash(state);
    }
}

impl<T, const N: usize> Default for Le<T, N> {
    fn default() -> Self {
        Self::from_le_bytes([0; N])
    }
}

impl<T: LePrim<N>, const N: usize> From<T> for Le<T, N> {
    fn from(value: T) -> Self {
        value.encode()
    }
}

impl<T: LePrim<N>, const N: usize> fmt::Debug for Le<T, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&T::from(*self), f)
    }
}

impl<T: LePrim<N>, const N: usize> fmt::Display for Le<T, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&T::from(*self), f)
    }
}

impl<T: LePrim<N>, const N: usize> ArchiveValidate for Le<T, N> {
    const WIRE_SIZE: usize = N;
    const IS_POD: bool = true;

    #[inline]
    fn validate_at(ctx: &mut ValidationCtx<'_>, pos: usize) -> Result<(), ArchiveError> {
        ctx.check_in_bounds(pos, N)
    }

    #[inline]
    fn read_at(bytes: &[u8], pos: usize) -> Result<Self, ArchiveError> {
        Ok(Self::from_le_bytes(read_exact_array::<N>(bytes, pos)?))
    }
}

impl<T: LePrim<N>, const N: usize> ArchiveWrite for Le<T, N> {
    type Archived = Self;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        let _ = alloc;
        writer.patch_bytes(pos, &self.bytes)
    }
}

impl<T: LePrim<N>, const N: usize> ArchiveDecode for Le<T, N> {
    type Owned = T;

    #[inline]
    fn decode_at(bytes: &[u8], pos: usize) -> Result<T, ArchiveError>
    using alloc: Alloc<'_> {
        let _ = alloc;
        Ok(T::from(Self::read_at(bytes, pos)?))
    }
}

impl LeU16 {
    /// Encodes a native value in little-endian wire order.
    #[must_use]
    pub const fn from_native(value: u16) -> Self {
        Self::from_le_bytes(value.to_le_bytes())
    }

    /// Decodes this wire primitive back into native endianness.
    #[must_use]
    pub const fn to_native(self) -> u16 {
        u16::from_le_bytes(self.bytes)
    }
}

impl LePrim<2> for u16 {
    fn encode(self) -> LeU16 {
        LeU16::from_native(self)
    }
}

impl From<LeU16> for u16 {
    fn from(value: LeU16) -> Self {
        value.to_native()
    }
}

impl ArchiveWrite for u16 {
    type Archived = LeU16;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        LeU16::from_native(*self).write_archive(writer, pos)
    }
}

impl LeU32 {
    /// Encodes a native value in little-endian wire order.
    #[must_use]
    pub const fn from_native(value: u32) -> Self {
        Self::from_le_bytes(value.to_le_bytes())
    }

    /// Decodes this wire primitive back into native endianness.
    #[must_use]
    pub const fn to_native(self) -> u32 {
        u32::from_le_bytes(self.bytes)
    }
}

impl LePrim<4> for u32 {
    fn encode(self) -> LeU32 {
        LeU32::from_native(self)
    }
}

impl From<LeU32> for u32 {
    fn from(value: LeU32) -> Self {
        value.to_native()
    }
}

impl ArchiveWrite for u32 {
    type Archived = LeU32;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        LeU32::from_native(*self).write_archive(writer, pos)
    }
}

impl LeU64 {
    /// Encodes a native value in little-endian wire order.
    #[must_use]
    pub const fn from_native(value: u64) -> Self {
        Self::from_le_bytes(value.to_le_bytes())
    }

    /// Decodes this wire primitive back into native endianness.
    #[must_use]
    pub const fn to_native(self) -> u64 {
        u64::from_le_bytes(self.bytes)
    }
}

impl LePrim<8> for u64 {
    fn encode(self) -> LeU64 {
        LeU64::from_native(self)
    }
}

impl From<LeU64> for u64 {
    fn from(value: LeU64) -> Self {
        value.to_native()
    }
}

impl ArchiveWrite for u64 {
    type Archived = LeU64;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        LeU64::from_native(*self).write_archive(writer, pos)
    }
}

impl LeI16 {
    /// Encodes a native value in little-endian wire order.
    #[must_use]
    pub const fn from_native(value: i16) -> Self {
        Self::from_le_bytes(value.to_le_bytes())
    }

    /// Decodes this wire primitive back into native endianness.
    #[must_use]
    pub const fn to_native(self) -> i16 {
        i16::from_le_bytes(self.bytes)
    }
}

impl LePrim<2> for i16 {
    fn encode(self) -> LeI16 {
        LeI16::from_native(self)
    }
}

impl From<LeI16> for i16 {
    fn from(value: LeI16) -> Self {
        value.to_native()
    }
}

impl ArchiveWrite for i16 {
    type Archived = LeI16;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        LeI16::from_native(*self).write_archive(writer, pos)
    }
}

impl LeI32 {
    /// Encodes a native value in little-endian wire order.
    #[must_use]
    pub const fn from_native(value: i32) -> Self {
        Self::from_le_bytes(value.to_le_bytes())
    }

    /// Decodes this wire primitive back into native endianness.
    #[must_use]
    pub const fn to_native(self) -> i32 {
        i32::from_le_bytes(self.bytes)
    }
}

impl LePrim<4> for i32 {
    fn encode(self) -> LeI32 {
        LeI32::from_native(self)
    }
}

impl From<LeI32> for i32 {
    fn from(value: LeI32) -> Self {
        value.to_native()
    }
}

impl ArchiveWrite for i32 {
    type Archived = LeI32;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        LeI32::from_native(*self).write_archive(writer, pos)
    }
}

impl LeI64 {
    /// Encodes a native value in little-endian wire order.
    #[must_use]
    pub const fn from_native(value: i64) -> Self {
        Self::from_le_bytes(value.to_le_bytes())
    }

    /// Decodes this wire primitive back into native endianness.
    #[must_use]
    pub const fn to_native(self) -> i64 {
        i64::from_le_bytes(self.bytes)
    }
}

impl LePrim<8> for i64 {
    fn encode(self) -> LeI64 {
        LeI64::from_native(self)
    }
}

impl From<LeI64> for i64 {
    fn from(value: LeI64) -> Self {
        value.to_native()
    }
}

impl ArchiveWrite for i64 {
    type Archived = LeI64;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        LeI64::from_native(*self).write_archive(writer, pos)
    }
}

impl LeF32 {
    /// Encodes a native value in little-endian wire order.
    #[must_use]
    pub const fn from_native(value: f32) -> Self {
        Self::from_le_bytes(value.to_le_bytes())
    }

    /// Decodes this wire primitive back into native endianness.
    #[must_use]
    pub const fn to_native(self) -> f32 {
        f32::from_le_bytes(self.bytes)
    }
}

impl LePrim<4> for f32 {
    fn encode(self) -> LeF32 {
        LeF32::from_native(self)
    }
}

impl From<LeF32> for f32 {
    fn from(value: LeF32) -> Self {
        value.to_native()
    }
}

impl ArchiveWrite for f32 {
    type Archived = LeF32;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        LeF32::from_native(*self).write_archive(writer, pos)
    }
}

impl LeF64 {
    /// Encodes a native value in little-endian wire order.
    #[must_use]
    pub const fn from_native(value: f64) -> Self {
        Self::from_le_bytes(value.to_le_bytes())
    }

    /// Decodes this wire primitive back into native endianness.
    #[must_use]
    pub const fn to_native(self) -> f64 {
        f64::from_le_bytes(self.bytes)
    }
}

impl LePrim<8> for f64 {
    fn encode(self) -> LeF64 {
        LeF64::from_native(self)
    }
}

impl From<LeF64> for f64 {
    fn from(value: LeF64) -> Self {
        value.to_native()
    }
}

impl ArchiveWrite for f64 {
    type Archived = LeF64;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        LeF64::from_native(*self).write_archive(writer, pos)
    }
}

// ---------------------------------------------------------------------------
// Relative pointers: RelPtr<T> (4 B), RelSlice<T> (8 B), RelStr (8 B)
// ---------------------------------------------------------------------------

/// 4-byte signed relative pointer to an archived `T` located at `field_pos + rel_offset`.
#[repr(C)]
pub struct RelPtr<T> {
    rel_offset: LeI32,
    _marker: PhantomData<fn() -> T>,
}

impl<T> RelPtr<T> {
    /// Constructs a [`RelPtr`] with an explicit signed relative byte offset.
    #[inline(always)]
    #[must_use]
    pub const fn new(rel_offset: i32) -> Self {
        Self { rel_offset: LeI32::from_native(rel_offset), _marker: PhantomData }
    }

    /// Returns the signed relative byte offset from this field's position.
    #[inline(always)]
    #[must_use]
    pub const fn rel_offset(self) -> i32 {
        self.rel_offset.to_native()
    }

    /// Returns the 4-byte little-endian wire encoding.
    #[inline(always)]
    #[must_use]
    pub const fn to_le_bytes(self) -> [u8; 4] {
        self.rel_offset.to_le_bytes()
    }

    /// Decodes a [`RelPtr`] from 4 little-endian wire bytes.
    #[inline(always)]
    #[must_use]
    pub const fn from_le_bytes(bytes: [u8; 4]) -> Self {
        Self { rel_offset: LeI32::from_le_bytes(bytes), _marker: PhantomData }
    }

    /// Resolves the target byte position from `field_pos` inside an archive buffer of `limit`
    /// bytes, rejecting negative, zero/cyclic, and out-of-bounds offsets.
    #[inline]
    pub fn resolve_pos(self, field_pos: usize, limit: usize) -> Result<usize, ArchiveError> {
        resolve_forward_offset(field_pos, self.rel_offset(), limit)
    }
}

impl<T> Copy for RelPtr<T> {}

impl<T> Clone for RelPtr<T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> PartialEq for RelPtr<T> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.rel_offset == other.rel_offset
    }
}

impl<T> Eq for RelPtr<T> {}

impl<T> Hash for RelPtr<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.rel_offset.hash(state);
    }
}

impl<T> Default for RelPtr<T> {
    #[inline(always)]
    fn default() -> Self {
        Self::new(0)
    }
}

impl<T> fmt::Debug for RelPtr<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RelPtr").field("rel_offset", &self.rel_offset()).finish()
    }
}

/// 8-byte relative slice `(rel_offset: i32, len: u32)` pointing to `len` contiguous archived `T`s.
#[repr(C)]
pub struct RelSlice<T> {
    rel_offset: LeI32,
    len: LeU32,
    _marker: PhantomData<fn() -> T>,
}

impl<T> RelSlice<T> {
    /// Canonical empty slice (`rel_offset = 0, len = 0`).
    #[inline(always)]
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            rel_offset: LeI32::from_native(0),
            len: LeU32::from_native(0),
            _marker: PhantomData,
        }
    }

    /// Constructs a [`RelSlice`] from a signed relative offset and element count.
    #[inline(always)]
    #[must_use]
    pub const fn new(rel_offset: i32, len: u32) -> Self {
        Self {
            rel_offset: LeI32::from_native(rel_offset),
            len: LeU32::from_native(len),
            _marker: PhantomData,
        }
    }

    /// Signed relative byte offset from this field's position.
    #[inline(always)]
    #[must_use]
    pub const fn rel_offset(self) -> i32 {
        self.rel_offset.to_native()
    }

    /// Number of archived elements in the slice.
    #[inline(always)]
    #[must_use]
    pub const fn len(self) -> u32 {
        self.len.to_native()
    }

    /// Returns `true` iff `self.len() == 0`.
    #[inline(always)]
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.len.to_native() == 0
    }

    /// Encodes this `RelSlice` into its exact 8-byte wire representation.
    #[inline(always)]
    #[must_use]
    pub const fn to_le_bytes(self) -> [u8; 8] {
        let o = self.rel_offset.to_le_bytes();
        let l = self.len.to_le_bytes();
        [o[0], o[1], o[2], o[3], l[0], l[1], l[2], l[3]]
    }

    /// Decodes a `RelSlice` from 8 little-endian wire bytes.
    #[inline(always)]
    #[must_use]
    pub const fn from_le_bytes(bytes: [u8; 8]) -> Self {
        Self {
            rel_offset: LeI32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]),
            len: LeU32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]),
            _marker: PhantomData,
        }
    }
}

impl<T> Copy for RelSlice<T> {}

impl<T> Clone for RelSlice<T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> PartialEq for RelSlice<T> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.rel_offset == other.rel_offset && self.len == other.len
    }
}

impl<T> Eq for RelSlice<T> {}

impl<T> Hash for RelSlice<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.rel_offset.hash(state);
        self.len.hash(state);
    }
}

impl<T> Default for RelSlice<T> {
    #[inline(always)]
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> fmt::Debug for RelSlice<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RelSlice")
            .field("rel_offset", &self.rel_offset())
            .field("len", &self.len())
            .finish()
    }
}

/// 8-byte relative UTF-8 string `(rel_offset: i32, len: u32)`, UTF-8 validated ONCE on
/// [`verify_archive`] / [`access`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
#[repr(C)]
pub struct RelStr {
    rel_offset: LeI32,
    len: LeU32,
}

impl RelStr {
    /// Canonical empty string (`rel_offset = 0, len = 0`).
    #[inline(always)]
    #[must_use]
    pub const fn empty() -> Self {
        Self { rel_offset: LeI32::from_native(0), len: LeU32::from_native(0) }
    }

    /// Constructs a [`RelStr`] from a signed relative offset and byte length.
    #[inline(always)]
    #[must_use]
    pub const fn new(rel_offset: i32, len: u32) -> Self {
        Self { rel_offset: LeI32::from_native(rel_offset), len: LeU32::from_native(len) }
    }

    /// Signed relative byte offset from this field's position.
    #[inline(always)]
    #[must_use]
    pub const fn rel_offset(self) -> i32 {
        self.rel_offset.to_native()
    }

    /// Byte length of the UTF-8 string payload.
    #[inline(always)]
    #[must_use]
    pub const fn len(self) -> u32 {
        self.len.to_native()
    }

    /// Returns `true` iff `self.len() == 0`.
    #[inline(always)]
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.len.to_native() == 0
    }

    /// Encodes this `RelStr` into its exact 8-byte wire representation.
    #[inline(always)]
    #[must_use]
    pub const fn to_le_bytes(self) -> [u8; 8] {
        let o = self.rel_offset.to_le_bytes();
        let l = self.len.to_le_bytes();
        [o[0], o[1], o[2], o[3], l[0], l[1], l[2], l[3]]
    }

    /// Decodes a `RelStr` from 8 little-endian wire bytes.
    #[inline(always)]
    #[must_use]
    pub const fn from_le_bytes(bytes: [u8; 8]) -> Self {
        Self {
            rel_offset: LeI32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]),
            len: LeU32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]),
        }
    }
}

impl fmt::Debug for RelStr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RelStr")
            .field("rel_offset", &self.rel_offset())
            .field("len", &self.len())
            .finish()
    }
}

const _: () = assert!(size_of::<LeU16>() == 2 && align_of::<LeU16>() == 1);
const _: () = assert!(size_of::<LeU32>() == 4 && align_of::<LeU32>() == 1);
const _: () = assert!(size_of::<LeU64>() == 8 && align_of::<LeU64>() == 1);
const _: () = assert!(size_of::<LeI16>() == 2 && align_of::<LeI16>() == 1);
const _: () = assert!(size_of::<LeI32>() == 4 && align_of::<LeI32>() == 1);
const _: () = assert!(size_of::<LeI64>() == 8 && align_of::<LeI64>() == 1);
const _: () = assert!(size_of::<LeF32>() == 4 && align_of::<LeF32>() == 1);
const _: () = assert!(size_of::<LeF64>() == 8 && align_of::<LeF64>() == 1);
const _: () = assert!(size_of::<RelPtr<LeU32>>() == 4);
const _: () = assert!(size_of::<RelSlice<LeU32>>() == 8);
const _: () = assert!(size_of::<RelStr>() == 8);

// ---------------------------------------------------------------------------
// EnumInt integration (`ArchivedEnum<E>`)
// ---------------------------------------------------------------------------

/// Wire-archived [`EnumInt`] wrapper whose discriminant is validated ONCE during
/// [`verify_archive`] / [`access`].
///
/// Once verified, [`ArchivedEnum::get`] returns the typed `E` infallibly in O(1).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct ArchivedEnum<E: EnumInt>(E);

impl<E: EnumInt> ArchivedEnum<E> {
    /// Wraps a valid enum value for archive encoding.
    #[inline(always)]
    #[must_use]
    pub const fn new(value: E) -> Self {
        Self(value)
    }

    /// Returns the validated enum value.
    #[inline(always)]
    #[must_use]
    pub const fn get(self) -> E {
        self.0
    }
}

impl<E> ArchiveValidate for ArchivedEnum<E>
where
    E: EnumInt,
    E::Repr: DiscriminantInt,
{
    const WIRE_SIZE: usize = E::Repr::BYTE_SIZE;
    const WIRE_ALIGN: usize = 1;
    const IS_POD: bool = false;

    #[inline]
    fn validate_at(ctx: &mut ValidationCtx<'_>, pos: usize) -> Result<(), ArchiveError> {
        ctx.check_in_bounds(pos, Self::WIRE_SIZE)?;
        let slice = read_exact_slice(ctx.bytes(), pos, Self::WIRE_SIZE)?;
        let raw = E::Repr::read_le(slice).ok_or(ArchiveError::Truncated {
            needed: Self::WIRE_SIZE,
            available: slice.len(),
        })?;
        match E::from_int(raw) {
            Ok(_) => Ok(()),
            Err(invalid) => Err(ArchiveError::InvalidDiscriminant {
                offset: pos,
                raw: invalid.raw.to_diagnostic_i128(),
                enum_name: invalid.enum_name,
            }),
        }
    }

    #[inline]
    fn read_at(bytes: &[u8], pos: usize) -> Result<Self, ArchiveError> {
        let slice = read_exact_slice(bytes, pos, Self::WIRE_SIZE)?;
        let raw = E::Repr::read_le(slice).ok_or(ArchiveError::Truncated {
            needed: Self::WIRE_SIZE,
            available: slice.len(),
        })?;
        match E::from_int(raw) {
            Ok(v) => Ok(Self(v)),
            Err(invalid) => Err(ArchiveError::InvalidDiscriminant {
                offset: pos,
                raw: invalid.raw.to_diagnostic_i128(),
                enum_name: invalid.enum_name,
            }),
        }
    }
}

impl<E> ArchiveWrite for ArchivedEnum<E>
where
    E: EnumInt,
    E::Repr: DiscriminantInt,
{
    type Archived = Self;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        let _ = alloc;
        let mut buf = [0u8; 8];
        let size = E::Repr::BYTE_SIZE;
        let slot = buf.get_mut(..size).ok_or(ArchiveError::OffsetOverflow)?;
        self.0.to_int().write_le(slot).ok_or(ArchiveError::OffsetOverflow)?;
        writer.patch_bytes(pos, slot)
    }
}

impl<E> ArchiveDecode for ArchivedEnum<E>
where
    E: EnumInt,
    E::Repr: DiscriminantInt,
{
    type Owned = E;

    #[inline]
    fn decode_at(bytes: &[u8], pos: usize) -> Result<Self::Owned, ArchiveError>
    using alloc: Alloc<'_> {
        let _ = alloc;
        Ok(Self::read_at(bytes, pos)?.get())
    }
}

// ---------------------------------------------------------------------------
// Core traits: ArchiveValidate, ArchiveWrite, ArchiveDecode
// ---------------------------------------------------------------------------

/// Verify-once validation and inline reading contract for archived wire types.
pub trait ArchiveValidate: Sized {
    /// Fixed byte size of the inline representation in the archive buffer.
    const WIRE_SIZE: usize;

    /// Required byte alignment of this type in the archive payload (power of two >= 1).
    const WIRE_ALIGN: usize = 1;

    /// Set to `true` ONLY for plain fixed-size `#[repr(wire)]` POD types with no relative
    /// pointers, no UTF-8 checks, no `bool` niche checks, and no enum discriminant checks.
    /// Enables the O(1) validation fast path in [`verify_archive`] and [`RelSlice`].
    const IS_POD: bool = false;

    /// Validates one archived instance located at byte offset `pos` in `ctx`.
    fn validate_at(ctx: &mut ValidationCtx<'_>, pos: usize) -> Result<(), ArchiveError>;

    /// Reads the inline wire value at byte offset `pos` from verified archive `bytes`.
    fn read_at(bytes: &[u8], pos: usize) -> Result<Self, ArchiveError>;
}

/// Single-pass archive serialization contract.
pub trait ArchiveWrite {
    /// Wire-archived representation emitted by [`Self::write_archive`].
    type Archived: ArchiveValidate;

    /// Serializes `self` into `writer` with its inline bytes placed at `pos` and any
    /// out-of-line children appended strictly after `pos + Self::Archived::WIRE_SIZE`.
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_>;
}

/// Opt-in materialization from a verified zero-copy archive back into an owned value.
pub trait ArchiveDecode: ArchiveValidate {
    /// Owned value produced by [`VerifiedArchive::materialize`].
    type Owned;

    /// Decodes an owned copy of the archived value at `pos` using explicit `alloc`.
    fn decode_at(bytes: &[u8], pos: usize) -> Result<Self::Owned, ArchiveError>
    using alloc: Alloc<'_>;
}

// ---------------------------------------------------------------------------
// Primitive and relative-pointer trait impls
// ---------------------------------------------------------------------------

// A byte is its own archived and materialized type. Only the integer
// representations can skip validation of individual elements in a slice.
trait WireByte: Copy {
    const ALL_BITS_VALID: bool;
    fn encode(self) -> u8;
    fn decode(raw: u8, pos: usize) -> Result<Self, ArchiveError>;
}

impl WireByte for u8 {
    const ALL_BITS_VALID: bool = true;

    fn encode(self) -> u8 {
        self
    }

    fn decode(raw: u8, _: usize) -> Result<Self, ArchiveError> {
        Ok(raw)
    }
}

impl WireByte for i8 {
    const ALL_BITS_VALID: bool = true;

    fn encode(self) -> u8 {
        u8::from_le_bytes(self.to_le_bytes())
    }

    fn decode(raw: u8, _: usize) -> Result<Self, ArchiveError> {
        Ok(Self::from_le_bytes([raw]))
    }
}

impl WireByte for bool {
    const ALL_BITS_VALID: bool = false;

    fn encode(self) -> u8 {
        u8::from(self)
    }

    fn decode(raw: u8, pos: usize) -> Result<Self, ArchiveError> {
        match raw {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(ArchiveError::InvalidBool { offset: pos, raw }),
        }
    }
}

impl<T: WireByte> ArchiveValidate for T {
    const WIRE_SIZE: usize = 1;
    const IS_POD: bool = T::ALL_BITS_VALID;

    #[inline]
    fn validate_at(ctx: &mut ValidationCtx<'_>, pos: usize) -> Result<(), ArchiveError> {
        ctx.check_in_bounds(pos, 1)?;
        if !T::ALL_BITS_VALID {
            Self::read_at(ctx.bytes(), pos)?;
        }
        Ok(())
    }

    #[inline]
    fn read_at(bytes: &[u8], pos: usize) -> Result<Self, ArchiveError> {
        let raw = bytes.get(pos).copied().ok_or(ArchiveError::Truncated {
            needed: pos.saturating_add(1),
            available: bytes.len(),
        })?;
        T::decode(raw, pos)
    }
}

impl<T: WireByte> ArchiveWrite for T {
    type Archived = Self;

    #[inline]
    fn write_archive(
        &self,
        writer: &mut ArchiveWriter,
        pos: usize,
    ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
        let _ = alloc;
        writer.patch_bytes(pos, &[self.encode()])
    }
}

impl<T: WireByte> ArchiveDecode for T {
    type Owned = Self;

    #[inline]
    fn decode_at(bytes: &[u8], pos: usize) -> Result<Self::Owned, ArchiveError>
    using alloc: Alloc<'_> {
        let _ = alloc;
        Self::read_at(bytes, pos)
    }
}

impl<T: ArchiveValidate> ArchiveValidate for RelPtr<T> {
    const WIRE_SIZE: usize = 4;
    const WIRE_ALIGN: usize = 1;
    const IS_POD: bool = false;

    fn validate_at(ctx: &mut ValidationCtx<'_>, pos: usize) -> Result<(), ArchiveError> {
        ctx.check_in_bounds(pos, Self::WIRE_SIZE)?;
        let ptr = Self::read_at(ctx.bytes(), pos)?;
        let target = ptr.resolve_pos(pos, ctx.payload_end())?;
        ctx.claim_region(pos, target, T::WIRE_SIZE, T::WIRE_ALIGN)?;
        if T::IS_POD {
            return Ok(());
        }
        ctx.enter_nested(|nested| T::validate_at(nested, target))
    }

    #[inline]
    fn read_at(bytes: &[u8], pos: usize) -> Result<Self, ArchiveError> {
        let raw = read_exact_array::<4>(bytes, pos)?;
        Ok(Self::from_le_bytes(raw))
    }
}

impl<T: ArchiveValidate> ArchiveValidate for RelSlice<T> {
    const WIRE_SIZE: usize = 8;
    const WIRE_ALIGN: usize = 1;
    const IS_POD: bool = false;

    fn validate_at(ctx: &mut ValidationCtx<'_>, pos: usize) -> Result<(), ArchiveError> {
        ctx.check_in_bounds(pos, Self::WIRE_SIZE)?;
        let rel = Self::read_at(ctx.bytes(), pos)?;
        let len = usize::try_from(rel.len())?;
        if len == 0 {
            if rel.rel_offset() != 0 {
                return Err(if rel.rel_offset() < 0 {
                    ArchiveError::NegativeRelOffset {
                        field_pos: pos,
                        rel_offset: rel.rel_offset(),
                    }
                } else {
                    ArchiveError::OutOfBounds { offset: pos, len: 0, limit: ctx.payload_end() }
                });
            }
            return Ok(());
        }
        let target = resolve_forward_offset(pos, rel.rel_offset(), ctx.payload_end())?;
        let byte_len = len
            .checked_mul(T::WIRE_SIZE)
            .ok_or(ArchiveError::OffsetOverflow)?;
        ctx.claim_region(pos, target, byte_len, T::WIRE_ALIGN)?;
        if T::IS_POD {
            return Ok(());
        }
        ctx.enter_nested(|nested| {
            for i in 0..len {
                let elem_offset = i
                    .checked_mul(T::WIRE_SIZE)
                    .and_then(|off| target.checked_add(off))
                    .ok_or(ArchiveError::OffsetOverflow)?;
                T::validate_at(nested, elem_offset)?;
            }
            Ok(())
        })
    }

    #[inline]
    fn read_at(bytes: &[u8], pos: usize) -> Result<Self, ArchiveError> {
        let raw = read_exact_array::<8>(bytes, pos)?;
        Ok(Self::from_le_bytes(raw))
    }
}

impl ArchiveValidate for RelStr {
    const WIRE_SIZE: usize = 8;
    const WIRE_ALIGN: usize = 1;
    const IS_POD: bool = false;

    fn validate_at(ctx: &mut ValidationCtx<'_>, pos: usize) -> Result<(), ArchiveError> {
        ctx.check_in_bounds(pos, Self::WIRE_SIZE)?;
        let rel = Self::read_at(ctx.bytes(), pos)?;
        let len = usize::try_from(rel.len())?;
        if len == 0 {
            if rel.rel_offset() != 0 {
                return Err(if rel.rel_offset() < 0 {
                    ArchiveError::NegativeRelOffset {
                        field_pos: pos,
                        rel_offset: rel.rel_offset(),
                    }
                } else {
                    ArchiveError::OutOfBounds { offset: pos, len: 0, limit: ctx.payload_end() }
                });
            }
            return Ok(());
        }
        let target = resolve_forward_offset(pos, rel.rel_offset(), ctx.payload_end())?;
        ctx.claim_region(pos, target, len, 1)?;
        let raw = read_exact_slice(ctx.bytes(), target, len)?;
        if let Err(err) = core::str::from_utf8(raw) {
            return Err(ArchiveError::InvalidUtf8 {
                offset: target,
                len,
                valid_up_to: err.valid_up_to(),
            });
        }
        Ok(())
    }

    #[inline]
    fn read_at(bytes: &[u8], pos: usize) -> Result<Self, ArchiveError> {
        let raw = read_exact_array::<8>(bytes, pos)?;
        Ok(Self::from_le_bytes(raw))
    }
}

// ---------------------------------------------------------------------------
// Header & Validation Context
// ---------------------------------------------------------------------------

/// Decoded 24-byte `BZAR01` archive header.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ArchiveHeader {
    /// Header flags (`FLAG_HAS_DIGEST`).
    pub flags: u16,
    /// Byte offset of the root archived value from the start of the buffer.
    pub root_offset: u32,
    /// Byte length of the payload region immediately following the 24-byte header.
    pub payload_len: u32,
    /// Optional 64-bit BLAKE3 integrity digest (0 when `FLAG_HAS_DIGEST` is unset).
    pub digest64: u64,
}

impl ArchiveHeader {
    /// Returns `true` iff this archive carries a 64-bit BLAKE3 integrity digest.
    #[inline]
    #[must_use]
    pub const fn has_digest(&self) -> bool {
        (self.flags & FLAG_HAS_DIGEST) != 0
    }

    /// Parses and validates the 24-byte `BZAR01` header (including optional BLAKE3 digest).
    pub fn parse_and_verify(bytes: &[u8]) -> Result<Self, ArchiveError> {
        if bytes.len() < ARCHIVE_HEADER_LEN {
            return Err(ArchiveError::Truncated {
                needed: ARCHIVE_HEADER_LEN,
                available: bytes.len(),
            });
        }
        let magic = bytes.get(..6).ok_or(ArchiveError::BadMagic)?;
        if magic != ARCHIVE_MAGIC {
            return Err(ArchiveError::BadMagic);
        }
        let flags = read_le_u16(bytes, 6)?;
        if (flags & !KNOWN_FLAGS_MASK) != 0 {
            return Err(ArchiveError::UnsupportedFlags { flags });
        }
        let root_offset = read_le_u32(bytes, 8)?;
        let payload_len = read_le_u32(bytes, 12)?;
        let digest64 = read_le_u64(bytes, 16)?;

        let payload_len_usize = usize::try_from(payload_len)?;
        let total_needed = ARCHIVE_HEADER_LEN
            .checked_add(payload_len_usize)
            .ok_or(ArchiveError::OffsetOverflow)?;
        if bytes.len() < total_needed {
            return Err(ArchiveError::Truncated {
                needed: total_needed,
                available: bytes.len(),
            });
        }

        if (flags & FLAG_HAS_DIGEST) != 0 {
            let payload = bytes
                .get(ARCHIVE_HEADER_LEN..total_needed)
                .ok_or(ArchiveError::Truncated {
                    needed: total_needed,
                    available: bytes.len(),
                })?;
            let computed = compute_digest64(flags, root_offset, payload_len, payload);
            if computed != digest64 {
                return Err(ArchiveError::DigestMismatch {
                    expected: digest64,
                    actual: computed,
                });
            }
        }

        Ok(Self { flags, root_offset, payload_len, digest64 })
    }
}

/// Zero-allocation verify-once validation state enforcing strictly forward, in-bounds,
/// aligned, non-overlapping relative pointer targets and bounded nesting depth.
pub struct ValidationCtx<'a> {
    bytes: &'a [u8],
    payload_start: usize,
    payload_end: usize,
    high_water: usize,
    depth: usize,
}

impl<'a> ValidationCtx<'a> {
    #[inline]
    fn new(bytes: &'a [u8], payload_start: usize, payload_end: usize, high_water: usize) -> Self {
        Self { bytes, payload_start, payload_end, high_water, depth: 0 }
    }

    /// Borrows the verified archive byte buffer (`bytes.len() == payload_end`).
    #[inline]
    #[must_use]
    pub fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Exclusive end byte offset of the verified payload region.
    #[inline]
    #[must_use]
    pub const fn payload_end(&self) -> usize {
        self.payload_end
    }

    /// Verifies that `[offset..offset + len)` falls inside the archive payload.
    #[inline]
    pub fn check_in_bounds(&self, offset: usize, len: usize) -> Result<(), ArchiveError> {
        let Some(end) = offset.checked_add(len) else {
            return Err(ArchiveError::OutOfBounds {
                offset,
                len,
                limit: self.payload_end,
            });
        };
        if offset < self.payload_start || end > self.payload_end {
            return Err(ArchiveError::OutOfBounds {
                offset,
                len,
                limit: self.payload_end,
            });
        }
        Ok(())
    }

    /// Claims a strictly forward, aligned, non-overlapping target byte range `[start..start + len)`
    /// in O(1) time and O(1) space.
    pub fn claim_region(
        &mut self,
        field_pos: usize,
        start: usize,
        len: usize,
        align: usize,
    ) -> Result<(), ArchiveError> {
        if align == 0 || !align.is_power_of_two() || start % align != 0 {
            return Err(ArchiveError::MisalignedTarget { offset: start, align });
        }
        self.check_in_bounds(start, len)?;
        if start < self.high_water {
            return Err(ArchiveError::OverlappingRegion {
                field_pos,
                target_start: start,
                high_water: self.high_water,
            });
        }
        let end = start.checked_add(len).ok_or(ArchiveError::OffsetOverflow)?;
        self.high_water = end;
        Ok(())
    }

    /// Enters one level of relative-pointer indirection, rejecting chains deeper than
    /// [`MAX_ARCHIVE_DEPTH`].
    pub fn enter_nested<R>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<R, ArchiveError>,
    ) -> Result<R, ArchiveError> {
        if self.depth >= MAX_ARCHIVE_DEPTH {
            return Err(ArchiveError::DepthExceeded { max_depth: MAX_ARCHIVE_DEPTH });
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }
}

// ---------------------------------------------------------------------------
// VerifiedArchive<'a, T>, ArchiveRef<'a, T>, ArchivedSliceView<'a, T>
// ---------------------------------------------------------------------------

/// Proof-carrying zero-copy view of a validated archive buffer.
///
/// Constructed exclusively by [`verify_archive`] (and its alias [`access`]), which runs full
/// header, digest, alignment, non-overlapping relative pointer, UTF-8, and enum discriminant
/// verification ONCE up front with zero allocations.
#[blaze::verified_by(verify_archive)]
#[derive(Clone, Copy)]
pub struct VerifiedArchive<'a, T> {
    bytes: &'a [u8],
    header: ArchiveHeader,
    payload_end: usize,
    root_offset: usize,
    root: T,
}

impl<'a, T> VerifiedArchive<'a, T> {
    /// Returns the verified `BZAR01` archive header.
    #[inline]
    #[must_use]
    pub const fn header(&self) -> ArchiveHeader {
        self.header
    }

    /// Borrows the exact verified archive buffer (`HEADER_LEN + payload_len` bytes).
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Borrows the verified payload bytes following the 24-byte header.
    #[inline]
    #[must_use]
    pub fn payload(&self) -> &'a [u8] {
        self.bytes.get(ARCHIVE_HEADER_LEN..self.payload_end).unwrap_or(&[])
    }

    /// Byte offset of the root `T` within [`Self::as_bytes`].
    #[inline]
    #[must_use]
    pub const fn root_offset(&self) -> usize {
        self.root_offset
    }

    /// O(1) typed reference to the verified inline root value.
    #[inline]
    #[must_use]
    pub const fn root(&self) -> &T {
        &self.root
    }

    /// Returns a positional [`ArchiveRef`] anchored at the root value for resolving relative
    /// fields (`RelStr`, `RelSlice`, `RelPtr`) with zero copies.
    #[inline]
    #[must_use]
    pub fn as_ref_view(&self) -> ArchiveRef<'a, T>
    where
        T: Copy,
    {
        ArchiveRef {
            bytes: self.bytes,
            payload_end: self.payload_end,
            pos: self.root_offset,
            value: self.root,
        }
    }

    /// Resolves a [`RelStr`] field located at `field_offset` bytes inside the root struct in O(1)
    /// with zero copies and zero allocations.
    #[inline]
    pub fn resolve_str(&self, rel: RelStr, field_offset: usize) -> Result<&'a str, ArchiveError> {
        let field_pos = self
            .root_offset
            .checked_add(field_offset)
            .ok_or(ArchiveError::OffsetOverflow)?;
        resolve_str_at(self.bytes, self.payload_end, field_pos, rel)
    }

    /// Resolves a [`RelSlice<E>`] field located at `field_offset` bytes inside the root struct in
    /// O(1) with zero copies and zero allocations.
    #[inline]
    pub fn resolve_slice<E: ArchiveValidate>(
        &self,
        rel: RelSlice<E>,
        field_offset: usize,
    ) -> Result<ArchivedSliceView<'a, E>, ArchiveError> {
        let field_pos = self
            .root_offset
            .checked_add(field_offset)
            .ok_or(ArchiveError::OffsetOverflow)?;
        resolve_slice_at(self.bytes, self.payload_end, field_pos, rel)
    }

    /// Resolves a [`RelPtr<U>`] field located at `field_offset` bytes inside the root struct in
    /// O(1) with zero copies and zero allocations.
    #[inline]
    pub fn resolve_ptr<U: ArchiveValidate>(
        &self,
        rel: RelPtr<U>,
        field_offset: usize,
    ) -> Result<ArchiveRef<'a, U>, ArchiveError> {
        let field_pos = self
            .root_offset
            .checked_add(field_offset)
            .ok_or(ArchiveError::OffsetOverflow)?;
        resolve_ptr_at(self.bytes, self.payload_end, field_pos, rel)
    }
}

impl<T: ArchiveDecode> VerifiedArchive<'_, T> {
    /// Opts into materializing an owned copy of the verified archive using explicit `alloc`.
    #[inline]
    pub fn materialize(&self) -> Result<T::Owned, ArchiveError> using alloc: Alloc<'_> {
        T::decode_at(self.bytes, self.root_offset)
    }
}

impl<T: fmt::Debug> fmt::Debug for VerifiedArchive<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedArchive")
            .field("header", &self.header)
            .field("root_offset", &self.root_offset)
            .field("root", &self.root)
            .finish()
    }
}

/// Zero-copy positional view of a verified archived value `T` at byte offset `pos`.
#[derive(Clone, Copy)]
pub struct ArchiveRef<'a, T> {
    bytes: &'a [u8],
    payload_end: usize,
    pos: usize,
    value: T,
}

impl<'a, T> ArchiveRef<'a, T> {
    /// Returns a reference to the inline archived value.
    #[inline]
    #[must_use]
    pub const fn get(&self) -> &T {
        &self.value
    }

    /// Byte position of this value in the archive buffer.
    #[inline]
    #[must_use]
    pub const fn pos(&self) -> usize {
        self.pos
    }

    /// Resolves a [`RelStr`] field at byte offset `field_offset` within `self` in O(1).
    #[inline]
    pub fn field_str(&self, rel: RelStr, field_offset: usize) -> Result<&'a str, ArchiveError> {
        let field_pos = self
            .pos
            .checked_add(field_offset)
            .ok_or(ArchiveError::OffsetOverflow)?;
        resolve_str_at(self.bytes, self.payload_end, field_pos, rel)
    }

    /// Resolves a [`RelSlice<E>`] field at byte offset `field_offset` within `self` in O(1).
    #[inline]
    pub fn field_slice<E: ArchiveValidate>(
        &self,
        rel: RelSlice<E>,
        field_offset: usize,
    ) -> Result<ArchivedSliceView<'a, E>, ArchiveError> {
        let field_pos = self
            .pos
            .checked_add(field_offset)
            .ok_or(ArchiveError::OffsetOverflow)?;
        resolve_slice_at(self.bytes, self.payload_end, field_pos, rel)
    }

    /// Resolves a [`RelPtr<U>`] field at byte offset `field_offset` within `self` in O(1).
    #[inline]
    pub fn field_ptr<U: ArchiveValidate>(
        &self,
        rel: RelPtr<U>,
        field_offset: usize,
    ) -> Result<ArchiveRef<'a, U>, ArchiveError> {
        let field_pos = self
            .pos
            .checked_add(field_offset)
            .ok_or(ArchiveError::OffsetOverflow)?;
        resolve_ptr_at(self.bytes, self.payload_end, field_pos, rel)
    }
}

impl<T: fmt::Debug> fmt::Debug for ArchiveRef<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ArchiveRef")
            .field("pos", &self.pos)
            .field("value", &self.value)
            .finish()
    }
}

/// Zero-copy O(1)-indexable view over a verified [`RelSlice<E>`].
pub struct ArchivedSliceView<'a, E> {
    bytes: &'a [u8],
    payload_end: usize,
    base_pos: usize,
    len: usize,
    _marker: PhantomData<fn() -> E>,
}

impl<E> Copy for ArchivedSliceView<'_, E> {}

impl<E> Clone for ArchivedSliceView<'_, E> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, E: ArchiveValidate> ArchivedSliceView<'a, E> {
    /// Number of archived elements in this slice.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff this slice has 0 elements.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Raw verified wire bytes backing all elements in this slice.
    #[inline]
    #[must_use]
    pub fn as_raw_bytes(&self) -> &'a [u8] {
        let byte_len = self.len.saturating_mul(E::WIRE_SIZE);
        let end = self.base_pos.saturating_add(byte_len);
        self.bytes.get(self.base_pos..end).unwrap_or(&[])
    }

    /// Reads element `index` in O(1), returning `None` if `index >= self.len()`.
    #[inline]
    #[must_use]
    pub fn get(&self, index: usize) -> Option<E> {
        if index >= self.len {
            return None;
        }
        let elem_pos = index
            .checked_mul(E::WIRE_SIZE)
            .and_then(|off| self.base_pos.checked_add(off))?;
        if let Ok(value) = E::read_at(self.bytes, elem_pos) {
            Some(value)
        } else {
            None
        }
    }

    /// Returns a positional [`ArchiveRef`] to element `index` (enabling nested relative fields).
    #[inline]
    #[must_use]
    pub fn get_ref(&self, index: usize) -> Option<ArchiveRef<'a, E>> {
        if index >= self.len {
            return None;
        }
        let elem_pos = index
            .checked_mul(E::WIRE_SIZE)
            .and_then(|off| self.base_pos.checked_add(off))?;
        let value = if let Ok(v) = E::read_at(self.bytes, elem_pos) {
            v
        } else {
            return None;
        };
        Some(ArchiveRef {
            bytes: self.bytes,
            payload_end: self.payload_end,
            pos: elem_pos,
            value,
        })
    }

    /// Zero-allocation double-ended iterator over elements of this slice.
    #[inline]
    #[must_use]
    pub const fn iter(&self) -> ArchivedSliceIter<'a, E> {
        ArchivedSliceIter { view: *self, front: 0, back: self.len }
    }
}

/// Zero-allocation iterator over an [`ArchivedSliceView<'a, E>`].
pub struct ArchivedSliceIter<'a, E> {
    view: ArchivedSliceView<'a, E>,
    front: usize,
    back: usize,
}

impl<E: ArchiveValidate> Iterator for ArchivedSliceIter<'_, E> {
    type Item = E;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        let item = self.view.get(self.front)?;
        self.front += 1;
        Some(item)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.back.saturating_sub(self.front);
        (rem, Some(rem))
    }
}

impl<E: ArchiveValidate> DoubleEndedIterator for ArchivedSliceIter<'_, E> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        self.back -= 1;
        self.view.get(self.back)
    }
}

impl<E: ArchiveValidate> ExactSizeIterator for ArchivedSliceIter<'_, E> {
    #[inline]
    fn len(&self) -> usize {
        self.back.saturating_sub(self.front)
    }
}

impl<E: ArchiveValidate> FusedIterator for ArchivedSliceIter<'_, E> {}

// ---------------------------------------------------------------------------
// Verify-once entry points: verify_archive::<T>(bytes) & access::<T>(bytes)
// ---------------------------------------------------------------------------

/// Verifies an archive buffer ONCE and mints a zero-copy [`VerifiedArchive<'a, T>`] with
/// **zero heap allocations**.
///
/// - Checks `BZAR01` magic, flags, buffer length, and optional 64-bit BLAKE3 digest.
/// - Slices strictly to `..HEADER_LEN + payload_len` so unverified trailing bytes are never
///   visible to validators or readers.
/// - For plain `#[repr(wire)]` POD types (`T::IS_POD == true`), takes an O(1) alignment + bounds
///   fast path without traversing a validation tree.
/// - For rich types with relative pointers, strings, slices, or enums, validates every target
///   region (strictly forward, in-bounds, aligned, non-overlapping), UTF-8 string, and enum
///   discriminant once up front.
pub fn verify_archive<'a, T: ArchiveValidate>(
    bytes: &'a [u8],
) -> Result<VerifiedArchive<'a, T>, ArchiveError> {
    let header = ArchiveHeader::parse_and_verify(bytes)?;
    let root_offset = usize::try_from(header.root_offset)?;
    let payload_len = usize::try_from(header.payload_len)?;
    let payload_end = ARCHIVE_HEADER_LEN
        .checked_add(payload_len)
        .ok_or(ArchiveError::OffsetOverflow)?;
    let verified_bytes = bytes.get(..payload_end).ok_or(ArchiveError::Truncated {
        needed: payload_end,
        available: bytes.len(),
    })?;

    if T::WIRE_ALIGN == 0
        || !T::WIRE_ALIGN.is_power_of_two()
        || root_offset % T::WIRE_ALIGN != 0
    {
        return Err(ArchiveError::MisalignedTarget { offset: root_offset, align: T::WIRE_ALIGN });
    }
    let root_end = root_offset
        .checked_add(T::WIRE_SIZE)
        .ok_or(ArchiveError::OffsetOverflow)?;
    if root_offset < ARCHIVE_HEADER_LEN || root_end > payload_end {
        return Err(ArchiveError::OutOfBounds {
            offset: root_offset,
            len: T::WIRE_SIZE,
            limit: payload_end,
        });
    }

    if !T::IS_POD {
        let mut ctx = ValidationCtx::new(verified_bytes, ARCHIVE_HEADER_LEN, payload_end, root_end);
        T::validate_at(&mut ctx, root_offset)?;
    }

    let root = T::read_at(verified_bytes, root_offset)?;
    Ok(VerifiedArchive {
        bytes: verified_bytes,
        header,
        payload_end,
        root_offset,
        root,
    })
}

/// Alias for [`verify_archive`]: verifies `bytes` once and returns a zero-copy
/// [`VerifiedArchive<'a, T>`] with zero allocations.
#[inline]
pub fn access<'a, T: ArchiveValidate>(
    bytes: &'a [u8],
) -> Result<VerifiedArchive<'a, T>, ArchiveError> {
    verify_archive(bytes)
}

// ---------------------------------------------------------------------------
// Single-pass ArchiveBuf & ArchiveWriter (zero stored allocator)
// ---------------------------------------------------------------------------

/// Owned archive byte buffer backed by a zero-stored-allocator `CapVec<u8>`.
///
/// Release via [`ArchiveBuf::free`] or [`DropWith<Alloc<'_>>`].
pub struct ArchiveBuf {
    bytes: CapVec<u8>,
}

impl ArchiveBuf {
    /// Borrows the complete serialized `BZAR01` archive bytes.
    #[inline]
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Mutably borrows the archive bytes (useful for negative tampering tests).
    #[inline]
    #[must_use]
    pub fn as_mut_bytes(&mut self) -> &mut [u8] {
        self.bytes.as_mut_slice()
    }

    /// Total length of the archive buffer in bytes (including the 24-byte `BZAR01` header).
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Returns `true` iff the buffer is empty.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Releases the backing buffer into `alloc`.
    #[inline]
    pub fn free(self) using alloc: Alloc<'_> {
        self.bytes.free();
    }
}

impl DropWith<Alloc<'_>> for ArchiveBuf {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.bytes.drop_with(alloc);
    }
}

impl fmt::Debug for ArchiveBuf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ArchiveBuf").field("len", &self.bytes.len()).finish()
    }
}

/// Single-pass relative-pointer archive writer emitting deterministic zeroed padding and a
/// 24-byte `BZAR01` header (with optional 64-bit BLAKE3 digest).
pub struct ArchiveWriter {
    bytes: CapVec<u8>,
    with_digest: bool,
}

impl ArchiveWriter {
    /// Opens a fresh archive writer reserving the 24-byte `BZAR01` header.
    pub fn begin(with_digest: bool) -> Result<Self, ArchiveError> using alloc: Alloc<'_> {
        let mut bytes = LinearGuard::new(
            CapVec::<u8>::new(),
            move |v: CapVec<u8>| with alloc = alloc { v.free() },
        );
        bytes.try_resize(ARCHIVE_HEADER_LEN, 0u8)?;
        Ok(Self { bytes: LinearGuard::dismiss(bytes), with_digest })
    }

    /// Current write cursor position from byte 0 of the archive buffer.
    #[inline]
    #[must_use]
    pub fn pos(&self) -> usize {
        self.bytes.len()
    }

    /// Appends deterministic zeroed padding bytes until `self.pos()` is a multiple of `align`.
    pub fn align_to(&mut self, align: usize) -> Result<usize, ArchiveError> using alloc: Alloc<'_> {
        if align == 0 || !align.is_power_of_two() {
            return Err(ArchiveError::MisalignedTarget { offset: self.bytes.len(), align });
        }
        let len = self.bytes.len();
        if len % align != 0 {
            let pad = align - (len % align);
            let new_len = len.checked_add(pad).ok_or(ArchiveError::OffsetOverflow)?;
            self.bytes.try_resize(new_len, 0u8)?;
        }
        Ok(self.bytes.len())
    }

    /// Aligns to `align` and reserves `size` zero-initialized bytes, returning the start offset.
    pub fn reserve_aligned(
        &mut self,
        size: usize,
        align: usize,
    ) -> Result<usize, ArchiveError> using alloc: Alloc<'_> {
        let start = self.align_to(align)?;
        let end = start.checked_add(size).ok_or(ArchiveError::OffsetOverflow)?;
        self.bytes.try_resize(end, 0u8)?;
        Ok(start)
    }

    /// Appends `src` verbatim and returns its starting byte offset.
    pub fn write_bytes(&mut self, src: &[u8]) -> Result<usize, ArchiveError> using alloc: Alloc<'_> {
        let start = self.bytes.len();
        self.bytes.try_extend_from_slice(src)?;
        Ok(start)
    }

    /// Overwrites an already-reserved byte range `[pos..pos + src.len())`.
    pub fn patch_bytes(&mut self, pos: usize, src: &[u8]) -> Result<(), ArchiveError> {
        let end = pos.checked_add(src.len()).ok_or(ArchiveError::OffsetOverflow)?;
        let limit = self.bytes.len();
        let slot = self.bytes.as_mut_slice().get_mut(pos..end).ok_or(ArchiveError::OutOfBounds {
            offset: pos,
            len: src.len(),
            limit,
        })?;
        slot.copy_from_slice(src);
        Ok(())
    }

    /// Appends a UTF-8 string out-of-line and returns a [`RelStr`] relative to `field_pos`.
    pub fn write_str_rel(
        &mut self,
        field_pos: usize,
        text: &str,
    ) -> Result<RelStr, ArchiveError> using alloc: Alloc<'_> {
        if text.is_empty() {
            return Ok(RelStr::empty());
        }
        let target = self.write_bytes(text.as_bytes())?;
        let rel = checked_forward_rel(field_pos, target)?;
        let len = u32::try_from(text.len())?;
        Ok(RelStr::new(rel, len))
    }

    /// Appends a contiguous slice of `items` out-of-line (with deterministic zeroed alignment
    /// padding) and returns a [`RelSlice<T::Archived>`] relative to `field_pos`.
    pub fn write_slice_rel<T: ArchiveWrite>(
        &mut self,
        field_pos: usize,
        items: &[T],
    ) -> Result<RelSlice<T::Archived>, ArchiveError> using alloc: Alloc<'_> {
        if items.is_empty() {
            return Ok(RelSlice::empty());
        }
        let elem_size = T::Archived::WIRE_SIZE;
        let elem_align = T::Archived::WIRE_ALIGN;
        let total_bytes = items
            .len()
            .checked_mul(elem_size)
            .ok_or(ArchiveError::OffsetOverflow)?;
        let target = self.reserve_aligned(total_bytes, elem_align)?;
        for (i, item) in items.iter().enumerate() {
            let elem_pos = i
                .checked_mul(elem_size)
                .and_then(|off| target.checked_add(off))
                .ok_or(ArchiveError::OffsetOverflow)?;
            item.write_archive(self, elem_pos)?;
        }
        let rel = checked_forward_rel(field_pos, target)?;
        let len = u32::try_from(items.len())?;
        Ok(RelSlice::new(rel, len))
    }

    /// Appends `value` out-of-line (with deterministic zeroed alignment padding) and returns a
    /// [`RelPtr<T::Archived>`] relative to `field_pos`.
    pub fn write_ptr_rel<T: ArchiveWrite>(
        &mut self,
        field_pos: usize,
        value: &T,
    ) -> Result<RelPtr<T::Archived>, ArchiveError> using alloc: Alloc<'_> {
        let target = self.reserve_aligned(T::Archived::WIRE_SIZE, T::Archived::WIRE_ALIGN)?;
        value.write_archive(self, target)?;
        let rel = checked_forward_rel(field_pos, target)?;
        Ok(RelPtr::new(rel))
    }

    /// Finalizes the `BZAR01` header (and optional 64-bit BLAKE3 digest) and yields [`ArchiveBuf`].
    pub fn finish(self, root_offset: usize) -> Result<ArchiveBuf, ArchiveError>
    using alloc: Alloc<'_>
    {
        let mut bytes = LinearGuard::new(
            self.bytes,
            move |v: CapVec<u8>| with alloc = alloc { v.free() },
        );
        let total_len = bytes.len();
        if total_len < ARCHIVE_HEADER_LEN {
            return Err(ArchiveError::Truncated {
                needed: ARCHIVE_HEADER_LEN,
                available: total_len,
            });
        }
        if root_offset < ARCHIVE_HEADER_LEN || root_offset > total_len {
            return Err(ArchiveError::OutOfBounds {
                offset: root_offset,
                len: 0,
                limit: total_len,
            });
        }
        let payload_len_usize = total_len - ARCHIVE_HEADER_LEN;
        let payload_len = u32::try_from(payload_len_usize)?;
        let root_off_u32 = u32::try_from(root_offset)?;
        let flags: u16 = if self.with_digest { FLAG_HAS_DIGEST } else { 0 };
        let digest64 = if self.with_digest {
            let payload = bytes
                .as_slice()
                .get(ARCHIVE_HEADER_LEN..total_len)
                .ok_or(ArchiveError::Truncated {
                    needed: total_len,
                    available: total_len,
                })?;
            compute_digest64(flags, root_off_u32, payload_len, payload)
        } else {
            0
        };

        let mut hdr = [0u8; ARCHIVE_HEADER_LEN];
        hdr[0..6].copy_from_slice(&ARCHIVE_MAGIC);
        hdr[6..8].copy_from_slice(&flags.to_le_bytes());
        hdr[8..12].copy_from_slice(&root_off_u32.to_le_bytes());
        hdr[12..16].copy_from_slice(&payload_len.to_le_bytes());
        hdr[16..24].copy_from_slice(&digest64.to_le_bytes());
        let dst = bytes.as_mut_slice().get_mut(0..ARCHIVE_HEADER_LEN).ok_or(
            ArchiveError::Truncated { needed: ARCHIVE_HEADER_LEN, available: total_len },
        )?;
        dst.copy_from_slice(&hdr);
        Ok(ArchiveBuf { bytes: LinearGuard::dismiss(bytes) })
    }
}

impl DropWith<Alloc<'_>> for ArchiveWriter {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.bytes.drop_with(alloc);
    }
}

/// Serializes `value` into a self-contained `BZAR01` [`ArchiveBuf`] in a single pass.
pub fn to_archive<T: ArchiveWrite>(
    value: &T,
    with_digest: bool,
) -> Result<ArchiveBuf, ArchiveError> using alloc: Alloc<'_> {
    let mut writer = LinearGuard::new(
        ArchiveWriter::begin(with_digest)?,
        move |w: ArchiveWriter| w.drop_with(alloc),
    );
    let root_pos = writer.reserve_aligned(T::Archived::WIRE_SIZE, T::Archived::WIRE_ALIGN)?;
    value.write_archive(&mut writer, root_pos)?;
    LinearGuard::dismiss(writer).finish(root_pos)
}

// ---------------------------------------------------------------------------
// Internal helpers (zero `as` casts, zero panicking indexing)
// ---------------------------------------------------------------------------

#[inline]
fn read_exact_slice(bytes: &[u8], pos: usize, len: usize) -> Result<&[u8], ArchiveError> {
    let end = pos.checked_add(len).ok_or(ArchiveError::OffsetOverflow)?;
    bytes.get(pos..end).ok_or(ArchiveError::Truncated {
        needed: end,
        available: bytes.len(),
    })
}

#[inline]
fn read_exact_array<const N: usize>(bytes: &[u8], pos: usize) -> Result<[u8; N], ArchiveError> {
    let slice = read_exact_slice(bytes, pos, N)?;
    let (&raw, _) = slice.split_first_chunk::<N>().ok_or(ArchiveError::Truncated {
        needed: pos.saturating_add(N),
        available: bytes.len(),
    })?;
    Ok(raw)
}

#[inline]
fn read_le_u16(bytes: &[u8], pos: usize) -> Result<u16, ArchiveError> {
    Ok(u16::from_le_bytes(read_exact_array::<2>(bytes, pos)?))
}

#[inline]
fn read_le_u32(bytes: &[u8], pos: usize) -> Result<u32, ArchiveError> {
    Ok(u32::from_le_bytes(read_exact_array::<4>(bytes, pos)?))
}

#[inline]
fn read_le_u64(bytes: &[u8], pos: usize) -> Result<u64, ArchiveError> {
    Ok(u64::from_le_bytes(read_exact_array::<8>(bytes, pos)?))
}

#[inline]
fn compute_digest64(flags: u16, root_offset: u32, payload_len: u32, payload: &[u8]) -> u64 {
    let mut hasher = Blake3::new_derive_key(DIGEST_DOMAIN);
    hasher.update(&flags.to_le_bytes());
    hasher.update(&root_offset.to_le_bytes());
    hasher.update(&payload_len.to_le_bytes());
    hasher.update(payload);
    let full = hasher.finalize();
    u64::from_le_bytes([
        full[0], full[1], full[2], full[3], full[4], full[5], full[6], full[7],
    ])
}

#[inline]
fn checked_forward_rel(field_pos: usize, target_pos: usize) -> Result<i32, ArchiveError> {
    let diff = target_pos
        .checked_sub(field_pos)
        .ok_or(ArchiveError::OffsetOverflow)?;
    if diff == 0 {
        return Err(ArchiveError::CyclicPointer { field_pos });
    }
    Ok(i32::try_from(diff)?)
}

#[inline]
fn resolve_forward_offset(
    field_pos: usize,
    rel_offset: i32,
    limit: usize,
) -> Result<usize, ArchiveError> {
    if rel_offset < 0 {
        return Err(ArchiveError::NegativeRelOffset { field_pos, rel_offset });
    }
    if rel_offset == 0 {
        return Err(ArchiveError::CyclicPointer { field_pos });
    }
    let delta = usize::try_from(rel_offset)?;
    let target = field_pos
        .checked_add(delta)
        .ok_or(ArchiveError::OutOfBounds { offset: field_pos, len: delta, limit })?;
    if target > limit {
        return Err(ArchiveError::OutOfBounds { offset: target, len: 0, limit });
    }
    Ok(target)
}

#[inline]
fn resolve_str_at<'a>(
    bytes: &'a [u8],
    payload_end: usize,
    field_pos: usize,
    rel: RelStr,
) -> Result<&'a str, ArchiveError> {
    let len = usize::try_from(rel.len())?;
    if len == 0 {
        return Ok("");
    }
    let target = resolve_forward_offset(field_pos, rel.rel_offset(), payload_end)?;
    let end = target.checked_add(len).ok_or(ArchiveError::OffsetOverflow)?;
    if end > payload_end {
        return Err(ArchiveError::OutOfBounds { offset: target, len, limit: payload_end });
    }
    let raw = read_exact_slice(bytes, target, len)?;
    match core::str::from_utf8(raw) {
        Ok(text) => Ok(text),
        Err(err) => Err(ArchiveError::InvalidUtf8 {
            offset: target,
            len,
            valid_up_to: err.valid_up_to(),
        }),
    }
}

#[inline]
fn resolve_slice_at<'a, E: ArchiveValidate>(
    bytes: &'a [u8],
    payload_end: usize,
    field_pos: usize,
    rel: RelSlice<E>,
) -> Result<ArchivedSliceView<'a, E>, ArchiveError> {
    let len = usize::try_from(rel.len())?;
    if len == 0 {
        return Ok(ArchivedSliceView {
            bytes,
            payload_end,
            base_pos: ARCHIVE_HEADER_LEN,
            len: 0,
            _marker: PhantomData,
        });
    }
    let target = resolve_forward_offset(field_pos, rel.rel_offset(), payload_end)?;
    let byte_len = len
        .checked_mul(E::WIRE_SIZE)
        .ok_or(ArchiveError::OffsetOverflow)?;
    let end = target
        .checked_add(byte_len)
        .ok_or(ArchiveError::OffsetOverflow)?;
    if end > payload_end {
        return Err(ArchiveError::OutOfBounds {
            offset: target,
            len: byte_len,
            limit: payload_end,
        });
    }
    Ok(ArchivedSliceView {
        bytes,
        payload_end,
        base_pos: target,
        len,
        _marker: PhantomData,
    })
}

#[inline]
fn resolve_ptr_at<'a, U: ArchiveValidate>(
    bytes: &'a [u8],
    payload_end: usize,
    field_pos: usize,
    rel: RelPtr<U>,
) -> Result<ArchiveRef<'a, U>, ArchiveError> {
    let target = resolve_forward_offset(field_pos, rel.rel_offset(), payload_end)?;
    let end = target
        .checked_add(U::WIRE_SIZE)
        .ok_or(ArchiveError::OffsetOverflow)?;
    if end > payload_end {
        return Err(ArchiveError::OutOfBounds {
            offset: target,
            len: U::WIRE_SIZE,
            limit: payload_end,
        });
    }
    let value = U::read_at(bytes, target)?;
    Ok(ArchiveRef { bytes, payload_end, pos: target, value })
}

// ---------------------------------------------------------------------------
// Rule-23 causal & negative unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_own::cap::{String as CapString, Vec as CapVec};
    use blaze_own::testing::heap;
    use blaze_own::{Alloc, DropWith, LinearGuard};

    use super::{
        ARCHIVE_HEADER_LEN, ArchiveDecode, ArchiveError, ArchiveValidate, ArchiveWrite,
        ArchiveWriter, ArchivedEnum, LeF64, LeI64, LeU16, LeU32, LeU64, RelPtr, RelSlice, RelStr,
        ValidationCtx, access, to_archive,
    };
    use blaze_enum_int::{EnumInt, InvalidDiscriminant};

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum HttpMethod {
        Get,
        Post,
        Put,
        Delete,
    }

    impl EnumInt for HttpMethod {
        type Repr = u8;

        fn to_int(self) -> u8 {
            match self {
                Self::Get => 0,
                Self::Post => 1,
                Self::Put => 2,
                Self::Delete => 3,
            }
        }

        fn from_int(raw: u8) -> Result<Self, InvalidDiscriminant<u8>> {
            [Self::Get, Self::Post, Self::Put, Self::Delete]
                .get(usize::from(raw))
                .copied()
                .ok_or(InvalidDiscriminant { raw, enum_name: "HttpMethod" })
        }
    }

    /// Plain POD wire struct (`IS_POD = true`) exercising the O(1) validation fast path.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    #[repr(C)]
    struct ArchivedMeta {
        trace_id: LeU64,
        latency_ns: LeI64,
        weight: LeF64,
        port: LeU16,
        _pad: [u8; 6],
    }

    impl ArchiveValidate for ArchivedMeta {
        const WIRE_SIZE: usize = 32;
        const WIRE_ALIGN: usize = 8;
        const IS_POD: bool = true;

        fn validate_at(ctx: &mut ValidationCtx<'_>, pos: usize) -> Result<(), ArchiveError> {
            ctx.check_in_bounds(pos, Self::WIRE_SIZE)
        }

        fn read_at(bytes: &[u8], pos: usize) -> Result<Self, ArchiveError> {
            let trace_id = LeU64::read_at(bytes, pos)?;
            let latency_ns = LeI64::read_at(bytes, pos + 8)?;
            let weight = LeF64::read_at(bytes, pos + 16)?;
            let port = LeU16::read_at(bytes, pos + 24)?;
            Ok(Self { trace_id, latency_ns, weight, port, _pad: [0u8; 6] })
        }
    }

    #[derive(Clone, Copy, PartialEq, Debug)]
    struct MetaInput {
        trace_id: u64,
        latency_ns: i64,
        weight: f64,
        port: u16,
    }

    impl ArchiveWrite for MetaInput {
        type Archived = ArchivedMeta;

        fn write_archive(
            &self,
            writer: &mut ArchiveWriter,
            pos: usize,
        ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
            let _ = alloc;
            let mut raw = [0u8; 32];
            raw[0..8].copy_from_slice(&self.trace_id.to_le_bytes());
            raw[8..16].copy_from_slice(&self.latency_ns.to_le_bytes());
            raw[16..24].copy_from_slice(&self.weight.to_le_bytes());
            raw[24..26].copy_from_slice(&self.port.to_le_bytes());
            // Bytes 26..32 remain deterministic zeroes.
            writer.patch_bytes(pos, &raw)
        }
    }

    impl ArchiveDecode for ArchivedMeta {
        type Owned = MetaInput;

        fn decode_at(bytes: &[u8], pos: usize) -> Result<Self::Owned, ArchiveError>
        using alloc: Alloc<'_> {
            let _ = alloc;
            let m = Self::read_at(bytes, pos)?;
            Ok(MetaInput {
                trace_id: m.trace_id.to_native(),
                latency_ns: m.latency_ns.to_native(),
                weight: m.weight.to_native(),
                port: m.port.to_native(),
            })
        }
    }

    /// Complex archived packet combining `RelStr` (host/path), `RelSlice<LeU32>` (ids),
    /// `RelPtr<ArchivedMeta>`, and `ArchivedEnum<HttpMethod>`.
    ///
    /// Wire layout (32 bytes, align 8):
    /// - 0..8:   `host: RelStr`
    /// - 8..16:  `path: RelStr`
    /// - 16..24: `ids: RelSlice<LeU32>`
    /// - 24..28: `meta: RelPtr<ArchivedMeta>`
    /// - 28..29: `method: ArchivedEnum<HttpMethod>`
    /// - 29..32: deterministic zero padding
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct ArchivedPacket {
        host: RelStr,
        path: RelStr,
        ids: RelSlice<LeU32>,
        meta: RelPtr<ArchivedMeta>,
        method: ArchivedEnum<HttpMethod>,
    }

    const HOST_OFF: usize = 0;
    const PATH_OFF: usize = 8;
    const IDS_OFF: usize = 16;
    const META_OFF: usize = 24;
    const METHOD_OFF: usize = 28;

    impl ArchiveValidate for ArchivedPacket {
        const WIRE_SIZE: usize = 32;
        const WIRE_ALIGN: usize = 8;
        const IS_POD: bool = false;

        fn validate_at(ctx: &mut ValidationCtx<'_>, pos: usize) -> Result<(), ArchiveError> {
            ctx.check_in_bounds(pos, Self::WIRE_SIZE)?;
            RelStr::validate_at(ctx, pos + HOST_OFF)?;
            RelStr::validate_at(ctx, pos + PATH_OFF)?;
            RelSlice::<LeU32>::validate_at(ctx, pos + IDS_OFF)?;
            RelPtr::<ArchivedMeta>::validate_at(ctx, pos + META_OFF)?;
            ArchivedEnum::<HttpMethod>::validate_at(ctx, pos + METHOD_OFF)?;
            Ok(())
        }

        fn read_at(bytes: &[u8], pos: usize) -> Result<Self, ArchiveError> {
            Ok(Self {
                host: RelStr::read_at(bytes, pos + HOST_OFF)?,
                path: RelStr::read_at(bytes, pos + PATH_OFF)?,
                ids: RelSlice::<LeU32>::read_at(bytes, pos + IDS_OFF)?,
                meta: RelPtr::<ArchivedMeta>::read_at(bytes, pos + META_OFF)?,
                method: ArchivedEnum::<HttpMethod>::read_at(bytes, pos + METHOD_OFF)?,
            })
        }
    }

    struct PacketInput<'a> {
        host: &'a str,
        path: &'a str,
        ids: &'a [u32],
        meta: MetaInput,
        method: HttpMethod,
    }

    struct OwnedPacket {
        host: CapString,
        path: CapString,
        ids: CapVec<u32>,
        meta: MetaInput,
        method: HttpMethod,
    }

    impl DropWith<Alloc<'_>> for OwnedPacket {
        fn drop_with(self, alloc: Alloc<'_>) {
            self.host.drop_with(alloc);
            self.path.drop_with(alloc);
            self.ids.drop_with(alloc);
        }
    }

    impl ArchiveWrite for PacketInput<'_> {
        type Archived = ArchivedPacket;

        fn write_archive(
            &self,
            writer: &mut ArchiveWriter,
            pos: usize,
        ) -> Result<(), ArchiveError> using alloc: Alloc<'_> {
            let host_rel = writer.write_str_rel(pos + HOST_OFF, self.host)?;
            let path_rel = writer.write_str_rel(pos + PATH_OFF, self.path)?;
            let ids_rel = writer.write_slice_rel(pos + IDS_OFF, self.ids)?;
            let meta_rel = writer.write_ptr_rel(pos + META_OFF, &self.meta)?;

            let mut inline = [0u8; 32];
            inline[0..8].copy_from_slice(&host_rel.to_le_bytes());
            inline[8..16].copy_from_slice(&path_rel.to_le_bytes());
            inline[16..24].copy_from_slice(&ids_rel.to_le_bytes());
            inline[24..28].copy_from_slice(&meta_rel.to_le_bytes());
            inline[28] = self.method.to_int();
            // Bytes 29..32 remain deterministic zeroes.
            writer.patch_bytes(pos, &inline)
        }
    }

    impl ArchiveDecode for ArchivedPacket {
        type Owned = OwnedPacket;

        fn decode_at(bytes: &[u8], pos: usize) -> Result<Self::Owned, ArchiveError>
        using alloc: Alloc<'_> {
            let pkt = Self::read_at(bytes, pos)?;
            let host_s = super::resolve_str_at(bytes, bytes.len(), pos + HOST_OFF, pkt.host)?;
            let path_s = super::resolve_str_at(bytes, bytes.len(), pos + PATH_OFF, pkt.path)?;
            let ids_view =
                super::resolve_slice_at::<LeU32>(bytes, bytes.len(), pos + IDS_OFF, pkt.ids)?;
            let meta_ref =
                super::resolve_ptr_at::<ArchivedMeta>(bytes, bytes.len(), pos + META_OFF, pkt.meta)?;

            let host = LinearGuard::new(
                CapString::try_from_str(host_s)?,
                move |s: CapString| with alloc = alloc { s.free() },
            );
            let path = LinearGuard::new(
                CapString::try_from_str(path_s)?,
                move |s: CapString| with alloc = alloc { s.free() },
            );
            let mut ids = LinearGuard::new(
                CapVec::<u32>::new(),
                move |v: CapVec<u32>| with alloc = alloc { v.free() },
            );
            for item in ids_view.iter() {
                ids.try_push(item.to_native()).map_err(|r| ArchiveError::from(r.why))?;
            }
            let meta = ArchivedMeta::decode_at(bytes, meta_ref.pos())?;
            Ok(OwnedPacket {
                host: LinearGuard::dismiss(host),
                path: LinearGuard::dismiss(path),
                ids: LinearGuard::dismiss(ids),
                meta,
                method: pkt.method.get(),
            })
        }
    }

    #[test]
    fn complex_packet_roundtrips_zero_copy_and_materializes() {
        let alloc = heap().alloc();
        let packet = PacketInput {
            host: "api.blaze.dev",
            path: "/v1/archive/verify",
            ids: &[10, 20, 30, 4096],
            meta: MetaInput {
                trace_id: 0x0102_0304_0506_0708,
                latency_ns: -123_456,
                weight: 3.5,
                port: 443,
            },
            method: HttpMethod::Post,
        };

        with alloc = alloc {
            let buf = LinearGuard::new(
                to_archive(&packet, true).expect("serialize Packet"),
                move |b| b.drop_with(alloc),
            );

            // Verify-once open performs zero heap allocations (no allocator parameter at all).
            let verified = access::<ArchivedPacket>(buf.as_bytes()).expect("access Packet");
            assert!(verified.header().has_digest());
            assert_eq!(verified.root_offset(), ARCHIVE_HEADER_LEN);
            assert_eq!(verified.root().method.get(), HttpMethod::Post);

            // Zero-copy O(1) field access.
            let host = verified.resolve_str(verified.root().host, HOST_OFF).expect("host");
            let path = verified.resolve_str(verified.root().path, PATH_OFF).expect("path");
            assert_eq!(host, "api.blaze.dev");
            assert_eq!(path, "/v1/archive/verify");

            let ids = verified.resolve_slice(verified.root().ids, IDS_OFF).expect("ids");
            assert_eq!(ids.len(), 4);
            assert_eq!(ids.get(0).map(LeU32::to_native), Some(10));
            assert_eq!(ids.get(3).map(LeU32::to_native), Some(4096));
            assert_eq!(ids.get(4), None);

            let meta = verified.resolve_ptr(verified.root().meta, META_OFF).expect("meta");
            assert_eq!(meta.get().trace_id.to_native(), 0x0102_0304_0506_0708);
            assert_eq!(meta.get().latency_ns.to_native(), -123_456);
            assert_eq!(meta.get().weight.to_native(), 3.5);
            assert_eq!(meta.get().port.to_native(), 443);

            // Opt-in owned materialization matches input bit-for-bit.
            let owned = LinearGuard::new(
                verified.materialize().expect("materialize Packet"),
                move |p| p.drop_with(alloc),
            );
            assert_eq!(owned.host.as_str(), packet.host);
            assert_eq!(owned.path.as_str(), packet.path);
            assert_eq!(owned.ids.as_slice(), packet.ids);
            assert_eq!(owned.meta, packet.meta);
            assert_eq!(owned.method, HttpMethod::Post);
        }
    }

    #[test]
    fn tampered_rel_ptr_utf8_discriminant_overlap_and_digest_are_rejected() {
        let alloc = heap().alloc();
        let packet = PacketInput {
            host: "blaze.build",
            path: "/ok",
            ids: &[7, 8],
            meta: MetaInput { trace_id: 1, latency_ns: 2, weight: 1.0, port: 80 },
            method: HttpMethod::Get,
        };

        with alloc = alloc {
            // Build WITHOUT digest so structural validation rules are directly exercised
            // (not short-circuited by digest mismatch).
            let clean = LinearGuard::new(
                to_archive(&packet, false).expect("serialize no-digest"),
                move |b| b.drop_with(alloc),
            );
            assert!(access::<ArchivedPacket>(clean.as_bytes()).is_ok());

            // 1. Tampered out-of-bounds RelPtr -> rejected.
            let mut oob = LinearGuard::new(
                CapVec::<u8>::try_from_slice(clean.as_bytes()).expect("copy"),
                move |v: CapVec<u8>| with alloc = alloc { v.free() },
            );
            let meta_field_pos = ARCHIVE_HEADER_LEN + META_OFF;
            oob.as_mut_slice()[meta_field_pos..meta_field_pos + 4]
                .copy_from_slice(&99_999i32.to_le_bytes());
            assert!(matches!(
                access::<ArchivedPacket>(oob.as_slice()),
                Err(ArchiveError::OutOfBounds { .. })
            ));

            // 2. Tampered negative RelPtr -> rejected as NegativeRelOffset.
            let mut neg = LinearGuard::new(
                CapVec::<u8>::try_from_slice(clean.as_bytes()).expect("copy"),
                move |v: CapVec<u8>| with alloc = alloc { v.free() },
            );
            neg.as_mut_slice()[meta_field_pos..meta_field_pos + 4]
                .copy_from_slice(&(-16i32).to_le_bytes());
            assert!(matches!(
                access::<ArchivedPacket>(neg.as_slice()),
                Err(ArchiveError::NegativeRelOffset { rel_offset: -16, .. })
            ));

            // 3. Tampered zero/cyclic RelPtr -> rejected as CyclicPointer.
            let mut cyc = LinearGuard::new(
                CapVec::<u8>::try_from_slice(clean.as_bytes()).expect("copy"),
                move |v: CapVec<u8>| with alloc = alloc { v.free() },
            );
            cyc.as_mut_slice()[meta_field_pos..meta_field_pos + 4]
                .copy_from_slice(&0i32.to_le_bytes());
            assert!(matches!(
                access::<ArchivedPacket>(cyc.as_slice()),
                Err(ArchiveError::CyclicPointer { .. })
            ));

            // 4. Tampered overlapping RelStr (`path` pointed into `host`'s byte range) -> rejected.
            let mut overlap = LinearGuard::new(
                CapVec::<u8>::try_from_slice(clean.as_bytes()).expect("copy"),
                move |v: CapVec<u8>| with alloc = alloc { v.free() },
            );
            let path_field_pos = ARCHIVE_HEADER_LEN + PATH_OFF;
            // `host` starts at ARCHIVE_HEADER_LEN + 32; offset from `path_field_pos` is 24.
            overlap.as_mut_slice()[path_field_pos..path_field_pos + 4]
                .copy_from_slice(&24i32.to_le_bytes());
            assert!(matches!(
                access::<ArchivedPacket>(overlap.as_slice()),
                Err(ArchiveError::OverlappingRegion { .. })
            ));

            // 5. Tampered invalid UTF-8 bytes inside `RelStr` -> rejected as InvalidUtf8.
            let mut bad_utf8 = LinearGuard::new(
                CapVec::<u8>::try_from_slice(clean.as_bytes()).expect("copy"),
                move |v: CapVec<u8>| with alloc = alloc { v.free() },
            );
            let host_target = ARCHIVE_HEADER_LEN + ArchivedPacket::WIRE_SIZE;
            bad_utf8.as_mut_slice()[host_target] = 0xFF;
            bad_utf8.as_mut_slice()[host_target + 1] = 0xFE;
            assert!(matches!(
                access::<ArchivedPacket>(bad_utf8.as_slice()),
                Err(ArchiveError::InvalidUtf8 { valid_up_to: 0, .. })
            ));

            // 6. Tampered enum discriminant byte -> rejected as InvalidDiscriminant.
            let mut bad_enum = LinearGuard::new(
                CapVec::<u8>::try_from_slice(clean.as_bytes()).expect("copy"),
                move |v: CapVec<u8>| with alloc = alloc { v.free() },
            );
            bad_enum.as_mut_slice()[ARCHIVE_HEADER_LEN + METHOD_OFF] = 99;
            assert!(matches!(
                access::<ArchivedPacket>(bad_enum.as_slice()),
                Err(ArchiveError::InvalidDiscriminant {
                    raw: 99,
                    enum_name: "HttpMethod",
                    ..
                })
            ));

            // 7. Trailing unverified bytes past `payload_len` are truncated away on verify.
            let mut trailing = LinearGuard::new(
                CapVec::<u8>::try_from_slice(clean.as_bytes()).expect("copy"),
                move |v: CapVec<u8>| with alloc = alloc { v.free() },
            );
            trailing.try_extend_from_slice(&[0xAA; 32]).expect("append trailing");
            let verified_trimmed = access::<ArchivedPacket>(trailing.as_slice()).expect("trim");
            assert_eq!(verified_trimmed.as_bytes().len(), clean.len());

            // 8. With digest enabled, flipping any payload bit is caught immediately.
            let mut signed = LinearGuard::new(
                to_archive(&packet, true).expect("serialize with digest"),
                move |b| b.drop_with(alloc),
            );
            signed.as_mut_bytes()[ARCHIVE_HEADER_LEN + METHOD_OFF] ^= 1;
            assert!(matches!(
                access::<ArchivedPacket>(signed.as_bytes()),
                Err(ArchiveError::DigestMismatch { .. })
            ));
        }
    }

    #[test]
    fn pod_fast_path_opens_plain_wire_struct_in_o1() {
        let alloc = heap().alloc();
        let meta = MetaInput {
            trace_id: 42,
            latency_ns: 999,
            weight: -2.25,
            port: 8080,
        };
        assert!(ArchivedMeta::IS_POD);

        with alloc = alloc {
            let buf = LinearGuard::new(
                to_archive(&meta, true).expect("serialize POD"),
                move |b| b.drop_with(alloc),
            );
            let verified = access::<ArchivedMeta>(buf.as_bytes()).expect("POD fast path");
            assert_eq!(verified.root().trace_id.to_native(), 42);
            assert_eq!(verified.root().latency_ns.to_native(), 999);
            assert_eq!(verified.root().weight.to_native(), -2.25);
            assert_eq!(verified.root().port.to_native(), 8080);

            // Truncating 1 byte fails cleanly.
            let trunc = &buf.as_bytes()[..buf.len() - 1];
            assert!(matches!(
                access::<ArchivedMeta>(trunc),
                Err(ArchiveError::Truncated { .. })
            ));
        }
    }
}
