//! In-process direct native host ABI (`BZNM01`) for compiled proc macros and pure-Rust `build.rs`
//! modules.
//!
//! # Binary Layout of `BZNM01` (little-endian, 8-byte aligned)
//!
//! | Offset | Size | Field |
//! |---|---|---|
//! | `0..8` | 8 | `magic = b"BZNM01\0\0"` ([`MODULE_MAGIC`]) |
//! | `8..12` | 4 | `abi_version: u32 = 1` ([`HOST_ABI_VERSION`]) |
//! | `12..16` | 4 | `flags: u32 = 0` (reserved, must be zero) |
//! | `16..20` | 4 | `code_len: u32` (native code section byte length) |
//! | `20..24` | 4 | `rodata_len: u32` (read-only data section byte length) |
//! | `24..28` | 4 | `export_count: u32` (number of [`NativeExportDesc`] rows) |
//! | `28..32` | 4 | `reloc_count: u32` (number of [`NativeReloc`] rows) |
//! | `32..64` | 32 | `module_key: [u8; 32]` ([`NativeModuleKey`]) |
//! | `64..96` | 32 | `image_digest: [u8; 32]` (domain-separated BLAKE3 over `0..64` and `96..`) |
//! | `96..` | padded to 8 | `code` bytes + zero padding (`0..7` bytes) |
//! | ... | padded to 8 | `rodata` bytes + zero padding (`0..7` bytes) |
//! | ... | `export_count * 24` | strictly sorted unique [`NativeExportDesc`] rows |
//! | ... | `reloc_count * 16` | [`NativeReloc`] rows |
//!
//! [`NativeModuleImage::open`] verifies all bounds, alignment, padding, export ordering,
//! relocation bounds, and the whole-image BLAKE3 digest ONCE (Rule #74) with zero allocations.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;
use core::iter::FusedIterator;

use blaze_blake3::Hasher;
use blaze_id::ContentId;
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedVec};

use crate::tier::NativeModuleKey;
use crate::unmanaged::{ct_eq_32, try_clone_slice};

/// Canonical 8-byte magic header identifying Blaze Native Macro v1 (`BZNM01`) images.
pub const MODULE_MAGIC: [u8; 8] = *b"BZNM01\0\0";

/// Current in-process direct native host ABI version.
pub const HOST_ABI_VERSION: u32 = 1;

/// Fixed 8-byte-aligned header size in bytes (`12 * 8 = 96`).
pub const MODULE_HEADER_LEN: usize = 96;

/// Wire byte length of one [`NativeExportDesc`] row (`8 + 4 + 4 + 4 + 4 = 24`).
pub const EXPORT_WIRE_LEN: usize = 24;

/// Wire byte length of one [`NativeReloc`] row (`4 + 4 + 8 = 16`).
pub const RELOC_WIRE_LEN: usize = 16;

/// Total number of direct host-ABI operations in [`HostOpKind`].
pub const HOST_OP_COUNT: usize = 8;

/// Bounded maximum native code section length per `BZNM01` image (64 MiB).
pub const MAX_CODE_BYTES: usize = 64 * 1024 * 1024;

/// Bounded maximum read-only data section length per `BZNM01` image (64 MiB).
pub const MAX_RODATA_BYTES: usize = 64 * 1024 * 1024;

/// Bounded maximum exported entry points per `BZNM01` image.
pub const MAX_EXPORTS: usize = 16_384;

/// Bounded maximum relocations per `BZNM01` image.
pub const MAX_RELOCS: usize = 262_144;

const DOMAIN_IMAGE_DIGEST: &str = "blaze v2 native macro image 1";
const DOMAIN_EXPORT_SYMBOL: &str = "blaze v2 native macro symbol 1";
const DOMAIN_HOST_SLOT_SYMBOL: &str = "blaze v2 native macro host slot 1";

/// Explicit host-ABI callback operations exposed to in-process native proc macros and pure-Rust
/// `build.rs` modules.
///
/// Every read operation (`ReadInputTokens`, `ReadEnvVar`, `ReadFile`, `StatPath`) is recorded by
/// [`crate::session::NativeMacroSession`] so cache keys cover 100% of late inputs.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u32)]
pub enum HostOpKind {
    /// Reads the serialized input token stream for the current macro invocation.
    ReadInputTokens = 0,
    /// Appends serialized output tokens to the current expansion result buffer.
    WriteOutputTokens = 1,
    /// Emits a structured compiler diagnostic tied to an item-relative span.
    EmitDiag = 2,
    /// Queries an environment variable (traced into the deterministic read-list).
    ReadEnvVar = 3,
    /// Reads a workspace-relative file (traced into the deterministic read-list).
    ReadFile = 4,
    /// Writes a file strictly inside `OUT_DIR` (relative path validated).
    WriteFileInOutDir = 5,
    /// Emits a `cargo::` / `cargo:` build-script directive.
    EmitCargoDirective = 6,
    /// Queries deterministic metadata for a workspace-relative path (traced into read-list).
    StatPath = 7,
}

impl HostOpKind {
    /// Canonical `u32` slot index / wire tag.
    #[inline]
    pub const fn to_u32(self) -> u32 {
        match self {
            HostOpKind::ReadInputTokens => 0,
            HostOpKind::WriteOutputTokens => 1,
            HostOpKind::EmitDiag => 2,
            HostOpKind::ReadEnvVar => 3,
            HostOpKind::ReadFile => 4,
            HostOpKind::WriteFileInOutDir => 5,
            HostOpKind::EmitCargoDirective => 6,
            HostOpKind::StatPath => 7,
        }
    }

    /// Decodes a `u32` slot index / wire tag.
    #[inline]
    pub const fn from_u32(raw: u32) -> Option<HostOpKind> {
        match raw {
            0 => Some(HostOpKind::ReadInputTokens),
            1 => Some(HostOpKind::WriteOutputTokens),
            2 => Some(HostOpKind::EmitDiag),
            3 => Some(HostOpKind::ReadEnvVar),
            4 => Some(HostOpKind::ReadFile),
            5 => Some(HostOpKind::WriteFileInOutDir),
            6 => Some(HostOpKind::EmitCargoDirective),
            7 => Some(HostOpKind::StatPath),
            _ => None,
        }
    }

    /// Returns `true` if this host operation observes external input and MUST be recorded in
    /// the session's canonical read-list.
    #[inline]
    pub const fn is_traced_read(self) -> bool {
        match self {
            HostOpKind::ReadInputTokens
            | HostOpKind::ReadEnvVar
            | HostOpKind::ReadFile
            | HostOpKind::StatPath => true,
            HostOpKind::WriteOutputTokens
            | HostOpKind::EmitDiag
            | HostOpKind::WriteFileInOutDir
            | HostOpKind::EmitCargoDirective => false,
        }
    }

    /// Deterministic 64-bit relocation symbol hash identifying this host-ABI slot in
    /// [`NativeRelocKind::HostAbiSlot`] entries.
    pub fn symbol_hash(self) -> u64 {
        let mut hasher = Hasher::new_derive_key(DOMAIN_HOST_SLOT_SYMBOL);
        hasher.update(&HOST_ABI_VERSION.to_le_bytes());
        hasher.update(&self.to_u32().to_le_bytes());
        let digest = hasher.finalize();
        first_u64_le(&digest)
    }
}

/// C-ABI descriptor for one direct-call host callback slot passed into in-process native code.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(C)]
pub struct HostCallSlot {
    pub op: HostOpKind,
    pub slot_index: u32,
    pub abi_version: u32,
    pub flags: u32,
}

impl HostCallSlot {
    /// Flag bit indicating the host callback is recorded into the deterministic read-list.
    pub const FLAG_TRACED_READ: u32 = 1 << 0;

    /// Constructs the canonical [`HostCallSlot`] descriptor for `op`.
    #[inline]
    pub const fn for_op(op: HostOpKind) -> HostCallSlot {
        let flags = if op.is_traced_read() { HostCallSlot::FLAG_TRACED_READ } else { 0 };
        HostCallSlot {
            op,
            slot_index: op.to_u32(),
            abi_version: HOST_ABI_VERSION,
            flags,
        }
    }
}

/// Canonical fixed-order descriptor table for all [`HOST_OP_COUNT`] direct host-ABI slots.
pub const HOST_CALL_TABLE: [HostCallSlot; HOST_OP_COUNT] = [
    HostCallSlot::for_op(HostOpKind::ReadInputTokens),
    HostCallSlot::for_op(HostOpKind::WriteOutputTokens),
    HostCallSlot::for_op(HostOpKind::EmitDiag),
    HostCallSlot::for_op(HostOpKind::ReadEnvVar),
    HostCallSlot::for_op(HostOpKind::ReadFile),
    HostCallSlot::for_op(HostOpKind::WriteFileInOutDir),
    HostCallSlot::for_op(HostOpKind::EmitCargoDirective),
    HostCallSlot::for_op(HostOpKind::StatPath),
];

/// Entry-point kind exported by a `BZNM01` native macro or build-script module.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u32)]
pub enum NativeExportKind {
    /// `#[proc_macro_derive(...)]` entry point.
    Derive = 1,
    /// `#[proc_macro_attribute]` entry point.
    Attr = 2,
    /// Function-like `#[proc_macro]` entry point.
    FnLike = 3,
    /// Pure-Rust `build.rs` `main` entry point.
    BuildScriptMain = 4,
}

impl NativeExportKind {
    /// Canonical `u32` wire tag.
    #[inline]
    pub const fn to_u32(self) -> u32 {
        match self {
            NativeExportKind::Derive => 1,
            NativeExportKind::Attr => 2,
            NativeExportKind::FnLike => 3,
            NativeExportKind::BuildScriptMain => 4,
        }
    }

    /// Decodes a `u32` wire tag.
    #[inline]
    pub const fn from_u32(raw: u32) -> Option<NativeExportKind> {
        match raw {
            1 => Some(NativeExportKind::Derive),
            2 => Some(NativeExportKind::Attr),
            3 => Some(NativeExportKind::FnLike),
            4 => Some(NativeExportKind::BuildScriptMain),
            _ => None,
        }
    }
}

/// C-ABI descriptor of one callable native entry point inside a `BZNM01` code section.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(C)]
pub struct NativeExportDesc {
    /// Deterministic 64-bit hash of the exported symbol name ([`hash_export_symbol`]).
    pub symbol_hash: u64,
    /// Byte offset of the entry point inside the `code` section.
    pub code_offset: u32,
    /// Byte length of the exported function body inside the `code` section.
    pub code_len: u32,
    /// Macro or build-script entry-point kind.
    pub kind: NativeExportKind,
    /// Reserved for future ABI flags; must be `0`.
    pub reserved: u32,
}

impl NativeExportDesc {
    /// Constructs a [`NativeExportDesc`] with `reserved = 0`.
    #[inline]
    pub const fn new(
        symbol_hash: u64,
        code_offset: u32,
        code_len: u32,
        kind: NativeExportKind,
    ) -> NativeExportDesc {
        NativeExportDesc { symbol_hash, code_offset, code_len, kind, reserved: 0 }
    }
}

/// Native relocation kind patched by blaze's in-process loader when mapping a `BZNM01` image.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u32)]
pub enum NativeRelocKind {
    /// ARM64 26-bit PC-relative branch/call (`BL` / `B`, 4-byte instruction).
    Call26 = 1,
    /// ARM64 `ADRP` + `ADD` page-relative pair (8-byte instruction pair).
    AdrpAdd = 2,
    /// GOT slot load patching an internal rodata/symbol pointer (4-byte instruction).
    GotSlot = 3,
    /// Direct host-ABI callback slot relocation (4-byte instruction / slot index).
    HostAbiSlot = 4,
}

impl NativeRelocKind {
    /// Canonical `u32` wire tag.
    #[inline]
    pub const fn to_u32(self) -> u32 {
        match self {
            NativeRelocKind::Call26 => 1,
            NativeRelocKind::AdrpAdd => 2,
            NativeRelocKind::GotSlot => 3,
            NativeRelocKind::HostAbiSlot => 4,
        }
    }

    /// Decodes a `u32` wire tag.
    #[inline]
    pub const fn from_u32(raw: u32) -> Option<NativeRelocKind> {
        match raw {
            1 => Some(NativeRelocKind::Call26),
            2 => Some(NativeRelocKind::AdrpAdd),
            3 => Some(NativeRelocKind::GotSlot),
            4 => Some(NativeRelocKind::HostAbiSlot),
            _ => None,
        }
    }

    /// Number of bytes patched in the code section by this relocation kind.
    #[inline]
    pub const fn patch_len(self) -> u32 {
        match self {
            NativeRelocKind::Call26 => 4,
            NativeRelocKind::AdrpAdd => 8,
            NativeRelocKind::GotSlot => 4,
            NativeRelocKind::HostAbiSlot => 4,
        }
    }
}

/// C-ABI relocation entry referencing an instruction offset in the `code` section.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(C)]
pub struct NativeReloc {
    /// Byte offset inside the `code` section to patch.
    pub offset: u32,
    /// Relocation encoding kind.
    pub kind: NativeRelocKind,
    /// Deterministic 64-bit target symbol or host-ABI slot hash.
    pub symbol_hash: u64,
}

impl NativeReloc {
    /// Constructs a [`NativeReloc`].
    #[inline]
    pub const fn new(offset: u32, kind: NativeRelocKind, symbol_hash: u64) -> NativeReloc {
        NativeReloc { offset, kind, symbol_hash }
    }
}

/// Typed errors returned when encoding or opening a `BZNM01` native module image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AbiError {
    /// Input buffer ended before the declared header or section boundary.
    Truncated,
    /// Total image byte length is not 8-byte aligned.
    UnalignedLength { len: usize },
    /// Leading 8 bytes did not match [`MODULE_MAGIC`].
    BadMagic,
    /// Declared `abi_version` did not match [`HOST_ABI_VERSION`].
    UnsupportedAbiVersion { found: u32 },
    /// Reserved header `flags` field was non-zero.
    NonZeroFlags { flags: u32 },
    /// Code or rodata section exceeds its bounded maximum size.
    SectionTooLarge { len: usize, max: usize },
    /// Export table count exceeds [`MAX_EXPORTS`].
    TooManyExports { count: usize, max: usize },
    /// Relocation table count exceeds [`MAX_RELOCS`].
    TooManyRelocs { count: usize, max: usize },
    /// Integer arithmetic overflow computing section offsets or total length.
    LengthOverflow,
    /// Buffer length did not exactly match the sum of header and section lengths.
    LengthMismatch { expected: usize, actual: usize },
    /// Non-zero byte encountered inside 8-byte section alignment padding.
    NonZeroPadding { offset: usize, byte: u8 },
    /// Unknown [`NativeExportKind`] wire tag.
    InvalidExportKind { index: usize, raw: u32 },
    /// Non-zero `reserved` field inside a [`NativeExportDesc`].
    NonZeroExportReserved { index: usize, reserved: u32 },
    /// Export `[code_offset .. code_offset + code_len]` exceeds the `code` section bounds.
    ExportOutOfBounds { index: usize, code_offset: u32, code_len: u32, section_len: usize },
    /// Duplicate export `symbol_hash` encountered during encoding.
    DuplicateExportSymbol { symbol_hash: u64 },
    /// Export table is not strictly ascending by `symbol_hash`.
    ExportsNotStrictlySorted { index: usize, prev: u64, current: u64 },
    /// Unknown [`NativeRelocKind`] wire tag.
    InvalidRelocKind { index: usize, raw: u32 },
    /// Relocation `[offset .. offset + patch_len]` exceeds the `code` section bounds.
    RelocOutOfBounds { index: usize, offset: u32, patch_len: u32, section_len: usize },
    /// Whole-image BLAKE3 digest did not match the header's `image_digest`.
    DigestMismatch,
    /// Caller allocator refused memory during encoding.
    AllocFailure,
}

impl fmt::Display for AbiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AbiError::Truncated => f.write_str("BZNM01 image truncated"),
            AbiError::UnalignedLength { len } => {
                write!(f, "BZNM01 image length {len} is not 8-byte aligned")
            }
            AbiError::BadMagic => f.write_str("BZNM01 image has invalid magic header"),
            AbiError::UnsupportedAbiVersion { found } => {
                write!(
                    f,
                    "BZNM01 image ABI version {found} does not match supported version {HOST_ABI_VERSION}"
                )
            }
            AbiError::NonZeroFlags { flags } => {
                write!(f, "BZNM01 image has non-zero reserved flags {flags:#x}")
            }
            AbiError::SectionTooLarge { len, max } => {
                write!(f, "BZNM01 section length {len} exceeds limit {max}")
            }
            AbiError::TooManyExports { count, max } => {
                write!(f, "BZNM01 export count {count} exceeds limit {max}")
            }
            AbiError::TooManyRelocs { count, max } => {
                write!(f, "BZNM01 reloc count {count} exceeds limit {max}")
            }
            AbiError::LengthOverflow => f.write_str("BZNM01 section layout overflowed usize"),
            AbiError::LengthMismatch { expected, actual } => {
                write!(f, "BZNM01 image length mismatch: expected {expected} bytes, got {actual}")
            }
            AbiError::NonZeroPadding { offset, byte } => {
                write!(f, "BZNM01 alignment padding byte at {offset} is {byte:#04x}, expected 0")
            }
            AbiError::InvalidExportKind { index, raw } => {
                write!(f, "BZNM01 export #{index} has unknown kind {raw}")
            }
            AbiError::NonZeroExportReserved { index, reserved } => {
                write!(f, "BZNM01 export #{index} has non-zero reserved field {reserved:#x}")
            }
            AbiError::ExportOutOfBounds { index, code_offset, code_len, section_len } => {
                write!(
                    f,
                    "BZNM01 export #{index} range {code_offset}..+{code_len} exceeds code section ({section_len} bytes)"
                )
            }
            AbiError::DuplicateExportSymbol { symbol_hash } => {
                write!(f, "BZNM01 duplicate export symbol hash {symbol_hash:#018x}")
            }
            AbiError::ExportsNotStrictlySorted { index, prev, current } => {
                write!(
                    f,
                    "BZNM01 exports not strictly sorted at #{index}: {prev:#018x} >= {current:#018x}"
                )
            }
            AbiError::InvalidRelocKind { index, raw } => {
                write!(f, "BZNM01 reloc #{index} has unknown kind {raw}")
            }
            AbiError::RelocOutOfBounds { index, offset, patch_len, section_len } => {
                write!(
                    f,
                    "BZNM01 reloc #{index} range {offset}..+{patch_len} exceeds code section ({section_len} bytes)"
                )
            }
            AbiError::DigestMismatch => f.write_str("BZNM01 image BLAKE3 digest mismatch"),
            AbiError::AllocFailure => f.write_str("BZNM01 encoder allocator refused memory"),
        }
    }
}

impl core::error::Error for AbiError {}

/// Borrowed input bundle for [`encode_native_module_image`].
#[derive(Clone, Copy, Debug)]
pub struct NativeModuleInput<'a> {
    pub module_key: NativeModuleKey,
    pub code: &'a [u8],
    pub rodata: &'a [u8],
    pub exports: &'a [NativeExportDesc],
    pub relocs: &'a [NativeReloc],
}

/// Computes the deterministic 64-bit export symbol hash from a UTF-8 symbol name.
pub fn hash_export_symbol(name: &str) -> u64 {
    let mut hasher = Hasher::new_derive_key(DOMAIN_EXPORT_SYMBOL);
    hasher.update(name.as_bytes());
    let digest = hasher.finalize();
    first_u64_le(&digest)
}

#[inline]
fn first_u64_le(digest: &[u8; 32]) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = *digest;
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

#[inline]
const fn align_up_8(len: usize) -> Option<usize> {
    let rem = len % 8;
    if rem == 0 { Some(len) } else { len.checked_add(8 - rem) }
}

#[inline]
fn read_u32_le(bytes: &[u8], offset: usize) -> Result<u32, AbiError> {
    let end = offset.checked_add(4).ok_or(AbiError::Truncated)?;
    let slice = bytes.get(offset..end).ok_or(AbiError::Truncated)?;
    let arr: [u8; 4] = slice.try_into().map_err(|_| AbiError::Truncated)?;
    Ok(u32::from_le_bytes(arr))
}

#[inline]
fn read_u64_le(bytes: &[u8], offset: usize) -> Result<u64, AbiError> {
    let end = offset.checked_add(8).ok_or(AbiError::Truncated)?;
    let slice = bytes.get(offset..end).ok_or(AbiError::Truncated)?;
    let arr: [u8; 8] = slice.try_into().map_err(|_| AbiError::Truncated)?;
    Ok(u64::from_le_bytes(arr))
}

#[inline]
fn read_array_32(bytes: &[u8], offset: usize) -> Result<[u8; 32], AbiError> {
    let end = offset.checked_add(32).ok_or(AbiError::Truncated)?;
    let slice = bytes.get(offset..end).ok_or(AbiError::Truncated)?;
    let arr: [u8; 32] = slice.try_into().map_err(|_| AbiError::Truncated)?;
    Ok(arr)
}

#[inline]
fn push_bytes<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), AbiError> {
    out.try_extend_from_slice(alloc, bytes).map_err(|_| AbiError::AllocFailure)
}

fn check_export_bounds(
    index: usize,
    desc: NativeExportDesc,
    code_len: usize,
) -> Result<(), AbiError> {
    if desc.reserved != 0 {
        return Err(AbiError::NonZeroExportReserved { index, reserved: desc.reserved });
    }
    let start = usize::try_from(desc.code_offset).map_err(|_| AbiError::LengthOverflow)?;
    let len = usize::try_from(desc.code_len).map_err(|_| AbiError::LengthOverflow)?;
    let end = start.checked_add(len).ok_or(AbiError::ExportOutOfBounds {
        index,
        code_offset: desc.code_offset,
        code_len: desc.code_len,
        section_len: code_len,
    })?;
    if end > code_len {
        return Err(AbiError::ExportOutOfBounds {
            index,
            code_offset: desc.code_offset,
            code_len: desc.code_len,
            section_len: code_len,
        });
    }
    Ok(())
}

fn check_reloc_bounds(index: usize, reloc: NativeReloc, code_len: usize) -> Result<(), AbiError> {
    let patch_len = reloc.kind.patch_len();
    let start = usize::try_from(reloc.offset).map_err(|_| AbiError::LengthOverflow)?;
    let width = usize::try_from(patch_len).map_err(|_| AbiError::LengthOverflow)?;
    let end = start.checked_add(width).ok_or(AbiError::RelocOutOfBounds {
        index,
        offset: reloc.offset,
        patch_len,
        section_len: code_len,
    })?;
    if end > code_len {
        return Err(AbiError::RelocOutOfBounds {
            index,
            offset: reloc.offset,
            patch_len,
            section_len: code_len,
        });
    }
    Ok(())
}

fn decode_export_chunk(index: usize, chunk: &[u8]) -> Result<NativeExportDesc, AbiError> {
    let symbol_hash = read_u64_le(chunk, 0)?;
    let code_offset = read_u32_le(chunk, 8)?;
    let code_len = read_u32_le(chunk, 12)?;
    let kind_raw = read_u32_le(chunk, 16)?;
    let reserved = read_u32_le(chunk, 20)?;
    let kind = NativeExportKind::from_u32(kind_raw)
        .ok_or(AbiError::InvalidExportKind { index, raw: kind_raw })?;
    Ok(NativeExportDesc { symbol_hash, code_offset, code_len, kind, reserved })
}

fn decode_reloc_chunk(index: usize, chunk: &[u8]) -> Result<NativeReloc, AbiError> {
    let offset = read_u32_le(chunk, 0)?;
    let kind_raw = read_u32_le(chunk, 4)?;
    let symbol_hash = read_u64_le(chunk, 8)?;
    let kind = NativeRelocKind::from_u32(kind_raw)
        .ok_or(AbiError::InvalidRelocKind { index, raw: kind_raw })?;
    Ok(NativeReloc { offset, kind, symbol_hash })
}

/// Encodes `input` into a canonical, 8-byte-aligned `BZNM01` native module image inside a branded
/// allocator-free [`UnmanagedVec`].
///
/// Exports are canonically sorted by `symbol_hash` (rejecting duplicates), all export and
/// relocation ranges are checked against `input.code.len()`, and any partial allocation is freed
/// cleanly on error (zero leaks).
pub fn encode_native_module_image<'id, A: Allocator>(
    input: &NativeModuleInput<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, AbiError> {
    if input.code.len() > MAX_CODE_BYTES {
        return Err(AbiError::SectionTooLarge { len: input.code.len(), max: MAX_CODE_BYTES });
    }
    if input.rodata.len() > MAX_RODATA_BYTES {
        return Err(AbiError::SectionTooLarge { len: input.rodata.len(), max: MAX_RODATA_BYTES });
    }
    if input.exports.len() > MAX_EXPORTS {
        return Err(AbiError::TooManyExports { count: input.exports.len(), max: MAX_EXPORTS });
    }
    if input.relocs.len() > MAX_RELOCS {
        return Err(AbiError::TooManyRelocs { count: input.relocs.len(), max: MAX_RELOCS });
    }

    let code_len_u32 = u32::try_from(input.code.len()).map_err(|_| AbiError::LengthOverflow)?;
    let rodata_len_u32 = u32::try_from(input.rodata.len()).map_err(|_| AbiError::LengthOverflow)?;
    let export_count_u32 =
        u32::try_from(input.exports.len()).map_err(|_| AbiError::LengthOverflow)?;
    let reloc_count_u32 =
        u32::try_from(input.relocs.len()).map_err(|_| AbiError::LengthOverflow)?;

    for (idx, &reloc) in input.relocs.iter().enumerate() {
        check_reloc_bounds(idx, reloc, input.code.len())?;
    }

    let sorted_exports = match try_clone_slice(input.exports, alloc) {
        Ok(v) => v,
        Err(_) => return Err(AbiError::AllocFailure),
    };
    let mut exports_guard =
        LinearGuard::new(sorted_exports, |v: UnmanagedVec<'id, NativeExportDesc>| v.free(alloc));
    exports_guard
        .as_mut_slice()
        .sort_unstable_by(|a, b| a.symbol_hash.cmp(&b.symbol_hash));

    let mut prev_sym: Option<u64> = None;
    for (idx, &desc) in exports_guard.as_slice().iter().enumerate() {
        check_export_bounds(idx, desc, input.code.len())?;
        if prev_sym == Some(desc.symbol_hash) {
            return Err(AbiError::DuplicateExportSymbol { symbol_hash: desc.symbol_hash });
        }
        prev_sym = Some(desc.symbol_hash);
    }

    let code_padded = align_up_8(input.code.len()).ok_or(AbiError::LengthOverflow)?;
    let code_pad_len = code_padded - input.code.len();
    let rodata_padded = align_up_8(input.rodata.len()).ok_or(AbiError::LengthOverflow)?;
    let rodata_pad_len = rodata_padded - input.rodata.len();
    let exports_bytes = input
        .exports
        .len()
        .checked_mul(EXPORT_WIRE_LEN)
        .ok_or(AbiError::LengthOverflow)?;
    let relocs_bytes = input
        .relocs
        .len()
        .checked_mul(RELOC_WIRE_LEN)
        .ok_or(AbiError::LengthOverflow)?;
    let total_len = MODULE_HEADER_LEN
        .checked_add(code_padded)
        .and_then(|n| n.checked_add(rodata_padded))
        .and_then(|n| n.checked_add(exports_bytes))
        .and_then(|n| n.checked_add(relocs_bytes))
        .ok_or(AbiError::LengthOverflow)?;

    let zeros = [0u8; 8];
    let code_pad = zeros.get(..code_pad_len).ok_or(AbiError::LengthOverflow)?;
    let rodata_pad = zeros.get(..rodata_pad_len).ok_or(AbiError::LengthOverflow)?;

    let mut header_prefix = [0u8; 64];
    if let Some(dst) = header_prefix.get_mut(0..8) {
        dst.copy_from_slice(&MODULE_MAGIC);
    }
    if let Some(dst) = header_prefix.get_mut(8..12) {
        dst.copy_from_slice(&HOST_ABI_VERSION.to_le_bytes());
    }
    if let Some(dst) = header_prefix.get_mut(12..16) {
        dst.copy_from_slice(&0u32.to_le_bytes());
    }
    if let Some(dst) = header_prefix.get_mut(16..20) {
        dst.copy_from_slice(&code_len_u32.to_le_bytes());
    }
    if let Some(dst) = header_prefix.get_mut(20..24) {
        dst.copy_from_slice(&rodata_len_u32.to_le_bytes());
    }
    if let Some(dst) = header_prefix.get_mut(24..28) {
        dst.copy_from_slice(&export_count_u32.to_le_bytes());
    }
    if let Some(dst) = header_prefix.get_mut(28..32) {
        dst.copy_from_slice(&reloc_count_u32.to_le_bytes());
    }
    if let Some(dst) = header_prefix.get_mut(32..64) {
        dst.copy_from_slice(input.module_key.as_bytes());
    }

    let mut hasher = Hasher::new_derive_key(DOMAIN_IMAGE_DIGEST);
    hasher.update(&header_prefix);
    hasher.update(input.code);
    hasher.update(code_pad);
    hasher.update(input.rodata);
    hasher.update(rodata_pad);
    for desc in exports_guard.as_slice() {
        hasher.update(&desc.symbol_hash.to_le_bytes());
        hasher.update(&desc.code_offset.to_le_bytes());
        hasher.update(&desc.code_len.to_le_bytes());
        hasher.update(&desc.kind.to_u32().to_le_bytes());
        hasher.update(&desc.reserved.to_le_bytes());
    }
    for reloc in input.relocs {
        hasher.update(&reloc.offset.to_le_bytes());
        hasher.update(&reloc.kind.to_u32().to_le_bytes());
        hasher.update(&reloc.symbol_hash.to_le_bytes());
    }
    let image_digest = hasher.finalize();

    let out = match UnmanagedVec::try_with_capacity_in(alloc, total_len) {
        Ok(v) => v,
        Err(_) => return Err(AbiError::AllocFailure),
    };
    let mut out_guard = LinearGuard::new(out, |v: UnmanagedVec<'id, u8>| v.free(alloc));

    push_bytes(&mut out_guard, &header_prefix, alloc)?;
    push_bytes(&mut out_guard, &image_digest, alloc)?;
    push_bytes(&mut out_guard, input.code, alloc)?;
    push_bytes(&mut out_guard, code_pad, alloc)?;
    push_bytes(&mut out_guard, input.rodata, alloc)?;
    push_bytes(&mut out_guard, rodata_pad, alloc)?;
    for desc in exports_guard.as_slice() {
        push_bytes(&mut out_guard, &desc.symbol_hash.to_le_bytes(), alloc)?;
        push_bytes(&mut out_guard, &desc.code_offset.to_le_bytes(), alloc)?;
        push_bytes(&mut out_guard, &desc.code_len.to_le_bytes(), alloc)?;
        push_bytes(&mut out_guard, &desc.kind.to_u32().to_le_bytes(), alloc)?;
        push_bytes(&mut out_guard, &desc.reserved.to_le_bytes(), alloc)?;
    }
    for reloc in input.relocs {
        push_bytes(&mut out_guard, &reloc.offset.to_le_bytes(), alloc)?;
        push_bytes(&mut out_guard, &reloc.kind.to_u32().to_le_bytes(), alloc)?;
        push_bytes(&mut out_guard, &reloc.symbol_hash.to_le_bytes(), alloc)?;
    }

    Ok(LinearGuard::dismiss(out_guard))
}

/// Proof-carrying zero-copy view over a verified `BZNM01` native module image (Rule #74).
///
/// Constructible ONLY through [`NativeModuleImage::open`], which verifies magic, ABI version,
/// flags, section bounds, alignment padding, export ordering, relocation bounds, and the
/// whole-image BLAKE3 digest ONCE with zero allocations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NativeModuleImage<'b> {
    bytes: &'b [u8],
    module_key: NativeModuleKey,
    image_digest: ContentId,
    code_len: usize,
    rodata_offset: usize,
    rodata_len: usize,
    exports_offset: usize,
    export_count: usize,
    relocs_offset: usize,
    reloc_count: usize,
}

impl<'b> NativeModuleImage<'b> {
    /// Verifies `bytes` once as a canonical `BZNM01` native module image and returns a zero-copy
    /// view.
    pub fn open(bytes: &'b [u8]) -> Result<NativeModuleImage<'b>, AbiError> {
        if bytes.len() < MODULE_HEADER_LEN {
            return Err(AbiError::Truncated);
        }
        if !bytes.len().is_multiple_of(8) {
            return Err(AbiError::UnalignedLength { len: bytes.len() });
        }

        let magic = bytes.get(0..8).ok_or(AbiError::Truncated)?;
        if magic != MODULE_MAGIC {
            return Err(AbiError::BadMagic);
        }

        let abi_version = read_u32_le(bytes, 8)?;
        if abi_version != HOST_ABI_VERSION {
            return Err(AbiError::UnsupportedAbiVersion { found: abi_version });
        }

        let flags = read_u32_le(bytes, 12)?;
        if flags != 0 {
            return Err(AbiError::NonZeroFlags { flags });
        }

        let code_len =
            usize::try_from(read_u32_le(bytes, 16)?).map_err(|_| AbiError::LengthOverflow)?;
        let rodata_len =
            usize::try_from(read_u32_le(bytes, 20)?).map_err(|_| AbiError::LengthOverflow)?;
        let export_count =
            usize::try_from(read_u32_le(bytes, 24)?).map_err(|_| AbiError::LengthOverflow)?;
        let reloc_count =
            usize::try_from(read_u32_le(bytes, 28)?).map_err(|_| AbiError::LengthOverflow)?;

        if code_len > MAX_CODE_BYTES {
            return Err(AbiError::SectionTooLarge { len: code_len, max: MAX_CODE_BYTES });
        }
        if rodata_len > MAX_RODATA_BYTES {
            return Err(AbiError::SectionTooLarge { len: rodata_len, max: MAX_RODATA_BYTES });
        }
        if export_count > MAX_EXPORTS {
            return Err(AbiError::TooManyExports { count: export_count, max: MAX_EXPORTS });
        }
        if reloc_count > MAX_RELOCS {
            return Err(AbiError::TooManyRelocs { count: reloc_count, max: MAX_RELOCS });
        }

        let code_padded = align_up_8(code_len).ok_or(AbiError::LengthOverflow)?;
        let rodata_padded = align_up_8(rodata_len).ok_or(AbiError::LengthOverflow)?;
        let exports_bytes = export_count
            .checked_mul(EXPORT_WIRE_LEN)
            .ok_or(AbiError::LengthOverflow)?;
        let relocs_bytes = reloc_count
            .checked_mul(RELOC_WIRE_LEN)
            .ok_or(AbiError::LengthOverflow)?;

        let rodata_offset = MODULE_HEADER_LEN
            .checked_add(code_padded)
            .ok_or(AbiError::LengthOverflow)?;
        let exports_offset = rodata_offset
            .checked_add(rodata_padded)
            .ok_or(AbiError::LengthOverflow)?;
        let relocs_offset = exports_offset
            .checked_add(exports_bytes)
            .ok_or(AbiError::LengthOverflow)?;
        let expected_total = relocs_offset
            .checked_add(relocs_bytes)
            .ok_or(AbiError::LengthOverflow)?;

        if bytes.len() != expected_total {
            return Err(AbiError::LengthMismatch { expected: expected_total, actual: bytes.len() });
        }

        let module_key = NativeModuleKey::from_bytes(read_array_32(bytes, 32)?);
        let declared_digest = read_array_32(bytes, 64)?;

        // Verify zero padding after `code` and `rodata`.
        let code_pad_start = MODULE_HEADER_LEN
            .checked_add(code_len)
            .ok_or(AbiError::LengthOverflow)?;
        if let Some(pad) = bytes.get(code_pad_start..rodata_offset) {
            for (rel, &byte) in pad.iter().enumerate() {
                if byte != 0 {
                    return Err(AbiError::NonZeroPadding { offset: code_pad_start + rel, byte });
                }
            }
        }
        let rodata_pad_start = rodata_offset
            .checked_add(rodata_len)
            .ok_or(AbiError::LengthOverflow)?;
        if let Some(pad) = bytes.get(rodata_pad_start..exports_offset) {
            for (rel, &byte) in pad.iter().enumerate() {
                if byte != 0 {
                    return Err(AbiError::NonZeroPadding { offset: rodata_pad_start + rel, byte });
                }
            }
        }

        // Verify every export row: valid kind, reserved == 0, in-bounds range, strictly sorted.
        let exports_slice = bytes.get(exports_offset..relocs_offset).ok_or(AbiError::Truncated)?;
        let mut prev_sym: Option<u64> = None;
        for (idx, chunk) in exports_slice.chunks_exact(EXPORT_WIRE_LEN).enumerate() {
            let desc = decode_export_chunk(idx, chunk)?;
            check_export_bounds(idx, desc, code_len)?;
            if let Some(prev) = prev_sym
                && prev >= desc.symbol_hash
            {
                return Err(AbiError::ExportsNotStrictlySorted {
                    index: idx,
                    prev,
                    current: desc.symbol_hash,
                });
            }
            prev_sym = Some(desc.symbol_hash);
        }

        // Verify every relocation row: valid kind and in-bounds patch window inside `code`.
        let relocs_slice = bytes.get(relocs_offset..expected_total).ok_or(AbiError::Truncated)?;
        for (idx, chunk) in relocs_slice.chunks_exact(RELOC_WIRE_LEN).enumerate() {
            let reloc = decode_reloc_chunk(idx, chunk)?;
            check_reloc_bounds(idx, reloc, code_len)?;
        }

        // Verify whole-image BLAKE3 digest in constant time.
        let header_prefix = bytes.get(0..64).ok_or(AbiError::Truncated)?;
        let payload = bytes.get(MODULE_HEADER_LEN..).ok_or(AbiError::Truncated)?;
        let mut hasher = Hasher::new_derive_key(DOMAIN_IMAGE_DIGEST);
        hasher.update(header_prefix);
        hasher.update(payload);
        let computed = hasher.finalize();
        if !ct_eq_32(&computed, &declared_digest) {
            return Err(AbiError::DigestMismatch);
        }

        Ok(NativeModuleImage {
            bytes,
            module_key,
            image_digest: ContentId(declared_digest),
            code_len,
            rodata_offset,
            rodata_len,
            exports_offset,
            export_count,
            relocs_offset,
            reloc_count,
        })
    }

    /// Returns the raw verified image bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.bytes
    }

    /// Returns the content-addressed [`NativeModuleKey`] stored in the image header.
    #[inline]
    pub const fn module_key(&self) -> NativeModuleKey {
        self.module_key
    }

    /// Returns the verified host ABI version ([`HOST_ABI_VERSION`]).
    #[inline]
    pub const fn abi_version(&self) -> u32 {
        HOST_ABI_VERSION
    }

    /// Returns the verified whole-image BLAKE3 digest.
    #[inline]
    pub const fn image_digest(&self) -> ContentId {
        self.image_digest
    }

    /// Returns the native machine code section slice with zero copies.
    #[inline]
    pub fn code(&self) -> &'b [u8] {
        let end = MODULE_HEADER_LEN + self.code_len;
        self.bytes.get(MODULE_HEADER_LEN..end).unwrap_or(&[])
    }

    /// Returns the read-only data section slice with zero copies.
    #[inline]
    pub fn rodata(&self) -> &'b [u8] {
        let end = self.rodata_offset + self.rodata_len;
        self.bytes.get(self.rodata_offset..end).unwrap_or(&[])
    }

    /// Number of verified export descriptors in the image.
    #[inline]
    pub const fn export_count(&self) -> usize {
        self.export_count
    }

    /// Number of verified relocation entries in the image.
    #[inline]
    pub const fn reloc_count(&self) -> usize {
        self.reloc_count
    }

    /// Reads the `index`-th [`NativeExportDesc`] directly from the verified buffer.
    pub fn export_at(&self, index: usize) -> Option<NativeExportDesc> {
        if index >= self.export_count {
            return None;
        }
        let start = self.exports_offset.checked_add(index.checked_mul(EXPORT_WIRE_LEN)?)?;
        let end = start.checked_add(EXPORT_WIRE_LEN)?;
        let chunk = self.bytes.get(start..end)?;
        decode_export_chunk(index, chunk).ok()
    }

    /// O(log N) iterative binary search for an exported entry point by `symbol_hash`.
    pub fn find_export(&self, symbol_hash: u64) -> Option<NativeExportDesc> {
        let mut lo = 0usize;
        let mut hi = self.export_count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let desc = self.export_at(mid)?;
            match desc.symbol_hash.cmp(&symbol_hash) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Some(desc),
            }
        }
        None
    }

    /// Returns the native machine code slice for a verified [`NativeExportDesc`].
    pub fn export_code(&self, desc: NativeExportDesc) -> Option<&'b [u8]> {
        let start = usize::try_from(desc.code_offset).ok()?;
        let len = usize::try_from(desc.code_len).ok()?;
        let end = start.checked_add(len)?;
        self.code().get(start..end)
    }

    /// Reads the `index`-th [`NativeReloc`] directly from the verified buffer.
    pub fn reloc_at(&self, index: usize) -> Option<NativeReloc> {
        if index >= self.reloc_count {
            return None;
        }
        let start = self.relocs_offset.checked_add(index.checked_mul(RELOC_WIRE_LEN)?)?;
        let end = start.checked_add(RELOC_WIRE_LEN)?;
        let chunk = self.bytes.get(start..end)?;
        decode_reloc_chunk(index, chunk).ok()
    }

    /// Zero-allocation iterator over all verified [`NativeExportDesc`] entries in sorted order.
    #[inline]
    pub const fn exports(&self) -> ExportsIter<'b> {
        ExportsIter { image: *self, next_index: 0 }
    }

    /// Zero-allocation iterator over all verified [`NativeReloc`] entries.
    #[inline]
    pub const fn relocs(&self) -> RelocsIter<'b> {
        RelocsIter { image: *self, next_index: 0 }
    }
}

/// Zero-allocation iterator over verified [`NativeExportDesc`] rows in a [`NativeModuleImage`].
#[derive(Clone, Copy, Debug)]
pub struct ExportsIter<'b> {
    image: NativeModuleImage<'b>,
    next_index: usize,
}

impl Iterator for ExportsIter<'_> {
    type Item = NativeExportDesc;

    fn next(&mut self) -> Option<NativeExportDesc> {
        let item = self.image.export_at(self.next_index)?;
        self.next_index += 1;
        Some(item)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.image.export_count.saturating_sub(self.next_index);
        (rem, Some(rem))
    }
}

impl ExactSizeIterator for ExportsIter<'_> {}
impl FusedIterator for ExportsIter<'_> {}

/// Zero-allocation iterator over verified [`NativeReloc`] rows in a [`NativeModuleImage`].
#[derive(Clone, Copy, Debug)]
pub struct RelocsIter<'b> {
    image: NativeModuleImage<'b>,
    next_index: usize,
}

impl Iterator for RelocsIter<'_> {
    type Item = NativeReloc;

    fn next(&mut self) -> Option<NativeReloc> {
        let item = self.image.reloc_at(self.next_index)?;
        self.next_index += 1;
        Some(item)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.image.reloc_count.saturating_sub(self.next_index);
        (rem, Some(rem))
    }
}

impl ExactSizeIterator for RelocsIter<'_> {}
impl FusedIterator for RelocsIter<'_> {}
