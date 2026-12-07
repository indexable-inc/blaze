//! Zero-copy mmap `BZTI01` pre-compiled toolchain image (`core`/`alloc`/`std`/`bstd`).
//!
//! # Binary Layout (all integers little-endian, 8-byte aligned sections)
//!
//! - **Header (32 bytes, offset 0)**:
//!   - `[0..8]`:   `magic` = [`TOOLCHAIN_IMAGE_MAGIC`] (`*b"BZTI01\0\0"`)
//!   - `[8..12]`:  `version` = [`TOOLCHAIN_IMAGE_VERSION`] (`1`)
//!   - `[12..16]`: `entry_count: u32`
//!   - `[16..20]`: `directory_offset: u32` (`32`, 8-byte aligned)
//!   - `[20..24]`: `payload_offset: u32` (`32 + entry_count * 64`, 8-byte aligned)
//!   - `[24..28]`: `payload_len: u32`
//!   - `[28..32]`: `reserved: u32` (must be `0`)
//! - **Sorted Directory Table (`entry_count * 64` bytes, 8-byte aligned)**:
//!   Strictly ascending by `(EntryKind, ItemKey)`, no duplicates. Each 64-byte row:
//!   - `[0]`:      `kind: u8` (`0 = Head`, `1 = Bzir01`, `2 = PolyCode`)
//!   - `[1..8]`:   `reserved: [u8; 7]` (must be `[0; 7]`)
//!   - `[8..24]`:  `key: u128` (`ItemKey`)
//!   - `[24..56]`: `content_id: [u8; 32]` (`ContentId`)
//!   - `[56..60]`: `offset: u32` (byte offset relative to `payload_offset`)
//!   - `[60..64]`: `len: u32` (byte length in payload slab)
//! - **Flat Payload Slab (`payload_len` bytes + `0..7` zero pad bytes to 8-byte alignment)**:
//!   Payloads written in sorted directory order so encoding is byte-for-byte deterministic
//!   regardless of insertion order (Rule 25).
//! - **Whole-Image BLAKE3 Checksum Trailer (32 bytes, 8-byte aligned)**:
//!   `ContentId::of(TOOLCHAIN_IMAGE_CHECKSUM_DOMAIN, &bytes[..bytes.len() - 32])`, verified ONCE
//!   on [`VerifiedToolchainImage::open`] (Rule 74).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::marker::PhantomData;
use core::cmp::Ordering;
use core::fmt;

use blaze_ids::ContentId;
use blaze_own::{AllocFailure, Brand, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedVec};
use blaze_own::cap::CompactVec;
use crate::guarded::guard;
use blaze_typeck::ItemKey;

/// Magic header identifying a `BZTI01` zero-copy toolchain image.
pub const TOOLCHAIN_IMAGE_MAGIC: [u8; 8] = *b"BZTI01\0\0";

/// Format version of `BZTI01` toolchain images.
pub const TOOLCHAIN_IMAGE_VERSION: u32 = 1;

/// BLAKE3 domain tag for whole-image integrity verification (Rule 21, Rule 74).
pub const TOOLCHAIN_IMAGE_CHECKSUM_DOMAIN: &str = "blaze-ladder toolchain-image BZTI01 1";

/// Upper bound on directory entries accepted in a single toolchain image (Rule 18).
pub const MAX_TOOLCHAIN_IMAGE_ENTRIES: u32 = 1 << 22;

const HEADER_LEN: usize = 32;
const HEADER_LEN_U32: u32 = 32;
const DIR_ENTRY_LEN: usize = 64;
const DIR_ENTRY_LEN_U32: u32 = 64;
const CHECKSUM_LEN: usize = 32;

/// Content category of an entry inside a `BZTI01` toolchain image.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum EntryKind {
    /// Pre-parsed / pre-indexed item head metadata.
    Head = 0,
    /// Drop-elaborated unified typed IR (`BZIR01`) body bundle.
    Bzir01 = 1,
    /// Layout-erased polymorphic compiled code record (`PolyCanon`).
    PolyCode = 2,
}

impl EntryKind {
    /// Encodes `self` into its stable wire discriminant without `as` casts.
    #[inline]
    pub const fn to_byte(self) -> u8 {
        match self {
            EntryKind::Head => 0,
            EntryKind::Bzir01 => 1,
            EntryKind::PolyCode => 2,
        }
    }

    /// Decodes a wire discriminant byte, rejecting unknown values.
    #[inline]
    pub const fn from_byte(byte: u8) -> Option<EntryKind> {
        match byte {
            0 => Some(EntryKind::Head),
            1 => Some(EntryKind::Bzir01),
            2 => Some(EntryKind::PolyCode),
            _ => None,
        }
    }
}

/// Typed errors from building or verifying a `BZTI01` toolchain image (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ToolchainImageError {
    /// Leading 8 bytes do not match [`TOOLCHAIN_IMAGE_MAGIC`].
    BadMagic,
    /// Header version does not equal [`TOOLCHAIN_IMAGE_VERSION`].
    UnsupportedVersion { found: u32 },
    /// Buffer ended before the named section completed.
    Truncated { what: &'static str },
    /// Buffer contains unconsumed bytes beyond the payload slab and checksum trailer.
    TrailingBytes { extra: usize },
    /// Whole-image BLAKE3 checksum did not match the trailer.
    ChecksumMismatch { expected: ContentId, actual: ContentId },
    /// Reserved or padding bytes were non-zero.
    NonZeroReserved { what: &'static str },
    /// Header section offsets or alignment violated the `BZTI01` layout.
    InvalidLayout { what: &'static str },
    /// Entry count exceeded [`MAX_TOOLCHAIN_IMAGE_ENTRIES`].
    TooManyEntries { count: u32 },
    /// Directory row carried an unknown [`EntryKind`] byte.
    InvalidEntryKind { raw: u8, index: u32 },
    /// Directory rows were not strictly ascending by `(EntryKind, ItemKey)`.
    UnsortedDirectory { index: u32 },
    /// Builder received two entries with the same `(EntryKind, ItemKey)`.
    DuplicateEntry { kind: EntryKind, key: ItemKey },
    /// A directory row's `(offset, len)` extended past the payload slab.
    PayloadOutOfBounds { index: u32, offset: u32, len: u32, payload_len: u32 },
    /// Arithmetic or `u32` range overflow while sizing or encoding an image.
    SizeOverflow { what: &'static str },
    /// Explicit allocator refused an allocation.
    Alloc(AllocFailure),
}

impl fmt::Display for ToolchainImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ToolchainImageError::BadMagic => write!(f, "toolchain_image(BZTI01): bad magic bytes"),
            ToolchainImageError::UnsupportedVersion { found } => {
                write!(f, "toolchain_image(BZTI01): unsupported version {found} (expected {TOOLCHAIN_IMAGE_VERSION})")
            }
            ToolchainImageError::Truncated { what } => {
                write!(f, "toolchain_image(BZTI01): truncated inside {what}")
            }
            ToolchainImageError::TrailingBytes { extra } => {
                write!(f, "toolchain_image(BZTI01): {extra} unexpected trailing bytes")
            }
            ToolchainImageError::ChecksumMismatch { expected, actual } => {
                write!(f, "toolchain_image(BZTI01): BLAKE3 checksum mismatch (expected {expected}, got {actual})")
            }
            ToolchainImageError::NonZeroReserved { what } => {
                write!(f, "toolchain_image(BZTI01): non-zero reserved bytes in {what}")
            }
            ToolchainImageError::InvalidLayout { what } => {
                write!(f, "toolchain_image(BZTI01): invalid layout field `{what}`")
            }
            ToolchainImageError::TooManyEntries { count } => {
                write!(f, "toolchain_image(BZTI01): entry count {count} exceeds cap {MAX_TOOLCHAIN_IMAGE_ENTRIES}")
            }
            ToolchainImageError::InvalidEntryKind { raw, index } => {
                write!(f, "toolchain_image(BZTI01): invalid entry kind {raw} at directory row {index}")
            }
            ToolchainImageError::UnsortedDirectory { index } => {
                write!(f, "toolchain_image(BZTI01): directory not strictly ascending at row {index}")
            }
            ToolchainImageError::DuplicateEntry { kind, key } => {
                write!(f, "toolchain_image(BZTI01): duplicate entry ({kind:?}, {:#x})", key.0)
            }
            ToolchainImageError::PayloadOutOfBounds { index, offset, len, payload_len } => {
                write!(
                    f,
                    "toolchain_image(BZTI01): row {index} payload range {offset}..+{len} exceeds slab length {payload_len}"
                )
            }
            ToolchainImageError::SizeOverflow { what } => {
                write!(f, "toolchain_image(BZTI01): size overflow in {what}")
            }
            ToolchainImageError::Alloc(why) => write!(f, "toolchain_image(BZTI01): allocation failed: {why}"),
        }
    }
}

impl core::error::Error for ToolchainImageError {}

/// Staged entry inside [`ToolchainImageBuilder`]. Stores zero allocator handles.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StagedEntry {
    kind: EntryKind,
    key: ItemKey,
    content_id: ContentId,
    payload_start: u32,
    payload_len: u32,
}

/// Sans-IO builder for a zero-copy `BZTI01` toolchain image with ZERO stored allocators.
///
/// Owns buffers tied to `'id`; pass `&BrandedAlloc<'id, A>` on each mutating and encoding call.
/// The erased handles borrow that same allocator for each operation. Release the builder via
/// [`DropWith::drop_with`] or [`Self::free`].
#[blaze::linear]
pub struct ToolchainImageBuilder<'id> {
    entries: CompactVec<StagedEntry>,
    payloads: CompactVec<u8>,
    brand: PhantomData<Brand<'id>>,
}

impl<'id> ToolchainImageBuilder<'id> {
    /// Creates an empty builder without allocating.
    #[inline]
    pub const fn new() -> Self {
        Self { entries: CompactVec::new(), payloads: CompactVec::new(), brand: PhantomData }
    }

    /// Number of staged entries.
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff no entries have been staged.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Stages one content-addressed toolchain entry. Insertion order does not affect encoded bytes.
    pub fn try_push<A: Allocator>(
        &mut self,
        kind: EntryKind,
        key: ItemKey,
        content_id: ContentId,
        payload: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), ToolchainImageError> {
        let next_count = u32::try_from(self.entries.len())
            .ok()
            .and_then(|n| n.checked_add(1))
            .ok_or(ToolchainImageError::SizeOverflow { what: "entry count" })?;
        if next_count > MAX_TOOLCHAIN_IMAGE_ENTRIES {
            return Err(ToolchainImageError::TooManyEntries { count: next_count });
        }
        let payload_start = u32::try_from(self.payloads.len())
            .map_err(|_| ToolchainImageError::SizeOverflow { what: "payload start" })?;
        let payload_len = u32::try_from(payload.len())
            .map_err(|_| ToolchainImageError::SizeOverflow { what: "payload length" })?;
        let _ = payload_start
            .checked_add(payload_len)
            .ok_or(ToolchainImageError::SizeOverflow { what: "payload slab total" })?;

        let prev_payload_len = self.payloads.len();
        let staged = StagedEntry { kind, key, content_id, payload_start, payload_len };
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.payloads.try_extend_from_slice(payload).map_err(ToolchainImageError::Alloc)?;
            if let Err(refused) = self.entries.try_push(staged) {
                self.payloads.truncate(prev_payload_len);
                return Err(ToolchainImageError::Alloc(refused.why));
            }
        }
        Ok(())
    }

    /// Encodes all staged entries into a deterministic, 8-byte-aligned `BZTI01` image buffer with
    /// a whole-image BLAKE3 checksum trailer.
    ///
    /// Rejects duplicate `(EntryKind, ItemKey)` keys with [`ToolchainImageError::DuplicateEntry`].
    pub fn try_encode<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, u8>, ToolchainImageError> {
        let entry_count = u32::try_from(self.entries.len())
            .map_err(|_| ToolchainImageError::SizeOverflow { what: "entry count" })?;
        if entry_count > MAX_TOOLCHAIN_IMAGE_ENTRIES {
            return Err(ToolchainImageError::TooManyEntries { count: entry_count });
        }
        let count_usize = self.entries.len();

        // Build deterministic sorted permutation of staged entries without mutating `self`.
        let erased = Erased::new(alloc.alloc());
        let scratch = erased.handle();
        let mut order = with alloc = scratch {
            let mut order = guard(CompactVec::try_with_capacity(count_usize).map_err(ToolchainImageError::Alloc)?, scratch);
            for idx in 0..entry_count {
                order.0.try_push(idx).map_err(|r| ToolchainImageError::Alloc(r.why))?;
            }
            order
        };
        let staged = self.entries.as_slice();
        order.0.as_mut_slice().sort_unstable_by(|&a, &b| {
            let ea = usize::try_from(a).ok().and_then(|i| staged.get(i));
            let eb = usize::try_from(b).ok().and_then(|i| staged.get(i));
            match (ea, eb) {
                (Some(la), Some(lb)) => (la.kind, la.key).cmp(&(lb.kind, lb.key)),
                _ => a.cmp(&b),
            }
        });

        // Reject duplicates and compute exact payload slab length.
        let mut prev_key: Option<(EntryKind, ItemKey)> = None;
        let mut payload_len_u32: u32 = 0;
        for &idx in order.0.as_slice() {
            let idx_usize = usize::try_from(idx)
                .map_err(|_| ToolchainImageError::SizeOverflow { what: "entry index" })?;
            let entry = staged
                .get(idx_usize)
                .ok_or(ToolchainImageError::InvalidLayout { what: "staged entry index" })?;
            let pair = (entry.kind, entry.key);
            if prev_key == Some(pair) {
                return Err(ToolchainImageError::DuplicateEntry { kind: entry.kind, key: entry.key });
            }
            prev_key = Some(pair);
            payload_len_u32 = payload_len_u32
                .checked_add(entry.payload_len)
                .ok_or(ToolchainImageError::SizeOverflow { what: "payload slab" })?;
        }

        let dir_bytes_u32 = entry_count
            .checked_mul(DIR_ENTRY_LEN_U32)
            .ok_or(ToolchainImageError::SizeOverflow { what: "directory bytes" })?;
        let payload_offset_u32 = HEADER_LEN_U32
            .checked_add(dir_bytes_u32)
            .ok_or(ToolchainImageError::SizeOverflow { what: "payload offset" })?;
        let pad_len_u32 = (8u32.wrapping_sub(payload_len_u32 % 8)) % 8;
        let body_len_u32 = payload_offset_u32
            .checked_add(payload_len_u32)
            .and_then(|n| n.checked_add(pad_len_u32))
            .ok_or(ToolchainImageError::SizeOverflow { what: "image body length" })?;
        let total_len = usize::try_from(body_len_u32)
            .ok()
            .and_then(|n| n.checked_add(CHECKSUM_LEN))
            .ok_or(ToolchainImageError::SizeOverflow { what: "image total length" })?;

        let out_vec = UnmanagedVec::try_with_capacity_in(alloc, total_len)
            .map_err(ToolchainImageError::Alloc)?;
        let mut out = LinearGuard::new(out_vec, |v| v.free(alloc));

        // 1. Header (32 bytes, 8-byte aligned).
        out.try_extend_from_slice(alloc, &TOOLCHAIN_IMAGE_MAGIC)
            .map_err(ToolchainImageError::Alloc)?;
        out.try_extend_from_slice(alloc, &TOOLCHAIN_IMAGE_VERSION.to_le_bytes())
            .map_err(ToolchainImageError::Alloc)?;
        out.try_extend_from_slice(alloc, &entry_count.to_le_bytes())
            .map_err(ToolchainImageError::Alloc)?;
        out.try_extend_from_slice(alloc, &HEADER_LEN_U32.to_le_bytes())
            .map_err(ToolchainImageError::Alloc)?;
        out.try_extend_from_slice(alloc, &payload_offset_u32.to_le_bytes())
            .map_err(ToolchainImageError::Alloc)?;
        out.try_extend_from_slice(alloc, &payload_len_u32.to_le_bytes())
            .map_err(ToolchainImageError::Alloc)?;
        out.try_extend_from_slice(alloc, &0u32.to_le_bytes())
            .map_err(ToolchainImageError::Alloc)?;

        // 2. Sorted 64-byte directory rows.
        let mut running_offset: u32 = 0;
        let zero_pad_7 = [0u8; 7];
        for &idx in order.0.as_slice() {
            let idx_usize = usize::try_from(idx)
                .map_err(|_| ToolchainImageError::SizeOverflow { what: "entry index" })?;
            let entry = staged
                .get(idx_usize)
                .ok_or(ToolchainImageError::InvalidLayout { what: "staged entry index" })?;
            out.try_push(alloc, entry.kind.to_byte())
                .map_err(|r| ToolchainImageError::Alloc(r.why))?;
            out.try_extend_from_slice(alloc, &zero_pad_7)
                .map_err(ToolchainImageError::Alloc)?;
            out.try_extend_from_slice(alloc, &entry.key.0.to_le_bytes())
                .map_err(ToolchainImageError::Alloc)?;
            out.try_extend_from_slice(alloc, &entry.content_id.0)
                .map_err(ToolchainImageError::Alloc)?;
            out.try_extend_from_slice(alloc, &running_offset.to_le_bytes())
                .map_err(ToolchainImageError::Alloc)?;
            out.try_extend_from_slice(alloc, &entry.payload_len.to_le_bytes())
                .map_err(ToolchainImageError::Alloc)?;
            running_offset = running_offset
                .checked_add(entry.payload_len)
                .ok_or(ToolchainImageError::SizeOverflow { what: "running payload offset" })?;
        }

        // 3. Flat payload slab in sorted directory order.
        let staged_payloads = self.payloads.as_slice();
        for &idx in order.0.as_slice() {
            let idx_usize = usize::try_from(idx)
                .map_err(|_| ToolchainImageError::SizeOverflow { what: "entry index" })?;
            let entry = staged
                .get(idx_usize)
                .ok_or(ToolchainImageError::InvalidLayout { what: "staged entry index" })?;
            let start = usize::try_from(entry.payload_start)
                .map_err(|_| ToolchainImageError::SizeOverflow { what: "staged payload start" })?;
            let len = usize::try_from(entry.payload_len)
                .map_err(|_| ToolchainImageError::SizeOverflow { what: "staged payload length" })?;
            let end = start
                .checked_add(len)
                .ok_or(ToolchainImageError::SizeOverflow { what: "staged payload end" })?;
            let bytes = staged_payloads
                .get(start..end)
                .ok_or(ToolchainImageError::InvalidLayout { what: "staged payload slice" })?;
            out.try_extend_from_slice(alloc, bytes)
                .map_err(ToolchainImageError::Alloc)?;
        }

        // 4. Zero padding to 8-byte alignment + 32-byte whole-image BLAKE3 checksum trailer.
        let pad_zeros = [0u8; 7];
        let pad_usize = usize::try_from(pad_len_u32)
            .map_err(|_| ToolchainImageError::SizeOverflow { what: "padding length" })?;
        let pad_slice = pad_zeros
            .get(..pad_usize)
            .ok_or(ToolchainImageError::InvalidLayout { what: "padding length" })?;
        out.try_extend_from_slice(alloc, pad_slice)
            .map_err(ToolchainImageError::Alloc)?;

        let checksum = ContentId::of(TOOLCHAIN_IMAGE_CHECKSUM_DOMAIN, out.as_slice());
        out.try_extend_from_slice(alloc, &checksum.0)
            .map_err(ToolchainImageError::Alloc)?;

        Ok(LinearGuard::dismiss(out))
    }

    /// Releases all backing buffers using `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let Self { entries, payloads, brand: _ } = self;
        let erased = Erased::new(alloc.alloc());
        let alloc = erased.handle();
        let _payloads = guard(payloads, alloc);
        entries.drop_with(alloc);
    }
}

impl Default for ToolchainImageBuilder<'_> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ToolchainImageBuilder<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Borrowed view of one verified directory entry and its payload bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ToolchainImageEntry<'b> {
    pub kind: EntryKind,
    pub key: ItemKey,
    pub content_id: ContentId,
    pub offset: u32,
    pub len: u32,
    pub payload: &'b [u8],
}

/// Proof-carrying zero-copy view over a verified `BZTI01` mmap slice (Rule 74).
///
/// [`Self::open`] verifies magic, version, whole-image BLAKE3 checksum, 8-byte section alignment,
/// strictly ascending directory ordering, valid entry kinds, zero reserved bytes, and in-bounds
/// payload spans once. Subsequent [`Self::lookup`] calls allocate zero bytes and run in O(log N).
#[derive(Clone, Copy, Debug)]
pub struct VerifiedToolchainImage<'b> {
    directory: &'b [u8],
    payloads: &'b [u8],
    entry_count: u32,
    checksum: ContentId,
}

impl<'b> VerifiedToolchainImage<'b> {
    /// Verifies `bytes` once and returns a zero-copy proof-carrying view (Rule 74).
    pub fn open(bytes: &'b [u8]) -> Result<Self, ToolchainImageError> {
        let min_len = HEADER_LEN + CHECKSUM_LEN;
        if bytes.len() < min_len {
            return Err(ToolchainImageError::Truncated { what: "header and checksum" });
        }
        let magic = bytes
            .get(0..8)
            .ok_or(ToolchainImageError::Truncated { what: "magic" })?;
        if magic != TOOLCHAIN_IMAGE_MAGIC {
            return Err(ToolchainImageError::BadMagic);
        }
        let version = read_u32(bytes, 8, "version")?;
        if version != TOOLCHAIN_IMAGE_VERSION {
            return Err(ToolchainImageError::UnsupportedVersion { found: version });
        }

        // Verify whole-image BLAKE3 checksum once before trusting any offsets or directory rows.
        let body_end = bytes
            .len()
            .checked_sub(CHECKSUM_LEN)
            .ok_or(ToolchainImageError::Truncated { what: "checksum trailer" })?;
        let body = bytes
            .get(..body_end)
            .ok_or(ToolchainImageError::Truncated { what: "image body" })?;
        let trailer = bytes
            .get(body_end..)
            .ok_or(ToolchainImageError::Truncated { what: "checksum trailer" })?;
        let expected = ContentId(read_bytes_32(trailer, 0, "checksum trailer")?);
        let actual = ContentId::of(TOOLCHAIN_IMAGE_CHECKSUM_DOMAIN, body);
        if actual != expected {
            return Err(ToolchainImageError::ChecksumMismatch { expected, actual });
        }

        let entry_count = read_u32(body, 12, "entry_count")?;
        let directory_offset = read_u32(body, 16, "directory_offset")?;
        let payload_offset = read_u32(body, 20, "payload_offset")?;
        let payload_len = read_u32(body, 24, "payload_len")?;
        let reserved = read_u32(body, 28, "reserved")?;

        if reserved != 0 {
            return Err(ToolchainImageError::NonZeroReserved { what: "header" });
        }
        if entry_count > MAX_TOOLCHAIN_IMAGE_ENTRIES {
            return Err(ToolchainImageError::TooManyEntries { count: entry_count });
        }
        if directory_offset != HEADER_LEN_U32 || directory_offset % 8 != 0 {
            return Err(ToolchainImageError::InvalidLayout { what: "directory_offset" });
        }
        let dir_bytes_u32 = entry_count
            .checked_mul(DIR_ENTRY_LEN_U32)
            .ok_or(ToolchainImageError::SizeOverflow { what: "directory bytes" })?;
        let expected_payload_offset = directory_offset
            .checked_add(dir_bytes_u32)
            .ok_or(ToolchainImageError::SizeOverflow { what: "payload offset" })?;
        if payload_offset != expected_payload_offset || payload_offset % 8 != 0 {
            return Err(ToolchainImageError::InvalidLayout { what: "payload_offset" });
        }

        let payload_offset_usize = usize::try_from(payload_offset)
            .map_err(|_| ToolchainImageError::SizeOverflow { what: "payload offset" })?;
        let payload_len_usize = usize::try_from(payload_len)
            .map_err(|_| ToolchainImageError::SizeOverflow { what: "payload length" })?;
        let payload_end = payload_offset_usize
            .checked_add(payload_len_usize)
            .ok_or(ToolchainImageError::SizeOverflow { what: "payload end" })?;
        let pad_len = (8usize.wrapping_sub(payload_len_usize % 8)) % 8;
        let expected_body_len = payload_end
            .checked_add(pad_len)
            .ok_or(ToolchainImageError::SizeOverflow { what: "body length" })?;

        if body.len() < expected_body_len {
            return Err(ToolchainImageError::Truncated { what: "payload slab" });
        }
        if body.len() > expected_body_len {
            return Err(ToolchainImageError::TrailingBytes { extra: body.len() - expected_body_len });
        }
        let pad_bytes = body
            .get(payload_end..expected_body_len)
            .ok_or(ToolchainImageError::Truncated { what: "payload padding" })?;
        if pad_bytes.iter().any(|&b| b != 0) {
            return Err(ToolchainImageError::NonZeroReserved { what: "payload padding" });
        }

        let dir_start = usize::try_from(directory_offset)
            .map_err(|_| ToolchainImageError::SizeOverflow { what: "directory offset" })?;
        let directory = body
            .get(dir_start..payload_offset_usize)
            .ok_or(ToolchainImageError::Truncated { what: "directory table" })?;
        let payloads = body
            .get(payload_offset_usize..payload_end)
            .ok_or(ToolchainImageError::Truncated { what: "payload slab" })?;

        // Verify every directory row once: valid kind, zero reserved, strictly ascending (kind, key),
        // and in-bounds payload range.
        let mut prev: Option<(EntryKind, ItemKey)> = None;
        for idx in 0..entry_count {
            let row = directory_row(directory, idx)
                .ok_or(ToolchainImageError::Truncated { what: "directory row" })?;
            let raw_kind = *row
                .first()
                .ok_or(ToolchainImageError::Truncated { what: "directory kind" })?;
            let kind = EntryKind::from_byte(raw_kind)
                .ok_or(ToolchainImageError::InvalidEntryKind { raw: raw_kind, index: idx })?;
            let reserved_pad = row
                .get(1..8)
                .ok_or(ToolchainImageError::Truncated { what: "directory reserved" })?;
            if reserved_pad.iter().any(|&b| b != 0) {
                return Err(ToolchainImageError::NonZeroReserved { what: "directory entry" });
            }
            let key = ItemKey(read_u128(row, 8, "directory key")?);
            let pair = (kind, key);
            if let Some(before) = prev
                && before >= pair
            {
                return Err(ToolchainImageError::UnsortedDirectory { index: idx });
            }
            prev = Some(pair);

            let offset = read_u32(row, 56, "directory payload offset")?;
            let len = read_u32(row, 60, "directory payload len")?;
            let end_u32 = offset.checked_add(len).ok_or(ToolchainImageError::PayloadOutOfBounds {
                index: idx,
                offset,
                len,
                payload_len,
            })?;
            if end_u32 > payload_len {
                return Err(ToolchainImageError::PayloadOutOfBounds {
                    index: idx,
                    offset,
                    len,
                    payload_len,
                });
            }
        }

        Ok(Self { directory, payloads, entry_count, checksum: expected })
    }

    /// Number of verified entries in this image.
    #[inline]
    pub const fn len(&self) -> u32 {
        self.entry_count
    }

    /// Returns `true` iff this image contains zero entries.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.entry_count == 0
    }

    /// Verified whole-image BLAKE3 checksum.
    #[inline]
    pub const fn checksum(&self) -> ContentId {
        self.checksum
    }

    /// Zero-allocation O(log N) binary search over the verified directory table.
    pub fn lookup(&self, kind: EntryKind, key: ItemKey) -> Option<(ContentId, &'b [u8])> {
        let mut lo: u32 = 0;
        let mut hi: u32 = self.entry_count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let row = directory_row(self.directory, mid)?;
            let row_kind = EntryKind::from_byte(*row.first()?)?;
            let row_key = ItemKey(read_u128_opt(row, 8)?);
            match (row_kind, row_key).cmp(&(kind, key)) {
                Ordering::Equal => {
                    let content_id = ContentId(read_bytes_32_opt(row, 24)?);
                    let offset = usize::try_from(read_u32_opt(row, 56)?).ok()?;
                    let len = usize::try_from(read_u32_opt(row, 60)?).ok()?;
                    let end = offset.checked_add(len)?;
                    let payload = self.payloads.get(offset..end)?;
                    return Some((content_id, payload));
                }
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
            }
        }
        None
    }

    /// Returns the verified directory entry at `index` in zero-copy form.
    pub fn get(&self, index: u32) -> Option<ToolchainImageEntry<'b>> {
        if index >= self.entry_count {
            return None;
        }
        let row = directory_row(self.directory, index)?;
        let kind = EntryKind::from_byte(*row.first()?)?;
        let key = ItemKey(read_u128_opt(row, 8)?);
        let content_id = ContentId(read_bytes_32_opt(row, 24)?);
        let offset = read_u32_opt(row, 56)?;
        let len = read_u32_opt(row, 60)?;
        let start = usize::try_from(offset).ok()?;
        let len_usize = usize::try_from(len).ok()?;
        let end = start.checked_add(len_usize)?;
        let payload = self.payloads.get(start..end)?;
        Some(ToolchainImageEntry { kind, key, content_id, offset, len, payload })
    }
}

#[inline]
fn directory_row(directory: &[u8], index: u32) -> Option<&[u8]> {
    let idx = usize::try_from(index).ok()?;
    let start = idx.checked_mul(DIR_ENTRY_LEN)?;
    let end = start.checked_add(DIR_ENTRY_LEN)?;
    directory.get(start..end)
}

#[inline]
fn read_u32_opt(bytes: &[u8], offset: usize) -> Option<u32> {
    let end = offset.checked_add(4)?;
    let slice = bytes.get(offset..end)?;
    let arr: [u8; 4] = slice.try_into().ok()?;
    Some(u32::from_le_bytes(arr))
}

#[inline]
fn read_u32(bytes: &[u8], offset: usize, what: &'static str) -> Result<u32, ToolchainImageError> {
    read_u32_opt(bytes, offset).ok_or(ToolchainImageError::Truncated { what })
}

#[inline]
fn read_u128_opt(bytes: &[u8], offset: usize) -> Option<u128> {
    let end = offset.checked_add(16)?;
    let slice = bytes.get(offset..end)?;
    let arr: [u8; 16] = slice.try_into().ok()?;
    Some(u128::from_le_bytes(arr))
}

#[inline]
fn read_u128(bytes: &[u8], offset: usize, what: &'static str) -> Result<u128, ToolchainImageError> {
    read_u128_opt(bytes, offset).ok_or(ToolchainImageError::Truncated { what })
}

#[inline]
fn read_bytes_32_opt(bytes: &[u8], offset: usize) -> Option<[u8; 32]> {
    let end = offset.checked_add(32)?;
    let slice = bytes.get(offset..end)?;
    slice.try_into().ok()
}

#[inline]
fn read_bytes_32(bytes: &[u8], offset: usize, what: &'static str) -> Result<[u8; 32], ToolchainImageError> {
    read_bytes_32_opt(bytes, offset).ok_or(ToolchainImageError::Truncated { what })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::with_brand;

    fn sample_id(tag: u8) -> ContentId {
        ContentId::of("blaze-ladder toolchain-image test sample 1", &[tag])
    }

    #[test]
    fn round_trip_encode_open_and_lookup_all_kinds() {
        let heap = blaze_own::testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(heap, brand);
            let mut builder = ToolchainImageBuilder::new();
            assert!(builder.is_empty());

            let head_key = ItemKey(0x0001_0000_0000_0042);
            let bzir_key = ItemKey(0x0002_0000_0000_0099);
            let poly_key = ItemKey(0x0001_0000_0000_0042); // Same ItemKey under a different EntryKind!
            let empty_key = ItemKey(0x0003_0000_0000_0001);

            let head_id = sample_id(1);
            let bzir_id = sample_id(2);
            let poly_id = sample_id(3);
            let empty_id = sample_id(4);

            assert_eq!(builder.try_push(EntryKind::PolyCode, poly_key, poly_id, b"poly-code-bytes", &alloc), Ok(()));
            assert_eq!(builder.try_push(EntryKind::Head, head_key, head_id, b"head-meta", &alloc), Ok(()));
            assert_eq!(builder.try_push(EntryKind::Bzir01, bzir_key, bzir_id, b"BZIR01-payload-data", &alloc), Ok(()));
            assert_eq!(builder.try_push(EntryKind::Head, empty_key, empty_id, b"", &alloc), Ok(()));
            assert_eq!(builder.len(), 4);

            let encoded_res = builder.try_encode(&alloc);
            builder.drop_with(&alloc);
            assert!(encoded_res.is_ok(), "encode failed: {:?}", encoded_res.as_ref().err());
            let Ok(encoded) = encoded_res else {
                return;
            };

            // Total image length is 8-byte aligned.
            assert_eq!(encoded.len() % 8, 0);

            let view_res = VerifiedToolchainImage::open(encoded.as_slice());
            assert!(view_res.is_ok(), "open failed: {:?}", view_res.as_ref().err());
            let Ok(view) = view_res else {
                encoded.drop_with(&alloc);
                return;
            };
            assert_eq!(view.len(), 4);
            assert!(!view.is_empty());

            assert_eq!(view.lookup(EntryKind::Head, head_key), Some((head_id, &b"head-meta"[..])));
            assert_eq!(view.lookup(EntryKind::Head, empty_key), Some((empty_id, &b""[..])));
            assert_eq!(view.lookup(EntryKind::Bzir01, bzir_key), Some((bzir_id, &b"BZIR01-payload-data"[..])));
            assert_eq!(view.lookup(EntryKind::PolyCode, poly_key), Some((poly_id, &b"poly-code-bytes"[..])));
            assert_eq!(view.lookup(EntryKind::Bzir01, head_key), None);
            assert_eq!(view.lookup(EntryKind::PolyCode, ItemKey(0xDEAD)), None);

            // Verify sorted directory order via `get`.
            let e0 = view.get(0);
            let e1 = view.get(1);
            let e2 = view.get(2);
            let e3 = view.get(3);
            assert!(e0.is_some() && e1.is_some() && e2.is_some() && e3.is_some());
            assert_eq!(view.get(4), None);
            if let (Some(r0), Some(r1), Some(r2), Some(r3)) = (e0, e1, e2, e3) {
                assert_eq!((r0.kind, r0.key), (EntryKind::Head, head_key));
                assert_eq!((r1.kind, r1.key), (EntryKind::Head, empty_key));
                assert_eq!((r2.kind, r2.key), (EntryKind::Bzir01, bzir_key));
                assert_eq!((r3.kind, r3.key), (EntryKind::PolyCode, poly_key));
            }

            encoded.drop_with(&alloc);
        });
    }

    #[test]
    fn deterministic_byte_for_byte_regardless_of_insertion_order() {
        let heap = blaze_own::testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(heap, brand);
            let items: [(EntryKind, ItemKey, ContentId, &[u8]); 6] = [
                (EntryKind::Head, ItemKey(10), sample_id(10), b"alpha"),
                (EntryKind::Head, ItemKey(20), sample_id(20), b"beta-123"),
                (EntryKind::Bzir01, ItemKey(5), sample_id(30), b"gamma-ir"),
                (EntryKind::Bzir01, ItemKey(99), sample_id(40), b"delta"),
                (EntryKind::PolyCode, ItemKey(1), sample_id(50), b"eps-code"),
                (EntryKind::PolyCode, ItemKey(77), sample_id(60), b"zeta-code-long"),
            ];

            let mut fwd = ToolchainImageBuilder::new();
            for &(k, key, id, payload) in items.iter() {
                assert_eq!(fwd.try_push(k, key, id, payload, &alloc), Ok(()));
            }
            let mut rev = ToolchainImageBuilder::new();
            for &(k, key, id, payload) in items.iter().rev() {
                assert_eq!(rev.try_push(k, key, id, payload, &alloc), Ok(()));
            }
            let mut perm = ToolchainImageBuilder::new();
            for &idx in &[3usize, 0, 5, 2, 4, 1] {
                let (k, key, id, payload) = items[idx];
                assert_eq!(perm.try_push(k, key, id, payload, &alloc), Ok(()));
            }

            let enc_fwd = fwd.try_encode(&alloc);
            let enc_rev = rev.try_encode(&alloc);
            let enc_perm = perm.try_encode(&alloc);
            fwd.drop_with(&alloc);
            rev.drop_with(&alloc);
            perm.drop_with(&alloc);

            let Ok(b1) = enc_fwd else {
                if let Ok(b2) = enc_rev {
                    b2.drop_with(&alloc);
                }
                if let Ok(b3) = enc_perm {
                    b3.drop_with(&alloc);
                }
                assert_eq!(0u32, 1u32, "fwd encode failed");
                return;
            };
            let Ok(b2) = enc_rev else {
                b1.drop_with(&alloc);
                if let Ok(b3) = enc_perm {
                    b3.drop_with(&alloc);
                }
                assert_eq!(0u32, 1u32, "rev encode failed");
                return;
            };
            let Ok(b3) = enc_perm else {
                b1.drop_with(&alloc);
                b2.drop_with(&alloc);
                assert_eq!(0u32, 1u32, "perm encode failed");
                return;
            };
            assert_eq!(b1.as_slice(), b2.as_slice());
            assert_eq!(b1.as_slice(), b3.as_slice());
            b1.drop_with(&alloc);
            b2.drop_with(&alloc);
            b3.drop_with(&alloc);
        });
    }

    #[test]
    fn rejects_duplicate_entries_on_encode() {
        let heap = blaze_own::testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(heap, brand);
            let mut builder = ToolchainImageBuilder::new();
            let k = ItemKey(0xCAFE);
            assert_eq!(builder.try_push(EntryKind::Bzir01, k, sample_id(1), b"a", &alloc), Ok(()));
            assert_eq!(builder.try_push(EntryKind::Bzir01, k, sample_id(2), b"b", &alloc), Ok(()));
            match builder.try_encode(&alloc) {
                Ok(unexpected) => {
                    unexpected.drop_with(&alloc);
                    builder.drop_with(&alloc);
                    assert_eq!(0u32, 1u32, "duplicate entries must be rejected");
                }
                Err(err) => {
                    assert_eq!(err, ToolchainImageError::DuplicateEntry { kind: EntryKind::Bzir01, key: k });
                    builder.drop_with(&alloc);
                }
            }
        });
    }

    #[test]
    fn rejects_corruption_truncation_bad_magic_and_unsorted_directory() {
        let heap = blaze_own::testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(heap, brand);
            let mut builder = ToolchainImageBuilder::new();
            assert_eq!(builder.try_push(EntryKind::Head, ItemKey(1), sample_id(1), b"one", &alloc), Ok(()));
            assert_eq!(builder.try_push(EntryKind::PolyCode, ItemKey(2), sample_id(2), b"two-bytes", &alloc), Ok(()));
            let base_res = builder.try_encode(&alloc);
            builder.drop_with(&alloc);
            assert!(base_res.is_ok(), "encode failed: {:?}", base_res.as_ref().err());
            let Ok(base) = base_res else {
                return;
            };

            // 1. Bad magic rejected.
            let bad_magic_res = base.try_clone_in(&alloc);
            assert!(bad_magic_res.is_ok(), "clone failed");
            let Ok(mut bad_magic) = bad_magic_res else {
                base.drop_with(&alloc);
                return;
            };
            bad_magic.as_mut_slice()[0] ^= 0xFF;
            assert_eq!(VerifiedToolchainImage::open(bad_magic.as_slice()).err(), Some(ToolchainImageError::BadMagic));
            bad_magic.drop_with(&alloc);

            // 2. Truncation at every prefix length rejected.
            for cut in 0..base.len() {
                assert!(
                    VerifiedToolchainImage::open(&base.as_slice()[..cut]).is_err(),
                    "truncated slice of len {cut} must fail"
                );
            }

            // 3. Single 1-bit flip anywhere after header magic/version fails checksum verification.
            for byte_idx in 12..base.len() {
                let flipped_res = base.try_clone_in(&alloc);
                assert!(flipped_res.is_ok(), "clone failed");
                let Ok(mut flipped) = flipped_res else {
                    base.drop_with(&alloc);
                    return;
                };
                flipped.as_mut_slice()[byte_idx] ^= 0x01;
                assert!(
                    matches!(
                        VerifiedToolchainImage::open(flipped.as_slice()),
                        Err(ToolchainImageError::ChecksumMismatch { .. })
                    ),
                    "1-bit flip at byte {byte_idx} must fail BLAKE3 checksum"
                );
                flipped.drop_with(&alloc);
            }

            // 4. Unsorted directory rejected EVEN WITH a recomputed valid BLAKE3 checksum!
            let unsorted_res = base.try_clone_in(&alloc);
            assert!(unsorted_res.is_ok(), "clone failed");
            let Ok(mut unsorted) = unsorted_res else {
                base.drop_with(&alloc);
                return;
            };
            {
                let buf = unsorted.as_mut_slice();
                let mut row0 = [0u8; DIR_ENTRY_LEN];
                let mut row1 = [0u8; DIR_ENTRY_LEN];
                row0.copy_from_slice(&buf[HEADER_LEN..HEADER_LEN + DIR_ENTRY_LEN]);
                row1.copy_from_slice(&buf[HEADER_LEN + DIR_ENTRY_LEN..HEADER_LEN + 2 * DIR_ENTRY_LEN]);
                buf[HEADER_LEN..HEADER_LEN + DIR_ENTRY_LEN].copy_from_slice(&row1);
                buf[HEADER_LEN + DIR_ENTRY_LEN..HEADER_LEN + 2 * DIR_ENTRY_LEN].copy_from_slice(&row0);
                let body_end = buf.len() - CHECKSUM_LEN;
                let fresh_checksum = ContentId::of(TOOLCHAIN_IMAGE_CHECKSUM_DOMAIN, &buf[..body_end]);
                buf[body_end..].copy_from_slice(&fresh_checksum.0);
            }
            assert_eq!(
                VerifiedToolchainImage::open(unsorted.as_slice()).err(),
                Some(ToolchainImageError::UnsortedDirectory { index: 1 })
            );
            unsorted.drop_with(&alloc);

            base.drop_with(&alloc);
        });
    }

    #[test]
    fn empty_image_round_trips() {
        let heap = blaze_own::testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(heap, brand);
            let builder = ToolchainImageBuilder::new();
            let encoded_res = builder.try_encode(&alloc);
            builder.drop_with(&alloc);
            assert!(encoded_res.is_ok(), "empty encode failed");
            let Ok(encoded) = encoded_res else {
                return;
            };

            let view_res = VerifiedToolchainImage::open(encoded.as_slice());
            assert!(view_res.is_ok(), "empty open failed");
            let Ok(view) = view_res else {
                encoded.drop_with(&alloc);
                return;
            };
            assert!(view.is_empty());
            assert_eq!(view.len(), 0);
            assert_eq!(view.lookup(EntryKind::Head, ItemKey(0)), None);
            encoded.drop_with(&alloc);
        });
    }
}
