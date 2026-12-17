//! Deterministic self-contained JIT bundle archive (`BZBA01`): packages a closed `BZEX01` boot
//! image together with zero or more embedded project-built native libraries (`.dylib`/`.so`
//! `BNL2` images and auxiliary native artifacts), each carrying its full 32-byte BLAKE3 content
//! digest, host-path-free archive filename, target triple metadata, and ordered Rust C-export
//! `words` symbols.
//!
//! Layout (all integers little-endian, every section 8-byte zero-padded, zero trailing bytes):
//!
//! - `[0..80]` fixed header (`HEADER_LEN`):
//!   - `[0..8]`   magic `BZBA01\0\0`
//!   - `[8..12]`  version `1`
//!   - `[12..16]` flags `0`
//!   - `[16..24]` `boot_image_offset` (`80`)
//!   - `[24..32]` `boot_image_len`
//!   - `[32..40]` `entries_offset`
//!   - `[40..44]` `entry_count`
//!   - `[44..48]` `words_count`
//!   - `[48..56]` `strings_offset`
//!   - `[56..64]` `strings_len`
//!   - `[64..72]` `words_offset`
//!   - `[72..80]` `reserved` (`0`)
//! - `boot_image` bytes (8-byte zero-padded)
//! - `entry_count` fixed 112-byte native directory rows (`NATIVE_ROW_LEN`)
//! - `strings` UTF-8 metadata table (archive names + target triples, 8-byte zero-padded)
//! - `words` flat table (`words_count * 32` bytes: Rust C-export `Symbol`s in exact `BNL2` order)
//! - contiguous native payload slabs (each 8-byte zero-padded)
//!
//! Zero host build paths: every embedded entry's `name` is validated as a plain safe ASCII
//! filename (no `/`, `\`, `:`, `\0`, `.`, or `..`) at both encode and decode time.

use core::fmt;

use crate::sink::Bytes;

/// Magic bytes of a `BZBA01` self-contained bundle archive.
pub const MAGIC: [u8; 8] = *b"BZBA01\0\0";

/// Binary schema version of [`MAGIC`].
pub const VERSION: u32 = 1;

/// Fixed header length in bytes (multiple of 8).
pub const HEADER_LEN: usize = 80;

/// Fixed directory row length per embedded native artifact (multiple of 8).
pub const NATIVE_ROW_LEN: usize = 112;

/// Maximum number of embedded native artifacts in one bundle archive.
pub const MOST_EMBEDDED_NATIVES: usize = 64;

/// Maximum byte length of one embedded native artifact payload (256 MiB).
pub const MOST_EMBEDDED_NATIVE_BYTES: usize = 256 << 20;

/// Maximum byte length of a complete `BZBA01` archive payload (768 MiB).
pub const MOST_ARCHIVE_BYTES: usize = crate::MOST_BOOT_IMAGE_BYTES + MOST_EMBEDDED_NATIVE_BYTES;

/// Maximum byte length of a validated archive filename.
pub const MOST_NAME_BYTES: usize = 128;

/// Maximum byte length of a validated target triple string.
pub const MOST_TARGET_BYTES: usize = 64;

/// Maximum total Rust C-export words across all embedded native entries.
pub const MOST_NATIVE_WORDS: usize = 1 << 16;

/// Entry flag: native library must load eagerly (has C initializers or shadows pure libc).
pub const NATIVE_FLAG_EAGER: u32 = 1 << 0;

const NATIVE_FLAGS_KNOWN: u32 = NATIVE_FLAG_EAGER;

/// Canonical host target triple matching `blaze-cli`'s `TargetTriple::host()` (`graph::TRIPLE`).
pub const fn host_target_triple() -> &'static str {
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        "aarch64-apple-darwin"
    }
    #[cfg(all(target_arch = "x86_64", target_os = "macos"))]
    {
        "x86_64-apple-darwin"
    }
    #[cfg(all(target_arch = "aarch64", target_os = "linux"))]
    {
        "aarch64-unknown-linux-gnu"
    }
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    {
        "x86_64-unknown-linux-gnu"
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_os = "macos"),
        all(target_arch = "x86_64", target_os = "macos"),
        all(target_arch = "aarch64", target_os = "linux"),
        all(target_arch = "x86_64", target_os = "linux"),
    )))]
    {
        "unknown"
    }
}

/// Kind of native library embedded inside a `BZBA01` bundle archive.
#[repr(u32)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NativeArtifactKind {
    /// Blaze's unified `BNL2` shared library linking workspace `.a`/`.o` archives, Rust callbacks
    /// (`words`), C initializers (`__blaze_inits`), and system library dependencies.
    Bnl2Dylib = 0,
    /// Auxiliary project-built dynamic library (`.dylib` / `.so`) loaded in declared order.
    DynamicLib = 1,
    /// Raw static archive (`.a`) payload metadata/bytes.
    StaticArchive = 2,
}

impl NativeArtifactKind {
    const fn tag(self) -> u32 {
        match self {
            Self::Bnl2Dylib => 0,
            Self::DynamicLib => 1,
            Self::StaticArchive => 2,
        }
    }

    fn from_u32(raw: u32) -> Option<NativeArtifactKind> {
        match raw {
            0 => Some(NativeArtifactKind::Bnl2Dylib),
            1 => Some(NativeArtifactKind::DynamicLib),
            2 => Some(NativeArtifactKind::StaticArchive),
            _ => None,
        }
    }
}

/// One embedded native library handed to [`encode`].
#[derive(Clone, Copy)]
pub struct NativeArtifactInput<'a> {
    /// Content-addressed record identity (`BNL2` key, or equal to payload BLAKE3 digest).
    pub record_id: [u8; 32],
    /// Artifact kind (`Bnl2Dylib`, `DynamicLib`, or `StaticArchive`).
    pub kind: NativeArtifactKind,
    /// Whether the library requires eager loading (C initializers or pure-libc overrides).
    pub eager: bool,
    /// Plain safe filename (no host directories, slashes, or traversal).
    pub name: &'a str,
    /// Target triple string (e.g. `"aarch64-apple-darwin"`).
    pub target: &'a str,
    /// Ordered Rust C-export function symbols (`[u8; 32]`) matching `BNL2`'s word table.
    pub words: &'a [[u8; 32]],
    /// Exact raw native library bytes; BLAKE3 digest is computed automatically by [`encode`].
    pub payload: &'a [u8],
}

/// Why a `BZBA01` bundle archive could not be encoded, decoded, or verified.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BundleArchiveError {
    /// Archive exceeds [`MOST_ARCHIVE_BYTES`] or lacks the 80-byte header.
    SizeBounds,
    /// First 8 bytes are not [`MAGIC`].
    BadMagic,
    /// Header schema version is not [`VERSION`].
    BadVersion { found: u32 },
    /// Non-zero reserved header bytes or unknown flags.
    ReservedHeader,
    /// Embedded boot image is empty or exceeds [`crate::MOST_BOOT_IMAGE_BYTES`].
    BootImageBounds,
    /// More embedded native entries than [`MOST_EMBEDDED_NATIVES`].
    TooManyNatives { count: usize },
    /// More than one primary `Bnl2Dylib` entry in a single bundle archive.
    MultiplePrimaryBnl2,
    /// Total Rust C-export word count exceeds [`MOST_NATIVE_WORDS`].
    TooManyWords { count: usize },
    /// Archive filename is empty, too long, or contains path separators/unsafe bytes.
    InvalidName { index: usize },
    /// Target triple metadata is empty, too long, or malformed.
    InvalidTarget { index: usize },
    /// Native payload is empty or exceeds [`MOST_EMBEDDED_NATIVE_BYTES`].
    InvalidPayloadBounds { index: usize },
    /// Non-`Bnl2Dylib` entry declared Rust callback words.
    UnexpectedWords { index: usize },
    /// Unknown [`NativeArtifactKind`] discriminant.
    UnknownKind { index: usize, raw: u32 },
    /// Unknown entry flags bit set.
    UnknownEntryFlags { index: usize, flags: u32 },
    /// Section offsets or lengths overflow, overlap, or disagree with canonical order.
    SectionLayout { what: &'static str },
    /// Non-zero byte in 8-byte alignment padding.
    NonZeroPadding { what: &'static str },
    /// String slice is not valid UTF-8.
    InvalidUtf8 { index: usize },
    /// Trailing bytes exist past the final native payload slab.
    TrailingBytes { extra: usize },
    /// Embedded native library bytes do not match their stored 32-byte BLAKE3 digest.
    NativeDigestMismatch { index: usize },
}

impl fmt::Display for BundleArchiveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::SizeBounds => f.write_str("BZBA01 bundle archive size is out of bounds"),
            Self::BadMagic => f.write_str("bundle payload does not start with BZBA01 magic"),
            Self::BadVersion { found } => write!(f, "unsupported BZBA01 bundle archive version {found} (expected {VERSION})"),
            Self::ReservedHeader => f.write_str("non-zero reserved flags or bytes in BZBA01 header"),
            Self::BootImageBounds => f.write_str("embedded BZEX01 boot image is empty or exceeds limit"),
            Self::TooManyNatives { count } => {
                write!(f, "bundle archive has {count} embedded native libraries, exceeding limit {MOST_EMBEDDED_NATIVES}")
            }
            Self::MultiplePrimaryBnl2 => f.write_str("bundle archive contains more than one primary BNL2 native library"),
            Self::TooManyWords { count } => {
                write!(f, "bundle archive has {count} native export words, exceeding limit {MOST_NATIVE_WORDS}")
            }
            Self::InvalidName { index } => {
                write!(f, "embedded native library #{index} has an invalid or path-bearing filename")
            }
            Self::InvalidTarget { index } => {
                write!(f, "embedded native library #{index} has an invalid target triple")
            }
            Self::InvalidPayloadBounds { index } => {
                write!(f, "embedded native library #{index} payload is empty or exceeds limit")
            }
            Self::UnexpectedWords { index } => {
                write!(f, "embedded native library #{index} declares BNL2 words on a non-BNL2 artifact")
            }
            Self::UnknownKind { index, raw } => {
                write!(f, "embedded native library #{index} has unknown kind {raw}")
            }
            Self::UnknownEntryFlags { index, flags } => {
                write!(f, "embedded native library #{index} has unknown flags {flags:#x}")
            }
            Self::SectionLayout { what } => write!(f, "invalid BZBA01 section layout ({what})"),
            Self::NonZeroPadding { what } => write!(f, "non-zero alignment padding in BZBA01 ({what})"),
            Self::InvalidUtf8 { index } => write!(f, "embedded native library #{index} metadata is not valid UTF-8"),
            Self::TrailingBytes { extra } => write!(f, "BZBA01 bundle archive has {extra} trailing bytes"),
            Self::NativeDigestMismatch { index } => {
                write!(f, "embedded native library #{index} failed BLAKE3 integrity verification")
            }
        }
    }
}

impl core::error::Error for BundleArchiveError {}

/// Validates an embedded native library filename: plain safe ASCII filename only (zero host
/// directories, slashes, colons, NULs, `.`, or `..`).
pub fn validate_archive_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || bytes.len() > MOST_NAME_BYTES || name == "." || name == ".." {
        return false;
    }
    bytes.iter().all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_' | b'+'))
}

/// Validates a target triple string (e.g. `aarch64-apple-darwin`, `x86_64-unknown-linux-gnu`).
pub fn validate_target_triple(target: &str) -> bool {
    let bytes = target.as_bytes();
    if bytes.is_empty() || bytes.len() > MOST_TARGET_BYTES {
        return false;
    }
    let mut saw_dash = false;
    for &b in bytes {
        if b == b'-' {
            saw_dash = true;
        } else if !(b.is_ascii_alphanumeric() || b == b'_') {
            return false;
        }
    }
    saw_dash && bytes.first() != Some(&b'-') && bytes.last() != Some(&b'-')
}

/// Round a byte length up to the next eight-byte boundary without wrapping.
pub(crate) fn padded_len(len: usize) -> Option<usize> {
    len.checked_add(7).map(|n| n & !7)
}

fn push_zero_pad(out: &mut impl Bytes, start: usize) -> Result<(), BundleArchiveError> {
    let len = out.as_mut_slice().len().checked_sub(start).ok_or(BundleArchiveError::SizeBounds)?;
    let padded = padded_len(len).ok_or(BundleArchiveError::SizeBounds)?;
    let pad = padded.checked_sub(len).ok_or(BundleArchiveError::SizeBounds)?;
    if pad != 0 {
        out.extend_from_slice([0u8; 8].get(..pad).ok_or(BundleArchiveError::SizeBounds)?);
    }
    Ok(())
}

fn read_u32(bytes: &[u8], at: usize) -> Result<u32, BundleArchiveError> {
    let end = at.checked_add(4).ok_or(BundleArchiveError::SectionLayout { what: "u32 overflow" })?;
    let slice = bytes.get(at..end).ok_or(BundleArchiveError::SectionLayout { what: "truncated u32" })?;
    let raw: [u8; 4] = slice.try_into().map_err(|_| BundleArchiveError::SectionLayout { what: "truncated u32" })?;
    Ok(u32::from_le_bytes(raw))
}

fn read_u64(bytes: &[u8], at: usize) -> Result<u64, BundleArchiveError> {
    let end = at.checked_add(8).ok_or(BundleArchiveError::SectionLayout { what: "u64 overflow" })?;
    let slice = bytes.get(at..end).ok_or(BundleArchiveError::SectionLayout { what: "truncated u64" })?;
    let raw: [u8; 8] = slice.try_into().map_err(|_| BundleArchiveError::SectionLayout { what: "truncated u64" })?;
    Ok(u64::from_le_bytes(raw))
}

/// The same encoder accepts a capability vector paired with its allocator or any byte sink.
pub use self::encode_into as encode;

/// Appends a deterministic archive to the caller's byte sink, rolling back on failure.
pub fn encode_into(
    boot_image: &[u8],
    natives: &[NativeArtifactInput<'_>],
    out: &mut impl Bytes,
) -> Result<(), BundleArchiveError> {
    if boot_image.is_empty() || boot_image.len() > crate::MOST_BOOT_IMAGE_BYTES {
        return Err(BundleArchiveError::BootImageBounds);
    }
    if natives.len() > MOST_EMBEDDED_NATIVES {
        return Err(BundleArchiveError::TooManyNatives { count: natives.len() });
    }

    let mut primary_bnl2 = false;
    let mut total_words: usize = 0;
    let mut strings_len: usize = 0;
    let mut total_payload_padded: usize = 0;

    for (index, entry) in natives.iter().enumerate() {
        if entry.kind == NativeArtifactKind::Bnl2Dylib {
            if primary_bnl2 {
                return Err(BundleArchiveError::MultiplePrimaryBnl2);
            }
            primary_bnl2 = true;
        } else if !entry.words.is_empty() {
            return Err(BundleArchiveError::UnexpectedWords { index });
        }
        if !validate_archive_name(entry.name) {
            return Err(BundleArchiveError::InvalidName { index });
        }
        if !validate_target_triple(entry.target) {
            return Err(BundleArchiveError::InvalidTarget { index });
        }
        if entry.payload.is_empty() || entry.payload.len() > MOST_EMBEDDED_NATIVE_BYTES {
            return Err(BundleArchiveError::InvalidPayloadBounds { index });
        }
        total_words = total_words
            .checked_add(entry.words.len())
            .ok_or(BundleArchiveError::TooManyWords { count: usize::MAX })?;
        if total_words > MOST_NATIVE_WORDS {
            return Err(BundleArchiveError::TooManyWords { count: total_words });
        }
        strings_len = strings_len
            .checked_add(entry.name.len())
            .and_then(|n| n.checked_add(entry.target.len()))
            .ok_or(BundleArchiveError::SectionLayout { what: "strings_len overflow" })?;
        let padded_payload = padded_len(entry.payload.len())
            .ok_or(BundleArchiveError::SectionLayout { what: "payload padding overflow" })?;
        total_payload_padded = total_payload_padded
            .checked_add(padded_payload)
            .ok_or(BundleArchiveError::SizeBounds)?;
    }

    let boot_padded = padded_len(boot_image.len()).ok_or(BundleArchiveError::BootImageBounds)?;
    let entries_bytes = natives
        .len()
        .checked_mul(NATIVE_ROW_LEN)
        .ok_or(BundleArchiveError::SectionLayout { what: "entries size overflow" })?;
    let strings_padded = padded_len(strings_len)
        .ok_or(BundleArchiveError::SectionLayout { what: "strings padding overflow" })?;
    let words_bytes = total_words
        .checked_mul(32)
        .ok_or(BundleArchiveError::SectionLayout { what: "words size overflow" })?;

    let boot_image_offset = HEADER_LEN;
    let entries_offset = boot_image_offset
        .checked_add(boot_padded)
        .ok_or(BundleArchiveError::SizeBounds)?;
    let strings_offset = entries_offset
        .checked_add(entries_bytes)
        .ok_or(BundleArchiveError::SizeBounds)?;
    let words_offset = strings_offset
        .checked_add(strings_padded)
        .ok_or(BundleArchiveError::SizeBounds)?;
    let payloads_offset = words_offset
        .checked_add(words_bytes)
        .ok_or(BundleArchiveError::SizeBounds)?;
    let total_len = payloads_offset
        .checked_add(total_payload_padded)
        .ok_or(BundleArchiveError::SizeBounds)?;
    if total_len > MOST_ARCHIVE_BYTES {
        return Err(BundleArchiveError::SizeBounds);
    }

    let to_u64 = |v: usize, what: &'static str| u64::try_from(v).map_err(|_| BundleArchiveError::SectionLayout { what });
    let to_u32 = |v: usize, what: &'static str| u32::try_from(v).map_err(|_| BundleArchiveError::SectionLayout { what });

    let start = out.as_mut_slice().len();
    let end = start.checked_add(total_len).ok_or(BundleArchiveError::SizeBounds)?;
    if isize::try_from(end).is_err() {
        return Err(BundleArchiveError::SizeBounds);
    }
    let res = (|| -> Result<(), BundleArchiveError> {
        out.reserve(total_len);

        // 1. Header (80 bytes).
        out.extend_from_slice(&MAGIC);
        out.extend_from_slice(&VERSION.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes()); // flags
        out.extend_from_slice(&to_u64(boot_image_offset, "boot_image_offset")?.to_le_bytes());
        out.extend_from_slice(&to_u64(boot_image.len(), "boot_image_len")?.to_le_bytes());
        out.extend_from_slice(&to_u64(entries_offset, "entries_offset")?.to_le_bytes());
        out.extend_from_slice(&to_u32(natives.len(), "entry_count")?.to_le_bytes());
        out.extend_from_slice(&to_u32(total_words, "words_count")?.to_le_bytes());
        out.extend_from_slice(&to_u64(strings_offset, "strings_offset")?.to_le_bytes());
        out.extend_from_slice(&to_u64(strings_len, "strings_len")?.to_le_bytes());
        out.extend_from_slice(&to_u64(words_offset, "words_offset")?.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes()); // reserved

        // 2. Boot image (8-byte zero-padded relative to `start`).
        out.extend_from_slice(boot_image);
        push_zero_pad(out, start)?;

        // 3. Native entry directory rows (112 bytes each).
        let mut str_cursor: usize = 0;
        let mut word_cursor: usize = 0;
        let mut payload_cursor: usize = payloads_offset;
        for entry in natives {
            let digest = blaze_blake3::hash(entry.payload);
            let name_off = to_u32(str_cursor, "name_off")?;
            let name_len = to_u32(entry.name.len(), "name_len")?;
            str_cursor = str_cursor.checked_add(entry.name.len()).ok_or(BundleArchiveError::SizeBounds)?;
            let target_off = to_u32(str_cursor, "target_off")?;
            let target_len = to_u32(entry.target.len(), "target_len")?;
            str_cursor = str_cursor.checked_add(entry.target.len()).ok_or(BundleArchiveError::SizeBounds)?;
            let words_start = to_u32(word_cursor, "words_start")?;
            let words_count = to_u32(entry.words.len(), "words_count")?;
            word_cursor = word_cursor.checked_add(entry.words.len()).ok_or(BundleArchiveError::SizeBounds)?;
            let payload_off = to_u64(payload_cursor, "payload_offset")?;
            let payload_len = to_u64(entry.payload.len(), "payload_len")?;
            payload_cursor = payload_cursor
                .checked_add(entry.payload.len())
                .and_then(padded_len)
                .ok_or(BundleArchiveError::SizeBounds)?;
            let flags = if entry.eager { NATIVE_FLAG_EAGER } else { 0 };

            out.extend_from_slice(&entry.record_id);
            out.extend_from_slice(&digest);
            out.extend_from_slice(&entry.kind.tag().to_le_bytes());
            out.extend_from_slice(&flags.to_le_bytes());
            out.extend_from_slice(&name_off.to_le_bytes());
            out.extend_from_slice(&name_len.to_le_bytes());
            out.extend_from_slice(&target_off.to_le_bytes());
            out.extend_from_slice(&target_len.to_le_bytes());
            out.extend_from_slice(&words_start.to_le_bytes());
            out.extend_from_slice(&words_count.to_le_bytes());
            out.extend_from_slice(&payload_off.to_le_bytes());
            out.extend_from_slice(&payload_len.to_le_bytes());
        }

        // 4. Metadata string table (8-byte zero-padded relative to `start`).
        for entry in natives {
            out.extend_from_slice(entry.name.as_bytes());
            out.extend_from_slice(entry.target.as_bytes());
        }
        push_zero_pad(out, start)?;

        // 5. Flat Rust C-export words table.
        for entry in natives {
            for word in entry.words {
                out.extend_from_slice(word);
            }
        }

        // 6. Native library payloads (each 8-byte zero-padded relative to `start`).
        for entry in natives {
            out.extend_from_slice(entry.payload);
            push_zero_pad(out, start)?;
        }

        if out.as_mut_slice().len() != end {
            return Err(BundleArchiveError::SectionLayout { what: "encoded archive length mismatch" });
        }
        Ok(())
    })();
    if res.is_err() {
        out.truncate(start);
    }
    res
}

/// Zero-copy validated view over a `BZBA01` self-contained bundle archive.
#[derive(Clone, Copy)]
pub struct BundleArchiveView<'a> {
    bytes: &'a [u8],
    boot_image: &'a [u8],
    entries: &'a [u8],
    entry_count: usize,
    strings: &'a [u8],
    words: &'a [u8],
}

/// Zero-copy validated view over one embedded native library inside a [`BundleArchiveView`].
#[derive(Clone, Copy)]
pub struct NativeArtifactView<'a> {
    index: usize,
    record_id: [u8; 32],
    content_digest: [u8; 32],
    kind: NativeArtifactKind,
    flags: u32,
    name: &'a str,
    target: &'a str,
    words: &'a [u8],
    payload: &'a [u8],
}

impl<'a> NativeArtifactView<'a> {
    /// Entry index in archive order.
    pub const fn index(&self) -> usize {
        self.index
    }

    /// Content-addressed record identity (`BNL2` key).
    pub const fn record_id(&self) -> [u8; 32] {
        self.record_id
    }

    /// Stored full 32-byte BLAKE3 digest of [`Self::payload`].
    pub const fn content_digest(&self) -> [u8; 32] {
        self.content_digest
    }

    /// Kind of embedded native artifact.
    pub const fn kind(&self) -> NativeArtifactKind {
        self.kind
    }

    /// Whether the library requires eager loading (C initializers or pure-libc overrides).
    pub const fn eager(&self) -> bool {
        (self.flags & NATIVE_FLAG_EAGER) != 0
    }

    /// Validated host-path-free archive filename.
    pub const fn name(&self) -> &'a str {
        self.name
    }

    /// Validated target triple string.
    pub const fn target(&self) -> &'a str {
        self.target
    }

    /// Number of Rust C-export `words` symbols in exact `BNL2` word order.
    pub const fn word_count(&self) -> usize {
        self.words.len() / 32
    }

    /// Returns the `index`-th Rust C-export `Symbol` bytes, or `None` if out of range.
    pub fn word(&self, index: usize) -> Option<[u8; 32]> {
        let start = index.checked_mul(32)?;
        let end = start.checked_add(32)?;
        let slice = self.words.get(start..end)?;
        slice.try_into().ok()
    }

    /// Raw embedded native library bytes.
    pub const fn payload(&self) -> &'a [u8] {
        self.payload
    }

    /// Verifies that `blaze_blake3::hash(self.payload()) == self.content_digest()`.
    pub fn verify_digest(&self) -> Result<(), BundleArchiveError> {
        if blaze_blake3::hash(self.payload) != self.content_digest {
            return Err(BundleArchiveError::NativeDigestMismatch { index: self.index });
        }
        Ok(())
    }
}

impl<'a> BundleArchiveView<'a> {
    /// Structurally validates a `BZBA01` bundle archive without allocating.
    ///
    /// Call [`Self::verify_all_natives`] or [`NativeArtifactView::verify_digest`] to verify the
    /// full 32-byte BLAKE3 content digest of each embedded native payload before unpacking.
    pub fn decode(bytes: &'a [u8]) -> Result<BundleArchiveView<'a>, BundleArchiveError> {
        if bytes.len() < HEADER_LEN || bytes.len() > MOST_ARCHIVE_BYTES {
            return Err(BundleArchiveError::SizeBounds);
        }
        if !bytes.starts_with(&MAGIC) {
            return Err(BundleArchiveError::BadMagic);
        }
        let version = read_u32(bytes, 8)?;
        if version != VERSION {
            return Err(BundleArchiveError::BadVersion { found: version });
        }
        let flags = read_u32(bytes, 12)?;
        let reserved = read_u64(bytes, 72)?;
        if flags != 0 || reserved != 0 {
            return Err(BundleArchiveError::ReservedHeader);
        }

        let boot_image_offset = usize::try_from(read_u64(bytes, 16)?)
            .map_err(|_| BundleArchiveError::SectionLayout { what: "boot_image_offset" })?;
        let boot_image_len = usize::try_from(read_u64(bytes, 24)?)
            .map_err(|_| BundleArchiveError::BootImageBounds)?;
        let entries_offset = usize::try_from(read_u64(bytes, 32)?)
            .map_err(|_| BundleArchiveError::SectionLayout { what: "entries_offset" })?;
        let entry_count = usize::try_from(read_u32(bytes, 40)?)
            .map_err(|_| BundleArchiveError::SectionLayout { what: "entry_count" })?;
        let words_count = usize::try_from(read_u32(bytes, 44)?)
            .map_err(|_| BundleArchiveError::SectionLayout { what: "words_count" })?;
        let strings_offset = usize::try_from(read_u64(bytes, 48)?)
            .map_err(|_| BundleArchiveError::SectionLayout { what: "strings_offset" })?;
        let strings_len = usize::try_from(read_u64(bytes, 56)?)
            .map_err(|_| BundleArchiveError::SectionLayout { what: "strings_len" })?;
        let words_offset = usize::try_from(read_u64(bytes, 64)?)
            .map_err(|_| BundleArchiveError::SectionLayout { what: "words_offset" })?;

        if boot_image_offset != HEADER_LEN {
            return Err(BundleArchiveError::SectionLayout { what: "boot_image_offset != HEADER_LEN" });
        }
        if boot_image_len == 0 || boot_image_len > crate::MOST_BOOT_IMAGE_BYTES {
            return Err(BundleArchiveError::BootImageBounds);
        }
        if entry_count > MOST_EMBEDDED_NATIVES {
            return Err(BundleArchiveError::TooManyNatives { count: entry_count });
        }
        if words_count > MOST_NATIVE_WORDS {
            return Err(BundleArchiveError::TooManyWords { count: words_count });
        }

        let take_padded = |start: usize, len: usize, what: &'static str| -> Result<(&'a [u8], usize), BundleArchiveError> {
            let end = start.checked_add(len).ok_or(BundleArchiveError::SectionLayout { what })?;
            let padded = padded_len(end).ok_or(BundleArchiveError::SectionLayout { what })?;
            let slice = bytes.get(start..end).ok_or(BundleArchiveError::SectionLayout { what })?;
            let pad = bytes.get(end..padded).ok_or(BundleArchiveError::SectionLayout { what })?;
            if pad.iter().any(|&b| b != 0) {
                return Err(BundleArchiveError::NonZeroPadding { what });
            }
            Ok((slice, padded))
        };

        let (boot_image, expected_entries_offset) = take_padded(boot_image_offset, boot_image_len, "boot_image")?;
        if entries_offset != expected_entries_offset {
            return Err(BundleArchiveError::SectionLayout { what: "entries_offset mismatch" });
        }
        let entries_len = entry_count
            .checked_mul(NATIVE_ROW_LEN)
            .ok_or(BundleArchiveError::SectionLayout { what: "entries_len overflow" })?;
        let (entries, expected_strings_offset) = take_padded(entries_offset, entries_len, "entries")?;
        if strings_offset != expected_strings_offset {
            return Err(BundleArchiveError::SectionLayout { what: "strings_offset mismatch" });
        }
        let (strings, expected_words_offset) = take_padded(strings_offset, strings_len, "strings")?;
        if words_offset != expected_words_offset {
            return Err(BundleArchiveError::SectionLayout { what: "words_offset mismatch" });
        }
        let words_len = words_count
            .checked_mul(32)
            .ok_or(BundleArchiveError::SectionLayout { what: "words_len overflow" })?;
        let (words, mut cursor) = take_padded(words_offset, words_len, "words")?;

        let mut primary_bnl2 = false;
        let mut string_cursor = 0;
        let mut expected_word_cursor: usize = 0;

        for (index, row) in entries.chunks_exact(NATIVE_ROW_LEN).enumerate() {
            let kind_raw = read_u32(row, 64)?;
            let kind = NativeArtifactKind::from_u32(kind_raw)
                .ok_or(BundleArchiveError::UnknownKind { index, raw: kind_raw })?;
            if kind == NativeArtifactKind::Bnl2Dylib {
                if primary_bnl2 {
                    return Err(BundleArchiveError::MultiplePrimaryBnl2);
                }
                primary_bnl2 = true;
            }
            let entry_flags = read_u32(row, 68)?;
            if entry_flags & !NATIVE_FLAGS_KNOWN != 0 {
                return Err(BundleArchiveError::UnknownEntryFlags { index, flags: entry_flags });
            }

            let name_off = usize::try_from(read_u32(row, 72)?)
                .map_err(|_| BundleArchiveError::InvalidName { index })?;
            let name_len = usize::try_from(read_u32(row, 76)?)
                .map_err(|_| BundleArchiveError::InvalidName { index })?;
            if name_off != string_cursor {
                return Err(BundleArchiveError::SectionLayout { what: "name not contiguous" });
            }
            if name_len == 0 || name_len > MOST_NAME_BYTES {
                return Err(BundleArchiveError::InvalidName { index });
            }
            let name_end = name_off
                .checked_add(name_len)
                .ok_or(BundleArchiveError::InvalidName { index })?;
            let name_bytes = strings
                .get(name_off..name_end)
                .ok_or(BundleArchiveError::SectionLayout { what: "entry name out of strings" })?;
            let name = core::str::from_utf8(name_bytes).map_err(|_| BundleArchiveError::InvalidUtf8 { index })?;
            if !validate_archive_name(name) {
                return Err(BundleArchiveError::InvalidName { index });
            }

            let target_off = usize::try_from(read_u32(row, 80)?)
                .map_err(|_| BundleArchiveError::InvalidTarget { index })?;
            let target_len = usize::try_from(read_u32(row, 84)?)
                .map_err(|_| BundleArchiveError::InvalidTarget { index })?;
            if target_off != name_end {
                return Err(BundleArchiveError::SectionLayout { what: "target not contiguous" });
            }
            if target_len == 0 || target_len > MOST_TARGET_BYTES {
                return Err(BundleArchiveError::InvalidTarget { index });
            }
            let target_end = target_off
                .checked_add(target_len)
                .ok_or(BundleArchiveError::InvalidTarget { index })?;
            let target_bytes = strings
                .get(target_off..target_end)
                .ok_or(BundleArchiveError::SectionLayout { what: "entry target out of strings" })?;
            let target = core::str::from_utf8(target_bytes).map_err(|_| BundleArchiveError::InvalidUtf8 { index })?;
            if !validate_target_triple(target) {
                return Err(BundleArchiveError::InvalidTarget { index });
            }
            string_cursor = target_end;

            let row_words_start = usize::try_from(read_u32(row, 88)?)
                .map_err(|_| BundleArchiveError::SectionLayout { what: "words_start" })?;
            let row_words_count = usize::try_from(read_u32(row, 92)?)
                .map_err(|_| BundleArchiveError::SectionLayout { what: "words_count" })?;
            if kind != NativeArtifactKind::Bnl2Dylib && row_words_count != 0 {
                return Err(BundleArchiveError::UnexpectedWords { index });
            }
            if row_words_start != expected_word_cursor {
                return Err(BundleArchiveError::SectionLayout { what: "words_start not contiguous" });
            }
            expected_word_cursor = expected_word_cursor
                .checked_add(row_words_count)
                .ok_or(BundleArchiveError::SectionLayout { what: "words cursor overflow" })?;
            if expected_word_cursor > words_count {
                return Err(BundleArchiveError::SectionLayout { what: "entry words exceed header words_count" });
            }

            let payload_off = usize::try_from(read_u64(row, 96)?)
                .map_err(|_| BundleArchiveError::InvalidPayloadBounds { index })?;
            let payload_len = usize::try_from(read_u64(row, 104)?)
                .map_err(|_| BundleArchiveError::InvalidPayloadBounds { index })?;
            if payload_len == 0 || payload_len > MOST_EMBEDDED_NATIVE_BYTES {
                return Err(BundleArchiveError::InvalidPayloadBounds { index });
            }
            if payload_off != cursor {
                return Err(BundleArchiveError::SectionLayout { what: "native payload offset mismatch" });
            }
            let (_, next_cursor) = take_padded(payload_off, payload_len, "native_payload")?;
            cursor = next_cursor;
        }

        if string_cursor != strings_len {
            return Err(BundleArchiveError::SectionLayout { what: "unreferenced trailing strings" });
        }
        if expected_word_cursor != words_count {
            return Err(BundleArchiveError::SectionLayout { what: "unreferenced trailing words" });
        }
        if cursor != bytes.len() {
            return Err(BundleArchiveError::TrailingBytes { extra: bytes.len() - cursor });
        }

        Ok(BundleArchiveView {
            bytes,
            boot_image,
            entries,
            entry_count,
            strings,
            words,
        })
    }

    /// Raw embedded `BZEX01` boot image bytes.
    pub const fn boot_image(&self) -> &'a [u8] {
        self.boot_image
    }

    /// Number of embedded native libraries (`0` for pure-Rust bundles).
    pub const fn native_count(&self) -> usize {
        self.entry_count
    }

    /// Returns a zero-copy view over the `index`-th embedded native library.
    pub fn native(&self, index: usize) -> Option<NativeArtifactView<'a>> {
        if index >= self.entry_count {
            return None;
        }
        let row = self.entries.chunks_exact(NATIVE_ROW_LEN).nth(index)?;
        let record_id = row.get(..32)?.try_into().ok()?;
        let content_digest = row.get(32..64)?.try_into().ok()?;
        let kind = NativeArtifactKind::from_u32(read_u32(row, 64).ok()?)?;
        let flags = read_u32(row, 68).ok()?;
        let name_off = usize::try_from(read_u32(row, 72).ok()?).ok()?;
        let name_len = usize::try_from(read_u32(row, 76).ok()?).ok()?;
        let name = core::str::from_utf8(self.strings.get(name_off..name_off.checked_add(name_len)?)?).ok()?;
        let target_off = usize::try_from(read_u32(row, 80).ok()?).ok()?;
        let target_len = usize::try_from(read_u32(row, 84).ok()?).ok()?;
        let target = core::str::from_utf8(self.strings.get(target_off..target_off.checked_add(target_len)?)?).ok()?;
        let words_start = usize::try_from(read_u32(row, 88).ok()?).ok()?;
        let words_count = usize::try_from(read_u32(row, 92).ok()?).ok()?;
        let words_end = words_start.checked_add(words_count)?.checked_mul(32)?;
        let words = self.words.get(words_start.checked_mul(32)?..words_end)?;
        let payload_off = usize::try_from(read_u64(row, 96).ok()?).ok()?;
        let payload_len = usize::try_from(read_u64(row, 104).ok()?).ok()?;
        let payload = self.bytes.get(payload_off..payload_off.checked_add(payload_len)?)?;
        Some(NativeArtifactView {
            index,
            record_id,
            content_digest,
            kind,
            flags,
            name,
            target,
            words,
            payload,
        })
    }

    /// Verifies the full 32-byte BLAKE3 digest of every embedded native library in order.
    pub fn verify_all_natives(&self) -> Result<(), BundleArchiveError> {
        for index in 0..self.entry_count {
            let entry = self
                .native(index)
                .ok_or(BundleArchiveError::SectionLayout { what: "native entry out of range" })?;
            entry.verify_digest()?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

    use super::*;

    fn buffer<'a>(alloc: Alloc<'a>) -> LinearGuard<Vec<u8>, impl FnOnce(Vec<u8>) + 'a> {
        LinearGuard::new(Vec::new(), move |bytes| bytes.drop_with(alloc))
    }

    #[test]
    fn pure_rust_archive_round_trips_deterministically() {
        let alloc = blaze_own::testing::heap().alloc();
        let boot = b"BZEX01\0\0synthetic-boot-image";
        let mut first = buffer(alloc);
        let mut second = buffer(alloc);
        encode_into(boot, &[], &mut (&mut *first, alloc)).expect("encode pure-rust archive");
        encode_into(boot, &[], &mut (&mut *second, alloc)).expect("encode deterministic repeat");
        assert_eq!(first.as_slice(), second.as_slice(), "encoding must be byte-identical");

        let view = BundleArchiveView::decode(first.as_slice()).expect("decode pure-rust archive");
        assert_eq!(view.boot_image(), boot);
        assert_eq!(view.native_count(), 0);
        assert!(view.native(0).is_none());
        assert_eq!(view.verify_all_natives(), Ok(()));

        // Appending into an unaligned non-empty buffer pads relative to archive start.
        let mut prefixed = buffer(alloc);
        with alloc = alloc { prefixed.extend_from_slice(&[0xee, 0xff, 0x11]); }
        encode_into(boot, &[], &mut (&mut *prefixed, alloc)).expect("encode after unaligned prefix");
        let sliced = BundleArchiveView::decode(&prefixed[3..]).expect("decode unaligned-prefix archive");
        assert_eq!(sliced.boot_image(), boot);
    }

    #[test]
    fn native_archive_round_trips_verifies_blake3_and_rejects_tamper() {
        let alloc = blaze_own::testing::heap().alloc();
        let boot = b"BZEX01\0\0boot-with-native";
        let bnl2_payload = b"\xcf\xfa\xed\xfesynthetic-bnl2-dylib-bytes-0123456789";
        let aux_payload = b"\xcf\xfa\xed\xfeauxiliary-dylib";
        let words = [[0x11u8; 32], [0x22u8; 32]];
        let inputs = [
            NativeArtifactInput {
                record_id: [0xaa; 32],
                kind: NativeArtifactKind::Bnl2Dylib,
                eager: true,
                name: "libblaze_native_aabbcc.dylib",
                target: "aarch64-apple-darwin",
                words: &words,
                payload: bnl2_payload,
            },
            NativeArtifactInput {
                record_id: [0xbb; 32],
                kind: NativeArtifactKind::DynamicLib,
                eager: false,
                name: "libextra_helper.dylib",
                target: "aarch64-apple-darwin",
                words: &[],
                payload: aux_payload,
            },
        ];

        let mut wire = buffer(alloc);
        encode_into(boot, &inputs, &mut (&mut *wire, alloc)).expect("encode archive with natives");

        let view = BundleArchiveView::decode(wire.as_slice()).expect("decode archive");
        assert_eq!(view.boot_image(), boot);
        assert_eq!(view.native_count(), 2);
        view.verify_all_natives().expect("valid digests pass");

        let e0 = view.native(0).expect("entry 0");
        assert_eq!(e0.record_id(), [0xaa; 32]);
        assert_eq!(e0.content_digest(), blaze_blake3::hash(bnl2_payload));
        assert_eq!(e0.kind(), NativeArtifactKind::Bnl2Dylib);
        assert!(e0.eager());
        assert_eq!(e0.name(), "libblaze_native_aabbcc.dylib");
        assert_eq!(e0.target(), "aarch64-apple-darwin");
        assert_eq!(e0.word_count(), 2);
        assert_eq!(e0.word(0), Some([0x11; 32]));
        assert_eq!(e0.word(1), Some([0x22; 32]));
        assert_eq!(e0.word(2), None);
        assert_eq!(e0.payload(), bnl2_payload);

        let e1 = view.native(1).expect("entry 1");
        assert_eq!(e1.kind(), NativeArtifactKind::DynamicLib);
        assert!(!e1.eager());
        assert_eq!(e1.name(), "libextra_helper.dylib");
        assert_eq!(e1.word_count(), 0);
        assert_eq!(e1.payload(), aux_payload);

        // Tamper detection: flipping 1 bit inside the first native payload must fail BLAKE3 check.
        let mut tampered = buffer(alloc);
        with alloc = alloc {
            tampered.reserve(wire.len());
            tampered.extend_from_slice(wire.as_slice());
        }
        let payload_pos = tampered
            .windows(bnl2_payload.len())
            .position(|w| w == bnl2_payload)
            .expect("locate embedded bnl2 payload");
        tampered[payload_pos + 5] ^= 0x01;
        let bad_view = BundleArchiveView::decode(tampered.as_slice()).expect("structural decode still succeeds");
        assert_eq!(
            bad_view.verify_all_natives(),
            Err(BundleArchiveError::NativeDigestMismatch { index: 0 })
        );
    }

    #[test]
    fn refuses_host_paths_traversal_bad_targets_and_structural_corruption() {
        let alloc = blaze_own::testing::heap().alloc();
        let boot = b"BZEX01\0\0boot";
        let payload = b"native-bytes";

        for bad_name in [
            "",
            ".",
            "..",
            "/Users/alice/out/libfoo.a",
            "../libfoo.dylib",
            "dir/libfoo.so",
            "C:\\libfoo.dll",
            "bad name.dylib",
        ] {
            let mut out = buffer(alloc);
            let input = [NativeArtifactInput {
                record_id: [1; 32],
                kind: NativeArtifactKind::Bnl2Dylib,
                eager: false,
                name: bad_name,
                target: "aarch64-apple-darwin",
                words: &[],
                payload,
            }];
            assert_eq!(
                encode_into(boot, &input, &mut (&mut *out, alloc)),
                Err(BundleArchiveError::InvalidName { index: 0 }),
                "must refuse unsafe archive name `{bad_name}`"
            );
        }

        for bad_target in ["", "macos", "-aarch64-darwin", "aarch64-darwin-", "aarch64/apple"] {
            let mut out = buffer(alloc);
            let input = [NativeArtifactInput {
                record_id: [1; 32],
                kind: NativeArtifactKind::Bnl2Dylib,
                eager: false,
                name: "libok.dylib",
                target: bad_target,
                words: &[],
                payload,
            }];
            assert_eq!(
                encode_into(boot, &input, &mut (&mut *out, alloc)),
                Err(BundleArchiveError::InvalidTarget { index: 0 }),
                "must refuse malformed target `{bad_target}`"
            );
        }

        // Duplicate primary BNL2 entry refused.
        let mut out = buffer(alloc);
        let dup_bnl2 = [
            NativeArtifactInput {
                record_id: [1; 32],
                kind: NativeArtifactKind::Bnl2Dylib,
                eager: false,
                name: "liba.dylib",
                target: "aarch64-apple-darwin",
                words: &[],
                payload,
            },
            NativeArtifactInput {
                record_id: [2; 32],
                kind: NativeArtifactKind::Bnl2Dylib,
                eager: false,
                name: "libb.dylib",
                target: "aarch64-apple-darwin",
                words: &[],
                payload,
            },
        ];
        assert_eq!(encode_into(boot, &dup_bnl2, &mut (&mut *out, alloc)), Err(BundleArchiveError::MultiplePrimaryBnl2));

        // Trailing bytes and non-zero padding refused on decode.
        let mut good = buffer(alloc);
        encode_into(boot, &dup_bnl2[..1], &mut (&mut *good, alloc)).expect("encode valid");
        // A shorter but still valid triple leaves a byte inside the string table.
        let row = usize::try_from(read_u64(good.as_slice(), 32).expect("entries offset"))
            .expect("fixture offset fits usize");
        good[row + 84] -= 1;
        assert_eq!(
            BundleArchiveView::decode(good.as_slice()).err(),
            Some(BundleArchiveError::SectionLayout { what: "unreferenced trailing strings" })
        );
        good[row + 84] += 1;
        // A shorter filename leaves a gap before the triple.
        good[row + 76] -= 1;
        assert_eq!(
            BundleArchiveView::decode(good.as_slice()).err(),
            Some(BundleArchiveError::SectionLayout { what: "target not contiguous" })
        );
        good[row + 76] += 1;
        let mut with_trailing = buffer(alloc);
        with alloc = alloc {
            with_trailing.reserve(good.len() + 1);
            with_trailing.extend_from_slice(good.as_slice());
            with_trailing.push(0);
        }
        assert_eq!(
            BundleArchiveView::decode(with_trailing.as_slice()).err(),
            Some(BundleArchiveError::TrailingBytes { extra: 1 })
        );

        let mut bad_pad = buffer(alloc);
        with alloc = alloc {
            bad_pad.reserve(good.len());
            bad_pad.extend_from_slice(good.as_slice());
        }
        let last = bad_pad.len() - 1;
        bad_pad[last] = 0xff; // 12-byte payload has 4 zero pad bytes at end
        assert_eq!(
            BundleArchiveView::decode(bad_pad.as_slice()).err(),
            Some(BundleArchiveError::NonZeroPadding { what: "native_payload" })
        );
    }
}
