//! Sans-IO native `BZEX01`/`BZWC01` bootstrap unpacker core.
//!
//! Decodes Blaze's ONE canonical `BZEX01` store bundle format (`BZWC01` wire
//! segments via [`blaze_remote::store_bundle`]) directly into 16 KiB page-aligned `BLPS` store
//! segments and atomic immutable releases under `$BLAZE_HOME/releases/<digest>/` + atomic
//! `$BLAZE_HOME/releases/current` pointer flip — requiring zero `gzip`, `xz`, `tar`, or `shasum`
//! on the host (Rule 30, Rule 14).

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_cas::plain::{Namespace, PlaceName};
use blaze_ids::ContentId;
use blaze_own::{
    AllocFailure, DropWith, Erased, FixedString, LinearGuard, replace_linear,
    cap::{String as CapString, Vec as CapVec, VecDeque},
};
use blaze_remote::name::PART_MOST;
pub use blaze_remote::store_bundle::{
    BUNDLE_HEADER_LEN, BundleDirEntry, StoreBundleError, StoreBundleExpect, StoreBundleHeader,
    StoreBundleLimits, StreamBundleDecoder, StreamProgress, bundle_prefix_len,
};
use blaze_sha256::Sha256;

/// Target page alignment (16 KiB) for unpacked `BLPS` store segments.
pub const PAGE_SIZE: usize = 16 * 1024;
const _: () = assert!(PAGE_SIZE.is_power_of_two());
const _: () = assert!(1u64 << PAGE_SIZE.trailing_zeros() == blaze_ids::extent::STORE_EXTENT_ALIGNMENT);

/// Maximum accepted byte length for `$BLAZE_HOME` or any validated relative path.
pub const MAX_PATH_BYTES: usize = 4096;

/// Canonical relative path of the atomic current-release pointer inside `$BLAZE_HOME`.
pub const RELEASE_CURRENT_REL: &str = "releases/current";

/// Usage banner for `blaze-launcher bootstrap --help`.
pub const BOOTSTRAP_USAGE: &str = "\
usage: blaze-launcher bootstrap --bundle-stdin --expected-digest <hex> --home <dir> [options]\n\
\n\
Stream a canonical BZEX01 (BZWC01-encoded) store bundle from stdin into 16 KiB page-aligned\n\
BLPS segments under <dir>/store/plain/ and atomically flip <dir>/releases/current.\n\
\n\
Required:\n\
  --bundle-stdin              Read the BZEX01 byte stream from standard input\n\
  --expected-digest <digest>  Expected 64-hex BLAKE3 digest (or blake3:<hex> / sha256:<hex>)\n\
  --home <dir>                Target BLAZE_HOME directory\n\
\n\
Optional:\n\
  --expected-sha256 <hex>     Additional 64-hex SHA-256 pin over raw wire bytes\n\
  --max-segments <count>      Override maximum segment count (<= default 4096)\n\
  --max-raw-bytes <bytes>     Override maximum raw BLPS byte total (<= default 8 GiB)\n\
  -h, --help                  Show this usage text\n";

/// Verified canonical `BLPS` format-4 segment held in 16 KiB page-aligned memory blocks.
pub struct PageAlignedSegment<A: Allocator> {
    storage: CapVec<u8>,
    alloc: A,
    prefix: usize,
}

impl<A: Allocator> Drop for PageAlignedSegment<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() {
            self.storage.clear_and_free();
        }
    }
}

impl<A: Allocator> PageAlignedSegment<A> {
    /// Copies canonical `BLPS` bytes into 16 KiB page-aligned blocks inside `alloc`.
    pub fn from_bytes_in(bytes: &[u8], alloc: A) -> Result<Self, AllocFailure> {
        if bytes.is_empty() {
            return Ok(Self { storage: CapVec::new(), alloc, prefix: 0 });
        }
        // Reserve the largest possible prefix up front so copying cannot move the
        // allocation after we compute the first page boundary.
        let capacity = bytes.len().checked_add(PAGE_SIZE - 1).ok_or(AllocFailure::CapacityOverflow {
            what: "page-aligned BLPS segment", len: bytes.len(), additional: PAGE_SIZE - 1,
        })?;
        // Install the owner before any fallible work. The temporary handle borrows
        // its allocator only while filling the buffer, never across a move.
        let mut segment = Self { storage: CapVec::new(), alloc, prefix: 0 };
        let erased = Erased::new(&segment.alloc);
        with alloc = erased.handle() {
            segment.storage.try_reserve_exact(capacity)?;
            segment.prefix = segment.storage.as_ptr().addr().wrapping_neg() & (PAGE_SIZE - 1);
            segment.storage.try_resize(segment.prefix, 0)?;
            segment.storage.try_extend_from_slice(bytes)?;
        }
        Ok(segment)
    }

    /// Exact canonical `BLPS` segment byte length.
    #[inline]
    pub fn len(&self) -> usize {
        self.storage.len() - self.prefix
    }

    /// Returns `true` when the segment has zero bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Number of 16 KiB page blocks backing this segment.
    #[inline]
    pub fn page_count(&self) -> usize {
        self.chunks().pages.len()
    }

    /// Iterates over 16 KiB page-aligned `(file_offset, bytes)` slices whose concatenation is the
    /// exact canonical `BLPS` segment (`file_offset % PAGE_SIZE == 0`, `bytes.as_ptr().addr() % PAGE_SIZE == 0`).
    #[inline]
    pub fn chunks(&self) -> PageChunks<'_> {
        // The private constructor fills the entire prefix before appending bytes.
        let (_, data) = self.storage.as_slice().split_at(self.prefix);
        PageChunks { pages: data.chunks(PAGE_SIZE), offset: 0 }
    }
}

/// Iterator over 16 KiB page-aligned slices of a [`PageAlignedSegment`].
pub struct PageChunks<'a> {
    pages: core::slice::Chunks<'a, u8>,
    offset: u64,
}

impl<'a> Iterator for PageChunks<'a> {
    type Item = (u64, &'a [u8]);

    fn next(&mut self) -> Option<Self::Item> {
        let page = self.pages.next()?;
        let offset = self.offset;
        let Ok(len) = u64::try_from(page.len()) else { return None };
        self.offset = offset.checked_add(len)?;
        Some((offset, page))
    }
}

/// Canonical 64-bit plain-store segment identifier (`seg-<id:016x>`) derived from the first 8
/// little-endian bytes of a `BLPS` segment's BLAKE3 digest (matches `blaze-cas::plain`).
#[inline]
pub fn segment_id_of(digest: ContentId) -> u64 {
    let [a, b, c, d, e, f, g, h, ..] = digest.0;
    u64::from_le_bytes([a, b, c, d, e, f, g, h])
}

/// Cryptographic root digest expectation verified over the incoming `BZEX01` byte stream.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExpectedDigest {
    /// Canonical `BZEX01` bundle BLAKE3 digest, checked at the header boundary
    /// before allocating directory/segment buffers and authenticated when the prefix is complete.
    Blake3(ContentId),
    /// FIPS 180-4 SHA-256 digest over the raw `BZEX01` wire stream, streamed in one pass and
    /// verified before any atomic promotion at `finish`.
    Sha256([u8; 32]),
    /// Both canonical `BZEX01` BLAKE3 digest and raw wire stream SHA-256 digest must match.
    Both { blake3: ContentId, sha256: [u8; 32] },
}

impl ExpectedDigest {
    /// Parses `blake3:<64-hex>`, `sha256:<64-hex>`, or bare `<64-hex>` (defaulting to BLAKE3).
    pub fn parse(raw: &str) -> Result<Self, BootstrapError> {
        if let Some(hex) = raw.strip_prefix("blake3:") {
            let bytes = decode_hex_32(hex)?;
            return Ok(Self::Blake3(ContentId(bytes)));
        }
        if let Some(hex) = raw.strip_prefix("sha256:") {
            let bytes = decode_hex_32(hex)?;
            return Ok(Self::Sha256(bytes));
        }
        if raw.contains(':') {
            return Err(BootstrapError::InvalidExpectedDigest {
                why: "unsupported digest prefix (expected blake3:<64-hex>, sha256:<64-hex>, or bare <64-hex>)",
            });
        }
        let bytes = decode_hex_32(raw)?;
        Ok(Self::Blake3(ContentId(bytes)))
    }

    /// Adds a SHA-256 expectation alongside an existing BLAKE3 or SHA-256 expectation.
    pub fn with_sha256(self, sha256: [u8; 32]) -> Result<Self, BootstrapError> {
        match self {
            Self::Blake3(blake3) => Ok(Self::Both { blake3, sha256 }),
            Self::Sha256(existing) => {
                if existing != sha256 {
                    return Err(BootstrapError::InvalidExpectedDigest {
                        why: "conflicting SHA-256 expectations between --expected-digest and --expected-sha256",
                    });
                }
                Ok(Self::Sha256(existing))
            }
            Self::Both { blake3, sha256: existing } => {
                if existing != sha256 {
                    return Err(BootstrapError::InvalidExpectedDigest {
                        why: "conflicting SHA-256 expectations",
                    });
                }
                Ok(Self::Both { blake3, sha256: existing })
            }
        }
    }

    /// Expected `BZEX01` bundle BLAKE3 digest, if pinned.
    #[inline]
    pub const fn expected_blake3(self) -> Option<ContentId> {
        match self {
            Self::Blake3(id) | Self::Both { blake3: id, .. } => Some(id),
            Self::Sha256(_) => None,
        }
    }

    /// Expected raw wire stream SHA-256 digest, if pinned.
    #[inline]
    pub const fn expected_sha256(self) -> Option<[u8; 32]> {
        match self {
            Self::Sha256(sha) | Self::Both { sha256: sha, .. } => Some(sha),
            Self::Blake3(_) => None,
        }
    }
}

fn decode_hex_32(hex: &str) -> Result<[u8; 32], BootstrapError> {
    blaze_hex::decode_array(hex.as_bytes()).map_err(BootstrapError::DigestHex)
}

/// Validates a canonical relative path inside `$BLAZE_HOME`.
///
/// Rejects empty paths, oversized paths, NUL/control characters, absolute paths (`/` or `\`),
/// UNC prefixes (`//` or `\\`), Windows backslashes (`\`), drive letters (`C:`), NTFS alternate
/// data streams (`:`), `.` components, empty components, and `..` parent traversal.
pub fn validate_relative_path(path: &str) -> Result<(), BootstrapError> {
    if path.len() > MAX_PATH_BYTES {
        return Err(BootstrapError::PathEscape { why: "relative path exceeds 4096-byte limit" });
    }
    #[cfg(unix)]
    {
        // The portable parser rejects ASCII controls. Retain the C1 check too.
        bstd::safety::SafeRelPath::parse(path).map_err(BootstrapError::RelativePath)?;
        if path.chars().any(char::is_control) {
            return Err(BootstrapError::PathEscape { why: "relative path contains control character" });
        }
        Ok(())
    }
    #[cfg(not(unix))]
    validate_native_relative_path(path)
}

#[cfg(not(unix))]
fn validate_native_relative_path(path: &str) -> Result<(), BootstrapError> {
    if path.is_empty() {
        return Err(BootstrapError::PathEscape { why: "relative path is empty" });
    }
    for ch in path.chars() {
        if ch == '\0' {
            return Err(BootstrapError::PathEscape { why: "relative path contains NUL byte" });
        }
        if ch.is_control() {
            return Err(BootstrapError::PathEscape { why: "relative path contains control character" });
        }
        if ch == '\\' {
            return Err(BootstrapError::PathEscape { why: "relative path contains backslash or UNC separator" });
        }
        if ch == ':' {
            return Err(BootstrapError::PathEscape {
                why: "relative path contains colon (Windows drive letter or NTFS alternate data stream)",
            });
        }
    }
    if path.starts_with('/') {
        return Err(BootstrapError::PathEscape { why: "relative path must not be absolute" });
    }
    for segment in path.split('/') {
        if segment.is_empty() {
            return Err(BootstrapError::PathEscape { why: "relative path contains empty segment" });
        }
        if segment == "." {
            return Err(BootstrapError::PathEscape { why: "relative path contains dot segment" });
        }
        if segment == ".." {
            return Err(BootstrapError::PathEscape { why: "relative path contains parent traversal (..)" });
        }
    }
    Ok(())
}

/// Validates the target `$BLAZE_HOME` directory path across Linux, macOS, and Windows.
///
/// Allows a normal Unix root (`/path/to/.blaze`), relative path (`blaze-home`), or Windows
/// rooted drive path (`C:\Users\dev\.blaze` / `C:/Users/dev/.blaze`), while rejecting empty
/// paths, NUL/control chars, UNC paths (`\\server\share`, `//server/share`), drive-relative
/// paths (`C:foo`), NTFS alternate data streams (`foo:stream`), and `..` traversal components.
pub fn validate_home_path(home: &str) -> Result<(), BootstrapError> {
    if home.is_empty() {
        return Err(BootstrapError::PathEscape { why: "home path is empty" });
    }
    if home.len() > MAX_PATH_BYTES {
        return Err(BootstrapError::PathEscape { why: "home path exceeds 4096-byte limit" });
    }
    for ch in home.chars() {
        if ch == '\0' {
            return Err(BootstrapError::PathEscape { why: "home path contains NUL byte" });
        }
        if ch.is_control() {
            return Err(BootstrapError::PathEscape { why: "home path contains control character" });
        }
    }
    let bytes = home.as_bytes();
    if matches!(bytes, [b'/' | b'\\', b'/' | b'\\', ..]) {
        return Err(BootstrapError::PathEscape { why: "home path must not be a UNC network path" });
    }
    let rest = if matches!(bytes, [drive, b':', ..] if drive.is_ascii_alphabetic()) {
        home.get(2..)
            .and_then(|tail| tail.strip_prefix('/').or_else(|| tail.strip_prefix('\\')))
            .ok_or(BootstrapError::PathEscape {
                why: "Windows drive-relative home path is forbidden (expected drive root like C:\\...)",
            })?
    } else if let Some(stripped) = home.strip_prefix('/') {
        stripped
    } else if home.starts_with('\\') {
        return Err(BootstrapError::PathEscape { why: "home path starts with bare backslash" });
    } else {
        home
    };
    if rest.contains(':') {
        return Err(BootstrapError::PathEscape {
            why: "home path contains colon (NTFS alternate data stream or embedded drive)",
        });
    }
    for component in rest.split(['/', '\\']) {
        if component == ".." {
            return Err(BootstrapError::PathEscape { why: "home path contains parent traversal (..)" });
        }
    }
    Ok(())
}

/// Proof type carrying a validated `$BLAZE_HOME` directory path.
#[derive(PartialEq, Eq, Debug)]
pub struct ValidatedHome<'a>(&'a str);

impl<'a> ValidatedHome<'a> {
    pub fn try_new(raw: &'a str) -> Result<Self, BootstrapError> {
        validate_home_path(raw)?;
        Ok(Self(raw))
    }

    pub fn as_str(&self) -> &str {
        self.0
    }
}

/// An owned, validated path for a queued filesystem effect.
pub struct SafeRelPath<A: Allocator> {
    text: CapString,
    alloc: A,
}

impl<A: Allocator> Drop for SafeRelPath<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        replace_linear(&mut self.text, CapString::new()).drop_with(erased.handle());
    }
}

impl<A: Allocator> SafeRelPath<A> {
    fn from_parts(parts: &[&str], alloc: A) -> Result<Self, BootstrapError> {
        let mut path = Self { text: CapString::new(), alloc };
        let erased = Erased::new(&path.alloc);
        with alloc = erased.handle() {
            path.text.try_reserve(parts.iter().fold(0usize, |n, s| n.saturating_add(s.len())))?;
            for part in parts {
                path.text.try_push_str(part)?;
            }
        }
        validate_relative_path(path.as_str())?;
        Ok(path)
    }

    pub fn as_str(&self) -> &str {
        self.text.as_str()
    }
}

/// Canonical relative path for a plain-store `BLPS` segment
/// (`store/<PlaceName::THIS>/seg-<id:016x>`, single source of truth via `blaze_cas::plain::PlaceName`).
pub fn store_segment_rel_path<A: Allocator>(
    segment_id: u64,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let place = PlaceName::THIS.as_str();
    let id_hex = blaze_hex::encode_u64(segment_id);
    SafeRelPath::from_parts(&[
        "store/",
        place,
        "/seg-",
        hex_bytes_as_str(&id_hex)?,
    ], alloc)
}

fn staging_dir_rel_path<A: Allocator>(
    bundle_digest: ContentId,
    staging_nonce: u64,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let hex = blaze_hex::encode_array::<32, 64>(&bundle_digest.0);
    let nonce_hex = blaze_hex::encode_u64(staging_nonce);
    SafeRelPath::from_parts(&[
        "releases/.staging-",
        hex_bytes_as_str(&hex)?,
        "-",
        hex_bytes_as_str(&nonce_hex)?,
    ], alloc)
}

fn staged_segment_rel_path<A: Allocator>(
    bundle_digest: ContentId,
    staging_nonce: u64,
    seg_digest: ContentId,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let bhex = blaze_hex::encode_array::<32, 64>(&bundle_digest.0);
    let nonce_hex = blaze_hex::encode_u64(staging_nonce);
    let shex = blaze_hex::encode_array::<32, 64>(&seg_digest.0);
    SafeRelPath::from_parts(&[
        "releases/.staging-",
        hex_bytes_as_str(&bhex)?,
        "-",
        hex_bytes_as_str(&nonce_hex)?,
        "/seg-",
        hex_bytes_as_str(&shex)?,
        ".blps.part",
    ], alloc)
}

fn staged_manifest_rel_path<A: Allocator>(
    bundle_digest: ContentId,
    staging_nonce: u64,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let bhex = blaze_hex::encode_array::<32, 64>(&bundle_digest.0);
    let nonce_hex = blaze_hex::encode_u64(staging_nonce);
    SafeRelPath::from_parts(&[
        "releases/.staging-",
        hex_bytes_as_str(&bhex)?,
        "-",
        hex_bytes_as_str(&nonce_hex)?,
        "/manifest.txt",
    ], alloc)
}

fn release_dir_rel_path<A: Allocator>(
    bundle_digest: ContentId,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let bhex = blaze_hex::encode_array::<32, 64>(&bundle_digest.0);
    SafeRelPath::from_parts(&[
        "releases/",
        hex_bytes_as_str(&bhex)?,
    ], alloc)
}

fn temp_pointer_rel_path<A: Allocator>(
    bundle_digest: ContentId,
    staging_nonce: u64,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let bhex = blaze_hex::encode_array::<32, 64>(&bundle_digest.0);
    let nonce_hex = blaze_hex::encode_u64(staging_nonce);
    SafeRelPath::from_parts(&[
        "releases/.current.tmp-",
        hex_bytes_as_str(&bhex)?,
        "-",
        hex_bytes_as_str(&nonce_hex)?,
    ], alloc)
}

#[inline]
fn hex_bytes_as_str(bytes: &[u8]) -> Result<&str, BootstrapError> {
    // `blaze_hex::encode_*` writes strictly ASCII hex bytes [0-9a-f], always valid UTF-8.
    core::str::from_utf8(bytes).map_err(BootstrapError::HexEncoding)
}

/// Parsed CLI options for `blaze-launcher bootstrap`.
#[derive(Debug)]
pub struct BootstrapArgs<'a> {
    pub expected_digest: ExpectedDigest,
    pub home: ValidatedHome<'a>,
    pub limits: StoreBundleLimits,
}

/// Outcome of parsing `blaze-launcher bootstrap` command-line arguments.
#[derive(Debug)]
pub enum BootstrapCliOutcome<'a> {
    Help,
    Run(BootstrapArgs<'a>),
}

/// Pure sans-IO parser for `blaze-launcher bootstrap` CLI flags.
pub fn parse_bootstrap_args<'a, I>(args: I) -> Result<BootstrapCliOutcome<'a>, BootstrapError>
where
    I: IntoIterator<Item = &'a str>,
{
    let mut iter = args.into_iter();
    let mut bundle_stdin = false;
    let mut expected_digest: Option<ExpectedDigest> = None;
    let mut extra_sha256: Option<[u8; 32]> = None;
    let mut home_raw: Option<&'a str> = None;
    let mut limits = StoreBundleLimits::DEFAULT;

    while let Some(arg) = iter.next() {
        match arg {
            "-h" | "--help" => return Ok(BootstrapCliOutcome::Help),
            "--bundle-stdin" => {
                if bundle_stdin {
                    return Err(BootstrapError::BadCliArg {
                        why: "duplicate --bundle-stdin flag",
                    });
                }
                bundle_stdin = true;
            }
            "--expected-digest" => {
                if expected_digest.is_some() {
                    return Err(BootstrapError::BadCliArg {
                        why: "duplicate --expected-digest flag",
                    });
                }
                let val = iter.next().ok_or(BootstrapError::BadCliArg {
                    why: "--expected-digest requires a 64-hex digest argument",
                })?;
                expected_digest = Some(ExpectedDigest::parse(val)?);
            }
            "--expected-sha256" => {
                if extra_sha256.is_some() {
                    return Err(BootstrapError::BadCliArg {
                        why: "duplicate --expected-sha256 flag",
                    });
                }
                let val = iter.next().ok_or(BootstrapError::BadCliArg {
                    why: "--expected-sha256 requires a 64-hex digest argument",
                })?;
                extra_sha256 = Some(decode_hex_32(val)?);
            }
            "--home" => {
                if home_raw.is_some() {
                    return Err(BootstrapError::BadCliArg { why: "duplicate --home flag" });
                }
                let val = iter.next().ok_or(BootstrapError::BadCliArg {
                    why: "--home requires a directory path",
                })?;
                home_raw = Some(val);
            }
            "--max-segments" => {
                let val = iter.next().ok_or(BootstrapError::BadCliArg {
                    why: "--max-segments requires an integer count",
                })?;
                let parsed = val.parse::<u32>().map_err(|cause| BootstrapError::InvalidLimit {
                    cause,
                    why: "--max-segments must be a valid u32",
                })?;
                if parsed == 0 || parsed > StoreBundleLimits::DEFAULT.max_segments {
                    return Err(BootstrapError::BadCliArg {
                        why: "--max-segments must be between 1 and default limit (4096)",
                    });
                }
                limits.max_segments = parsed;
            }
            "--max-raw-bytes" => {
                let val = iter.next().ok_or(BootstrapError::BadCliArg {
                    why: "--max-raw-bytes requires an integer byte cap",
                })?;
                let parsed = val.parse::<u64>().map_err(|cause| BootstrapError::InvalidLimit {
                    cause,
                    why: "--max-raw-bytes must be a valid u64",
                })?;
                if parsed == 0 || parsed > StoreBundleLimits::DEFAULT.max_total_raw_bytes {
                    return Err(BootstrapError::BadCliArg {
                        why: "--max-raw-bytes must be between 1 and default limit (8 GiB)",
                    });
                }
                limits.max_total_raw_bytes = parsed;
            }
            _ => {
                return Err(BootstrapError::BadCliArg {
                    why: "unrecognized argument to bootstrap subcommand",
                });
            }
        }
    }

    if !bundle_stdin {
        return Err(BootstrapError::BadCliArg {
            why: "missing required --bundle-stdin flag",
        });
    }
    let base_digest = expected_digest.ok_or(BootstrapError::BadCliArg {
        why: "missing required --expected-digest <hex> flag",
    })?;
    let expected = match extra_sha256 {
        Some(sha) => base_digest.with_sha256(sha)?,
        None => base_digest,
    };
    let home_text = home_raw.ok_or(BootstrapError::BadCliArg {
        why: "missing required --home <dir> flag",
    })?;
    let home = ValidatedHome::try_new(home_text)?;
    Ok(BootstrapCliOutcome::Run(BootstrapArgs { expected_digest: expected, home, limits }))
}

/// Typed lossless refusal from the sans-IO `BZEX01` bootstrap unpacker.
#[derive(Debug)]
pub enum BootstrapError {
    BadCliArg { why: &'static str },
    InvalidLimit { why: &'static str, cause: core::num::ParseIntError },
    OutOfRange { what: &'static str, cause: core::num::TryFromIntError },
    DigestHex(blaze_hex::DecodeError),
    HexEncoding(core::str::Utf8Error),
    InvalidExpectedDigest { why: &'static str },
    #[cfg(unix)]
    RelativePath(bstd::safety::SafeRelPathError),
    PathEscape { why: &'static str },
    EmptyBundle,
    Bundle(StoreBundleError),
    DuplicateSegmentId { segment_id: u64, first: ContentId, second: ContentId },
    Sha256Mismatch { expected: [u8; 32], computed: [u8; 32] },
    StreamAlreadyFailed,
    Alloc(AllocFailure),
}

blaze_own::enum_from!(BootstrapError { Bundle(StoreBundleError), Alloc(AllocFailure) });

impl fmt::Display for BootstrapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadCliArg { why } => write!(f, "bootstrap arguments invalid: {why}"),
            Self::InvalidLimit { why, cause } => write!(f, "bootstrap arguments invalid: {why}: {cause}"),
            Self::OutOfRange { what, cause } => write!(f, "{what}: {cause}"),
            Self::HexEncoding(cause) => write!(f, "invalid path hex encoding: {cause}"),
            Self::DigestHex(cause) => write!(f, "bootstrap expected digest invalid: {cause}"),
            Self::InvalidExpectedDigest { why } => write!(f, "bootstrap expected digest invalid: {why}"),
            #[cfg(unix)]
            Self::RelativePath(why) => write!(f, "bootstrap relative path refused: {why}"),
            Self::PathEscape { why } => write!(f, "bootstrap path refused: {why}"),
            Self::EmptyBundle => {
                write!(f, "bootstrap BZEX01 bundle contains zero segments; refusing empty release")
            }
            Self::Bundle(err) => write!(f, "bootstrap BZEX01 bundle failed: {err}"),
            Self::DuplicateSegmentId { segment_id, first, second } => {
                write!(f, "bootstrap bundle has colliding 64-bit segment id {segment_id:016x} for {first} and {second}")
            }
            Self::Sha256Mismatch { expected, computed } => write!(
                f,
                "bootstrap bundle SHA-256 mismatch: expected {}, computed {}",
                blaze_hex::Hex(expected),
                blaze_hex::Hex(computed),
            ),
            Self::StreamAlreadyFailed => write!(f, "bootstrap unpacker already failed on an earlier chunk"),
            Self::Alloc(err) => write!(f, "bootstrap unpacker allocation failed: {err}"),
        }
    }
}

impl core::error::Error for BootstrapError {}

/// Sans-IO read-only view of already-verified `BLPS` segments present in the local store.
pub trait LocalStoreView {
    /// Returns `true` ONLY when a verified canonical `BLPS` segment matching every directory
    /// coordinate (`digest`, `namespace`, `record_count`, `raw_len`) is already present at
    /// `store_rel_path`.
    fn has_verified_segment(
        &self,
        store_rel_path: &str,
        meta: BundleDirEntry,
    ) -> bool;
}

/// The manifest can outlive the unpacker while the driver writes a queued effect.
pub struct ReleaseManifest<A: Allocator> {
    bytes: CapVec<u8>,
    alloc: A,
}

impl<A: Allocator> ReleaseManifest<A> {
    pub fn as_slice(&self) -> &[u8] {
        self.bytes.as_slice()
    }
}

impl<A: Allocator> Drop for ReleaseManifest<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() {
            self.bytes.clear_and_free();
        }
    }
}

/// Atomic filesystem effect emitted by [`BootstrapUnpacker`] for its thin driver to execute.
pub enum BootstrapEffect<A: Allocator> {
    /// Write a newly decoded, BLAKE3-verified, 16 KiB page-aligned `BLPS` segment into private
    /// staging under `releases/.staging-<bundle_digest>-<nonce>/` and fsync.
    WriteStagedSegment {
        staged_path: SafeRelPath<A>,
        digest: ContentId,
        segment_id: u64,
        raw_len: u64,
        data: PageAlignedSegment<A>,
    },
    /// Atomically rename a verified staged `BLPS` segment into
    /// `store/<PlaceName::THIS>/seg-<id:016x>`.
    PromoteSegment {
        from_staged: SafeRelPath<A>,
        to_store: SafeRelPath<A>,
        digest: ContentId,
    },
    /// Write an immutable release metadata file inside the private staging directory and fsync.
    WriteStagedReleaseFile {
        staged_path: SafeRelPath<A>,
        bytes: ReleaseManifest<A>,
    },
    /// Atomically promote the private staging directory to immutable `releases/<bundle_digest>`.
    PromoteReleaseDir {
        from_staging_dir: SafeRelPath<A>,
        to_release_dir: SafeRelPath<A>,
    },
    /// Atomically write and rename the current-release pointer onto `releases/current`.
    FlipCurrentPointer {
        temp_pointer_path: SafeRelPath<A>,
        current_pointer_path: SafeRelPath<A>,
        target_release_rel: SafeRelPath<A>,
    },
    /// Remove the private staging directory on abort or failure.
    RemoveStagingDir {
        staging_dir: SafeRelPath<A>,
    },
    /// Remove any leftover temporary current-pointer file on abort or failure.
    RemoveTempPointer {
        temp_pointer_path: SafeRelPath<A>,
    },
}

/// Directory-diff summary available as soon as the header and authenticated directory arrive.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DirectoryPlan {
    pub segment_count: u32,
    pub cached_segments: u32,
    pub missing_segments: u32,
    pub cached_raw_bytes: u64,
    pub missing_raw_bytes: u64,
    pub total_wire_bytes: u64,
}

/// Summary returned by [`BootstrapUnpacker::finish`] after every integrity check passes and all
/// atomic promotion effects have been queued.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BootstrapSummary {
    pub digest: ContentId,
    pub sha256: [u8; 32],
    pub namespace: Namespace,
    pub toolchain: FixedString<PART_MOST>,
    pub target: FixedString<PART_MOST>,
    pub cfg: FixedString<PART_MOST>,
    pub segment_count: u32,
    pub segments_written: u32,
    pub segments_reused: u32,
    pub bytes_written: u64,
    pub total_raw_bytes: u64,
    pub total_wire_bytes: u64,
}

#[derive(Clone, Copy)]
struct StagedSegmentRecord {
    digest: ContentId,
    segment_id: u64,
}

/// Streaming sans-IO native `BZEX01`/`BZWC01` bootstrap unpacker.
pub struct BootstrapUnpacker<A: Allocator + Copy> {
    alloc: A,
    expected: ExpectedDigest,
    staging_nonce: u64,
    decoder: StreamBundleDecoder<A>,
    sha256: Sha256,
    failed: bool,
    header_digest: Option<ContentId>,
    directory_plan: Option<DirectoryPlan>,
    cached_flags: CapVec<bool>,
    seen_segment_ids: CapVec<(u64, ContentId)>,
    staged_segments: CapVec<StagedSegmentRecord>,
    effects: VecDeque<BootstrapEffect<A>>,
    segments_written: u32,
    segments_reused: u32,
    bytes_written: u64,
    // Arm cleanup before handing writes to the driver. On allocation refusal
    // abort can reuse these paths and the slots in the cleared effect queue.
    staging_cleanup: Option<SafeRelPath<A>>,
    pointer_cleanup: Option<SafeRelPath<A>>,
}

impl<A: Allocator + Copy> Drop for BootstrapUnpacker<A> {
    fn drop(&mut self) {
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() {
            self.cached_flags.clear_and_free();
            self.seen_segment_ids.clear_and_free();
            self.staged_segments.clear_and_free();
            replace_linear(&mut self.effects, VecDeque::new()).free();
        }
    }
}

impl<A: Allocator + Copy> BootstrapUnpacker<A> {
    /// Creates a streaming `BZEX01` bootstrap unpacker bounded by `limits`, pinned to `expected`,
    /// and isolated under a caller-supplied per-run `staging_nonce` (Rule 75: no ambient PID/RNG
    /// inside the sans-IO core).
    ///
    /// When `expected` carries a BLAKE3 root digest, `StreamBundleDecoder` enforces it at the header boundary
    /// BEFORE allocating directory or segment buffers.
    pub fn try_new(
        expected: ExpectedDigest,
        limits: StoreBundleLimits,
        staging_nonce: u64,
        alloc: A,
    ) -> Result<Self, BootstrapError> {
        let expect = expected
            .expected_blake3()
            .map(|digest| StoreBundleExpect { digest: Some(digest), meta: None });
        let decoder = StreamBundleDecoder::new_checked(expect, limits, alloc)?;
        Ok(Self {
            alloc,
            expected,
            staging_nonce,
            decoder,
            sha256: Sha256::new(),
            failed: false,
            header_digest: None,
            directory_plan: None,
            cached_flags: CapVec::new(),
            seen_segment_ids: CapVec::new(),
            staged_segments: CapVec::new(),
            effects: VecDeque::new(),
            segments_written: 0,
            segments_reused: 0,
            bytes_written: 0,
            staging_cleanup: None,
            pointer_cleanup: None,
        })
    }

    /// Validated `BZEX01` header once all fixed fields have arrived.
    #[inline]
    pub fn header(&self) -> Option<&StoreBundleHeader> {
        self.decoder.header()
    }

    /// Validated directory diff plan once the header and authenticated directory have arrived.
    #[inline]
    pub fn directory_plan(&self) -> Option<DirectoryPlan> {
        self.directory_plan
    }

    /// Drain in emission order after a successful feed, finish or abort.
    pub fn next_effect(&mut self) -> Option<BootstrapEffect<A>> {
        self.effects.pop_front()
    }

    /// Feeds an arbitrary chunk of `BZEX01` wire bytes.
    ///
    /// Splits at the exact header and directory boundaries so header limits, empty-bundle
    /// checks, colliding segment-ID checks, and local-store diffing ALWAYS execute before any
    /// segment payload bytes are buffered or decoded — regardless of caller chunk size.
    pub fn feed<V: LocalStoreView>(
        &mut self,
        chunk: &[u8],
        local_store: &V,
    ) -> Result<StreamProgress, BootstrapError> {
        if self.failed {
            return Err(BootstrapError::StreamAlreadyFailed);
        }
        let result = self.feed_and_queue(chunk, local_store);
        if result.is_err() {
            // A later frame can fail after earlier frames queued staging writes.
            self.failed = true;
            self.effects.clear();
        }
        result
    }

    fn feed_and_queue<V: LocalStoreView>(
        &mut self,
        chunk: &[u8],
        local_store: &V,
    ) -> Result<StreamProgress, BootstrapError> {
        if chunk.is_empty() {
            return Ok(self.progress_snapshot());
        }

        let mut remaining = chunk;
        let mut last_progress = self.progress_snapshot();

        // Phase 1: feed up to the exact BZEX01 header boundary before allocating directory.
        if self.header_digest.is_none() {
            let hdr_len_u64 = u64::try_from(BUNDLE_HEADER_LEN).map_err(|cause| BootstrapError::OutOfRange {
                what: "BZEX01 header length exceeds wire range",
                cause,
            })?;
            let need_u64 = hdr_len_u64.saturating_sub(self.decoder.bytes_fed());
            let need = usize::try_from(need_u64).unwrap_or(usize::MAX);
            let take = need.min(remaining.len());
            if take > 0 {
                let (slice, tail) = remaining.split_at(take);
                self.sha256.update(slice);
                last_progress = self.decoder.feed_raw_segments(slice, |_, _| Ok(()))?;
                remaining = tail;
            }
            if let Some(hdr) = self.decoder.header() {
                if hdr.segment_count == 0 {
                    return Err(BootstrapError::EmptyBundle);
                }
                self.header_digest = Some(hdr.digest);
            }
        }

        // Phase 2: feed up to the exact directory boundary, then diff against
        // `local_store` and check for colliding segment IDs BEFORE buffering any segment payload.
        if self.header_digest.is_some()
            && self.directory_plan.is_none()
            && !remaining.is_empty()
        {
            let header = self.decoder.header().ok_or(StoreBundleError::Malformed {
                what: "missing header for extent directory",
                at: self.decoder.bytes_fed(),
            })?;
            let dir_end_u64 = bundle_prefix_len(header)?;
            let need_u64 = dir_end_u64.saturating_sub(self.decoder.bytes_fed());
            let need = usize::try_from(need_u64).unwrap_or(usize::MAX);
            let take = need.min(remaining.len());
            if take > 0 {
                let (slice, tail) = remaining.split_at(take);
                self.sha256.update(slice);
                last_progress = self.decoder.feed_raw_segments(slice, |_, _| Ok(()))?;
                remaining = tail;
            }
            if self.decoder.directory().is_some() {
                self.build_directory_plan(local_store)?;
            }
        }

        // Phase 3: the decoder verifies every frame. Only missing segments need
        // a page-aligned BLPS staging write.
        if !remaining.is_empty() {
            let slice = remaining;
            self.sha256.update(slice);
            let Some(bundle_digest) = self.header_digest else {
                return Err(BootstrapError::Bundle(StoreBundleError::Malformed {
                    what: "missing validated BZEX01 header before segment payload",
                    at: self.decoder.bytes_fed(),
                }));
            };
            let alloc = self.alloc;
            let staging_nonce = self.staging_nonce;
            let cached_flags = self.cached_flags.as_slice();
            let staged_segments = &mut self.staged_segments;
            let segments_written = &mut self.segments_written;
            let segments_reused = &mut self.segments_reused;
            let bytes_written = &mut self.bytes_written;
            let staging_cleanup = &mut self.staging_cleanup;
            let effects = &mut self.effects;
            let mut callback_err: Option<BootstrapError> = None;

            let feed_res = self.decoder.feed_raw_segments(slice, |meta, raw_wire| {
                let idx = usize::try_from(meta.index).map_err(|cause| {
                    let what = "bootstrap segment index exceeds address space";
                    callback_err = Some(BootstrapError::OutOfRange { what, cause });
                    what
                })?;
                let &is_cached = cached_flags.get(idx)
                    .ok_or("bootstrap segment index outside directory plan")?;
                if is_cached {
                    *segments_reused = segments_reused.saturating_add(1);
                    drop(raw_wire);
                    return Ok(());
                }
                match decode_and_stage_segment(
                    bundle_digest,
                    staging_nonce,
                    meta,
                    raw_wire.as_slice(),
                    staged_segments,
                    segments_written,
                    bytes_written,
                    staging_cleanup,
                    effects,
                    alloc,
                ) {
                    Ok(()) => Ok(()),
                    Err(err) => {
                        callback_err = Some(err);
                        Err("bootstrap segment decode/verify failed")
                    }
                }
            });

            if let Some(err) = callback_err {
                return Err(err);
            }
            last_progress = feed_res?;
        }

        Ok(last_progress)
    }

    /// Finalizes the stream, checks the length and
    /// any pinned SHA-256 digest, and ONLY THEN emits atomic segment promotions, immutable release
    /// directory promotion, and the atomic `releases/current` pointer flip.
    pub fn finish(&mut self) -> Result<BootstrapSummary, BootstrapError> {
        if self.failed {
            return Err(BootstrapError::StreamAlreadyFailed);
        }
        self.failed = true;
        let result = self.finish_and_queue();
        if result.is_err() {
            // Never expose partial promotions after an allocation or validation failure.
            self.effects.clear();
        }
        result
    }

    fn finish_and_queue(&mut self) -> Result<BootstrapSummary, BootstrapError> {
        let alloc = self.alloc;
        let total_wire_bytes = self.decoder.bytes_fed();
        let erased = Erased::new(alloc);
        let dir_entries = with alloc = erased.handle() {
            CapVec::try_from_slice(self.decoder.directory().unwrap_or_default())?
        };
        let dir_entries = LinearGuard::new(dir_entries, |entries| entries.drop_with(erased.handle()));
        // Replace decoder with a fresh sentinel before consuming it by value so `&mut self` can
        // remain callable for `abort_effects` if `finish()` rejects truncation or digest mismatch.
        let decoder = core::mem::replace(
            &mut self.decoder,
            StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, alloc),
        );
        let header = decoder.finish()?;
        if header.segment_count == 0 {
            return Err(BootstrapError::EmptyBundle);
        }
        let computed_sha256 = self.sha256.finish();
        if let Some(expected_sha256) = self.expected.expected_sha256() {
            if computed_sha256 != expected_sha256 {
                return Err(BootstrapError::Sha256Mismatch {
                    expected: expected_sha256,
                    computed: computed_sha256,
                });
            }
        }
        let accounted = self.segments_written.saturating_add(self.segments_reused);
        if accounted != header.segment_count {
            return Err(BootstrapError::Bundle(StoreBundleError::Malformed {
                what: "processed segment count disagrees with BZEX01 header",
                at: total_wire_bytes,
            }));
        }

        // 1. Atomically promote every newly written staged BLPS segment into the canonical store.
        let staging_nonce = self.staging_nonce;
        for staged in self.staged_segments.as_slice() {
            let from_staged =
                staged_segment_rel_path(header.digest, staging_nonce, staged.digest, alloc)?;
            let to_store = store_segment_rel_path(staged.segment_id, alloc)?;
            enqueue(&mut self.effects, self.alloc, BootstrapEffect::PromoteSegment {
                from_staged,
                to_store,
                digest: staged.digest,
            })?;
        }

        // 2. Write immutable release manifest inside private staging dir.
        // The root authenticates decoded extents. Cached frames may have different wire
        // bytes, so the transport SHA-256 belongs only in the pin check and summary.
        let manifest_bytes = encode_release_manifest(&header, dir_entries.as_slice(), alloc)?;
        let staged_manifest = staged_manifest_rel_path(header.digest, staging_nonce, alloc)?;
        enqueue(&mut self.effects, self.alloc, BootstrapEffect::WriteStagedReleaseFile {
            staged_path: staged_manifest,
            bytes: manifest_bytes,
        })?;
        if self.staging_cleanup.is_none() {
            self.staging_cleanup = Some(staging_dir_rel_path(header.digest, staging_nonce, alloc)?);
        }

        // 3. Atomically promote private staging dir -> immutable `releases/<digest>`.
        let from_staging_dir = staging_dir_rel_path(header.digest, staging_nonce, alloc)?;
        let to_release_dir = release_dir_rel_path(header.digest, alloc)?;
        enqueue(&mut self.effects, self.alloc, BootstrapEffect::PromoteReleaseDir { from_staging_dir, to_release_dir })?;

        // 4. Atomically flip `releases/current` -> `releases/<digest>` (zero in-place overwrites).
        let temp_pointer_path = temp_pointer_rel_path(header.digest, staging_nonce, alloc)?;
        let current_pointer_path = SafeRelPath::from_parts(&[RELEASE_CURRENT_REL], alloc)?;
        let target_release_rel = release_dir_rel_path(header.digest, alloc)?;
        self.pointer_cleanup = Some(temp_pointer_rel_path(header.digest, staging_nonce, alloc)?);
        enqueue(&mut self.effects, self.alloc, BootstrapEffect::FlipCurrentPointer {
            temp_pointer_path,
            current_pointer_path,
            target_release_rel,
        })?;

        Ok(BootstrapSummary {
            digest: header.digest,
            sha256: computed_sha256,
            namespace: header.namespace,
            toolchain: header.toolchain,
            target: header.target,
            cfg: header.cfg,
            segment_count: header.segment_count,
            segments_written: self.segments_written,
            segments_reused: self.segments_reused,
            bytes_written: self.bytes_written,
            total_raw_bytes: header.total_raw_bytes,
            total_wire_bytes,
        })
    }

    /// Emits private staging-directory and temporary-pointer cleanup effects when a stream fails
    /// or aborts, leaving `$BLAZE_HOME/store` and `$BLAZE_HOME/releases/current` intact.
    pub fn abort_effects(&mut self) -> Result<(), BootstrapError> {
        // A failed finish may have queued only a prefix of its promotions.
        self.failed = true;
        self.effects.clear();
        // Staging required a queued write. The temporary pointer additionally
        // required a queued release promotion, so both removals already fit.
        if let Some(staging_dir) = self.staging_cleanup.take() {
            enqueue(&mut self.effects, self.alloc, BootstrapEffect::RemoveStagingDir { staging_dir })?;
        }
        if let Some(temp_pointer_path) = self.pointer_cleanup.take() {
            enqueue(&mut self.effects, self.alloc, BootstrapEffect::RemoveTempPointer { temp_pointer_path })?;
        }
        Ok(())
    }

    fn progress_snapshot(&self) -> StreamProgress {
        StreamProgress {
            bytes_fed: self.decoder.bytes_fed(),
            total_wire_bytes: self.decoder.total_wire_bytes(),
            header_ready: self.decoder.header().is_some(),
            directory_ready: self.decoder.directory().is_some(),
            segments_decoded: self.decoder.segments_completed(),
            segment_count: self.decoder.header().map(|h| h.segment_count),
            complete: self.decoder.is_complete(),
        }
    }

    fn build_directory_plan<V: LocalStoreView>(
        &mut self,
        local_store: &V,
    ) -> Result<(), BootstrapError> {
        let Some(dir) = self.decoder.directory() else {
            return Ok(());
        };
        let total_wire_bytes = self.decoder.total_wire_bytes().unwrap_or(0);
        let alloc = self.alloc;
        self.cached_flags.clear();
        self.seen_segment_ids.clear();
        let erased = Erased::new(alloc);
        with alloc = erased.handle() {
            self.cached_flags.try_reserve(dir.len())?;
            self.seen_segment_ids.try_reserve(dir.len())?;
        }

        let mut cached_segments: u32 = 0;
        let mut missing_segments: u32 = 0;
        let mut cached_raw_bytes: u64 = 0;
        let mut missing_raw_bytes: u64 = 0;

        for entry in dir {
            let seg_id = segment_id_of(entry.digest);
            for &(prev_id, prev_digest) in self.seen_segment_ids.as_slice() {
                if prev_id == seg_id {
                    return Err(BootstrapError::DuplicateSegmentId {
                        segment_id: seg_id,
                        first: prev_digest,
                        second: entry.digest,
                    });
                }
            }
            with alloc = erased.handle() {
                self.seen_segment_ids.try_push((seg_id, entry.digest)).map_err(|rej| rej.why)?;
            }

            let store_rel = store_segment_rel_path(seg_id, alloc)?;
            let is_cached = local_store.has_verified_segment(store_rel.as_str(), *entry);
            with alloc = erased.handle() {
                self.cached_flags.try_push(is_cached).map_err(|rej| rej.why)?;
            }
            if is_cached {
                cached_segments = cached_segments.saturating_add(1);
                cached_raw_bytes = cached_raw_bytes.saturating_add(entry.extent.len);
            } else {
                missing_segments = missing_segments.saturating_add(1);
                missing_raw_bytes = missing_raw_bytes.saturating_add(entry.extent.len);
            }
        }

        let segment_count = u32::try_from(dir.len()).unwrap_or(u32::MAX);
        self.directory_plan = Some(DirectoryPlan {
            segment_count,
            cached_segments,
            missing_segments,
            cached_raw_bytes,
            missing_raw_bytes,
            total_wire_bytes,
        });
        Ok(())
    }
}

fn enqueue<A: Allocator>(
    effects: &mut VecDeque<BootstrapEffect<A>>,
    alloc: A,
    effect: BootstrapEffect<A>,
) -> Result<(), BootstrapError> {
    let erased = Erased::new(alloc);
    with alloc = erased.handle() {
        effects.try_push_back(effect).map_err(|rej| BootstrapError::Alloc(rej.why))
    }
}

fn decode_and_stage_segment<A: Allocator + Copy>(
    bundle_digest: ContentId,
    staging_nonce: u64,
    meta: BundleDirEntry,
    wire: &[u8],
    staged_segments: &mut CapVec<StagedSegmentRecord>,
    segments_written: &mut u32,
    bytes_written: &mut u64,
    staging_cleanup: &mut Option<SafeRelPath<A>>,
    effects: &mut VecDeque<BootstrapEffect<A>>,
    alloc: A,
) -> Result<(), BootstrapError> {
    let blps_buf = meta.decode_raw(wire, alloc)?;
    let page_aligned = PageAlignedSegment::from_bytes_in(blps_buf.as_slice(), alloc)?;
    let segment_id = segment_id_of(meta.digest);
    let staged_path = staged_segment_rel_path(bundle_digest, staging_nonce, meta.digest, alloc)?;
    let erased = Erased::new(alloc);
    with alloc = erased.handle() {
        staged_segments
            .try_push(StagedSegmentRecord { digest: meta.digest, segment_id })
            .map_err(|rej| rej.why)?;
    }
    *segments_written = segments_written.saturating_add(1);
    *bytes_written = bytes_written.saturating_add(meta.extent.len);
    enqueue(effects, alloc, BootstrapEffect::WriteStagedSegment {
        staged_path,
        digest: meta.digest,
        segment_id,
        raw_len: meta.extent.len,
        data: page_aligned,
    })?;
    if staging_cleanup.is_none() {
        *staging_cleanup = Some(staging_dir_rel_path(bundle_digest, staging_nonce, alloc)?);
    }
    Ok(())
}

fn push_u64_decimal(
    out: &mut CapVec<u8>,
    alloc: blaze_own::Alloc<'_>,
    mut value: u64,
) -> Result<(), AllocFailure> {
    let mut digits = [0u8; 20];
    // A u64 has at most 20 decimal digits. Unused leading slots stay NUL.
    for digit in digits.iter_mut().rev() {
        let [remainder, ..] = (value % 10).to_le_bytes();
        *digit = b'0' + remainder;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    with alloc = alloc {
        for &digit in digits.iter().skip_while(|&&byte| byte == 0) {
            out.try_push(digit).map_err(|rej| rej.why)?;
        }
    }
    Ok(())
}

fn encode_release_manifest<A: Allocator>(
    header: &StoreBundleHeader,
    entries: &[BundleDirEntry],
    alloc: A,
) -> Result<ReleaseManifest<A>, BootstrapError> {
    let digest_hex = blaze_hex::encode_array::<32, 64>(&header.digest.0);
    let ns_hex = blaze_hex::encode_u64(header.namespace.0);

    let est = 256usize.saturating_add(entries.len().saturating_mul(112));
    let mut manifest = ReleaseManifest { bytes: CapVec::new(), alloc };
    let erased = Erased::new(&manifest.alloc);
    let out = &mut manifest.bytes;
    with alloc = erased.handle() {
        out.try_reserve_exact(est.min(512 * 1024))?;
        out.try_extend_from_slice(b"format=BZEX01\n")?;
        out.try_extend_from_slice(b"digest=")?;
        out.try_extend_from_slice(&digest_hex)?;
        out.try_extend_from_slice(b"\nnamespace=")?;
        out.try_extend_from_slice(&ns_hex)?;
        out.try_extend_from_slice(b"\ntoolchain=")?;
        out.try_extend_from_slice(header.toolchain.as_str().as_bytes())?;
        out.try_extend_from_slice(b"\ntarget=")?;
        out.try_extend_from_slice(header.target.as_str().as_bytes())?;
        out.try_extend_from_slice(b"\ncfg=")?;
        out.try_extend_from_slice(header.cfg.as_str().as_bytes())?;
        out.try_extend_from_slice(b"\nsegment_count=")?;
        push_u64_decimal(out, erased.handle(), u64::from(header.segment_count))?;
        out.try_extend_from_slice(b"\ntotal_raw_bytes=")?;
        push_u64_decimal(out, erased.handle(), header.total_raw_bytes)?;
        out.try_extend_from_slice(b"\n")?;

        for entry in entries {
            let seg_id_hex = blaze_hex::encode_u64(segment_id_of(entry.digest));
            let seg_dig_hex = blaze_hex::encode_array::<32, 64>(&entry.digest.0);
            out.try_extend_from_slice(b"segment=seg-")?;
            out.try_extend_from_slice(&seg_id_hex)?;
            out.try_extend_from_slice(b" ")?;
            out.try_extend_from_slice(&seg_dig_hex)?;
            out.try_extend_from_slice(b" ")?;
            push_u64_decimal(out, erased.handle(), entry.extent.len)?;
            out.try_extend_from_slice(b" ")?;
            push_u64_decimal(out, erased.handle(), u64::from(entry.record_count))?;
            out.try_extend_from_slice(b"\n")?;
        }
    }
    Ok(manifest)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use blaze_cas::plain::{Namespace, check_segment, seal_segment};
    use blaze_ids::ContentId;
    use blaze_keyed::exec::RecordRef;
    use blaze_keyed::kind::{CodeRecord, Kind as _, SpanTable, Tag};
    use blaze_own::{SharedAlloc, Vec as OwnVec};
    use blaze_remote::store_bundle::{
        StoreBundleMeta, StoreBundleSummary, pack_store_bundle, parse_bundle_prefix,
    };

    use super::*;

    /// Deterministic in-memory filesystem driving [`BootstrapEffect`] with strict invariants:
    /// - Every `WriteStagedSegment` chunk MUST have 16 KiB page-aligned pointer & offset.
    /// - Immutable release directories under `releases/<digest>` MUST never be overwritten in place.
    /// - Tracks exact redundant write counts and byte totals.
    struct SimFs {
        files: BTreeMap<std::string::String, std::vec::Vec<u8>>,
        immutable_releases: BTreeMap<std::string::String, BTreeMap<std::string::String, std::vec::Vec<u8>>>,
        staging_writes: usize,
        staging_bytes_written: u64,
        segment_promotions: usize,
        release_promotions: usize,
        current_flips: usize,
        staging_removals: usize,
    }

    impl SimFs {
        fn new() -> Self {
            Self {
                files: BTreeMap::new(),
                immutable_releases: BTreeMap::new(),
                staging_writes: 0,
                staging_bytes_written: 0,
                segment_promotions: 0,
                release_promotions: 0,
                current_flips: 0,
                staging_removals: 0,
            }
        }

        fn reset_counters(&mut self) {
            self.staging_writes = 0;
            self.staging_bytes_written = 0;
            self.segment_promotions = 0;
            self.release_promotions = 0;
            self.current_flips = 0;
            self.staging_removals = 0;
        }

        fn apply<A: Allocator + Copy>(&mut self, unpacker: &mut BootstrapUnpacker<A>) {
            while let Some(effect) = unpacker.next_effect() {
                match effect {
                    BootstrapEffect::WriteStagedSegment { staged_path, raw_len, data, .. } => {
                        let mut assembled = std::vec::Vec::with_capacity(data.len());
                        let mut expected_off: u64 = 0;
                        for (offset, bytes) in data.chunks() {
                            assert_eq!(
                                offset % blaze_ids::extent::STORE_EXTENT_ALIGNMENT,
                                0,
                                "segment chunk offset {offset} must be 16 KiB aligned"
                            );
                            assert_eq!(offset, expected_off, "chunk offsets must be contiguous");
                            assert_eq!(
                                bytes.as_ptr().addr() % PAGE_SIZE,
                                0,
                                "segment chunk backing memory must be 16 KiB page-aligned"
                            );
                            assembled.extend_from_slice(bytes);
                            expected_off = expected_off.saturating_add(u64::try_from(bytes.len()).unwrap_or(0));
                        }
                        assert_eq!(u64::try_from(assembled.len()).unwrap_or(0), raw_len);
                        self.staging_writes = self.staging_writes.saturating_add(1);
                        self.staging_bytes_written = self.staging_bytes_written.saturating_add(raw_len);
                        self.files.insert(std::string::String::from(staged_path.as_str()), assembled);
                    }
                    BootstrapEffect::PromoteSegment { from_staged, to_store, .. } => {
                        let bytes = self
                            .files
                            .remove(from_staged.as_str())
                            .expect("staged segment must exist before promotion");
                        self.files.insert(std::string::String::from(to_store.as_str()), bytes);
                        self.segment_promotions = self.segment_promotions.saturating_add(1);
                    }
                    BootstrapEffect::WriteStagedReleaseFile { staged_path, bytes } => {
                        self.files.insert(
                            std::string::String::from(staged_path.as_str()),
                            bytes.as_slice().to_vec(),
                        );
                    }
                    BootstrapEffect::PromoteReleaseDir { from_staging_dir, to_release_dir } => {
                        let prefix = std::string::String::from(from_staging_dir.as_str());
                        let mut prefix_slash = std::string::String::with_capacity(prefix.len() + 1);
                        prefix_slash.push_str(&prefix);
                        prefix_slash.push('/');
                        let matching: std::vec::Vec<std::string::String> = self
                            .files
                            .keys()
                            .filter(|k| k.starts_with(prefix_slash.as_str()))
                            .map(|k| std::string::String::from(k.as_str()))
                            .collect();
                        let mut moved = BTreeMap::new();
                        for key in matching {
                            let val = self.files.remove(&key).expect("staged release file");
                            let rel_leaf = &key[prefix_slash.len()..];
                            moved.insert(std::string::String::from(rel_leaf), val);
                        }
                        let dst = std::string::String::from(to_release_dir.as_str());
                        if let Some(existing) = self.immutable_releases.get(&dst) {
                            // Immutable content-addressed release already present: verify identical,
                            // never overwrite in place!
                            assert_eq!(existing, &moved, "immutable release content must match");
                        } else {
                            self.immutable_releases.insert(dst, moved);
                        }
                        self.release_promotions = self.release_promotions.saturating_add(1);
                    }
                    BootstrapEffect::FlipCurrentPointer {
                        temp_pointer_path,
                        current_pointer_path,
                        target_release_rel,
                    } => {
                        let mut payload = std::vec::Vec::with_capacity(target_release_rel.as_str().len() + 1);
                        payload.extend_from_slice(target_release_rel.as_str().as_bytes());
                        payload.push(b'\n');
                        self.files.insert(std::string::String::from(temp_pointer_path.as_str()), payload);
                        let moved = self
                            .files
                            .remove(temp_pointer_path.as_str())
                            .expect("temp pointer");
                        self.files.insert(std::string::String::from(current_pointer_path.as_str()), moved);
                        self.current_flips = self.current_flips.saturating_add(1);
                    }
                    BootstrapEffect::RemoveTempPointer { temp_pointer_path } => {
                        self.files.remove(temp_pointer_path.as_str());
                    }
                    BootstrapEffect::RemoveStagingDir { staging_dir } => {
                        let prefix = std::string::String::from(staging_dir.as_str());
                        let mut prefix_slash = std::string::String::with_capacity(prefix.len() + 1);
                        prefix_slash.push_str(&prefix);
                        prefix_slash.push('/');
                        let doomed: std::vec::Vec<std::string::String> = self
                            .files
                            .keys()
                            .filter(|k| k.starts_with(prefix_slash.as_str()))
                            .map(|k| std::string::String::from(k.as_str()))
                            .collect();
                        for key in doomed {
                            self.files.remove(&key);
                        }
                        self.staging_removals = self.staging_removals.saturating_add(1);
                    }
                }
            }
        }

        fn current_pointer(&self) -> Option<&str> {
            self.files
                .get(RELEASE_CURRENT_REL)
                .and_then(|b| core::str::from_utf8(b).ok())
                .map(str::trim)
        }
    }

    impl LocalStoreView for SimFs {
        fn has_verified_segment(
            &self,
            store_rel_path: &str,
            meta: BundleDirEntry,
        ) -> bool {
            let Some(bytes) = self.files.get(store_rel_path) else {
                return false;
            };
            meta.verify_raw(bytes.as_slice()).is_ok()
        }
    }

    fn make_segment(records: &[(Tag, &[u8])]) -> OwnVec<u8, SharedAlloc<'static>> {
        let alloc = SharedAlloc::global();
        let mut refs: OwnVec<(RecordRef, &[u8]), SharedAlloc<'static>> =
            OwnVec::with_capacity_in(records.len(), alloc);
        for (i, &(tag, payload)) in records.iter().enumerate() {
            let mut seed = [0u8; 10];
            seed[0..8].copy_from_slice(&u64::try_from(i).unwrap_or(0).to_le_bytes());
            seed[8..10].copy_from_slice(&tag.0.to_le_bytes());
            let key = ContentId::of("blaze-launcher bootstrap test key", &seed);
            refs.push((RecordRef { key, tag }, payload));
        }
        let mut raw = std::vec::Vec::new_in(alloc);
        seal_segment(Namespace::PUBLIC, refs.as_slice(), &mut raw).expect("seal segment");
        let mut out = OwnVec::with_capacity_in(raw.len(), alloc);
        out.extend_from_slice(&raw);
        out
    }

    fn make_test_bundle() -> (
        OwnVec<u8, SharedAlloc<'static>>,
        OwnVec<u8, SharedAlloc<'static>>,
        OwnVec<u8, SharedAlloc<'static>>,
        StoreBundleSummary,
        [u8; 32],
    ) {
        let alloc = SharedAlloc::global();
        // Segment 1 (> 16 KiB raw so multi-page 16 KiB chunking is exercised!).
        let mut spans = OwnVec::with_capacity_in(PAGE_SIZE, alloc);
        for i in 0..4096u32 {
            spans.extend_from_slice(&(1000u32.saturating_add(i.saturating_mul(8))).to_le_bytes());
        }
        let mut code = OwnVec::with_capacity_in(2048, alloc);
        for i in 0..128usize {
            let pc = u32::try_from(i.saturating_mul(4)).unwrap_or(0);
            let rel = (0x2000u32.wrapping_sub(pc.saturating_add(1))) & 0x03FF_FFFF;
            code.extend_from_slice(&0xA9BF_7BFD_u32.to_le_bytes());
            code.extend_from_slice(&(0x9400_0000_u32 | rel).to_le_bytes());
            code.extend_from_slice(&0xA8C1_7BFD_u32.to_le_bytes());
            code.extend_from_slice(&0xD65F_03C0_u32.to_le_bytes());
        }
        let seg1 = make_segment(&[(SpanTable::TAG, spans.as_slice()), (CodeRecord::TAG, code.as_slice())]);
        let seg2 = make_segment(&[
            (Tag(3), b"pub mod bstd { pub fn bootstrap_ok() {} }\npub mod bstd { pub fn bootstrap_ok() {} }\n"),
            (Tag(9), b"blaze native zero-decompressor BZEX01/BZWC01 store segment payload"),
        ]);

        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-11",
            target: "aarch64-apple-darwin",
            cfg: "release",
        };
        let mut bundle = OwnVec::new_in(alloc);
        let summary =
            pack_store_bundle(meta, &[seg1.as_slice(), seg2.as_slice()], &mut bundle, alloc)
                .expect("pack_store_bundle");
        let sha256 = blaze_sha256::digest(bundle.as_slice());
        (seg1, seg2, bundle, summary, sha256)
    }

    #[test]
    fn aligned_segment_preserves_empty_full_and_partial_pages() {
        let alloc = SharedAlloc::global();
        let mut input = OwnVec::with_capacity_in(2 * PAGE_SIZE + 1, alloc);
        for i in 0..=2 * PAGE_SIZE {
            input.push(u8::try_from(i % 251).expect("byte pattern"));
        }
        for len in [0, 1, PAGE_SIZE, 2 * PAGE_SIZE, 2 * PAGE_SIZE + 1] {
            let bytes = &input.as_slice()[..len];
            let segment = PageAlignedSegment::from_bytes_in(bytes, alloc).expect("aligned segment");
            assert_eq!(segment.len(), len);
            assert_eq!(segment.is_empty(), bytes.is_empty());
            assert_eq!(segment.page_count(), bytes.chunks(PAGE_SIZE).len());
            let mut chunks = segment.chunks();
            for (i, expected) in bytes.chunks(PAGE_SIZE).enumerate() {
                let (offset, chunk) = chunks.next().expect("missing page");
                assert_eq!(offset, u64::try_from(i * PAGE_SIZE).expect("file offset"));
                assert_eq!(chunk.as_ptr().addr() % PAGE_SIZE, 0);
                assert_eq!(chunk, expected);
            }
            assert!(chunks.next().is_none());
        }
    }

    #[test]
    fn round_trip_bzex01_unpacks_page_aligned_blps_and_flips_release_pointer() {
        let alloc = SharedAlloc::global();
        let (seg1, seg2, bundle, summary, sha256) = make_test_bundle();
        let d1 = check_segment(seg1.as_slice()).expect("seg1 valid").digest;
        let d2 = check_segment(seg2.as_slice()).expect("seg2 valid").digest;

        let expectations = [
            ExpectedDigest::Blake3(summary.digest),
            ExpectedDigest::Sha256(sha256),
            ExpectedDigest::Both { blake3: summary.digest, sha256 },
        ];
        for (run_idx, (chunk_size, expected)) in [17usize, 4096usize, bundle.len()]
            .into_iter()
            .zip(expectations)
            .enumerate()
        {
            let mut fs = SimFs::new();
            let nonce = u64::try_from(run_idx).unwrap_or(0).saturating_add(1);
            let mut unpacker =
                BootstrapUnpacker::try_new(expected, StoreBundleLimits::DEFAULT, nonce, alloc)
                    .expect("try_new");
            let mut saw_early_plan = false;

            for piece in bundle.as_slice().chunks(chunk_size) {
                let prog = unpacker.feed(piece, &fs).expect("feed");
                if prog.directory_ready && !saw_early_plan {
                    let plan = unpacker.directory_plan().expect("directory plan ready");
                    assert_eq!(plan.segment_count, 2);
                    assert_eq!(plan.cached_segments, 0);
                    assert_eq!(plan.missing_segments, 2);
                    saw_early_plan = true;
                }
                fs.apply(&mut unpacker);
            }
            assert!(saw_early_plan, "directory plan must be available before promotion");
            // Nothing promoted before `finish()`!
            assert_eq!(fs.segment_promotions, 0);
            assert_eq!(fs.release_promotions, 0);
            assert_eq!(fs.current_flips, 0);
            assert!(fs.current_pointer().is_none());

            let done = unpacker.finish().expect("finish");
            fs.apply(&mut unpacker);

            assert_eq!(done.digest, summary.digest);
            assert_eq!(done.sha256, sha256);
            assert_eq!(done.segment_count, 2);
            assert_eq!(done.segments_written, 2);
            assert_eq!(done.segments_reused, 0);
            assert_eq!(done.bytes_written, summary.total_raw_bytes);
            assert_eq!(fs.staging_writes, 2);
            assert_eq!(fs.segment_promotions, 2);
            assert_eq!(fs.release_promotions, 1);
            assert_eq!(fs.current_flips, 1);

            // Both promoted BLPS segments must equal originals bit-for-bit and pass check_segment.
            let p1 = store_segment_rel_path(segment_id_of(d1), alloc).expect("p1");
            let p2 = store_segment_rel_path(segment_id_of(d2), alloc).expect("p2");
            let got1 = fs.files.get(p1.as_str()).expect("seg1 stored");
            let got2 = fs.files.get(p2.as_str()).expect("seg2 stored");
            assert_eq!(got1.as_slice(), seg1.as_slice());
            assert_eq!(got2.as_slice(), seg2.as_slice());
            assert_eq!(check_segment(got1.as_slice()).expect("check 1").digest, d1);
            assert_eq!(check_segment(got2.as_slice()).expect("check 2").digest, d2);

            // Atomic immutable release directory + current pointer verified.
            let rel_dir = release_dir_rel_path(summary.digest, alloc).expect("rel dir");
            assert_eq!(fs.current_pointer(), Some(rel_dir.as_str()));
            let rel_files = fs.immutable_releases.get(rel_dir.as_str()).expect("immutable release");
            let manifest = core::str::from_utf8(rel_files.get("manifest.txt").expect("manifest"))
                .expect("utf8 manifest");
            assert!(manifest.contains("format=BZEX01\n"));
            assert!(manifest.contains("toolchain=nightly-2026-12-11\n"));
            assert!(manifest.contains("target=aarch64-apple-darwin\n"));
        }
    }

    #[test]
    fn already_cached_segments_skip_materialization_and_write_zero_bytes() {
        let alloc = SharedAlloc::global();
        let (seg1, seg2, bundle, summary, sha256) = make_test_bundle();
        let d1 = check_segment(seg1.as_slice()).expect("seg1").digest;
        let p1 = store_segment_rel_path(segment_id_of(d1), alloc).expect("p1");

        // Pre-populate store with seg1 ONLY: partial cache hit writes ONLY seg2!
        let mut fs = SimFs::new();
        fs.files.insert(std::string::String::from(p1.as_str()), seg1.as_slice().to_vec());

        let mut unpacker = BootstrapUnpacker::try_new(
            ExpectedDigest::Both { blake3: summary.digest, sha256 },
            StoreBundleLimits::DEFAULT,
            101,
            alloc,
        )
        .expect("try_new");
        for piece in bundle.as_slice().chunks(512) {
            unpacker.feed(piece, &fs).expect("feed");
            fs.apply(&mut unpacker);
        }
        let plan = unpacker.directory_plan().expect("plan");
        assert_eq!(plan.cached_segments, 1);
        assert_eq!(plan.missing_segments, 1);
        assert_eq!(plan.missing_raw_bytes, u64::try_from(seg2.len()).unwrap_or(0));

        let done = unpacker.finish().expect("finish");
        fs.apply(&mut unpacker);
        assert_eq!(done.segments_reused, 1);
        assert_eq!(done.segments_written, 1);
        assert_eq!(done.bytes_written, u64::try_from(seg2.len()).unwrap_or(0));
        assert_eq!(fs.staging_writes, 1);
        assert_eq!(fs.segment_promotions, 1);

        // Second run with ALL segments already cached: 0 segment bytes written!
        fs.reset_counters();
        let mut unpacker2 = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(summary.digest),
            StoreBundleLimits::DEFAULT,
            102,
            alloc,
        )
        .expect("try_new 2");
        // The decoder still authenticates cached frames before the callback.
        for piece in bundle.as_slice().chunks(1024) {
            unpacker2.feed(piece, &fs).expect("feed 2");
            fs.apply(&mut unpacker2);
        }
        let done2 = unpacker2.finish().expect("finish 2");
        assert_eq!(done2.sha256, done.sha256);
        fs.apply(&mut unpacker2);
        assert_eq!(done2.segments_reused, 2);
        assert_eq!(done2.segments_written, 0);
        assert_eq!(done2.bytes_written, 0);
        assert_eq!(fs.staging_writes, 0);
        assert_eq!(fs.staging_bytes_written, 0);
        assert_eq!(fs.segment_promotions, 0);
        assert_eq!(fs.current_flips, 1);
    }

    #[test]
    fn rejects_one_bit_corruption_everywhere_without_promoting() {
        let alloc = SharedAlloc::global();
        let (seg1, seg2, bundle, summary, sha256) = make_test_bundle();
        let d1 = check_segment(seg1.as_slice()).expect("seg1").digest;
        let d2 = check_segment(seg2.as_slice()).expect("seg2").digest;
        let p1 = store_segment_rel_path(segment_id_of(d1), alloc).expect("p1");
        let p2 = store_segment_rel_path(segment_id_of(d2), alloc).expect("p2");

        // Flip 1 bit in magic, header target, header digest, directory entry, and wire payload.
        let prefix = parse_bundle_prefix(bundle.as_slice(), StoreBundleLimits::DEFAULT, alloc)
            .expect("verified bundle directory");
        let last_frame = usize::try_from(prefix.entries.as_slice().last().expect("frame").wire_offset)
            .expect("frame offset");
        let offsets = [0usize, 100usize, 32usize, BUNDLE_HEADER_LEN + 5, last_frame, bundle.len() - 1];
        for off in offsets {
            let mut mutated = bundle.as_slice().to_vec();
            mutated[off] ^= 0x01;
            let mut fs = SimFs::new();
            let mut unpacker = BootstrapUnpacker::try_new(
                ExpectedDigest::Both { blake3: summary.digest, sha256 },
                StoreBundleLimits::DEFAULT,
                201,
                alloc,
            )
            .expect("try_new");
            let mut err = None;
            for piece in mutated.chunks(64) {
                match unpacker.feed(piece, &fs) {
                    Ok(_) => fs.apply(&mut unpacker),
                    Err(why) => {
                        err = Some(why);
                        break;
                    }
                }
            }
            if err.is_none() {
                err = unpacker.finish().err();
            }
            assert!(err.is_some(), "1-bit flip at offset {off} MUST be rejected loudly");
            unpacker.abort_effects().expect("abort");
            fs.apply(&mut unpacker);
            assert!(fs.files.is_empty(), "abort must remove private staging files");
            assert_eq!(fs.segment_promotions, 0, "corrupt bundle must never promote segments");
            assert_eq!(fs.release_promotions, 0, "corrupt bundle must never promote release");
            assert_eq!(fs.current_flips, 0, "corrupt bundle must never flip current pointer");
            assert!(fs.current_pointer().is_none());
        }

        // A cache hit suppresses the staging write, never wire authentication.
        let mut cached_fs = SimFs::new();
        cached_fs.files.insert(std::string::String::from(p1.as_str()), seg1.as_slice().to_vec());
        cached_fs.files.insert(std::string::String::from(p2.as_str()), seg2.as_slice().to_vec());
        let mut forged = bundle.as_slice().to_vec();
        forged[last_frame] ^= 0x01;
        let mut cached = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(summary.digest),
            StoreBundleLimits::DEFAULT,
            204,
            alloc,
        )
        .expect("cached unpacker");
        assert!(matches!(
            cached.feed(&forged, &cached_fs),
            Err(BootstrapError::Bundle(StoreBundleError::Wire { .. }))
        ));
        // A miss rejects the same frame and clears its queued writes too.
        assert_eq!(cached.directory_plan().expect("cached directory").cached_segments, 2);
        assert!(cached.next_effect().is_none());

        // A valid stream with a bad transport pin must fail at finish.
        let mut wrong_pin = sha256;
        wrong_pin[0] ^= 0x80;
        let mut unpacker = BootstrapUnpacker::try_new(
            ExpectedDigest::Both { blake3: summary.digest, sha256: wrong_pin },
            StoreBundleLimits::DEFAULT,
            202,
            alloc,
        )
        .expect("try_new cached");
        for piece in bundle.as_slice().chunks(128) {
            unpacker.feed(piece, &cached_fs).expect("verified cached frame");
            cached_fs.apply(&mut unpacker);
        }
        assert_eq!(cached_fs.staging_writes, 0);
        assert!(matches!(
            unpacker.finish(),
            Err(BootstrapError::Sha256Mismatch { expected, computed })
                if expected == wrong_pin && computed == sha256
        ));
        assert!(unpacker.next_effect().is_none());
        assert_eq!(cached_fs.current_flips, 0);

        // A forged wire SHA-256 cannot override the authenticated extent ID.
        // Inner `check_segment` / `decode_wire_segment` MUST catch it before any promotion!
        let forged_sha256 = blaze_sha256::digest(&forged);

        let mut forged_fs = SimFs::new();
        let mut forged_unpacker = BootstrapUnpacker::try_new(
            ExpectedDigest::Both { blake3: summary.digest, sha256: forged_sha256 },
            StoreBundleLimits::DEFAULT,
            203,
            alloc,
        )
        .expect("forged try_new");
        let forged_res = forged_unpacker.feed(&forged, &forged_fs);
        assert!(forged_res.is_err(), "forged inner segment MUST fail BLPS/BZWC01 verification");
        assert!(forged_unpacker.next_effect().is_none());
        forged_unpacker.abort_effects().expect("abort forged");
        forged_fs.apply(&mut forged_unpacker);
        assert_eq!(forged_fs.segment_promotions, 0);
        assert_eq!(forged_fs.current_flips, 0);
    }

    #[test]
    fn rejects_truncated_stream_trailing_bytes_empty_bundle_and_oversized_limits() {
        let alloc = SharedAlloc::global();
        let (_, _, bundle, summary, sha256) = make_test_bundle();

        // 1. Truncated in header, directory, and 1 byte before EOF.
        for cut in [100usize, BUNDLE_HEADER_LEN + 10, bundle.len() - 1] {
            let mut fs = SimFs::new();
            let mut unpacker = BootstrapUnpacker::try_new(
                ExpectedDigest::Both { blake3: summary.digest, sha256 },
                StoreBundleLimits::DEFAULT,
                301,
                alloc,
            )
            .expect("try_new");
            unpacker
                .feed(&bundle.as_slice()[..cut], &fs)
                .expect("truncated prefix feeds cleanly before finish");
            fs.apply(&mut unpacker);
            assert!(unpacker.finish().is_err(), "truncation at {cut} must fail");
            assert_eq!(fs.segment_promotions, 0);
            assert_eq!(fs.current_flips, 0);
        }

        // 2. Trailing byte after bundle end.
        let mut trailing = bundle.as_slice().to_vec();
        trailing.push(0x42);
        let fs = SimFs::new();
        let mut unpacker = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(summary.digest),
            StoreBundleLimits::DEFAULT,
            302,
            alloc,
        )
        .expect("try_new trailing");
        assert!(unpacker.feed(&trailing, &fs).is_err());
        assert!(unpacker.next_effect().is_none(), "failed feed must discard queued writes");
        assert!(matches!(unpacker.feed(&[], &fs), Err(BootstrapError::StreamAlreadyFailed)));
        assert_eq!(fs.current_flips, 0);

        // 3. Oversized segment_count & total_raw_bytes rejected at the header boundary BEFORE allocation.
        let hdr_only = &bundle.as_slice()[..BUNDLE_HEADER_LEN];
        let tight_segs = StoreBundleLimits {
            max_segments: 1,
            max_total_raw_bytes: summary.total_raw_bytes,
        };
        let mut u_segs = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(summary.digest),
            tight_segs,
            303,
            alloc,
        )
        .expect("try_new tight_segs");
        assert!(matches!(
            u_segs.feed(hdr_only, &fs),
            Err(BootstrapError::Bundle(StoreBundleError::TooLarge { what: "bundle segment count", .. }))
        ));

        let tight_bytes = StoreBundleLimits {
            max_segments: 2,
            max_total_raw_bytes: summary.total_raw_bytes.saturating_sub(1),
        };
        let mut u_bytes = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(summary.digest),
            tight_bytes,
            304,
            alloc,
        )
        .expect("try_new tight_bytes");
        assert!(matches!(
            u_bytes.feed(hdr_only, &fs),
            Err(BootstrapError::Bundle(StoreBundleError::TooLarge { what: "bundle total raw bytes", .. }))
        ));

        // 4. Empty 0-segment bundle rejected loudly.
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-11",
            target: "aarch64-apple-darwin",
            cfg: "release",
        };
        let mut empty_bundle = OwnVec::new_in(alloc);
        let empty_sum = pack_store_bundle(meta, &[], &mut empty_bundle, alloc).expect("pack empty");
        let mut u_empty = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(empty_sum.digest),
            StoreBundleLimits::DEFAULT,
            305,
            alloc,
        )
        .expect("try_new empty");
        assert!(matches!(
            u_empty.feed(empty_bundle.as_slice(), &fs),
            Err(BootstrapError::EmptyBundle)
        ));
    }

    #[test]
    fn rejects_path_traversal_absolute_drive_unc_ntfs_and_control_chars() {
        let bad_rel_paths = [
            "",
            ".",
            "..",
            "../etc/passwd",
            "releases/../../etc/passwd",
            "/etc/passwd",
            "\\Windows\\System32",
            "C:\\blaze\\store",
            "C:store/plain",
            "//server/share/file",
            "\\\\server\\share\\file",
            "store/plain/seg:stream:$DATA",
            "store//plain",
            "store/plain/",
            "store\\plain",
            "store/bad\0name",
            "store/bad\nname",
            "store/bad\u{0085}name",
        ];
        for bad in bad_rel_paths {
            assert!(
                validate_relative_path(bad).is_err(),
                "relative path {bad:?} MUST be rejected"
            );
        }
        assert!(validate_relative_path("store/plain/seg-0123456789abcdef").is_ok());
        assert!(validate_relative_path("releases/current").is_ok());
        #[cfg(unix)]
        for bad in ["store/con.txt", "releases/tail.", "releases/tail "] {
            assert!(matches!(validate_relative_path(bad), Err(BootstrapError::RelativePath(_))));
        }

        let bad_homes = [
            "",
            "../escape",
            "/Users/dev/../etc",
            "C:\\Users\\..\\Windows",
            "//server/share/blaze",
            "\\\\server\\share\\blaze",
            "/\\server/share/blaze",
            "\\/server/share/blaze",
            "C:relative-blaze",
            "/tmp/blaze:ads",
            "C:\\blaze:stream:$DATA",
            "\\bare-backslash",
            "/tmp/bad\0home",
            "/tmp/bad\rhome",
            "/tmp/bad\u{0085}home",
        ];
        for bad in bad_homes {
            assert!(
                matches!(validate_home_path(bad), Err(BootstrapError::PathEscape { .. })),
                "home path {bad:?} MUST be rejected"
            );
        }
        for good in ["/Users/dev/.blaze", "C:\\Users\\dev\\.blaze", "D:/blaze-home", "local-home"] {
            assert!(validate_home_path(good).is_ok(), "valid home {good:?} must be accepted");
        }
    }

    #[test]
    fn cli_arg_parser_accepts_valid_and_rejects_malformed() {
        let hex_a = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let hex_b = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";

        // Bare 64-hex defaults to BLAKE3.
        let ok1 = parse_bootstrap_args(
            ["--bundle-stdin", "--expected-digest", hex_a, "--home", "/tmp/blaze-test"],
        )
        .expect("bare blake3 args");
        assert!(matches!(
            ok1,
            BootstrapCliOutcome::Run(BootstrapArgs {
                expected_digest: ExpectedDigest::Blake3(_),
                ..
            })
        ));

        // Explicit sha256:<hex> prefix.
        let mut sha_arg = std::string::String::from("sha256:");
        sha_arg.push_str(hex_b);
        let ok2 = parse_bootstrap_args(
            ["--bundle-stdin", "--expected-digest", sha_arg.as_str(), "--home", "C:\\blaze"],
        )
        .expect("sha256 args");
        assert!(matches!(
            ok2,
            BootstrapCliOutcome::Run(BootstrapArgs {
                expected_digest: ExpectedDigest::Sha256(_),
                ..
            })
        ));

        // Combined blake3 + --expected-sha256.
        let ok3 = parse_bootstrap_args(
            [
                "--bundle-stdin",
                "--expected-digest",
                hex_a,
                "--expected-sha256",
                hex_b,
                "--home",
                "/tmp/blaze-home",
                "--max-segments",
                "16",
                "--max-raw-bytes",
                "65536",
            ],
        )
        .expect("combined args");
        assert!(matches!(
            ok3,
            BootstrapCliOutcome::Run(BootstrapArgs {
                expected_digest: ExpectedDigest::Both { .. },
                limits: StoreBundleLimits { max_segments: 16, max_total_raw_bytes: 65536 },
                ..
            })
        ));

        // Help returns Help cleanly.
        assert!(matches!(parse_bootstrap_args(["--help"]), Ok(BootstrapCliOutcome::Help)));

        // Missing required flags, unknown flag, bad hex, path traversal home all refused loudly.
        assert!(parse_bootstrap_args(["--expected-digest", hex_a, "--home", "/tmp/x"]).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--home", "/tmp/x"]).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--expected-digest", hex_a]).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--expected-digest", "deadbeef", "--home", "/tmp/x"]).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--expected-digest", hex_a, "--home", "../escape"]).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--expected-digest", hex_a, "--home", "/tmp/x", "--bogus"]).is_err());
    }

    #[test]
    fn abort_discards_unexecuted_publications() {
        let (_, _, bundle, summary, _) = make_test_bundle();
        let mut fs = SimFs::new();
        let failing = blaze_own::testing::FailAt::never(SharedAlloc::global());
        let mut unpacker = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(summary.digest),
            StoreBundleLimits::DEFAULT,
            7,
            &failing,
        )
        .expect("unpacker");
        unpacker.feed(bundle.as_slice(), &fs).expect("bundle");
        fs.apply(&mut unpacker);
        unpacker.finish().expect("queued promotions");
        let allocations = failing.seen();
        failing.fail_at(allocations);
        unpacker.abort_effects().expect("abort before publication");
        assert_eq!(failing.seen(), allocations);
        fs.apply(&mut unpacker);
        assert_eq!(fs.segment_promotions, 0);
        assert_eq!(fs.current_flips, 0);
        assert!(fs.files.is_empty());
    }

    #[test]
    fn concurrent_runs_use_disjoint_staging_nonces_and_abort_cleanly() {
        let alloc = SharedAlloc::global();
        let (_, _, bundle, summary, _) = make_test_bundle();
        let mut fs = SimFs::new();

        let mut run_a = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(summary.digest),
            StoreBundleLimits::DEFAULT,
            0x1111_2222_3333_4444,
            alloc,
        )
        .expect("run_a");
        let mut run_b = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(summary.digest),
            StoreBundleLimits::DEFAULT,
            0x5555_6666_7777_8888,
            alloc,
        )
        .expect("run_b");

        // Both runs stream the same bundle concurrently; run_b aborts before finish while run_a completes.
        run_a.feed(bundle.as_slice(), &fs).expect("feed a");
        fs.apply(&mut run_a);
        run_b
            .feed(&bundle.as_slice()[..bundle.len() - 1], &fs)
            .expect("feed b partial");
        fs.apply(&mut run_b);

        // Aborting run_b MUST only clean up run_b's staging dir, leaving run_a's staging intact!
        assert!(run_b.finish().is_err());
        run_b.abort_effects().expect("abort b");
        fs.apply(&mut run_b);

        // run_a still promotes cleanly and flips current pointer.
        let done_a = run_a.finish().expect("finish a");
        fs.apply(&mut run_a);
        assert_eq!(done_a.digest, summary.digest);
        assert_eq!(fs.current_flips, 1);
    }
}
