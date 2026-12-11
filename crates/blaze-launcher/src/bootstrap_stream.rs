//! Sans-IO native `BZSB01`/`BZWC01` bootstrap unpacker core.
//!
//! Decodes Blaze's ONE canonical `BZSB01` store bundle format (`BZS1` v3 / `BZWC01` wire
//! segments via [`blaze_remote::store_bundle`]) directly into 4 KiB page-aligned `BLPS` store
//! segments and atomic immutable releases under `$BLAZE_HOME/releases/<digest>/` + atomic
//! `$BLAZE_HOME/releases/current` pointer flip — requiring zero `gzip`, `xz`, `tar`, or `shasum`
//! on the host (Rule 30, Rule 14).

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_cas::plain::{Namespace, PlaceName, check_segment};
use blaze_ids::ContentId;
use blaze_keyed::store::StoreError;
use blaze_own::{AllocFailure, FixedString, String as OwnString, Vec as OwnVec};
use blaze_remote::name::PART_MOST;
pub use blaze_remote::store_bundle::{
    BUNDLE_DIR_ENTRY, BUNDLE_HEADER_LEN, StoreBundleError, StoreBundleExpect, StoreBundleHeader,
    StoreBundleLimits, StoreBundleMeta, StreamBundleDecoder, StreamProgress, StreamSegmentMeta,
};
use blaze_remote::wire_segment::{WireSegmentError, decode_wire_segment};
use blaze_sha256::Sha256;

/// Target page alignment (4 KiB) for unpacked `BLPS` store segments.
pub const PAGE_SIZE: usize = 4096;

/// Maximum accepted byte length for `$BLAZE_HOME` or any validated relative path.
pub const MAX_PATH_BYTES: usize = 4096;

/// Canonical relative path of the atomic current-release pointer inside `$BLAZE_HOME`.
pub const RELEASE_CURRENT_REL: &str = "releases/current";

/// Usage banner for `blaze-launcher bootstrap --help`.
pub const BOOTSTRAP_USAGE: &str = "\
usage: blaze-launcher bootstrap --bundle-stdin --expected-digest <hex> --home <dir> [options]\n\
\n\
Stream a canonical BZSB01 (BZWC01-encoded) store bundle from stdin into 4 KiB page-aligned\n\
BLPS segments under <dir>/store/plain/ and atomically flip <dir>/releases/current.\n\
\n\
Required:\n\
  --bundle-stdin              Read the BZSB01 byte stream from standard input\n\
  --expected-digest <digest>  Expected 64-hex BLAKE3 digest (or blake3:<hex> / sha256:<hex>)\n\
  --home <dir>                Target BLAZE_HOME directory\n\
\n\
Optional:\n\
  --expected-sha256 <hex>     Additional 64-hex SHA-256 pin over raw wire bytes\n\
  --max-segments <count>      Override maximum segment count (<= default 4096)\n\
  --max-raw-bytes <bytes>     Override maximum raw BLPS byte total (<= default 2 GiB)\n\
  -h, --help                  Show this usage text\n";

/// One 4 KiB page-aligned backing block (`#[repr(C, align(4096))]`, zero `unsafe`).
#[repr(C, align(4096))]
#[derive(Clone, Copy)]
pub struct PageBlock(pub [u8; PAGE_SIZE]);

impl PageBlock {
    const ZERO: Self = Self([0u8; PAGE_SIZE]);
}

/// Verified canonical `BLPS` format-4 segment held in 4 KiB page-aligned memory blocks.
pub struct PageAlignedSegment<A: Allocator> {
    pages: OwnVec<PageBlock, A>,
    len: usize,
}

impl<A: Allocator> PageAlignedSegment<A> {
    /// Copies canonical `BLPS` bytes into 4 KiB page-aligned blocks inside `alloc`.
    pub fn from_bytes_in(bytes: &[u8], alloc: A) -> Result<Self, AllocFailure> {
        let page_count = bytes.len().div_ceil(PAGE_SIZE);
        let mut pages = OwnVec::try_with_capacity_in(page_count, alloc)?;
        for chunk in bytes.chunks(PAGE_SIZE) {
            let mut block = PageBlock::ZERO;
            block.0[..chunk.len()].copy_from_slice(chunk);
            pages.try_push(block).map_err(|rej| rej.why)?;
        }
        Ok(Self { pages, len: bytes.len() })
    }

    /// Exact canonical `BLPS` segment byte length.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when the segment has zero bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Number of 4 KiB page blocks backing this segment.
    #[inline]
    pub fn page_count(&self) -> usize {
        self.pages.len()
    }

    /// Iterates over 4 KiB page-aligned `(file_offset, bytes)` slices whose concatenation is the
    /// exact canonical `BLPS` segment (`file_offset % 4096 == 0`, `(bytes.as_ptr() as usize) % 4096 == 0`).
    #[inline]
    pub fn chunks(&self) -> PageChunks<'_> {
        PageChunks { pages: self.pages.as_slice(), page_index: 0, remaining: self.len }
    }
}

/// Iterator over 4 KiB page-aligned slices of a [`PageAlignedSegment`].
pub struct PageChunks<'a> {
    pages: &'a [PageBlock],
    page_index: usize,
    remaining: usize,
}

impl<'a> Iterator for PageChunks<'a> {
    type Item = (u64, &'a [u8]);

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let page = self.pages.get(self.page_index)?;
        let take = self.remaining.min(PAGE_SIZE);
        let offset = u64::try_from(self.page_index)
            .ok()?
            .checked_mul(u64::try_from(PAGE_SIZE).ok()?)?;
        self.page_index = self.page_index.saturating_add(1);
        self.remaining = self.remaining.saturating_sub(take);
        Some((offset, &page.0[..take]))
    }
}

/// Canonical 64-bit plain-store segment identifier (`seg-<id:016x>`) derived from the first 8
/// little-endian bytes of a `BLPS` segment's BLAKE3 digest (matches `blaze-cas::plain`).
#[inline]
pub fn segment_id_of(digest: ContentId) -> u64 {
    u64::from_le_bytes([
        digest.0[0],
        digest.0[1],
        digest.0[2],
        digest.0[3],
        digest.0[4],
        digest.0[5],
        digest.0[6],
        digest.0[7],
    ])
}

/// Cryptographic root digest expectation verified over the incoming `BZSB01` byte stream.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExpectedDigest {
    /// Canonical `BZSB01` bundle BLAKE3 digest (`BUNDLE_DIGEST_DOMAIN`), checked at byte 256
    /// before allocating directory/segment buffers and cryptographically verified at `finish`.
    Blake3(ContentId),
    /// FIPS 180-4 SHA-256 digest over the raw `BZSB01` wire stream, streamed in one pass and
    /// verified before any atomic promotion at `finish`.
    Sha256([u8; 32]),
    /// Both canonical `BZSB01` BLAKE3 digest and raw wire stream SHA-256 digest must match.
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

    /// Expected `BZSB01` bundle BLAKE3 digest, if pinned.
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
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return Err(BootstrapError::InvalidExpectedDigest {
            why: "expected exactly 64 hexadecimal characters",
        });
    }
    let mut out = [0u8; 32];
    let decoded = blaze_hex::decode_into(bytes, &mut out).map_err(|_| {
        BootstrapError::InvalidExpectedDigest {
            why: "digest contains non-hexadecimal character",
        }
    })?;
    if decoded != 32 {
        return Err(BootstrapError::InvalidExpectedDigest {
            why: "decoded digest length was not 32 bytes",
        });
    }
    Ok(out)
}

/// Validates a canonical relative path inside `$BLAZE_HOME`.
///
/// Rejects empty paths, oversized paths, NUL/control characters, absolute paths (`/` or `\`),
/// UNC prefixes (`//` or `\\`), Windows backslashes (`\`), drive letters (`C:`), NTFS alternate
/// data streams (`:`), `.` components, empty components, and `..` parent traversal.
pub fn validate_relative_path(path: &str) -> Result<(), BootstrapError> {
    if path.is_empty() {
        return Err(BootstrapError::PathEscape { why: "relative path is empty" });
    }
    if path.len() > MAX_PATH_BYTES {
        return Err(BootstrapError::PathEscape { why: "relative path exceeds 4096-byte limit" });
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
    if bytes.len() >= 2
        && matches!(bytes[0], b'/' | b'\\')
        && matches!(bytes[1], b'/' | b'\\')
    {
        return Err(BootstrapError::PathEscape { why: "home path must not be a UNC network path" });
    }
    let rest = if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        if bytes.len() < 3 || (bytes[2] != b'/' && bytes[2] != b'\\') {
            return Err(BootstrapError::PathEscape {
                why: "Windows drive-relative home path is forbidden (expected drive root like C:\\...)",
            });
        }
        &home[3..]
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
pub struct ValidatedHome<A: Allocator>(OwnString<A>);

impl<A: Allocator> ValidatedHome<A> {
    /// Validates `raw` via [`validate_home_path`] and stores it in `alloc`.
    pub fn try_new(raw: &str, alloc: A) -> Result<Self, BootstrapError> {
        validate_home_path(raw)?;
        Ok(Self(OwnString::try_from_str_in(raw, alloc)?))
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

/// Proof type carrying a validated relative path strictly inside `$BLAZE_HOME`.
#[derive(PartialEq, Eq, Debug)]
pub struct SafeRelPath<A: Allocator>(OwnString<A>);

impl<A: Allocator> SafeRelPath<A> {
    /// Validates `raw` via [`validate_relative_path`] and stores it in `alloc`.
    pub fn try_new(raw: &str, alloc: A) -> Result<Self, BootstrapError> {
        validate_relative_path(raw)?;
        Ok(Self(OwnString::try_from_str_in(raw, alloc)?))
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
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
    let cap = 11usize.saturating_add(place.len()).saturating_add(16);
    let mut text = OwnString::try_with_capacity_in(cap, alloc)?;
    text.try_push_str("store/")?;
    text.try_push_str(place)?;
    text.try_push_str("/seg-")?;
    text.try_push_str(hex_bytes_as_str(&id_hex))?;
    validate_relative_path(text.as_str())?;
    Ok(SafeRelPath(text))
}

fn staging_dir_rel_path<A: Allocator>(
    bundle_digest: ContentId,
    staging_nonce: u64,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let hex = blaze_hex::encode_array::<32, 64>(&bundle_digest.0);
    let nonce_hex = blaze_hex::encode_u64(staging_nonce);
    let mut text = OwnString::try_with_capacity_in(100, alloc)?;
    text.try_push_str("releases/.staging-")?;
    text.try_push_str(hex_bytes_as_str(&hex))?;
    text.try_push_str("-")?;
    text.try_push_str(hex_bytes_as_str(&nonce_hex))?;
    validate_relative_path(text.as_str())?;
    Ok(SafeRelPath(text))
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
    let mut text = OwnString::try_with_capacity_in(184, alloc)?;
    text.try_push_str("releases/.staging-")?;
    text.try_push_str(hex_bytes_as_str(&bhex))?;
    text.try_push_str("-")?;
    text.try_push_str(hex_bytes_as_str(&nonce_hex))?;
    text.try_push_str("/seg-")?;
    text.try_push_str(hex_bytes_as_str(&shex))?;
    text.try_push_str(".blps.part")?;
    validate_relative_path(text.as_str())?;
    Ok(SafeRelPath(text))
}

fn staged_manifest_rel_path<A: Allocator>(
    bundle_digest: ContentId,
    staging_nonce: u64,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let bhex = blaze_hex::encode_array::<32, 64>(&bundle_digest.0);
    let nonce_hex = blaze_hex::encode_u64(staging_nonce);
    let mut text = OwnString::try_with_capacity_in(116, alloc)?;
    text.try_push_str("releases/.staging-")?;
    text.try_push_str(hex_bytes_as_str(&bhex))?;
    text.try_push_str("-")?;
    text.try_push_str(hex_bytes_as_str(&nonce_hex))?;
    text.try_push_str("/manifest.txt")?;
    validate_relative_path(text.as_str())?;
    Ok(SafeRelPath(text))
}

fn release_dir_rel_path<A: Allocator>(
    bundle_digest: ContentId,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let bhex = blaze_hex::encode_array::<32, 64>(&bundle_digest.0);
    let mut text = OwnString::try_with_capacity_in(74, alloc)?;
    text.try_push_str("releases/")?;
    text.try_push_str(hex_bytes_as_str(&bhex))?;
    validate_relative_path(text.as_str())?;
    Ok(SafeRelPath(text))
}

fn temp_pointer_rel_path<A: Allocator>(
    bundle_digest: ContentId,
    staging_nonce: u64,
    alloc: A,
) -> Result<SafeRelPath<A>, BootstrapError> {
    let bhex = blaze_hex::encode_array::<32, 64>(&bundle_digest.0);
    let nonce_hex = blaze_hex::encode_u64(staging_nonce);
    let mut text = OwnString::try_with_capacity_in(106, alloc)?;
    text.try_push_str("releases/.current.tmp-")?;
    text.try_push_str(hex_bytes_as_str(&bhex))?;
    text.try_push_str("-")?;
    text.try_push_str(hex_bytes_as_str(&nonce_hex))?;
    validate_relative_path(text.as_str())?;
    Ok(SafeRelPath(text))
}

#[inline]
fn hex_bytes_as_str(bytes: &[u8]) -> &str {
    // `blaze_hex::encode_*` writes strictly ASCII hex bytes [0-9a-f], always valid UTF-8.
    core::str::from_utf8(bytes).unwrap_or("")
}

/// Parsed CLI options for `blaze-launcher bootstrap`.
#[derive(Debug)]
pub struct BootstrapArgs<A: Allocator> {
    pub expected_digest: ExpectedDigest,
    pub home: ValidatedHome<A>,
    pub limits: StoreBundleLimits,
}

/// Outcome of parsing `blaze-launcher bootstrap` command-line arguments.
#[derive(Debug)]
pub enum BootstrapCliOutcome<A: Allocator> {
    Help,
    Run(BootstrapArgs<A>),
}

/// Pure sans-IO parser for `blaze-launcher bootstrap` CLI flags.
pub fn parse_bootstrap_args<'a, I, A>(
    args: I,
    alloc: A,
) -> Result<BootstrapCliOutcome<A>, BootstrapError>
where
    I: IntoIterator<Item = &'a str>,
    A: Allocator,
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
                let parsed = val.parse::<u32>().map_err(|_| BootstrapError::BadCliArg {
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
                let parsed = val.parse::<u64>().map_err(|_| BootstrapError::BadCliArg {
                    why: "--max-raw-bytes must be a valid u64",
                })?;
                if parsed == 0 || parsed > StoreBundleLimits::DEFAULT.max_total_raw_bytes {
                    return Err(BootstrapError::BadCliArg {
                        why: "--max-raw-bytes must be between 1 and default limit (2 GiB)",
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
    let home = ValidatedHome::try_new(home_text, alloc)?;
    Ok(BootstrapCliOutcome::Run(BootstrapArgs { expected_digest: expected, home, limits }))
}

/// Typed lossless refusal from the sans-IO `BZSB01` bootstrap unpacker.
#[derive(Debug)]
pub enum BootstrapError {
    BadCliArg { why: &'static str },
    InvalidExpectedDigest { why: &'static str },
    PathEscape { why: &'static str },
    EmptyBundle,
    Bundle(StoreBundleError),
    WireDecode { segment: ContentId, error: WireSegmentError },
    SegmentVerify { segment: ContentId, error: StoreError },
    SegmentDigestMismatch { claimed: ContentId, computed: ContentId },
    SegmentNamespaceMismatch { segment: ContentId, found: Namespace, wanted: Namespace },
    SegmentCountMismatch { segment: ContentId, claimed: u32, computed: u32 },
    SegmentLenMismatch { segment: ContentId, claimed: u64, computed: u64 },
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
            Self::InvalidExpectedDigest { why } => write!(f, "bootstrap expected digest invalid: {why}"),
            Self::PathEscape { why } => write!(f, "bootstrap path refused: {why}"),
            Self::EmptyBundle => {
                write!(f, "bootstrap BZSB01 bundle contains zero segments; refusing empty release")
            }
            Self::Bundle(err) => write!(f, "bootstrap BZSB01 bundle failed: {err}"),
            Self::WireDecode { segment, error } => {
                write!(f, "bootstrap segment {segment} BZWC01 decode failed: {error}")
            }
            Self::SegmentVerify { segment, error } => {
                write!(f, "bootstrap segment {segment} BLPS verification failed: {error}")
            }
            Self::SegmentDigestMismatch { claimed, computed } => {
                write!(f, "bootstrap segment BLAKE3 digest mismatch: directory claimed {claimed}, decoded {computed}")
            }
            Self::SegmentNamespaceMismatch { segment, found, wanted } => {
                write!(f, "bootstrap segment {segment} namespace mismatch: found {:#x}, expected {:#x}", found.0, wanted.0)
            }
            Self::SegmentCountMismatch { segment, claimed, computed } => {
                write!(f, "bootstrap segment {segment} record count mismatch: directory claimed {claimed}, decoded {computed}")
            }
            Self::SegmentLenMismatch { segment, claimed, computed } => {
                write!(f, "bootstrap segment {segment} length mismatch: directory claimed {claimed}, decoded {computed}")
            }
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
        meta: StreamSegmentMeta,
    ) -> bool;
}

/// Atomic filesystem effect emitted by [`BootstrapUnpacker`] for its thin driver to execute.
pub enum BootstrapEffect<A: Allocator> {
    /// Write a newly decoded, BLAKE3-verified, 4 KiB page-aligned `BLPS` segment into private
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
        bytes: OwnVec<u8, A>,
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

/// Directory-diff summary available as soon as the leading ~4 KB header + directory arrive.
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

/// Streaming sans-IO native `BZSB01`/`BZWC01` bootstrap unpacker.
pub struct BootstrapUnpacker<A: Allocator + Copy> {
    alloc: A,
    expected: ExpectedDigest,
    staging_nonce: u64,
    decoder: StreamBundleDecoder<A>,
    sha256: Sha256,
    failed: bool,
    header_digest: Option<ContentId>,
    directory_plan: Option<DirectoryPlan>,
    cached_flags: OwnVec<bool, A>,
    seen_segment_ids: OwnVec<(u64, ContentId), A>,
    staged_segments: OwnVec<StagedSegmentRecord, A>,
    segments_written: u32,
    segments_reused: u32,
    bytes_written: u64,
    staging_touched: bool,
    pointer_touched: bool,
}

impl<A: Allocator + Copy> BootstrapUnpacker<A> {
    /// Creates a streaming `BZSB01` bootstrap unpacker bounded by `limits`, pinned to `expected`,
    /// and isolated under a caller-supplied per-run `staging_nonce` (Rule 75: no ambient PID/RNG
    /// inside the sans-IO core).
    ///
    /// When `expected` carries a BLAKE3 root digest, `StreamBundleDecoder` enforces it at byte 256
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
            cached_flags: OwnVec::new_in(alloc),
            seen_segment_ids: OwnVec::new_in(alloc),
            staged_segments: OwnVec::new_in(alloc),
            segments_written: 0,
            segments_reused: 0,
            bytes_written: 0,
            staging_touched: false,
            pointer_touched: false,
        })
    }

    /// Validated 256-byte `BZSB01` header once bytes `0..256` have arrived.
    #[inline]
    pub fn header(&self) -> Option<&StoreBundleHeader> {
        self.decoder.header()
    }

    /// Validated directory diff plan once the leading ~4 KB header + directory have arrived.
    #[inline]
    pub fn directory_plan(&self) -> Option<DirectoryPlan> {
        self.directory_plan
    }

    /// Feeds an arbitrary chunk of `BZSB01` wire bytes.
    ///
    /// Splits at the exact 256-byte header and directory boundaries so header limits, empty-bundle
    /// checks, colliding segment-ID checks, and local-store diffing ALWAYS execute before any
    /// segment payload bytes are buffered or decoded — regardless of caller chunk size.
    pub fn feed<V: LocalStoreView>(
        &mut self,
        chunk: &[u8],
        local_store: &V,
        effects: &mut OwnVec<BootstrapEffect<A>, A>,
    ) -> Result<StreamProgress, BootstrapError> {
        if self.failed {
            return Err(BootstrapError::StreamAlreadyFailed);
        }
        if chunk.is_empty() {
            return Ok(self.progress_snapshot());
        }

        let mut cursor = 0usize;
        let mut last_progress = self.progress_snapshot();

        // Phase 1: feed up to the exact 256-byte BZSB01 header boundary before allocating directory.
        if self.header_digest.is_none() {
            let hdr_len_u64 = u64::try_from(BUNDLE_HEADER_LEN).unwrap_or(256);
            let need_u64 = hdr_len_u64.saturating_sub(self.decoder.bytes_fed());
            let need = usize::try_from(need_u64).unwrap_or(BUNDLE_HEADER_LEN);
            let take = need.min(chunk.len().saturating_sub(cursor));
            if take > 0 {
                let slice = &chunk[cursor..cursor + take];
                self.sha256.update(slice);
                match self.decoder.feed_raw_segments(slice, |_, _| Ok(())) {
                    Ok(prog) => last_progress = prog,
                    Err(err) => {
                        self.failed = true;
                        return Err(BootstrapError::Bundle(err));
                    }
                }
                cursor = cursor.saturating_add(take);
            }
            if let Some(hdr) = self.decoder.header() {
                if hdr.segment_count == 0 {
                    self.failed = true;
                    return Err(BootstrapError::EmptyBundle);
                }
                self.header_digest = Some(hdr.digest);
            }
        }

        // Phase 2: feed up to the exact 52-byte-per-segment directory boundary, then diff against
        // `local_store` and check for colliding segment IDs BEFORE buffering any segment payload.
        if self.header_digest.is_some()
            && self.directory_plan.is_none()
            && cursor < chunk.len()
        {
            let seg_count = self.decoder.header().map_or(0, |h| h.segment_count);
            let dir_end_u64 = u64::try_from(BUNDLE_HEADER_LEN)
                .unwrap_or(256)
                .saturating_add(
                    u64::from(seg_count)
                        .saturating_mul(u64::try_from(BUNDLE_DIR_ENTRY).unwrap_or(52)),
                );
            let need_u64 = dir_end_u64.saturating_sub(self.decoder.bytes_fed());
            let need = usize::try_from(need_u64).unwrap_or(usize::MAX);
            let take = need.min(chunk.len().saturating_sub(cursor));
            if take > 0 {
                let slice = &chunk[cursor..cursor + take];
                self.sha256.update(slice);
                match self.decoder.feed_raw_segments(slice, |_, _| Ok(())) {
                    Ok(prog) => last_progress = prog,
                    Err(err) => {
                        self.failed = true;
                        return Err(BootstrapError::Bundle(err));
                    }
                }
                cursor = cursor.saturating_add(take);
            }
            if self.decoder.directory().is_some() {
                if let Err(err) = self.build_directory_plan(local_store) {
                    self.failed = true;
                    return Err(err);
                }
            }
        }

        // Phase 3: stream wire segments, skipping already-cached segments (0 redundant writes)
        // and decoding missing segments directly into 4 KiB page-aligned verified BLPS segments.
        if cursor < chunk.len() {
            let slice = &chunk[cursor..];
            self.sha256.update(slice);
            let Some(bundle_digest) = self.header_digest else {
                self.failed = true;
                return Err(BootstrapError::Bundle(StoreBundleError::Malformed {
                    what: "missing validated BZSB01 header before segment payload",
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
            let staging_touched = &mut self.staging_touched;
            let mut callback_err: Option<BootstrapError> = None;

            let feed_res = self.decoder.feed_raw_segments(slice, |meta, raw_wire| {
                let idx = usize::try_from(meta.index).unwrap_or(usize::MAX);
                let is_cached = cached_flags.get(idx).copied().unwrap_or(false);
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
                    staging_touched,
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
                self.failed = true;
                return Err(err);
            }
            match feed_res {
                Ok(prog) => last_progress = prog,
                Err(err) => {
                    self.failed = true;
                    return Err(BootstrapError::Bundle(err));
                }
            }
        }

        Ok(last_progress)
    }

    /// Finalizes the stream, verifies zero truncation, verifies the bundle-wide BLAKE3 digest AND
    /// any pinned SHA-256 digest, and ONLY THEN emits atomic segment promotions, immutable release
    /// directory promotion, and the atomic `releases/current` pointer flip.
    pub fn finish(
        &mut self,
        effects: &mut OwnVec<BootstrapEffect<A>, A>,
    ) -> Result<BootstrapSummary, BootstrapError> {
        if self.failed {
            return Err(BootstrapError::StreamAlreadyFailed);
        }
        let alloc = self.alloc;
        let total_wire_bytes = self.decoder.bytes_fed();
        let mut dir_entries: OwnVec<StreamSegmentMeta, A> = OwnVec::new_in(alloc);
        if let Some(dir) = self.decoder.directory() {
            dir_entries.try_reserve(dir.len())?;
            for &entry in dir {
                dir_entries.try_push(entry).map_err(|rej| rej.why)?;
            }
        }
        // Replace decoder with a fresh sentinel before consuming it by value so `&mut self` can
        // remain callable for `abort_effects` if `finish()` rejects truncation or digest mismatch.
        let decoder = core::mem::replace(
            &mut self.decoder,
            StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, alloc),
        );
        self.failed = true;
        let header = decoder.finish()?;
        if header.segment_count == 0 {
            return Err(BootstrapError::EmptyBundle);
        }
        let computed_sha256 = self.sha256.finish();
        if let Some(expected_sha256) = self.expected.expected_sha256()
            && computed_sha256 != expected_sha256
        {
            return Err(BootstrapError::Sha256Mismatch {
                expected: expected_sha256,
                computed: computed_sha256,
            });
        }
        let accounted = self.segments_written.saturating_add(self.segments_reused);
        if accounted != header.segment_count {
            return Err(BootstrapError::Bundle(StoreBundleError::Malformed {
                what: "processed segment count disagrees with BZSB01 header",
                at: total_wire_bytes,
            }));
        }

        // 1. Atomically promote every newly written staged BLPS segment into the canonical store.
        let staging_nonce = self.staging_nonce;
        for staged in self.staged_segments.as_slice() {
            let from_staged =
                staged_segment_rel_path(header.digest, staging_nonce, staged.digest, alloc)?;
            let to_store = store_segment_rel_path(staged.segment_id, alloc)?;
            effects
                .try_push(BootstrapEffect::PromoteSegment {
                    from_staged,
                    to_store,
                    digest: staged.digest,
                })
                .map_err(|rej| rej.why)?;
        }

        // 2. Write immutable release manifest inside private staging dir.
        let manifest_bytes =
            encode_release_manifest(&header, &computed_sha256, dir_entries.as_slice(), alloc)?;
        let staged_manifest = staged_manifest_rel_path(header.digest, staging_nonce, alloc)?;
        effects
            .try_push(BootstrapEffect::WriteStagedReleaseFile {
                staged_path: staged_manifest,
                bytes: manifest_bytes,
            })
            .map_err(|rej| rej.why)?;
        self.staging_touched = true;

        // 3. Atomically promote private staging dir -> immutable `releases/<digest>`.
        let from_staging_dir = staging_dir_rel_path(header.digest, staging_nonce, alloc)?;
        let to_release_dir = release_dir_rel_path(header.digest, alloc)?;
        effects
            .try_push(BootstrapEffect::PromoteReleaseDir { from_staging_dir, to_release_dir })
            .map_err(|rej| rej.why)?;

        // 4. Atomically flip `releases/current` -> `releases/<digest>` (zero in-place overwrites).
        let temp_pointer_path = temp_pointer_rel_path(header.digest, staging_nonce, alloc)?;
        let current_pointer_path = SafeRelPath::try_new(RELEASE_CURRENT_REL, alloc)?;
        let target_release_rel = release_dir_rel_path(header.digest, alloc)?;
        self.pointer_touched = true;
        effects
            .try_push(BootstrapEffect::FlipCurrentPointer {
                temp_pointer_path,
                current_pointer_path,
                target_release_rel,
            })
            .map_err(|rej| rej.why)?;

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
    pub fn abort_effects(
        &self,
        effects: &mut OwnVec<BootstrapEffect<A>, A>,
    ) -> Result<(), BootstrapError> {
        if let Some(bundle_digest) = self.header_digest {
            if self.staging_touched {
                let staging_dir =
                    staging_dir_rel_path(bundle_digest, self.staging_nonce, self.alloc)?;
                effects
                    .try_push(BootstrapEffect::RemoveStagingDir { staging_dir })
                    .map_err(|rej| rej.why)?;
            }
            if self.pointer_touched {
                let temp_pointer_path =
                    temp_pointer_rel_path(bundle_digest, self.staging_nonce, self.alloc)?;
                effects
                    .try_push(BootstrapEffect::RemoveTempPointer { temp_pointer_path })
                    .map_err(|rej| rej.why)?;
            }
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
        self.cached_flags.try_reserve(dir.len())?;
        self.seen_segment_ids.try_reserve(dir.len())?;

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
            self.seen_segment_ids
                .try_push((seg_id, entry.digest))
                .map_err(|rej| rej.why)?;

            let store_rel = store_segment_rel_path(seg_id, alloc)?;
            let is_cached = local_store.has_verified_segment(store_rel.as_str(), *entry);
            self.cached_flags.try_push(is_cached).map_err(|rej| rej.why)?;
            if is_cached {
                cached_segments = cached_segments.saturating_add(1);
                cached_raw_bytes = cached_raw_bytes.saturating_add(entry.raw_len);
            } else {
                missing_segments = missing_segments.saturating_add(1);
                missing_raw_bytes = missing_raw_bytes.saturating_add(entry.raw_len);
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

fn decode_and_stage_segment<A: Allocator + Copy>(
    bundle_digest: ContentId,
    staging_nonce: u64,
    meta: StreamSegmentMeta,
    wire: &[u8],
    staged_segments: &mut OwnVec<StagedSegmentRecord, A>,
    segments_written: &mut u32,
    bytes_written: &mut u64,
    staging_touched: &mut bool,
    effects: &mut OwnVec<BootstrapEffect<A>, A>,
    alloc: A,
) -> Result<(), BootstrapError> {
    let mut blps_buf: OwnVec<u8, A> = OwnVec::new_in(alloc);
    decode_wire_segment(wire, meta.raw_len, &mut blps_buf, alloc)
        .map_err(|error| BootstrapError::WireDecode { segment: meta.digest, error })?;

    let actual_len = u64::try_from(blps_buf.len()).unwrap_or(u64::MAX);
    if actual_len != meta.raw_len {
        return Err(BootstrapError::SegmentLenMismatch {
            segment: meta.digest,
            claimed: meta.raw_len,
            computed: actual_len,
        });
    }

    // Verify EVERY decoded BLPS byte ONCE via BLAKE3 (`check_segment`).
    let described = check_segment(blps_buf.as_slice())
        .map_err(|error| BootstrapError::SegmentVerify { segment: meta.digest, error })?;
    if described.digest != meta.digest {
        return Err(BootstrapError::SegmentDigestMismatch {
            claimed: meta.digest,
            computed: described.digest,
        });
    }
    if described.namespace != meta.namespace {
        return Err(BootstrapError::SegmentNamespaceMismatch {
            segment: meta.digest,
            found: described.namespace,
            wanted: meta.namespace,
        });
    }
    if described.count != meta.record_count {
        return Err(BootstrapError::SegmentCountMismatch {
            segment: meta.digest,
            claimed: meta.record_count,
            computed: described.count,
        });
    }

    let page_aligned = PageAlignedSegment::from_bytes_in(blps_buf.as_slice(), alloc)?;
    let segment_id = segment_id_of(meta.digest);
    let staged_path = staged_segment_rel_path(bundle_digest, staging_nonce, meta.digest, alloc)?;
    staged_segments
        .try_push(StagedSegmentRecord { digest: meta.digest, segment_id })
        .map_err(|rej| rej.why)?;
    *segments_written = segments_written.saturating_add(1);
    *bytes_written = bytes_written.saturating_add(meta.raw_len);
    *staging_touched = true;

    effects
        .try_push(BootstrapEffect::WriteStagedSegment {
            staged_path,
            digest: meta.digest,
            segment_id,
            raw_len: meta.raw_len,
            data: page_aligned,
        })
        .map_err(|rej| rej.why)?;
    Ok(())
}

fn push_u64_decimal<A: Allocator>(
    out: &mut OwnVec<u8, A>,
    mut value: u64,
) -> Result<(), AllocFailure> {
    let mut digits = [0u8; 20];
    let mut len = 0usize;
    loop {
        let rem = u8::try_from(value % 10).unwrap_or(0);
        digits[len] = b'0'.saturating_add(rem);
        len = len.saturating_add(1);
        value /= 10;
        if value == 0 {
            break;
        }
    }
    while len > 0 {
        len = len.saturating_sub(1);
        out.try_push(digits[len]).map_err(|rej| rej.why)?;
    }
    Ok(())
}

fn encode_release_manifest<A: Allocator>(
    header: &StoreBundleHeader,
    sha256: &[u8; 32],
    entries: &[StreamSegmentMeta],
    alloc: A,
) -> Result<OwnVec<u8, A>, BootstrapError> {
    let digest_hex = blaze_hex::encode_array::<32, 64>(&header.digest.0);
    let sha_hex = blaze_hex::encode_array::<32, 64>(sha256);
    let ns_hex = blaze_hex::encode_u64(header.namespace.0);

    let est = 256usize.saturating_add(entries.len().saturating_mul(112));
    let mut out = OwnVec::try_with_capacity_in(est, alloc)?;
    out.try_extend_from_slice(b"format=BZSB01\n")?;
    out.try_extend_from_slice(b"digest=")?;
    out.try_extend_from_slice(&digest_hex)?;
    out.try_extend_from_slice(b"\nsha256=")?;
    out.try_extend_from_slice(&sha_hex)?;
    out.try_extend_from_slice(b"\nnamespace=")?;
    out.try_extend_from_slice(&ns_hex)?;
    out.try_extend_from_slice(b"\ntoolchain=")?;
    out.try_extend_from_slice(header.toolchain.as_str().as_bytes())?;
    out.try_extend_from_slice(b"\ntarget=")?;
    out.try_extend_from_slice(header.target.as_str().as_bytes())?;
    out.try_extend_from_slice(b"\ncfg=")?;
    out.try_extend_from_slice(header.cfg.as_str().as_bytes())?;
    out.try_extend_from_slice(b"\nsegment_count=")?;
    push_u64_decimal(&mut out, u64::from(header.segment_count))?;
    out.try_extend_from_slice(b"\ntotal_raw_bytes=")?;
    push_u64_decimal(&mut out, header.total_raw_bytes)?;
    out.try_extend_from_slice(b"\n")?;

    for entry in entries {
        let seg_id_hex = blaze_hex::encode_u64(segment_id_of(entry.digest));
        let seg_dig_hex = blaze_hex::encode_array::<32, 64>(&entry.digest.0);
        out.try_extend_from_slice(b"segment=seg-")?;
        out.try_extend_from_slice(&seg_id_hex)?;
        out.try_extend_from_slice(b" ")?;
        out.try_extend_from_slice(&seg_dig_hex)?;
        out.try_extend_from_slice(b" ")?;
        push_u64_decimal(&mut out, entry.raw_len)?;
        out.try_extend_from_slice(b" ")?;
        push_u64_decimal(&mut out, u64::from(entry.record_count))?;
        out.try_extend_from_slice(b"\n")?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use blaze_cas::plain::{Namespace, check_segment, seal_segment};
    use blaze_ids::{ContentId, Hasher};
    use blaze_keyed::exec::RecordRef;
    use blaze_keyed::kind::{CodeRecord, Kind as _, SpanTable, Tag};
    use blaze_own::{SharedAlloc, Vec as OwnVec};
    use blaze_remote::store_bundle::{
        BUNDLE_DIGEST_DOMAIN, StoreBundleMeta, StoreBundleSummary, pack_store_bundle,
    };

    use super::*;

    /// Deterministic in-memory filesystem driving [`BootstrapEffect`] with strict invariants:
    /// - Every `WriteStagedSegment` chunk MUST have 4 KiB page-aligned pointer & offset.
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

        fn apply<A: Allocator>(&mut self, effects: &mut OwnVec<BootstrapEffect<A>, A>) {
            for effect in effects.drain(..) {
                match effect {
                    BootstrapEffect::WriteStagedSegment { staged_path, raw_len, data, .. } => {
                        let mut assembled = std::vec::Vec::with_capacity(data.len());
                        let mut expected_off: u64 = 0;
                        for (offset, bytes) in data.chunks() {
                            assert_eq!(
                                offset % u64::try_from(PAGE_SIZE).unwrap_or(4096),
                                0,
                                "segment chunk offset {offset} must be 4 KiB aligned"
                            );
                            assert_eq!(offset, expected_off, "chunk offsets must be contiguous");
                            assert_eq!(
                                bytes.as_ptr().addr() % PAGE_SIZE,
                                0,
                                "segment chunk backing memory must be 4 KiB page-aligned"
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
            meta: StreamSegmentMeta,
        ) -> bool {
            let Some(bytes) = self.files.get(store_rel_path) else {
                return false;
            };
            if u64::try_from(bytes.len()).unwrap_or(u64::MAX) != meta.raw_len {
                return false;
            }
            check_segment(bytes.as_slice()).is_ok_and(|desc| {
                desc.digest == meta.digest
                    && desc.namespace == meta.namespace
                    && desc.count == meta.record_count
            })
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
        // Segment 1 (> 4 KiB raw so multi-page 4 KiB chunking is exercised!).
        let mut spans = OwnVec::with_capacity_in(8192, alloc);
        for i in 0..2048u32 {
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
            (Tag(9), b"blaze native zero-decompressor BZSB01/BZWC01 store segment payload"),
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
    fn round_trip_bzsb01_unpacks_page_aligned_blps_and_flips_release_pointer() {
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
            let mut effects = OwnVec::new_in(alloc);
            let mut saw_early_plan = false;

            for piece in bundle.as_slice().chunks(chunk_size) {
                let prog = unpacker.feed(piece, &fs, &mut effects).expect("feed");
                if prog.directory_ready && !saw_early_plan {
                    let plan = unpacker.directory_plan().expect("directory plan ready");
                    assert_eq!(plan.segment_count, 2);
                    assert_eq!(plan.cached_segments, 0);
                    assert_eq!(plan.missing_segments, 2);
                    saw_early_plan = true;
                }
                fs.apply(&mut effects);
            }
            assert!(saw_early_plan, "directory plan must be available in first ~4 KB");
            // Nothing promoted before `finish()`!
            assert_eq!(fs.segment_promotions, 0);
            assert_eq!(fs.release_promotions, 0);
            assert_eq!(fs.current_flips, 0);
            assert!(fs.current_pointer().is_none());

            let done = unpacker.finish(&mut effects).expect("finish");
            fs.apply(&mut effects);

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
            assert!(manifest.contains("format=BZSB01\n"));
            assert!(manifest.contains("toolchain=nightly-2026-12-11\n"));
            assert!(manifest.contains("target=aarch64-apple-darwin\n"));
        }
    }

    #[test]
    fn already_cached_segments_skip_decode_and_write_zero_bytes() {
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
        let mut effects = OwnVec::new_in(alloc);
        for piece in bundle.as_slice().chunks(512) {
            unpacker.feed(piece, &fs, &mut effects).expect("feed");
            fs.apply(&mut effects);
        }
        let plan = unpacker.directory_plan().expect("plan");
        assert_eq!(plan.cached_segments, 1);
        assert_eq!(plan.missing_segments, 1);
        assert_eq!(plan.missing_raw_bytes, u64::try_from(seg2.len()).unwrap_or(0));

        let done = unpacker.finish(&mut effects).expect("finish");
        fs.apply(&mut effects);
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
        for piece in bundle.as_slice().chunks(1024) {
            unpacker2.feed(piece, &fs, &mut effects).expect("feed 2");
            fs.apply(&mut effects);
        }
        let done2 = unpacker2.finish(&mut effects).expect("finish 2");
        fs.apply(&mut effects);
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
        let offsets = [0usize, 100usize, 230usize, BUNDLE_HEADER_LEN + 5, bundle.len() - 1];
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
            let mut effects = OwnVec::new_in(alloc);
            let mut err = None;
            for piece in mutated.chunks(64) {
                match unpacker.feed(piece, &fs, &mut effects) {
                    Ok(_) => fs.apply(&mut effects),
                    Err(why) => {
                        err = Some(why);
                        break;
                    }
                }
            }
            if err.is_none() {
                err = unpacker.finish(&mut effects).err();
            } else {
                unpacker.abort_effects(&mut effects).expect("abort");
                fs.apply(&mut effects);
            }
            assert!(err.is_some(), "1-bit flip at offset {off} MUST be rejected loudly");
            assert_eq!(fs.segment_promotions, 0, "corrupt bundle must never promote segments");
            assert_eq!(fs.release_promotions, 0, "corrupt bundle must never promote release");
            assert_eq!(fs.current_flips, 0, "corrupt bundle must never flip current pointer");
            assert!(fs.current_pointer().is_none());
        }

        // Flip 1 bit inside an ALREADY-CACHED segment payload: MUST still fail at finish() via
        // bundle-wide BLAKE3/SHA-256!
        let mut cached_fs = SimFs::new();
        cached_fs.files.insert(std::string::String::from(p1.as_str()), seg1.as_slice().to_vec());
        cached_fs.files.insert(std::string::String::from(p2.as_str()), seg2.as_slice().to_vec());
        let mut mutated_cached = bundle.as_slice().to_vec();
        let last = mutated_cached.len() - 1;
        mutated_cached[last] ^= 0x80;
        let mut unpacker = BootstrapUnpacker::try_new(
            ExpectedDigest::Both { blake3: summary.digest, sha256 },
            StoreBundleLimits::DEFAULT,
            202,
            alloc,
        )
        .expect("try_new cached");
        let mut effects = OwnVec::new_in(alloc);
        for piece in mutated_cached.chunks(128) {
            unpacker.feed(piece, &cached_fs, &mut effects).expect("cached wire skipped during feed");
            cached_fs.apply(&mut effects);
        }
        assert!(
            unpacker.finish(&mut effects).is_err(),
            "1-bit corruption inside cached segment MUST fail bundle digest check at finish"
        );
        assert_eq!(cached_fs.current_flips, 0);

        // Forged bundle: flip 1 bit in payload AND recompute outer BLAKE3 + SHA-256 to match!
        // Inner `check_segment` / `decode_wire_segment` MUST catch it before any promotion!
        let mut forged = bundle.as_slice().to_vec();
        let last_idx = forged.len() - 1;
        forged[last_idx] ^= 0x01;
        let mut hasher = Hasher::new(BUNDLE_DIGEST_DOMAIN);
        hasher.update(&forged[..224]).update(&forged[BUNDLE_HEADER_LEN..]);
        let forged_blake3 = hasher.finish();
        forged[224..256].copy_from_slice(&forged_blake3.0);
        let forged_sha256 = blaze_sha256::digest(&forged);

        let mut forged_fs = SimFs::new();
        let mut forged_unpacker = BootstrapUnpacker::try_new(
            ExpectedDigest::Both { blake3: forged_blake3, sha256: forged_sha256 },
            StoreBundleLimits::DEFAULT,
            203,
            alloc,
        )
        .expect("forged try_new");
        let forged_res = forged_unpacker.feed(&forged, &forged_fs, &mut effects);
        assert!(forged_res.is_err(), "forged inner segment MUST fail BLPS/BZWC01 verification");
        forged_unpacker.abort_effects(&mut effects).expect("abort forged");
        forged_fs.apply(&mut effects);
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
            let mut effects = OwnVec::new_in(alloc);
            unpacker
                .feed(&bundle.as_slice()[..cut], &fs, &mut effects)
                .expect("truncated prefix feeds cleanly before finish");
            fs.apply(&mut effects);
            assert!(unpacker.finish(&mut effects).is_err(), "truncation at {cut} must fail");
            assert_eq!(fs.segment_promotions, 0);
            assert_eq!(fs.current_flips, 0);
        }

        // 2. Trailing byte after bundle end.
        let mut trailing = bundle.as_slice().to_vec();
        trailing.push(0x42);
        let mut fs = SimFs::new();
        let mut unpacker = BootstrapUnpacker::try_new(
            ExpectedDigest::Blake3(summary.digest),
            StoreBundleLimits::DEFAULT,
            302,
            alloc,
        )
        .expect("try_new trailing");
        let mut effects = OwnVec::new_in(alloc);
        assert!(unpacker.feed(&trailing, &fs, &mut effects).is_err());
        assert_eq!(fs.current_flips, 0);

        // 3. Oversized segment_count & total_raw_bytes rejected at byte 256 BEFORE allocation.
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
            u_segs.feed(hdr_only, &fs, &mut effects),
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
            u_bytes.feed(hdr_only, &fs, &mut effects),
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
            u_empty.feed(empty_bundle.as_slice(), &fs, &mut effects),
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
                matches!(validate_relative_path(bad), Err(BootstrapError::PathEscape { .. })),
                "relative path {bad:?} MUST be rejected"
            );
        }
        assert!(validate_relative_path("store/plain/seg-0123456789abcdef").is_ok());
        assert!(validate_relative_path("releases/current").is_ok());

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
        let alloc = SharedAlloc::global();
        let hex_a = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let hex_b = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";

        // Bare 64-hex defaults to BLAKE3.
        let ok1 = parse_bootstrap_args(
            ["--bundle-stdin", "--expected-digest", hex_a, "--home", "/tmp/blaze-test"],
            alloc,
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
            alloc,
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
            alloc,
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
        assert!(matches!(parse_bootstrap_args(["--help"], alloc), Ok(BootstrapCliOutcome::Help)));

        // Missing required flags, unknown flag, bad hex, path traversal home all refused loudly.
        assert!(parse_bootstrap_args(["--expected-digest", hex_a, "--home", "/tmp/x"], alloc).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--home", "/tmp/x"], alloc).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--expected-digest", hex_a], alloc).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--expected-digest", "deadbeef", "--home", "/tmp/x"], alloc).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--expected-digest", hex_a, "--home", "../escape"], alloc).is_err());
        assert!(parse_bootstrap_args(["--bundle-stdin", "--expected-digest", hex_a, "--home", "/tmp/x", "--bogus"], alloc).is_err());
    }

    #[test]
    fn concurrent_runs_use_disjoint_staging_nonces_and_abort_cleanly() {
        let alloc = SharedAlloc::global();
        let (_, _, bundle, summary, _) = make_test_bundle();
        let mut fs = SimFs::new();
        let mut effects_a = OwnVec::new_in(alloc);
        let mut effects_b = OwnVec::new_in(alloc);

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
        run_a.feed(bundle.as_slice(), &fs, &mut effects_a).expect("feed a");
        fs.apply(&mut effects_a);
        run_b
            .feed(&bundle.as_slice()[..bundle.len() - 1], &fs, &mut effects_b)
            .expect("feed b partial");
        fs.apply(&mut effects_b);

        // Aborting run_b MUST only clean up run_b's staging dir, leaving run_a's staging intact!
        assert!(run_b.finish(&mut effects_b).is_err());
        run_b.abort_effects(&mut effects_b).expect("abort b");
        fs.apply(&mut effects_b);

        // run_a still promotes cleanly and flips current pointer.
        let done_a = run_a.finish(&mut effects_a).expect("finish a");
        fs.apply(&mut effects_a);
        assert_eq!(done_a.digest, summary.digest);
        assert_eq!(fs.current_flips, 1);
    }
}
