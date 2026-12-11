//! Unified `BZSB01` store-bundle pack/unpack over Blaze's ONE structured wire codec (`BZWC01`
//! via [`crate::wire_segment`]), used for both over-the-wire CAS bundles and install-time
//! pre-indexed `std`/`bstd` sysroot record bundles written straight into `~/.blaze/store`.
//!
//! Zero duplicate tar/gzip/zstd network stacks (Rule 30). Deterministic output (Rule 25):
//! segments are deduplicated and sorted canonically by their `BLPS` BLAKE3 digest.
//!
//! # Layout (`BZSB01`, little-endian)
//!
//! - Fixed 256-byte header:
//!   - `0..6`: [`BUNDLE_MAGIC`] (`b"BZSB01"`)
//!   - `6..8`: [`BUNDLE_VERSION`] (`u16` = 1)
//!   - `8..16`: `namespace` (`u64`)
//!   - `16..20`: `segment_count` (`u32`)
//!   - `20..24`: `startup_segments` (`u32`, zero in version 1)
//!   - `24..32`: `total_raw_bytes` (`u64`, sum of raw `BLPS` segment byte lengths)
//!   - `32..96`: `toolchain` (UTF-8, NUL-padded to 64 bytes)
//!   - `96..160`: `target` (UTF-8, NUL-padded to 64 bytes)
//!   - `160..224`: `cfg` (UTF-8, NUL-padded to 64 bytes)
//!   - `224..256`: 32-byte BLAKE3 integrity digest ([`BUNDLE_DIGEST_DOMAIN`]) over
//!     `header[0..224] || directory || wire_segments`
//! - Segment directory (`segment_count * 52` bytes, in wire order, strictly ascending by `digest` in version 1):
//!   - `0..32`: `digest` (canonical `BLPS` format-4 segment BLAKE3 digest)
//!   - `32..40`: `raw_len` (`u64`)
//!   - `40..48`: `wire_len` (`u64`)
//!   - `48..52`: `record_count` (`u32`)
//! - Wire segment payloads: concatenated `BZS1` v3 (`BZWC01`-encoded) wire segments.
//!
//! # Atomic Verify-Once Semantics (Rule 74)
//!
//! [`unpack_store_bundle`] enforces `limits.max_segments` and `limits.max_total_raw_bytes` BEFORE
//! allocating, checks the bundle BLAKE3 digest ONCE, decodes and verifies EVERY segment via
//! [`decode_wire_segment_verified`] against its directory metadata, and ONLY THEN delivers
//! verified segments to the caller's sink — so a corrupted or truncated bundle never partially
//! populates `~/.blaze/store`.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![blaze::wire_codec_impl]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_cas::plain::{ENTRY, FOOTER, Namespace, SEGMENT_MOST, check_segment};
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::store::StoreError;
use blaze_own::{AllocFailure, FixedString, Vec};

use crate::bundle::SEGMENTS_MOST;
use crate::name::{self, BadName, PART_MOST, Toolchain};
use crate::wire_segment::{
    VerifiedWireSegment, WIRE_MIN_LEN, WIRE_MOST, WireSegmentEncoder, WireSegmentError,
    decode_wire_segment_verified,
};

/// Unified store bundle magic (`BZSB01`).
pub const BUNDLE_MAGIC: [u8; 6] = *b"BZSB01";
/// Unified store bundle format version.
pub const BUNDLE_VERSION: u16 = 1;
const STARTUP_ORDER_VERSION: u16 = 2;
/// Fixed bundle header size in bytes.
pub const BUNDLE_HEADER_LEN: usize = 256;
/// Fixed segment directory entry size in bytes.
pub const BUNDLE_DIR_ENTRY: usize = 52;
/// BLAKE3 domain tag for the bundle-wide integrity digest.
pub const BUNDLE_DIGEST_DOMAIN: &str = "blaze-remote store_bundle BZSB01 v1";

/// Coordinates describing what toolchain/target/cfg a store bundle pre-warms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreBundleMeta<'a> {
    pub namespace: Namespace,
    pub toolchain: &'a str,
    pub target: &'a str,
    pub cfg: &'a str,
}

/// Optional authenticated expectations enforced BEFORE unpacking a `BZSB01` bundle.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreBundleExpect<'a> {
    /// Expected bundle-wide BLAKE3 digest (e.g. from a signed release manifest or pin).
    pub digest: Option<ContentId>,
    /// Expected `(namespace, toolchain, target, cfg)` coordinates.
    pub meta: Option<StoreBundleMeta<'a>>,
}

/// Validated `BZSB01` bundle header (zero heap allocations).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreBundleHeader {
    pub namespace: Namespace,
    pub toolchain: FixedString<PART_MOST>,
    pub target: FixedString<PART_MOST>,
    pub cfg: FixedString<PART_MOST>,
    pub segment_count: u32,
    pub startup_segments: u32,
    pub total_raw_bytes: u64,
    pub digest: ContentId,
}

/// Caller-enforced upper bounds checked BEFORE allocating during [`unpack_store_bundle`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreBundleLimits {
    pub max_segments: u32,
    pub max_total_raw_bytes: u64,
}

impl StoreBundleLimits {
    /// Default limits for pre-warmed sysroot bundles (`4096` segments, `2 GiB` raw `BLPS`).
    pub const DEFAULT: Self = Self {
        max_segments: SEGMENTS_MOST as u32,
        max_total_raw_bytes: 2u64 << 30,
    };
}

/// Summary returned by [`pack_store_bundle`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreBundleSummary {
    pub segment_count: u32,
    pub total_raw_bytes: u64,
    pub bundle_bytes: usize,
    pub digest: ContentId,
}

/// Typed failure packing or unpacking a `BZSB01` store bundle.
#[derive(Debug)]
pub enum StoreBundleError {
    BadMagic { found: [u8; 6] },
    UnsupportedVersion { found: u16, wanted: u16 },
    BadName(BadName),
    TooLarge { what: &'static str, len: u64, most: u64 },
    Malformed { what: &'static str, at: u64 },
    DigestMismatch { claimed: ContentId, computed: ContentId },
    Segment(StoreError),
    NamespaceMismatch { segment: ContentId, found: Namespace, wanted: Namespace },
    /// Bundle coordinates disagreed with caller's authenticated [`StoreBundleExpect`].
    UnexpectedMeta { what: &'static str },
    Wire { segment: ContentId, error: WireSegmentError },
    Alloc(AllocFailure),
    Sink(&'static str),
}

blaze_own::enum_from!(StoreBundleError { BadName(BadName), Segment(StoreError), Alloc(AllocFailure) });

impl fmt::Display for StoreBundleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadMagic { found } => write!(f, "store bundle: expected magic `BZSB01`, found {found:?}"),
            Self::UnsupportedVersion { found, wanted } => {
                write!(f, "store bundle: version {found}, this blaze reads {wanted}")
            }
            Self::BadName(err) => write!(f, "store bundle name invalid: {err}"),
            Self::TooLarge { what, len, most } => write!(f, "store bundle: {what} is {len}, past limit {most}"),
            Self::Malformed { what, at } => write!(f, "store bundle malformed at byte {at}: {what}"),
            Self::DigestMismatch { claimed, computed } => {
                write!(f, "store bundle BLAKE3 digest mismatch: claimed {claimed}, computed {computed}")
            }
            Self::Segment(err) => write!(f, "store bundle segment invalid: {err}"),
            Self::NamespaceMismatch { segment, found, wanted } => {
                write!(f, "store bundle segment {segment}: namespace {:#x} != {:#x}", found.0, wanted.0)
            }
            Self::UnexpectedMeta { what } => write!(f, "store bundle coordinates mismatch: {what}"),
            Self::Wire { segment, error } => write!(f, "store bundle segment {segment} wire codec: {error}"),
            Self::Alloc(err) => write!(f, "store bundle allocation failed: {err}"),
            Self::Sink(what) => write!(f, "store bundle sink failed: {what}"),
        }
    }
}

impl core::error::Error for StoreBundleError {}

#[derive(Clone, Copy)]
struct DirEntry {
    digest: ContentId,
    raw_len: u64,
    wire_len: u64,
    record_count: u32,
    wire_start: usize,
}

fn push_padded_64<A: Allocator>(out: &mut Vec<u8, A>, text: &str) -> Result<(), StoreBundleError> {
    let mut field = [0u8; 64];
    field[..text.len()].copy_from_slice(text.as_bytes());
    out.try_extend_from_slice(&field)?;
    Ok(())
}

fn read_padded_64(field: &[u8], what: &'static str, at: u64) -> Result<FixedString<PART_MOST>, StoreBundleError> {
    if field.len() != 64 {
        return Err(StoreBundleError::Malformed { what, at });
    }
    let end = field.iter().position(|&b| b == 0).unwrap_or(field.len());
    if field[end..].iter().any(|&b| b != 0) {
        return Err(StoreBundleError::Malformed { what: "non-zero padding after NUL in coordinate", at });
    }
    let text = core::str::from_utf8(&field[..end]).map_err(|_| StoreBundleError::Malformed { what, at })?;
    if what == "toolchain" {
        let _ = Toolchain::new(text)?;
    } else {
        name::part(what, text)?;
    }
    let mut fixed = FixedString::new();
    fixed.try_push_str(text).map_err(|_| StoreBundleError::Malformed { what, at })?;
    Ok(fixed)
}

fn compute_bundle_digest(prefix_224: &[u8], tail_after_header: &[u8]) -> ContentId {
    let mut hasher = Hasher::new(BUNDLE_DIGEST_DOMAIN);
    hasher.update(prefix_224).update(tail_after_header);
    hasher.finish()
}

/// Pack canonical `BLPS` format-4 segments into ONE unified `BZSB01` store bundle backed by
/// `BZWC01` (`BZS1` v3) wire segments.
///
/// Deduplicates duplicate segments and sorts canonically by `BLPS` digest (Rule 25).
pub fn pack_store_bundle<A: Allocator + Copy>(
    meta: StoreBundleMeta<'_>,
    segments: &[&[u8]],
    out: &mut Vec<u8, A>,
    alloc: A,
) -> Result<StoreBundleSummary, StoreBundleError> {
    pack_store_bundle_impl(meta, segments, 0, out, alloc)
}

/// Packs the given startup segments in execution order, followed by the cold segments.
pub fn pack_startup_store_bundle<A: Allocator + Copy>(
    meta: StoreBundleMeta<'_>,
    segments: &[&[u8]],
    startup_segments: u32,
    out: &mut Vec<u8, A>,
    alloc: A,
) -> Result<StoreBundleSummary, StoreBundleError> {
    if startup_segments == 0
        || usize::try_from(startup_segments).unwrap_or(usize::MAX) > segments.len()
    {
        return Err(StoreBundleError::Malformed { what: "invalid startup segment count", at: 20 });
    }
    pack_store_bundle_impl(meta, segments, startup_segments, out, alloc)
}

fn pack_store_bundle_impl<A: Allocator + Copy>(
    meta: StoreBundleMeta<'_>,
    segments: &[&[u8]],
    startup_segments: u32,
    out: &mut Vec<u8, A>,
    alloc: A,
) -> Result<StoreBundleSummary, StoreBundleError> {
    let _ = Toolchain::new(meta.toolchain)?;
    name::part("target", meta.target)?;
    name::part("cfg", meta.cfg)?;

    // Validate every segment once, deduplicate by digest, and sort canonically ascending.
    let mut unique: Vec<(ContentId, u64, u32, usize), A> = Vec::try_with_capacity_in(segments.len(), alloc)?;
    for (idx, &raw_seg) in segments.iter().enumerate() {
        let described = check_segment(raw_seg)?;
        if described.namespace != meta.namespace {
            return Err(StoreBundleError::NamespaceMismatch {
                segment: described.digest,
                found: described.namespace,
                wanted: meta.namespace,
            });
        }
        if unique.as_slice().iter().any(|(d, _, _, _)| *d == described.digest) {
            if startup_segments != 0 {
                return Err(StoreBundleError::Malformed { what: "duplicate startup bundle segment", at: 20 });
            }
            continue;
        }
        let raw_len = u64::try_from(raw_seg.len()).map_err(|_| StoreBundleError::TooLarge {
            what: "segment length",
            len: u64::MAX,
            most: SEGMENT_MOST,
        })?;
        unique.try_push((described.digest, raw_len, described.count, idx)).map_err(|r| r.why)?;
    }

    if unique.len() > SEGMENTS_MOST {
        return Err(StoreBundleError::TooLarge {
            what: "bundle segment count",
            len: unique.len() as u64,
            most: SEGMENTS_MOST as u64,
        });
    }
    let version = if startup_segments == 0 {
        unique.as_mut_slice().sort_unstable_by_key(|(digest, _, _, _)| *digest);
        BUNDLE_VERSION
    } else {
        STARTUP_ORDER_VERSION
    };

    let mut encoder = WireSegmentEncoder::new_in(alloc);
    let mut dir_bytes: Vec<u8, A> = Vec::try_with_capacity_in(unique.len().saturating_mul(BUNDLE_DIR_ENTRY), alloc)?;
    let mut payload_bytes: Vec<u8, A> = Vec::new_in(alloc);
    let mut seg_wire: Vec<u8, A> = Vec::new_in(alloc);
    let mut total_raw_bytes: u64 = 0;

    for &(digest, raw_len, record_count, seg_idx) in unique.as_slice() {
        total_raw_bytes = total_raw_bytes.checked_add(raw_len).ok_or(StoreBundleError::TooLarge {
            what: "bundle total raw bytes",
            len: u64::MAX,
            most: u64::MAX,
        })?;
        encoder
            .encode(segments[seg_idx], &mut seg_wire)
            .map_err(|error| StoreBundleError::Wire { segment: digest, error })?;
        let wire_len = u64::try_from(seg_wire.len()).map_err(|_| StoreBundleError::TooLarge {
            what: "wire segment length",
            len: u64::MAX,
            most: WIRE_MOST,
        })?;
        dir_bytes.try_extend_from_slice(&digest.0)?;
        dir_bytes.try_extend_from_slice(&raw_len.to_le_bytes())?;
        dir_bytes.try_extend_from_slice(&wire_len.to_le_bytes())?;
        dir_bytes.try_extend_from_slice(&record_count.to_le_bytes())?;
        payload_bytes.try_extend_from_slice(seg_wire.as_slice())?;
    }

    let segment_count = u32::try_from(unique.len()).map_err(|_| StoreBundleError::TooLarge {
        what: "bundle segment count",
        len: unique.len() as u64,
        most: u64::from(u32::MAX),
    })?;

    let total_out = BUNDLE_HEADER_LEN
        .checked_add(dir_bytes.len())
        .and_then(|v| v.checked_add(payload_bytes.len()))
        .ok_or(StoreBundleError::TooLarge {
            what: "bundle wire bytes",
            len: u64::MAX,
            most: u64::try_from(usize::MAX).unwrap_or(u64::MAX),
        })?;

    out.clear();
    out.try_reserve(total_out)?;
    out.try_extend_from_slice(&BUNDLE_MAGIC)?;
    out.try_extend_from_slice(&version.to_le_bytes())?;
    out.try_extend_from_slice(&meta.namespace.0.to_le_bytes())?;
    out.try_extend_from_slice(&segment_count.to_le_bytes())?;
    out.try_extend_from_slice(&startup_segments.to_le_bytes())?;
    out.try_extend_from_slice(&total_raw_bytes.to_le_bytes())?;
    push_padded_64(out, meta.toolchain)?;
    push_padded_64(out, meta.target)?;
    push_padded_64(out, meta.cfg)?;
    // Placeholder for 32-byte BLAKE3 digest at 224..256.
    out.try_extend_from_slice(&[0u8; 32])?;
    out.try_extend_from_slice(dir_bytes.as_slice())?;
    out.try_extend_from_slice(payload_bytes.as_slice())?;

    let digest = compute_bundle_digest(&out.as_slice()[..224], &out.as_slice()[BUNDLE_HEADER_LEN..]);
    out.as_mut_slice()[224..256].copy_from_slice(&digest.0);

    Ok(StoreBundleSummary {
        segment_count,
        total_raw_bytes,
        bundle_bytes: out.len(),
        digest,
    })
}

fn segment_order_invalid(
    startup_segments: u32,
    mut prior: impl DoubleEndedIterator<Item = ContentId>,
    digest: ContentId,
) -> bool {
    if startup_segments == 0 {
        prior.next_back().is_some_and(|last| last >= digest)
    } else {
        prior.any(|seen| seen == digest)
    }
}

/// Inspect and validate the 256-byte `BZSB01` header without allocating.
pub fn inspect_store_bundle(bundle: &[u8]) -> Result<StoreBundleHeader, StoreBundleError> {
    if bundle.len() < BUNDLE_HEADER_LEN {
        return Err(StoreBundleError::Malformed {
            what: "store bundle shorter than 256-byte BZSB01 header",
            at: u64::try_from(bundle.len()).unwrap_or(u64::MAX),
        });
    }
    let found_magic: [u8; 6] = [bundle[0], bundle[1], bundle[2], bundle[3], bundle[4], bundle[5]];
    if found_magic != BUNDLE_MAGIC {
        return Err(StoreBundleError::BadMagic { found: found_magic });
    }
    let version = u16::from_le_bytes([bundle[6], bundle[7]]);
    if version != BUNDLE_VERSION && version != STARTUP_ORDER_VERSION {
        return Err(StoreBundleError::UnsupportedVersion { found: version, wanted: BUNDLE_VERSION });
    }
    let namespace = Namespace(u64::from_le_bytes([
        bundle[8], bundle[9], bundle[10], bundle[11], bundle[12], bundle[13], bundle[14], bundle[15],
    ]));
    let segment_count = u32::from_le_bytes([bundle[16], bundle[17], bundle[18], bundle[19]]);
    let startup_segments = u32::from_le_bytes([bundle[20], bundle[21], bundle[22], bundle[23]]);
    if startup_segments > segment_count || ((version == BUNDLE_VERSION) != (startup_segments == 0)) {
        return Err(StoreBundleError::Malformed { what: "invalid startup segment count", at: 20 });
    }
    let total_raw_bytes = u64::from_le_bytes([
        bundle[24], bundle[25], bundle[26], bundle[27], bundle[28], bundle[29], bundle[30], bundle[31],
    ]);
    let toolchain = read_padded_64(&bundle[32..96], "toolchain", 32)?;
    let target = read_padded_64(&bundle[96..160], "target", 96)?;
    let cfg = read_padded_64(&bundle[160..224], "cfg", 160)?;
    let mut digest = [0u8; 32];
    digest.copy_from_slice(&bundle[224..256]);
    Ok(StoreBundleHeader {
        namespace,
        toolchain,
        target,
        cfg,
        segment_count,
        startup_segments,
        total_raw_bytes,
        digest: ContentId(digest),
    })
}

fn check_expected(
    header: &StoreBundleHeader,
    expected: Option<StoreBundleExpect<'_>>,
) -> Result<(), StoreBundleError> {
    if let Some(expect) = expected {
        if let Some(want_digest) = expect.digest
            && header.digest != want_digest
        {
            return Err(StoreBundleError::DigestMismatch { claimed: want_digest, computed: header.digest });
        }
        if let Some(want_meta) = expect.meta {
            if header.namespace != want_meta.namespace {
                return Err(StoreBundleError::UnexpectedMeta { what: "namespace" });
            }
            if header.toolchain.as_str() != want_meta.toolchain {
                return Err(StoreBundleError::UnexpectedMeta { what: "toolchain" });
            }
            if header.target.as_str() != want_meta.target {
                return Err(StoreBundleError::UnexpectedMeta { what: "target" });
            }
            if header.cfg.as_str() != want_meta.cfg {
                return Err(StoreBundleError::UnexpectedMeta { what: "cfg" });
            }
        }
    }
    Ok(())
}

fn check_limits(header: &StoreBundleHeader, limits: StoreBundleLimits) -> Result<(), StoreBundleError> {
    if header.segment_count > limits.max_segments {
        return Err(StoreBundleError::TooLarge {
            what: "bundle segment count",
            len: u64::from(header.segment_count),
            most: u64::from(limits.max_segments),
        });
    }
    if header.total_raw_bytes > limits.max_total_raw_bytes {
        return Err(StoreBundleError::TooLarge {
            what: "bundle total raw bytes",
            len: header.total_raw_bytes,
            most: limits.max_total_raw_bytes,
        });
    }
    Ok(())
}

/// Validate a parsed `BZSB01` header against optional authenticated [`StoreBundleExpect`] and
/// [`StoreBundleLimits`] BEFORE allocating or downloading the segment directory tail.
pub fn validate_bundle_header(
    header: &StoreBundleHeader,
    expected: Option<StoreBundleExpect<'_>>,
    limits: StoreBundleLimits,
) -> Result<(), StoreBundleError> {
    check_expected(header, expected)?;
    check_limits(header, limits)?;
    Ok(())
}

/// Exact byte length of the leading `BZSB01` header plus segment directory (`256 + count * 52`).
pub fn bundle_prefix_len(header: &StoreBundleHeader) -> Result<u64, StoreBundleError> {
    let entry_bytes = u64::try_from(BUNDLE_DIR_ENTRY).unwrap_or(u64::MAX);
    let header_bytes = u64::try_from(BUNDLE_HEADER_LEN).unwrap_or(u64::MAX);
    let dir_bytes = u64::from(header.segment_count)
        .checked_mul(entry_bytes)
        .ok_or(StoreBundleError::Malformed { what: "bundle directory size overflow", at: 16 })?;
    header_bytes
        .checked_add(dir_bytes)
        .ok_or(StoreBundleError::Malformed { what: "bundle directory end overflow", at: 16 })
}

/// Validated directory metadata for one `BZS1` (`BZWC01`) wire segment inside a `BZSB01` bundle.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StreamSegmentMeta {
    pub index: u32,
    pub namespace: Namespace,
    pub digest: ContentId,
    pub raw_len: u64,
    pub wire_len: u64,
    pub record_count: u32,
}

/// One validated segment directory entry from a `BZSB01` prefix, including its exact byte offset
/// inside the `BZSB01` object for selective HTTP `Range:` partial-segment pulls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BundleDirEntry {
    pub index: u32,
    pub namespace: Namespace,
    pub digest: ContentId,
    pub raw_len: u64,
    pub wire_len: u64,
    pub record_count: u32,
    /// Inclusive starting byte offset of this `BZS1` (`BZWC01`) wire segment in the `BZSB01` object.
    pub wire_offset: u64,
}

impl BundleDirEntry {
    /// Exclusive ending byte offset of this wire segment inside the `BZSB01` object.
    pub const fn wire_end(&self) -> u64 {
        self.wire_offset.saturating_add(self.wire_len)
    }

    /// Converts this directory entry into [`StreamSegmentMeta`] for the shared verification seam.
    pub const fn to_stream_meta(&self) -> StreamSegmentMeta {
        StreamSegmentMeta {
            index: self.index,
            namespace: self.namespace,
            digest: self.digest,
            raw_len: self.raw_len,
            wire_len: self.wire_len,
            record_count: self.record_count,
        }
    }
}

/// Validated leading prefix (`256`-byte header + `segment_count * 52`-byte directory) of a
/// `BZSB01` store bundle, parsed directly from an HTTP `Range: bytes=0-..` probe without
/// downloading segment payloads.
#[derive(Debug)]
pub struct BundlePrefix<A: Allocator + Copy> {
    pub header: StoreBundleHeader,
    /// Byte offset immediately after the segment directory (`256 + segment_count * 52`).
    pub dir_end: u64,
    /// Exact total wire bytes of the full `BZSB01` bundle (`dir_end + sum(wire_len)`).
    pub total_wire_bytes: u64,
    pub entries: Vec<BundleDirEntry, A>,
}

/// One coalesced half-open HTTP `Range:` byte slice `[start_offset, end_offset)` covering one or
/// more missing `BZWC01` wire segments in ascending byte-offset order.
#[derive(Debug)]
pub struct CoalescedSegmentRange<A: Allocator + Copy> {
    /// Inclusive starting byte offset in the `BZSB01` object.
    pub start_offset: u64,
    /// Exclusive ending byte offset in the `BZSB01` object (`start_offset < end_offset`).
    pub end_offset: u64,
    /// Indices into the `BundleDirEntry` slice covered by this HTTP `Range:` slice.
    pub segment_indices: Vec<usize, A>,
}

impl<A: Allocator + Copy> CoalescedSegmentRange<A> {
    /// Exact byte length of this HTTP `Range:` slice (`end_offset - start_offset`).
    pub const fn byte_len(&self) -> u64 {
        self.end_offset.saturating_sub(self.start_offset)
    }
}

/// Coalesced HTTP `Range:` pull plan for missing segments of a `BZSB01` bundle.
#[must_use = "consume the range pull plan to fetch missing BZSB01 segments"]
#[derive(Debug)]
pub struct RangePullPlan<A: Allocator + Copy> {
    pub ranges: Vec<CoalescedSegmentRange<A>, A>,
    pub cached_segments: u32,
    pub missing_segments: u32,
    /// Sum of wire bytes of missing segments (excluding any coalesced bridge gaps).
    pub missing_wire_bytes: u64,
    /// Exact HTTP byte-range payload bytes to download (`sum(end_offset - start_offset)`).
    pub range_fetch_bytes: u64,
    /// Sum of wire bytes of all segments in the directory.
    pub total_segment_wire_bytes: u64,
    /// Wire bytes saved by skipping locally cached segments.
    pub bytes_saved_via_range: u64,
}

/// Validate the leading `256`-byte `BZSB01` header and `segment_count * 52`-byte segment
/// directory directly from an HTTP `Range: bytes=0-..` prefix response.
///
/// Enforces `limits` BEFORE allocating directory entries. Trailing segment payload bytes in
/// `prefix_bytes` past `dir_end` are permitted and ignored.
///
/// The returned directory entries describe the supplied bytes. For authenticated range pulls,
/// supply a separately authenticated prefix, such as the exact bytes from a signed manifest.
pub fn parse_bundle_prefix<A: Allocator + Copy>(
    prefix_bytes: &[u8],
    limits: StoreBundleLimits,
    alloc: A,
) -> Result<BundlePrefix<A>, StoreBundleError> {
    parse_bundle_prefix_checked(prefix_bytes, None, limits, alloc)
}

/// [`parse_bundle_prefix`] with optional authenticated [`StoreBundleExpect`] enforced at byte 256
/// BEFORE allocating directory entries.
///
/// The digest expectation compares the header's claimed digest. Verifying the bundle-wide
/// digest requires the complete bundle.
pub fn parse_bundle_prefix_checked<A: Allocator + Copy>(
    prefix_bytes: &[u8],
    expected: Option<StoreBundleExpect<'_>>,
    limits: StoreBundleLimits,
    alloc: A,
) -> Result<BundlePrefix<A>, StoreBundleError> {
    let header = inspect_store_bundle(prefix_bytes)?;
    check_expected(&header, expected)?;
    check_limits(&header, limits)?;

    let dir_end = bundle_prefix_len(&header)?;
    let dir_end_usize = usize::try_from(dir_end).map_err(|_| StoreBundleError::TooLarge {
        what: "bundle directory bytes",
        len: dir_end,
        most: u64::try_from(usize::MAX).unwrap_or(u64::MAX),
    })?;
    if prefix_bytes.len() < dir_end_usize {
        return Err(StoreBundleError::Malformed {
            what: "bundle prefix truncated inside segment directory",
            at: u64::try_from(prefix_bytes.len()).unwrap_or(u64::MAX),
        });
    }

    let seg_count = usize::try_from(header.segment_count).map_err(|_| StoreBundleError::TooLarge {
        what: "bundle segment count",
        len: u64::from(header.segment_count),
        most: u64::try_from(usize::MAX).unwrap_or(u64::MAX),
    })?;
    let mut entries: Vec<BundleDirEntry, A> = Vec::try_with_capacity_in(seg_count, alloc)?;
    let mut wire_cursor = dir_end;
    let mut raw_sum: u64 = 0;

    for i in 0..seg_count {
        let off = BUNDLE_HEADER_LEN + i * BUNDLE_DIR_ENTRY;
        let at = u64::try_from(off).unwrap_or(u64::MAX);
        let wire_len_at = at.saturating_add(40);
        let mut dig = [0u8; 32];
        dig.copy_from_slice(&prefix_bytes[off..off + 32]);
        let digest = ContentId(dig);
        if segment_order_invalid(header.startup_segments, entries.as_slice().iter().map(|entry| entry.digest), digest) {
            return Err(StoreBundleError::Malformed {
                what: "invalid or duplicate bundle directory segment digest",
                at,
            });
        }
        let raw_len = u64::from_le_bytes([
            prefix_bytes[off + 32],
            prefix_bytes[off + 33],
            prefix_bytes[off + 34],
            prefix_bytes[off + 35],
            prefix_bytes[off + 36],
            prefix_bytes[off + 37],
            prefix_bytes[off + 38],
            prefix_bytes[off + 39],
        ]);
        let wire_len = u64::from_le_bytes([
            prefix_bytes[off + 40],
            prefix_bytes[off + 41],
            prefix_bytes[off + 42],
            prefix_bytes[off + 43],
            prefix_bytes[off + 44],
            prefix_bytes[off + 45],
            prefix_bytes[off + 46],
            prefix_bytes[off + 47],
        ]);
        let record_count = u32::from_le_bytes([
            prefix_bytes[off + 48],
            prefix_bytes[off + 49],
            prefix_bytes[off + 50],
            prefix_bytes[off + 51],
        ]);
        if raw_len > SEGMENT_MOST {
            return Err(StoreBundleError::TooLarge { what: "segment raw length", len: raw_len, most: SEGMENT_MOST });
        }
        if wire_len < WIRE_MIN_LEN || wire_len > max_wire_for_raw(raw_len) {
            return Err(StoreBundleError::Malformed {
                what: "segment wire length out of bounds",
                at: wire_len_at,
            });
        }
        let _ = usize::try_from(wire_len).map_err(|_| StoreBundleError::TooLarge {
            what: "segment wire length",
            len: wire_len,
            most: u64::try_from(usize::MAX).unwrap_or(u64::MAX),
        })?;
        raw_sum = raw_sum.checked_add(raw_len).ok_or(StoreBundleError::TooLarge {
            what: "bundle raw byte sum",
            len: u64::MAX,
            most: header.total_raw_bytes,
        })?;
        if raw_sum > header.total_raw_bytes {
            return Err(StoreBundleError::Malformed {
                what: "directory raw byte sum exceeds header total_raw_bytes",
                at: 24,
            });
        }
        let wire_end = wire_cursor.checked_add(wire_len).ok_or(StoreBundleError::Malformed {
            what: "bundle wire size overflow",
            at: wire_len_at,
        })?;
        let index_u32 = u32::try_from(i).map_err(|_| StoreBundleError::TooLarge {
            what: "bundle segment count",
            len: u64::try_from(i).unwrap_or(u64::MAX),
            most: u64::from(u32::MAX),
        })?;
        entries
            .try_push(BundleDirEntry {
                index: index_u32,
                namespace: header.namespace,
                digest,
                raw_len,
                wire_len,
                record_count,
                wire_offset: wire_cursor,
            })
            .map_err(|r| r.why)?;
        wire_cursor = wire_end;
    }

    if raw_sum != header.total_raw_bytes {
        return Err(StoreBundleError::Malformed {
            what: "directory raw byte sum disagrees with header total_raw_bytes",
            at: 24,
        });
    }

    Ok(BundlePrefix { header, dir_end, total_wire_bytes: wire_cursor, entries })
}

/// Compute minimal coalesced HTTP `Range:` slices `(start_offset, end_offset, segment_indices)`
/// for ONLY the `BZWC01` segments not already present in the local store.
///
/// Adjacent missing segments (gap == 0) always merge into one contiguous range; missing segments
/// separated by cached segments totaling `<= coalesce_gap_bytes` also merge to eliminate an extra
/// network RTT while `segment_indices` continues naming ONLY the missing segments.
pub fn plan_missing_segment_ranges<A: Allocator + Copy>(
    dir: &[BundleDirEntry],
    mut has_local_segment: impl FnMut(&ContentId) -> bool,
    coalesce_gap_bytes: u64,
    alloc: A,
) -> Result<RangePullPlan<A>, StoreBundleError> {
    let mut ranges: Vec<CoalescedSegmentRange<A>, A> = Vec::new_in(alloc);
    let mut cached_segments: u32 = 0;
    let mut missing_segments: u32 = 0;
    let mut missing_wire_bytes: u64 = 0;
    let mut total_segment_wire_bytes: u64 = 0;
    let mut prev_end: Option<u64> = None;

    for (idx, entry) in dir.iter().enumerate() {
        if entry.wire_len == 0 {
            return Err(StoreBundleError::Malformed {
                what: "zero-length wire segment in bundle directory",
                at: entry.wire_offset,
            });
        }
        let seg_start = entry.wire_offset;
        let seg_end = seg_start.checked_add(entry.wire_len).ok_or(StoreBundleError::Malformed {
            what: "segment wire end overflow",
            at: seg_start,
        })?;
        if let Some(prev) = prev_end
            && seg_start < prev
        {
            return Err(StoreBundleError::Malformed {
                what: "bundle directory wire offsets are not monotonic",
                at: seg_start,
            });
        }
        prev_end = Some(seg_end);

        total_segment_wire_bytes =
            total_segment_wire_bytes.checked_add(entry.wire_len).ok_or(StoreBundleError::Malformed {
                what: "bundle wire size overflow",
                at: seg_start,
            })?;

        if has_local_segment(&entry.digest) {
            cached_segments = cached_segments.saturating_add(1);
            continue;
        }

        missing_segments = missing_segments.saturating_add(1);
        missing_wire_bytes =
            missing_wire_bytes.checked_add(entry.wire_len).ok_or(StoreBundleError::Malformed {
                what: "missing wire bytes overflow",
                at: seg_start,
            })?;

        let merged = if let Some(last) = ranges.as_mut_slice().last_mut()
            && seg_start.saturating_sub(last.end_offset) <= coalesce_gap_bytes
        {
            last.end_offset = seg_end;
            last.segment_indices.try_push(idx).map_err(|r| r.why)?;
            true
        } else {
            false
        };
        if !merged {
            let mut segment_indices = Vec::try_with_capacity_in(1, alloc)?;
            segment_indices.try_push(idx).map_err(|r| r.why)?;
            ranges
                .try_push(CoalescedSegmentRange { start_offset: seg_start, end_offset: seg_end, segment_indices })
                .map_err(|r| r.why)?;
        }
    }

    let mut range_fetch_bytes: u64 = 0;
    for range in ranges.as_slice() {
        range_fetch_bytes = range_fetch_bytes.checked_add(range.byte_len()).ok_or(StoreBundleError::Malformed {
            what: "range fetch byte sum overflow",
            at: range.start_offset,
        })?;
    }
    let bytes_saved_via_range = total_segment_wire_bytes.saturating_sub(range_fetch_bytes);

    Ok(RangePullPlan {
        ranges,
        cached_segments,
        missing_segments,
        missing_wire_bytes,
        range_fetch_bytes,
        total_segment_wire_bytes,
        bytes_saved_via_range,
    })
}

/// Decode one range-fetched `BZS1` v3 (`BZWC01`) wire segment and verify its exact canonical
/// `BLPS` BLAKE3 digest, namespace, record count, and raw length against its authenticated
/// [`BundleDirEntry`] BEFORE writing a single byte to `~/.blaze/store` (Rule 74 verify-once).
pub fn verify_and_decode_range_segment<'b, A: Allocator + Copy>(
    entry: BundleDirEntry,
    wire_bytes: &'b [u8],
    limits: StoreBundleLimits,
    alloc: A,
) -> Result<VerifiedWireSegment<'b, A>, StoreBundleError> {
    if entry.raw_len > limits.max_total_raw_bytes {
        return Err(StoreBundleError::TooLarge {
            what: "segment raw length",
            len: entry.raw_len,
            most: limits.max_total_raw_bytes,
        });
    }
    if entry.raw_len > SEGMENT_MOST {
        return Err(StoreBundleError::TooLarge {
            what: "segment raw length",
            len: entry.raw_len,
            most: SEGMENT_MOST,
        });
    }
    if entry.wire_len < WIRE_MIN_LEN || entry.wire_len > max_wire_for_raw(entry.raw_len) {
        return Err(StoreBundleError::Malformed {
            what: "segment wire length out of bounds",
            at: entry.wire_offset,
        });
    }
    verify_stream_segment(wire_bytes, entry.to_stream_meta(), alloc)
}

/// Decode and verify ONE `BZS1` (`BZWC01`) wire segment against its validated `BZSB01` directory
/// entry (`digest`, `namespace`, `record_count`, and exact reconstructed `raw_len`).
///
/// Shared single verification seam (Rule 30) used by both one-shot [`unpack_store_bundle_checked`]
/// and streaming / parallel [`StreamBundleDecoder`] consumers.
pub fn verify_stream_segment<'b, A: Allocator + Copy>(
    wire: &'b [u8],
    meta: StreamSegmentMeta,
    alloc: A,
) -> Result<VerifiedWireSegment<'b, A>, StoreBundleError> {
    let actual_wire = u64::try_from(wire.len()).unwrap_or(u64::MAX);
    if actual_wire != meta.wire_len {
        return Err(StoreBundleError::Malformed {
            what: "wire segment length disagrees with bundle directory",
            at: actual_wire,
        });
    }
    let verified = decode_wire_segment_verified(wire, meta.raw_len, alloc)
        .map_err(|error| StoreBundleError::Wire { segment: meta.digest, error })?;
    let desc = verified.described();
    if desc.digest != meta.digest {
        return Err(StoreBundleError::DigestMismatch { claimed: meta.digest, computed: desc.digest });
    }
    if desc.namespace != meta.namespace {
        return Err(StoreBundleError::NamespaceMismatch {
            segment: meta.digest,
            found: desc.namespace,
            wanted: meta.namespace,
        });
    }
    if desc.count != meta.record_count {
        return Err(StoreBundleError::Malformed {
            what: "verified segment record count disagrees with bundle directory",
            at: u64::from(meta.index),
        });
    }
    let entry_bytes = u64::try_from(ENTRY).unwrap_or(u64::MAX);
    let footer_bytes = u64::try_from(FOOTER).unwrap_or(u64::MAX);
    let exact_raw_len = desc
        .index_at
        .checked_add(u64::from(desc.count).saturating_mul(entry_bytes))
        .and_then(|v| v.checked_add(footer_bytes))
        .ok_or(StoreBundleError::Malformed {
            what: "verified segment length overflow",
            at: u64::from(meta.index),
        })?;
    if exact_raw_len != meta.raw_len {
        return Err(StoreBundleError::Malformed {
            what: "verified segment raw_len disagrees with bundle directory",
            at: u64::from(meta.index),
        });
    }
    Ok(verified)
}

/// Owned stack-allocated copy of [`StoreBundleMeta`] (zero heap allocation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct OwnedExpectedMeta {
    namespace: Namespace,
    toolchain: FixedString<PART_MOST>,
    target: FixedString<PART_MOST>,
    cfg: FixedString<PART_MOST>,
}

impl OwnedExpectedMeta {
    fn from_meta(meta: StoreBundleMeta<'_>) -> Result<Self, StoreBundleError> {
        let _ = Toolchain::new(meta.toolchain)?;
        name::part("target", meta.target)?;
        name::part("cfg", meta.cfg)?;
        let mut toolchain = FixedString::new();
        toolchain
            .try_push_str(meta.toolchain)
            .map_err(|_| StoreBundleError::Malformed { what: "expected toolchain exceeds 64 bytes", at: 0 })?;
        let mut target = FixedString::new();
        target
            .try_push_str(meta.target)
            .map_err(|_| StoreBundleError::Malformed { what: "expected target exceeds 64 bytes", at: 0 })?;
        let mut cfg = FixedString::new();
        cfg.try_push_str(meta.cfg)
            .map_err(|_| StoreBundleError::Malformed { what: "expected cfg exceeds 64 bytes", at: 0 })?;
        Ok(Self { namespace: meta.namespace, toolchain, target, cfg })
    }

    fn as_meta(&self) -> StoreBundleMeta<'_> {
        StoreBundleMeta {
            namespace: self.namespace,
            toolchain: self.toolchain.as_str(),
            target: self.target.as_str(),
            cfg: self.cfg.as_str(),
        }
    }
}

/// Progress snapshot returned after each [`StreamBundleDecoder`] feed call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StreamProgress {
    pub bytes_fed: u64,
    pub total_wire_bytes: Option<u64>,
    pub header_ready: bool,
    pub directory_ready: bool,
    pub segments_decoded: u32,
    pub segment_count: Option<u32>,
    pub complete: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StreamState {
    Header,
    Directory,
    Segments { index: usize },
    Done,
}

/// Maximum plausible `BZS1` wire length for a segment with `raw_len` raw `BLPS` bytes: blocks a
/// malicious directory from claiming a tiny `raw_len` with a giant `wire_len` (worst-case raw
/// `BZS1` overhead for 0-byte payloads is `75 + 62*N` vs `176 + 48*N` in `BLPS`, strictly `< 2x + 1024`).
fn max_wire_for_raw(raw_len: u64) -> u64 {
    raw_len.saturating_mul(2).saturating_add(1024).min(WIRE_MOST)
}

/// Incremental sans-IO streaming decoder & verifier for `BZSB01` (`BZWC01`-backed) store bundles.
///
/// Decodes the 256-byte header and segment directory from the first ~4 KB immediately, enforces
/// [`StoreBundleExpect`] and [`StoreBundleLimits`] BEFORE allocating, hashes the entire stream
/// incrementally with BLAKE3 ([`BUNDLE_DIGEST_DOMAIN`]), and yields each verified `BZS1` segment
/// (or raw segment frame for multi-core parallel verification via [`verify_stream_segment`]) as
/// bytes arrive — without buffering an uncompressed tarball or full bundle on disk.
///
/// **Atomicity contract (Rule 74):** callers MUST NOT commit any delivered records into
/// `~/.blaze/store` until [`StreamBundleDecoder::finish`] returns `Ok(header)` (which proves
/// zero truncation and verifies the bundle-wide 32-byte BLAKE3 digest).
pub struct StreamBundleDecoder<A: Allocator + Copy> {
    alloc: A,
    limits: StoreBundleLimits,
    expected_digest: Option<ContentId>,
    expected_meta: Option<OwnedExpectedMeta>,
    state: StreamState,
    failed: bool,
    bytes_fed: u64,
    hdr_buf: [u8; BUNDLE_HEADER_LEN],
    hdr_len: usize,
    header: Option<StoreBundleHeader>,
    bundle_hasher: Hasher,
    dir_entry_buf: [u8; BUNDLE_DIR_ENTRY],
    dir_entry_len: usize,
    entries: Vec<StreamSegmentMeta, A>,
    raw_sum: u64,
    total_wire_bytes: Option<u64>,
    seg_buf: Vec<u8, A>,
    segments_decoded: u32,
}

impl<A: Allocator + Copy> StreamBundleDecoder<A> {
    /// Create a streaming `BZSB01` decoder bounded by `limits` (no expected digest/meta pin).
    pub fn new(limits: StoreBundleLimits, alloc: A) -> Self {
        Self {
            alloc,
            limits,
            expected_digest: None,
            expected_meta: None,
            state: StreamState::Header,
            failed: false,
            bytes_fed: 0,
            hdr_buf: [0u8; BUNDLE_HEADER_LEN],
            hdr_len: 0,
            header: None,
            bundle_hasher: Hasher::new(BUNDLE_DIGEST_DOMAIN),
            dir_entry_buf: [0u8; BUNDLE_DIR_ENTRY],
            dir_entry_len: 0,
            entries: Vec::new_in(alloc),
            raw_sum: 0,
            total_wire_bytes: None,
            seg_buf: Vec::new_in(alloc),
            segments_decoded: 0,
        }
    }

    /// Create a streaming `BZSB01` decoder enforcing optional authenticated [`StoreBundleExpect`]
    /// and [`StoreBundleLimits`] at byte 256 BEFORE allocating directory or segment buffers.
    pub fn new_checked(
        expected: Option<StoreBundleExpect<'_>>,
        limits: StoreBundleLimits,
        alloc: A,
    ) -> Result<Self, StoreBundleError> {
        let mut dec = Self::new(limits, alloc);
        if let Some(expect) = expected {
            dec.expected_digest = expect.digest;
            if let Some(meta) = expect.meta {
                dec.expected_meta = Some(OwnedExpectedMeta::from_meta(meta)?);
            }
        }
        Ok(dec)
    }

    /// Validated 256-byte bundle header, available as soon as the first 256 bytes have been fed.
    pub fn header(&self) -> Option<&StoreBundleHeader> {
        self.header.as_ref()
    }

    /// Validated segment directory, available once the header + directory (~first 4 KB) arrive.
    pub fn directory(&self) -> Option<&[StreamSegmentMeta]> {
        match self.state {
            StreamState::Segments { .. } | StreamState::Done => Some(self.entries.as_slice()),
            StreamState::Header | StreamState::Directory => None,
        }
    }

    /// Total wire bytes fed so far.
    pub fn bytes_fed(&self) -> u64 {
        self.bytes_fed
    }

    /// Exact total wire length of the bundle (header + directory + all wire segments), known once
    /// the segment directory finishes arriving.
    pub fn total_wire_bytes(&self) -> Option<u64> {
        self.total_wire_bytes
    }

    /// Number of segments decoded/emitted so far.
    pub fn segments_completed(&self) -> u32 {
        self.segments_decoded
    }

    /// Whether every declared wire byte has been fed (caller must still invoke [`Self::finish`]).
    pub fn is_complete(&self) -> bool {
        self.state == StreamState::Done && !self.failed
    }

    fn progress(&self) -> StreamProgress {
        StreamProgress {
            bytes_fed: self.bytes_fed,
            total_wire_bytes: self.total_wire_bytes,
            header_ready: self.header.is_some(),
            directory_ready: matches!(self.state, StreamState::Segments { .. } | StreamState::Done),
            segments_decoded: self.segments_decoded,
            segment_count: self.header.as_ref().map(|h| h.segment_count),
            complete: self.state == StreamState::Done,
        }
    }

    fn fail<T>(&mut self, err: StoreBundleError) -> Result<T, StoreBundleError> {
        self.failed = true;
        Err(err)
    }

    fn complete_header(&mut self) -> Result<(), StoreBundleError> {
        let header = inspect_store_bundle(&self.hdr_buf)?;
        let expect_meta = self.expected_meta.as_ref().map(OwnedExpectedMeta::as_meta);
        if self.expected_digest.is_some() || expect_meta.is_some() {
            check_expected(
                &header,
                Some(StoreBundleExpect { digest: self.expected_digest, meta: expect_meta }),
            )?;
        }
        check_limits(&header, self.limits)?;
        self.bundle_hasher.update(&self.hdr_buf[..224]);

        let seg_count = usize::try_from(header.segment_count).map_err(|_| StoreBundleError::TooLarge {
            what: "bundle segment count",
            len: u64::from(header.segment_count),
            most: u64::try_from(usize::MAX).unwrap_or(u64::MAX),
        })?;
        let dir_bytes = u64::from(header.segment_count)
            .checked_mul(BUNDLE_DIR_ENTRY as u64)
            .ok_or(StoreBundleError::Malformed { what: "bundle directory size overflow", at: 16 })?;
        let _dir_end = (BUNDLE_HEADER_LEN as u64)
            .checked_add(dir_bytes)
            .ok_or(StoreBundleError::Malformed { what: "bundle directory end overflow", at: 16 })?;

        if seg_count == 0 {
            if header.total_raw_bytes != 0 {
                return Err(StoreBundleError::Malformed {
                    what: "directory raw byte sum disagrees with header total_raw_bytes",
                    at: 24,
                });
            }
            self.total_wire_bytes = Some(BUNDLE_HEADER_LEN as u64);
            self.header = Some(header);
            self.state = StreamState::Done;
            return Ok(());
        }

        // Pre-allocate exact directory vec only AFTER `limits.max_segments` passed.
        self.entries.try_reserve(seg_count)?;
        self.header = Some(header);
        self.state = StreamState::Directory;
        Ok(())
    }

    fn complete_dir_entry(&mut self) -> Result<(), StoreBundleError> {
        let header = self.header.ok_or(StoreBundleError::Malformed {
            what: "missing header during directory decode",
            at: self.bytes_fed,
        })?;
        let idx = self.entries.len();
        let entry_off = (BUNDLE_HEADER_LEN as u64).saturating_add((idx as u64).saturating_mul(BUNDLE_DIR_ENTRY as u64));

        let mut dig = [0u8; 32];
        dig.copy_from_slice(&self.dir_entry_buf[0..32]);
        let digest = ContentId(dig);
        if segment_order_invalid(header.startup_segments, self.entries.as_slice().iter().map(|entry| entry.digest), digest) {
            return Err(StoreBundleError::Malformed {
                what: "invalid or duplicate bundle directory segment digest",
                at: entry_off,
            });
        }
        let raw_len = u64::from_le_bytes([
            self.dir_entry_buf[32],
            self.dir_entry_buf[33],
            self.dir_entry_buf[34],
            self.dir_entry_buf[35],
            self.dir_entry_buf[36],
            self.dir_entry_buf[37],
            self.dir_entry_buf[38],
            self.dir_entry_buf[39],
        ]);
        let wire_len = u64::from_le_bytes([
            self.dir_entry_buf[40],
            self.dir_entry_buf[41],
            self.dir_entry_buf[42],
            self.dir_entry_buf[43],
            self.dir_entry_buf[44],
            self.dir_entry_buf[45],
            self.dir_entry_buf[46],
            self.dir_entry_buf[47],
        ]);
        let record_count = u32::from_le_bytes([
            self.dir_entry_buf[48],
            self.dir_entry_buf[49],
            self.dir_entry_buf[50],
            self.dir_entry_buf[51],
        ]);
        if raw_len > SEGMENT_MOST {
            return Err(StoreBundleError::TooLarge { what: "segment raw length", len: raw_len, most: SEGMENT_MOST });
        }
        if wire_len < WIRE_MIN_LEN || wire_len > max_wire_for_raw(raw_len) {
            return Err(StoreBundleError::Malformed {
                what: "segment wire length out of bounds",
                at: entry_off.saturating_add(40),
            });
        }
        let _ = usize::try_from(wire_len).map_err(|_| StoreBundleError::TooLarge {
            what: "segment wire length",
            len: wire_len,
            most: u64::try_from(usize::MAX).unwrap_or(u64::MAX),
        })?;
        self.raw_sum = self.raw_sum.checked_add(raw_len).ok_or(StoreBundleError::TooLarge {
            what: "bundle raw byte sum",
            len: u64::MAX,
            most: header.total_raw_bytes,
        })?;
        if self.raw_sum > header.total_raw_bytes {
            return Err(StoreBundleError::Malformed {
                what: "directory raw byte sum exceeds header total_raw_bytes",
                at: 24,
            });
        }
        let index_u32 = u32::try_from(idx).map_err(|_| StoreBundleError::TooLarge {
            what: "bundle segment count",
            len: idx as u64,
            most: u64::from(u32::MAX),
        })?;
        self.entries
            .try_push(StreamSegmentMeta {
                index: index_u32,
                namespace: header.namespace,
                digest,
                raw_len,
                wire_len,
                record_count,
            })
            .map_err(|r| r.why)?;
        self.dir_entry_len = 0;

        if self.entries.len() == header.segment_count as usize {
            if self.raw_sum != header.total_raw_bytes {
                return Err(StoreBundleError::Malformed {
                    what: "directory raw byte sum disagrees with header total_raw_bytes",
                    at: 24,
                });
            }
            let dir_bytes = (self.entries.len() as u64).saturating_mul(BUNDLE_DIR_ENTRY as u64);
            let mut total_wire = (BUNDLE_HEADER_LEN as u64)
                .checked_add(dir_bytes)
                .ok_or(StoreBundleError::Malformed { what: "bundle wire size overflow", at: 16 })?;
            for entry in self.entries.as_slice() {
                total_wire = total_wire
                    .checked_add(entry.wire_len)
                    .ok_or(StoreBundleError::Malformed { what: "bundle wire size overflow", at: 40 })?;
            }
            self.total_wire_bytes = Some(total_wire);
            self.state = StreamState::Segments { index: 0 };
        }
        Ok(())
    }

    fn feed_driver<F>(
        &mut self,
        chunk: &[u8],
        mut on_complete: F,
    ) -> Result<StreamProgress, StoreBundleError>
    where
        F: FnMut(&mut Self, StreamSegmentMeta) -> Result<(), StoreBundleError>,
    {
        if self.failed {
            return Err(StoreBundleError::Malformed {
                what: "stream bundle decoder already failed",
                at: self.bytes_fed,
            });
        }
        let mut cursor = 0usize;
        while cursor < chunk.len() {
            match self.state {
                StreamState::Header => {
                    let need = BUNDLE_HEADER_LEN.saturating_sub(self.hdr_len);
                    let take = need.min(chunk.len().saturating_sub(cursor));
                    self.hdr_buf[self.hdr_len..self.hdr_len + take]
                        .copy_from_slice(&chunk[cursor..cursor + take]);
                    self.hdr_len += take;
                    cursor += take;
                    self.bytes_fed = self.bytes_fed.saturating_add(take as u64);
                    if self.hdr_len == BUNDLE_HEADER_LEN {
                        if let Err(err) = self.complete_header() {
                            return self.fail(err);
                        }
                    }
                }
                StreamState::Directory => {
                    let need = BUNDLE_DIR_ENTRY.saturating_sub(self.dir_entry_len);
                    let take = need.min(chunk.len().saturating_sub(cursor));
                    let slice = &chunk[cursor..cursor + take];
                    self.bundle_hasher.update(slice);
                    self.dir_entry_buf[self.dir_entry_len..self.dir_entry_len + take]
                        .copy_from_slice(slice);
                    self.dir_entry_len += take;
                    cursor += take;
                    self.bytes_fed = self.bytes_fed.saturating_add(take as u64);
                    if self.dir_entry_len == BUNDLE_DIR_ENTRY {
                        if let Err(err) = self.complete_dir_entry() {
                            return self.fail(err);
                        }
                    }
                }
                StreamState::Segments { index } => {
                    let meta = self.entries.as_slice()[index];
                    let target_len = meta.wire_len as usize;
                    let need = target_len.saturating_sub(self.seg_buf.len());
                    let take = need.min(chunk.len().saturating_sub(cursor));
                    let slice = &chunk[cursor..cursor + take];
                    self.bundle_hasher.update(slice);
                    if let Err(err) = self.seg_buf.try_extend_from_slice(slice) {
                        return self.fail(StoreBundleError::Alloc(err));
                    }
                    cursor += take;
                    self.bytes_fed = self.bytes_fed.saturating_add(take as u64);
                    if self.seg_buf.len() == target_len {
                        if let Err(err) = on_complete(self, meta) {
                            return self.fail(err);
                        }
                        self.segments_decoded = self.segments_decoded.saturating_add(1);
                        let next_index = index.saturating_add(1);
                        self.state = if next_index == self.entries.len() {
                            StreamState::Done
                        } else {
                            StreamState::Segments { index: next_index }
                        };
                    }
                }
                StreamState::Done => {
                    return self.fail(StoreBundleError::Malformed {
                        what: "trailing bytes after bundle wire segments",
                        at: self.bytes_fed,
                    });
                }
            }
        }
        Ok(self.progress())
    }

    /// Feed an arbitrary slice of arriving bytes, decoding and verifying each `BZS1` (`BZWC01`)
    /// segment as soon as its wire bytes finish arriving and invoking `on_segment` while reusing
    /// one segment buffer (zero full-bundle buffer in RAM).
    pub fn feed_with<F>(
        &mut self,
        chunk: &[u8],
        mut on_segment: F,
    ) -> Result<StreamProgress, StoreBundleError>
    where
        F: FnMut(&VerifiedWireSegment<'_, A>) -> Result<(), &'static str>,
    {
        self.feed_driver(chunk, |this, meta| {
            let verified = verify_stream_segment(this.seg_buf.as_slice(), meta, this.alloc)?;
            on_segment(&verified).map_err(StoreBundleError::Sink)?;
            drop(verified);
            this.seg_buf.clear();
            Ok(())
        })
    }

    /// Feed an arbitrary slice of arriving bytes and hand off each completed raw `BZS1` wire
    /// segment (`(StreamSegmentMeta, Vec<u8, A>)`) to `on_raw` in O(1) without copying, so callers
    /// can overlap network reception with multi-core parallel [`verify_stream_segment`] decoding.
    pub fn feed_raw_segments<F>(
        &mut self,
        chunk: &[u8],
        mut on_raw: F,
    ) -> Result<StreamProgress, StoreBundleError>
    where
        F: FnMut(StreamSegmentMeta, Vec<u8, A>) -> Result<(), &'static str>,
    {
        self.feed_driver(chunk, |this, meta| {
            let raw_wire = core::mem::replace(&mut this.seg_buf, Vec::new_in(this.alloc));
            on_raw(meta, raw_wire).map_err(StoreBundleError::Sink)
        })
    }

    /// Finalize the stream: refuses any truncated bundle and verifies the bundle-wide 32-byte
    /// BLAKE3 integrity digest ([`BUNDLE_DIGEST_DOMAIN`]) over all header, directory, and wire
    /// segment bytes.
    pub fn finish(self) -> Result<StoreBundleHeader, StoreBundleError> {
        if self.failed {
            return Err(StoreBundleError::Malformed {
                what: "stream bundle decoder already failed",
                at: self.bytes_fed,
            });
        }
        match self.state {
            StreamState::Header => {
                return Err(StoreBundleError::Malformed {
                    what: "store bundle shorter than 256-byte BZSB01 header",
                    at: self.bytes_fed,
                });
            }
            StreamState::Directory => {
                return Err(StoreBundleError::Malformed {
                    what: "bundle truncated inside segment directory",
                    at: self.bytes_fed,
                });
            }
            StreamState::Segments { .. } => {
                return Err(StoreBundleError::Malformed {
                    what: "bundle truncated inside wire segment payload",
                    at: self.bytes_fed,
                });
            }
            StreamState::Done => {}
        }
        let header = self.header.ok_or(StoreBundleError::Malformed {
            what: "missing validated bundle header at finish",
            at: self.bytes_fed,
        })?;
        let computed = self.bundle_hasher.finish();
        if computed != header.digest {
            return Err(StoreBundleError::DigestMismatch { claimed: header.digest, computed });
        }
        Ok(header)
    }
}

/// Unpack and verify a `BZSB01` store bundle atomically (verify-once semantics):
///
/// 1. Enforces `limits.max_segments` and `limits.max_total_raw_bytes` BEFORE allocating.
/// 2. Verifies the bundle-wide 32-byte BLAKE3 digest ONCE.
/// 3. Validates every directory entry (strict ascending digest order, exact byte offsets, zero
///    trailing bytes).
/// 4. Decodes and verifies EVERY `BZS1`/`BZWC01` wire segment via [`decode_wire_segment_verified`]
///    and checks its `(digest, namespace, count)` against the directory BEFORE invoking
///    `on_segment` on any segment (all-or-nothing atomicity).
pub fn unpack_store_bundle<'b, A: Allocator + Copy, F>(
    bundle: &'b [u8],
    limits: StoreBundleLimits,
    alloc: A,
    on_segment: F,
) -> Result<StoreBundleHeader, StoreBundleError>
where
    F: FnMut(&VerifiedWireSegment<'b, A>) -> Result<(), &'static str>,
{
    unpack_store_bundle_checked(bundle, None, limits, alloc, on_segment)
}

/// [`unpack_store_bundle`] with optional authenticated expectations ([`StoreBundleExpect`]:
/// expected bundle BLAKE3 digest and/or `(namespace, toolchain, target, cfg)` coordinates),
/// enforced BEFORE allocating or unpacking any segments.
pub fn unpack_store_bundle_checked<'b, A: Allocator + Copy, F>(
    bundle: &'b [u8],
    expected: Option<StoreBundleExpect<'_>>,
    limits: StoreBundleLimits,
    alloc: A,
    mut on_segment: F,
) -> Result<StoreBundleHeader, StoreBundleError>
where
    F: FnMut(&VerifiedWireSegment<'b, A>) -> Result<(), &'static str>,
{
    let header = inspect_store_bundle(bundle)?;
    check_expected(&header, expected)?;
    check_limits(&header, limits)?;

    // Verify bundle-wide BLAKE3 integrity digest ONCE before touching payloads.
    let computed = compute_bundle_digest(&bundle[..224], &bundle[BUNDLE_HEADER_LEN..]);
    if computed != header.digest {
        return Err(StoreBundleError::DigestMismatch { claimed: header.digest, computed });
    }

    let seg_count = usize::try_from(header.segment_count).map_err(|_| StoreBundleError::TooLarge {
        what: "bundle segment count",
        len: u64::from(header.segment_count),
        most: u64::try_from(usize::MAX).unwrap_or(u64::MAX),
    })?;
    let dir_bytes = seg_count.checked_mul(BUNDLE_DIR_ENTRY).ok_or(StoreBundleError::Malformed {
        what: "bundle directory size overflow",
        at: 16,
    })?;
    let dir_end = BUNDLE_HEADER_LEN.checked_add(dir_bytes).ok_or(StoreBundleError::Malformed {
        what: "bundle directory end overflow",
        at: 16,
    })?;
    if dir_end > bundle.len() {
        return Err(StoreBundleError::Malformed {
            what: "bundle truncated inside segment directory",
            at: BUNDLE_HEADER_LEN as u64,
        });
    }

    let mut entries: Vec<DirEntry, A> = Vec::try_with_capacity_in(seg_count, alloc)?;
    let mut wire_cursor = dir_end;
    let mut raw_sum: u64 = 0;

    for i in 0..seg_count {
        let off = BUNDLE_HEADER_LEN + i * BUNDLE_DIR_ENTRY;
        let mut dig = [0u8; 32];
        dig.copy_from_slice(&bundle[off..off + 32]);
        let digest = ContentId(dig);
        if segment_order_invalid(header.startup_segments, entries.as_slice().iter().map(|entry| entry.digest), digest) {
            return Err(StoreBundleError::Malformed {
                what: "invalid or duplicate bundle directory segment digest",
                at: off as u64,
            });
        }
        let raw_len = u64::from_le_bytes([
            bundle[off + 32],
            bundle[off + 33],
            bundle[off + 34],
            bundle[off + 35],
            bundle[off + 36],
            bundle[off + 37],
            bundle[off + 38],
            bundle[off + 39],
        ]);
        let wire_len = u64::from_le_bytes([
            bundle[off + 40],
            bundle[off + 41],
            bundle[off + 42],
            bundle[off + 43],
            bundle[off + 44],
            bundle[off + 45],
            bundle[off + 46],
            bundle[off + 47],
        ]);
        let record_count = u32::from_le_bytes([bundle[off + 48], bundle[off + 49], bundle[off + 50], bundle[off + 51]]);
        if raw_len > SEGMENT_MOST {
            return Err(StoreBundleError::TooLarge { what: "segment raw length", len: raw_len, most: SEGMENT_MOST });
        }
        if wire_len < WIRE_MIN_LEN || wire_len > WIRE_MOST {
            return Err(StoreBundleError::Malformed { what: "segment wire length out of bounds", at: (off + 40) as u64 });
        }
        raw_sum = raw_sum.checked_add(raw_len).ok_or(StoreBundleError::TooLarge {
            what: "bundle raw byte sum",
            len: u64::MAX,
            most: header.total_raw_bytes,
        })?;
        let wire_len_usize = usize::try_from(wire_len).map_err(|_| StoreBundleError::TooLarge {
            what: "segment wire length",
            len: wire_len,
            most: u64::try_from(usize::MAX).unwrap_or(u64::MAX),
        })?;
        let wire_end = wire_cursor.checked_add(wire_len_usize).ok_or(StoreBundleError::Malformed {
            what: "segment wire end overflow",
            at: (off + 40) as u64,
        })?;
        if wire_end > bundle.len() {
            return Err(StoreBundleError::Malformed {
                what: "bundle truncated inside wire segment payload",
                at: wire_cursor as u64,
            });
        }
        entries
            .try_push(DirEntry { digest, raw_len, wire_len, record_count, wire_start: wire_cursor })
            .map_err(|r| r.why)?;
        wire_cursor = wire_end;
    }

    if raw_sum != header.total_raw_bytes {
        return Err(StoreBundleError::Malformed {
            what: "directory raw byte sum disagrees with header total_raw_bytes",
            at: 24,
        });
    }
    if wire_cursor != bundle.len() {
        return Err(StoreBundleError::Malformed {
            what: "trailing bytes after bundle wire segments",
            at: wire_cursor as u64,
        });
    }

    // Verify ALL segments BEFORE handing any verified segment to `on_segment` (strict atomicity).
    let mut verified_all: Vec<VerifiedWireSegment<'b, A>, A> = Vec::try_with_capacity_in(seg_count, alloc)?;
    for (idx, entry) in entries.as_slice().iter().enumerate() {
        let wire_slice = &bundle[entry.wire_start..entry.wire_start + entry.wire_len as usize];
        let meta = StreamSegmentMeta {
            index: idx as u32,
            namespace: header.namespace,
            digest: entry.digest,
            raw_len: entry.raw_len,
            wire_len: entry.wire_len,
            record_count: entry.record_count,
        };
        let verified = verify_stream_segment(wire_slice, meta, alloc)?;
        verified_all.try_push(verified).map_err(|r| r.why)?;
    }

    for verified in verified_all.as_slice() {
        on_segment(verified).map_err(StoreBundleError::Sink)?;
    }

    Ok(header)
}

#[cfg(test)]
mod tests {
    use blaze_cas::plain::{Namespace, check_segment, seal_segment};
    use blaze_ids::ContentId;
    use blaze_keyed::exec::RecordRef;
    use blaze_keyed::kind::{CodeRecord, Kind as _, SpanTable, Tag};
    use blaze_own::Vec as OwnVec;

    use super::*;

    fn make_segment<A: Allocator + Copy>(records: &[(Tag, &[u8])], alloc: A) -> OwnVec<u8, A> {
        let mut refs: OwnVec<(RecordRef, &[u8]), A> = OwnVec::with_capacity_in(records.len(), alloc);
        for (i, &(tag, payload)) in records.iter().enumerate() {
            let mut seed = [0u8; 10];
            seed[0..8].copy_from_slice(&(i as u64).to_le_bytes());
            seed[8..10].copy_from_slice(&tag.0.to_le_bytes());
            let key = ContentId::of("store bundle test key", &seed);
            refs.push((RecordRef { key, tag }, payload));
        }
        let mut raw = std::vec::Vec::new_in(alloc);
        seal_segment(Namespace::PUBLIC, refs.as_slice(), &mut raw).expect("seal segment");
        let mut out = OwnVec::with_capacity_in(raw.len(), alloc);
        out.extend_from_slice(&raw);
        out
    }

    #[test]
    fn pack_and_unpack_sysroot_bundle_round_trips_and_compresses_under_half() {
        let alloc = blaze_own::testing::heap().alloc();

        // Segment 1: monotonic spans + repetitive sysroot items.
        let mut spans = OwnVec::with_capacity_in(2048, alloc);
        for i in 0..512u32 {
            spans.extend_from_slice(&(100 + i * 8).to_le_bytes());
        }
        let mut code = OwnVec::with_capacity_in(2048, alloc);
        for i in 0..128usize {
            let pc = i * 4;
            let rel = ((0x2000_isize - (pc + 1) as isize) as i32 as u32) & 0x03FF_FFFF;
            code.extend_from_slice(&0xA9BF_7BFD_u32.to_le_bytes());
            code.extend_from_slice(&(0x9400_0000_u32 | rel).to_le_bytes());
            code.extend_from_slice(&0xA8C1_7BFD_u32.to_le_bytes());
            code.extend_from_slice(&0xD65F_03C0_u32.to_le_bytes());
        }
        let seg1 = make_segment(
            &[
                (SpanTable::TAG, spans.as_slice()),
                (CodeRecord::TAG, code.as_slice()),
            ],
            alloc,
        );
        let seg2 = make_segment(
            &[(Tag(3), b"pub mod core { pub fn sysroot_item_alpha() {} }\npub mod core { pub fn sysroot_item_alpha() {} }\npub mod core { pub fn sysroot_item_alpha() {} }\n")],
            alloc,
        );

        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-09",
            target: "aarch64-apple-darwin",
            cfg: "release",
        };
        let mut bundle = OwnVec::new_in(alloc);
        let summary = pack_store_bundle(meta, &[seg2.as_slice(), seg1.as_slice(), seg1.as_slice()], &mut bundle, alloc)
            .expect("pack_store_bundle");
        assert_eq!(summary.segment_count, 2, "duplicate segments must be deduplicated");
        assert_eq!(summary.total_raw_bytes, (seg1.len() + seg2.len()) as u64);
        assert!(
            summary.bundle_bytes * 2 < summary.total_raw_bytes as usize,
            "sysroot bundle must compress < 0.5x: bundle={} raw={}",
            summary.bundle_bytes,
            summary.total_raw_bytes
        );

        // Deterministic regardless of input segment order.
        let mut bundle_rev = OwnVec::new_in(alloc);
        pack_store_bundle(meta, &[seg1.as_slice(), seg2.as_slice()], &mut bundle_rev, alloc)
            .expect("deterministic pack");
        assert_eq!(bundle.as_slice(), bundle_rev.as_slice());

        let mut unpacked_records = 0usize;
        let mut unpacked_segments = 0u32;
        let hdr = unpack_store_bundle(bundle.as_slice(), StoreBundleLimits::DEFAULT, alloc, |verified| {
            unpacked_segments += 1;
            for (_, _, _) in verified.iter() {
                unpacked_records += 1;
            }
            Ok(())
        })
        .expect("unpack_store_bundle");
        assert_eq!(hdr.segment_count, 2);
        assert_eq!(hdr.toolchain.as_str(), "nightly-2026-12-09");
        assert_eq!(hdr.target.as_str(), "aarch64-apple-darwin");
        assert_eq!(hdr.cfg.as_str(), "release");
        assert_eq!(unpacked_segments, 2);
        assert_eq!(unpacked_records, 3);
        let _ = check_segment(seg1.as_slice()).expect("seg1 valid");
    }

    #[test]
    fn previous_bundle_magic_and_version_are_refused() {
        let alloc = blaze_own::testing::heap().alloc();
        let seg = make_segment(&[(Tag(1), b"hello bundle")], alloc);
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-09",
            target: "aarch64-apple-darwin",
            cfg: "dev",
        };
        let mut bundle = OwnVec::new_in(alloc);
        pack_store_bundle(meta, &[seg.as_slice()], &mut bundle, alloc).expect("pack");

        let mut bad_magic = OwnVec::with_capacity_in(bundle.len(), alloc);
        bad_magic.extend_from_slice(bundle.as_slice());
        bad_magic.as_mut_slice()[0..6].copy_from_slice(b"BZSB00");
        assert!(matches!(
            unpack_store_bundle(bad_magic.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| Ok(())),
            Err(StoreBundleError::BadMagic { found: [b'B', b'Z', b'S', b'B', b'0', b'0'] })
        ));

        let mut bad_ver = OwnVec::with_capacity_in(bundle.len(), alloc);
        bad_ver.extend_from_slice(bundle.as_slice());
        bad_ver.as_mut_slice()[6..8].copy_from_slice(&0u16.to_le_bytes());
        assert!(matches!(
            unpack_store_bundle(bad_ver.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| Ok(())),
            Err(StoreBundleError::UnsupportedVersion { found: 0, wanted: BUNDLE_VERSION })
        ));
    }

    #[test]
    fn bundle_enforces_limits_and_atomicity_on_corruption() {
        let alloc = blaze_own::testing::heap().alloc();
        let seg1 = make_segment(&[(Tag(1), b"segment one payload segment one payload")], alloc);
        let seg2 = make_segment(&[(Tag(2), b"segment two payload segment two payload")], alloc);
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-09",
            target: "aarch64-apple-darwin",
            cfg: "dev",
        };
        let mut bundle = OwnVec::new_in(alloc);
        let summary = pack_store_bundle(meta, &[seg1.as_slice(), seg2.as_slice()], &mut bundle, alloc).expect("pack");

        // Size limit enforced BEFORE allocation.
        let tight = StoreBundleLimits { max_segments: 2, max_total_raw_bytes: summary.total_raw_bytes - 1 };
        assert!(matches!(
            unpack_store_bundle(bundle.as_slice(), tight, alloc, |_| Ok(())),
            Err(StoreBundleError::TooLarge { what: "bundle total raw bytes", .. })
        ));

        // Segment count limit enforced BEFORE allocation.
        let tight_segs = StoreBundleLimits { max_segments: 1, max_total_raw_bytes: summary.total_raw_bytes };
        assert!(matches!(
            unpack_store_bundle(bundle.as_slice(), tight_segs, alloc, |_| Ok(())),
            Err(StoreBundleError::TooLarge { what: "bundle segment count", .. })
        ));

        // Corrupt a byte inside the second segment, AND even if the bundle digest were recomputed,
        // atomic verification MUST refuse before delivering even the first segment!
        let mut forged = OwnVec::with_capacity_in(bundle.len(), alloc);
        forged.extend_from_slice(bundle.as_slice());
        let last = forged.len() - 1;
        forged.as_mut_slice()[last] ^= 0x01;
        // 1) Without recomputing bundle digest: caught by bundle BLAKE3 digest.
        let mut callbacks = 0usize;
        assert!(matches!(
            unpack_store_bundle(forged.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| {
                callbacks += 1;
                Ok(())
            }),
            Err(StoreBundleError::DigestMismatch { .. })
        ));
        assert_eq!(callbacks, 0);

        // 2) With recomputed bundle digest (simulating malicious bundle whose inner segment is forged):
        // caught by segment-level `decode_wire_segment_verified`, STILL delivering 0 segments!
        let forged_digest = compute_bundle_digest(&forged.as_slice()[..224], &forged.as_slice()[BUNDLE_HEADER_LEN..]);
        forged.as_mut_slice()[224..256].copy_from_slice(&forged_digest.0);
        assert!(unpack_store_bundle(forged.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| {
            callbacks += 1;
            Ok(())
        })
        .is_err());
        assert_eq!(callbacks, 0, "atomic unpack must deliver zero segments if any segment fails verification");

        // 3) Authenticated expected digest and expected coordinates are enforced BEFORE unpacking.
        let wrong_digest = ContentId::of("wrong bundle digest", b"nope");
        assert!(matches!(
            unpack_store_bundle_checked(
                bundle.as_slice(),
                Some(StoreBundleExpect { digest: Some(wrong_digest), meta: Some(meta) }),
                StoreBundleLimits::DEFAULT,
                alloc,
                |_| {
                    callbacks += 1;
                    Ok(())
                }
            ),
            Err(StoreBundleError::DigestMismatch { .. })
        ));
        let wrong_meta = StoreBundleMeta { target: "x86_64-unknown-linux-gnu", ..meta };
        assert!(matches!(
            unpack_store_bundle_checked(
                bundle.as_slice(),
                Some(StoreBundleExpect { digest: Some(summary.digest), meta: Some(wrong_meta) }),
                StoreBundleLimits::DEFAULT,
                alloc,
                |_| {
                    callbacks += 1;
                    Ok(())
                }
            ),
            Err(StoreBundleError::UnexpectedMeta { what: "target" })
        ));
        assert_eq!(callbacks, 0);
    }

    #[test]
    fn stream_decoder_tiny_chunks_matches_oneshot_unpack_bit_identically() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut spans = OwnVec::with_capacity_in(1024, alloc);
        for i in 0..256u32 {
            spans.extend_from_slice(&(400 + i * 12).to_le_bytes());
        }
        let seg1 = make_segment(
            &[
                (SpanTable::TAG, spans.as_slice()),
                (CodeRecord::TAG, b"\xfd\x7b\xbf\xa9\xc0\x03\x5f\xd6\xfd\x7b\xbf\xa9\xc0\x03\x5f\xd6"),
            ],
            alloc,
        );
        let seg2 = make_segment(
            &[
                (Tag(3), b"pub mod std { pub fn println() {} }\npub mod std { pub fn println() {} }\n"),
                (Tag(7), b"bstd::mem::Alloc streaming sysroot record payload"),
            ],
            alloc,
        );
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
            target: "aarch64-apple-darwin",
            cfg: "release",
        };
        let mut bundle = OwnVec::new_in(alloc);
        let summary = pack_store_bundle(meta, &[seg1.as_slice(), seg2.as_slice()], &mut bundle, alloc)
            .expect("pack_store_bundle");

        // Reference one-shot decode.
        let mut expected_records: std::vec::Vec<(ContentId, Tag, std::vec::Vec<u8>)> = std::vec::Vec::new();
        let expect = StoreBundleExpect { digest: Some(summary.digest), meta: Some(meta) };
        let oneshot_hdr = unpack_store_bundle_checked(
            bundle.as_slice(),
            Some(expect),
            StoreBundleLimits::DEFAULT,
            alloc,
            |verified| {
                for (k, t, p) in verified.iter() {
                    expected_records.push((k, t, p.to_vec()));
                }
                Ok(())
            },
        )
        .expect("oneshot unpack");

        // Feed in 17-byte, 4096-byte, and 1-byte chunks: bit-identical records + early header/dir.
        for chunk_size in [17usize, 4096usize, 1usize] {
            let mut dec = StreamBundleDecoder::new_checked(Some(expect), StoreBundleLimits::DEFAULT, alloc)
                .expect("new_checked");
            let mut got_records: std::vec::Vec<(ContentId, Tag, std::vec::Vec<u8>)> = std::vec::Vec::new();
            let mut saw_early_header = false;
            let mut saw_early_dir = false;
            for piece in bundle.as_slice().chunks(chunk_size) {
                let progress = dec
                    .feed_with(piece, |verified| {
                        for (k, t, p) in verified.iter() {
                            got_records.push((k, t, p.to_vec()));
                        }
                        Ok(())
                    })
                    .expect("feed_with");
                if progress.bytes_fed >= BUNDLE_HEADER_LEN as u64 {
                    assert!(progress.header_ready);
                    saw_early_header = true;
                }
                if progress.bytes_fed >= (BUNDLE_HEADER_LEN + 2 * BUNDLE_DIR_ENTRY) as u64 {
                    assert!(progress.directory_ready);
                    assert_eq!(progress.total_wire_bytes, Some(bundle.len() as u64));
                    saw_early_dir = true;
                }
            }
            assert!(saw_early_header && saw_early_dir);
            assert!(dec.is_complete());
            let stream_hdr = dec.finish().expect("finish");
            assert_eq!(stream_hdr, oneshot_hdr);
            assert_eq!(got_records, expected_records, "chunk_size={chunk_size}");
        }

        // Parallel handoff path (`feed_raw_segments` + `verify_stream_segment`).
        let mut raw_dec = StreamBundleDecoder::new_checked(Some(expect), StoreBundleLimits::DEFAULT, alloc)
            .expect("new_checked raw");
        let mut raw_frames: std::vec::Vec<(StreamSegmentMeta, OwnVec<u8, _>)> = std::vec::Vec::new();
        for piece in bundle.as_slice().chunks(17) {
            raw_dec
                .feed_raw_segments(piece, |seg_meta, wire| {
                    raw_frames.push((seg_meta, wire));
                    Ok(())
                })
                .expect("feed_raw_segments");
        }
        let raw_hdr = raw_dec.finish().expect("finish raw");
        assert_eq!(raw_hdr, oneshot_hdr);
        assert_eq!(raw_frames.len(), 2);
        let mut par_records: std::vec::Vec<(ContentId, Tag, std::vec::Vec<u8>)> = std::vec::Vec::new();
        for (seg_meta, wire) in &raw_frames {
            let verified = verify_stream_segment(wire.as_slice(), *seg_meta, alloc).expect("verify_stream_segment");
            for (k, t, p) in verified.iter() {
                par_records.push((k, t, p.to_vec()));
            }
        }
        assert_eq!(par_records, expected_records);
    }

    #[test]
    fn stream_decoder_rejects_oversized_header_tampered_chunk_truncation_and_trailing_bytes() {
        let alloc = blaze_own::testing::heap().alloc();
        let seg1 = make_segment(&[(Tag(1), b"sysroot core chunk one")], alloc);
        let seg2 = make_segment(&[(Tag(2), b"sysroot bstd chunk two")], alloc);
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-09",
            target: "aarch64-apple-darwin",
            cfg: "release",
        };
        let mut bundle = OwnVec::new_in(alloc);
        let summary = pack_store_bundle(meta, &[seg1.as_slice(), seg2.as_slice()], &mut bundle, alloc)
            .expect("pack");

        // 1. Oversized header rejected at byte 256 BEFORE reading directory or allocating!
        let header_only = &bundle.as_slice()[..BUNDLE_HEADER_LEN];
        let tight_segs = StoreBundleLimits { max_segments: 1, max_total_raw_bytes: summary.total_raw_bytes };
        let mut dec = StreamBundleDecoder::new(tight_segs, alloc);
        assert!(matches!(
            dec.feed_with(header_only, |_| Ok(())),
            Err(StoreBundleError::TooLarge { what: "bundle segment count", .. })
        ));
        let tight_bytes = StoreBundleLimits { max_segments: 2, max_total_raw_bytes: summary.total_raw_bytes - 1 };
        let mut dec = StreamBundleDecoder::new(tight_bytes, alloc);
        assert!(matches!(
            dec.feed_with(header_only, |_| Ok(())),
            Err(StoreBundleError::TooLarge { what: "bundle total raw bytes", .. })
        ));

        // 2. Wrong expected digest/target rejected immediately at byte 256.
        let wrong_target = StoreBundleMeta { target: "x86_64-unknown-linux-gnu", ..meta };
        let mut dec = StreamBundleDecoder::new_checked(
            Some(StoreBundleExpect { digest: Some(summary.digest), meta: Some(wrong_target) }),
            StoreBundleLimits::DEFAULT,
            alloc,
        )
        .expect("new_checked");
        assert!(matches!(
            dec.feed_with(header_only, |_| Ok(())),
            Err(StoreBundleError::UnexpectedMeta { what: "target" })
        ));

        // 3. Tampered byte in segment 2 rejected during streaming decode!
        let mut tampered = OwnVec::with_capacity_in(bundle.len(), alloc);
        tampered.extend_from_slice(bundle.as_slice());
        let last = tampered.len() - 1;
        tampered.as_mut_slice()[last] ^= 0x04;
        let mut dec = StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, alloc);
        let mut feed_err = None;
        for piece in tampered.as_slice().chunks(17) {
            if let Err(err) = dec.feed_with(piece, |_| Ok(())) {
                feed_err = Some(err);
                break;
            }
        }
        assert!(feed_err.is_some(), "tampered wire chunk must fail streaming decode");

        // 4. Truncated stream fails cleanly on finish().
        let mut dec = StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, alloc);
        let _ = dec.feed_with(&bundle.as_slice()[..bundle.len() - 5], |_| Ok(()));
        assert!(matches!(dec.finish(), Err(StoreBundleError::Malformed { .. })));

        // 5. Trailing byte past the final segment fails immediately during feed().
        let mut with_trailing = OwnVec::with_capacity_in(bundle.len() + 1, alloc);
        with_trailing.extend_from_slice(bundle.as_slice());
        with_trailing.push(0xAA);
        let mut dec = StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, alloc);
        assert!(matches!(
            dec.feed_with(with_trailing.as_slice(), |_| Ok(())),
            Err(StoreBundleError::Malformed { what: "trailing bytes after bundle wire segments", .. })
        ));

        // 6. Empty 0-segment bundle round-trips cleanly.
        let mut empty_bundle = OwnVec::new_in(alloc);
        let empty_sum = pack_store_bundle(meta, &[], &mut empty_bundle, alloc).expect("pack empty");
        let mut dec = StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, alloc);
        dec.feed_with(empty_bundle.as_slice(), |_| Ok(())).expect("feed empty");
        let empty_hdr = dec.finish().expect("finish empty");
        assert_eq!(empty_hdr.segment_count, 0);
        assert_eq!(empty_hdr.digest, empty_sum.digest);
    }

    fn make_multi_segment_bundle<A: Allocator + Copy>(
        count: usize,
        alloc: A,
    ) -> (StoreBundleMeta<'static>, StoreBundleSummary, OwnVec<u8, A>) {
        let mut segs: std::vec::Vec<OwnVec<u8, A>> = std::vec::Vec::with_capacity(count);
        for i in 0..count {
            let mut spans = OwnVec::with_capacity_in(512, alloc);
            for j in 0..128u32 {
                spans.extend_from_slice(&((i as u32) * 10_000 + j * 8).to_le_bytes());
            }
            let mut body = OwnVec::with_capacity_in(512, alloc);
            for _ in 0..16 {
                body.extend_from_slice(b"pub mod sysroot_seg_");
                body.extend_from_slice(&(i as u32).to_le_bytes());
                body.extend_from_slice(b" { pub fn item() {} }\n");
            }
            segs.push(make_segment(&[(SpanTable::TAG, spans.as_slice()), (Tag(3), body.as_slice())], alloc));
        }
        let refs: std::vec::Vec<&[u8]> = segs.iter().map(|s| s.as_slice()).collect();
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-11",
            target: "aarch64-apple-darwin",
            cfg: "release",
        };
        let mut bundle = OwnVec::new_in(alloc);
        let summary = pack_store_bundle(meta, &refs, &mut bundle, alloc).expect("pack multi-segment bundle");
        (meta, summary, bundle)
    }

    #[test]
    fn range_prefix_parse_and_plan_skips_80_percent_cached_segments() {
        let alloc = blaze_own::testing::heap().alloc();
        let (meta, summary, bundle) = make_multi_segment_bundle(10, alloc);
        assert_eq!(summary.segment_count, 10);

        let exact_prefix_len = BUNDLE_HEADER_LEN + 10 * BUNDLE_DIR_ENTRY;
        // 1) Parse strictly from the exact leading header + directory bytes (no payload downloaded).
        let prefix = parse_bundle_prefix(
            &bundle.as_slice()[..exact_prefix_len],
            StoreBundleLimits::DEFAULT,
            alloc,
        )
        .expect("parse_bundle_prefix exact");
        assert_eq!(prefix.header.segment_count, 10);
        assert_eq!(prefix.header.digest, summary.digest);
        assert_eq!(prefix.dir_end, exact_prefix_len as u64);
        assert_eq!(prefix.total_wire_bytes, bundle.len() as u64);
        assert_eq!(prefix.entries.len(), 10);
        assert_eq!(bundle_prefix_len(&prefix.header).expect("prefix len"), exact_prefix_len as u64);

        // 2) Prefix buffer larger than `dir_end` (e.g. initial 64 KiB HTTP Range probe) also parses cleanly.
        let oversized_prefix_len = (exact_prefix_len + 128).min(bundle.len());
        let prefix_with_tail = parse_bundle_prefix_checked(
            &bundle.as_slice()[..oversized_prefix_len],
            Some(StoreBundleExpect { digest: Some(summary.digest), meta: Some(meta) }),
            StoreBundleLimits::DEFAULT,
            alloc,
        )
        .expect("parse_bundle_prefix_checked with trailing bytes");
        assert_eq!(prefix_with_tail.entries.as_slice(), prefix.entries.as_slice());

        // 3) Truncated prefix (< dir_end) is refused before allocating.
        assert!(matches!(
            parse_bundle_prefix(
                &bundle.as_slice()[..exact_prefix_len - 1],
                StoreBundleLimits::DEFAULT,
                alloc
            ),
            Err(StoreBundleError::Malformed { what: "bundle prefix truncated inside segment directory", .. })
        ));

        // 4) 80% of segments already cached locally (only indices 2 and 7 missing):
        //    proves missing_bytes << total_bytes and range decode matches one-shot unpack!
        let missing_a = prefix.entries.as_slice()[2].digest;
        let missing_b = prefix.entries.as_slice()[7].digest;
        let plan = plan_missing_segment_ranges(
            prefix.entries.as_slice(),
            |digest| *digest != missing_a && *digest != missing_b,
            0,
            alloc,
        )
        .expect("plan_missing_segment_ranges 80% cached");
        assert_eq!(plan.cached_segments, 8);
        assert_eq!(plan.missing_segments, 2);
        assert_eq!(plan.ranges.len(), 2);
        assert!(
            plan.range_fetch_bytes * 3 < plan.total_segment_wire_bytes,
            "80% cached must fetch << total wire bytes: fetch={} total={}",
            plan.range_fetch_bytes,
            plan.total_segment_wire_bytes
        );
        assert_eq!(
            plan.bytes_saved_via_range,
            plan.total_segment_wire_bytes - plan.range_fetch_bytes
        );

        // Decode the two range-fetched slices and verify exact match with full unpack.
        let mut range_records: std::vec::Vec<(ContentId, Tag, std::vec::Vec<u8>)> = std::vec::Vec::new();
        for range in plan.ranges.as_slice() {
            let fetched = &bundle.as_slice()[range.start_offset as usize..range.end_offset as usize];
            for &seg_idx in range.segment_indices.as_slice() {
                let entry = prefix.entries.as_slice()[seg_idx];
                let rel_start = (entry.wire_offset - range.start_offset) as usize;
                let rel_end = rel_start + entry.wire_len as usize;
                let verified = verify_and_decode_range_segment(
                    entry,
                    &fetched[rel_start..rel_end],
                    StoreBundleLimits::DEFAULT,
                    alloc,
                )
                .expect("verify_and_decode_range_segment");
                for (k, t, p) in verified.iter() {
                    range_records.push((k, t, p.to_vec()));
                }
            }
        }
        let mut expected_records: std::vec::Vec<(ContentId, Tag, std::vec::Vec<u8>)> = std::vec::Vec::new();
        unpack_store_bundle(bundle.as_slice(), StoreBundleLimits::DEFAULT, alloc, |verified| {
            if verified.described().digest == missing_a || verified.described().digest == missing_b {
                for (k, t, p) in verified.iter() {
                    expected_records.push((k, t, p.to_vec()));
                }
            }
            Ok(())
        })
        .expect("oneshot unpack");
        assert_eq!(range_records, expected_records);

        // 5) 100% cached locally -> 0 ranges, 0 bytes downloaded!
        let up_to_date = plan_missing_segment_ranges(prefix.entries.as_slice(), |_| true, 65_536, alloc)
            .expect("100% cached plan");
        assert!(up_to_date.ranges.is_empty());
        assert_eq!(up_to_date.cached_segments, 10);
        assert_eq!(up_to_date.missing_segments, 0);
        assert_eq!(up_to_date.range_fetch_bytes, 0);
        assert_eq!(up_to_date.bytes_saved_via_range, up_to_date.total_segment_wire_bytes);
    }

    #[test]
    fn range_plan_coalesces_adjacent_and_small_gap_segments() {
        let alloc = blaze_own::testing::heap().alloc();
        let (_meta, _summary, bundle) = make_multi_segment_bundle(8, alloc);
        let prefix = parse_bundle_prefix(bundle.as_slice(), StoreBundleLimits::DEFAULT, alloc)
            .expect("parse_bundle_prefix");
        let entries = prefix.entries.as_slice();

        // Adjacent missing segments [1, 2, 3] merge into ONE contiguous range even with gap = 0.
        let m1 = entries[1].digest;
        let m2 = entries[2].digest;
        let m3 = entries[3].digest;
        let contiguous = plan_missing_segment_ranges(
            entries,
            |d| *d != m1 && *d != m2 && *d != m3,
            0,
            alloc,
        )
        .expect("contiguous coalesce");
        assert_eq!(contiguous.ranges.len(), 1);
        let r0 = &contiguous.ranges.as_slice()[0];
        assert_eq!(r0.start_offset, entries[1].wire_offset);
        assert_eq!(r0.end_offset, entries[3].wire_end());
        assert_eq!(r0.segment_indices.as_slice(), &[1, 2, 3]);
        assert_eq!(contiguous.range_fetch_bytes, entries[1].wire_len + entries[2].wire_len + entries[3].wire_len);

        // Non-adjacent missing segments [2] and [4] separated by cached segment [3]:
        // - gap threshold below entries[3].wire_len keeps them as 2 ranges;
        // - gap threshold >= entries[3].wire_len coalesces into 1 range listing ONLY [2, 4].
        let gap_len = entries[3].wire_len;
        let m4 = entries[4].digest;
        let split = plan_missing_segment_ranges(entries, |d| *d != m2 && *d != m4, gap_len - 1, alloc)
            .expect("split ranges");
        assert_eq!(split.ranges.len(), 2);
        assert_eq!(split.ranges.as_slice()[0].segment_indices.as_slice(), &[2]);
        assert_eq!(split.ranges.as_slice()[1].segment_indices.as_slice(), &[4]);

        let bridged = plan_missing_segment_ranges(entries, |d| *d != m2 && *d != m4, gap_len, alloc)
            .expect("bridged range");
        assert_eq!(bridged.ranges.len(), 1);
        let rb = &bridged.ranges.as_slice()[0];
        assert_eq!(rb.start_offset, entries[2].wire_offset);
        assert_eq!(rb.end_offset, entries[4].wire_end());
        assert_eq!(rb.segment_indices.as_slice(), &[2, 4]);
        assert_eq!(bridged.range_fetch_bytes, entries[2].wire_len + gap_len + entries[4].wire_len);
    }

    #[test]
    fn verify_and_decode_range_segment_rejects_one_bit_tamper_and_forged_digest() {
        let alloc = blaze_own::testing::heap().alloc();
        let (_meta, _summary, bundle) = make_multi_segment_bundle(3, alloc);
        let prefix = parse_bundle_prefix(bundle.as_slice(), StoreBundleLimits::DEFAULT, alloc)
            .expect("parse_bundle_prefix");
        let entry = prefix.entries.as_slice()[1];
        let seg_slice = &bundle.as_slice()[entry.wire_offset as usize..entry.wire_end() as usize];

        // Control: unmodified wire slice verifies cleanly.
        let ok = verify_and_decode_range_segment(entry, seg_slice, StoreBundleLimits::DEFAULT, alloc)
            .expect("valid range segment");
        assert_eq!(ok.described().digest, entry.digest);

        // 1) Limit enforced BEFORE decoding.
        let tight = StoreBundleLimits { max_segments: 1, max_total_raw_bytes: entry.raw_len - 1 };
        assert!(matches!(
            verify_and_decode_range_segment(entry, seg_slice, tight, alloc),
            Err(StoreBundleError::TooLarge { what: "segment raw length", .. })
        ));

        // 2) Flip 1 bit across header, digest, keys, and payload tail: EVERY tamper is rejected!
        let mut tampered = OwnVec::with_capacity_in(seg_slice.len(), alloc);
        for pos in [0usize, 8, 32, 64, seg_slice.len() / 2, seg_slice.len() - 1] {
            tampered.clear();
            tampered.extend_from_slice(seg_slice);
            tampered.as_mut_slice()[pos] ^= 0x01;
            assert!(
                verify_and_decode_range_segment(entry, tampered.as_slice(), StoreBundleLimits::DEFAULT, alloc)
                    .is_err(),
                "1-bit tampered BZWC01 range response at byte {pos} must be rejected"
            );
        }

        // 3) Valid `BZS1` wire segment for a DIFFERENT segment substituted into entry[1]'s range:
        //    must be rejected by directory digest mismatch!
        let other_entry = prefix.entries.as_slice()[2];
        let other_wire = &bundle.as_slice()[other_entry.wire_offset as usize..other_entry.wire_end() as usize];
        let forged_entry = BundleDirEntry {
            wire_len: other_entry.wire_len,
            raw_len: other_entry.raw_len,
            record_count: other_entry.record_count,
            ..entry
        };
        assert!(matches!(
            verify_and_decode_range_segment(forged_entry, other_wire, StoreBundleLimits::DEFAULT, alloc),
            Err(StoreBundleError::DigestMismatch { claimed, computed })
                if claimed == entry.digest && computed == other_entry.digest
        ));
    }
}
