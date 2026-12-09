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
//!   - `20..24`: `reserved` (`u32`, must be 0)
//!   - `24..32`: `total_raw_bytes` (`u64`, sum of raw `BLPS` segment byte lengths)
//!   - `32..96`: `toolchain` (UTF-8, NUL-padded to 64 bytes)
//!   - `96..160`: `target` (UTF-8, NUL-padded to 64 bytes)
//!   - `160..224`: `cfg` (UTF-8, NUL-padded to 64 bytes)
//!   - `224..256`: 32-byte BLAKE3 integrity digest ([`BUNDLE_DIGEST_DOMAIN`]) over
//!     `header[0..224] || directory || wire_segments`
//! - Segment directory (`segment_count * 52` bytes, strictly ascending by `digest`):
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
    unique.as_mut_slice().sort_unstable_by_key(|(digest, _, _, _)| *digest);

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
    out.try_extend_from_slice(&BUNDLE_VERSION.to_le_bytes())?;
    out.try_extend_from_slice(&meta.namespace.0.to_le_bytes())?;
    out.try_extend_from_slice(&segment_count.to_le_bytes())?;
    out.try_extend_from_slice(&0u32.to_le_bytes())?;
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
    if version != BUNDLE_VERSION {
        return Err(StoreBundleError::UnsupportedVersion { found: version, wanted: BUNDLE_VERSION });
    }
    let namespace = Namespace(u64::from_le_bytes([
        bundle[8], bundle[9], bundle[10], bundle[11], bundle[12], bundle[13], bundle[14], bundle[15],
    ]));
    let segment_count = u32::from_le_bytes([bundle[16], bundle[17], bundle[18], bundle[19]]);
    let reserved = u32::from_le_bytes([bundle[20], bundle[21], bundle[22], bundle[23]]);
    if reserved != 0 {
        return Err(StoreBundleError::Malformed { what: "non-zero reserved word in bundle header", at: 20 });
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
        total_raw_bytes,
        digest: ContentId(digest),
    })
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
        if let Some(prev) = entries.as_slice().last()
            && prev.digest >= digest
        {
            return Err(StoreBundleError::Malformed {
                what: "bundle directory segment digests not strictly ascending",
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
    for entry in entries.as_slice() {
        let wire_slice = &bundle[entry.wire_start..entry.wire_start + entry.wire_len as usize];
        let verified = decode_wire_segment_verified(wire_slice, entry.raw_len, alloc)
            .map_err(|error| StoreBundleError::Wire { segment: entry.digest, error })?;
        let desc = verified.described();
        if desc.digest != entry.digest {
            return Err(StoreBundleError::DigestMismatch { claimed: entry.digest, computed: desc.digest });
        }
        if desc.namespace != header.namespace {
            return Err(StoreBundleError::NamespaceMismatch {
                segment: entry.digest,
                found: desc.namespace,
                wanted: header.namespace,
            });
        }
        if desc.count != entry.record_count {
            return Err(StoreBundleError::Malformed {
                what: "verified segment record count disagrees with bundle directory",
                at: entry.wire_start as u64,
            });
        }
        let exact_raw_len = desc
            .index_at
            .checked_add(u64::from(desc.count).saturating_mul(ENTRY as u64))
            .and_then(|v| v.checked_add(FOOTER as u64))
            .ok_or(StoreBundleError::Malformed {
                what: "verified segment length overflow",
                at: entry.wire_start as u64,
            })?;
        if exact_raw_len != entry.raw_len {
            return Err(StoreBundleError::Malformed {
                what: "verified segment raw_len disagrees with bundle directory",
                at: entry.wire_start as u64,
            });
        }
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
}
