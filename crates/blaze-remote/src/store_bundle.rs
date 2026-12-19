//! Unified `BZEX01` store-bundle pack/unpack over Blaze's ONE structured wire codec (`BZWC01`
//! via [`crate::wire_segment`]), used for both over-the-wire CAS bundles and install-time
//! pre-indexed `std`/`bstd` sysroot record bundles written straight into `~/.blaze/store`.
//!
//! Zero duplicate tar/gzip/zstd network stacks (Rule 30). Deterministic output (Rule 25):
//! ordinary bundles deduplicate and sort by `BLPS` digest. Startup bundles preserve
//! execution order and reject duplicate segments.
//!
//! The StoreBundle contract contains namespace, startup count, total raw bytes,
//! three NUL-padded 64-byte coordinates, total executable bytes, then BLPS digest, compressed length
//! and record count for each segment. The shared extent table authenticates
//! the original page-aligned BLPS bytes independently of wire compression.
//! Concatenated wire segments start immediately after the manifest.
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

use blaze_cas::plain::{Described, ENTRY, Entry, FOOTER, HEADER, Namespace, SEGMENT_MOST, check_segment};
use blaze_ids::ContentId;
use blaze_ids::extent::{
    EXTENT_ENTRY_LEN, ExtentEntry, ExtentKind, ExtentManifestMode, ExtentRef, MANIFEST_HEADER_LEN,
    ManifestError, ManifestHeader, ManifestRole, STORE_EXTENT_ALIGNMENT, UnifiedExtentManifest,
};
use blaze_keyed::kind::{ReservedTag, Tag};
use blaze_keyed::store::StoreError;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{AllocFailure, DropWith, Erased, FixedString, LinearGuard, Vec};

use crate::bundle::{SEGMENTS_MOST, SEGMENTS_MOST_WIRE};
use crate::name::{self, BadName, PART_MOST, Toolchain};
use crate::wire::{id_at, u32_at, u64_at};
use crate::wire_segment::{
    VerifiedWireSegment, WIRE_MIN_LEN, WIRE_MOST, WireSegmentEncoder, WireSegmentError,
    decode_wire_segment, decode_wire_segment_verified,
};

const STARTUP_AT: usize = MANIFEST_HEADER_LEN + 8;
/// BLPS tag for an executable page, in any segment of the bundle.
pub const EXECUTABLE_PAGE_TAG: Tag = Tag(0x7ffe);
/// Embedded toolchain shelf file envelope inside `BZEX01`: `b"BZSH01" || file_id(32) || bytes`.
pub const SHELF_RECORD_MAGIC: [u8; 6] = *b"BZSH01";
/// Domain separator for content-addressed `BZSH01` shelf record keys inside `BZEX01`.
pub const SHELF_KEY_DOMAIN: &str = "blaze sysroot shelf file v1";

/// Deterministic [`ContentId`] for a `BZSH01` shelf record wrapping `file_id`.
pub fn shelf_record_key(file_id: &[u8; 32]) -> ContentId {
    ContentId::of(SHELF_KEY_DOMAIN, file_id)
}

/// Decodes a `BZSH01` shelf record envelope into `(file_id, body)` after authenticating
/// its tag, magic, and content-addressed key.
pub fn decode_shelf_record<'a>(
    key: ContentId,
    tag: Tag,
    payload: &'a [u8],
) -> Option<([u8; 32], &'a [u8])> {
    if tag != ReservedTag::Drive.tag() {
        return None;
    }
    let header = payload.get(..38)?;
    let (magic, id_bytes) = header.split_at(6);
    if magic != SHELF_RECORD_MAGIC {
        return None;
    }
    let file_id: [u8; 32] = id_bytes.try_into().ok()?;
    if key != shelf_record_key(&file_id) {
        return None;
    }
    let body = payload.get(38..)?;
    Some((file_id, body))
}

/// Visits every authenticated `BZSH01` shelf record `(file_id, body)` in a verified wire segment.
pub fn for_each_shelf_record<A: Allocator + Copy, E>(
    segment: &VerifiedWireSegment<'_, A>,
    mut f: impl FnMut([u8; 32], &[u8]) -> Result<(), E>,
) -> Result<(), E> {
    for (key, tag, payload) in segment.iter() {
        if let Some((file_id, body)) = decode_shelf_record(key, tag, payload) {
            f(file_id, body)?;
        }
    }
    Ok(())
}

/// Seals `BZSH01` shelf records `(file_id, body)` into a public `BLPS` segment in `alloc`.
pub fn seal_shelf_records<'a>(
    records: &[([u8; 32], &[u8])],
    alloc: blaze_own::Alloc<'a>,
) -> Result<crate::rust_alloc::vec::Vec<u8, blaze_own::Alloc<'a>>, StoreBundleError> {
    let mut envelopes = LinearGuard::new(
        with alloc = alloc { CapVec::<(blaze_keyed::exec::RecordRef, CapVec<u8>)>::try_with_capacity(records.len()) }?,
        |mut v| {
            while let Some((_, env)) = v.pop() {
                env.drop_with(alloc);
            }
            v.drop_with(alloc);
        },
    );
    for &(file_id, body) in records {
        let len = 6usize
            .checked_add(32)
            .and_then(|n| n.checked_add(body.len()))
            .ok_or(StoreBundleError::TooLarge {
                what: "shelf record length",
                len: u64::MAX,
                most: SEGMENT_MOST,
            })?;
        let mut env = LinearGuard::new(
            with alloc = alloc { CapVec::<u8>::try_with_capacity(len) }?,
            |v| v.drop_with(alloc),
        );
        with alloc = alloc {
            env.try_extend_from_slice(&SHELF_RECORD_MAGIC)?;
            env.try_extend_from_slice(&file_id)?;
            env.try_extend_from_slice(body)?;
        }
        let rec_ref = blaze_keyed::exec::RecordRef {
            key: shelf_record_key(&file_id),
            tag: ReservedTag::Drive.tag(),
        };
        with alloc = alloc {
            if let Err(r) = envelopes.try_push((rec_ref, LinearGuard::dismiss(env))) {
                r.value.1.drop_with(alloc);
                return Err(r.why.into());
            }
        }
    }
    let mut refs = LinearGuard::new(
        with alloc = alloc { CapVec::<(blaze_keyed::exec::RecordRef, &[u8])>::try_with_capacity(envelopes.len()) }?,
        |v| v.drop_with(alloc),
    );
    for (rec_ref, env) in envelopes.as_slice() {
        with alloc = alloc { refs.try_push((*rec_ref, env.as_slice())) }.map_err(|r| r.why)?;
    }
    let mut out = crate::rust_alloc::vec::Vec::new_in(alloc);
    blaze_cas::plain::seal_segment(Namespace::PUBLIC, refs.as_slice(), &mut out)?;
    Ok(out)
}
const FIXED_CONTRACT: usize = 8 + 4 + 8 + 3 * 64 + 8;
const SEGMENT_CONTRACT: usize = 32 + 8 + 4;
/// Fixed probe size before the per-segment contract and table.
pub const BUNDLE_HEADER_LEN: usize = MANIFEST_HEADER_LEN + FIXED_CONTRACT;
/// Contribution per segment to the authenticated prefix.
pub const BUNDLE_DIR_ENTRY: usize = SEGMENT_CONTRACT + EXTENT_ENTRY_LEN;

/// Coordinates describing what toolchain/target/cfg a store bundle pre-warms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreBundleMeta<'a> {
    pub namespace: Namespace,
    pub toolchain: &'a str,
    pub target: &'a str,
    pub cfg: &'a str,
}

/// Optional authenticated expectations enforced BEFORE unpacking a `BZEX01` bundle.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreBundleExpect<'a> {
    /// Expected bundle-wide BLAKE3 digest (e.g. from a signed release manifest or pin).
    pub digest: Option<ContentId>,
    /// Expected `(namespace, toolchain, target, cfg)` coordinates.
    pub meta: Option<StoreBundleMeta<'a>>,
}

/// Validated `BZEX01` bundle header (zero heap allocations).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreBundleHeader {
    prefix_len: usize,
    pub namespace: Namespace,
    pub toolchain: FixedString<PART_MOST>,
    pub target: FixedString<PART_MOST>,
    pub cfg: FixedString<PART_MOST>,
    pub segment_count: u32,
    pub startup_segments: u32,
    pub total_raw_bytes: u64,
    /// Sum across all unique segments, including the cold partition.
    pub executable_len: u64,
    pub digest: ContentId,
}

/// Callers may tighten the default format limits before unpacking.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreBundleLimits {
    pub max_segments: u32,
    pub max_total_raw_bytes: u64,
}

impl StoreBundleLimits {
    /// Allow 4096 sysroot segments at the packer's 2 MiB target (8 GiB raw BLPS).
    /// Individual segments still obey the independent store limit.
    pub const DEFAULT: Self = Self {
        max_segments: SEGMENTS_MOST_WIRE,
        max_total_raw_bytes: 8u64 << 30,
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

/// Typed failure packing or unpacking a `BZEX01` store bundle.
#[derive(Debug)]
pub enum StoreBundleError {
    Manifest(ManifestError),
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

blaze_own::enum_from!(StoreBundleError { Manifest(ManifestError), BadName(BadName), Segment(StoreError), Alloc(AllocFailure) });

impl fmt::Display for StoreBundleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Manifest(err) => write!(f, "store bundle manifest: {err}"),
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

fn push_padded_64<A: Allocator>(out: &mut Vec<u8, A>, text: &str) -> Result<(), StoreBundleError> {
    let mut field = [0u8; 64];
    field.get_mut(..text.len()).ok_or(StoreBundleError::Malformed {
        what: "coordinate exceeds 64 bytes", at: crate::wide(out.len()),
    })?.copy_from_slice(text.as_bytes());
    out.try_extend_from_slice(&field)?;
    Ok(())
}

fn read_padded_64(field: &[u8], what: &'static str, at: u64) -> Result<FixedString<PART_MOST>, StoreBundleError> {
    if field.len() != 64 {
        return Err(StoreBundleError::Malformed { what, at });
    }
    let end = field.iter().position(|&b| b == 0).unwrap_or(field.len());
    if field.iter().skip(end).any(|&b| b != 0) {
        return Err(StoreBundleError::Malformed { what: "non-zero padding after NUL in coordinate", at });
    }
    let prefix = field.get(..end).ok_or(StoreBundleError::Malformed { what, at })?;
    let text = core::str::from_utf8(prefix).map_err(|error| StoreBundleError::Malformed {
        what, at: at.saturating_add(crate::wide(error.valid_up_to())),
    })?;
    if what == "toolchain" {
        Toolchain::new(text)?;
    } else {
        name::part(what, text)?;
    }
    Ok(name::cut_to(text))
}

/// Pack canonical `BLPS` format-4 segments into ONE unified `BZEX01` store bundle backed by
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
    if startup_segments == 0 || crate::index(startup_segments) > segments.len() {
        return Err(StoreBundleError::Malformed { what: "invalid startup segment count", at: crate::wide(STARTUP_AT) });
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
    name::space(meta.namespace)?;
    Toolchain::new(meta.toolchain)?;
    name::part("target", meta.target)?;
    name::part("cfg", meta.cfg)?;

    if segments.len() > SEGMENTS_MOST {
        return Err(StoreBundleError::TooLarge {
            what: "bundle segment count",
            len: crate::wide(segments.len()),
            most: crate::wide(SEGMENTS_MOST),
        });
    }
    // Validate every segment once, deduplicate by digest, and sort canonically ascending.
    let storage = Erased::new(alloc);
    let cx = storage.handle();
    let mut unique = LinearGuard::new(
        with alloc = cx { CapVec::<(Described, usize)>::try_with_capacity(segments.len()) }?,
        |v| v.drop_with(cx),
    );
    for (idx, &raw_seg) in segments.iter().enumerate() {
        let described = check_segment(raw_seg)?;
        if described.namespace != meta.namespace {
            return Err(StoreBundleError::NamespaceMismatch {
                segment: described.digest,
                found: described.namespace,
                wanted: meta.namespace,
            });
        }
        with alloc = cx { unique.try_push((described, idx)) }.map_err(|r| r.why)?;
    }
    unique.as_mut_slice().sort_unstable_by_key(|(desc, _)| desc.digest);
    let mut previous = None;
    unique.retain_mut(|(desc, _)| previous.replace(desc.digest) != Some(desc.digest));
    if startup_segments != 0 {
        if unique.len() != segments.len() {
            return Err(StoreBundleError::Malformed { what: "duplicate startup bundle segment", at: crate::wide(STARTUP_AT) });
        }
        unique.as_mut_slice().sort_unstable_by_key(|(_, idx)| *idx);
    }
    let mut total_raw_bytes = 0u64;
    let mut executable_len = 0u64;
    let segment = |idx: usize| segments.get(idx).copied().ok_or(StoreBundleError::Malformed {
        what: "segment index outside bundle", at: crate::wide(idx),
    });
    for &(described, idx) in unique.as_slice() {
        let raw_seg = segment(idx)?;
        total_raw_bytes = total_raw_bytes.checked_add(crate::wide(raw_seg.len())).ok_or(
            StoreBundleError::TooLarge {
                what: "bundle total raw bytes",
                len: u64::MAX,
                most: StoreBundleLimits::DEFAULT.max_total_raw_bytes,
            },
        )?;
        if total_raw_bytes > StoreBundleLimits::DEFAULT.max_total_raw_bytes {
            return Err(StoreBundleError::TooLarge {
                what: "bundle total raw bytes",
                len: total_raw_bytes,
                most: StoreBundleLimits::DEFAULT.max_total_raw_bytes,
            });
        }
        let invalid_index = || StoreBundleError::Malformed {
            what: "BLPS index outside segment", at: described.index_at,
        };
        let Ok(index_at) = usize::try_from(described.index_at) else {
            return Err(invalid_index());
        };
        let index_end = raw_seg.len().checked_sub(FOOTER).ok_or_else(invalid_index)?;
        let index = raw_seg.get(index_at..index_end).ok_or_else(invalid_index)?;
        for row in index.chunks_exact(ENTRY) {
            let record = Entry::decode(row)
                .map_err(|what| StoreBundleError::Malformed { what, at: described.index_at })?;
            if record.tag == EXECUTABLE_PAGE_TAG {
                if record.len == 0 {
                    return Err(StoreBundleError::Malformed { what: "empty executable page", at: record.at });
                }
                executable_len = executable_len.checked_add(u64::from(record.len)).ok_or(
                    StoreBundleError::TooLarge { what: "executable length", len: u64::MAX, most: u64::MAX },
                )?;
            }
        }
    }

    let mut encoder = WireSegmentEncoder::new_in(alloc);
    let table_at = BUNDLE_HEADER_LEN + unique.len() * SEGMENT_CONTRACT;
    let payload_at = table_at + unique.len() * EXTENT_ENTRY_LEN;
    out.clear();
    out.try_reserve(payload_at)?;
    out.try_extend_from_slice(&[0; MANIFEST_HEADER_LEN])?;
    out.try_extend_from_slice(&meta.namespace.0.to_le_bytes())?;
    out.try_extend_from_slice(&startup_segments.to_le_bytes())?;
    out.try_extend_from_slice(&total_raw_bytes.to_le_bytes())?;
    push_padded_64(out, meta.toolchain)?;
    push_padded_64(out, meta.target)?;
    push_padded_64(out, meta.cfg)?;
    out.try_extend_from_slice(&executable_len.to_le_bytes())?;
    out.resize(payload_at, 0);

    let truncated = |at: usize| StoreBundleError::Malformed {
        what: "truncated store bundle prefix", at: crate::wide(at),
    };
    for (index, &(described, seg_idx)) in unique.as_slice().iter().enumerate() {
        let digest = described.digest;
        let raw = segment(seg_idx)?;
        let wire_start = out.len();
        if let Err(error) = encoder.encode(raw, |chunk| out.try_extend_from_slice(chunk)) {
            out.truncate(wire_start);
            return Err(StoreBundleError::Wire { segment: digest, error });
        }
        let wire_len = crate::wide(out.len() - wire_start);
        let at = BUNDLE_HEADER_LEN + index * SEGMENT_CONTRACT;
        let row = out.as_mut_slice().get_mut(at..at + SEGMENT_CONTRACT).ok_or_else(|| truncated(at))?;
        row.get_mut(..32).ok_or_else(|| truncated(at))?.copy_from_slice(&digest.0);
        row.get_mut(32..40).ok_or_else(|| truncated(at + 32))?.copy_from_slice(&wire_len.to_le_bytes());
        row.get_mut(40..44).ok_or_else(|| truncated(at + 40))?.copy_from_slice(&described.count.to_le_bytes());
        let entry = ExtentEntry {
            extent: ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, raw),
            startup: crate::wide(index) < u64::from(startup_segments),
        };
        let at = table_at + index * EXTENT_ENTRY_LEN;
        out.as_mut_slice().get_mut(at..at + EXTENT_ENTRY_LEN).ok_or_else(|| truncated(at))?
            .copy_from_slice(&entry.encode());
    }

    let Ok(segment_count) = u32::try_from(unique.len()) else {
        return Err(StoreBundleError::TooLarge {
            what: "bundle segment count",
            len: crate::wide(unique.len()),
            most: u64::from(u32::MAX),
        });
    };

    let header = UnifiedExtentManifest::encode(
        ExtentManifestMode::InlineStream,
        ManifestRole::StoreBundle,
        out.as_slice().get(MANIFEST_HEADER_LEN..table_at).ok_or_else(|| truncated(MANIFEST_HEADER_LEN))?,
        out.as_slice().get(table_at..payload_at).ok_or_else(|| truncated(table_at))?,
    )?;
    let digest = ContentId(ManifestHeader::parse(&header)?.root);
    out.as_mut_slice().get_mut(..MANIFEST_HEADER_LEN).ok_or_else(|| truncated(0))?.copy_from_slice(&header);

    Ok(StoreBundleSummary {
        segment_count,
        total_raw_bytes,
        bundle_bytes: out.len(),
        digest,
    })
}

/// Inspect the fixed header without allocating. The prefix parser authenticates its claims.
pub fn inspect_store_bundle(bundle: &[u8]) -> Result<StoreBundleHeader, StoreBundleError> {
    let manifest = ManifestHeader::parse(bundle)?;
    if manifest.mode != ExtentManifestMode::InlineStream || manifest.role != ManifestRole::StoreBundle {
        return Err(StoreBundleError::Malformed { what: "expected inline store bundle", at: 6 });
    }
    let segment_count = manifest.count;
    if manifest.contract_len != crate::wide(FIXED_CONTRACT) + u64::from(segment_count) * crate::wide(SEGMENT_CONTRACT) {
        return Err(StoreBundleError::Malformed { what: "invalid store contract length", at: 16 });
    }
    let fixed = bundle.get(MANIFEST_HEADER_LEN..BUNDLE_HEADER_LEN).ok_or(StoreBundleError::Malformed {
        what: "truncated store coordinates",
        at: crate::wide(bundle.len()),
    })?;
    let namespace = Namespace(u64_at(fixed, 0).ok_or(StoreBundleError::Malformed { what: "truncated store coordinates", at: crate::wide(MANIFEST_HEADER_LEN) })?);
    name::space(namespace)?;
    let startup_segments = u32_at(fixed, 8).ok_or(StoreBundleError::Malformed { what: "truncated store coordinates", at: crate::wide(MANIFEST_HEADER_LEN + 8) })?;
    if startup_segments > segment_count {
        return Err(StoreBundleError::Malformed { what: "invalid startup segment count", at: crate::wide(STARTUP_AT) });
    }
    let total_raw_bytes = u64_at(fixed, 12).ok_or(StoreBundleError::Malformed { what: "truncated store coordinates", at: crate::wide(MANIFEST_HEADER_LEN + 12) })?;
    let coordinate = |offset: usize, what: &'static str| {
        let at = crate::wide(MANIFEST_HEADER_LEN + offset);
        let field = fixed.get(offset..offset + 64).ok_or(StoreBundleError::Malformed { what, at })?;
        read_padded_64(field, what, at)
    };
    let toolchain = coordinate(20, "toolchain")?;
    let target = coordinate(84, "target")?;
    let cfg = coordinate(148, "cfg")?;
    let executable_len = u64_at(fixed, 212).ok_or(StoreBundleError::Malformed { what: "truncated store coordinates", at: crate::wide(MANIFEST_HEADER_LEN + 212) })?;
    if executable_len > total_raw_bytes {
        return Err(StoreBundleError::Malformed {
            what: "executable exceeds bundle raw size",
            at: crate::wide(MANIFEST_HEADER_LEN + 212),
        });
    }
    Ok(StoreBundleHeader {
        prefix_len: manifest.prefix_len,
        namespace,
        toolchain,
        target,
        cfg,
        segment_count,
        startup_segments,
        total_raw_bytes,
        executable_len,
        digest: ContentId(manifest.root),
    })
}

fn check_expected(
    header: &StoreBundleHeader,
    expected: Option<StoreBundleExpect<'_>>,
) -> Result<(), StoreBundleError> {
    if let Some(expect) = expected {
        if let Some(want_digest) = expect.digest {
            if header.digest != want_digest {
                return Err(StoreBundleError::DigestMismatch { claimed: want_digest, computed: header.digest });
            }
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
    let max_segments = limits.max_segments.min(StoreBundleLimits::DEFAULT.max_segments);
    let max_raw = limits.max_total_raw_bytes.min(StoreBundleLimits::DEFAULT.max_total_raw_bytes);
    if header.segment_count > max_segments {
        return Err(StoreBundleError::TooLarge {
            what: "bundle segment count",
            len: u64::from(header.segment_count),
            most: u64::from(max_segments),
        });
    }
    if header.total_raw_bytes > max_raw {
        return Err(StoreBundleError::TooLarge {
            what: "bundle total raw bytes",
            len: header.total_raw_bytes,
            most: max_raw,
        });
    }
    Ok(())
}

/// Validate a parsed `BZEX01` header against optional authenticated [`StoreBundleExpect`] and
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

/// Exact byte length of the leading `BZEX01` header plus segment directory (`header + count * BUNDLE_DIR_ENTRY`).
pub fn bundle_prefix_len(header: &StoreBundleHeader) -> Result<u64, StoreBundleError> {
    Ok(crate::wide(header.prefix_len))
}

/// One validated segment directory entry from a `BZEX01` prefix, including its exact byte offset
/// inside the `BZEX01` object for selective HTTP `Range:` partial-segment pulls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BundleDirEntry {
    pub extent: ExtentRef,
    pub index: u32,
    pub namespace: Namespace,
    pub digest: ContentId,
    pub wire_len: u64,
    pub record_count: u32,
    /// Inclusive starting byte offset of this `BZS1` (`BZWC01`) wire segment in the `BZEX01` object.
    pub wire_offset: u64,
}

impl BundleDirEntry {
    /// Exclusive ending byte offset of this wire segment inside the `BZEX01` object.
    pub const fn wire_end(&self) -> u64 {
        self.wire_offset.saturating_add(self.wire_len)
    }

    /// Check a locally stored or reconstructed extent against this authenticated row.
    pub fn verify_raw(&self, raw: &[u8]) -> Result<Described, StoreBundleError> {
        let desc = check_segment(raw)?;
        self.verify_segment(desc, ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, raw))?;
        Ok(desc)
    }

    /// Materialize one compressed extent for local storage.
    pub fn decode_raw<A: Allocator + Copy>(&self, wire: &[u8], alloc: A) -> Result<Vec<u8, A>, StoreBundleError> {
        self.check_wire_len(wire)?;
        let mut raw = Vec::new_in(alloc);
        decode_wire_segment(wire, self.extent.len, &mut raw, alloc)
            .map_err(|error| StoreBundleError::Wire { segment: self.digest, error })?;
        self.verify_raw(raw.as_slice())?;
        Ok(raw)
    }

    fn check_wire_len(&self, wire: &[u8]) -> Result<(), StoreBundleError> {
        if crate::wide(wire.len()) != self.wire_len {
            return Err(StoreBundleError::Malformed {
                what: "wire segment length disagrees with bundle directory",
                at: self.wire_offset,
            });
        }
        Ok(())
    }

    fn verify_segment(&self, desc: Described, extent: ExtentRef) -> Result<(), StoreBundleError> {
        if desc.digest != self.digest {
            return Err(StoreBundleError::DigestMismatch { claimed: self.digest, computed: desc.digest });
        }
        if desc.namespace != self.namespace {
            return Err(StoreBundleError::NamespaceMismatch {
                segment: self.digest,
                found: desc.namespace,
                wanted: self.namespace,
            });
        }
        if desc.count != self.record_count || extent != self.extent {
            return Err(StoreBundleError::Malformed {
                what: "verified segment differs from authenticated extent",
                at: self.wire_offset,
            });
        }
        Ok(())
    }
}

/// Validated leading prefix (fixed-size header + `segment_count * BUNDLE_DIR_ENTRY`-byte directory) of a
/// `BZEX01` store bundle, parsed directly from an HTTP `Range: bytes=0-..` probe without
/// downloading segment payloads.
#[derive(Debug)]
pub struct BundlePrefix<A: Allocator + Copy> {
    pub header: StoreBundleHeader,
    /// Byte offset immediately after the segment directory (`header + segment_count * BUNDLE_DIR_ENTRY`).
    pub dir_end: u64,
    /// Exact total wire bytes of the full `BZEX01` bundle (`dir_end + sum(wire_len)`).
    pub total_wire_bytes: u64,
    pub entries: Vec<BundleDirEntry, A>,
}

/// One coalesced half-open HTTP `Range:` byte slice `[start_offset, end_offset)` covering one or
/// more missing `BZWC01` wire segments in ascending byte-offset order.
#[derive(Debug)]
pub struct CoalescedSegmentRange<A: Allocator + Copy> {
    /// Inclusive starting byte offset in the `BZEX01` object.
    pub start_offset: u64,
    /// Exclusive ending byte offset in the `BZEX01` object (`start_offset < end_offset`).
    pub end_offset: u64,
    /// Indices into the `BundleDirEntry` slice covered by this HTTP `Range:` slice.
    pub segment_indices: Vec<usize, A>,
}

impl<A: Allocator + Copy> CoalescedSegmentRange<A> {
    /// Exact byte length of this HTTP `Range:` slice (`end_offset - start_offset`).
    pub const fn byte_len(&self) -> u64 {
        self.end_offset.saturating_sub(self.start_offset)
    }

    /// Check the entire response length before yielding any bytes. Split only at directory
    /// boundaries, skipping cached gaps. Each slice still needs [`verify_and_decode_range_segment`].
    pub fn split_response<'a>(
        &'a self,
        dir: &'a [BundleDirEntry],
        response: &'a [u8],
    ) -> Result<
        impl Iterator<Item = Result<(usize, BundleDirEntry, &'a [u8]), StoreBundleError>> + 'a,
        StoreBundleError,
    > {
        if self.end_offset <= self.start_offset || usize::try_from(self.byte_len()) != Ok(response.len()) {
            return Err(StoreBundleError::Malformed {
                what: "range response length disagrees with requested span",
                at: self.start_offset,
            });
        }
        Ok(self.segment_indices.as_slice().iter().map(move |&index| {
            let entry = *dir.get(index).ok_or(StoreBundleError::Malformed {
                what: "range segment index outside bundle directory",
                at: self.start_offset,
            })?;
            let outside = || StoreBundleError::Malformed {
                what: "directory segment outside range response",
                at: entry.wire_offset,
            };
            let start = entry.wire_offset.checked_sub(self.start_offset).ok_or_else(outside)?;
            let end = start.checked_add(entry.wire_len).ok_or_else(outside)?;
            let (Ok(start), Ok(end)) = (usize::try_from(start), usize::try_from(end)) else {
                return Err(outside());
            };
            let wire = response.get(start..end).ok_or_else(outside)?;
            Ok((index, entry, wire))
        }))
    }
}

/// Coalesced HTTP `Range:` pull plan for missing segments of a `BZEX01` bundle.
#[must_use = "consume the range pull plan to fetch missing BZEX01 segments"]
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

/// Validate the leading fixed-size `BZEX01` header and `segment_count * BUNDLE_DIR_ENTRY`-byte segment
/// directory directly from an HTTP `Range: bytes=0-..` prefix response.
///
/// Enforces `limits` BEFORE allocating directory entries. Trailing segment payload bytes in
/// `prefix_bytes` past `dir_end` are permitted and ignored.
///
/// The prefix root is verified before directory allocation. Use an externally
/// authenticated root with [`parse_bundle_prefix_checked`] to establish provenance.
pub fn parse_bundle_prefix<A: Allocator + Copy>(
    prefix_bytes: &[u8],
    limits: StoreBundleLimits,
    alloc: A,
) -> Result<BundlePrefix<A>, StoreBundleError> {
    parse_bundle_prefix_checked(prefix_bytes, None, limits, alloc)
}

/// [`parse_bundle_prefix`] with optional authenticated [`StoreBundleExpect`] enforced after the fixed header
/// BEFORE allocating directory entries.
///
/// Authenticates the contract and extent table without fetching payload bytes.
pub fn parse_bundle_prefix_checked<A: Allocator + Copy>(
    prefix_bytes: &[u8],
    expected: Option<StoreBundleExpect<'_>>,
    limits: StoreBundleLimits,
    alloc: A,
) -> Result<BundlePrefix<A>, StoreBundleError> {
    let header = inspect_store_bundle(prefix_bytes)?;
    validate_bundle_header(&header, expected, limits)?;
    let dir_end = bundle_prefix_len(&header)?;
    let manifest = UnifiedExtentManifest::decode(prefix_bytes)?;
    let mut entries: Vec<BundleDirEntry, A> = Vec::try_with_capacity_in(manifest.entries().len(), alloc)?;
    let mut wire_cursor = dir_end;
    let mut raw_sum: u64 = 0;
    let rows = manifest.contract.get(FIXED_CONTRACT..).ok_or(StoreBundleError::Malformed {
        what: "truncated store contract", at: crate::wide(MANIFEST_HEADER_LEN),
    })?.chunks_exact(SEGMENT_CONTRACT);
    for (i, (row, edge)) in rows.zip(manifest.entries()).enumerate() {
        let at = crate::wide(BUNDLE_HEADER_LEN + i * SEGMENT_CONTRACT);
        let wire_len_at = at + 32;
        if edge.extent.kind != ExtentKind::ReadOnly
            || edge.extent.alignment != STORE_EXTENT_ALIGNMENT
            || edge.startup != (crate::wide(i) < u64::from(header.startup_segments))
        {
            return Err(StoreBundleError::Malformed { what: "invalid store extent descriptor", at });
        }
        let digest = id_at(row, 0).ok_or(StoreBundleError::Malformed { what: "truncated store contract", at })?;
        let raw_len = edge.extent.len;
        let wire_len = u64_at(row, 32).ok_or(StoreBundleError::Malformed { what: "truncated store contract", at: at + 32 })?;
        let record_count = u32_at(row, 40).ok_or(StoreBundleError::Malformed { what: "truncated store contract", at: at + 40 })?;
        if raw_len > SEGMENT_MOST {
            return Err(StoreBundleError::TooLarge { what: "segment raw length", len: raw_len, most: SEGMENT_MOST });
        }
        // A u32 count of fixed-size BLPS rows always fits u64.
        if raw_len < crate::wide(HEADER + FOOTER) + u64::from(record_count) * crate::wide(ENTRY) {
            return Err(StoreBundleError::Malformed { what: "segment cannot fit its record index", at });
        }
        if wire_len < WIRE_MIN_LEN || wire_len > max_wire_for_raw(raw_len) {
            return Err(StoreBundleError::Malformed {
                what: "segment wire length out of bounds",
                at: wire_len_at,
            });
        }
        if wire_len > crate::wide(usize::MAX) {
            return Err(StoreBundleError::TooLarge {
                what: "segment wire length",
                len: wire_len,
                most: crate::wide(usize::MAX),
            });
        }
        raw_sum = raw_sum.checked_add(raw_len).ok_or(StoreBundleError::TooLarge {
            what: "bundle raw byte sum",
            len: u64::MAX,
            most: header.total_raw_bytes,
        })?;
        if raw_sum > header.total_raw_bytes {
            return Err(StoreBundleError::Malformed {
                what: "directory raw byte sum exceeds header total_raw_bytes",
                at: crate::wide(STARTUP_AT + 4),
            });
        }
        let wire_end = wire_cursor.checked_add(wire_len).ok_or(StoreBundleError::Malformed {
            what: "bundle wire size overflow",
            at: wire_len_at,
        })?;
        let Ok(index_u32) = u32::try_from(i) else {
            return Err(StoreBundleError::TooLarge {
                what: "bundle segment count",
                len: crate::wide(i),
                most: u64::from(u32::MAX),
            });
        };
        entries
            .try_push(BundleDirEntry {
                extent: edge.extent,
                index: index_u32,
                namespace: header.namespace,
                digest,
                wire_len,
                record_count,
                wire_offset: wire_cursor,
            })
            .map_err(|r| r.why)?;
        wire_cursor = wire_end;
    }

    // Startup order is arbitrary. Group equal digests in place and restore wire order.
    if header.startup_segments != 0 {
        entries.as_mut_slice().sort_unstable_by_key(|entry| entry.digest);
    }
    let ordered = entries.as_slice();
    for (prev, next) in ordered.iter().zip(ordered.iter().skip(1)) {
        if prev.digest >= next.digest {
            return Err(StoreBundleError::Malformed {
                what: "invalid or duplicate bundle directory segment digest",
                at: crate::wide(BUNDLE_HEADER_LEN) + u64::from(next.index) * crate::wide(SEGMENT_CONTRACT),
            });
        }
    }
    if header.startup_segments != 0 {
        entries.as_mut_slice().sort_unstable_by_key(|entry| entry.index);
    }
    if raw_sum != header.total_raw_bytes {
        return Err(StoreBundleError::Malformed {
            what: "directory raw byte sum disagrees with header total_raw_bytes",
            at: crate::wide(STARTUP_AT + 4),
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
    mut has_local_segment: impl FnMut(&BundleDirEntry) -> bool,
    coalesce_gap_bytes: u64,
    alloc: A,
) -> Result<RangePullPlan<A>, StoreBundleError> {
    if dir.len() > SEGMENTS_MOST {
        return Err(StoreBundleError::TooLarge {
            what: "bundle segment count",
            len: crate::wide(dir.len()),
            most: crate::wide(SEGMENTS_MOST),
        });
    }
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
        if prev_end.is_some_and(|prev| seg_start < prev) {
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

        if has_local_segment(entry) {
            cached_segments += 1;
            continue;
        }

        missing_segments += 1;
        missing_wire_bytes =
            missing_wire_bytes.checked_add(entry.wire_len).ok_or(StoreBundleError::Malformed {
                what: "missing wire bytes overflow",
                at: seg_start,
            })?;

        if let Some(last) = ranges.as_mut_slice().last_mut()
            .filter(|last| seg_start - last.end_offset <= coalesce_gap_bytes)
        {
            last.end_offset = seg_end;
            last.segment_indices.try_push(idx).map_err(|r| r.why)?;
        } else {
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
    if limits.max_segments == 0 {
        return Err(StoreBundleError::TooLarge { what: "bundle segment count", len: 1, most: 0 });
    }
    if entry.extent.len > limits.max_total_raw_bytes {
        return Err(StoreBundleError::TooLarge {
            what: "segment raw length",
            len: entry.extent.len,
            most: limits.max_total_raw_bytes,
        });
    }
    if entry.extent.len > SEGMENT_MOST {
        return Err(StoreBundleError::TooLarge {
            what: "segment raw length",
            len: entry.extent.len,
            most: SEGMENT_MOST,
        });
    }
    if entry.wire_len < WIRE_MIN_LEN || entry.wire_len > max_wire_for_raw(entry.extent.len) {
        return Err(StoreBundleError::Malformed {
            what: "segment wire length out of bounds",
            at: entry.wire_offset,
        });
    }
    verify_stream_segment(wire_bytes, entry, alloc)
}

/// Decode and verify ONE `BZS1` (`BZWC01`) wire segment against its validated `BZEX01` directory
/// entry (`digest`, `namespace`, `record_count`, and exact reconstructed `raw_len`).
///
/// Shared single verification seam (Rule 30) used by both one-shot [`unpack_store_bundle_checked`]
/// and streaming / parallel [`StreamBundleDecoder`] consumers.
pub fn verify_stream_segment<'b, A: Allocator + Copy>(
    wire: &'b [u8],
    meta: BundleDirEntry,
    alloc: A,
) -> Result<VerifiedWireSegment<'b, A>, StoreBundleError> {
    meta.check_wire_len(wire)?;
    let verified = decode_wire_segment_verified(wire, meta.extent.len, alloc)
        .map_err(|error| StoreBundleError::Wire { segment: meta.digest, error })?;
    meta.verify_segment(verified.described(), verified.extent)?;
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
        name::space(meta.namespace)?;
        Toolchain::new(meta.toolchain)?;
        name::part("target", meta.target)?;
        name::part("cfg", meta.cfg)?;
        Ok(Self {
            namespace: meta.namespace,
            toolchain: name::cut_to(meta.toolchain),
            target: name::cut_to(meta.target),
            cfg: name::cut_to(meta.cfg),
        })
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

/// A valid extent digest alone does not bind the executable byte count to its pages.
fn account_pages<A: Allocator + Copy>(
    remaining: &mut u64,
    verified: &VerifiedWireSegment<'_, A>,
    last: bool,
) -> Result<(), StoreBundleError> {
    let mismatch = || StoreBundleError::Malformed {
        what: "executable pages disagree with bundle length",
        at: crate::wide(MANIFEST_HEADER_LEN + 212),
    };
    for (_, tag, payload) in verified.iter() {
        if tag == EXECUTABLE_PAGE_TAG {
            if payload.is_empty() {
                return Err(mismatch());
            }
            *remaining = remaining.checked_sub(crate::wide(payload.len())).ok_or_else(mismatch)?;
        }
    }
    if last && *remaining != 0 {
        return Err(mismatch());
    }
    Ok(())
}

/// Incremental sans-IO streaming decoder & verifier for `BZEX01` (`BZWC01`-backed) store bundles.
///
/// Enforces caller limits and pins before allocating the directory, verifies
/// the manifest before delivering any segments, then reuses one payload buffer.
/// Callers must wait for stream completion and successful verification of
/// every dispatched raw segment before committing records to the store.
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
    entries: Vec<BundleDirEntry, A>,
    total_wire_bytes: Option<u64>,
    seg_buf: Vec<u8, A>,
    segments_decoded: u32,
    remaining_executable: u64,
}

impl<A: Allocator + Copy> StreamBundleDecoder<A> {
    /// Create a streaming `BZEX01` decoder bounded by `limits` (no expected digest/meta pin).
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
            entries: Vec::new_in(alloc),
            total_wire_bytes: None,
            seg_buf: Vec::new_in(alloc),
            segments_decoded: 0,
            remaining_executable: 0,
        }
    }

    /// Create a streaming `BZEX01` decoder enforcing optional authenticated [`StoreBundleExpect`]
    /// and [`StoreBundleLimits`] after the fixed header BEFORE allocating directory or segment buffers.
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

    /// Validated fixed-size bundle header, available as soon as the fixed header bytes have been fed.
    pub fn header(&self) -> Option<&StoreBundleHeader> {
        self.header.as_ref()
    }

    /// Validated segment directory, available once the header + directory (~first 4 KB) arrive.
    pub fn directory(&self) -> Option<&[BundleDirEntry]> {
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
        // Reuse the payload buffer for the bounded prefix. No segment is emitted
        // before the same authenticated parse used by one-shot and range consumers.
        self.seg_buf.try_extend_from_slice(&self.hdr_buf)?;
        self.header = Some(header);
        self.state = StreamState::Directory;
        if header.segment_count == 0 {
            self.complete_directory()?;
        }
        Ok(())
    }

    fn complete_directory(&mut self) -> Result<(), StoreBundleError> {
        let prefix = parse_bundle_prefix(self.seg_buf.as_slice(), self.limits, self.alloc)?;
        self.remaining_executable = prefix.header.executable_len;
        self.entries = prefix.entries;
        self.total_wire_bytes = Some(prefix.total_wire_bytes);
        self.seg_buf.clear();
        self.state = if self.entries.is_empty() { StreamState::Done } else { StreamState::Segments { index: 0 } };
        Ok(())
    }

    fn feed_driver<F>(
        &mut self,
        chunk: &[u8],
        mut on_complete: F,
    ) -> Result<StreamProgress, StoreBundleError>
    where
        F: FnMut(&mut Self, BundleDirEntry) -> Result<(), StoreBundleError>,
    {
        if self.failed {
            return Err(StoreBundleError::Malformed {
                what: "stream bundle decoder already failed",
                at: self.bytes_fed,
            });
        }
        let mut cursor = 0usize;
        while cursor < chunk.len() {
            let invalid_chunk = StoreBundleError::Malformed {
                what: "stream chunk outside bundle input", at: self.bytes_fed,
            };
            match self.state {
                StreamState::Header => {
                    let need = BUNDLE_HEADER_LEN.saturating_sub(self.hdr_len);
                    let take = need.min(chunk.len().saturating_sub(cursor));
                    let Some(slice) = chunk.get(cursor..cursor + take) else {
                        return self.fail(invalid_chunk);
                    };
                    let Some(dst) = self.hdr_buf.get_mut(self.hdr_len..self.hdr_len + take) else {
                        return self.fail(StoreBundleError::Malformed {
                            what: "stream header overflow", at: self.bytes_fed,
                        });
                    };
                    dst.copy_from_slice(slice);
                    self.hdr_len += take;
                    cursor += take;
                    self.bytes_fed = self.bytes_fed.saturating_add(crate::wide(take));
                    if self.hdr_len == BUNDLE_HEADER_LEN {
                        if let Err(err) = self.complete_header() {
                            return self.fail(err);
                        }
                    }
                }
                StreamState::Directory => {
                    let Some(header) = self.header else {
                        return self.fail(StoreBundleError::Malformed {
                            what: "directory without fixed header", at: self.bytes_fed,
                        });
                    };
                    let prefix_len = header.prefix_len;
                    let Some(need) = prefix_len.checked_sub(self.seg_buf.len()) else {
                        return self.fail(StoreBundleError::Malformed {
                            what: "directory exceeds prefix length", at: self.bytes_fed,
                        });
                    };
                    let take = need.min(chunk.len() - cursor);
                    let Some(slice) = chunk.get(cursor..cursor + take) else {
                        return self.fail(invalid_chunk);
                    };
                    if let Err(err) = self.seg_buf.try_extend_from_slice(slice) {
                        return self.fail(StoreBundleError::Alloc(err));
                    }
                    cursor += take;
                    self.bytes_fed = self.bytes_fed.saturating_add(crate::wide(take));
                    if self.seg_buf.len() == prefix_len {
                        if let Err(err) = self.complete_directory() {
                            return self.fail(err);
                        }
                    }
                }
                StreamState::Segments { index } => {
                    let Some(&meta) = self.entries.as_slice().get(index) else {
                        return self.fail(StoreBundleError::Malformed {
                            what: "segment outside directory", at: self.bytes_fed,
                        });
                    };
                    let Ok(target_len) = usize::try_from(meta.wire_len) else {
                        return self.fail(StoreBundleError::TooLarge {
                            what: "wire segment", len: meta.wire_len, most: crate::wide(usize::MAX),
                        });
                    };
                    let need = target_len.saturating_sub(self.seg_buf.len());
                    let take = need.min(chunk.len().saturating_sub(cursor));
                    let Some(slice) = chunk.get(cursor..cursor + take) else {
                        return self.fail(invalid_chunk);
                    };
                    if let Err(err) = self.seg_buf.try_extend_from_slice(slice) {
                        return self.fail(StoreBundleError::Alloc(err));
                    }
                    cursor += take;
                    self.bytes_fed = self.bytes_fed.saturating_add(crate::wide(take));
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

    fn verify_current(&mut self, meta: BundleDirEntry) -> Result<VerifiedWireSegment<'_, A>, StoreBundleError> {
        let verified = verify_stream_segment(self.seg_buf.as_slice(), meta, self.alloc)?;
        let last = u64::from(self.segments_decoded) + 1 == crate::wide(self.entries.len());
        account_pages(&mut self.remaining_executable, &verified, last)?;
        Ok(verified)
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
            let verified = this.verify_current(meta)?;
            on_segment(&verified).map_err(StoreBundleError::Sink)?;
            drop(verified);
            this.seg_buf.clear();
            Ok(())
        })
    }

    /// Verify and account for each segment before transferring its original wire buffer
    /// without copying. Use [`Self::feed_with`] to consume the decoded records directly.
    pub fn feed_raw_segments<F>(
        &mut self,
        chunk: &[u8],
        mut on_raw: F,
    ) -> Result<StreamProgress, StoreBundleError>
    where
        F: FnMut(BundleDirEntry, Vec<u8, A>) -> Result<(), &'static str>,
    {
        self.feed_driver(chunk, |this, meta| {
            drop(this.verify_current(meta)?);
            let raw_wire = core::mem::replace(&mut this.seg_buf, Vec::new_in(this.alloc));
            on_raw(meta, raw_wire).map_err(StoreBundleError::Sink)
        })
    }

    /// Reject truncated streams. Raw consumers must also join their verification workers.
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
                    what: "store bundle shorter than fixed-size BZEX01 header",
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
        Ok(header)
    }
}

/// Unpack and verify a `BZEX01` store bundle atomically (verify-once semantics):
///
/// 1. Enforces `limits.max_segments` and `limits.max_total_raw_bytes` BEFORE allocating.
/// 2. Validates every directory entry, including uniqueness, ordering and exact offsets.
/// 3. Verifies the extent graph root and exact payload exhaustion.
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
    let prefix = parse_bundle_prefix_checked(bundle, expected, limits, alloc)?;
    let header = prefix.header;
    if prefix.total_wire_bytes != crate::wide(bundle.len()) {
        return Err(StoreBundleError::Malformed {
            what: "payload length disagrees with bundle directory",
            at: crate::wide(bundle.len()),
        });
    }
    // Verify all segments before handing any verified segment to the sink.
    let storage = Erased::new(alloc);
    let cx = storage.handle();
    let mut verified_all = LinearGuard::new(
        with alloc = cx { CapVec::<VerifiedWireSegment<'b, A>>::try_with_capacity(prefix.entries.len()) }?,
        |v| v.drop_with(cx),
    );
    let mut remaining = header.executable_len;
    for (index, entry) in prefix.entries.as_slice().iter().enumerate() {
        let outside = || StoreBundleError::Malformed {
            what: "wire segment outside bundle", at: entry.wire_offset,
        };
        let (Ok(start), Ok(end)) = (usize::try_from(entry.wire_offset), usize::try_from(entry.wire_end())) else {
            return Err(outside());
        };
        let wire = bundle.get(start..end).ok_or_else(outside)?;
        let verified = verify_stream_segment(wire, *entry, alloc)?;
        account_pages(&mut remaining, &verified, index + 1 == prefix.entries.len())?;
        with alloc = cx { verified_all.try_push(verified) }.map_err(|r| r.why)?;
    }

    for verified in verified_all.as_slice() {
        on_segment(verified).map_err(StoreBundleError::Sink)?;
    }

    Ok(header)
}

#[cfg(test)]
mod tests {
    use blaze_cas::plain::{Namespace, check_segment};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::{CodeRecord, Kind as _, SpanTable, Tag};
    use blaze_own::{Alloc, Vec as OwnVec};

    use super::*;
    use crate::wire_segment::tests::make_segment;

    #[test]
    fn pack_and_unpack_sysroot_bundle_round_trips_and_compresses_under_half() {
        let alloc = blaze_own::testing::heap().alloc();

        // Segment 1: monotonic spans + repetitive sysroot items.
        let mut spans = OwnVec::with_capacity_in(2048, alloc);
        for i in 0..512u32 {
            spans.extend_from_slice(&(100 + i * 8).to_le_bytes());
        }
        let mut code = OwnVec::with_capacity_in(2048, alloc);
        for i in 0..128u32 {
            let pc = i * 4;
            let rel = (0x2000u32 - (pc + 1)) & 0x03FF_FFFF;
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
        assert_eq!(summary.total_raw_bytes, crate::wide(seg1.len() + seg2.len()));
        assert!(
            crate::wide(summary.bundle_bytes) * 2 < summary.total_raw_bytes,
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
    fn local_namespace_is_refused_on_pack_and_probe() {
        let alloc = blaze_own::testing::heap().alloc();
        let (meta, _, mut bundle) = make_multi_segment_bundle(1, alloc);
        let local = StoreBundleMeta { namespace: Namespace::LOCAL, ..meta };
        bundle.as_mut_slice()[MANIFEST_HEADER_LEN..STARTUP_AT].copy_from_slice(&local.namespace.0.to_le_bytes());
        assert!(matches!(inspect_store_bundle(bundle.as_slice()), Err(StoreBundleError::BadName(_))));
        assert!(matches!(pack_store_bundle(local, &[], &mut bundle, alloc), Err(StoreBundleError::BadName(_))));
    }

    #[test]
    fn recomputed_manifest_cannot_invent_executable_bytes_or_index_rows() {
        let alloc = blaze_own::testing::heap().alloc();
        let (_, _, bundle) = make_multi_segment_bundle(2, alloc);
        let table = BUNDLE_HEADER_LEN + 2 * SEGMENT_CONTRACT;
        let end = BUNDLE_HEADER_LEN + 2 * BUNDLE_DIR_ENTRY;
        for (field, value) in [(BUNDLE_HEADER_LEN - 8, 1u32), (BUNDLE_HEADER_LEN + 40, u32::MAX)] {
            let mut forged = bundle.clone();
            forged.as_mut_slice()[field..field + 4].copy_from_slice(&value.to_le_bytes());
            let frame = UnifiedExtentManifest::encode(
                ExtentManifestMode::InlineStream,
                ManifestRole::StoreBundle,
                &forged.as_slice()[MANIFEST_HEADER_LEN..table],
                &forged.as_slice()[table..end],
            ).expect("recompute manifest root");
            forged.as_mut_slice()[..MANIFEST_HEADER_LEN].copy_from_slice(&frame);
            assert!(matches!(
                unpack_store_bundle(forged.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| panic!("early delivery")),
                Err(StoreBundleError::Malformed { .. })
            ));
            let mut stream = StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, alloc);
            assert!(matches!(
                stream.feed_with(forged.as_slice(), |_| Ok(())),
                Err(StoreBundleError::Malformed { .. })
            ));
            assert!(stream.finish().is_err());
            let mut raw = StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, alloc);
            assert!(matches!(
                raw.feed_raw_segments(forged.as_slice(), |_, _| Ok(())),
                Err(StoreBundleError::Malformed { .. })
            ));
            assert!(raw.finish().is_err());
        }
    }

    #[test]
    fn startup_graph_matches_fragmented_stream_and_binds_cold_closure() {
        let alloc = blaze_own::testing::heap().alloc();
        let hot = make_segment(&[(Tag(1), b"startup")], alloc);
        let cold = make_segment(&[(Tag(2), b"lazy")], alloc);
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-09",
            target: "aarch64-apple-darwin",
            cfg: "dev",
        };
        let mut bytes = OwnVec::new_in(alloc);
        assert!(matches!(
            pack_startup_store_bundle(meta, &[hot.as_slice(), cold.as_slice(), hot.as_slice()], 1, &mut bytes, alloc),
            Err(StoreBundleError::Malformed { what: "duplicate startup bundle segment", .. })
        ));
        let summary = pack_startup_store_bundle(meta, &[hot.as_slice(), cold.as_slice()], 1, &mut bytes, alloc)
            .expect("pack startup graph");
        let bundle = bytes.as_slice();
        let prefix = parse_bundle_prefix(bundle, StoreBundleLimits::DEFAULT, alloc).expect("prefix");
        let manifest = UnifiedExtentManifest::decode(&bundle[..usize::try_from(prefix.dir_end).expect("directory end")]).expect("verified prefix");
        assert_eq!(summary.digest.0, manifest.header.root);
        let raw_segments = [hot.as_slice(), cold.as_slice()];
        for ((entry, edge), raw) in prefix.entries.as_slice().iter().zip(manifest.entries()).zip(raw_segments) {
            assert_eq!(edge.startup, entry.index == 0);
            assert_eq!(edge.extent, ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, raw));
            let wire = &bundle[usize::try_from(entry.wire_offset).expect("wire offset")..usize::try_from(entry.wire_end()).expect("wire offset")];
            assert_eq!(entry.decode_raw(wire, alloc).expect("materialize extent").as_slice(), raw);
        }
        let mut decoder = StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, alloc);
        for chunk in bundle.chunks(7) {
            let _ = decoder.feed_with(chunk, |_| Ok(())).expect("fragment");
        }
        assert_eq!(decoder.finish().expect("finish").digest, summary.digest);
        bytes.as_mut_slice()[STARTUP_AT..STARTUP_AT + 4].copy_from_slice(&2u32.to_le_bytes());
        assert!(matches!(
            unpack_store_bundle(bytes.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| Ok(())),
            Err(StoreBundleError::Manifest(ManifestError::RootMismatch))
        ));
    }

    #[test]
    fn invalid_manifest_magic_and_mode_are_refused() {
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
        bad_magic.as_mut_slice()[0] ^= 1;
        assert!(matches!(
            unpack_store_bundle(bad_magic.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| Ok(())),
            Err(StoreBundleError::Manifest(ManifestError::Magic))
        ));

        let mut bad_mode = OwnVec::with_capacity_in(bundle.len(), alloc);
        bad_mode.extend_from_slice(bundle.as_slice());
        bad_mode.as_mut_slice()[6] = 0;
        assert!(matches!(
            unpack_store_bundle(bad_mode.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| Ok(())),
            Err(StoreBundleError::Manifest(ManifestError::Mode))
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

        // Exercise the fixed-width probe without allocating multi-GiB payloads.
        // The full prefix and payload still require authentication afterwards.
        let mut probe = [0; BUNDLE_HEADER_LEN];
        probe.copy_from_slice(&bundle.as_slice()[..BUNDLE_HEADER_LEN]);
        for raw in [2_368_511_376u64, 1 << 32, 8 << 30, (8 << 30) + 1] {
            probe[STARTUP_AT + 4..STARTUP_AT + 12].copy_from_slice(&raw.to_le_bytes());
            let header = inspect_store_bundle(&probe).expect("64-bit raw size");
            assert_eq!(header.total_raw_bytes, raw);
            let result = validate_bundle_header(&header, None, StoreBundleLimits::DEFAULT);
            if raw <= 8 << 30 {
                result.expect("within the sysroot budget");
            } else {
                assert!(matches!(result, Err(StoreBundleError::TooLarge { what: "bundle total raw bytes", .. })));
            }
        }

        // A caller cannot remove the format limits by passing integer maxima.
        let loose = StoreBundleLimits { max_segments: u32::MAX, max_total_raw_bytes: u64::MAX };
        let mut oversized = inspect_store_bundle(bundle.as_slice()).expect("bundle header");
        oversized.total_raw_bytes = StoreBundleLimits::DEFAULT.max_total_raw_bytes + 1;
        assert!(matches!(
            validate_bundle_header(&oversized, None, loose),
            Err(StoreBundleError::TooLarge { what: "bundle total raw bytes", .. })
        ));
        oversized.segment_count = StoreBundleLimits::DEFAULT.max_segments + 1;
        oversized.total_raw_bytes = summary.total_raw_bytes;
        assert!(matches!(
            validate_bundle_header(&oversized, None, loose),
            Err(StoreBundleError::TooLarge { what: "bundle segment count", .. })
        ));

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

        // Corrupt the second payload. Atomic verification must not deliver the first.
        let mut forged = bundle.clone();
        let last = forged.len() - 1;
        forged.as_mut_slice()[last] ^= 0x01;
        let mut callbacks = 0usize;
        assert!(unpack_store_bundle(forged.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| {
            callbacks += 1;
            Ok(())
        }).is_err());
        assert_eq!(callbacks, 0);

        // A recomputed manifest with a forged second extent ID authenticates the
        // prefix, but cannot authenticate the reconstructed raw bytes.
        let mut forged = bundle.clone();
        let end = BUNDLE_HEADER_LEN + 2 * BUNDLE_DIR_ENTRY;
        forged.as_mut_slice()[end - 1] ^= 1;
        let table_at = BUNDLE_HEADER_LEN + 2 * SEGMENT_CONTRACT;
        let frame = UnifiedExtentManifest::encode(
            ExtentManifestMode::InlineStream,
            ManifestRole::StoreBundle,
            &forged.as_slice()[MANIFEST_HEADER_LEN..table_at],
            &forged.as_slice()[table_at..end],
        ).expect("recompute forged root");
        forged.as_mut_slice()[..MANIFEST_HEADER_LEN].copy_from_slice(&frame);
        assert!(unpack_store_bundle(forged.as_slice(), StoreBundleLimits::DEFAULT, alloc, |_| {
            callbacks += 1;
            Ok(())
        }).is_err());
        assert_eq!(callbacks, 0);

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
                (EXECUTABLE_PAGE_TAG, b"abc"),
            ],
            alloc,
        );
        let seg2 = make_segment(
            &[
                (EXECUTABLE_PAGE_TAG, b"de"),
                (Tag(3), b"pub mod std { pub fn println() {} }\npub mod std { pub fn println() {} }\n"),
                (Tag(7), b"allocator streaming sysroot record payload"),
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
        let mut expected_records: OwnVec<(ContentId, Tag, OwnVec<u8, _>), _> = OwnVec::new_in(alloc);
        let expect = StoreBundleExpect { digest: Some(summary.digest), meta: Some(meta) };
        let oneshot_hdr = unpack_store_bundle_checked(
            bundle.as_slice(),
            Some(expect),
            StoreBundleLimits::DEFAULT,
            alloc,
            |verified| {
                for (k, t, p) in verified.iter() {
                    expected_records.push((k, t, OwnVec::from_slice_in(p, alloc)));
                }
                Ok(())
            },
        )
        .expect("oneshot unpack");

        // Feed in 17-byte, 4096-byte, and 1-byte chunks: bit-identical records + early header/dir.
        for chunk_size in [17usize, 4096usize, 1usize] {
            let mut dec = StreamBundleDecoder::new_checked(Some(expect), StoreBundleLimits::DEFAULT, alloc)
                .expect("new_checked");
            let mut got_records: OwnVec<(ContentId, Tag, OwnVec<u8, _>), _> = OwnVec::new_in(alloc);
            let mut saw_early_header = false;
            let mut saw_early_dir = false;
            for piece in bundle.as_slice().chunks(chunk_size) {
                let progress = dec
                    .feed_with(piece, |verified| {
                        for (k, t, p) in verified.iter() {
                            got_records.push((k, t, OwnVec::from_slice_in(p, alloc)));
                        }
                        Ok(())
                    })
                    .expect("feed_with");
                if progress.bytes_fed >= crate::wide(BUNDLE_HEADER_LEN) {
                    assert!(progress.header_ready);
                    saw_early_header = true;
                }
                if progress.bytes_fed >= crate::wide(BUNDLE_HEADER_LEN + 2 * BUNDLE_DIR_ENTRY) {
                    assert!(progress.directory_ready);
                    assert_eq!(progress.total_wire_bytes, Some(crate::wide(bundle.len())));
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
        let mut raw_frames: OwnVec<(BundleDirEntry, OwnVec<u8, _>), _> = OwnVec::new_in(alloc);
        for piece in bundle.as_slice().chunks(17) {
            raw_dec
                .feed_raw_segments(piece, |seg_meta, wire| {
                    raw_frames.push((seg_meta, wire));
                    Ok(())
                })
                .expect("feed_raw_segments");
        }
        let raw_hdr = raw_dec.finish().expect("finish raw");
        assert_eq!(raw_hdr.executable_len, 5);
        assert_eq!(raw_hdr, oneshot_hdr);
        assert_eq!(raw_frames.len(), 2);
        let mut par_records: OwnVec<(ContentId, Tag, OwnVec<u8, _>), _> = OwnVec::new_in(alloc);
        for (seg_meta, wire) in &raw_frames {
            let verified = verify_stream_segment(wire.as_slice(), *seg_meta, alloc).expect("verify_stream_segment");
            for (k, t, p) in verified.iter() {
                par_records.push((k, t, OwnVec::from_slice_in(p, alloc)));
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

        // 1. Oversized header rejected after the fixed header BEFORE reading directory or allocating!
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

        // 2. Wrong expected digest/target rejected immediately after the fixed header.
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
        dec.feed_with(&bundle.as_slice()[..bundle.len() - 5], |_| Ok(())).expect("valid partial stream");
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

    fn make_multi_segment_bundle<'a>(
        count: usize,
        alloc: Alloc<'a>,
    ) -> (StoreBundleMeta<'static>, StoreBundleSummary, OwnVec<u8, Alloc<'a>>) {
        let mut segs = LinearGuard::new(with alloc = alloc { CapVec::with_capacity(count) }, |v| v.drop_with(alloc));
        for i in 0..u32::try_from(count).expect("fixture count") {
            let mut spans = OwnVec::with_capacity_in(512, alloc);
            for j in 0..128u32 {
                spans.extend_from_slice(&(i * 10_000 + j * 8).to_le_bytes());
            }
            let mut body = OwnVec::with_capacity_in(512, alloc);
            for _ in 0..16 {
                body.extend_from_slice(b"pub mod sysroot_seg_");
                body.extend_from_slice(&i.to_le_bytes());
                body.extend_from_slice(b" { pub fn item() {} }\n");
            }
            let segment = make_segment(&[(SpanTable::TAG, spans.as_slice()), (Tag(3), body.as_slice())], alloc);
            with alloc = alloc { segs.push(segment); }
        }
        let mut refs = LinearGuard::new(with alloc = alloc { CapVec::with_capacity(count) }, |v| v.drop_with(alloc));
        with alloc = alloc { refs.extend_from_iter(segs.iter().map(|s| s.as_slice())); }
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-11",
            target: "aarch64-apple-darwin",
            cfg: "release",
        };
        let mut bundle = OwnVec::new_in(alloc);
        let summary = pack_store_bundle(meta, refs.as_slice(), &mut bundle, alloc).expect("pack multi-segment bundle");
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
        assert_eq!(prefix.dir_end, crate::wide(exact_prefix_len));
        assert_eq!(prefix.total_wire_bytes, crate::wide(bundle.len()));
        assert_eq!(prefix.entries.len(), 10);
        assert_eq!(bundle_prefix_len(&prefix.header).expect("prefix len"), crate::wide(exact_prefix_len));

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
            Err(StoreBundleError::Manifest(ManifestError::Truncated))
        ));

        // A pinned header alone cannot authorize altered range offsets or extent IDs.
        for pos in [BUNDLE_HEADER_LEN + 32, exact_prefix_len - 1] {
            let mut altered = OwnVec::with_capacity_in(exact_prefix_len, alloc);
            altered.extend_from_slice(&bundle.as_slice()[..exact_prefix_len]);
            altered.as_mut_slice()[pos] ^= 1;
            let pin = Some(StoreBundleExpect { digest: Some(summary.digest), meta: Some(meta) });
            assert!(matches!(
                parse_bundle_prefix_checked(altered.as_slice(), pin, StoreBundleLimits::DEFAULT, alloc),
                Err(StoreBundleError::Manifest(ManifestError::RootMismatch))
            ));
            let mut stream = StreamBundleDecoder::new_checked(pin, StoreBundleLimits::DEFAULT, alloc).expect("stream");
            assert!(matches!(
                stream.feed_raw_segments(altered.as_slice(), |_, _| panic!("unverified payload")),
                Err(StoreBundleError::Manifest(ManifestError::RootMismatch))
            ));
            assert!(stream.directory().is_none());
        }

        // 4) 80% of segments already cached locally (only indices 2 and 7 missing):
        //    proves missing_bytes << total_bytes and range decode matches one-shot unpack!
        let missing_a = prefix.entries.as_slice()[2].digest;
        let missing_b = prefix.entries.as_slice()[7].digest;
        let plan = plan_missing_segment_ranges(
            prefix.entries.as_slice(),
            |entry| entry.digest != missing_a && entry.digest != missing_b,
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
        let mut range_records: OwnVec<(ContentId, Tag, OwnVec<u8, _>), _> = OwnVec::new_in(alloc);
        for range in plan.ranges.as_slice() {
            let fetched = &bundle.as_slice()[usize::try_from(range.start_offset).expect("wire offset")..usize::try_from(range.end_offset).expect("wire offset")];
            for segment in range.split_response(prefix.entries.as_slice(), fetched).expect("exact range") {
                let (_, entry, wire) = segment.expect("directory boundary");
                let verified = verify_and_decode_range_segment(entry, wire, StoreBundleLimits::DEFAULT, alloc)
                    .expect("verify_and_decode_range_segment");
                for (k, t, p) in verified.iter() {
                    range_records.push((k, t, OwnVec::from_slice_in(p, alloc)));
                }
            }
        }
        let mut expected_records: OwnVec<(ContentId, Tag, OwnVec<u8, _>), _> = OwnVec::new_in(alloc);
        unpack_store_bundle(bundle.as_slice(), StoreBundleLimits::DEFAULT, alloc, |verified| {
            if verified.described().digest == missing_a || verified.described().digest == missing_b {
                for (k, t, p) in verified.iter() {
                    expected_records.push((k, t, OwnVec::from_slice_in(p, alloc)));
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
            |d| d.digest != m1 && d.digest != m2 && d.digest != m3,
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
        let split = plan_missing_segment_ranges(entries, |d| d.digest != m2 && d.digest != m4, gap_len - 1, alloc)
            .expect("split ranges");
        assert_eq!(split.ranges.len(), 2);
        assert_eq!(split.ranges.as_slice()[0].segment_indices.as_slice(), &[2]);
        assert_eq!(split.ranges.as_slice()[1].segment_indices.as_slice(), &[4]);

        let bridged = plan_missing_segment_ranges(entries, |d| d.digest != m2 && d.digest != m4, gap_len, alloc)
            .expect("bridged range");
        assert_eq!(bridged.ranges.len(), 1);
        let rb = &bridged.ranges.as_slice()[0];
        assert_eq!(rb.start_offset, entries[2].wire_offset);
        assert_eq!(rb.end_offset, entries[4].wire_end());
        assert_eq!(rb.segment_indices.as_slice(), &[2, 4]);
        assert_eq!(bridged.range_fetch_bytes, entries[2].wire_len + gap_len + entries[4].wire_len);

        for range in [r0, rb] {
            let start = usize::try_from(range.start_offset).expect("start");
            let end = usize::try_from(range.end_offset).expect("end");
            let response = &bundle.as_slice()[start..end];
            assert!(range.split_response(entries, &response[1..]).is_err());
            assert!(range.split_response(entries, &bundle.as_slice()[start..=end]).is_err());
            let mut shifted = range.split_response(&entries[1..], response).expect("exact length");
            assert!(shifted.any(|segment| segment.is_err()));
            let mut segments = range.split_response(entries, response).expect("merged response");
            for &expected in range.segment_indices.as_slice() {
                let (index, entry, wire) = segments.next().expect("missing segment").expect("boundary");
                assert_eq!(index, expected);
                assert_eq!(entry, entries[expected]);
                verify_and_decode_range_segment(entry, wire, StoreBundleLimits::DEFAULT, alloc)
                    .expect("merged segment authenticates");
            }
            assert!(segments.next().is_none());
        }
    }

    #[test]
    fn verify_and_decode_range_segment_rejects_one_bit_tamper_and_forged_digest() {
        let alloc = blaze_own::testing::heap().alloc();
        let (_meta, _summary, bundle) = make_multi_segment_bundle(3, alloc);
        let prefix = parse_bundle_prefix(bundle.as_slice(), StoreBundleLimits::DEFAULT, alloc)
            .expect("parse_bundle_prefix");
        let entry = prefix.entries.as_slice()[1];
        let seg_slice = &bundle.as_slice()[usize::try_from(entry.wire_offset).expect("wire offset")..usize::try_from(entry.wire_end()).expect("wire offset")];

        // Control: unmodified wire slice verifies cleanly.
        let ok = verify_and_decode_range_segment(entry, seg_slice, StoreBundleLimits::DEFAULT, alloc)
            .expect("valid range segment");
        assert_eq!(ok.described().digest, entry.digest);

        // 1) Limit enforced BEFORE decoding.
        let tight = StoreBundleLimits { max_segments: 1, max_total_raw_bytes: entry.extent.len - 1 };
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
        let other_wire = &bundle.as_slice()[usize::try_from(other_entry.wire_offset).expect("wire offset")..usize::try_from(other_entry.wire_end()).expect("wire offset")];
        let forged_entry = BundleDirEntry {
            wire_len: other_entry.wire_len,
            extent: other_entry.extent,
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
