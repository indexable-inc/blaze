//! Segment-packed remote & LAN P2P fetch (`BZPK` v1):
//!
//! 1. [`VerifiedPackIndex`]: proof-carrying, zero-copy reader for a `BZPK` v1 pack index
//!    (`pack-<hex64>`, [`Object::PackIndex`]). Verifies byte length, digest (`PACK_INDEX_DOMAIN`),
//!    magic/version/namespace, segment & record bounds, and strict ascending sort order ONCE
//!    (Rule 74).
//! 2. [`encode_pack_index`]: deterministic, canonical encoder for `BZPK` v1 pack indices.
//! 3. [`PackFetchMachine`]: pure `#![blaze::sans_io]` planner and wave driver that:
//!    - deduplicates overlapping segments and records across multiple `VerifiedPackIndex` closures;
//!    - enforces a hard `wire_bytes_most` budget BEFORE emitting any request (Rule 18);
//!    - chooses per segment between single-GET `BZS1` (`Object::SegmentWire`) and coalesced
//!      `BLPS` byte ranges (`Object::Segment`) by payload density;
//!    - probes LAN P2P peers (`ProbePeers`) FIRST for whole-segment wire fetches and falls over
//!      to origin fetches on peer miss or first peer error (never silently retrying a failed peer);
//!    - verifies every `BZS1` wire segment via [`decode_wire_segment_verified`] and every raw
//!      range record via [`crate::segment::value_digest`] BEFORE handing any bytes to the caller
//!      (Rule 74).

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_cas::plain::Namespace;
use blaze_ids::ContentId;
use blaze_keyed::kind::Tag;
use blaze_keyed::store::{ENTRY, FOOTER, HEADER, SEGMENT_MOST};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, BTreeMap, DropWith, LinearGuard, Vec, replace_linear};

use crate::read::form::{
    COUNT_MOST, Object, PACK_INDEX_DOMAIN, PACK_INDEX_MOST, PACK_RECORDS_MOST, PACK_SEGMENTS_MOST,
    Refused,
};
use crate::read::machine::OriginError;
use crate::wire::{id_at, u32_at, u64_at};
use crate::wire_segment::{WIRE_MIN_LEN, WIRE_MOST, WireSegmentError, decode_wire_segment_verified};

/// Pack index magic bytes (`BZPK`).
pub const PACK_MAGIC: [u8; 4] = *b"BZPK";
/// Pack index format version.
pub const PACK_VERSION: u32 = 1;
/// Fixed header length in bytes.
pub const PACK_HEADER: usize = 64;
/// Fixed segment directory row length in bytes.
pub const PACK_SEG_ROW: usize = 64;
/// Fixed record directory row length in bytes.
pub const PACK_REC_ROW: usize = 80;

/// One segment referenced by a `BZPK` v1 pack index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PackSegment {
    /// Canonical `BLPS` format-3 BLAKE3 segment digest.
    pub segment: ContentId,
    /// Exact raw `BLPS` segment byte length (`seg-<segment>`).
    pub raw_len: u64,
    /// Exact `BZS1` wire segment byte length (`segz-<segment>`).
    pub wire_len: u64,
    /// Byte offset of the `BLPS` index inside `seg-<segment>`.
    pub index_at: u64,
    /// Total records in `seg-<segment>`.
    pub count: u32,
}

/// One record indexed by a `BZPK` v1 pack index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PackRecord {
    /// Content-addressed record key.
    pub key: ContentId,
    /// Expected `crate::segment::value_digest(tag, payload)`.
    pub value_digest: ContentId,
    /// Payload byte offset inside `seg-<segment>`.
    pub offset: u64,
    /// Payload byte length.
    pub len: u32,
    /// Index into the pack's segment table.
    pub seg_idx: u16,
    /// Record kind tag (`blaze_keyed::kind::Tag`).
    pub tag: Tag,
}

/// Why [`encode_pack_index`] refused to build a `BZPK` v1 pack index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PackEncodeError {
    Allocation(AllocFailure),
    OutputLength { expected: u64, actual: usize },
    LocalNamespace,
    TooManySegments { count: usize, most: u32 },
    TooManyRecords { count: usize, most: u32 },
    InvalidSegment { index: usize, what: &'static str },
    InvalidRecord { index: usize, what: &'static str },
    DuplicateSegment { segment: ContentId },
    DuplicateRecord { key: ContentId },
    TooLarge { len: u64, most: u64 },
}

impl fmt::Display for PackEncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PackEncodeError::Allocation(error) => write!(f, "BZPK allocation: {error}"),
            PackEncodeError::OutputLength { expected, actual } => {
                write!(f, "BZPK needs exactly {expected} output bytes, got {actual}")
            }
            PackEncodeError::LocalNamespace => f.write_str("a local namespace has no remote pack"),
            PackEncodeError::TooManySegments { count, most } => {
                write!(f, "BZPK pack has {count} segments, past the {most} bound")
            }
            PackEncodeError::TooManyRecords { count, most } => {
                write!(f, "BZPK pack has {count} records, past the {most} bound")
            }
            PackEncodeError::InvalidSegment { index, what } => {
                write!(f, "BZPK pack segment {index} is invalid: {what}")
            }
            PackEncodeError::InvalidRecord { index, what } => {
                write!(f, "BZPK pack record {index} is invalid: {what}")
            }
            PackEncodeError::DuplicateSegment { segment } => {
                write!(f, "BZPK pack lists duplicate segment {segment}")
            }
            PackEncodeError::DuplicateRecord { key } => {
                write!(f, "BZPK pack lists duplicate record {key}")
            }
            PackEncodeError::TooLarge { len, most } => {
                write!(f, "BZPK pack is {len} bytes, past the {most} bound")
            }
        }
    }
}

impl core::error::Error for PackEncodeError {}

fn validate_segment(seg: &PackSegment) -> Result<(), &'static str> {
    if seg.raw_len > SEGMENT_MOST || seg.raw_len < crate::wide(HEADER + FOOTER) {
        return Err("raw segment length out of bounds");
    }
    if seg.wire_len > WIRE_MOST || seg.wire_len < WIRE_MIN_LEN {
        return Err("wire segment length out of bounds");
    }
    if seg.count > COUNT_MOST {
        return Err("segment record count past COUNT_MOST");
    }
    let Some(end) = seg
        .index_at
        .checked_add(u64::from(seg.count).saturating_mul(crate::wide(ENTRY)))
        .and_then(|v| v.checked_add(crate::wide(FOOTER)))
    else {
        return Err("segment index range overflows");
    };
    if seg.index_at < crate::wide(HEADER) || end != seg.raw_len {
        return Err("segment index does not lie between header and footer");
    }
    Ok(())
}

pub(crate) fn pack_index_len(segments: usize, records: usize) -> Result<usize, PackEncodeError> {
    if segments > crate::index(PACK_SEGMENTS_MOST) {
        return Err(PackEncodeError::TooManySegments { count: segments, most: PACK_SEGMENTS_MOST });
    }
    if records > crate::index(PACK_RECORDS_MOST) {
        return Err(PackEncodeError::TooManyRecords { count: records, most: PACK_RECORDS_MOST });
    }
    let len = crate::wide(PACK_HEADER)
        .saturating_add(crate::wide(segments).saturating_mul(crate::wide(PACK_SEG_ROW)))
        .saturating_add(crate::wide(records).saturating_mul(crate::wide(PACK_REC_ROW)));
    let most = PACK_INDEX_MOST.min(crate::wide(usize::MAX));
    if len > most {
        return Err(PackEncodeError::TooLarge { len, most });
    }
    let Ok(size) = usize::try_from(len) else { return Err(PackEncodeError::TooLarge { len, most }) };
    Ok(size)
}

/// Encodes a canonical `BZPK` v1 pack index into `out`, sorting segments by `segment` digest and
/// records by `key` (remapping `seg_idx` deterministically so caller input order never affects a
/// single output byte, Rule 25). Returns the `PACK_INDEX_DOMAIN` digest (`Object::PackIndex`).
/// Supply exactly `PACK_HEADER + segments.len() * PACK_SEG_ROW + records.len() * PACK_REC_ROW` bytes.
pub fn encode_pack_index(
    namespace: Namespace,
    closure_id: ContentId,
    segments: &[PackSegment],
    records: &[PackRecord],
    out: &mut [u8],
    alloc: Alloc<'_>,
) -> Result<ContentId, PackEncodeError> {
    if namespace == Namespace::LOCAL {
        return Err(PackEncodeError::LocalNamespace);
    }
    let size = pack_index_len(segments.len(), records.len())?;
    let too_many_segments = PackEncodeError::TooManySegments {
        count: segments.len(),
        most: PACK_SEGMENTS_MOST,
    };
    let Ok(segment_count) = u32::try_from(segments.len()) else { return Err(too_many_segments) };
    let too_many_records = PackEncodeError::TooManyRecords {
        count: records.len(),
        most: PACK_RECORDS_MOST,
    };
    let Ok(record_count) = u32::try_from(records.len()) else { return Err(too_many_records) };
    let dimension = PackEncodeError::OutputLength { expected: crate::wide(size), actual: out.len() };
    if out.len() != size {
        return Err(dimension);
    }
    // Sort segments by digest and record old->new index permutation.
    let mut seg_order = LinearGuard::new(
        with alloc = alloc { CapVec::<(ContentId, usize)>::try_with_capacity(segments.len()) }.map_err(PackEncodeError::Allocation)?,
        |v| v.drop_with(alloc),
    );
    for (i, seg) in segments.iter().enumerate() {
        validate_segment(seg)
            .map_err(|what| PackEncodeError::InvalidSegment { index: i, what })?;
        with alloc = alloc { seg_order.push((seg.segment, i)) };
    }
    seg_order.sort_unstable_by_key(|(id, _)| *id);
    for (a, b) in seg_order.iter().zip(seg_order.iter().skip(1)) {
        if a.0 == b.0 {
            return Err(PackEncodeError::DuplicateSegment { segment: a.0 });
        }
    }
    let mut remap = LinearGuard::new(
        with alloc = alloc { CapVec::<u16>::try_with_capacity(segments.len()) }.map_err(PackEncodeError::Allocation)?,
        |v| v.drop_with(alloc),
    );
    with alloc = alloc { remap.resize(segments.len(), 0) };
    for (new_idx, &(_, old_idx)) in seg_order.iter().enumerate() {
        let Ok(new_u16) = u16::try_from(new_idx) else { return Err(too_many_segments) };
        *remap.as_mut_slice().get_mut(old_idx).ok_or(PackEncodeError::InvalidSegment {
            index: old_idx, what: "missing segment remap slot",
        })? = new_u16;
    }

    let mut sorted_recs = LinearGuard::new(
        with alloc = alloc { CapVec::<PackRecord>::try_with_capacity(records.len()) }.map_err(PackEncodeError::Allocation)?,
        |v| v.drop_with(alloc),
    );
    for (i, rec) in records.iter().enumerate() {
        let old_seg_idx = usize::from(rec.seg_idx);
        let Some(seg) = segments.get(old_seg_idx) else {
            return Err(PackEncodeError::InvalidRecord {
                index: i,
                what: "seg_idx out of range",
            });
        };
        let Some(end) = rec.offset.checked_add(u64::from(rec.len)) else {
            return Err(PackEncodeError::InvalidRecord {
                index: i,
                what: "offset + len overflows",
            });
        };
        if rec.offset < crate::wide(HEADER) || end > seg.index_at {
            return Err(PackEncodeError::InvalidRecord {
                index: i,
                what: "payload range lies outside segment payload region",
            });
        }
        let row = PackRecord {
            seg_idx: *remap.get(old_seg_idx).ok_or(PackEncodeError::InvalidRecord {
                index: i, what: "missing segment remap",
            })?,
            ..*rec
        };
        with alloc = alloc { sorted_recs.push(row) };
    }
    sorted_recs.sort_unstable_by_key(|r| r.key);
    for (a, b) in sorted_recs.iter().zip(sorted_recs.iter().skip(1)) {
        if a.key == b.key {
            return Err(PackEncodeError::DuplicateRecord { key: a.key });
        }
    }

    let mut cursor = 0usize;
    let mut emit = |chunk: &[u8]| -> Result<(), PackEncodeError> {
        let end = cursor.checked_add(chunk.len()).ok_or(dimension)?;
        out.get_mut(cursor..end).ok_or(dimension)?.copy_from_slice(chunk);
        cursor = end;
        Ok(())
    };
    emit(&PACK_MAGIC)?;
    emit(&PACK_VERSION.to_le_bytes())?;
    emit(&namespace.0.to_le_bytes())?;
    emit(&segment_count.to_le_bytes())?;
    emit(&record_count.to_le_bytes())?;
    emit(&0u64.to_le_bytes())?;
    emit(&closure_id.0)?;

    for &(_, old_idx) in seg_order.iter() {
        let seg = segments.get(old_idx).ok_or(PackEncodeError::InvalidSegment {
            index: old_idx, what: "missing sorted segment",
        })?;
        emit(&seg.segment.0)?;
        emit(&seg.raw_len.to_le_bytes())?;
        emit(&seg.wire_len.to_le_bytes())?;
        emit(&seg.index_at.to_le_bytes())?;
        emit(&seg.count.to_le_bytes())?;
        emit(&0u32.to_le_bytes())?;
    }

    for rec in sorted_recs.iter() {
        emit(&rec.key.0)?;
        emit(&rec.value_digest.0)?;
        emit(&rec.offset.to_le_bytes())?;
        emit(&rec.len.to_le_bytes())?;
        emit(&rec.seg_idx.to_le_bytes())?;
        emit(&rec.tag.0.to_le_bytes())?;
    }

    if cursor != out.len() {
        return Err(PackEncodeError::OutputLength { expected: crate::wide(cursor), actual: out.len() });
    }
    Ok(ContentId::of(PACK_INDEX_DOMAIN, out))
}

/// Proof-carrying, zero-copy handle to a `BZPK` v1 pack index (Rule 74).
///
/// Only [`VerifiedPackIndex::verify`] constructs one, after verifying:
/// - exact byte length within [`PACK_INDEX_MOST`];
/// - `PACK_INDEX_DOMAIN` BLAKE3 digest against `expected_digest`;
/// - magic (`BZPK`), version (`1`), namespace, reserved words;
/// - every segment's `raw_len`, `wire_len`, `index_at`, `count` bounds and strict ascending order;
/// - every record's `seg_idx`, payload `[offset..offset+len]` inside its segment's payload area,
///   and strict ascending `key` order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedPackIndex<'a> {
    bytes: &'a [u8],
    digest: ContentId,
    namespace: Namespace,
    closure_id: ContentId,
    segments: u32,
    records: u32,
}

impl<'a> VerifiedPackIndex<'a> {
    /// Verifies `bytes` as a canonical `BZPK` v1 pack index for `(expected_digest, expected_namespace)`.
    pub fn verify(
        bytes: &'a [u8],
        expected_digest: ContentId,
        expected_namespace: Namespace,
    ) -> Result<VerifiedPackIndex<'a>, Refused> {
        let object = Object::PackIndex(expected_digest);
        let bad = |what, at| Refused::Malformed { object, what, at };
        let len_u64 = crate::wide(bytes.len());
        if len_u64 > PACK_INDEX_MOST {
            return Err(Refused::TooLarge {
                object,
                what: "a pack index's length",
                len: len_u64,
                most: PACK_INDEX_MOST,
            });
        }
        if bytes.len() < PACK_HEADER {
            return Err(bad("shorter than the 64-byte BZPK header", len_u64));
        }
        if !crate::planted(crate::Plant::SkipPackDigest)
            && ContentId::of(PACK_INDEX_DOMAIN, bytes) != expected_digest
        {
            return Err(Refused::Digest { object });
        }
        if !bytes.starts_with(&PACK_MAGIC) {
            return Err(bad("does not start with `BZPK`", 0));
        }
        let short = bad("truncated pack header", len_u64);
        let version = u32_at(bytes, 4).ok_or(short)?;
        if version != PACK_VERSION {
            return Err(Refused::Format {
                object,
                found: version,
                wanted: PACK_VERSION,
            });
        }
        let found_ns = Namespace(u64_at(bytes, 8).ok_or(short)?);
        if found_ns == Namespace::LOCAL {
            return Err(bad("a local namespace has no remote pack", 8));
        }
        if found_ns != expected_namespace {
            return Err(Refused::Namespace {
                found: found_ns,
                wanted: expected_namespace,
            });
        }
        let segments = u32_at(bytes, 16).ok_or(short)?;
        if segments > PACK_SEGMENTS_MOST {
            return Err(Refused::TooLarge {
                object,
                what: "its segments",
                len: u64::from(segments),
                most: u64::from(PACK_SEGMENTS_MOST),
            });
        }
        let records = u32_at(bytes, 20).ok_or(short)?;
        if records > PACK_RECORDS_MOST {
            return Err(Refused::TooLarge {
                object,
                what: "its records",
                len: u64::from(records),
                most: u64::from(PACK_RECORDS_MOST),
            });
        }
        if u64_at(bytes, 24).ok_or(short)? != 0 {
            return Err(bad("reserved header word is not zero", 24));
        }
        let closure_id = id_at(bytes, 32).ok_or(short)?;

        let segment_count = crate::index(segments);
        let record_count = crate::index(records);
        let segs_len = segment_count.saturating_mul(PACK_SEG_ROW);
        let recs_len = record_count.saturating_mul(PACK_REC_ROW);
        let expected_len = PACK_HEADER.saturating_add(segs_len).saturating_add(recs_len);
        if bytes.len() != expected_len {
            return Err(bad("byte length does not match header counts", len_u64));
        }

        let skip_bounds = crate::planted(crate::Plant::SkipPackBounds);
        let skip_sort = crate::planted(crate::Plant::SkipPackSort);

        // Validate segment table once.
        let mut prev_seg: Option<ContentId> = None;
        for i in 0..segment_count {
            let at = PACK_HEADER + i * PACK_SEG_ROW;
            let row = bytes.get(at..at + PACK_SEG_ROW).ok_or_else(|| bad("truncated segment", crate::wide(at)))?;
            if u32_at(row, 60).ok_or_else(|| bad("truncated segment", crate::wide(at)))? != 0 {
                return Err(bad("segment row reserved word is not zero", crate::wide(at)));
            }
            let seg = decode_seg_row(row).ok_or_else(|| bad("missing segment fields", crate::wide(at)))?;
            if !skip_bounds {
                if let Err(what) = validate_segment(&seg) {
                    return Err(bad(what, crate::wide(at)));
                }
            }
            if !skip_sort && prev_seg.is_some_and(|prev| prev >= seg.segment) {
                return Err(bad("segment rows are not strictly ascending", crate::wide(at)));
            }
            prev_seg = Some(seg.segment);
        }

        // Validate record table once.
        let recs_start = PACK_HEADER + segs_len;
        let mut prev_key: Option<ContentId> = None;
        for i in 0..record_count {
            let at = recs_start + i * PACK_REC_ROW;
            let row = bytes.get(at..at + PACK_REC_ROW).ok_or_else(|| bad("truncated record", crate::wide(at)))?;
            let rec = decode_rec_row(row).ok_or_else(|| bad("missing record fields", crate::wide(at)))?;
            let seg_idx = usize::from(rec.seg_idx);
            if seg_idx >= segment_count {
                return Err(bad("record seg_idx out of segment table bounds", crate::wide(at)));
            }
            if !skip_bounds {
                let seg_at = PACK_HEADER + seg_idx * PACK_SEG_ROW;
                let seg = bytes.get(seg_at..seg_at + PACK_SEG_ROW).and_then(decode_seg_row)
                    .ok_or_else(|| bad("missing referenced segment", crate::wide(seg_at)))?;
                let end = rec.offset.checked_add(u64::from(rec.len));
                if rec.offset < crate::wide(HEADER) || end.map_or(true, |e| e > seg.index_at) {
                    return Err(bad(
                        "record payload lies outside segment payload region",
                        crate::wide(at),
                    ));
                }
            }
            if !skip_sort && prev_key.is_some_and(|prev| prev >= rec.key) {
                return Err(bad("record rows are not strictly ascending", crate::wide(at)));
            }
            prev_key = Some(rec.key);
        }

        Ok(VerifiedPackIndex {
            bytes,
            digest: expected_digest,
            namespace: expected_namespace,
            closure_id,
            segments,
            records,
        })
    }

    pub fn digest(&self) -> ContentId {
        self.digest
    }

    pub fn namespace(&self) -> Namespace {
        self.namespace
    }

    pub fn closure_id(&self) -> ContentId {
        self.closure_id
    }

    pub fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    pub fn segment_count(&self) -> usize {
        crate::index(self.segments)
    }

    pub fn record_count(&self) -> usize {
        crate::index(self.records)
    }

    pub fn segment(&self, index: usize) -> Option<PackSegment> {
        if index >= self.segment_count() {
            return None;
        }
        let at = PACK_HEADER + index * PACK_SEG_ROW;
        self.bytes.get(at..at + PACK_SEG_ROW).and_then(decode_seg_row)
    }

    pub fn record(&self, index: usize) -> Option<PackRecord> {
        if index >= self.record_count() {
            return None;
        }
        let at = PACK_HEADER + self.segment_count() * PACK_SEG_ROW + index * PACK_REC_ROW;
        decode_rec_row(self.bytes.get(at..at + PACK_REC_ROW)?)
    }

    /// Zero-copy binary search for `key` inside this verified pack index.
    pub fn lookup(&self, key: &ContentId) -> Option<PackRecord> {
        self.record(self.record_index(key)?)
    }

    fn record_index(&self, key: &ContentId) -> Option<usize> {
        let recs_start = PACK_HEADER + self.segment_count() * PACK_SEG_ROW;
        let n = self.record_count();
        let (mut lo, mut hi) = (0usize, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let at = recs_start + mid * PACK_REC_ROW;
            let cur = self.bytes.get(at..at + 32)?;
            match cur.cmp(key.0.as_slice()) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(mid),
            }
        }
        None
    }
}

fn decode_seg_row(row: &[u8]) -> Option<PackSegment> {
    Some(PackSegment {
        segment: id_at(row, 0)?,
        raw_len: u64_at(row, 32)?,
        wire_len: u64_at(row, 40)?,
        index_at: u64_at(row, 48)?,
        count: u32_at(row, 56)?,
    })
}

fn decode_rec_row(row: &[u8]) -> Option<PackRecord> {
    let &[lo, hi, tag_lo, tag_hi] = row.get(76..80)? else { return None };
    Some(PackRecord {
        key: id_at(row, 0)?,
        value_digest: id_at(row, 32)?,
        offset: u64_at(row, 64)?,
        len: u32_at(row, 72)?,
        seg_idx: u16::from_le_bytes([lo, hi]),
        tag: Tag(u16::from_le_bytes([tag_lo, tag_hi])),
    })
}

// --- Sans-IO PackFetchMachine ---

/// Explicit bounds and density thresholds for [`PackFetchMachine`] (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PackFetchLimits {
    /// Hard cap on total wire bytes requested across the entire fetch plan.
    pub wire_bytes_most: u64,
    /// Maximum byte length of one coalesced `BLPS` range read.
    pub range_most: u32,
    /// Maximum byte gap between two payloads still merged into one coalesced `BLPS` range.
    pub gap_most: u32,
    /// Density threshold numerator/denominator: choose whole `BZS1` (`Object::SegmentWire`) when
    /// `coalesced_range_bytes * density_den >= wire_len * density_num`.
    /// Default `1 / 2` (50%): once coalesced raw range bytes reach half the compressed wire
    /// segment size (or exceed it), a single compressed `BZS1` GET beats ranged reads.
    pub whole_density_num: u64,
    pub whole_density_den: u64,
    /// Maximum concurrent actions emitted in one wave (also caps LAN `HAVE_SEGZ` probe size <= 32).
    pub in_flight_most: u32,
    /// Per-action deadline from emission time.
    pub ask_ns: u64,
    /// Total fetch deadline from `plan()`/`poll()`.
    pub batch_ns: u64,
}

impl PackFetchLimits {
    pub const DEFAULT: PackFetchLimits = PackFetchLimits {
        wire_bytes_most: 512 << 20,
        range_most: 1 << 20,
        gap_most: 4 << 10,
        whole_density_num: 1,
        whole_density_den: 2,
        in_flight_most: 16,
        ask_ns: 30_000_000_000,
        batch_ns: 120_000_000_000,
    };
}

/// Strategy chosen by [`PackFetchMachine`] for one unique segment.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SegmentStrategy {
    /// Fetch the entire `BZS1` wire segment (`Object::SegmentWire`, LAN P2P first when enabled).
    WireWhole,
    /// Fetch coalesced payload byte ranges from the raw `BLPS` segment (`Object::Segment`).
    RawRanges,
}

/// Summary of the planned fetch returned by [`PackFetchMachine::plan`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PackFetchPlan {
    pub unique_segments: u32,
    pub unique_records: u32,
    pub wire_segments: u32,
    pub range_segments: u32,
    pub coalesced_ranges: u32,
    pub planned_wire_bytes: u64,
}

/// Why [`PackFetchMachine`] stopped or refused a pack/reply (Rule 3, Rule 19).
#[derive(Debug)]
pub enum PackFetchError {
    /// Planning or queuing a transfer exhausted the supplied allocator.
    Allocation(AllocFailure),
    /// Two added packs referenced the same segment digest with conflicting metadata.
    ConflictingSegment { segment: ContentId },
    /// Two added packs referenced the same record key with conflicting value digest or tag.
    ConflictingRecord { key: ContentId },
    /// Total planned wire bytes exceed [`PackFetchLimits::wire_bytes_most`] (refused before IO).
    WireCapExceeded { planned: u64, most: u64 },
    /// A record's length exceeds `range_most` and cannot be fetched under the configured bounds.
    RangeTooLarge { segment: ContentId, len: u64, most: u64 },
    /// Origin failed to serve an object.
    Origin { object: Object, error: OriginError },
    /// Origin answered fewer bytes than expected.
    Short { object: Object, got: u64, wanted: u64 },
    /// Action exceeded its deadline.
    Late { object: Object, waited_ns: u64 },
    /// Wire segment failed `BZS1` decode or canonical `BLPS` digest/metadata verification.
    WireSegment { segment: ContentId, error: WireSegmentError },
    /// Wire segment decoded cleanly but its metadata did not match the pack's segment row.
    WireMetadataMismatch { segment: ContentId },
    /// A ranged payload's `value_digest` did not match the verified pack index.
    PayloadDigestMismatch { segment: ContentId, key: ContentId },
    /// Machine was already planned or called out of order.
    Misuse { what: &'static str },
}

impl fmt::Display for PackFetchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PackFetchError::Allocation(error) => write!(f, "pack fetch allocation: {error}"),
            PackFetchError::ConflictingSegment { segment } => {
                write!(f, "packs disagree on metadata for segment {segment}")
            }
            PackFetchError::ConflictingRecord { key } => {
                write!(f, "packs disagree on value digest or tag for record {key}")
            }
            PackFetchError::WireCapExceeded { planned, most } => {
                write!(f, "planned pack fetch is {planned} wire bytes, past the {most} cap")
            }
            PackFetchError::RangeTooLarge { segment, len, most } => {
                write!(f, "segment {segment} range is {len} bytes, past the {most} cap")
            }
            PackFetchError::Origin { object, error } => {
                write!(f, "{object}: origin failed ({error:?})")
            }
            PackFetchError::Short { object, got, wanted } => {
                write!(f, "{object}: origin answered {got} of {wanted} bytes")
            }
            PackFetchError::Late { object, waited_ns } => {
                write!(f, "{object}: timed out after {} ms", waited_ns / 1_000_000)
            }
            PackFetchError::WireSegment { segment, error } => {
                write!(f, "segz-{segment}: {error}")
            }
            PackFetchError::WireMetadataMismatch { segment } => {
                write!(f, "segz-{segment}: decoded metadata does not match BZPK segment row")
            }
            PackFetchError::PayloadDigestMismatch { segment, key } => {
                write!(f, "seg-{segment}: record {key} failed value_digest verification")
            }
            PackFetchError::Misuse { what } => write!(f, "pack fetch machine misuse: {what}"),
        }
    }
}

impl core::error::Error for PackFetchError {}

/// An action emitted by [`PackFetchMachine::poll`] for the thin driver to execute.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PackAction {
    /// Probe LAN `blaze peer`s for the `WireWhole` segments in `wave_id` (slice indices
    /// `seg_start..seg_end` into [`PackFetchMachine::probe_segments`]).
    ProbePeers {
        wave_id: u32,
        seg_start: u32,
        seg_count: u32,
    },
    /// Fetch whole `BZS1` wire segment from the discovered LAN peer.
    FetchPeerWire {
        id: u32,
        segment: ContentId,
        raw_len: u64,
        wire_len: u64,
        deadline_ns: u64,
    },
    /// Fetch whole `BZS1` wire segment from the remote origin (`Object::SegmentWire`).
    FetchOriginWire {
        id: u32,
        object: Object,
        segment: ContentId,
        raw_len: u64,
        wire_len: u64,
        deadline_ns: u64,
    },
    /// Fetch one coalesced byte range `[at..at+len)` from the raw `BLPS` segment (`Object::Segment`).
    FetchOriginRange {
        id: u32,
        object: Object,
        segment: ContentId,
        at: u64,
        len: u32,
        deadline_ns: u64,
    },
}

/// Polling result from [`PackFetchMachine::poll`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PackPoll {
    /// Driver must execute emitted actions and report completions before `until_ns`.
    Waiting { until_ns: u64 },
    /// Every needed record has been verified and delivered.
    Done,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PlannedRecord {
    key: ContentId,
    value_digest: ContentId,
    offset: u64,
    len: u32,
    tag: Tag,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PlannedRange {
    seg_idx: u32,
    at: u64,
    len: u32,
    rec_start: u32,
    rec_count: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum WireSlotState {
    NeedsProbe,
    Probing,
    PeerPending,
    PeerInFlight,
    OriginPending,
    OriginInFlight,
    Done,
}

struct PlannedSegment {
    meta: PackSegment,
    namespace: Namespace,
    records: CapVec<PlannedRecord>,
    strategy: SegmentStrategy,
    wire_state: WireSlotState,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ActiveKind {
    PeerWire { seg_idx: u32 },
    OriginWire { seg_idx: u32 },
    OriginRange { range_idx: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ActiveSlot {
    id: u32,
    kind: ActiveKind,
    deadline_ns: u64,
}

#[derive(Clone, Copy)]
enum Probe {
    Idle,
    Waiting { wave_id: u32, deadline_ns: u64 },
    Reported { hit_mask: Option<u32>, deadline_ns: u64 },
    Expired { waited_ns: u64 },
}

/// Pure sans-IO fetch planner & state machine over one or more [`VerifiedPackIndex`] closures.
pub struct PackFetchMachine<'a> {
    alloc: Alloc<'a>,
    limits: PackFetchLimits,
    planned: bool,
    lan_enabled: bool,
    peer_disabled: bool,
    segments: CapVec<PlannedSegment>,
    segment_slots: BTreeMap<ContentId, usize, Alloc<'a>>,
    record_slots: BTreeMap<ContentId, (usize, usize), Alloc<'a>>,
    next_wire: usize,
    next_range: usize,
    committed_bytes: u64,
    /// Flattened records referenced by `PlannedRange` slices.
    range_records: CapVec<PlannedRecord>,
    ranges: CapVec<PlannedRange>,
    /// Segment digests for active LAN `ProbePeers` waves (parallel to `probe_seg_indices`).
    probe_digests: CapVec<ContentId>,
    probe_seg_indices: CapVec<u32>,
    probe: Probe,
    next_wave_id: u32,
    next_action_id: u32,
    active: CapVec<ActiveSlot>,
    started_ns: Option<u64>,
    pub stats: PackFetchStats,
}

/// Counters recorded by [`PackFetchMachine`] during execution.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct PackFetchStats {
    pub peer_probes: u32,
    pub peer_wire_hits: u32,
    pub peer_wire_failures: u32,
    pub origin_wire_fetches: u32,
    pub origin_range_fetches: u32,
    pub wire_bytes_received: u64,
    pub records_verified: u32,
}

impl Drop for PackFetchMachine<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        replace_linear(&mut self.segments, CapVec::new())
            .drop_with_fn(alloc, |seg| seg.records.drop_with(alloc));
        replace_linear(&mut self.range_records, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.ranges, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.probe_digests, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.probe_seg_indices, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.active, CapVec::new()).drop_with(alloc);
    }
}

impl<'a> PackFetchMachine<'a> {
    fn segment_id(&self, index: u32) -> Result<ContentId, PackFetchError> {
        self.segments.get(crate::index(index)).map(|s| s.meta.segment)
            .ok_or(PackFetchError::Misuse { what: "missing planned segment" })
    }

    pub fn new(limits: PackFetchLimits, alloc: Alloc<'a>) -> PackFetchMachine<'a> {
        PackFetchMachine {
            alloc,
            limits,
            planned: false,
            lan_enabled: false,
            peer_disabled: false,
            segments: CapVec::new(),
            segment_slots: BTreeMap::new_in(alloc),
            record_slots: BTreeMap::new_in(alloc),
            next_wire: 0,
            next_range: 0,
            committed_bytes: 0,
            range_records: CapVec::new(),
            ranges: CapVec::new(),
            probe_digests: CapVec::new(),
            probe_seg_indices: CapVec::new(),
            probe: Probe::Idle,
            next_wave_id: 1,
            next_action_id: 1,
            active: CapVec::new(),
            started_ns: None,
            stats: PackFetchStats::default(),
        }
    }

    /// Adds a verified pack closure to the fetch set, deduplicating overlapping segments and
    /// records across all added packs. If `needed_keys` is `Some(keys)`, only records whose key
    /// appears in `keys` are scheduled; if `None`, all records in `pack` are scheduled.
    /// The combined plan holds at most `PACK_RECORDS_MOST` unique records.
    pub fn add_pack(
        &mut self,
        pack: VerifiedPackIndex<'_>,
        needed_keys: Option<&[ContentId]>,
    ) -> Result<(), PackFetchError> {
        if self.planned {
            return Err(PackFetchError::Misuse {
                what: "cannot call add_pack after plan()",
            });
        }
        if self.segments.first().is_some_and(|s| s.namespace != pack.namespace()) {
            return Err(PackFetchError::Misuse { what: "mixed pack namespaces" });
        }
        // All rows in one verified pack have unique keys. Validate against prior
        // packs before committing any rows, so a conflict cannot install a prefix.
        let alloc = self.alloc;
        let mut additions = LinearGuard::new(CapVec::<(u16, PlannedRecord)>::new(), |v| v.drop_with(alloc));
        let mut select = |rec: PackRecord| -> Result<(), PackFetchError> {
            let meta = pack.segment(usize::from(rec.seg_idx))
                .ok_or(PackFetchError::Misuse { what: "record references missing pack segment" })?;
            if let Some(&slot) = self.segment_slots.get(&meta.segment) {
                if self.segments.get(slot).ok_or(PackFetchError::Misuse { what: "missing planned segment" })?.meta != meta {
                    return Err(PackFetchError::ConflictingSegment { segment: meta.segment });
                }
            }
            let row = PlannedRecord {
                key: rec.key,
                value_digest: rec.value_digest,
                offset: rec.offset,
                len: rec.len,
                tag: rec.tag,
            };
            if let Some(&(slot, at)) = self.record_slots.get(&rec.key) {
                let seg = self.segments.get(slot).ok_or(PackFetchError::Misuse { what: "missing planned segment" })?;
                let existing = seg.records.get(at).ok_or(PackFetchError::Misuse { what: "missing planned record" })?;
                if existing.value_digest != row.value_digest || existing.tag != row.tag
                    || existing.len != row.len || (seg.meta == meta && existing.offset != row.offset)
                {
                    return Err(PackFetchError::ConflictingRecord { key: rec.key });
                }
            } else {
                if self.record_slots.len().saturating_add(additions.len()) >= crate::index(PACK_RECORDS_MOST) {
                    return Err(PackFetchError::Misuse { what: "combined pack record limit exceeded" });
                }
                with alloc = alloc { additions.try_push((rec.seg_idx, row)) }
                    .map_err(|error| PackFetchError::Allocation(error.why))?;
            }
            Ok(())
        };
        if let Some(keys) = needed_keys {
            // Bound scratch by verified rows even for a large, duplicate-heavy filter.
            let mut selected = LinearGuard::new(
                with alloc = alloc { CapVec::try_from_elem(false, pack.record_count()) }
                    .map_err(PackFetchError::Allocation)?,
                |v| v.drop_with(alloc),
            );
            for key in keys {
                if let Some(i) = pack.record_index(key) {
                    *selected.as_mut_slice().get_mut(i)
                        .ok_or(PackFetchError::Misuse { what: "missing selection slot" })? = true;
                }
            }
            for (i, &wanted) in selected.iter().enumerate() {
                if wanted {
                    select(pack.record(i).ok_or(PackFetchError::Misuse { what: "missing pack record" })?)?;
                }
            }
        } else {
            for i in 0..pack.record_count() {
                select(pack.record(i).ok_or(PackFetchError::Misuse { what: "missing pack record" })?)?;
            }
        }
        let prior_segments = self.segments.len();
        let commit = additions.iter().try_for_each(|&(seg_idx, row)| -> Result<(), PackFetchError> {
            let meta = pack.segment(usize::from(seg_idx))
                .ok_or(PackFetchError::Misuse { what: "missing selected pack segment" })?;
            let slot = match self.segment_slots.get(&meta.segment) {
                Some(&idx) => idx,
                None => {
                    let idx = self.segments.len();
                    with alloc = alloc { self.segments.try_reserve(1) }.map_err(PackFetchError::Allocation)?;
                    self.segment_slots.try_insert(meta.segment, idx)
                        .map_err(|error| PackFetchError::Allocation(error.why))?;
                    with alloc = self.alloc {
                        self.segments.push(PlannedSegment {
                            meta,
                            namespace: pack.namespace(),
                            records: CapVec::new(),
                            strategy: SegmentStrategy::RawRanges,
                            wire_state: WireSlotState::OriginPending,
                        });
                    }
                    idx
                }
            };
            let seg = self.segments.as_mut_slice().get_mut(slot).ok_or(PackFetchError::Misuse { what: "missing planned segment" })?;
            let records = &mut seg.records;
            with alloc = alloc { records.try_reserve(1) }.map_err(PackFetchError::Allocation)?;
            self.record_slots.try_insert(row.key, (slot, records.len()))
                .map_err(|error| PackFetchError::Allocation(error.why))?;
            with alloc = alloc { records.push(row) };
            Ok(())
        });
        if let Err(error) = commit {
            // These keys were absent before this pack. Undo committed rows in reverse
            // order, then release only the segment tables created for this pack.
            for (_, row) in additions.iter().rev() {
                if let Some((slot, at)) = self.record_slots.remove(&row.key) {
                    let seg = self.segments.as_mut_slice().get_mut(slot)
                        .ok_or(PackFetchError::Misuse { what: "missing segment during pack rollback" })?;
                    seg.records.truncate(at);
                }
            }
            while self.segments.len() > prior_segments {
                let seg = self.segments.pop()
                    .ok_or(PackFetchError::Misuse { what: "missing appended pack segment" })?;
                seg.records.drop_with(alloc);
                self.segment_slots.remove(&seg.meta.segment)
                    .ok_or(PackFetchError::Misuse { what: "missing segment slot during pack rollback" })?;
            }
            return Err(error);
        }
        Ok(())
    }

    /// Finalizes the fetch plan: coalesces byte ranges per segment, selects `WireWhole` (`BZS1`)
    /// vs `RawRanges` (`BLPS`) by density, and enforces [`PackFetchLimits::wire_bytes_most`]
    /// BEFORE emitting any action (Rule 18).
    pub fn plan(&mut self, lan_enabled: bool) -> Result<PackFetchPlan, PackFetchError> {
        if self.planned {
            return Err(PackFetchError::Misuse {
                what: "plan() called twice",
            });
        }
        self.lan_enabled = lan_enabled;
        self.ranges.clear();
        self.range_records.clear();

        let mut summary = PackFetchPlan {
            unique_segments: 0,
            unique_records: 0,
            wire_segments: 0,
            range_segments: 0,
            coalesced_ranges: 0,
            planned_wire_bytes: 0,
        };

        let gap_most = u64::from(self.limits.gap_most);
        let range_most = u64::from(self.limits.range_most);
        let den = self.limits.whole_density_den.max(1);
        let num = self.limits.whole_density_num;

        // Temporary coalescing buffer per segment.
        let alloc = self.alloc;
        let mut by_off = LinearGuard::new(CapVec::<PlannedRecord>::new(), |v| v.drop_with(alloc));
        let mut seg_ranges = LinearGuard::new(CapVec::<(u64, u32, usize, usize)>::new(), |v| v.drop_with(alloc));

        for (seg_idx, seg) in self.segments.iter_mut().enumerate() {
            if seg.records.is_empty() {
                seg.wire_state = WireSlotState::Done;
                continue;
            }
            summary.unique_segments = summary.unique_segments.saturating_add(1);
            summary.unique_records = summary
                .unique_records
                .saturating_add(u32::try_from(seg.records.len()).unwrap_or(u32::MAX));

            by_off.clear();
            with alloc = alloc { by_off.try_extend_from_slice(seg.records.as_slice()) }
                .map_err(PackFetchError::Allocation)?;
            by_off.sort_unstable_by_key(|r| (r.offset, r.key));
            // Distinct keys cannot claim the same payload bytes. Otherwise a
            // single range could expand into arbitrarily many callback writes.
            if crate::wide(by_off.len()) > u64::from(seg.meta.count) {
                return Err(PackFetchError::ConflictingSegment { segment: seg.meta.segment });
            }

            // Coalesce payload ranges sorted by offset.
            seg_ranges.clear();
            let mut coalesced_bytes: u64 = 0;
            let mut cur_start: u64 = 0;
            let mut cur_end: u64 = 0;
            let mut cur_rec_lo: usize = 0;
            let mut has_cur = false;
            let mut any_exceeds_range = false;
            let mut occupied_end = 0;

            for (i, rec) in by_off.iter().enumerate() {
                let rec_len = u64::from(rec.len);
                // Empty records occupy no bytes, even within a nonempty range.
                let rec_end = rec.offset.saturating_add(rec_len);
                if rec_len != 0 {
                    if rec.offset < occupied_end {
                        return Err(PackFetchError::ConflictingSegment { segment: seg.meta.segment });
                    }
                    occupied_end = rec_end;
                }
                if rec_len > range_most {
                    any_exceeds_range = true;
                }
                if !has_cur {
                    cur_start = rec.offset;
                    cur_end = rec_end;
                    cur_rec_lo = i;
                    has_cur = true;
                } else {
                    let gap = rec.offset.saturating_sub(cur_end);
                    let merged_end = cur_end.max(rec_end);
                    let merged_len = merged_end.saturating_sub(cur_start);
                    if gap <= gap_most && merged_len <= range_most {
                        cur_end = merged_end;
                    } else {
                        let span = cur_end.saturating_sub(cur_start);
                        coalesced_bytes = coalesced_bytes.saturating_add(span);
                        with alloc = self.alloc {
                            seg_ranges.try_push((
                                cur_start,
                                u32::try_from(span).unwrap_or(u32::MAX),
                                cur_rec_lo,
                                i - cur_rec_lo,
                            )).map_err(|error| PackFetchError::Allocation(error.why))?;
                        }
                        cur_start = rec.offset;
                        cur_end = rec_end;
                        cur_rec_lo = i;
                    }
                }
            }
            if has_cur {
                let span = cur_end.saturating_sub(cur_start);
                coalesced_bytes = coalesced_bytes.saturating_add(span);
                with alloc = self.alloc {
                    seg_ranges.try_push((
                        cur_start,
                        u32::try_from(span).unwrap_or(u32::MAX),
                        cur_rec_lo,
                        by_off.len() - cur_rec_lo,
                    )).map_err(|error| PackFetchError::Allocation(error.why))?;
                }
            }

            // Density rule: choose `WireWhole` (`BZS1`) if coalesced raw ranges are dense relative
            // to the compressed wire segment length, or if a single record exceeds `range_most`
            // while fitting in the wire segment.
            let lhs = u128::from(coalesced_bytes).saturating_mul(u128::from(den));
            let rhs = u128::from(seg.meta.wire_len).saturating_mul(u128::from(num));
            // HTTP cannot express an empty range. A zero-length payload can
            // share a nonempty range, but an isolated one needs the wire object.
            let use_wire = any_exceeds_range || lhs >= rhs || coalesced_bytes >= seg.meta.wire_len
                || seg_ranges.iter().any(|range| range.1 == 0);

            if use_wire {
                seg.strategy = SegmentStrategy::WireWhole;
                seg.wire_state = if lan_enabled {
                    WireSlotState::NeedsProbe
                } else {
                    WireSlotState::OriginPending
                };
                summary.wire_segments = summary.wire_segments.saturating_add(1);
                summary.planned_wire_bytes = summary
                    .planned_wire_bytes
                    .saturating_add(seg.meta.wire_len);
            } else {
                seg.strategy = SegmentStrategy::RawRanges;
                seg.wire_state = WireSlotState::Done;
                summary.range_segments = summary.range_segments.saturating_add(1);
                summary.planned_wire_bytes =
                    summary.planned_wire_bytes.saturating_add(coalesced_bytes);
                let rec_base = self.range_records.len();
                with alloc = alloc {
                    self.range_records.try_extend_from_slice(by_off.as_slice()).map_err(PackFetchError::Allocation)?;
                    self.ranges.try_reserve(seg_ranges.len()).map_err(PackFetchError::Allocation)?;
                }
                for &(at, len, rel_lo, count) in seg_ranges.iter() {
                    if u64::from(len) > range_most {
                        return Err(PackFetchError::RangeTooLarge {
                            segment: seg.meta.segment,
                            len: u64::from(len),
                            most: range_most,
                        });
                    }
                    with alloc = self.alloc {
                        self.ranges.push(PlannedRange {
                            seg_idx: u32::try_from(seg_idx).unwrap_or(u32::MAX),
                            at,
                            len,
                            rec_start: u32::try_from(rec_base + rel_lo).unwrap_or(u32::MAX),
                            rec_count: u32::try_from(count).unwrap_or(u32::MAX),
                        });
                    }
                    summary.coalesced_ranges = summary.coalesced_ranges.saturating_add(1);
                }
            }
        }

        if summary.planned_wire_bytes > self.limits.wire_bytes_most {
            return Err(PackFetchError::WireCapExceeded {
                planned: summary.planned_wire_bytes,
                most: self.limits.wire_bytes_most,
            });
        }

        // Only wire delivery needs key order. Freeze after the last fallible
        // planning step, since add_pack can still run after a refused plan.
        self.record_slots.clear();
        for seg in self.segments.iter_mut() {
            if seg.strategy == SegmentStrategy::WireWhole {
                seg.records.sort_unstable_by_key(|row| row.key);
            }
        }
        self.committed_bytes = summary.planned_wire_bytes;
        self.planned = true;
        Ok(summary)
    }

    /// Strategy chosen for segment `segment` after [`PackFetchMachine::plan`].
    pub fn strategy_of(&self, segment: &ContentId) -> Option<SegmentStrategy> {
        let idx = *self.segment_slots.get(segment)?;
        Some(self.segments.get(idx)?.strategy)
    }

    /// Segment digests for an emitted [`PackAction::ProbePeers`].
    pub fn probe_segments(&self, seg_start: u32, seg_count: u32) -> &[ContentId] {
        let (start, count) = (crate::index(seg_start), crate::index(seg_count));
        let end = start.saturating_add(count);
        self.probe_digests.as_slice().get(start..end).unwrap_or(&[])
    }

    /// Advances the machine at `now_ns`, emitting bounded concurrent actions into `out`.
    pub fn poll(
        &mut self,
        now_ns: u64,
        out: &mut Vec<PackAction, Alloc<'_>>,
    ) -> Result<PackPoll, PackFetchError> {
        if !self.planned {
            return Err(PackFetchError::Misuse {
                what: "poll() called before plan()",
            });
        }
        let started = *self.started_ns.get_or_insert(now_ns);
        let batch_deadline = started.saturating_add(self.limits.batch_ns);

        // 1. Expire any timed-out active transfers (Rule 18).
        for slot in self.active.iter() {
            if now_ns >= slot.deadline_ns {
                let object = match slot.kind {
                    ActiveKind::PeerWire { seg_idx } | ActiveKind::OriginWire { seg_idx } => {
                        Object::SegmentWire(self.segment_id(seg_idx)?)
                    }
                    ActiveKind::OriginRange { range_idx } => {
                        let r = self.ranges.get(crate::index(range_idx)).ok_or(PackFetchError::Misuse { what: "missing planned range" })?;
                        Object::Segment(self.segment_id(r.seg_idx)?)
                    }
                };
                return Err(PackFetchError::Late {
                    object,
                    waited_ns: now_ns.saturating_sub(started),
                });
            }
        }

        let cap = crate::index(self.limits.in_flight_most.max(1)).min(32);

        // The driver reports a mask without a timestamp. Only this next clock
        // sample can authorize routing the wave, even for a synchronous probe.
        match self.probe {
            Probe::Idle => {}
            Probe::Waiting { deadline_ns, .. } | Probe::Reported { deadline_ns, .. }
                if now_ns >= deadline_ns =>
            {
                let waited_ns = now_ns.saturating_sub(started);
                self.probe = Probe::Expired { waited_ns };
                return Err(self.late_probe(waited_ns));
            }
            Probe::Expired { waited_ns } => return Err(self.late_probe(waited_ns)),
            Probe::Waiting { deadline_ns, .. } => {
                return Ok(PackPoll::Waiting { until_ns: deadline_ns });
            }
            Probe::Reported { hit_mask, .. } => {
                self.probe = Probe::Idle;
                self.route_probe(hit_mask)?;
            }
        }

        while self.segments.get(self.next_wire).is_some_and(|seg| seg.wire_state == WireSlotState::Done)
        {
            self.next_wire += 1;
        }
        let ask_deadline = now_ns.saturating_add(self.limits.ask_ns).min(batch_deadline);
        if now_ns >= ask_deadline {
            let pending = if let Some(seg) = self.segments.get(self.next_wire) {
                Some(Object::SegmentWire(seg.meta.segment))
            } else if let Some(r) = self.ranges.get(self.next_range) {
                Some(Object::Segment(self.segment_id(r.seg_idx)?))
            } else {
                None
            };
            if let Some(object) = pending {
                return Err(PackFetchError::Late {
                    object,
                    waited_ns: now_ns.saturating_sub(started),
                });
            }
        }
        if self.lan_enabled && !self.peer_disabled && self.active.is_empty()
            && self.segments.get(self.next_wire).is_some_and(|s| s.wire_state == WireSlotState::NeedsProbe)
        {
            self.probe_digests.clear();
            self.probe_seg_indices.clear();
            // Reserve the complete wave before changing any segment to Probing.
            let slots = cap.min(self.segments.len().saturating_sub(self.next_wire));
            out.try_reserve(1).map_err(PackFetchError::Allocation)?;
            with alloc = self.alloc {
                self.probe_digests.try_reserve(slots).map_err(PackFetchError::Allocation)?;
                self.probe_seg_indices.try_reserve(slots).map_err(PackFetchError::Allocation)?;
            }
            for (idx, seg) in self.segments.iter_mut().enumerate().skip(self.next_wire) {
                if seg.strategy == SegmentStrategy::WireWhole
                    && seg.wire_state == WireSlotState::NeedsProbe
                {
                    seg.wire_state = WireSlotState::Probing;
                    with alloc = self.alloc { self.probe_digests.push(seg.meta.segment) };
                    with alloc = self.alloc { self.probe_seg_indices.push(u32::try_from(idx).unwrap_or(u32::MAX)) };
                    if self.probe_digests.len() >= cap {
                        break;
                    }
                }
            }
            if !self.probe_digests.is_empty() {
                let wave_id = self.next_wave_id;
                self.next_wave_id = self.next_wave_id.saturating_add(1);
                self.probe = Probe::Waiting { wave_id, deadline_ns: ask_deadline };
                self.stats.peer_probes = self.stats.peer_probes.saturating_add(1);
                out.push(PackAction::ProbePeers {
                    wave_id,
                    seg_start: 0,
                    seg_count: u32::try_from(self.probe_digests.len()).unwrap_or(u32::MAX),
                });
                return Ok(PackPoll::Waiting { until_ns: ask_deadline });
            }
        }

        // Each new transfer commits one active slot and one driver action. Neither
        // queue may grow after the first action is committed to this poll.
        let pending = self.segments.len().saturating_sub(self.next_wire)
            .saturating_add(self.ranges.len().saturating_sub(self.next_range));
        let slots = cap.saturating_sub(self.active.len()).min(pending);
        out.try_reserve(slots).map_err(PackFetchError::Allocation)?;
        with alloc = self.alloc { self.active.try_reserve(slots) }.map_err(PackFetchError::Allocation)?;
        while self.next_wire < self.segments.len() && self.active.len() < cap {
            let idx = self.next_wire;
            let seg = self.segments.as_mut_slice().get_mut(idx).ok_or(PackFetchError::Misuse { what: "missing planned segment" })?;
            match seg.wire_state {
                WireSlotState::PeerPending if !self.peer_disabled => {
                    let id = self.next_action_id;
                    self.next_action_id = self.next_action_id.saturating_add(1);
                    seg.wire_state = WireSlotState::PeerInFlight;
                    with alloc = self.alloc {
                        self.active.push(ActiveSlot {
                            id,
                            kind: ActiveKind::PeerWire {
                                seg_idx: u32::try_from(idx).unwrap_or(u32::MAX),
                            },
                            deadline_ns: ask_deadline,
                        });
                    }
                    out.push(PackAction::FetchPeerWire {
                        id,
                        segment: seg.meta.segment,
                        raw_len: seg.meta.raw_len,
                        wire_len: seg.meta.wire_len,
                        deadline_ns: ask_deadline,
                    });
                }
                WireSlotState::PeerPending | WireSlotState::OriginPending => {
                    let id = self.next_action_id;
                    self.next_action_id = self.next_action_id.saturating_add(1);
                    seg.wire_state = WireSlotState::OriginInFlight;
                    with alloc = self.alloc {
                        self.active.push(ActiveSlot {
                            id,
                            kind: ActiveKind::OriginWire {
                                seg_idx: u32::try_from(idx).unwrap_or(u32::MAX),
                            },
                            deadline_ns: ask_deadline,
                        });
                    }
                    out.push(PackAction::FetchOriginWire {
                        id,
                        object: Object::SegmentWire(seg.meta.segment),
                        segment: seg.meta.segment,
                        raw_len: seg.meta.raw_len,
                        wire_len: seg.meta.wire_len,
                        deadline_ns: ask_deadline,
                    });
                }
                WireSlotState::NeedsProbe | WireSlotState::Probing => break,
                WireSlotState::PeerInFlight | WireSlotState::OriginInFlight | WireSlotState::Done => {}
            }
            self.next_wire += 1;
        }

        while self.next_range < self.ranges.len() && self.active.len() < cap {
            let idx = self.next_range;
            self.next_range += 1;
            let range = self.ranges.get(idx).ok_or(PackFetchError::Misuse { what: "missing planned range" })?;
            let id = self.next_action_id;
            self.next_action_id = self.next_action_id.saturating_add(1);
            let segment = self.segment_id(range.seg_idx)?;
            with alloc = self.alloc {
                self.active.push(ActiveSlot {
                    id,
                    kind: ActiveKind::OriginRange {
                        range_idx: u32::try_from(idx).unwrap_or(u32::MAX),
                    },
                    deadline_ns: ask_deadline,
                });
            }
            out.push(PackAction::FetchOriginRange {
                id,
                object: Object::Segment(segment),
                segment,
                at: range.at,
                len: range.len,
                deadline_ns: ask_deadline,
            });
        }

        match self.active.iter().map(|a| a.deadline_ns).min() {
            Some(until_ns) => Ok(PackPoll::Waiting { until_ns }),
            None => Ok(PackPoll::Done),
        }
    }

    /// Reports the bitmask of `probe_segments` held by a LAN peer for `wave_id`.
    /// The next poll must precede the original probe deadline to apply this report.
    /// Passing `None` (no peer answered or probe failed) disables LAN peer probing for the
    /// remainder of this fetch and routes the probed wave to the origin.
    pub fn peer_probed(&mut self, wave_id: u32, hit_mask: Option<u32>) -> Result<(), PackFetchError> {
        match self.probe {
            Probe::Waiting { wave_id: expected, deadline_ns } if expected == wave_id => {
                self.probe = Probe::Reported { hit_mask, deadline_ns };
                Ok(())
            }
            Probe::Expired { waited_ns } => Err(self.late_probe(waited_ns)),
            Probe::Idle | Probe::Waiting { .. } | Probe::Reported { .. } => {
                Err(PackFetchError::Misuse {
                    what: "peer_probed for unknown or inactive wave_id",
                })
            }
        }
    }

    fn late_probe(&self, waited_ns: u64) -> PackFetchError {
        match self.probe_digests.first() {
            Some(&segment) => PackFetchError::Late { object: Object::SegmentWire(segment), waited_ns },
            None => PackFetchError::Misuse { what: "expired probe has no segments" },
        }
    }

    fn route_probe(&mut self, hit_mask: Option<u32>) -> Result<(), PackFetchError> {
        match hit_mask {
            Some(mask) => {
                for (bit, &seg_idx) in self.probe_seg_indices.iter().enumerate() {
                    let seg = self.segments.as_mut_slice().get_mut(crate::index(seg_idx)).ok_or(PackFetchError::Misuse { what: "missing planned segment" })?;
                    if bit < 32 && (mask & (1u32 << bit)) != 0 {
                        seg.wire_state = WireSlotState::PeerPending;
                    } else {
                        seg.wire_state = WireSlotState::OriginPending;
                    }
                }
            }
            None => {
                self.peer_disabled = true;
                for &seg_idx in self.probe_seg_indices.iter() {
                    self.segments.as_mut_slice().get_mut(crate::index(seg_idx))
                        .ok_or(PackFetchError::Misuse { what: "missing probed segment" })?.wire_state = WireSlotState::OriginPending;
                }
                for seg in self.segments.iter_mut() {
                    if seg.strategy == SegmentStrategy::WireWhole
                        && matches!(seg.wire_state, WireSlotState::NeedsProbe | WireSlotState::PeerPending)
                    {
                        seg.wire_state = WireSlotState::OriginPending;
                    }
                }
            }
        }
        Ok(())
    }

    /// Delivers raw `BZS1` wire bytes for a `FetchPeerWire` or `FetchOriginWire` action `id`,
    /// verifying the full canonical `BLPS` BLAKE3 digest and metadata ONCE via
    /// [`decode_wire_segment_verified`] before invoking `on_record(key, tag, payload)` for each
    /// needed record in that segment (Rule 74).
    ///
    /// On a LAN peer failure or corrupt wire bytes from a peer, turns off LAN peer acceleration
    /// for the rest of the fetch and schedules that segment from the origin (never silently
    /// retrying the peer). On an origin failure or corrupt origin bytes, returns `Err`.
    pub fn wire_received(
        &mut self,
        id: u32,
        bytes: Result<&[u8], OriginError>,
        now_ns: u64,
        mut on_record: impl FnMut(ContentId, Tag, &[u8]),
    ) -> Result<(), PackFetchError> {
        let Some(pos) = self.active.iter().position(|slot| slot.id == id) else {
            return Err(PackFetchError::Misuse {
                what: "wire_received for unknown action id",
            });
        };
        let slot = *self.active.get(pos).ok_or(PackFetchError::Misuse { what: "missing active transfer" })?;
        let (is_peer, seg_idx) = match slot.kind {
            ActiveKind::PeerWire { seg_idx } => (true, crate::index(seg_idx)),
            ActiveKind::OriginWire { seg_idx } => (false, crate::index(seg_idx)),
            ActiveKind::OriginRange { .. } => {
                return Err(PackFetchError::Misuse {
                    what: "wire_received called for range action id",
                });
            }
        };
        let seg = self.segments.as_mut_slice().get_mut(seg_idx).ok_or(PackFetchError::Misuse { what: "missing planned segment" })?;
        let meta = seg.meta;
        let expected_ns = seg.namespace;
        let object = Object::SegmentWire(meta.segment);

        let wire = match bytes {
            Ok(b) if crate::wide(b.len()) == meta.wire_len => {
                if now_ns >= slot.deadline_ns {
                    if is_peer {
                        return self.disable_peer_and_route_origin(seg_idx, pos);
                    }
                    return Err(PackFetchError::Late {
                        object,
                        waited_ns: now_ns.saturating_sub(self.started_ns.unwrap_or(now_ns)),
                    });
                }
                b
            }
            Ok(b) => {
                if is_peer {
                    return self.disable_peer_and_route_origin(seg_idx, pos);
                }
                return Err(PackFetchError::Short {
                    object,
                    got: crate::wide(b.len()),
                    wanted: meta.wire_len,
                });
            }
            Err(error) => {
                if is_peer {
                    return self.disable_peer_and_route_origin(seg_idx, pos);
                }
                return Err(PackFetchError::Origin { object, error });
            }
        };

        let verified = match decode_wire_segment_verified(wire, meta.raw_len, self.alloc) {
            Ok(v) => v,
            Err(error) => {
                if is_peer {
                    return self.disable_peer_and_route_origin(seg_idx, pos);
                }
                return Err(PackFetchError::WireSegment {
                    segment: meta.segment,
                    error,
                });
            }
        };
        let desc = verified.described();
        if desc.digest != meta.segment
            || desc.count != meta.count
            || desc.index_at != meta.index_at
            || desc.namespace != expected_ns
        {
            if is_peer {
                return self.disable_peer_and_route_origin(seg_idx, pos);
            }
            return Err(PackFetchError::WireMetadataMismatch {
                segment: meta.segment,
            });
        }

        // Verify ALL needed records BEFORE delivering any to `on_record` (Rule 74).
        let needed = seg.records.as_slice();
        let mut matched_needed = 0usize;
        for (key, tag, payload) in verified.iter() {
            if let Ok(at) = needed.binary_search_by_key(&key, |r| r.key) {
                let want = needed.get(at).ok_or(PackFetchError::Misuse { what: "missing needed record" })?;
                if want.tag != tag || crate::wide(payload.len()) != u64::from(want.len)
                    || crate::segment::value_digest(tag, payload) != want.value_digest
                {
                    if is_peer {
                        return self.disable_peer_and_route_origin(seg_idx, pos);
                    }
                    return Err(PackFetchError::PayloadDigestMismatch {
                        segment: meta.segment,
                        key,
                    });
                }
                matched_needed += 1;
            }
        }
        if matched_needed != needed.len() {
            if is_peer {
                return self.disable_peer_and_route_origin(seg_idx, pos);
            }
            return Err(PackFetchError::WireMetadataMismatch {
                segment: meta.segment,
            });
        }
        for (key, tag, payload) in verified.iter() {
            if needed.binary_search_by_key(&key, |r| r.key).is_ok() {
                on_record(key, tag, payload);
                self.stats.records_verified = self.stats.records_verified.saturating_add(1);
            }
        }

        self.active.remove_shift(pos);
        seg.wire_state = WireSlotState::Done;
        self.stats.wire_bytes_received = self
            .stats
            .wire_bytes_received
            .saturating_add(crate::wide(wire.len()));
        if is_peer {
            self.stats.peer_wire_hits = self.stats.peer_wire_hits.saturating_add(1);
        } else {
            self.stats.origin_wire_fetches = self.stats.origin_wire_fetches.saturating_add(1);
        }
        Ok(())
    }

    fn disable_peer_and_route_origin(
        &mut self,
        failed_seg_idx: usize,
        pos: usize,
    ) -> Result<(), PackFetchError> {
        // The peer request already spent the segment's planned allowance.
        let failed = self.segments.as_mut_slice().get_mut(failed_seg_idx).ok_or(PackFetchError::Misuse { what: "missing planned segment" })?;
        let extra = failed.meta.wire_len;
        let most = self.limits.wire_bytes_most;
        self.committed_bytes = self.committed_bytes.checked_add(extra)
            .filter(|&total| total <= most)
            .ok_or(PackFetchError::WireCapExceeded {
                planned: self.committed_bytes.saturating_add(extra),
                most,
            })?;
        self.active.remove_shift(pos);
        self.next_wire = self.next_wire.min(failed_seg_idx);
        self.peer_disabled = true;
        self.stats.peer_wire_failures = self.stats.peer_wire_failures.saturating_add(1);
        failed.wire_state = WireSlotState::OriginPending;
        for seg in self.segments.iter_mut() {
            if seg.strategy == SegmentStrategy::WireWhole
                && matches!(seg.wire_state, WireSlotState::NeedsProbe | WireSlotState::PeerPending)
            {
                seg.wire_state = WireSlotState::OriginPending;
            }
        }
        Ok(())
    }

    /// Delivers raw bytes for a `FetchOriginRange` action `id`, verifying EVERY record inside the
    /// coalesced range against its `value_digest` from the `VerifiedPackIndex` BEFORE delivering
    /// ANY record in that range to `on_record` (Rule 74).
    pub fn range_received(
        &mut self,
        id: u32,
        bytes: Result<&[u8], OriginError>,
        now_ns: u64,
        mut on_record: impl FnMut(ContentId, Tag, &[u8]),
    ) -> Result<(), PackFetchError> {
        let Some(pos) = self.active.iter().position(|slot| slot.id == id) else {
            return Err(PackFetchError::Misuse {
                what: "range_received for unknown action id",
            });
        };
        let slot = *self.active.get(pos).ok_or(PackFetchError::Misuse { what: "missing active transfer" })?;
        let range_idx = match slot.kind {
            ActiveKind::OriginRange { range_idx } => crate::index(range_idx),
            ActiveKind::PeerWire { .. } | ActiveKind::OriginWire { .. } => {
                return Err(PackFetchError::Misuse {
                    what: "range_received called for wire action id",
                });
            }
        };
        let range = self.ranges.get(range_idx).ok_or(PackFetchError::Misuse { what: "missing planned range" })?;
        let seg_id = self.segment_id(range.seg_idx)?;
        let object = Object::Segment(seg_id);

        if now_ns >= slot.deadline_ns {
            return Err(PackFetchError::Late {
                object,
                waited_ns: now_ns.saturating_sub(self.started_ns.unwrap_or(now_ns)),
            });
        }
        let buf = bytes.map_err(|error| PackFetchError::Origin { object, error })?;
        if crate::wide(buf.len()) != u64::from(range.len) {
            return Err(PackFetchError::Short {
                object,
                got: crate::wide(buf.len()),
                wanted: u64::from(range.len),
            });
        }

        let start = crate::index(range.rec_start);
        let count = crate::index(range.rec_count);
        let recs = self.range_records.as_slice().get(start..)
            .and_then(|tail| tail.get(..count))
            .ok_or(PackFetchError::Misuse { what: "planned range outside record table" })?;
        let payload_for = |rec: &PlannedRecord| {
            let offset = rec.offset.checked_sub(range.at)
                .ok_or(PackFetchError::Misuse { what: "record precedes planned range" })?;
            let Ok(rel) = usize::try_from(offset) else {
                return Err(PackFetchError::Misuse { what: "record offset exceeds address space" });
            };
            let len = crate::index(rec.len);
            buf.get(rel..)
                .and_then(|tail| tail.get(..len))
                .ok_or(PackFetchError::Short {
                    object,
                    got: crate::wide(buf.len()),
                    wanted: u64::from(range.len),
                })
        };

        // Verify ALL records in the range BEFORE delivering any (Rule 74).
        for rec in recs {
            let payload = payload_for(rec)?;
            if crate::segment::value_digest(rec.tag, payload) != rec.value_digest {
                return Err(PackFetchError::PayloadDigestMismatch {
                    segment: seg_id,
                    key: rec.key,
                });
            }
        }
        for rec in recs {
            let payload = payload_for(rec)?;
            on_record(rec.key, rec.tag, payload);
            self.stats.records_verified = self.stats.records_verified.saturating_add(1);
        }

        self.active.remove_shift(pos);
        self.stats.origin_range_fetches = self.stats.origin_range_fetches.saturating_add(1);
        self.stats.wire_bytes_received = self
            .stats
            .wire_bytes_received
            .saturating_add(crate::wide(buf.len()));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_cas::plain::{Entry, check_segment, seal_segment};
    use blaze_keyed::exec::RecordRef;
    use blaze_keyed::kind::ReservedTag;
    use blaze_own::Vec as OwnVec;
    use blaze_sim::{Broke, Config, Tape};

    use crate::wire_segment::encode_wire_segment;

    struct BuiltSeg<'a> {
        meta: PackSegment,
        raw: OwnVec<u8, Alloc<'a>>,
        wire: OwnVec<u8, Alloc<'a>>,
        records: OwnVec<(PackRecord, OwnVec<u8, Alloc<'a>>), Alloc<'a>>,
    }

    fn build_segment<'a>(
        seed: u64,
        n_records: usize,
        payload_min: usize,
        payload_max: usize,
        alloc: Alloc<'a>,
    ) -> BuiltSeg<'a> {
        let mut raw_recs: OwnVec<(ContentId, Tag, OwnVec<u8, Alloc<'a>>), Alloc<'a>> =
            OwnVec::with_capacity_in(n_records, alloc);
        let mut x = seed ^ 0x9e37_79b9_7f4a_7c15;
        let mut next_u64 = || {
            x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        for i in 0..n_records {
            let mut key_seed = [0u8; 16];
            key_seed[..8].copy_from_slice(&seed.to_le_bytes());
            key_seed[8..].copy_from_slice(&crate::wide(i).to_le_bytes());
            let key = ContentId::of("pack test key", &key_seed);
            let span = (payload_max - payload_min).max(1);
            let len = payload_min + usize::try_from(next_u64() % crate::wide(span)).expect("payload span");
            let mut payload = OwnVec::with_capacity_in(len, alloc);
            // The planner measures density against the compressed wire length.
            // Use incompressible payloads so sparse record selection stays sparse on wire.
            let mut chunks = len / 8;
            while chunks > 0 {
                payload.extend_from_slice(&next_u64().to_le_bytes());
                chunks -= 1;
            }
            payload.extend_from_slice(&next_u64().to_le_bytes()[..len % 8]);
            let tag = if i % 3 == 0 {
                ReservedTag::Code.tag()
            } else {
                ReservedTag::Drive.tag()
            };
            raw_recs.push((key, tag, payload));
        }
        let mut refs: OwnVec<(RecordRef, &[u8]), Alloc<'a>> =
            OwnVec::with_capacity_in(n_records, alloc);
        for (k, t, p) in raw_recs.as_slice() {
            refs.push((RecordRef { key: *k, tag: *t }, p.as_slice()));
        }
        let mut raw_std = [0u8; 0].to_vec();
        let desc = seal_segment(Namespace::PUBLIC, refs.as_slice(), &mut raw_std).expect("seal");
        let checked = check_segment(&raw_std).expect("check");
        assert_eq!(checked.digest, desc.digest);
        let mut raw = OwnVec::with_capacity_in(raw_std.len(), alloc);
        raw.extend_from_slice(&raw_std);
        let mut wire = OwnVec::new_in(alloc);
        encode_wire_segment(raw.as_slice(), &mut wire, alloc).expect("encode wire");

        let mut records = OwnVec::with_capacity_in(crate::index(checked.count), alloc);
        for i in 0..crate::index(checked.count) {
            let off = usize::try_from(checked.index_at).expect("index offset") + i * ENTRY;
            let entry = Entry::decode(&raw.as_slice()[off..off + ENTRY]).expect("entry");
            let mut payload = OwnVec::with_capacity_in(crate::index(entry.len), alloc);
            let start = usize::try_from(entry.at).expect("record offset");
            payload.extend_from_slice(&raw.as_slice()[start..start + crate::index(entry.len)]);
            let vdig = crate::segment::value_digest(entry.tag, payload.as_slice());
            records.push((
                PackRecord {
                    key: entry.key,
                    value_digest: vdig,
                    offset: entry.at,
                    len: entry.len,
                    seg_idx: 0,
                    tag: entry.tag,
                },
                payload,
            ));
        }
        BuiltSeg {
            meta: PackSegment {
                segment: checked.digest,
                raw_len: crate::wide(raw.len()),
                wire_len: crate::wide(wire.len()),
                index_at: checked.index_at,
                count: checked.count,
            },
            raw,
            wire,
            records,
        }
    }

    #[test]
    fn pack_refusals_leave_no_partial_rows_or_actions() {
        let alloc = blaze_own::testing::heap().alloc();
        let segment = build_segment(43, 12, 32, 64, alloc);
        let rows: [PackRecord; 12] = core::array::from_fn(|i| segment.records[i].0);
        let keys = rows.map(|row| row.key);
        let mut bytes = [0u8; PACK_HEADER + PACK_SEG_ROW + 12 * PACK_REC_ROW];
        let digest = encode_pack_index(
            Namespace::PUBLIC, segment.meta.segment, &[segment.meta], &rows, &mut bytes, alloc,
        ).unwrap();
        let pack = VerifiedPackIndex::verify(&bytes, digest, Namespace::PUBLIC).unwrap();
        for lan_enabled in [false, true] {
            blaze_own::testing::every_failure(&alloc, |failing| -> Result<(), PackFetchError> {
                let erased = blaze_own::Erased::new(failing);
                let alloc = erased.handle();
                let mut machine = PackFetchMachine::new(
                    PackFetchLimits { whole_density_num: 0, ..PackFetchLimits::DEFAULT }, alloc,
                );
                if let Err(error) = machine.add_pack(pack, Some(&keys)) {
                    assert!(matches!(&error, PackFetchError::Allocation(_)));
                    assert!(machine.segment_slots.is_empty() && machine.record_slots.is_empty());
                    assert!(machine.segments.is_empty());
                    return Err(error);
                }
                machine.plan(lan_enabled)?;
                let mut actions = OwnVec::new_in(alloc);
                if let Err(error) = machine.poll(0, &mut actions) {
                    assert!(matches!(&error, PackFetchError::Allocation(_)));
                    assert!(actions.is_empty() && machine.active.is_empty());
                    assert!(matches!(machine.probe, Probe::Idle));
                    return Err(error);
                }
                assert_eq!(actions.len(), 1);
                Ok(())
            }).expect("pack allocation refusals propagate without leaking");
        }
    }

    #[test]
    fn pack_filters_deduplicate_keys_and_reject_overlapping_payloads() {
        let alloc = blaze_own::testing::heap().alloc();
        let seg = build_segment(15, 2, 1, 2, alloc);
        let mut bytes = [0u8; PACK_HEADER + PACK_SEG_ROW + 2 * PACK_REC_ROW];
        let first = seg.records[0].0;
        let second = PackRecord { key: seg.records[1].0.key, ..first };
        let digest = encode_pack_index(
            Namespace::PUBLIC, first.key, &[seg.meta], &[first, second], &mut bytes, alloc,
        ).unwrap();
        let pack = VerifiedPackIndex::verify(&bytes, digest, Namespace::PUBLIC).unwrap();
        let mut m = PackFetchMachine::new(PackFetchLimits { range_most: 0, ..PackFetchLimits::DEFAULT }, alloc);
        m.add_pack(pack, Some(&[first.key, first.key])).unwrap();
        let plan = m.plan(false).unwrap();
        assert_eq!((plan.unique_records, plan.wire_segments), (1, 1));
        let mut all = PackFetchMachine::new(PackFetchLimits::DEFAULT, alloc);
        all.add_pack(pack, None).unwrap();
        assert!(matches!(all.plan(false), Err(PackFetchError::ConflictingSegment { .. })));

        let empty = PackRecord { len: 0, ..second };
        let digest = encode_pack_index(
            Namespace::PUBLIC, first.key, &[seg.meta], &[first, empty], &mut bytes, alloc,
        ).unwrap();
        let mut mixed = PackFetchMachine::new(PackFetchLimits::DEFAULT, alloc);
        mixed.add_pack(VerifiedPackIndex::verify(&bytes, digest, Namespace::PUBLIC).unwrap(), None).unwrap();
        assert_eq!(mixed.plan(false).unwrap().unique_records, 2);
    }

    #[test]
    fn remote_pack_rejects_local_and_never_emits_empty_ranges() {
        let alloc = blaze_own::testing::heap().alloc();
        let seg = build_segment(14, 1, 0, 1, alloc);
        let mut bytes = [0u8; PACK_HEADER + PACK_SEG_ROW + PACK_REC_ROW];
        assert_eq!(
            encode_pack_index(
                Namespace::LOCAL, seg.meta.segment, &[seg.meta], &[seg.records[0].0], &mut bytes, alloc,
            ),
            Err(PackEncodeError::LocalNamespace),
        );
        assert!(bytes.iter().all(|&byte| byte == 0));
        assert!(matches!(
            encode_pack_index(Namespace::PUBLIC, seg.meta.segment, &[seg.meta], &[seg.records[0].0], &mut [], alloc),
            Err(PackEncodeError::OutputLength { actual: 0, .. }),
        ));
        let digest = encode_pack_index(
            Namespace::PUBLIC, seg.meta.segment, &[seg.meta], &[seg.records[0].0], &mut bytes, alloc,
        ).unwrap();
        let mut m = PackFetchMachine::new(PackFetchLimits::DEFAULT, alloc);
        m.add_pack(VerifiedPackIndex::verify(&bytes, digest, Namespace::PUBLIC).unwrap(), None).unwrap();
        assert_eq!(m.plan(false).unwrap().wire_segments, 1);
        bytes[8..16].copy_from_slice(&Namespace::LOCAL.0.to_le_bytes());
        let local_digest = ContentId::of(PACK_INDEX_DOMAIN, &bytes);
        assert!(matches!(VerifiedPackIndex::verify(&bytes, local_digest, Namespace::LOCAL),
            Err(Refused::Malformed { at: 8, .. })));
    }

    #[test]
    fn pack_conflicts_are_atomic_and_probe_deadline_does_not_slide() {
        let alloc = blaze_own::testing::heap().alloc();
        let a = build_segment(11, 1, 32, 64, alloc);
        let b = build_segment(12, 2, 32, 64, alloc);
        let mut bytes = [0u8; PACK_HEADER + PACK_SEG_ROW + PACK_REC_ROW];
        let limits = PackFetchLimits {
            whole_density_num: 0,
            in_flight_most: 1,
            ask_ns: 10,
            ..PackFetchLimits::DEFAULT
        };
        let mut m = PackFetchMachine::new(limits, alloc);
        let key = ContentId([2; 32]);
        let first = PackRecord { key, ..a.records[0].0 };
        let digest = encode_pack_index(Namespace::PUBLIC, key, &[a.meta], &[first], &mut bytes, alloc).unwrap();
        m.add_pack(VerifiedPackIndex::verify(&bytes, digest, Namespace::PUBLIC).unwrap(), None).unwrap();
        let rows = [
            PackRecord { key: ContentId([1; 32]), ..b.records[0].0 },
            PackRecord { key, value_digest: ContentId([3; 32]), ..b.records[1].0 },
        ];
        let mut bytes = [0u8; PACK_HEADER + PACK_SEG_ROW + 2 * PACK_REC_ROW];
        let digest = encode_pack_index(Namespace::PUBLIC, key, &[b.meta], &rows, &mut bytes, alloc).unwrap();
        let other = VerifiedPackIndex::verify(&bytes, digest, Namespace::PUBLIC).unwrap();
        assert!(matches!(m.add_pack(other, None), Err(PackFetchError::ConflictingRecord { .. })));
        assert_eq!(m.plan(true).unwrap().unique_records, 1);
        let mut actions = OwnVec::new_in(alloc);
        assert_eq!(m.poll(1, &mut actions).unwrap(), PackPoll::Waiting { until_ns: 11 });
        assert_eq!(m.poll(8, &mut actions).unwrap(), PackPoll::Waiting { until_ns: 11 });
        assert_eq!(actions.len(), 1);
        assert!(matches!(m.poll(11, &mut actions), Err(PackFetchError::Late { .. })));
        let PackAction::ProbePeers { wave_id, .. } = actions[0] else { panic!("expected probe") };
        assert!(matches!(m.peer_probed(wave_id, Some(1)), Err(PackFetchError::Late { .. })));
    }

    #[test]
    fn unclocked_probe_report_cannot_bypass_deadline() {
        let alloc = blaze_own::testing::heap().alloc();
        let a = build_segment(15, 1, 32, 64, alloc);
        let mut bytes = [0u8; PACK_HEADER + PACK_SEG_ROW + PACK_REC_ROW];
        let digest = encode_pack_index(
            Namespace::PUBLIC, a.meta.segment, &[a.meta], &[a.records[0].0], &mut bytes, alloc,
        ).unwrap();
        for mask in [Some(1), None] {
            let mut m = PackFetchMachine::new(PackFetchLimits {
                whole_density_num: 0,
                ask_ns: 10,
                ..PackFetchLimits::DEFAULT
            }, alloc);
            m.add_pack(VerifiedPackIndex::verify(&bytes, digest, Namespace::PUBLIC).unwrap(), None).unwrap();
            m.plan(true).unwrap();
            let mut actions = OwnVec::new_in(alloc);
            m.poll(1, &mut actions).unwrap();
            let PackAction::ProbePeers { wave_id, .. } = actions[0] else { panic!("expected probe") };
            m.peer_probed(wave_id, mask).unwrap();
            actions.clear();
            assert!(matches!(m.poll(11, &mut actions), Err(PackFetchError::Late { waited_ns: 10, .. })));
            assert!(actions.is_empty());
        }
    }

    #[test]
    fn pack_peer_retry_respects_wire_cap_and_misrouted_reply_keeps_slot() {
        let alloc = blaze_own::testing::heap().alloc();
        let a = build_segment(13, 1, 32, 64, alloc);
        let mut bytes = [0u8; PACK_HEADER + PACK_SEG_ROW + PACK_REC_ROW];
        let digest = encode_pack_index(
            Namespace::PUBLIC, a.meta.segment, &[a.meta], &[a.records[0].0], &mut bytes, alloc,
        ).unwrap();
        let mut m = PackFetchMachine::new(PackFetchLimits {
            whole_density_num: 0,
            wire_bytes_most: a.meta.wire_len,
            ..PackFetchLimits::DEFAULT
        }, alloc);
        m.add_pack(VerifiedPackIndex::verify(&bytes, digest, Namespace::PUBLIC).unwrap(), None).unwrap();
        m.plan(true).unwrap();
        let mut actions = OwnVec::new_in(alloc);
        m.poll(0, &mut actions).unwrap();
        let PackAction::ProbePeers { wave_id, .. } = actions[0] else { panic!("expected probe") };
        m.peer_probed(wave_id, Some(1)).unwrap();
        actions.clear();
        m.poll(1, &mut actions).unwrap();
        let PackAction::FetchPeerWire { id, .. } = actions[0] else { panic!("expected peer") };
        assert!(matches!(m.range_received(id, Ok(&[]), 2, |_, _, _| {}),
            Err(PackFetchError::Misuse { .. })));
        assert!(matches!(m.wire_received(id, Ok(&[]), 2, |_, _, _| {}),
            Err(PackFetchError::WireCapExceeded { .. })));
    }

    fn verify_tamper_case(tape: &Tape, plant: crate::Plant) -> Result<(), Broke> {
        let alloc = blaze_own::testing::heap().alloc();
        let seed = tape.below(1 << 24, "seed");
        let s0 = build_segment(seed + 1, 4, 32, 128, alloc);
        let s1 = build_segment(seed + 2, 4, 32, 128, alloc);
        let segs = [s0.meta, s1.meta];
        let mut recs: OwnVec<PackRecord, Alloc<'_>> = OwnVec::new_in(alloc);
        for (r, _) in s0.records.as_slice() {
            recs.push(PackRecord { seg_idx: 0, ..*r });
        }
        for (r, _) in s1.records.as_slice() {
            recs.push(PackRecord { seg_idx: 1, ..*r });
        }
        let mut buf = [0u8; PACK_HEADER + 2 * PACK_SEG_ROW + 8 * PACK_REC_ROW];
        let closure = ContentId::of("closure", &seed.to_le_bytes());
        let digest = encode_pack_index(Namespace::PUBLIC, closure, &segs, recs.as_slice(), &mut buf, alloc)
            .map_err(|error| Broke::Harness(std::format!("encode failed: {error:?}")))?;

        // Control: valid bytes verify cleanly under Plant::None.
        crate::PLANT.set(crate::Plant::None);
        let valid = VerifiedPackIndex::verify(buf.as_slice(), digest, Namespace::PUBLIC)
            .map_err(|error| Broke::Oracle(std::format!("valid pack refused: {error:?}")))?;
        if valid.segment_count() != 2 || valid.record_count() != recs.len() {
            return Err(Broke::Oracle("verified counts mismatch".into()));
        }

        // Apply tamper according to drawn fault class.
        let fault = tape.below(3, "fault");
        let mut tampered = buf;
        let mut expected_digest = digest;
        match fault {
            0 => {
                let pos = PACK_HEADER + usize::try_from(tape.below(crate::wide(tampered.len() - PACK_HEADER), "pos")).expect("tamper position");
                tampered.as_mut_slice()[pos] ^= 0x55;
            }
            1 => {
                let recs_start = PACK_HEADER + 2 * PACK_SEG_ROW;
                let bad_off = s0.meta.raw_len + 16;
                tampered.as_mut_slice()[recs_start + 64..recs_start + 72]
                    .copy_from_slice(&bad_off.to_le_bytes());
                expected_digest = ContentId::of(PACK_INDEX_DOMAIN, tampered.as_slice());
            }
            _ => {
                let mut a = [0u8; PACK_SEG_ROW];
                let mut b = [0u8; PACK_SEG_ROW];
                a.copy_from_slice(&tampered.as_slice()[PACK_HEADER..PACK_HEADER + PACK_SEG_ROW]);
                b.copy_from_slice(&tampered.as_slice()[PACK_HEADER + PACK_SEG_ROW..PACK_HEADER + 2 * PACK_SEG_ROW]);
                tampered.as_mut_slice()[PACK_HEADER..PACK_HEADER + PACK_SEG_ROW].copy_from_slice(&b);
                tampered.as_mut_slice()[PACK_HEADER + PACK_SEG_ROW..PACK_HEADER + 2 * PACK_SEG_ROW]
                    .copy_from_slice(&a);
                expected_digest = ContentId::of(PACK_INDEX_DOMAIN, tampered.as_slice());
            }
        }

        crate::PLANT.set(plant);
        let res = VerifiedPackIndex::verify(tampered.as_slice(), expected_digest, Namespace::PUBLIC);
        crate::PLANT.set(crate::Plant::None);
        if res.is_ok() {
            let kind = match fault {
                0 => "forged digest accepted",
                1 => "out-of-bounds offset accepted",
                _ => "unsorted segments accepted",
            };
            return Err(Broke::Oracle(kind.into()));
        }
        Ok(())
    }

    #[test]
    fn pack_index_verifier_refuses_tampering_and_planted_controls_are_caught() {
        blaze_sim::check(Config::cases(64), |tape| verify_tamper_case(tape, crate::Plant::None));
        blaze_sim::control(
            Config::cases(96),
            crate::Plant::None,
            crate::Plant::SkipPackDigest,
            "forged digest accepted",
            verify_tamper_case,
        );
        blaze_sim::control(
            Config::cases(96),
            crate::Plant::None,
            crate::Plant::SkipPackBounds,
            "out-of-bounds offset accepted",
            verify_tamper_case,
        );
        blaze_sim::control(
            Config::cases(96),
            crate::Plant::None,
            crate::Plant::SkipPackSort,
            "unsorted segments accepted",
            verify_tamper_case,
        );
    }

    /// DST for [`PackFetchMachine`]: overlapping closures, sparse vs dense record selection,
    /// LAN P2P peer hits/misses/corruption failover, and strict `wire_bytes_most` enforcement.
    #[test]
    fn pack_fetch_machine_dst_dedups_selects_density_and_verifies_every_record() {
        blaze_sim::check(Config::cases(48), |tape| {
            let alloc = blaze_own::testing::heap().alloc();
            let seed = tape.below(1 << 24, "seed");
            let seg_a = build_segment(seed + 10, 12, 128, 512, alloc);
            let seg_b = build_segment(seed + 20, 12, 128, 512, alloc);
            let seg_c = build_segment(seed + 30, 12, 128, 512, alloc);
            let all_segs = [&seg_a, &seg_b, &seg_c];

            const PACK_BYTES: usize = PACK_HEADER + 2 * PACK_SEG_ROW + 24 * PACK_REC_ROW;
            let make_pack = |indices: &[usize; 2], tag_byte: u8| -> Result<([u8; PACK_BYTES], ContentId), Broke> {
                let mut metas: OwnVec<PackSegment, Alloc<'_>> = OwnVec::new_in(alloc);
                let mut recs: OwnVec<PackRecord, Alloc<'_>> = OwnVec::new_in(alloc);
                for (local_i, &gi) in indices.iter().enumerate() {
                    metas.push(all_segs[gi].meta);
                    for (r, _) in all_segs[gi].records.as_slice() {
                        recs.push(PackRecord { seg_idx: u16::try_from(local_i).expect("two segments"), ..*r });
                    }
                }
                let mut buf = [0u8; PACK_BYTES];
                let digest = encode_pack_index(
                    Namespace::PUBLIC,
                    ContentId([tag_byte; 32]),
                    metas.as_slice(),
                    recs.as_slice(),
                    &mut buf,
                    alloc,
                )
                .map_err(|error| Broke::Harness(std::format!("encode pack failed: {error:?}")))?;
                Ok((buf, digest))
            };

            let (p1_bytes, p1_dig) = make_pack(&[0, 1], 1)?;
            let (p2_bytes, p2_dig) = make_pack(&[1, 2], 2)?;
            let p1 = VerifiedPackIndex::verify(p1_bytes.as_slice(), p1_dig, Namespace::PUBLIC)
                .map_err(|error| Broke::Oracle(std::format!("p1 verify failed: {error:?}")))?;
            let p2 = VerifiedPackIndex::verify(p2_bytes.as_slice(), p2_dig, Namespace::PUBLIC)
                .map_err(|error| Broke::Oracle(std::format!("p2 verify failed: {error:?}")))?;

            let mut wanted: OwnVec<ContentId, Alloc<'_>> = OwnVec::new_in(alloc);
            wanted.push(seg_a.records.as_slice()[0].0.key);
            for (r, _) in seg_b.records.as_slice() {
                wanted.push(r.key);
            }
            let c_take = 1 + usize::try_from(tape.below(crate::wide(seg_c.records.len()), "c_take")).expect("selection count");
            for (r, _) in seg_c.records.as_slice().iter().take(c_take) {
                wanted.push(r.key);
            }

            // Cap enforcement check: cap = 1 byte must be refused BEFORE any fetch.
            {
                let mut tiny = PackFetchMachine::new(
                    PackFetchLimits { wire_bytes_most: 1, ..PackFetchLimits::DEFAULT },
                    alloc,
                );
                tiny.add_pack(p1, Some(wanted.as_slice()))
                    .map_err(|error| Broke::Oracle(std::format!("tiny add1 failed: {error:?}")))?;
                tiny.add_pack(p2, Some(wanted.as_slice()))
                    .map_err(|error| Broke::Oracle(std::format!("tiny add2 failed: {error:?}")))?;
                if !matches!(tiny.plan(true), Err(PackFetchError::WireCapExceeded { .. })) {
                    return Err(Broke::Oracle("expected WireCapExceeded".into()));
                }
            }

            let lan_enabled = tape.one_in(2, "lan_enabled");
            let peer_corrupts = tape.one_in(3, "peer_corrupts");
            let mut m = PackFetchMachine::new(PackFetchLimits::DEFAULT, alloc);
            m.add_pack(p1, Some(wanted.as_slice()))
                .map_err(|error| Broke::Oracle(std::format!("add1 failed: {error:?}")))?;
            m.add_pack(p2, Some(wanted.as_slice()))
                .map_err(|error| Broke::Oracle(std::format!("add2 failed: {error:?}")))?;
            let plan = m
                .plan(lan_enabled)
                .map_err(|error| Broke::Oracle(std::format!("plan failed: {error:?}")))?;
            if plan.unique_segments != 3 {
                return Err(Broke::Oracle("overlapping seg_b not deduped".into()));
            }
            if m.strategy_of(&seg_a.meta.segment) != Some(SegmentStrategy::RawRanges) {
                return Err(Broke::Oracle("sparse 1-record segment should use RawRanges".into()));
            }
            if m.strategy_of(&seg_b.meta.segment) != Some(SegmentStrategy::WireWhole) {
                return Err(Broke::Oracle("100%-dense segment should use WireWhole".into()));
            }

            let mut delivered: OwnVec<(ContentId, Tag, OwnVec<u8, Alloc<'_>>), Alloc<'_>> =
                OwnVec::new_in(alloc);
            let mut actions: OwnVec<PackAction, Alloc<'_>> = OwnVec::new_in(alloc);
            let mut now = 1_000u64;
            let mut origin_seg_fetches = [0u32; 3];

            for _ in 0..64 {
                actions.clear();
                let poll = m
                    .poll(now, &mut actions)
                    .map_err(|error| Broke::Oracle(std::format!("poll failed: {error:?}")))?;
                if poll == PackPoll::Done {
                    break;
                }
                if actions.is_empty() {
                    return Err(Broke::Oracle("waiting with zero actions".into()));
                }
                for act in actions.as_slice().iter().copied() {
                    now += 100;
                    match act {
                        PackAction::ProbePeers { wave_id, seg_count, .. } => {
                            let mask = if tape.one_in(4, "no peer") {
                                None
                            } else {
                                Some(u32::MAX >> (32 - seg_count))
                            };
                            m.peer_probed(wave_id, mask)
                                .map_err(|error| Broke::Oracle(std::format!("probe failed: {error:?}")))?;
                        }
                        PackAction::FetchPeerWire { id, segment, .. } => {
                            let seg = all_segs.iter().find(|s| s.meta.segment == segment).expect("seg");
                            let mut bytes = OwnVec::with_capacity_in(seg.wire.len(), alloc);
                            bytes.extend_from_slice(seg.wire.as_slice());
                            if peer_corrupts && !bytes.is_empty() {
                                let last = bytes.len() - 1;
                                bytes.as_mut_slice()[last] ^= 0xff;
                            }
                            m.wire_received(id, Ok(bytes.as_slice()), now, |k, t, p| {
                                let mut copy = OwnVec::with_capacity_in(p.len(), alloc);
                                copy.extend_from_slice(p);
                                delivered.push((k, t, copy));
                            })
                            .map_err(|error| Broke::Oracle(std::format!("peer wire failed: {error:?}")))?;
                        }
                        PackAction::FetchOriginWire { id, segment, .. } => {
                            let idx = all_segs.iter().position(|s| s.meta.segment == segment).expect("seg");
                            origin_seg_fetches[idx] += 1;
                            let bytes = all_segs[idx].wire.as_slice();
                            m.wire_received(id, Ok(bytes), now, |k, t, p| {
                                let mut copy = OwnVec::with_capacity_in(p.len(), alloc);
                                copy.extend_from_slice(p);
                                delivered.push((k, t, copy));
                            })
                            .map_err(|error| Broke::Oracle(std::format!("origin wire failed: {error:?}")))?;
                        }
                        PackAction::FetchOriginRange { id, segment, at, len, .. } => {
                            let idx = all_segs.iter().position(|s| s.meta.segment == segment).expect("seg");
                            let start = usize::try_from(at).expect("range offset");
                            let slice = &all_segs[idx].raw.as_slice()[start..start + crate::index(len)];
                            m.range_received(id, Ok(slice), now, |k, t, p| {
                                let mut copy = OwnVec::with_capacity_in(p.len(), alloc);
                                copy.extend_from_slice(p);
                                delivered.push((k, t, copy));
                            })
                            .map_err(|error| Broke::Oracle(std::format!("origin range failed: {error:?}")))?;
                        }
                    }
                }
            }

            if origin_seg_fetches.iter().any(|&c| c > 1) {
                return Err(Broke::Oracle("duplicate origin wire fetch for same segment".into()));
            }
            if delivered.len() != wanted.len() {
                return Err(Broke::Oracle("delivered count differs from wanted count".into()));
            }
            for want_key in wanted.as_slice() {
                let Some((_, got_tag, got_bytes)) = delivered.as_slice().iter().find(|(k, _, _)| k == want_key) else {
                    return Err(Broke::Oracle("missing wanted key in delivered set".into()));
                };
                let (exp_rec, exp_bytes) = all_segs
                    .iter()
                    .flat_map(|s| s.records.as_slice().iter())
                    .find(|(r, _)| r.key == *want_key)
                    .expect("ground truth");
                if *got_tag != exp_rec.tag || got_bytes.as_slice() != exp_bytes.as_slice() {
                    return Err(Broke::Oracle("delivered payload differs from ground truth".into()));
                }
            }
            Ok(())
        });
    }
}
