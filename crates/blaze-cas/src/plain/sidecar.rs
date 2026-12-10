//! Append-only, digest-keyed Ribbon and sealed-segment accelerator records.
//! Untrusted or missing accelerators leave the sorted segment run authoritative.
//!
//! Each 16-byte-aligned frame starts with a 64-byte header: magic, version, digest,
//! entry count, the three index byte lengths, flags, and CRC-32C. Integers are
//! little-endian. The body is Ribbon, PtrHash, optional u32 row indices, then RE-PGM.
//! The CRC covers the header before its own field and the unpadded body.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::sync::atomic::{AtomicU8, Ordering};

use blaze_core::Mapping;
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_ids::{ContentId, crc32c};
use blaze_keyed::store::ENTRY;
use blaze_mem::{Kept, Tag as MemTag};
use blaze_own::{Arc, Share, Vec};

use crate::Key;
use crate::ptrhash::{PtrHash, PtrHashRef};
use crate::re_pgm::{Error as RePgmError, RePgm, RePgmView};
use crate::ribbon::{RibbonFilter, RibbonFilterRef, Width};

use super::format::{self, Root, Segment};
use super::par::Par;
use super::verified::IndexProbe;

pub(crate) const SIDECAR_ALLOC: Kept = Kept(MemTag::Store);
pub(crate) const MAGIC: [u8; 4] = *b"BLPR";
pub(crate) const VERSION: u32 = 1;
pub(crate) const RECORD_HEADER: usize = 64;
pub(crate) const FLAG_HAS_ROWS: u32 = 1;
pub(crate) const FLAG_SEALED_ACCEL: u32 = 2;
const ALIGN: usize = 16;
const CRC_AT: usize = 60;
const STATE_UNVERIFIED: u8 = 0;
const STATE_VERIFYING: u8 = 1;
const STATE_VALID: u8 = 2;
const STATE_CORRUPT: u8 = 3;

pub(super) const PAR_MIN_KEYS: usize = 4096;

pub(crate) fn root_filter_digest(key: &ContentId) -> ContentId {
    ContentId::of("blaze plain root reach filter 1", &key.0)
}

fn digest_prefix(key: &[u8; 32]) -> u64 {
    u64::from_be_bytes(key[..8].try_into().expect("eight-byte digest prefix"))
}

pub(crate) struct SidecarBuilder {
    keys: Vec<[u8; 32], Kept>,
    width: Width,
}

impl SidecarBuilder {
    pub(crate) fn new(count: u32) -> Self {
        Self::with_width(count as usize, Width::Eight)
    }

    pub(crate) fn with_width(count: usize, width: Width) -> Self {
        Self { keys: Vec::with_capacity_in(count, SIDECAR_ALLOC), width }
    }

    pub(crate) fn insert(&mut self, key: &[u8; 32]) {
        self.keys.push(*key);
    }

    pub(crate) fn finish(self, digest: &ContentId) -> Vec<u8, Kept> {
        let count = if self.width == Width::Ten { 0 } else { self.keys.len() };
        Self::build(&self.keys, self.width, count, 0, digest)
    }

    pub(crate) fn build_ribbon_from_run(run: &[u8], digest: &ContentId) -> Vec<u8, Kept> {
        Self::build_from_run(run, digest, 0)
    }

    pub(crate) fn build_sealed_from_run(run: &[u8], digest: &ContentId) -> Vec<u8, Kept> {
        Self::build_from_run(run, digest, FLAG_SEALED_ACCEL)
    }

    fn build_from_run(run: &[u8], digest: &ContentId, flags: u32) -> Vec<u8, Kept> {
        let count = run.len() / ENTRY;
        let mut keys = Vec::with_capacity_in(count, SIDECAR_ALLOC);
        keys.extend((0..count).map(|row| format::key_at(run, row).0));
        Self::build(&keys, Width::Eight, count, flags, digest)
    }

    pub(crate) fn build_par_from<P: Par>(
        count: usize,
        key_at: impl Fn(usize) -> [u8; 32] + Sync,
        width: Width,
        digest: &ContentId,
        par: &P,
    ) -> Vec<u8, Kept> {
        let mut builder = Self::with_width(count, width);
        if count >= PAR_MIN_KEYS && par.workers() > 1 {
            let grain = count.div_ceil(par.workers().saturating_mul(2)).max(1024);
            builder.keys.resize(count, [0; 32]);
            par.for_each_mut_chunks(builder.keys.as_mut_slice(), grain, |lo, keys| {
                for (i, key) in keys.iter_mut().enumerate() {
                    *key = key_at(lo + i);
                }
            });
        } else {
            builder.keys.extend((0..count).map(key_at));
        }
        builder.finish(digest)
    }

    fn build(
        keys: &[[u8; 32]],
        width: Width,
        count: usize,
        mut flags: u32,
        digest: &ContentId,
    ) -> Vec<u8, Kept> {
        let mut record = Vec::new_in(SIDECAR_ALLOC);
        let Some(ribbon) = RibbonFilter::build(keys, width, SIDECAR_ALLOC) else {
            return record;
        };
        let hash =
            if flags != 0 && count >= 256 { PtrHash::build(keys, SIDECAR_ALLOC) } else { None };
        let learned = if flags != 0 && count >= 64 && hash.is_none() {
            match RePgm::build_by(count, |i| digest_prefix(&keys[i]), 8, SIDECAR_ALLOC) {
                Ok(index) => Some(index),
                Err(
                    RePgmError::Unsorted { .. }
                    | RePgmError::TooLarge
                    | RePgmError::Allocation
                    | RePgmError::InvalidHeader
                    | RePgmError::InvalidChecksum
                    | RePgmError::InvalidLayout,
                ) => None,
            }
        } else {
            None
        };
        let ptrhash = hash.as_ref().map_or(&[][..], PtrHash::as_bytes);
        let repgm = learned.as_ref().map_or(&[][..], RePgm::as_bytes);
        let ribbon = ribbon.as_bytes();
        let rows_len = if hash.is_some() {
            flags |= FLAG_HAS_ROWS;
            count * 4
        } else {
            0
        };
        let raw_len = RECORD_HEADER + ribbon.len() + ptrhash.len() + rows_len + repgm.len();
        record.reserve(raw_len.next_multiple_of(ALIGN));
        record.extend_from_slice(&MAGIC);
        record.extend_from_slice(&VERSION.to_le_bytes());
        record.extend_from_slice(&digest.0);
        for value in [count, ribbon.len(), ptrhash.len(), repgm.len()] {
            record.extend_from_slice(
                &u32::try_from(value).expect("segment sidecar field fits u32").to_le_bytes(),
            );
        }
        record.extend_from_slice(&flags.to_le_bytes());
        record.extend_from_slice(&[0; 4]);
        record.extend_from_slice(ribbon);
        record.extend_from_slice(ptrhash);
        if let Some(hash) = hash.as_ref() {
            let rows_at = record.len();
            record.resize(rows_at + rows_len, 0);
            let hash = hash.as_ref();
            for (row, key) in keys.iter().enumerate() {
                let at = rows_at + hash.index(key) * 4;
                record[at..at + 4].copy_from_slice(
                    &u32::try_from(row).expect("segment row fits u32").to_le_bytes(),
                );
            }
        }
        record.extend_from_slice(repgm);
        let crc = record_crc(&record, raw_len);
        record[CRC_AT..RECORD_HEADER].copy_from_slice(&crc.to_le_bytes());
        record.resize(raw_len.next_multiple_of(ALIGN), 0);
        record
    }
}

fn read_u32(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*bytes.get(at..)?.first_chunk::<4>()?))
}

fn record_crc(record: &[u8], raw_len: usize) -> u32 {
    crc32c::extend(crc32c::crc32c(&record[..CRC_AT]), &record[RECORD_HEADER..raw_len])
}

/// Offset and layout of one framed record. A mapped handle borrows its shared mapping at use.
#[derive(Clone, Copy)]
pub(crate) struct SidecarRef {
    slot: usize,
    offset: usize,
    record_len: usize,
    entry_count: u32,
    ribbon_len: usize,
    ptrhash_len: usize,
    repgm_len: usize,
    flags: u32,
    crc: u32,
    trust_corrupt: bool,
}

impl SidecarRef {
    fn parse(bytes: &[u8], offset: usize, slot: usize) -> Option<(ContentId, Self)> {
        let head = bytes.get(offset..offset.checked_add(RECORD_HEADER)?)?;
        if head[..4] != MAGIC || read_u32(head, 4)? != VERSION {
            return None;
        }
        let mut layout = Self {
            slot,
            offset,
            record_len: 0,
            entry_count: read_u32(head, 40)?,
            ribbon_len: read_u32(head, 44)? as usize,
            ptrhash_len: read_u32(head, 48)? as usize,
            repgm_len: read_u32(head, 52)? as usize,
            flags: read_u32(head, 56)?,
            crc: read_u32(head, CRC_AT)?,
            trust_corrupt: false,
        };
        layout.record_len = layout.raw_len()?.checked_add(ALIGN - 1)? & !(ALIGN - 1);
        bytes.get(offset..offset.checked_add(layout.record_len)?)?;
        Some((ContentId(*head[8..].first_chunk::<32>()?), layout))
    }

    fn raw_len(self) -> Option<usize> {
        RECORD_HEADER
            .checked_add(self.ribbon_len)?
            .checked_add(self.ptrhash_len)?
            .checked_add(self.rows_len()?)?
            .checked_add(self.repgm_len)
    }

    fn rows_len(self) -> Option<usize> {
        if self.flags & FLAG_HAS_ROWS == 0 {
            Some(0)
        } else {
            (self.entry_count as usize).checked_mul(4)
        }
    }

    fn parts(self, record: &[u8]) -> Option<SealedAccel<'_>> {
        let (ribbon, body) = record.get(RECORD_HEADER..self.raw_len()?)?.split_at(self.ribbon_len);
        let (hash, body) = body.split_at(self.ptrhash_len);
        let (rows, learned) = body.split_at(self.rows_len()?);
        Some(SealedAccel {
            ribbon: RibbonFilterRef::from_bytes(ribbon)?,
            hash,
            rows,
            learned,
            count: self.entry_count as usize,
        })
    }

    fn valid(self, record: &[u8]) -> bool {
        let Some(raw_len) = self.raw_len() else { return false };
        if self.flags & !(FLAG_HAS_ROWS | FLAG_SEALED_ACCEL) != 0
            || (self.ptrhash_len != 0) != (self.flags & FLAG_HAS_ROWS != 0)
            || (self.ptrhash_len != 0 && self.repgm_len != 0)
            || ((self.ptrhash_len != 0 || self.repgm_len != 0)
                && (self.entry_count == 0 || self.flags & FLAG_SEALED_ACCEL == 0))
            || record_crc(record, raw_len) != self.crc
            || record.get(raw_len..).is_none_or(|pad| pad.iter().any(|&byte| byte != 0))
        {
            return false;
        }
        let Some(parts) = self.parts(record) else { return false };
        if !parts.hash.is_empty() {
            return PtrHashRef::from_bytes(parts.hash)
                .is_some_and(|view| view.len() == parts.count)
                && parts
                    .rows
                    .chunks_exact(4)
                    .all(|row| read_u32(row, 0).is_some_and(|row| row < self.entry_count));
        }
        parts.learned.is_empty()
            || RePgmView::from_bytes(parts.learned).is_ok_and(|view| view.len() == parts.count)
    }

    fn mapped_record(self, shared: &SidecarMapped) -> Option<&[u8]> {
        let record =
            shared.0.map.bytes().get(self.offset..self.offset.checked_add(self.record_len)?)?;
        let state = shared.0.states.get(self.slot)?;
        match state.load(Ordering::Acquire) {
            STATE_VALID => Some(record),
            STATE_CORRUPT | STATE_VERIFYING => None,
            _ if self.trust_corrupt => Some(record),
            _ => {
                if state
                    .compare_exchange(
                        STATE_UNVERIFIED,
                        STATE_VERIFYING,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    )
                    .is_err()
                {
                    return (state.load(Ordering::Acquire) == STATE_VALID).then_some(record);
                }
                let valid = self.valid(record);
                state.store(if valid { STATE_VALID } else { STATE_CORRUPT }, Ordering::Release);
                valid.then_some(record)
            }
        }
    }

    fn accel(self, shared: Option<&SidecarMapped>) -> Option<SealedAccel<'_>> {
        let mut parts = self.parts(self.mapped_record(shared?)?)?;
        if self.trust_corrupt {
            // The corruption plant only trusts negative filter answers. Invalid row data is never read.
            parts.hash = &[];
            parts.learned = &[];
        }
        Some(parts)
    }

    pub(crate) fn may_contain(self, mapped: Option<&SidecarMapped>, key: &[u8; 32]) -> bool {
        self.accel(mapped).is_none_or(|accel| accel.may_contain(key))
    }

    pub(crate) fn probe_segment(
        self,
        mapped: Option<&SidecarMapped>,
        run: &[u8],
        key: &Key,
    ) -> IndexProbe {
        probe_segment(self.accel(mapped), run, key)
    }
}

struct MappedRecords {
    map: Mapping,
    states: Vec<AtomicU8, Kept>,
}

pub(crate) struct SidecarMapped(Arc<MappedRecords, Kept>);

const _: fn() = || {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<SidecarMapped>();
};

pub(crate) struct SidecarOwned {
    record: Vec<u8, Kept>,
    layout: SidecarRef,
}

impl SidecarOwned {
    fn accel(&self) -> Option<SealedAccel<'_>> {
        self.layout.parts(&self.record)
    }

    fn may_contain(&self, key: &[u8; 32]) -> bool {
        self.accel().is_none_or(|accel| accel.may_contain(key))
    }

    fn probe_segment(&self, run: &[u8], key: &Key) -> IndexProbe {
        probe_segment(self.accel(), run, key)
    }
}

pub(crate) enum SnapshotSidecar {
    Mapped(SidecarRef),
    Owned(Arc<SidecarOwned, Kept>),
}

impl SnapshotSidecar {
    pub(crate) fn accel<'a>(&'a self, mapped: Option<&'a SidecarMapped>) -> Option<SealedAccel<'a>> {
        match self {
            Self::Mapped(layout) => layout.accel(mapped),
            Self::Owned(owned) => owned.accel(),
        }
    }

    pub(crate) fn may_contain(&self, mapped: Option<&SidecarMapped>, key: &[u8; 32]) -> bool {
        match self {
            Self::Mapped(layout) => layout.may_contain(mapped, key),
            Self::Owned(owned) => owned.may_contain(key),
        }
    }

    pub(crate) fn probe_segment(
        &self,
        mapped: Option<&SidecarMapped>,
        run: &[u8],
        key: &Key,
    ) -> IndexProbe {
        match self {
            Self::Mapped(layout) => layout.probe_segment(mapped, run, key),
            Self::Owned(owned) => owned.probe_segment(run, key),
        }
    }
}

/// Borrowed record after its frame and accelerator layouts have been verified.
pub(crate) struct SealedAccel<'a> {
    ribbon: RibbonFilterRef<'a>,
    hash: &'a [u8],
    rows: &'a [u8],
    learned: &'a [u8],
    count: usize,
}

impl SealedAccel<'_> {
    #[blaze::max_complexity(O(1))]
    pub(crate) fn may_contain(&self, key: &[u8; 32]) -> bool {
        self.ribbon.may_contain(key)
    }

    pub(crate) fn probe_segment(self, run: &[u8], key: &Key) -> IndexProbe {
        if self.count != run.len() / ENTRY {
            return IndexProbe::Sorted(format::find(run, &key.0));
        }
        if !self.may_contain(&key.0.0) {
            return IndexProbe::RibbonRejected;
        }
        self.probe_segment_checked(run, key)
    }

    /// Probes the segment index using PtrHash / RE-PGM / sorted lookup when the caller has
    /// already verified `self.may_contain(&key.0.0) == true`, avoiding a duplicate BLAKE3
    /// Ribbon hash and GF(2) parity evaluation on every hit.
    pub(crate) fn probe_segment_checked(self, run: &[u8], key: &Key) -> IndexProbe {
        if self.count != run.len() / ENTRY {
            return IndexProbe::Sorted(format::find(run, &key.0));
        }
        if let Some(hash) = PtrHashRef::from_verified_bytes(self.hash) {
            let slot = hash.index(&key.0.0);
            let Some(row) = slot
                .checked_mul(4)
                .and_then(|at| read_u32(self.rows, at))
                .map(|row| row as usize)
                .filter(|&row| row < self.count)
            else {
                return IndexProbe::Sorted(format::find(run, &key.0));
            };
            return IndexProbe::Perfect((format::key_at(run, row) == key.0).then_some(row));
        }
        match RePgmView::from_verified_bytes(self.learned) {
            Ok(learned) => {
                let window = learned.predict_range(digest_prefix(&key.0.0));
                let Some(rows) = window
                    .start
                    .checked_mul(ENTRY)
                    .zip(window.end.checked_mul(ENTRY))
                    .filter(|&(start, end)| start <= end)
                    .and_then(|(start, end)| run.get(start..end))
                else {
                    return IndexProbe::Sorted(format::find(run, &key.0));
                };
                return IndexProbe::Learned(
                    format::find(rows, &key.0).map(|row| row + window.start),
                );
            }
            Err(
                crate::re_pgm::Error::InvalidHeader
                | crate::re_pgm::Error::InvalidChecksum
                | crate::re_pgm::Error::InvalidLayout
                | crate::re_pgm::Error::Unsorted { .. }
                | crate::re_pgm::Error::TooLarge
                | crate::re_pgm::Error::Allocation,
            ) => {}
        }
        IndexProbe::Sorted(format::find(run, &key.0))
    }
}

pub(super) fn probe_segment(accel: Option<SealedAccel<'_>>, run: &[u8], key: &Key) -> IndexProbe {
    match accel {
        Some(accel) => accel.probe_segment(run, key),
        None => IndexProbe::Sorted(format::find(run, &key.0)),
    }
}

pub(super) fn probe_segment_checked(
    accel: Option<SealedAccel<'_>>,
    run: &[u8],
    key: &Key,
) -> IndexProbe {
    match accel {
        Some(accel) => accel.probe_segment_checked(run, key),
        None => IndexProbe::Sorted(format::find(run, &key.0)),
    }
}

pub(crate) struct SidecarIndex {
    mapping: Option<Mapping>,
    shared: Option<SidecarMapped>,
    entries: Map<[u8; 32], SnapshotSidecar, BuildKeyHasher, Kept>,
    mapped_bytes: u64,
    torn_tail: bool,
}

impl SidecarIndex {
    pub(crate) fn new() -> Self {
        Self {
            mapping: None,
            shared: None,
            entries: Map::new(MapOpts {
                hasher: BuildKeyHasher::default(),
                alloc: SIDECAR_ALLOC,
                capacity: None,
            }),
            mapped_bytes: 0,
            torn_tail: false,
        }
    }

    pub(crate) fn set_mapping(&mut self, map: Mapping) {
        self.mapped_bytes = map.bytes().len() as u64;
        self.mapping = Some(map);
    }

    pub(crate) fn shared_mapped(&self) -> Option<SidecarMapped> {
        Some(SidecarMapped(self.shared.as_ref()?.0.share()))
    }

    pub(crate) fn index_manifest(&mut self, segments: &[Segment], roots: &[Root]) {
        let Some(map) = self.mapping.take() else { return };
        self.entries.retain(|_, slot| matches!(slot, SnapshotSidecar::Owned(_)));
        let mut live = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc: SIDECAR_ALLOC,
            capacity: Some(segments.len().saturating_add(roots.len())),
        });
        for segment in segments {
            live.insert(segment.digest.0, segment.count);
        }
        for root in roots {
            live.insert(root_filter_digest(&root.key).0, 0u32);
        }
        let mut states = Vec::with_capacity_in(live.len(), SIDECAR_ALLOC);
        let mut at = 0;
        while let Some((digest, mut layout)) = SidecarRef::parse(map.bytes(), at, states.len()) {
            if live.get(&digest.0) == Some(&layout.entry_count) {
                match self.entries.get(&digest.0) {
                    Some(SnapshotSidecar::Owned(_)) => {}
                    Some(SnapshotSidecar::Mapped(previous)) => {
                        // A complete later frame supersedes the earlier one. If its
                        // lazy verification fails, the segment run remains authoritative.
                        layout.slot = previous.slot;
                        self.entries.insert(digest.0, SnapshotSidecar::Mapped(layout));
                    }
                    None => {
                        states.push(AtomicU8::new(STATE_UNVERIFIED));
                        self.entries.insert(digest.0, SnapshotSidecar::Mapped(layout));
                    }
                }
            }
            at += layout.record_len;
        }
        self.torn_tail = at != map.bytes().len();
        self.shared =
            Some(SidecarMapped(Arc::new_in(MappedRecords { map, states }, SIDECAR_ALLOC)));
    }

    pub(crate) fn insert_owned(&mut self, record: Vec<u8, Kept>) {
        let Some((digest, layout)) = SidecarRef::parse(&record, 0, 0) else { return };
        // Verify CRC and accelerator layout once before admitting into `SidecarOwned`, ensuring
        // `PtrHashRef::from_verified_bytes` and `RePgmView::from_verified_bytes` only ever read
        // proved sidecar bytes.
        if !layout.valid(&record) {
            return;
        }
        let owned = Arc::new_in(SidecarOwned { record, layout }, SIDECAR_ALLOC);
        self.entries.insert(digest.0, SnapshotSidecar::Owned(owned));
    }

    pub(crate) fn prune(&mut self, segments: &[Segment], roots: &[Root]) {
        let mut live = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc: SIDECAR_ALLOC,
            capacity: Some(segments.len().saturating_add(roots.len())),
        });
        for segment in segments {
            live.insert(segment.digest.0, ());
        }
        for root in roots {
            live.insert(root_filter_digest(&root.key).0, ());
        }
        self.entries.retain(|digest, _| live.get(digest).is_some());
    }

    pub(crate) fn corrupt(&self) -> u32 {
        self.shared.as_ref().map_or(0, |shared| {
            shared.0.states.iter().fold(0u32, |count, state| {
                count.saturating_add(u32::from(state.load(Ordering::Relaxed) == STATE_CORRUPT))
            })
        })
    }

    pub(crate) fn note_written(&mut self, replaced: bool, len: u64) {
        if replaced {
            self.mapped_bytes = len;
            self.torn_tail = false;
        } else {
            self.mapped_bytes = self.mapped_bytes.saturating_add(len);
        }
    }

    pub(crate) fn has_torn_tail(&self) -> bool {
        self.torn_tail
    }

    pub(crate) fn note_failed_append(&mut self) {
        self.torn_tail = true;
    }

    fn accel_digest(&self, digest: &ContentId, trust_corrupt: bool) -> Option<SealedAccel<'_>> {
        match self.entries.get(&digest.0)? {
            SnapshotSidecar::Mapped(layout) => {
                SidecarRef { trust_corrupt, ..*layout }.accel(self.shared.as_ref())
            }
            SnapshotSidecar::Owned(owned) => owned.accel(),
        }
    }

    pub(crate) fn accel(&self, seg: &Segment, trust_corrupt: bool) -> Option<SealedAccel<'_>> {
        self.accel_digest(&seg.digest, trust_corrupt)
            .filter(|accel| accel.count == seg.count as usize)
    }

    pub(crate) fn may_contain(&self, seg: &Segment, key: &[u8; 32], trust_corrupt: bool) -> bool {
        self.accel(seg, trust_corrupt).is_none_or(|accel| accel.may_contain(key))
    }

    pub(crate) fn snapshot_ref(
        &self,
        seg: &Segment,
        trust_corrupt: bool,
    ) -> Option<SnapshotSidecar> {
        match self.entries.get(&seg.digest.0)? {
            SnapshotSidecar::Mapped(layout) => {
                Some(SnapshotSidecar::Mapped(SidecarRef { trust_corrupt, ..*layout }))
            }
            SnapshotSidecar::Owned(owned) => Some(SnapshotSidecar::Owned(owned.share())),
        }
    }

    pub(crate) fn may_contain_any_digest<'k>(
        &self,
        digest: &ContentId,
        mut keys: impl Iterator<Item = &'k [u8; 32]>,
        trust_corrupt: bool,
    ) -> Option<bool> {
        let accel = self.accel_digest(digest, trust_corrupt)?;
        Some(keys.any(|key| accel.may_contain(key)))
    }

    pub(crate) fn raw_record_digest(&self, digest: &ContentId) -> Option<&[u8]> {
        match self.entries.get(&digest.0)? {
            SnapshotSidecar::Mapped(layout) => layout.mapped_record(self.shared.as_ref()?),
            SnapshotSidecar::Owned(owned) => Some(&owned.record),
        }
    }

    pub(crate) fn raw_record(&self, seg: &Segment) -> Option<&[u8]> {
        self.raw_record_digest(&seg.digest)
    }

    fn layout(&self, digest: &ContentId) -> Option<SidecarRef> {
        match self.entries.get(&digest.0)? {
            SnapshotSidecar::Mapped(layout) => {
                let state = self.shared.as_ref()?.0.states.get(layout.slot)?;
                (state.load(Ordering::Relaxed) != STATE_CORRUPT).then_some(*layout)
            }
            SnapshotSidecar::Owned(owned) => Some(owned.layout),
        }
    }

    pub(crate) fn has(&self, seg: &Segment) -> bool {
        self.has_digest(&seg.digest)
    }

    pub(crate) fn has_digest(&self, digest: &ContentId) -> bool {
        self.layout(digest).is_some()
    }

    pub(crate) fn has_sealed(&self, seg: &Segment) -> bool {
        self.layout(&seg.digest).is_some_and(|layout| layout.flags & FLAG_SEALED_ACCEL != 0)
    }

    pub(crate) fn live_bytes_for_keys(&self, segments: &[Segment], root_keys: &[ContentId]) -> u64 {
        segments
            .iter()
            .filter(|seg| seg.local)
            .map(|seg| seg.digest)
            .chain(root_keys.iter().map(root_filter_digest))
            .filter_map(|digest| self.layout(&digest))
            .fold(0u64, |sum, layout| sum.saturating_add(layout.record_len as u64))
    }

    pub(crate) fn needs_compact_for(
        &self,
        segments: &[Segment],
        root_keys: &[ContentId],
        pending_bytes: u64,
    ) -> bool {
        let live = self.live_bytes_for_keys(segments, root_keys).saturating_add(pending_bytes);
        self.mapped_bytes > live.saturating_mul(2).saturating_add(64 << 10)
    }

    pub(crate) fn needs_urgent_compact_for(
        &self,
        segments: &[Segment],
        root_keys: &[ContentId],
        pending_bytes: u64,
    ) -> bool {
        let live = self.live_bytes_for_keys(segments, root_keys).saturating_add(pending_bytes);
        self.mapped_bytes > live.saturating_mul(4).saturating_add(1 << 20)
    }
}

#[cfg(test)]
mod tests {
    use super::super::par::{Serial, ShuffledPar};
    use super::*;
    use blaze_keyed::kind::Namespace;

    #[test]
    fn mapped_records_keep_the_latest_live_frame_and_detect_a_torn_tail() {
        let mut run = Vec::new_in(SIDECAR_ALLOC);
        for i in 0..128u64 {
            run.extend_from_slice(&i.to_be_bytes());
            run.resize(run.len() + ENTRY - 8, 0);
        }
        let digest = ContentId::of("sidecar test run", &run);
        let seg = Segment {
            id: u64::from_le_bytes(digest.0[..8].try_into().unwrap()),
            digest,
            count: 128,
            len: run.len() as u64,
            index_at: 0,
            namespace: Namespace::LOCAL,
            temperature: format::Temperature::Warm,
            generation: 1,
            boot: 1,
            local: true,
            published: false,
            sealed: true,
            touched: 0,
        };
        let mut bytes = SidecarBuilder::build_ribbon_from_run(&run, &digest);
        bytes.extend_from_slice(&SidecarBuilder::build_ribbon_from_run(&run, &ContentId([0; 32])));
        let sealed = SidecarBuilder::build_sealed_from_run(&run, &digest);
        bytes.extend_from_slice(&sealed);
        bytes.extend_from_slice(&sealed[..RECORD_HEADER + 1]);
        let mut index = SidecarIndex::new();
        index.set_mapping(Mapping::copy(&bytes));
        index.index_manifest(&[seg], &[]);
        assert!(index.has_torn_tail());
        assert_eq!(index.shared.as_ref().unwrap().0.states.len(), 1);
        assert_eq!(index.raw_record(&seg), Some(sealed.as_slice()));
        assert!(index.has_sealed(&seg));
        let key = Key(format::key_at(&run, 64));
        assert!(matches!(
            probe_segment(index.accel(&seg, false), &run, &key),
            IndexProbe::Learned(Some(64))
        ));

        let mut bytes = SidecarBuilder::build_ribbon_from_run(&run, &digest);
        let later = bytes.len();
        bytes.extend_from_slice(&sealed);
        bytes[later + CRC_AT] ^= 1;
        let mut index = SidecarIndex::new();
        index.set_mapping(Mapping::copy(&bytes));
        index.index_manifest(&[seg], &[]);
        assert!(!index.has_torn_tail());
        assert!(matches!(
            probe_segment(index.accel(&seg, false), &run, &key),
            IndexProbe::Sorted(Some(64))
        ));
        assert_eq!(index.corrupt(), 1);
        assert!(!index.has_sealed(&seg));
    }

    #[test]
    fn sparse_live_root_offsets_borrow_their_exact_frames() {
        let mut bytes = Vec::new_in(SIDECAR_ALLOC);
        let mut roots = Vec::new_in(SIDECAR_ALLOC);
        let mut records = Vec::new_in(SIDECAR_ALLOC);
        for i in 0..512u32 {
            let key = ContentId::of("sidecar offset test", &i.to_le_bytes());
            let digest = root_filter_digest(&key);
            let mut builder = SidecarBuilder::with_width(1, Width::Ten);
            builder.insert(&key.0);
            let record = builder.finish(&digest);
            let at = bytes.len();
            bytes.extend_from_slice(&record);
            if i % 2 == 0 {
                roots.push(Root {
                    name: String::new(),
                    key,
                    generation: 1,
                    expires_ns: u64::MAX,
                    fifo: Default::default(),
                });
                records.push((digest, at..bytes.len()));
            }
        }
        let mut index = SidecarIndex::new();
        index.set_mapping(Mapping::copy(&bytes));
        index.index_manifest(&[], &roots);
        assert_eq!(index.shared.as_ref().unwrap().0.states.len(), records.len());
        for (digest, range) in &records {
            assert_eq!(index.raw_record_digest(digest), Some(&bytes[range.clone()]));
        }
    }

    #[test]
    fn shuffled_collection_preserves_ribbon_image() {
        let mut keys = Vec::with_capacity_in(8192, SIDECAR_ALLOC);
        keys.extend((0..8192u32).map(|i| ContentId::of("sidecar ribbon keys", &i.to_le_bytes()).0));
        let digest = ContentId::of("sidecar ribbon segment", b"test");
        let serial =
            SidecarBuilder::build_par_from(keys.len(), |i| keys[i], Width::Eight, &digest, &Serial);
        let shuffled = SidecarBuilder::build_par_from(
            keys.len(),
            |i| keys[i],
            Width::Eight,
            &digest,
            &ShuffledPar::from_seed(8, 41),
        );
        assert_eq!(serial.as_slice(), shuffled.as_slice());
    }
}
