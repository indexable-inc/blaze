//! Append-only, digest-keyed Ribbon and sealed-segment accelerator records.
//! Untrusted or missing accelerators leave the sorted segment run authoritative.
//!
//! Each 16-byte-aligned frame starts with a 64-byte header: magic, version, digest,
//! entry count, the three index byte lengths, flags, and CRC-32C. Integers are
//! little-endian. The body is Ribbon, PtrHash, optional u32 row indices, then RE-PGM.
//! The CRC covers the header before its own field and the unpadded body.
//! Reverse frames use the Ribbon length for the digest list and entry count
//! for the number of index keys. A coverage frame closes each rooted batch
//! with the projected distinct-root fingerprint, generation and root count.
//! The head publishes the generation. Ahead-of-head certificates are misses.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::discarded_error)]

use core::sync::atomic::{AtomicU8, Ordering};

use blaze_core::Mapping;
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_ids::{ContentId, crc32c};
use blaze_int::Int;
use blaze_keyed::store::ENTRY;
use blaze_mem::{Kept, Tag as MemTag};
use blaze_own::{Arc, DropWith, Erased, Share, cap::Vec as CapVec, replace_linear};
use blaze_queue::SegQueue;

use crate::Key;
use crate::ptrhash::{PtrHash, PtrHashRef};
use crate::re_pgm::{Error as RePgmError, RePgm, RePgmView};
use crate::ribbon::{RibbonFilter, RibbonFilterRef, Width};

use super::format::{self, Root, Segment};
use super::par::Par;
use super::verified::IndexProbe;

pub(crate) const SIDECAR_ALLOC: Kept = Kept(MemTag::Store);
pub(super) static SIDECAR_OWNER: Erased<Kept> = Erased::new(SIDECAR_ALLOC);
pub(crate) const MAGIC: [u8; 4] = *b"BLPR";
// v1 used BLAKE3 for both Ribbon and PtrHash. Stop the scan before
// admitting any such frame. The unindexed tail schedules a rewrite.
pub(crate) const VERSION: u32 = 2;
pub(crate) const RECORD_HEADER: usize = 64;
pub(crate) const FLAG_HAS_ROWS: u32 = 1;
pub(crate) const FLAG_SEALED_ACCEL: u32 = 2;
// A second BLPR frame following a root filter. Its digest is the immutable
// root key. The body lists the root, followed indexes, then all leaf keys.
pub(super) const FLAG_REVERSE: u32 = 4;
pub(super) const FLAG_COVERAGE: u32 = 8;
const ALIGN: usize = 16;
const CRC_AT: usize = 60;
const STATE_UNVERIFIED: u8 = 0;
const STATE_VERIFYING: u8 = 1;
const STATE_VALID: u8 = 2;
const STATE_CORRUPT: u8 = 3;

pub(super) const PAR_MIN_KEYS: usize = 4096;

// Isolate exact counts from unrelated stores in parallel tests.
#[cfg(test)]
std::thread_local! {
    static ROOT_FILTER_DIGEST_CALLS: core::sync::atomic::AtomicUsize =
        const { core::sync::atomic::AtomicUsize::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_root_filter_digest_calls() {
    ROOT_FILTER_DIGEST_CALLS.with(|calls| calls.store(0, Ordering::Relaxed));
}

#[cfg(test)]
pub(crate) fn root_filter_digest_calls() -> usize {
    ROOT_FILTER_DIGEST_CALLS.with(|calls| calls.load(Ordering::Relaxed))
}

pub(crate) fn root_filter_digest(key: &ContentId) -> ContentId {
    #[cfg(test)]
    ROOT_FILTER_DIGEST_CALLS.with(|calls| calls.fetch_add(1, Ordering::Relaxed));
    ContentId::of("blaze plain root reach filter 1", &key.0)
}

fn digest_prefix(key: &[u8; 32]) -> u64 {
    let [a, b, c, d, e, f, g, h, ..] = *key;
    u64::from_be_bytes([a, b, c, d, e, f, g, h])
}

/// A frame always uses the store tag, even after ownership passes to a snapshot.
pub(crate) struct SidecarRecord(CapVec<u8>);

impl SidecarRecord {
    fn copy_frame(bytes: &[u8]) -> Self {
        with (alloc = SIDECAR_OWNER.handle()) { Self(CapVec::from_slice(bytes)) }
    }

    pub(crate) fn new() -> Self {
        Self(CapVec::new())
    }

    pub(crate) fn as_slice(&self) -> &[u8] {
        self.0.as_slice()
    }

    pub(super) fn with_reach(
        mut self,
        root: ContentId,
        indexes: &[([u8; 32], &[u8])],
        direct: &[u8],
    ) -> Self {
        let size = indexes.iter().try_fold(32usize, |sum, (_, keys)| {
            sum.checked_add(32)?.checked_add(keys.len())
        }).and_then(|n| n.checked_add(direct.len()));
        let Some(size) = size else { return self };
        let Ok(len) = size.narrow::<u32>() else { return self };
        let Ok(count) = indexes.len().narrow::<u32>() else { return self };
        if self.as_slice().is_empty() {
            return self;
        }
        let mut frame = Self::new();
        frame.extend_from_slice(&MAGIC);
        frame.extend_from_slice(&VERSION.to_le_bytes());
        frame.extend_from_slice(&root.0);
        for field in [count, len, 0, 0, FLAG_REVERSE, 0] {
            frame.extend_from_slice(&field.to_le_bytes());
        }
        frame.extend_from_slice(&root.0);
        for (index, _) in indexes {
            frame.extend_from_slice(index);
        }
        frame.extend_from_slice(direct);
        for (_, keys) in indexes {
            frame.extend_from_slice(keys);
        }
        let Some(crc) = checked_record_crc(frame.as_slice(), frame.as_slice().len()) else { return self };
        let Some(field) = frame.as_mut_slice().get_mut(CRC_AT..RECORD_HEADER) else { return self };
        field.copy_from_slice(&crc.to_le_bytes());
        self.extend_from_slice(frame.as_slice());
        self
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        with (alloc = SIDECAR_OWNER.handle()) { self.0.extend_from_slice(bytes); }
    }

    fn resize(&mut self, len: usize, byte: u8) {
        with (alloc = SIDECAR_OWNER.handle()) { self.0.resize(len, byte); }
    }

    fn as_mut_slice(&mut self) -> &mut [u8] {
        self.0.as_mut_slice()
    }
}

impl Drop for SidecarRecord {
    fn drop(&mut self) {
        replace_linear(&mut self.0, CapVec::new()).drop_with(SIDECAR_OWNER.handle());
    }
}

pub(crate) struct SidecarBuilder {
    keys: CapVec<[u8; 32]>,
    width: Width,
}

impl Drop for SidecarBuilder {
    fn drop(&mut self) {
        replace_linear(&mut self.keys, CapVec::new()).drop_with(SIDECAR_OWNER.handle());
    }
}

impl SidecarBuilder {
    /// A root's flattened indexes can exceed both an addressable key array
    /// and the frame's u32 Ribbon length even when each index fits separately.
    pub(crate) fn supports(count: usize, width: Width) -> bool {
        core::alloc::Layout::array::<[u8; 32]>(count).is_ok()
            && crate::ribbon::encoded_len(count, width).is_some_and(|len| u32::try_from(len).is_ok())
    }

    pub(crate) fn new(count: u32) -> Self {
        Self::with_width(count.widen_to::<usize>(), Width::Eight)
    }

    pub(crate) fn with_width(count: usize, width: Width) -> Self {
        let keys = with (alloc = SIDECAR_OWNER.handle()) { CapVec::with_capacity(count.min(PAR_MIN_KEYS)) };
        Self { keys, width }
    }

    pub(crate) fn insert(&mut self, key: &[u8; 32]) {
        with (alloc = SIDECAR_OWNER.handle()) { self.keys.push(*key); }
    }

    pub(crate) fn finish(self, digest: &ContentId) -> SidecarRecord {
        let count = if self.width == Width::Ten { 0 } else { self.keys.len() };
        Self::build(&self.keys, self.width, count, 0, digest)
    }

    pub(crate) fn build_ribbon_from_run(run: &[u8], digest: &ContentId) -> SidecarRecord {
        Self::build_from_run(run, digest, 0)
    }

    pub(crate) fn build_sealed_from_run(run: &[u8], digest: &ContentId) -> SidecarRecord {
        Self::build_from_run(run, digest, FLAG_SEALED_ACCEL)
    }

    fn build_from_run(run: &[u8], digest: &ContentId, flags: u32) -> SidecarRecord {
        let count = run.len() / ENTRY;
        let keys = with (alloc = SIDECAR_OWNER.handle()) { CapVec::try_with_capacity(count) };
        let Ok(keys) = keys else {
            return SidecarRecord::new();
        };
        let mut builder = Self { keys, width: Width::Eight };
        with (alloc = SIDECAR_OWNER.handle()) {
            builder.keys.extend_from_iter((0..count).map(|row| format::key_at(run, row).0));
        }
        Self::build(&builder.keys, builder.width, count, flags, digest)
    }

    pub(crate) fn build_par_from<P: Par>(
        count: usize,
        key_at: impl Fn(usize) -> [u8; 32] + Sync,
        width: Width,
        digest: &ContentId,
        par: &P,
    ) -> SidecarRecord {
        if !Self::supports(count, width) { return SidecarRecord::new(); }
        // A representable filter can still exceed the allocator's budget.
        let keys = with (alloc = SIDECAR_OWNER.handle()) { CapVec::try_with_capacity(count) };
        let Ok(keys) = keys else {
            return SidecarRecord::new();
        };
        let mut builder = Self { keys, width };
        if count >= PAR_MIN_KEYS && par.workers() > 1 {
            let grain = crate::ceil_ratio(count, par.workers().saturating_mul(2)).max(1024);
            with (alloc = SIDECAR_OWNER.handle()) { builder.keys.resize(count, [0; 32]); }
            par.for_each_mut_chunks(builder.keys.as_mut_slice(), grain, |lo, keys| {
                for (i, key) in keys.iter_mut().enumerate() {
                    *key = key_at(lo + i);
                }
            });
        } else {
            with (alloc = SIDECAR_OWNER.handle()) { builder.keys.extend_from_iter((0..count).map(key_at)); }
        }
        builder.finish(digest)
    }

    fn build(
        keys: &[[u8; 32]],
        width: Width,
        count: usize,
        mut flags: u32,
        digest: &ContentId,
    ) -> SidecarRecord {
        let hash = if flags != 0 && count >= 256 {
            PtrHash::build_with_hashes(keys, SIDECAR_ALLOC)
        } else {
            None
        };
        let learned = if flags != 0 && count >= 64 && hash.is_none() {
            match RePgm::try_build_by(count, |i| keys.get(i).map(digest_prefix), 8, SIDECAR_ALLOC) {
                Ok(index) => Some(index),
                Err(
                    RePgmError::Unsorted { .. }
                    | RePgmError::TooLarge(_)
                    | RePgmError::Allocation(_)
                    | RePgmError::InvalidHeader
                    | RePgmError::InvalidChecksum
                    | RePgmError::InvalidLayout,
                ) => None,
            }
        } else {
            None
        };
        let ptrhash = hash.as_ref().map_or([].as_slice(), |(table, _)| table.as_bytes());
        let repgm = learned.as_ref().map_or([].as_slice(), RePgm::as_bytes);
        let rows_len = if hash.is_some() {
            flags |= FLAG_HAS_ROWS;
            let Some(len) = count.checked_mul(4) else { return SidecarRecord::new() };
            len
        } else {
            0
        };
        let begin = |ribbon_len: usize| {
            use blaze_own::AllocFailure;

            let [Ok(count), Ok(ribbon), Ok(hash), Ok(learned)] =
                [count, ribbon_len, ptrhash.len(), repgm.len()].map(u32::try_from)
            else { return None };
            let raw_len = RECORD_HEADER.checked_add(ribbon_len)?
                .checked_add(ptrhash.len())?
                .checked_add(rows_len)?
                .checked_add(repgm.len())?;
            let capacity = raw_len.checked_add(ALIGN - 1)? & !(ALIGN - 1);
            with (alloc = SIDECAR_OWNER.handle()) {
                let mut record = match CapVec::try_with_capacity(capacity) {
                    Ok(record) => record,
                    Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => {
                        return None;
                    }
                };
                record.extend_from_slice(&MAGIC);
                record.extend_from_slice(&VERSION.to_le_bytes());
                record.extend_from_slice(&digest.0);
                for value in [count, ribbon, hash, learned] {
                    record.extend_from_slice(&value.to_le_bytes());
                }
                record.extend_from_slice(&flags.to_le_bytes());
                record.extend_from_slice(&[0; 4]);
                Some(record)
            }
        };
        let frame = with (alloc = SIDECAR_OWNER.handle()) { RibbonFilter::<Kept>::build_in(keys, width, begin) };
        let Some(frame) = frame else { return SidecarRecord::new() };
        let mut record = SidecarRecord(frame);
        record.extend_from_slice(ptrhash);
        if let Some((table, hashes)) = hash.as_ref() {
            let rows_at = record.as_slice().len();
            record.resize(rows_at + rows_len, 0);
            let table = table.as_ref();
            for (row, &hash) in hashes.iter().enumerate() {
                let Some(dest) = table.index_hashed(hash).checked_mul(4)
                    .and_then(|offset| rows_at.checked_add(offset))
                    .and_then(|at| record.as_mut_slice().get_mut(at..))
                    .and_then(|tail| tail.get_mut(..4))
                else { return SidecarRecord::new() };
                let Ok(row) = u32::try_from(row) else { return SidecarRecord::new() };
                dest.copy_from_slice(&row.to_le_bytes());
            }
        }
        record.extend_from_slice(repgm);
        let raw_len = record.as_slice().len();
        let Some(crc) = checked_record_crc(record.as_slice(), raw_len) else { return SidecarRecord::new() };
        let Some(field) = record.as_mut_slice().get_mut(CRC_AT..RECORD_HEADER) else { return SidecarRecord::new() };
        field.copy_from_slice(&crc.to_le_bytes());
        record.resize(crate::round_up(raw_len, ALIGN), 0);
        record
    }
}

fn read_u32(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*crate::prefix::<4>(bytes.get(at..)?)?))
}

fn checked_record_crc(record: &[u8], raw_len: usize) -> Option<u32> {
    Some(crc32c::extend(crc32c::crc32c(record.get(..CRC_AT)?), record.get(RECORD_HEADER..raw_len)?))
}

#[cfg(test)]
fn record_crc(record: &[u8], raw_len: usize) -> u32 {
    crate::must_some(checked_record_crc(record, raw_len), "complete test record")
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
        if !head.starts_with(&MAGIC) || read_u32(head, 4)? != VERSION {
            return None;
        }
        let mut layout = Self {
            slot,
            offset,
            record_len: 0,
            entry_count: read_u32(head, 40)?,
            ribbon_len: read_u32(head, 44)?.widen_to::<usize>(),
            ptrhash_len: read_u32(head, 48)?.widen_to::<usize>(),
            repgm_len: read_u32(head, 52)?.widen_to::<usize>(),
            flags: read_u32(head, 56)?,
            crc: read_u32(head, CRC_AT)?,
            trust_corrupt: false,
        };
        layout.record_len = layout.raw_len()?.checked_add(ALIGN - 1)? & !(ALIGN - 1);
        bytes.get(offset..offset.checked_add(layout.record_len)?)?;
        Some((ContentId(*crate::prefix::<32>(head.get(8..)?)?), layout))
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
            self.entry_count.widen_to::<usize>().checked_mul(4)
        }
    }

    fn parts(self, record: &[u8]) -> Option<SealedAccel<'_>> {
        let body = record.get(RECORD_HEADER..self.raw_len()?)?;
        let (ribbon, body) = (body.get(..self.ribbon_len)?, body.get(self.ribbon_len..)?);
        let (hash, body) = (body.get(..self.ptrhash_len)?, body.get(self.ptrhash_len..)?);
        let rows_len = self.rows_len()?;
        let (rows, learned) = (body.get(..rows_len)?, body.get(rows_len..)?);
        Some(SealedAccel {
            ribbon: RibbonFilterRef::from_bytes(ribbon)?,
            hash,
            rows,
            learned,
            count: self.entry_count.widen_to::<usize>(),
        })
    }

    fn valid(self, record: &[u8]) -> bool {
        let Some(raw_len) = self.raw_len() else { return false };
        if record.len() != self.record_len || raw_len > record.len()
            || self.flags & !(FLAG_HAS_ROWS | FLAG_SEALED_ACCEL) != 0
            || (self.ptrhash_len != 0) != (self.flags & FLAG_HAS_ROWS != 0)
            || (self.ptrhash_len != 0 && self.repgm_len != 0)
            || ((self.ptrhash_len != 0 || self.repgm_len != 0)
                && (self.entry_count == 0 || self.flags & FLAG_SEALED_ACCEL == 0))
            || checked_record_crc(record, raw_len) != Some(self.crc)
            || record.get(raw_len..).map_or(true, |pad| pad.iter().any(|&byte| byte != 0))
        {
            return false;
        }
        let Some(parts) = self.parts(record) else { return false };
        if !parts.ribbon.matches_sidecar(parts.count) {
            return false;
        }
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
                if !valid {
                    // Only the winner of STATE_VERIFYING reports this slot. Keep the
                    // notification on the mapping so old snapshots cannot taint a reload.
                    let digest = ContentId(*crate::prefix::<32>(record.get(8..)?)?);
                    shared.0.corrupt_slots.push((self.slot, digest));
                }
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
}

struct MappedRecords {
    map: Mapping,
    states: CapVec<AtomicU8>,
    // Verifiers publish once per bad slot. The first failure allocates the first block.
    corrupt_slots: SegQueue<(usize, ContentId), Kept>,
}

impl Drop for MappedRecords {
    fn drop(&mut self) {
        replace_linear(&mut self.states, CapVec::new()).drop_with(SIDECAR_OWNER.handle());
    }
}

pub(crate) struct SidecarMapped(Arc<MappedRecords, Kept>);

const _: fn() = || {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<SidecarMapped>();
};

pub(crate) struct SidecarOwned {
    record: SidecarRecord,
    layout: SidecarRef,
}

impl SidecarOwned {
    fn accel(&self) -> Option<SealedAccel<'_>> {
        self.layout.parts(self.record.as_slice())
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

    pub(crate) fn probe_segment(
        &self,
        mapped: Option<&SidecarMapped>,
        run: &[u8],
        key: &Key,
    ) -> IndexProbe {
        probe_segment(self.accel(mapped), run, key)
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
    /// already verified `self.may_contain(&key.0.0) == true`, avoiding a second Ribbon probe.
    pub(crate) fn probe_segment_checked(self, run: &[u8], key: &Key) -> IndexProbe {
        if self.count != run.len() / ENTRY {
            return IndexProbe::Sorted(format::find(run, &key.0));
        }
        if let Some(hash) = PtrHashRef::from_verified_bytes(self.hash) {
            let slot = hash.index(&key.0.0);
            let Some(row) = slot
                .checked_mul(4)
                .and_then(|at| read_u32(self.rows, at))
                .map(|row| row.widen_to::<usize>())
                .filter(|&row| row < self.count)
            else {
                return IndexProbe::Sorted(format::find(run, &key.0));
            };
            if format::key_at(run, row) == key.0 {
                return IndexProbe::Perfect(Some(row));
            }
            return IndexProbe::Sorted(format::find(run, &key.0));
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
                if let Some(row) = format::find(rows, &key.0) {
                    return IndexProbe::Learned(Some(row + window.start));
                }
            }
            Err(
                crate::re_pgm::Error::InvalidHeader
                | crate::re_pgm::Error::InvalidChecksum
                | crate::re_pgm::Error::InvalidLayout
                | crate::re_pgm::Error::Unsorted { .. }
                | crate::re_pgm::Error::TooLarge(_)
                | crate::re_pgm::Error::Allocation(_),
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

type DigestMap<T> = Map<[u8; 32], T, BuildKeyHasher, Kept>;

fn digest_map<T>() -> DigestMap<T> {
    Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: SIDECAR_ALLOC, capacity: None })
}

// The file id is derived from the digest. Generation, touch and lease changes
// do not affect sidecar membership.
#[derive(Clone, Copy)]
struct LiveSegment {
    count: u32,
    sealed: bool,
}

impl From<&Segment> for LiveSegment {
    fn from(seg: &Segment) -> Self {
        Self { count: seg.count, sealed: seg.sealed }
    }
}

/// Digests computed while staging a commit are private until its slot lands.
/// The commit may be refused or may ultimately omit some of its proposed roots.
pub(super) struct PendingRoots(DigestMap<ContentId>);

impl PendingRoots {
    pub(super) fn new() -> Self {
        Self(digest_map())
    }

    pub(super) fn digest(&mut self, index: &SidecarIndex, key: &ContentId) -> ContentId {
        index.root_digests.get(&key.0).copied().unwrap_or_else(|| {
            *self.0.entry(key.0).or_insert_with(|| root_filter_digest(key))
        })
    }
}

/// Collect actual edits while building the manifest. Until the slot lands, readers
/// continue to see the previous generation, even on a refused or retried flip.
pub(super) struct SidecarDelta {
    roots: DigestMap<(usize, usize)>,
    segments: DigestMap<Option<LiveSegment>>,
    filters: DigestMap<usize>,
    pending: PendingRoots,
}

impl SidecarDelta {
    pub(super) fn new() -> Self {
        Self { roots: digest_map(), segments: digest_map(), filters: digest_map(), pending: PendingRoots::new() }
    }

    pub(super) fn add_root(&mut self, key: ContentId) {
        self.roots.entry(key.0).or_insert((0, 0)).0 += 1;
    }

    pub(super) fn remove_root(&mut self, key: ContentId) {
        self.roots.entry(key.0).or_insert((0, 0)).1 += 1;
    }

    pub(super) fn set_segment(&mut self, seg: Segment) {
        self.segments.insert(seg.digest.0, seg.local.then(|| LiveSegment::from(&seg)));
    }

    pub(super) fn retired_segments(&self) -> impl Iterator<Item = ContentId> + '_ {
        self.segments.iter().filter_map(|(digest, row)| row.is_none().then_some(ContentId(*digest)))
    }

    pub(super) fn remove_segment(&mut self, digest: ContentId) {
        self.segments.insert(digest.0, None);
    }

    pub(super) fn resolve(&mut self, index: &SidecarIndex, pending: PendingRoots) {
        self.pending = pending;
        for (key, &(added, removed)) in self.roots.iter() {
            let digest = self.pending.digest(index, &ContentId(*key));
            let old = index.filter_refs.get(&digest.0).copied().unwrap_or(0);
            self.filters.insert(digest.0, old.saturating_add(added).saturating_sub(removed));
        }
    }

    pub(super) fn live(&self, index: &SidecarIndex, digest: &ContentId) -> bool {
        self.segments.get(&digest.0).map_or_else(
            || index.segments.contains_key(&digest.0),
            Option::is_some,
        ) || self.filters.get(&digest.0).or_else(|| index.filter_refs.get(&digest.0)).is_some_and(|&n| n != 0)
    }
}

// The manifest publishes membership. Persist immutable postings once per
// content-addressed root, so a failed flip leaves only unreferenced frames.
// A query pins a generation and the exact selected set of root identities
// (a collision-free fingerprint), including aliases while one is live.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Coverage {
    fingerprint: [u8; 32],
    distinct: u64,
}

impl Coverage {
    // Each distinct content identity contributes exactly once. This is a
    // fast rejection check only. The query verifies positive postings against mapped records.
    fn toggle(&mut self, digest: &[u8; 32], present: bool) {
        for (byte, delta) in self.fingerprint.iter_mut().zip(digest) {
            *byte ^= *delta;
        }
        if present {
            self.distinct += 1;
        } else {
            self.distinct -= 1;
        }
    }

    pub(super) fn projected(distinct: &[ContentId]) -> Self {
        let mut coverage = Self::default();
        for digest in distinct {
            coverage.toggle(&digest.0, true);
        }
        coverage
    }

    fn digest(&self) -> ContentId {
        ContentId::of("blaze plain reverse coverage 1", &self.fingerprint)
    }

    pub(super) fn append(self, generation: u64, bytes: &mut Vec<u8>) {
        if self.distinct == 0 {
            return;
        }
        let start = bytes.len();
        bytes.extend_from_slice(&MAGIC);
        bytes.extend_from_slice(&VERSION.to_le_bytes());
        bytes.extend_from_slice(&self.digest().0);
        for field in [0, 16, 0, 0, FLAG_COVERAGE] {
            bytes.extend_from_slice(&field.to_le_bytes());
        }
        let mut body = [0u8; 16];
        let (number, count) = body.split_at_mut(8);
        number.copy_from_slice(&generation.to_le_bytes());
        count.copy_from_slice(&self.distinct.to_le_bytes());
        let Some(header) = bytes.get(start..) else { return };
        let crc = crc32c::extend(crc32c::crc32c(header), &body);
        bytes.extend_from_slice(&crc.to_le_bytes());
        bytes.extend_from_slice(&body);
    }

    fn verify(self, digest: ContentId, layout: SidecarRef, record: &[u8]) -> Option<u64> {
        if digest != self.digest() || layout.entry_count != 0 || layout.ribbon_len != 16
            || layout.ptrhash_len != 0 || layout.repgm_len != 0
            || checked_record_crc(record, record.len()) != Some(layout.crc)
        {
            return None;
        }
        let body = record.get(RECORD_HEADER..)?;
        let generation = u64::from_le_bytes(*crate::prefix::<8>(body)?);
        (body.get(8..)? == self.distinct.to_le_bytes()).then_some(generation)
    }
}

// Most keys have one owner. Avoid a heap allocation per leaf in that case.
enum Witnesses {
    One(ContentId),
    Shared {
        roots: blaze_own::Vec<ContentId, Kept>,
        positions: DigestMap<usize>,
    },
}

impl Witnesses {
    fn add(&mut self, filter: ContentId) {
        match self {
            Self::One(first) => {
                if *first != filter {
                    let mut positions = digest_map();
                    positions.insert(first.0, 0);
                    positions.insert(filter.0, 1);
                    *self = Self::Shared {
                        roots: blaze_own::Vec::from_array_in([*first, filter], SIDECAR_ALLOC),
                        positions,
                    };
                }
            }
            Self::Shared { roots, positions } => {
                if !positions.contains_key(&filter.0) {
                    positions.insert(filter.0, roots.len());
                    roots.push(filter);
                }
            }
        }
    }

    fn remove_last(&mut self, filter: &ContentId, count: &mut impl FnMut()) -> bool {
        match self {
            Self::One(root) => root == filter,
            Self::Shared { roots, positions } => {
                // A frame can mention a key repeatedly. Only its first removal
                // moves the tail witness, whose slot is the only one to repair.
                count();
                let Some(slot) = positions.remove(&filter.0) else { return false };
                count();
                if let Some(last) = roots.pop()
                    && let Some(hole) = roots.as_mut_slice().get_mut(slot)
                {
                    count();
                    *hole = last;
                    count();
                    positions.insert(last.0, slot);
                }
                if let [only] = roots.as_slice() {
                    *self = Self::One(*only);
                }
                false
            }
        }
    }
}

struct ReverseIndex {
    coverage: Coverage,
    generation: Option<u64>,
    frames: DigestMap<SidecarRecord>,
    postings: DigestMap<Witnesses>,
    #[cfg(test)]
    posting_work: usize,
    bytes: u64,
}

impl ReverseIndex {
    fn admit(&mut self, filter: ContentId, root: ContentId, layout: SidecarRef, record: &[u8]) {
        if layout.flags != FLAG_REVERSE || layout.ptrhash_len != 0 || layout.repgm_len != 0
            || layout.ribbon_len % 32 != 0 || layout.entry_count.widen_to::<usize>() >= layout.ribbon_len / 32
            || record.len() != layout.record_len || checked_record_crc(record, record.len()) != Some(layout.crc)
            || self.frames.contains_key(&filter.0)
        {
            return;
        }
        let Some(body) = record.get(RECORD_HEADER..) else { return };
        if !body.starts_with(&root.0) {
            return;
        }
        let frame = SidecarRecord::copy_frame(record);
        for key in body.chunks_exact(32).filter_map(crate::prefix::<32>) {
            self.postings.entry(*key).or_insert(Witnesses::One(filter)).add(filter);
        }
        self.bytes += record.len().widen_to::<u64>();
        self.frames.insert(filter.0, frame);
    }

    fn discard(&mut self, filter: &ContentId) {
        let mut count = || {
            #[cfg(test)]
            {
                self.posting_work = self.posting_work.saturating_add(1);
            }
        };
        count();
        let Some(frame) = self.frames.remove(&filter.0) else { return };
        self.bytes -= frame.as_slice().len().widen_to::<u64>();
        let Some(body) = frame.as_slice().get(RECORD_HEADER..) else { return };
        for key in body.chunks_exact(32).filter_map(crate::prefix::<32>) {
            count();
            if self.postings.get_mut(key).is_some_and(|roots| roots.remove_last(filter, &mut count)) {
                count();
                self.postings.remove(key);
            }
        }
    }
}

pub(crate) struct SidecarIndex {
    reverse: ReverseIndex,
    root_digests: DigestMap<ContentId>,
    filter_refs: DigestMap<usize>,
    segments: DigestMap<LiveSegment>,
    missing_sidecar_segs: DigestMap<bool>,
    live_bytes: u64,
    mapping: Option<Mapping>,
    shared: Option<SidecarMapped>,
    entries: DigestMap<SnapshotSidecar>,
    mapped_bytes: u64,
    torn_tail: bool,
}

impl SidecarIndex {
    pub(crate) fn new() -> Self {
        Self {
            reverse: ReverseIndex {
                coverage: Coverage::default(), generation: None,
                frames: digest_map(), postings: digest_map(), bytes: 0,
                #[cfg(test)]
                posting_work: 0,
            },
            mapping: None,
            shared: None,
            entries: digest_map(),
            root_digests: digest_map(),
            filter_refs: digest_map(),
            segments: digest_map(),
            missing_sidecar_segs: digest_map(),
            live_bytes: 0,
            mapped_bytes: 0,
            torn_tail: false,
        }
    }

    pub(super) fn next_coverage(&self, delta: &SidecarDelta) -> Coverage {
        let mut next = self.reverse.coverage;
        for (digest, &refs) in delta.filters.iter() {
            if self.filter_refs.contains_key(digest) != (refs != 0) {
                next.toggle(digest, refs != 0);
            }
        }
        next
    }

    pub(super) fn bind_generation(&mut self, generation: u64) {
        self.reverse.generation = Some(generation);
    }

    // Admission establishes frame coverage, never the truth of a posting.
    pub(super) fn covers_roots(&self, generation: u64) -> bool {
        self.reverse.generation == Some(generation)
            && self.reverse.frames.len() == self.filter_refs.len()
    }

    #[cfg(test)]
    pub(super) fn posting_work(&self) -> usize {
        self.reverse.posting_work
    }

    pub(super) fn candidates(&self, key: &[u8; 32]) -> &[ContentId] {
        match self.reverse.postings.get(key) {
            None => &[],
            Some(Witnesses::One(filter)) => core::slice::from_ref(filter),
            Some(Witnesses::Shared { roots, .. }) => roots.as_slice(),
        }
    }

    pub(super) fn reverse_frame(&self, digest: &ContentId) -> Option<&[u8]> {
        self.reverse.frames.get(&digest.0).map(SidecarRecord::as_slice)
    }

    pub(crate) fn set_mapping(&mut self, map: Mapping) {
        self.mapped_bytes = map.bytes().len().widen_to::<u64>();
        self.mapping = Some(map);
    }

    pub(crate) fn shared_mapped(&self) -> Option<SidecarMapped> {
        Some(SidecarMapped(self.shared.as_ref()?.0.share()))
    }

    pub(crate) fn index_manifest(&mut self, segments: &[Segment], roots: &[Root]) {
        // On open there is no previous generation to diff. Even a store without
        // a ribbon file needs its live sets before the first lazy map or commit.
        for seg in segments.iter().filter(|seg| seg.local) {
            self.segments.insert(seg.digest.0, LiveSegment::from(seg));
        }
        for root in roots {
            let digest = self.intern_root(&root.key);
            *self.filter_refs.entry(digest.0).or_insert(0) += 1;
        }
        for digest in self.filter_refs.keys() {
            self.reverse.coverage.toggle(digest, true);
        }
        let Some(map) = self.mapping.take() else { return };
        let states = with (alloc = SIDECAR_OWNER.handle()) {
            let mut states = CapVec::with_capacity(self.segments.len() + self.filter_refs.len());
            let mut at = 0;
            while let Some((digest, mut layout)) = SidecarRef::parse(map.bytes(), at, states.len()) {
                if layout.flags == FLAG_COVERAGE {
                    self.reverse.generation = map.bytes().get(at..at + layout.record_len)
                        .and_then(|record| self.reverse.coverage.verify(digest, layout, record));
                } else if layout.flags == FLAG_REVERSE {
                    if let Some(&filter) = self.root_digests.get(&digest.0)
                        && let Some(record) = map.bytes().get(at..at + layout.record_len)
                    {
                        self.reverse.admit(filter, digest, layout, record);
                    }
                } else if self.segments.get(&digest.0).is_some_and(|seg| seg.count == layout.entry_count)
                    || (layout.entry_count == 0 && self.filter_refs.contains_key(&digest.0))
                {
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
            states
        };
        let records = MappedRecords { map, states, corrupt_slots: SegQueue::new_in(SIDECAR_ALLOC) };
        self.shared = Some(SidecarMapped(Arc::new_in(records, SIDECAR_ALLOC)));
        self.live_bytes = self.entries.values().map(Self::record_len).sum();
    }

    pub(super) fn insert_owned(&mut self, record: SidecarRecord, mapped: impl Fn(u64) -> bool) {
        let Some((digest, layout)) = SidecarRef::parse(record.as_slice(), 0, 0) else { return };
        // Verify CRC and accelerator layout once before admitting into `SidecarOwned`, ensuring
        // `PtrHashRef::from_verified_bytes` and `RePgmView::from_verified_bytes` only ever read
        // proved sidecar bytes.
        let Some(bytes) = record.as_slice().get(..layout.record_len) else { return };
        if !layout.valid(bytes) {
            return;
        }
        self.discard(&digest);
        if let Some(tail) = record.as_slice().get(layout.record_len..)
            && let Some((root, reverse)) = SidecarRef::parse(tail, 0, 0)
            && self.root_digests.get(&root.0) == Some(&digest)
        {
            self.reverse.admit(digest, root, reverse, tail);
        }
        // Truncating a combined frame would keep the reverse bytes' capacity
        // alive in every snapshot that holds the filter.
        let record = if bytes.len() == record.as_slice().len() {
            record
        } else {
            SidecarRecord::copy_frame(bytes)
        };
        let owned = Arc::new_in(SidecarOwned { record, layout }, SIDECAR_ALLOC);
        self.live_bytes += layout.record_len.widen_to::<u64>();
        self.entries.insert(digest.0, SnapshotSidecar::Owned(owned));
        self.missing_sidecar_segs.remove(&digest.0);
        if layout.flags & FLAG_SEALED_ACCEL == 0 && mapped(format::segment_id(&digest)) {
            self.mapped(&digest);
        }
    }

    fn record_len(entry: &SnapshotSidecar) -> u64 {
        match entry {
            SnapshotSidecar::Mapped(layout) => layout.record_len.widen_to::<u64>(),
            SnapshotSidecar::Owned(owned) => owned.layout.record_len.widen_to::<u64>(),
        }
    }

    fn discard(&mut self, digest: &ContentId) {
        self.reverse.discard(digest);
        if let Some(old) = self.entries.remove(&digest.0) {
            self.live_bytes -= Self::record_len(&old);
        }
    }

    fn intern_root(&mut self, key: &ContentId) -> ContentId {
        *self.root_digests.entry(key.0).or_insert_with(|| root_filter_digest(key))
    }

    pub(super) fn root_digest(&self, key: &ContentId) -> ContentId {
        self.root_digests.get(&key.0).copied().unwrap_or_else(|| root_filter_digest(key))
    }

    /// Only a foreign generation needs a complete membership diff.
    pub(super) fn reload(&self, segments: &[Segment], roots: &[Root]) -> SidecarDelta {
        let mut delta = SidecarDelta::new();
        for (key, digest) in self.root_digests.iter() {
            let refs = self.filter_refs.get(&digest.0).copied().unwrap_or(0);
            delta.roots.insert(*key, (0, refs));
        }
        for root in roots {
            delta.add_root(root.key);
        }
        for digest in self.segments.keys() {
            delta.remove_segment(ContentId(*digest));
        }
        for seg in segments {
            delta.set_segment(*seg);
        }
        delta
    }

    pub(super) fn apply(&mut self, delta: SidecarDelta, mapped: impl Fn(u64) -> bool) {
        for (key, &(added, removed)) in delta.roots.iter() {
            let digest = self.root_digests.get(key).or_else(|| delta.pending.0.get(key))
                .copied().unwrap_or_else(|| root_filter_digest(&ContentId(*key)));
            let refs = delta.filters.get(&digest.0).copied().unwrap_or_else(|| {
                self.filter_refs.get(&digest.0).copied().unwrap_or(0)
                    .saturating_add(added).saturating_sub(removed)
            });
            if self.filter_refs.contains_key(&digest.0) != (refs != 0) {
                self.reverse.coverage.toggle(&digest.0, refs != 0);
            }
            if refs == 0 {
                self.root_digests.remove(key);
                self.filter_refs.remove(&digest.0);
                self.discard(&digest);
            } else {
                self.root_digests.insert(*key, digest);
                self.filter_refs.insert(digest.0, refs);
            }
        }
        for (digest, next) in delta.segments {
            self.missing_sidecar_segs.remove(&digest);
            if let Some(seg) = next {
                self.segments.insert(digest, seg);
                let digest = ContentId(digest);
                if mapped(format::segment_id(&digest)) {
                    self.mapped(&digest);
                }
            } else {
                self.segments.remove(&digest);
                self.discard(&ContentId(digest));
            }
        }
    }

    // Only mapped local runs can be backfilled. A lazy map makes the run eligible.
    pub(super) fn mapped(&mut self, digest: &ContentId) {
        let Some(seg) = self.segments.get(&digest.0) else { return };
        if self.layout(digest).map_or(true, |layout| seg.sealed && layout.flags & FLAG_SEALED_ACCEL == 0) {
            self.missing_sidecar_segs.insert(digest.0, seg.sealed);
        }
    }

    pub(super) fn has_missing(&self) -> bool {
        !self.missing_sidecar_segs.is_empty()
    }

    pub(super) fn missing(&self) -> impl Iterator<Item = (ContentId, bool)> + '_ {
        // Backfill order determines the order of appended records.
        // The iterator owns its buffer beyond this scope, including when abandoned early.
        let mut missing = blaze_own::Vec::with_capacity_in(self.missing_sidecar_segs.len(), SIDECAR_ALLOC);
        missing.extend(self.missing_sidecar_segs.iter().map(|(digest, sealed)| (ContentId(*digest), *sealed)));
        missing.sort_unstable_by_key(|&(digest, _)| digest);
        missing.into_iter()
    }

    pub(super) fn drain_corrupt(&mut self, mapped: impl Fn(u64) -> bool) {
        while let Some(digest) = self.take_corrupt_digest() {
            self.discard(&digest);
            if mapped(format::segment_id(&digest)) {
                self.mapped(&digest);
            }
        }
    }

    fn take_corrupt_digest(&self) -> Option<ContentId> {
        let pending = &self.shared.as_ref()?.0.corrupt_slots;
        while let Some((slot, digest)) = pending.pop() {
            if let Some(SnapshotSidecar::Mapped(layout)) = self.entries.get(&digest.0) {
                if layout.slot == slot {
                    return Some(digest);
                }
            }
        }
        None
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
            .filter(|accel| accel.count == seg.count.widen_to::<usize>())
    }

    pub(crate) fn may_contain(&self, seg: &Segment, key: &[u8; 32], trust_corrupt: bool) -> bool {
        self.accel(seg, trust_corrupt).map_or(true, |accel| accel.may_contain(key))
    }

    pub(crate) fn snapshot_ref(
        &self,
        seg: &Segment,
        trust_corrupt: bool,
    ) -> Option<SnapshotSidecar> {
        // Snapshots can reject a key before mapping the run, so the later
        // probe_segment count check cannot protect this path.
        match self.entries.get(&seg.digest.0)? {
            SnapshotSidecar::Mapped(layout) => (layout.entry_count == seg.count)
                .then_some(SnapshotSidecar::Mapped(SidecarRef { trust_corrupt, ..*layout })),
            SnapshotSidecar::Owned(owned) => (owned.layout.entry_count == seg.count)
                .then(|| SnapshotSidecar::Owned(owned.share())),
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
            SnapshotSidecar::Owned(owned) => Some(owned.record.as_slice()),
        }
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

    pub(super) fn live_bytes(&self) -> u64 {
        self.live_bytes.saturating_add(self.reverse.bytes)
    }

    /// Rebuild membership independently of the incremental edits at simulation checkpoints.
    #[cfg(test)]
    pub(super) fn assert_matches(&self, manifest: &format::Manifest, mapped: impl Fn(u64) -> bool) {
        let mut refs = std::collections::BTreeMap::new();
        for root in &manifest.roots {
            *refs.entry(root.key).or_insert(0usize) += 1;
        }
        assert_eq!(self.root_digests.len(), refs.len());
        assert_eq!(self.filter_refs.len(), refs.len());
        for (key, count) in refs {
            let digest = root_filter_digest(&key);
            assert_eq!(self.root_digest(&key), digest);
            assert_eq!(self.filter_refs.get(&digest.0), Some(&count));
        }
        let mut missing = 0;
        let mut local = 0;
        for seg in manifest.segments.iter().filter(|seg| seg.local) {
            local += 1;
            let live = crate::must_some(self.segments.get(&seg.digest.0), "live local segment");
            assert_eq!((live.count, live.sealed), (seg.count, seg.sealed));
            let present = if seg.sealed { self.has_sealed(seg) } else { self.has(seg) };
            if mapped(seg.id) && !present {
                missing += 1;
                assert_eq!(self.missing_sidecar_segs.get(&seg.digest.0), Some(&seg.sealed));
            }
        }
        assert_eq!(self.segments.len(), local);
        assert_eq!(self.missing_sidecar_segs.len(), missing);
        assert!(self.entries.keys().all(|key| self.segments.contains_key(key) || self.filter_refs.contains_key(key)));
        assert_eq!(self.live_bytes, self.entries.values().map(Self::record_len).sum::<u64>());
    }

    pub(super) fn needs_compact(&self, pending_bytes: u64, urgent: bool) -> bool {
        let live = self.live_bytes().saturating_add(pending_bytes);
        let (factor, slack) = if urgent { (4, 1 << 20) } else { (2, 64 << 10) };
        self.mapped_bytes > live.saturating_mul(factor).saturating_add(slack)
    }
}

#[cfg(test)]
mod tests {
    use super::super::par::{Serial, ShuffledPar};
    use super::{
        CRC_AT, CapVec, ContentId, ENTRY, IndexProbe, Int, Key, Mapping, PendingRoots, RECORD_HEADER, RePgm,
        Root, SIDECAR_ALLOC, SIDECAR_OWNER, Segment, SidecarBuilder, SidecarDelta, SidecarIndex,
        SidecarRecord, SidecarRef, Width, format, probe_segment, read_u32, record_crc,
        reset_root_filter_digest_calls, root_filter_digest, root_filter_digest_calls,
    };
    use crate::{must_ok, must_some};
    use blaze_keyed::kind::Namespace;

    #[test]
    fn owned_frames_split_capacity_and_charge_witness_relocation() {
        let mut index = SidecarIndex::new();
        let leaf = [42u8; 32];
        let mut total = 0u64;
        for n in 1..=3u8 {
            let root = ContentId([n; 32]);
            let digest = index.intern_root(&root);
            let mut builder = SidecarBuilder::with_width(2, Width::Ten);
            builder.insert(&root.0);
            builder.insert(&leaf);
            let combined = builder.finish(&digest).with_reach(root, &[], &leaf);
            total += combined.as_slice().len().widen_to::<u64>();
            index.insert_owned(combined, |_| false);
            assert_eq!(index.live_bytes(), total);
            let owned = match index.entries.get(&digest.0) {
                Some(super::SnapshotSidecar::Owned(filter)) => Some(filter),
                Some(super::SnapshotSidecar::Mapped(_)) | None => None,
            };
            let filter = must_some(owned, "owned filter");
            let frame = must_some(index.reverse.frames.get(&digest.0), "reverse frame");
            assert_eq!(filter.record.0.capacity(), filter.layout.record_len);
            assert_eq!(frame.0.capacity(), frame.as_slice().len());
        }
        // Frame lookup and two private root operations cost three. The
        // shared leaf costs three more for lookup, position removal and pop.
        // Removing the first witness also moves and repairs the tail.
        for (n, work, remaining) in [(1u8, 8, 2), (2, 6, 1), (3, 5, 0)] {
            let digest = root_filter_digest(&ContentId([n; 32]));
            let filter = must_some(index.raw_record_digest(&digest), "filter");
            let reverse = must_some(index.reverse_frame(&digest), "reverse");
            total -= (filter.len() + reverse.len()).widen_to::<u64>();
            let before = index.posting_work();
            index.discard(&digest);
            assert_eq!(index.posting_work() - before, work);
            assert_eq!(index.candidates(&leaf).len(), remaining);
            assert_eq!(index.live_bytes(), total);
        }
        assert_eq!(total, 0);
    }

    #[test]
    fn oversized_root_filters_are_refused_before_key_collection() {
        assert!(SidecarBuilder::supports(1, Width::Ten));
        assert!(!SidecarBuilder::supports(usize::MAX, Width::Ten));
        // The starts fit u32, but ten planes need more than 4 GiB.
        assert!(!SidecarBuilder::supports(3_500_000_000, Width::Ten));
    }

    #[test]
    fn incompatible_accelerators_cannot_hide_sorted_members() {
        let mut run = SidecarRecord::new();
        for i in 0..256u64 {
            run.extend_from_slice(&i.to_be_bytes());
            run.resize(run.as_slice().len() + ENTRY - 8, 0);
        }
        let digest = ContentId::of("sidecar fallback test", run.as_slice());
        let key = Key(format::key_at(run.as_slice(), 64));
        let mut record = SidecarBuilder::build_sealed_from_run(run.as_slice(), &digest);
        let (_, layout) = must_some(SidecarRef::parse(record.as_slice(), 0, 0), "parse sidecar frame");
        assert!(layout.valid(record.as_slice()));
        assert!(!layout.valid(&record.as_slice()[..RECORD_HEADER - 1]));
        let hash = RECORD_HEADER + layout.ribbon_len;
        let rows = hash + layout.ptrhash_len;
        let end = must_some(layout.raw_len(), "sidecar length");
        assert_eq!(end - rows, 256 * 4);
        // A stale but in-bounds permutation still passes structural checks.
        record.as_mut_slice()[rows..end].rotate_left(4);
        let crc = record_crc(record.as_slice(), end);
        record.as_mut_slice()[CRC_AT..RECORD_HEADER].copy_from_slice(&crc.to_le_bytes());
        let (_, layout) = must_some(SidecarRef::parse(record.as_slice(), 0, 0), "parse sidecar frame");
        assert!(layout.valid(record.as_slice()));
        assert!(matches!(probe_segment(layout.parts(record.as_slice()), run.as_slice(), &key), IndexProbe::Sorted(Some(64))));

        // A model for a disjoint run of the same size predicts an empty window.
        let model = must_ok(
            RePgm::build_by(256, |i| 256 + i.widen_to::<u64>(), 8, SIDECAR_ALLOC),
            "build disjoint model",
        );
        let mut accel = must_some(layout.parts(record.as_slice()), "sidecar parts");
        accel.hash = &[];
        accel.rows = &[];
        accel.learned = model.as_bytes();
        assert!(matches!(accel.probe_segment(run.as_slice(), &key), IndexProbe::Sorted(Some(64))));

        for tag in [0, 0x80] {
            record.as_mut_slice()[hash + 7] = tag;
            let crc = record_crc(record.as_slice(), end);
            record.as_mut_slice()[CRC_AT..RECORD_HEADER].copy_from_slice(&crc.to_le_bytes());
            let (_, layout) = must_some(SidecarRef::parse(record.as_slice(), 0, 0), "parse sidecar frame");
            assert!(!layout.valid(record.as_slice()));
        }

        let mut empty = SidecarBuilder::build_ribbon_from_run(&[], &digest);
        empty.as_mut_slice()[40..44].copy_from_slice(&256u32.to_le_bytes());
        let crc = record_crc(empty.as_slice(), RECORD_HEADER + 5);
        empty.as_mut_slice()[CRC_AT..RECORD_HEADER].copy_from_slice(&crc.to_le_bytes());
        let (_, layout) = must_some(SidecarRef::parse(empty.as_slice(), 0, 0), "parse sidecar frame");
        assert!(!layout.valid(empty.as_slice()));
    }

    #[test]
    fn mapped_records_keep_the_latest_live_frame_and_detect_a_torn_tail() {
        let mut run = SidecarRecord::new();
        for i in 0..128u64 {
            run.extend_from_slice(&i.to_be_bytes());
            run.resize(run.as_slice().len() + ENTRY - 8, 0);
        }
        let digest = ContentId::of("sidecar test run", run.as_slice());
        let seg = Segment {
            id: format::segment_id(&digest),
            digest,
            count: 128,
            len: run.as_slice().len().widen_to::<u64>(),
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
        let mut bytes = SidecarBuilder::build_ribbon_from_run(run.as_slice(), &digest);
        bytes.extend_from_slice(SidecarBuilder::build_ribbon_from_run(run.as_slice(), &ContentId([0; 32])).as_slice());
        let sealed = SidecarBuilder::build_sealed_from_run(run.as_slice(), &digest);
        bytes.extend_from_slice(sealed.as_slice());
        bytes.extend_from_slice(&sealed.as_slice()[..RECORD_HEADER + 1]);
        let mut index = SidecarIndex::new();
        index.set_mapping(Mapping::copy(bytes.as_slice()));
        index.index_manifest(&[seg], &[]);
        assert!(index.has_torn_tail());
        assert_eq!(must_some(index.shared.as_ref(), "shared mapping").0.states.len(), 1);
        assert_eq!(index.raw_record_digest(&seg.digest), Some(sealed.as_slice()));
        assert!(index.has_sealed(&seg));
        assert!(index.snapshot_ref(&Segment { count: 127, ..seg }, false).is_none());
        let key = Key(format::key_at(run.as_slice(), 64));
        assert!(matches!(
            probe_segment(index.accel(&seg, false), run.as_slice(), &key),
            IndexProbe::Learned(Some(64))
        ));

        // A CRC-valid v1 frame must never reach either admission path, even
        // if its payload would decode as v2. Check the raw width guard too.
        for (version, width) in [(1u32, 8), (1, 0xc8), (2, 8), (2, 0x88)] {
            let mut old = SidecarBuilder::build_ribbon_from_run(run.as_slice(), &digest);
            old.as_mut_slice()[4..8].copy_from_slice(&version.to_le_bytes());
            old.as_mut_slice()[RECORD_HEADER + 4] = width;
            let ribbon_len = must_some(read_u32(old.as_slice(), 44), "ribbon length");
            let end = RECORD_HEADER + ribbon_len.widen_to::<usize>();
            // Zero planes solve every homogeneous system, including v1.
            old.as_mut_slice()[RECORD_HEADER + 5..end].fill(0);
            let crc = record_crc(old.as_slice(), end);
            old.as_mut_slice()[CRC_AT..RECORD_HEADER].copy_from_slice(&crc.to_le_bytes());
            let mut reopened = SidecarIndex::new();
            reopened.set_mapping(Mapping::copy(old.as_slice()));
            reopened.index_manifest(&[seg], &[]);
            assert_eq!(reopened.has_torn_tail(), version == 1);
            assert!(reopened.may_contain(&seg, &key.0.0, false));
            assert!(reopened.accel(&seg, false).is_none());
            let mut owned = SidecarIndex::new();
            owned.insert_owned(old, |_| true);
            assert!(!owned.has(&seg));
            for row in 0..128 {
                let member = Key(format::key_at(run.as_slice(), row));
                assert!(matches!(
                    probe_segment(reopened.accel(&seg, false), run.as_slice(), &member),
                    IndexProbe::Sorted(Some(found)) if found == row
                ));
            }
        }

        let mut bytes = SidecarBuilder::build_ribbon_from_run(run.as_slice(), &digest);
        let later = bytes.as_slice().len();
        bytes.extend_from_slice(sealed.as_slice());
        bytes.as_mut_slice()[later + CRC_AT] ^= 1;
        let mut index = SidecarIndex::new();
        index.set_mapping(Mapping::copy(bytes.as_slice()));
        index.index_manifest(&[seg], &[]);
        assert!(!index.has_torn_tail());
        assert!(matches!(
            probe_segment(index.accel(&seg, false), run.as_slice(), &key),
            IndexProbe::Sorted(Some(64))
        ));
        assert_eq!(index.corrupt(), 1);
        index.drain_corrupt(|_| true);
        assert_eq!(index.missing().next(), Some((seg.digest, seg.sealed)));
        assert_eq!(index.live_bytes(), 0);
        assert!(!index.has_sealed(&seg));

        // A stale snapshot's report after a repair must neither discard the repair
        // nor hide a second, still-live report in the same drain.
        let other_digest = ContentId::of("other sidecar test run", run.as_slice());
        let other = Segment { digest: other_digest, id: format::segment_id(&other_digest), ..seg };
        let mut bad = SidecarBuilder::build_sealed_from_run(run.as_slice(), &other_digest);
        bad.as_mut_slice()[CRC_AT] ^= 1;
        bytes.extend_from_slice(bad.as_slice());
        let mut index = SidecarIndex::new();
        index.set_mapping(Mapping::copy(bytes.as_slice()));
        index.index_manifest(&[seg, other], &[]);
        let stale = must_some(index.snapshot_ref(&seg, false), "snapshot before repair");
        let shared = index.shared_mapped();
        let repaired_len = sealed.as_slice().len().widen_to::<u64>();
        index.insert_owned(sealed, |_| true);
        assert!(matches!(
            stale.probe_segment(shared.as_ref(), run.as_slice(), &key),
            IndexProbe::Sorted(Some(64))
        ));
        assert!(index.raw_record_digest(&other.digest).is_none());
        assert_eq!(index.corrupt(), 2);
        index.drain_corrupt(|id| id == seg.id);
        assert!(!index.has_missing());
        assert_eq!(index.live_bytes(), repaired_len);
        assert!(index.has_sealed(&seg));

        // Evicting a published run must discard its bytes; adopting the same
        // digest again without a record must schedule a new backfill.
        let mut remote = seg;
        remote.local = false;
        remote.published = true;
        remote.sealed = false;
        let mut delta = SidecarDelta::new();
        delta.set_segment(remote);
        index.apply(delta, |_| true);
        assert!(!index.has_missing());
        assert_eq!(index.live_bytes(), 0);
        let mut delta = SidecarDelta::new();
        delta.set_segment(Segment { local: true, ..remote });
        index.apply(delta, |_| true);
        assert_eq!(index.missing().next(), Some((seg.digest, false)));
        let mut delta = SidecarDelta::new();
        delta.set_segment(seg);
        index.apply(delta, |_| true);
        assert_eq!(index.missing().next(), Some((seg.digest, true)));
    }

    #[test]
    fn staged_root_digests_stay_private_until_applied() {
        let mut index = SidecarIndex::new();
        let key = ContentId([1; 32]);
        let omitted = ContentId([2; 32]);
        reset_root_filter_digest_calls();
        for commit in [false, true] {
            let mut pending = PendingRoots::new();
            let digest = pending.digest(&index, &key);
            pending.digest(&index, &omitted);
            let mut delta = SidecarDelta::new();
            delta.add_root(key);
            delta.resolve(&index, pending);
            assert!(delta.live(&index, &digest));
            assert!(index.root_digests.is_empty());
            assert!(index.filter_refs.is_empty());
            if commit {
                index.apply(delta, |_| false);
                assert_eq!(index.root_digests.len(), 1);
                assert_eq!(index.root_digest(&key), digest);
                assert_eq!(index.filter_refs.get(&digest.0), Some(&1));
            }
        }
        assert_eq!(root_filter_digest_calls(), 4);
    }

    #[test]
    fn sparse_live_root_offsets_borrow_their_exact_frames() {
        let mut bytes = SidecarRecord::new();
        with (alloc = SIDECAR_OWNER.handle()) {
            let mut roots = CapVec::with_capacity(256);
            let mut records = CapVec::with_capacity(256);
            for i in 0..512u32 {
                let key = ContentId::of("sidecar offset test", &i.to_le_bytes());
                let digest = root_filter_digest(&key);
                let mut builder = SidecarBuilder::with_width(1, Width::Ten);
                builder.insert(&key.0);
                let record = builder.finish(&digest);
                let at = bytes.as_slice().len();
                bytes.extend_from_slice(record.as_slice());
                if i % 2 == 0 {
                    roots.push(Root {
                        name: String::new(),
                        key,
                        generation: 1,
                        expires_ns: u64::MAX,
                        fifo: Default::default(),
                    });
                    records.push((digest, at..bytes.as_slice().len()));
                }
            }
            let mut index = SidecarIndex::new();
            index.set_mapping(Mapping::copy(bytes.as_slice()));
            reset_root_filter_digest_calls();
            index.index_manifest(&[], &roots);
            assert_eq!(root_filter_digest_calls(), roots.len());
            let mut delta = SidecarDelta::new();
            delta.add_root(roots[0].key);
            delta.resolve(&index, PendingRoots::new());
            index.apply(delta, |_| false);
            let mut delta = SidecarDelta::new();
            delta.remove_root(roots[0].key);
            delta.resolve(&index, PendingRoots::new());
            index.apply(delta, |_| false);
            assert_eq!(root_filter_digest_calls(), roots.len());
            assert_eq!(must_some(index.shared.as_ref(), "shared mapping").0.states.len(), records.len());
            for (digest, range) in records.iter() {
                assert_eq!(index.raw_record_digest(digest), Some(&bytes.as_slice()[range.clone()]));
            }
            let before = index.live_bytes();
            let mut delta = SidecarDelta::new();
            delta.remove_root(roots[0].key);
            delta.resolve(&index, PendingRoots::new());
            assert!(!delta.live(&index, &records[0].0));
            index.apply(delta, |_| false);
            assert_eq!(index.live_bytes(), before - records[0].1.len().widen_to::<u64>());
            assert!(!index.has_digest(&records[0].0));
            assert_eq!(root_filter_digest_calls(), roots.len());
        }
    }

    #[test]
    fn shuffled_collection_preserves_ribbon_image() {
        with (alloc = SIDECAR_OWNER.handle()) {
            let mut keys = CapVec::with_capacity(8192);
            keys.extend_from_iter((0..8192u32).map(|i| ContentId::of("sidecar ribbon keys", &i.to_le_bytes()).0));
            let keys = keys.as_slice();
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
}
