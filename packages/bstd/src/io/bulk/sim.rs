//! Deterministic sans-IO in-memory bulk I/O backend ([`SimBulkIo`]) for DSTs.
//!
//! Implements the exact same [`BulkReader`], [`SliceWriter`], [`BulkWriter`], and [`BulkIo`]
//! traits as the native OS drivers while injecting deterministic short reads, short writes,
//! `EINTR`/`EAGAIN` retries, out-of-order parallel disjoint slice completion, and torn-write
//! power-loss crashes.

#![blaze::sans_io]

use crate::int::Int;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ops::Deref;

use blaze_rng::SplitMix64;
use blaze_sys::bulk_io::{ReadAction, ReadProgress};

use super::{
    BatchReadOutcome, BatchReadReq, BulkError, BulkIo, BulkOp, BulkReader, BulkStats, BulkWriter,
    DisjointWrite, Errno, FixedSlabPool, FixedSliceWrite, MAX_SHORT_IO_RETRIES, SliceWriter,
    validate_disjoint_fixed_writes, validate_disjoint_writes,
};

/// Sector granularity (512 B) used when tearing unsynced writes across simulated power loss.
pub const SIM_SECTOR_BYTES: usize = 512;

/// Planted-bug switch for verifying that DST oracles catch missing safeguards (Rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum SimBulkPlant {
    /// Production behavior: retries short reads/writes and refuses overlapping write ranges.
    #[default]
    None,
    /// Planted bug: stops after the first partial write chunk without retrying the remainder.
    DropShortWriteRemainder,
    /// Planted bug: skips disjointness validation, allowing overlapping offsets to clobber.
    SkipOverlapCheck,
    /// Planted bug: stops after the first partial read chunk without retrying the remainder.
    SkipShortReadRetry,
}

/// Fault-injection profile for [`SimBulkIo`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct SimBulkFaults {
    /// Maximum bytes returned by one simulated low-level read step (`None` = whole buffer).
    pub short_read_cap: Option<usize>,
    /// Maximum bytes written by one simulated low-level write step (`None` = whole slice).
    pub short_write_cap: Option<usize>,
    /// Inject `EINTR` or `EAGAIN` roughly once in `eintr_one_in` low-level steps (`0` = never).
    pub eintr_one_in: u32,
    /// Deterministically permute execution order of parallel disjoint write slices.
    pub shuffle_parallel_writes: bool,
    /// Tear or drop unsynced writes on [`SimBulkIo::crash`].
    pub tear_unsynced_on_crash: bool,
}

#[derive(Clone, Debug)]
struct PendingWrite {
    offset: usize,
    bytes: Vec<u8>,
}

#[derive(Clone, Debug, Default)]
struct SimFile {
    /// Last durably synced file image (survives crashes intact).
    durable: Vec<u8>,
    /// Current visible file image (includes unsynced writes).
    visible: Vec<u8>,
    /// Unsynced writes eligible to tear or vanish on crash.
    unsynced: Vec<PendingWrite>,
}

impl SimFile {
    fn from_durable(bytes: Vec<u8>) -> Self {
        Self { durable: bytes.clone(), visible: bytes, unsynced: Vec::new() }
    }

    fn set_len(&mut self, total: usize) {
        if self.visible.len() < total {
            self.visible.resize(total, 0);
        } else {
            self.visible.truncate(total);
        }
    }

    fn apply_visible(&mut self, offset: usize, data: &[u8]) {
        let end = offset.saturating_add(data.len());
        if self.visible.len() < end {
            self.visible.resize(end, 0);
        }
        if let Some(dst) = self.visible.get_mut(offset..end) {
            dst.copy_from_slice(data);
        }
        self.unsynced.push(PendingWrite { offset, bytes: data.to_vec() });
    }

    fn sync(&mut self) {
        self.durable.clear();
        self.durable.extend_from_slice(&self.visible);
        self.unsynced.clear();
    }

    /// Simulates power loss: starts from `durable`, then applies a torn subset of `unsynced`
    /// writes (byte- or 512 B sector-truncated) when `tear` is true.
    fn crash(&mut self, rng: &mut SplitMix64, tear: bool) -> bool {
        let had_unsynced = !self.unsynced.is_empty();
        self.visible.clear();
        self.visible.extend_from_slice(&self.durable);
        if tear && had_unsynced {
            for pending in &self.unsynced {
                // Keep either nothing, a byte prefix, or a 512 B sector-aligned prefix.
                let mode = rng.next_u64() % 3;
                let keep = match mode {
                    0 => 0,
                    1 => {
                        let len = pending.bytes.len();
                        if len <= 1 { 0 } else { rng.next_u64().truncate_to::<usize>() % len }
                    }
                    _ => {
                        let sectors = pending.bytes.len() / SIM_SECTOR_BYTES;
                        if sectors == 0 {
                            0
                        } else {
                            (rng.next_u64().truncate_to::<usize>() % sectors).saturating_mul(SIM_SECTOR_BYTES)
                        }
                    }
                };
                if keep > 0 {
                    let end = pending.offset.saturating_add(keep);
                    if self.visible.len() < end {
                        self.visible.resize(end, 0);
                    }
                    if let (Some(dst), Some(src)) =
                        (self.visible.get_mut(pending.offset..end), pending.bytes.get(..keep))
                    {
                        dst.copy_from_slice(src);
                    }
                }
            }
        }
        self.unsynced.clear();
        had_unsynced
    }
}

/// Read-only mapped byte view returned by [`SimBulkIo::open_ro_map`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SimRoMap {
    bytes: Vec<u8>,
}

impl SimRoMap {
    /// Returns the mapped read-only bytes.
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.bytes
    }

    /// Length of the mapped view in bytes.
    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Whether the mapped view is empty.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }
}

impl AsRef<[u8]> for SimRoMap {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

impl Deref for SimRoMap {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        &self.bytes
    }
}

/// Deterministic in-memory [`BulkIo`] engine supporting fault injection and planted bugs.
pub struct SimBulkIo {
    files: BTreeMap<Vec<u8>, SimFile>,
    rng: SplitMix64,
    faults: SimBulkFaults,
    plant: SimBulkPlant,
    stats: BulkStats,
    eintr_retries: u64,
    short_read_retries: u64,
    short_write_retries: u64,
}

impl SimBulkIo {
    /// Creates a deterministic simulated bulk I/O world with explicit seed, faults, and plant.
    pub fn new(seed: u64, faults: SimBulkFaults, plant: SimBulkPlant) -> Self {
        Self {
            files: BTreeMap::new(),
            rng: SplitMix64::new(seed),
            faults,
            plant,
            stats: BulkStats::default(),
            eintr_retries: 0,
            short_read_retries: 0,
            short_write_retries: 0,
        }
    }

    /// Count of simulated `EINTR`/`EAGAIN` retries performed so far.
    #[inline]
    pub const fn eintr_retries(&self) -> u64 {
        self.eintr_retries
    }

    /// Count of simulated partial-read remainder retries performed so far.
    #[inline]
    pub const fn short_read_retries(&self) -> u64 {
        self.short_read_retries
    }

    /// Count of simulated partial-write remainder retries performed so far.
    #[inline]
    pub const fn short_write_retries(&self) -> u64 {
        self.short_write_retries
    }

    /// Updates the active fault profile mid-run (for multi-phase DST scenarios).
    pub fn set_faults(&mut self, faults: SimBulkFaults) {
        self.faults = faults;
    }

    /// Seeds a durable file at `path` with `bytes`.
    pub fn seed_file(&mut self, path: &[u8], bytes: &[u8]) {
        self.files.insert(path.to_vec(), SimFile::from_durable(bytes.to_vec()));
    }

    /// Returns the durable (last synced) bytes for `path`.
    pub fn durable_bytes(&self, path: &[u8]) -> Option<&[u8]> {
        self.files.get(path).map(|f| f.durable.as_slice())
    }

    /// Returns the currently visible bytes for `path` (including unsynced writes).
    pub fn visible_bytes(&self, path: &[u8]) -> Option<&[u8]> {
        self.files.get(path).map(|f| f.visible.as_slice())
    }

    /// Returns total unsynced byte count across all files (for `StorageFaultState`).
    pub fn unsynced_tail_bytes(&self) -> usize {
        self.files
            .values()
            .flat_map(|f| f.unsynced.iter())
            .map(|w| w.bytes.len())
            .sum()
    }

    /// Returns count of files currently holding unsynced writes.
    pub fn pending_sync_files(&self) -> usize {
        self.files.values().filter(|f| !f.unsynced.is_empty()).count()
    }

    /// Returns number of tracked files.
    pub fn file_count(&self) -> usize {
        self.files.len()
    }

    /// Removes the `slot`-th file in sorted key order (simulating `StorageFault::MissingArtifact`).
    pub fn drop_artifact_slot(&mut self, slot: usize) -> Option<Vec<u8>> {
        let key = self.files.keys().nth(slot)?.clone();
        self.files.remove(&key);
        Some(key)
    }

    /// Truncates the unsynced visible tail and clips the matching unsynced pending writes of the
    /// `slot`-th file to `keep_bytes` (simulating `StorageFault::TornTail`), leaving its durable
    /// image untouched and returning `true` when any unsynced tail was torn.
    pub fn tear_unsynced_slot(&mut self, slot: usize, keep_bytes: usize) -> bool {
        let Some(file) = self.files.values_mut().nth(slot) else {
            return false;
        };
        if file.unsynced.is_empty() {
            return false;
        }
        let target = file.durable.len().max(keep_bytes).min(file.visible.len());
        file.visible.truncate(target);
        file.unsynced.retain_mut(|w| {
            if w.offset >= target {
                false
            } else {
                let max_len = target.saturating_sub(w.offset);
                if w.bytes.len() > max_len {
                    w.bytes.truncate(max_len);
                }
                !w.bytes.is_empty()
            }
        });
        true
    }

    /// Opens a writer against an existing file WITHOUT wiping its durable image, allowing DSTs to
    /// exercise unsynced overwrites of an already-committed file across crashes.
    pub fn open_writer_existing(&mut self, path: &[u8]) -> Result<SimSliceWriter<'_>, BulkError> {
        if path.is_empty() || path.contains(&0) {
            return Err(BulkError::InvalidPath { index: 0 });
        }
        if !self.files.contains_key(path) {
            return Err(BulkError::Os { op: BulkOp::Open, errno: Errno::NoEnt });
        }
        Ok(SimSliceWriter { io: self, path: path.to_vec() })
    }

    /// Safe in-memory read-only view for deterministic simulations.
    pub fn open_sim_ro_map(&mut self, path: &[u8]) -> Result<SimRoMap, BulkError> {
        if path.is_empty() || path.contains(&0) {
            return Err(BulkError::InvalidPath { index: 0 });
        }
        let Some(file) = self.files.get(path) else {
            return Err(BulkError::Os { op: BulkOp::RoMap, errno: Errno::NoEnt });
        };
        self.stats.mmap_ro_maps = self.stats.mmap_ro_maps.saturating_add(1);
        Ok(SimRoMap { bytes: file.visible.clone() })
    }

    /// Restores a file to an earlier durable snapshot (simulating `StorageFault::StaleManifestRoot`).
    pub fn revert_durable(&mut self, path: &[u8], prior: &[u8]) {
        if let Some(file) = self.files.get_mut(path) {
            file.durable.clear();
            file.durable.extend_from_slice(prior);
            file.visible.clear();
            file.visible.extend_from_slice(prior);
            file.unsynced.clear();
        }
    }

    /// Promotes the `pending_idx`-th file among files currently holding unsynced writes to durable
    /// ahead of earlier pending files (simulating `StorageFault::ReorderedSync`).
    pub fn sync_pending_slot(&mut self, pending_idx: usize) -> bool {
        let Some(file) = self
            .files
            .values_mut()
            .filter(|f| !f.unsynced.is_empty())
            .nth(pending_idx)
        else {
            return false;
        };
        file.sync();
        true
    }

    /// Simulates an abrupt power cut: tears/drops all unsynced writes across every file while
    /// preserving every previously synced durable byte. Returns `true` if any unsynced data
    /// was torn or discarded.
    pub fn crash(&mut self) -> bool {
        let tear = self.faults.tear_unsynced_on_crash;
        let mut torn_any = false;
        for file in self.files.values_mut() {
            if file.crash(&mut self.rng, tear) {
                torn_any = true;
            }
        }
        torn_any
    }

    /// Reopens after crash recovery by reverting every file's visible state to its verified
    /// durable image (discarding any torn unsynced tail).
    pub fn recover_durable(&mut self) {
        for file in self.files.values_mut() {
            file.visible.clear();
            file.visible.extend_from_slice(&file.durable);
            file.unsynced.clear();
        }
    }

    fn should_inject_eintr(&mut self) -> Option<Errno> {
        let denom = self.faults.eintr_one_in;
        if denom == 0 {
            return None;
        }
        if (self.rng.next_u64() % u64::from(denom)) == 0 {
            if (self.rng.next_u64() & 1) == 0 {
                Some(Errno::Intr)
            } else {
                Some(Errno::Again)
            }
        } else {
            None
        }
    }

    fn step_len(&mut self, remaining: usize, cap: Option<usize>) -> usize {
        let Some(limit) = cap else {
            return remaining;
        };
        if limit == 0 || remaining <= 1 {
            return remaining;
        }
        let max_step = limit.min(remaining);
        1 + (self.rng.next_u64().truncate_to::<usize>() % max_step)
    }

    fn read_one(
        &mut self,
        req: &BatchReadReq<'_>,
        index: usize,
        pool: &mut FixedSlabPool,
    ) -> Result<BatchReadOutcome, BulkError> {
        if req.path.is_empty() || req.path.contains(&0) {
            return Err(BulkError::InvalidPath { index });
        }
        let slot_cap = pool.slot_bytes();
        if req.max_bytes > slot_cap {
            return Err(BulkError::BufferTooSmall { needed: req.max_bytes, capacity: slot_cap });
        }
        let _ = pool.slot_slice_mut(req.slot_index)?;
        let Some(file_bytes) = self.files.get(req.path).map(|f| f.visible.clone()) else {
            return Err(BulkError::Os { op: BulkOp::Open, errno: Errno::NoEnt });
        };

        let mut progress = ReadProgress::new(req.max_bytes, req.expected_len, usize::MAX);
        loop {
            match progress.next_action() {
                ReadAction::Read { offset, len } => {
                    if let Some(errno) = self.should_inject_eintr() {
                        let before = self.stats.short_io_retries;
                        progress.on_read(Err(errno), &mut self.stats);
                        if self.stats.short_io_retries > before {
                            self.eintr_retries = self.eintr_retries.saturating_add(1);
                        }
                        continue;
                    }
                    let avail = file_bytes.len().saturating_sub(offset).min(len);
                    if avail == 0 {
                        progress.on_read(Ok(0), &mut self.stats);
                        continue;
                    }
                    let step = self.step_len(avail, self.faults.short_read_cap);
                    let end = offset.saturating_add(step);
                    let src = file_bytes.get(offset..end).ok_or(BulkError::InvalidArg {
                        op: BulkOp::ReadFixed,
                        what: "simulated read exceeds file length",
                    })?;
                    pool.write_slot(req.slot_index, offset, src)?;
                    if step < avail && self.plant == SimBulkPlant::SkipShortReadRetry {
                        self.stats.fixed_reads = self.stats.fixed_reads.saturating_add(1);
                        return Ok(BatchReadOutcome { bytes_read: end, truncated: false });
                    }
                    let before = self.stats.short_io_retries;
                    progress.on_read(Ok(step), &mut self.stats);
                    if self.stats.short_io_retries > before {
                        self.short_read_retries = self.short_read_retries.saturating_add(1);
                    }
                }
                ReadAction::ProbeCap { offset } => {
                    if let Some(errno) = self.should_inject_eintr() {
                        let before = self.stats.short_io_retries;
                        progress.on_probe(Err(errno), &mut self.stats);
                        if self.stats.short_io_retries > before {
                            self.eintr_retries = self.eintr_retries.saturating_add(1);
                        }
                    } else {
                        let more =
                            usize::try_from(offset).map_or(false, |off| off < file_bytes.len());
                        progress.on_probe(Ok(if more { 1 } else { 0 }), &mut self.stats);
                    }
                }
                ReadAction::Complete(outcome) => return Ok(outcome),
                ReadAction::Error(err) => return Err(err),
            }
        }
    }

    fn write_slice_with_faults(
        &mut self,
        path: &[u8],
        file_offset: u64,
        bytes: &[u8],
    ) -> Result<(), BulkError> {
        if bytes.is_empty() {
            return Ok(());
        }
        let base_off = usize::try_from(file_offset).map_err(|_| BulkError::InvalidArg {
            op: BulkOp::WriteFixed,
            what: "file offset exceeds usize",
        })?;
        let mut transferred = 0usize;
        let mut retries = 0usize;

        while transferred < bytes.len() {
            if let Some(_errno) = self.should_inject_eintr() {
                if retries >= MAX_SHORT_IO_RETRIES {
                    return Err(BulkError::ShortIoExhausted {
                        op: BulkOp::WriteFixed,
                        offset: file_offset,
                        transferred,
                        expected: bytes.len(),
                    });
                }
                retries = retries.saturating_add(1);
                self.eintr_retries = self.eintr_retries.saturating_add(1);
                self.stats.short_io_retries = self.stats.short_io_retries.saturating_add(1);
                continue;
            }
            let remaining = bytes.len().saturating_sub(transferred);
            let step = self.step_len(remaining, self.faults.short_write_cap);
            let end = transferred.saturating_add(step);
            let Some(part) = bytes.get(transferred..end) else {
                break;
            };
            let Some(file) = self.files.get_mut(path) else {
                return Err(BulkError::Os { op: BulkOp::WriteFixed, errno: Errno::BadF });
            };
            file.apply_visible(base_off.saturating_add(transferred), part);
            transferred = end;

            if transferred < bytes.len() {
                if self.plant == SimBulkPlant::DropShortWriteRemainder {
                    // Planted bug: drop the remainder of a short write!
                    break;
                }
                if retries >= MAX_SHORT_IO_RETRIES {
                    return Err(BulkError::ShortIoExhausted {
                        op: BulkOp::WriteFixed,
                        offset: file_offset,
                        transferred,
                        expected: bytes.len(),
                    });
                }
                retries = retries.saturating_add(1);
                self.short_write_retries = self.short_write_retries.saturating_add(1);
                self.stats.short_io_retries = self.stats.short_io_retries.saturating_add(1);
            }
        }
        self.stats.fixed_writes = self.stats.fixed_writes.saturating_add(1);
        Ok(())
    }

    fn permute_indices(&mut self, count: usize) -> Vec<usize> {
        let mut order: Vec<usize> = (0..count).collect();
        if self.faults.shuffle_parallel_writes && count > 1 {
            let mut i = count.saturating_sub(1);
            while i > 0 {
                let j = self.rng.next_u64().truncate_to::<usize>() % i.saturating_add(1);
                order.swap(i, j);
                i = i.saturating_sub(1);
            }
        }
        order
    }
}

/// Borrowed simulated batch reader returned by [`SimBulkIo::reader`].
pub struct SimBulkReader<'a> {
    io: &'a mut SimBulkIo,
}

impl BulkReader for SimBulkReader<'_> {
    fn read_batch_into_slab(
        &mut self,
        requests: &[BatchReadReq<'_>],
        pool: &mut FixedSlabPool,
        outcomes: &mut [Result<BatchReadOutcome, BulkError>],
    ) -> Result<usize, BulkError> {
        if requests.len() != outcomes.len() {
            return Err(BulkError::OutputMismatch {
                requests: requests.len(),
                outcomes: outcomes.len(),
            });
        }
        let mut ok_count = 0usize;
        for (idx, (req, out)) in requests.iter().zip(outcomes.iter_mut()).enumerate() {
            let res = self.io.read_one(req, idx, pool);
            if res.is_ok() {
                ok_count = ok_count.saturating_add(1);
            }
            *out = res;
        }
        Ok(ok_count)
    }

    fn read_file_into_slot(
        &mut self,
        path: &[u8],
        slot_index: usize,
        max_bytes: usize,
        pool: &mut FixedSlabPool,
    ) -> Result<BatchReadOutcome, BulkError> {
        self.io.read_one(&BatchReadReq { path, slot_index, max_bytes, expected_len: None }, 0, pool)
    }

    fn stats(&self) -> BulkStats {
        self.io.stats
    }
}

/// Borrowed simulated parallel slice writer returned by [`SimBulkIo::open_writer`].
pub struct SimSliceWriter<'a> {
    io: &'a mut SimBulkIo,
    path: Vec<u8>,
}

impl SliceWriter for SimSliceWriter<'_> {
    fn prepare_output(&mut self, total_bytes: u64) -> Result<(), BulkError> {
        let total = usize::try_from(total_bytes).map_err(|_| BulkError::InvalidArg {
            op: BulkOp::Preallocate,
            what: "simulated output exceeds usize",
        })?;
        let file = self.io.files.entry(self.path.clone()).or_default();
        file.set_len(total);
        Ok(())
    }

    fn write_disjoint_slices(
        &mut self,
        _pool: &mut FixedSlabPool,
        slices: &[DisjointWrite<'_>],
    ) -> Result<u64, BulkError> {
        let total = if self.io.plant == SimBulkPlant::SkipOverlapCheck {
            slices.iter().try_fold(0u64, |acc, s| {
                acc.checked_add(s.bytes.len().widen_to::<u64>()).ok_or(BulkError::InvalidArg {
                    op: BulkOp::WriteFixed,
                    what: "total write length overflow",
                })
            })?
        } else {
            validate_disjoint_writes(slices)?
        };
        let order = self.io.permute_indices(slices.len());
        for idx in order {
            if let Some(slice) = slices.get(idx) {
                self.io.write_slice_with_faults(&self.path, slice.file_offset, slice.bytes)?;
            }
        }
        Ok(total)
    }

    fn write_fixed_slices(
        &mut self,
        pool: &FixedSlabPool,
        slices: &[FixedSliceWrite],
    ) -> Result<u64, BulkError> {
        let total = if self.io.plant == SimBulkPlant::SkipOverlapCheck {
            let mut sum = 0u64;
            for slice in slices {
                let slot = pool.slot_slice(slice.slot_index)?;
                let end = slice.slot_offset.checked_add(slice.len).ok_or(BulkError::InvalidArg {
                    op: BulkOp::WriteFixed,
                    what: "slot offset overflow",
                })?;
                if end > slot.len() {
                    return Err(BulkError::BufferTooSmall { needed: end, capacity: slot.len() });
                }
                sum = sum.saturating_add(slice.len.widen_to::<u64>());
            }
            sum
        } else {
            validate_disjoint_fixed_writes(pool, slices)?
        };
        let order = self.io.permute_indices(slices.len());
        for idx in order {
            if let Some(slice) = slices.get(idx) {
                let slot = pool.slot_slice(slice.slot_index)?;
                let end = slice.slot_offset.saturating_add(slice.len);
                let Some(bytes) = slot.get(slice.slot_offset..end) else {
                    return Err(BulkError::BufferTooSmall { needed: end, capacity: slot.len() });
                };
                self.io.write_slice_with_faults(&self.path, slice.file_offset, bytes)?;
            }
        }
        Ok(total)
    }

    fn sync_data(&mut self) -> Result<(), BulkError> {
        let Some(file) = self.io.files.get_mut(&self.path) else {
            return Err(BulkError::Os { op: BulkOp::SyncData, errno: Errno::BadF });
        };
        file.sync();
        Ok(())
    }

    fn sync_full(&mut self) -> Result<(), BulkError> {
        let Some(file) = self.io.files.get_mut(&self.path) else {
            return Err(BulkError::Os { op: BulkOp::SyncFull, errno: Errno::BadF });
        };
        file.sync();
        Ok(())
    }

    fn stats(&self) -> BulkStats {
        self.io.stats
    }
}

impl BulkWriter for SimSliceWriter<'_> {}

impl BulkIo for SimBulkIo {
    type Reader<'a> = SimBulkReader<'a>;
    type Writer<'a> = SimSliceWriter<'a>;
    type RoMap = SimRoMap;

    fn reader(&mut self) -> Self::Reader<'_> {
        SimBulkReader { io: self }
    }

    fn open_writer(&mut self, path: &[u8], total_bytes: u64) -> Result<Self::Writer<'_>, BulkError> {
        if path.is_empty() || path.contains(&0) {
            return Err(BulkError::InvalidPath { index: 0 });
        }
        let key = path.to_vec();
        self.files.insert(key.clone(), SimFile::default());
        let mut writer = SimSliceWriter { io: self, path: key };
        writer.prepare_output(total_bytes)?;
        Ok(writer)
    }

    #[expect(
        unsafe_code,
        reason = "BulkIo::open_ro_map is unsafe for OS mmap soundness; SimBulkIo is pure in-memory"
    )]
    unsafe fn open_ro_map(&mut self, path: &[u8]) -> Result<Self::RoMap, BulkError> {
        self.open_sim_ro_map(path)
    }

    fn stats(&self) -> BulkStats {
        self.stats
    }
}
