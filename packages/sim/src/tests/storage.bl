//! Worked DST exercising [`crate::SimLimits`], [`crate::StorageFaultSwarm`],
//! [`crate::StorageFault`], and [`crate::StorageFaultPoint`] against a compact segmented durable
//! store with crash/restart recovery, GC cycles, and planted-bug controls.

#![expect(
    blaze::error_debug,
    reason = "a test's failure message shows the verdict or fault state as it is"
)]

use core::fmt;

use crate::control::{NoPlant, Planted, controls};
use crate::kind::simulate;
use crate::limits::{Point, PointId, SimLimits};
use crate::observe::ObserveMode;
use crate::search::{Broken, Config};
use crate::storage::{
    STORAGE_SECTOR_BYTES, StorageFault, StorageFaultKind, StorageFaultPoint, StorageFaultState,
    StorageFaultSwarm, StorageFaultTarget, TearGranularity,
};
use crate::tape::Tape;

/// One record frame on disk: 4-byte length + 4-byte checksum + payload bytes.
const RECORD_HEADER_BYTES: usize = 8;

/// Simple checksum over `(key, payload)` to detect torn tails deterministically.
fn record_checksum(key: u32, payload_len: usize) -> u32 {
    let len_u32 = u32::try_from(payload_len).unwrap_or(u32::MAX);
    key.wrapping_mul(0x9E37_79B1) ^ len_u32.wrapping_mul(0x85EB_CA6B)
}

#[derive(Clone, Debug)]
struct DiskRecord {
    key: u32,
    payload_len: usize,
    checksum: u32,
    synced: bool,
    torn: bool,
}

impl DiskRecord {
    fn encoded_bytes(&self) -> usize {
        RECORD_HEADER_BYTES + self.payload_len
    }
}

#[derive(Clone, Debug)]
struct DiskSegment {
    id: u64,
    records: Vec<DiskRecord>,
    bytes: usize,
}

impl DiskSegment {
    fn pending(&self) -> bool {
        self.records.iter().any(|record| !record.synced)
    }
}

#[derive(Clone, Debug)]
struct ManifestSnapshot {
    generation: u64,
    live_segments: Vec<u64>,
}

/// Compact sans-IO segmented durable store parameterized by [`SimLimits`].
struct SegmentedStore<S> {
    limits: SimLimits,
    plant: S,
    next_seg_id: u64,
    segments: Vec<DiskSegment>,
    /// Committed manifest history (last entry is the current durable manifest root).
    manifests: Vec<ManifestSnapshot>,
    /// Index mapping `key -> segment_id`, rebuilt on reopen from surviving segments.
    index: Vec<(u32, u64)>,
    /// In-memory cache capped at `limits.cache_slots`.
    cache: Vec<u32>,
    /// Unflushed batch count toward `limits.batch_items`.
    buffered_in_batch: usize,
    /// Keys that were durably committed and not evicted by external `MissingArtifact` faults.
    durable_keys_lost_externally: Vec<u32>,
}

impl<S: Planted<StorePlant>> SegmentedStore<S> {
    fn new(limits: SimLimits, plant: S) -> SegmentedStore<S> {
        let mut store = SegmentedStore {
            limits,
            plant,
            next_seg_id: 1,
            segments: Vec::new(),
            manifests: vec![ManifestSnapshot { generation: 0, live_segments: Vec::new() }],
            index: Vec::new(),
            cache: Vec::new(),
            buffered_in_batch: 0,
            durable_keys_lost_externally: Vec::new(),
        };
        store.open_fresh_segment();
        store
    }

    fn open_fresh_segment(&mut self) {
        let id = self.next_seg_id;
        self.next_seg_id += 1;
        self.segments.push(DiskSegment { id, records: Vec::new(), bytes: 0 });
    }

    fn active_segment_mut(&mut self) -> &mut DiskSegment {
        if self.segments.is_empty() {
            self.open_fresh_segment();
        }
        let Some(segment) = self.segments.last_mut() else { panic!("non-empty segments") };
        segment
    }

    /// Appends one record, rotating to a new segment whenever the active segment would exceed
    /// `limits.segment_bytes` (returns `true` if a segment rollover occurred).
    fn append(&mut self, key: u32, payload_len: usize) -> bool {
        let record = DiskRecord {
            key,
            payload_len,
            checksum: record_checksum(key, payload_len),
            synced: false,
            torn: false,
        };
        let rec_bytes = record.encoded_bytes();
        let cap = usize::try_from(self.limits.segment_bytes).unwrap_or(usize::MAX);

        let mut rotated = false;
        let active_bytes = self.segments.last().map_or(0, |seg| seg.bytes);
        let active_non_empty = self.segments.last().is_some_and(|seg| !seg.records.is_empty());
        if active_non_empty
            && active_bytes.saturating_add(rec_bytes) > cap
            && !self.plant.has(StorePlant::SkipSegmentRollover)
        {
            self.open_fresh_segment();
            rotated = true;
        }

        let seg = self.active_segment_mut();
        let seg_id = seg.id;
        seg.bytes += rec_bytes;
        seg.records.push(record);

        self.index.push((key, seg_id));
        if self.cache.len() >= self.limits.cache_slots {
            self.cache.remove(0);
        }
        self.cache.push(key);
        self.buffered_in_batch += 1;
        rotated
    }

    /// Flushes unsynced segments and commits a new manifest root generation.
    fn sync_and_commit(&mut self) {
        for seg in &mut self.segments {
            for rec in &mut seg.records {
                if !rec.torn {
                    rec.synced = true;
                }
            }
        }
        let next_gen = self.manifests.last().map_or(1, |m| m.generation + 1);
        let live_segments = self.segments.iter().map(|s| s.id).collect();
        self.manifests.push(ManifestSnapshot { generation: next_gen, live_segments });
        self.buffered_in_batch = 0;
    }

    /// Compacts / drops oldest segments beyond `limits.max_segments`, carrying live synced records
    /// forward and rebuilding the in-memory index (returns `true` if GC ran).
    fn run_gc(&mut self) -> bool {
        if self.segments.len() <= self.limits.max_segments {
            return false;
        }
        let keep_from = self.segments.len() - self.limits.max_segments;
        let dropped: Vec<DiskSegment> = self.segments.drain(0..keep_from).collect();
        // Carry committed keys from evicted old segments into the active tail so committed
        // keys survive compaction.
        for seg in dropped {
            for rec in seg.records {
                if rec.synced && !rec.torn {
                    let _ = self.append(rec.key, rec.payload_len);
                }
            }
        }
        self.sync_and_commit();
        self.index.clear();
        for seg in &self.segments {
            for rec in &seg.records {
                self.index.push((rec.key, seg.id));
            }
        }
        true
    }

    /// Crash-recovery reopen: reconciles the manifest root with surviving segments on disk,
    /// discards torn/unsynced tails, and self-heals dangling manifest references.
    fn recover(&mut self) -> Result<(), StoreBroken> {
        let root_ids = self
            .manifests
            .last()
            .map(|m| m.live_segments.clone())
            .unwrap_or_default();

        // Check if any manifest-referenced segment disappeared (external unlink / crash mid-GC).
        for root_id in &root_ids {
            let present = self.segments.iter().any(|s| s.id == *root_id);
            if !present && self.plant.has(StorePlant::FailOnMissingArtifact) {
                return Err(StoreBroken::RecoveryRefusedMissingArtifact { segment_id: *root_id });
            }
        }

        // Discard unsynced / torn records unless the planted bug accepts torn tails.
        let keep_torn = self.plant.has(StorePlant::KeepTornTail);
        for seg in &mut self.segments {
            seg.records.retain(|r| if r.torn { keep_torn } else { r.synced });
            seg.bytes = seg.records.iter().map(DiskRecord::encoded_bytes).sum();
        }

        // Reconcile index: unless the planted bug trusts a stale manifest blindly, scan all
        // surviving synced segments so newer synced data is recovered even when the manifest root
        // lagged behind.
        if self.plant.has(StorePlant::LoseCommittedOnStaleRoot) {
            self.segments.retain(|s| root_ids.contains(&s.id));
        } else {
            self.segments.retain(|s| !s.records.is_empty());
        }

        self.index.clear();
        for seg in &self.segments {
            for rec in &seg.records {
                self.index.push((rec.key, seg.id));
            }
        }
        self.cache.clear();
        self.buffered_in_batch = 0;

        // Rewrite a clean reconciled manifest root matching surviving segments.
        let next_gen = self.manifests.last().map_or(1, |m| m.generation + 1);
        let live_segments = self.segments.iter().map(|s| s.id).collect();
        self.manifests.push(ManifestSnapshot { generation: next_gen, live_segments });
        if self.segments.is_empty() {
            self.open_fresh_segment();
        }
        Ok(())
    }

    fn draw_fault(&self, tape: &Tape, swarm: StorageFaultSwarm) -> Option<StorageFault> {
        // A clean file may sit beside any number of differently sized dirty tails.
        // Pick the candidate before measuring the length used to draw its cut.
        let slot = if self.segments.len() > 1
            && (swarm.has(StorageFaultKind::MissingArtifact) || swarm.has(StorageFaultKind::TornTail))
        {
            tape.index(self.segments.len(), "candidate artifact")
        } else {
            0
        };
        let unsynced_tail_bytes = self.segments[slot].records.iter()
            .filter(|r| !r.synced)
            .map(DiskRecord::encoded_bytes)
            .sum();
        let pending_syncs = self.segments.iter().filter(|s| s.pending()).count();
        let state = StorageFaultState {
            artifacts: 1,
            unsynced_tail_bytes,
            prior_generations: self.manifests.len().saturating_sub(1),
            pending_syncs,
            gc_phases: if self.segments.len() > 1 { 2 } else { 0 },
        };
        let mut fault = swarm.draw_fault(tape, state)?;
        match &mut fault {
            StorageFault::MissingArtifact { artifact_slot }
            | StorageFault::TornTail { artifact_slot, .. } => *artifact_slot = slot,
            StorageFault::StaleManifestRoot { .. }
            | StorageFault::ReorderedSync { .. }
            | StorageFault::CrashMidGc { .. } => {}
        }
        Some(fault)
    }

    fn has_torn_record(&self) -> bool {
        self.segments.iter().any(|s| s.records.iter().any(|r| r.torn))
    }

    fn max_multi_record_segment_bytes(&self) -> usize {
        self.segments
            .iter()
            .filter(|s| s.records.len() > 1)
            .map(|s| s.bytes)
            .max()
            .unwrap_or(0)
    }

    fn live_key_set(&self) -> Vec<u32> {
        let mut keys: Vec<u32> = self.index.iter().map(|(k, _)| *k).collect();
        keys.sort_unstable();
        keys.dedup();
        keys
    }
}

impl<S: Planted<StorePlant>> StorageFaultTarget for SegmentedStore<S> {
    type Error = StoreBroken;

    fn inject_storage_fault(&mut self, fault: StorageFault) -> Result<(), StoreBroken> {
        match fault {
            StorageFault::MissingArtifact { artifact_slot } => {
                let removed = self.segments.remove(artifact_slot);
                for rec in removed.records {
                    if rec.synced && !rec.torn {
                        self.durable_keys_lost_externally.push(rec.key);
                    }
                }
                self.recover()
            }
            StorageFault::TornTail { artifact_slot, mut keep_bytes, .. } => {
                let seg = &mut self.segments[artifact_slot];
                let mut cut = None;
                for (index, rec) in seg.records.iter_mut().enumerate() {
                    if !rec.synced {
                        if keep_bytes < rec.encoded_bytes() {
                            // A boundary cut leaves no bytes of the next record.
                            rec.torn = keep_bytes != 0;
                            cut = Some(if rec.torn { index + 1 } else { index });
                            break;
                        }
                        keep_bytes -= rec.encoded_bytes();
                    }
                }
                let Some(cut) = cut else { panic!("tear must cut a dirty record") };
                seg.records.truncate(cut);
                self.recover()
            }
            StorageFault::StaleManifestRoot { lag_generations } => {
                let keep_len = self.manifests.len().saturating_sub(lag_generations).max(1);
                self.manifests.truncate(keep_len);
                self.recover()
            }
            StorageFault::ReorderedSync { promote_slot, defer_slot } => {
                assert!(defer_slot < promote_slot);
                let Some(promoted) = self.segments.iter_mut().filter(|s| s.pending()).nth(promote_slot) else {
                    panic!("promoted slot must be pending");
                };
                for rec in &mut promoted.records {
                    if !rec.torn {
                        rec.synced = true;
                    }
                }
                self.recover()
            }
            StorageFault::CrashMidGc { phase } => {
                // GC relocates the oldest segment and unlinks its original. Crash
                // either before the root swap (dangling old id) or just after.
                // Unlike an external unlink this must never excuse committed loss.
                assert!(self.segments.len() > 1 && phase < 2);
                self.segments[0].id = self.next_seg_id;
                self.next_seg_id += 1;
                if phase == 1 {
                    let Some(root) = self.manifests.last() else { panic!("missing initial root") };
                    let generation = root.generation + 1;
                    let live_segments = self.segments.iter().map(|s| s.id).collect();
                    self.manifests.push(ManifestSnapshot { generation, live_segments });
                }
                self.recover()
            }
        }
    }
}

points! {
    /// Additional reach points beyond [`StorageFaultPoint`] proving hostile tiny caps triggered
    /// segment rollovers and GC cycles.
    enum StorePoint {
        SegmentRotated,
        GcRan,
    }
}

/// Oracle failures checked after every step and recovery cycle.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StoreBroken {
    SegmentExceededCap { bytes: usize, cap: u64 },
    RecoveryRefusedMissingArtifact { segment_id: u64 },
    TornTailSurvivedRecovery,
    CommittedKeyLost { key: u32 },
}

impl fmt::Display for StoreBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StoreBroken::SegmentExceededCap { bytes, cap } => {
                write!(f, "multi-record segment reached {bytes} bytes past cap {cap}")
            }
            StoreBroken::RecoveryRefusedMissingArtifact { segment_id } => {
                write!(f, "recovery refused dangling manifest segment {segment_id}")
            }
            StoreBroken::TornTailSurvivedRecovery => {
                write!(f, "a torn unsynced tail survived crash recovery")
            }
            StoreBroken::CommittedKeyLost { key } => {
                write!(f, "committed key {key} vanished across recovery")
            }
        }
    }
}

plants! {
    /// Planted bugs proving our hostile-scale + storage-fault DST catches all four bug classes.
    enum StorePlant breaks StoreBroken {
        None,
        SkipSegmentRollover => StoreBroken::SegmentExceededCap { .. },
        FailOnMissingArtifact => StoreBroken::RecoveryRefusedMissingArtifact { .. },
        KeepTornTail => StoreBroken::TornTailSurvivedRecovery,
        LoseCommittedOnStaleRoot => StoreBroken::CommittedKeyLost { .. },
    }
}

const ALL_STORE_POINTS: &[PointId] = &[
    StorePoint::SegmentRotated.id(),
    StorePoint::GcRan.id(),
    StorageFaultPoint::MissingArtifact.id(),
    StorageFaultPoint::TornTail.id(),
    StorageFaultPoint::StaleManifestRoot.id(),
    StorageFaultPoint::ReorderedSync.id(),
    StorageFaultPoint::CrashMidGc.id(),
];

fn store_run(tape: &Tape, plant: impl Planted<StorePlant>) -> Result<(), Broken<StoreBroken>> {
    let limits = SimLimits::draw_hostile(tape);
    let swarm = StorageFaultSwarm::draw(tape);
    let mut store = SegmentedStore::new(limits, plant);
    let mut committed_keys: Vec<u32> = Vec::new();
    let mut next_key = 1u32;

    let steps = tape.int_in(4..=36u32, "steps");
    for _ in 0..steps {
        match tape.below(4, "op") {
            0 | 1 => {
                // Append a record sized up to ~half the segment cap so rollovers fire reliably.
                let payload_len = tape.int_in(16..=96usize, "payload bytes");
                let key = next_key;
                next_key += 1;
                if store.append(key, payload_len) {
                    tape.reach(StorePoint::SegmentRotated);
                }
                if store.buffered_in_batch >= limits.batch_items && tape.coin("auto sync batch") {
                    store.sync_and_commit();
                    committed_keys = store.live_key_set();
                }
            }
            2 => {
                store.sync_and_commit();
                committed_keys = store.live_key_set();
            }
            _ => {
                if store.run_gc() {
                    tape.reach(StorePoint::GcRan);
                    committed_keys = store.live_key_set();
                }
            }
        }

        // Inject storage faults drawn from the swarm whenever applicable.
        if let Some(fault) = store.draw_fault(tape, swarm) {
            fault.apply(&mut store, tape).map_err(Broken::Oracle)?;
            if store.has_torn_record() {
                return Err(Broken::Oracle(StoreBroken::TornTailSurvivedRecovery));
            }
            let live = store.live_key_set();
            for &key in &committed_keys {
                if !store.durable_keys_lost_externally.contains(&key) && !live.contains(&key) {
                    return Err(Broken::Oracle(StoreBroken::CommittedKeyLost { key }));
                }
            }
            // Include records made durable by a promoted sync in subsequent checks.
            committed_keys = live;
        }

        let max_bytes = store.max_multi_record_segment_bytes();
        if u64::try_from(max_bytes).unwrap_or(u64::MAX) > limits.segment_bytes {
            return Err(Broken::Oracle(StoreBroken::SegmentExceededCap {
                bytes: max_bytes,
                cap: limits.segment_bytes,
            }));
        }
    }
    Ok(())
}

const STORE_CONFIG: Config = Config::cases(256).must_reach_points(ALL_STORE_POINTS);

#[test]
fn refused_fault_does_not_satisfy_coverage() {
    let tape = Tape::calm();
    let mut store = SegmentedStore::new(SimLimits::HOSTILE_MIN, StorePlant::FailOnMissingArtifact);
    store.append(1, 16);
    store.sync_and_commit();
    let fault = StorageFault::MissingArtifact { artifact_slot: 0 };
    assert!(fault.apply(&mut store, &tape).is_err());
    let mut record = crate::Record::new();
    tape.finish(&mut record);
    assert!(record.reached.is_empty());
}

#[test]
fn only_partial_tails_leave_a_torn_record_after_the_synced_prefix() {
    let frame = RECORD_HEADER_BYTES + 16;
    for keep_bytes in [0, 1, frame, frame + 1] {
        let fault = StorageFault::TornTail {
            artifact_slot: 0,
            keep_bytes,
            granularity: TearGranularity::AnyByte,
        };
        for plant in [StorePlant::None, StorePlant::KeepTornTail] {
            let mut store = SegmentedStore::new(SimLimits::HOSTILE_MAX, plant);
            store.append(1, 16);
            store.sync_and_commit();
            store.append(2, 16);
            store.append(3, 16);
            assert_eq!(store.inject_storage_fault(fault), Ok(()));
            let torn = plant == StorePlant::KeepTornTail && keep_bytes % frame != 0;
            assert_eq!(store.has_torn_record(), torn);
            let expected = if torn { vec![1, if keep_bytes < frame { 2 } else { 3 }] } else { vec![1] };
            assert_eq!(store.live_key_set(), expected);
        }
    }
}

#[test]
fn pending_sync_slots_skip_clean_segments_and_gc_preserves_committed_keys() {
    let mut store = SegmentedStore::new(SimLimits::HOSTILE_MIN, NoPlant);
    store.append(1, 48);
    store.append(2, 16);
    store.sync_and_commit();
    store.append(3, 16);
    store.append(4, 48);
    let fault = StorageFault::ReorderedSync { defer_slot: 0, promote_slot: 1 };
    assert_eq!(store.inject_storage_fault(fault), Ok(()));
    assert_eq!(store.live_key_set(), vec![1, 2, 4]);
    for phase in 0..2 {
        assert_eq!(store.inject_storage_fault(StorageFault::CrashMidGc { phase }), Ok(()));
        assert_eq!(store.live_key_set(), vec![1, 2, 4]);
    }
}

kind_test! {
    /// Hostile tiny limits + full storage-fault swarm exercise every rollover, GC, and storage
    /// fault class without violating durability or segment-cap invariants.
    simulation fn segmented_store_survives_hostile_caps_and_storage_faults() {
        simulate(STORE_CONFIG, |tape| store_run(tape, NoPlant));
    }
}

kind_test! {
    /// Every planted bug (skipping rollover, refusing missing artifacts, keeping torn tails, and
    /// dropping committed keys on stale manifest roots) is caught by its named oracle invariant.
    simulation fn every_store_plant_is_caught_by_its_invariant() {
        controls(STORE_CONFIG.observe(ObserveMode::Enforce), |tape, plant: StorePlant| {
            store_run(tape, plant)
        });
    }
}

/// Calm tape disables every storage fault class and draws no fault; sector-aligned tears align to
/// 512 bytes.
#[test]
fn storage_fault_swarm_calm_and_sector_alignment() {
    let calm_swarm = StorageFaultSwarm::draw(&Tape::calm());
    assert_eq!(calm_swarm, StorageFaultSwarm::CALM);
    assert!(calm_swarm.is_empty());
    assert_eq!(
        StorageFaultSwarm::ALL.draw_fault(
            &Tape::calm(),
            StorageFaultState {
                artifacts: 3,
                unsynced_tail_bytes: 1600,
                prior_generations: 2,
                pending_syncs: 3,
                gc_phases: 3,
            },
        ),
        None,
        "calm draw never injects a fault"
    );

    let mut saw_sector = false;
    let mut saw_any_byte = false;
    let torn_only = StorageFaultSwarm::CALM.with(StorageFaultKind::TornTail);
    for seed in 0..128 {
        let tape = Tape::seeded(seed);
        if let Some(StorageFault::TornTail { keep_bytes, granularity, .. }) = torn_only.draw_fault(
            &tape,
            StorageFaultState {
                artifacts: 2,
                unsynced_tail_bytes: 1600,
                prior_generations: 0,
                pending_syncs: 0,
                gc_phases: 0,
            },
        ) {
            assert!(keep_bytes < 1600);
            match granularity {
                TearGranularity::Sector512 => {
                    assert_eq!(keep_bytes % STORAGE_SECTOR_BYTES, 0);
                    saw_sector = true;
                }
                TearGranularity::AnyByte => {
                    saw_any_byte = true;
                }
            }
        }
    }
    assert!(saw_sector && saw_any_byte, "expected both sector and byte tears");
}
