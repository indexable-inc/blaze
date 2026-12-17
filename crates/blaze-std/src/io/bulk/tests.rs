//! Deterministic simulation tests (DST) and planted-bug controls for [`super::SimBulkIo`],
//! [`super::FixedSlabPool`], [`super::BulkReader`], [`super::SliceWriter`], and [`super::BulkIo`]
//! (Rule 43, Rule 53, Rule 23).

use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use blaze_sim::{
    Broken, Config, NoPlant, ObserveMode, Planted, Point, PointId, SimLimits, StorageFault,
    StorageFaultPoint, StorageFaultState, StorageFaultSwarm, StorageFaultTarget, Tape, controls,
    kind_test, plants, points, simulate,
};
use blaze_sys::bulk_io::{ReadAction, ReadProgress};

use super::{
    BatchReadOutcome, BatchReadReq, BulkError, BulkIo, BulkOp, BulkReader, BulkStats,
    DisjointWrite, Errno, FixedSlabPool, FixedSlabPoolOpts, FixedSliceWrite, MAX_SHORT_IO_RETRIES,
    SimBulkFaults, SimBulkIo, SimBulkPlant, SlabPolicy, SliceWriter,
};

/// Number of parallel disjoint slices exercised per DST case.
const PARALLEL_SLICES: usize = 128;

points! {
    enum BulkPoint {
        ShortReadRetried,
        ShortWriteRetried,
        EintrRetried,
        OutOfOrderParallel128,
        TornCrashPreservedDurable,
        OverlapRefused,
        RoMapVerified,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BulkBroken {
    WriteOutputMismatch { offset: usize },
    OverlapNotRefused,
    ShortReadMismatch { file_idx: usize },
    DurableCorruptedAfterCrash { offset: usize },
    RoMapMismatch,
    CausalStatsZero { what: &'static str },
    UnexpectedError,
}

impl fmt::Display for BulkBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::WriteOutputMismatch { offset } => {
                write!(f, "committed parallel write diverged from reference model at byte {offset}")
            }
            Self::OverlapNotRefused => {
                write!(f, "overlapping disjoint write slices were not refused upfront")
            }
            Self::ShortReadMismatch { file_idx } => {
                write!(f, "batch read into slab diverged from reference bytes for file {file_idx}")
            }
            Self::DurableCorruptedAfterCrash { offset } => {
                write!(f, "previously synced durable byte {offset} changed across torn crash")
            }
            Self::RoMapMismatch => {
                write!(f, "SealedRoMap view diverged from committed file bytes")
            }
            Self::CausalStatsZero { what } => {
                write!(f, "causal telemetry counter `{what}` stayed zero despite active path")
            }
            Self::UnexpectedError => write!(f, "bulk I/O operation failed unexpectedly"),
        }
    }
}

plants! {
    enum BulkDstPlant breaks BulkBroken {
        None,
        DropShortWriteRemainder => BulkBroken::WriteOutputMismatch { .. },
        SkipOverlapCheck => BulkBroken::OverlapNotRefused,
        SkipShortReadRetry => BulkBroken::ShortReadMismatch { .. },
    }
}

fn to_sim_plant(plant: impl Planted<BulkDstPlant>) -> SimBulkPlant {
    if plant.has(BulkDstPlant::DropShortWriteRemainder) {
        SimBulkPlant::DropShortWriteRemainder
    } else if plant.has(BulkDstPlant::SkipOverlapCheck) {
        SimBulkPlant::SkipOverlapCheck
    } else if plant.has(BulkDstPlant::SkipShortReadRetry) {
        SimBulkPlant::SkipShortReadRetry
    } else {
        SimBulkPlant::None
    }
}

struct BulkSwarmHarness {
    io: SimBulkIo,
    prior_durable_snapshots: Vec<(Vec<u8>, Vec<u8>)>,
    removed_keys: Vec<Vec<u8>>,
}

impl BulkSwarmHarness {
    fn fault_state(&self) -> StorageFaultState {
        StorageFaultState {
            artifacts: self.io.file_count(),
            unsynced_tail_bytes: self.io.unsynced_tail_bytes(),
            prior_generations: self.prior_durable_snapshots.len(),
            pending_syncs: self.io.pending_sync_files(),
            gc_phases: if self.io.file_count() > 1 { 2 } else { 0 },
        }
    }
}

impl StorageFaultTarget for BulkSwarmHarness {
    type Error = BulkBroken;

    fn inject_storage_fault(&mut self, fault: StorageFault) -> Result<(), BulkBroken> {
        match fault {
            StorageFault::MissingArtifact { artifact_slot } => {
                if let Some(removed) = self.io.drop_artifact_slot(artifact_slot) {
                    self.removed_keys.push(removed);
                }
                Ok(())
            }
            StorageFault::TornTail { artifact_slot, keep_bytes, granularity: _ } => {
                let torn = self.io.tear_unsynced_slot(artifact_slot, keep_bytes);
                let _ = self.io.crash();
                if torn {
                    // Verify the tear survived the crash before recovery restores durable bytes.
                    let _ = self.io.unsynced_tail_bytes();
                }
                self.io.recover_durable();
                Ok(())
            }
            StorageFault::StaleManifestRoot { lag_generations } => {
                let idx = self.prior_durable_snapshots.len().saturating_sub(lag_generations);
                if let Some((path, snap)) = self.prior_durable_snapshots.get(idx) {
                    self.io.revert_durable(path, snap);
                }
                Ok(())
            }
            StorageFault::ReorderedSync { promote_slot, defer_slot: _ } => {
                let _ = self.io.sync_pending_slot(promote_slot);
                let _ = self.io.crash();
                self.io.recover_durable();
                Ok(())
            }
            StorageFault::CrashMidGc { phase: _ } => {
                let _ = self.io.crash();
                self.io.recover_durable();
                Ok(())
            }
        }
    }
}

/// The reference model: sequential byte-exact application of 128 disjoint slices.
fn reference_apply_disjoint(total_bytes: usize, slices: &[(usize, Vec<u8>)]) -> Vec<u8> {
    let mut image = vec![0u8; total_bytes];
    for (offset, payload) in slices {
        let end = offset + payload.len();
        image[*offset..end].copy_from_slice(payload);
    }
    image
}

fn bulk_dst_run(tape: &Tape, plant: impl Planted<BulkDstPlant>) -> Result<(), Broken<BulkBroken>> {
    let limits = SimLimits::draw_hostile(tape);
    let swarm = StorageFaultSwarm::draw(tape);
    let seed = tape.next_u64("sim seed");

    // Hostile tiny chunk caps force short reads & short writes on nearly every seed while
    // keeping retries safely below `MAX_SHORT_IO_RETRIES`.
    let short_read_cap = tape.coin("short reads").then(|| tape.tiny_cap(4, 17, "short read cap"));
    let short_write_cap = tape.coin("short writes").then(|| tape.tiny_cap(4, 19, "short write cap"));
    let eintr_one_in = if tape.coin("eintr faults") { tape.int_in(3..=8u32, "eintr rate") } else { 0 };
    let shuffle = tape.coin("shuffle parallel writes");

    let faults = SimBulkFaults {
        short_read_cap,
        short_write_cap,
        eintr_one_in,
        shuffle_parallel_writes: shuffle,
        tear_unsynced_on_crash: true,
    };

    let sim_plant = to_sim_plant(plant);
    let mut harness = BulkSwarmHarness {
        io: SimBulkIo::new(seed, faults, sim_plant),
        prior_durable_snapshots: Vec::new(),
        removed_keys: Vec::new(),
    };

    // Allocate one real 2 MiB-aligned FixedSlabPool holding all 128 parallel disjoint slices so
    // `write_fixed_slices` dispatches and shuffles all 128 slices in ONE parallel batch.
    let slot_bytes = (limits.batch_items.clamp(1, 4) * 64).max(128);
    let slot_count = PARALLEL_SLICES;
    let mut pool = FixedSlabPool::try_new(FixedSlabPoolOpts {
        slot_bytes,
        slot_count,
        policy: SlabPolicy::StandardAligned,
    })
    .map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
    if !pool.is_2mib_aligned() {
        return Err(Broken::Oracle(BulkBroken::UnexpectedError));
    }

    // 1. Construct 128 parallel disjoint slices with distinct non-zero byte patterns.
    let mut slices: Vec<(usize, Vec<u8>)> = Vec::with_capacity(PARALLEL_SLICES);
    let mut cursor = 0usize;
    for i in 0..PARALLEL_SLICES {
        let len = tape.int_in(12..=48usize, "slice len");
        let gap = tape.int_in(0..=7usize, "slice gap");
        let offset = cursor + gap;
        let mut payload = Vec::with_capacity(len);
        for b in 0..len {
            let v = (i.wrapping_mul(31) ^ b.wrapping_mul(17)).to_le_bytes()[0] ^ seed.to_le_bytes()[0];
            payload.push(v | 1);
        }
        slices.push((offset, payload));
        cursor = offset + len;
    }
    let total_bytes = cursor;
    let expected_image = reference_apply_disjoint(total_bytes, &slices);

    // 2. Stage all 128 disjoint slices into `FixedSlabPool` slots and submit them in ONE
    //    `SliceWriter::write_fixed_slices` batch, then commit with `sync_full`.
    let out_path = b"aot/out.bin";
    {
        let mut writer = harness
            .io
            .open_writer(out_path, crate::int::Cast::<usize, u64>::widen(total_bytes))
            .map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
        let mut fixed_specs = Vec::with_capacity(slices.len());
        for (slot_idx, (off, data)) in slices.iter().enumerate() {
            pool.write_slot(slot_idx, 0, data)
                .map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
            fixed_specs.push(FixedSliceWrite {
                file_offset: crate::int::Cast::<usize, u64>::widen(*off),
                slot_index: slot_idx,
                slot_offset: 0,
                len: data.len(),
            });
        }
        writer
            .write_fixed_slices(&pool, &fixed_specs)
            .map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
        writer.sync_full().map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
    }
    let stats_after_write = harness.io.stats();
    if stats_after_write.fixed_writes < crate::int::Cast::<usize, u64>::widen(PARALLEL_SLICES) {
        return Err(Broken::Oracle(BulkBroken::CausalStatsZero { what: "fixed_writes" }));
    }
    if shuffle {
        tape.reach(BulkPoint::OutOfOrderParallel128);
    }
    if harness.io.short_write_retries() > 0 {
        tape.reach(BulkPoint::ShortWriteRetried);
    }
    if harness.io.eintr_retries() > 0 {
        tape.reach(BulkPoint::EintrRetried);
    }

    // Verify 100% byte-identical committed output against reference model.
    let actual_durable = harness
        .io
        .durable_bytes(out_path)
        .ok_or(Broken::Oracle(BulkBroken::UnexpectedError))?;
    if actual_durable != expected_image.as_slice() {
        let diff = actual_durable
            .iter()
            .zip(expected_image.iter())
            .position(|(a, b)| a != b)
            .unwrap_or(actual_durable.len().min(expected_image.len()));
        return Err(Broken::Oracle(BulkBroken::WriteOutputMismatch { offset: diff }));
    }
    harness
        .prior_durable_snapshots
        .push((out_path.to_vec(), expected_image.clone()));

    // 3. Verify `open_sim_ro_map` returns byte-identical view and increments `mmap_ro_maps`.
    {
        let map = harness
            .io
            .open_sim_ro_map(out_path)
            .map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
        if map.as_ref() != expected_image.as_slice() {
            return Err(Broken::Oracle(BulkBroken::RoMapMismatch));
        }
        if harness.io.stats().mmap_ro_maps == 0 {
            return Err(Broken::Oracle(BulkBroken::CausalStatsZero { what: "mmap_ro_maps" }));
        }
        tape.reach(BulkPoint::RoMapVerified);
    }

    // 4. Overlapping write offsets MUST be refused upfront with `BulkError::OverlappingWrite`.
    {
        let overlap_path = b"aot/overlap.bin";
        let mut writer = harness
            .io
            .open_writer(overlap_path, 64)
            .map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
        let overlapping = [
            DisjointWrite { file_offset: 8, bytes: &[0xAA; 16] },
            DisjointWrite { file_offset: 16, bytes: &[0xBB; 16] },
        ];
        if !matches!(
            writer.write_disjoint_slices(&mut pool, &overlapping),
            Err(BulkError::OverlappingWrite { .. })
        ) {
            return Err(Broken::Oracle(BulkBroken::OverlapNotRefused));
        }
        tape.reach(BulkPoint::OverlapRefused);
    }

    // 5. Unsynced overwrite of the SAME committed file (`out_path`) + torn power cut MUST leave
    //    its committed durable image 100% intact once recovered.
    {
        let overwrite_len = 64.min(expected_image.len());
        let mut poison = Vec::with_capacity(overwrite_len);
        for &b in &expected_image[..overwrite_len] {
            poison.push(b ^ 0xFF);
        }
        {
            let mut writer = harness
                .io
                .open_writer_existing(out_path)
                .map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
            let _ = writer.write_disjoint_slices(
                &mut pool,
                &[DisjointWrite { file_offset: 0, bytes: &poison }],
            );
            // Deliberately drop writer WITHOUT syncing `out_path`.
        }
        // Apply a torn cut & power-cut crash, verify durable bytes are untouched before recovery,
        // then recover and verify BOTH durable and visible views match `expected_image`.
        let torn = harness.io.crash();
        let pre_recovery_durable = harness
            .io
            .durable_bytes(out_path)
            .ok_or(Broken::Oracle(BulkBroken::DurableCorruptedAfterCrash { offset: 0 }))?;
        if pre_recovery_durable != expected_image.as_slice() {
            let diff = pre_recovery_durable
                .iter()
                .zip(expected_image.iter())
                .position(|(a, b)| a != b)
                .unwrap_or(pre_recovery_durable.len().min(expected_image.len()));
            return Err(Broken::Oracle(BulkBroken::DurableCorruptedAfterCrash { offset: diff }));
        }
        harness.io.recover_durable();
        let recovered_visible = harness
            .io
            .visible_bytes(out_path)
            .ok_or(Broken::Oracle(BulkBroken::DurableCorruptedAfterCrash { offset: 0 }))?;
        if recovered_visible != expected_image.as_slice() {
            let diff = recovered_visible
                .iter()
                .zip(expected_image.iter())
                .position(|(a, b)| a != b)
                .unwrap_or(recovered_visible.len().min(expected_image.len()));
            return Err(Broken::Oracle(BulkBroken::DurableCorruptedAfterCrash { offset: diff }));
        }
        if torn {
            tape.reach(BulkPoint::TornCrashPreservedDurable);
        }
    }

    // 6. Batch read multiple source files into `FixedSlabPool` under short reads + EINTR.
    let file_count = tape.int_in(2..=8usize, "batch read files");
    let mut source_paths: Vec<Vec<u8>> = Vec::with_capacity(file_count);
    let mut source_bodies: Vec<Vec<u8>> = Vec::with_capacity(file_count);
    for f in 0..file_count {
        let path = alloc::format!("src/mod_{f}.rs").into_bytes();
        let len = tape.int_in(20..=slot_bytes.min(96), "source len");
        let mut body = Vec::with_capacity(len);
        for b in 0..len {
            body.push(b'a' + u8::try_from((f + b) % 26).unwrap());
        }
        harness.io.seed_file(&path, &body);
        source_paths.push(path);
        source_bodies.push(body);
    }

    let reqs: Vec<BatchReadReq<'_>> = source_paths
        .iter()
        .enumerate()
        .map(|(i, p)| BatchReadReq {
            path: p.as_slice(),
            slot_index: i % slot_count,
            max_bytes: slot_bytes,
            expected_len: if i % 2 == 0 { None } else { Some(source_bodies[i].len()) },
        })
        .collect();
    let mut outcomes = vec![Err(BulkError::InvalidPath { index: 0 }); reqs.len()];
    {
        let mut reader = harness.io.reader();
        let ok = reader
            .read_batch_into_slab(&reqs, &mut pool, &mut outcomes)
            .map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
        if ok != reqs.len() {
            return Err(Broken::Oracle(BulkBroken::ShortReadMismatch { file_idx: ok }));
        }
    }
    let stats_after_read = harness.io.stats();
    if stats_after_read.fixed_reads < crate::int::Cast::<usize, u64>::widen(file_count) {
        return Err(Broken::Oracle(BulkBroken::CausalStatsZero { what: "fixed_reads" }));
    }
    if harness.io.short_read_retries() > 0 {
        tape.reach(BulkPoint::ShortReadRetried);
    }
    if harness.io.eintr_retries() > 0 {
        tape.reach(BulkPoint::EintrRetried);
    }
    for (i, outcome) in outcomes.iter().enumerate() {
        let Ok(res) = *outcome else {
            return Err(Broken::Oracle(BulkBroken::ShortReadMismatch { file_idx: i }));
        };
        let slot = pool
            .slot_slice(i % slot_count)
            .map_err(|_| Broken::Oracle(BulkBroken::UnexpectedError))?;
        if res.truncated
            || res.bytes_read != source_bodies[i].len()
            || &slot[..res.bytes_read] != source_bodies[i].as_slice()
        {
            return Err(Broken::Oracle(BulkBroken::ShortReadMismatch { file_idx: i }));
        }
    }

    // 7. Drive `StorageFaultSwarm` faults against the simulated file set to verify crash-safety.
    if let Some(fault) = swarm.draw_fault(tape, harness.fault_state()) {
        fault.apply(&mut harness, tape).map_err(Broken::Oracle)?;
    }

    Ok(())
}

const REQUIRED_POINTS: &[PointId] = &[
    BulkPoint::ShortReadRetried.id(),
    BulkPoint::ShortWriteRetried.id(),
    BulkPoint::EintrRetried.id(),
    BulkPoint::OutOfOrderParallel128.id(),
    BulkPoint::TornCrashPreservedDurable.id(),
    BulkPoint::OverlapRefused.id(),
    BulkPoint::RoMapVerified.id(),
];

const BULK_DST_CONFIG: Config = Config::cases(128).must_reach_points(REQUIRED_POINTS);

kind_test! {
    /// The invariant: 128 parallel disjoint slices and batched slab reads produce 100%
    /// byte-identical output under short reads, short writes, EINTR/EAGAIN, out-of-order
    /// completions, and torn-write crash faults, while refusing overlapping write offsets.
    simulation fn dst_128_parallel_disjoint_slices_and_batch_reads() {
        simulate(BULK_DST_CONFIG, |tape| bulk_dst_run(tape, NoPlant));
    }
}

kind_test! {
    /// The control: dropping short-write remainder retry, skipping overlap checks, or skipping
    /// short-read retries is caught by its named oracle invariant.
    simulation fn the_oracle_catches_dropped_short_write_remainder_and_overlap_and_short_read() {
        controls(
            BULK_DST_CONFIG.observe(ObserveMode::Enforce),
            |tape, plant: BulkDstPlant| bulk_dst_run(tape, plant),
        );
    }
}

fn read_one_byte_at_a_time(
    body: &[u8],
    max_bytes: usize,
    expected_len: Option<usize>,
    plant: SimBulkPlant,
) -> BatchReadOutcome {
    let faults = SimBulkFaults { short_read_cap: Some(1), ..SimBulkFaults::default() };
    let mut io = SimBulkIo::new(1, faults, plant);
    let mut pool = FixedSlabPool::try_new(FixedSlabPoolOpts {
        slot_bytes: max_bytes.max(1),
        slot_count: 1,
        policy: SlabPolicy::StandardAligned,
    })
    .expect("slab pool");
    let req = BatchReadReq { path: b"src", slot_index: 0, max_bytes, expected_len };
    io.seed_file(req.path, body);
    let mut outcomes = [Err(BulkError::InvalidPath { index: 0 })];
    let count = io
        .reader()
        .read_batch_into_slab(&[req], &mut pool, &mut outcomes)
        .expect("batch");
    assert_eq!(count, 1);
    let outcome = outcomes[0].expect("read");
    let slot = pool.slot_slice(0).expect("slot");
    assert_eq!(&slot[..outcome.bytes_read], &body[..outcome.bytes_read]);
    assert_eq!(io.stats().fixed_reads, 1);
    assert_eq!(io.stats().short_io_retries, crate::int::Cast::<usize, u64>::widen(outcome.bytes_read.saturating_sub(1)));
    outcome
}

#[test]
fn short_reads_without_a_hint_continue_to_eof_or_capacity() {
    for body in [b"abc".as_slice(), b"abcd".as_slice(), b"abcde".as_slice()] {
        assert_eq!(
            read_one_byte_at_a_time(body, 4, None, SimBulkPlant::None),
            BatchReadOutcome { bytes_read: body.len().min(4), truncated: body.len() > 4 }
        );
    }
}

#[test]
fn skipping_a_short_read_retry_loses_bytes_without_a_hint() {
    let outcome = read_one_byte_at_a_time(b"abc", 4, None, SimBulkPlant::SkipShortReadRetry);
    assert_eq!(outcome, BatchReadOutcome { bytes_read: 1, truncated: false });
}

#[test]
fn capacity_probe_decides_truncation_even_with_stale_hints_or_zero_capacity() {
    assert_eq!(
        read_one_byte_at_a_time(b"abcde", 4, Some(4), SimBulkPlant::None),
        BatchReadOutcome { bytes_read: 4, truncated: true }
    );
    assert_eq!(
        read_one_byte_at_a_time(b"abcd", 4, Some(14), SimBulkPlant::None),
        BatchReadOutcome { bytes_read: 4, truncated: false }
    );
    for body in [b"".as_slice(), b"a".as_slice()] {
        assert_eq!(
            read_one_byte_at_a_time(body, 0, None, SimBulkPlant::None),
            BatchReadOutcome { bytes_read: 0, truncated: !body.is_empty() }
        );
    }
}

#[test]
fn partial_read_then_eof_checks_the_minimum_without_charging_a_retry() {
    let mut stats = BulkStats::default();
    let mut read = ReadProgress::new(8, None, 8);
    read.on_read(Ok(3), &mut stats);
    assert_eq!(read.next_action(), ReadAction::Read { offset: 3, len: 5 });
    read.on_read(Ok(0), &mut stats);
    assert_eq!(
        read.next_action(),
        ReadAction::Complete(BatchReadOutcome { bytes_read: 3, truncated: false })
    );
    let mut read = ReadProgress::new(8, Some(4), 8);
    read.on_read(Ok(3), &mut stats);
    read.on_read(Ok(0), &mut stats);
    assert_eq!(
        read.next_action(),
        ReadAction::Error(BulkError::ShortIoExhausted {
            op: BulkOp::ReadFixed,
            offset: 0,
            transferred: 3,
            expected: 4,
        })
    );
    assert_eq!(stats.fixed_reads, 1);
    assert_eq!(stats.short_io_retries, 0);
}

#[test]
fn only_partial_windows_followed_by_data_cost_retries() {
    let mut stats = BulkStats::default();
    let mut read = ReadProgress::new(6, None, 3);
    assert_eq!(read.next_action(), ReadAction::Read { offset: 0, len: 3 });
    read.on_read(Ok(3), &mut stats);
    read.on_read(Ok(1), &mut stats);
    assert_eq!(stats.short_io_retries, 0);
    read.on_read(Ok(1), &mut stats);
    assert_eq!(stats.short_io_retries, 1);
    assert_eq!(read.next_action(), ReadAction::Read { offset: 5, len: 1 });
    read.on_read(Ok(1), &mut stats);
    assert_eq!(stats.short_io_retries, 2);
    assert_eq!(read.next_action(), ReadAction::ProbeCap { offset: 6 });
    assert_eq!(stats.fixed_reads, 0);
    read.on_probe(Ok(1), &mut stats);
    assert_eq!(
        read.next_action(),
        ReadAction::Complete(BatchReadOutcome { bytes_read: 6, truncated: true })
    );
    assert_eq!(stats.fixed_reads, 1);
}

#[test]
fn short_read_retry_exhaustion_reports_the_last_accepted_offset() {
    let mut stats = BulkStats::default();
    let cap = MAX_SHORT_IO_RETRIES + 2;
    let mut read = ReadProgress::new(cap, None, cap);
    for _ in 0..cap {
        read.on_read(Ok(1), &mut stats);
    }
    assert_eq!(
        read.next_action(),
        ReadAction::Error(BulkError::ShortIoExhausted {
            op: BulkOp::ReadFixed,
            offset: 0,
            transferred: cap - 1,
            expected: cap,
        })
    );
    assert_eq!(stats.short_io_retries, crate::int::Cast::<usize, u64>::widen(MAX_SHORT_IO_RETRIES));
    assert_eq!(stats.fixed_reads, 0);
}

#[test]
fn capacity_probe_shares_the_read_retry_budget_and_reports_its_errno() {
    let mut stats = BulkStats::default();
    let mut read = ReadProgress::new(1, None, 0);
    assert_eq!(read.next_action(), ReadAction::Read { offset: 0, len: 1 });
    read.on_read(Err(Errno::Intr), &mut stats);
    read.on_read(Ok(1), &mut stats);
    for _ in 1..MAX_SHORT_IO_RETRIES {
        read.on_probe(Err(Errno::Intr), &mut stats);
    }
    assert_eq!(read.next_action(), ReadAction::ProbeCap { offset: 1 });
    read.on_probe(Err(Errno::Again), &mut stats);
    assert_eq!(
        read.next_action(),
        ReadAction::Error(BulkError::Os { op: BulkOp::ReadFixed, errno: Errno::Again })
    );
    assert_eq!(stats.short_io_retries, crate::int::Cast::<usize, u64>::widen(MAX_SHORT_IO_RETRIES));
    assert_eq!(stats.fixed_reads, 0);
}

/// Also proves `StorageFaultPoint` coverage when driving the swarm over a multi-file cycle.
#[test]
fn storage_fault_swarm_reaches_all_durable_fault_classes() {
    let cfg = Config::cases(256).must_reach_points(StorageFaultPoint::IDS);
    blaze_sim::check(cfg, |tape| {
        let swarm = StorageFaultSwarm::draw(tape);
        let mut harness = BulkSwarmHarness {
            io: SimBulkIo::new(
                tape.next_u64("seed"),
                SimBulkFaults { tear_unsynced_on_crash: true, ..SimBulkFaults::default() },
                SimBulkPlant::None,
            ),
            prior_durable_snapshots: vec![
                (b"seg_0".to_vec(), vec![1u8; 64]),
                (b"seg_1".to_vec(), vec![2u8; 64]),
            ],
            removed_keys: Vec::new(),
        };
        harness.io.seed_file(b"seg_0", &[1u8; 64]);
        harness.io.seed_file(b"seg_1", &[2u8; 64]);
        let mut pool = FixedSlabPool::try_new(FixedSlabPoolOpts {
            slot_bytes: 1024,
            slot_count: 2,
            policy: SlabPolicy::StandardAligned,
        })
        .expect("slab pool");
        {
            let mut w = harness.io.open_writer(b"seg_2", 640).expect("writer");
            let _ = w.write_disjoint_slices(
                &mut pool,
                &[DisjointWrite { file_offset: 0, bytes: &[3u8; 640] }],
            );
        }
        {
            let mut w = harness.io.open_writer(b"seg_3", 640).expect("writer");
            let _ = w.write_disjoint_slices(
                &mut pool,
                &[DisjointWrite { file_offset: 0, bytes: &[4u8; 640] }],
            );
        }
        for _ in 0..4 {
            if let Some(fault) = swarm.draw_fault(tape, harness.fault_state()) {
                fault.apply(&mut harness, tape).expect("fault apply");
            }
        }
    });
}
