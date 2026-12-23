//! Rule-43 deterministic simulation tests and planted-bug controls for two interlocking
//! storage resilience fixes (`f6s3` segment-cap rotation & missing-index recovery):
//!
//! 1. **Seamless multi-segment rotation at the segment cap** (both sinks of `lay_out_plan_par`,
//!    `laid_of_split` in `carry`, and sweep batching in `plan` / `plan_reached`):
//!    - A single commit (streamed or non-streamed) whose records exceed `Tiers::segment_most()`
//!      (4 GiB in production; 64 KiB in this simulation) deterministically splits sorted records
//!      across multiple segments, every segment `<= cap`, flipped atomically in one generation.
//!    - A `carry()` round carrying `> cap` bytes from concurrently swept segments splits across
//!      multiple segments `<= cap` instead of writing a >cap segment that `Manifest::encode`
//!      refuses with `StoreError::Row { why: RowRefused::TooLong }`.
//!    - A single record that alone exceeds `cap` is still cleanly refused with
//!      `StoreError::Shape { why: RowRefused::TooLong { .. } }`.
//!
//! 2. **Missing index / root segment recovery without poisoning the store**:
//!    - Dropping a lost/corrupt segment on open or `scrub_next` atomically prunes every root
//!      (and its whole fate group) that depended on the lost segment during `build()`.
//!    - Even if a manifest ALREADY on disk contains a pre-existing dangling root or missing
//!      index (e.g. from a pre-fix crash/binary), unrelated builds (`reused_par`), `plan_gc`,
//!      and `compact` (`blaze gc`, even under budget) NEVER fail with `RootGone`/`IndexGone`;
//!      compaction self-heals by evicting the dangling fate group cleanly while preserving all
//!      healthy roots and refusing any brand-new broken root commit.

use core::{fmt, time::Duration};
use std::alloc::Global;

use blaze_core::{
    Completion, Driver, Effect, FileName,
    sim::{Faults, Sim},
    wait::Deadline,
};
use blaze_ids::ContentId;
use blaze_keyed::{
    kind::{Namespace, ReservedTag, Tag, TagReach, reach_of},
    store::{CarryStop, HEADER, RowRefused, StoreError},
};
use blaze_mem::Frame;
use blaze_own::{Alloc, Share, cap};
use blaze_sim::{
    Broken, Config as SimConfig, PointId, SimLimits, StorageFault,
    StorageFaultPoint, StorageFaultState, StorageFaultSwarm, StorageFaultTarget, Tape, TearGranularity,
};

use super::{
    core::{
        Batch, EffectList, INDEX_CHUNK, LEASE_NS, LentRecord, Liveness, LockStep, MERGE_BUFFER, PidCheck, PidLiveness,
        Plain, PlainConfig, Plant, ROOT_LIFE_NS, TAGS, TierPlant, Tiers,
    },
    format::record_crc,
    Temperature, test_root,
};
use crate::{Key, must_ok, must_some};

const TAG: Tag = Tag(1);
const CAP: u64 = 64 << 10;
const CAPPED_TIERS: Tiers = Tiers::capped(1 << 10, CAP, TierPlant::None);
const MINUTE: Duration = Duration::from_secs(60);

const CAP_REACH: &[&str] = &[
    "streamed_commit_rotated",
    "laid_commit_rotated",
    "carry_rotated",
    "single_record_refused",
];

const RECOVERY_REACH: &[&str] = &[
    "boot_drop_pruned_fate_group",
    "scrub_drop_pruned_fate_group",
    "poisoned_unrelated_commit_ok",
    "poisoned_gc_healed",
    "new_broken_root_refused",
];

fn dir(name: &str) -> FileName {
    match FileName::new(name) {
        Some(it) => it,
        None => unreachable!("static valid filename"),
    }
}

fn seg_file(d: &str, id: u64) -> FileName {
    match FileName::new(&format!("{d}/seg-{id:016x}")) {
        Some(it) => it,
        None => unreachable!("valid segment filename"),
    }
}

fn key_of(domain: &'static str, id: u32) -> Key {
    Key(ContentId::of(domain, &id.to_le_bytes()))
}

fn payload_of(id: u32, len: usize) -> std::vec::Vec<u8> {
    let mut out = std::vec::Vec::with_capacity(len);
    for i in 0..len {
        out.push((blaze_int::idx(id).wrapping_mul(37).wrapping_add(i).wrapping_mul(13) ^ 0xa5).to_le_bytes()[0]);
    }
    out
}

fn cfg<'f>(d: &str, n: u64, boot: u64, durable: bool, root: &'f Frame) -> PlainConfig<&'f Frame> {
    let mut writes = Vec::new_in(root);
    writes.push(Namespace::LOCAL);
    let mut reads = Vec::new_in(root);
    reads.push(Namespace::LOCAL);
    PlainConfig {
        dir: dir(d),
        tags: (n + 1) * TAGS,
        cap_bytes: u64::MAX,
        boot,
        nonce: 77_000 + n,
        durable,
        machine: PlainConfig::empty_machine(root),
        writes,
        reads,
        liveness: Liveness::Reached,
        lock_step: LockStep::Backoff,
    }
}

#[derive(Debug)]
enum CapBroken {
    Store { doing: &'static str, why: StoreError },
    SegmentOverCap { id: u64, len: u64, cap: u64 },
    DidNotRotate { step: &'static str, segments: usize },
    RecordMismatch { step: &'static str, id: u32 },
    ExpectedRefusal { step: &'static str },
    Stuck(&'static str),
}

impl fmt::Display for CapBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapBroken::Store { doing, why } => write!(f, "{doing}: {why}"),
            CapBroken::SegmentOverCap { id, len, cap } => {
                write!(f, "seg-{id:016x} is {len} bytes, past cap {cap}")
            }
            CapBroken::DidNotRotate { step, segments } => {
                write!(f, "{step}: expected >= 2 rotated segments, got {segments}")
            }
            CapBroken::RecordMismatch { step, id } => {
                write!(f, "{step}: record {id} missing or corrupt after rotation")
            }
            CapBroken::ExpectedRefusal { step } => {
                write!(f, "{step}: expected RowRefused::TooLong for oversized single record")
            }
            CapBroken::Stuck(what) => write!(f, "stuck: {what}"),
        }
    }
}

blaze_sim::plants! {
    enum CapPlant breaks CapBroken {
        None,
        CommitNoSplit => CapBroken::Store { why: StoreError::Shape { why: RowRefused::TooLong { .. }, .. }, .. }
            | CapBroken::Store { why: StoreError::Row { why: RowRefused::TooLong { .. }, .. }, .. },
    }
}

#[derive(Debug)]
enum RecoveryBroken {
    Store { doing: &'static str, why: StoreError },
    DanglingRootStillPresent { step: &'static str, root: String },
    HealthyRootLost { step: &'static str, root: String },
    RecordMismatch { step: &'static str, id: u32 },
    ExpectedIndexGone { step: &'static str },
    MissingLeafPublished,
    LandedLeafRefused,
    DeadStreamRetained { temperature: Temperature, segments: u32, bytes_out: u64 },
    Stuck(&'static str),
    BadHistory(&'static str),
}

impl fmt::Display for RecoveryBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RecoveryBroken::Store { doing, why } => write!(f, "{doing}: {why}"),
            RecoveryBroken::DanglingRootStillPresent { step, root } => {
                write!(f, "{step}: dangling root `{root}` still present in manifest")
            }
            RecoveryBroken::HealthyRootLost { step, root } => {
                write!(f, "{step}: healthy root `{root}` was wrongly dropped")
            }
            RecoveryBroken::RecordMismatch { step, id } => {
                write!(f, "{step}: healthy record {id} missing or corrupt")
            }
            RecoveryBroken::ExpectedIndexGone { step } => {
                write!(f, "{step}: brand-new broken root commit was not refused with IndexGone")
            }
            RecoveryBroken::MissingLeafPublished => {
                write!(f, "recheck published an answer with a missing leaf")
            }
            RecoveryBroken::LandedLeafRefused => write!(f, "recheck refused the leaf landed by the concurrent writer"),
            RecoveryBroken::DeadStreamRetained { temperature, segments, bytes_out } => {
                write!(f, "GC did not drop the dead {temperature:?} segment as a whole ({segments} replaced, {bytes_out} bytes copied)")
            }
            RecoveryBroken::Stuck(what) => write!(f, "stuck: {what}"),
            RecoveryBroken::BadHistory(what) => write!(f, "{what}"),
        }
    }
}

blaze_sim::plants! {
    enum RecoveryPlant breaks RecoveryBroken {
        None,
        PoisonOnDanglingRoot => RecoveryBroken::Store {
            why: StoreError::RootGone { .. } | StoreError::IndexGone { .. },
            ..
        } | RecoveryBroken::DanglingRootStillPresent { .. },
    }
}

blaze_sim::plants! {
    enum GcRecoveryPlant breaks RecoveryBroken {
        None,
        KeepLostRoot => RecoveryBroken::DanglingRootStillPresent { .. },
        SkipRetainedChild => RecoveryBroken::RecordMismatch { id: 4, .. },
    }
}

blaze_sim::plants! {
    enum MissingLeafRecheckPlant breaks RecoveryBroken {
        None,
        AcceptMissingLeaf => RecoveryBroken::MissingLeafPublished,
    }
}

blaze_sim::plants! {
    enum CommitKeysRecheckPlant breaks RecoveryBroken {
        None,
        IgnoreCommitKeys => RecoveryBroken::Store {
            why: StoreError::SweptUnder { why: CarryStop::Missing, .. },
            ..
        },
    }
}

blaze_sim::plants! {
    enum PhaseReliedPlant breaks RecoveryBroken {
        None,
        DropReliedReads => RecoveryBroken::RecordMismatch { .. },
    }
}

blaze_sim::points! {
    enum GcRecoveryPoint {
        Rollover,
        ConcurrentCommit,
        PartialCopy,
        RootEviction,
        WholeHotDrop,
        WholeColdDrop,
    }
}

const GC_RECOVERY_REACH: &[PointId] = &[
    GcRecoveryPoint::Rollover.id(),
    GcRecoveryPoint::ConcurrentCommit.id(),
    GcRecoveryPoint::PartialCopy.id(),
    GcRecoveryPoint::RootEviction.id(),
    GcRecoveryPoint::WholeHotDrop.id(),
    GcRecoveryPoint::WholeColdDrop.id(),
    StorageFaultPoint::MissingArtifact.id(),
    StorageFaultPoint::TornTail.id(),
    StorageFaultPoint::ReorderedSync.id(),
    StorageFaultPoint::CrashMidGc.id(),
    StorageFaultPoint::StaleManifestRoot.id(),
];

type RecoveryResult<T> = Result<T, Broken<RecoveryBroken>>;

fn recovery_error(doing: &'static str, why: StoreError) -> Broken<RecoveryBroken> {
    Broken::Oracle(RecoveryBroken::Store { doing, why })
}

fn bad_history(what: &'static str) -> Broken<RecoveryBroken> {
    Broken::Oracle(RecoveryBroken::BadHistory(what))
}

fn recover_gc<'f>(
    sim: &mut Sim, d: &str, proc: u64, boot: u64, plant: Plant, cap: u64, frame: &'f Frame,
) -> RecoveryResult<Plain<&'f Frame>> {
    let tiers = Tiers::capped(128, cap, TierPlant::None);
    let mut store = Plain::tiered(cfg(d, proc, boot, true, frame), frame, plant, tiers, MERGE_BUFFER, INDEX_CHUNK);
    let mut fx = Vec::new_in(Global);
    store.open_whole(&mut fx);
    settle(sim, &mut store, &mut fx, "GC recover open", recovery_error, bad_history)?;
    store.handed();
    Ok(store)
}

fn run_gc_until(
    sim: &mut Sim,
    store: &mut Plain<&Frame>,
    fx: &mut EffectList,
    at: impl Fn(&Effect) -> bool,
) -> RecoveryResult<()> {
    run_until_with(sim, store, fx, &[], &[], at)
}

fn run_until_with(
    sim: &mut Sim,
    store: &mut Plain<&Frame>,
    fx: &mut EffectList,
    batches: &[&Batch],
    records: &[LentRecord<'_>],
    at: impl Fn(&Effect) -> bool,
) -> RecoveryResult<()> {
    let mut done = Vec::new_in(Global);
    for _ in 0..1024 {
        if fx.iter().any(&at) {
            return Ok(());
        }
        sim.submit(fx);
        if let Some(why) = store.broken() {
            return Err(recovery_error("GC recover step", why.clone()));
        }
        if sim.in_flight() == 0 {
            break;
        }
        sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(1)));
        let wall = sim.wall_ns();
        for completion in done.drain(..) {
            store.complete_with_par(completion, wall, batches, records, &super::par::Serial, fx);
        }
    }
    Err(bad_history("storage effect boundary was never reached"))
}

fn recovery_fault(
    swarm: StorageFaultSwarm, tape: &Tape, state: StorageFaultState, required: StorageFault,
) -> StorageFault {
    swarm.with(required.kind()).draw_fault(tape, state)
        .filter(|fault| fault.kind() == required.kind())
        .unwrap_or(required)
}

enum GcFaultTarget<'a, 'f> {
    Segment { sim: &'a mut Sim, file: &'a FileName },
    PausedCommit { sim: &'a mut Sim, later: &'a mut Plain<&'f Frame> },
    GcFlip { sim: &'a mut Sim, effects: &'a mut Vec<Effect> },
    Head { sim: &'a mut Sim, file: &'a FileName, prior: &'a [u8] },
}

impl StorageFaultTarget for GcFaultTarget<'_, '_> {
    type Error = Broken<RecoveryBroken>;

    fn inject_storage_fault(&mut self, fault: StorageFault) -> RecoveryResult<()> {
        match (self, fault) {
            (Self::Segment { sim, file }, StorageFault::MissingArtifact { artifact_slot: 0 }) => {
                sim.delete(file);
            }
            (Self::Segment { sim, file }, StorageFault::TornTail { artifact_slot: 0, keep_bytes, .. }) => {
                let bytes = sim.contents(file);
                if keep_bytes >= bytes.len() {
                    return Err(bad_history("fault did not tear the segment"));
                }
                sim.change(file, &bytes[..keep_bytes]);
            }
            (Self::PausedCommit { sim, later }, StorageFault::ReorderedSync { promote_slot: 1, defer_slot: 0 }) => {
                commit_rec(sim, later, "warm commit overtakes hot barrier")?;
            }
            (Self::GcFlip { sim, effects }, StorageFault::CrashMidGc { phase }) => {
                if phase == 1 {
                    sim.submit(effects);
                }
                sim.crash();
                effects.clear();
            }
            (Self::Head { sim, file, prior }, StorageFault::StaleManifestRoot { lag_generations: 1 }) => {
                sim.change(file, prior);
            }
            (
                Self::Segment { .. } | Self::PausedCommit { .. } | Self::GcFlip { .. } | Self::Head { .. },
                StorageFault::MissingArtifact { .. } | StorageFault::TornTail { .. } | StorageFault::ReorderedSync { .. }
                | StorageFault::CrashMidGc { .. } | StorageFault::StaleManifestRoot { .. },
            ) => return Err(bad_history("fault has no such target in the GC history")),
        }
        Ok(())
    }
}

#[derive(Clone)]
struct GcRecoveryRecord {
    key: Key,
    tag: Tag,
    bytes: std::vec::Vec<u8>,
    leaf_id: Option<u32>,
}

/// Expectations come only from the fixture's intended edges and payloads, never from a
/// store read or its reach planner. Keep the serialization independent of `sorted_keys`.
#[derive(Clone, Default)]
struct GcRecoveryOracle {
    // The history has five retained roots and one eviction candidate.
    roots: [Option<(&'static str, Key)>; 6],
    records: std::vec::Vec<GcRecoveryRecord>,
}

impl GcRecoveryOracle {
    fn leaf(&mut self, id: u32, key: Key, len: usize) {
        self.records.push(GcRecoveryRecord {
            key, tag: TAG, bytes: payload_of(id, len), leaf_id: Some(id),
        });
    }

    fn edges(&mut self, tag: ReservedTag, keys: &[Key]) -> Key {
        let mut edges: std::vec::Vec<[u8; 32]> = keys.iter().map(|key| key.0.0).collect();
        edges.sort_unstable();
        edges.dedup();
        let mut bytes = std::vec::Vec::with_capacity(edges.len() * 32);
        for edge in edges {
            bytes.extend_from_slice(&edge);
        }
        let domain = match tag {
            ReservedTag::Root => "blaze plain store root 1",
            ReservedTag::Index => "blaze plain store index 1",
            ReservedTag::IndexedRoot => "blaze plain store indexed root 1",
            ReservedTag::Image | ReservedTag::Drive | ReservedTag::Code | ReservedTag::Pointer
            | ReservedTag::StartList | ReservedTag::Floor | ReservedTag::Expansion => unreachable!("GC oracle models only roots and indexes"),
        };
        let key = Key(ContentId::of(domain, &bytes));
        self.records.push(GcRecoveryRecord { key, tag: tag.tag(), bytes, leaf_id: None });
        key
    }

    fn root(&mut self, name: &'static str, tag: ReservedTag, keys: &[Key]) {
        let key = self.edges(tag, keys);
        let slot = must_some(self.roots.iter_mut().find(|slot| slot.is_none()), "GC fixture root slot");
        *slot = Some((name, key));
    }

    fn check(&self, store: &Plain<&Frame>, step: &'static str) -> RecoveryResult<()> {
        // Inspect the manifest itself so even an expired damaged/evicted root is rejected.
        let roots = store.roots();
        for (name, key) in &roots {
            let Some((_, expected)) = self.roots.iter().flatten().find(|(want, _)| *want == name.as_str()) else {
                return Err(Broken::Oracle(RecoveryBroken::DanglingRootStillPresent {
                    step, root: name.clone(),
                }));
            };
            if key != expected {
                return Err(bad_history("GC recovery root names the wrong record"));
            }
        }
        for (name, key) in self.roots.iter().flatten() {
            if store.root_named(name) != Some(*key) {
                return Err(Broken::Oracle(RecoveryBroken::HealthyRootLost {
                    step, root: (*name).to_owned(),
                }));
            }
        }
        if roots.len() != self.roots.iter().flatten().count() {
            return Err(bad_history("GC recovery manifest has duplicate roots"));
        }
        // Check leaves first so the planted edge loss reports the exact missing child.
        // Extra unrooted records may remain on disk.
        let records = self.records.iter().filter(|record| record.leaf_id.is_some())
            .chain(self.records.iter().filter(|record| record.leaf_id.is_none()));
        for record in records {
            if !store.get(&record.key).is_some_and(|got| {
                got.tag == record.tag && got.bytes == record.bytes.as_slice()
            }) {
                return Err(match record.leaf_id {
                    Some(id) => Broken::Oracle(RecoveryBroken::RecordMismatch { step, id }),
                    None => bad_history("GC recovery root or index missing, mistagged, or corrupt"),
                });
            }
        }
        Ok(())
    }
}

fn run_gc_recovery(tape: &Tape, control: GcRecoveryPlant) -> RecoveryResult<()> {
    let frame = test_root();
    let mut sim = Sim::new(tape.next_u64("driver seed"), Faults::default());
    // At least 2 KiB fits a sparse segment with both live and dead records.
    let cap = SimLimits::draw_between(tape, SimLimits {
        segment_bytes: 2048,
        ..SimLimits::HOSTILE_MIN
    }, SimLimits::HOSTILE_MAX).segment_bytes;
    let swarm = StorageFaultSwarm::draw(tape);
    let d = "gc-recovery";
    let key = |id| key_of("gc recovery payload", id);
    let put = |store: &mut Plain<&Frame>, id, len| {
        store.put(key(id), Namespace::LOCAL, TAG, &payload_of(id, len))
            .map_err(|why| recovery_error("GC recover put", why.into_store(TAG)))?;
        Ok::<(), Broken<RecoveryBroken>>(())
    };
    let keep = |store: &mut Plain<&Frame>, name, keys: &[Key]| {
        store.root(name, keys)
            .map_err(|why| recovery_error("GC recover root", why))?;
        store.release_lease();
        Ok::<(), Broken<RecoveryBroken>>(())
    };

    let mut cold = recover_gc(&mut sim, d, 1, 1, Plant::None, cap, &frame)?;
    cold.set_temperature(Temperature::Cold);
    let cold_len = must_ok(usize::try_from(cap / 2), "half the cap fits usize");
    for id in 0..4 {
        put(&mut cold, id, cold_len)?;
    }
    keep(&mut cold, "cold", &[key(0), key(1), key(2), key(3)])?;
    let rolled = commit_rec(&mut sim, &mut cold, "cold rollover")?;
    if rolled.len() < 2 || cold.named_rows().iter().any(|row| row.file_len() > cap) {
        return Err(bad_history("cold commit did not roll over at the hostile cap"));
    }
    tape.reach(GcRecoveryPoint::Rollover);
    let head = cold.head_file().share();
    let early_head = sim.contents(&head);
    let mut cold_oracle = GcRecoveryOracle::default();
    for id in 0..4 {
        cold_oracle.leaf(id, key(id), cold_len);
    }
    cold_oracle.root("cold", ReservedTag::Root, &[key(0), key(1), key(2), key(3)]);
    cold_oracle.check(&cold, "after cold rollover")?;

    let mut retained_oracle = cold_oracle.clone();
    retained_oracle.leaf(4, key(4), 192);
    retained_oracle.leaf(6, key(6), 192);
    // Keep an independent sibling in the sparse Hot segment so the planted edge loss
    // still reaches the same partial-copy and crash boundaries as the baseline.
    retained_oracle.leaf(11, key(11), 64);
    retained_oracle.root("hot", ReservedTag::Root, &[key(0), key(11)]);
    retained_oracle.root("warm-leaf", ReservedTag::Root, &[key(6)]);
    let retained_index = retained_oracle.edges(ReservedTag::Index, &[key(0), key(4), key(6)]);
    let overlapping_index = retained_oracle.edges(ReservedTag::Index, &[key(1), key(2), key(6)]);
    retained_oracle.root("warm", ReservedTag::IndexedRoot, &[retained_index, overlapping_index]);
    retained_oracle.root("hot-answer", ReservedTag::IndexedRoot, &[retained_index]);
    let mut fault_oracle = retained_oracle.clone();
    fault_oracle.leaf(5, key(5), 1200);
    fault_oracle.root("evict-me", ReservedTag::Root, &[key(4), key(5)]);

    let mut hot = recover_gc(&mut sim, d, 2, 1, Plant::None, cap, &frame)?;
    let mut warm = recover_gc(&mut sim, d, 3, 1, Plant::None, cap, &frame)?;
    hot.set_temperature(Temperature::Hot);
    warm.set_temperature(Temperature::Warm);
    let mut order = [4, 5, 6];
    for pos in 0..2 {
        let offset = tape.below(blaze_int::Cast::<usize, u64>::widen(order.len() - pos), "put order");
        let next = pos + must_ok(usize::try_from(offset), "put order offset fits usize");
        order.swap(pos, next);
    }
    for id in order {
        if id == 6 {
            put(&mut warm, id, 192)?;
        } else {
            put(&mut hot, id, if id == 5 { 1200 } else { 192 })?;
        }
    }
    put(&mut hot, 11, 64)?;
    keep(&mut hot, "hot", &[key(0), key(11)])?;
    hot.root_for("evict-me", &[key(4), key(5)], ROOT_LIFE_NS)
        .map_err(|why| recovery_error("eviction fixture", why))?;
    keep(&mut warm, "warm-leaf", &[key(6)])?;
    let mut fx = Vec::new_in(Global);
    hot.commit(&[], sim.wall_ns(), &mut fx).map_err(|why| recovery_error("hot commit start", why))?;
    run_gc_until(&mut sim, &mut hot, &mut fx, |e| matches!(e, Effect::Barrier { .. } | Effect::Sync { .. }))?;
    // The later writer becomes durable while the earlier writer is still awaiting its barrier.
    let reorder = recovery_fault(swarm, tape,
        StorageFaultState { pending_syncs: 2, ..StorageFaultState::default() },
        StorageFault::ReorderedSync { promote_slot: 1, defer_slot: 0 });
    reorder.apply(&mut GcFaultTarget::PausedCommit { sim: &mut sim, later: &mut warm }, tape)?;
    settle(&mut sim, &mut hot, &mut fx, "resume hot commit", recovery_error, bad_history)?;
    match hot.take_committed() {
        Some(Ok(_)) => {}
        Some(Err(why)) => return Err(recovery_error("resume hot commit", why)),
        None => return Err(bad_history("missing concurrent commit outcome")),
    }
    tape.reach(GcRecoveryPoint::ConcurrentCommit);

    let mut cross = recover_gc(&mut sim, d, 9, 1, Plant::None, cap, &frame)?;
    cross.set_temperature(Temperature::Warm);
    let index = cross.index(&[key(0), key(4), key(6)])
        .map_err(|why| recovery_error("cross-temperature index", why))?;
    let other_index = cross.index(&[key(1), key(2), key(6)])
        .map_err(|why| recovery_error("overlapping cross-temperature index", why))?;
    cross.root_through("warm", &[index, other_index], u64::MAX)
        .map_err(|why| recovery_error("cross-temperature root", why))?;
    cross.root_through("hot-answer", &[index], u64::MAX)
        .map_err(|why| recovery_error("shared-index answer root", why))?;
    cross.release_lease();
    commit_rec(&mut sim, &mut cross, "commit cross-temperature answer roots")?;
    drop(cross);

    let mut old = recover_gc(&mut sim, d, 4, 1, Plant::None, cap, &frame)?;
    put(&mut old, 7, 192)?;
    keep(&mut old, "missing", &[key(7)])?;
    let missing = commit_rec(&mut sim, &mut old, "commit old artifact")?;
    let mut tail = recover_gc(&mut sim, d, 5, 1, Plant::None, cap, &frame)?;
    put(&mut tail, 8, 192)?;
    keep(&mut tail, "torn", &[key(8)])?;
    let torn = commit_rec(&mut sim, &mut tail, "commit tail artifact")?;
    let ([missing], [torn]) = (missing.as_slice(), torn.as_slice()) else {
        return Err(bad_history("fault targets must be two distinct single-segment writes"));
    };
    let missing_file = seg_file(d, *missing);
    let torn_file = seg_file(d, *torn);
    let missing_fault = recovery_fault(swarm, tape,
        StorageFaultState { artifacts: 1, ..StorageFaultState::default() },
        StorageFault::MissingArtifact { artifact_slot: 0 });
    missing_fault.apply(&mut GcFaultTarget::Segment { sim: &mut sim, file: &missing_file }, tape)?;
    let bytes = sim.contents(&torn_file);
    if bytes.is_empty() {
        return Err(bad_history("missing tail fixture"));
    }
    let torn_fault = recovery_fault(swarm, tape,
        StorageFaultState { artifacts: 1, unsynced_tail_bytes: bytes.len(), ..StorageFaultState::default() },
        StorageFault::TornTail { artifact_slot: 0, keep_bytes: HEADER, granularity: TearGranularity::AnyByte });
    // Materialize the persisted prefix at the simulated disk seam; the next boot verifies it.
    torn_fault.apply(&mut GcFaultTarget::Segment { sim: &mut sim, file: &torn_file }, tape)?;
    drop((cold, hot, warm, old, tail));

    let plant = match control {
        GcRecoveryPlant::None => Plant::None,
        GcRecoveryPlant::KeepLostRoot => Plant::KeepsHoledRoot,
        GcRecoveryPlant::SkipRetainedChild => Plant::ReachSkipsIndexLeaf(key(4).0),
    };
    let mut gc = recover_gc(&mut sim, d, 6, 2, plant, cap, &frame)?;
    fault_oracle.check(&gc, "after missing and torn segments")?;
    assert_no_dangling_roots(&gc, "after missing and torn segments")?;
    sim.advance(MINUTE);
    gc.set_cap(1);
    if !gc.compact(&mut fx) {
        return Err(bad_history("could not start root eviction"));
    }
    settle(&mut sim, &mut gc, &mut fx, "evict root", recovery_error, bad_history)?;
    let eviction = gc.take_sliced().ok_or_else(|| bad_history("no eviction result"))?;
    if eviction.evicted_roots != 1 || eviction.segments != 0 || gc.root_named("evict-me").is_some() {
        return Err(bad_history("S3-FIFO did not remove only the victim root before tracing"));
    }
    retained_oracle.check(&gc, "after root eviction")?;
    tape.reach(GcRecoveryPoint::RootEviction);
    gc.set_cap(u64::MAX);
    let written = sim.bytes_written();
    if !gc.compact(&mut fx) {
        return Err(bad_history("could not start GC at the crash point"));
    }
    run_gc_until(&mut sim, &mut gc, &mut fx, |e| matches!(e, Effect::Lock { .. }))?;
    if sim.bytes_written() <= written {
        return Err(bad_history("GC reached flip without streaming its partial copy"));
    }
    let crash = recovery_fault(swarm, tape,
        StorageFaultState { gc_phases: 2, ..StorageFaultState::default() },
        StorageFault::CrashMidGc { phase: u8::from(tape.coin("crash with flip lock in flight")) });
    crash.apply(&mut GcFaultTarget::GcFlip { sim: &mut sim, effects: &mut fx }, tape)?;
    drop(gc);

    let mut recovered = recover_gc(&mut sim, d, 7, 3, plant, cap, &frame)?;
    retained_oracle.check(&recovered, "after GC crash before restart")?;
    if !recovered.compact(&mut fx) {
        return Err(bad_history("could not resume GC after restart"));
    }
    settle(&mut sim, &mut recovered, &mut fx, "finish GC after restart", recovery_error, bad_history)?;
    let sliced = recovered.take_sliced().ok_or_else(|| bad_history("no GC result after restart"))?;
    if sliced.aborted || sliced.segments == 0 || sliced.bytes_out == 0 || sliced.merge_passes != 1 {
        return Err(bad_history("recovered GC never completed one partial-copy merge pass"));
    }
    tape.reach(GcRecoveryPoint::PartialCopy);
    retained_oracle.check(&recovered, "after GC crash and retry")?;
    assert_no_dangling_roots(&recovered, "after GC crash and retry")?;
    if recovered.get(&key(5)).is_some() {
        return Err(bad_history("GC preserved the evicted root's exclusive leaf"));
    }

    // Both lifetime streams can reclaim an entirely dead segment without a copy.
    // The independently modeled DAG must remain intact after each manifest flip.
    recovered.release_lease();
    for (id, temperature, point) in [
        (9, Temperature::Hot, GcRecoveryPoint::WholeHotDrop),
        (10, Temperature::Cold, GcRecoveryPoint::WholeColdDrop),
    ] {
        recovered.set_temperature(temperature);
        put(&mut recovered, id, 192)?;
        let rows = commit_rec(&mut sim, &mut recovered, "commit dead lifetime stream")?;
        let [row] = rows.as_slice() else {
            return Err(bad_history("dead lifetime stream did not get a single segment"));
        };
        if !recovered.compact(&mut fx) {
            return Err(bad_history("could not compact the dead lifetime stream"));
        }
        settle(&mut sim, &mut recovered, &mut fx, "drop dead lifetime stream", recovery_error, bad_history)?;
        let drop = recovered.take_sliced().ok_or_else(|| bad_history("no dead lifetime stream result"))?;
        if drop.aborted || drop.segments == 0 || drop.bytes_out != 0 || recovered.segment(*row).is_some() {
            return Err(Broken::Oracle(RecoveryBroken::DeadStreamRetained {
                temperature, segments: drop.segments, bytes_out: drop.bytes_out,
            }));
        }
        if rolled.iter().any(|id| recovered.segment(*id).is_none()) {
            return Err(bad_history("GC rewrote a live cold segment"));
        }
        retained_oracle.check(&recovered, "after dropping a dead lifetime stream")?;
        tape.reach(point);
    }
    // The disk can also keep an older head while later segment files are present.
    // Rewind both head slots together to the saved committed generation.
    drop(recovered);
    let stale_fault = recovery_fault(swarm, tape,
        StorageFaultState { prior_generations: 1, ..StorageFaultState::default() },
        StorageFault::StaleManifestRoot { lag_generations: 1 });
    stale_fault.apply(&mut GcFaultTarget::Head { sim: &mut sim, file: &head, prior: &early_head }, tape)?;
    let stale = recover_gc(&mut sim, d, 8, 4, Plant::None, cap, &frame)?;
    cold_oracle.check(&stale, "after stale head")?;
    assert_no_dangling_roots(&stale, "after stale head")?;
    Ok(())
}

#[test]
fn eof_gc_recovers_after_storage_faults_and_concurrent_commits() {
    blaze_sim::check(SimConfig::cases(8).must_reach_points(GC_RECOVERY_REACH), |tape| {
        run_gc_recovery(tape, GcRecoveryPlant::None)
    });
}

#[test]
fn eof_gc_oracle_catches_segment_loss_and_index_following_plants() {
    blaze_sim::controls(SimConfig::cases(4), run_gc_recovery);
}

fn settle<E, A: core::alloc::Allocator + Clone>(
    sim: &mut Sim,
    store: &mut Plain<A>,
    effects: &mut EffectList,
    doing: &'static str,
    map_err: impl Fn(&'static str, StoreError) -> Broken<E>,
    stuck: impl Fn(&'static str) -> Broken<E>,
) -> Result<(), Broken<E>> {
    settle_with_mapped(sim, store, effects, &[], &[], doing, map_err, stuck)
}

fn settle_with_mapped<E, A>(
    sim: &mut Sim,
    store: &mut Plain<A>,
    effects: &mut EffectList,
    batches: &[&Batch],
    records: &[LentRecord<'_>],
    doing: &'static str,
    map_err: impl Fn(&'static str, StoreError) -> Broken<E>,
    stuck: impl Fn(&'static str) -> Broken<E>,
) -> Result<(), Broken<E>>
where
    A: core::alloc::Allocator + Clone,
{
    let mut done: Vec<Completion> = Vec::new_in(Global);
    for _ in 0..200_000u32 {
        sim.submit(effects);
        if sim.in_flight() == 0 {
            if let Some(why) = store.broken() {
                return Err(map_err(doing, why.clone()));
            }
            return Ok(());
        }
        sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(1)));
        let wall = sim.wall_ns();
        for completion in done.drain(..) {
            store.complete_with_par(completion, wall, batches, records, &super::par::Serial, effects);
        }
    }
    Err(stuck(doing))
}

fn open_capped<'f>(
    sim: &mut Sim,
    d: &str,
    next_id: &mut u64,
    boot: u64,
    durable: bool,
    plant: Plant,
    streamed: bool,
    root: &'f Frame,
) -> Result<Plain<&'f Frame>, Broken<CapBroken>> {
    let n = *next_id;
    *next_id += 1;
    let mut store = Plain::tiered(cfg(d, n, boot, durable, root), root, plant, CAPPED_TIERS, MERGE_BUFFER, INDEX_CHUNK);
    store.set_stream_commits(streamed);
    let mut fx = Vec::new_in(Global);
    store.open_whole(&mut fx);
    settle(
        sim,
        &mut store,
        &mut fx,
        "open capped",
        |doing, why| Broken::Oracle(CapBroken::Store { doing, why }),
        |w| Broken::Oracle(CapBroken::Stuck(w)),
    )?;
    store.handed();
    Ok(store)
}

fn commit_capped(
    sim: &mut Sim,
    store: &mut Plain<&Frame>,
    batches: &[&Batch],
    doing: &'static str,
) -> Result<Vec<u64>, Broken<CapBroken>> {
    let mut fx = Vec::new_in(Global);
    let wall = sim.wall_ns();
    store
        .commit(batches, wall, &mut fx)
        .map_err(|why| Broken::Oracle(CapBroken::Store { doing, why }))?;
    settle(
        sim,
        store,
        &mut fx,
        doing,
        |d, why| Broken::Oracle(CapBroken::Store { doing: d, why }),
        |w| Broken::Oracle(CapBroken::Stuck(w)),
    )?;
    match store.take_committed() {
        Some(Ok(c)) => Ok(c.segments.iter().copied().collect()),
        Some(Err(why)) => Err(Broken::Oracle(CapBroken::Store { doing, why })),
        None => Err(Broken::Oracle(CapBroken::Stuck(doing))),
    }
}

fn verify_all_segments_under_cap(
    sim: &Sim,
    d: &str,
    store: &Plain<&Frame>,
) -> Result<(), Broken<CapBroken>> {
    for seg in store.named_rows() {
        let len = seg.file_len();
        if len > CAP {
            return Err(Broken::Oracle(CapBroken::SegmentOverCap { id: seg.id, len, cap: CAP }));
        }
        let disk_len = blaze_int::Cast::<usize, u64>::widen(sim.contents(&seg_file(d, seg.id)).len());
        if disk_len > CAP {
            return Err(Broken::Oracle(CapBroken::SegmentOverCap { id: seg.id, len: disk_len, cap: CAP }));
        }
    }
    Ok(())
}

fn run_cap_history(tape: &Tape, cap_plant: CapPlant) -> Result<(), Broken<CapBroken>> {
    let root = test_root();
    let seed = tape.next_u64("sim seed");
    let durable = tape.coin("durable");
    let mut sim = Sim::new(seed, Faults::default());
    let mut boot = 1u64;
    let mut next_id = 1u64;
    let d = "cap-rot";
    let plant = match cap_plant {
        CapPlant::None => Plant::None,
        CapPlant::CommitNoSplit => Plant::CommitNoSplit,
    };

    // 1. Oversized streamed commit (`LayoutSink::Borrowed`): ~160 KiB under a 64 KiB cap -> rotates
    //    into >= 3 segments atomically in one generation.
    let mut expected_streamed: std::vec::Vec<(u32, std::vec::Vec<u8>)> = std::vec::Vec::new();
    with alloc = Alloc::of(&root) {
        let mut s = open_capped(&mut sim, d, &mut next_id, boot, durable, plant, true, &root)?;
        let count = tape.int_in(18..=24u32, "streamed records");
        let mut keys = cap::Vec::with_capacity(blaze_int::idx(count));
        for i in 0..count {
            let k = key_of("cap streamed", i);
            let v = payload_of(i, 8 << 10);
            s.put(k, Namespace::LOCAL, TAG, &v)
                .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "put streamed", why: why.into_store(TAG) }))?;
            keys.push(k);
            expected_streamed.push((i, v));
        }
        let idx = s
            .index(&keys)
            .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "index streamed", why }))?;
        s.root_through("streamed.root", &[idx], ROOT_LIFE_NS)
            .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "root streamed", why }))?;
        s.release_lease();
        let segs = commit_capped(&mut sim, &mut s, &[], "commit streamed over cap")?;
        if segs.len() < 2 {
            return Err(Broken::Oracle(CapBroken::DidNotRotate { step: "streamed commit", segments: segs.len() }));
        }
        verify_all_segments_under_cap(&sim, d, &s)?;
        tape.reached("streamed_commit_rotated");
    }

    // 2. Oversized non-streamed batch commit (`LayoutSink::Owned`): ~144 KiB via external Batch ->
    //    rotates into >= 2 segments atomically.
    let mut expected_laid: std::vec::Vec<(u32, std::vec::Vec<u8>)> = std::vec::Vec::new();
    with alloc = Alloc::of(&root) {
        let mut s = open_capped(&mut sim, d, &mut next_id, boot, durable, plant, false, &root)?;
        let mut batch = Batch::new(Namespace::LOCAL);
        let count = tape.int_in(16..=20u32, "laid records");
        let mut keys = cap::Vec::with_capacity(blaze_int::idx(count));
        for i in 1000..1000 + count {
            let k = key_of("cap laid", i);
            let v = payload_of(i, 8 << 10);
            batch
                .put(k, TAG, &v)
                .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "batch put laid", why: why.into_store(TAG) }))?;
            keys.push(k);
            expected_laid.push((i, v));
        }
        let idx = s
            .index(&keys)
            .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "index laid", why }))?;
        s.root_through("laid.root", &[idx], ROOT_LIFE_NS)
            .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "root laid", why }))?;
        s.release_lease();
        let segs = commit_capped(&mut sim, &mut s, &[&batch], "commit laid over cap")?;
        if segs.len() < 2 {
            return Err(Broken::Oracle(CapBroken::DidNotRotate { step: "laid commit", segments: segs.len() }));
        }
        verify_all_segments_under_cap(&sim, d, &s)?;
        tape.reached("laid_commit_rotated");
    }

    // 3. `carry()` exceeding the segment cap (`laid_of_split`):
    //    Seed ~96 KiB of records under `carry.root`, open a stale writer `stale` that re-roots
    //    them, drop `carry.root` in another writer, run GC to sweep their segments, then commit
    //    `stale` -> `carry()` MUST split the carried records across >= 2 segments <= CAP!
    let mut carry_expected: std::vec::Vec<(u32, std::vec::Vec<u8>)> = std::vec::Vec::new();
    with alloc = Alloc::of(&root) {
        let mut s = open_capped(&mut sim, d, &mut next_id, boot, durable, Plant::None, true, &root)?;
        let mut keys = cap::Vec::with_capacity(12);
        for i in 2000..2012u32 {
            let k = key_of("cap carry", i);
            let v = payload_of(i, 8 << 10);
            s.put(k, Namespace::LOCAL, TAG, &v)
                .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "put carry seed", why: why.into_store(TAG) }))?;
            keys.push(k);
            carry_expected.push((i, v));
        }
        let idx = s
            .index(&keys)
            .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "index carry seed", why }))?;
        s.root_through("carry.root", &[idx], ROOT_LIFE_NS)
            .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "root carry seed", why }))?;
        s.release_lease();
        let _ = commit_capped(&mut sim, &mut s, &[], "commit carry seed")?;

        // Open stale writer holding open mappings to those segments, planning to re-root them.
        let mut stale = open_capped(&mut sim, d, &mut next_id, boot, durable, plant, true, &root)?;
        stale
            .root_through("carry.kept", &[idx], ROOT_LIFE_NS)
            .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "stale root", why }))?;
        stale.release_lease();

        // Unset `carry.root` and sweep its segments via GC.
        {
            let mut dropper = open_capped(&mut sim, d, &mut next_id, boot, durable, Plant::None, true, &root)?;
            dropper.unroot("carry.root");
            dropper.release_lease();
            let _ = commit_capped(&mut sim, &mut dropper, &[], "unset carry.root")?;
        }
        sim.advance(MINUTE);
        {
            let mut gc = open_capped(&mut sim, d, &mut next_id, boot, durable, Plant::None, true, &root)?;
            for _ in 0..8u32 {
                let mut fx = Vec::new_in(Global);
                if !gc.compact(&mut fx) {
                    break;
                }
                settle(
                    &mut sim,
                    &mut gc,
                    &mut fx,
                    "gc sweep carry segments",
                    |doing, why| Broken::Oracle(CapBroken::Store { doing, why }),
                    |w| Broken::Oracle(CapBroken::Stuck(w)),
                )?;
                let Some(sliced) = gc.take_sliced() else { break };
                if !sliced.more || (sliced.segments == 0 && sliced.removed == 0) {
                    break;
                }
            }
        }

        // Now commit `stale`: triggers `carry()` for > CAP bytes -> must rotate cleanly!
        let _ = commit_capped(&mut sim, &mut stale, &[], "stale carry commit over cap")?;
        verify_all_segments_under_cap(&sim, d, &stale)?;
        if stale.carried() > 0 {
            tape.reached("carry_rotated");
        }
    }

    // 4. Single record alone exceeding CAP is still cleanly refused with `RowRefused::TooLong`.
    {
        let mut s = open_capped(&mut sim, d, &mut next_id, boot, durable, plant, true, &root)?;
        let big_k = key_of("cap single too big", 9999);
        let big_v = payload_of(9999, must_ok(usize::try_from(CAP), "segment cap fits usize") + 64);
        s.put(big_k, Namespace::LOCAL, TAG, &big_v)
            .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "put single too big", why: why.into_store(TAG) }))?;
        let mut fx = Vec::new_in(Global);
        let wall = sim.wall_ns();
        match s.commit(&[], wall, &mut fx) {
            Err(StoreError::Shape { why: RowRefused::TooLong { .. }, .. }) => {
                tape.reached("single_record_refused");
            }
            Ok(_) | Err(_) => return Err(Broken::Oracle(CapBroken::ExpectedRefusal { step: "single oversized record" })),
        }
    }

    // 5. Crash/reopen verification: every rotated record reads back byte-for-byte intact.
    if durable {
        sim.crash();
        boot += 1;
    } else {
        sim.processes_died();
    }
    let reader = open_capped(&mut sim, d, &mut next_id, boot, durable, Plant::None, true, &root)?;
    verify_all_segments_under_cap(&sim, d, &reader)?;
    for (i, want) in &expected_streamed {
        let got = reader.get(&key_of("cap streamed", *i)).map(|g| g.bytes);
        if got != Some(want.as_slice()) {
            return Err(Broken::Oracle(CapBroken::RecordMismatch { step: "verify streamed", id: *i }));
        }
    }
    for (i, want) in &expected_laid {
        let got = reader.get(&key_of("cap laid", *i)).map(|g| g.bytes);
        if got != Some(want.as_slice()) {
            return Err(Broken::Oracle(CapBroken::RecordMismatch { step: "verify laid", id: *i }));
        }
    }
    for (i, want) in &carry_expected {
        let got = reader.get(&key_of("cap carry", *i)).map(|g| g.bytes);
        if got != Some(want.as_slice()) {
            return Err(Broken::Oracle(CapBroken::RecordMismatch { step: "verify carry", id: *i }));
        }
    }
    Ok(())
}

fn open_rec<'f>(
    sim: &mut Sim,
    d: &str,
    next_id: &mut u64,
    boot: u64,
    durable: bool,
    plant: Plant,
    root: &'f Frame,
) -> Result<Plain<&'f Frame>, Broken<RecoveryBroken>> {
    let n = *next_id;
    *next_id += 1;
    let mut store = Plain::planted(cfg(d, n, boot, durable, root), root, plant);
    let mut fx = Vec::new_in(Global);
    store.open_whole(&mut fx);
    settle(
        sim,
        &mut store,
        &mut fx,
        "open recovery",
        |doing, why| Broken::Oracle(RecoveryBroken::Store { doing, why }),
        |w| Broken::Oracle(RecoveryBroken::Stuck(w)),
    )?;
    store.handed();
    Ok(store)
}

fn commit_rec(
    sim: &mut Sim,
    store: &mut Plain<&Frame>,
    doing: &'static str,
) -> Result<Vec<u64>, Broken<RecoveryBroken>> {
    let mut fx = Vec::new_in(Global);
    let wall = sim.wall_ns();
    store
        .commit(&[], wall, &mut fx)
        .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing, why }))?;
    settle(
        sim,
        store,
        &mut fx,
        doing,
        |d, why| Broken::Oracle(RecoveryBroken::Store { doing: d, why }),
        |w| Broken::Oracle(RecoveryBroken::Stuck(w)),
    )?;
    match store.take_committed() {
        Some(Ok(c)) => Ok(c.segments.iter().copied().collect()),
        Some(Err(why)) => Err(Broken::Oracle(RecoveryBroken::Store { doing, why })),
        None => Err(Broken::Oracle(RecoveryBroken::Stuck(doing))),
    }
}

fn assert_no_dangling_roots(
    store: &Plain<&Frame>,
    step: &'static str,
) -> Result<(), Broken<RecoveryBroken>> {
    for (name, rk) in store.roots() {
        let Some(got) = store.get(&rk) else {
            return Err(Broken::Oracle(RecoveryBroken::DanglingRootStillPresent { step, root: name }));
        };
        if reach_of(got.tag) == TagReach::Indexes {
            for chunk in got.bytes.chunks_exact(32) {
                let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
                if store.get(&Key(ContentId(raw))).is_none() {
                    return Err(Broken::Oracle(RecoveryBroken::DanglingRootStillPresent { step, root: name }));
                }
            }
        }
    }
    Ok(())
}

fn run_recovery_history(tape: &Tape, rec_plant: RecoveryPlant) -> Result<(), Broken<RecoveryBroken>> {
    let root = test_root();
    let seed = tape.next_u64("sim seed");
    let plant = match rec_plant {
        RecoveryPlant::None => Plant::None,
        RecoveryPlant::PoisonOnDanglingRoot => Plant::PoisonOnDanglingRoot,
    };

    // ---- Path A: Segment lost on next boot (power cut / torn unsealed segment) ----
    // Dropping S1 on open MUST atomically prune `broken` + `broken.reach` (entire fate group)
    // during `Change::Stamp`, keeping `healthy` intact.
    {
        let d = "rec-boot";
        let mut sim = Sim::new(seed, Faults::default());
        let mut next_id = 1u64;
        let k_healthy = key_of("rec healthy", 1);
        let v_healthy = payload_of(1, 512);
        let k_broken = key_of("rec broken", 2);
        let v_broken = payload_of(2, 512);

        // Commit healthy root in S_healthy, seal it.
        {
            let mut s = open_rec(&mut sim, d, &mut next_id, 1, false, Plant::None, &root)?;
            s.put(k_healthy, Namespace::LOCAL, TAG, &v_healthy)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "put healthy", why: why.into_store(TAG) }))?;
            let idx_h = s
                .index(&[k_healthy])
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "index healthy", why }))?;
            s.root_through("healthy", &[idx_h], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "root healthy", why }))?;
            s.release_lease();
            let _ = commit_rec(&mut sim, &mut s, "commit healthy")?;
            let mut fx = Vec::new_in(Global);
            if s.seal(&mut fx) {
                settle(
                    &mut sim,
                    &mut s,
                    &mut fx,
                    "seal healthy",
                    |doing, why| Broken::Oracle(RecoveryBroken::Store { doing, why }),
                    |w| Broken::Oracle(RecoveryBroken::Stuck(w)),
                )?;
            }
        }
        // Commit broken fate group (`broken` + `broken.reach`) in unsealed S_broken.
        let broken_seg_id = {
            let mut s = open_rec(&mut sim, d, &mut next_id, 1, false, Plant::None, &root)?;
            s.put(k_broken, Namespace::LOCAL, TAG, &v_broken)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "put broken", why: why.into_store(TAG) }))?;
            let idx_b = s
                .index(&[k_broken])
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "index broken", why }))?;
            s.root_for("broken", &[k_healthy], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "root broken head", why }))?;
            s.root_through("broken.reach", &[idx_b], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "root broken reach", why }))?;
            s.release_lease();
            let segs = commit_rec(&mut sim, &mut s, "commit broken")?;
            segs[0]
        };

        // Tear S_broken across reboot (boot 1 -> boot 2).
        let mut torn = sim.contents(&seg_file(d, broken_seg_id));
        torn[HEADER + 4] ^= 0xff;
        sim.change(&seg_file(d, broken_seg_id), &torn);

        let reopened = open_rec(&mut sim, d, &mut next_id, 2, false, plant, &root)?;
        assert_no_dangling_roots(&reopened, "boot drop")?;
        if reopened.roots().iter().any(|(n, _)| n == "broken" || n == "broken.reach") {
            return Err(Broken::Oracle(RecoveryBroken::DanglingRootStillPresent {
                step: "boot drop fate group",
                root: "broken".to_owned(),
            }));
        }
        if !reopened.roots().iter().any(|(n, _)| n == "healthy") {
            return Err(Broken::Oracle(RecoveryBroken::HealthyRootLost {
                step: "boot drop",
                root: "healthy".to_owned(),
            }));
        }
        if reopened.get(&k_healthy).map(|g| g.bytes) != Some(v_healthy.as_slice()) {
            return Err(Broken::Oracle(RecoveryBroken::RecordMismatch { step: "boot drop", id: 1 }));
        }
        tape.reached("boot_drop_pruned_fate_group");
    }

    // ---- Path B: Background `scrub_next` discovers bit-rot in a sealed segment ----
    {
        let d = "rec-scrub";
        let mut sim = Sim::new(seed.wrapping_add(1), Faults::default());
        let mut next_id = 1u64;
        let k_healthy = key_of("scrub healthy", 10);
        let v_healthy = payload_of(10, 512);
        let k_rot = key_of("scrub rot", 11);
        let v_rot = payload_of(11, 512);

        {
            let mut s = open_rec(&mut sim, d, &mut next_id, 1, true, Plant::None, &root)?;
            s.put(k_healthy, Namespace::LOCAL, TAG, &v_healthy)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "scrub put healthy", why: why.into_store(TAG) }))?;
            let idx_h = s
                .index(&[k_healthy])
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "scrub idx healthy", why }))?;
            s.root_through("healthy", &[idx_h], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "scrub root healthy", why }))?;
            s.release_lease();
            let _ = commit_rec(&mut sim, &mut s, "scrub commit healthy")?;
            let mut fx = Vec::new_in(Global);
            if s.seal(&mut fx) {
                settle(
                    &mut sim,
                    &mut s,
                    &mut fx,
                    "scrub seal healthy",
                    |doing, why| Broken::Oracle(RecoveryBroken::Store { doing, why }),
                    |w| Broken::Oracle(RecoveryBroken::Stuck(w)),
                )?;
            }
        }
        let rot_seg_id = {
            let mut s = open_rec(&mut sim, d, &mut next_id, 1, true, Plant::None, &root)?;
            s.put(k_rot, Namespace::LOCAL, TAG, &v_rot)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "scrub put rot", why: why.into_store(TAG) }))?;
            let idx_r = s
                .index(&[k_rot])
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "scrub idx rot", why }))?;
            s.root_for("rotted", &[k_healthy], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "scrub root head", why }))?;
            s.root_through("rotted.reach", &[idx_r], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "scrub root reach", why }))?;
            s.release_lease();
            let segs = commit_rec(&mut sim, &mut s, "scrub commit rot")?;
            let mut fx = Vec::new_in(Global);
            if s.seal(&mut fx) {
                settle(
                    &mut sim,
                    &mut s,
                    &mut fx,
                    "scrub seal rot",
                    |doing, why| Broken::Oracle(RecoveryBroken::Store { doing, why }),
                    |w| Broken::Oracle(RecoveryBroken::Stuck(w)),
                )?;
            }
            segs[0]
        };

        // Bit-rot the sealed segment on disk, open on boot 2, and run `scrub_next`.
        let mut rotted = sim.contents(&seg_file(d, rot_seg_id));
        rotted[HEADER + 8] ^= 0x55;
        sim.change(&seg_file(d, rot_seg_id), &rotted);

        let mut scrubber = open_rec(&mut sim, d, &mut next_id, 2, true, plant, &root)?;
        for _ in 0..8u32 {
            let mut fx = Vec::new_in(Global);
            let Some(_) = scrubber.scrub_next(1 << 20, &mut fx) else { break };
            settle(
                &mut sim,
                &mut scrubber,
                &mut fx,
                "scrub flip",
                |doing, why| Broken::Oracle(RecoveryBroken::Store { doing, why }),
                |w| Broken::Oracle(RecoveryBroken::Stuck(w)),
            )?;
        }
        assert_no_dangling_roots(&scrubber, "after scrub")?;
        if scrubber.roots().iter().any(|(n, _)| n == "rotted" || n == "rotted.reach") {
            return Err(Broken::Oracle(RecoveryBroken::DanglingRootStillPresent {
                step: "after scrub",
                root: "rotted".to_owned(),
            }));
        }
        if !scrubber.roots().iter().any(|(n, _)| n == "healthy") {
            return Err(Broken::Oracle(RecoveryBroken::HealthyRootLost {
                step: "after scrub",
                root: "healthy".to_owned(),
            }));
        }
        tape.reached("scrub_drop_pruned_fate_group");
    }

    // ---- Path C: Pre-existing poisoned manifest on disk (missing index segment!) ----
    // Reproduce an already-poisoned store (via `Plant::KeepsHoledRoot` on boot 2 leaving
    // `poisoned` + `poisoned.reach` naming a missing index in the manifest), then prove:
    //   1) unrelated builds commit cleanly without `IndexGone`/`RootGone`,
    //   2) `plan_gc` (`blaze gc --dry-run`) succeeds and schedules eviction,
    //   3) `compact` (`blaze gc`, even under budget) heals the store in one slice,
    //   4) brand-new commits trying to set a broken root are STILL refused with `IndexGone`.
    {
        let d = "rec-poison";
        let mut sim = Sim::new(seed.wrapping_add(2), Faults::default());
        let mut next_id = 1u64;
        let k_healthy = key_of("poison healthy", 20);
        let v_healthy = payload_of(20, 512);
        let k_miss = key_of("poison missing", 21);
        let v_miss = payload_of(21, 512);
        let k_unrel = key_of("poison unrelated", 22);
        let v_unrel = payload_of(22, 512);

        // Segment 1 (sealed): healthy root + record + index.
        let idx_h = {
            let mut s = open_rec(&mut sim, d, &mut next_id, 1, false, Plant::None, &root)?;
            s.put(k_healthy, Namespace::LOCAL, TAG, &v_healthy)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "poison put h", why: why.into_store(TAG) }))?;
            let idx = s
                .index(&[k_healthy])
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "poison idx h", why }))?;
            s.root_through("healthy", &[idx], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "poison root h", why }))?;
            s.release_lease();
            let _ = commit_rec(&mut sim, &mut s, "poison commit h")?;
            let mut fx = Vec::new_in(Global);
            if s.seal(&mut fx) {
                settle(
                    &mut sim,
                    &mut s,
                    &mut fx,
                    "poison seal h",
                    |doing, why| Broken::Oracle(RecoveryBroken::Store { doing, why }),
                    |w| Broken::Oracle(RecoveryBroken::Stuck(w)),
                )?;
            }
            idx
        };

        // Segment 2 (unsealed): `idx_miss` + `k_miss`.
        let (idx_miss, seg_idx_id) = {
            let mut s = open_rec(&mut sim, d, &mut next_id, 1, false, Plant::None, &root)?;
            s.put(k_miss, Namespace::LOCAL, TAG, &v_miss)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "poison put m", why: why.into_store(TAG) }))?;
            let idx = s
                .index(&[k_miss])
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "poison idx m", why }))?;
            s.release_lease();
            let segs = commit_rec(&mut sim, &mut s, "poison commit idx m")?;
            (idx, segs[0])
        };

        // Segment 3 (sealed): `poisoned` (fate head) + `poisoned.reach` (indexed root naming `idx_miss`!).
        // Putting the indexed root record in a DIFFERENT sealed segment from `idx_miss` reproduces
        // the exact missing-index-segment state (`IndexGone`: root record exists, index segment gone)!
        {
            let mut s = open_rec(&mut sim, d, &mut next_id, 1, false, Plant::None, &root)?;
            s.root_for("poisoned", &[k_healthy], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "poison root head", why }))?;
            s.root_through("poisoned.reach", &[idx_miss], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "poison root reach", why }))?;
            s.release_lease();
            let _ = commit_rec(&mut sim, &mut s, "poison commit root")?;
            let mut fx = Vec::new_in(Global);
            if s.seal(&mut fx) {
                settle(
                    &mut sim,
                    &mut s,
                    &mut fx,
                    "poison seal root",
                    |doing, why| Broken::Oracle(RecoveryBroken::Store { doing, why }),
                    |w| Broken::Oracle(RecoveryBroken::Stuck(w)),
                )?;
            }
        }

        // Delete S2 (`idx_miss`) across boot change and open with `Plant::KeepsHoledRoot` so S2 is
        // dropped from `m.segments` while `poisoned.reach` stays in `m.roots` naming missing `idx_miss`!
        sim.delete(&seg_file(d, seg_idx_id));
        {
            let _legacy = open_rec(&mut sim, d, &mut next_id, 2, false, Plant::KeepsHoledRoot, &root)?;
        }

        // 1) Unrelated build on boot 2 commits a brand-new root (reusing `k_healthy`!) -> MUST SUCCEED!
        {
            let mut w = open_rec(&mut sim, d, &mut next_id, 2, false, plant, &root)?;
            w.put(k_unrel, Namespace::LOCAL, TAG, &v_unrel)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "unrel put", why: why.into_store(TAG) }))?;
            let idx_u = w
                .index(&[k_unrel, k_healthy])
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "unrel idx", why }))?;
            w.root_through("unrelated", &[idx_u], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "unrel root", why }))?;
            w.release_lease();
            let _ = commit_rec(&mut sim, &mut w, "unrelated commit on poisoned store")?;
            tape.reached("poisoned_unrelated_commit_ok");
        }

        // 2) `plan_gc` (`blaze gc --dry-run`) + `compact` (`blaze gc`, under budget) heal the store!
        {
            let mut gc = open_rec(&mut sim, d, &mut next_id, 2, false, plant, &root)?;
            let wall = sim.wall_ns();
            let plan = gc
                .plan_gc(wall)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "plan_gc on poisoned store", why }))?;
            if plan.evict_roots < 2 {
                return Err(Broken::Oracle(RecoveryBroken::DanglingRootStillPresent {
                    step: "plan_gc did not schedule dangling fate group",
                    root: "poisoned".to_owned(),
                }));
            }
            let mut fx = Vec::new_in(Global);
            assert!(gc.compact(&mut fx), "compact must start");
            settle(
                &mut sim,
                &mut gc,
                &mut fx,
                "compact heal poisoned store",
                |doing, why| Broken::Oracle(RecoveryBroken::Store { doing, why }),
                |w| Broken::Oracle(RecoveryBroken::Stuck(w)),
            )?;
            let _ = gc.take_sliced();
            assert_no_dangling_roots(&gc, "after gc heal")?;
            if gc.roots().iter().any(|(n, _)| n == "poisoned" || n == "poisoned.reach") {
                return Err(Broken::Oracle(RecoveryBroken::DanglingRootStillPresent {
                    step: "after gc heal",
                    root: "poisoned".to_owned(),
                }));
            }
            for want_root in ["healthy", "unrelated"] {
                if !gc.roots().iter().any(|(n, _)| n == want_root) {
                    return Err(Broken::Oracle(RecoveryBroken::HealthyRootLost {
                        step: "after gc heal",
                        root: want_root.to_owned(),
                    }));
                }
            }
            if gc.get(&k_healthy).map(|g| g.bytes) != Some(v_healthy.as_slice()) {
                return Err(Broken::Oracle(RecoveryBroken::RecordMismatch { step: "after gc heal", id: 20 }));
            }
            if gc.get(&k_unrel).map(|g| g.bytes) != Some(v_unrel.as_slice()) {
                return Err(Broken::Oracle(RecoveryBroken::RecordMismatch { step: "after gc heal", id: 22 }));
            }
            let _ = idx_h;
            tape.reached("poisoned_gc_healed");
        }

        // 3) Brand-new commit attempting to pin a root naming missing `idx_miss` is STILL refused!
        {
            let mut bad = open_rec(&mut sim, d, &mut next_id, 2, false, plant, &root)?;
            bad.root_through("brand_new_broken", &[idx_miss], ROOT_LIFE_NS)
                .map_err(|why| Broken::Oracle(RecoveryBroken::Store { doing: "stage new broken", why }))?;
            bad.release_lease();
            let mut fx = Vec::new_in(Global);
            let wall = sim.wall_ns();
            match bad.commit(&[], wall, &mut fx) {
                Err(StoreError::IndexGone { index, .. }) if index == idx_miss.0 => {
                    tape.reached("new_broken_root_refused");
                }
                Ok(_) | Err(_) => return Err(Broken::Oracle(RecoveryBroken::ExpectedIndexGone { step: "new broken root" })),
            }
        }
    }

    Ok(())
}

/// The invariant: oversized commits (streamed + non-streamed) and oversized `carry()` rounds rotate
/// seamlessly across multiple segments `<= segment_most()`, survive crashes, and still refuse
/// single records larger than the segment cap.
#[test]
fn segment_cap_rotation_handles_oversized_commits_and_carry() {
    blaze_sim::check(SimConfig::cases(32).must_reach(CAP_REACH), |tape| {
        run_cap_history(tape, CapPlant::None)
    });
}

/// Control (rule 23, rule 43): proves the oracle catches `CapPlant::CommitNoSplit` (the pre-fix
/// single-segment refusal at `segment_most()`).
#[test]
fn the_oracle_catches_commit_no_split_plant() {
    blaze_sim::controls(SimConfig::cases(16), run_cap_history);
}

/// The invariant: missing index/root segments never poison the store: segment loss on open/scrub
/// prunes affected fate groups atomically, and pre-existing dangling roots on disk neither block
/// unrelated commits nor block `plan_gc`/`compact`, which self-heal cleanly.
#[test]
fn missing_index_segment_recovers_cleanly_without_poisoning_store() {
    blaze_sim::check(SimConfig::cases(32).must_reach(RECOVERY_REACH), |tape| {
        run_recovery_history(tape, RecoveryPlant::None)
    });
}

/// Control (rule 23, rule 43): proves the oracle catches `RecoveryPlant::PoisonOnDanglingRoot`
/// (the pre-fix store poisoning with `RootGone`/`IndexGone`).
#[test]
fn the_oracle_catches_poison_on_dangling_root_plant() {
    blaze_sim::controls(SimConfig::cases(16), run_recovery_history);
}

fn run_leaf_recheck(tape: &Tape, plant: Plant, land_leaf: bool) -> RecoveryResult<()> {
    // Both root representations must reject an absent leaf during recheck. Exercise both ways a
    // concurrent writer can invalidate the roots used by the first writer's reuse analysis.
    for indexed in [false, true] {
        for replace in [false, true] {
            let frame = test_root();
            let mut sim = Sim::new(tape.next_u64("missing leaf recheck seed"), Faults::default());
            let d = "missing-leaf-recheck";
            let cap = 2048;
            let present = key_of("recheck leaf", 0);
            let missing = key_of("recheck leaf", 1);
            let replacement = key_of("recheck leaf", 2);
            let bytes = payload_of(0, 192);
            let replacement_bytes = payload_of(2, 192);

            let mut initial = recover_gc(&mut sim, d, 1, 1, Plant::None, cap, &frame)?;
            initial.put(present, Namespace::LOCAL, TAG, &bytes)
                .map_err(|why| recovery_error("put recheck leaf", why.into_store(TAG)))?;
            let prior = initial.root("prior", &[present])
                .map_err(|why| recovery_error("root recheck fixture", why))?;
            initial.release_lease();
            commit_rec(&mut sim, &mut initial, "commit recheck fixture")?;
            drop(initial);

            let mut writer = recover_gc(&mut sim, d, 2, 1, plant, cap, &frame)?;
            if writer.root_named("prior") != Some(prior) || writer.get(&missing).is_some() {
                return Err(bad_history("recheck fixture must start with a live prior root and an absent leaf"));
            }
            let leaves = [present, missing];
            let index = if indexed {
                Some(writer.index(&leaves).map_err(|why| recovery_error("index missing leaf", why))?)
            } else {
                None
            };
            match index {
                Some(index) => writer.root_through("answer", &[index], u64::MAX),
                None => writer.root("answer", &leaves),
            }.map_err(|why| recovery_error("root missing leaf answer", why))?;
            writer.release_lease();
            let mut fx = Vec::new_in(Global);
            writer.commit(&[], sim.wall_ns(), &mut fx)
                .map_err(|why| recovery_error("start missing leaf commit", why))?;
            // Reuse has already been computed against `prior`. Holding the flip lock request
            // lets the other writer change that exact root before build reads the current head.
            run_gc_until(&mut sim, &mut writer, &mut fx, |e| matches!(e, Effect::Lock { .. }))?;
            if sim.in_flight() != 0 {
                return Err(bad_history("recheck writer still has effects in flight at its flip lock"));
            }
            let mut other = recover_gc(&mut sim, d, 3, 1, Plant::None, cap, &frame)?;
            if land_leaf {
                other.put(missing, Namespace::LOCAL, TAG, &replacement_bytes)
                    .map_err(|why| recovery_error("land concurrent leaf", why.into_store(TAG)))?;
            }
            let current_prior = if replace {
                other.put(replacement, Namespace::LOCAL, TAG, &replacement_bytes)
                    .map_err(|why| recovery_error("put replacement leaf", why.into_store(TAG)))?;
                Some(other.root("prior", &[replacement])
                    .map_err(|why| recovery_error("replace prior root", why))?)
            } else {
                other.unroot("prior");
                None
            };
            other.release_lease();
            commit_rec(&mut sim, &mut other, "concurrently change prior root")?;
            if other.root_named("prior") != current_prior || current_prior == Some(prior) {
                return Err(bad_history("concurrent root change did not force the commit recheck"));
            }
            drop(other);

            if writer.get(&missing).is_some() {
                return Err(bad_history("the committing writer must still have its stale manifest"));
            }
            settle(&mut sim, &mut writer, &mut fx, "recheck held root commit", recovery_error, bad_history)?;
            match writer.take_committed() {
                Some(Ok(_)) if land_leaf => {}
                Some(Err(StoreError::SweptUnder { key, why: CarryStop::Missing, .. })) if land_leaf && key == missing.0 => {
                    return Err(Broken::Oracle(RecoveryBroken::LandedLeafRefused));
                }
                Some(Err(StoreError::SweptUnder { key, why: CarryStop::Missing, .. })) if key == missing.0 => {}
                Some(Ok(_)) if writer.root_named("answer").is_some() && writer.get(&missing).is_none() => {
                    return Err(Broken::Oracle(RecoveryBroken::MissingLeafPublished));
                }
                Some(Ok(_)) => return Err(bad_history("unexpected successful result of the missing-leaf recheck")),
                Some(Err(why)) => return Err(recovery_error("recheck with missing leaf", why)),
                None => return Err(bad_history("missing leaf recheck produced no commit outcome")),
            }
            drop(writer);
            let reader = recover_gc(&mut sim, d, 4, 2, Plant::None, cap, &frame)?;
            if reader.root_named("answer").is_some() != land_leaf || reader.root_named("prior") != current_prior {
                return Err(bad_history("recheck published the wrong root state"));
            }
            if reader.get(&present).map(|got| got.bytes) != Some(bytes.as_slice()) {
                return Err(Broken::Oracle(RecoveryBroken::RecordMismatch { step: "missing leaf recheck", id: 0 }));
            }
            let expected = land_leaf.then_some(replacement_bytes.as_slice());
            if reader.get(&missing).map(|got| got.bytes) != expected {
                return Err(bad_history("recheck did not preserve the concurrent leaf state"));
            }
            if replace && reader.get(&replacement).map(|got| got.bytes) != Some(replacement_bytes.as_slice()) {
                return Err(Broken::Oracle(RecoveryBroken::RecordMismatch { step: "missing leaf recheck", id: 2 }));
            }
            tape.reached(match (indexed, replace) {
                (false, false) => "missing_direct_leaf_after_root_removal",
                (false, true) => "missing_direct_leaf_after_root_replacement",
                (true, false) => "missing_indexed_leaf_after_root_removal",
                (true, true) => "missing_indexed_leaf_after_root_replacement",
            });
        }
    }
    Ok(())
}

fn run_missing_leaf_recheck(tape: &Tape, control: MissingLeafRecheckPlant) -> RecoveryResult<()> {
    let plant = match control {
        MissingLeafRecheckPlant::None => Plant::None,
        MissingLeafRecheckPlant::AcceptMissingLeaf => Plant::RecheckAllowsMissingLeaf,
    };
    run_leaf_recheck(tape, plant, false)
}

#[test]
fn missing_leaf_recheck_refuses_concurrent_root_replacement_and_removal() {
    blaze_sim::check(SimConfig::cases(4).must_reach(&[
        "missing_direct_leaf_after_root_removal",
        "missing_direct_leaf_after_root_replacement",
        "missing_indexed_leaf_after_root_removal",
        "missing_indexed_leaf_after_root_replacement",
    ]), |tape| run_missing_leaf_recheck(tape, MissingLeafRecheckPlant::None));
}

#[test]
fn the_oracle_catches_missing_leaf_recheck_falling_through() {
    blaze_sim::controls(SimConfig::cases(4), run_missing_leaf_recheck);
}

blaze_sim::plants! {
    enum LandedLeafPlant breaks RecoveryBroken {
        None,
        SkipCarryProbe => RecoveryBroken::LandedLeafRefused,
    }
}

#[test]
fn root_recheck_maps_a_leaf_landed_after_commit_started() {
    blaze_sim::controls(SimConfig::cases(4), |tape, control: LandedLeafPlant| {
        let plant = match control {
            LandedLeafPlant::None => Plant::None,
            LandedLeafPlant::SkipCarryProbe => Plant::SkipCarryProbe,
        };
        run_leaf_recheck(tape, plant, true)
    });
}

fn run_commit_keys_recheck(tape: &Tape, control: CommitKeysRecheckPlant) -> RecoveryResult<()> {
    let use_lent = tape.coin("commit via LentRecord instead of Batch");
    let indexed = tape.coin("indexed root");
    let replace = tape.coin("concurrent writer replaces rather than removes prior root");
    let frame = test_root();
    let mut sim = Sim::new(tape.next_u64("commit keys recheck seed"), Faults::default());
    let d = "commit-keys-recheck";
    let cap = 16 << 10;

    let prior_leaf = key_of("commit keys leaf", 0);
    let fresh_leaf = key_of("commit keys leaf", 1);
    let replacement_leaf = key_of("commit keys leaf", 2);
    let prior_bytes = payload_of(10, 192);
    let fresh_bytes = payload_of(11, 256);
    let replacement_bytes = payload_of(12, 192);

    // Seed an initial live root so a concurrent root update forces `recheck_roots_against_manifest`.
    let mut initial = recover_gc(&mut sim, d, 1, 1, Plant::None, cap, &frame)?;
    initial
        .put(prior_leaf, Namespace::LOCAL, TAG, &prior_bytes)
        .map_err(|why| recovery_error("put prior leaf", why.into_store(TAG)))?;
    let prior_root = initial
        .root("prior", &[prior_leaf])
        .map_err(|why| recovery_error("root prior", why))?;
    initial.release_lease();
    commit_rec(&mut sim, &mut initial, "commit prior root")?;
    drop(initial);

    let plant = match control {
        CommitKeysRecheckPlant::None => Plant::None,
        CommitKeysRecheckPlant::IgnoreCommitKeys => Plant::RecheckIgnoresCommitKeys,
    };
    let mut writer = recover_gc(&mut sim, d, 2, 1, plant, cap, &frame)?;
    if writer.root_named("prior") != Some(prior_root) {
        return Err(bad_history("writer did not see prior root"));
    }
    let leaves = [prior_leaf, fresh_leaf];
    if indexed {
        let index = writer
            .index(&leaves)
            .map_err(|why| recovery_error("index new answer", why))?;
        writer
            .root_through("answer", &[index], ROOT_LIFE_NS)
            .map_err(|why| recovery_error("root_through answer", why))?;
    } else {
        writer
            .root_for("answer", &leaves, ROOT_LIFE_NS)
            .map_err(|why| recovery_error("root_for answer", why))?;
    }
    writer.release_lease();

    let mut batch = Batch::new(Namespace::LOCAL);
    let lent_records;
    let records_slice: &[LentRecord<'_>] = if use_lent {
        lent_records = [LentRecord {
            key: fresh_leaf,
            namespace: Namespace::LOCAL,
            tag: TAG,
            bytes: fresh_bytes.as_slice(),
            crc: record_crc(&fresh_leaf.0, TAG, fresh_bytes.as_slice()),
            refresh: false,
        }];
        &lent_records
    } else {
        batch
            .put(fresh_leaf, TAG, fresh_bytes.as_slice())
            .map_err(|why| recovery_error("batch put fresh leaf", why.into_store(TAG)))?;
        &[]
    };
    let batch_refs: [&Batch; 1] = [&batch];
    let batches_slice: &[&Batch] = if use_lent { &[] } else { &batch_refs };

    let mut fx: EffectList = Default::default();
    writer
        .commit_records(batches_slice, records_slice, sim.wall_ns(), &mut fx)
        .map_err(|why| recovery_error("start writer commit_records", why))?;
    // Park writer right before acquiring the flip lock so another process edits `prior`
    // concurrently and forces `recheck_roots_against_manifest`.
    run_until_with(&mut sim, &mut writer, &mut fx, batches_slice, records_slice, |e| {
        matches!(e, Effect::Lock { .. })
    })?;

    let mut other = recover_gc(&mut sim, d, 3, 1, Plant::None, cap, &frame)?;
    if replace {
        other
            .put(replacement_leaf, Namespace::LOCAL, TAG, &replacement_bytes)
            .map_err(|why| recovery_error("put replacement", why.into_store(TAG)))?;
        other
            .root("prior", &[replacement_leaf])
            .map_err(|why| recovery_error("replace prior", why))?;
    } else {
        other.unroot("prior");
    }
    other.release_lease();
    commit_rec(&mut sim, &mut other, "concurrently update prior root")?;
    drop(other);

    settle_with_mapped(&mut sim, &mut writer, &mut fx, batches_slice, records_slice, "finish writer commit", recovery_error, bad_history)?;
    match writer.take_committed() {
        Some(Ok(_)) => {}
        Some(Err(why)) => return Err(recovery_error("writer commit under concurrent root edit", why)),
        None => return Err(bad_history("writer produced no commit outcome")),
    }
    drop(writer);

    let reader = recover_gc(&mut sim, d, 4, 2, Plant::None, cap, &frame)?;
    if reader.root_named("answer").is_none() {
        return Err(Broken::Oracle(RecoveryBroken::HealthyRootLost {
            step: "after concurrent commit",
            root: "answer".into(),
        }));
    }
    if reader.get(&fresh_leaf).map(|g| g.bytes) != Some(fresh_bytes.as_slice()) {
        return Err(Broken::Oracle(RecoveryBroken::RecordMismatch {
            step: "read fresh leaf after concurrent commit",
            id: 1,
        }));
    }
    if reader.get(&prior_leaf).map(|g| g.bytes) != Some(prior_bytes.as_slice()) {
        return Err(Broken::Oracle(RecoveryBroken::RecordMismatch {
            step: "read prior leaf after concurrent commit",
            id: 0,
        }));
    }
    tape.reached(match (use_lent, indexed) {
        (true, true) => "lent_indexed_concurrent_root_edit_ok",
        (true, false) => "lent_direct_concurrent_root_edit_ok",
        (false, true) => "batch_indexed_concurrent_root_edit_ok",
        (false, false) => "batch_direct_concurrent_root_edit_ok",
    });
    Ok(())
}

/// The invariant: records committed via external `LentRecord`s or `Batch`es (direct or indexed
/// roots) never spuriously fail with `StoreError::SweptUnder { why: CarryStop::Missing, .. }` when a concurrent
/// writer or background GC edits or removes an unrelated root before the flip lock.
#[test]
fn lent_record_and_batch_commits_survive_concurrent_root_edits() {
    blaze_sim::check(
        SimConfig::cases(12).must_reach(&[
            "lent_indexed_concurrent_root_edit_ok",
            "lent_direct_concurrent_root_edit_ok",
            "batch_indexed_concurrent_root_edit_ok",
            "batch_direct_concurrent_root_edit_ok",
        ]),
        |tape| run_commit_keys_recheck(tape, CommitKeysRecheckPlant::None),
    );
}

/// Control (rule 23, rule 43): proves the oracle catches `Plant::RecheckIgnoresCommitKeys`
/// (the pre-fix `b152fef0c` bug producing `StoreError::SweptUnder { why: CarryStop::Missing, .. }`).
#[test]
fn the_oracle_catches_recheck_ignoring_commit_keys() {
    blaze_sim::controls(SimConfig::cases(6), run_commit_keys_recheck);
}

struct DeadPid(u32);

impl PidCheck for DeadPid {
    fn check_pid(&self, pid: u32) -> PidLiveness {
        if pid == self.0 { PidLiveness::Dead } else { PidLiveness::Alive }
    }
}

fn run_phase_commit_relied_cratescope(tape: &Tape, control: PhaseReliedPlant) -> RecoveryResult<()> {
    let rely_via_skip_same = tape.coin("rely via SkipSame/Put::Same instead of find_read hit");
    let double_phase = tape.coin("run two mid-command phase commits");
    let frame = test_root();
    let mut sim = Sim::new(tape.next_u64("phase commit relied cratescope seed"), Faults::default());
    let d = "phase-relied-cratescope";
    let cap = 16 << 10;

    let scope_key = key_of("phase relied cratescope", 1);
    let child_key = key_of("phase relied expansion child", 2);
    let body_key_1 = key_of("phase relied body", 3);
    let body_key_2 = key_of("phase relied body", 4);
    let scope_bytes = payload_of(21, 320);
    let child_bytes = payload_of(22, 256);
    let body_bytes_1 = payload_of(23, 256);
    let body_bytes_2 = payload_of(24, 256);

    // Process 1 (simulating a killed/timed-out check) writes CrateScope + owned child in an
    // unrooted phase-committed segment under PID 4242, then crashes before rooting its answer.
    let mut killed = recover_gc(&mut sim, d, 1, 1, Plant::None, cap, &frame)?;
    killed.set_pid(4242);
    killed
        .put(scope_key, Namespace::LOCAL, TAG, &scope_bytes)
        .map_err(|why| recovery_error("killed put scope", why.into_store(TAG)))?;
    killed
        .put(child_key, Namespace::LOCAL, ReservedTag::Expansion.tag(), &child_bytes)
        .map_err(|why| recovery_error("killed put child", why.into_store(ReservedTag::Expansion.tag())))?;
    commit_rec(&mut sim, &mut killed, "killed phase commit")?;
    drop(killed);

    // Process 2 opens the store before GC sweeps Process 1's unrooted segment.
    let plant = match control {
        PhaseReliedPlant::None => Plant::None,
        PhaseReliedPlant::DropReliedReads => Plant::PhaseCommitDropsReliedReads,
    };
    let mut active = recover_gc(&mut sim, d, 2, 1, plant, cap, &frame)?;
    active.set_pid(5353);

    // Process 2 relies on `scope_key` and `child_key` during Stage::Names — either via a cache
    // hit (`find_read`) or via deduplicated `Put::Same` (`put` returning `Put::Same`), while NOT
    // yet releasing its lease or setting its final answer roots.
    let mut fx: EffectList = Default::default();
    if rely_via_skip_same {
        let put_scope = active
            .put(scope_key, Namespace::LOCAL, TAG, &scope_bytes)
            .map_err(|why| recovery_error("active put scope same", why.into_store(TAG)))?;
        let put_child = active
            .put(child_key, Namespace::LOCAL, ReservedTag::Expansion.tag(), &child_bytes)
            .map_err(|why| recovery_error("active put child same", why.into_store(ReservedTag::Expansion.tag())))?;
        if put_scope != blaze_keyed::store::Put::Same || put_child != blaze_keyed::store::Put::Same {
            return Err(bad_history("active process did not deduplicate scope and child as Put::Same"));
        }
    } else {
        let hit_scope = active
            .find_read(&scope_key, sim.wall_ns(), &mut fx)
            .map_err(|why| recovery_error("active find_read scope", why))?;
        let hit_child = active
            .find_read(&child_key, sim.wall_ns(), &mut fx)
            .map_err(|why| recovery_error("active find_read child", why))?;
        if !matches!(hit_scope, super::core::Probe::Hit(_)) || !matches!(hit_child, super::core::Probe::Hit(_)) {
            return Err(bad_history("active process did not hit unrooted scope and child"));
        }
    }

    // Concurrent background GC reclaims killed PID 4242's lease and sweeps the unrooted segment.
    let mut gc = recover_gc(&mut sim, d, 3, 1, Plant::None, cap, &frame)?;
    let reclaimed = gc.reclaim_dead_leases(&DeadPid(4242));
    if reclaimed == 0 {
        return Err(bad_history("gc did not reclaim killed process lease"));
    }
    fx.clear();
    let mut swept = false;
    for _ in 0..8 {
        if !gc.compact(&mut fx) {
            return Err(bad_history("gc compact could not start"));
        }
        settle(&mut sim, &mut gc, &mut fx, "gc sweep dead phase segment", recovery_error, bad_history)?;
        if gc.take_sliced().is_some_and(|sliced| sliced.dropped > 0) {
            swept = true;
            break;
        }
    }
    if !swept || gc.get(&scope_key).is_some() || gc.get(&child_key).is_some() {
        return Err(bad_history("gc did not sweep the unrooted dead segment"));
    }
    drop(gc);

    // Process 2 now performs a mid-command phase commit (`!released`, adopting the post-GC
    // manifest!). It MUST carry forward its relied-on `scope_key` and `child_key` into a leased
    // segment so they remain readable for `save_edit` / `verify_encoded_records`.
    active
        .put(body_key_1, Namespace::LOCAL, TAG, &body_bytes_1)
        .map_err(|why| recovery_error("active put body 1", why.into_store(TAG)))?;
    commit_rec(&mut sim, &mut active, "active mid-command phase commit 1")?;

    if double_phase {
        // Another GC pass while Process 2 is still running must keep the carried records under
        // Process 2's live lease!
        let mut gc2 = recover_gc(&mut sim, d, 4, 1, Plant::None, cap, &frame)?;
        fx.clear();
        if gc2.compact(&mut fx) {
            settle(&mut sim, &mut gc2, &mut fx, "gc2 during active lease", recovery_error, bad_history)?;
            drop(gc2.take_sliced());
        }
        drop(gc2);
        active
            .put(body_key_2, Namespace::LOCAL, TAG, &body_bytes_2)
            .map_err(|why| recovery_error("active put body 2", why.into_store(TAG)))?;
        commit_rec(&mut sim, &mut active, "active mid-command phase commit 2")?;
    }

    // Simulate `save_edit` -> `verify_encoded_records`: BOTH `CrateScope` and its owned child MUST
    // still be present in `active`'s store view!
    if active.get(&scope_key).map(|g| g.bytes) != Some(scope_bytes.as_slice()) {
        return Err(Broken::Oracle(RecoveryBroken::RecordMismatch {
            step: "verify_encoded_records CrateScope after mid-command phase commit",
            id: 1,
        }));
    }
    if active.get(&child_key).map(|g| g.bytes) != Some(child_bytes.as_slice()) {
        return Err(Broken::Oracle(RecoveryBroken::RecordMismatch {
            step: "verify_encoded_records owned expansion child after mid-command phase commit",
            id: 2,
        }));
    }

    // Final root commit + lease release.
    let idx = active
        .index(&[scope_key, child_key, body_key_1])
        .map_err(|why| recovery_error("index final answer", why))?;
    active
        .root_through("answer.reach", &[idx], ROOT_LIFE_NS)
        .map_err(|why| recovery_error("root final answer", why))?;
    active.release_lease();
    commit_rec(&mut sim, &mut active, "active final root commit")?;
    drop(active);

    // Advance past LEASE_NS and run GC: rooted CrateScope + child must survive intact!
    sim.advance(Duration::from_nanos(LEASE_NS));
    let mut gc3 = recover_gc(&mut sim, d, 5, 1, Plant::None, cap, &frame)?;
    fx.clear();
    if gc3.compact(&mut fx) {
        settle(&mut sim, &mut gc3, &mut fx, "post-commit gc", recovery_error, bad_history)?;
        drop(gc3.take_sliced());
    }
    if gc3.get(&scope_key).map(|g| g.bytes) != Some(scope_bytes.as_slice()) {
        return Err(Broken::Oracle(RecoveryBroken::RecordMismatch {
            step: "reopened CrateScope after final commit + GC",
            id: 1,
        }));
    }
    if gc3.get(&child_key).map(|g| g.bytes) != Some(child_bytes.as_slice()) {
        return Err(Broken::Oracle(RecoveryBroken::RecordMismatch {
            step: "reopened owned child after final commit + GC",
            id: 2,
        }));
    }
    tape.reached(match (rely_via_skip_same, double_phase) {
        (true, true) => "phase_relied_put_same_double_ok",
        (true, false) => "phase_relied_put_same_single_ok",
        (false, true) => "phase_relied_read_double_ok",
        (false, false) => "phase_relied_read_single_ok",
    });
    Ok(())
}

/// The invariant: immutable `LOCAL` records (`CrateScope` and its owned expansion/sidecar
/// children) relied on via `find_read` or `Put::Same`/`SkipSame` by a running command survive
/// mid-command phase commits even when concurrent GC sweeps their pre-existing unrooted segment.
#[test]
fn phase_commit_carries_relied_cratescope_and_owned_child_across_concurrent_gc() {
    blaze_sim::check(
        SimConfig::cases(12).must_reach(&[
            "phase_relied_put_same_double_ok",
            "phase_relied_put_same_single_ok",
            "phase_relied_read_double_ok",
            "phase_relied_read_single_ok",
        ]),
        |tape| run_phase_commit_relied_cratescope(tape, PhaseReliedPlant::None),
    );
}

/// Control (rule 23, rule 43): proves the oracle catches `Plant::PhaseCommitDropsReliedReads`
/// (the pre-fix bug where `CrateScope` / owned child records vanish after a phase commit).
#[test]
fn the_oracle_catches_phase_commit_dropping_relied_reads() {
    blaze_sim::controls(SimConfig::cases(6), run_phase_commit_relied_cratescope);
}

#[derive(Debug)]
enum HostileFaultBroken {
    Recovery { doing: &'static str, why: RecoveryBroken },
    TornPullAdopted,
    CorruptSegmentServed { id: u32 },
    RottedIndexMissed,
    PlainStoreMismatch { id: u32 },
    Store { doing: &'static str, why: StoreError },
    BadHistory(&'static str),
}

impl fmt::Display for HostileFaultBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HostileFaultBroken::TornPullAdopted => {
                write!(f, "Driven::pull adopted a fetched segment after Done::Broken write failure")
            }
            HostileFaultBroken::CorruptSegmentServed { id } => {
                write!(f, "corrupted earlier-boot unsealed segment served bytes for record {id}")
            }
            HostileFaultBroken::RottedIndexMissed => {
                write!(f, "open failed to report and retire a sealed index pointing into HEADER")
            }
            HostileFaultBroken::PlainStoreMismatch { id } => {
                write!(f, "PlainStore Ribbon-accelerated read returned wrong bytes for record {id}")
            }
            HostileFaultBroken::Recovery { doing, why } => write!(f, "{doing}: {why}"),
            HostileFaultBroken::Store { doing, why } => write!(f, "{doing}: {why}"),
            HostileFaultBroken::BadHistory(what) => write!(f, "{what}"),
        }
    }
}

blaze_sim::plants! {
    enum HostileFaultPlant breaks HostileFaultBroken {
        None,
        PullIgnoresBroken => HostileFaultBroken::TornPullAdopted,
        TrustUnverifiedBoot => HostileFaultBroken::CorruptSegmentServed { .. },
    }
}

blaze_sim::points! {
    enum HostileFaultPoint {
        BrokenPullRefused,
        RottedHeaderIndexRejected,
        TornBootRejected,
        MidGcEvictionRecovered,
        PlainStoreRibbonCompactRead,
    }
}

const HOSTILE_FAULT_REACH: &[PointId] = &[
    HostileFaultPoint::BrokenPullRefused.id(),
    HostileFaultPoint::RottedHeaderIndexRejected.id(),
    HostileFaultPoint::TornBootRejected.id(),
    HostileFaultPoint::MidGcEvictionRecovered.id(),
    HostileFaultPoint::PlainStoreRibbonCompactRead.id(),
    StorageFaultPoint::TornTail.id(),
    StorageFaultPoint::ReorderedSync.id(),
    StorageFaultPoint::CrashMidGc.id(),
];

struct MemSegmentSource {
    seg: blaze_keyed::store::SegmentRef,
    bytes: std::vec::Vec<u8>,
    statement: blaze_keyed::store::Statement,
}

impl blaze_keyed::store::Source for MemSegmentSource {
    fn find(
        &mut self,
        _namespace: Namespace,
        keys: &[blaze_keyed::exec::RecordRef],
        found: &mut [Option<blaze_keyed::store::Located>],
    ) -> Result<(), StoreError> {
        if found.len() != keys.len() {
            return Err(StoreError::Other { what: "mem source find slot mismatch" });
        }
        found.fill(None);
        Ok(())
    }

    fn fetch_into(
        &mut self,
        segment: &blaze_keyed::store::SegmentRef,
        range: core::ops::Range<u64>,
        out: &mut [u8],
    ) -> Result<(), StoreError> {
        if segment.digest() != self.seg.digest() {
            return Err(StoreError::Fetched {
                segment: segment.digest(),
                len: 0,
                wanted: range.end.saturating_sub(range.start),
            });
        }
        let start = must_ok(usize::try_from(range.start), "range start fits usize");
        let end = must_ok(usize::try_from(range.end), "range end fits usize");
        let Some(slice) = self.bytes.get(start..end) else {
            return Err(StoreError::Fetched {
                segment: segment.digest(),
                len: blaze_int::Cast::<usize, u64>::widen(self.bytes.len()),
                wanted: range.end,
            });
        };
        if out.len() != slice.len() {
            return Err(StoreError::Fetched {
                segment: segment.digest(),
                len: blaze_int::Cast::<usize, u64>::widen(out.len()),
                wanted: blaze_int::Cast::<usize, u64>::widen(slice.len()),
            });
        }
        out.copy_from_slice(slice);
        Ok(())
    }

    fn statement(
        &mut self,
        _segment: &blaze_keyed::store::SegmentRef,
    ) -> Result<blaze_keyed::store::Statement, StoreError> {
        Ok(self.statement)
    }
}

struct TrustAllVerifier;

impl blaze_keyed::store::Verifier for TrustAllVerifier {
    fn verify(
        &self,
        _statement: &blaze_keyed::store::Statement,
        _segment: &blaze_keyed::store::SegmentRef,
    ) -> Result<(), blaze_keyed::store::Refused> {
        Ok(())
    }
}

/// Wraps `Sim` and turns the first `Effect::WriteUnsynced` to a segment file into a same-length
/// corrupted write completing with `Done::Broken`, exercising the `Driven::pull` broken-write path.
struct BrokenPullDriver {
    inner: Sim,
    armed: bool,
    ready: Vec<Completion>,
}

impl BrokenPullDriver {
    fn new(inner: Sim) -> Self {
        Self { inner, armed: true, ready: Vec::new_in(Global) }
    }
}

impl Driver for BrokenPullDriver {
    fn submit(&mut self, effects: &mut Vec<Effect>) {
        let mut forward = Vec::with_capacity_in(effects.len(), Global);
        for effect in effects.drain(..) {
            match effect {
                Effect::WriteUnsynced { file, mut bytes, tag }
                    if self.armed && file.as_str().contains("/seg-") =>
                {
                    self.armed = false;
                    if let Some(byte) = bytes.get_mut(HEADER) {
                        *byte ^= 0xff;
                    }
                    self.inner.change(&file, &bytes);
                    self.ready.push(Completion {
                        tag,
                        done: blaze_core::Done::Broken {
                            buffer: Vec::new_in(Global),
                            error: blaze_core::IoError(format!("{file}: simulated broken write")),
                        },
                    });
                }
                other => forward.push(other),
            }
        }
        if !forward.is_empty() {
            self.inner.submit(&mut forward);
        }
    }

    fn poll(&mut self, out: &mut Vec<Completion>, until: Deadline) -> usize {
        if !self.ready.is_empty() {
            let n = self.ready.len();
            out.append(&mut self.ready);
            return n;
        }
        self.inner.poll(out, until)
    }

    fn in_flight(&self) -> usize {
        self.ready.len() + self.inner.in_flight()
    }

    fn now(&self) -> Duration {
        self.inner.now()
    }

    fn wall_ns(&self) -> u64 {
        self.inner.wall_ns()
    }

    fn boot(&self) -> Result<blaze_core::Boot, blaze_core::NoBoot> {
        self.inner.boot()
    }

    fn waker(&self) -> Option<blaze_core::Waker> {
        self.inner.waker()
    }

    fn inline_files(&self) -> Option<blaze_core::threads::inline::Inline> {
        self.inner.inline_files()
    }
}

fn hostile_err(doing: &'static str, why: StoreError) -> Broken<HostileFaultBroken> {
    Broken::Oracle(HostileFaultBroken::Store { doing, why })
}

fn hostile_recovery(doing: &'static str, error: Broken<RecoveryBroken>) -> Broken<HostileFaultBroken> {
    match error {
        Broken::Oracle(why) => Broken::Oracle(HostileFaultBroken::Recovery { doing, why }),
        Broken::Harness(why) => Broken::Harness(why),
    }
}

fn hostile_bad(what: &'static str) -> Broken<HostileFaultBroken> {
    Broken::Oracle(HostileFaultBroken::BadHistory(what))
}

fn run_hostile_proof_and_fault_dst(
    tape: &Tape,
    control: HostileFaultPlant,
) -> Result<(), Broken<HostileFaultBroken>> {
    use blaze_keyed::{
        exec::RecordRef,
        kind::Tier,
        store::{SegmentId, SegmentLen, SegmentRef, Statement, StoreFile},
    };
    use std::path::Path;

    let frame = test_root();
    let seed = tape.next_u64("hostile proof dst seed");
    let cap = SimLimits::draw_between(
        tape,
        SimLimits { segment_bytes: 2048, ..SimLimits::HOSTILE_MIN },
        SimLimits::HOSTILE_MAX,
    )
    .segment_bytes;
    let swarm = StorageFaultSwarm::draw(tape);

    // 1. Driven::pull MUST reject `Done::Broken` on `Effect::WriteUnsynced` and NEVER adopt a
    //    corrupted/torn fetched segment (catches `Plant::PullIgnoresBroken`).
    {
        let pull_key = key_of("hostile broken pull", 1);
        let pull_val = payload_of(1, 256);
        let mut raw: Vec<u8> = Vec::new_in(Global);
        let described = super::format::seal_segment(
            Namespace::PUBLIC,
            &[(RecordRef { tag: TAG, key: pull_key.0 }, pull_val.as_slice())],
            &mut raw,
        )
        .map_err(|why| hostile_err("seal pull fixture", why))?;
        let raw_len = blaze_int::Cast::<usize, u64>::widen(raw.len());
        let seg_len = SegmentLen::new(raw_len)
            .map_err(|why| hostile_err("pull seg len", StoreError::Wire { what: "pull fixture", why }))?;
        let seg_ref = SegmentRef::new(SegmentId(described.digest), raw_len, described.index_at, described.count)
            .map_err(|why| hostile_err("pull seg ref", StoreError::Wire { what: "pull fixture", why }))?;
        let want_id = super::format::segment_id(&described.digest);
        let mut source = MemSegmentSource {
            seg: seg_ref,
            bytes: raw.to_vec(),
            statement: Statement {
                namespace: Namespace::PUBLIC,
                segment: SegmentId(described.digest),
                len: seg_len,
                toolchain: ContentId([7u8; 32]),
                records: described.count,
                tier: Tier::Top,
                issued: 1,
                signer: [3u8; 32],
                signature: [5u8; 64],
            },
        };
        let mut pull_cfg = cfg("hostile-pull", 1, 1, false, &frame);
        pull_cfg.reads.push(Namespace::PUBLIC);
        let pull_plant = match control {
            HostileFaultPlant::PullIgnoresBroken => Plant::PullIgnoresBroken,
            HostileFaultPlant::None | HostileFaultPlant::TrustUnverifiedBoot => Plant::None,
        };
        let driver = BrokenPullDriver::new(Sim::new(seed, Faults::default()));
        let mut store = super::driven::Driven::planted(driver, Path::new("/sim"), pull_cfg, &frame, pull_plant)
            .map_err(|why| hostile_err("open broken pull store", why))?;
        match store.pull(&mut source, &TrustAllVerifier, Namespace::PUBLIC, &[seg_ref]) {
            Ok(_) => return Err(Broken::Oracle(HostileFaultBroken::TornPullAdopted)),
            Err(StoreError::Io { file: StoreFile::Segment { id }, .. })
                if id == want_id && store.core().generation() == 0 =>
            {
                tape.reach(HostileFaultPoint::BrokenPullRefused);
            }
            Err(why) => return Err(hostile_err("pull on broken write", why)),
        }
    }

    // 2. Hostile-cap store with ReorderedSync, TornTail, corrupted unsealed boot segment (catches
    //    `Plant::TrustBoot`), rotted sealed-segment HEADER-overlapping index (mapping bounds),
    //    and CrashMidGc + eviction + PlainStore Ribbon-accelerated reads.
    let mut sim = Sim::new(seed.wrapping_add(1), Faults::default());
    let d = "hostile-proof";
    let key = |id| key_of("hostile proof key", id);
    let open_plain = |sim: &mut Sim, proc: u64, boot: u64, durable: bool, plant: Plant| -> Result<Plain<&Frame>, Broken<HostileFaultBroken>> {
        let tiers = Tiers::capped(128, cap, TierPlant::None);
        let mut s = Plain::tiered(cfg(d, proc, boot, durable, &frame), &frame, plant, tiers, MERGE_BUFFER, INDEX_CHUNK);
        let mut fx = Vec::new_in(Global);
        s.open_whole(&mut fx);
        settle(sim, &mut s, &mut fx, "hostile open", hostile_err, hostile_bad)?;
        s.handed();
        Ok(s)
    };
    let commit_plain = |sim: &mut Sim, store: &mut Plain<&Frame>, doing: &'static str| -> Result<Vec<u64>, Broken<HostileFaultBroken>> {
        let mut fx = Vec::new_in(Global);
        let wall = sim.wall_ns();
        store.commit(&[], wall, &mut fx).map_err(|why| hostile_err(doing, why))?;
        settle(sim, store, &mut fx, doing, hostile_err, hostile_bad)?;
        match store.take_committed() {
            Some(Ok(c)) => Ok(c.segments.iter().copied().collect()),
            Some(Err(why)) => Err(hostile_err(doing, why)),
            None => Err(hostile_bad(doing)),
        }
    };

    // 2a. Two concurrent writers under `StorageFault::ReorderedSync`: `keep-a` and `evict-b`.
    let keep_v = payload_of(10, 256);
    let evict_v = payload_of(11, 512);
    let mut w1 = open_plain(&mut sim, 1, 1, true, Plant::None)?;
    let mut w2 = open_plain(&mut sim, 2, 1, true, Plant::None)?;
    w1.put(key(10), Namespace::LOCAL, TAG, &keep_v).map_err(|why| hostile_err("put keep", why.into_store(TAG)))?;
    w1.root("keep-a", &[key(10)]).map_err(|why| hostile_err("root keep", why))?;
    w1.release_lease();
    w2.put(key(11), Namespace::LOCAL, TAG, &evict_v).map_err(|why| hostile_err("put evict", why.into_store(TAG)))?;
    w2.root_for("evict-b", &[key(11)], ROOT_LIFE_NS).map_err(|why| hostile_err("root evict", why))?;
    w2.release_lease();
    let mut fx = Vec::new_in(Global);
    w1.commit(&[], sim.wall_ns(), &mut fx).map_err(|why| hostile_err("start w1 commit", why))?;
    run_until_with(&mut sim, &mut w1, &mut fx, &[], &[], |e| matches!(e, Effect::Barrier { .. } | Effect::Sync { .. }))
        .map_err(|why| hostile_recovery("w1 did not reach barrier", why))?;
    let reorder = recovery_fault(
        swarm,
        tape,
        StorageFaultState { pending_syncs: 2, ..StorageFaultState::default() },
        StorageFault::ReorderedSync { promote_slot: 1, defer_slot: 0 },
    );
    reorder
        .apply(&mut GcFaultTarget::PausedCommit { sim: &mut sim, later: &mut w2 }, tape)
        .map_err(|why| hostile_recovery("reordered sync failed", why))?;
    settle(&mut sim, &mut w1, &mut fx, "finish w1 commit", hostile_err, hostile_bad)?;
    match w1.take_committed() {
        Some(Ok(_)) => {}
        Some(Err(why)) => return Err(hostile_err("finish w1 reordered commit", why)),
        None => return Err(hostile_bad("w1 reordered commit produced no outcome")),
    }
    fx.clear();
    if w1.seal(&mut fx) {
        settle(&mut sim, &mut w1, &mut fx, "seal keep/evict", hostile_err, hostile_bad)?;
    }
    drop((w1, w2));

    // 2b. Sealed segment `rot-hdr` whose index entry will be rotted to point inside HEADER (`at = 0`).
    let rot_seg_id = {
        let mut s = open_plain(&mut sim, 3, 1, true, Plant::None)?;
        s.put(key(12), Namespace::LOCAL, TAG, &payload_of(12, 192))
            .map_err(|why| hostile_err("put rot-hdr", why.into_store(TAG)))?;
        s.root("rot-hdr", &[key(12)]).map_err(|why| hostile_err("root rot-hdr", why))?;
        s.release_lease();
        let segs = commit_plain(&mut sim, &mut s, "commit rot-hdr")?;
        fx.clear();
        if s.seal(&mut fx) {
            settle(&mut sim, &mut s, &mut fx, "seal rot-hdr", hostile_err, hostile_bad)?;
        }
        segs[0]
    };

    // 2c. Two unsealed segments in boot 1: one will get a same-length payload corruption (testing
    //     BLAKE3 proof enforcement on boot 2), and one will get `StorageFault::TornTail`.
    let corrupt_unsealed_id = {
        let mut s = open_plain(&mut sim, 4, 1, false, Plant::None)?;
        s.put(key(13), Namespace::LOCAL, TAG, &payload_of(13, 256))
            .map_err(|why| hostile_err("put unsealed corrupt", why.into_store(TAG)))?;
        s.root("unsealed-bad", &[key(13)]).map_err(|why| hostile_err("root unsealed bad", why))?;
        s.release_lease();
        let segs = commit_plain(&mut sim, &mut s, "commit unsealed bad")?;
        segs[0]
    };
    let torn_tail_id = {
        let mut s = open_plain(&mut sim, 5, 1, false, Plant::None)?;
        s.put(key(14), Namespace::LOCAL, TAG, &payload_of(14, 256))
            .map_err(|why| hostile_err("put torn tail", why.into_store(TAG)))?;
        s.root("torn-tail", &[key(14)]).map_err(|why| hostile_err("root torn tail", why))?;
        s.release_lease();
        let segs = commit_plain(&mut sim, &mut s, "commit torn tail")?;
        segs[0]
    };

    // Inject payload corruption in `corrupt_unsealed_id` (same length -> ONLY BLAKE3 catches it!).
    let corrupt_file = seg_file(d, corrupt_unsealed_id);
    let mut corrupt_bytes = sim.contents(&corrupt_file);
    corrupt_bytes[HEADER + 4] ^= 0xaa;
    sim.change(&corrupt_file, &corrupt_bytes);

    // Inject `StorageFault::TornTail` on `torn_tail_id`.
    let torn_file = seg_file(d, torn_tail_id);
    let torn_len = sim.contents(&torn_file).len();
    let torn_fault = recovery_fault(
        swarm,
        tape,
        StorageFaultState { artifacts: 1, unsynced_tail_bytes: torn_len, ..StorageFaultState::default() },
        StorageFault::TornTail { artifact_slot: 0, keep_bytes: HEADER, granularity: TearGranularity::AnyByte },
    );
    torn_fault
        .apply(&mut GcFaultTarget::Segment { sim: &mut sim, file: &torn_file }, tape)
        .map_err(|why| hostile_recovery("torn tail fault failed", why))?;

    // Inject index-offset rot in sealed `rot_seg_id`: clear the low 40 offset bits of entry 0 so
    // `entry.at == 0 < HEADER` (must be caught by `Verified::from_row` without panicking).
    {
        let rot_file = seg_file(d, rot_seg_id);
        let mut rot_bytes = sim.contents(&rot_file);
        let described = super::format::check_segment(&rot_bytes)
            .map_err(|why| hostile_err("describe rot-hdr", why))?;
        let place_off = must_ok(usize::try_from(described.index_at), "index offset fits usize") + 32;
        let orig_place = u64::from_le_bytes(must_ok(rot_bytes[place_off..place_off + 8].try_into(), "8 bytes"));
        let rotted_place = orig_place & !((1u64 << 40) - 1);
        rot_bytes[place_off..place_off + 8].copy_from_slice(&rotted_place.to_le_bytes());
        sim.change(&rot_file, &rot_bytes);
    }

    // Boot 2: verify BLAKE3 proof rejects corrupted unsealed segment (and `Plant::TrustBoot` is caught!).
    // Check manifest membership before probing so `Plant::TrustBoot` (which skips length/digest
    // checks on `torn_tail_id`) fails the oracle cleanly instead of slicing a torn mapping.
    let boot2_plant = match control {
        HostileFaultPlant::TrustUnverifiedBoot => Plant::TrustBoot,
        HostileFaultPlant::None | HostileFaultPlant::PullIgnoresBroken => Plant::None,
    };
    let mut boot2 = open_plain(&mut sim, 6, 2, true, boot2_plant)?;
    if boot2.segment(corrupt_unsealed_id).is_some() || boot2.get(&key(13)).is_some() {
        return Err(Broken::Oracle(HostileFaultBroken::CorruptSegmentServed { id: 13 }));
    }
    if boot2.segment(torn_tail_id).is_some() || boot2.get(&key(14)).is_some() {
        return Err(Broken::Oracle(HostileFaultBroken::CorruptSegmentServed { id: 14 }));
    }
    tape.reach(HostileFaultPoint::TornBootRejected);

    // The mapping proof must reject this segment before any background scrub.
    if !boot2.report().lost.iter().any(|loss| loss.segment == Some(rot_seg_id) && !loss.why.is_empty())
        || boot2.segment(rot_seg_id).is_some()
        || boot2.get(&key(12)).is_some()
        || boot2.root_named("rot-hdr").is_some()
    {
        return Err(Broken::Oracle(HostileFaultBroken::RottedIndexMissed));
    }
    tape.reach(HostileFaultPoint::RottedHeaderIndexRejected);

    // 2d. Mid-GC crash + eviction via `StorageFault::CrashMidGc`: evict `evict-b`, crash before
    //     reclaiming its segment, recover on boot 3 and finish GC.
    sim.advance(MINUTE);
    boot2.set_cap(1);
    fx.clear();
    if !boot2.compact(&mut fx) {
        return Err(hostile_bad("could not start eviction slice"));
    }
    run_until_with(&mut sim, &mut boot2, &mut fx, &[], &[], |e| matches!(e, Effect::Lock { .. }))
        .map_err(|why| hostile_recovery("eviction did not reach flip lock", why))?;
    let crash = recovery_fault(
        swarm,
        tape,
        StorageFaultState { gc_phases: 2, ..StorageFaultState::default() },
        StorageFault::CrashMidGc { phase: u8::from(tape.coin("crash mid hostile gc")) },
    );
    crash
        .apply(&mut GcFaultTarget::GcFlip { sim: &mut sim, effects: &mut fx }, tape)
        .map_err(|why| hostile_recovery("crash mid gc failed", why))?;
    drop(boot2);

    let mut boot3 = open_plain(&mut sim, 7, 3, true, Plant::None)?;
    boot3.set_cap(1);
    for _ in 0..6u32 {
        fx.clear();
        if !boot3.compact(&mut fx) {
            break;
        }
        settle(&mut sim, &mut boot3, &mut fx, "finish hostile gc", hostile_err, hostile_bad)?;
        let Some(sliced) = boot3.take_sliced() else { break };
        if !sliced.more {
            break;
        }
    }
    if boot3.get(&key(10)).map(|g| g.bytes) != Some(keep_v.as_slice()) {
        return Err(Broken::Oracle(HostileFaultBroken::PlainStoreMismatch { id: 10 }));
    }
    if boot3.root_named("evict-b").is_some() || boot3.get(&key(11)).is_some() {
        return Err(hostile_bad("evict-b or its exclusive record survived hostile-cap GC"));
    }
    tape.reach(HostileFaultPoint::MidGcEvictionRecovered);
    drop(boot3);

    // 2e. Open `PlainStore` (lock-free Ribbon-accelerated + retired-segment-skipping table),
    //     commit 5 tier-0 segments so compaction merges them and exercises `table_epoch` +
    //     retired-segment skipping, and verify lock-free reads match the oracle!
    let mut handle_cfg = cfg(d, 8, 3, true, &frame);
    handle_cfg.liveness = Liveness::Everything;
    let driven = super::driven::Driven::with(sim, Path::new("/sim"), handle_cfg, &frame)
        .map_err(|why| hostile_err("open PlainStore driven", why))?;
    let store = super::handle::PlainStore::new(driven)
        .map_err(|why| hostile_err("wrap PlainStore", why))?;
    let lane = store.lane().map_err(|why| hostile_err("PlainStore lane", why))?;
    for id in 20..25u32 {
        let v = payload_of(id, 192);
        store
            .put_in(lane, key(id), Namespace::LOCAL, TAG, &v)
            .map_err(|why| hostile_err("PlainStore put_in", why.into_store(TAG)))?;
        store.commit_lanes().map_err(|why| hostile_err("PlainStore commit_lanes", why))?;
    }
    {
        let mut w = store.writer();
        let _ = w.compact_foreground(4).map_err(|why| hostile_err("PlainStore compact", why))?;
    }
    // Commit empty lanes to refresh `PlainStore`'s lock-free table after compaction.
    store.commit_lanes().map_err(|why| hostile_err("PlainStore refresh commit", why))?;
    if store.get(None, &key(10), &frame).map(|(_, b, _)| b.to_vec()) != Some(keep_v) {
        return Err(Broken::Oracle(HostileFaultBroken::PlainStoreMismatch { id: 10 }));
    }
    for id in 20..25u32 {
        if store.get(None, &key(id), &frame).map(|(_, b, _)| b.to_vec()) != Some(payload_of(id, 192)) {
            return Err(Broken::Oracle(HostileFaultBroken::PlainStoreMismatch { id }));
        }
    }
    if store.get(None, &key(12), &frame).is_some() || store.get(None, &key(11), &frame).is_some() {
        return Err(Broken::Oracle(HostileFaultBroken::PlainStoreMismatch { id: 12 }));
    }
    tape.reach(HostileFaultPoint::PlainStoreRibbonCompactRead);
    Ok(())
}

/// Hostile-cap `StorageFaultSwarm` DST proving:
/// - `Driven::pull` rejects `Done::Broken` writes without adopting corrupted segments;
/// - `Verified::check_par` rejects corrupted earlier-boot unsealed segments and `TornTail`;
/// - the open reports and retires a sealed segment whose index points inside `HEADER`;
/// - `StorageFault::ReorderedSync` + `CrashMidGc` recover cleanly; and
/// - `PlainStore` lock-free Ribbon-accelerated reads stay exact across compaction.
#[test]
fn hostile_cap_storage_fault_proof_and_eviction_recovery() {
    blaze_sim::check(SimConfig::cases(8).must_reach_points(HOSTILE_FAULT_REACH), |tape| {
        run_hostile_proof_and_fault_dst(tape, HostileFaultPlant::None)
    });
}

/// Control (rule 23, rule 43): proves the oracle catches both `PullIgnoresBroken` (silent
/// `Done::Broken` adoption) and `TrustUnverifiedBoot` (serving unverified earlier-boot bytes).
#[test]
fn the_oracle_catches_hostile_storage_fault_plants() {
    blaze_sim::controls(SimConfig::cases(4), run_hostile_proof_and_fault_dst);
}
