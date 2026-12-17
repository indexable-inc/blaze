//! Rule-43 deterministic simulation tests and forensic reproduction for concurrent compaction,
//! stale-root commit re-attachment, `WINDOW` young-segment protection, and atomic monotonic
//! indexed-root union commits (`f929ac3c`: `gen=0x1873 → 0x1874 → 0x1875 → 0x1876 → 0x1877`).
//!
//! The invariant: after EVERY manifest commit, compaction slice, and crash/recovery across
//! concurrent writers and compactors:
//! - every key transitively reachable from every unexpired root in the active manifest (the
//!   root record itself, every index record an indexed root lists, and every payload key each
//!   root or index names) reads back byte-for-byte intact from an active non-retired segment
//!   (0 dangling root/index/record pointers ever);
//! - an under-budget `plan_tiered` merge never prunes records from brand-new segments younger
//!   than [`WINDOW`] (`seg.generation + WINDOW > current`);
//! - concurrent [`Plain::root_through_union`] writers on the same root never silently drop
//!   each other's indexes.
//!
//! Planted-bug controls (`CasPlant`, caught independently by the oracle via `blaze_sim::controls`):
//! - [`CasPlant::CompactSkipsRootsCheck`]: skips checking `m.roots` reachability changes in
//!   `apply_slice` under `Compact` / folded slices (caught via concurrent fate-group rescue /
//!   root re-attachment while GC is streaming);
//! - [`CasPlant::StalePriorRootsInReused`]: trusts stale open-time `prior_roots` in commit
//!   validation instead of re-checking against current on-disk `m.roots` (caught when an aged
//!   segment is swept after a same-name root update before a stale opener flips);
//! - [`CasPlant::ReachedIgnoresYoung`]: forces `prune = true` on `plan_tiered` merges and skips
//!   `young` (`WINDOW = 16`) protection (caught when an under-budget tier-0 merge prunes
//!   brand-new 1-2 gen old segments).

use core::{fmt, time::Duration};
use std::alloc::Global;

use blaze_core::{
    Completion, Driver, Effect, FileName,
    sim::{Faults, Sim},
    wait::Deadline,
};
use blaze_ids::ContentId;
use blaze_keyed::{
    kind::{Namespace, Tag, TagReach, reach_of},
    store::StoreError,
};
use blaze_mem::Frame;
use blaze_sim::{Broken, Config as SimConfig, Tape};

use super::{
    core::{
        IndexedRootUnion, Liveness, LockStep, Plain, PlainConfig, Plant, ROOT_LIFE_NS, TAGS,
        TIER_SEGMENTS_MOST, WINDOW,
    },
    test_root,
};
use crate::{Key, must_ok};

const TAG: Tag = Tag(1);
const MINUTE: Duration = Duration::from_secs(60);
const REACH: &[&str] = &[
    "order1_reattach_before_compact",
    "order2_compact_before_stale_commit",
    "fate_rescue_during_compact",
    "young_tier_merge",
    "union_root_concurrent",
    "crash_recovered",
];

fn dir() -> FileName {
    match FileName::new("plain-concurrent") {
        Some(it) => it,
        None => unreachable!("static valid filename"),
    }
}

fn key_of(id: u32) -> Key {
    Key(ContentId::of("cas concurrent compact dst key", &id.to_le_bytes()))
}

/// Deterministic payload for record `id` (48..303 bytes, non-empty and unique per `id`).
fn payload_of(id: u32) -> std::vec::Vec<u8> {
    let len = 48 + (blaze_int::idx(id).wrapping_mul(29) % 256);
    let mut out = std::vec::Vec::with_capacity(len);
    for i in 0..len {
        out.push((blaze_int::idx(id).wrapping_mul(37).wrapping_add(i).wrapping_mul(13) & 0xff).to_le_bytes()[0]);
    }
    out
}

fn cfg<'f>(n: u64, boot: u64, durable: bool, root: &'f Frame) -> PlainConfig<&'f Frame> {
    let mut writes = Vec::new_in(root);
    writes.push(Namespace::LOCAL);
    let mut reads = Vec::new_in(root);
    reads.push(Namespace::LOCAL);
    PlainConfig {
        dir: dir(),
        tags: (n + 1) * TAGS,
        cap_bytes: u64::MAX,
        boot,
        nonce: 12_000 + n,
        durable,
        machine: PlainConfig::empty_machine(root),
        writes,
        reads,
        liveness: Liveness::Reached,
        lock_step: LockStep::Backoff,
    }
}

blaze_sim::plants! {
    /// Planted-bug controls for concurrent compaction, stale-root commits, and `young` protection.
    enum CasPlant breaks CasBroken {
        None,
        /// (a) Skips checking `m.roots` reachability changes in `apply_slice` under `Compact`.
        CompactSkipsRootsCheck => CasBroken::DanglingRoot { .. }
            | CasBroken::DanglingIndex { .. }
            | CasBroken::DanglingRecord { .. }
            | CasBroken::Store { why: StoreError::RootGone { .. } | StoreError::IndexGone { .. }, .. },
        /// (b) Trusts stale open-time `prior_roots` in commit validation instead of on-disk `m.roots`.
        StalePriorRootsInReused => CasBroken::DanglingRoot { .. }
            | CasBroken::DanglingIndex { .. }
            | CasBroken::DanglingRecord { .. }
            | CasBroken::Store { why: StoreError::RootGone { .. } | StoreError::IndexGone { .. }, .. },
        /// (c) Forces `prune = true` on `plan_tiered` merges and skips `young` (`WINDOW = 16`).
        ReachedIgnoresYoung => CasBroken::YoungRecordPruned { .. },
    }
}

impl CasPlant {
    fn to_store_plant(self) -> Plant {
        match self {
            CasPlant::None => Plant::None,
            CasPlant::CompactSkipsRootsCheck => Plant::CompactSkipsRootsCheck,
            CasPlant::StalePriorRootsInReused => Plant::StalePriorRootsInReused,
            CasPlant::ReachedIgnoresYoung => Plant::ReachedIgnoresYoung,
        }
    }
}

/// What broke the concurrency invariant (typed for `blaze_sim::controls`).
#[derive(Debug)]
enum CasBroken {
    /// An unexpired root in the active manifest names a missing root record.
    DanglingRoot { step: &'static str, root: String, key: ContentId },
    /// An unexpired indexed root names a missing index record (exact `f929ac3c` failure class!).
    DanglingIndex { step: &'static str, root: String, index: ContentId },
    /// An unexpired root or index names a record with wrong tag where an index belongs.
    BadIndexTag { step: &'static str, root: String, index: ContentId, tag: Tag },
    /// An unexpired root (directly or via index) names a payload record absent from live segments.
    DanglingRecord { step: &'static str, root: String, key: ContentId },
    /// A readable payload record's bytes disagreed with the deterministic model.
    CorruptPayload { step: &'static str, root: String, id: u32 },
    /// An under-budget `plan_tiered` merge pruned a brand-new segment younger than `WINDOW`.
    YoungRecordPruned { step: &'static str, id: u32, seg_gen: u64, merge_gen: u64 },
    /// A concurrent `root_through_union` commit silently dropped another writer's index.
    UnionDroppedIndex { step: &'static str, root: String, missing: ContentId },
    /// A store operation stopped with an unexpected `StoreError`.
    Store { doing: &'static str, why: StoreError },
    /// A store did not settle within the step bound.
    Stalled { doing: &'static str, phase: &'static str },
}

impl fmt::Display for CasBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CasBroken::DanglingRoot { step, root, key } => {
                write!(f, "{step}: dangling root `{root}` -> missing record {key:?}")
            }
            CasBroken::DanglingIndex { step, root, index } => {
                write!(f, "{step}: dangling indexed root `{root}` -> missing index {index:?}")
            }
            CasBroken::BadIndexTag { step, root, index, tag } => {
                write!(f, "{step}: indexed root `{root}` -> index {index:?} has wrong tag {}", tag.0)
            }
            CasBroken::DanglingRecord { step, root, key } => {
                write!(f, "{step}: dangling root `{root}` -> missing record {key:?}")
            }
            CasBroken::CorruptPayload { step, root, id } => {
                write!(f, "{step}: root `{root}` record {id} returned corrupt payload bytes")
            }
            CasBroken::YoungRecordPruned { step, id, seg_gen, merge_gen } => {
                write!(f, "{step}: under-budget tier merge at gen {merge_gen} pruned young record {id} from gen {seg_gen} (WINDOW={WINDOW})")
            }
            CasBroken::UnionDroppedIndex { step, root, missing } => {
                write!(f, "{step}: concurrent root_through_union on `{root}` dropped index {missing:?}")
            }
            CasBroken::Store { doing, why } => write!(f, "{doing}: {why}"),
            CasBroken::Stalled { doing, phase } => write!(f, "{doing}: stalled in phase {phase}"),
        }
    }
}

type SimResult<T> = Result<T, Broken<CasBroken>>;

fn broke(fault: CasBroken) -> Broken<CasBroken> {
    Broken::Oracle(fault)
}

/// Drives a single `Plain` store on `sim` until it settles (`ready()` or `broken()`).
fn settle_one(sim: &mut Sim, store: &mut Plain<&Frame>, effects: &mut Vec<Effect>, doing: &'static str) -> SimResult<()> {
    let mut done: Vec<Completion> = Vec::new_in(Global);
    for _ in 0..200_000u32 {
        if !effects.is_empty() {
            sim.submit(effects);
        }
        if let Some(why) = store.broken() {
            return Err(broke(CasBroken::Store { doing, why: why.clone() }));
        }
        if store.ready() && effects.is_empty() && sim.in_flight() == 0 {
            return Ok(());
        }
        let now = sim.now();
        sim.poll(&mut done, Deadline::after(now, Duration::from_secs(3600)));
        let wall = sim.wall_ns();
        for c in done.drain(..) {
            if store.owns(c.tag) {
                store.complete(c, wall, effects);
            }
        }
    }
    Err(broke(CasBroken::Stalled { doing, phase: store.what() }))
}

/// Steps a single `Plain` store for at most `max_completions` completions (stopping early if it
/// becomes ready/broken or reaches `stop_at_lock`, where the next effect is `Effect::Lock`).
fn step_until_before_lock(sim: &mut Sim, store: &mut Plain<&Frame>, effects: &mut Vec<Effect>, doing: &'static str) -> SimResult<bool> {
    let mut done: Vec<Completion> = Vec::new_in(Global);
    for _ in 0..50_000u32 {
        if effects.iter().any(|e| matches!(e, Effect::Lock { .. })) {
            return Ok(true);
        }
        if !effects.is_empty() {
            sim.submit(effects);
        }
        if let Some(why) = store.broken() {
            return Err(broke(CasBroken::Store { doing, why: why.clone() }));
        }
        if store.ready() && effects.is_empty() {
            return Ok(false);
        }
        let now = sim.now();
        sim.poll(&mut done, Deadline::after(now, Duration::from_secs(3600)));
        let wall = sim.wall_ns();
        for c in done.drain(..) {
            if store.owns(c.tag) {
                store.complete(c, wall, effects);
            }
        }
    }
    Err(broke(CasBroken::Stalled { doing, phase: store.what() }))
}

fn open_proc<'f>(sim: &mut Sim, next_id: &mut u64, boot: u64, durable: bool, plant: Plant, root: &'f Frame) -> SimResult<Plain<&'f Frame>> {
    let n = *next_id;
    *next_id += 1;
    let mut store = Plain::planted(cfg(n, boot, durable, root), root, plant);
    let mut effects = Vec::new_in(Global);
    store.open_whole(&mut effects);
    settle_one(sim, &mut store, &mut effects, "open_whole")?;
    store.handed();
    Ok(store)
}

fn commit_proc(sim: &mut Sim, store: &mut Plain<&Frame>, doing: &'static str) -> SimResult<()> {
    let mut effects = Vec::new_in(Global);
    let wall = sim.wall_ns();
    if let Err(why) = store.commit(&[], wall, &mut effects) {
        return Err(broke(CasBroken::Store { doing, why }));
    }
    settle_one(sim, store, &mut effects, doing)?;
    match store.take_committed() {
        Some(Ok(_)) => Ok(()),
        Some(Err(why)) => Err(broke(CasBroken::Store { doing, why })),
        None => Err(broke(CasBroken::Stalled { doing, phase: "no commit outcome" })),
    }
}

fn put_record(store: &mut Plain<&Frame>, id: u32, model: &mut std::collections::BTreeMap<[u8; 32], u32>) -> SimResult<Key> {
    let k = key_of(id);
    model.insert(k.0.0, id);
    if store.get(&k).is_none() {
        if let Err(why) = store.put(k, Namespace::LOCAL, TAG, &payload_of(id)) {
            return Err(broke(CasBroken::Store { doing: "put_record", why: why.into_store(TAG) }));
        }
    }
    Ok(k)
}

/// STRICT INVARIANT ORACLE: opens a fresh `Plain` reader (`Plant::None`) on the active manifest
/// and verifies that EVERY key transitively reachable from EVERY unexpired root (root record,
/// every index record, and every payload key) is readable from an active non-retired segment with
/// exact payload equality against `model` (0 dangling pointers ever).
fn verify_manifest_oracle(
    sim: &mut Sim,
    next_id: &mut u64,
    boot: u64,
    model: &std::collections::BTreeMap<[u8; 32], u32>,
    step: &'static str,
    root: &Frame,
) -> SimResult<()> {
    let reader = open_proc(sim, next_id, boot, false, Plant::None, root)?;
    let now = sim.wall_ns();
    for (name, root_key, exp) in reader.roots_expiring() {
        if exp <= now {
            continue;
        }
        let Some(got_root) = reader.get(&root_key) else {
            return Err(broke(CasBroken::DanglingRoot { step, root: name, key: root_key.0 }));
        };
        match reach_of(got_root.tag) {
            TagReach::Indexes => {
                for idx_chunk in got_root.bytes.chunks_exact(32) {
                    let Some(&raw) = crate::prefix::<32>(idx_chunk) else { continue };
                    let idx_key = Key(ContentId(raw));
                    let Some(got_idx) = reader.get(&idx_key) else {
                        return Err(broke(CasBroken::DanglingIndex { step, root: name, index: idx_key.0 }));
                    };
                    if reach_of(got_idx.tag) != TagReach::IndexKeys {
                        return Err(broke(CasBroken::BadIndexTag { step, root: name, index: idx_key.0, tag: got_idx.tag }));
                    }
                    for rec_chunk in got_idx.bytes.chunks_exact(32) {
                        let Some(&rec_raw) = crate::prefix::<32>(rec_chunk) else { continue };
                        let rec_key = Key(ContentId(rec_raw));
                        let Some(got_rec) = reader.get(&rec_key) else {
                            return Err(broke(CasBroken::DanglingRecord { step, root: name, key: rec_key.0 }));
                        };
                        if let Some(&id) = model.get(&rec_raw) {
                            if got_rec.bytes != payload_of(id).as_slice() {
                                return Err(broke(CasBroken::CorruptPayload { step, root: name, id }));
                            }
                        }
                    }
                }
            }
            TagReach::RootKeys => {
                for rec_chunk in got_root.bytes.chunks_exact(32) {
                    let Some(&rec_raw) = crate::prefix::<32>(rec_chunk) else { continue };
                    let rec_key = Key(ContentId(rec_raw));
                    let Some(got_rec) = reader.get(&rec_key) else {
                        return Err(broke(CasBroken::DanglingRecord { step, root: name, key: rec_key.0 }));
                    };
                    if let Some(&id) = model.get(&rec_raw) {
                        if got_rec.bytes != payload_of(id).as_slice() {
                            return Err(broke(CasBroken::CorruptPayload { step, root: name, id }));
                        }
                    }
                }
            }
            TagReach::Opaque | TagReach::IndexKeys | TagReach::Target => {}
        }
    }
    Ok(())
}

/// Runs the exact forensic `f929ac3c` interleaving (`gen=0x1873 → 0x1874 → 0x1875 → 0x1876 → 0x1877`):
/// - `0x1873`: writer puts `R_8a` + `idx_8a` (`seg-7832e071`) and roots under `tool.tc`
/// - `0x1874`: writer puts `R_ca` + `idx_ca` (`seg-efe44e34`) and updates `tool.tc`
/// - `0x1876` writer opens at `0x1874` (seeing `idx_8a` & `idx_ca` in `prior_roots`)
/// - `0x1875`: stale writer overwrites `tool.tc` dropping `idx_8a` & `idx_ca`
/// - GC opens at `0x1875` and streams `Compact` (pausing right before the flip lock!)
/// - `0x1876`: writer opened at `0x1874` commits `tool.tc` re-referencing `idx_8a` & `idx_ca`
/// - `0x1877`: GC acquires flip lock and finishes `Compact`!
///
/// When `age_past_window` is true, 16+ unrelated commits age `seg-7832e071`/`seg-efe44e34` past
/// `WINDOW` so compaction runs a pruning sweep even with `young` protection active.
fn run_f929ac3c_forensic(
    writer_plant: Plant,
    gc_plant: Plant,
    age_past_window: bool,
    root: &Frame,
) -> SimResult<()> {
    let mut sim = Sim::new(0x1873, Faults::default());
    let mut next_id = 1u64;
    let mut model = std::collections::BTreeMap::new();

    // Base generation: `tool.tc -> [idx_base]`.
    let idx_base = {
        let mut s = open_proc(&mut sim, &mut next_id, 1, false, Plant::None, root)?;
        let k0 = put_record(&mut s, 1, &mut model)?;
        let idx = match s.index(&[k0]) {
            Ok(it) => it,
            Err(why) => return Err(broke(CasBroken::Store { doing: "index base", why })),
        };
        if let Err(why) = s.root_through("tool.tc", &[idx], ROOT_LIFE_NS) {
            return Err(broke(CasBroken::Store { doing: "root base", why }));
        }
        s.release_lease();
        commit_proc(&mut sim, &mut s, "commit base")?;
        idx
    };

    // gen=0x1873: writes `R_8a` + `idx_8a` into `seg-7832e071`.
    let idx_8a = {
        let mut s = open_proc(&mut sim, &mut next_id, 1, false, Plant::None, root)?;
        let k = put_record(&mut s, 0x8a, &mut model)?;
        let idx = match s.index(&[k]) {
            Ok(it) => it,
            Err(why) => return Err(broke(CasBroken::Store { doing: "index 8a", why })),
        };
        if let Err(why) = s.root_through("tool.tc", &[idx_base, idx], ROOT_LIFE_NS) {
            return Err(broke(CasBroken::Store { doing: "root 8a", why }));
        }
        s.release_lease();
        commit_proc(&mut sim, &mut s, "commit 0x1873")?;
        idx
    };

    // gen=0x1874: writes `R_ca` + `idx_ca` into `seg-efe44e34`.
    let idx_ca = {
        let mut s = open_proc(&mut sim, &mut next_id, 1, false, Plant::None, root)?;
        let k = put_record(&mut s, 0xca, &mut model)?;
        let idx = match s.index(&[k]) {
            Ok(it) => it,
            Err(why) => return Err(broke(CasBroken::Store { doing: "index ca", why })),
        };
        if let Err(why) = s.root_through("tool.tc", &[idx_base, idx_8a, idx], ROOT_LIFE_NS) {
            return Err(broke(CasBroken::Store { doing: "root ca", why }));
        }
        s.release_lease();
        commit_proc(&mut sim, &mut s, "commit 0x1874")?;
        idx
    };

    if age_past_window {
        // Age `seg-7832e071` & `seg-efe44e34` past `WINDOW=16` via unrelated checkout commits.
        for g in 0..(must_ok(u32::try_from(WINDOW), "window fits in u32") + 2) {
            let mut s = open_proc(&mut sim, &mut next_id, 1, false, Plant::None, root)?;
            let k = put_record(&mut s, 10_000 + g, &mut model)?;
            if let Err(why) = s.root_for("unrelated.age", &[k], ROOT_LIFE_NS) {
                return Err(broke(CasBroken::Store { doing: "age root", why }));
            }
            s.release_lease();
            commit_proc(&mut sim, &mut s, "age commit")?;
        }
    }

    // Writer P (`gen=0x1876`) opens while `tool.tc` STILL follows `idx_8a` & `idx_ca`.
    let mut writer_1876 = open_proc(&mut sim, &mut next_id, 1, false, writer_plant, root)?;
    let k_new = put_record(&mut writer_1876, 0x1876, &mut model)?;
    let idx_new = match writer_1876.index(&[k_new]) {
        Ok(it) => it,
        Err(why) => return Err(broke(CasBroken::Store { doing: "index 1876", why })),
    };
    if let Err(why) = writer_1876.root_through("tool.tc", &[idx_base, idx_8a, idx_ca, idx_new], ROOT_LIFE_NS) {
        return Err(broke(CasBroken::Store { doing: "root 1876", why }));
    }
    writer_1876.release_lease();

    // gen=0x1875: stale process overwrites `tool.tc -> [idx_base]`, unrooting `idx_8a` & `idx_ca` on disk!
    {
        let mut stale_1875 = open_proc(&mut sim, &mut next_id, 1, false, Plant::None, root)?;
        if let Err(why) = stale_1875.root_through("tool.tc", &[idx_base], ROOT_LIFE_NS) {
            return Err(broke(CasBroken::Store { doing: "stale root 1875", why }));
        }
        stale_1875.release_lease();
        commit_proc(&mut sim, &mut stale_1875, "commit 0x1875")?;
    }

    // Compactor G opens at `gen=0x1875` (`idx_8a` & `idx_ca` appear dead!) and starts `Compact`,
    // streaming outside the flip lock until right before `Effect::Lock`.
    let mut gc_1877 = open_proc(&mut sim, &mut next_id, 1, false, gc_plant, root)?;
    let mut gc_effects = Vec::new_in(Global);
    let _started = gc_1877.compact(&mut gc_effects);
    let _paused_at_lock = step_until_before_lock(&mut sim, &mut gc_1877, &mut gc_effects, "gc 0x1877 pre-lock")?;

    // gen=0x1876: while GC is paused right before the flip lock, Writer P commits `tool.tc`
    // re-attaching `idx_8a` & `idx_ca`!
    commit_proc(&mut sim, &mut writer_1876, "commit 0x1876")?;
    verify_manifest_oracle(&mut sim, &mut next_id, 1, &model, "after gen=0x1876", root)?;

    // gen=0x1877: now GC resumes, acquires the flip lock, and finishes its slice!
    settle_one(&mut sim, &mut gc_1877, &mut gc_effects, "gc 0x1877 finish")?;
    let _ = gc_1877.take_sliced();

    // Oracle check: `tool.tc` MUST have 0 dangling index/record pointers!
    verify_manifest_oracle(&mut sim, &mut next_id, 1, &model, "after gen=0x1877", root)
}

/// Randomized `blaze-sim` DST exercising:
/// 1. Order 1: stale opener commits re-attaching unrooted indexes while GC is mid-stream.
/// 2. Order 2: GC sweeps aged segment after same-name root update BEFORE stale opener flips
///    (catches `CasPlant::StalePriorRootsInReused` independently of Fix 1 & Fix 3!).
/// 3. Clock-boundary fate-group rescue (`foo` + `foo.child` via `share_fate_expiry`) while GC is
///    mid-stream (catches `CasPlant::CompactSkipsRootsCheck` independently of Fix 2 & Fix 3!).
/// 4. Under-budget tier-0 merge of 5 brand-new `< WINDOW` segments (catches
///    `CasPlant::ReachedIgnoresYoung` independently of Fix 1 & Fix 2!).
/// 5. Concurrent `root_through_union` across stale openers (verifies 0 dropped indexes!).
/// 6. Power cuts (`sim.crash()`) & process deaths (`sim.processes_died()`), with strict oracle
///    verification after EVERY step.
fn history(tape: &Tape, cas_plant: CasPlant) -> SimResult<()> {
    let root = test_root();
    let sim_seed = tape.next_u64("sim seed");
    let durable = tape.coin("durable commits");
    let mut sim = Sim::new(sim_seed, Faults::default());
    let mut boot = 1u64;
    let mut next_id = 1u64;
    let mut next_rec = 100u32;
    let mut model = std::collections::BTreeMap::new();
    let plant = cas_plant.to_store_plant();

    // Seed initial `tool.0 -> [idx_base]`.
    let idx_base = {
        let mut s = open_proc(&mut sim, &mut next_id, boot, durable, Plant::None, &root)?;
        let k = put_record(&mut s, 1, &mut model)?;
        let idx = match s.index(&[k]) {
            Ok(it) => it,
            Err(why) => return Err(broke(CasBroken::Store { doing: "seed index", why })),
        };
        if let Err(why) = s.root_through("tool.0", &[idx], ROOT_LIFE_NS) {
            return Err(broke(CasBroken::Store { doing: "seed root", why }));
        }
        s.release_lease();
        commit_proc(&mut sim, &mut s, "seed commit")?;
        idx
    };

    let mut current_tool_indexes: std::vec::Vec<Key> = std::vec![idx_base];
    let ops = tape.int_in(4..=10, "step count");

    for _ in 0..ops {
        let op = tape.below(6, "op kind");
        match op {
            // Op 0: Order 1 — stale opener commits re-referencing unrooted index while GC is
            // streaming outside the flip lock!
            0 => {
                let rec_id = next_rec;
                next_rec += 1;
                let idx_a = {
                    let mut s = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                    let k = put_record(&mut s, rec_id, &mut model)?;
                    let idx = match s.index(&[k]) {
                        Ok(it) => it,
                        Err(why) => return Err(broke(CasBroken::Store { doing: "op0 index", why })),
                    };
                    let mut all = current_tool_indexes.clone();
                    all.push(idx);
                    if let Err(why) = s.root_through("tool.0", &all, ROOT_LIFE_NS) {
                        return Err(broke(CasBroken::Store { doing: "op0 root", why }));
                    }
                    s.release_lease();
                    commit_proc(&mut sim, &mut s, "op0 commit idx_a")?;
                    idx
                };
                let mut stale_p = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                let rec_b = next_rec;
                next_rec += 1;
                let k_b = put_record(&mut stale_p, rec_b, &mut model)?;
                let idx_b = match stale_p.index(&[k_b]) {
                    Ok(it) => it,
                    Err(why) => return Err(broke(CasBroken::Store { doing: "op0 index b", why })),
                };
                let mut reattach = current_tool_indexes.clone();
                reattach.push(idx_a);
                reattach.push(idx_b);
                if let Err(why) = stale_p.root_through("tool.0", &reattach, ROOT_LIFE_NS) {
                    return Err(broke(CasBroken::Store { doing: "op0 reattach", why }));
                }
                stale_p.release_lease();

                // Concurrent writer drops `idx_a` from `tool.0`.
                {
                    let mut drop_q = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                    if let Err(why) = drop_q.root_through("tool.0", &current_tool_indexes, ROOT_LIFE_NS) {
                        return Err(broke(CasBroken::Store { doing: "op0 drop", why }));
                    }
                    drop_q.release_lease();
                    commit_proc(&mut sim, &mut drop_q, "op0 commit drop")?;
                }

                // GC opens while `idx_a` is unrooted, streams outside the lock.
                let mut gc = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                let mut gc_fx = Vec::new_in(Global);
                let _ = gc.compact(&mut gc_fx);
                let _ = step_until_before_lock(&mut sim, &mut gc, &mut gc_fx, "op0 gc pre-lock")?;

                // Stale opener commits re-attaching `idx_a`, then GC finishes its flip.
                commit_proc(&mut sim, &mut stale_p, "op0 stale commit")?;
                settle_one(&mut sim, &mut gc, &mut gc_fx, "op0 gc finish")?;
                let _ = gc.take_sliced();

                current_tool_indexes = reattach;
                tape.reached("order1_reattach_before_compact");
                verify_manifest_oracle(&mut sim, &mut next_id, boot, &model, "op0 order1", &root)?;
            }

            // Op 1: Order 2 — same-name root update drops `idx_a` in an AGED segment, GC sweeps
            // that segment BEFORE stale opener commits `tool.0` re-attaching `idx_a`!
            // Independently catches `CasPlant::StalePriorRootsInReused` (even with Fix 1 & Fix 3 on).
            1 => {
                let rec_id = next_rec;
                next_rec += 1;
                let idx_a = {
                    let mut s = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                    let k = put_record(&mut s, rec_id, &mut model)?;
                    let idx = match s.index(&[k]) {
                        Ok(it) => it,
                        Err(why) => return Err(broke(CasBroken::Store { doing: "op1 index", why })),
                    };
                    let mut all = current_tool_indexes.clone();
                    all.push(idx);
                    if let Err(why) = s.root_through("tool.0", &all, ROOT_LIFE_NS) {
                        return Err(broke(CasBroken::Store { doing: "op1 root", why }));
                    }
                    s.release_lease();
                    commit_proc(&mut sim, &mut s, "op1 commit idx_a")?;
                    idx
                };
                // Stale writer P opens while `tool.0` still includes `idx_a`.
                let mut stale_p = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                let rec_b = next_rec;
                next_rec += 1;
                let k_b = put_record(&mut stale_p, rec_b, &mut model)?;
                let idx_b = match stale_p.index(&[k_b]) {
                    Ok(it) => it,
                    Err(why) => return Err(broke(CasBroken::Store { doing: "op1 index b", why })),
                };
                let mut reattach = current_tool_indexes.clone();
                reattach.push(idx_a);
                reattach.push(idx_b);
                if let Err(why) = stale_p.root_through("tool.0", &reattach, ROOT_LIFE_NS) {
                    return Err(broke(CasBroken::Store { doing: "op1 reattach", why }));
                }
                stale_p.release_lease();

                // Q updates SAME root name `tool.0` dropping `idx_a`.
                {
                    let mut drop_q = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                    if let Err(why) = drop_q.root_through("tool.0", &current_tool_indexes, ROOT_LIFE_NS) {
                        return Err(broke(CasBroken::Store { doing: "op1 drop", why }));
                    }
                    drop_q.release_lease();
                    commit_proc(&mut sim, &mut drop_q, "op1 commit drop")?;
                }

                // GC sweeps the now-unrooted segment holding `idx_a` BEFORE stale_p commits!
                {
                    let mut gc = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                    for _ in 0..6u32 {
                        let mut gc_fx = Vec::new_in(Global);
                        if !gc.compact(&mut gc_fx) {
                            break;
                        }
                        settle_one(&mut sim, &mut gc, &mut gc_fx, "op1 gc sweep")?;
                        let Some(sliced) = gc.take_sliced() else { break };
                        if !sliced.more || (sliced.segments == 0 && sliced.removed == 0) {
                            break;
                        }
                    }
                }

                // Now stale_p commits: Fix 2 MUST detect `tool.0`'s key changed on disk and carry
                // `idx_a` + `rec_id` forward from stale_p's valid mapping!
                commit_proc(&mut sim, &mut stale_p, "op1 stale commit after sweep")?;
                current_tool_indexes = reattach;
                tape.reached("order2_compact_before_stale_commit");
                verify_manifest_oracle(&mut sim, &mut next_id, boot, &model, "op1 order2", &root)?;
            }

            // Op 2: Clock-boundary fate-group rescue while GC is streaming `Compact`!
            // `fate.head` expires at `T`; GC starts at `T` (judging `fate.head` expired and dropping
            // its record); while GC is paused before `Effect::Lock`, writer commits `fate.head.sub`,
            // rescuing `fate.head` via `share_fate_expiry` without bumping `seg.touched`!
            // Independently catches `CasPlant::CompactSkipsRootsCheck` (even with Fix 2 & Fix 3 on).
            2 => {
                let rec_head = next_rec;
                next_rec += 1;
                let rec_sub = next_rec;
                next_rec += 1;
                let short_life = 2 * 60 * 1_000_000_000u64; // 2 min
                {
                    let mut s = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                    let kh = put_record(&mut s, rec_head, &mut model)?;
                    if let Err(why) = s.root_for("fate.head", &[kh], short_life) {
                        return Err(broke(CasBroken::Store { doing: "op2 root head", why }));
                    }
                    s.release_lease();
                    commit_proc(&mut sim, &mut s, "op2 commit head")?;
                }
                // Advance clock right to `fate.head`'s expiry (`expires_ns <= now_ns`).
                sim.advance(Duration::from_nanos(short_life));

                // GC opens at `now == expires_ns`: `fate.head` is expired -> GC plans sparse sweep
                // dropping `rec_head`! Pause GC right before `Effect::Lock`.
                let mut gc = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                let mut gc_fx = Vec::new_in(Global);
                let _ = gc.compact(&mut gc_fx);
                let _ = step_until_before_lock(&mut sim, &mut gc, &mut gc_fx, "op2 gc pre-lock")?;

                // While GC is streaming, writer commits `fate.head.sub` with `ROOT_LIFE_NS`:
                // `share_fate_expiry` extends `fate.head`'s expiry without touching `rec_head`'s segment!
                {
                    let mut w = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                    let ks = put_record(&mut w, rec_sub, &mut model)?;
                    if let Err(why) = w.root_for("fate.head.sub", &[ks], ROOT_LIFE_NS) {
                        return Err(broke(CasBroken::Store { doing: "op2 root sub", why }));
                    }
                    w.release_lease();
                    commit_proc(&mut sim, &mut w, "op2 commit sub")?;
                }

                // Now GC finishes its flip: Fix 1 (`roots_conflict`) MUST abort GC cleanly!
                settle_one(&mut sim, &mut gc, &mut gc_fx, "op2 gc finish")?;
                let _ = gc.take_sliced();

                tape.reached("fate_rescue_during_compact");
                verify_manifest_oracle(&mut sim, &mut next_id, boot, &model, "op2 fate rescue", &root)?;
            }

            // Op 3: Under-budget tier-0 merge of `K + 1` brand-new `< WINDOW` segments!
            // Independently catches `CasPlant::ReachedIgnoresYoung` (even with Fix 1 & Fix 2 on).
            3 => {
                let mut young_recs: std::vec::Vec<(u32, u64)> = std::vec::Vec::new();
                for _ in 0..=(blaze_int::Cast::<usize, u32>::narrow_or_stop(TIER_SEGMENTS_MOST)) {
                    let id = next_rec;
                    next_rec += 1;
                    let mut s = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                    let _ = put_record(&mut s, id, &mut model)?;
                    s.release_lease();
                    commit_proc(&mut sim, &mut s, "op3 young commit")?;
                    young_recs.push((id, s.generation()));
                }
                let mut gc = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                let merge_gen = gc.generation();
                let mut gc_fx = Vec::new_in(Global);
                if gc.compact(&mut gc_fx) {
                    settle_one(&mut sim, &mut gc, &mut gc_fx, "op3 young tier merge")?;
                    if gc.take_sliced().is_some_and(|sliced| sliced.merged && !sliced.aborted) {
                        tape.reached("young_tier_merge");
                        let reader = open_proc(&mut sim, &mut next_id, boot, false, Plant::None, &root)?;
                        for &(id, seg_gen) in &young_recs {
                            if seg_gen.saturating_add(WINDOW) > merge_gen {
                                if reader.get(&key_of(id)).is_none() {
                                    return Err(broke(CasBroken::YoungRecordPruned {
                                        step: "op3 young tier merge",
                                        id,
                                        seg_gen,
                                        merge_gen,
                                    }));
                                }
                            }
                        }
                    }
                }
                verify_manifest_oracle(&mut sim, &mut next_id, boot, &model, "op3 after young merge", &root)?;
            }

            // Op 4: Concurrent `root_through_union` from two stale openers on `tool.0`:
            // neither writer's added index may be silently dropped!
            4 => {
                let mut w1 = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                let mut w2 = open_proc(&mut sim, &mut next_id, boot, durable, plant, &root)?;
                let base1 = w1.root_named("tool.0");
                let base2 = w2.root_named("tool.0");

                let r1 = next_rec;
                next_rec += 1;
                let k1 = put_record(&mut w1, r1, &mut model)?;
                let idx1 = match w1.index(&[k1]) {
                    Ok(it) => it,
                    Err(why) => return Err(broke(CasBroken::Store { doing: "op4 idx1", why })),
                };
                let mut u1 = current_tool_indexes.clone();
                u1.push(idx1);
                if let Err(why) = w1.root_through_union(
                    "tool.0",
                    IndexedRootUnion { indexes: &u1, added: &[idx1], expected_base: base1 },
                    ROOT_LIFE_NS,
                ) {
                    return Err(broke(CasBroken::Store { doing: "op4 union1", why }));
                }
                w1.release_lease();

                let r2 = next_rec;
                next_rec += 1;
                let k2 = put_record(&mut w2, r2, &mut model)?;
                let idx2 = match w2.index(&[k2]) {
                    Ok(it) => it,
                    Err(why) => return Err(broke(CasBroken::Store { doing: "op4 idx2", why })),
                };
                let mut u2 = current_tool_indexes.clone();
                u2.push(idx2);
                if let Err(why) = w2.root_through_union(
                    "tool.0",
                    IndexedRootUnion { indexes: &u2, added: &[idx2], expected_base: base2 },
                    ROOT_LIFE_NS,
                ) {
                    return Err(broke(CasBroken::Store { doing: "op4 union2", why }));
                }
                w2.release_lease();

                commit_proc(&mut sim, &mut w1, "op4 commit w1")?;
                commit_proc(&mut sim, &mut w2, "op4 commit w2 (union retry)")?;

                // Verify BOTH `idx1` AND `idx2` are listed by `tool.0` on disk!
                let reader = open_proc(&mut sim, &mut next_id, boot, false, Plant::None, &root)?;
                let Some(root_key) = reader.root_named("tool.0") else {
                    return Err(broke(CasBroken::DanglingRoot { step: "op4 verify", root: "tool.0".to_owned(), key: ContentId([0; 32]) }));
                };
                let Some(got) = reader.get(&root_key) else {
                    return Err(broke(CasBroken::DanglingRoot { step: "op4 verify", root: "tool.0".to_owned(), key: root_key.0 }));
                };
                let mut on_disk: std::vec::Vec<Key> = std::vec::Vec::new();
                for chunk in got.bytes.chunks_exact(32) {
                    if let Some(&raw) = crate::prefix::<32>(chunk) {
                        on_disk.push(Key(ContentId(raw)));
                    }
                }
                for want in [idx1, idx2] {
                    if !on_disk.contains(&want) {
                        return Err(broke(CasBroken::UnionDroppedIndex { step: "op4 verify", root: "tool.0".to_owned(), missing: want.0 }));
                    }
                }
                current_tool_indexes = on_disk;
                tape.reached("union_root_concurrent");
                verify_manifest_oracle(&mut sim, &mut next_id, boot, &model, "op4 union", &root)?;
            }

            // Op 5: Crash (power cut on durable / process death on non-durable) + recovery!
            5.. => {
                if durable {
                    sim.crash();
                    boot += 1;
                } else {
                    sim.processes_died();
                }
                sim.advance(MINUTE);
                tape.reached("crash_recovered");
                // Sync `current_tool_indexes` from the recovered manifest before checking oracle.
                let reader = open_proc(&mut sim, &mut next_id, boot, false, Plant::None, &root)?;
                if let Some(got) = reader.root_named("tool.0").and_then(|rk| reader.get(&rk)) {
                    current_tool_indexes.clear();
                    for chunk in got.bytes.chunks_exact(32) {
                        if let Some(&raw) = crate::prefix::<32>(chunk) {
                            current_tool_indexes.push(Key(ContentId(raw)));
                        }
                    }
                }
                verify_manifest_oracle(&mut sim, &mut next_id, boot, &model, "op5 crash recovery", &root)?;
            }
        }
    }
    Ok(())
}

/// Deterministic forensic reproduction of `f929ac3c` (`gen=0x1873 → 0x1874 → 0x1875 → 0x1876 → 0x1877`):
/// verifies both unaged (`< WINDOW`) and aged (`>= WINDOW`) runs pass with 0 dangling pointers,
/// and proves the pre-fix bugs reproduce the exact `DanglingIndex` corruption (`8a2fee90`/`cab1419c`).
#[test]
fn f929ac3c_forensic_interleaving_never_dangles() {
    let root = test_root();
    // Fixed store: 0 dangling pointers on both brand-new (< WINDOW) and aged (>= WINDOW) segments.
    if let Err(why) = run_f929ac3c_forensic(Plant::None, Plant::None, false, &root) {
        panic!("f929ac3c unaged forensic run failed: {why}");
    }
    if let Err(why) = run_f929ac3c_forensic(Plant::None, Plant::None, true, &root) {
        panic!("f929ac3c aged forensic run failed: {why}");
    }
    // Control (rule 23): pre-fix writer (`StalePriorRootsInReused`) + pre-fix compactor
    // (`CompactSkipsRootsCheck`) on aged segments reproduces the EXACT `f929ac3c` dangling index!
    let control = run_f929ac3c_forensic(Plant::StalePriorRootsInReused, Plant::CompactSkipsRootsCheck, true, &root);
    match control {
        Err(Broken::Oracle(
            CasBroken::DanglingIndex { .. } | CasBroken::Store { why: StoreError::IndexGone { .. }, .. },
        )) => {}
        other => panic!("f929ac3c control must reproduce DanglingIndex / IndexGone, got: {other:?}"),
    }
}

/// The invariant: under concurrent multi-writer indexed-root updates, stale openers, concurrent
/// compaction slices, clock-boundary fate rescues, brand-new tier-0 merges, monotonic root
/// unions, and crashes, EVERY key transitively reachable from EVERY unexpired root in the active
/// manifest reads back byte-for-byte intact from an active non-retired segment (0 dangling
/// pointers ever), brand-new `< WINDOW` segments are never pruned by under-budget tier merges,
/// and concurrent `root_through_union` writers never silently drop each other's indexes.
#[test]
fn concurrent_writers_compaction_and_crashes_keep_every_rooted_record() {
    blaze_sim::check(SimConfig::cases(256).must_reach(REACH), |tape| history(tape, CasPlant::None));
}

/// Controls (rules 23, 43, 53): proves the `blaze-sim` DST oracle catches ALL three planted bugs
/// independently: (a) `CompactSkipsRootsCheck`, (b) `StalePriorRootsInReused`, and
/// (c) `ReachedIgnoresYoung`.
#[test]
fn the_oracle_catches_every_concurrent_compact_plant() {
    blaze_sim::controls(SimConfig::cases(256), history);
}
