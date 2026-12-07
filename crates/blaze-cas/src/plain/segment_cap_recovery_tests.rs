//! Rule-43 deterministic simulation tests and planted-bug controls for two interlocking
//! storage resilience fixes (`f6s3` segment-cap rotation & missing-index recovery):
//!
//! 1. **Seamless multi-segment rotation at the segment cap** (`lay_out_plan_par`, `lay_out_par`,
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
    kind::{Namespace, Tag, TagReach, reach_of},
    store::{HEADER, RowRefused, StoreError},
};
use blaze_mem::Frame;
use blaze_sim::{Broken, Config as SimConfig, Tape};

use super::{
    core::{
        Batch, INDEX_CHUNK, Liveness, LockStep, MERGE_BUFFER, Plain, PlainConfig, Plant,
        ROOT_LIFE_NS, TAGS, TierPlant, Tiers,
    },
    test_root,
};
use crate::Key;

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
        out.push(((id as usize).wrapping_mul(37).wrapping_add(i).wrapping_mul(13) ^ 0xa5) as u8);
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
        machine: Vec::new_in(root),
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
    Stuck(&'static str),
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
            RecoveryBroken::Stuck(what) => write!(f, "stuck: {what}"),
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

fn settle<E, A: core::alloc::Allocator + Clone>(
    sim: &mut Sim,
    store: &mut Plain<A>,
    effects: &mut Vec<Effect>,
    doing: &'static str,
    map_err: impl Fn(&'static str, StoreError) -> Broken<E>,
    stuck: impl Fn(&'static str) -> Broken<E>,
) -> Result<(), Broken<E>> {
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
            store.complete(completion, wall, effects);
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
        let disk_len = sim.contents(&seg_file(d, seg.id)).len() as u64;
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

    // 1. Oversized streamed commit (`lay_out_plan_par`): ~160 KiB under a 64 KiB cap -> rotates
    //    into >= 3 segments atomically in one generation.
    let mut expected_streamed: std::vec::Vec<(u32, std::vec::Vec<u8>)> = std::vec::Vec::new();
    {
        let mut s = open_capped(&mut sim, d, &mut next_id, boot, durable, plant, true, &root)?;
        let count = tape.int_in(18..=24u32, "streamed records");
        let mut keys = Vec::new_in(Global);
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

    // 2. Oversized non-streamed batch commit (`lay_out_par`): ~144 KiB via external Batch ->
    //    rotates into >= 2 segments atomically.
    let mut expected_laid: std::vec::Vec<(u32, std::vec::Vec<u8>)> = std::vec::Vec::new();
    {
        let mut s = open_capped(&mut sim, d, &mut next_id, boot, durable, plant, false, &root)?;
        let mut batch = Batch::new(Namespace::LOCAL);
        let count = tape.int_in(16..=20u32, "laid records");
        let mut keys = Vec::new_in(Global);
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
    {
        let mut s = open_capped(&mut sim, d, &mut next_id, boot, durable, Plant::None, true, &root)?;
        let mut keys = Vec::new_in(Global);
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
        let big_v = payload_of(9999, (CAP as usize) + 64);
        s.put(big_k, Namespace::LOCAL, TAG, &big_v)
            .map_err(|why| Broken::Oracle(CapBroken::Store { doing: "put single too big", why: why.into_store(TAG) }))?;
        let mut fx = Vec::new_in(Global);
        let wall = sim.wall_ns();
        match s.commit(&[], wall, &mut fx) {
            Err(StoreError::Shape { why: RowRefused::TooLong { .. }, .. }) => {
                tape.reached("single_record_refused");
            }
            _ => return Err(Broken::Oracle(CapBroken::ExpectedRefusal { step: "single oversized record" })),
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
            if plan.lru_evict_roots < 2 {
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
                _ => return Err(Broken::Oracle(RecoveryBroken::ExpectedIndexGone { step: "new broken root" })),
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
