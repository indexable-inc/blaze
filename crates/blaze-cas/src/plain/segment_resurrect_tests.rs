//! Rule-43 deterministic simulation tests and planted-bug controls for two interlocking
//! storage durability & concurrency bugs (`f6s3`: `segment ... is 0 bytes, and generation ...
//! names 21707648: changed outside blaze`):
//!
//! 1. **`already_named` TOCTOU resurrection** (`start_write_par` + `named_copy` + `build`):
//!    when a stale process opens while `seg-X` is live (`self.by_id.contains_key(&X)`), another
//!    process compacts/retires/unlinks `seg-X` past `GRACE_NS`, and the stale process later
//!    commits or compacts a deterministic batch hashing to `seg-X` (with `now_ns - started_ns == 0`),
//!    the store MUST NEVER resurrect `seg-X` into `m.segments` without its bytes on disk — it
//!    materializes `seg-X` from its open mapping (or renames its staged copy) via temp+rename
//!    before flipping.
//! 2. **Atomic temp+rename for large segment writes** (`start_write_par` `> SMALL_SEGMENT_COALESCE_BYTES`):
//!    multi-piece segment writes MUST stage into a unique temporary file (`seg-<temp>`), barrier
//!    `temp` when durable, and atomically `RenameUnsynced` to canonical `seg-<id>` only once
//!    every piece completes — so a crash/SIGKILL at any step NEVER leaves a 0-byte, partial, or
//!    torn file at canonical `seg-<id>`.

use core::{fmt, time::Duration};
use std::alloc::Global;

use blaze_core::{
    Completion, Driver, Effect, FileName,
    sim::{Faults, Sim},
    wait::Deadline,
};
use blaze_ids::ContentId;
use blaze_keyed::{
    exec::RecordRef,
    kind::{Namespace, ReservedTag, Tag},
    store::StoreError,
};
use blaze_mem::Frame;
use blaze_sim::{Broken, Config as SimConfig, Tape};

use super::{
    core::{
        Batch, GRACE_NS, INDEX_CHUNK, Liveness, LockStep, MERGE_BUFFER, Plain, PlainConfig, Plant,
        ROOT_LIFE_NS, SMALL_SEGMENT_COALESCE_BYTES, TAGS, TIER_SEGMENTS_MOST, TierPlant, Tiers,
        WINDOW,
    },
    format,
    test_root,
};
use crate::Key;

const TAG: Tag = Tag(1);
const RESURRECT_REACH: &[&str] = &[
    "carry_already_named_unlinked",
    "carry_large_materialized",
    "pointer_already_named_unlinked",
    "named_copy_already_named_unlinked",
];
const LARGE_WRITE_REACH: &[&str] = &[
    "large_crash_before_rename",
    "large_crash_after_rename",
    "large_real_over_2mib",
    "large_sync_failed",
];
const REMAT_REACH: &[&str] = &[
    "remat_sync_failed",
    "remat_crash_before_rename",
    "remat_crash_after_rename",
    "remat_durable_power_cut",
    "unsynced_named_copy_power_cut",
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

fn key_of(id: u32) -> Key {
    Key(ContentId::of("cas segment resurrect dst key", &id.to_le_bytes()))
}

fn payload_of(id: u32, len: usize) -> std::vec::Vec<u8> {
    let mut out = std::vec::Vec::with_capacity(len);
    for i in 0..len {
        out.push(((id as usize).wrapping_mul(41).wrapping_add(i).wrapping_mul(17) ^ 0x5a) as u8);
    }
    out
}

fn cfg<'f>(d: &str, n: u64, boot: u64, durable: bool, liveness: Liveness, root: &'f Frame) -> PlainConfig<&'f Frame> {
    let mut writes = Vec::new_in(root);
    writes.push(Namespace::LOCAL);
    let mut reads = Vec::new_in(root);
    reads.push(Namespace::LOCAL);
    PlainConfig {
        dir: dir(d),
        tags: (n + 1) * TAGS,
        cap_bytes: u64::MAX,
        boot,
        nonce: 42_000 + n,
        durable,
        machine: PlainConfig::empty_machine(root),
        writes,
        reads,
        liveness,
        lock_step: LockStep::Backoff,
    }
}

blaze_sim::plants! {
    /// Planted-bug control for `already_named` TOCTOU resurrection.
    enum ResurrectPlant breaks ResurrectBroken {
        None,
        /// Restores pre-fix blind push of `already_named` segments in `build` & `named_copy`.
        AlreadyNamedResurrects => ResurrectBroken::ReaderOpenFailed { .. }
            | ResurrectBroken::MissingRecord { .. }
            | ResurrectBroken::CorruptRecord { .. }
            | ResurrectBroken::MissingSegmentOnDisk { .. },
    }
}

#[derive(Debug)]
enum ResurrectBroken {
    ReaderOpenFailed { step: &'static str, why: StoreError },
    MissingSegmentOnDisk { step: &'static str, id: u64 },
    MissingRecord { step: &'static str, key: ContentId },
    CorruptRecord { step: &'static str, key: ContentId },
    Store { doing: &'static str, why: StoreError },
    Stalled { doing: &'static str, phase: &'static str },
}

impl fmt::Display for ResurrectBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ResurrectBroken::ReaderOpenFailed { step, why } => write!(f, "{step}: fresh reader open failed: {why}"),
            ResurrectBroken::MissingSegmentOnDisk { step, id } => write!(f, "{step}: manifest names seg-{id:016x} missing on disk"),
            ResurrectBroken::MissingRecord { step, key } => write!(f, "{step}: committed record {key:?} missing from reader"),
            ResurrectBroken::CorruptRecord { step, key } => write!(f, "{step}: committed record {key:?} bytes disagreed"),
            ResurrectBroken::Store { doing, why } => write!(f, "{doing}: {why}"),
            ResurrectBroken::Stalled { doing, phase } => write!(f, "{doing}: stalled in phase {phase}"),
        }
    }
}

type ResurrectResult<T> = Result<T, Broken<ResurrectBroken>>;

fn broke_r(fault: ResurrectBroken) -> Broken<ResurrectBroken> {
    Broken::Oracle(fault)
}

fn settle_r(sim: &mut Sim, store: &mut Plain<&Frame>, effects: &mut Vec<Effect>, doing: &'static str) -> ResurrectResult<()> {
    let mut done: Vec<Completion> = Vec::new_in(Global);
    for _ in 0..200_000u32 {
        if !effects.is_empty() {
            sim.submit(effects);
        }
        if let Some(why) = store.broken() {
            return Err(broke_r(ResurrectBroken::Store { doing, why: why.clone() }));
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
    Err(broke_r(ResurrectBroken::Stalled { doing, phase: store.what() }))
}

fn open_r<'f>(
    sim: &mut Sim,
    d: &str,
    next_id: &mut u64,
    boot: u64,
    durable: bool,
    liveness: Liveness,
    plant: Plant,
    root: &'f Frame,
) -> ResurrectResult<Plain<&'f Frame>> {
    let n = *next_id;
    *next_id += 1;
    let mut store = Plain::planted(cfg(d, n, boot, durable, liveness, root), root, plant);
    let mut effects = Vec::new_in(Global);
    store.open_whole(&mut effects);
    settle_r(sim, &mut store, &mut effects, "open_whole")?;
    store.handed();
    Ok(store)
}

fn commit_batch_r(sim: &mut Sim, store: &mut Plain<&Frame>, batches: &[&Batch], doing: &'static str) -> ResurrectResult<Option<u64>> {
    let mut effects = Vec::new_in(Global);
    let wall = sim.wall_ns();
    if let Err(why) = store.commit(batches, wall, &mut effects) {
        return Err(broke_r(ResurrectBroken::Store { doing, why }));
    }
    settle_r(sim, store, &mut effects, doing)?;
    match store.take_committed() {
        Some(Ok(c)) => Ok(c.segments.first().copied()),
        Some(Err(why)) => Err(broke_r(ResurrectBroken::Store { doing, why })),
        None => Err(broke_r(ResurrectBroken::Stalled { doing, phase: "no commit outcome" })),
    }
}

fn commit_r(sim: &mut Sim, store: &mut Plain<&Frame>, doing: &'static str) -> ResurrectResult<Option<u64>> {
    commit_batch_r(sim, store, &[], doing)
}

fn compact_all_r(sim: &mut Sim, d: &str, next_id: &mut u64, boot: u64, durable: bool, liveness: Liveness, root: &Frame) -> ResurrectResult<()> {
    let mut gc = open_r(sim, d, next_id, boot, durable, liveness, Plant::None, root)?;
    for _ in 0..8u32 {
        let mut effects = Vec::new_in(Global);
        gc.set_external_reader_since(None, sim.wall_ns());
        if !gc.compact(&mut effects) {
            break;
        }
        settle_r(sim, &mut gc, &mut effects, "compact")?;
        let Some(sliced) = gc.take_sliced() else { break };
        if !sliced.more && sliced.removed == 0 && sliced.segments == 0 {
            break;
        }
    }
    Ok(())
}

/// Strict reader oracle: opens a fresh `Plain` reader (`Plant::None`, same boot so any missing or
/// 0-byte segment fails loudly with `changed outside blaze` instead of silently dropping!), checks
/// every local row exists on disk at its exact manifest length with valid BLAKE3 digest, and reads
/// every expected `(key, bytes)` pair intact.
fn verify_reader_oracle(
    sim: &mut Sim,
    d: &str,
    next_id: &mut u64,
    boot: u64,
    liveness: Liveness,
    expected: &[(Key, std::vec::Vec<u8>)],
    is_pointer: bool,
    step: &'static str,
    root: &Frame,
) -> ResurrectResult<()> {
    let n = *next_id;
    *next_id += 1;
    let mut reader = Plain::new(cfg(d, n, boot, false, liveness, root), root);
    let mut effects = Vec::new_in(Global);
    reader.open_whole(&mut effects);
    if let Err(Broken::Oracle(ResurrectBroken::Store { why, .. })) = settle_r(sim, &mut reader, &mut effects, step) {
        return Err(broke_r(ResurrectBroken::ReaderOpenFailed { step, why }));
    }
    for row in reader.named_rows() {
        if !row.local {
            continue;
        }
        let path = seg_file(d, row.id);
        if !sim.exists(&path) {
            return Err(broke_r(ResurrectBroken::MissingSegmentOnDisk { step, id: row.id }));
        }
        let bytes = sim.contents(&path);
        if bytes.len() as u64 != row.file_len() || format::check_segment(&bytes).is_err() {
            return Err(broke_r(ResurrectBroken::MissingSegmentOnDisk { step, id: row.id }));
        }
    }
    for (k, want) in expected {
        let got_bytes: Option<&[u8]> = if is_pointer {
            let wall = sim.wall_ns();
            let mut fx = Vec::new_in(Global);
            match reader.find_newest(Namespace::LOCAL, k, wall, &mut fx) {
                Ok(super::Probe::Hit(found)) => Some(reader.got(found).bytes),
                Ok(super::Probe::Absent) => None,
                Ok(super::Probe::Map) => return Err(broke_r(ResurrectBroken::Stalled { doing: step, phase: "eager find_newest needed map" })),
                Err(why) => return Err(broke_r(ResurrectBroken::Store { doing: step, why })),
            }
        } else {
            reader.get(k).map(|g| g.bytes)
        };
        let Some(got) = got_bytes else {
            return Err(broke_r(ResurrectBroken::MissingRecord { step, key: k.0 }));
        };
        if got != want.as_slice() {
            return Err(broke_r(ResurrectBroken::CorruptRecord { step, key: k.0 }));
        }
    }
    Ok(())
}

/// Runs one `blaze_sim::check` case exercising all three `already_named` resurrection vectors:
/// 0: `carry()` re-laying out the exact same records as an unlinked segment (exact `f6s3` bug,
///    both small coalesced and large multi-piece `MapCopyStream` materialization);
/// 1: `Pointer` commit re-setting a pointer to a value held by an unlinked segment (`start_write_par`);
/// 2: `named_copy` compaction producing bytes matching a concurrently unlinked segment in `self.by_id`.
fn resurrect_history(tape: &Tape, rplant: ResurrectPlant) -> ResurrectResult<()> {
    let root = test_root();
    let seed = tape.next_u64("sim seed");
    let durable = tape.coin("durable");
    let stream_commits = tape.coin("stream commits");
    let mode = tape.below(3, "resurrect vector");
    let large_seg = tape.coin("large multi-piece segment");
    let plant = match rplant {
        ResurrectPlant::None => Plant::None,
        ResurrectPlant::AlreadyNamedResurrects => Plant::AlreadyNamedResurrects,
    };
    let d = "plain-resurrect";
    let mut sim = Sim::new(seed, Faults::default());
    let mut next_id = 1u64;
    let boot = 1u64;

    match mode {
        // Vector 0: Exact `f6s3` `carry()` resurrection!
        // Process A opens while `seg-X` is live (`A.by_id` has `X`), stages root `"r.a"`
        // referencing `seg-X`'s records; Process B unroots `seg-X`, sweeps & retires `seg-X`,
        // advances clock past `GRACE_NS`, unlinks `seg-X`; Process A commits with `elapsed == 0`.
        // `carry()` lays out the exact records of `seg-X` -> hits `already_named` in `start_write_par`!
        0 => {
            let liveness = Liveness::Reached;
            let k1 = key_of(1);
            let k2 = key_of(2);
            let pay_len = if large_seg { 9_000 } else { 256 };
            let p1 = payload_of(1, pay_len);
            let p2 = payload_of(2, pay_len);

            // Commit `seg-X` containing `(k1, k2)` rooted under `"r.x"`.
            let seg_x_id = {
                let mut w = open_r(&mut sim, d, &mut next_id, boot, durable, liveness, Plant::None, &root)?;
                w.put(k1, Namespace::LOCAL, TAG, &p1).map_err(|e| broke_r(ResurrectBroken::Store { doing: "put k1", why: e.into_store(TAG) }))?;
                w.put(k2, Namespace::LOCAL, TAG, &p2).map_err(|e| broke_r(ResurrectBroken::Store { doing: "put k2", why: e.into_store(TAG) }))?;
                w.release_lease();
                let c = commit_r(&mut sim, &mut w, "commit seg-X")?;
                let seg_id = c.expect("seg-X committed");
                let mut w2 = open_r(&mut sim, d, &mut next_id, boot, durable, liveness, Plant::None, &root)?;
                w2.root_for("r.x", &[k1, k2], ROOT_LIFE_NS).map_err(|why| broke_r(ResurrectBroken::Store { doing: "root r.x", why }))?;
                w2.release_lease();
                commit_r(&mut sim, &mut w2, "commit root r.x")?;
                seg_id
            };

            // Age `seg-X` past `WINDOW` so `Liveness::Reached` pruning will sweep it once unrooted.
            let mut last_kg = key_of(1000);
            for g in 0..(WINDOW as u32 + 2) {
                let mut w = open_r(&mut sim, d, &mut next_id, boot, durable, liveness, Plant::None, &root)?;
                let kg = key_of(1000 + g);
                last_kg = kg;
                w.put(kg, Namespace::LOCAL, TAG, &payload_of(1000 + g, 64))
                    .map_err(|e| broke_r(ResurrectBroken::Store { doing: "put age", why: e.into_store(TAG) }))?;
                w.root_for("r.age", &[kg], ROOT_LIFE_NS).map_err(|why| broke_r(ResurrectBroken::Store { doing: "root age", why }))?;
                w.release_lease();
                commit_r(&mut sim, &mut w, "commit age")?;
            }

            // Process A opens while `seg-X` is live (`A.by_id` maps `seg-X`!).
            // Root `"r.a"` names `[k1, k2, last_kg]` so its own root record is brand new (written
            // upfront by A) while `last_kg` remains live under `"r.age"`, ensuring `carry()`
            // carries ONLY `(k1, k2)` — hashing to the exact unlinked `seg-X`!
            let mut proc_a = open_r(&mut sim, d, &mut next_id, boot, durable, liveness, plant, &root)?;
            proc_a.set_stream_commits(stream_commits);
            if large_seg {
                proc_a.set_commit_piece_bytes(4096);
            }
            proc_a.root_for("r.a", &[k1, k2, last_kg], ROOT_LIFE_NS).map_err(|why| broke_r(ResurrectBroken::Store { doing: "root r.a", why }))?;
            proc_a.release_lease();

            // Process B unsets `"r.x"`, sweeps & retires `seg-X`, advances past `GRACE_NS`, unlinks `seg-X`!
            {
                let mut b = open_r(&mut sim, d, &mut next_id, boot, durable, liveness, Plant::None, &root)?;
                b.unroot("r.x");
                b.release_lease();
                commit_r(&mut sim, &mut b, "unset r.x")?;
            }
            compact_all_r(&mut sim, d, &mut next_id, boot, durable, liveness, &root)?;
            sim.advance(Duration::from_nanos(GRACE_NS + 2_000_000_000));
            compact_all_r(&mut sim, d, &mut next_id, boot, durable, liveness, &root)?;

            // Confirm `seg-X` is genuinely gone from disk before Process A commits!
            let seg_x_path = seg_file(d, seg_x_id);
            assert!(!sim.exists(&seg_x_path), "setup: seg-X must be unlinked before A commits");

            // Process A commits now (`now_ns - started_ns == 0`!):
            // `carry()` copies `(k1, k2)` from `A.maps` -> hashes to `seg-X` -> `already_named`!
            commit_r(&mut sim, &mut proc_a, "proc A commit carry->already_named")?;
            if plant == Plant::None {
                assert!(proc_a.materialize_rounds() > 0, "carry() must trigger materialize_already_named for unlinked seg-X");
            }

            tape.reached("carry_already_named_unlinked");
            if large_seg {
                tape.reached("carry_large_materialized");
            }
            verify_reader_oracle(
                &mut sim,
                d,
                &mut next_id,
                boot,
                liveness,
                &[(k1, p1), (k2, p2)],
                false,
                "after carry already_named",
                &root,
            )?;
        }

        // Vector 1: Pointer `already_named` resurrection in `start_write_par`!
        // `seg-X` holds `P = val1`; `seg-Y` sets `P = val2`. Process A opens (`A.by_id` has `seg-X`,
        // newest `P = val2`). Process B compacts `seg-X` away, waits `GRACE_NS`, unlinks `seg-X`.
        // Process A sets `P = val1` and commits (`elapsed == 0`): hits `already_named` for `seg-X`!
        1 => {
            let liveness = Liveness::Everything;
            let pkey = key_of(500);
            let ptag = ReservedTag::Pointer.tag();
            let val1 = payload_of(501, 32);
            let val2 = payload_of(502, 32);

            let seg_x_id = {
                let mut w = open_r(&mut sim, d, &mut next_id, boot, durable, liveness, Plant::None, &root)?;
                let mut batch = Batch::new(Namespace::LOCAL);
                batch.put(pkey, ptag, &val1).map_err(|e| broke_r(ResurrectBroken::Store { doing: "put p=v1", why: e.into_store(ptag) }))?;
                let c = commit_batch_r(&mut sim, &mut w, &[&batch], "commit p=v1")?;
                c.expect("p=v1 committed")
            };
            {
                let mut w = open_r(&mut sim, d, &mut next_id, boot, durable, liveness, Plant::None, &root)?;
                let mut batch = Batch::new(Namespace::LOCAL);
                batch.put(pkey, ptag, &val2).map_err(|e| broke_r(ResurrectBroken::Store { doing: "put p=v2", why: e.into_store(ptag) }))?;
                commit_batch_r(&mut sim, &mut w, &[&batch], "commit p=v2")?;
            }

            // Process A opens while `seg-X` is still live (`A.by_id` has `seg-X`!).
            let mut proc_a = open_r(&mut sim, d, &mut next_id, boot, durable, liveness, plant, &root)?;
            proc_a.set_stream_commits(stream_commits);

            // Add enough tier-0 segments so Process B merges and retires `seg-X`, then unlink past `GRACE_NS`.
            for i in 0..TIER_SEGMENTS_MOST as u32 {
                let mut w = open_r(&mut sim, d, &mut next_id, boot, durable, liveness, Plant::None, &root)?;
                w.put(key_of(600 + i), Namespace::LOCAL, TAG, &payload_of(600 + i, 64))
                    .map_err(|e| broke_r(ResurrectBroken::Store { doing: "put fill", why: e.into_store(TAG) }))?;
                commit_r(&mut sim, &mut w, "commit fill")?;
            }
            compact_all_r(&mut sim, d, &mut next_id, boot, durable, liveness, &root)?;
            sim.advance(Duration::from_nanos(GRACE_NS + 2_000_000_000));
            compact_all_r(&mut sim, d, &mut next_id, boot, durable, liveness, &root)?;

            assert!(!sim.exists(&seg_file(d, seg_x_id)), "setup: pointer seg-X must be unlinked before A commits");

            // Process A puts `P = val1` (newest in A's view is `val2`, so kept!) -> hashes to `seg-X`!
            let mut batch_a = Batch::new(Namespace::LOCAL);
            batch_a.put(pkey, ptag, &val1).map_err(|e| broke_r(ResurrectBroken::Store { doing: "A put p=v1", why: e.into_store(ptag) }))?;
            commit_batch_r(&mut sim, &mut proc_a, &[&batch_a], "proc A pointer already_named")?;

            tape.reached("pointer_already_named_unlinked");
            verify_reader_oracle(
                &mut sim,
                d,
                &mut next_id,
                boot,
                liveness,
                &[(pkey, val1)],
                true,
                "after pointer already_named",
                &root,
            )?;
        }

        // Vector 2: `named_copy` compaction TOCTOU!
        // `seg_same` (tier 0, `{k_same}`, 100% live) and `seg_sparse` (tier 1, `{k_same, k_junk}`,
        // 0.16% live) are committed concurrently. Compactor A opens (`A.by_id` has `seg_same`) and
        // starts sparse-sweeping ONLY `seg_sparse` (whose pruned output hashes identically to
        // `seg_same`!). While A is mid-stream, B merges tier 0 (retiring `seg_same` WITHOUT
        // touching tier-1 `seg_sparse`), advances past `GRACE_NS`, and unlinks `seg_same`!
        // A then finishes `named_copy` and flips: under Plant::None it renames `temp -> seg_same`;
        // under Plant::AlreadyNamedResurrects it unlinks `temp` and resurrects unlinked `seg_same`!
        _ => {
            let liveness = Liveness::Reached;
            let k_same = key_of(950);
            let k_junk = key_of(951);
            let k_anchor = key_of(952);
            // 1024 B payload => `seg_same4` is 1248 B (<= 2048 B => tier 0, 86% live => NOT sparse!).
            let p_same = payload_of(950, 1024);
            // 9000 B dead junk => `seg_sparse4` is > 10 KiB (>= 2048 * TIER_GROWTH = 8192 => tier 1, sparse!).
            let p_junk_big = payload_of(951, 9_000);
            let p_anchor = payload_of(952, 1024);
            let small_tiers = Tiers::planted(2048, TierPlant::None);

            let mut d4_sim = Sim::new(seed ^ 0x1234_5678, Faults::default());
            let mut n4 = 1u64;
            let d4 = "plain-resurrect-nc-tier";

            let mut w1 = open_r(&mut d4_sim, d4, &mut n4, boot, durable, liveness, Plant::None, &root)?;
            let mut w2 = open_r(&mut d4_sim, d4, &mut n4, boot, durable, liveness, Plant::None, &root)?;
            w1.put(k_same, Namespace::LOCAL, TAG, &p_same).map_err(|e| broke_r(ResurrectBroken::Store { doing: "w1c put", why: e.into_store(TAG) }))?;
            w1.release_lease();
            let seg_same4 = commit_r(&mut d4_sim, &mut w1, "w1c commit")?.expect("seg_same4 committed"); // tier 0, dense!

            // Commit root `"r.same"` in its own dense (>82% live) tier-0 segment BEFORE `seg_sparse4`
            // so BOTH dense tier-0 segments precede `seg_sparse4`, leaving `seg_sparse4` as the sole
            // segment swept by `gc_a`'s sparse sweep!
            {
                let mut w3 = open_r(&mut d4_sim, d4, &mut n4, boot, durable, liveness, Plant::None, &root)?;
                w3.put(k_anchor, Namespace::LOCAL, TAG, &p_anchor).map_err(|e| broke_r(ResurrectBroken::Store { doing: "w3 put anchor", why: e.into_store(TAG) }))?;
                w3.root_for("r.same", &[k_same, k_anchor], ROOT_LIFE_NS).map_err(|why| broke_r(ResurrectBroken::Store { doing: "root same4", why }))?;
                w3.release_lease();
                commit_r(&mut d4_sim, &mut w3, "w3 commit root r.same")?;
            }

            // Commit `seg_sparse4` (opened before `w1`, so it still writes `k_same`) containing ONLY
            // `{k_same, k_junk}` so pruning `k_junk` yields `{k_same}` == `seg_same4` byte-for-byte!
            w2.put(k_same, Namespace::LOCAL, TAG, &p_same).map_err(|e| broke_r(ResurrectBroken::Store { doing: "w2c put same", why: e.into_store(TAG) }))?;
            w2.put(k_junk, Namespace::LOCAL, TAG, &p_junk_big).map_err(|e| broke_r(ResurrectBroken::Store { doing: "w2c put junk", why: e.into_store(TAG) }))?;
            w2.release_lease();
            let seg_sparse4 = commit_r(&mut d4_sim, &mut w2, "w2c commit")?.expect("seg_sparse4 committed"); // tier 1, sparse!
            assert_ne!(seg_same4, seg_sparse4);

            // Age past `WINDOW` using root-only renewals (zero new segments!).
            for g in 0..(WINDOW as u32 + 2) {
                let mut w = open_r(&mut d4_sim, d4, &mut n4, boot, durable, liveness, Plant::None, &root)?;
                w.root_for("r.same", &[k_same, k_anchor], ROOT_LIFE_NS + u64::from(g + 1) * 1_000_000)
                    .map_err(|why| broke_r(ResurrectBroken::Store { doing: "age renew", why }))?;
                w.release_lease();
                commit_r(&mut d4_sim, &mut w, "age renew commit")?;
            }

            // Compactor A opens with `small_tiers`: tier 0 has only 2 segments (`seg_same4` + root
            // seg, both 100% live, <= K=4); tier 1 has `seg_sparse4` (128 B live / 4.5 KiB = 3% live!).
            // So A's `compact()` picks ONLY `seg_sparse4`, whose pruned output is `{k_same}` == `seg_same4`!
            let mut gc_a = {
                let n = n4;
                n4 += 1;
                let mut s = Plain::tiered(cfg(d4, n, boot, durable, liveness, &root), &root, plant, small_tiers, MERGE_BUFFER, INDEX_CHUNK);
                let mut fx = Vec::new_in(Global);
                s.open_whole(&mut fx);
                settle_r(&mut d4_sim, &mut s, &mut fx, "open gc_a")?;
                s.handed();
                s
            };
            let mut a_fx = Vec::new_in(Global);
            assert!(gc_a.compact(&mut a_fx), "gc_a must start compacting seg_sparse4");
            // Pause A right after `SEG_TRUNCATE` (while A is streaming `temp`, BEFORE `named_copy`!).
            {
                let mut done = Vec::new_in(Global);
                for _ in 0..500u32 {
                    if !a_fx.is_empty() {
                        d4_sim.submit(&mut a_fx);
                    }
                    let now = d4_sim.now();
                    d4_sim.poll(&mut done, Deadline::after(now, Duration::from_secs(60)));
                    let wall = d4_sim.wall_ns();
                    let mut saw_trunc = false;
                    for c in done.drain(..) {
                        if matches!(c.done, blaze_core::Done::Truncated) {
                            saw_trunc = true;
                        }
                        if gc_a.owns(c.tag) {
                            gc_a.complete(c, wall, &mut a_fx);
                        }
                    }
                    if saw_trunc {
                        break;
                    }
                }
            }

            // Now B commits `TIER_SEGMENTS_MOST` (`4`) tiny tier-0 segments and merges tier 0 under
            // `small_tiers` (`<= 2048 B`), retiring `seg_same4` WITHOUT touching tier-1 `seg_sparse4`!
            let mut keep_expected = std::vec![(k_same, p_same)];
            for i in 0..TIER_SEGMENTS_MOST as u32 {
                let mut wt = open_r(&mut d4_sim, d4, &mut n4, boot, durable, liveness, Plant::None, &root)?;
                let kt = key_of(6000 + i);
                let pt = payload_of(6000 + i, 64);
                wt.put(kt, Namespace::LOCAL, TAG, &pt).map_err(|e| broke_r(ResurrectBroken::Store { doing: "wt4 put", why: e.into_store(TAG) }))?;
                wt.release_lease();
                commit_r(&mut d4_sim, &mut wt, "wt4 commit")?;
                keep_expected.push((kt, pt));
            }
            {
                let n = n4;
                n4 += 1;
                let mut b = Plain::tiered(cfg(d4, n, boot, durable, liveness, &root), &root, Plant::None, small_tiers, MERGE_BUFFER, INDEX_CHUNK);
                let mut b_fx = Vec::new_in(Global);
                b.open_whole(&mut b_fx);
                settle_r(&mut d4_sim, &mut b, &mut b_fx, "open b tiered")?;
                b.handed();
                let wall = d4_sim.wall_ns();
                let started = b.fold_tiered_slice(wall, &mut b_fx).map_err(|why| broke_r(ResurrectBroken::Store { doing: "b fold_tiered", why }))?;
                assert!(started, "tier 0 must have K+1 segments for B to merge seg_same4");
                settle_r(&mut d4_sim, &mut b, &mut b_fx, "b settle fold")?;
                b.release_lease();
                commit_r(&mut d4_sim, &mut b, "b commit tier0 merge")?;
            }
            // Advance past `GRACE_NS` and unlink `seg_same4`!
            d4_sim.advance(Duration::from_nanos(GRACE_NS + 2_000_000_000));
            {
                let mut b = open_r(&mut d4_sim, d4, &mut n4, boot, durable, liveness, Plant::None, &root)?;
                b.set_external_reader_since(None, d4_sim.wall_ns());
                let mut b_fx = Vec::new_in(Global);
                if b.compact(&mut b_fx) {
                    settle_r(&mut d4_sim, &mut b, &mut b_fx, "b unlink seg_same4")?;
                    let _ = b.take_sliced();
                }
            }
            assert!(!d4_sim.exists(&seg_file(d4, seg_same4)), "setup: seg_same4 must be unlinked before gc_a finishes named_copy");

            // Now resume Compactor A: A finishes streaming `seg_sparse4` -> `named_copy` computes
            // `seg_same4` (which is in `A.by_id`!) -> under Plant::None renames `temp -> seg_same4`
            // (and barriers when durable), under Plant::AlreadyNamedResurrects unlinks `temp` and
            // resurrects the unlinked `seg_same4` into `m.segments`!
            settle_r(&mut d4_sim, &mut gc_a, &mut a_fx, "gc_a finish named_copy")?;
            let sliced = gc_a.take_sliced();
            assert!(sliced.is_some_and(|s| !s.aborted), "gc_a slice on tier-1 seg_sparse4 must land: {sliced:?}");

            tape.reached("named_copy_already_named_unlinked");
            verify_reader_oracle(
                &mut d4_sim,
                d4,
                &mut n4,
                boot,
                liveness,
                &keep_expected[..1],
                false,
                "after named_copy already_named",
                &root,
            )?;
        }
    }

    Ok(())
}

/// The invariant: an `already_named` commit (`start_write_par`, including `carry()` and `Pointer`
/// re-commits) or compaction copy (`named_copy`) NEVER resurrects a segment whose file was
/// retired and unlinked on disk — even when `now_ns - started_ns == 0`. Every fresh reader opens
/// cleanly and reads every committed record byte-for-byte.
#[test]
fn already_named_never_resurrects_unlinked_segment() {
    blaze_sim::check(
        SimConfig::cases(48).must_reach(RESURRECT_REACH),
        |tape| resurrect_history(tape, ResurrectPlant::None),
    );
}

/// Planted-bug control (rules 23, 43, 53): proves the DST oracle catches `Plant::AlreadyNamedResurrects`
/// (the pre-fix blind push of `already_named` segments into `m.segments`).
#[test]
fn the_oracle_catches_already_named_resurrection() {
    blaze_sim::controls(SimConfig::cases(48), resurrect_history);
}

// ---- DST 2: Atomic temp-file + rename for large (> SMALL_SEGMENT_COALESCE_BYTES) segment writes ----

blaze_sim::plants! {
    /// Planted-bug control for direct canonical `seg-<id>` writes on large segments.
    enum LargeWritePlant breaks LargeWriteBroken {
        None,
        /// Restores pre-fix direct `Truncate` + `WriteAt` on canonical `seg-<id>` in `start_write_par`.
        DirectCanonicalWrite => LargeWriteBroken::CanonicalExistsBeforeRename { .. }
            | LargeWriteBroken::PartialOrZeroCanonicalSegment { .. }
            | LargeWriteBroken::CorruptCanonicalSegment { .. },
    }
}

#[derive(Debug)]
enum LargeWriteBroken {
    CanonicalExistsBeforeRename { step: u32, len: usize },
    PartialOrZeroCanonicalSegment { step: u32, got_len: usize, want_len: u64 },
    CorruptCanonicalSegment { step: u32, why: String },
    ReaderOpenFailed { step: u32, why: StoreError },
    Store { doing: &'static str, why: StoreError },
    Stalled { doing: &'static str, phase: &'static str },
}

impl fmt::Display for LargeWriteBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LargeWriteBroken::CanonicalExistsBeforeRename { step, len } => {
                write!(f, "step {step}: canonical seg-<id> appeared on disk ({len} bytes) before RenameUnsynced")
            }
            LargeWriteBroken::PartialOrZeroCanonicalSegment { step, got_len, want_len } => {
                write!(f, "step {step}: crash left canonical seg-<id> at {got_len} bytes instead of {want_len}")
            }
            LargeWriteBroken::CorruptCanonicalSegment { step, why } => {
                write!(f, "step {step}: crash left canonical seg-<id> failing check_segment: {why}")
            }
            LargeWriteBroken::ReaderOpenFailed { step, why } => {
                write!(f, "step {step}: fresh reader failed after crash: {why}")
            }
            LargeWriteBroken::Store { doing, why } => write!(f, "{doing}: {why}"),
            LargeWriteBroken::Stalled { doing, phase } => write!(f, "{doing}: stalled in phase {phase}"),
        }
    }
}

type LargeWriteResult<T> = Result<T, Broken<LargeWriteBroken>>;

fn broke_l(fault: LargeWriteBroken) -> Broken<LargeWriteBroken> {
    Broken::Oracle(fault)
}

fn large_write_history(tape: &Tape, lplant: LargeWritePlant) -> LargeWriteResult<()> {
    let root = test_root();
    let seed = tape.next_u64("sim seed");
    let durable = tape.coin("durable");
    let stream_commits = tape.coin("stream commits");
    // Exercise genuine `> SMALL_SEGMENT_COALESCE_BYTES` (`2 MiB`) segments on ~1/4 of cases and
    // fast multi-piece segments (`commit_piece_bytes = 4 KiB`) on the rest for deep step coverage.
    let real_over_2mib = tape.below(4, "over 2 MiB") == 0;
    let power_cut = tape.coin("power cut (vs SIGKILL)");
    let fail_sync = tape.below(6, "fail sync during large write") == 0;
    let cut_step = u32::try_from(tape.int_in(1..=18, "crash after completion")).unwrap_or(1);

    let plant = match lplant {
        LargeWritePlant::None => Plant::None,
        LargeWritePlant::DirectCanonicalWrite => Plant::DirectCanonicalWrite,
    };

    let d = "plain-large-atomic";
    let mut sim = Sim::new(seed, Faults::default());
    let boot = 1u64;

    let (records_data, piece_cap): (std::vec::Vec<(Key, std::vec::Vec<u8>)>, Option<usize>) = if real_over_2mib {
        let pay_len = (SMALL_SEGMENT_COALESCE_BYTES as usize / 2) + 64 * 1024; // 2 records => > 2.1 MiB!
        (
            std::vec![
                (key_of(7001), payload_of(7001, pay_len)),
                (key_of(7002), payload_of(7002, pay_len)),
            ],
            None,
        )
    } else {
        (
            std::vec![
                (key_of(7101), payload_of(7101, 6_000)),
                (key_of(7102), payload_of(7102, 6_000)),
                (key_of(7103), payload_of(7103, 6_000)),
            ],
            Some(4096),
        )
    };

    // Precompute exact canonical segment id, digest, and byte length from `format::seal_segment`.
    let refs: std::vec::Vec<(RecordRef, &[u8])> = records_data
        .iter()
        .map(|(k, b)| (RecordRef { key: k.0, tag: TAG }, b.as_slice()))
        .collect();
    let mut expected_bytes = Default::default();
    let expected_desc = format::seal_segment(Namespace::LOCAL, &refs, &mut expected_bytes).expect("seal_segment");
    let expected_len = expected_bytes.len() as u64;
    let expected_id = format::Segment::of(&expected_desc, expected_len).id;
    let canonical = seg_file(d, expected_id);

    // Open writer, put records, and start commit.
    let mut writer = Plain::planted(cfg(d, 1, boot, durable, Liveness::Everything, &root), &root, plant);
    writer.set_stream_commits(stream_commits);
    if let Some(cap) = piece_cap {
        writer.set_commit_piece_bytes(cap);
    }
    let mut effects = Vec::new_in(Global);
    let mut done: Vec<Completion> = Vec::new_in(Global);
    writer.open_whole(&mut effects);
    for _ in 0..10_000u32 {
        if !effects.is_empty() {
            sim.submit(&mut effects);
        }
        if let Some(why) = writer.broken() {
            return Err(broke_l(LargeWriteBroken::Store { doing: "open", why: why.clone() }));
        }
        if writer.ready() && effects.is_empty() && sim.in_flight() == 0 {
            break;
        }
        let now = sim.now();
        sim.poll(&mut done, Deadline::after(now, Duration::from_secs(60)));
        let wall = sim.wall_ns();
        for c in done.drain(..) {
            if writer.owns(c.tag) {
                writer.complete(c, wall, &mut effects);
            }
        }
    }
    for (k, bytes) in &records_data {
        writer
            .put(*k, Namespace::LOCAL, TAG, bytes)
            .map_err(|e| broke_l(LargeWriteBroken::Store { doing: "put large", why: e.into_store(TAG) }))?;
    }
    if fail_sync {
        sim.fail_syncs(dir(d));
    }
    let wall = sim.wall_ns();
    writer
        .commit(&[], wall, &mut effects)
        .map_err(|why| broke_l(LargeWriteBroken::Store { doing: "commit large", why }))?;

    if fail_sync {
        let mut step = 0u32;
        for _ in 0..20_000u32 {
            if !effects.is_empty() {
                sim.submit(&mut effects);
            }
            if sim.exists(&canonical) {
                return Err(broke_l(LargeWriteBroken::CanonicalExistsBeforeRename {
                    step,
                    len: sim.contents(&canonical).len(),
                }));
            }
            if writer.broken().is_some() {
                break;
            }
            if writer.ready() && effects.is_empty() && sim.in_flight() == 0 {
                return Err(broke_l(LargeWriteBroken::Store {
                    doing: "large write commit must fail when barrier sync fails",
                    why: StoreError::Unfinished { what: "commit succeeded despite fail_syncs" },
                }));
            }
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(60)));
            let wall = sim.wall_ns();
            for c in done.drain(..) {
                step = step.saturating_add(1);
                if writer.owns(c.tag) {
                    writer.complete(c, wall, &mut effects);
                }
            }
        }
        drop(writer);
        // `Sim::fail_syncs` persists until a crash/reboot (`sim.crash()`).
        sim.crash();
        let next_boot = boot + 1;
        if sim.exists(&canonical) {
            return Err(broke_l(LargeWriteBroken::CanonicalExistsBeforeRename {
                step,
                len: sim.contents(&canonical).len(),
            }));
        }
        tape.reached("large_sync_failed");
        if real_over_2mib {
            tape.reached("large_real_over_2mib");
        }
        let mut reader = Plain::new(cfg(d, 2, next_boot, durable, Liveness::Everything, &root), &root);
        let mut r_fx = Vec::new_in(Global);
        reader.open_whole(&mut r_fx);
        for _ in 0..20_000u32 {
            if !r_fx.is_empty() {
                sim.submit(&mut r_fx);
            }
            if let Some(why) = reader.broken() {
                return Err(broke_l(LargeWriteBroken::ReaderOpenFailed { step, why: why.clone() }));
            }
            if reader.ready() && r_fx.is_empty() && sim.in_flight() == 0 {
                return Ok(());
            }
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(60)));
            let wall = sim.wall_ns();
            for c in done.drain(..) {
                if reader.owns(c.tag) {
                    reader.complete(c, wall, &mut r_fx);
                }
            }
        }
        return Err(broke_l(LargeWriteBroken::Stalled { doing: "reader open after sync failure", phase: reader.what() }));
    }

    // Drive commit completion-by-completion until `cut_step` (or settle), inspecting `canonical` at
    // every single step!
    let mut step = 0u32;
    let mut rename_completed = false;
    let mut rename_submitted = false;
    while step < cut_step {
        for eff in &effects {
            if let Effect::RenameUnsynced { to, .. } = eff
                && *to == canonical
            {
                rename_submitted = true;
            }
        }
        if !effects.is_empty() {
            sim.submit(&mut effects);
        }
        if !rename_submitted && sim.exists(&canonical) {
            return Err(broke_l(LargeWriteBroken::CanonicalExistsBeforeRename {
                step,
                len: sim.contents(&canonical).len(),
            }));
        }
        if let Some(why) = writer.broken() {
            return Err(broke_l(LargeWriteBroken::Store { doing: "commit step", why: why.clone() }));
        }
        if writer.ready() && effects.is_empty() && sim.in_flight() == 0 {
            break;
        }
        let now = sim.now();
        sim.poll(&mut done, Deadline::after(now, Duration::from_secs(60)));
        let wall = sim.wall_ns();
        for c in done.drain(..) {
            step = step.saturating_add(1);
            if matches!(c.done, blaze_core::Done::Renamed) && rename_submitted {
                rename_completed = true;
            }
            if writer.owns(c.tag) {
                writer.complete(c, wall, &mut effects);
            }
            if !rename_submitted && sim.exists(&canonical) {
                return Err(broke_l(LargeWriteBroken::CanonicalExistsBeforeRename {
                    step,
                    len: sim.contents(&canonical).len(),
                }));
            }
            if step >= cut_step {
                break;
            }
        }
    }

    drop(writer);
    // Crash! Either power loss (`sim.crash()`) or process kill (`sim.processes_died()`).
    let next_boot = if power_cut {
        sim.crash();
        boot + 1
    } else {
        sim.processes_died();
        boot
    };

    if rename_completed {
        tape.reached("large_crash_after_rename");
    } else {
        tape.reached("large_crash_before_rename");
    }
    if real_over_2mib {
        tape.reached("large_real_over_2mib");
    }

    // STRICT INVARIANT ORACLE ON DISK AFTER CRASH:
    // - Before `RenameUnsynced`, canonical `seg-<id>` MUST NOT exist at all!
    // - After `RenameUnsynced` (for ANY SIGKILL OR power cut, independently of `durable`, because
    //   `Synced::not_durable` ALWAYS emits `Barrier(temp)` before `RenameUnsynced`!): if
    //   `canonical` exists on disk, it MUST be at full `expected_len` and pass
    //   `format::check_segment` with exact `expected_desc.digest`! NEVER 0 bytes, partial, or torn!
    if sim.exists(&canonical) {
        let on_disk = sim.contents(&canonical);
        if !rename_completed {
            return Err(broke_l(LargeWriteBroken::CanonicalExistsBeforeRename {
                step,
                len: on_disk.len(),
            }));
        }
        if on_disk.len() as u64 != expected_len {
            return Err(broke_l(LargeWriteBroken::PartialOrZeroCanonicalSegment {
                step,
                got_len: on_disk.len(),
                want_len: expected_len,
            }));
        }
        match format::check_segment(&on_disk) {
            Ok(desc) if desc.digest == expected_desc.digest => {}
            Ok(desc) => {
                return Err(broke_l(LargeWriteBroken::CorruptCanonicalSegment {
                    step,
                    why: format!("digest mismatch: got {:?}, want {:?}", desc.digest, expected_desc.digest),
                }));
            }
            Err(why) => {
                return Err(broke_l(LargeWriteBroken::CorruptCanonicalSegment {
                    step,
                    why: format!("{why}"),
                }));
            }
        }
    }

    // Fresh reader MUST always open cleanly after any crash!
    let mut reader = Plain::new(cfg(d, 2, next_boot, durable, Liveness::Everything, &root), &root);
    let mut r_fx = Vec::new_in(Global);
    reader.open_whole(&mut r_fx);
    for _ in 0..20_000u32 {
        if !r_fx.is_empty() {
            sim.submit(&mut r_fx);
        }
        if let Some(why) = reader.broken() {
            return Err(broke_l(LargeWriteBroken::ReaderOpenFailed { step, why: why.clone() }));
        }
        if reader.ready() && r_fx.is_empty() && sim.in_flight() == 0 {
            return Ok(());
        }
        let now = sim.now();
        sim.poll(&mut done, Deadline::after(now, Duration::from_secs(60)));
        let wall = sim.wall_ns();
        for c in done.drain(..) {
            if reader.owns(c.tag) {
                reader.complete(c, wall, &mut r_fx);
            }
        }
    }
    Err(broke_l(LargeWriteBroken::Stalled { doing: "reader open after crash", phase: reader.what() }))
}

/// The invariant: multi-piece large segment writes (`> SMALL_SEGMENT_COALESCE_BYTES` or
/// `> commit_piece_bytes`) stage into a unique temporary file, barrier it when durable, and only
/// atomically rename to canonical `seg-<id>` once all pieces complete — so a crash or SIGKILL at
/// any step NEVER leaves a 0-byte, partial, or torn canonical `seg-<id>` on disk.
#[test]
fn large_segment_crash_never_leaves_partial_canonical_segment() {
    blaze_sim::check(
        SimConfig::cases(96).must_reach(LARGE_WRITE_REACH),
        |tape| large_write_history(tape, LargeWritePlant::None),
    );
}

/// Planted-bug control (rules 23, 43, 53): proves the DST oracle catches `Plant::DirectCanonicalWrite`
/// (the pre-fix direct `Truncate` + `WriteAt` on canonical `seg-<id>`).
#[test]
fn the_oracle_catches_direct_canonical_segment_write() {
    blaze_sim::controls(SimConfig::cases(96), large_write_history);
}

// ---- DST 3: Rematerialization crashes/sync-failures & Unsynced staged rename barrier ----

blaze_sim::plants! {
    /// Planted-bug controls for rematerialization ordering (`SkipDataSync`, `DirectCanonicalWrite`)
    /// and `CommitDurability::Unsynced` replacement renames (`UnsyncedRenameSkipsBarrier`).
    enum RematPlant breaks RematBroken {
        None,
        /// Omits `Effect::Barrier` on staged rematerialization temp files before `RenameUnsynced` / flip.
        SkipDataSync => RematBroken::ReaderOpenFailed { .. }
            | RematBroken::LostReported { .. }
            | RematBroken::PartialOrZeroCanonicalSegment { .. }
            | RematBroken::CorruptCanonicalSegment { .. }
            | RematBroken::MissingRecord { .. }
            | RematBroken::CorruptRecord { .. },
        /// Writes rematerialized segment directly to canonical `seg-<id>` without staging temp + rename.
        DirectCanonicalWrite => RematBroken::CanonicalExistsBeforeRename { .. }
            | RematBroken::PartialOrZeroCanonicalSegment { .. }
            | RematBroken::CorruptCanonicalSegment { .. },
        /// Allows `CommitDurability::Unsynced` `named_copy` to skip `Effect::Barrier` before
        /// `RenameUnsynced` onto an existing durable canonical `seg-<id>`.
        UnsyncedRenameSkipsBarrier => RematBroken::ReaderOpenFailed { .. }
            | RematBroken::LostReported { .. }
            | RematBroken::PartialOrZeroCanonicalSegment { .. }
            | RematBroken::CorruptCanonicalSegment { .. }
            | RematBroken::MissingRecord { .. }
            | RematBroken::CorruptRecord { .. },
    }
}

#[derive(Debug)]
enum RematBroken {
    CanonicalExistsBeforeRename { step: u32, len: usize },
    PartialOrZeroCanonicalSegment { step: u32, got_len: usize, want_len: u64 },
    CorruptCanonicalSegment { step: u32, why: String },
    ReaderOpenFailed { step: &'static str, why: StoreError },
    LostReported { step: &'static str, count: usize },
    MissingSegmentOnDisk { step: &'static str, id: u64 },
    MissingRecord { step: &'static str, key: ContentId },
    CorruptRecord { step: &'static str, key: ContentId },
    Store { doing: &'static str, why: StoreError },
    Stalled { doing: &'static str, phase: &'static str },
}

impl fmt::Display for RematBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RematBroken::CanonicalExistsBeforeRename { step, len } => {
                write!(f, "step {step}: canonical seg-<id> appeared on disk ({len} bytes) before RenameUnsynced")
            }
            RematBroken::PartialOrZeroCanonicalSegment { step, got_len, want_len } => {
                write!(f, "step {step}: crash left canonical seg-<id> at {got_len} bytes instead of {want_len}")
            }
            RematBroken::CorruptCanonicalSegment { step, why } => {
                write!(f, "step {step}: crash left canonical seg-<id> failing check_segment: {why}")
            }
            RematBroken::ReaderOpenFailed { step, why } => write!(f, "{step}: fresh reader open failed: {why}"),
            RematBroken::LostReported { step, count } => write!(f, "{step}: fresh reader reported {count} lost durable segment(s)/manifest(s)"),
            RematBroken::MissingSegmentOnDisk { step, id } => write!(f, "{step}: manifest names seg-{id:016x} missing/corrupt on disk"),
            RematBroken::MissingRecord { step, key } => write!(f, "{step}: committed record {key:?} missing from reader"),
            RematBroken::CorruptRecord { step, key } => write!(f, "{step}: committed record {key:?} bytes disagreed"),
            RematBroken::Store { doing, why } => write!(f, "{doing}: {why}"),
            RematBroken::Stalled { doing, phase } => write!(f, "{doing}: stalled in phase {phase}"),
        }
    }
}

type RematResult<T> = Result<T, Broken<RematBroken>>;

fn broke_m(fault: RematBroken) -> Broken<RematBroken> {
    Broken::Oracle(fault)
}

fn map_r<T>(res: ResurrectResult<T>) -> RematResult<T> {
    res.map_err(|b| match b {
        Broken::Oracle(ResurrectBroken::Store { doing, why }) => broke_m(RematBroken::Store { doing, why }),
        Broken::Oracle(ResurrectBroken::Stalled { doing, phase }) => broke_m(RematBroken::Stalled { doing, phase }),
        Broken::Oracle(ResurrectBroken::ReaderOpenFailed { step, why }) => broke_m(RematBroken::ReaderOpenFailed { step, why }),
        Broken::Oracle(ResurrectBroken::MissingSegmentOnDisk { step, id }) => broke_m(RematBroken::MissingSegmentOnDisk { step, id }),
        Broken::Oracle(ResurrectBroken::MissingRecord { step, key }) => broke_m(RematBroken::MissingRecord { step, key }),
        Broken::Oracle(ResurrectBroken::CorruptRecord { step, key }) => broke_m(RematBroken::CorruptRecord { step, key }),
        Broken::Harness(why) => Broken::Harness(why),
    })
}

fn check_canonical_on_disk(
    sim: &Sim,
    canonical: &FileName,
    expected_len: u64,
    expected_digest: ContentId,
    step: u32,
) -> RematResult<()> {
    let on_disk = sim.contents(canonical);
    if on_disk.len() as u64 != expected_len {
        return Err(broke_m(RematBroken::PartialOrZeroCanonicalSegment {
            step,
            got_len: on_disk.len(),
            want_len: expected_len,
        }));
    }
    match format::check_segment(&on_disk) {
        Ok(desc) if desc.digest == expected_digest => Ok(()),
        Ok(desc) => Err(broke_m(RematBroken::CorruptCanonicalSegment {
            step,
            why: format!("digest mismatch: got {:?}, want {expected_digest:?}", desc.digest),
        })),
        Err(why) => Err(broke_m(RematBroken::CorruptCanonicalSegment {
            step,
            why: format!("{why}"),
        })),
    }
}

fn open_and_check_durable_oracle(
    sim: &mut Sim,
    d: &str,
    next_id: &mut u64,
    boot: u64,
    liveness: Liveness,
    must_exist: &[(Key, std::vec::Vec<u8>)],
    if_root_present: Option<(&str, &[(Key, std::vec::Vec<u8>)])>,
    step: &'static str,
    root: &Frame,
) -> RematResult<()> {
    let n = *next_id;
    *next_id += 1;
    let mut reader = Plain::new(cfg(d, n, boot, true, liveness, root), root);
    let mut fx = Vec::new_in(Global);
    reader.open_whole(&mut fx);
    if let Err(Broken::Oracle(ResurrectBroken::Store { why, .. })) = settle_r(sim, &mut reader, &mut fx, step) {
        return Err(broke_m(RematBroken::ReaderOpenFailed { step, why }));
    }
    if !reader.report().lost.is_empty() {
        return Err(broke_m(RematBroken::LostReported { step, count: reader.report().lost.len() }));
    }
    for row in reader.named_rows() {
        if !row.local {
            continue;
        }
        let path = seg_file(d, row.id);
        if !sim.exists(&path) {
            return Err(broke_m(RematBroken::MissingSegmentOnDisk { step, id: row.id }));
        }
        let bytes = sim.contents(&path);
        if bytes.len() as u64 != row.file_len() || format::check_segment(&bytes).is_err() {
            return Err(broke_m(RematBroken::MissingSegmentOnDisk { step, id: row.id }));
        }
    }
    for (k, want) in must_exist {
        let Some(got) = reader.get(k) else {
            return Err(broke_m(RematBroken::MissingRecord { step, key: k.0 }));
        };
        if got.bytes != want.as_slice() {
            return Err(broke_m(RematBroken::CorruptRecord { step, key: k.0 }));
        }
    }
    if let Some((rname, extras)) = if_root_present
        && reader.root_named(rname).is_some()
    {
        for (k, want) in extras {
            let Some(got) = reader.get(k) else {
                return Err(broke_m(RematBroken::MissingRecord { step, key: k.0 }));
            };
            if got.bytes != want.as_slice() {
                return Err(broke_m(RematBroken::CorruptRecord { step, key: k.0 }));
            }
        }
    }
    Ok(())
}

/// Runs one `blaze_sim::check` case covering:
/// - Scenario 0: stale-writer `start_materialize` / `MapCopyStream` under tape-driven sync
///   failures (`Sim::fail_syncs`), mid-rematerialization crashes (power cut + SIGKILL before and
///   after `RenameUnsynced`), and post-commit power cuts (`Sim::crash()`).
/// - Scenario 1: `CommitDurability::Unsynced` compaction (`named_copy`) whose pruned output
///   matches an existing durable non-candidate segment, hit by a power cut immediately after
///   `RenameUnsynced` (before the compaction flips).
fn remat_and_unsynced_rename_history(tape: &Tape, rplant: RematPlant) -> RematResult<()> {
    let root = test_root();
    let seed = tape.next_u64("sim seed");
    let scenario = tape.below(2, "fault scenario");
    let plant = match rplant {
        RematPlant::None => Plant::None,
        RematPlant::SkipDataSync => Plant::SkipDataSync,
        RematPlant::DirectCanonicalWrite => Plant::DirectCanonicalWrite,
        RematPlant::UnsyncedRenameSkipsBarrier => Plant::UnsyncedRenameSkipsBarrier,
    };
    let boot = 1u64;

    if scenario == 0 {
        let liveness = Liveness::Reached;
        let large_seg = tape.coin("large rematerialize");
        let stream_commits = tape.coin("stream commits");
        let fault_mode = tape.below(3, "rematerialize fault mode");
        let power_cut = tape.coin("power cut (vs SIGKILL)");
        let cut_step = u32::try_from(tape.int_in(1..=16, "remat crash step")).unwrap_or(1);

        let d = "plain-remat-fault";
        let mut sim = Sim::new(seed, Faults::default());
        let mut next_id = 1u64;

        let k1 = key_of(8101);
        let k2 = key_of(8102);
        let k_anchor = key_of(8103);
        let pay_len = if large_seg { 9_000 } else { 256 };
        let p1 = payload_of(8101, pay_len);
        let p2 = payload_of(8102, pay_len);
        let p_anchor = payload_of(8103, 128);

        // Precompute exact expected bytes for `seg-X` (`{k1, k2}`).
        let refs_x = [
            (RecordRef { key: k1.0, tag: TAG }, p1.as_slice()),
            (RecordRef { key: k2.0, tag: TAG }, p2.as_slice()),
        ];
        let mut expected_x_bytes = Default::default();
        let expected_x_desc = format::seal_segment(Namespace::LOCAL, &refs_x, &mut expected_x_bytes).expect("seal seg-X");
        let expected_x_len = expected_x_bytes.len() as u64;

        // Durable setup: commit `seg-X` (`k1, k2`), durable anchor `k_anchor`, and age past `WINDOW`.
        let seg_x_id = {
            let mut w = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, Plant::None, &root))?;
            w.put(k1, Namespace::LOCAL, TAG, &p1).map_err(|e| broke_m(RematBroken::Store { doing: "put k1", why: e.into_store(TAG) }))?;
            w.put(k2, Namespace::LOCAL, TAG, &p2).map_err(|e| broke_m(RematBroken::Store { doing: "put k2", why: e.into_store(TAG) }))?;
            w.release_lease();
            let seg_id = map_r(commit_r(&mut sim, &mut w, "commit seg-X"))?.expect("seg-X committed");
            let mut w2 = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, Plant::None, &root))?;
            w2.root_for("r.x", &[k1, k2], ROOT_LIFE_NS).map_err(|why| broke_m(RematBroken::Store { doing: "root r.x", why }))?;
            w2.release_lease();
            map_r(commit_r(&mut sim, &mut w2, "commit root r.x"))?;
            let mut w_anchor = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, Plant::None, &root))?;
            w_anchor.put(k_anchor, Namespace::LOCAL, TAG, &p_anchor).map_err(|e| broke_m(RematBroken::Store { doing: "put anchor", why: e.into_store(TAG) }))?;
            w_anchor.root_for("r.anchor", &[k_anchor], ROOT_LIFE_NS).map_err(|why| broke_m(RematBroken::Store { doing: "root r.anchor", why }))?;
            w_anchor.release_lease();
            map_r(commit_r(&mut sim, &mut w_anchor, "commit root r.anchor"))?;
            seg_id
        };
        for g in 0..(WINDOW as u32 + 2) {
            let mut w = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, Plant::None, &root))?;
            w.root_for("r.anchor", &[k_anchor], ROOT_LIFE_NS + u64::from(g + 1) * 1_000_000)
                .map_err(|why| broke_m(RematBroken::Store { doing: "age renew", why }))?;
            w.release_lease();
            map_r(commit_r(&mut sim, &mut w, "commit age"))?;
        }

        // Stale writer A opens while `seg-X` is live (`A.by_id` maps `seg-X`).
        // Root `"r.a"` names `[k1, k2, k_anchor]` so its own root record is brand new (written
        // upfront by A) while `k_anchor` remains live under `"r.anchor"`, ensuring `carry()`
        // carries ONLY `(k1, k2)` — hashing to the exact unlinked `seg-X` and entering
        // `materialize_already_named` (`materialize_rounds == 1`)!
        let mut proc_a = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, plant, &root))?;
        proc_a.set_stream_commits(stream_commits);
        if large_seg {
            proc_a.set_commit_piece_bytes(4096);
        }
        proc_a.root_for("r.a", &[k1, k2, k_anchor], ROOT_LIFE_NS).map_err(|why| broke_m(RematBroken::Store { doing: "root r.a", why }))?;
        proc_a.release_lease();

        // Process B unroots `"r.x"`, sweeps & retires `seg-X`, advances past `GRACE_NS`, unlinks `seg-X`.
        {
            let mut b = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, Plant::None, &root))?;
            b.unroot("r.x");
            b.release_lease();
            map_r(commit_r(&mut sim, &mut b, "unset r.x"))?;
        }
        map_r(compact_all_r(&mut sim, d, &mut next_id, boot, true, liveness, &root))?;
        sim.advance(Duration::from_nanos(GRACE_NS + 2_000_000_000));
        map_r(compact_all_r(&mut sim, d, &mut next_id, boot, true, liveness, &root))?;

        let seg_x_path = seg_file(d, seg_x_id);
        assert!(!sim.exists(&seg_x_path), "setup: seg-X must be unlinked before rematerialize");

        let prior_expected = std::vec![(k_anchor, p_anchor)];
        let carry_expected = std::vec![(k1, p1), (k2, p2)];

        // Start A's commit (`carry()` -> `already_named` -> flip detects unlinked -> `start_materialize`).
        let mut a_fx = Vec::new_in(Global);
        let mut done: Vec<Completion> = Vec::new_in(Global);
        let wall = sim.wall_ns();
        proc_a
            .commit(&[], wall, &mut a_fx)
            .map_err(|why| broke_m(RematBroken::Store { doing: "proc A start commit", why }))?;

        match fault_mode {
            // Fault mode 0: fail syncs right as rematerialization starts (`materialize_rounds > 0`).
            0 => {
                let mut remat_started = false;
                let mut step = 0u32;
                for _ in 0..50_000u32 {
                    if proc_a.materialize_rounds() > 0 && !remat_started {
                        remat_started = true;
                        sim.fail_syncs(dir(d));
                    }
                    if !a_fx.is_empty() {
                        sim.submit(&mut a_fx);
                    }
                    if proc_a.broken().is_some() {
                        break;
                    }
                    if proc_a.ready() && a_fx.is_empty() && sim.in_flight() == 0 {
                        return Err(broke_m(RematBroken::Store {
                            doing: "rematerialize commit must fail when syncs fail",
                            why: StoreError::Unfinished { what: "commit succeeded despite fail_syncs" },
                        }));
                    }
                    let now = sim.now();
                    sim.poll(&mut done, Deadline::after(now, Duration::from_secs(60)));
                    let wall = sim.wall_ns();
                    for c in done.drain(..) {
                        step = step.saturating_add(1);
                        if proc_a.owns(c.tag) {
                            proc_a.complete(c, wall, &mut a_fx);
                        }
                    }
                }
                assert!(remat_started, "proc A must enter rematerialization");
                drop(proc_a);
                // `Sim::fail_syncs` persists until a crash/reboot (`sim.crash()`).
                sim.crash();
                let next_boot = boot + 1;
                if sim.exists(&seg_x_path) {
                    check_canonical_on_disk(&sim, &seg_x_path, expected_x_len, expected_x_desc.digest, step)?;
                }
                tape.reached("remat_sync_failed");
                open_and_check_durable_oracle(
                    &mut sim,
                    d,
                    &mut next_id,
                    next_boot,
                    liveness,
                    &prior_expected,
                    Some(("r.a", &carry_expected)),
                    "after rematerialize sync failure",
                    &root,
                )?;
            }

            // Fault mode 1: crash (power cut or SIGKILL) mid-rematerialization at tape-driven `cut_step`.
            1 => {
                let mut remat_started = false;
                let mut remat_steps = 0u32;
                let mut rename_submitted = false;
                let mut rename_completed = false;
                for _ in 0..50_000u32 {
                    if proc_a.materialize_rounds() > 0 {
                        remat_started = true;
                    }
                    for eff in &a_fx {
                        if let Effect::RenameUnsynced { to, .. } = eff
                            && *to == seg_x_path
                        {
                            rename_submitted = true;
                        }
                    }
                    if !a_fx.is_empty() {
                        sim.submit(&mut a_fx);
                    }
                    if remat_started && !rename_submitted && sim.exists(&seg_x_path) {
                        return Err(broke_m(RematBroken::CanonicalExistsBeforeRename {
                            step: remat_steps,
                            len: sim.contents(&seg_x_path).len(),
                        }));
                    }
                    if let Some(why) = proc_a.broken() {
                        return Err(broke_m(RematBroken::Store { doing: "remat step", why: why.clone() }));
                    }
                    if (remat_started && remat_steps >= cut_step)
                        || (proc_a.ready() && a_fx.is_empty() && sim.in_flight() == 0)
                    {
                        break;
                    }
                    let now = sim.now();
                    sim.poll(&mut done, Deadline::after(now, Duration::from_secs(60)));
                    let wall = sim.wall_ns();
                    for c in done.drain(..) {
                        if remat_started {
                            remat_steps = remat_steps.saturating_add(1);
                        }
                        if matches!(c.done, blaze_core::Done::Renamed) && rename_submitted {
                            rename_completed = true;
                        }
                        if proc_a.owns(c.tag) {
                            proc_a.complete(c, wall, &mut a_fx);
                        }
                        if remat_started && !rename_submitted && sim.exists(&seg_x_path) {
                            return Err(broke_m(RematBroken::CanonicalExistsBeforeRename {
                                step: remat_steps,
                                len: sim.contents(&seg_x_path).len(),
                            }));
                        }
                        if remat_started && remat_steps >= cut_step {
                            break;
                        }
                    }
                }
                assert!(
                    remat_started,
                    "proc A must enter rematerialization before crash (materialize_rounds={}, carried={}, what={}, broken={:?})",
                    proc_a.materialize_rounds(),
                    proc_a.carried(),
                    proc_a.what(),
                    proc_a.broken(),
                );
                drop(proc_a);
                let next_boot = if power_cut {
                    sim.crash();
                    boot + 1
                } else {
                    sim.processes_died();
                    boot
                };
                if rename_completed {
                    tape.reached("remat_crash_after_rename");
                } else {
                    tape.reached("remat_crash_before_rename");
                }
                if sim.exists(&seg_x_path) {
                    // On SIGKILL (`!power_cut`), Process B's unlink cannot roll back, so
                    // `seg_x_path` MUST NOT exist before `RenameUnsynced`. On a power cut, B's
                    // post-flip unsynced `Remove` may legitimately roll back and restore the old
                    // durable `seg-X` — which MUST still be at full length & valid digest!
                    if !power_cut && !rename_completed {
                        return Err(broke_m(RematBroken::CanonicalExistsBeforeRename {
                            step: remat_steps,
                            len: sim.contents(&seg_x_path).len(),
                        }));
                    }
                    check_canonical_on_disk(&sim, &seg_x_path, expected_x_len, expected_x_desc.digest, remat_steps)?;
                }
                open_and_check_durable_oracle(
                    &mut sim,
                    d,
                    &mut next_id,
                    next_boot,
                    liveness,
                    &prior_expected,
                    Some(("r.a", &carry_expected)),
                    "after mid-rematerialize crash",
                    &root,
                )?;
            }

            // Fault mode 2: complete durable rematerialization commit, then hit immediate power cut.
            _ => {
                map_r(settle_r(&mut sim, &mut proc_a, &mut a_fx, "remat durable commit"))?;
                assert!(proc_a.materialize_rounds() > 0, "durable remat commit must enter materialize_already_named");
                match proc_a.take_committed() {
                    Some(Ok(_)) => {}
                    Some(Err(why)) => return Err(broke_m(RematBroken::Store { doing: "remat durable commit", why })),
                    None => return Err(broke_m(RematBroken::Stalled { doing: "remat durable commit", phase: "no outcome" })),
                }
                drop(proc_a);
                sim.crash();
                let next_boot = boot + 1;
                if sim.exists(&seg_x_path) {
                    check_canonical_on_disk(&sim, &seg_x_path, expected_x_len, expected_x_desc.digest, 0)?;
                }
                let mut all_expected = prior_expected;
                all_expected.extend(carry_expected);
                tape.reached("remat_durable_power_cut");
                open_and_check_durable_oracle(
                    &mut sim,
                    d,
                    &mut next_id,
                    next_boot,
                    liveness,
                    &all_expected,
                    None,
                    "after durable rematerialize power cut",
                    &root,
                )?;
            }
        }
    } else {
        // Scenario 1: `CommitDurability::Unsynced` compaction (`named_copy`) produces identical
        // bytes to an already-durable non-candidate segment `seg_same`, renames `temp -> seg_same`,
        // and suffers a power cut BEFORE flipping. Because `Synced::not_durable` forces
        // `Effect::Barrier(temp)` before `RenameUnsynced` independently of commit durability,
        // `seg_same` (still named by the prior durable manifest) MUST survive intact!
        let liveness = Liveness::Reached;
        let k_same = key_of(8950);
        let k_junk = key_of(8951);
        let k_anchor = key_of(8952);
        let p_same = payload_of(8950, 1024);
        let p_junk_big = payload_of(8951, 9_000);
        let p_anchor = payload_of(8952, 1024);
        let small_tiers = Tiers::planted(2048, TierPlant::None);

        let refs_same = [(RecordRef { key: k_same.0, tag: TAG }, p_same.as_slice())];
        let mut expected_same_bytes = Default::default();
        let expected_same_desc = format::seal_segment(Namespace::LOCAL, &refs_same, &mut expected_same_bytes).expect("seal seg_same");
        let expected_same_len = expected_same_bytes.len() as u64;

        let d = "plain-unsynced-rename-cut";
        let mut sim = Sim::new(seed ^ 0x55aa_1357, Faults::default());
        let mut next_id = 1u64;

        // Durable setup: commit `seg_same`, root `"r.same"`, and `seg_sparse` (`{k_same, k_junk}`).
        let mut w1 = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, Plant::None, &root))?;
        let mut w2 = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, Plant::None, &root))?;
        w1.put(k_same, Namespace::LOCAL, TAG, &p_same).map_err(|e| broke_m(RematBroken::Store { doing: "w1 put", why: e.into_store(TAG) }))?;
        w1.release_lease();
        let seg_same = map_r(commit_r(&mut sim, &mut w1, "w1 durable commit"))?.expect("seg_same committed");

        {
            let mut w3 = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, Plant::None, &root))?;
            w3.put(k_anchor, Namespace::LOCAL, TAG, &p_anchor).map_err(|e| broke_m(RematBroken::Store { doing: "w3 put", why: e.into_store(TAG) }))?;
            w3.root_for("r.same", &[k_same, k_anchor], ROOT_LIFE_NS).map_err(|why| broke_m(RematBroken::Store { doing: "root same", why }))?;
            w3.release_lease();
            map_r(commit_r(&mut sim, &mut w3, "w3 durable root"))?;
        }

        w2.put(k_same, Namespace::LOCAL, TAG, &p_same).map_err(|e| broke_m(RematBroken::Store { doing: "w2 put same", why: e.into_store(TAG) }))?;
        w2.put(k_junk, Namespace::LOCAL, TAG, &p_junk_big).map_err(|e| broke_m(RematBroken::Store { doing: "w2 put junk", why: e.into_store(TAG) }))?;
        w2.release_lease();
        let seg_sparse = map_r(commit_r(&mut sim, &mut w2, "w2 durable commit"))?.expect("seg_sparse committed");
        assert_ne!(seg_same, seg_sparse);

        for g in 0..(WINDOW as u32 + 2) {
            let mut w = map_r(open_r(&mut sim, d, &mut next_id, boot, true, liveness, Plant::None, &root))?;
            w.root_for("r.same", &[k_same, k_anchor], ROOT_LIFE_NS + u64::from(g + 1) * 1_000_000)
                .map_err(|why| broke_m(RematBroken::Store { doing: "age renew", why }))?;
            w.release_lease();
            map_r(commit_r(&mut sim, &mut w, "age renew commit"))?;
        }

        // Now open Compactor A with `durable: false` (`CommitDurability::Unsynced`)!
        let mut gc_a = {
            let n = next_id;
            next_id += 1;
            let mut s = Plain::tiered(cfg(d, n, boot, false, liveness, &root), &root, plant, small_tiers, MERGE_BUFFER, INDEX_CHUNK);
            let mut fx = Vec::new_in(Global);
            s.open_whole(&mut fx);
            map_r(settle_r(&mut sim, &mut s, &mut fx, "open unsynced gc_a"))?;
            s.handed();
            s
        };
        let seg_same_path = seg_file(d, seg_same);
        let mut a_fx = Vec::new_in(Global);
        let mut done: Vec<Completion> = Vec::new_in(Global);
        assert!(gc_a.compact(&mut a_fx), "unsynced gc_a must start compacting seg_sparse");

        // Drive `gc_a` until `RenameUnsynced { to: seg_same_path }` completes, then crash BEFORE flip!
        let mut rename_submitted = false;
        let mut rename_completed = false;
        let mut step = 0u32;
        for _ in 0..20_000u32 {
            for eff in &a_fx {
                if let Effect::RenameUnsynced { to, .. } = eff
                    && *to == seg_same_path
                {
                    rename_submitted = true;
                }
            }
            if !a_fx.is_empty() {
                sim.submit(&mut a_fx);
            }
            if let Some(why) = gc_a.broken() {
                return Err(broke_m(RematBroken::Store { doing: "unsynced gc_a", why: why.clone() }));
            }
            if rename_completed || (gc_a.ready() && a_fx.is_empty() && sim.in_flight() == 0) {
                break;
            }
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(60)));
            let wall = sim.wall_ns();
            for c in done.drain(..) {
                step = step.saturating_add(1);
                if matches!(c.done, blaze_core::Done::Renamed) && rename_submitted {
                    rename_completed = true;
                }
                if gc_a.owns(c.tag) {
                    gc_a.complete(c, wall, &mut a_fx);
                }
                if rename_completed {
                    break;
                }
            }
        }
        assert!(rename_completed, "unsynced gc_a must complete RenameUnsynced onto seg_same");

        // Power cut immediately after `RenameUnsynced`, BEFORE `gc_a` flips!
        drop(gc_a);
        sim.crash();
        let next_boot = boot + 1;

        check_canonical_on_disk(&sim, &seg_same_path, expected_same_len, expected_same_desc.digest, step)?;
        tape.reached("unsynced_named_copy_power_cut");
        open_and_check_durable_oracle(
            &mut sim,
            d,
            &mut next_id,
            next_boot,
            liveness,
            &[(k_same, p_same), (k_anchor, p_anchor)],
            None,
            "after unsynced named_copy power cut",
            &root,
        )?;
    }

    Ok(())
}

/// The invariant: stale-writer rematerialization (`start_materialize` / `MapCopyStream`) survives
/// sync failures and crashes (power cut or SIGKILL) at any step, and staged `RenameUnsynced` onto
/// canonical `seg-<id>` ALWAYS barriers its temporary file independently of commit durability so
/// an `Unsynced` compaction copy never corrupts an existing durable segment on power loss.
#[test]
fn rematerialize_and_unsynced_rename_survive_crashes_and_sync_failures() {
    blaze_sim::check(
        SimConfig::cases(96).must_reach(REMAT_REACH),
        |tape| remat_and_unsynced_rename_history(tape, RematPlant::None),
    );
}

/// Planted-bug controls (rules 23, 43, 53): proves the DST oracle catches `Plant::SkipDataSync`,
/// `Plant::DirectCanonicalWrite`, and `Plant::UnsyncedRenameSkipsBarrier`.
#[test]
fn the_oracle_catches_rematerialize_and_unsynced_rename_ordering_bugs() {
    blaze_sim::controls(SimConfig::cases(96), remat_and_unsynced_rename_history);
}
