//! Issue #3074 DST: ENOSPC mid-commit atomicity + concurrent & cross-version GC safety (Rule 43).
//!
//! Proves the two durability invariants behind Issue #3074 (`store: a cached answer can name a
//! record the store does not hold`) under `blaze_sim::check` + `blaze_core::sim::Sim`:
//!
//! 1. **ENOSPC mid-commit & power-cut crash atomicity:** injecting `Sim::fill` (ENOSPC) and
//!    `Sim::crash` across every step of commit (small coalesced segments, large multi-piece staged
//!    segments, manifest log append, head slot flip) NEVER leaves an answer root or fate group
//!    naming a record the store does not hold, and reboot recovery (`Driven::unroot_holed_par`)
//!    drops any holed fate group atomically whole.
//! 2. **Concurrent & cross-version `blaze gc --background` safety:**
//!    - A lazy or eager writer renewing unchanged answer shards via `renew_root` (`Renewed::Fresh`
//!      or `Renewed::Extended` / `renew_only: true`) or `set_root` (`fresh`) while concurrent
//!      over-budget GC evicts the fate group and sweeps its segments NEVER publishes a half-rooted
//!      answer missing its renewed shards or their swept records.
//!    - When another blaze version sharing one home writes a live manifest root whose record carries
//!      an unknown/foreign tag outside `{TagReach::RootKeys, TagReach::Indexes}`, GC protects that
//!      root and disables pruning/sweeping so ZERO records reachable from the foreign version's root
//!      are ever deleted.
//!
//! Planted-bug controls (Rule 23, Rule 43, Rule 53):
//! - [`the_oracle_catches_enospc_writing_root_before_segment`] (`EnospcPlant::RootBeforeSegment`)
//! - [`the_oracle_catches_renew_dropping_evicted_root`] (`Plant::RenewDropsEvictedRoot`)
//! - [`the_oracle_catches_gc_ignoring_foreign_root`] (`Plant::GcIgnoresForeignRoot`)
//! - [`the_oracle_catches_holed_roots_splitting_fate_group`] (`Plant::HoledRootsSplitFate`)

use core::fmt;
use core::time::Duration;
use std::alloc::Global;
use std::collections::{BTreeMap, BTreeSet};

use blaze_core::sim::{Faults, Sim};
use blaze_core::wait::Deadline;
use blaze_core::{Driver, Effect, FileName};
use blaze_ids::ContentId;
use blaze_keyed::kind::{Namespace, Tag, TagReach, reach_of};
use blaze_keyed::store::StoreError;
use blaze_mem::Frame;
use blaze_sim::{Broken, Config as SimConfig, Tape};

use super::core::{
    CommitRootMap, GRACE_NS, LEASE_NS, Liveness, LockStep, Plain, PlainConfig, Plant, ROOT_LIFE_NS,
    Renewed, TAGS, TOUCH_NS,
};
use super::settings::Settings;
use super::test_root;
use crate::{Key, must_ok, must_some};

const PAYLOAD_TAG: Tag = Tag(1);
/// A future/foreign blaze version's reserved root tag outside `ReservedTag::ALL` (`reach_of` == `Opaque`).
const FOREIGN_ROOT_TAG: Tag = Tag(u16::MAX - 20);
const DIR_NAME: &str = "enospc_gc";
const MINUTE: Duration = Duration::from_secs(60);
const HOUR: Duration = Duration::from_secs(3600);

/// Why `enospc_gc_tests` intentionally ignores expected ENOSPC / power-cut errors.
#[derive(Clone, Copy)]
enum Ignore {
    /// Expected ENOSPC or power-cut failure during the fault-injected commit step; the recovery
    /// oracle verifies disk integrity right after.
    FaultedCommit,
    /// Expected commit refusal (e.g. `SweptUnder`) when concurrent GC swept a record that cannot
    /// be carried; refusing a commit is sound and the oracle verifies disk integrity right after.
    RefusedCommit,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::FaultedCommit => "faulted-commit: ENOSPC or simulated power cut expected during fault-injected commit; oracle checks recovery next",
            Ignore::RefusedCommit => "refused-commit: safe commit refusal under concurrent GC; oracle verifies zero dangling roots next",
        }
    }
}

#[derive(Debug)]
enum IssueBroken {
    Store { doing: &'static str, why: StoreError },
    Stalled { doing: &'static str, phase: &'static str },
    DanglingRoot { step: &'static str, root: String, key: ContentId },
    DanglingIndex { step: &'static str, root: String, index: ContentId },
    BadIndexTag { step: &'static str, root: String, index: ContentId, tag: Tag },
    DanglingRecord { step: &'static str, root: String, key: ContentId },
    CorruptPayload { step: &'static str, root: String, id: u32 },
    SplitFateGroup { step: &'static str, head: String, missing_member: String },
    ForeignRootEvicted { step: &'static str, root: String },
    ForeignRecordDeleted { step: &'static str, root: String, key: ContentId },
    RolledBackNewerRoot { step: &'static str, root: String, expected: ContentId, actual: ContentId },
    SpuriousPointerSweptUnder { step: &'static str, key: ContentId, segment: u64 },
}

impl fmt::Display for IssueBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IssueBroken::Store { doing, why } => write!(f, "{doing}: {why}"),
            IssueBroken::Stalled { doing, phase } => write!(f, "{doing}: stalled in phase {phase}"),
            IssueBroken::DanglingRoot { step, root, key } => write!(f, "{step}: root {root} names missing record {key:?}"),
            IssueBroken::DanglingIndex { step, root, index } => write!(f, "{step}: root {root} names missing index {index:?}"),
            IssueBroken::BadIndexTag { step, root, index, tag } => write!(f, "{step}: root {root} index {index:?} has non-index tag {tag:?}"),
            IssueBroken::DanglingRecord { step, root, key } => write!(f, "{step}: root {root} reaches missing record {key:?}"),
            IssueBroken::CorruptPayload { step, root, id } => write!(f, "{step}: root {root} record {id} bytes disagreed"),
            IssueBroken::SplitFateGroup { step, head, missing_member } => write!(f, "{step}: fate head {head} live while sibling {missing_member} is missing"),
            IssueBroken::ForeignRootEvicted { step, root } => write!(f, "{step}: foreign root {root} evicted"),
            IssueBroken::ForeignRecordDeleted { step, root, key } => write!(f, "{step}: foreign root {root} record {key:?} deleted"),
            IssueBroken::RolledBackNewerRoot { step, root, expected, actual } => {
                write!(f, "{step}: pure renew_root rolled back newer root {root} from {expected:?} to stale {actual:?}")
            }
            IssueBroken::SpuriousPointerSweptUnder { step, key, segment } => {
                write!(f, "{step}: concurrent tier merge of live pointer {key:?} (retired seg {segment:016x}) caused spurious SweptUnder")
            }
        }
    }
}

type SimResult<T> = Result<T, Broken<IssueBroken>>;

fn broke(why: IssueBroken) -> Broken<IssueBroken> {
    Broken::Oracle(why)
}

fn dir() -> FileName {
    must_some(FileName::new(DIR_NAME), "dir name")
}

fn key_of(id: u32) -> Key {
    Key(ContentId::of("issue-3074-dst-key", &id.to_le_bytes()))
}

fn payload_of(id: u32, len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    let seed = id.wrapping_mul(2654435761);
    for i in 0..len {
        out.push(((seed.wrapping_add(must_ok(u32::try_from(i), "payload index fits in u32") * 31)) & 0xff).to_le_bytes()[0]);
    }
    out
}

fn cfg<A: core::alloc::Allocator + Clone>(n: u64, boot: u64, durable: bool, cap_bytes: u64, alloc: A) -> PlainConfig<A> {
    let settings = Settings::default();
    PlainConfig {
        dir: dir(),
        tags: (n + 1) * TAGS,
        cap_bytes,
        boot,
        nonce: 70_000 + n,
        durable,
        machine: PlainConfig::empty_machine(alloc.clone()),
        writes: settings.writes(alloc.clone()),
        reads: settings.reads(alloc),
        liveness: Liveness::Reached,
        lock_step: LockStep::Backoff,
    }
}

fn open_proc<'f>(
    sim: &mut Sim,
    next_id: &mut u64,
    boot: u64,
    durable: bool,
    cap_bytes: u64,
    eager: bool,
    plant: Plant,
    root: &'f Frame,
) -> SimResult<Plain<&'f Frame>> {
    let n = *next_id;
    *next_id += 1;
    let mut store = Plain::planted(cfg(n, boot, durable, cap_bytes, root), root, plant);
    let mut effects = Vec::new_in(Global);
    if eager {
        store.open_whole(&mut effects);
    } else {
        store.open(&mut effects);
    }
    let ok = settle_cut(sim, &mut store, &mut effects, None, "open")?;
    if !ok {
        let why = store.broken().cloned().unwrap_or(StoreError::Unfinished { what: "open" });
        return Err(broke(IssueBroken::Store { doing: "open", why }));
    }
    store.handed();
    Ok(store)
}

fn put_tracked(
    store: &mut Plain<&Frame>,
    id: u32,
    len: usize,
    model: &mut BTreeMap<[u8; 32], (u32, Vec<u8>)>,
) -> SimResult<Key> {
    let k = key_of(id);
    let bytes = payload_of(id, len);
    model.entry(k.0.0).or_insert_with(|| (id, bytes.clone()));
    if let Err(why) = store.put(k, Namespace::LOCAL, PAYLOAD_TAG, &bytes) {
        return Err(broke(IssueBroken::Store { doing: "put_tracked", why: why.into_store(PAYLOAD_TAG) }));
    }
    Ok(k)
}

fn commit_ok(sim: &mut Sim, store: &mut Plain<&Frame>, doing: &'static str) -> SimResult<()> {
    let mut effects = Vec::new_in(Global);
    let wall = sim.wall_ns();
    if let Err(why) = store.commit(&[], wall, &mut effects) {
        return Err(broke(IssueBroken::Store { doing, why }));
    }
    let settled = settle_cut(sim, store, &mut effects, None, doing)?;
    if !settled {
        let why = store.broken().cloned().unwrap_or(StoreError::Unfinished { what: doing });
        return Err(broke(IssueBroken::Store { doing, why }));
    }
    match store.take_committed() {
        Some(Ok(_)) => Ok(()),
        Some(Err(why)) => Err(broke(IssueBroken::Store { doing, why })),
        None => Err(broke(IssueBroken::Stalled { doing, phase: "no commit outcome" })),
    }
}

/// Strict transitive manifest + fate-group + foreign-root oracle.
/// Opens a fresh whole reader (`Plant::None`) on disk and asserts:
/// 1. Every unexpired root, every index it names, and every leaf record it reaches is readable
///    with exact payload equality against `model` (ZERO `AnswerGone` / `InputWhy::Absent`).
/// 2. For every expected answer fate group `(head, members)`: either ALL members are live or
///    NONE are live (never a half-rooted answer missing a `.reach.*` or `.answer` sibling).
/// 3. Every live foreign-version root `(name, target_keys)` is still present and ALL of its
///    referenced records are still readable.
fn verify_oracle(
    sim: &mut Sim,
    next_id: &mut u64,
    boot: u64,
    model: &BTreeMap<[u8; 32], (u32, Vec<u8>)>,
    fate_groups: &[(&str, &[&str])],
    foreign_roots: &[(&str, &[Key])],
    step: &'static str,
    root: &Frame,
) -> SimResult<()> {
    let reader = open_proc(sim, next_id, boot, false, u64::MAX, true, Plant::None, root)?;
    let now = sim.wall_ns();
    let mut live_names: BTreeSet<String> = BTreeSet::new();

    for (name, root_key, exp) in reader.roots_expiring() {
        if exp <= now {
            continue;
        }
        live_names.insert(name.clone());
        let Some(got_root) = reader.get(&root_key) else {
            return Err(broke(IssueBroken::DanglingRoot { step, root: name, key: root_key.0 }));
        };
        match reach_of(got_root.tag) {
            TagReach::Indexes => {
                for idx_chunk in got_root.bytes.chunks_exact(32) {
                    let Some(&raw) = crate::prefix::<32>(idx_chunk) else { continue };
                    let idx_key = Key(ContentId(raw));
                    let Some(got_idx) = reader.get(&idx_key) else {
                        return Err(broke(IssueBroken::DanglingIndex { step, root: name, index: idx_key.0 }));
                    };
                    if reach_of(got_idx.tag) != TagReach::IndexKeys {
                        return Err(broke(IssueBroken::BadIndexTag { step, root: name, index: idx_key.0, tag: got_idx.tag }));
                    }
                    for rec_chunk in got_idx.bytes.chunks_exact(32) {
                        let Some(&rec_raw) = crate::prefix::<32>(rec_chunk) else { continue };
                        let rec_key = Key(ContentId(rec_raw));
                        let Some(got_rec) = reader.get(&rec_key) else {
                            return Err(broke(IssueBroken::DanglingRecord { step, root: name, key: rec_key.0 }));
                        };
                        if let Some((id, expected)) = model.get(&rec_raw) {
                            if got_rec.bytes != expected.as_slice() {
                                return Err(broke(IssueBroken::CorruptPayload { step, root: name, id: *id }));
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
                        return Err(broke(IssueBroken::DanglingRecord { step, root: name, key: rec_key.0 }));
                    };
                    if let Some((id, expected)) = model.get(&rec_raw) {
                        if got_rec.bytes != expected.as_slice() {
                            return Err(broke(IssueBroken::CorruptPayload { step, root: name, id: *id }));
                        }
                    }
                }
            }
            TagReach::Opaque | TagReach::IndexKeys | TagReach::Target => {}
        }
    }

    for &(head, members) in fate_groups {
        if live_names.contains(head) {
            for &member in members {
                if !live_names.contains(member) {
                    return Err(broke(IssueBroken::SplitFateGroup {
                        step,
                        head: head.to_owned(),
                        missing_member: member.to_owned(),
                    }));
                }
            }
        }
    }

    for &(fname, keys) in foreign_roots {
        if !live_names.contains(fname) {
            return Err(broke(IssueBroken::ForeignRootEvicted { step, root: fname.to_owned() }));
        }
        for k in keys {
            if reader.get(k).is_none() {
                return Err(broke(IssueBroken::ForeignRecordDeleted {
                    step,
                    root: fname.to_owned(),
                    key: k.0,
                }));
            }
        }
    }
    Ok(())
}

/// Drives `store` through `sim` stopping early after `cut_after` completions when `Some`.
/// Returns `Ok(true)` if `store` settled cleanly, `Ok(false)` if it broke or was cut.
fn settle_cut(
    sim: &mut Sim,
    store: &mut Plain<&Frame>,
    effects: &mut Vec<Effect>,
    cut_after: Option<u32>,
    doing: &'static str,
) -> SimResult<bool> {
    let mut done = Vec::new_in(Global);
    let mut seen = 0u32;
    for _ in 0..200_000u32 {
        if !effects.is_empty() {
            sim.submit(effects);
        }
        if store.broken().is_some() {
            return Ok(false);
        }
        if store.ready() && effects.is_empty() {
            return Ok(true);
        }
        let now = sim.now();
        sim.poll(&mut done, Deadline::after(now, Duration::from_secs(3600)));
        let wall = sim.wall_ns();
        for c in done.drain(..) {
            if store.owns(c.tag) {
                store.complete(c, wall, effects);
                seen = seen.saturating_add(1);
                if cut_after.is_some_and(|limit| seen >= limit) {
                    return Ok(false);
                }
            }
        }
    }
    Err(broke(IssueBroken::Stalled { doing, phase: store.what() }))
}

/// Runs post-reboot recovery matching `Driven::unroot_holed_par`: opens the store whole,
/// unroots any `holed_roots()` (entire fate group atomically unless `Plant::HoledRootsSplitFate`),
/// and commits the cleanup. Returns whether any unsealed segments were lost on open.
fn recover_unroot_holed(
    sim: &mut Sim,
    next_id: &mut u64,
    boot: u64,
    durable: bool,
    plant: Plant,
    root: &Frame,
) -> SimResult<bool> {
    let mut recovered = open_proc(sim, next_id, boot, durable, u64::MAX, true, plant, root)?;
    let had_lost = !recovered.report().lost.is_empty();
    if had_lost {
        with alloc = blaze_own::Alloc::of(root) {
            let holed = recovered.holed_roots();
            if !holed.is_empty() {
                for name in holed.iter() {
                    recovered.unroot(name);
                }
                commit_ok(sim, &mut recovered, "unroot holed fate groups")?;
            }
        }
    }
    Ok(had_lost)
}

// =================================================================================================
// DST 1: ENOSPC mid-commit + crash tears across every commit step (small & large segments)
// =================================================================================================

fn run_enospc_commit_case(tape: &Tape, root_before_segment: bool, core_plant: Plant, root: &Frame) -> SimResult<()> {
    let seed = tape.next_u64("sim seed");
    let durable = tape.coin("durable");
    let large_seg = tape.coin("large multi-piece segment");
    let crash_mid_enospc = tape.coin("power cut during enospc commit");
    let room_choice = tape.below(6, "disk room bucket");
    let cut_after = tape.int_in(1..=12, "cut completion");

    let mut sim = Sim::new(seed, Faults::default());
    let mut boot = 1u64;
    let mut next_id = 1u64;
    let mut model: BTreeMap<[u8; 32], (u32, Vec<u8>)> = BTreeMap::new();

    let head = "engine.ws0";
    let answer = "engine.ws0.answer";
    let r0 = "engine.ws0.reach.00";
    let r1 = "engine.ws0.reach.01";
    let rdelta = "engine.ws0.reach.delta";
    let members: [&str; 4] = [answer, r0, r1, rdelta];
    let groups: [(&str, &[&str]); 1] = [(head, &members)];

    // Step 1: Seed a valid V1 answer fate group with space available.
    {
        let mut s = open_proc(&mut sim, &mut next_id, boot, durable, u64::MAX, true, Plant::None, root)?;
        let ptr_v1 = put_tracked(&mut s, 1, 256, &mut model)?;
        let ans_v1 = put_tracked(&mut s, 2, 256, &mut model)?;
        let f0 = put_tracked(&mut s, 10, 512, &mut model)?;
        let f1 = put_tracked(&mut s, 11, 512, &mut model)?;
        let idx_ans = s.index(&[ans_v1]).map_err(|why| broke(IssueBroken::Store { doing: "idx_ans v1", why }))?;
        let idx_0 = s.index(&[f0]).map_err(|why| broke(IssueBroken::Store { doing: "idx_0 v1", why }))?;
        let idx_1 = s.index(&[f1]).map_err(|why| broke(IssueBroken::Store { doing: "idx_1 v1", why }))?;
        s.root_for(head, &[ptr_v1], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root head v1", why }))?;
        s.root_through(answer, &[idx_ans], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root ans v1", why }))?;
        s.root_through(r0, &[idx_0], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root r0 v1", why }))?;
        s.root_through(r1, &[idx_1], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root r1 v1", why }))?;
        s.root_through(rdelta, &[], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root rdelta v1", why }))?;
        s.release_lease();
        commit_ok(&mut sim, &mut s, "seed v1")?;
    }

    // Step 2: Fill disk to a tight byte room so V2 commit hits ENOSPC mid-segment, mid-log, or mid-slot!
    let rec_len = if large_seg { 48 * 1024 } else { 1024 };
    let room: u64 = match room_choice {
        0 => 0,
        1 => 256,
        2 => 2_048,
        3 => 16_384,
        4 => 64_000,
        5.. => 128_000,
    };
    sim.fill(dir(), room);

    {
        let mut s = open_proc(&mut sim, &mut next_id, boot, durable, u64::MAX, true, core_plant, root)?;
        if large_seg {
            // Force multi-piece temp+rename path cleanly within the test's small buffers.
            s.set_commit_piece_bytes(8 * 1024);
        }
        let ptr_v2 = key_of(100);
        let ans_v2 = key_of(101);
        let f2 = key_of(102);
        let f3 = key_of(103);
        let put_all_payloads = |s: &mut Plain<&Frame>, model: &mut BTreeMap<[u8; 32], (u32, Vec<u8>)>| {
            for (id, k, sz) in [(100, ptr_v2, 256), (101, ans_v2, 256), (102, f2, rec_len), (103, f3, rec_len)] {
                let bytes = payload_of(id, sz);
                model.entry(k.0.0).or_insert_with(|| (id, bytes.clone()));
                if let Err(why) = s.put(k, Namespace::LOCAL, PAYLOAD_TAG, &bytes) {
                    bstd::error::ignored(why, Ignore::FaultedCommit);
                }
            }
        };
        if root_before_segment {
            // Planted-bug control: commit roots + index records FIRST (before payload segment) so
            // hitting ENOSPC on the payload commit leaves dangling answer records on disk!
            match (s.index(&[ans_v2]), s.index(&[f2, f3])) {
                (Ok(idx_ans), Ok(idx_d)) => {
                    if let Err(why) = s.root_for(head, &[ptr_v2], ROOT_LIFE_NS) {
                        bstd::error::ignored(why, Ignore::FaultedCommit);
                    }
                    if let Err(why) = s.root_through(answer, &[idx_ans], ROOT_LIFE_NS) {
                        bstd::error::ignored(why, Ignore::FaultedCommit);
                    }
                    if let Err(why) = s.root_through(rdelta, &[idx_d], ROOT_LIFE_NS) {
                        bstd::error::ignored(why, Ignore::FaultedCommit);
                    }
                }
                (Err(e), Ok(_)) | (Ok(_), Err(e)) => bstd::error::ignored(e, Ignore::FaultedCommit),
                (Err(e1), Err(e2)) => {
                    bstd::error::ignored(e1, Ignore::FaultedCommit);
                    bstd::error::ignored(e2, Ignore::FaultedCommit);
                }
            }
            let mut effects = Vec::new_in(Global);
            let wall = sim.wall_ns();
            if let Err(why) = s.commit(&[], wall, &mut effects) {
                bstd::error::ignored(why, Ignore::FaultedCommit);
            } else {
                let ok = settle_cut(&mut sim, &mut s, &mut effects, None, "planted root-first commit")?;
                if ok {
                    if let Some(Err(why)) = s.take_committed() {
                        bstd::error::ignored(why, Ignore::FaultedCommit);
                    }
                }
            }
            // Now try to write the payload records in a second commit under the tight ENOSPC room.
            if s.broken().is_none() {
                put_all_payloads(&mut s, &mut model);
                s.release_lease();
                let mut effects = Vec::new_in(Global);
                let wall = sim.wall_ns();
                if let Err(why) = s.commit(&[], wall, &mut effects) {
                    bstd::error::ignored(why, Ignore::FaultedCommit);
                    tape.reached("enospc hit during commit");
                } else {
                    let cut = if crash_mid_enospc { Some(cut_after) } else { None };
                    let ok = settle_cut(&mut sim, &mut s, &mut effects, cut, "planted payload commit")?;
                    if !ok {
                        tape.reached("enospc hit during commit");
                    } else if let Some(Err(why)) = s.take_committed() {
                        bstd::error::ignored(why, Ignore::FaultedCommit);
                        tape.reached("enospc hit during commit");
                    }
                }
            }
        } else {
            // Production path: payload records + index records + ALL root updates staged into ONE
            // atomic commit (segments written & synced BEFORE manifest/head flip).
            put_all_payloads(&mut s, &mut model);
            match (s.index(&[ans_v2]), s.index(&[f2, f3])) {
                (Ok(idx_ans), Ok(idx_d)) => {
                    if let Err(why) = s.root_for(head, &[ptr_v2], ROOT_LIFE_NS) {
                        bstd::error::ignored(why, Ignore::FaultedCommit);
                    }
                    if let Err(why) = s.root_through(answer, &[idx_ans], ROOT_LIFE_NS) {
                        bstd::error::ignored(why, Ignore::FaultedCommit);
                    }
                    if let Err(why) = s.root_through(rdelta, &[idx_d], ROOT_LIFE_NS) {
                        bstd::error::ignored(why, Ignore::FaultedCommit);
                    }
                }
                (Err(e), Ok(_)) | (Ok(_), Err(e)) => bstd::error::ignored(e, Ignore::FaultedCommit),
                (Err(e1), Err(e2)) => {
                    bstd::error::ignored(e1, Ignore::FaultedCommit);
                    bstd::error::ignored(e2, Ignore::FaultedCommit);
                }
            }
            s.release_lease();
            let mut effects = Vec::new_in(Global);
            let wall = sim.wall_ns();
            if let Err(why) = s.commit(&[], wall, &mut effects) {
                bstd::error::ignored(why, Ignore::FaultedCommit);
                tape.reached("enospc hit during commit");
            } else {
                let cut = if crash_mid_enospc { Some(cut_after) } else { None };
                let ok = settle_cut(&mut sim, &mut s, &mut effects, cut, "enospc v2 commit")?;
                if !ok {
                    tape.reached("enospc hit during commit");
                } else if let Some(Err(why)) = s.take_committed() {
                    bstd::error::ignored(why, Ignore::FaultedCommit);
                    tape.reached("enospc hit during commit");
                }
            }
        }
    }
    if crash_mid_enospc {
        sim.crash();
        boot += 1;
        tape.reached("crashed after enospc");
    }

    // Step 3: Free disk space (`Sim::fill` with unlimited room) and run reboot recovery (`holed_roots`).
    sim.fill(dir(), u64::MAX);
    let _ = recover_unroot_holed(&mut sim, &mut next_id, boot, durable, Plant::None, root)?;

    verify_oracle(&mut sim, &mut next_id, boot, &model, &groups, &[], "after enospc recovery", root)?;
    Ok(())
}

/// The invariant: ENOSPC (`Sim::fill`) and power cuts at any commit step never leave a dangling
/// answer root, dangling index, missing record, or split fate group after recovery.
#[test]
fn enospc_mid_commit_and_crashes_never_leave_dangling_answer_roots() {
    let root = test_root();
    blaze_sim::check(
        SimConfig::cases(128).must_reach(&["enospc hit during commit", "crashed after enospc"]),
        |tape| run_enospc_commit_case(tape, false, Plant::None, &root),
    );
}

blaze_sim::plants! {
    enum EnospcPlant breaks IssueBroken {
        None,
        /// Writing the root before the segment payload under ENOSPC leaves a dangling root/index/record.
        RootBeforeSegment => IssueBroken::DanglingRoot { .. }
            | IssueBroken::DanglingIndex { .. }
            | IssueBroken::DanglingRecord { .. },
    }
}

/// Control (Rule 23, Rule 43): writing the root in a separate commit before the segment payload
/// and hitting ENOSPC on the payload commit leaves a dangling answer root that the oracle catches
/// immediately.
#[test]
fn the_oracle_catches_enospc_writing_root_before_segment() {
    let root = test_root();
    blaze_sim::controls(SimConfig::cases(128), |tape, plant: EnospcPlant| match plant {
        EnospcPlant::None => run_enospc_commit_case(tape, false, Plant::None, &root),
        EnospcPlant::RootBeforeSegment => run_enospc_commit_case(tape, true, Plant::None, &root),
    });
}

// =================================================================================================
// DST 2: Concurrent over-budget GC + renewed/fresh answer shards + cross-version foreign roots
// =================================================================================================

fn run_concurrent_and_cross_version_gc_case(
    tape: &Tape,
    writer_plant: Plant,
    gc_plant: Plant,
    root: &Frame,
) -> SimResult<()> {
    let seed = tape.next_u64("sim seed");
    let writer_eager = tape.coin("writer eager open");
    let use_renew_extended = tape.coin("renew past TOUCH_NS (renew_only)");
    let use_fresh_set_root = tape.coin("fresh set_root shortcut on r1");
    let add_foreign_root = tape.coin("cross-version foreign root present");
    let gc_over_budget = tape.coin("gc over tight budget");
    let gc_past_grace = tape.coin("gc advances past grace before writer commits");

    let mut sim = Sim::new(seed, Faults::default());
    let boot = 1u64;
    let mut next_id = 1u64;
    let mut model: BTreeMap<[u8; 32], (u32, Vec<u8>)> = BTreeMap::new();

    let head = "engine.wt2";
    let answer = "engine.wt2.answer";
    let r0 = "engine.wt2.reach.00";
    let r1 = "engine.wt2.reach.01";
    let rdelta = "engine.wt2.reach.delta";
    let members: [&str; 4] = [answer, r0, r1, rdelta];
    let groups: [(&str, &[&str]); 1] = [(head, &members)];

    // Step 1: Seed Checkout `wt2` with a sharded answer fate group (`head`, `.answer`, `.reach.00`, `.reach.01`, `.reach.delta`).
    let (k_r0_leaf, k_r1_leaf, idx_r1_saved) = {
        let mut s = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
        let ptr_v1 = put_tracked(&mut s, 1, 256, &mut model)?;
        let ans_v1 = put_tracked(&mut s, 2, 256, &mut model)?;
        // Large enough records so tight budget triggers LRU eviction of `engine.wt2`!
        let f_r0 = put_tracked(&mut s, 10, 4096, &mut model)?;
        let f_r1 = put_tracked(&mut s, 11, 4096, &mut model)?;
        let idx_ans = s.index(&[ans_v1]).map_err(|why| broke(IssueBroken::Store { doing: "idx_ans", why }))?;
        let idx_r0 = s.index(&[f_r0]).map_err(|why| broke(IssueBroken::Store { doing: "idx_r0", why }))?;
        let idx_r1 = s.index(&[f_r1]).map_err(|why| broke(IssueBroken::Store { doing: "idx_r1", why }))?;
        s.root_for(head, &[ptr_v1], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root head", why }))?;
        s.root_through(answer, &[idx_ans], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root answer", why }))?;
        s.root_through(r0, &[idx_r0], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root r0", why }))?;
        s.root_through(r1, &[idx_r1], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root r1", why }))?;
        s.root_through(rdelta, &[], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root rdelta", why }))?;
        s.release_lease();
        commit_ok(&mut sim, &mut s, "seed wt2")?;
        (f_r0, f_r1, idx_r1)
    };

    // Optional cross-version foreign root (written by a newer/other blaze binary sharing `~/.blaze`).
    let mut foreign_keys: Vec<Key> = Vec::new();
    let mut foreign_root_list: Vec<(&str, &[Key])> = Vec::new();
    if add_foreign_root {
        sim.advance(MINUTE);
        let mut foreign = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
        let fk0 = put_tracked(&mut foreign, 500, 2048, &mut model)?;
        let fk1 = put_tracked(&mut foreign, 501, 2048, &mut model)?;
        foreign_keys.push(fk0);
        foreign_keys.push(fk1);
        // Simulate another blaze version writing a root whose record has an unknown reserved tag
        // (`FOREIGN_ROOT_TAG`) whose payload encodes its referenced keys in its own format.
        let mut foreign_rec_bytes = Vec::with_capacity(64);
        foreign_rec_bytes.extend_from_slice(&fk0.0.0);
        foreign_rec_bytes.extend_from_slice(&fk1.0.0);
        let foreign_root_key = Key(ContentId::of("foreign-v9-root", &foreign_rec_bytes));
        foreign
            .put(foreign_root_key, Namespace::LOCAL, FOREIGN_ROOT_TAG, &foreign_rec_bytes)
            .map_err(|why| broke(IssueBroken::Store { doing: "put foreign root rec", why: why.into_store(FOREIGN_ROOT_TAG) }))?;
        // Register the manifest root pointing at `foreign_root_key` directly via a plain root, OR
        // write a raw foreign-tagged root record directly under `foreign.v9`!
        // Note: `Plain::root_for` uses `ReservedTag::Root`; to simulate a foreign binary that wrote
        // a manifest root pointing directly at a `FOREIGN_ROOT_TAG` record, use the test helper.
        foreign.set_foreign_root_for_test("foreign.v9", foreign_root_key, ROOT_LIFE_NS);
        foreign.release_lease();
        commit_ok(&mut sim, &mut foreign, "seed foreign root")?;
        tape.reached("foreign root seeded");
    }
    if add_foreign_root {
        foreign_root_list.push(("foreign.v9", foreign_keys.as_slice()));
    }

    // Step 2: Advance time and add a newer checkout `engine.wt1` so `engine.wt2` is the oldest LRU group.
    sim.advance(if use_renew_extended { Duration::from_nanos(TOUCH_NS) + HOUR } else { HOUR });
    {
        let mut s = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
        let k_other = put_tracked(&mut s, 200, 8192, &mut model)?;
        s.root_for("engine.wt1", &[k_other], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root wt1", why }))?;
        s.release_lease();
        commit_ok(&mut sim, &mut s, "seed wt1")?;
    }

    // Step 3: Writer A opens on `wt2` (lazily or eagerly) BEFORE concurrent GC runs!
    // No lease yet (just like `engine_check` opening the store before its check finishes).
    let mut writer_a = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, writer_eager, writer_plant, root)?;

    // Step 4: Concurrent `blaze gc --background` runs!
    // Under a tight cap (e.g. 14 KiB), `engine.wt2` is the oldest non-protected fate group:
    // GC evicts `engine.wt2` + `.answer` + `.reach.00` + `.reach.01` + `.reach.delta` and sweeps
    // its old segment! (Unless a foreign root is live, which disables pruning!)
    if gc_past_grace {
        sim.advance(Duration::from_nanos(GRACE_NS) + MINUTE);
    } else {
        sim.advance(MINUTE);
    }
    {
        let gc_cap = if gc_over_budget { 14 * 1024 } else { u64::MAX };
        let mut gc = open_proc(&mut sim, &mut next_id, boot, false, gc_cap, true, gc_plant, root)?;
        let slices = if gc_past_grace { 6u32 } else { 2u32 };
        for slice_i in 0..slices {
            let mut effects = Vec::new_in(Global);
            gc.set_external_reader_since(None, sim.wall_ns());
            if !gc.compact(&mut effects) {
                break;
            }
            let ok = settle_cut(&mut sim, &mut gc, &mut effects, None, "gc compact")?;
            if !ok {
                let why = gc.broken().cloned().unwrap_or(StoreError::Unfinished { what: "gc compact" });
                return Err(broke(IssueBroken::Store { doing: "gc compact", why }));
            }
            let Some(sliced) = gc.take_sliced() else { break };
            if sliced.evicted_roots > 0 {
                tape.reached("gc evicted wt2 fate group");
            }
            if !sliced.more || sliced.aborted || (sliced.segments == 0 && sliced.evicted_roots == 0 && sliced.removed == 0 && slice_i > 1) {
                break;
            }
            if gc_past_grace {
                sim.advance(Duration::from_nanos(GRACE_NS) + MINUTE);
            } else {
                sim.advance(MINUTE);
            }
        }
    }

    // Step 5: Writer A finishes its small incremental edit on `wt2`:
    // - Renews `r0` via `renew_root` (either `Renewed::Fresh` or `Renewed::Extended`!)
    // - Renews `r1` via `renew_root` OR via `root_through(r1, &[idx_r1_saved])` (`fresh` shortcut!)
    // - Updates `head`, `answer`, and `rdelta` with new keys!
    let now = sim.wall_ns();
    let r0_res = writer_a.renew_root(r0, ROOT_LIFE_NS, now);
    match r0_res {
        Renewed::Fresh(_) => tape.reached("writer renewed r0 fresh"),
        Renewed::Extended(_) => tape.reached("writer renewed r0 extended"),
        Renewed::Missing => {}
    }
    if use_fresh_set_root {
        writer_a
            .root_through(r1, &[idx_r1_saved], ROOT_LIFE_NS)
            .map_err(|why| broke(IssueBroken::Store { doing: "fresh root_through r1", why }))?;
    } else {
        let _ = writer_a.renew_root(r1, ROOT_LIFE_NS, now);
    }
    let ptr_v2 = put_tracked(&mut writer_a, 300, 256, &mut model)?;
    let ans_v2 = put_tracked(&mut writer_a, 301, 256, &mut model)?;
    let f_delta = put_tracked(&mut writer_a, 302, 512, &mut model)?;
    let idx_ans_v2 = writer_a.index(&[ans_v2]).map_err(|why| broke(IssueBroken::Store { doing: "idx_ans v2", why }))?;
    let idx_delta = writer_a.index(&[f_delta]).map_err(|why| broke(IssueBroken::Store { doing: "idx_delta", why }))?;
    writer_a.root_for(head, &[ptr_v2], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root head v2", why }))?;
    writer_a.root_through(answer, &[idx_ans_v2], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root ans v2", why }))?;
    writer_a.root_through(rdelta, &[idx_delta], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "root rdelta v2", why }))?;
    writer_a.release_lease();

    // Map commit roots (just like `Driven::commit_records_par` does for lazy stores!).
    let mut map_refused = false;
    if !writer_eager {
        let rounds = Plain::<&Frame>::COMMIT_ROOT_MAP_ROUNDS;
        for round in 0..=rounds {
            let mut effects = Vec::new_in(Global);
            let w = sim.wall_ns();
            let mapping = if round == rounds {
                Ok(CommitRootMap::NeedAll)
            } else {
                writer_a.map_for_commit_roots(w, &mut effects)
            };
            let whole = match mapping {
                Ok(CommitRootMap::Ready) => break,
                Ok(CommitRootMap::Mapped) => false,
                Ok(CommitRootMap::NeedAll) => true,
                Err(why) => {
                    // Clean pre-commit refusal when a segment was unlinked past `GRACE_NS` is sound.
                    bstd::error::ignored(why, Ignore::RefusedCommit);
                    map_refused = true;
                    break;
                }
            };
            if whole {
                if let Err(why) = writer_a.map_all_for_maintenance(w, &mut effects) {
                    bstd::error::ignored(why, Ignore::RefusedCommit);
                    map_refused = true;
                    break;
                }
            }
            if !settle_cut(&mut sim, &mut writer_a, &mut effects, None, "map commit roots")? {
                map_refused = true;
                break;
            }
            if whole {
                break;
            }
        }
    }
    if !map_refused {
        if let Err(why) = commit_ok(&mut sim, &mut writer_a, "writer_a commit v2") {
            // A clean commit refusal (e.g. `SweptUnder` / `RootGone`) is sound; a dangling root is not.
            bstd::error::ignored(why, Ignore::RefusedCommit);
        }
    }
    let _ = (k_r0_leaf, k_r1_leaf);

    // Step 6: Run one more GC pass past grace period to expose any unrooted/swept records immediately!
    sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + MINUTE);
    {
        let mut gc2 = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, gc_plant, root)?;
        for _ in 0..4u32 {
            let mut effects = Vec::new_in(Global);
            gc2.set_external_reader_since(None, sim.wall_ns());
            if !gc2.compact(&mut effects) {
                break;
            }
            let ok = settle_cut(&mut sim, &mut gc2, &mut effects, None, "gc2 compact")?;
            if !ok {
                let why = gc2.broken().cloned().unwrap_or(StoreError::Unfinished { what: "gc2 compact" });
                return Err(broke(IssueBroken::Store { doing: "gc2 compact", why }));
            }
            let Some(sliced) = gc2.take_sliced() else { break };
            if !sliced.more || sliced.aborted || (sliced.segments == 0 && sliced.removed == 0) {
                break;
            }
            sim.advance(Duration::from_nanos(GRACE_NS) + MINUTE);
        }
    }

    // Oracle: ZERO dangling roots/indexes/records, ZERO split fate groups, ZERO deleted foreign records!
    verify_oracle(&mut sim, &mut next_id, boot, &model, &groups, &foreign_root_list, "after concurrent & cross-version gc", root)?;
    Ok(())
}

/// The invariant: concurrent over-budget GC evicting a fate group while a lazy/eager writer renews
/// unchanged shards via `renew_root` / `set_root`, and cross-version GC encountering foreign-tagged
/// roots, NEVER leaves a dangling answer root, split fate group, or deleted foreign record.
#[test]
fn concurrent_and_cross_version_gc_never_leaves_dangling_answer_roots() {
    let root = test_root();
    blaze_sim::check(
        SimConfig::cases(128).must_reach(&[
            "gc evicted wt2 fate group",
            "writer renewed r0 fresh",
            "writer renewed r0 extended",
            "foreign root seeded",
        ]),
        |tape| run_concurrent_and_cross_version_gc_case(tape, Plant::None, Plant::None, &root),
    );
}

blaze_sim::plants! {
    enum ConcurrentGcPlant breaks IssueBroken {
        None,
        /// `renew_root` / `set_root(fresh)` silently drops evicted reach shard while publishing head.
        RenewDropsEvicted => IssueBroken::SplitFateGroup { .. }
            | IssueBroken::DanglingRoot { .. }
            | IssueBroken::DanglingIndex { .. }
            | IssueBroken::DanglingRecord { .. },
    }
}

/// Control (Rule 23, Rule 43): when `Plant::RenewDropsEvictedRoot` restores the pre-fix behavior,
/// concurrent GC evicting `engine.wt2` causes Writer A to publish `engine.wt2` without `.reach.00`
/// (splitting the fate group), and the DST oracle catches it immediately.
#[test]
fn the_oracle_catches_renew_dropping_evicted_root() {
    let root = test_root();
    blaze_sim::controls(SimConfig::cases(128), |tape, plant: ConcurrentGcPlant| match plant {
        ConcurrentGcPlant::None => {
            run_concurrent_and_cross_version_gc_case(tape, Plant::None, Plant::None, &root)
        }
        ConcurrentGcPlant::RenewDropsEvicted => {
            run_concurrent_and_cross_version_gc_case(tape, Plant::RenewDropsEvictedRoot, Plant::None, &root)
        }
    });
}

blaze_sim::plants! {
    enum ForeignGcPlant breaks IssueBroken {
        None,
        /// GC ignores a foreign-tagged root and sweeps its referenced records.
        IgnoresForeignRoot => IssueBroken::ForeignRecordDeleted { .. } | IssueBroken::ForeignRootEvicted { .. },
    }
}

/// Control (Rule 23, Rule 43): when `Plant::GcIgnoresForeignRoot` treats an unknown/foreign root
/// tag as `Opaque` reaching nothing, GC deletes the foreign version's records and the oracle
/// catches `ForeignRecordDeleted` / `ForeignRootEvicted`.
#[test]
fn the_oracle_catches_gc_ignoring_foreign_root() {
    let root = test_root();
    blaze_sim::controls(SimConfig::cases(128), |tape, plant: ForeignGcPlant| match plant {
        ForeignGcPlant::None => {
            run_concurrent_and_cross_version_gc_case(tape, Plant::None, Plant::None, &root)
        }
        ForeignGcPlant::IgnoresForeignRoot => {
            run_concurrent_and_cross_version_gc_case(tape, Plant::None, Plant::GcIgnoresForeignRoot, &root)
        }
    });
}

// =================================================================================================
// DST 3: Power-cut recovery (`holed_roots`) drops holed fate groups atomically whole
// =================================================================================================

fn run_holed_fate_group_case(tape: &Tape, recovery_plant: Plant, root: &Frame) -> SimResult<()> {
    let seed = tape.next_u64("sim seed");
    let mut sim = Sim::new(seed, Faults::default());
    let mut next_id = 1u64;
    let mut model: BTreeMap<[u8; 32], (u32, Vec<u8>)> = BTreeMap::new();

    let head = "engine.power";
    let answer = "engine.power.answer";
    let r0 = "engine.power.reach.00";
    let r1 = "engine.power.reach.01";
    let members: [&str; 3] = [answer, r0, r1];
    let groups: [(&str, &[&str]); 1] = [(head, &members)];

    // Commit 1 (unsynced): puts `f1` + `idx_1` into an unsealed segment (data sits in unsynced OS
    // page cache so `Sim::crash()` can tear or drop it on power cut!).
    let idx_1 = {
        let mut s = open_proc(&mut sim, &mut next_id, 1, false, u64::MAX, true, Plant::None, root)?;
        let f1 = put_tracked(&mut s, 4, 8192, &mut model)?;
        let idx_1 = s.index(&[f1]).map_err(|why| broke(IssueBroken::Store { doing: "idx_1", why }))?;
        s.release_lease();
        commit_ok(&mut sim, &mut s, "commit unsynced f1+idx_1")?;
        idx_1
    };

    // Commit 2 (durable): puts `ptr`, `ans`, `f0`, `idx_a`, `idx_0` and commits ALL 4 roots
    // (`head`, `answer`, `r0`, `r1`) durably so the manifest and Commit 2's own segment survive
    // power cut intact while `r1` reaches Commit 1's unsealed segment.
    {
        let mut s = open_proc(&mut sim, &mut next_id, 1, true, u64::MAX, true, Plant::None, root)?;
        let ptr = put_tracked(&mut s, 1, 256, &mut model)?;
        let ans = put_tracked(&mut s, 2, 256, &mut model)?;
        let f0 = put_tracked(&mut s, 3, 512, &mut model)?;
        let idx_a = s.index(&[ans]).map_err(|why| broke(IssueBroken::Store { doing: "idx_a", why }))?;
        let idx_0 = s.index(&[f0]).map_err(|why| broke(IssueBroken::Store { doing: "idx_0", why }))?;
        s.root_for(head, &[ptr], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "head", why }))?;
        s.root_through(answer, &[idx_a], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "ans", why }))?;
        s.root_through(r0, &[idx_0], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "r0", why }))?;
        s.root_through(r1, &[idx_1], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "r1", why }))?;
        s.release_lease();
        commit_ok(&mut sim, &mut s, "commit durable fate group")?;
    }

    // Power cut + reboot (boot 2): Commit 1's unsealed segment may be torn while Commit 2's durable
    // manifest and segment survive intact!
    sim.crash();
    if recover_unroot_holed(&mut sim, &mut next_id, 2, false, recovery_plant, root)? {
        tape.reached("reboot lost unsealed segment");
    }

    verify_oracle(&mut sim, &mut next_id, 2, &model, &groups, &[], "after boot 2 recovery", root)?;
    Ok(())
}

/// The invariant: when a power cut tears a segment reached by a child shard of a fate group
/// (`engine.power.reach.01`), reboot recovery drops the ENTIRE fate group atomically so no sibling
/// head (`engine.power`) survives with missing reach shards.
#[test]
fn power_cut_holed_roots_drops_entire_fate_group() {
    let root = test_root();
    blaze_sim::check(
        SimConfig::cases(128).must_reach(&["reboot lost unsealed segment"]),
        |tape| run_holed_fate_group_case(tape, Plant::None, &root),
    );
}

blaze_sim::plants! {
    enum HoledFatePlant breaks IssueBroken {
        None,
        /// `holed_roots()` drops only the directly holed child shard, leaving fate head dangling.
        SplitFate => IssueBroken::SplitFateGroup { .. },
    }
}

/// Control (Rule 23, Rule 43): `Plant::HoledRootsSplitFate` drops only `engine.power.reach.01`
/// and leaves `engine.power` alive, which the fate-group oracle catches immediately.
#[test]
fn the_oracle_catches_holed_roots_splitting_fate_group() {
    let root = test_root();
    blaze_sim::controls(SimConfig::cases(128), |tape, plant: HoledFatePlant| match plant {
        HoledFatePlant::None => run_holed_fate_group_case(tape, Plant::None, &root),
        HoledFatePlant::SplitFate => run_holed_fate_group_case(tape, Plant::HoledRootsSplitFate, &root),
    });
}

// =================================================================================================
// DST 4: Concurrent multi-process pure `renew_root` vs newer writer (`rely_root` vs `renew_root`)
// =================================================================================================

fn run_concurrent_renew_vs_newer_writer_case(
    tape: &Tape,
    renewer_plant: Plant,
    root: &Frame,
) -> SimResult<()> {
    let seed = tape.next_u64("sim seed");
    let use_extended_renew = tape.coin("advance past TOUCH_NS so renew_root emits renew_only");
    let renewer_writes_sibling_set = tape.coin("renewer also sets independent root (journal or other base slot)");
    let also_test_rely_overwrite = tape.coin("third concurrent writer publishes V2 via rely_root on folded shard");

    let mut sim = Sim::new(seed, Faults::default());
    let mut next_id = 1u64;
    let boot = 1u64;
    let mut model: BTreeMap<[u8; 32], (u32, Vec<u8>)> = BTreeMap::new();

    let head = "engine.wt_race";
    let answer = "engine.wt_race.answer";
    let r0 = "engine.wt_race.reach.00";
    let delta = "engine.wt_race.reach.delta";
    let journal = "engine.wt_race.journal";
    let other_root = "engine.other_slot";
    let members: [&str; 3] = [answer, r0, delta];
    let groups: [(&str, &[&str]); 1] = [(head, &members)];

    // Step 1: Seed V0 of `engine.wt_race` (head, answer, r0, delta).
    let (v0_r0_idx, v0_r0_key) = {
        let mut s = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
        let ptr0 = put_tracked(&mut s, 1, 256, &mut model)?;
        let ans0 = put_tracked(&mut s, 2, 256, &mut model)?;
        let page0 = put_tracked(&mut s, 3, 512, &mut model)?;
        let delta0 = put_tracked(&mut s, 4, 256, &mut model)?;
        let idx_a0 = s.index(&[ans0]).map_err(|why| broke(IssueBroken::Store { doing: "idx_a0", why }))?;
        let idx_r0 = s.index(&[page0]).map_err(|why| broke(IssueBroken::Store { doing: "idx_r0", why }))?;
        let idx_d0 = s.index(&[delta0]).map_err(|why| broke(IssueBroken::Store { doing: "idx_d0", why }))?;
        s.root_for(head, &[ptr0], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "head v0", why }))?;
        s.root_through(answer, &[idx_a0], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "ans v0", why }))?;
        let r0_key = s.root_through(r0, &[idx_r0], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "r0 v0", why }))?;
        s.root_through(delta, &[idx_d0], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "delta v0", why }))?;
        s.release_lease();
        commit_ok(&mut sim, &mut s, "seed v0")?;
        (idx_r0, r0_key)
    };

    if use_extended_renew {
        sim.advance(Duration::from_nanos(TOUCH_NS + 1_000_000));
    }

    // Step 2: Open Writer A (will commit V1) and Renewer B (certificate hit / `renew_base_slot` on
    // V0) concurrently against the same generation! Optionally open Writer C (will commit V2
    // relying on V0's `r0` via `rely_root`).
    let mut writer_a = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
    let mut renewer_b = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, renewer_plant, root)?;
    let mut writer_c = if also_test_rely_overwrite {
        Some(open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?)
    } else {
        None
    };

    // Step 3: Writer A publishes V1 (new head, answer, delta; optionally folding `r0` too).
    let (v1_head, v1_answer, v1_delta) = {
        let ptr1 = put_tracked(&mut writer_a, 10, 256, &mut model)?;
        let ans1 = put_tracked(&mut writer_a, 11, 256, &mut model)?;
        let delta1 = put_tracked(&mut writer_a, 12, 512, &mut model)?;
        let idx_a1 = writer_a.index(&[ans1]).map_err(|why| broke(IssueBroken::Store { doing: "idx_a1", why }))?;
        let idx_d1 = writer_a.index(&[delta1]).map_err(|why| broke(IssueBroken::Store { doing: "idx_d1", why }))?;
        let h1 = writer_a.root_for(head, &[ptr1], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "head v1", why }))?;
        let a1 = writer_a.root_through(answer, &[idx_a1], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "ans v1", why }))?;
        if also_test_rely_overwrite {
            let page1 = put_tracked(&mut writer_a, 13, 512, &mut model)?;
            let idx_r1 = writer_a.index(&[page1]).map_err(|why| broke(IssueBroken::Store { doing: "idx_r1", why }))?;
            writer_a.root_through(r0, &[idx_r1], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "r0 v1", why }))?;
        } else {
            let relied = writer_a.rely_root(r0, ROOT_LIFE_NS, sim.wall_ns());
            if !relied.is_live() {
                return Err(broke(IssueBroken::SplitFateGroup { step: "writer_a rely r0", head: head.into(), missing_member: r0.into() }));
            }
        }
        let d1 = writer_a.root_through(delta, &[idx_d1], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "delta v1", why }))?;
        writer_a.release_lease();
        commit_ok(&mut sim, &mut writer_a, "writer A commits v1")?;
        (h1, a1, d1)
    };

    // Step 4: Renewer B (which opened V0!) performs pure `renew_root` on `engine.wt_race`'s roots
    // (as a certificate hit or `renew_base_slot` does) and optionally sets an independent root
    // (`journal` or `other_slot`) so `has_root_sets == true`, then commits!
    {
        let now = sim.wall_ns();
        let r_h = renewer_b.renew_root(head, ROOT_LIFE_NS, now);
        let r_a = renewer_b.renew_root(answer, ROOT_LIFE_NS, now);
        let r_0 = renewer_b.renew_root(r0, ROOT_LIFE_NS, now);
        let r_d = renewer_b.renew_root(delta, ROOT_LIFE_NS, now);
        if matches!(r_h, Renewed::Fresh(_)) {
            tape.reached("renewer B fresh renew");
        } else if matches!(r_h, Renewed::Extended(_)) {
            tape.reached("renewer B extended renew");
        }
        let _ = (r_a, r_0, r_d);
        if renewer_writes_sibling_set {
            let extra = put_tracked(&mut renewer_b, 20, 128, &mut model)?;
            let target = if tape.coin("set journal vs other slot") { journal } else { other_root };
            renewer_b.root_for(target, &[extra], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "renewer extra set", why }))?;
            tape.reached("renewer B wrote independent set");
        }
        renewer_b.release_lease();
        commit_ok(&mut sim, &mut renewer_b, "renewer B commits")?;
    }

    // Oracle check 1: Writer A's newer live roots (v1_head, v1_answer, v1_delta) MUST NOT have
    // been rolled back to V0 by Renewer B's pure `renew_root`!
    {
        let reader = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
        for (rname, expected) in [(head, v1_head.0), (answer, v1_answer.0), (delta, v1_delta.0)] {
            let actual = reader.root_named(rname).map(|k| k.0).unwrap_or(ContentId([0; 32]));
            if actual != expected {
                return Err(broke(IssueBroken::RolledBackNewerRoot {
                    step: "after renewer B commit",
                    root: rname.into(),
                    expected,
                    actual,
                }));
            }
        }
    }
    verify_oracle(&mut sim, &mut next_id, boot, &model, &groups, &[], "after renewer B commit", root)?;

    // Step 5 (optional): Writer C opened V0 and publishes V2 using `rely_root(r0)` while Writer A
    // folded `r0` to `r0_v1` -> `rely_root` MUST restore V0's `r0` (`v0_r0_key`) atomically so V2
    // keeps `v0_r0_idx` reachable and consistent!
    if let Some(mut c) = writer_c {
        let ptr2 = put_tracked(&mut c, 30, 256, &mut model)?;
        let ans2 = put_tracked(&mut c, 31, 256, &mut model)?;
        let delta2 = put_tracked(&mut c, 32, 256, &mut model)?;
        let idx_a2 = c.index(&[ans2]).map_err(|why| broke(IssueBroken::Store { doing: "idx_a2", why }))?;
        let idx_d2 = c.index(&[delta2]).map_err(|why| broke(IssueBroken::Store { doing: "idx_d2", why }))?;
        let h2 = c.root_for(head, &[ptr2], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "head v2", why }))?;
        let _ = c.root_through(answer, &[idx_a2], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "ans v2", why }))?;
        let relied = c.rely_root(r0, ROOT_LIFE_NS, sim.wall_ns());
        if !relied.is_live() {
            return Err(broke(IssueBroken::SplitFateGroup { step: "writer_c rely r0", head: head.into(), missing_member: r0.into() }));
        }
        let _ = c.root_through(delta, &[idx_d2], ROOT_LIFE_NS).map_err(|why| broke(IssueBroken::Store { doing: "delta v2", why }))?;
        c.release_lease();
        commit_ok(&mut sim, &mut c, "writer C commits v2 with rely_root")?;
        let reader = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
        let got_h = reader.root_named(head).map(|k| k.0).unwrap_or(ContentId([0; 32]));
        let got_r0 = reader.root_named(r0).map(|k| k.0).unwrap_or(ContentId([0; 32]));
        if got_h != h2.0 || got_r0 != v0_r0_key.0 {
            return Err(broke(IssueBroken::RolledBackNewerRoot {
                step: "after writer C rely_root commit",
                root: r0.into(),
                expected: v0_r0_key.0,
                actual: got_r0,
            }));
        }
        let _ = v0_r0_idx;
        tape.reached("writer C rely_root restored matching shard");
        verify_oracle(&mut sim, &mut next_id, boot, &model, &groups, &[], "after writer C commit", root)?;
    }

    Ok(())
}

/// Concurrent multi-writer DST (Rule 43): a sibling process running pure `renew_root` (certificate
/// hit or `renew_base_slot`) against an older open-time generation NEVER rolls back a concurrent
/// writer's newer live roots, while `rely_root` on dependent reach shards DOES restore its exact
/// matching open-time shard atomically with its own `Set` commit.
#[test]
fn concurrent_renew_never_rolls_back_newer_writer_root() {
    let root = test_root();
    blaze_sim::check(
        SimConfig::cases(128).must_reach(&[
            "renewer B fresh renew",
            "renewer B extended renew",
            "renewer B wrote independent set",
            "writer C rely_root restored matching shard",
        ]),
        |tape| run_concurrent_renew_vs_newer_writer_case(tape, Plant::None, &root),
    );
}

blaze_sim::plants! {
    enum ConcurrentRenewPlant breaks IssueBroken {
        None,
        /// Pure `renew_root` sets `must_match_key = true` and clobbers a concurrent writer's newer root.
        RenewClobbersNewer => IssueBroken::RolledBackNewerRoot { .. },
    }
}

/// Control (Rule 23, Rule 43): when `Plant::RenewClobbersNewerRoot` restores the pre-fix behavior,
/// Renewer B rolls back Writer A's newer live roots (`engine.wt_race`, `.answer`, `.reach.delta`)
/// to stale V0, and the DST oracle catches `RolledBackNewerRoot` immediately.
#[test]
fn the_oracle_catches_renew_clobbering_newer_root() {
    let root = test_root();
    blaze_sim::controls(SimConfig::cases(128), |tape, plant: ConcurrentRenewPlant| match plant {
        ConcurrentRenewPlant::None => run_concurrent_renew_vs_newer_writer_case(tape, Plant::None, &root),
        ConcurrentRenewPlant::RenewClobbersNewer => {
            run_concurrent_renew_vs_newer_writer_case(tape, Plant::RenewClobbersNewerRoot, &root)
        }
    });
}

#[derive(Clone, Copy)]
enum PointerRun {
    Sibling,
    Repair { list: bool },
}

fn run_concurrent_tier_merge_pointer_commit_case(
    tape: &Tape, plant: Plant, root: &Frame, run: PointerRun,
) -> SimResult<()> {
    let seed = tape.next_u64("sim seed");
    let writer_b_with_lease = tape.coin("writer B holds lease vs unleased");
    let mut sim = Sim::new(seed, Faults::default());
    let boot = 1u64;
    let mut next_id = 1u64;
    let ptr_tag = blaze_keyed::kind::ReservedTag::Pointer.tag();

    // Seed at least 6 small tier-0 segments so tier 0 exceeds K (4) and is ready for a lossless
    // tier-0 compaction merge! Put a `ReservedTag::Pointer` record (`ptr_name -> target_key`)
    // in segment 0 and root both under `engine.code.ptr`.
    let ptr_name = Key(ContentId([0x5a; 32]));
    let target_key = {
        let mut p = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
        let target_payload = payload_of(900, 128);
        let tkey = key_of(900);
        p.put(tkey, Namespace::LOCAL, PAYLOAD_TAG, &target_payload)
            .map_err(|why| broke(IssueBroken::Store { doing: "put target", why: why.into_store(PAYLOAD_TAG) }))?;
        p.put(ptr_name, Namespace::LOCAL, ptr_tag, &tkey.0.0)
            .map_err(|why| broke(IssueBroken::Store { doing: "put pointer", why: why.into_store(ptr_tag) }))?;
        p.root_for("engine.code.ptr", &[ptr_name, tkey], ROOT_LIFE_NS)
            .map_err(|why| broke(IssueBroken::Store { doing: "root pointer", why }))?;
        p.release_lease();
        commit_ok(&mut sim, &mut p, "seed pointer segment")?;
        tkey
    };
    // #4847: each foreground command opens and closes independently. Repeating the
    // broken revision reuses its answer. Listing the repair reuses the initial listing.
    let answer_name = "engine.writer_b.ptr";
    let mut publish = |name: &str, id: u32| -> SimResult<Key> {
        let mut p = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
        let k = key_of(id);
        p.put(k, Namespace::LOCAL, PAYLOAD_TAG, &payload_of(id, 128))
            .map_err(|why| broke(IssueBroken::Store { doing: "put prior result", why: why.into_store(PAYLOAD_TAG) }))?;
        let result = p.root_for(name, &[k], ROOT_LIFE_NS)
            .map_err(|why| broke(IssueBroken::Store { doing: "root prior result", why }))?;
        p.release_lease();
        commit_ok(&mut sim, &mut p, "publish prior result")?;
        Ok(result)
    };
    let mut previous = None;
    match run {
        PointerRun::Sibling => {
            for i in 1u32..=5 {
                publish(&format!("engine.filler.{i}"), 900 + i)?;
            }
        }
        PointerRun::Repair { list } => {
            for revision in [901, 902, 903, 904, 905, 905] {
                if list {
                    publish("engine.list", revision + 100)?;
                }
                previous = Some(publish(answer_name, revision)?);
            }
            if list {
                publish("engine.list", 1001)?;
            }
        }
    }

    // Writer B opens at this generation (before tier-0 merge), reads `ptr_name`, and stages a root
    // naming `ptr_name` + `target_key` (just like `code_store` / `start_list` in `blaze test`).
    let mut writer_b = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, plant, root)?;
    if writer_b.root_named(answer_name) != previous {
        return Err(broke(IssueBroken::Stalled { doing: "open writer B", phase: "unexpected prior answer" }));
    }
    let old_segment = writer_b.locate(&ptr_name).ok_or_else(|| broke(IssueBroken::DanglingRecord {
        step: "before tier merge", root: "engine.code.ptr".into(), key: ptr_name.0,
    }))?.segment;
    if writer_b_with_lease {
        writer_b.rearm_lease(sim.wall_ns());
        commit_ok(&mut sim, &mut writer_b, "writer B establish lease")?;
        tape.reached("writer B leased");
    } else {
        tape.reached("writer B unleased");
    }
    for key in [ptr_name, target_key] {
        if !writer_b.has(&key) {
            return Err(broke(IssueBroken::DanglingRecord {
                step: "writer B before tier merge",
                root: "engine.code.ptr".into(),
                key: key.0,
            }));
        }
    }
    let extra_payload = payload_of(950, 128);
    let extra_key = key_of(950);
    writer_b
        .put(extra_key, Namespace::LOCAL, PAYLOAD_TAG, &extra_payload)
        .map_err(|why| broke(IssueBroken::Store { doing: "writer B put", why: why.into_store(PAYLOAD_TAG) }))?;
    let expected_answer = writer_b
        .root_for(answer_name, &[ptr_name, target_key, extra_key], ROOT_LIFE_NS)
        .map_err(|why| broke(IssueBroken::Store { doing: "writer B root", why }))?;

    // Only the sibling scenario changes a root concurrently. A detached cleanup
    // slice alone overlaps the repair, after the repair has read the old pointer.
    {
        let mut compactor = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
        if let PointerRun::Sibling = run {
            let sibling_payload = payload_of(960, 128);
            let sibling_key = key_of(960);
            compactor
                .put(sibling_key, Namespace::LOCAL, PAYLOAD_TAG, &sibling_payload)
                .map_err(|why| broke(IssueBroken::Store { doing: "sibling put", why: why.into_store(PAYLOAD_TAG) }))?;
            compactor
                .root_for("engine.code.ptr", &[ptr_name, target_key, sibling_key], ROOT_LIFE_NS)
                .map_err(|why| broke(IssueBroken::Store { doing: "sibling root update", why }))?;
            compactor.release_lease();
            commit_ok(&mut sim, &mut compactor, "sibling updates engine.code.ptr")?;
        }
        for _ in 0..4u32 {
            let mut effects = Vec::new_in(Global);
            if !compactor.compact(&mut effects) {
                break;
            }
            let ok = settle_cut(&mut sim, &mut compactor, &mut effects, None, "compact tier0")?;
            if !ok {
                let why = compactor.broken().cloned().unwrap_or(StoreError::Unfinished { what: "compact tier0" });
                return Err(broke(IssueBroken::Store { doing: "compact tier0", why }));
            }
            let Some(sliced) = compactor.take_sliced() else { break };
            if sliced.segments > 0 && !compactor.named_rows().iter().any(|row| row.digest == old_segment) {
                tape.reached("compactor merged tier0 segment");
                break;
            }
        }
    }

    // The retry must find the live pointer in the merged segment. Carrying
    // the old pointer forward could overwrite a newer value.
    if writer_b_with_lease {
        writer_b.release_lease();
    }
    let mut effects = Vec::new_in(Global);
    let wall = sim.wall_ns();
    writer_b
        .commit(&[], wall, &mut effects)
        .map_err(|why| broke(IssueBroken::Store { doing: "writer B commit start", why }))?;
    let settled = settle_cut(&mut sim, &mut writer_b, &mut effects, None, "writer B commit")?;
    if !settled {
        let why = writer_b.broken().cloned().unwrap_or(StoreError::Unfinished { what: "writer B commit" });
        return Err(broke(IssueBroken::Store { doing: "writer B commit", why }));
    }
    match writer_b.take_committed() {
        Some(Ok(_)) => {}
        Some(Err(StoreError::SweptUnder { key, segment })) if key == ptr_name.0 || matches!(run, PointerRun::Sibling) => {
            return Err(broke(IssueBroken::SpuriousPointerSweptUnder {
                step: "writer B commit after concurrent tier merge",
                key,
                segment,
            }));
        }
        Some(Err(why)) => return Err(broke(IssueBroken::Store { doing: "writer B commit", why })),
        None => return Err(broke(IssueBroken::Stalled { doing: "writer B commit", phase: "no commit outcome" })),
    }

    // Verify a fresh reader sees Writer B's root and the live pointer intact.
    let reader = open_proc(&mut sim, &mut next_id, boot, false, u64::MAX, true, Plant::None, root)?;
    if reader.root_named(answer_name) != Some(expected_answer) {
        return Err(broke(IssueBroken::DanglingRoot {
            step: "after writer B commit", root: answer_name.into(), key: expected_answer.0,
        }));
    }
    let target_payload = payload_of(900, 128);
    for (key, expected) in [
        (ptr_name, target_key.0.0.as_slice()),
        (target_key, target_payload.as_slice()),
        (extra_key, extra_payload.as_slice()),
    ] {
        if reader.get(&key).map(|got| got.bytes) != Some(expected) {
            return Err(broke(IssueBroken::DanglingRecord {
                step: "after writer B commit", root: answer_name.into(), key: key.0,
            }));
        }
    }
    Ok(())
}

/// Concurrent tier-merge + pointer commit DST (Rule 43): when another process's compaction slice
/// merges a tier-0 segment containing a live `ReservedTag::Pointer` record into a newer segment,
/// a concurrent committing writer that opened before the merge probes the newly landed merged
/// segment and commits cleanly with zero spurious `SweptUnder` refusals.
#[test]
fn concurrent_tier_merge_of_pointer_never_causes_swept_under() {
    let root = test_root();
    blaze_sim::check(
        SimConfig::cases(32).must_reach(&[
            "writer B leased",
            "writer B unleased",
            "compactor merged tier0 segment",
        ]),
        |tape| run_concurrent_tier_merge_pointer_commit_case(tape, Plant::None, &root, PointerRun::Sibling),
    );
}

blaze_sim::plants! {
    enum CarryProbePlant breaks IssueBroken {
        None,
        /// Skips probing newly landed merged segments in `m.segments`, reproducing spurious `SweptUnder` on live pointers.
        SkipCarryProbe => IssueBroken::SpuriousPointerSweptUnder { .. },
    }
}

/// Control (Rule 23, Rule 43): with `Plant::SkipCarryProbe`, Writer B jumps straight into `carry()`
/// on the retired tier-0 segment and hits `StoreError::SweptUnder` on the live `Pointer` record.
#[test]
fn the_oracle_catches_spurious_pointer_swept_under() {
    let root = test_root();
    blaze_sim::controls(SimConfig::cases(32), |tape, plant: CarryProbePlant| match plant {
        CarryProbePlant::None => run_concurrent_tier_merge_pointer_commit_case(tape, Plant::None, &root, PointerRun::Sibling),
        CarryProbePlant::SkipCarryProbe => run_concurrent_tier_merge_pointer_commit_case(tape, Plant::SkipCarryProbe, &root, PointerRun::Sibling),
    });
}

/// #4847: no sibling command is needed to retire a live pointer during repair.
/// Require the planted missing probe to fail independently in both schedules.
#[test]
fn sequential_repair_survives_background_gc() {
    for list in [false, true] {
        let root = test_root();
        blaze_sim::controls(
            SimConfig::cases(16).must_reach(&["compactor merged tier0 segment"]),
            |tape, plant: CarryProbePlant| {
                let probe = match plant {
                    CarryProbePlant::None => Plant::None,
                    CarryProbePlant::SkipCarryProbe => Plant::SkipCarryProbe,
                };
                run_concurrent_tier_merge_pointer_commit_case(tape, probe, &root, PointerRun::Repair { list })
            },
        );
    }
}
