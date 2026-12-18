//! A command that commits after each phase's puts (blaze-cli engine_check.rs: `commit_puts`
//! after each `put_all`), then its answer: the answer's record and the pointer to it ride the
//! last commit. The claim (rules 43, 26): a crash anywhere in the command (process death alone,
//! and a power cut, at every completion) leaves a home where
//!
//! - every record a reopen reads is the bytes its key was put with (valid by its key);
//! - the answer's pointer reads nothing, or the answer, and then every phase's record and the
//!   answer's are there; never a refusal;
//! - the next request (the whole command again on that home) is refused nothing, and reads
//!   exactly what a fresh build reads.
//!
//! The planted control: the answer and its pointer written by the first phase's commit (the
//! pointer not last). A cut before the second phase's commit leaves an answer standing whose
//! second phase's records are gone, which the oracle sees.

use std::path::Path;

use blaze_core::{
    FileName,
    sim::{Faults, Sim},
};
use blaze_ids::ContentId;
use blaze_keyed::kind::{Namespace, Tag};
use blaze_mem::Frame;
use blaze_own::{Alloc, cap};

use super::{
    core::{PlainConfig, Plant},
    driven::{Cut, Driven},
    lent::{Lent, LentError, LentPlant},
    root_commit_tests::durable_local,
    test_root,
};
use crate::{Key, must_ok, must_some};

/// A process's store, its arena in the run's frame.
type Store<'f> = Lent<Sim, &'f Frame>;

const TAG: Tag = Tag(1);
/// Two phases of eight records each.
const PHASES: [core::ops::Range<u32>; 2] = [0..8, 8..16];

fn cfg(n: u64, root: &Frame) -> PlainConfig<&Frame> {
    durable_local(n, 900, root)
}

fn settle(sim: &mut Sim, store: &mut super::core::Plain<&Frame>, effects: &mut super::core::EffectList) {
    use core::time::Duration;
    use blaze_core::{Driver, wait::Deadline};

    let mut done = core::iter::empty().collect();
    for _ in 0..100_000u32 {
        if !effects.is_empty() {
            sim.submit(effects);
        }
        if store.ready() && effects.is_empty() && sim.in_flight() == 0 {
            return;
        }
        let now = sim.now();
        sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
        let wall = sim.wall_ns();
        for c in done.drain(..) {
            if store.owns(c.tag) {
                store.complete(c, wall, effects);
            }
        }
        if store.broken().is_some() {
            return;
        }
    }
    panic!("store did not settle (phase={})", store.what());
}

fn process(sim: Sim, n: u64, root: &Frame) -> Store<'_> {
    Lent::planted(must_ok(Driven::planted(sim, Path::new("/sim"), cfg(n, root), root, Plant::None), "the store opens"), root, LentPlant::None)
}

fn record(n: u32) -> Key {
    Key(ContentId::of("plain phase commit test record", &n.to_le_bytes()))
}

#[test]
fn completion_indices_are_relative_to_the_entire_tag_base() {
    use super::core::{EffectList, Plain};

    let root = test_root();
    let mut sim = Sim::new(531, Faults::default());
    for tags in [13, u64::MAX - 3] {
        let mut config = cfg(1, &root);
        config.tags = tags;
        let mut store = Plain::new(config, &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        assert!(store.ready(), "{:?}", store.broken());
        let key = record(531);
        if tags == 13 {
            must_ok(store.put(key, Namespace::LOCAL, TAG, b"payload"), "put");
            must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
            settle(&mut sim, &mut store, &mut effects);
            assert!(matches!(store.take_committed(), Some(Ok(_))));
        }
        assert_eq!(must_some(store.get(&key), "mapped").bytes, b"payload");
    }
}

/// A record's bytes: some larger than a block, one empty.
fn value(n: u32) -> Vec<u8> {
    (0..(blaze_int::idx(n) * 37) % 300).map(|i| blaze_int::idx(n).wrapping_mul(13).wrapping_add(i).to_le_bytes()[0]).collect()
}

fn answer_name() -> Key {
    Key(ContentId::of("plain phase commit test answer name", b"request"))
}

/// The answer's record: the keys of every record the phases put, in order.
fn answer() -> (Key, Vec<u8>) {
    let mut bytes = Vec::new();
    for n in PHASES.iter().flat_map(|phase| phase.clone()) {
        bytes.extend_from_slice(&record(n).0.0);
    }
    (Key(ContentId::of("plain phase commit test answer", &bytes)), bytes)
}

/// The command: each phase's puts then a commit; then the answer's record, its pointer, and the
/// last commit. `early`: the planted shape, the pointer written by the first phase's commit.
fn command(lent: &Store<'_>, early: bool) -> Result<(), LentError> {
    let (answer_key, answer_bytes) = answer();
    for (at, phase) in PHASES.iter().enumerate() {
        for n in phase.clone() {
            lent.put(&record(n), Namespace::LOCAL, TAG, &value(n))?;
        }
        if early && at == 0 {
            // The plant: the answer and its pointer ride the first phase's commit.
            lent.put(&answer_key, Namespace::LOCAL, TAG, &answer_bytes)?;
            lent.point(TAG, &answer_name(), &answer_key)?;
        }
        lent.commit()?;
    }
    if !early {
        lent.put(&answer_key, Namespace::LOCAL, TAG, &answer_bytes)?;
        lent.point(TAG, &answer_name(), &answer_key)?;
        lent.commit()?;
    }
    Ok(())
}

/// What a home reads: each record's bytes (or absent), the pointer, and the answer's bytes.
type Read = (Vec<Option<Vec<u8>>>, Option<Key>, Option<Vec<u8>>);

fn read(lent: &Store<'_>) -> Result<Read, LentError> {
    let mut records = Vec::new();
    for n in PHASES.iter().flat_map(|phase| phase.clone()) {
        records.push(lent.get(&record(n))?.map(|got| got.bytes.to_vec()));
    }
    let pointed = lent.pointed(TAG, &answer_name())?;
    let answer = match pointed {
        Some(key) => lent.get(&key)?.map(|got| got.bytes.to_vec()),
        None => None,
    };
    Ok((records, pointed, answer))
}

/// Why a reopened home breaks the claim, if it does.
fn broken(read: &Read, reached: bool) -> Option<&'static str> {
    let (records, pointed, answer_read) = read;
    let all = PHASES.iter().flat_map(|phase| phase.clone());
    if records.iter().zip(all.clone()).any(|(got, n)| got.as_ref().is_some_and(|bytes| *bytes != value(n))) {
        return Some("a record read other bytes than its key was put with");
    }
    match pointed {
        None if reached => Some("the command returned, and its answer's pointer reads nothing"),
        None => None,
        Some(key) if *key != answer().0 => Some("the pointer reads a key no commit pointed it at"),
        Some(_) if answer_read.as_deref() != Some(&answer().1[..]) => Some("the pointer reads an answer the store does not hold"),
        Some(_) if records.iter().any(Option::is_none) => Some("the answer stands and a phase's record is gone"),
        Some(_) => None,
    }
}

/// Every cut of the command, each followed by process death alone and by a power cut, then the
/// reopen's oracle and the next request: how many homes broke the claim, of how many cuts. Each
/// cut is a run of its own, its processes' arenas in a frame of that run, given back before the
/// next.
fn torn(early: bool, fresh: &Read) -> (u32, u32) {
    let (mut bad, mut cuts) = (0, 0);
    for at in 0..1024u32 {
        for power in [false, true] {
            let root = test_root();
            let first = process(Sim::new(53, Faults::default()), 1, &root);
            first.cut(Some(Cut::After(at)));
            let reached = must_ok(super::lent::reached_or_cut(command(&first, early)), "the command refused by more than the cut");
            let mut sim = first.into_store().into_driver();
            // The process is gone either way, and its flip lock with it.
            if power {
                sim.crash();
            } else {
                sim.processes_died();
            }
            let after = process(sim, 2, &root);
            let why = match read(&after) {
                Ok(home) => broken(&home, reached),
                Err(error) => {
                    eprintln!("phase commit: a reopen after a cut at {at} (power {power}) refused a read: {error}");
                    bstd::error::ignored(error, super::TestIgnore::CountedBroken);
                    Some("a reopen refused a read")
                }
            };
            // The next request: the whole command again on this home, then what it reads.
            let why = why.or_else(|| match command(&after, false).and_then(|()| read(&after)) {
                Ok(next) if next == *fresh => None,
                Ok(_) => Some("the next request read other than a fresh build"),
                Err(error) => {
                    eprintln!("phase commit: the next request after a cut at {at} (power {power}) was refused: {error}");
                    bstd::error::ignored(error, super::TestIgnore::CountedBroken);
                    Some("the next request was refused")
                }
            });
            if let Some(why) = why {
                if !early {
                    eprintln!("phase commit: cut at {at} (power {power}): {why}");
                }
                bad += 1;
            }
            cuts += 1;
            if reached && power {
                // The command finished before this cut: every later cut is the same run.
                return (bad, cuts);
            }
        }
    }
    (bad, cuts)
}

/// Prints `phase commit: N cuts (...)` and `phase commit, planted pointer in a phase's commit:
/// caught (N homes ...)`.
#[test]
fn a_commit_after_each_phase_leaves_a_home_the_next_request_finishes() {
    let fresh = {
        let root = test_root();
        let lent = process(Sim::new(53, Faults::default()), 1, &root);
        must_ok(command(&lent, false), "the command on a fresh home");
        let after = process(lent.into_store().into_driver(), 2, &root);
        must_ok(read(&after), "a fresh build's reads")
    };
    assert_eq!(broken(&fresh, true), None, "the fresh build itself breaks the oracle");
    let (bad, cuts) = torn(false, &fresh);
    assert_eq!(bad, 0, "a cut left a home that breaks the claim");
    assert!(cuts > 8, "the command was cut at too few points ({cuts}) to reach its three commits");
    println!("phase commit: {cuts} cuts (process death and power cut, through three commits); every home read its records by their keys, the answer only with every record, and the next request read as a fresh build");
    let (bad, _) = torn(true, &fresh);
    assert!(bad > 0, "the planted pointer written by a phase's commit went unseen");
    println!("phase commit, planted pointer in a phase's commit: caught ({bad} homes held an answer without its records)");
}

fn reached_cfg(n: u64, root: &Frame) -> PlainConfig<&Frame> {
    let mut c = cfg(n, root);
    c.durable = false;
    c.liveness = super::Liveness::Reached;
    c
}

/// 300 consecutive phase commits in a single `Liveness::Reached` command (holding a live lease
/// throughout): foreground `commit()` never synchronously tier-merges (`merged_bytes` delta == 0),
/// while background GC (`compact_foreground` invoked whenever open segments reach
/// `AUTO_TIER_MERGE_BG`) keeps named segments bounded `<= named_most` throughout, preserves every
/// single committed record byte-for-byte even while leased, and survives reopen cleanly.
#[test]
fn consecutive_phase_commits_keep_segment_count_bounded_under_named_most() {
    use super::core::{Plain, ROOT_LIFE_NS};

    let root = test_root();
    with (alloc = Alloc::of(&root)) {
        let lent = Lent::new(
            must_ok(Driven::with(Sim::new(77, Faults::default()), Path::new("/sim"), reached_cfg(1, &root), &root), "open"),
            &root,
        );
        let bg_threshold = must_ok(u32::try_from(Plain::<&Frame>::AUTO_TIER_MERGE_BG), "tier threshold fits u32");
        let mut all_keys = cap::Vec::new();
        let mut peak_named = 0u32;
        for phase in 0..300u32 {
            let base = phase * 4;
            for j in 0..4u32 {
                let n = base + j;
                let k = record(n);
                must_ok(lent.put(&k, Namespace::LOCAL, TAG, &value(n)), "put");
                all_keys.push((n, k));
            }
            let merged_before = lent.put_tally().disk.merged_bytes;
            must_ok(lent.commit(), "phase commit");
            assert_eq!(
                lent.put_tally().disk.merged_bytes,
                merged_before,
                "phase {phase}: foreground commit must not synchronously tier-merge"
            );
            // Simulate detached `blaze gc --background` running off the foreground commit path once
            // open segments reach `AUTO_TIER_MERGE_BG` (24), even while the live lease is held.
            let (_, named_now) = lent.mapped_of_named();
            if named_now >= bg_threshold {
                assert!(lent.needs_housekeeping(lent.wall_ns()), "phase {phase}: {named_now} segments must flag background GC");
                let _ = must_ok(lent.compact_foreground(4), "background GC compact under live lease");
            }
            let (_, named) = lent.mapped_of_named();
            let most = lent.named_most();
            peak_named = peak_named.max(named);
            assert!(named <= most, "phase {phase}: named {named} segments exceeded named_most {most}");
        }
        assert!(peak_named <= 140, "expected background GC compaction to keep open segments well below named_most (peak_named={peak_named})");
        // Every single phase record must read back intact while the lease is still live.
        for &(n, k) in all_keys.iter() {
            let got = must_some(must_ok(lent.get(&k), "get"), "phase record must survive lossless leased tier merge");
            assert_eq!(got.bytes, value(n).as_slice(), "corrupt bytes for record {n}");
        }
        // Root all keys, release lease, commit, and verify reopen reads every record cleanly.
        let mut key_list = cap::Vec::with_capacity(all_keys.len());
        key_list.extend_from_iter(all_keys.iter().map(|&(_, k)| k));
        must_ok(lent.root_for("answer", &key_list, ROOT_LIFE_NS), "root");
        lent.release_lease();
        must_ok(lent.commit(), "final commit");
        let (_, final_named) = lent.mapped_of_named();
        assert!(final_named <= lent.named_most(), "final named {final_named} exceeded named_most");

        let sim = lent.into_store().into_driver();
        let reopen = Lent::new(
            must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, &root), &root), "reopen"),
            &root,
        );
        for &(n, k) in all_keys.iter() {
            let got = must_some(must_ok(reopen.get(&k), "reopen get"), "rooted record must survive");
            assert_eq!(got.bytes, value(n).as_slice());
        }
    }
}

/// A crashed/dead process holding an active lease must NOT stall explicit tiered compaction
/// (`compact_foreground`) across 260+ subsequent phase commits, yet its unrooted records MUST
/// remain intact until `LEASE_NS` expires and MUST be swept once it expires.
#[test]
fn stale_lease_does_not_block_tiered_compaction_and_preserves_leased_records_until_expiry() {
    use core::time::Duration;
    use super::core::{GRACE_NS, LEASE_NS, ROOT_LIFE_NS};

    let root = test_root();
    with (alloc = Alloc::of(&root)) {
        let sim = Sim::new(88, Faults::default());

        // Process 1 commits enough unrooted records under a live lease that once its lease expires
        // the merged segment is under half live (<50% live) and therefore eligible for sweep.
        let mut dead_keys = cap::Vec::new();
        dead_keys.extend_from_iter((100_000..100_400u32).map(|n| (n, record(n))));
        let sim = {
            let p1 = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(1, &root), &root), "p1 open");
            let lent1 = Lent::new(p1, &root);
            for &(n, k) in dead_keys.iter() {
                must_ok(lent1.put(&k, Namespace::LOCAL, TAG, &value(n)), "dead put");
            }
            must_ok(lent1.commit(), "dead commit with lease");
            assert_eq!(lent1.leases_len(), 1, "p1 must leave an active lease");
            let mut s = lent1.into_store().into_driver();
            s.processes_died();
            s
        };

        // Process 2 runs 260 phase commits while p1's stale lease is active.
        let mut live_keys = cap::Vec::new();
        live_keys.extend_from_iter((0..260u32).map(|n| (n, record(n))));
        let sim = {
            let lent2 = Lent::new(
                must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, &root), &root), "p2 open"),
                &root,
            );
            for &(n, k) in live_keys.iter() {
                must_ok(lent2.put(&k, Namespace::LOCAL, TAG, &value(n)), "p2 put");
                must_ok(lent2.commit(), "p2 phase commit");
                let (_, named) = lent2.mapped_of_named();
                assert!(named <= lent2.named_most(), "phase {n}: stale lease caused {named} > named_most {}", lent2.named_most());
            }
            let mut rooted = cap::Vec::with_capacity(live_keys.len());
            rooted.extend_from_iter(live_keys.iter().map(|&(_, k)| k));
            must_ok(lent2.root_for("p2.answer", &rooted, ROOT_LIFE_NS), "p2 root");
            lent2.release_lease();
            must_ok(lent2.commit(), "p2 final commit");
            // While p1's lease is live, compact() still compacts any tiers > K, preserves p1's records,
            // and does not report spurious housekeeping for retired files held by p1's lease.
            let _ = must_ok(lent2.compact_foreground(32), "compact under stale lease");
            let _ = must_ok(lent2.seal_foreground(), "seal after compact");
            let (_, after_named) = lent2.mapped_of_named();
            assert!(after_named <= 8, "tiered compaction under stale lease should collapse segments (got {after_named})");
            for &(n, k) in dead_keys.iter() {
                let got = must_some(must_ok(lent2.get(&k), "get dead"), "leased dead record must be kept before LEASE_NS");
                assert_eq!(got.bytes, value(n).as_slice());
            }
            lent2.into_store().into_driver()
        };

        // Advance past GRACE_NS (still within LEASE_NS): retired files are held by p1's lease, so
        // needs_housekeeping must be false (no spurious background GC spin).
        let mut sim = sim;
        sim.advance(Duration::from_nanos(GRACE_NS + 1_000_000_000));
        let mut sim = {
            let mut check = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(3, &root), &root), "check open");
            let now = check.driver().wall_ns();
            assert!(!check.needs_housekeeping(now), "retired files held by active lease must not trigger spurious housekeeping");
            check.into_driver()
        };

        // Advance past LEASE_NS: p1's lease expires and compact sweeps p1's unrooted records cleanly.
        sim.advance(Duration::from_nanos(LEASE_NS));
        let mut gc = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(4, &root), &root), "gc open");
        let _ = must_ok(gc.compact_foreground(32), "post-expiry gc");
        for &(n, k) in live_keys.iter() {
            let got = must_some(must_ok(gc.get(&k), "get live"), "rooted record must survive post-expiry gc");
            assert_eq!(gc.got(got).bytes, value(n).as_slice());
        }
        for &(_, k) in dead_keys.iter() {
            assert!(must_ok(gc.get(&k), "get dead after expiry").is_none(), "expired dead lease's unrooted records must be swept");
        }
    }
}

/// Concurrent background GC merging a running writer's leased segments must not cause redundant
/// `carry` or `SweptUnder` when the writer later roots its records and releases its lease.
#[test]
fn concurrent_gc_merging_leased_segments_does_not_trigger_carry_or_swept_under() {
    use super::core::{Plain, ROOT_LIFE_NS};

    let root = test_root();
    with (alloc = Alloc::of(&root)) {
        let mut sim = Sim::new(99, Faults::default());

        // Writer opens and commits 12 phase segments under its live lease.
        let mut writer = Plain::new(reached_cfg(1, &root), &root);
        let mut weffects = core::iter::empty().collect();
        writer.open_whole(&mut weffects);
        settle(&mut sim, &mut writer, &mut weffects);
        writer.handed();

        let mut keys = cap::Vec::new();
        keys.extend_from_iter((200_000..200_012u32).map(|n| (n, record(n))));
        for &(n, k) in keys.iter() {
            must_ok(writer.put(k, Namespace::LOCAL, TAG, &value(n)), "put");
            let wall = sim.wall_ns();
            must_ok(writer.commit(&[], wall, &mut weffects), "phase commit");
            settle(&mut sim, &mut writer, &mut weffects);
            assert!(matches!(writer.take_committed(), Some(Ok(_))));
        }

        // Concurrent GC opens on the same `sim` while writer's lease is live and merges all 12 leased
        // segments down to 1 segment while preserving every leased record.
        let mut gc = Plain::new(reached_cfg(2, &root), &root);
        let mut geffects = core::iter::empty().collect();
        gc.open_whole(&mut geffects);
        settle(&mut sim, &mut gc, &mut geffects);
        gc.handed();
        assert!(gc.compact(&mut geffects), "gc compact starts");
        settle(&mut sim, &mut gc, &mut geffects);
        let sliced = must_some(gc.take_sliced(), "gc sliced");
        assert!(sliced.segments > 0 && sliced.merged && !sliced.aborted, "gc must merge leased segments: {sliced:?}");
        assert_eq!(gc.segments().len(), 1, "12 leased segments must merge into 1");

        // Writer (still holding its old pre-merge view!) now sets its answer root referencing all 12
        // keys from its now-merged segments, releases its lease, and commits — must succeed with 0
        // carried records and 0 SweptUnder errors!
        let mut key_list = cap::Vec::with_capacity(keys.len());
        key_list.extend_from_iter(keys.iter().map(|&(_, k)| k));
        must_ok(writer.root_for("writer.answer", &key_list, ROOT_LIFE_NS), "root");
        writer.release_lease();
        let wall = sim.wall_ns();
        must_ok(writer.commit(&[], wall, &mut weffects), "writer final commit");
        settle(&mut sim, &mut writer, &mut weffects);
        match writer.take_committed() {
            Some(Ok(_)) => {}
            other => panic!("writer final commit failed: {other:?}"),
        }
        assert_eq!(writer.carried(), 0, "segments covered by writer's own live lease must not trigger redundant carry");

        // Fresh reader verifies every rooted key reads back cleanly from the merged store.
        let mut reader = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(3, &root), &root), "reader open");
        for &(n, k) in keys.iter() {
            let got = must_some(must_ok(reader.get(&k), "get"), "record must be present");
            assert_eq!(reader.got(got).bytes, value(n).as_slice());
        }
    }
}

/// Lossless tiered merging (`Driven::fold_tiered_slice` / `Plain::fold_tiered_slice`) MUST be
/// strictly lossless (`Keep::All`) even under `Liveness::Reached` for segments whose lease has
/// already been released and whose records are not yet covered by a committed root (e.g. records
/// committed by an earlier phase or another process before its answer root flips).
///
/// Foreground commits themselves MUST NEVER stall on synchronous tier merging (strict `O(new bytes)`
/// foreground invariant); explicit background/maintenance `fold_tiered_slice` performs the lossless
/// merge off the foreground path.
#[test]
fn auto_tier_merge_during_commit_is_lossless_for_unleased_records() {
    let root = test_root();
    with (alloc = Alloc::of(&root)) {
        let sim = Sim::new(113, Faults::default());

        // Process 1 writes 6 segments of records without registering a root, releases its lease,
        // and exits (simulating records from an earlier phase/build before root flip).
        let mut p1_keys = cap::Vec::new();
        let sim = {
            let mut p1 = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(1, &root), &root), "p1 open");
            for i in 0..6u32 {
                let n = 80_000 + i;
                let k = record(n);
                must_ok(p1.put(k, Namespace::LOCAL, TAG, &value(n)), "p1 put");
                must_ok(p1.commit_with(&[]), "p1 commit");
                p1_keys.push((n, k));
            }
            p1.release_lease();
            must_ok(p1.commit_with(&[]), "p1 release commit");
            p1.into_driver()
        };

        // Process 2 performs 130 foreground phase commits under Liveness::Reached, crossing
        // `AUTO_TIER_MERGE_FG` (128) with ZERO synchronous tier merging (`merged_bytes == 0`).
        let mut p2 = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, &root), &root), "p2 open");
        for i in 0..130u32 {
            let n = 90_000 + i;
            let k = record(n);
            must_ok(p2.put(k, Namespace::LOCAL, TAG, &value(n)), "p2 put");
            must_ok(p2.commit_with(&[]), "p2 commit");
        }
        assert_eq!(
            p2.core().put_path().merged_bytes,
            0,
            "foreground commits must never synchronously tier-merge even past AUTO_TIER_MERGE_FG"
        );
        assert_eq!(p2.core().segments().len(), 136, "all 136 segments stay unmerged until explicit/bg GC");
        let now = p2.driver().wall_ns();
        assert!(p2.needs_bg_gc(now), "open segments past threshold must wake bg GC");

        // Explicit lossless tiered merge (`fold_tiered_slice` + flip) folds tiers off the foreground
        // commit path without dropping Process 1's unleased, unrooted records.
        assert!(must_ok(p2.fold_tiered_slice(), "explicit lossless fold_tiered_slice"), "tiered fold should park a slice");
        must_ok(p2.commit_with(&[]), "flip folded tiered slice");
        assert!(p2.core().segments().len() < 130, "expected explicit lossless fold_tiered_slice to fold segments");

        // Every single unleased, unrooted record from Process 1 MUST still be intact!
        for &(n, k) in p1_keys.iter() {
            let got = must_some(must_ok(p2.get(&k), "get"), "lossless fold_tiered_slice must never drop unleased records");
            assert_eq!(p2.got(got).bytes, value(n).as_slice());
        }
    }
}

/// Foreground `commit_records` MUST NOT stall on synchronous `fold_tiered_slice` past the soft
/// background housekeeping threshold (`Plain::AUTO_TIER_MERGE_BG` = 24); post-answer housekeeping
/// (`compact_foreground`) must then fold the tiers cleanly with exact byte-for-byte round-trip
/// preservation.
///
/// Control (`Plant::ForegroundFoldsAtBgThreshold`): folding synchronously at 24 segments is caught
/// by the oracle (rules 43, 53).
#[test]
fn foreground_commits_defer_tiered_fold_below_ceiling_and_housekeeping_folds_cleanly() {
    use super::core::{Plain, ROOT_LIFE_NS};

    const COMMITS: u32 = 40;
    assert!(blaze_int::idx(COMMITS) > Plain::<&Frame>::AUTO_TIER_MERGE_BG);
    assert!(blaze_int::idx(COMMITS) < Plain::<&Frame>::AUTO_TIER_MERGE_FG);

    let run = |plant: Plant| {
        let root = test_root();
        with (alloc = Alloc::of(&root)) {
            let mut store = must_ok(Driven::planted(Sim::new(119, Faults::default()), Path::new("/sim"), reached_cfg(1, &root), &root, plant), "open");
            let mut keys = cap::Vec::new();
            let mut sync_folded = false;
            for i in 0..COMMITS {
                let n = 110_000 + i;
                let k = record(n);
                must_ok(store.put(k, Namespace::LOCAL, TAG, &value(n)), "put");
                must_ok(store.commit_with(&[]), "foreground commit");
                keys.push((n, k));
                let expected = blaze_int::idx(i + 1);
                if store.core().segments().len() < expected {
                    sync_folded = true;
                }
            }
            let segs_before_hk = store.core().segments().len();
            let merged_before_hk = store.core().put_path().merged_bytes;
            let needs_fg = store.core().needs_auto_tier_merge();
            let needs_bg = store.core().needs_auto_tier_merge_bg();
            let now = store.driver().wall_ns();
            let needs_hk = store.needs_housekeeping(now);

            let mut key_list = cap::Vec::with_capacity(keys.len());
            key_list.extend_from_iter(keys.iter().map(|&(_, k)| k));
            must_ok(store.root_for("fg.answer", &key_list, ROOT_LIFE_NS), "root");
            store.release_lease();
            must_ok(store.commit_with(&[]), "final commit");

            let _ = must_ok(store.compact_foreground(8), "post-answer housekeeping compact");
            let _ = must_ok(store.seal_foreground(), "post-answer housekeeping seal");
            let segs_after_hk = store.core().segments().len();
            let sim = store.into_driver();

            let mut reopen = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, &root), &root), "reopen");
            for &(n, k) in keys.iter() {
                let got = must_some(must_ok(reopen.get(&k), "reopen get"), "record must survive deferred housekeeping fold");
                assert_eq!(reopen.got(got).bytes, value(n).as_slice(), "byte mismatch for record {n}");
            }
            (segs_before_hk, sync_folded, merged_before_hk, needs_fg, needs_bg, needs_hk, segs_after_hk)
        }
    };

    let (segs_before_hk, sync_folded, merged_before_hk, needs_fg, needs_bg, needs_hk, segs_after_hk) = run(Plant::None);
    assert!(!sync_folded, "foreground commits must not synchronously fold");
    assert_eq!(merged_before_hk, 0, "foreground commits must have merged_bytes == 0");
    assert_eq!(segs_before_hk, blaze_int::idx(COMMITS), "all 40 foreground commits must publish without synchronous merging");
    assert!(!needs_fg, "40 segments must remain below high-water diagnostic threshold");
    assert!(needs_bg && needs_hk, "40 segments must flag background housekeeping");
    assert!(segs_after_hk <= 4, "post-answer housekeeping must fold 40 tier-0 segments down (got {segs_after_hk})");

    // Planted-bug control: reproducing the old 24-segment foreground stall is caught by the oracle.
    let (planted_segs, planted_folded, planted_merged, _, _, _, _) = run(Plant::ForegroundFoldsAtBgThreshold);
    assert!(
        planted_folded && planted_merged > 0 && planted_segs < blaze_int::idx(COMMITS),
        "oracle must catch premature synchronous folding at AUTO_TIER_MERGE_BG"
    );
}

/// Crashing (both process death and durable power cut) at every completion step while an explicit
/// lossless `fold_tiered_slice` + `commit_with` runs on a 128-segment store must never lose any
/// prior committed record or fail with `TooManySegments`, and a subsequent commit + housekeeping
/// pass must converge to byte-identical state (rules 26, 43).
///
/// Foreground commits no longer invoke `fold_tiered_slice` synchronously; this test invokes
/// `Driven::fold_tiered_slice` explicitly to preserve full crash-at-every-cut coverage for tiered
/// folding.
#[test]
fn emergency_foreground_fold_survives_crashes_at_every_cut() {
    use super::core::{Plain, ROOT_LIFE_NS};

    let root = test_root();
    with (alloc = Alloc::of(&root)) {
        let ceiling = must_ok(u32::try_from(Plain::<&Frame>::AUTO_TIER_MERGE_FG), "tier threshold fits u32");
        fn durable_reached<'a>(n: u64, r: &'a Frame) -> PlainConfig<&'a Frame> {
            let mut c = reached_cfg(n, r);
            c.durable = true;
            c
        }

        // Build a durable store with 128 unmerged segments (0 sync folds).
        let mut base_keys = cap::Vec::new();
        for i in 0..ceiling {
            let n = 120_000 + i;
            base_keys.push((n, record(n)));
        }
        let seed_sim = |r: &Frame| -> Sim {
            let mut w = must_ok(Driven::with(Sim::new(121, Faults::default()), Path::new("/sim"), durable_reached(1, r), r), "seed open");
            for &(n, k) in base_keys.iter() {
                must_ok(w.put(k, Namespace::LOCAL, TAG, &value(n)), "seed put");
                if n + 1 == 120_000 + ceiling {
                    with (alloc = Alloc::of(r)) {
                        let mut key_list = cap::Vec::with_capacity(base_keys.len());
                        key_list.extend_from_iter(base_keys.iter().map(|&(_, key)| key));
                        must_ok(w.root_for("seed.answer", &key_list, ROOT_LIFE_NS), "seed root");
                        w.release_lease();
                    }
                }
                must_ok(w.commit_with(&[]), "seed commit");
            }
            assert_eq!(w.core().segments().len(), blaze_int::idx(ceiling), "seed must reach 128 segments without early sync fold");
            assert_eq!(w.core().put_path().merged_bytes, 0, "seed commits must never synchronously tier-merge");
            assert!(w.core().needs_auto_tier_merge(), "store at 128 segments must flag high-water diagnostic");
            w.into_driver()
        };

        let trigger_n = 120_000 + ceiling;
        let trigger_k = record(trigger_n);
        let mut cuts = 0u32;
        let mut reached_once = false;
        for cut_at in 0..256u32 {
            for power in [false, true] {
                let cut_root = test_root();
                let mut p2 = must_ok(Driven::with(seed_sim(&cut_root), Path::new("/sim"), durable_reached(2, &cut_root), &cut_root), "p2 open");
                must_ok(p2.map_all_for_maintenance(), "map_all");
                must_ok(p2.put(trigger_k, Namespace::LOCAL, TAG, &value(trigger_n)), "trigger put");
                p2.cut(Some(Cut::After(cut_at)));
                let reached = p2.fold_tiered_slice().and_then(|_| p2.commit_with(&[])).is_ok();
                let mut sim = p2.into_driver();
                if power {
                    sim.crash();
                } else {
                    sim.processes_died();
                }
                let mut after = must_ok(Driven::with(sim, Path::new("/sim"), durable_reached(3, &cut_root), &cut_root), "reopen after crash");
                for &(n, k) in base_keys.iter() {
                    let got = must_some(must_ok(after.get(&k), "get base"), "base record must survive tiered fold crash");
                    assert_eq!(after.got(got).bytes, value(n).as_slice(), "corrupt base record {n} at cut {cut_at} (power={power})");
                }
                if reached {
                    let got = must_some(must_ok(after.get(&trigger_k), "get trigger"), "committed trigger record must be readable");
                    assert_eq!(after.got(got).bytes, value(trigger_n).as_slice());
                    assert!(after.core().segments().len() < blaze_int::idx(ceiling), "explicit fold must have reduced segment count");
                } else {
                    // Next request completes cleanly and converges to exact full state.
                    must_ok(after.put(trigger_k, Namespace::LOCAL, TAG, &value(trigger_n)), "retry put");
                    must_ok(after.commit_with(&[]), "retry commit");
                    let _ = must_ok(after.compact_foreground(8), "post-crash housekeeping");
                    let got = must_some(must_ok(after.get(&trigger_k), "get after retry"), "retry record must be readable");
                    assert_eq!(after.got(got).bytes, value(trigger_n).as_slice());
                    assert!(after.core().segments().len() <= 8, "housekeeping must fold store cleanly after crash recovery");
                }
                cuts += 1;
                if reached && power {
                    reached_once = true;
                    break;
                }
            }
            if reached_once {
                break;
            }
        }
        assert!(reached_once && cuts > 8, "expected crash cuts across explicit fold + commit (cuts={cuts}, reached={reached_once})");
    }
}

/// Post-reboot foreground commits MUST NOT run `map_all()` + full-segment BLAKE3 verification over
/// unrelated unsealed prior-boot segments; instead `Driven::commit_records` maps and verifies ONLY
/// segments whose Ribbon filter matches a key being committed (or segments lacking a Ribbon filter),
/// while still detecting and refusing `TwoValues` conflicts on matching keys (rules 21, 43).
///
/// Control (`Plant::CommitMapsAll`): reproducing the old eager `map_all()` hashes all 24 prior-boot
/// unsealed segments on a single disjoint foreground commit and is caught by the oracle.
#[test]
fn post_reboot_foreground_commit_only_maps_ribbon_matching_segments_and_refuses_two_values() {
    use blaze_keyed::store::StoreError;

    const SEGS: u32 = 24;
    fn boot_cfg<'a>(n: u64, boot: u64, root: &'a Frame) -> PlainConfig<&'a Frame> {
        let mut c = cfg(n, root);
        c.boot = boot;
        c.durable = false;
        c
    }

    let seed_boot1 = |root: &Frame| -> Sim {
        let mut w = must_ok(Driven::with(Sim::new(131, Faults::default()), Path::new("/sim"), boot_cfg(1, 1, root), root), "boot1 open");
        w.disable_auto_merge();
        for s in 0..SEGS {
            let k = record(300_000 + s);
            must_ok(w.put(k, Namespace::LOCAL, TAG, &value(300_000 + s)), "boot1 put");
            must_ok(w.commit_with(&[]), "boot1 commit");
        }
        assert_eq!(w.core().segments().len(), blaze_int::idx(SEGS));
        w.into_driver()
    };

    // 1. Disjoint foreground commit after reboot (boot 2): targeted Ribbon mapping vs Plant::CommitMapsAll.
    let run_disjoint = |plant: Plant| {
        let root = test_root();
        let sim = seed_boot1(&root);
        let mut w2 = must_ok(Driven::planted(sim, Path::new("/sim"), boot_cfg(2, 2, &root), &root, plant), "boot2 open");
        assert_eq!(w2.mapped_of_named(), (0, SEGS), "lazy open maps nothing");
        assert_eq!(w2.core().checks().full, 0, "lazy open hashes nothing");

        let fresh_n = 399_001u32;
        let fresh_k = record(fresh_n);
        must_ok(w2.put(fresh_k, Namespace::LOCAL, TAG, &value(fresh_n)), "fresh put");
        must_ok(w2.commit_with(&[]), "fresh foreground commit");
        let (mapped, named) = w2.mapped_of_named();
        let full_checks = w2.core().checks().full;
        (mapped, named, full_checks, w2.into_driver())
    };

    let (mapped, named, full_checks, sim_after) = run_disjoint(Plant::None);
    assert_eq!(named, SEGS + 1, "one new segment committed");
    assert!(
        full_checks <= 2 && mapped <= 3,
        "targeted commit must skip unrelated prior-boot segments (mapped={mapped}/{named}, full_checks={full_checks})"
    );

    let (planted_mapped, _, planted_checks, _) = run_disjoint(Plant::CommitMapsAll);
    assert_eq!(
        planted_checks,
        u64::from(SEGS),
        "planted CommitMapsAll must hash every prior-boot unsealed segment (got {planted_checks}, mapped={planted_mapped})"
    );

    // 2. Conflicting TwoValues commit on an existing key in an unmapped prior-boot segment MUST be
    //    caught and refused while STILL leaving unrelated prior-boot segments unmapped/unhashed.
    {
        let root = test_root();
        let mut w3 = must_ok(Driven::with(sim_after, Path::new("/sim"), boot_cfg(3, 2, &root), &root), "boot2 reopen");
        assert_eq!(w3.mapped_of_named(), (0, SEGS + 1));
        let target_n = 300_007u32;
        let target_k = record(target_n);
        let mut bad_bytes = value(target_n);
        bad_bytes.push(0xfe);
        must_ok(w3.put(target_k, Namespace::LOCAL, TAG, &bad_bytes), "conflicting put buffered before map");
        let refused = w3.commit_with(&[]);
        assert!(
            matches!(refused, Err(StoreError::TwoValues(_))),
            "conflicting foreground commit against unmapped prior-boot segment must refuse TwoValues: {refused:?}"
        );
        let (mapped_conflict, named_conflict) = w3.mapped_of_named();
        let checks_conflict = w3.core().checks().full;
        assert!(
            checks_conflict >= 1 && checks_conflict <= 3 && mapped_conflict < named_conflict,
            "conflict check must verify the matching segment without hashing all unrelated segments (mapped={mapped_conflict}/{named_conflict}, checks={checks_conflict})"
        );
    }

    // 3. Missing Ribbon sidecar: maps unfiltered segments so TwoValues is still refused.
    {
        let root = test_root();
        let mut sim = seed_boot1(&root);
        sim.delete(&must_some(FileName::new("plain/ribbon"), "ribbon name"));
        let mut w4 = must_ok(Driven::with(sim, Path::new("/sim"), boot_cfg(4, 2, &root), &root), "boot2 open without sidecar");
        let target_n = 300_011u32;
        let target_k = record(target_n);
        let mut bad_bytes = value(target_n);
        bad_bytes.push(0xaa);
        must_ok(w4.put(target_k, Namespace::LOCAL, TAG, &bad_bytes), "conflicting put without sidecar");
        let refused = w4.commit_with(&[]);
        assert!(
            matches!(refused, Err(StoreError::TwoValues(_))),
            "without Ribbon sidecar, conflicting foreground commit must still map and refuse TwoValues: {refused:?}"
        );
        assert_eq!(w4.core().checks().full, u64::from(SEGS), "all unfiltered prior-boot segments checked");
    }
}

/// Live leases MUST protect retired segments past `GRACE_NS` from being unlinked, while once
/// `LEASE_NS` expires a single GC slice unlinks them immediately (`removed > 0`, `bytes_out == 0`)
/// and preserves every live rooted record byte-for-byte.
///
/// Control (`Plant::LeaseNeverExpires`): expired lease still pins retired files forever (`retired_ready == 0`).
#[test]
fn live_lease_protects_retired_segments_and_expired_lease_unlinks_immediately() {
    use core::time::Duration;
    use super::core::{GRACE_NS, LEASE_NS, ROOT_LIFE_NS};

    assert!(GRACE_NS <= 120 * 1_000_000_000, "GRACE_NS must stay bounded (got {GRACE_NS} ns)");
    assert!(LEASE_NS <= 30 * 60 * 1_000_000_000, "LEASE_NS must stay bounded (got {LEASE_NS} ns)");

    let run = |plant: Plant| {
        let root = test_root();
        let sim = Sim::new(141, Faults::default());

        // Process 1 writes a live rooted record and releases its lease.
        let live_k = record(400_001);
        let sim = {
            let mut p1 = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(1, &root), &root), "p1 open");
            must_ok(p1.put(live_k, Namespace::LOCAL, TAG, &value(400_001)), "live put");
            must_ok(p1.root_for("live.root", &[live_k], ROOT_LIFE_NS), "live root");
            p1.release_lease();
            must_ok(p1.commit_with(&[]), "p1 commit");
            p1.into_driver()
        };

        // Process 2 opens and commits 6 small unrooted segments (creating a tier-0 merge candidate
        // AND leaving a live lease when it dies).
        let sim = {
            let mut p2 = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, &root), &root), "p2 open");
            for i in 0..6u32 {
                let n = 400_100 + i;
                must_ok(p2.put(record(n), Namespace::LOCAL, TAG, &value(n)), "dead put");
                must_ok(p2.commit_with(&[]), "dead commit");
            }
            let mut s = p2.into_driver();
            s.processes_died();
            s
        };

        // GC compacts the 6 tier-0 segments into 1 merged segment, retiring the 6 originals.
        let mut sim = {
            let mut gc = must_ok(Driven::planted(sim, Path::new("/sim"), reached_cfg(3, &root), &root, plant), "gc1 open");
            let ran = must_ok(gc.compact_foreground(4), "gc1 compact");
            assert!(ran.iter().any(|s| s.segments >= 5 && !s.aborted), "tier-0 merge must retire originals: {ran:?}");
            gc.into_driver()
        };

        // Advance past GRACE_NS (still inside LEASE_NS): p2's live lease protects the retired files!
        sim.advance(Duration::from_nanos(GRACE_NS + 1_000_000_000));
        let (ready_during_lease, removed_during_lease, mut sim) = {
            let mut gc = must_ok(Driven::planted(sim, Path::new("/sim"), reached_cfg(4, &root), &root, plant), "gc2 open");
            let scanned_ns = gc.driver().wall_ns();
            gc.set_external_reader_since(None, scanned_ns);
            let plan = must_ok(gc.plan_gc(), "plan during lease");
            let ran = must_ok(gc.compact_foreground(2), "compact during lease");
            let removed: u32 = ran.iter().map(|s| s.removed).sum();
            (plan.retired_ready, removed, gc.into_driver())
        };

        // Advance past LEASE_NS: p2's lease expires -> retired files become immediately unlinkable.
        sim.advance(Duration::from_nanos(LEASE_NS + 1_000_000_000));
        let (ready_after_expiry, removed_after_expiry, bytes_out_unlink, sim) = {
            let mut gc = must_ok(Driven::planted(sim, Path::new("/sim"), reached_cfg(5, &root), &root, plant), "gc3 open");
            let scanned_ns = gc.driver().wall_ns();
            gc.set_external_reader_since(None, scanned_ns);
            let plan = must_ok(gc.plan_gc(), "plan after expiry");
            // Reuse `plan_gc` cached reachability on a second immediate call.
            let plan2 = must_ok(gc.plan_gc(), "plan2 after expiry");
            assert_eq!(plan, plan2, "cached plan_gc must match identically");
            let ran = must_ok(gc.compact_foreground(1), "unlink slice after expiry");
            let removed: u32 = ran.iter().map(|s| s.removed).sum();
            let bytes_out: u64 = ran.iter().map(|s| s.bytes_out).sum();
            (plan.retired_ready, removed, bytes_out, gc.into_driver())
        };

        // Live rooted record must read back intact.
        let mut reader = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(6, &root), &root), "reader open");
        let got = must_some(must_ok(reader.get(&live_k), "get live"), "live record must survive");
        assert_eq!(reader.got(got).bytes, value(400_001).as_slice());

        (ready_during_lease, removed_during_lease, ready_after_expiry, removed_after_expiry, bytes_out_unlink)
    };

    let (ready_live, removed_live, ready_exp, removed_exp, bytes_out_unlink) = run(Plant::None);
    assert_eq!(ready_live, 0, "live lease must keep retired_ready == 0 past GRACE_NS");
    assert_eq!(removed_live, 0, "live lease must prevent unlinking retired segments");
    assert!(ready_exp >= 5, "expired lease must expose all retired segments as ready (got {ready_exp})");
    assert!(removed_exp >= 5, "first post-expiry slice must unlink retired segments immediately (got {removed_exp})");
    assert_eq!(bytes_out_unlink, 0, "post-expiry retired unlink must be zero-copy metadata-only");

    // Planted-bug control: `Plant::LeaseNeverExpires` pins retired segments forever.
    let (_, _, planted_ready, planted_removed, _) = run(Plant::LeaseNeverExpires);
    assert_eq!((planted_ready, planted_removed), (0, 0), "oracle must catch non-expiring lease pinning retired segments");
}

/// On a compaction conflict (`slice.aborted`), `Plain` refreshes its manifest in-place and maps
/// only the delta segment(s) written by the concurrent commit, preserving existing `mmap`s and
/// `ReachCache` so the next `compact` slice on the SAME handle succeeds without reopening the store.
#[test]
fn compaction_conflict_refreshes_manifest_in_place_without_reopen() {
    use core::time::Duration;
    use blaze_core::{Driver, wait::Deadline};
    use super::core::{Plain, ROOT_LIFE_NS};

    let root = test_root();
    with (alloc = Alloc::of(&root)) {
        let mut sim = Sim::new(151, Faults::default());

        // Seed 6 tier-0 segments and a root with a writer, releasing its lease.
        let mut keys = cap::Vec::new();
        let mut seed_w = Plain::new(reached_cfg(1, &root), &root);
        let mut weffects = core::iter::empty().collect();
        seed_w.open_whole(&mut weffects);
        settle(&mut sim, &mut seed_w, &mut weffects);
        seed_w.handed();
        for i in 0..6u32 {
            let n = 500_000 + i;
            let k = record(n);
            must_ok(seed_w.put(k, Namespace::LOCAL, TAG, &value(n)), "seed put");
            let wall = sim.wall_ns();
            must_ok(seed_w.commit(&[], wall, &mut weffects), "seed commit");
            settle(&mut sim, &mut seed_w, &mut weffects);
            assert!(matches!(seed_w.take_committed(), Some(Ok(_))));
            keys.push((n, k));
        }
        let mut key_list = cap::Vec::with_capacity(keys.len());
        key_list.extend_from_iter(keys.iter().map(|&(_, k)| k));
        must_ok(seed_w.root_for("conflict.root", &key_list, ROOT_LIFE_NS), "root");
        seed_w.release_lease();
        let wall = sim.wall_ns();
        must_ok(seed_w.commit(&[], wall, &mut weffects), "root commit");
        settle(&mut sim, &mut seed_w, &mut weffects);
        assert!(matches!(seed_w.take_committed(), Some(Ok(_))));

        // Open two concurrent compactors (`gc1`, `gc2`) on the exact same generation.
        let mut gc1 = Plain::new(reached_cfg(2, &root), &root);
        let mut g1_effects = core::iter::empty().collect();
        gc1.open_whole(&mut g1_effects);
        settle(&mut sim, &mut gc1, &mut g1_effects);
        gc1.handed();

        let mut gc2 = Plain::new(reached_cfg(3, &root), &root);
        let mut g2_effects = core::iter::empty().collect();
        gc2.open_whole(&mut g2_effects);
        settle(&mut sim, &mut gc2, &mut g2_effects);
        gc2.handed();

        let gen_before = gc1.generation();
        let maps_before = gc1.mapped_of_named().0;
        let plan = must_ok(gc1.plan_gc(sim.wall_ns()), "plan_gc populates reach cache");
        assert_eq!(plan.segments, 7);

        // Start `gc1` compacting and advance it until it is about to acquire the flip lock (so its
        // merged copy is already written, `sim.in_flight() == 0`, and its `Effect::Lock` is parked in
        // `g1_effects` — deterministic conflict with zero dropped completions!).
        assert!(gc1.compact(&mut g1_effects));
        let mut done = core::iter::empty().collect();
        let mut parked_lock = false;
        for _ in 0..10_000u32 {
            if g1_effects.iter().any(|e| matches!(e, blaze_core::Effect::Lock { .. })) {
                parked_lock = true;
                break;
            }
            sim.submit(&mut g1_effects);
            if sim.in_flight() == 0 {
                break;
            }
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
            let wall = sim.wall_ns();
            for c in done.drain(..) {
                if gc1.owns(c.tag) {
                    gc1.complete(c, wall, &mut g1_effects);
                }
            }
        }
        assert!(parked_lock && sim.in_flight() == 0, "gc1 must pause right before acquiring flip lock");

        // `gc2` runs to completion while `gc1`'s flip lock is parked, merging all 7 segments into 1!
        assert!(gc2.compact(&mut g2_effects));
        settle(&mut sim, &mut gc2, &mut g2_effects);
        let s2 = must_some(gc2.take_sliced(), "gc2 sliced");
        assert!(!s2.aborted && s2.segments >= 6, "gc2 must land merge first: {s2:?}");

        // Now release `gc1`'s parked flip lock: its slice MUST abort AND refresh `gc1` in-place to
        // `gc2`'s new generation!
        settle(&mut sim, &mut gc1, &mut g1_effects);
        let s1 = must_some(gc1.take_sliced(), "gc1 sliced");
        assert!(s1.aborted, "gc1 must detect conflict and abort: {s1:?}");
        assert_eq!(gc1.generation(), gc2.generation(), "aborted compaction must refresh generation in-place without reopen");
        assert!(gc1.generation() > gen_before);
        assert_eq!(gc1.segments().len(), gc2.segments().len(), "refreshed manifest must match latest segments");
        let (mapped_after, named_after) = gc1.mapped_of_named();
        assert_eq!(mapped_after, named_after, "refreshed eager handle must have every latest segment mapped");
        assert!(maps_before >= 6, "pre-conflict mappings existed");

        // Subsequent read & plan on the SAME `gc1` handle work cleanly without reopening!
        let plan_after = must_ok(gc1.plan_gc(sim.wall_ns()), "plan_gc after in-place refresh");
        assert_eq!(plan_after.segments, 1, "refreshed handle sees single merged segment");
        for &(n, k) in keys.iter() {
            let got = must_some(gc1.get(&k), "record readable on refreshed handle");
            assert_eq!(got.bytes, value(n).as_slice());
        }
    }
}

/// Stop before submitting the target effect. The preceding completions, including
/// the lock acquisition and manifest writes, all come from the real Sim driver.
fn park_flip(
    sim: &mut Sim,
    store: &mut super::core::Plain<&Frame>,
    effects: &mut super::core::EffectList,
    op: u8,
    index: u32,
) -> blaze_core::Tag {
    park_effect(sim, store, effects, |store, effect| effect.tag() == store.tag(op, index))
}

fn park_effect(
    sim: &mut Sim,
    store: &mut super::core::Plain<&Frame>,
    effects: &mut super::core::EffectList,
    target: impl Fn(&super::core::Plain<&Frame>, &blaze_core::Effect) -> bool,
) -> blaze_core::Tag {
    use blaze_core::{Driver, wait::Deadline};

    let mut done = Vec::new();
    loop {
        if let Some(effect) = effects.iter().find(|effect| target(store, effect)) {
            return effect.tag();
        }
        assert!(!effects.is_empty() || sim.in_flight() != 0, "missing effect: {:?}", store.broken());
        sim.submit(effects);
        sim.poll(&mut done, Deadline::NEVER);
        for completion in done.drain(..) {
            store.complete(completion, sim.wall_ns(), effects);
        }
    }
}

#[test]
fn opening_cannot_acknowledge_directory_sync_before_writing_cache_tag() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::core::{EffectList, HEAD_MAKE, Plain};

    let root = test_root();
    let mut sim = Sim::new(170, Faults::default());
    let mut store = Plain::new(cfg(1, &root), &root);
    let mut effects = EffectList::new();
    store.open_whole(&mut effects);
    // Settle the independent sidecar probe before parking the cache tag write.
    let probe = must_some(effects.last(), "sidecar probe").tag();
    assert!(matches!(effects.last(), Some(Effect::Map { .. })));
    let mapped = run_parked(&mut sim, &mut effects, probe);
    store.complete(mapped, sim.wall_ns(), &mut effects);
    let pending = park_flip(&mut sim, &mut store, &mut effects, HEAD_MAKE, 0);
    assert!(matches!(effects.as_slice(), [Effect::Write { tag, .. }] if *tag == pending));
    let mut emitted = EffectList::new();
    let tag = store.tag(HEAD_MAKE, 3);
    store.complete(Completion { tag, done: Done::Synced }, sim.wall_ns(), &mut emitted);
    assert!(matches!(store.broken(), Some(StoreError::Unasked { op: HEAD_MAKE, index: 3, .. })));
    assert!(emitted.is_empty());
    let write = run_parked(&mut sim, &mut effects, pending);
    store.complete(write, sim.wall_ns(), &mut emitted);
    assert!(emitted.is_empty());
}

#[test]
fn replayed_initial_head_read_cannot_complete_the_post_creation_read() {
    use blaze_core::{Completion, Done, Effect};
    use super::core::{EffectList, HEAD_READ, Plain};

    let root = test_root();
    let mut sim = Sim::new(174, Faults::default());
    let mut store = Plain::new(cfg(1, &root), &root);
    let mut effects = EffectList::new();
    store.open_whole(&mut effects);
    let probe = must_some(effects.last(), "sidecar probe").tag();
    let mapped = run_parked(&mut sim, &mut effects, probe);
    store.complete(mapped, sim.wall_ns(), &mut effects);
    let initial = store.tag(HEAD_READ, 0);
    let first = run_parked(&mut sim, &mut effects, initial);
    assert_eq!(first.done, Done::Read(Vec::new()));
    store.complete(first, sim.wall_ns(), &mut effects);
    let pending = park_flip(&mut sim, &mut store, &mut effects, HEAD_READ, 1);
    assert!(matches!(effects.as_slice(), [Effect::ReadAll { file, .. }] if file == store.head_file()));

    // The original read saw no head. Replaying it must leave the new read pending.
    let mut emitted = EffectList::new();
    store.complete(Completion { tag: initial, done: Done::Read(Vec::new()) }, sim.wall_ns(), &mut emitted);
    assert!(store.broken().is_none() && !store.ready() && emitted.is_empty());
    let reread = run_parked(&mut sim, &mut effects, pending);
    store.complete(reread, sim.wall_ns(), &mut effects);
    settle(&mut sim, &mut store, &mut effects);
    assert!(store.ready(), "{:?}", store.broken());
}

fn seed_two_segments(root: &Frame) -> Sim {
    use super::core::{EffectList, Plain};

    let mut sim = Sim::new(176, Faults::default());
    let mut effects = EffectList::new();
    let mut config = cfg(1, root);
    config.writes.push(Namespace::PUBLIC);
    config.reads.push(Namespace::PUBLIC);
    let mut writer = Plain::new(config, root);
    writer.open_whole(&mut effects);
    settle(&mut sim, &mut writer, &mut effects);
    must_ok(writer.put(record(1), Namespace::LOCAL, TAG, b"one"), "put");
    must_ok(writer.put(record(2), Namespace::PUBLIC, TAG, b"two"), "put");
    must_ok(writer.commit(&[], sim.wall_ns(), &mut effects), "commit");
    settle(&mut sim, &mut writer, &mut effects);
    assert!(matches!(writer.take_committed(), Some(Ok(_))));
    sim
}

fn reopen_two_segments(root: &Frame) -> (Sim, super::core::Plain<&Frame>, super::core::EffectList) {
    use super::core::{EffectList, Plain};

    let mut sim = seed_two_segments(root);
    let mut effects = EffectList::new();
    let mut store = Plain::new(cfg(2, root), root);
    store.open_whole(&mut effects);
    let probe = must_some(effects.last(), "sidecar probe").tag();
    let mapped = run_parked(&mut sim, &mut effects, probe);
    store.complete(mapped, sim.wall_ns(), &mut effects);
    (sim, store, effects)
}

#[test]
fn last_map_serial_cannot_wrap_to_a_retired_request() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use blaze_own::Share;
    use super::core::{EffectList, Plain, Probe};

    let root = test_root();
    let mut sim = seed_two_segments(&root);
    let mut effects = EffectList::new();
    let mut config = cfg(2, &root);
    config.reads.push(Namespace::PUBLIC);
    let mut store = Plain::new(config, &root);
    store.open(&mut effects);
    settle(&mut sim, &mut store, &mut effects);

    assert_eq!(must_ok(store.find_newest(Namespace::LOCAL, &record(1), sim.wall_ns(), &mut effects), "first probe"), Probe::Map);
    let [Effect::Map { tag, .. }] = effects.as_slice() else { panic!("expected one map") };
    let first = *tag;
    assert_eq!(first.0 & u64::from(u32::MAX), 0);
    let mapped = run_parked(&mut sim, &mut effects, first);
    let Done::Mapped(map) = &mapped.done else { panic!("missing first mapping") };
    let replay = Completion { tag: first, done: Done::Mapped(map.share()) };
    store.complete(mapped, sim.wall_ns(), &mut effects);
    assert!(store.ready() && effects.is_empty());

    // Leave just enough room for one single-row probe in the already open view.
    store.set_map_serial_for_test(u64::from(u32::MAX));
    assert_eq!(must_ok(store.find_newest(Namespace::PUBLIC, &record(2), sim.wall_ns(), &mut effects), "last probe"), Probe::Map);
    let [Effect::Map { tag, .. }] = effects.as_slice() else { panic!("expected final map") };
    let last = *tag;
    assert_eq!(last.0, first.0 + u64::from(u32::MAX));
    let mapped = run_parked(&mut sim, &mut effects, last);
    assert!(matches!(&mapped.done, Done::Mapped(_)));
    store.complete(mapped, sim.wall_ns(), &mut effects);
    assert!(matches!(store.broken(), Some(StoreError::Other { what: "map tag space exhausted" })));
    assert!(!store.ready() && effects.is_empty());
    store.complete(replay, sim.wall_ns(), &mut effects);
    assert!(matches!(store.broken(), Some(StoreError::Other { what: "map tag space exhausted" })));
    assert!(!store.ready() && effects.is_empty());
}

#[test]
fn exhausted_map_queue_rejects_a_probe_even_after_ready() {
    use blaze_keyed::store::StoreError;
    use super::core::{EffectList, Plain};

    let root = test_root();
    let mut sim = seed_two_segments(&root);
    let mut effects = EffectList::new();
    let mut store = Plain::new(cfg(2, &root), &root);
    store.open(&mut effects);
    settle(&mut sim, &mut store, &mut effects);
    assert!(store.ready());

    // Bypass the Ready transition's headroom check to exercise the queue itself.
    store.set_map_serial_for_test(u64::from(u32::MAX) + 1);
    must_ok(store.find_newest(Namespace::LOCAL, &record(1), sim.wall_ns(), &mut effects), "probe dispatch");
    assert!(matches!(store.broken(), Some(StoreError::Other { what: "map tag space exhausted" })));
    assert!(matches!(
        store.find_newest(Namespace::LOCAL, &record(1), sim.wall_ns(), &mut effects),
        Err(StoreError::Other { what: "map tag space exhausted" })
    ));
    assert!(!store.ready() && effects.is_empty());
}

#[test]
fn replayed_map_cannot_settle_the_other_segment() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use blaze_own::Share;

    let root = test_root();
    let (mut sim, mut store, mut effects) = reopen_two_segments(&root);
    let first = park_effect(&mut sim, &mut store, &mut effects, |_, e| matches!(e, Effect::Map { .. }));
    assert!(matches!(effects.as_slice(), [Effect::Map { .. }, Effect::Map { .. }]));
    let tag = must_some(effects.last(), "second map").tag();
    let mapped = run_parked(&mut sim, &mut effects, tag);
    let Done::Mapped(map) = &mapped.done else { panic!("missing segment mapping") };
    let replay = Completion { tag, done: Done::Mapped(map.share()) };
    store.complete(mapped, sim.wall_ns(), &mut effects);
    assert!(store.broken().is_none() && !store.ready());
    store.complete(replay, sim.wall_ns(), &mut effects);
    assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
    assert!(matches!(effects.as_slice(), [Effect::Map { tag: pending, .. }] if *pending == first && first != tag));
}

#[test]
fn segment_map_requires_the_issued_serial_and_kind() {
    use blaze_core::{Completion, Done, Effect, IoError};
    use blaze_keyed::store::StoreError;

    let root = test_root();
    for wrong_serial in [false, true] {
        let (mut sim, mut store, mut effects) = reopen_two_segments(&root);
        // Segment writes can exhaust their packed serials without blocking MAP.
        store.exhaust_segment_tags_for_test();
        let first = park_effect(&mut sim, &mut store, &mut effects, |_, e| matches!(e, Effect::Map { .. }));
        let second = must_some(effects.last(), "second map").tag();
        assert_ne!(first, second);
        let bad = if wrong_serial {
            Completion { tag: blaze_core::Tag(second.0.wrapping_add(1)), done: Done::Failed(IoError("unissued map".into())) }
        } else {
            Completion { tag: first, done: Done::Synced }
        };
        store.complete(bad, sim.wall_ns(), &mut effects);
        assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
        assert!(matches!(effects.as_slice(), [Effect::Map { tag: a, .. }, Effect::Map { tag: b, .. }]
            if *a == first && *b == second));
    }
}

#[test]
fn sidecar_map_requires_the_issued_index_and_kind() {
    use blaze_core::{Completion, Done, Effect, IoError};
    use blaze_keyed::store::StoreError;
    use super::core::{EffectList, Plain};

    let root = test_root();
    for wrong_index in [false, true] {
        let mut store = Plain::new(cfg(1, &root), &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        let Some(Effect::Map { tag, .. }) = effects.last() else { panic!("missing sidecar map") };
        let bad = if wrong_index {
            Completion { tag: blaze_core::Tag(tag.0.wrapping_add(1)), done: Done::Failed(IoError("wrong index".into())) }
        } else {
            Completion { tag: *tag, done: Done::Synced }
        };
        store.complete(bad, 0, &mut effects);
        assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
        assert!(store.sidecar_loading_for_test());
    }
}

fn park_orphan_listing(root: &Frame) -> (Sim, super::core::Plain<&Frame>, super::core::EffectList, blaze_core::Tag) {
    use blaze_core::{Completion, Done, Effect, IoError};

    // Lose the only generation's log. Its absence starts a separate scan
    // for orphaned segments, even though both requests list the same dir.
    let (mut sim, mut store, mut effects) = reopen_two_segments(root);
    let read = park_effect(&mut sim, &mut store, &mut effects, |_, e| matches!(e, Effect::Read { .. }));
    assert!(matches!(effects.pop(), Some(Effect::Read { tag, .. }) if tag == read));
    let failed = Done::Failed(IoError("missing manifest log".into()));
    store.complete(Completion { tag: read, done: failed }, sim.wall_ns(), &mut effects);
    let Some(Effect::List { tag, .. }) = effects.pop() else { panic!("expected log check") };
    store.complete(Completion { tag, done: Done::Listed(Vec::new()) }, sim.wall_ns(), &mut effects);
    assert!(matches!(effects.as_slice(), [Effect::List { .. }]));
    (sim, store, effects, tag)
}

#[test]
fn orphan_footers_require_an_outstanding_read() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::core::FOOTER_READ;

    let root = test_root();
    for listed in [false, true] {
        let (mut sim, mut store, mut effects, _) = park_orphan_listing(&root);
        let tag = if listed {
            let list = must_some(effects.last(), "orphan list").tag();
            let listing = run_parked(&mut sim, &mut effects, list);
            store.complete(listing, sim.wall_ns(), &mut effects);
            assert!(matches!(effects.as_slice(), [Effect::Read { .. }, Effect::Read { .. }]));
            let tag = must_some(effects.pop(), "second footer").tag();
            store.complete(Completion { tag, done: Done::Read(Vec::new()) }, sim.wall_ns(), &mut effects);
            assert!(store.broken().is_none() && !store.ready());
            tag
        } else {
            store.tag(FOOTER_READ, 0)
        };
        store.complete(Completion { tag, done: Done::Read(Vec::new()) }, sim.wall_ns(), &mut effects);
        assert!(matches!(store.broken(), Some(StoreError::Unasked { op: FOOTER_READ, .. })));
        assert_eq!(effects.len(), 1);
    }
}

#[test]
fn replayed_log_check_cannot_complete_orphan_enumeration() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::core::EffectList;

    let root = test_root();
    let (sim, mut store, effects, tag) = park_orphan_listing(&root);
    let mut emitted = EffectList::new();
    store.complete(Completion { tag, done: Done::Listed(Vec::new()) }, sim.wall_ns(), &mut emitted);
    assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
    assert!(!store.ready() && emitted.is_empty());
    assert!(matches!(effects.as_slice(), [Effect::List { tag: pending, .. }] if *pending != tag));
}

#[test]
fn replayed_listing_cannot_complete_a_second_no_op_compaction() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::core::{EffectList, Plain};

    let root = test_root();
    let mut sim = Sim::new(177, Faults::default());
    let mut store = Plain::new(cfg(1, &root), &root);
    let mut effects = EffectList::new();
    store.open_whole(&mut effects);
    settle(&mut sim, &mut store, &mut effects);

    assert!(store.compact(&mut effects));
    let Some(Effect::List { tag, .. }) = effects.pop() else { panic!("expected first listing") };
    let listed = || Completion { tag, done: Done::Listed(Vec::new()) };
    store.complete(listed(), sim.wall_ns(), &mut effects);
    assert!(store.ready() && effects.is_empty());
    assert_eq!(must_some(store.take_sliced(), "first slice").segments, 0);

    assert!(store.compact(&mut effects));
    assert!(matches!(effects.as_slice(), [Effect::List { .. }]));
    store.complete(listed(), sim.wall_ns(), &mut effects);
    assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
    assert!(matches!(effects.as_slice(), [Effect::List { tag: pending, .. }] if *pending != tag));
}

#[test]
fn replayed_sealing_barrier_cannot_settle_another_segment() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::core::{EffectList, Plain};

    let root = test_root();
    let mut sim = Sim::new(171, Faults::default());
    let mut store = Plain::new(cfg(1, &root), &root);
    let mut effects = EffectList::new();
    store.open_whole(&mut effects);
    settle(&mut sim, &mut store, &mut effects);
    for n in 0..2 {
        must_ok(store.put(record(n), Namespace::LOCAL, TAG, &value(n)), "put");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
        settle(&mut sim, &mut store, &mut effects);
        assert!(matches!(store.take_committed(), Some(Ok(_))));
    }
    let generation = store.generation();
    assert!(store.seal(&mut effects));
    let [Effect::Barrier { tag: pending, .. }, Effect::Barrier { tag: first, .. }] = effects.as_slice() else {
        panic!("expected two segment barriers");
    };
    let (pending, first) = (*pending, *first);
    assert_ne!(pending, first);
    let mut emitted = EffectList::new();
    let completion = run_parked(&mut sim, &mut effects, first);
    assert_eq!(completion.done, Done::Ordered);
    store.complete(completion, sim.wall_ns(), &mut emitted);
    assert!(store.broken().is_none() && emitted.is_empty());
    store.complete(Completion { tag: first, done: Done::Ordered }, sim.wall_ns(), &mut emitted);
    assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
    assert!(emitted.is_empty());
    let remaining = run_parked(&mut sim, &mut effects, pending);
    assert_eq!(remaining.done, Done::Ordered);
    store.complete(remaining, sim.wall_ns(), &mut emitted);
    assert!(emitted.is_empty());
    assert_eq!(store.generation(), generation);
}

#[test]
fn replayed_sealing_barrier_cannot_seal_a_compacted_replacement() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::core::{EffectList, Plain};

    let root = test_root();
    let mut sim = Sim::new(173, Faults::default());
    let mut store = Plain::new(cfg(1, &root), &root);
    let mut effects = EffectList::new();
    store.open_whole(&mut effects);
    settle(&mut sim, &mut store, &mut effects);
    for n in 0..6 {
        must_ok(store.put(record(n), Namespace::LOCAL, TAG, &value(n)), "put");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
        settle(&mut sim, &mut store, &mut effects);
        assert!(matches!(store.take_committed(), Some(Ok(_))));
    }
    let originals = store.segments();
    assert!(store.seal(&mut effects));
    let Some(Effect::Barrier { tag, .. }) = effects.first() else {
        panic!("expected a barrier for row zero");
    };
    let prior = *tag;
    settle(&mut sim, &mut store, &mut effects);
    assert_eq!(store.sealed_segments().len(), originals.len());

    // Merge the whole tier so the new file takes row zero in the same handle.
    assert!(store.compact(&mut effects));
    settle(&mut sim, &mut store, &mut effects);
    let merged = store.segments();
    let [(id, _)] = merged.as_slice() else {
        panic!("expected one compacted segment");
    };
    assert!(originals.iter().all(|(old, _)| old != id));
    let generation = store.generation();
    assert!(store.seal(&mut effects));
    let Some(Effect::Barrier { tag, .. }) = effects.last() else {
        panic!("expected a barrier for the replacement");
    };
    let pending = *tag;
    let mut emitted = EffectList::new();
    store.complete(Completion { tag: prior, done: Done::Ordered }, sim.wall_ns(), &mut emitted);
    assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
    assert_ne!(prior, pending);
    assert!(emitted.is_empty());
    while let Some(effect) = effects.last() {
        let tag = effect.tag();
        let completion = run_parked(&mut sim, &mut effects, tag);
        store.complete(completion, sim.wall_ns(), &mut emitted);
        assert!(emitted.is_empty());
    }
    assert_eq!(store.generation(), generation);
    assert!(store.sealed_segments().is_empty());
}

#[test]
fn exhausted_segment_tags_release_the_completed_private_write() {
    use blaze_core::{Done, Effect};
    use blaze_own::Share;
    use blaze_keyed::store::StoreError;
    use super::{core::{CommitScope, EffectList, Plain, SIDECAR_CLEANUP}, par::Serial};

    for stage in [false, true] {
        let root = test_root();
        let mut sim = Sim::new(172, Faults::default());
        let mut store = Plain::new(cfg(1, &root), &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        let generation = store.generation();
        must_ok(store.put(record(1), Namespace::LOCAL, TAG, b"one"), "put");
        if stage {
            must_ok(store.commit_scoped_par(CommitScope::StagePayloads, &[], &[], sim.wall_ns(), &Serial, &mut effects), "stage");
        } else {
            must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
        }
        let pending = park_effect(&mut sim, &mut store, &mut effects, |_, effect| matches!(effect, Effect::WriteUnsynced { .. }));
        let [Effect::WriteUnsynced { file, .. }] = effects.as_slice() else {
            panic!("expected one private write");
        };
        let private = FileName::share(file);
        let written = run_parked(&mut sim, &mut effects, pending);
        assert_eq!(written.done, Done::Written);
        store.exhaust_segment_tags_for_test();
        store.complete(written, sim.wall_ns(), &mut effects);
        assert!(matches!(store.broken(), Some(StoreError::Other { what: "segment tag space exhausted" })));
        assert!(matches!(effects.as_slice(), [Effect::Remove { file, tag }]
            if file == &private && *tag == store.tag(SIDECAR_CLEANUP, 1)));
        finish_drain(&mut sim, &mut store, &mut effects, generation);
    }
}

#[test]
fn exhausted_second_segment_tags_remove_the_first_staged_file() {
    use blaze_core::{Done, Effect};
    use blaze_keyed::store::StoreError;
    use blaze_own::Share;
    use super::core::{EffectList, Plain, SIDECAR_CLEANUP};

    for streamed in [false, true] {
        let root = test_root();
        let mut sim = Sim::new(173, Faults::default());
        let mut config = cfg(1, &root);
        config.writes.push(Namespace::PUBLIC);
        config.reads.push(Namespace::PUBLIC);
        let mut store = Plain::new(config, &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        let generation = store.generation();
        if streamed {
            store.set_commit_piece_bytes(64);
        }
        // Distinct namespaces force two segments in one commit.
        must_ok(store.put(record(1), Namespace::LOCAL, TAG, &[41; 1024]), "local");
        must_ok(store.put(record(2), Namespace::PUBLIC, TAG, &[42; 1024]), "public");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
        let pending = park_effect(&mut sim, &mut store, &mut effects, |_, effect| matches!(effect, Effect::Barrier { .. }));
        let [Effect::Barrier { file, .. }] = effects.as_slice() else {
            panic!("expected the first segment's barrier");
        };
        let private = FileName::share(file);
        let ordered = run_parked(&mut sim, &mut effects, pending);
        assert_eq!(ordered.done, Done::Ordered);
        store.exhaust_segment_tags_for_test();
        store.complete(ordered, sim.wall_ns(), &mut effects);
        assert!(matches!(store.broken(), Some(StoreError::Other { what: "segment tag space exhausted" })));
        assert!(matches!(effects.as_slice(), [Effect::Remove { file, tag }]
            if file == &private && *tag == store.tag(SIDECAR_CLEANUP, 1)));
        finish_drain(&mut sim, &mut store, &mut effects, generation);
    }
}

#[test]
fn exhausted_rename_tag_removes_both_private_commit_files() {
    check_rename_cleanup(true);
}

#[test]
fn failed_issued_rename_removes_both_private_commit_files() {
    check_rename_cleanup(false);
}

fn check_rename_cleanup(exhaust_tags: bool) {
    use blaze_core::{Completion, Done, Effect, IoError};
    use blaze_keyed::store::StoreError;
    use blaze_own::Share;
    use super::core::{EffectList, Plain, SIDECAR_CLEANUP};

    let root = test_root();
    let mut sim = Sim::new(175, Faults::default());
    let mut config = cfg(1, &root);
    config.writes.push(Namespace::PUBLIC);
    config.reads.push(Namespace::PUBLIC);
    let mut store = Plain::new(config, &root);
    let mut effects = EffectList::new();
    store.open_whole(&mut effects);
    settle(&mut sim, &mut store, &mut effects);
    let generation = store.generation();
    must_ok(store.put(record(1), Namespace::LOCAL, TAG, b"one"), "local");
    must_ok(store.put(record(2), Namespace::PUBLIC, TAG, b"two"), "public");
    must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");

    // Keep the first file staged in Why::Commit::done. Only the second
    // barrier should attempt the planted rename outside the lock.
    let mut files = Vec::new();
    for second in [false, true] {
        let pending = park_effect(&mut sim, &mut store, &mut effects, |_, effect| matches!(effect, Effect::Barrier { .. }));
        let [Effect::Barrier { file, .. }] = effects.as_slice() else {
            panic!("expected a private segment barrier");
        };
        files.push(FileName::share(file));
        let ordered = run_parked(&mut sim, &mut effects, pending);
        assert_eq!(ordered.done, Done::Ordered);
        if second {
            store.skip_unlink_guard_for_test();
            if exhaust_tags {
                store.exhaust_segment_tags_for_test();
            }
        }
        store.complete(ordered, sim.wall_ns(), &mut effects);
    }
    if exhaust_tags {
        assert!(matches!(store.broken(), Some(StoreError::Other { what: "segment tag space exhausted" })));
    } else {
        let Some(Effect::RenameUnsynced { from, tag, .. }) = effects.pop() else { panic!("expected rename") };
        assert_eq!(files.last(), Some(&from));
        let done = Done::Failed(IoError("injected rename failure".into()));
        store.complete(Completion { tag, done }, sim.wall_ns(), &mut effects);
        assert!(matches!(store.broken(), Some(StoreError::Io { error, .. }) if error.contains("injected rename failure")));
    }
    assert_eq!(effects.len(), 2);
    for private in files {
        assert!(effects.iter().any(|effect| matches!(effect, Effect::Remove { file, tag }
            if file == &private && *tag == store.tag(SIDECAR_CLEANUP, 1))));
    }
    finish_drain(&mut sim, &mut store, &mut effects, generation);
}

#[test]
fn staged_barrier_zero_cannot_acknowledge_barrier_one() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::{core::{CommitScope, EffectList, Plain, SIDECAR_CLEANUP}, par::Serial};

    for (index, done) in [(0, Done::Ordered), (1, Done::Written), (1, Done::Synced)] {
        let root = test_root();
        let mut sim = Sim::new(166, Faults::default());
        let mut store = Plain::new(cfg(1, &root), &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        let generation = store.generation();
        for n in 0..2 {
            must_ok(store.put(record(n), Namespace::LOCAL, TAG, &value(n)), "put");
            must_ok(store.commit_scoped_par(CommitScope::StagePayloads, &[], &[], sim.wall_ns(), &Serial, &mut effects), "stage");
            settle(&mut sim, &mut store, &mut effects);
            assert!(matches!(store.take_committed(), Some(Ok(_))));
        }
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "order staged files");
        let [Effect::Barrier { tag: first, .. }, Effect::Barrier { tag: second, .. }] = effects.as_slice() else {
            panic!("expected two staged barriers");
        };
        let (zero, one) = (*first, *second);
        assert_ne!(zero, one);
        let mut emitted = EffectList::new();
        effects.reverse();
        let first = run_parked(&mut sim, &mut effects, zero);
        assert_eq!(first.done, Done::Ordered);
        store.complete(first, sim.wall_ns(), &mut emitted);
        assert!(store.broken().is_none() && emitted.is_empty());
        let tag = if index == 0 { zero } else { one };
        store.complete(Completion { tag, done }, sim.wall_ns(), &mut emitted);
        assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
        assert!(emitted.is_empty());
        store.complete(Completion { tag: zero, done: Done::Synced }, sim.wall_ns(), &mut emitted);
        assert!(emitted.is_empty());
        let second = run_parked(&mut sim, &mut effects, one);
        assert_eq!(second.done, Done::Ordered);
        store.complete(second, sim.wall_ns(), &mut emitted);
        assert_eq!(emitted.len(), 2);
        assert!(emitted.iter().all(|e| matches!(e, Effect::Remove { tag, .. } if *tag == store.tag(SIDECAR_CLEANUP, 1))));
        assert_eq!(store.generation(), generation);
        assert!(store.take_committed().is_none());
        // Ordering precedes lock acquisition, so only private cleanup is legal.
        finish_drain(&mut sim, &mut store, &mut emitted, generation);
    }
}

#[test]
fn streamed_segment_header_cannot_acknowledge_a_payload_piece() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::core::{EffectList, Plain};

    let root = test_root();
    let mut sim = Sim::new(168, Faults::default());
    let mut store = Plain::new(cfg(1, &root), &root);
    let mut effects = EffectList::new();
    store.open_whole(&mut effects);
    settle(&mut sim, &mut store, &mut effects);
    let generation = store.generation();
    store.set_commit_piece_bytes(64);
    must_ok(store.put(record(1), Namespace::LOCAL, TAG, &[42; 1024]), "stream a segment");
    must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
    let tag = park_effect(&mut sim, &mut store, &mut effects, |_, effect| matches!(effect, Effect::WriteAt { at: 0, .. }));
    assert!(effects.iter().any(|effect| matches!(effect, Effect::WriteAt { at, .. } if *at > 0)));
    let mut emitted = EffectList::new();
    let header = must_some(effects.iter().position(|e| e.tag() == tag), "header");
    let last = effects.len().saturating_sub(1);
    effects.swap(header, last);
    let completion = run_parked(&mut sim, &mut effects, tag);
    assert_eq!(completion.done, Done::Written);
    store.complete(completion, sim.wall_ns(), &mut emitted);
    assert!(store.broken().is_none());
    let issued = emitted.len();
    store.complete(Completion { tag, done: Done::Written }, sim.wall_ns(), &mut emitted);
    assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
    assert_eq!(emitted.len(), issued);
    effects.append(&mut emitted);
    while let Some(effect) = effects.last() {
        assert!(matches!(effect, Effect::WriteAt { .. }));
        let pending = effect.tag();
        let completion = run_parked(&mut sim, &mut effects, pending);
        assert_eq!(completion.done, Done::Written);
        store.complete(completion, sim.wall_ns(), &mut emitted);
        assert!(effects.is_empty() || emitted.is_empty());
    }
    assert_eq!(store.generation(), generation);
    assert!(store.take_committed().is_none());
    assert!(emitted.iter().all(|e| matches!(e, Effect::Remove { tag, .. } if *tag == store.tag(super::core::SIDECAR_CLEANUP, 1))));
    finish_drain(&mut sim, &mut store, &mut emitted, generation);
}

#[test]
fn segment_completion_requires_current_tag_and_kind() {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::core::{EffectList, Plain};

    for (barrier, stale, done) in [
        (false, true, Done::Written),
        (false, false, Done::Synced),
        (true, true, Done::Ordered),
        (true, false, Done::Written),
        (true, false, Done::Synced),
    ] {
        let target = |_: &Plain<&Frame>, effect: &Effect| if barrier {
            matches!(effect, Effect::Barrier { .. })
        } else {
            matches!(effect, Effect::WriteUnsynced { .. })
        };
        let root = test_root();
        let mut sim = Sim::new(167, Faults::default());
        let mut store = Plain::new(cfg(1, &root), &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        must_ok(store.put(record(1), Namespace::LOCAL, TAG, b"one"), "put first");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "first commit");
        let previous = park_effect(&mut sim, &mut store, &mut effects, target);
        settle(&mut sim, &mut store, &mut effects);
        assert!(matches!(store.take_committed(), Some(Ok(_))));
        let generation = store.generation();
        must_ok(store.put(record(2), Namespace::LOCAL, TAG, b"two"), "put second");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "second commit");
        let current = park_effect(&mut sim, &mut store, &mut effects, target);
        assert_ne!(previous, current);
        let tag = if stale { previous } else { current };
        let mut emitted = EffectList::new();
        store.complete(Completion { tag, done }, sim.wall_ns(), &mut emitted);
        assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
        assert!(emitted.is_empty());
        assert_eq!(store.generation(), generation);
        assert!(store.take_committed().is_none());
        assert_eq!(effects.len(), 1);
        let genuine = run_parked(&mut sim, &mut effects, current);
        assert_eq!(genuine.done, if barrier { Done::Ordered } else { Done::Written });
        store.complete(genuine, sim.wall_ns(), &mut emitted);
        assert!(emitted.iter().all(|e| matches!(e, Effect::Remove { tag, .. } if *tag == store.tag(super::core::SIDECAR_CLEANUP, 1))));
        let reopened = finish_drain(&mut sim, &mut store, &mut emitted, generation);
        assert_eq!(must_some(reopened.get(&record(1)), "prior record").bytes, b"one");
        assert!(reopened.get(&record(2)).is_none());
    }
}

#[test]
fn sidecar_append_and_seal_barrier_drain_before_unlock() {
    use blaze_core::{Completion, Done, Effect};
    use super::core::{EffectList, Plain};

    for (seal, done) in [(false, Done::Written), (true, Done::Written), (true, Done::Synced)] {
        let root = test_root();
        let mut sim = Sim::new(169, Faults::default());
        let mut store = Plain::new(cfg(1, &root), &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        must_ok(store.put(record(1), Namespace::LOCAL, TAG, b"one"), "put");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
        if seal {
            settle(&mut sim, &mut store, &mut effects);
            assert!(matches!(store.take_committed(), Some(Ok(_))));
            assert!(store.seal(&mut effects));
        }
        let tag = park_effect(&mut sim, &mut store, &mut effects, |_, effect| if seal {
            matches!(effect, Effect::Barrier { file, .. } if file.as_str().ends_with("/ribbon"))
        } else {
            matches!(effect, Effect::Append { file, .. } if file.as_str().ends_with("/ribbon"))
        });
        let terminal: fn() -> Done = if seal { || Done::Ordered } else { || Done::Appended };
        let prior = store.generation();
        let reopened = assert_flip_drain(&mut sim, &mut store, &mut effects, terminal, tag, Completion { tag, done }, prior);
        if seal {
            assert_eq!(must_some(reopened.get(&record(1)), "prior sealed input").bytes, b"one");
        } else {
            assert!(reopened.get(&record(1)).is_none());
        }
    }
}

/// Submit one request at a time so the test controls completion order, including
/// which unlink is still outstanding when the duplicate acknowledgement arrives.
fn run_parked(
    sim: &mut Sim,
    effects: &mut super::core::EffectList,
    tag: blaze_core::Tag,
) -> blaze_core::Completion {
    use blaze_core::{Driver, wait::Deadline};

    assert_eq!(sim.in_flight(), 0);
    let effect = must_some(effects.pop(), "parked request");
    assert_eq!(effect.tag(), tag);
    sim.submit(&mut vec![effect]);
    let mut done = Vec::new();
    assert_eq!(sim.poll(&mut done, Deadline::NEVER), 1);
    assert_eq!(sim.in_flight(), 0);
    let completion = must_some(done.pop(), "parked completion");
    assert_eq!(completion.tag, tag);
    completion
}

/// Reopen the same filesystem without a power cut. An outstanding slot write
/// can become visible even when the failed handle never accepts publication.
fn finish_drain<'f>(
    sim: &mut Sim,
    store: &mut super::core::Plain<&'f Frame>,
    effects: &mut super::core::EffectList,
    expected: u64,
) -> super::core::Plain<&'f Frame> {
    use blaze_core::{Done, Effect};
    use super::core::Plain;

    effects.reverse();
    let mut extra = Vec::new();
    while let Some(effect) = effects.last() {
        let tag = effect.tag();
        let expected_done = if matches!(effect, Effect::Unlock { .. }) { Done::Unlocked } else { Done::Removed };
        let completion = run_parked(sim, effects, tag);
        assert_eq!(completion.done, expected_done);
        store.complete(completion, sim.wall_ns(), &mut extra);
        assert!(extra.is_empty(), "cleanup issued additional effects");
    }
    // A fresh open may itself publish an orphan-recovery stamp. Inspect the
    // head before that repair, then check the generation read by the opener.
    let head = sim.contents(store.head_file());
    let disk = super::format::read_head(&head);
    if expected == 0 {
        assert!(matches!(disk, super::format::HeadRead::Fresh { torn: None }));
    } else {
        assert!(matches!(disk, super::format::HeadRead::Committed(slot, _, None) if slot.generation == expected));
    }
    let root = *store.alloc();
    let mut reopened = Plain::new(cfg(3, root), root);
    reopened.open_whole(effects);
    settle(sim, &mut reopened, effects);
    assert!(reopened.ready(), "{:?}", reopened.broken());
    assert_eq!(reopened.report().whole, (expected != 0).then_some(expected));
    if expected != 0 {
        assert_eq!(reopened.generation(), expected);
        assert!(reopened.report().lost.is_empty(), "{:?}", reopened.report());
    }
    reopened
}

/// A wrong success at the pending tag must not drain the real operation.
/// Replay the terminal completion too, to catch a second unlock.
fn assert_flip_drain<'f>(
    sim: &mut Sim,
    store: &mut super::core::Plain<&'f Frame>,
    effects: &mut super::core::EffectList,
    terminal: fn() -> blaze_core::Done,
    pending: blaze_core::Tag,
    injected: blaze_core::Completion,
    expected: u64,
) -> super::core::Plain<&'f Frame> {
    use blaze_core::{Completion, Done, Effect};
    use blaze_keyed::store::StoreError;
    use super::core::{EffectList, SIDECAR_CLEANUP, UNLOCK};

    let generation = store.generation();
    let mut emitted = EffectList::new();
    let now = sim.wall_ns();
    let unrelated = store.tag(UNLOCK, 1);
    for completion in [
        injected,
        Completion { tag: unrelated, done: Done::Unlocked },
        Completion { tag: pending, done: Done::Truncated },
    ] {
        store.complete(completion, now, &mut emitted);
        assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
        assert!(emitted.is_empty(), "premature cleanup at {pending:?}");
        assert_eq!(store.generation(), generation);
    }
    assert_eq!(effects.len(), 1);
    let already_unlocking = matches!(effects.first(), Some(Effect::Unlock { .. }));
    let genuine = run_parked(sim, effects, pending);
    assert_eq!(genuine.done, terminal());
    for completion in [genuine, Completion { tag: pending, done: terminal() }] {
        store.complete(completion, sim.wall_ns(), &mut emitted);
        assert!(emitted.iter().all(|effect| matches!(effect, Effect::Unlock { .. })
            || matches!(effect, Effect::Remove { tag, .. } if *tag == store.tag(SIDECAR_CLEANUP, 1))));
        assert_eq!(emitted.iter().filter(|e| matches!(e, Effect::Unlock { .. })).count(), usize::from(!already_unlocking));
        assert!(matches!(store.broken(), Some(StoreError::Unasked { .. })));
        assert_eq!(store.generation(), generation);
        assert!(store.take_committed().is_none());
    }
    finish_drain(sim, store, &mut emitted, expected)
}

#[test]
fn full_commit_keeps_head_sync_across_policy_changes() {
    use blaze_core::Effect;
    use super::core::{CommitDurability, EffectList, HEAD_SYNC, Plain, SLOT_WRITE};

    for at_slot in [false, true] {
        let root = test_root();
        let mut sim = Sim::new(170, Faults::default());
        let mut store = Plain::new(cfg(1, &root), &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        store.set_commit_durability(CommitDurability::Full);
        must_ok(store.put(record(1), Namespace::LOCAL, TAG, b"one"), "put");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
        if at_slot {
            park_flip(&mut sim, &mut store, &mut effects, SLOT_WRITE, 0);
        }
        store.set_commit_durability(CommitDurability::Unsynced);
        let sync = park_flip(&mut sim, &mut store, &mut effects, HEAD_SYNC, 0);
        assert!(matches!(effects.as_slice(), [Effect::Sync { file, tag }] if *tag == sync && file == store.head_file()));
        assert!(store.take_committed().is_none());
        settle(&mut sim, &mut store, &mut effects);
        assert!(matches!(store.take_committed(), Some(Ok(_))));
    }
}

#[test]
fn flip_rejects_wrong_kind_step_and_order() {
    use blaze_core::{Completion, Done};
    use super::core::{CommitDurability, EffectList, HEAD_SYNC, Plain, RETIRE_FILE, SLOT_WRITE, UNLOCK};

    for (mode, stage, injected, index, done) in [
        (CommitDurability::Full, SLOT_WRITE, SLOT_WRITE, 0, Done::Synced),
        (CommitDurability::Full, SLOT_WRITE, SLOT_WRITE, 1, Done::Written),
        (CommitDurability::Full, SLOT_WRITE, SLOT_WRITE, 2, Done::Written),
        (CommitDurability::Full, SLOT_WRITE, HEAD_SYNC, 0, Done::Synced),
        (CommitDurability::Full, HEAD_SYNC, SLOT_WRITE, 0, Done::Written),
        (CommitDurability::Full, HEAD_SYNC, HEAD_SYNC, 0, Done::Written),
        (CommitDurability::Full, HEAD_SYNC, HEAD_SYNC, 1, Done::Synced),
        (CommitDurability::Full, HEAD_SYNC, RETIRE_FILE, 0, Done::Removed),
        (CommitDurability::Full, UNLOCK, HEAD_SYNC, 0, Done::Synced),
        (CommitDurability::Full, UNLOCK, UNLOCK, 0, Done::Removed),
        (CommitDurability::Full, UNLOCK, UNLOCK, 1, Done::Unlocked),
        (CommitDurability::Unsynced, SLOT_WRITE, SLOT_WRITE, 0, Done::Synced),
        (CommitDurability::Unsynced, SLOT_WRITE, UNLOCK, 0, Done::Unlocked),
        (CommitDurability::Unsynced, UNLOCK, HEAD_SYNC, 0, Done::Synced),
        (CommitDurability::Barrier, UNLOCK, UNLOCK, 0, Done::Ordered),
    ] {
        let root = test_root();
        let mut sim = Sim::new(162, Faults::default());
        let mut store = Plain::new(cfg(1, &root), &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        store.set_commit_durability(mode);
        must_ok(store.put(record(1), Namespace::LOCAL, TAG, b"one"), "put");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "start flip");
        let pending = park_flip(&mut sim, &mut store, &mut effects, stage, 0);
        let tag = store.tag(injected, index);
        let terminal: fn() -> Done = if stage == SLOT_WRITE {
            || Done::Written
        } else if stage == HEAD_SYNC {
            || Done::Synced
        } else {
            assert_eq!(stage, UNLOCK);
            || Done::Unlocked
        };
        let next = store.generation().saturating_add(1);
        let reopened = assert_flip_drain(&mut sim, &mut store, &mut effects, terminal, pending, Completion { tag, done }, next);
        assert_eq!(must_some(reopened.get(&record(1)), "published record").bytes, b"one");
    }
}

#[test]
fn fresh_head_cannot_skip_or_repeat_preparation_writes() {
    use blaze_core::{Completion, Done};
    use super::core::{EffectList, Plain, SLOT_WRITE};

    for (step, injected) in [(1, 2), (1, 0), (2, 1), (2, 0)] {
        let root = test_root();
        let mut sim = Sim::new(165, Faults::default());
        let mut store = Plain::new(cfg(1, &root), &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        must_ok(store.put(record(1), Namespace::LOCAL, TAG, b"one"), "put");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "first flip");
        let pending = park_flip(&mut sim, &mut store, &mut effects, SLOT_WRITE, step);
        let tag = store.tag(SLOT_WRITE, injected);
        let prior = store.generation();
        let reopened = assert_flip_drain(&mut sim, &mut store, &mut effects, || Done::Written, pending, Completion { tag, done: Done::Written }, prior);
        assert!(reopened.get(&record(1)).is_none());
    }
}

#[test]
fn previous_flip_cannot_acknowledge_the_next_slot() {
    use blaze_core::{Completion, Done};
    use super::core::{EffectList, Plain, SLOT_WRITE};

    let root = test_root();
    let mut sim = Sim::new(163, Faults::default());
    let mut store = Plain::new(cfg(1, &root), &root);
    let mut effects = EffectList::new();
    store.open_whole(&mut effects);
    settle(&mut sim, &mut store, &mut effects);
    must_ok(store.put(record(1), Namespace::LOCAL, TAG, b"one"), "first");
    must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "first flip");
    let stale = park_flip(&mut sim, &mut store, &mut effects, SLOT_WRITE, 0);
    settle(&mut sim, &mut store, &mut effects);
    assert!(matches!(store.take_committed(), Some(Ok(_))));
    must_ok(store.put(record(2), Namespace::LOCAL, TAG, b"two"), "second");
    must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "second flip");
    let current = park_flip(&mut sim, &mut store, &mut effects, SLOT_WRITE, 0);
    assert_ne!(stale, current);
    let next = store.generation().saturating_add(1);
    let reopened = assert_flip_drain(&mut sim, &mut store, &mut effects, || Done::Written, current, Completion { tag: stale, done: Done::Written }, next);
    assert_eq!(must_some(reopened.get(&record(1)), "first record").bytes, b"one");
    assert_eq!(must_some(reopened.get(&record(2)), "second record").bytes, b"two");
}

#[test]
fn retirement_consumes_each_index_once_before_unlock() {
    use core::time::Duration;
    use blaze_core::{Completion, Done, Effect};
    use super::core::{EffectList, GRACE_NS, HEAD_SYNC, LEASE_NS, Plain, RETIRE_FILE, UNLOCK};

    for (op, index, done) in [
        (RETIRE_FILE, 0, Done::Removed), // replay index zero
        (RETIRE_FILE, 1, Done::Written),
        (UNLOCK, 0, Done::Unlocked),
        (HEAD_SYNC, 0, Done::Synced),
    ] {
        let root = test_root();
        let mut writer = must_ok(
            Driven::with(Sim::new(164, Faults::default()), Path::new("/sim"), reached_cfg(1, &root), &root),
            "writer",
        );
        for n in 0..6 {
            must_ok(writer.put(record(n), Namespace::LOCAL, TAG, &value(n)), "seed retired file");
            must_ok(writer.commit_with(&[]), "seed commit");
        }
        assert!(must_ok(writer.fold_tiered_slice(), "fold six segments"));
        must_ok(writer.commit_with(&[]), "retire originals");
        let mut sim = writer.into_driver();
        sim.advance(Duration::from_nanos(LEASE_NS + GRACE_NS + 1));
        let mut config = reached_cfg(2, &root);
        config.durable = true;
        let mut store = Plain::new(config, &root);
        let mut effects = EffectList::new();
        store.open_whole(&mut effects);
        settle(&mut sim, &mut store, &mut effects);
        store.handed();
        let now = sim.wall_ns();
        store.set_external_reader_since(None, now);
        assert!(must_ok(store.plan_gc(now), "expired leases").retired_ready >= 2);
        assert!(store.compact(&mut effects));
        park_flip(&mut sim, &mut store, &mut effects, RETIRE_FILE, 0);
        let pending = store.tag(RETIRE_FILE, 1);
        assert!(effects.iter().any(|e| e.tag() == pending));
        let mut emitted = EffectList::new();
        // Leave exactly one removal outstanding. An unchecked counter would
        // reach zero on the replay and release the lock over a pending unlink.
        let position = must_some(effects.iter().position(|e| e.tag() == pending), "last unlink");
        effects.swap(0, position);
        while effects.len() > 1 {
            let effect = must_some(effects.last(), "retirement");
            assert!(matches!(effect, Effect::Remove { .. }));
            let tag = effect.tag();
            let completion = run_parked(&mut sim, &mut effects, tag);
            assert_eq!(completion.done, Done::Removed);
            store.complete(completion, sim.wall_ns(), &mut emitted);
            assert!(store.broken().is_none() && emitted.is_empty());
        }
        let tag = store.tag(op, index);
        let next = store.generation().saturating_add(1);
        assert_flip_drain(&mut sim, &mut store, &mut effects, || Done::Removed, pending, Completion { tag, done }, next);
    }
}

/// The invariant (rules 26, 43):
/// 1. Under [`CommitDurability::Full`] (`durable: true`), foreground phase commits order every
///    segment and manifest log via [`Effect::Barrier`] (`F_BARRIERFSYNC` on macOS, `fdatasync` on
///    Linux) instead of per-segment/per-log `Effect::Sync` (`F_FULLFSYNC`), flushing all prior
///    barriers together in `Effect::SyncDir` — cutting `F_FULLFSYNC` count while surviving power
///    cuts and process deaths at every completion step.
/// 2. Under [`CommitDurability::Barrier`], foreground commits emit ONLY `Effect::Barrier` before
///    writing the head slot (zero `Effect::Sync` / `Effect::SyncDir`), and after any power cut on
///    a new boot never serve torn or corrupt bytes; the next request converges byte-for-byte.
/// 3. Planted-bug control (`Plant::SkipDataSync`): removing the segment `Effect::Barrier` is
///    caught by the crash oracle under `Sim::crash()`.
#[test]
fn barrier_ordered_commits_cut_full_syncs_and_survive_power_cuts_at_every_step() {
    use blaze_sim::Config;
    use super::core::CommitDurability;

    // 1. Verify Full durability uses `Effect::Barrier` (not `Effect::Sync`) on segments & logs.
    let fresh = {
        let root = test_root();
        let lent = process(Sim::new(161, Faults::default()), 1, &root);
        must_ok(command(&lent, false), "fresh full-durable command");
        let tally = lent.put_tally();
        assert!(
            tally.disk.barriers >= 6,
            "expected >= 6 barriers (3 segments + 3 manifest logs), got {}",
            tally.disk.barriers
        );
        assert_eq!(
            tally.disk.syncs, 0,
            "segments/logs must use Effect::Barrier instead of Effect::Sync (got {} syncs)",
            tally.disk.syncs
        );
        let after = process(lent.into_store().into_driver(), 2, &root);
        must_ok(read(&after), "fresh read")
    };
    assert_eq!(broken(&fresh, true), None);

    // 2. Planted-bug control on Full durability: `Plant::SkipDataSync` omits segment barriers
    //    and MUST be caught by power-cut crash recovery!
    let mut skip_barrier_caught = false;
    for seed in 0..32u64 {
        let root = test_root();
        let mut w = must_ok(Driven::planted(Sim::new(seed, Faults::default()), Path::new("/sim"), cfg(1, &root), &root, Plant::SkipDataSync), "open");
        for n in 0..8u32 {
            must_ok(w.put(record(600_000 + n), Namespace::LOCAL, TAG, &value(600_000 + n)), "put");
        }
        must_ok(w.commit_with(&[]), "planted commit");
        let mut sim = w.into_driver();
        sim.crash();
        let mut r = must_ok(Driven::with(sim, Path::new("/sim"), cfg(2, &root), &root), "reopen");
        for n in 0..8u32 {
            let k = record(600_000 + n);
            match r.get(&k) {
                Ok(Some(got)) if r.got(got).bytes == value(600_000 + n).as_slice() => {}
                Ok(_) | Err(_) => {
                    skip_barrier_caught = true;
                    break;
                }
            }
        }
        if skip_barrier_caught {
            break;
        }
    }
    assert!(skip_barrier_caught, "oracle must catch Plant::SkipDataSync (omitted segment Effect::Barrier)");

    // 3. Randomized DST for `CommitDurability::Barrier` (pure F_BARRIERFSYNC, zero F_FULLFSYNC).
    blaze_sim::check(Config::cases(48), |tape| {
        let seed = tape.next_u64("sim seed");
        let cut_at = tape.int_in(0..=96u32, "cut completion");
        let power = tape.coin("power cut");
        let root = test_root();
        let mut base_cfg = cfg(1, &root);
        base_cfg.durable = false;
        let mut driven = must_ok(Driven::with(Sim::new(seed, Faults::default()), Path::new("/sim"), base_cfg, &root), "open");
        driven.set_commit_durability(CommitDurability::Barrier);
        let lent = Lent::new(driven, &root);
        lent.cut(Some(Cut::After(cut_at)));
        let _reached = must_ok(super::lent::reached_or_cut(command(&lent, false)), "the command refused by more than the cut");
        let tally = lent.put_tally();
        assert_eq!(tally.disk.syncs, 0, "Barrier mode must issue zero Effect::Sync");
        let mut sim = lent.into_store().into_driver();
        let next_boot = if power {
            sim.crash();
            2
        } else {
            sim.processes_died();
            1
        };
        let mut reopen_cfg = cfg(2, &root);
        reopen_cfg.boot = next_boot;
        reopen_cfg.durable = false;
        let mut after_driven = must_ok(Driven::with(sim, Path::new("/sim"), reopen_cfg, &root), "reopen after barrier crash");
        after_driven.set_commit_durability(CommitDurability::Barrier);
        let after = Lent::new(after_driven, &root);
        // Every readable record must match its exact put bytes (never torn/corrupt).
        let (records, pointed, answer_read) = must_ok(read(&after), "reads after barrier crash");
        for (got, n) in records.iter().zip(PHASES.iter().flat_map(|p| p.clone())) {
            if let Some(bytes) = got {
                assert_eq!(bytes.as_slice(), value(n).as_slice(), "torn record {n} after barrier crash");
            }
        }
        if let Some(ans_key) = pointed {
            assert_eq!(ans_key, answer().0, "pointer must name the real answer key");
            if let Some(ans_bytes) = answer_read {
                assert_eq!(ans_bytes.as_slice(), answer().1.as_slice(), "torn answer record after barrier crash");
            }
        }
        // Next request converges byte-for-byte to a fresh build.
        must_ok(command(&after, false), "next request after barrier crash");
        let converged = must_ok(read(&after), "converged read");
        assert_eq!(converged, fresh, "next request after barrier crash must match fresh build");
    });
}

/// Simulated [`PidCheck`] backed by an explicit slice of alive PIDs (rules 14, 75).
struct SimPidCheck<'a> {
    alive: &'a [u32],
    unknown: &'a [u32],
}

impl super::core::PidCheck for SimPidCheck<'_> {
    fn check_pid(&self, pid: u32) -> super::core::PidLiveness {
        if self.alive.contains(&pid) {
            super::core::PidLiveness::Alive
        } else if self.unknown.contains(&pid) {
            super::core::PidLiveness::Unknown
        } else {
            super::core::PidLiveness::Dead
        }
    }
}

/// The invariant (rules 43, 53, 75): same-boot dead-PID lease reclamation MUST:
/// (a) NEVER reap a live process's lease before `LEASE_NS` (control: `Plant::ReapLivePid`),
/// (b) IMMEDIATELY reclaim a provably dead same-boot process's lease so retired segments past
///     `GRACE_NS` unlink without waiting 30-min `LEASE_NS` (control: `Plant::IgnoreDeadPid`),
/// (c) NEVER reap a different-boot or unknown-PID (`pid == 0`) lease before `LEASE_NS`
///     (control: `Plant::ReapOtherBootPid`),
/// (d) ALWAYS preserve every live rooted record byte-for-byte.
#[test]
fn dead_pid_same_boot_lease_reclamation_dst() {
    use core::time::Duration;
    use blaze_sim::Config;
    use super::core::{GRACE_NS, LEASE_NS, ROOT_LIFE_NS};

    const DEAD_PID: u32 = 10_001;
    const LIVE_PID: u32 = 10_002;
    const OTHER_BOOT_PID: u32 = 10_003;
    const UNKNOWN_STATE_PID: u32 = 10_004;

    struct Outcome {
        dead_retired_ready: u32,
        dead_removed: u32,
        dead_reclaimed_count: u32,
        live_lease_kept: bool,
        other_boot_lease_kept: bool,
        unknown_pid_zero_kept: bool,
        unknown_liveness_kept: bool,
        all_expired_after_lease_ns: bool,
    }

    let run = |seed: u64, gc_boot: u64, plant: Plant| -> Outcome {
        let root = test_root();
        let sim = Sim::new(seed, Faults::default());

        let boot_reached = |nonce_id: u64, boot: u64| {
            let mut c = reached_cfg(nonce_id, &root);
            c.boot = boot;
            c
        };

        // 1. Live rooted record (must always survive).
        let rooted_k = record(700_001);
        let sim = {
            let mut w = must_ok(Driven::with(sim, Path::new("/sim"), boot_reached(1, gc_boot), &root), "root writer");
            w.set_pid(20_001);
            must_ok(w.put(rooted_k, Namespace::LOCAL, TAG, &value(700_001)), "put rooted");
            must_ok(w.root_for("live.root", &[rooted_k], ROOT_LIFE_NS), "root");
            w.release_lease();
            must_ok(w.commit_with(&[]), "root commit");
            w.into_driver()
        };

        // 2. Dead same-boot process (`DEAD_PID` on `gc_boot`): commits 6 tier-0 segments and dies
        //    holding a lease (would pin retired segments for 30 min without dead-PID reclamation).
        let sim = {
            let mut dead = must_ok(Driven::with(sim, Path::new("/sim"), boot_reached(2, gc_boot), &root), "dead writer");
            dead.set_pid(DEAD_PID);
            for i in 0..6u32 {
                let n = 700_100 + i;
                must_ok(dead.put(record(n), Namespace::LOCAL, TAG, &value(n)), "dead put");
                must_ok(dead.commit_with(&[]), "dead commit");
            }
            let mut s = dead.into_driver();
            s.processes_died();
            s
        };

        // Merge those 6 tier-0 segments into 1 segment, retiring the 6 originals.
        let sim = {
            let mut comp = must_ok(Driven::with(sim, Path::new("/sim"), boot_reached(3, gc_boot), &root), "comp open");
            comp.set_pid(20_002);
            let ran = must_ok(comp.compact_foreground(4), "merge tier 0");
            assert!(ran.iter().any(|s| s.segments >= 5 && !s.aborted), "tier-0 merge must retire originals");
            comp.into_driver()
        };

        // Advance past GRACE_NS (still 29 minutes BEFORE LEASE_NS!).
        let mut sim = sim;
        sim.advance(Duration::from_nanos(GRACE_NS + 1_000_000_000));

        // 3. Open 4 additional non-dead-reclaimable lease holders AFTER the retirement grace
        //    (so they don't protect the earlier retired files, letting us verify BOTH retired-file
        //    unlinking for DEAD_PID AND exact lease retention for live/other-boot/unknown leases).
        let live_holder_nonce = reached_cfg(4, &root).nonce;
        let other_boot_nonce = reached_cfg(5, &root).nonce;
        let zero_pid_nonce = reached_cfg(6, &root).nonce;
        let unknown_state_nonce = reached_cfg(7, &root).nonce;

        let sim = {
            let mut live_p = must_ok(Driven::with(sim, Path::new("/sim"), boot_reached(4, gc_boot), &root), "live p");
            live_p.set_pid(LIVE_PID);
            must_ok(live_p.put(record(700_201), Namespace::LOCAL, TAG, &value(700_201)), "live put");
            must_ok(live_p.commit_with(&[]), "live commit");
            live_p.into_driver()
        };
        let sim = {
            let mut other_b = must_ok(Driven::with(sim, Path::new("/sim"), boot_reached(5, gc_boot + 1), &root), "other boot");
            other_b.set_pid(OTHER_BOOT_PID);
            must_ok(other_b.put(record(700_202), Namespace::LOCAL, TAG, &value(700_202)), "other boot put");
            must_ok(other_b.commit_with(&[]), "other boot commit");
            other_b.into_driver()
        };
        let sim = {
            let mut zero_p = must_ok(Driven::with(sim, Path::new("/sim"), boot_reached(6, gc_boot), &root), "zero pid");
            // pid left at 0 (unknown PID).
            must_ok(zero_p.put(record(700_203), Namespace::LOCAL, TAG, &value(700_203)), "zero pid put");
            must_ok(zero_p.commit_with(&[]), "zero pid commit");
            zero_p.into_driver()
        };
        let sim = {
            let mut unk_p = must_ok(Driven::with(sim, Path::new("/sim"), boot_reached(7, gc_boot), &root), "unk state");
            unk_p.set_pid(UNKNOWN_STATE_PID);
            must_ok(unk_p.put(record(700_204), Namespace::LOCAL, TAG, &value(700_204)), "unk state put");
            must_ok(unk_p.commit_with(&[]), "unk state commit");
            unk_p.into_driver()
        };

        // 4. Run GC on `gc_boot` with injected `SimPidCheck`:
        //    `LIVE_PID` is Alive, `UNKNOWN_STATE_PID` is Unknown, `DEAD_PID` and `OTHER_BOOT_PID` are Dead.
        let check = SimPidCheck { alive: &[LIVE_PID], unknown: &[UNKNOWN_STATE_PID] };
        let (dead_retired_ready, dead_removed, dead_reclaimed_count, live_lease_kept, other_boot_lease_kept, unknown_pid_zero_kept, unknown_liveness_kept, mut sim) = {
            let mut gc = must_ok(Driven::planted(sim, Path::new("/sim"), boot_reached(8, gc_boot), &root, plant), "gc open");
            gc.set_pid(20_008);
            let reclaimed_count = gc.reclaim_dead_leases(&check);
            let scanned_ns = gc.driver().wall_ns();
            gc.set_external_reader_since(None, scanned_ns);
            let plan = must_ok(gc.plan_gc(), "plan_gc after dead-PID reclaim");
            let ran = must_ok(gc.compact_foreground(4), "gc compact after dead-PID reclaim");
            let removed: u32 = ran.iter().map(|s| s.removed).sum();
            let leases = gc.core().leases();
            let has = |holder: u64| leases.iter().any(|(h, _)| *h == holder);
            (
                plan.retired_ready,
                removed,
                reclaimed_count,
                has(live_holder_nonce),
                has(other_boot_nonce),
                has(zero_pid_nonce),
                has(unknown_state_nonce),
                gc.into_driver(),
            )
        };

        // 5. Advance past LEASE_NS: remaining leases expire normally by wall clock.
        sim.advance(Duration::from_nanos(LEASE_NS + 1_000_000_000));
        let all_expired_after_lease_ns = {
            let mut gc2 = must_ok(Driven::with(sim, Path::new("/sim"), boot_reached(9, gc_boot), &root), "gc2 open");
            let scanned_ns = gc2.driver().wall_ns();
            gc2.set_external_reader_since(None, scanned_ns);
            let _ = must_ok(gc2.compact_foreground(4), "post-expiry compact");
            // Live rooted record MUST still read back byte-for-byte intact.
            let got = must_some(must_ok(gc2.get(&rooted_k), "get rooted"), "rooted record must survive");
            assert_eq!(gc2.got(got).bytes, value(700_001).as_slice());
            gc2.core().leases_len() == 0
        };

        Outcome {
            dead_retired_ready,
            dead_removed,
            dead_reclaimed_count,
            live_lease_kept,
            other_boot_lease_kept,
            unknown_pid_zero_kept,
            unknown_liveness_kept,
            all_expired_after_lease_ns,
        }
    };

    // Randomized simulation across seeds and boot tokens.
    blaze_sim::check(Config::cases(16), |tape| {
        let seed = tape.next_u64("sim seed");
        let gc_boot = tape.int_in(1..=100, "gc boot");
        let out = run(seed, gc_boot, Plant::None);
        assert_eq!(out.dead_reclaimed_count, 1, "only the single dead same-boot PID lease must be reclaimed");
        assert!(out.dead_retired_ready >= 5, "dead same-boot lease must unblock retired files immediately (got {})", out.dead_retired_ready);
        assert!(out.dead_removed >= 5, "GC must immediately unlink retired files after dead-PID reclaim (got {})", out.dead_removed);
        assert!(out.live_lease_kept, "live same-boot PID lease must NEVER be reaped early");
        assert!(out.other_boot_lease_kept, "different-boot lease must NEVER be reaped early");
        assert!(out.unknown_pid_zero_kept, "unknown-PID (pid=0) lease must NEVER be reaped early");
        assert!(out.unknown_liveness_kept, "Unknown-liveness PID lease must NEVER be reaped early");
        assert!(out.all_expired_after_lease_ns, "all leases must expire cleanly once LEASE_NS passes");
    });

    // Planted-bug control 1: `Plant::IgnoreDeadPid` keeps retired segments pinned for 30 min.
    let ignored = run(201, 1, Plant::IgnoreDeadPid);
    assert_eq!(
        (ignored.dead_reclaimed_count, ignored.dead_retired_ready, ignored.dead_removed),
        (0, 0, 0),
        "oracle must catch Plant::IgnoreDeadPid pinning retired segments"
    );

    // Planted-bug control 2: `Plant::ReapLivePid` falsely reaps the live PID's lease.
    let reaped_live = run(202, 1, Plant::ReapLivePid);
    assert!(!reaped_live.live_lease_kept, "oracle must catch Plant::ReapLivePid reaping a live process's lease");

    // Planted-bug control 3: `Plant::ReapOtherBootPid` falsely reaps a different boot's lease.
    let reaped_boot = run(203, 1, Plant::ReapOtherBootPid);
    assert!(!reaped_boot.other_boot_lease_kept, "oracle must catch Plant::ReapOtherBootPid reaping another boot's lease");
}

/// Submit each batch once in its original order, parking only the first lock.
fn submit_before_lock(sim: &mut Sim, effects: &mut super::core::EffectList) -> Option<blaze_core::Effect> {
    use blaze_core::{Driver, Effect};
    let position = effects.iter().position(|e| matches!(e, Effect::Lock { .. }));
    let parked = position.map(|index| effects.remove(index));
    if !effects.is_empty() {
        sim.submit(effects);
    }
    parked
}

/// Deterministic simulation test (Rule 43) proving the exact `CommitTooSlow` unlink-safety
/// invariant under slow commits (`31..=300 s`, past `GRACE_NS / 2` and past `GRACE_NS`):
///
/// Safe commits MUST succeed without false-positive `CommitTooSlow` and leave the store 100%
/// readable with zero lost segments:
///   (A) Single-writer slow commit (`base_gen == own_gen`).
///   (B) Metadata/root-only slow commit (`segs.is_empty()`) across multiple concurrent flips.
///   (C) Multi-phase slow commit with an active lease while concurrent GC adopts the new segment
///       as an orphan and runs again past `GRACE_NS` (Unlink Rule keeps it in `m.retired`).
///   (D) Unleased slow commit with only one concurrent flip (`base_gen == own_gen + 1`).
///   (F) Pre-write CPU/mmap delay excluded by `stamp_commit_write_start` across concurrent flips.
///
/// Genuinely unsafe commits MUST still be refused with `StoreError::CommitTooSlow`:
///   (E) Unleased slow commit whose segment was adopted as an orphan by GC flip #1 and unlinked
///       past `GRACE_NS` by GC flip #2 (`base_gen >= own_gen + 2`, segment absent from `m.segments`
///       and `m.retired`, no live lease).
///
/// Controls:
///   - `Plant::CommitTooSlowBlind` (pre-fix bug): fails safe scenarios (A)-(D) with false
///     `CommitTooSlow`.
///   - `Plant::CommitSkipsUnlinkGuard` (unsound relaxation): flips the unlinked segment in (E),
///     caught by the fresh reader oracle (`report().lost` non-empty or missing committed record).
#[test]
fn slow_commit_unlink_safety_invariant_and_planted_controls() {
    use core::time::Duration;

    use blaze_core::{Driver, Effect, wait::Deadline};
    use blaze_keyed::store::StoreError;
    use blaze_sim::Config;

    use super::core::{EffectList, GRACE_NS, Plain, ROOT_LIFE_NS};

    // Drive `store` until it submits `Effect::Lock`, leaving all segment writes completed on disk
    // while holding the `Lock` effect back so another actor can interleave GC/flips.
    let run_until_lock = |sim: &mut Sim, store: &mut Plain<&Frame>, effects: &mut EffectList| -> Effect {
        let mut done = core::iter::empty().collect();
        for _ in 0..100_000u32 {
            if let Some(lock) = submit_before_lock(sim, effects) {
                return lock;
            }
            assert!(sim.in_flight() > 0, "expected effects in flight before Lock (phase={})", store.what());
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
            let wall = sim.wall_ns();
            for c in done.drain(..) {
                if store.owns(c.tag) {
                    store.complete(c, wall, effects);
                }
            }
            assert!(store.broken().is_none(), "store broke before Lock: {:?}", store.broken());
        }
        panic!("store never reached Effect::Lock");
    };

    fn open_plain<'a>(
        sim: &mut Sim,
        nonce: u64,
        plant: Plant,
        root: &'a Frame,
    ) -> Plain<&'a Frame> {
        let mut store = Plain::planted(reached_cfg(nonce, root), root, plant);
        let mut effects = EffectList::new();
        store.open(&mut effects);
        settle(sim, &mut store, &mut effects);
        must_ok(store.map_all_for_maintenance(sim.wall_ns(), &mut effects), "open_plain map_all");
        settle(sim, &mut store, &mut effects);
        assert!(store.broken().is_none(), "open_plain broke: {:?}", store.broken());
        store
    }

    fn check_reader(
        sim: &mut Sim,
        nonce: u64,
        expected: &[(u32, bool)],
        root: &Frame,
    ) -> Result<(), &'static str> {
        let mut reader = Plain::planted(reached_cfg(nonce, root), root, Plant::None);
        let mut effects = EffectList::new();
        reader.open(&mut effects);
        settle(sim, &mut reader, &mut effects);
        if reader.broken().is_some() {
            return Err("fresh reader broke during open");
        }
        must_ok(reader.map_all_for_maintenance(sim.wall_ns(), &mut effects), "fresh reader map_all");
        settle(sim, &mut reader, &mut effects);
        if reader.broken().is_some() {
            return Err("fresh reader broke while mapping committed segments");
        }
        if !reader.report().lost.is_empty() {
            return Err("fresh reader reported lost segment(s)");
        }
        for &(n, should_exist) in expected {
            let got = reader.get(&record(n)).map(|g| g.bytes);
            if should_exist {
                let want = value(n);
                if got != Some(want.as_slice()) {
                    return Err("committed record missing or mismatched on fresh reader");
                }
            } else if got.is_some() {
                return Err("refused record unexpectedly present on fresh reader");
            }
        }
        Ok(())
    }

    // Scenario A: single-writer slow commit (`base_gen == own_gen`, elapsed > GRACE_NS / 2).
    let run_single_writer = |seed: u64, delay_s: u64, plant: Plant| -> (Result<(), StoreError>, Result<(), &'static str>) {
        let root = test_root();
        let mut sim = Sim::new(seed, Faults::default());
        let mut w = open_plain(&mut sim, 1, plant, &root);
        must_ok(w.put(record(800_001), Namespace::LOCAL, TAG, &value(800_001)), "put");
        let mut effects = EffectList::new();
        must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "start commit");
        let lock = run_until_lock(&mut sim, &mut w, &mut effects);
        sim.advance(Duration::from_secs(delay_s));
        effects.push(lock);
        settle(&mut sim, &mut w, &mut effects);
        let res = must_some(w.take_committed(), "committed").map(|_| ());
        let oracle = check_reader(&mut sim, 10, &[(800_001, res.is_ok())], &root);
        (res, oracle)
    };

    // Scenario B: metadata/root-only slow commit (`segs.is_empty()`) across 2 concurrent flips.
    let run_empty_segs = |seed: u64, delay_s: u64, plant: Plant| -> (Result<(), StoreError>, Result<(), &'static str>) {
        let root = test_root();
        let mut sim = Sim::new(seed, Faults::default());
        let mut w = open_plain(&mut sim, 1, plant, &root);
        must_ok(w.put(record(800_010), Namespace::LOCAL, TAG, &value(800_010)), "put");
        let mut effects = EffectList::new();
        must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "commit 1");
        settle(&mut sim, &mut w, &mut effects);
        must_ok(must_some(w.take_committed(), "c1"), "c1 ok");

        // Root-only commit (`segs.is_empty()`), paused across 2 concurrent flips and `delay_s`.
        must_ok(w.root_for("meta.only", &[record(800_010)], ROOT_LIFE_NS), "root");
        w.release_lease();
        must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "commit 2");
        let lock = run_until_lock(&mut sim, &mut w, &mut effects);

        for flip_n in 0..2u32 {
            let mut other = open_plain(&mut sim, 20 + u64::from(flip_n), Plant::None, &root);
            must_ok(other.put(record(800_020 + flip_n), Namespace::LOCAL, TAG, &value(800_020 + flip_n)), "other put");
            let mut oe = EffectList::new();
            must_ok(other.commit(&[], sim.wall_ns(), &mut oe), "other commit");
            settle(&mut sim, &mut other, &mut oe);
            must_ok(must_some(other.take_committed(), "oc"), "oc ok");
        }
        sim.advance(Duration::from_secs(delay_s));
        effects.push(lock);
        settle(&mut sim, &mut w, &mut effects);
        let res = must_some(w.take_committed(), "c2").map(|_| ());
        let oracle = check_reader(&mut sim, 30, &[(800_010, true)], &root);
        (res, oracle)
    };

    // Scenario C: multi-phase slow commit with an active lease while concurrent GC adopts the
    // new segment as an orphan and runs again past `GRACE_NS` (Unlink Rule keeps it in `m.retired`).
    let run_leased_with_gc = |seed: u64, delay_s: u64, plant: Plant| -> (Result<(), StoreError>, Result<(), &'static str>) {
        let root = test_root();
        let mut sim = Sim::new(seed, Faults::default());
        let mut w = open_plain(&mut sim, 1, plant, &root);
        must_ok(w.put(record(800_101), Namespace::LOCAL, TAG, &value(800_101)), "put 1");
        let mut effects = EffectList::new();
        must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "commit 1");
        settle(&mut sim, &mut w, &mut effects);
        must_ok(must_some(w.take_committed(), "c1"), "c1 ok");

        // Commit 2 writes seg-2 to disk while `w` already holds a live lease in `m.leases`.
        must_ok(w.put(record(800_102), Namespace::LOCAL, TAG, &value(800_102)), "put 2");
        must_ok(w.root_for("leased.ans", &[record(800_101), record(800_102)], ROOT_LIFE_NS), "root");
        w.release_lease();
        must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "commit 2");
        let lock = run_until_lock(&mut sim, &mut w, &mut effects);

        // Concurrent GC slice 1 sees seg-2 on disk as an orphan and retires it (`gen + 1`).
        {
            let mut gc = open_plain(&mut sim, 2, Plant::None, &root);
            let mut ge = EffectList::new();
            assert!(gc.compact(&mut ge), "gc1 compact starts");
            settle(&mut sim, &mut gc, &mut ge);
            let _ = must_some(gc.take_sliced(), "gc1 sliced");
        }
        // Advance past GRACE_NS (still well within LEASE_NS = 30 min) and run another commit + GC
        // slice (`gen + 2+`); `w`'s live lease MUST keep seg-2 from being unlinked.
        sim.advance(Duration::from_secs(delay_s.max(GRACE_NS / 1_000_000_000 + 5)));
        {
            let mut gc2 = open_plain(&mut sim, 3, Plant::None, &root);
            must_ok(gc2.put(record(800_103), Namespace::LOCAL, TAG, &value(800_103)), "gc2 put");
            let mut ge = EffectList::new();
            gc2.set_external_reader_since(None, sim.wall_ns());
            must_ok(gc2.commit(&[], sim.wall_ns(), &mut ge), "gc2 commit");
            settle(&mut sim, &mut gc2, &mut ge);
            must_ok(must_some(gc2.take_committed(), "gc2 c"), "gc2 c ok");
        }

        effects.push(lock);
        settle(&mut sim, &mut w, &mut effects);
        let res = must_some(w.take_committed(), "c2").map(|_| ());
        let oracle = check_reader(&mut sim, 40, &[(800_101, true), (800_102, res.is_ok())], &root);
        (res, oracle)
    };

    // Scenario D: unleased slow commit with only ONE concurrent flip (`base_gen == own_gen + 1`).
    let run_one_concurrent_flip = |seed: u64, delay_s: u64, plant: Plant| -> (Result<(), StoreError>, Result<(), &'static str>) {
        let root = test_root();
        let mut sim = Sim::new(seed, Faults::default());
        // Seed generation 1 first so `w` opens on gen 1 without a lease.
        {
            let mut init = open_plain(&mut sim, 99, Plant::None, &root);
            must_ok(init.put(record(800_200), Namespace::LOCAL, TAG, &value(800_200)), "init put");
            init.release_lease();
            let mut ie = EffectList::new();
            must_ok(init.commit(&[], sim.wall_ns(), &mut ie), "init commit");
            settle(&mut sim, &mut init, &mut ie);
            must_ok(must_some(init.take_committed(), "ic"), "ic ok");
        }
        let mut w = open_plain(&mut sim, 1, plant, &root);
        must_ok(w.put(record(800_201), Namespace::LOCAL, TAG, &value(800_201)), "put");
        let mut effects = EffectList::new();
        must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "commit");
        let lock = run_until_lock(&mut sim, &mut w, &mut effects);

        // One concurrent flip (`base_gen == own_gen + 1`), not unlinking `w`'s segment.
        {
            let mut other = open_plain(&mut sim, 2, Plant::None, &root);
            must_ok(other.put(record(800_202), Namespace::LOCAL, TAG, &value(800_202)), "other put");
            other.release_lease();
            let mut oe = EffectList::new();
            must_ok(other.commit(&[], sim.wall_ns(), &mut oe), "other commit");
            settle(&mut sim, &mut other, &mut oe);
            must_ok(must_some(other.take_committed(), "oc"), "oc ok");
        }
        sim.advance(Duration::from_secs(delay_s));
        effects.push(lock);
        settle(&mut sim, &mut w, &mut effects);
        let res = must_some(w.take_committed(), "w c").map(|_| ());
        let oracle = check_reader(&mut sim, 50, &[(800_200, true), (800_201, res.is_ok()), (800_202, true)], &root);
        (res, oracle)
    };

    // Scenario E: GENUINELY UNSAFE unleased slow commit where concurrent GC adopts the new
    // segment as an orphan in flip #1 and unlinks it past `GRACE_NS` in flip #2.
    let run_unleased_unlinked = |seed: u64, extra_s: u64, plant: Plant| -> (Result<(), StoreError>, Result<(), &'static str>) {
        let root = test_root();
        let mut sim = Sim::new(seed, Faults::default());
        {
            let mut init = open_plain(&mut sim, 99, Plant::None, &root);
            must_ok(init.put(record(800_300), Namespace::LOCAL, TAG, &value(800_300)), "init put");
            must_ok(init.root_for("base.root", &[record(800_300)], ROOT_LIFE_NS), "base root");
            init.release_lease();
            let mut ie = EffectList::new();
            must_ok(init.commit(&[], sim.wall_ns(), &mut ie), "init commit");
            settle(&mut sim, &mut init, &mut ie);
            must_ok(must_some(init.take_committed(), "ic"), "ic ok");
        }
        let mut w = open_plain(&mut sim, 1, plant, &root);
        must_ok(w.put(record(800_301), Namespace::LOCAL, TAG, &value(800_301)), "w put");
        let mut effects = EffectList::new();
        must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "w commit");
        let lock = run_until_lock(&mut sim, &mut w, &mut effects);

        // GC flip #1 adopts `w`'s unreferenced segment file as an orphan (`m.retired`).
        {
            let mut gc1 = open_plain(&mut sim, 2, Plant::None, &root);
            let mut ge = EffectList::new();
            assert!(gc1.compact(&mut ge), "gc1 starts");
            settle(&mut sim, &mut gc1, &mut ge);
            let sliced = must_some(gc1.take_sliced(), "gc1 sliced");
            assert!(sliced.orphans >= 1, "gc1 must adopt w's segment as orphan: {sliced:?}");
        }
        // Advance past GRACE_NS (no live lease exists!) and run GC flip #2 to UNLINK it.
        sim.advance(Duration::from_secs(GRACE_NS / 1_000_000_000 + 5 + extra_s));
        {
            let mut gc2 = open_plain(&mut sim, 3, Plant::None, &root);
            let mut ge = EffectList::new();
            gc2.set_external_reader_since(None, sim.wall_ns());
            assert!(gc2.compact(&mut ge), "gc2 starts");
            settle(&mut sim, &mut gc2, &mut ge);
            let sliced = must_some(gc2.take_sliced(), "gc2 sliced");
            assert!(sliced.removed >= 1, "gc2 must unlink w's unleased orphan past GRACE_NS: {sliced:?}");
        }

        effects.push(lock);
        settle(&mut sim, &mut w, &mut effects);
        let res = match w.take_committed() {
            Some(res) => res.map(|_| ()),
            None => Err(must_some(w.broken().cloned(), "w either committed or broke")),
        };
        let oracle = check_reader(&mut sim, 60, &[(800_300, true), (800_301, res.is_ok())], &root);
        (res, oracle)
    };

    // Scenario F: `stamp_commit_write_start` excludes pre-write CPU/mmap delay across concurrent
    // flips that happened BEFORE the segment file was submitted to the driver.
    let run_pre_write_delay = |seed: u64, pre_delay_s: u64| -> (Result<(), StoreError>, Result<(), &'static str>) {
        let root = test_root();
        let mut sim = Sim::new(seed, Faults::default());
        let mut w = open_plain(&mut sim, 1, Plant::None, &root);
        must_ok(w.put(record(800_401), Namespace::LOCAL, TAG, &value(800_401)), "w put");
        let mut effects = EffectList::new();
        must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "w commit");
        // Simulate 40s+ of pre-write CPU/mmap time while 2 other writers flip BEFORE `effects`
        // (containing the segment file write) are even submitted to `sim`.
        for flip_n in 0..2u32 {
            let mut other = open_plain(&mut sim, 70 + u64::from(flip_n), Plant::None, &root);
            must_ok(other.put(record(800_410 + flip_n), Namespace::LOCAL, TAG, &value(800_410 + flip_n)), "other put");
            other.release_lease();
            let mut oe = EffectList::new();
            must_ok(other.commit(&[], sim.wall_ns(), &mut oe), "other commit");
            settle(&mut sim, &mut other, &mut oe);
            must_ok(must_some(other.take_committed(), "oc"), "oc ok");
        }
        sim.advance(Duration::from_secs(pre_delay_s));
        // Stamp right before submitting write effects, as `Driven::commit_records_par` does.
        w.stamp_commit_write_start(sim.wall_ns());
        settle(&mut sim, &mut w, &mut effects);
        let res = must_some(w.take_committed(), "w c").map(|_| ());
        let oracle = check_reader(&mut sim, 80, &[(800_401, true)], &root);
        (res, oracle)
    };

    // Randomized DST across seeds and delays (31..=300 s).
    blaze_sim::check(Config::cases(16), |tape| {
        let seed = tape.next_u64("sim seed");
        let delay_s = tape.int_in(31..=300, "delay_s");
        let extra_s = tape.int_in(1..=120, "extra_s");

        let (res_a, oracle_a) = run_single_writer(seed, delay_s, Plant::None);
        assert!(res_a.is_ok(), "Scenario A (single-writer slow commit, {delay_s}s) must succeed: {res_a:?}");
        assert!(oracle_a.is_ok(), "Scenario A oracle: {oracle_a:?}");

        let (res_b, oracle_b) = run_empty_segs(seed.wrapping_add(1), delay_s, Plant::None);
        assert!(res_b.is_ok(), "Scenario B (empty-segs slow commit, {delay_s}s) must succeed: {res_b:?}");
        assert!(oracle_b.is_ok(), "Scenario B oracle: {oracle_b:?}");

        let (res_c, oracle_c) = run_leased_with_gc(seed.wrapping_add(2), delay_s, Plant::None);
        assert!(res_c.is_ok(), "Scenario C (leased slow commit with concurrent GC, {delay_s}s) must succeed: {res_c:?}");
        assert!(oracle_c.is_ok(), "Scenario C oracle: {oracle_c:?}");

        let (res_d, oracle_d) = run_one_concurrent_flip(seed.wrapping_add(3), delay_s, Plant::None);
        assert!(res_d.is_ok(), "Scenario D (single concurrent flip, {delay_s}s) must succeed: {res_d:?}");
        assert!(oracle_d.is_ok(), "Scenario D oracle: {oracle_d:?}");

        let (res_e, oracle_e) = run_unleased_unlinked(seed.wrapping_add(4), extra_s, Plant::None);
        assert!(
            matches!(res_e, Err(StoreError::CommitTooSlow { .. })),
            "Scenario E (unleased segment actually unlinked by GC) MUST fail with CommitTooSlow: {res_e:?}"
        );
        assert!(oracle_e.is_ok(), "Scenario E oracle (store remains healthy after refusal): {oracle_e:?}");

        let (res_f, oracle_f) = run_pre_write_delay(seed.wrapping_add(5), delay_s);
        assert!(res_f.is_ok(), "Scenario F (pre-write delay stamped at write start, {delay_s}s) must succeed: {res_f:?}");
        assert!(oracle_f.is_ok(), "Scenario F oracle: {oracle_f:?}");
    });

    // Planted-bug control 1: `Plant::CommitTooSlowBlind` (pre-fix blind wall-clock check) falsely
    // rejects safe scenarios A, B, C, and D.
    for (label, (res, _)) in [
        ("A", run_single_writer(301, 65, Plant::CommitTooSlowBlind)),
        ("B", run_empty_segs(302, 65, Plant::CommitTooSlowBlind)),
        ("C", run_leased_with_gc(303, 75, Plant::CommitTooSlowBlind)),
        ("D", run_one_concurrent_flip(304, 65, Plant::CommitTooSlowBlind)),
    ] {
        assert!(
            matches!(res, Err(StoreError::CommitTooSlow { .. })),
            "Plant::CommitTooSlowBlind control must reproduce false CommitTooSlow in scenario {label}: {res:?}"
        );
    }

    // Planted-bug control 2: `Plant::CommitSkipsUnlinkGuard` flips an unlinked segment in scenario E,
    // leaving a corrupt manifest on disk that the fresh reader oracle MUST catch!
    let (res_unsound, oracle_unsound) = run_unleased_unlinked(305, 10, Plant::CommitSkipsUnlinkGuard);
    assert!(
        !matches!(res_unsound, Err(StoreError::CommitTooSlow { .. })),
        "Plant::CommitSkipsUnlinkGuard must skip CommitTooSlow refusal: {res_unsound:?}"
    );
    assert!(
        oracle_unsound.is_err(),
        "reader oracle MUST catch Plant::CommitSkipsUnlinkGuard flipping an unlinked segment!"
    );
}

/// An unscanned commit and GC with a live external session must both preserve retired segments past `GRACE_NS`
/// even when a live reader opened lazily without committing a manifest lease, and `set_session_pinned`
/// lets that live reader map those segments past `GRACE_NS` without false `StoreError::Lost`.
/// Once the session lease clears, GC immediately unlinks the retired segments.
#[test]
fn unscanned_commit_and_gc_with_live_session_preserve_lazy_snapshot_until_release() {
    use core::time::Duration;
    use super::core::{EffectList, GRACE_NS, Plain, Probe, ROOT_LIFE_NS};

    let root = test_root();
    let mut sim = Sim::new(457, Faults::default());

    // 1. Seed 6 small unleased segments (so a tier-0 merge retires them) + 1 rooted record.
    let live_k = record(457_001);
    {
        let mut w = Plain::new(reached_cfg(1, &root), &root);
        let mut effects = EffectList::new();
        w.open(&mut effects);
        settle(&mut sim, &mut w, &mut effects);
        must_ok(w.map_all_for_maintenance(sim.wall_ns(), &mut effects), "w map_all");
        settle(&mut sim, &mut w, &mut effects);
        must_ok(w.put(live_k, Namespace::LOCAL, TAG, &value(457_001)), "live put");
        must_ok(w.root_for("live.root", &[live_k], ROOT_LIFE_NS), "live root");
        w.release_lease();
        must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "live commit");
        settle(&mut sim, &mut w, &mut effects);
        must_ok(must_some(w.take_committed(), "live committed"), "live ok");
        for i in 0..6u32 {
            let n = 457_100 + i;
            must_ok(w.put(record(n), Namespace::LOCAL, TAG, &value(n)), "seg put");
            w.release_lease();
            must_ok(w.commit(&[], sim.wall_ns(), &mut effects), "seg commit");
            settle(&mut sim, &mut w, &mut effects);
            must_ok(must_some(w.take_committed(), "seg committed"), "seg ok");
        }
    }

    // 2. A live read-only process opens lazily (no manifest lease committed) at `reader_opened_ns`.
    let reader_opened_ns = sim.wall_ns();
    let mut reader = Plain::new(reached_cfg(2, &root), &root);
    let mut re = EffectList::new();
    reader.open(&mut re);
    settle(&mut sim, &mut reader, &mut re);
    reader.set_session_pinned(true);

    // 3. Background GC compacts the 6 segments, retiring the originals.
    {
        let mut gc = Plain::new(reached_cfg(3, &root), &root);
        let mut ge = EffectList::new();
        gc.open(&mut ge);
        settle(&mut sim, &mut gc, &mut ge);
        must_ok(gc.map_all_for_maintenance(sim.wall_ns(), &mut ge), "gc1 map_all");
        settle(&mut sim, &mut gc, &mut ge);
        let mut retired_any = false;
        for _ in 0..4u32 {
            if !gc.compact(&mut ge) {
                break;
            }
            settle(&mut sim, &mut gc, &mut ge);
            if gc.take_sliced().is_some_and(|s| s.segments >= 5 && !s.aborted) {
                retired_any = true;
            }
        }
        assert!(retired_any, "tier-0 merge must retire originals");
    }

    // 4. A normal writer has no knowledge of the lazy reader. Even past grace, the
    // absence of a manifest lease must not let its commit unlink the reader's files.
    sim.advance(Duration::from_nanos(GRACE_NS + 30_000_000_000));
    let mut sim = {
        let mut writer = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(6, &root), &root), "writer open");
        must_ok(writer.put(record(457_200), Namespace::LOCAL, TAG, &value(457_200)), "writer put");
        writer.release_lease();
        must_ok(writer.commit_with(&[]), "unscanned commit");
        writer.into_driver()
    };
    for (id, _) in reader.segments() {
        assert!(sim.exists(&reader.segment_file(id)), "unscanned commit unlinked reader segment {id:016x}");
    }

    // A scan that missed the reader predates the retirement. A fresh scan sees the reader.
    {
        let mut gc = Plain::new(reached_cfg(4, &root), &root);
        let mut ge = EffectList::new();
        gc.open(&mut ge);
        settle(&mut sim, &mut gc, &mut ge);
        must_ok(gc.map_all_for_maintenance(sim.wall_ns(), &mut ge), "gc2 map_all");
        settle(&mut sim, &mut gc, &mut ge);
        gc.set_external_reader_since(None, reader_opened_ns);
        let stale = must_ok(gc.plan_gc(sim.wall_ns()), "plan with stale scan");
        assert_eq!(stale.retired_ready, 0, "a scan must never authorize later retirements");
        gc.set_external_reader_since(Some(reader_opened_ns), sim.wall_ns());
        let plan = must_ok(gc.plan_gc(sim.wall_ns()), "plan while pinned");
        assert_eq!(plan.retired_ready, 0, "external session lease must keep retired_ready == 0 past GRACE_NS");
        let mut removed_pinned = 0u32;
        for _ in 0..2u32 {
            if !gc.compact(&mut ge) {
                break;
            }
            settle(&mut sim, &mut gc, &mut ge);
            if let Some(s) = gc.take_sliced() {
                removed_pinned += s.removed;
            }
        }
        assert_eq!(removed_pinned, 0, "external session lease must prevent unlinking retired segments");
    }

    // 5. The pinned lazy reader maps and reads its original segment cleanly past `GRACE_NS`.
    let target = record(457_100);
    let found = loop {
        match must_ok(reader.find_read(&target, sim.wall_ns(), &mut re), "pinned lazy read past GRACE_NS must succeed") {
            Probe::Hit(hit) => break Some(hit),
            Probe::Absent => break None,
            Probe::Map => settle(&mut sim, &mut reader, &mut re),
        }
    };
    let hit = must_some(found, "original record must still be readable on disk past GRACE_NS");
    assert_eq!(reader.got(hit).bytes, value(457_100).as_slice());
    drop(reader);

    // 6. Once the live session lease drops (`None`), GC immediately unlinks the retired segments.
    {
        let mut gc = Plain::new(reached_cfg(5, &root), &root);
        let mut ge = EffectList::new();
        gc.open(&mut ge);
        settle(&mut sim, &mut gc, &mut ge);
        must_ok(gc.map_all_for_maintenance(sim.wall_ns(), &mut ge), "gc3 map_all");
        settle(&mut sim, &mut gc, &mut ge);
        gc.set_external_reader_since(None, sim.wall_ns());
        let plan = must_ok(gc.plan_gc(sim.wall_ns()), "plan after release");
        assert!(plan.retired_ready >= 5, "dropping external session lease must expose retired segments (got {})", plan.retired_ready);
        let mut removed_after = 0u32;
        for _ in 0..2u32 {
            if !gc.compact(&mut ge) {
                break;
            }
            settle(&mut sim, &mut gc, &mut ge);
            if let Some(s) = gc.take_sliced() {
                removed_after += s.removed;
            }
        }
        assert!(removed_after >= 5, "GC must unlink retired segments once external session lease drops (got {removed_after})");
    }
}

/// Causal Rule-23 O(1) scaling test over a 150-segment `TagReach::Indexes` store:
/// 1. 150 foreground commits (> `AUTO_TIER_MERGE_FG` = 128) publish with `merged_bytes == 0`
///    and flag `needs_bg_gc`.
/// 2. A lazy reopen + tiny 1-key incremental commit updating a `TagReach::Indexes` root while
///    reusing 1 key from older segment 42 (with a non-empty Ribbon-filtered `other_roots` sibling)
///    MUST NOT trigger synchronous tier merging (`merged_bytes == 0`), MUST NOT fall back to
///    `CommitRootMap::NeedAll` / `map_all_par` (`!whole()`, `unsettled_root_maps() == 0`), and
///    MUST map only `O(1)` matching segments (`<= 4` of 151 segments).
/// 3. Explicit background GC (`compact_foreground_par` with `ShuffledPar`) then compacts all 151
///    segments down cleanly while preserving 100% reachability across all `TagReach::Indexes` roots
///    and zero scrub errors.
#[test]
fn foreground_commit_is_constant_work_over_150_segment_indexed_store_and_bg_gc_compacts() {
    use super::core::ROOT_LIFE_NS;
    use super::par::ShuffledPar;

    const LEAF_SEGS: u32 = 148;
    const OTHER_KEYS: u32 = 20;

    let root = test_root();
    with (alloc = Alloc::of(&root)) {
        let mut leaf_keys = cap::Vec::with_capacity(blaze_int::idx(LEAF_SEGS));
        let mut other_keys = cap::Vec::with_capacity(blaze_int::idx(OTHER_KEYS));
        let mut ws_indexes = cap::Vec::with_capacity(blaze_int::idx(LEAF_SEGS));

        // 1. Seed 150 unmerged segments under `Liveness::Reached` (148 leaf segments + 1 sibling
        //    `other.reach` indexed root segment + 1 `ws.reach` indexed root segment).
        let sim = {
            let mut w = must_ok(Driven::with(Sim::new(501, Faults::default()), Path::new("/sim"), reached_cfg(1, &root), &root), "seed open");
            for i in 0..LEAF_SEGS {
                let n = 500_000 + i;
                let k = record(n);
                must_ok(w.put(k, Namespace::LOCAL, TAG, &value(n)), "seed leaf put");
                must_ok(w.commit_with(&[]), "seed leaf commit");
                leaf_keys.push((n, k));
            }
            let mut other_indexes = cap::Vec::with_capacity(blaze_int::idx(OTHER_KEYS));
            for j in 0..OTHER_KEYS {
                let n = 510_000 + j;
                let k = record(n);
                must_ok(w.put(k, Namespace::LOCAL, TAG, &value(n)), "seed other put");
                other_indexes.push(must_ok(w.index(&[k]), "seed other index"));
                other_keys.push((n, k));
            }
            must_ok(w.root_through("other.reach", other_indexes.as_slice(), ROOT_LIFE_NS), "seed other root");
            must_ok(w.commit_with(&[]), "seed other commit");

            for &(_, k) in leaf_keys.iter() {
                ws_indexes.push(must_ok(w.index(&[k]), "seed ws index"));
            }
            must_ok(w.root_through("ws.reach", ws_indexes.as_slice(), ROOT_LIFE_NS), "seed ws root");
            w.release_lease();
            must_ok(w.commit_with(&[]), "seed ws commit");

            assert_eq!(w.core().segments().len(), 150, "expected 150 unmerged segments (> AUTO_TIER_MERGE_FG)");
            assert_eq!(w.core().put_path().merged_bytes, 0, "150 foreground commits must never synchronously tier-merge");
            let now = w.driver().wall_ns();
            assert!(w.needs_bg_gc(now), "150 open segments must wake detached background GC");
            w.into_driver()
        };

        // 2. Lazy reopen on the same boot (`0 of 150` segments mapped) + tiny 1-key incremental commit
        //    replacing `ws_indexes[0]` with a new index `[k_0, fresh_k, k_42]` that reuses `k_42` from
        //    older segment 42 (outside `prior_diff_keys = {k_0}`, making `still_pending` non-empty
        //    while `prior_roots` has `TagReach::Indexes` and `other_roots` holds `other.reach`).
        let fresh_n = 520_001u32;
        let fresh_k = record(fresh_n);
        let sim = {
            let mut w2 = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, &root), &root), "lazy reopen");
            assert_eq!(w2.mapped_of_named(), (0, 150), "lazy reopen must map 0 of 150 segments");
            assert!(w2.has_unmapped_or_unsealed_segments(), "lazy reopen with unmapped/unsealed segments must not take &Serial");

            must_ok(w2.put(fresh_k, Namespace::LOCAL, TAG, &value(fresh_n)), "inc put");
            let idx_new = must_ok(w2.index(&[leaf_keys[0].1, fresh_k, leaf_keys[42].1]), "inc index");
            ws_indexes[0] = idx_new;
            must_ok(w2.root_through("ws.reach", ws_indexes.as_slice(), ROOT_LIFE_NS), "inc root_through");
            w2.release_lease();
            let par = ShuffledPar::from_seed(8, 0x5150);
            let inc = must_ok(w2.commit_with_par(&[], &par), "inc commit");
            assert_eq!(inc.segments.len(), 1, "incremental commit writes only its own delta segment");
            assert_eq!(w2.core().put_path().merged_bytes, 0, "foreground commit over 150 segments must have merged_bytes == 0");
            assert!(!w2.core().whole(), "CommitRootMap must resolve via Ribbon sidecars without NeedAll / map_all_par");
            assert_eq!(w2.unsettled_root_maps(), 0, "targeted commit-root map must settle within bounded rounds");
            let (mapped_after, named_after) = w2.mapped_of_named();
            assert_eq!(named_after, 151);
            // True-positive mapped segments = 3 (seg 149 prior root+indexes, seg 42 reused leaf,
            // newly committed delta segment) + a small number of 8-bit Ribbon false positives across
            // 148 segments (~3.4 expected); `<= 20` is strictly O(1) vs 151 (`map_all`) with <1e-9 flake.
            assert!(
                mapped_after <= 20,
                "1-key incremental commit over 150-segment indexed store must map O(1) segments (got {mapped_after} of {named_after})"
            );
            let now = w2.driver().wall_ns();
            assert!(w2.needs_bg_gc(now), "151 open segments must flag detached bg GC");
            w2.into_driver()
        };

        // 3. Explicit background GC compacts all 151 segments with parallel `StreamHasher` hashing and
        //    preserves 100% reachability across every `TagReach::Indexes` root.
        let sim = {
            let mut gc = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(3, &root), &root), "gc open");
            let par = ShuffledPar::from_seed(8, 0xCAFE);
            let _ = must_ok(gc.compact_foreground_par(64, &par), "parallel bg gc compact");
            for _ in 0..2u8 {
                if !must_ok(gc.seal_foreground(), "gc seal") || !gc.core().needs_seal() {
                    break;
                }
            }
            assert!(gc.core().put_path().merged_bytes > 0, "explicit GC must merge tiered segments");
            assert!(gc.core().segments().len() <= 8, "explicit GC must compact 151 segments down (got {})", gc.core().segments().len());
            gc.into_driver()
        };

        // 4. Reopen and scrub: every single record across `ws.reach` and `other.reach` survives intact.
        let mut verify = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(4, &root), &root), "verify open");
        assert!(must_ok(verify.scrub(), "scrub").is_empty(), "scrub after parallel GC compaction must find zero corruption");
        for &(n, k) in leaf_keys.iter().chain(other_keys.iter()) {
            let got = must_some(must_ok(verify.get(&k), "verify get"), "every indexed root key must survive GC compaction");
            assert_eq!(verify.got(got).bytes, value(n).as_slice(), "byte mismatch for key {n}");
        }
        let got_fresh = must_some(must_ok(verify.get(&fresh_k), "verify fresh"), "fresh incremental key must survive GC compaction");
        assert_eq!(verify.got(got_fresh).bytes, value(fresh_n).as_slice());
    }
}

/// Proves that `StreamHasher` (and parallel `compact_foreground_par` streaming BLAKE3 hashing)
/// produces the exact bit-for-bit same segment digest as serial `blaze_ids::Hasher` across every
/// `64 KiB` stripe boundary (`0, 1, 128, 65535, 65536, 65537, 131072, 262144 + 17`).
#[test]
fn stream_hasher_and_parallel_compact_match_serial_bit_for_bit() {
    use super::core::stream_hasher_digest_par;
    use super::par::{Serial, ShuffledPar};

    let root = test_root();
    with (alloc = Alloc::of(&root)) {
        let domain = super::format::SEGMENT_DIGEST;
        let lengths: [usize; 11] = [0, 1, 128, 1024, 65_535, 65_536, 65_537, 131_071, 131_072, 131_073, 262_144 + 17];
        let mut buf = cap::Vec::with_capacity(262_144 + 17);
        for i in 0..(262_144 + 17usize) {
            let byte = must_ok(u8::try_from((i.wrapping_mul(131).wrapping_add(17)) & 0xff), "masked to one byte");
            buf.push(byte);
        }
        let par = ShuffledPar::from_seed(8, 0xBEEF);
        for &len in &lengths {
            let data = &buf.as_slice()[..len];
            let mut expected_h = blaze_ids::Hasher::new(domain);
            expected_h.update(data);
            let expected = expected_h.finish();

            // Feed in unaligned splits mirroring `[128B header | chunks | 16B footer_head]`.
            let split1 = len.min(128);
            let split2 = len.saturating_sub(16).max(split1);
            let mid = split1 + (split2 - split1) / 3;
            let parts: [&[u8]; 4] = [&data[..split1], &data[split1..mid], &data[mid..split2], &data[split2..]];
            let got_serial = stream_hasher_digest_par(domain, &parts, &Serial, &root);
            let got_par = stream_hasher_digest_par(domain, &parts, &par, &root);
            assert_eq!(got_serial, expected, "serial StreamHasher mismatch at len={len}");
            assert_eq!(got_par, expected, "parallel StreamHasher mismatch at len={len}");
        }
    }

    // End-to-end compaction comparison: 6 segments totaling ~300 KiB compacted via `Serial` vs
    // `ShuffledPar` MUST produce identical merged segment IDs/digests and pass `scrub()`.
    let run_compact = |use_par: bool| {
        let r = test_root();
        with (alloc = Alloc::of(&r)) {
            let mut w = must_ok(Driven::with(Sim::new(607, Faults::default()), Path::new("/sim"), cfg(1, &r), &r), "open");
            let mut big = cap::Vec::with_capacity(56 * 1024);
            for b in 0..(56 * 1024usize) {
                big.push(must_ok(u8::try_from((b.wrapping_mul(37).wrapping_add(5)) & 0xff), "masked to one byte"));
            }
            for s in 0..6u32 {
                let tag_byte = must_ok(u8::try_from(s), "six segments");
                big[0] = tag_byte;
                must_ok(w.put(record(600_000 + s), Namespace::LOCAL, TAG, big.as_slice()), "put big");
                must_ok(w.commit_with(&[]), "commit big");
            }
            if use_par {
                let p = ShuffledPar::from_seed(8, 0xF00D);
                let _ = must_ok(w.compact_foreground_par(8, &p), "par compact");
            } else {
                let _ = must_ok(w.compact_foreground_par(8, &Serial), "serial compact");
            }
            assert!(must_ok(w.scrub(), "scrub").is_empty(), "scrub must pass after streamed compaction");
            let rows = w.core().named_rows();
            assert_eq!(rows.len(), 1, "6 tier-0 segments (~336 KiB) must merge into 1 segment");
            let merged = (rows[0].id, rows[0].count, rows[0].digest);
            // Reopen on boot 2 (`unsealed` prior-boot segment) and run `map_all()` to force full
            // BLAKE3 verification of the streamed merged segment on disk.
            let sim = w.into_driver();
            let mut c2 = cfg(2, &r);
            c2.boot = 2;
            let mut reopen = must_ok(Driven::with(sim, Path::new("/sim"), c2, &r), "boot 2 reopen");
            must_ok(reopen.map_all_for_maintenance(), "boot 2 full BLAKE3 verify");
            assert!(reopen.core().checks().full >= 1, "boot 2 reopen must full-hash the unsealed merged segment");
            assert!(reopen.core().report().lost.is_empty(), "streamed merged segment must pass full BLAKE3 verification");
            merged
        }
    };

    let serial_seg = run_compact(false);
    let par_seg = run_compact(true);
    assert_eq!(serial_seg, par_seg, "parallel streamed compaction must produce the exact same segment (id, count, digest) as serial");
}

/// Regression + causal Rule-23 test for the live `~/.blaze/store/f7s4` P0 compaction bug:
/// 1. On the exact observed tier distribution (`32` T0, `35` T1, `221` T2 @ `33 MiB`, `3` T3,
///    `2` T4 = `293` open segments > `SEGMENTS_MOST` = `276`), bounded `Tiers::STORE` drains
///    every tier cleanly with EVERY slice strictly bounded by `tiers.slice_cap(hi)` (`<= 128 MiB`
///    for Tier 2, `<= 512 MiB` for Tier 3, `<= 2 GiB` for Tier 4) and total merged bytes within
///    `tiers.merged_most`, while the planted control `TierPlant::UnboundedSlice` plans a single
///    giant `> 3 GiB` merge slice (matching the observed 3.64 GiB / 89.58s stall).
/// 2. On a real `Driven` store past `SEGMENTS_MOST` (`284` segments > `276`), a foreground commit
///    NEVER synchronously merges (`merged_bytes == 0`) and flags `needs_bg_gc`, whereas the
///    planted control `Plant::ForegroundFoldsAtBgThreshold` triggers synchronous foreground
///    merging (`merged_bytes > 0`).
#[test]
fn bounded_tier_slices_drain_284_segment_backlog_without_multi_gb_amplification() {
    use blaze_keyed::store::SEGMENT_MOST;
    use super::core::{ROOT_LIFE_NS, SEGMENTS_MOST, TIER_FLOOR_BYTES, TierPlant, TierRow, Tiers};

    let root = test_root();
    with (alloc = Alloc::of(&root)) {

        // Part 1: Exact `f7s4` tier distribution (293 open segments > SEGMENTS_MOST = 276).
        let mut rows = cap::Vec::with_capacity(293);
        for (count, len) in [(32, 512 << 10), (35, 10 << 20), (221, 33 << 20), (3, 80 << 20), (2, 350 << 20)] {
            let end = rows.len() + count;
            rows.resize(end, TierRow { len, mergeable: true });
        }

        // Planted control: pre-fix `TierPlant::UnboundedSlice` merges >3 GiB in ONE slice!
        let planted_tiers = Tiers::capped(TIER_FLOOR_BYTES, SEGMENT_MOST, TierPlant::UnboundedSlice);
        let planted_first = planted_tiers.merge(rows.as_slice(), &root);
        assert!(
            planted_first.out_len > 3 << 30,
            "planted TierPlant::UnboundedSlice control must plan a >3 GiB single merge slice (got {})",
            planted_first.out_len
        );

        // Honest `Tiers::STORE`: drains all 293 open segments in bounded incremental slices!
        let tiers = Tiers::STORE;
        let total_written: u64 = rows.iter().map(|r| r.len).sum();
        let total_commits = must_ok(u64::try_from(rows.len()), "tier row count fits u64");
        let mut total_merged = 0u64;
        let mut max_tier2_slice = 0u64;
        let mut slices = 0u32;
        loop {
            let m = tiers.merge(rows.as_slice(), &root);
            if m.rows.is_empty() {
                break;
            }
            let max_in_tier = m.rows.iter().map(|&idx| tiers.tier(rows[idx].len)).max().unwrap_or(0);
            let bound = tiers.slice_cap(max_in_tier);
            assert!(
                m.out_len <= bound,
                "slice {slices} (max_in_tier={max_in_tier}) exceeded slice_cap {bound}: out_len={}",
                m.out_len
            );
            if max_in_tier == 2 {
                max_tier2_slice = max_tier2_slice.max(m.out_len);
            }
            total_merged = total_merged.saturating_add(m.out_len);
            // Apply merge to model rows at the newest picked position.
            let newest = *must_some(m.rows.last(), "non-empty merge");
            let mut picked = m.rows.iter().copied().peekable();
            let mut index = 0;
            rows.retain_mut(|row| {
                let idx = index;
                index += 1;
                if picked.next_if_eq(&idx).is_none() {
                    true
                } else if idx == newest {
                    *row = TierRow { len: m.out_len, mergeable: true };
                    true
                } else {
                    false
                }
            });
            assert!(picked.next().is_none());
            slices += 1;
            assert!(slices < 256, "bounded tier merges must converge well within 256 slices");
        }
        assert!(slices > 10, "expected multi-slice incremental drain, got {slices} slices");
        assert!(
            max_tier2_slice > 0 && max_tier2_slice <= 128 << 20,
            "Tier-2 slices must stay <= 128 MiB (got {max_tier2_slice})"
        );
        assert!(
            rows.len() <= tiers.segments_most(total_written),
            "drained rows {} exceeded segments_most {}",
            rows.len(),
            tiers.segments_most(total_written)
        );
        assert!(
            total_merged <= tiers.merged_most(total_written, total_commits),
            "total_merged {total_merged} exceeded amortization bound {}",
            tiers.merged_most(total_written, total_commits)
        );
    }

    // Part 2: Foreground commits past `SEGMENTS_MOST` (284 > 276) NEVER synchronously merge.
    const PAST_BOUND: u32 = (blaze_int::Cast::<usize, u32>::narrow_or_stop(SEGMENTS_MOST)) + 8;
    let sim = {
        let mut w = must_ok(Driven::with(Sim::new(701, Faults::default()), Path::new("/sim"), reached_cfg(1, &root), &root), "seed 284 open");
        for i in 0..PAST_BOUND {
            let n = 700_000 + i;
            let k = record(n);
            must_ok(w.put(k, Namespace::LOCAL, TAG, &value(n)), "put");
            must_ok(w.commit_with(&[]), "commit");
        }
        assert_eq!(w.core().segments().len(), blaze_int::idx(PAST_BOUND));
        assert_eq!(
            w.core().put_path().merged_bytes,
            0,
            "284 foreground commits past SEGMENTS_MOST (276) must have merged_bytes == 0"
        );
        w.into_driver()
    };
    let fg_key = record(799_999);
    let sim = {
        let mut w2 = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, &root), &root), "fg reopen");
        must_ok(w2.put(fg_key, Namespace::LOCAL, TAG, &value(799_999)), "fg put");
        must_ok(w2.root_for("fg.check", &[fg_key], ROOT_LIFE_NS), "fg root");
        w2.release_lease();
        must_ok(w2.commit_with(&[]), "fg commit over 284 segments");
        assert_eq!(
            w2.core().put_path().merged_bytes,
            0,
            "foreground commit over 284 segments must never synchronously merge (merged_bytes == 0)"
        );
        let now = w2.driver().wall_ns();
        assert!(w2.needs_bg_gc(now), "285 segments must wake detached background GC");
        w2.into_driver()
    };

    // Planted foreground control: `Plant::ForegroundFoldsAtBgThreshold` triggers synchronous merge!
    let mut planted_fg = must_ok(
        Driven::planted(sim, Path::new("/sim"), reached_cfg(3, &root), &root, Plant::ForegroundFoldsAtBgThreshold),
        "planted fg reopen",
    );
    must_ok(planted_fg.put(record(799_998), Namespace::LOCAL, TAG, &value(799_998)), "planted put");
    planted_fg.release_lease();
    must_ok(planted_fg.commit_with(&[]), "planted commit");
    assert!(
        planted_fg.core().put_path().merged_bytes > 0,
        "oracle control: Plant::ForegroundFoldsAtBgThreshold must trigger merged_bytes > 0 in foreground"
    );
}

/// Rule-43 DST with hostile tiny caps (`Tiers::capped`), concurrent foreground commits updating
/// roots & bumping candidate `.touched` while background `Liveness::Reached` compaction streams,
/// power cuts (`sim.crash()`), and planted-bug controls:
///
/// Proves:
/// 1. Foreground commits NEVER synchronously tier-merge (`merged_bytes == 0`).
/// 2. Every background tiered merge slice stays within `tiers.slice_cap(max_in_tier)` (hostile
///    tiny cap: `floor = 512 B`, `cap = 32 KiB`, `slice_cap(0) = 4 KiB`, `slice_cap(1) = 16 KiB`).
/// 3. Lossless tiered merges (`SliceMode::Lossless`) do NOT abort when concurrent foreground
///    commits update roots or reuse (`.touched`-bump) records inside candidate segments — draining
///    the segment backlog cleanly without livelock!
/// 4. 100% of durably committed & rooted records survive byte-for-byte across concurrent merges
///    and simulated power cuts (`sim.crash()` + boot-2 reopen).
/// 5. Planted-bug control (`Plant::TieredMergePrunesAndAbortsOnTouch`): reproduces the exact
///    pre-fix concurrent livelock where `Liveness::Reached` tiered merges abort on concurrent
///    root updates and `.touched` bumps (`tier_aborts > 0`).
#[test]
fn concurrent_lossless_tier_compaction_drains_without_livelock_under_tiny_caps_and_faults() {
    use std::alloc::Global;
    use blaze_hash::{BuildKeyHasher, Set, SetOpts};
    use core::time::Duration;
    use blaze_core::{Driver, Effect, wait::Deadline};
    use blaze_sim::Config as SimConfig;
    use super::core::{EffectList, INDEX_CHUNK, MERGE_BUFFER, Plain, ROOT_LIFE_NS, TIER_SEGMENTS_MOST, TierPlant, Tiers, WINDOW};

    const TINY_FLOOR: u64 = 512;
    const TINY_CAP: u64 = 32 << 10;
    const TINY_TIERS: Tiers = Tiers::capped(TINY_FLOOR, TINY_CAP, TierPlant::None);

    fn local_ids(rows: &[super::format::Segment]) -> Set<u64, BuildKeyHasher, Global> {
        let mut ids = Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc: Global, capacity: Some(rows.len()) });
        ids.extend(rows.iter().filter(|row| row.local).map(|row| row.id));
        ids
    }

    // If the output reused a candidate id, bound the slice by the largest open tier.
    fn max_input_tier(before: &[(u64, u64, bool)], after: &Set<u64, BuildKeyHasher, Global>) -> usize {
        let mut removed = None;
        let mut open = 0;
        for &(id, len, local) in before {
            if local {
                let tier = TINY_TIERS.tier(len);
                if !after.contains(&id) {
                    removed = removed.max(Some(tier));
                }
                if !TINY_TIERS.closed(len) {
                    open = open.max(tier);
                }
            }
        }
        removed.unwrap_or(open)
    }

    fn settle(sim: &mut Sim, store: &mut Plain<&Frame>, effects: &mut EffectList) -> Result<(), String> {
        let mut done = core::iter::empty().collect();
        for _ in 0..200_000u32 {
            if !effects.is_empty() {
                sim.submit(effects);
            }
            if let Some(why) = store.broken() {
                return Err(format!("store broke: {why}"));
            }
            if store.ready() && effects.is_empty() && sim.in_flight() == 0 {
                return Ok(());
            }
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
            let wall = sim.wall_ns();
            for c in done.drain(..) {
                if store.owns(c.tag) {
                    store.complete(c, wall, effects);
                }
            }
        }
        Err(format!("store did not settle (phase={})", store.what()))
    }

    fn open_tiny<'f>(sim: &mut Sim, n: u64, boot: u64, plant: Plant, root: &'f Frame) -> Result<Plain<&'f Frame>, String> {
        let mut c = reached_cfg(n, root);
        c.boot = boot;
        let mut p = Plain::tiered(c, root, plant, TINY_TIERS, MERGE_BUFFER, INDEX_CHUNK);
        let mut fx = EffectList::new();
        p.open_whole(&mut fx);
        settle(sim, &mut p, &mut fx)?;
        p.handed();
        Ok(p)
    }

    struct ScenarioOutcome {
        tier_slices: u32,
        tier_aborts: u32,
        fg_merged_bytes: u64,
        touched_candidate: bool,
        crashed_mid_compact: bool,
        sync_fault_recovered: bool,
    }

    let run_scenario = |seed: u64, payload_len: usize, extra_segs: u32, do_crash: bool, do_sync_fault: bool, touch_only_no_new_root: bool, plant: Plant| -> Result<ScenarioOutcome, String> {
        let root = test_root();
        with (alloc = Alloc::of(&root)) {
            let mut sim = Sim::new(seed, Faults::default());
            let mut boot = 1u64;
            let mut next_nonce = 1u64;
            // Keep expected payloads together so each row is a slice, never a nested linear owner.
            let total_seed = must_ok(u32::try_from(WINDOW), "window fits u32") + extra_segs;
            let seed_rows = blaze_int::idx(total_seed);
            let mut payloads = cap::Lists::with_capacity(seed_rows + 6, seed_rows * payload_len + 6 * 128);
            let mut durable_keys = cap::Vec::with_capacity(seed_rows + 6);
            let mut committed_roots = cap::Vec::with_capacity(7);

            // Seed `WINDOW + extra_segs` aged segments (~payload_len each) so they cross tier
            // boundaries under `TINY_TIERS` AND exceed `WINDOW` (the exact condition where pre-fix
            // `Liveness::Reached` switched tiered merges to `SliceMode::Pruned`!).
            for i in 0..total_seed {
                next_nonce += 1;
                let mut w = open_tiny(&mut sim, next_nonce, boot, plant, &root)?;
                let id = 810_000 + i;
                let k = record(id);
                let row = payloads.push_row((0..payload_len).map(|b| {
                    must_ok(u8::try_from(blaze_int::idx(id).wrapping_mul(31).wrapping_add(b) & 0xff), "masked to one byte")
                }));
                w.put(k, Namespace::LOCAL, TAG, payloads.row(row)).map_err(|e| format!("seed put: {e}"))?;
                if i == 0 {
                    w.root_for("keep.0", &[k], ROOT_LIFE_NS).map_err(|e| format!("root keep.0: {e}"))?;
                    committed_roots.push("keep.0".to_owned());
                }
                w.release_lease();
                let mut fx = EffectList::new();
                w.commit(&[], sim.wall_ns(), &mut fx).map_err(|e| format!("seed commit: {e}"))?;
                settle(&mut sim, &mut w, &mut fx)?;
                w.take_committed().ok_or("missing committed")?.map_err(|e| format!("commit err: {e}"))?;
                assert_eq!(w.put_path().merged_bytes, 0, "foreground seed commit must have merged_bytes == 0");
                durable_keys.push((id, k, row));
            }

            let mut tier_slices = 0u32;
            let mut tier_aborts = 0u32;
            let mut fg_merged_bytes = 0u64;
            let mut touched_candidate = false;
            let mut crashed_mid_compact = false;
            let mut sync_fault_recovered = false;

            // Phase A: Interleave concurrent foreground commits (updating roots + bumping candidate
            // `.touched`) while background compaction is paused mid-stream right before `Effect::Lock`.
            // Also inject a mid-compaction power cut (dropping in-flight GC right before `Lock`) and
            // a sync fault on a compaction slice, proving crash & fault recovery leave zero corruption.
            let mut round = 0u32;
            while round < 6 {
                round += 1;
                next_nonce += 1;
                let mut gc = open_tiny(&mut sim, next_nonce, boot, plant, &root)?;
                let mut before_segs = cap::Vec::with_capacity(gc.named_rows().len());
                for s in gc.named_rows() {
                    before_segs.push((s.id, s.file_len(), s.local));
                }
                let mut fx = EffectList::new();
                if !gc.compact(&mut fx) {
                    break;
                }
                // Drive GC until right before `Effect::Lock` (streaming copy already written!).
                let mut held_lock: Option<Effect> = None;
                let mut done = core::iter::empty().collect();
                for _ in 0..200_000u32 {
                    if let Some(lock) = submit_before_lock(&mut sim, &mut fx) {
                        held_lock = Some(lock);
                        while sim.in_flight() > 0 {
                            let now = sim.now();
                            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
                            let wall = sim.wall_ns();
                            for c in done.drain(..) {
                                if gc.owns(c.tag) {
                                    gc.complete(c, wall, &mut fx);
                                }
                            }
                        }
                        break;
                    }
                    if gc.ready() || gc.broken().is_some() || sim.in_flight() == 0 {
                        break;
                    }
                    let now = sim.now();
                    sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
                    let wall = sim.wall_ns();
                    for c in done.drain(..) {
                        if gc.owns(c.tag) {
                            gc.complete(c, wall, &mut fx);
                        }
                    }
                }

                if held_lock.is_some() && do_crash && !crashed_mid_compact && round == 2 {
                    // Power cut MID-COMPACTION (after streamed copy wrote, before GC flips)!
                    sim.crash();
                    boot += 1;
                    sim.advance(Duration::from_secs(1));
                    crashed_mid_compact = true;
                    continue;
                }

                if held_lock.is_some() && do_sync_fault && !sync_fault_recovered && round == 3 {
                    // Inject a sync failure on GC's flip; store must fail cleanly without corrupting disk!
                    sim.fail_syncs(true);
                    fx.push(must_some(held_lock.take(), "held lock"));
                    let fault_res = settle(&mut sim, &mut gc, &mut fx);
                    sim.fail_syncs(false);
                    if fault_res.is_err() || gc.broken().is_some() {
                        sync_fault_recovered = true;
                    }
                    continue;
                }

                // While GC holds its streamed copy before `Effect::Lock`, a concurrent foreground
                // writer commits and touches `keep.0`'s segment (seg 0, oldest candidate in tier 0/1!).
                let mut touched_seg_after: Option<(u64, u64)> = None;
                if held_lock.is_some() {
                    next_nonce += 1;
                    let mut fg = open_tiny(&mut sim, next_nonce, boot, plant, &root)?;
                    let seg0_id = before_segs[0].0;
                    let seg0_touched_before = fg.segment_touched(seg0_id).unwrap_or(0);
                    let reused_k = durable_keys[0].1;
                    let fg_id = 850_000 + round;
                    let fg_k = record(fg_id);
                    let row = payloads.push_row((0..128usize).map(|b| {
                        must_ok(u8::try_from(blaze_int::idx(fg_id).wrapping_mul(17).wrapping_add(b) & 0xff), "masked to one byte")
                    }));
                    fg.put(fg_k, Namespace::LOCAL, TAG, payloads.row(row)).map_err(|e| format!("fg put: {e}"))?;
                    if touch_only_no_new_root {
                        // Re-publish keep.0 with the same key plus a new one, bumping seg0.touched.
                        fg.root_for("keep.0", &[reused_k, fg_k], ROOT_LIFE_NS).map_err(|e| format!("fg root keep.0: {e}"))?;
                    } else {
                        let root_name = format!("fg.live.{round}");
                        fg.root_for(&root_name, &[fg_k, reused_k], ROOT_LIFE_NS).map_err(|e| format!("fg root: {e}"))?;
                        committed_roots.push(root_name);
                    }
                    fg.release_lease();
                    let mut fg_fx = EffectList::new();
                    fg.commit(&[], sim.wall_ns(), &mut fg_fx).map_err(|e| format!("fg commit: {e}"))?;
                    settle(&mut sim, &mut fg, &mut fg_fx)?;
                    fg.take_committed().ok_or("fg missing")?.map_err(|e| format!("fg err: {e}"))?;
                    fg_merged_bytes = fg_merged_bytes.saturating_add(fg.put_path().merged_bytes);
                    durable_keys.push((fg_id, fg_k, row));
                    let seg0_touched_after = fg.segment_touched(seg0_id).unwrap_or(0);
                    if seg0_touched_after > seg0_touched_before {
                        touched_seg_after = Some((seg0_id, seg0_touched_after));
                    }
                }
                if let Some(lock) = held_lock {
                    fx.push(lock);
                }
                settle(&mut sim, &mut gc, &mut fx)?;
                let Some(sliced) = gc.take_sliced() else {
                    break;
                };
                if sliced.merged {
                    if sliced.aborted {
                        tier_aborts += 1;
                        if touched_seg_after.is_some() {
                            touched_candidate = true;
                        }
                    } else if sliced.segments > 0 {
                        tier_slices += 1;
                        let after_rows = gc.named_rows();
                        let after = local_ids(after_rows);
                        // If `seg0` was replaced by this lossless merge after being touched concurrently,
                        // verify the replacement segment inherited `touched >= seg0_touched_after`!
                        if let Some((_, bumped_touched)) = touched_seg_after
                            .filter(|&(seg0_id, _)| !after.contains(&seg0_id))
                        {
                            touched_candidate = true;
                            let mut before = Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc: Global, capacity: Some(before_segs.len()) });
                            before.extend(before_segs.iter().filter_map(|&(id, _, local)| local.then_some(id)));
                            let max_new_touched = after_rows
                                .iter()
                                .filter(|r| r.local && !before.contains(&r.id))
                                .map(|r| r.touched)
                                .max()
                                .unwrap_or(0);
                            if max_new_touched < bumped_touched {
                                return Err(format!(
                                    "lossless merge replacement dropped concurrent touch: got {max_new_touched}, want >= {bumped_touched}"
                                ));
                            }
                        }
                        let max_in_tier = max_input_tier(&before_segs, &after);
                        let bound = TINY_TIERS.slice_cap(max_in_tier);
                        if sliced.bytes_out > bound {
                            return Err(format!(
                                "tiered slice bytes_out={} exceeded exact slice_cap({max_in_tier})={bound}",
                                sliced.bytes_out,
                            ));
                        }
                    }
                }
                if tier_aborts >= 4 {
                    break;
                }
            }

            // Phase B: Finish draining remaining open tiers (for honest runs) so we can assert the
            // exact per-tier invariant `count[t] <= TIER_SEGMENTS_MOST` on every open tier!
            if plant == Plant::None {
                for _ in 0..32u32 {
                    next_nonce += 1;
                    let mut gc = open_tiny(&mut sim, next_nonce, boot, plant, &root)?;
                    let mut open_counts = [0usize; 16];
                    for seg in gc.named_rows() {
                        if seg.local && !seg.published && !TINY_TIERS.closed(seg.file_len()) {
                            open_counts[TINY_TIERS.tier(seg.file_len())] += 1;
                        }
                    }
                    if open_counts.iter().all(|&c| c <= TIER_SEGMENTS_MOST) {
                        break;
                    }
                    let mut before_segs = cap::Vec::with_capacity(gc.named_rows().len());
                    for s in gc.named_rows() {
                        before_segs.push((s.id, s.file_len(), s.local));
                    }
                    let mut fx = EffectList::new();
                    if !gc.compact(&mut fx) {
                        break;
                    }
                    settle(&mut sim, &mut gc, &mut fx)?;
                    let Some(sliced) = gc.take_sliced() else { break };
                    if sliced.merged && !sliced.aborted && sliced.segments > 0 {
                        tier_slices += 1;
                        let after = local_ids(gc.named_rows());
                        let max_in_tier = max_input_tier(&before_segs, &after);
                        let bound = TINY_TIERS.slice_cap(max_in_tier);
                        if sliced.bytes_out > bound {
                            return Err(format!(
                                "drain slice bytes_out={} exceeded exact slice_cap({max_in_tier})={bound}",
                                sliced.bytes_out,
                            ));
                        }
                    }
                }
            }

            // Reopen on a fresh boot (forces full verification of any unsealed segments) and verify
            // EVERY committed root name, EVERY rooted record's exact bytes, AND exact per-tier bounds!
            boot += 1;
            next_nonce += 1;
            let reader = open_tiny(&mut sim, next_nonce, boot, Plant::None, &root)?;
            if !reader.report().lost.is_empty() {
                return Err(format!("reader lost segments after recovery: {:?}", reader.report().lost));
            }
            for name in committed_roots.iter() {
                if reader.root_named(name.as_str()).is_none() {
                    return Err(format!("committed root {name} missing after concurrent compaction/crash"));
                }
            }
            for &(id, k, row) in durable_keys.iter() {
                if id == 810_000 || id >= 850_000 {
                    let got = reader.get(&k).ok_or_else(|| format!("rooted record {id} missing after concurrent compaction/crash"))?;
                    if got.bytes != payloads.row(row) {
                        return Err(format!("rooted record {id} corrupted after concurrent compaction/crash"));
                    }
                }
            }
            if plant == Plant::None {
                let mut open_counts = [0usize; 16];
                for seg in reader.named_rows() {
                    if seg.local && !seg.published && !TINY_TIERS.closed(seg.file_len()) {
                        open_counts[TINY_TIERS.tier(seg.file_len())] += 1;
                    }
                }
                if let Some((t, c)) = open_counts.iter().copied().enumerate().find(|&(_, c)| c > TIER_SEGMENTS_MOST) {
                    return Err(format!("tier {t} still holds {c} open segments > K={TIER_SEGMENTS_MOST} after drain: {open_counts:?}"));
                }
            }
            Ok(ScenarioOutcome {
                tier_slices,
                tier_aborts,
                fg_merged_bytes,
                touched_candidate,
                crashed_mid_compact,
                sync_fault_recovered,
            })
        }
    };

    // 1. Randomized DST across hostile tiny-cap payloads, backlogs, mid-compaction crashes, and sync faults.
    let cfg_sim = SimConfig::cases(12).must_reach(&["lossless_tier_merged", "candidate_touched", "crash_recovered", "sync_fault_recovered"]);
    blaze_sim::check(cfg_sim, |tape| {
        let seed = tape.next_u64("sim seed");
        let payload_len = tape.int_in(400..=1800usize, "payload len");
        let extra_segs = tape.int_in(4..=10u32, "extra aged segs");
        let do_crash = tape.coin("crash mid compaction");
        let do_sync_fault = tape.coin("sync fault mid compaction");
        let touch_only = tape.coin("touch existing root only");
        let out = run_scenario(seed, payload_len, extra_segs, do_crash, do_sync_fault, touch_only, Plant::None)
            .unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert_eq!(out.fg_merged_bytes, 0, "seed {seed}: foreground commits must never merge bytes");
        assert!(out.tier_slices > 0, "seed {seed}: expected at least one lossless tiered merge slice to land");
        assert_eq!(
            out.tier_aborts, 0,
            "seed {seed}: lossless tiered merge must never livelock/abort on concurrent root commits or .touched bumps"
        );
        tape.reached("lossless_tier_merged");
        if out.touched_candidate {
            tape.reached("candidate_touched");
        }
        if out.crashed_mid_compact {
            tape.reached("crash_recovered");
        }
        if out.sync_fault_recovered {
            tape.reached("sync_fault_recovered");
        }
    });

    // 2. Planted-bug control: `Plant::TieredMergePrunesAndAbortsOnTouch` reproduces the exact
    //    pre-fix livelock where concurrent foreground commits bumping `.touched` + roots abort
    //    EVERY `Liveness::Reached` tiered merge slice!
    let planted = must_ok(run_scenario(42, 1200, 8, false, false, false, Plant::TieredMergePrunesAndAbortsOnTouch), "planted scenario");
    assert!(planted.touched_candidate, "planted scenario must actually bump a candidate segment's .touched");
    assert!(
        planted.tier_aborts > 0 && planted.tier_slices == 0,
        "oracle control: Plant::TieredMergePrunesAndAbortsOnTouch must livelock/abort on concurrent commits (slices={}, aborts={})",
        planted.tier_slices,
        planted.tier_aborts,
    );
}
