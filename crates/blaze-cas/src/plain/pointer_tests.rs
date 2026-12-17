//! The keyed pointer ([`ReservedTag::Pointer`], `Lent::point` and `Lent::pointed`) under the
//! simulation. The model: each name maps to the target of the last commit that pointed it.
//!
//! - Every cut of a command's commit (process death alone, and a power cut) is followed by a
//!   reopen, and the oracle is checked there: the names read either all the old values or all
//!   the new ones (one flip), the new ones whenever the commit returned, and never a target the
//!   store does not hold.
//! - Two processes point one name, each from a view older than the other's commit: the later
//!   commit wins, in either order, a value pointed again included (its segment's bytes equal an
//!   older segment's).
//! - Compaction merges between commits and keeps only the newest value.
//!
//! The planted controls: `LentPlant::PointerFirst` makes a pointer durable before its target,
//! and `Plant::PointerOldest` reads a pointer from the oldest row.

use std::{alloc::Global, path::Path, time::Duration};

use blaze_core::{
    Completion, Driver, Effect,
    sim::{Faults, Sim},
    wait::Deadline,
};
use blaze_ids::ContentId;
use blaze_keyed::kind::{Namespace, ReservedTag, Tag};
use blaze_mem::Frame;

use super::{
    arena::Visibility,
    core::{Batch, Plain, PlainConfig, Plant},
    driven::{Cut, Driven},
    lent::{Lent, LentError, LentPlant},
    root_commit_tests::durable_local,
    test_root,
};
use crate::{Key, must_ok, must_some};

/// A process's store, its arena in the run's frame.
type Store<'f> = Lent<Sim, &'f Frame>;

const TAG: Tag = Tag(1);

fn cfg(n: u64, root: &Frame) -> PlainConfig<&Frame> {
    durable_local(n, 700, root)
}

fn name(n: u32) -> Key {
    Key(ContentId::of("plain pointer test name", &n.to_le_bytes()))
}

fn target(n: u32) -> Key {
    Key(ContentId::of("plain pointer test target", &n.to_le_bytes()))
}

fn value(n: u32) -> Vec<u8> {
    (0..24 + blaze_int::idx(n) % 100).map(|i| blaze_int::idx(n).wrapping_mul(29).wrapping_add(i).to_le_bytes()[0]).collect()
}

fn process(sim: Sim, n: u64, lent: LentPlant, core: Plant, root: &Frame) -> Store<'_> {
    Lent::planted(must_ok(Driven::planted(sim, Path::new("/sim"), cfg(n, root), root, core), "the store opens"), root, lent)
}

/// The targets `ns` put and committed by a process of their own.
fn targets(sim: Sim, n: u64, ns: &[u32], root: &Frame) -> Sim {
    let lent = process(sim, n, LentPlant::None, Plant::None, root);
    for &t in ns {
        must_ok(lent.put(&target(t), Namespace::LOCAL, TAG, &value(t)), "a target put");
    }
    must_ok(lent.commit(), "the targets' commit");
    lent.into_store().into_driver()
}

/// What names 0, 1 and 2 point at in a store opened on `sim`.
fn read_names(lent: &Store<'_>) -> Result<[Option<Key>; 3], LentError> {
    Ok([lent.pointed(TAG, &name(0))?, lent.pointed(TAG, &name(1))?, lent.pointed(TAG, &name(2))?])
}

/// The second command's commit cut at every completion, each cut followed by the process's
/// death alone and by a power cut, then a reopen: how many reopens broke the oracle, of how
/// many cuts. Each cut is a run of its own, its processes' arenas in a frame of that run, given
/// back before the next.
fn torn(lent_plant: LentPlant, core: Plant) -> (u32, u32) {
    let old = [Some(target(0)), Some(target(1)), None];
    let new = [Some(target(10)), Some(target(1)), Some(target(11))];
    let (mut bad, mut cuts) = (0, 0);
    for at in 0..256u32 {
        for power in [false, true] {
            let root = test_root();
            let sim = targets(Sim::new(41, Faults::default()), 1, &[0, 1], &root);
            let first = process(sim, 2, LentPlant::None, Plant::None, &root);
            must_ok(first.point(TAG, &name(0), &target(0)), "a point");
            must_ok(first.point(TAG, &name(1), &target(1)), "a point");
            must_ok(first.commit(), "the first command's commit");
            let second = process(first.into_store().into_driver(), 3, lent_plant, core, &root);
            second.cut(Some(Cut::After(at)));
            let command = || -> Result<(), LentError> {
                for t in [10, 11] {
                    second.put(&target(t), Namespace::LOCAL, TAG, &value(t))?;
                }
                second.point(TAG, &name(0), &target(10))?;
                second.point(TAG, &name(1), &target(1))?;
                second.point(TAG, &name(2), &target(11))?;
                second.commit().map(|_| ())
            };
            let reached = must_ok(super::lent::reached_or_cut(command()), "the second command refused by more than the cut");
            let mut sim = second.into_store().into_driver();
            if power {
                sim.crash();
            }
            let after = process(sim, 4, LentPlant::None, core, &root);
            let fine = match read_names(&after) {
                Ok(read) => read == new || (!reached && read == old),
                Err(error) => {
                    eprintln!("pointer: a reopen after a cut at {at} (power {power}) refused a read: {error}");
                    bstd::error::ignored(error, super::TestIgnore::CountedBroken);
                    false
                }
            };
            if !fine {
                bad += 1;
            }
            cuts += 1;
            if reached && power {
                // The commit finished before this cut: every later cut is the same run.
                return (bad, cuts);
            }
        }
    }
    (bad, cuts)
}

/// Every cut of a commit of pointers and their targets: a reopen reads the old values or the
/// new, never a target gone; both plants caught. Prints `pointer: N cuts (process death and
/// power cut, through the commit); every reopen read all the old pointers or all the new, never
/// a gone target`, then `pointer, planted PointerFirst: caught (N reopens ...)` and `pointer,
/// planted PointerOldest: caught (N reopens ...)`.
#[test]
fn a_pointer_and_its_target_ride_one_flip_through_every_cut() {
    let (bad, cuts) = torn(LentPlant::None, Plant::None);
    assert_eq!(bad, 0, "a reopen read a mix, a gone target, or the old value after the commit returned");
    assert!(cuts > 4, "the commit was cut at too few points ({cuts}) to cover the flip");
    println!("pointer: {cuts} cuts (process death and power cut, through the commit); every reopen read all the old pointers or all the new, never a gone target");
    let (bad, _) = torn(LentPlant::PointerFirst, Plant::None);
    assert!(bad > 0, "the planted pointer made durable before its target went unseen");
    println!("pointer, planted PointerFirst: caught ({bad} reopens read a gone target)");
    let (bad, _) = torn(LentPlant::None, Plant::PointerOldest);
    assert!(bad > 0, "the planted read of the oldest row went unseen");
    println!("pointer, planted PointerOldest: caught ({bad} reopens read an older value)");
}

/// A process at the core: the store's state machine and the effects it asks.
struct Proc<'r> {
    store: Plain<&'r Frame>,
    effects: Vec<Effect>,
}

impl<'r> Proc<'r> {
    fn open(sim: &mut Sim, n: u64, root: &'r Frame) -> Proc<'r> {
        let mut it = [Proc { store: Plain::new(cfg(n, root), root), effects: Vec::new_in(Global) }];
        it[0].store.open_whole(&mut it[0].effects);
        settle(sim, &mut it);
        let [mut it] = it;
        assert!(it.store.broken().is_none(), "the open broke");
        it.store.handed();
        it
    }

    /// `name(0)` pointed at `target(t)` from this process's view, committed and settled.
    fn point(&mut self, sim: &mut Sim, t: u32) {
        let mut batch = Batch::new(Namespace::LOCAL);
        must_ok(batch.put(name(0), ReservedTag::Pointer.tag(), &target(t).0.0), "a pointer laid");
        must_ok(self.store.commit(&[&batch], sim.wall_ns(), &mut self.effects), "a commit asked");
        settle(sim, core::slice::from_mut(self));
        assert!(matches!(self.store.take_committed(), Some(Ok(_))), "the commit of name 0 to target {t}");
    }
}

/// Runs until nothing is in flight; bounded.
fn settle(sim: &mut Sim, procs: &mut [Proc<'_>]) {
    let mut done: Vec<Completion> = Vec::new_in(Global);
    for _ in 0..1_000_000 {
        for p in procs.iter_mut() {
            sim.submit(&mut p.effects);
        }
        if sim.in_flight() == 0 {
            return;
        }
        sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(1)));
        let wall = sim.wall_ns();
        for completion in done.drain(..) {
            let p = must_some(procs.iter_mut().find(|it| it.store.owns(completion.tag)), "a store asked for it");
            p.store.complete(completion, wall, &mut p.effects);
        }
    }
    panic!("the simulation did not settle in a million polls");
}

/// What `name(0)` points at, read by a new process `n`.
fn pointed_now(sim: Sim, n: u64, root: &Frame) -> (Sim, Option<Key>) {
    let lent = process(sim, n, LentPlant::None, Plant::None, root);
    let got = must_ok(lent.pointed(TAG, &name(0)), "a pointer read");
    (lent.into_store().into_driver(), got)
}

/// Two processes, both open before either commits, point one name in turn: the later commit
/// wins each time, whichever process makes it, and a value one process pointed before and
/// points again over the other's stands. Prints `pointer: two processes, each from a view older
/// than the other's commit: the later commit won 4 times, a value pointed again included`.
#[test]
fn of_two_processes_the_later_commit_wins() {
    let root = test_root();
    let mut sim = targets(Sim::new(43, Faults::default()), 1, &[0, 1, 2, 3], &root);
    let mut a = Proc::open(&mut sim, 2, &root);
    let mut b = Proc::open(&mut sim, 3, &root);
    let mut won = 0;
    for (n, (writer, t)) in [(0u8, 0u32), (1, 1), (0, 0), (1, 2)].into_iter().enumerate() {
        let p = if writer == 0 { &mut a } else { &mut b };
        p.point(&mut sim, t);
        let (back, got) = pointed_now(sim, 10 + must_ok(u64::try_from(n), "reader number fits u64"), &root);
        sim = back;
        assert_eq!(got, Some(target(t)), "commit {n}, by process {writer}, to target {t}: not the newest value");
        won += 1;
    }
    println!("pointer: two processes, each from a view older than the other's commit: the later commit won {won} times, a value pointed again included");
}

#[test]
fn snapshots_keep_their_uncommitted_pointer_targets_across_a_repoint() {
    let root = test_root();
    let sim = Sim::new(45, Faults::default());
    let driven = must_ok(Driven::planted(sim, Path::new("/sim"), cfg(1, &root), &root, Plant::None), "the store opens");
    let lent = Lent::with_visibility(driven, &root, Visibility::InArena { shared: blaze_mem::Kept(blaze_mem::Tag::Store) });
    let pointer = name(0);
    for n in [0, 1] {
        must_ok(lent.put(&target(n), Namespace::LOCAL, TAG, &value(n)), "a target put");
    }

    must_ok(lent.point(TAG, &pointer, &target(0)), "the original point");
    let before = must_ok(lent.snapshot_in(&root), "a snapshot before the repoint");
    must_ok(lent.point(TAG, &pointer, &target(1)), "the repoint");
    let after = must_ok(lent.snapshot_in(&root), "a snapshot after the repoint");
    for (snapshot, n) in [(&before, 0), (&after, 1)] {
        let (key, record) = must_some(must_ok(snapshot.get_pointed(TAG, &pointer), "a readable pointer"), "the target is present");
        assert_eq!(key, target(n));
        assert_eq!(record.bytes, value(n).as_slice());
    }

    must_ok(lent.commit(), "commit the targets and the latest pointer");
    let committed = must_ok(lent.snapshot_in(&root), "a snapshot after the commit");
    let (key, record) = must_some(must_ok(committed.get_pointed(TAG, &pointer), "a committed pointer"), "the committed target");
    assert_eq!(key, target(1));
    assert_eq!(record.bytes, value(1).as_slice());
}

/// One name pointed in 48 commits, each a segment of its own, its 20 targets in turn (more
/// distinct tiny segments than tier 0's `K`, so merges run; from the 21st commit on a segment's
/// bytes repeat an older one's), compaction after every eighth: the newest value is read after
/// each, and after a reopen. Prints `pointer: N merges between 48 commits kept the newest value
/// of the name`.
#[test]
fn compaction_between_commits_keeps_the_newest_value() {
    let all: [u32; 20] = core::array::from_fn(|i| must_ok(u32::try_from(i), "target index fits u32"));
    let root = test_root();
    let sim = targets(Sim::new(47, Faults::default()), 1, &all, &root);
    let lent = process(sim, 2, LentPlant::None, Plant::None, &root);
    let mut merges = 0;
    let mut last = 0;
    let mut first = None;
    for round in 0..48u32 {
        last = round % 20;
        must_ok(lent.point(TAG, &name(0), &target(last)), "a point");
        must_ok(lent.commit(), "a commit");
        let current = must_ok(lent.snapshot_in(&root), "a code snapshot");
        let (key, record) = must_some(must_ok(current.get_pointed(TAG, &name(0)), "a snapshot pointer"), "held target");
        assert_eq!(key, target(last));
        assert_eq!(record.bytes, value(last).as_slice());
        match current.get_pointed(ReservedTag::Code.tag(), &name(0)) {
            Err(super::SnapshotError::Lent { why: LentError::TargetTag { .. }, .. }) => {}
            other => panic!("expected a target tag error, got {other:?}"),
        }
        if round == 0 {
            first = Some(current);
        }
        if round % 8 == 7 {
            let slices = must_ok(lent.compact(8), "compaction");
            merges += slices.iter().filter(|it| it.segments > 0 && !it.aborted).count();
            assert_eq!(must_ok(lent.pointed(TAG, &name(0)), "a pointer read"), Some(target(last)), "after the compaction of round {round}");
            let latest = must_ok(lent.snapshot_in(&root), "a snapshot after compaction");
            let initial = must_some(first.as_ref(), "the first snapshot was retained");
            let (old_key, old) = must_some(must_ok(initial.get_pointed(TAG, &name(0)), "an old pointer"), "old target");
            let (new_key, new) = must_some(must_ok(latest.get_pointed(TAG, &name(0)), "a new pointer"), "new target");
            assert_eq!(old_key, target(0));
            assert_eq!(new_key, target(last));
            assert_eq!(old.bytes, value(0).as_slice());
            assert_eq!(new.bytes, value(last).as_slice());
        }
    }
    assert!(merges > 0, "no compaction merged: the test did not cover a merge");
    let (_, got) = pointed_now(lent.into_store().into_driver(), 3, &root);
    assert_eq!(got, Some(target(last)), "after a reopen");
    println!("pointer: {merges} merges between 48 commits kept the newest value of the name");
}
