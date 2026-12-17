//! A root rides the same flip as the records it names (main's ruling on the command's `last`
//! answer, 2026-11-16): the command's root update and its new records are committed by ONE flip
//! after the answer is printed, so no generation names a root whose records are absent. Proven
//! on the simulation through `Lent` with a cut at every completion of the commit: from before
//! its first effect (a cut between the answer and the flip) through the flip itself, each
//! followed by the process's death alone and by a power cut. Oracle: after recovery, every key
//! the root `last` names reads back with its own value (rule 8: the model `value(n)`). The
//! planted control (`LentPlant::RootFirst`) flips the root in a commit of its own before the
//! records'.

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
    core::{PlainConfig, TAGS},
    driven::{Cut, Driven},
    lent::{Lent, LentPlant},
    test_root,
};
use crate::{Key, must_ok, must_some};

/// A process's store, its arena in the run's frame.
type Store<'f> = Lent<Sim, &'f Frame>;

const TAG: Tag = Tag(1);
const ROOT: &str = "last";

pub(super) fn durable_local(n: u64, nonce_base: u64, root: &Frame) -> PlainConfig<&Frame> {
    let mut writes = Vec::new_in(root);
    writes.push(Namespace::LOCAL);
    let mut reads = Vec::new_in(root);
    reads.push(Namespace::LOCAL);
    PlainConfig {
        dir: must_some(FileName::new("plain"), "a name"),
        tags: n * TAGS,
        cap_bytes: u64::MAX,
        boot: 1,
        nonce: nonce_base + n,
        // A power cut is part of the claim, so the commit syncs: with `durable: false` (the edit
        // path's cache setting) a power cut may tear a segment the manifest names, which the
        // read path reports as `Changed`; that is the cache's promise, not this one's.
        durable: true,
        machine: PlainConfig::empty_machine(root),
        writes,
        reads,
        liveness: super::Liveness::Everything,
        lock_step: crate::plain::LockStep::Backoff,
    }
}

fn key(n: u32) -> Key {
    Key(ContentId::of("plain root commit test key", &n.to_le_bytes()))
}

fn value(n: u32) -> Vec<u8> {
    (0..20 + blaze_int::idx(n) % 200).map(|i| blaze_int::idx(n).wrapping_mul(13).wrapping_add(i).to_le_bytes()[0]).collect()
}

/// The model: the value of the key `k` names, when `k` is one of the test's.
fn model(k: &Key) -> Option<Vec<u8>> {
    (0..200u32).find(|n| key(*n) == *k).map(value)
}

fn process(sim: Sim, n: u64, plant: LentPlant, root: &Frame) -> Store<'_> {
    Lent::planted(must_ok(Driven::with(sim, Path::new("/sim"), durable_local(n, 900, root), root), "the store opens"), root, plant)
}

/// One command: the records of `range` put, the root `last` set to name them, one commit.
fn command(lent: &Store<'_>, range: core::ops::Range<u32>) -> Result<(), super::lent::LentError> {
    with alloc = Alloc::of(*lent.alloc()) {
        let mut keys = cap::Vec::new();
        for n in range {
            lent.put(&key(n), Namespace::LOCAL, TAG, &value(n))?;
            keys.push(key(n));
        }
        lent.root(ROOT, &keys)?;
        lent.commit().map(|_| ())
    }
}

#[test]
fn a_matching_crc_cannot_hide_different_bytes() {
    let root = test_root();
    let mut store = must_ok(Driven::with(Sim::new(41, Faults::default()), Path::new("/sim"), durable_local(1, 900, &root), &root), "open");
    let k = key(0);
    // The reflected CRC-32C generator, including its low bit.
    let first = [0u8; 5];
    let second = [0xf1, 0x76, 0xec, 0x05, 0x01];
    assert_eq!(super::record_crc(&k.0, TAG, &first), super::record_crc(&k.0, TAG, &second));
    must_ok(store.put(k, Namespace::LOCAL, TAG, &first), "first");
    assert!(matches!(store.put(k, Namespace::LOCAL, TAG, &second), Err(super::PutError::Mismatch(_))));
    let mut batch = super::Batch::new(Namespace::LOCAL);
    must_ok(batch.put(k, TAG, &second), "second");
    assert!(matches!(store.commit_with(&[&batch]), Err(blaze_keyed::store::StoreError::TwoValues(_))));
    must_ok(store.commit_with(&[]), "commit first");
    assert!(matches!(store.commit_with(&[&batch]), Err(blaze_keyed::store::StoreError::TwoValues(_))));
}

#[test]
fn rejecting_a_beside_batch_does_not_leave_its_first_value_held() {
    let root = test_root();
    let mut store = must_ok(Driven::with(Sim::new(43, Faults::default()), Path::new("/sim"), durable_local(1, 900, &root), &root), "open");
    let owner = super::beside_key(key(0));
    let tag = blaze_keyed::kind::ReservedTag::Index.tag();
    let first = key(1).0.0;
    let second = key(2).0.0;
    let items = [
        (owner, first.as_slice(), super::record_crc(&owner.0, tag, &first)),
        (owner, second.as_slice(), super::record_crc(&owner.0, tag, &second)),
    ];
    assert!(matches!(store.index_beside_presorted_batch_par(&items, &super::Serial), Err(blaze_keyed::store::StoreError::TwoValues(_))));
    assert!(must_ok(store.get(&owner), "lookup").is_none());
}

#[test]
fn an_unset_separates_two_unions_in_the_same_commit() {
    use super::{IndexedRootUnion, ROOT_LIFE_NS};

    let root = test_root();
    let mut store = must_ok(Driven::with(Sim::new(42, Faults::default()), Path::new("/sim"), durable_local(1, 900, &root), &root), "open");
    must_ok(store.put(key(1), Namespace::LOCAL, TAG, &value(1)), "leaf");
    let first = must_ok(store.index(&[]), "first index");
    let second = must_ok(store.index(&[key(1)]), "second index");
    must_ok(store.core_mut().root_through_union(ROOT, IndexedRootUnion {
        indexes: &[first], added: &[first], expected_base: None,
    }, ROOT_LIFE_NS), "first union");
    store.unroot(ROOT);
    let new = must_ok(store.core_mut().root_through_union(ROOT, IndexedRootUnion {
        indexes: &[], added: &[second], expected_base: None,
    }, ROOT_LIFE_NS), "new union");
    must_ok(store.commit_with(&[]), "commit");
    assert_eq!(store.core().root_named(ROOT), Some(new));
    let found = must_some(must_ok(store.get(&new), "lookup"), "union record");
    assert_eq!(store.got(found).bytes, second.0.0.as_slice());
}

#[test]
fn one_edit_commits_only_the_new_leaf_index_and_root() {
    use super::core::ROOT_LIFE_NS;

    for width in [8u32, 128] {
        let root = test_root();
        let mut cfg = durable_local(1, 900, &root);
        cfg.liveness = super::Liveness::Reached;
        let mut store = must_ok(Driven::with(Sim::new(32, Faults::default()), Path::new("/sim"), cfg, &root), "open");
        let mut indexes = [key(0); 17];
        for (slot, index) in indexes.iter_mut().enumerate() {
            let start = must_ok(u32::try_from(slot), "slot") * width;
            let count = if slot == 0 { 1 } else { width };
            with alloc = Alloc::of(&root) {
                let mut keys = cap::Vec::with_capacity(blaze_int::idx(count));
                for n in start..start + count {
                    must_ok(store.put(key(n), Namespace::LOCAL, TAG, &value(n)), "put leaf");
                    keys.push(key(n));
                }
                *index = must_ok(store.index(&keys), "index");
            }
        }
        let standing = must_ok(store.root_through("shared", &indexes[1..], ROOT_LIFE_NS), "shared root");
        let original = must_ok(store.root_through(ROOT, &indexes, ROOT_LIFE_NS), "root");
        store.release_lease();
        let base = must_ok(store.commit_with(&[]), "initial commit");

        assert_eq!(store.rely_root("shared", ROOT_LIFE_NS), super::Renewed::Fresh(standing));
        assert_eq!(store.rely_root(ROOT, ROOT_LIFE_NS), super::Renewed::Fresh(original));
        let noop = must_ok(store.commit_with(&[]), "unchanged");
        assert!(noop.segments.is_empty());
        assert_eq!(noop.generation, base.generation);

        let new = key(10_000);
        must_ok(store.put(new, Namespace::LOCAL, TAG, &value(10_000)), "new leaf");
        indexes[0] = must_ok(store.index(&[new]), "replacement");
        let edited = must_ok(store.root_through(ROOT, &indexes, ROOT_LIFE_NS), "edited root");
        let before = store.core().checks().reads;
        let commit = must_ok(store.commit_with(&[]), "one edit");
        assert_eq!(store.core().checks().reads, before, "commit reread immutable indexes");
        assert_eq!(commit.segments.len(), 1);
        assert_eq!(must_some(store.core().segment(commit.segments[0]), "edited segment").0.count, 3);

        let mut sim = store.into_driver();
        sim.crash();
        let mut next = durable_local(2, 900, &root);
        next.liveness = super::Liveness::Reached;
        next.boot = 2;
        let mut reader = must_ok(Driven::with(sim, Path::new("/sim"), next, &root), "reopen");
        assert_eq!(reader.core().root_named("shared"), Some(standing));
        assert_eq!(reader.core().root_named(ROOT), Some(edited));
        assert_ne!(edited, original);
        for n in [width, 10_000] {
            let found = must_some(must_ok(reader.get(&key(n)), "lookup"), "reachable leaf");
            assert_eq!(reader.got(found).bytes, value(n).as_slice());
        }
    }
}

#[test]
fn reused_store_keeps_fresh_dependencies_without_owing_a_flip() {
    let root = test_root();
    let store = process(Sim::new(31, Faults::default()), 1, LentPlant::None, &root);
    must_ok(command(&store, 0..1), "publish the initial root");
    assert!(!store.needs_commit());
    assert!(matches!(store.renew_root(ROOT, super::format::NEVER), super::Renewed::Fresh(_)));
    assert!(store.has_pending_roots());
    assert!(!store.needs_commit());

    let generation = store.generation();
    assert_eq!(must_ok(store.commit(), "empty commit").generation, generation);
    let mut driven = store.into_store();
    let mut duplicate = super::Batch::new(Namespace::LOCAL);
    must_ok(duplicate.put(key(0), TAG, &value(0)), "repeat an existing record");
    assert_eq!(must_ok(driven.commit_with(&[&duplicate]), "deduplicated commit").generation, generation);
    let store = Lent::new(driven, &root);
    assert!(store.has_pending_roots(), "the dependency must survive until a real flip");
    assert!(!store.needs_commit());
    must_ok(store.root("another", &[key(0)]), "new root over existing records");
    assert!(store.needs_commit());
    must_ok(store.commit(), "publish with the retained dependency");
    assert!(!store.has_pending_roots());
    assert!(!store.needs_commit());

    assert!(matches!(store.rely_root(ROOT, super::format::NEVER), super::Renewed::Fresh(_)));
    must_ok(store.put(&key(1), Namespace::LOCAL, TAG, &value(1)), "new payload");
    assert!(store.needs_commit());
    must_ok(store.stage_payloads_par(&super::Serial), "stage payload");
    assert!(store.has_pending_roots());
    assert!(store.needs_commit(), "the staged segment still needs publication");
    must_ok(store.commit(), "publish staged payload with the retained dependency");
    assert!(!store.has_pending_roots());
    assert!(!store.needs_commit());
}

/// The keys the root `last` names in the store `lent` opened, each read back: the keys whose
/// bytes are absent, refused by the read path, or not their model's. `None`: no root `last`.
fn unreadable(lent: &Store<'_>) -> Option<Vec<Key>> {
    let (_, at) = lent.roots().into_iter().find(|(name, _)| name == ROOT)?;
    let read = |k: &Key| match lent.get(k) {
        Ok(found) => Ok(found.map(|lend| lend.bytes.to_vec())),
        Err(error) => {
            eprintln!("root commit: the get of a key the root names was refused: {error:?}");
            bstd::error::ignored(error, super::TestIgnore::CountedBroken);
            Err(())
        }
    };
    let Ok(Some(named)) = read(&at) else { return Some(vec![at]) };
    Some(
        named
            .chunks_exact(32)
            .map(|k| Key(ContentId(must_ok(k.try_into(), "32 bytes"))))
            .filter(|k| read(k).map_or(true, |bytes| bytes != model(k)))
            .collect(),
    )
}

/// Every cut point of the second command's commit, each with and without a power cut after
/// it: how many recoveries left the root naming a record that does not read back. Each cut is a
/// run of its own, its processes' arenas in a frame of that run, given back before the next.
fn broken(plant: LentPlant) -> (u32, u32) {
    let (mut broken, mut cuts) = (0, 0);
    for at in 0..256u32 {
        for power in [false, true] {
            let root = test_root();
            let first = process(Sim::new(31, Faults::default()), 1, LentPlant::None, &root);
            must_ok(command(&first, 0..10), "the first command");
            let second = process(first.into_store().into_driver(), 2, plant, &root);
            second.cut(Some(Cut::After(at)));
            let reached = must_ok(super::lent::reached_or_cut(command(&second, 100..140)), "the second command refused by more than the cut");
            let mut sim = second.into_store().into_driver();
            if power {
                sim.crash();
            }
            let after = process(sim, 3, LentPlant::None, &root);
            if unreadable(&after).is_some_and(|keys| !keys.is_empty()) {
                broken += 1;
            }
            cuts += 1;
            if reached && power {
                // The commit finished before this cut: every later count is the same run.
                return (broken, cuts);
            }
        }
    }
    (broken, cuts)
}

#[test]
fn a_root_and_its_records_ride_one_flip_through_every_cut() {
    let (bad, cuts) = broken(LentPlant::None);
    assert_eq!(bad, 0, "a recovery left the root naming a record that does not read back");
    assert!(cuts > 4, "the commit was cut at too few points ({cuts}) to cover the flip");
    println!("root commit: {cuts} cuts (process death and power cut, the answer to the flip and inside it); the root named only records that read back");
    let (bad, _) = broken(LentPlant::RootFirst);
    assert!(bad > 0, "the planted root flipped first went unseen");
    println!("root commit, planted RootFirst: caught ({bad} recoveries named absent records)");
}
