//! Durable extent publication, manifest replay and physical reclamation on the same Sim disk.

use core::time::Duration;
use std::path::Path;

use blaze_core::{FileName, sim::{Faults, Sim}};
use blaze_ids::ContentId;
use blaze_keyed::store::StoreError;
use blaze_mem::Frame;

use super::{NS, PAGE, PRIVATE_SYNC, seal_segment_in_place, segment_len, spec};
use super::super::{
    Driven, GRACE_NS, HeadInspection, Lent, Liveness, ManifestReader, Tag, driven::Cut,
    extent::{ExtentError, ExtentFamily}, format, inspect_head, root_commit_tests::durable_local,
    test_root,
};
use crate::Key;

type Store<'f> = Driven<Sim, &'f Frame>;

fn open(sim: Sim, process: u64, boot: u64, root: &Frame) -> Store<'_> {
    let mut cfg = durable_local(process, 500, root);
    cfg.boot = boot;
    cfg.liveness = Liveness::Reached;
    Driven::with(sim, Path::new("/sim"), cfg, root).expect("open durable extent store")
}

fn put(store: &mut Store<'_>, bytes: &[u8]) -> Key {
    let record = spec(ExtentFamily::ApiShard, bytes);
    let admitted = store.admit_extent(NS, record, bytes).expect("admit extent");
    assert_eq!(admitted.key(), record.key().unwrap());
    admitted.key()
}

fn check(store: &mut Store<'_>, key: Key, bytes: &[u8]) {
    let lend = store.get_extent(key).expect("look up extent").expect("committed extent");
    assert_eq!(lend.bytes, bytes);
    assert_eq!(lend.spec.key().unwrap(), key);
    assert!(lend.verify_bytes());
}

fn log_file(id: u64) -> FileName {
    FileName::new(&format!("plain/manifests-{id:016x}")).unwrap()
}

fn inspect(sim: &Sim) -> HeadInspection {
    struct Logs<'a>(&'a Sim, Vec<u8>);
    impl ManifestReader for Logs<'_> {
        fn read(&mut self, log: u64, at: u64, len: usize) -> Option<&[u8]> {
            self.1 = self.0.contents(&log_file(log));
            let start = usize::try_from(at).expect("the simulated log fits in memory");
            let tail = self.1.get(start..).unwrap_or_default();
            Some(&tail[..len.min(tail.len())])
        }
    }
    let head = sim.contents(&FileName::new("plain/head").unwrap());
    inspect_head(&head, &mut Logs(sim, Vec::new())).expect("at least the first generation survives")
}

#[test]
fn every_extent_publish_cut_recovers_exactly_the_head() {
    publish_cuts(b"complete", false);
    publish_cuts(&vec![0x75; 3 * PAGE + 5], true);
}

fn publish_cuts(payload: &[u8], positional: bool) {
    let next = spec(ExtentFamily::PrivShard, payload);
    let mut canonical = vec![0; segment_len(next).unwrap()];
    canonical[PAGE..PAGE + payload.len()].copy_from_slice(payload);
    let (next_key, desc) = seal_segment_in_place(NS, next, &mut canonical).unwrap();
    let mut before_fill = false;
    let mut before_flip = false;
    let mut after_flip = false;
    for at in 0..256 {
        let root = test_root();
        let mut writer = open(Sim::new(631, Faults::default()), 1, 1, &root);
        let old = put(&mut writer, b"previous");
        let base = writer.core().generation();
        let file = writer.core().segment_file(format::segment_id(&desc.digest));
        writer.cut(Some(Cut::After(at)));
        let mut filled = false;
        let result = if positional {
            writer.admit_extent(NS, next, payload)
        } else {
            writer.write_extent(NS, next, |dest| {
                dest.copy_from_slice(payload);
                filled = true;
                Ok(())
            })
        };
        let completed = match result {
            Ok(proof) => {
                assert_eq!(proof.key(), next_key);
                true
            }
            Err(ExtentError::Store(StoreError::Unfinished { what: "a run the test's power cut stopped" })) => false,
            Err(why) => panic!("unexpected failure at cut {at}: {why:?}"),
        };
        let mut sim = writer.into_driver();
        let installed = sim.exists(&file);
        if installed {
            assert_eq!(sim.contents(&file), canonical, "partial canonical segment at cut {at}");
        }
        sim.crash();
        let head = inspect(&sim).committed.unwrap();
        assert!(head.generation == base || head.generation == base + 1);
        let published = head.generation == base + 1;
        assert_eq!(head.active_segments().count(), if published { 2 } else { 1 });
        let mut reader = open(sim, 2, 2, &root);
        assert_eq!(reader.report().whole, Some(head.generation), "cut {at}");
        check(&mut reader, old, b"previous");
        if published {
            check(&mut reader, next_key, payload);
        } else {
            assert!(reader.get_extent(next_key).unwrap().is_none());
        }
        if completed {
            assert!(published, "a durable return was lost");
            assert!(positional || before_fill, "no cut before the mapping was filled");
            assert!(before_flip && after_flip, "missing cuts across the publication boundary");
            return;
        }
        before_fill |= !filled;
        before_flip |= installed && !published;
        after_flip |= published;
    }
    panic!("publication never completed");
}

#[test]
fn private_pwrite_cuts_and_short_writes_leave_the_previous_head_intact() {
    enum Fault {
        CutAfter(u32),
        Full(u64),
        Sync,
        BadDigest,
    }
    let payload = vec![73; 3 * PAGE + 5];
    let record = spec(ExtentFamily::ApiShard, &payload);
    let key = record.key().unwrap();
    // Even the cut after sync cannot expose a private name.
    for seed in [641, 642, 643] {
        let cuts = (0..=PRIVATE_SYNC).map(Fault::CutAfter);
        let framing = u64::try_from(payload.len() + 1).unwrap();
        for fault in cuts.chain([Fault::Full(1), Fault::Full(framing), Fault::Sync, Fault::BadDigest]) {
            let root = test_root();
            let mut writer = open(Sim::new(seed, Faults::default()), 1, 1, &root);
            let old = put(&mut writer, b"durable");
            let base = writer.core().generation();
            let dir = FileName::new("plain").unwrap();
            let mut input = payload.clone();
            match fault {
                Fault::CutAfter(at) => writer.cut(Some(Cut::After(at))),
                Fault::Full(room) => writer.driver().fill(dir, room),
                Fault::Sync => writer.driver().fail_syncs(dir),
                Fault::BadDigest => input[PAGE] ^= 1,
            }
            let failed = writer.admit_extent(NS, record, &input);
            match fault {
                Fault::CutAfter(_) => assert!(matches!(failed, Err(ExtentError::Store(StoreError::Unfinished { .. })))),
                Fault::Full(_) | Fault::Sync => assert!(matches!(failed, Err(ExtentError::Store(StoreError::Io { .. })))),
                Fault::BadDigest => assert!(matches!(failed, Err(ExtentError::DigestMismatch))),
            }
            assert_eq!(writer.core().generation(), base);
            let mut disk = writer.into_driver();
            disk.crash();
            assert_eq!(inspect(&disk).committed.unwrap().generation, base);
            let mut reader = open(disk, 2, 2, &root);
            check(&mut reader, old, b"durable");
            assert!(reader.get_extent(key).unwrap().is_none());
            assert_eq!(put(&mut reader, &payload), key);
            check(&mut reader, key, &payload);
        }
    }
}

#[test]
fn torn_extent_delta_ignores_the_newer_directory_and_segment() {
    let root = test_root();
    let mut writer = open(Sim::new(632, Faults::default()), 1, 1, &root);
    let old = put(&mut writer, b"checkpoint");
    let generation = writer.core().generation();
    let newer = put(&mut writer, b"delta");
    let mut sim = writer.into_driver();
    sim.crash();
    let head = sim.contents(&FileName::new("plain/head").unwrap());
    let format::HeadRead::Committed(tip, Some(previous), _) = format::read_head(&head) else {
        panic!("expected both durable slots");
    };
    assert_eq!(previous.generation, generation);
    let log = log_file(tip.log);
    let at = usize::try_from(tip.manifest_at).unwrap();
    assert!(sim.contents(&log)[at..].starts_with(&format::DELTA_MAGIC));
    sim.rot(&log, tip.manifest_at, b"!");
    let inspected = inspect(&sim);
    assert!(inspected.recovered);
    assert_eq!(inspected.committed.unwrap().generation, generation);
    let mut reader = open(sim, 2, 2, &root);
    assert_eq!(reader.report().whole, Some(generation));
    check(&mut reader, old, b"checkpoint");
    assert!(reader.get_extent(newer).unwrap().is_none());
}

// Move the disk between idle processes. The parked handle keeps its original generation
// and mappings and submits no IO while another process owns the disk.
fn park(store: &mut Store<'_>) -> Sim {
    core::mem::replace(store.driver(), Sim::new(0, Faults::default()))
}

#[test]
fn a_stale_extent_writer_cannot_replace_a_concurrent_ordinary_value() {
    let root = test_root();
    let mut stale = open(Sim::new(637, Faults::default()), 1, 1, &root);
    let base = put(&mut stale, b"base");
    let spec = spec(ExtentFamily::ApiShard, b"extent");
    let key = spec.key().unwrap();
    let mut winner = open(park(&mut stale), 2, 1, &root);
    winner.put(key, NS, Tag(1), b"ordinary").unwrap();
    winner.commit_with(&[]).unwrap();
    let generation = winner.core().generation();
    *stale.driver() = winner.into_driver();

    let result = stale.admit_extent(NS, spec, b"extent");
    assert!(matches!(result, Err(ExtentError::Store(StoreError::Other {
        what: "a concurrent commit used the extent key for another value",
    }))));
    let mut disk = stale.into_driver();
    assert_eq!(inspect(&disk).committed.unwrap().generation, generation);
    disk.crash();
    let mut reader = open(disk, 3, 2, &root);
    check(&mut reader, base, b"base");
    let found = reader.get(&key).unwrap().expect("the concurrent writer won");
    assert_eq!(reader.got(found).bytes, b"ordinary");
}

#[test]
fn competing_extent_writers_rebase_both_directions() {
    let root = test_root();
    let mut a = open(Sim::new(633, Faults::default()), 1, 1, &root);
    let base = put(&mut a, b"base");
    let mut b = open(park(&mut a), 2, 1, &root);
    let left = put(&mut b, b"left");
    *a.driver() = park(&mut b);
    let right = put(&mut a, b"right");
    *b.driver() = a.into_driver();
    let last = put(&mut b, b"last");
    let mut sim = b.into_driver();
    sim.crash();
    let head = inspect(&sim).committed.unwrap();
    assert_eq!(head.active_segments().count(), 4);
    let mut reader = open(sim, 3, 2, &root);
    assert_eq!(reader.report().whole, Some(head.generation));
    check(&mut reader, base, b"base");
    check(&mut reader, left, b"left");
    check(&mut reader, right, b"right");
    check(&mut reader, last, b"last");
}

#[test]
fn extent_retirement_requires_a_fresh_complete_scan_and_preserves_pinned_maps() {
    let root = test_root();
    let mut writer = open(Sim::new(634, Faults::default()), 1, 1, &root);
    let key = put(&mut writer, b"pinned");
    writer.release_lease();
    writer.commit_with(&[]).expect("release writer");
    let id = writer.core().named_rows()[0].id;
    let file = writer.core().segment_file(id);
    let mut reader = open(writer.into_driver(), 2, 1, &root);
    let since = reader.driver().wall_ns();
    reader.set_session_pinned(true);
    let lent = Lent::new(reader, &root);
    let mut snapshot = lent.snapshot_in(&root).expect("pin the extent mapping");
    let mut reader = lent.into_store();
    let mut gc = open(park(&mut reader), 3, 1, &root);
    gc.release_lease();
    gc.compact_foreground(1).expect("retire unrooted segment");
    assert!(inspect(gc.driver()).committed.unwrap().retired_segments().any(|s| s == id));
    assert!(gc.get_extent(key).unwrap().is_none(), "the old directory resurrected a retired extent");
    gc.driver().advance(Duration::from_nanos(GRACE_NS + 1_000_000));
    for scan in [None, Some(Some(0)), Some(Some(since))] {
        if let Some(opened) = scan {
            let now = gc.driver().wall_ns();
            gc.set_external_reader_since(opened, now);
        }
        gc.compact_foreground(1).expect("sweep with no clearance");
        assert!(gc.driver().exists(&file), "scan {scan:?} permitted an unlink");
    }
    *reader.driver() = gc.into_driver();
    check(&mut reader, key, b"pinned");
    let mut gc = open(reader.into_driver(), 4, 1, &root);
    gc.release_lease();
    // A payload-only flip consumes the scan but cannot unlink. A subsequent full
    // flip would unlink this already-aged file if the permit were reusable.
    let now = gc.driver().wall_ns();
    gc.set_external_reader_since(None, now);
    let before = gc.core().generation();
    put(&mut gc, b"another extent");
    assert_eq!(gc.core().generation(), before + 1);
    assert!(gc.driver().exists(&file));
    gc.put(Key(ContentId([81; 32])), NS, Tag(1), b"ordinary").unwrap();
    gc.commit_with(&[]).expect("full flip without a scan");
    assert_eq!(gc.core().generation(), before + 2);
    assert!(gc.driver().exists(&file), "scan permit reused");
    let now = gc.driver().wall_ns();
    gc.set_external_reader_since(None, now);
    gc.compact_foreground(1).expect("sweep with fresh clearance");
    assert!(!gc.driver().exists(&file), "fresh scan did not reclaim the file");
    assert!(gc.get_extent(key).unwrap().is_none());
    assert_eq!(snapshot.get_extent(key).unwrap().unwrap().bytes, b"pinned");
}

#[test]
fn tier_merge_keeps_extents_separate_and_sweep_restores_the_original_singleton() {
    use blaze_keyed::store::SegmentProof;

    let root = test_root();
    let mut writer = open(Sim::new(635, Faults::default()), 1, 1, &root);
    // Interleave ordinary records with singletons that need different amounts
    // of padding when coalesced. The writer's lease keeps both streams live.
    let sizes = [1, 127, 128, 129, PAGE + 1];
    let mut keys = Vec::new_in(&root);
    for (n, size) in (1u8..).zip(sizes) {
        writer.put(Key(ContentId([n; 32])), NS, Tag(1), &[n]).unwrap();
        writer.commit_with(&[]).unwrap();
        keys.push(put(&mut writer, &vec![n; size]));
    }
    writer.map_all_for_maintenance().unwrap();
    let original = writer.get_extent(keys[0]).unwrap().unwrap().proof.segment();
    for _ in 0..2 {
        let slices = writer.compact_foreground(1).expect("merge one stream");
        assert!(slices[0].merged && !slices[0].aborted);
    }
    assert_eq!(writer.core().named_rows().len(), 2);
    assert!(writer.scrub().unwrap().is_empty());
    let merged = writer.get_extent(keys[0]).unwrap().unwrap().proof.segment();
    assert_ne!(merged, original);
    for (n, (&key, size)) in (1u8..).zip(keys.iter().zip(sizes)) {
        let lend = writer.get_extent(key).unwrap().expect("merged extent");
        assert_eq!(lend.proof.segment(), merged);
        assert_eq!(lend.file_offset % 16_384, 0);
        assert_eq!(lend.bytes, vec![n; size].as_slice());
        let found = writer.get(&Key(ContentId([n; 32]))).unwrap().expect("ordinary record");
        assert_eq!(writer.got(found).bytes, &[n]);
    }
    writer.root("survivor", &keys[..1]).unwrap();
    writer.release_lease();
    writer.commit_with(&[]).unwrap();
    for _ in 0..3 {
        writer.compact_foreground(1).expect("sweep sparse streams");
    }
    let mut sim = writer.into_driver();
    sim.crash();
    let mut reader = open(sim, 2, 2, &root);
    assert!(reader.scrub().unwrap().is_empty());
    let kept = reader.get_extent(keys[0]).unwrap().expect("rooted singleton");
    assert_eq!(kept.bytes, &[1]);
    assert_eq!(kept.proof.segment(), original);
    for &dead in &keys[1..] {
        assert!(reader.get_extent(dead).unwrap().is_none());
    }
}

#[test]
fn stale_writer_carries_a_swept_extent_apart_from_ordinary_records() {
    let root = test_root();
    let mut seed = open(Sim::new(636, Faults::default()), 1, 1, &root);
    let key = put(&mut seed, b"carry");
    seed.release_lease();
    seed.commit_with(&[]).unwrap();

    let mut writer = open(seed.into_driver(), 2, 1, &root);
    writer.map_all_for_maintenance().unwrap();
    check(&mut writer, key, b"carry");
    let ordinary = Key(ContentId([71; 32]));
    writer.put(ordinary, NS, Tag(1), b"ordinary").unwrap();
    writer.root("both", &[ordinary, key]).unwrap();

    let mut gc = open(park(&mut writer), 3, 1, &root);
    gc.compact_foreground(1).unwrap();
    assert!(gc.get_extent(key).unwrap().is_none());

    *writer.driver() = gc.into_driver();
    writer.release_lease();
    writer.commit_with(&[]).unwrap();
    assert!(writer.core().carried() > 0);
    let mut disk = writer.into_driver();
    disk.crash();
    let mut fresh = open(disk, 4, 2, &root);
    check(&mut fresh, key, b"carry");
    let extent = fresh.get(&key).unwrap().unwrap();
    let record = fresh.get(&ordinary).unwrap().unwrap();
    let place = fresh.core().placed(extent).unwrap();
    assert_eq!(place.at, 128);
    assert_ne!(place.segment, fresh.core().placed(record).unwrap().segment);
    assert_eq!(fresh.got(record).bytes, b"ordinary");
    assert!(fresh.scrub().unwrap().is_empty());
}
