use std::path::Path;

use blaze_core::{FileName, sim::{Faults, Sim}};
use blaze_ids::ContentId;
use blaze_keyed::kind::{Namespace, Tag};
use blaze_mem::{Kept, Tag as MemTag};

use super::{Driven, Lent, Liveness, LockStep, PlainConfig, TAGS, core::TIER_SEGMENTS_MOST, sidecar_tests::assert_persisted_accel};
use crate::{Key, lthash::LtHash};

fn key(n: u32) -> Key {
    Key(ContentId::of("plain frontier test key", &n.to_le_bytes()))
}

fn config(process: u64, boot: u64, alloc: Kept) -> PlainConfig<Kept> {
    let mut writes = Vec::new_in(alloc);
    writes.push(Namespace::LOCAL);
    PlainConfig {
        dir: FileName::new("plain").expect("store directory"),
        tags: process * TAGS,
        cap_bytes: u64::MAX,
        boot,
        nonce: 500 + process,
        durable: false,
        machine: PlainConfig::empty_machine(alloc),
        reads: writes.clone(),
        writes,
        liveness: Liveness::Everything,
        lock_step: LockStep::Backoff,
    }
}

#[test]
fn re_pgm_serves_sealed_sorted_segment_lookups() {
    let alloc = Kept(MemTag::Store);
    let mut store = Driven::with(Sim::new(37, Faults::default()), Path::new("/sim"), config(0, 1, alloc), alloc).expect("open writer");
    for n in 0..128u32 {
        store.put(key(n), Namespace::LOCAL, Tag(1), &n.to_le_bytes()).expect("put record");
    }
    let committed = store.commit_with(&[]).expect("commit records");
    assert_eq!(committed.segments.len(), 1);
    assert!(store.seal_foreground().expect("seal segment"));
    let ribbon = FileName::new("plain/ribbon").expect("ribbon path");
    assert_persisted_accel(&store.driver().contents(&ribbon), 128, false);
    let mut reader = Driven::with(store.into_driver(), Path::new("/sim"), config(1, 2, alloc), alloc).expect("reopen sealed segment");
    assert_eq!(reader.mapped_of_named(), (0, 1));
    for n in 0..128u32 {
        let found = reader.get(&key(n)).expect("read committed key").expect("present");
        assert_eq!(reader.got(found).bytes, &n.to_le_bytes());
        let mut absent = key(n);
        absent.0.0[31] ^= 1;
        assert!(reader.get(&absent).expect("probe matching prefix").is_none());
    }
    let probes = reader.core().sealed_index_probes();
    assert_eq!(probes.re_pgm_hits, 128);
    assert!(probes.ribbon_rejects > 0);
    assert_eq!(probes.cold_rebuilds, 0);
    let lent = Lent::new(reader, alloc);
    let snapshot = lent.snapshot_in(alloc).expect("snapshot sealed segment");
    for n in 0..128u32 {
        let found = snapshot.get_proved(&key(n)).expect("snapshot lookup").expect("present");
        assert_eq!(found.bytes, &n.to_le_bytes());
    }
}

#[test]
fn large_sealed_segment_persists_ptrhash_with_zero_cold_rebuild() {
    let alloc = Kept(MemTag::Store);
    let mut store = Driven::with(Sim::new(37, Faults::default()), Path::new("/sim"), config(0, 1, alloc), alloc).expect("open writer");
    let count = 16_500u32;
    for n in 0..count {
        store.put(key(n), Namespace::LOCAL, Tag(1), &n.to_le_bytes()).expect("put record");
    }
    let committed = store.commit_with(&[]).expect("commit records");
    assert_eq!(committed.segments.len(), 1);
    assert!(store.seal_foreground().expect("seal segment"));
    let ribbon = FileName::new("plain/ribbon").expect("ribbon path");
    assert_persisted_accel(&store.driver().contents(&ribbon), count, true);
    let mut reader = Driven::with(store.into_driver(), Path::new("/sim"), config(1, 2, alloc), alloc).expect("reopen sealed segment");
    assert_eq!(reader.mapped_of_named(), (0, 1));
    let keys = [0, count / 2, count - 1];
    for n in keys {
        let found = reader.get(&key(n)).expect("read committed key").expect("present");
        assert_eq!(reader.got(found).bytes, &n.to_le_bytes());
    }
    for n in count..count + 128 {
        assert!(reader.get(&key(n)).expect("probe missing key").is_none());
    }
    let probes = reader.core().sealed_index_probes();
    assert_eq!(probes.ptrhash_hits, 3);
    assert_eq!(probes.re_pgm_hits, 0);
    assert!(probes.ribbon_rejects > 0);
    assert_eq!(probes.cold_rebuilds, 0);
    let lent = Lent::new(reader, alloc);
    let snapshot = lent.snapshot_in(alloc).expect("snapshot sealed segment");
    for n in keys {
        let found = snapshot.get_proved(&key(n)).expect("snapshot lookup").expect("present");
        assert_eq!(found.bytes, &n.to_le_bytes());
    }
    assert!(snapshot.get(&key(count)).expect("snapshot lookup miss").is_none());
}

#[test]
fn lthash_ribbon_ptrhash_track_and_probe_a_sealed_segment() {
    let alloc = Kept(MemTag::Store);
    let mut store = Driven::with(Sim::new(37, Faults::default()), Path::new("/sim"), config(0, 1, alloc), alloc).expect("open writer");
    let mut expected = LtHash::zero();
    assert_eq!(store.core().segment_set_checksum(), expected.checksum());
    for batch in 0..2u32 {
        for n in batch * 500..(batch + 1) * 500 {
            store.put(key(n), Namespace::LOCAL, Tag(1), &n.to_le_bytes()).expect("put record");
        }
        let committed = store.commit_with(&[]).expect("commit records");
        assert_eq!(committed.segments.len(), 1);
        let (segment, _) = store.core().segment(committed.segments[0]).expect("committed segment");
        expected.add(&segment.digest.0);
        assert_eq!(store.core().segment_set_checksum(), expected.checksum());
    }
    assert!(store.seal_foreground().expect("seal segments"));
    let ribbon = FileName::new("plain/ribbon").expect("ribbon path");
    assert_persisted_accel(&store.driver().contents(&ribbon), 500, true);
    let mut store = Driven::with(store.into_driver(), Path::new("/sim"), config(1, 2, alloc), alloc).expect("reopen sealed segments");
    assert_eq!(store.mapped_of_named(), (0, 2));
    assert_eq!(store.core().segment_set_checksum(), expected.checksum());
    for n in 0..1000u32 {
        let found = store.get(&key(n)).expect("read committed key").expect("present");
        assert_eq!(store.got(found).bytes, &n.to_le_bytes());
    }
    for n in 1000..5000 {
        assert!(store.get(&key(n)).expect("probe missing key").is_none());
    }
    let probes = store.core().sealed_index_probes();
    println!("Sealed lookup: {} Ribbon rejects, {} PtrHash hits", probes.ribbon_rejects, probes.ptrhash_hits);
    assert_eq!(probes.ptrhash_hits, 1000);
    assert!(probes.ribbon_rejects > 0);
    assert_eq!(probes.cold_rebuilds, 0);

    store.disable_auto_merge();
    for batch in 0..blaze_int::Cast::<usize, u32>::narrow_or_stop(TIER_SEGMENTS_MOST) {
        let n = 5000 + batch;
        store.put(key(n), Namespace::LOCAL, Tag(1), &n.to_le_bytes()).expect("put another segment");
        store.commit_with(&[]).expect("commit another segment");
    }
    let before = store.core().segments();
    store.release_lease();
    let slices = store.compact_foreground(4).expect("compact segments");
    assert!(slices.iter().any(|slice| slice.merged));
    let after = store.core().segments();
    assert!(after.len() < before.len());
    let mut recomputed = LtHash::zero();
    for &(id, _) in &after {
        let (segment, _) = store.core().segment(id).expect("retained segment");
        recomputed.add(&segment.digest.0);
    }
    assert_eq!(store.core().segment_set_checksum(), recomputed.checksum());
}
