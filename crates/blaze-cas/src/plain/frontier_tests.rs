use std::path::Path;

use blaze_core::{FileName, sim::{Faults, Sim}};
use blaze_ids::ContentId;
use blaze_keyed::kind::{Namespace, Tag};
use blaze_mem::{Kept, Tag as MemTag};

use super::{Driven, Lent, Liveness, LockStep, PlainConfig, TAGS, core::TIER_SEGMENTS_MOST, sidecar_tests::assert_persisted_accel};
use crate::{Key, lthash::LtHash, must_ok, must_some};

fn key(n: u32) -> Key {
    Key(ContentId::of("plain frontier test key", &n.to_le_bytes()))
}

fn config(process: u64, boot: u64, alloc: Kept) -> PlainConfig<Kept> {
    let mut writes = Vec::new_in(alloc);
    writes.push(Namespace::LOCAL);
    PlainConfig {
        dir: must_some(FileName::new("plain"), "store directory"),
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
    let mut store = must_ok(Driven::with(Sim::new(37, Faults::default()), Path::new("/sim"), config(0, 1, alloc), alloc), "open writer");
    for n in 0..128u32 {
        must_ok(store.put(key(n), Namespace::LOCAL, Tag(1), &n.to_le_bytes()), "put record");
    }
    let committed = must_ok(store.commit_with(&[]), "commit records");
    assert_eq!(committed.segments.len(), 1);
    assert!(must_ok(store.seal_foreground(), "seal segment"));
    let ribbon = must_some(FileName::new("plain/ribbon"), "ribbon path");
    assert_persisted_accel(&store.driver().contents(&ribbon), 128, false);
    let mut reader = must_ok(Driven::with(store.into_driver(), Path::new("/sim"), config(1, 2, alloc), alloc), "reopen sealed segment");
    assert_eq!(reader.mapped_of_named(), (0, 1));
    for n in 0..128u32 {
        let found = must_some(must_ok(reader.get(&key(n)), "read committed key"), "committed key present");
        assert_eq!(reader.got(found).bytes, &n.to_le_bytes());
        let mut absent = key(n);
        absent.0.0[31] ^= 1;
        assert!(must_ok(reader.get(&absent), "probe matching prefix").is_none());
    }
    let probes = reader.core().sealed_index_probes();
    assert_eq!(probes.re_pgm_hits, 128);
    assert!(probes.ribbon_rejects > 0);
    assert_eq!(probes.cold_rebuilds, 0);
    let lent = Lent::new(reader, alloc);
    let snapshot = must_ok(lent.snapshot_in(alloc), "snapshot sealed segment");
    for n in 0..128u32 {
        let found = must_some(must_ok(snapshot.get_proved(&key(n)), "snapshot lookup"), "snapshot key present");
        assert_eq!(found.bytes, &n.to_le_bytes());
    }
}

#[test]
fn large_sealed_segment_persists_ptrhash_with_zero_cold_rebuild() {
    let alloc = Kept(MemTag::Store);
    let mut store = must_ok(Driven::with(Sim::new(37, Faults::default()), Path::new("/sim"), config(0, 1, alloc), alloc), "open writer");
    let count = 16_500u32;
    for n in 0..count {
        must_ok(store.put(key(n), Namespace::LOCAL, Tag(1), &n.to_le_bytes()), "put record");
    }
    let committed = must_ok(store.commit_with(&[]), "commit records");
    assert_eq!(committed.segments.len(), 1);
    assert!(must_ok(store.seal_foreground(), "seal segment"));
    let ribbon = must_some(FileName::new("plain/ribbon"), "ribbon path");
    assert_persisted_accel(&store.driver().contents(&ribbon), count, true);
    let mut reader = must_ok(Driven::with(store.into_driver(), Path::new("/sim"), config(1, 2, alloc), alloc), "reopen sealed segment");
    assert_eq!(reader.mapped_of_named(), (0, 1));
    let keys = [0, count / 2, count - 1];
    for n in keys {
        let found = must_some(must_ok(reader.get(&key(n)), "read committed key"), "committed key present");
        assert_eq!(reader.got(found).bytes, &n.to_le_bytes());
    }
    for n in count..count + 128 {
        assert!(must_ok(reader.get(&key(n)), "probe missing key").is_none());
    }
    let probes = reader.core().sealed_index_probes();
    assert_eq!(probes.ptrhash_hits, 3);
    assert_eq!(probes.re_pgm_hits, 0);
    assert!(probes.ribbon_rejects > 0);
    assert_eq!(probes.cold_rebuilds, 0);
    let lent = Lent::new(reader, alloc);
    let snapshot = must_ok(lent.snapshot_in(alloc), "snapshot sealed segment");
    for n in keys {
        let found = must_some(must_ok(snapshot.get_proved(&key(n)), "snapshot lookup"), "snapshot key present");
        assert_eq!(found.bytes, &n.to_le_bytes());
    }
    assert!(must_ok(snapshot.get(&key(count)), "snapshot lookup miss").is_none());
}

#[test]
fn lthash_ribbon_ptrhash_track_and_probe_a_sealed_segment() {
    let alloc = Kept(MemTag::Store);
    let mut store = must_ok(Driven::with(Sim::new(37, Faults::default()), Path::new("/sim"), config(0, 1, alloc), alloc), "open writer");
    let mut expected = LtHash::zero();
    assert_eq!(store.core().segment_set_checksum(), expected.checksum());
    for batch in 0..2u32 {
        for n in batch * 500..(batch + 1) * 500 {
            must_ok(store.put(key(n), Namespace::LOCAL, Tag(1), &n.to_le_bytes()), "put record");
        }
        let committed = must_ok(store.commit_with(&[]), "commit records");
        assert_eq!(committed.segments.len(), 1);
        let (segment, _) = must_some(store.core().segment(committed.segments[0]), "committed segment");
        expected.add(&segment.digest.0);
        assert_eq!(store.core().segment_set_checksum(), expected.checksum());
    }
    assert!(must_ok(store.seal_foreground(), "seal segments"));
    let ribbon = must_some(FileName::new("plain/ribbon"), "ribbon path");
    assert_persisted_accel(&store.driver().contents(&ribbon), 500, true);
    let mut store = must_ok(Driven::with(store.into_driver(), Path::new("/sim"), config(1, 2, alloc), alloc), "reopen sealed segments");
    assert_eq!(store.mapped_of_named(), (0, 2));
    assert_eq!(store.core().segment_set_checksum(), expected.checksum());
    for n in 0..1000u32 {
        let found = must_some(must_ok(store.get(&key(n)), "read committed key"), "committed key present");
        assert_eq!(store.got(found).bytes, &n.to_le_bytes());
    }
    for n in 1000..5000 {
        assert!(must_ok(store.get(&key(n)), "probe missing key").is_none());
    }
    let probes = store.core().sealed_index_probes();
    println!("Sealed lookup: {} Ribbon rejects, {} PtrHash hits", probes.ribbon_rejects, probes.ptrhash_hits);
    assert_eq!(probes.ptrhash_hits, 1000);
    assert!(probes.ribbon_rejects > 0);
    assert_eq!(probes.cold_rebuilds, 0);

    store.disable_auto_merge();
    for batch in 0..blaze_int::Cast::<usize, u32>::narrow_or_stop(TIER_SEGMENTS_MOST) {
        let n = 5000 + batch;
        must_ok(store.put(key(n), Namespace::LOCAL, Tag(1), &n.to_le_bytes()), "put another segment");
        must_ok(store.commit_with(&[]), "commit another segment");
    }
    let before = store.core().segments();
    store.release_lease();
    let slices = must_ok(store.compact_foreground(4), "compact segments");
    assert!(slices.iter().any(|slice| slice.merged));
    let after = store.core().segments();
    assert!(after.len() < before.len());
    let mut recomputed = LtHash::zero();
    for &(id, _) in &after {
        let (segment, _) = must_some(store.core().segment(id), "retained segment");
        recomputed.add(&segment.digest.0);
    }
    assert_eq!(store.core().segment_set_checksum(), recomputed.checksum());
}
