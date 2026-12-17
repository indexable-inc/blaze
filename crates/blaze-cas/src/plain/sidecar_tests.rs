//! Deterministic simulation and invariant tests for the per-segment Ribbon filter sidecar
//! (`sidecar.rs`) and root-generation / mapped-first warm-read locality (`probe.rs`).
//!
//! Properties proven against an oracle model of committed records:
//! 1. **Zero false negatives**: every committed key (and pointer) reads back equal bytes through
//!    `Driven::get`, `Driven::newest`, `Lent::get_root`, and `Snapshot::get_proved` across
//!    commits, compactions, backfills, I/O faults, and power cuts.
//! 2. **Segment skip rate**: on a 120-segment store, absent-key and tiny-segment lookups map
//!    nearly 0 segments instead of all 120; warm root->pointer->lines + journal-root->checkpoint
//!    lookups map at most 2 segments even when `sidecar` is absent (Run-1 upgrade path).
//! 3. **Corrupt/truncated sidecar soundness + planted control**: changing filter bit planes or
//!    truncating `sidecar` at any byte offset never causes a false negative under `Plant::None`;
//!    the planted control `Plant::TrustsCorruptSidecar` is caught by the oracle.

use blaze_core::{
    FileName,
    sim::{Faults, Sim},
};
use blaze_ids::{ContentId, crc32c};
use blaze_keyed::kind::{Namespace, Tag};
use blaze_mem::Frame;
use blaze_own::{FixedVec, Share};
use blaze_sim::{Config, Tape};

use super::{
    core::Plant,
    driven::{Cut, Driven},
    lazy_tests::cfg,
    lent::Lent,
    sidecar::{FLAG_SEALED_ACCEL, RECORD_HEADER},
    test_root,
};
use crate::{Key, must_ok, must_some};

const TAG: Tag = Tag(1);

fn key(n: u32) -> Key {
    Key(ContentId::of("plain sidecar test key", &n.to_le_bytes()))
}

fn value(n: u32) -> FixedVec<u8, 347> {
    let len = 48 + (blaze_int::idx(n) * 29) % 300;
    let mut out = FixedVec::new();
    for i in 0..len {
        must_ok(
            out.push(blaze_int::idx(n).wrapping_mul(19).wrapping_add(i).to_le_bytes()[0]),
            "48 plus at most 299 bytes",
        );
    }
    out
}

fn read_bytes<'a>(d: &'a mut Driven<Sim, &Frame>, k: &Key) -> Option<&'a [u8]> {
    let found = must_ok(d.get(k), "get succeeds")?;
    Some(d.got(found).bytes)
}

fn field(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(must_ok(bytes[at..at + 4].try_into(), "u32 field"))
}

fn records(mut bytes: &[u8]) -> impl Iterator<Item = &[u8]> {
    core::iter::from_fn(move || {
        if bytes.is_empty() {
            return None;
        }
        assert_eq!(&bytes[..4], b"BLPR");
        assert_eq!(field(bytes, 4), 2);
        let rows = if field(bytes, 56) & 1 != 0 { blaze_int::idx(field(bytes, 40)) * 4 } else { 0 };
        let raw_end = RECORD_HEADER
            + blaze_int::idx(field(bytes, 44))
            + blaze_int::idx(field(bytes, 48))
            + rows
            + blaze_int::idx(field(bytes, 52));
        let end = crate::round_up(raw_end, 16);
        assert_eq!(
            field(bytes, 60),
            crc32c::extend(crc32c::crc32c(&bytes[..60]), &bytes[RECORD_HEADER..raw_end])
        );
        assert!(bytes[raw_end..end].iter().all(|&byte| byte == 0));
        let (record, rest) = bytes.split_at(end);
        bytes = rest;
        Some(record)
    })
}

pub(super) fn assert_persisted_accel(bytes: &[u8], count: u32, perfect: bool) {
    let record = must_some(
        records(bytes)
            .find(|record| field(record, 40) == count && field(record, 56) & FLAG_SEALED_ACCEL != 0),
        "seal persisted a BLPR accelerator with this entry count",
    );
    assert!(field(record, 44) > 5, "record has Ribbon planes");
    assert_eq!(record[RECORD_HEADER + 4], 0xc8);
    assert_eq!(field(record, 48) != 0, perfect, "PtrHash layout");
    assert_eq!(field(record, 56) & 1 != 0, perfect, "PtrHash rows layout");
    assert_eq!(field(record, 52) != 0, !perfect, "RePgm layout");
}

pub(super) fn assert_indexed_root_filter(bytes: &[u8]) {
    assert!(records(bytes).any(|record| field(record, 40) == 0 && record[RECORD_HEADER + 4] == 0xca));
}

#[test]
fn root_filter_hashing_tracks_distinct_keys_across_commits_and_reopen() {
    use super::sidecar::{reset_root_filter_digest_calls, root_filter_digest_calls};

    let root = test_root();
    let mut store =
        must_ok(
            Driven::with(Sim::new(45, Faults::default()), "/sim".as_ref(), cfg(0, 1, &root), &root),
            "open writer",
        );
    store.disable_auto_merge();
    reset_root_filter_digest_calls();
    for n in 0..16 {
        must_ok(store.put(key(n), Namespace::LOCAL, TAG, &value(n)), "put record");
        must_ok(store.root(&format!("root-{n}"), &[key(n)]), "set root");
    }
    must_ok(store.root("alias", &[key(0)]), "set root");
    must_ok(store.commit_with(&[]), "commit records");
    assert_eq!(root_filter_digest_calls(), 16);

    reset_root_filter_digest_calls();
    store.unroot("root-0");
    must_ok(store.root("another", &[key(0)]), "set root");
    must_ok(store.commit_with(&[]), "commit records");
    must_ok(store.put(key(16), Namespace::LOCAL, TAG, &value(16)), "put record");
    must_ok(store.commit_with(&[]), "commit records");
    assert_eq!(root_filter_digest_calls(), 0);

    must_ok(store.root("alias", &[key(16)]), "set root");
    must_ok(store.commit_with(&[]), "commit records");
    assert_eq!(root_filter_digest_calls(), 1);
    let sim = store.into_driver();
    reset_root_filter_digest_calls();
    let mut reopened = must_ok(Driven::with(sim, "/sim".as_ref(), cfg(1, 1, &root), &root), "open store");
    assert_eq!(root_filter_digest_calls(), 17);
    assert_eq!(read_bytes(&mut reopened, &key(0)), Some(value(0).as_slice()));
}

#[test]
fn one_kib_commit_leaves_a_thousand_unrelated_roots_untouched() {
    use super::{
        format::{HeadRead, read_head},
        sidecar::{reset_root_filter_digest_calls, root_filter_digest_calls},
    };

    let root = test_root();
    let mut store =
        must_ok(
            Driven::with(Sim::new(47, Faults::default()), "/sim".as_ref(), cfg(0, 1, &root), &root),
            "open writer",
        );
    store.disable_auto_merge();
    // The default simulation rotates at 16 KiB, smaller than this checkpoint alone.
    store.core_mut().use_large_log_for_test();
    reset_root_filter_digest_calls();
    for n in 0..1_000 {
        let k = key(n);
        must_ok(store.put(k, Namespace::LOCAL, TAG, &value(n)), "put record");
        // Content-addressed names keep the baseline large even with checkpoint compression.
        must_ok(store.root(&format!("{:x}/{:x}", k.0, key(n + 1_000).0), &[k]), "set root");
    }
    must_ok(store.commit_with(&[]), "commit records");
    assert_eq!(root_filter_digest_calls(), 1_000);

    reset_root_filter_digest_calls();
    must_ok(store.put(key(2_000), Namespace::LOCAL, TAG, &[7; 1_024]), "put record");
    must_ok(store.commit_with(&[]), "commit records");
    assert_eq!(root_filter_digest_calls(), 0);

    // Measure both actual log records through their committed head slots.
    let head = store.driver().contents(&must_some(FileName::new("plain/head"), "valid store path"));
    let HeadRead::Committed(delta, Some(full), _) = read_head(&head) else {
        panic!("expected both commits in the head");
    };
    assert_eq!(delta.log, full.log);
    assert_eq!(delta.manifest_at, full.log_end());
    let file = must_some(FileName::new(&format!("plain/manifests-{:016x}", delta.log)), "valid store path");
    let log = store.driver().contents(&file);
    let at = must_ok(usize::try_from(full.manifest_at), "store field fits usize");
    assert!(matches!(&log[at..at + 4], b"BLPM" | b"BLPC"));
    let at = must_ok(usize::try_from(delta.manifest_at), "store field fits usize");
    assert_eq!(&log[at..at + 4], b"BLPD");
    assert!(full.manifest_len > 60_000, "checkpoint was {} bytes", full.manifest_len);
    assert!(delta.manifest_len < 1_024, "delta was {} bytes", delta.manifest_len);
}

#[test]
fn ribbon_maps_alongside_the_head_and_uses_less_space_than_a_twelve_bit_filter() {
    use super::core::Plain;
    use blaze_core::{Effect, Extent};

    let root = test_root();
    let ribbon = must_some(FileName::new("plain/ribbon"), "ribbon path");
    let legacy = must_some(FileName::new("plain/bloom"), "legacy path");
    let mut store =
        must_ok(
            Driven::with(Sim::new(44, Faults::default()), "/sim".as_ref(), cfg(0, 1, &root), &root),
            "open writer",
        );
    let count = 4096u32;
    for n in 0..count {
        must_ok(store.put(key(n), Namespace::LOCAL, TAG, &n.to_le_bytes()), "put");
    }
    must_ok(store.commit_with(&[]), "commit");
    assert!(!store.driver().exists(&legacy), "commit must use Ribbon");
    let bytes = store.driver().contents(&ribbon);
    let mut commit = records(&bytes);
    let filter = must_some(commit.next(), "commit persisted a BLPR record");
    assert_eq!(field(filter, 40), count);
    assert_eq!(field(filter, 56), 0);
    assert!(commit.next().is_none());
    let bloom_bytes = crate::ceil_ratio(must_ok(usize::try_from(count), "store field fits usize") * 12, 8);
    assert!(bytes.len() * 4 <= bloom_bytes * 3, "the framed commit filter must save at least 25%");
    must_ok(store.seal_foreground(), "seal");
    assert!(!store.driver().exists(&legacy), "seal must use Ribbon");
    assert_persisted_accel(&store.driver().contents(&ribbon), count, true);
    for eager in [false, true] {
        let mut reader = Plain::new(cfg(1, 2, &root), &root);
        let mut effects = core::default::Default::default();
        if eager {
            reader.open_whole(&mut effects);
        } else {
            reader.open(&mut effects);
        }
        assert!(
            effects.iter().any(
                |e| matches!(e, Effect::ReadAll { file, .. } if file.as_str() == "plain/head")
            )
        );
        let maps: Vec<_> = effects.iter().filter(|e| matches!(e, Effect::Map { .. })).collect();
        assert_eq!(maps.len(), 1);
        assert!(
            matches!(maps[0], Effect::Map { file, extent: Extent::Whole, .. } if file.as_str() == "plain/ribbon")
        );
    }
}

/// On a 120-segment store (large old segments + tiny newest answer & journal-checkpoint segments):
/// - With `sidecar`, an absent key maps <= 5 of 120 segments (expected ~0.6), and a deep key in
///   a 2-record segment maps <= 2 more segments.
/// - Even with `sidecar` completely deleted (Run 1 on a pre-sidecar store), warm no-op root reads
///   (`answer_root -> pointer -> lines` and `journal_root -> checkpoint`) map ONLY the 2 tiny
///   segments that hold them (never the 118 larger older segments).
#[test]
fn sidecar_skips_non_matching_segments_and_root_hint_maps_two_without_sidecar() {
    let root = test_root();
    let mut w =
        must_ok(
            Driven::with(Sim::new(41, Faults::default()), "/sim".as_ref(), cfg(0, 1, &root), &root),
            "writer opens",
        );
    // Deliberately build 120 unmerged segments so this test exercises Ribbon skipping and
    // root-generation locality across a high-segment-count store.
    w.disable_auto_merge();
    let mut next_id = 1u32;
    // 118 larger older segments (20..40 records each).
    for seg in 0..118u32 {
        let count = 20 + (seg % 21);
        for _ in 0..count {
            must_ok(w.put(key(next_id), Namespace::LOCAL, TAG, &value(next_id)), "put record");
            next_id += 1;
        }
        must_ok(w.commit_with(&[]), "commit records");
    }
    // Segment #119: tiny 3-record answer segment (pointer + lines + answer root).
    let pointer_key = key(next_id);
    let lines_key = key(next_id + 1);
    next_id += 2;
    must_ok(w.put(pointer_key, Namespace::LOCAL, TAG, &value(900_001)), "put record");
    must_ok(w.put(lines_key, Namespace::LOCAL, TAG, &value(900_002)), "put record");
    must_ok(w.root("answer", &[pointer_key]), "set root");
    must_ok(w.commit_with(&[]), "commit records");

    // Segment #120: tiny 2-record journal checkpoint segment (checkpoint + journal root).
    let checkpoint_key = key(next_id);
    must_ok(w.put(checkpoint_key, Namespace::LOCAL, TAG, &value(900_003)), "put record");
    must_ok(w.root("answer.journal", &[checkpoint_key]), "set root");
    must_ok(w.commit_with(&[]), "commit records");
    must_ok(w.seal_foreground(), "seal store");

    let sim = w.into_driver();

    // 1. With `sidecar` intact: absent key maps almost nothing out of 120 segments.
    let sim = {
        let mut r =
            must_ok(Driven::with(sim, "/sim".as_ref(), cfg(1, 1, &root), &root), "reader opens");
        assert_eq!(r.mapped_of_named(), (0, 120));
        assert_eq!(read_bytes(&mut r, &key(u32::MAX - 7)), None);
        let (mapped_absent, named) = r.mapped_of_named();
        assert_eq!(named, 120);
        assert!(
            mapped_absent <= 5,
            "absent key mapped {mapped_absent} of {named} segments (expected <= 5 with sidecar)"
        );

        // Reading a key in the tiny 2-record segment maps at most 2 more segments.
        assert_eq!(read_bytes(&mut r, &checkpoint_key), Some(value(900_003).as_slice()));
        let (mapped_hit, _) = r.mapped_of_named();
        assert!(mapped_hit <= mapped_absent + 2, "hit mapped too many segments: {mapped_hit}");
        r.into_driver()
    };

    // 2. With `sidecar` deleted (Run 1 on an existing pre-sidecar store): root-generation locality +
    //    mapped-first probing STILL maps only the 2 tiny segments for the entire warm no-op sequence!
    {
        let mut sim_no_sidecar = sim;
        sim_no_sidecar.delete(&must_some(FileName::new("plain/ribbon"), "valid store path"));
        let lent = Lent::new(
            must_ok(
                Driven::with(sim_no_sidecar, "/sim".as_ref(), cfg(2, 1, &root), &root),
                "reader opens without sidecar",
            ),
            &root,
        );
        assert_eq!(lent.mapped_of_named(), (0, 120));
        // Read answer root -> pointer -> lines (all in segment #119 -> 1 mmap!).
        let ans_root = must_some(must_ok(lent.get_root("answer"), "read root"), "answer root");
        assert_eq!(ans_root.bytes, &pointer_key.0.0);
        assert_eq!(
            must_some(must_ok(lent.get(&pointer_key), "read record"), "pointer").bytes,
            value(900_001).as_slice()
        );
        assert_eq!(must_some(must_ok(lent.get(&lines_key), "read record"), "lines").bytes, value(900_002).as_slice());
        assert_eq!(
            lent.mapped_of_named(),
            (1, 120),
            "answer root + pointer + lines must map only 1 segment"
        );

        // Read journal root -> checkpoint (all in segment #120 -> 1 more mmap!).
        let j_root = must_some(must_ok(lent.get_root("answer.journal"), "read root"), "journal root");
        assert_eq!(j_root.bytes, &checkpoint_key.0.0);
        assert_eq!(
            must_some(must_ok(lent.get(&checkpoint_key), "read record"), "checkpoint").bytes,
            value(900_003).as_slice()
        );
        assert_eq!(
            lent.mapped_of_named(),
            (2, 120),
            "warm no-op sequence must map at most 2 of 120 segments even without sidecar"
        );
    }
}

#[test]
fn first_hit_on_a_parked_run_schedules_its_missing_filter() {
    let root = test_root();
    let mut writer =
        must_ok(
            Driven::with(Sim::new(48, Faults::default()), "/sim".as_ref(), cfg(0, 1, &root), &root),
            "open store",
        );
    must_ok(writer.put(key(1), Namespace::LOCAL, TAG, &value(1)), "put record");
    let id = must_ok(writer.commit_with(&[]), "commit records").segments[0];
    let file = must_some(FileName::new("plain/ribbon"), "valid store path");
    let mut sim = writer.into_driver();
    sim.delete(&file);

    let mut next = must_ok(Driven::with(sim, "/sim".as_ref(), cfg(1, 2, &root), &root), "open store");
    assert_eq!(read_bytes(&mut next, &key(1)), Some(value(1).as_slice()));
    assert!(next.core().fully_checked().contains(&id));
    must_ok(next.put(key(2), Namespace::LOCAL, TAG, &value(2)), "put record");
    must_ok(next.commit_with(&[]), "commit records");
    let bytes = next.driver().contents(&file);
    assert!(records(&bytes).any(|record| record[8..16] == id.to_le_bytes()));
}

/// Deleting `sidecar` on an existing store, then running a single commit (which maps all segments)
/// backfills `sidecar` for all existing segments; subsequent lazy readers and snapshots skip >95%
/// of segments and have 0 false negatives across compaction too.
#[test]
fn sidecar_backfills_existing_store_and_survives_compaction() {
    let root = test_root();
    let mut w =
        must_ok(
            Driven::with(Sim::new(42, Faults::default()), "/sim".as_ref(), cfg(0, 1, &root), &root),
            "writer opens",
        );
    // Deliberately keep all 40+ segments separate to verify Ribbon backfill across many segments.
    w.disable_auto_merge();
    for seg in 0..40u32 {
        for j in 0..10u32 {
            let id = seg * 10 + j + 1;
            must_ok(w.put(key(id), Namespace::LOCAL, TAG, &value(id)), "put record");
        }
        must_ok(w.commit_with(&[]), "commit records");
    }
    must_ok(w.seal_foreground(), "seal store");
    let mut sim = w.into_driver();

    // Remove sidecar to simulate an existing pre-sidecar store.
    let sidecar_file = must_some(FileName::new("plain/ribbon"), "valid store path");
    sim.delete(&sidecar_file);
    assert!(sim.contents(&sidecar_file).is_empty());

    // One commit on an eager writer backfills `sidecar` for every live segment.
    let mut w2 =
        must_ok(Driven::with(sim, "/sim".as_ref(), cfg(1, 1, &root), &root), "writer2 opens");
    w2.disable_auto_merge();
    must_ok(w2.put(key(9999), Namespace::LOCAL, TAG, &value(9999)), "put record");
    must_ok(w2.commit_with(&[]), "commit records");
    must_ok(w2.seal_foreground(), "seal store");

    let sim = w2.into_driver();
    assert!(!sim.contents(&sidecar_file).is_empty(), "commit must backfill plain/ribbon");

    // Lazy reader sees the backfilled sidecar: absent key maps <= 3 of 41 segments.
    let sim = {
        let mut r =
            must_ok(Driven::with(sim, "/sim".as_ref(), cfg(2, 1, &root), &root), "reader opens");
        assert_eq!(read_bytes(&mut r, &key(888_888)), None);
        let (mapped, named) = r.mapped_of_named();
        assert_eq!(named, 41);
        assert!(mapped <= 3, "backfilled sidecar mapped {mapped} of {named} on absent key");
        r.into_driver()
    };

    // Compact the store and verify every key is still found through both `Driven` and `Snapshot`.
    let mut c =
        must_ok(Driven::with(sim, "/sim".as_ref(), cfg(3, 1, &root), &root), "compactor opens");
    must_ok(c.compact_foreground(8), "compact the backfilled store");
    must_ok(c.seal_foreground(), "seal store");
    let sim_after = c.into_driver();

    let lent = Lent::new(
        must_ok(
            Driven::with(sim_after, "/sim".as_ref(), cfg(4, 1, &root), &root),
            "post-compact reader opens",
        ),
        &root,
    );
    let snap = must_ok(lent.snapshot_in(&root), "snapshot succeeds");
    for id in (1..=400u32).chain(core::iter::once(9999)) {
        let k = key(id);
        let want = value(id);
        assert_eq!(
            must_some(must_ok(lent.get(&k), "read record"), "lent hit").bytes,
            want.as_slice(),
            "lent key {id}"
        );
        assert_eq!(
            must_some(must_ok(snap.get(&k), "read record"), "snapshot hit"),
            want.as_slice(),
            "snapshot key {id}"
        );
    }
    assert_eq!(must_ok(snap.get(&key(777_777)), "read absent key"), None);
}

#[test]
fn seal_backfills_a_deleted_sidecar_for_an_already_sealed_segment() {
    let root = test_root();
    let file = must_some(FileName::new("plain/ribbon"), "ribbon path");
    let mut store =
        must_ok(
            Driven::with(Sim::new(45, Faults::default()), "/sim".as_ref(), cfg(0, 1, &root), &root),
            "open writer",
        );
    let count = 128u32;
    for n in 0..count {
        must_ok(store.put(key(n), Namespace::LOCAL, TAG, &value(n)), "put");
    }
    must_ok(store.commit_with(&[]), "commit");
    must_ok(store.seal_foreground(), "seal");
    let mut sim = store.into_driver();
    sim.delete(&file);

    let mut writer =
        must_ok(Driven::with(sim, "/sim".as_ref(), cfg(1, 2, &root), &root), "open without Ribbon");
    assert_eq!(writer.mapped_of_named(), (0, 1));
    assert!(must_ok(writer.seal_foreground(), "backfill by seal"));
    let sim = writer.into_driver();
    let bytes = sim.contents(&file);
    assert_eq!(records(&bytes).count(), 1);
    assert_persisted_accel(&bytes, count, false);

    let mut reader =
        must_ok(Driven::with(sim, "/sim".as_ref(), cfg(2, 2, &root), &root), "open with Ribbon");
    assert_eq!(reader.mapped_of_named(), (0, 1));
    assert_eq!(read_bytes(&mut reader, &key(25)), Some(value(25).as_slice()));
    let probes = reader.core().sealed_index_probes();
    assert_eq!(probes.re_pgm_hits, 1);
    assert_eq!(probes.cold_rebuilds, 0);
    let lent = Lent::new(reader, &root);
    let snapshot = must_ok(lent.snapshot_in(&root), "snapshot");
    assert_eq!(
        must_some(must_ok(snapshot.get_proved(&key(100)), "snapshot get"), "present").bytes,
        value(100).as_slice()
    );
}

/// Corrupting `sidecar` filter bit planes or truncating `sidecar` at any byte
/// never causes a false negative under `Plant::None` (CRC catches corruption and falls back to
/// probing the segment). Under `Plant::TrustsCorruptSidecar`, the oracle catches the false negative.
#[test]
fn corrupt_or_truncated_sidecar_is_never_trusted_and_plant_is_caught() {
    let root = test_root();
    let mut w =
        must_ok(
            Driven::with(Sim::new(43, Faults::default()), "/sim".as_ref(), cfg(0, 1, &root), &root),
            "writer opens",
        );
    for seg in 0..6u32 {
        for j in 0..8u32 {
            let id = seg * 10 + j + 1;
            must_ok(w.put(key(id), Namespace::LOCAL, TAG, &value(id)), "put record");
        }
        must_ok(w.commit_with(&[]), "commit records");
    }
    must_ok(w.seal_foreground(), "seal store");
    let mut sim = w.into_driver();
    let sidecar_file = must_some(FileName::new("plain/ribbon"), "valid store path");
    let original = sim.contents(&sidecar_file);
    assert!(!original.is_empty());

    // Flip the planes, leaving every field needed to parse a Ribbon filter intact. All-zero
    // planes would accept every key because Ribbon's equations are homogeneous.
    let mut corrupt = original.clone();
    let mut at = 0usize;
    for record in records(&original) {
        let body = at + RECORD_HEADER;
        let ribbon_end = body + blaze_int::idx(field(record, 44));
        for byte in &mut corrupt[body + 5..ribbon_end] {
            *byte ^= u8::MAX;
        }
        at += record.len();
    }

    let check_all = |sim: Sim, plant: Plant, sidecar_bytes: &[u8]| -> (Sim, usize, usize) {
        let mut s = sim;
        s.change(&sidecar_file, sidecar_bytes);
        let lent = Lent::new(
            must_ok(Driven::planted(s, "/sim".as_ref(), cfg(1, 1, &root), &root, plant), "reader opens"),
            &root,
        );
        // Take Snapshot first on a fresh open so `Snapshot::get` hits `STATE_UNVERIFIED` directly.
        let snap = must_ok(lent.snapshot_in(&root), "snapshot opens");
        let mut snap_misses = 0usize;
        for seg in 0..6u32 {
            for j in 0..8u32 {
                let id = seg * 10 + j + 1;
                if must_ok(snap.get(&key(id)), "snap get") != Some(value(id).as_slice()) {
                    snap_misses += 1;
                }
            }
        }
        drop(snap);
        let mut misses = 0usize;
        for seg in 0..6u32 {
            for j in 0..8u32 {
                let id = seg * 10 + j + 1;
                if must_ok(lent.get(&key(id)), "lent get").map(|g| g.bytes)
                    != Some(value(id).as_slice())
                {
                    misses += 1;
                }
            }
        }
        (lent.into_store().into_driver(), misses, snap_misses)
    };

    let (misses, snap_misses);
    (sim, misses, snap_misses) = check_all(sim, Plant::None, &corrupt);
    assert_eq!(misses, 0, "corrupt sidecar caused a false negative in Lent");
    assert_eq!(snap_misses, 0, "corrupt sidecar caused a false negative in Snapshot");
    let (planted_misses, planted_snap_misses);
    (sim, planted_misses, planted_snap_misses) =
        check_all(sim, Plant::TrustsCorruptSidecar, &corrupt);
    assert!(planted_misses > 0, "planted TrustsCorruptSidecar went uncaught in Lent");
    assert!(planted_snap_misses > 0, "planted TrustsCorruptSidecar went uncaught in Snapshot");

    // Truncating `sidecar` at various offsets (mid-header, mid-body, empty) -> 0 false negatives.
    for cut in [0, 1, 16, 63, 64, 69, original.len() / 2, original.len().saturating_sub(1)] {
        let (cut_misses, cut_snap_misses);
        (sim, cut_misses, cut_snap_misses) = check_all(sim, Plant::None, &original[..cut]);
        assert_eq!(cut_misses, 0, "truncated sidecar at {cut} caused a false negative in Lent");
        assert_eq!(
            cut_snap_misses, 0,
            "truncated sidecar at {cut} caused a false negative in Snapshot"
        );
    }
}

/// Randomized DST: durable commits, compactions, and real power cuts (`sim.crash()`, which
/// tears/drops unsynced `sidecar` writes while keeping durable commits) never produce a false
/// negative or wrong value in `Driven::get` or `Snapshot::get_proved`.
#[test]
fn sidecar_dst_zero_false_negatives_across_cuts_faults_and_compactions() {
    blaze_sim::check(Config::DEFAULT, |tape: &Tape| {
        let root = test_root();
        let seed = tape.int_in(1..=u64::MAX, "seed");
        let mut sim = Sim::new(seed, Faults::default());
        let mut model = FixedVec::<u32, 60>::new();
        let mut next_id = 1u32;
        let mut actor = 1u64;
        let mut boot = 1u64;

        let durable_cfg = |actor: u64, boot: u64| {
            let mut c = cfg(actor, boot, &root);
            c.durable = true;
            c
        };

        let rounds = tape.int_in(4..=10u32, "rounds");
        for _ in 0..rounds {
            actor += 1;
            let mut w =
                must_ok(Driven::with(sim, "/sim".as_ref(), durable_cfg(actor, boot), &root), "open");
            let puts = tape.int_in(1..=6u32, "puts");
            let first_id = next_id;
            for _ in 0..puts {
                let id = next_id;
                next_id += 1;
                let v = value(id);
                must_ok(w.put(key(id), Namespace::LOCAL, TAG, &v), "put record");
            }
            let do_cut = tape.int_in(0..=3u32, "cut_coin") == 0;
            let committed = {
                // Only the commit may be cut, never the following compaction or seal.
                let mut writer = bstd::safety::ScopeGuard::new(&mut w, |writer| writer.cut(None));
                if do_cut {
                    let after = tape.int_in(0..=14u32, "cut_after");
                    writer.cut(Some(Cut::After(after)));
                }
                writer.commit_with(&[])
            };
            let cut_hit = match committed {
                Ok(_) => {
                    for id in first_id..next_id {
                        must_ok(model.push(id), "at most ten rounds of six puts");
                    }
                    if tape.int_in(0..=2u32, "compact_coin") == 0 {
                        must_ok(w.compact_foreground(2), "compact after a completed commit");
                    }
                    must_ok(w.seal_foreground(), "seal after a completed commit");
                    false
                }
                Err(blaze_keyed::store::StoreError::Unfinished { .. }) if do_cut => true,
                Err(why) => panic!("commit failed without a simulated cut: {why}"),
            };
            sim = w.into_driver();
            if do_cut && cut_hit {
                sim.crash();
                boot += 1;
            }

            // Verify every previously committed key is readable lazily AND via Snapshot.
            actor += 1;
            let lent = Lent::new(
                must_ok(Driven::with(sim, "/sim".as_ref(), durable_cfg(actor, boot), &root), "verify open"),
                &root,
            );
            for &id in model.iter() {
                let want = value(id);
                let got = must_some(
                    must_ok(lent.get(&key(id)), "lent get"),
                    "committed key must not be missed",
                );
                assert_eq!(got.bytes, want.as_slice(), "lent bytes mismatch for key {id}");
            }
            let snap = must_ok(lent.snapshot_in(&root), "snapshot");
            for &id in model.iter() {
                let want = value(id);
                let got = must_some(
                    must_ok(snap.get_proved(&key(id)), "snap get"),
                    "committed key missing in snapshot",
                );
                assert_eq!(got.bytes, want.as_slice(), "snapshot bytes mismatch for key {id}");
            }
            drop(snap);
            sim = lent.into_store().into_driver();
        }
    });
}

#[test]
fn short_ribbon_append_leaves_the_committed_keys_readable() {
    let root = test_root();
    let ribbon = must_some(FileName::new("plain/ribbon"), "ribbon path");
    let mut store =
        must_ok(
            Driven::with(Sim::new(46, Faults::default()), "/sim".as_ref(), cfg(0, 1, &root), &root),
            "open writer",
        );
    must_ok(store.put(key(1), Namespace::LOCAL, TAG, &value(1)), "put first key");
    must_ok(store.commit_with(&[]), "commit first key");
    let before = store.driver().contents(&ribbon).len();
    assert!(before >= RECORD_HEADER);
    store.driver().fill(ribbon.share(), 31);
    must_ok(store.put(key(2), Namespace::LOCAL, TAG, &value(2)), "put second key");
    must_ok(store.commit_with(&[]), "a short optional write cannot stop the data commit");
    assert_eq!(store.core().report().sidecar_write_failed, 1);
    assert_eq!(store.driver().contents(&ribbon).len(), before + 31);

    let mut reader = must_ok(
        Driven::with(store.into_driver(), "/sim".as_ref(), cfg(1, 1, &root), &root),
        "open with torn sidecar tail",
    );
    assert_eq!(reader.mapped_of_named(), (0, 2));
    for n in 1..=2 {
        assert_eq!(read_bytes(&mut reader, &key(n)), Some(value(n).as_slice()));
    }
    let lent = Lent::new(reader, &root);
    let snapshot = must_ok(lent.snapshot_in(&root), "snapshot");
    for n in 1..=2 {
        assert_eq!(must_ok(snapshot.get(&key(n)), "snapshot read"), Some(value(n).as_slice()));
    }
}

/// Verifies:
/// 1. `needs_housekeeping` flags unsealed local segments so detached GC barrier-seals them,
///    clears once sealed, and post-reboot open proves sealed segments in O(1) (`checks().full == 0`).
/// 2. Out-of-lock `sidecar` compaction stages `ribbon-tmp-*` via `Effect::WriteUnsynced` strictly
///    OUTSIDE the exclusive `flip` lock (`!holds_flip_lock()`), NEVER writes `sidecar` via
///    `WriteUnsynced` under the lock, and ONLY performs an O(1) `Effect::RenameUnsynced` under
///    `flip`.
/// 3. Crashing (`sim.crash()`) at every completion step of out-of-lock sidecar compaction leaves
///    a valid store with zero false negatives in both `Driven::get` and `Snapshot::get`.
/// 4. A concurrent writer committing while a compactor stages `ribbon-tmp-*` succeeds with zero
///    lock contention, and the compactor cleanly unlinks its stale temp file without clobbering
///    the concurrent writer's appended sidecar record.
#[test]
fn out_of_lock_sidecar_compaction_crash_safety_and_unsealed_housekeeping() {
    use super::{core::Plain, sidecar::SidecarBuilder};
    use blaze_core::{Driver, Effect, wait::Deadline};
    use core::time::Duration;

    let root = test_root();
    let sidecar_file = must_some(FileName::new("plain/ribbon"), "valid store path");

    // Part 1: Unsealed segment triggers `needs_housekeeping`; sealing clears it and gives O(1)
    // post-reboot verification with 0 full BLAKE3 segment checks.
    {
        let mut w = must_ok(
            Driven::with(Sim::new(501, Faults::default()), "/sim".as_ref(), cfg(1, 1, &root), &root),
            "open",
        );
        must_ok(w.put(key(1), Namespace::LOCAL, TAG, &value(1)), "put");
        must_ok(w.commit_with(&[]), "commit");
        let now = w.driver().wall_ns();
        assert!(w.needs_housekeeping(now), "unsealed local segment must trigger housekeeping");
        assert!(must_ok(w.seal_foreground(), "seal"), "seal must seal the newly committed segment");
        let after_seal = w.driver().wall_ns();
        assert!(!w.needs_housekeeping(after_seal), "sealed clean store must not need housekeeping");
        let sim = w.into_driver();

        // Reboot (boot = 2): sealed segment is proved by seal with 0 full checks!
        let mut r =
            must_ok(Driven::with(sim, "/sim".as_ref(), cfg(2, 2, &root), &root), "reboot open");
        assert_eq!(read_bytes(&mut r, &key(1)), Some(value(1).as_slice()));
        assert_eq!(
            r.core().proved_by_seal().len(),
            1,
            "boot 2 must prove sealed segment without re-hashing"
        );
        assert_eq!(
            r.core().checks().full,
            0,
            "sealed segment must incur 0 full BLAKE3 checks after reboot"
        );
    }

    let dead_digest = ContentId::of("dead retired sidecar segment", b"framed dead record");
    let mut builder = SidecarBuilder::new(8_000);
    for n in 0..8_000 {
        builder.insert(&key(n).0.0);
    }
    let dead_record = builder.finish(&dead_digest);
    // Helper: creates a durable 6-segment store whose `plain/ribbon` is bloated (> 2x live + 64 KiB)
    // with dead/retired sidecar records so the next `compact` triggers full sidecar compaction.
    let make_bloated = |seed: u64| -> (Sim, usize) {
        let mut c = cfg(1, 1, &root);
        c.durable = true;
        let mut w = must_ok(
            Driven::with(Sim::new(seed, Faults::default()), "/sim".as_ref(), c, &root),
            "open",
        );
        w.disable_auto_merge();
        for seg in 0..6u32 {
            for j in 0..8u32 {
                let id = seg * 10 + j + 1;
                must_ok(w.put(key(id), Namespace::LOCAL, TAG, &value(id)), "put");
            }
            must_ok(w.commit_with(&[]), "commit");
        }
        must_ok(w.seal_foreground(), "seal");
        let mut sim = w.into_driver();
        // Append > 128 KiB of valid framed dead-segment sidecar records so `needs_compact` triggers.
        let mut bloated = sim.contents(&sidecar_file);
        for _ in 0..16 {
            bloated.extend_from_slice(dead_record.as_slice());
        }
        let bloated_len = bloated.len();
        sim.change(&sidecar_file, &bloated);
        (sim, bloated_len)
    };

    // Part 2: Step `Plain::compact` effect-by-effect and assert sidecar staging runs OUTSIDE `flip`
    // lock while ONLY O(1) `RenameUnsynced` runs under the lock.
    {
        let (mut sim, bloated_len) = make_bloated(502);
        let mut c = cfg(2, 1, &root);
        c.durable = true;
        let mut store = Plain::new(c, &root);
        let mut effects = core::default::Default::default();
        let mut done = core::default::Default::default();
        store.open_whole(&mut effects);
        for _ in 0..20_000u32 {
            sim.submit(&mut effects);
            if store.ready() && sim.in_flight() == 0 {
                break;
            }
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
            let wall = sim.wall_ns();
            for comp in done.drain(..) {
                if store.owns(comp.tag) {
                    store.complete(comp, wall, &mut effects);
                }
            }
        }
        assert!(store.ready(), "compactor opened");

        assert!(store.compact(&mut effects), "compact starts");
        let mut staged_file: Option<FileName> = None;
        let mut sidecar_renames = 0u32;
        for _ in 0..20_000u32 {
            for eff in effects.iter() {
                match eff {
                    Effect::WriteUnsynced { file, .. } if file.as_str().contains("ribbon") => {
                        assert!(
                            !store.holds_flip_lock(),
                            "sidecar WriteUnsynced must NEVER run while holding exclusive flip lock: {}",
                            file.as_str()
                        );
                        assert!(
                            file.as_str().contains("ribbon-tmp-"),
                            "staged sidecar must use temp file: {}",
                            file.as_str()
                        );
                        staged_file = Some(file.share());
                    }
                    Effect::RenameUnsynced { from, to, .. } if to.as_str().ends_with("/ribbon") => {
                        assert!(
                            store.holds_flip_lock(),
                            "atomic sidecar rename must run under flip lock"
                        );
                        assert!(
                            from.as_str().contains("ribbon-tmp-"),
                            "rename source must be staged temp file: {}",
                            from.as_str()
                        );
                        sidecar_renames += 1;
                    }
                    Effect::ReadAll { .. } | Effect::Read { .. } | Effect::ReadInto { .. } | Effect::ReadMany { .. } | Effect::WriteFrom { .. }
                    | Effect::ReadLink { .. } | Effect::Append { .. } | Effect::Sync { .. } | Effect::Barrier { .. } | Effect::WriteBack { .. }
                    | Effect::SyncDir { .. } | Effect::Truncate { .. } | Effect::Write { .. } | Effect::WriteUnsynced { .. }
                    | Effect::List { .. } | Effect::WriteAt { .. } | Effect::Rename { .. } | Effect::RenameUnsynced { .. }
                    | Effect::Mode { .. } | Effect::Seal { .. } | Effect::Private { .. } | Effect::Times { .. } | Effect::Clone { .. }
                    | Effect::CopyData { .. } | Effect::Prewarm { .. } | Effect::Link { .. } | Effect::Stat { .. } | Effect::Lstat { .. }
                    | Effect::Remove { .. } | Effect::Lock { .. } | Effect::Unlock { .. } | Effect::Watch { .. } | Effect::Journal { .. }
                    | Effect::Unwatch { .. } | Effect::Stamp { .. } | Effect::Entries { .. } | Effect::Flush { .. } | Effect::Timer { .. }
                    | Effect::Map { .. } | Effect::MapWrite { .. } | Effect::Spawn { .. } | Effect::Kill { .. } | Effect::Listen { .. }
                    | Effect::Unlisten { .. } | Effect::Connect { .. } | Effect::Recv { .. } | Effect::Send { .. } | Effect::Hangup { .. }
                    | Effect::Pressure { .. } | Effect::Bind { .. } | Effect::SendTo { .. } | Effect::RecvFrom { .. } | Effect::Unbind { .. }
                    | Effect::Resolve { .. } | Effect::ReadStdin { .. } | Effect::WriteOut { .. } | Effect::Now { .. } | Effect::Random { .. }
                    | Effect::Roots { .. } | Effect::MakeDir { .. } | Effect::RemoveDir { .. } | Effect::Ancestors { .. }
                    | Effect::Above { .. } | Effect::Allocate { .. } | Effect::Discard { .. } | Effect::ReadAdvise { .. } | Effect::Swap { .. }
                    | Effect::WriteMany { .. } | Effect::TruncateExisting { .. } | Effect::SyncExisting { .. } => {}
                }
            }
            sim.submit(&mut effects);
            if store.ready() && sim.in_flight() == 0 {
                break;
            }
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
            let wall = sim.wall_ns();
            for comp in done.drain(..) {
                if store.owns(comp.tag) {
                    store.complete(comp, wall, &mut effects);
                }
            }
        }
        assert!(store.broken().is_none(), "compactor broke: {:?}", store.broken());
        let staged = must_some(staged_file, "out-of-lock sidecar staging must have executed");
        assert!(
            !sim.exists(&must_some(FileName::new("plain/bloom"), "legacy path")),
            "compaction must use Ribbon"
        );
        assert_eq!(sidecar_renames, 1, "expected exactly 1 atomic rename under flip lock");
        assert!(!sim.exists(&staged), "staged sidecar temp file must be consumed by rename");
        let compacted = sim.contents(&sidecar_file);
        let after_len = compacted.len();
        assert!(
            after_len > 0 && after_len < bloated_len,
            "compacted sidecar ({after_len}) must be non-empty and smaller than bloated ({bloated_len})"
        );
        let mut digests = std::collections::BTreeSet::new();
        for record in records(&compacted) {
            assert!(
                digests.insert(&record[8..40]),
                "only the latest frame for a digest survives compaction"
            );
        }

        let lent = Lent::new(
            must_ok(Driven::with(sim, "/sim".as_ref(), cfg(3, 1, &root), &root), "reopen"),
            &root,
        );
        let snap = must_ok(lent.snapshot_in(&root), "snapshot");
        for seg in 0..6u32 {
            for j in 0..8u32 {
                let id = seg * 10 + j + 1;
                let want = value(id);
                assert_eq!(must_some(must_ok(lent.get(&key(id)), "lent"), "hit").bytes, want.as_slice());
                assert_eq!(must_some(must_ok(snap.get(&key(id)), "snap"), "hit"), want.as_slice());
            }
        }
    }

    // Part 3: Crash at every completion step during out-of-lock sidecar compaction -> 0
    // false negatives on reopen, and a subsequent clean compaction produces a compact sidecar file.
    let mut reached_end = false;
    for cut_at in 0..256u32 {
        let (sim, bloated_len) = make_bloated(600 + u64::from(cut_at));
        let mut c = cfg(2, 1, &root);
        c.durable = true;
        let mut comp = must_ok(Driven::with(sim, "/sim".as_ref(), c, &root), "comp open");
        comp.cut(Some(Cut::After(cut_at)));
        let finished = match comp.compact_foreground(1) {
            Ok(_) => true,
            Err(blaze_keyed::store::StoreError::Unfinished { .. }) => false,
            Err(why) => panic!("compaction failed without a simulated cut: {why}"),
        };
        let mut sim = comp.into_driver();
        if !finished {
            sim.crash();
        }

        let mut verify_cfg = cfg(3, 2, &root);
        verify_cfg.durable = true;
        let lent = Lent::new(
            must_ok(Driven::with(sim, "/sim".as_ref(), verify_cfg, &root), "reopen after crash"),
            &root,
        );
        let snap = must_ok(lent.snapshot_in(&root), "snap after crash");
        for seg in 0..6u32 {
            for j in 0..8u32 {
                let id = seg * 10 + j + 1;
                let want = value(id);
                assert_eq!(
                    must_some(must_ok(lent.get(&key(id)), "lent"), "hit").bytes,
                    want.as_slice(),
                    "cut {cut_at} key {id}"
                );
                assert_eq!(
                    must_some(must_ok(snap.get(&key(id)), "snap"), "hit"),
                    want.as_slice(),
                    "cut {cut_at} snap key {id}"
                );
            }
        }
        drop(snap);
        if finished {
            let sim_after = lent.into_store().into_driver();
            let len_after = sim_after.contents(&sidecar_file).len();
            assert!(
                len_after > 0 && len_after < bloated_len,
                "completed sidecar compaction must shrink sidecar"
            );
            reached_end = true;
            break;
        }
    }
    assert!(reached_end, "the crash sweep must cover the entire effect sequence");

    // Part 4: Concurrent writer commits while compactor is in `Phase::StagingSidecar` (outside the
    // flip lock) -> writer acquires `flip` immediately with zero contention, compactor detects
    // `base_gen != staged.base_gen`, cleans up its stale temp file after unlock, and preserves
    // both writers' keys.
    {
        let (mut sim, _) = make_bloated(700);
        let mut c1 = cfg(2, 1, &root);
        c1.durable = true;
        let mut comp = Plain::new(c1, &root);
        let mut ceffects = core::default::Default::default();
        let mut done = core::default::Default::default();
        comp.open_whole(&mut ceffects);
        for _ in 0..20_000u32 {
            sim.submit(&mut ceffects);
            if comp.ready() && sim.in_flight() == 0 {
                break;
            }
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
            let wall = sim.wall_ns();
            for comp_done in done.drain(..) {
                if comp.owns(comp_done.tag) {
                    comp.complete(comp_done, wall, &mut ceffects);
                }
            }
        }
        assert!(comp.compact(&mut ceffects));
        let mut staged_file: Option<FileName> = None;
        let mut paused_for_writer = false;
        let concurrent_key = key(777_001);
        for _ in 0..20_000u32 {
            if !paused_for_writer {
                for eff in ceffects.iter() {
                    if let Effect::WriteUnsynced { file, .. } = eff {
                        if file.as_str().contains("ribbon-tmp-") {
                            assert!(!comp.holds_flip_lock());
                            staged_file = Some(file.share());
                        }
                    }
                }
            }
            sim.submit(&mut ceffects);
            if comp.ready() && sim.in_flight() == 0 {
                break;
            }
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
            let wall = sim.wall_ns();
            for comp_done in done.drain(..) {
                if comp.owns(comp_done.tag) {
                    comp.complete(comp_done, wall, &mut ceffects);
                }
            }
            // Right after `SIDECAR_STAGE` finishes, `ceffects` holds `Effect::Lock` (not yet submitted).
            // Run a concurrent writer to completion on the exact same `sim` before submitting `comp`'s lock!
            if !paused_for_writer
                && staged_file.is_some()
                && !ceffects.is_empty()
                && ceffects.iter().any(|e| matches!(e, Effect::Lock { .. }))
            {
                paused_for_writer = true;
                let mut w_cfg = cfg(3, 1, &root);
                w_cfg.durable = true;
                let mut w = must_ok(
                    Driven::with(sim, "/sim".as_ref(), w_cfg, &root),
                    "concurrent writer open",
                );
                must_ok(w.put(concurrent_key, Namespace::LOCAL, TAG, &value(777_001)), "writer put");
                must_ok(w.commit_with(&[]), "concurrent writer commits without lock contention");
                sim = w.into_driver();
            }
        }
        assert!(
            paused_for_writer,
            "must have interleaved concurrent writer right after sidecar staging"
        );
        assert!(comp.broken().is_none(), "compactor broke: {:?}", comp.broken());
        let staged = must_some(staged_file, "staged temp file");
        assert!(
            !sim.exists(&staged),
            "stale staged sidecar temp file must be cleaned up after unlock"
        );

        let mut check =
            must_ok(Driven::with(sim, "/sim".as_ref(), cfg(4, 1, &root), &root), "final open");
        assert_eq!(read_bytes(&mut check, &concurrent_key), Some(value(777_001).as_slice()));
        for seg in 0..6u32 {
            for j in 0..8u32 {
                let id = seg * 10 + j + 1;
                assert_eq!(read_bytes(&mut check, &key(id)), Some(value(id).as_slice()));
            }
        }
    }
}
