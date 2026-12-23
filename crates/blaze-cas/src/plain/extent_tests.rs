//! Store extents through the actual BLPS codec, driver and verified mappings.

use core::{cell::Cell, time::Duration};
use std::path::Path;

use blaze_core::{
    Completion, Done, Driver, Effect, FileName, IoError,
    sim::{Faults, Sim},
    wait::Deadline,
};
use blaze_ids::{
    ContentId,
    extent::{ExtentKind, ExtentManifestMode, ExtentRef, MANIFEST_MAGIC, ManifestRole, STORE_EXTENT_ALIGNMENT, UnifiedExtentManifest},
};
use blaze_keyed::exec::RecordRef;
use blaze_mem::Frame;
use blaze_own::{Alloc, Share, cap};
use bstd::{io::Io, telemetry::{Brief, Field}};

use super::{
    Driven, Entry, HEADER, Lent, Namespace, Segment, Tag, check_segment, check_segment_par,
    extent::{EXTENT_ENVELOPE_HEAD_LEN, ExtentError, ExtentFamily, ExtentLoc, ExtentSpec, record_len, seal_segment_in_place, segment_len},
    lazy_tests::cfg, par::ShuffledPar, seal_segment, test_root,
};
use crate::{Key, must_ok, must_some};

const NS: Namespace = Namespace::LOCAL;
const PAGE: usize = 16_384;
// Truncate, Allocate, two payload writes and two framing writes precede Sync.
const PRIVATE_SYNC: u32 = 6;

fn spec(family: ExtentFamily, bytes: &[u8]) -> ExtentSpec {
    ExtentSpec {
        family,
        schema: ContentId([11; 32]),
        logical: ContentId([22; 32]),
        extent: ExtentRef::new(family.kind(), STORE_EXTENT_ALIGNMENT, bytes),
    }
}

fn open(sim: Sim, process: u64, boot: u64, root: &Frame) -> Driven<Sim, &Frame> {
    must_ok(Driven::with(sim, Path::new("/sim"), cfg(process, boot, root), root), "open")
}

#[test]
fn contract_binds_family_schema_logical_and_edge() {
    use ExtentFamily::{ApiShard, CodeRecord, LaunchDescriptor, PgoPatricia, PrivShard, VerifiedSourceTree};
    let families = [ApiShard, PrivShard, CodeRecord, PgoPatricia, VerifiedSourceTree, LaunchDescriptor];
    assert_eq!(ExtentFamily::from_tag(0), None);
    assert_eq!(ExtentFamily::from_tag(7), None);
    let root = test_root();
    let mut writer = open(Sim::new(11, Faults::default()), 0, 1, &root);
    for (tag, family) in (1u8..=6).zip(families) {
        assert_eq!(family.tag(), tag);
        assert_eq!(ExtentFamily::from_tag(tag), Some(family));
        assert_eq!(family.kind(), if tag == 6 { ExtentKind::Metadata } else { ExtentKind::ReadOnly });
        let s = spec(family, b"same payload");
        let encoded = must_ok(s.encode(), "encode extent spec");
        assert_eq!(encoded.len(), 178);
        assert_eq!(encoded[..6], MANIFEST_MAGIC);
        let view = must_ok(UnifiedExtentManifest::decode(&encoded), "decode extent manifest");
        assert_eq!(view.header.mode, ExtentManifestMode::LocalStore);
        assert_eq!(view.header.role, ManifestRole::StoreBundle);
        assert_eq!(view.header.count, 1);
        assert_eq!(view.contract.len(), 72);
        let edge = must_some(view.entry(0), "manifest edge");
        assert_eq!(edge.extent, s.extent);
        assert!(!edge.startup);
        assert_eq!(must_ok(ExtentSpec::decode(&encoded), "decode extent spec"), s);
        let key = Key(ContentId(view.header.root));
        assert_eq!(must_ok(s.key(), "extent key"), key);
        assert_ne!(key, must_ok(ExtentSpec { schema: s.logical, ..s }.key(), "modified extent key"));
        assert_ne!(key, must_ok(ExtentSpec { logical: s.schema, ..s }.key(), "modified extent key"));
        assert_ne!(key, must_ok(spec(families[usize::from(tag % 6)], b"same payload").key(), "other family key"));
        for at in [56, 64, 96, 177] {
            let mut bad = encoded;
            bad[at] ^= 1;
            assert!(matches!(ExtentSpec::decode(&bad), Err(ExtentError::CorruptEnvelope)));
        }
        let admitted = must_ok(writer.admit_extent(NS, s, b"same payload"), "admit extent");
        assert_eq!(admitted.key(), key);
        assert_eq!(must_some(must_ok(writer.get_extent(key), "read extent"), "extent present").spec, s);
    }
}

#[test]
fn canonical_single_record_and_multi_record_stride() {
    let root = test_root();
    let par = ShuffledPar::from_seed(4, 13);
    assert_eq!(HEADER + EXTENT_ENVELOPE_HEAD_LEN, PAGE);
    for n in [0usize, 1, 15, 16, 16_383, 16_384, 16_385, 256 * 1024] {
        let payload = vec![0x37; n];
        let s = spec(ExtentFamily::ApiShard, &payload);
        let mut bytes = vec![0xa5; must_ok(segment_len(s), "segment length")];
        bytes[PAGE..PAGE + n].copy_from_slice(&payload);
        let (key, desc) = must_ok(seal_segment_in_place(NS, s, &mut bytes), "seal in place");
        assert_eq!(must_ok(check_segment(&bytes), "check segment"), desc);
        assert_eq!(must_ok(check_segment_par(&bytes, &par, &root), "check segment in parallel"), desc);
        let index = must_ok(usize::try_from(desc.index_at), "index offset");
        assert_eq!(index, crate::round_up(PAGE + n, 16));
        let entry = must_ok(Entry::decode(&bytes[index..]), "decode index entry");
        assert_eq!(entry.at, 128);
        assert_eq!(entry.key, key.0);
        assert_eq!(must_ok(usize::try_from(entry.len), "entry length"), EXTENT_ENVELOPE_HEAD_LEN + n);
        let row = Segment::of(&desc, must_ok(u64::try_from(bytes.len()), "segment length"));
        let mut canonical = Vec::new_in(&root);
        let reference = RecordRef { key: entry.key, tag: entry.tag };
        must_ok(seal_segment(NS, &[(reference, &bytes[HEADER..PAGE + n])], &mut canonical), "seal canonical segment");
        assert_eq!(canonical.as_slice(), bytes.as_slice());
        let record = &mut bytes[HEADER..PAGE + n];
        let loc = must_ok(ExtentLoc::from_record(&row, entry, record), "locate extent");
        assert_eq!(loc.spec, s);
        assert_eq!(loc.payload_at, STORE_EXTENT_ALIGNMENT);
        assert_eq!(&record[EXTENT_ENVELOPE_HEAD_LEN..], payload.as_slice());
        record[178] = 1;
        assert!(matches!(ExtentLoc::from_record(&row, entry, record), Err(ExtentError::CorruptEnvelope)));
        let stride = u64::from(must_some(record_len(s.extent.len, true), "record stride"));
        assert_eq!(stride % STORE_EXTENT_ALIGNMENT, 0);
        assert_eq!(stride, crate::round_up_u64(u64::from(entry.len), STORE_EXTENT_ALIGNMENT));
    }
    let mut s = spec(ExtentFamily::ApiShard, b"");
    s.extent.len = u64::MAX;
    assert!(matches!(segment_len(s), Err(ExtentError::LengthOverflow)));
    assert_eq!(record_len(u64::MAX, true), None);
    s.extent.len = 0;
    s.extent.alignment = 8;
    assert!(matches!(s.validate(), Err(ExtentError::Misaligned)));
    assert!(matches!(s.key(), Err(ExtentError::Misaligned)));
    s.extent.alignment = STORE_EXTENT_ALIGNMENT;
    s.extent.kind = ExtentKind::Metadata;
    assert!(matches!(s.validate(), Err(ExtentError::InvalidSpec)));
    assert!(matches!(s.key(), Err(ExtentError::InvalidSpec)));
}

#[test]
fn mixed_tier_merge_keeps_extents_together_and_aligned() {
    let root = test_root();
    let mut w = open(Sim::new(19, Faults::default()), 0, 1, &root);
    w.disable_auto_merge();
    let ordinary = Key(ContentId([18; 32]));
    must_ok(w.put(ordinary, NS, Tag(1), b"ordinary"), "put ordinary record");
    must_ok(w.commit_with(&[]), "commit records");
    with alloc = Alloc::of(&root) {
        let mut keys = cap::Vec::new();
        for n in [0usize, 1, 15, 16, 16_383, 16_384, 16_385] {
            let bytes = vec![0x44; n];
            let s = spec(ExtentFamily::CodeRecord, &bytes);
            keys.push((must_ok(w.admit_extent(NS, s, &bytes), "admit extent").key(), n));
        }
        assert!(must_ok(w.fold_tiered_slice(), "fold tier"));
        must_ok(w.commit_with(&[]), "commit records");
        must_ok(w.map_all_for_maintenance(), "map segments");
        let (id, _) = must_some(w.core().segments().into_iter().find(|&(_, count)| count > 1), "merged run");
        let (_, bytes) = must_some(w.core().segment(id), "merged segment");
        let run = must_ok(check_segment(must_some(bytes, "mapped run")), "check merged run");
        assert!(run.count > 1);
        assert!(must_ok(w.scrub(), "scrub store").is_empty());
        let mut reader = open(w.into_driver(), 1, 1, &root);
        let found = must_some(must_ok(reader.get(&ordinary), "read ordinary record"), "ordinary record present");
        assert_eq!(reader.got(found).bytes, b"ordinary");
        let mut beyond_first = false;
        for &(key, n) in keys.iter() {
            let got = must_some(must_ok(reader.get_extent(key), "read extent"), "extent present");
            beyond_first |= got.file_offset > STORE_EXTENT_ALIGNMENT;
            assert_eq!(got.file_offset % STORE_EXTENT_ALIGNMENT, 0);
            assert_eq!(got.bytes.len(), n);
            assert!(got.verify_bytes());
        }
        assert!(beyond_first);
    }
}

#[test]
fn all_three_lends_point_into_the_same_verified_map() {
    let root = test_root();
    let mut store = open(Sim::new(12, Faults::default()), 0, 1, &root);
    let payload = b"a borrowed extent";
    let s = spec(ExtentFamily::PrivShard, payload);
    let admitted = must_ok(store.admit_extent(NS, s, payload), "admit extent");
    let key = admitted.key();
    assert_eq!(admitted.payload_at(), STORE_EXTENT_ALIGNMENT);
    let got = must_some(must_ok(store.get_extent(key), "read extent"), "extent present");
    assert_eq!(got.file_offset, STORE_EXTENT_ALIGNMENT);
    assert_eq!(got.bytes, payload);
    assert!(got.verify_bytes());
    let ptr = got.bytes.as_ptr();
    let proof = got.proof;
    let (row, map) = must_some(store.core().segment(admitted.segment()), "admitted segment");
    assert_eq!(row.digest, admitted.segment_digest());
    let map = must_some(map, "mapped segment");
    assert_eq!(ptr, map[PAGE..].as_ptr());
    let index = must_ok(usize::try_from(row.index_at), "index offset");
    let entry = must_ok(Entry::decode(&map[index..]), "decode index entry");
    let loc = must_ok(ExtentLoc::from_record(&row, entry, &map[HEADER..PAGE + payload.len()]), "locate extent");
    assert_eq!(must_some(loc.checked_lend(map, proof), "verified lend").bytes.as_ptr(), ptr);
    let short = &map[..PAGE + payload.len() - 1];
    assert!(loc.checked_lend(short, proof).is_none());
    assert!(matches!(loc.lend(short, proof), Err(ExtentError::CorruptEnvelope)));
    let foreign = ExtentLoc { segment_digest: ContentId([0; 32]), ..loc };
    assert!(foreign.checked_lend(map, proof).is_none());
    assert!(matches!(foreign.lend(map, proof), Err(ExtentError::CorruptEnvelope)));
    let lent = Lent::new(store, &root);
    let mut snapshot = must_ok(lent.snapshot_in(&root), "open snapshot");
    let live = must_some(must_ok(lent.get_extent(key), "read extent"), "extent present").verified_bytes();
    let frozen = must_some(must_ok(snapshot.get_extent(key), "read extent"), "extent present").verified_bytes();
    for verified in [live, frozen] {
        assert_eq!(verified.bytes().as_ptr(), ptr);
        assert_eq!(verified.spec(), s);
        assert_eq!(verified.content_id(), s.extent.id);
        assert!(matches!(verified.code_record(), Err(ExtentError::InvalidSpec)));
    }
}

#[test]
fn extent_publication_preserves_the_next_root_transaction() {
    let root = test_root();
    let store = Lent::new(open(Sim::new(43, Faults::default()), 0, 1, &root), &root);
    let first = spec(ExtentFamily::CodeRecord, b"first");
    let key = must_ok(store.admit_extent(NS, first, b"first"), "admit extent").key();
    must_ok(store.root("code", &[key]), "stage root");
    must_ok(store.commit(), "commit root");
    assert!(matches!(store.rely_root("code", super::format::NEVER), super::Renewed::Fresh(_)));
    let before = store.generation();
    let second = spec(ExtentFamily::CodeRecord, b"second");
    let next = must_ok(store.admit_extent(NS, second, b"second"), "admit extent").key();
    assert!(store.generation() > before);
    assert!(store.has_pending_roots());
    assert!(!store.needs_commit());
    must_ok(store.root("next", &[next]), "stage root");
    assert!(store.needs_commit());
    must_ok(store.commit(), "commit root");
    assert!(!store.has_pending_roots());
    assert!(!store.needs_commit());
}

#[test]
fn detached_payload_cannot_rebind_a_verified_extent() {
    let root = test_root();
    let mut store = open(Sim::new(42, Faults::default()), 0, 1, &root);
    let s = spec(ExtentFamily::CodeRecord, b"original");
    let receipt = must_ok(store.admit_extent(NS, s, b"original"), "admit extent");
    let got = must_some(must_ok(store.get_extent(receipt.key()), "read extent"), "extent present");
    let mut detached = *got;
    detached.bytes = b"replaced";
    detached.spec = spec(ExtentFamily::CodeRecord, detached.bytes);
    let verified = got.verified_bytes();
    assert_ne!(verified.bytes(), detached.bytes);
    assert_ne!(verified.content_id(), detached.spec.extent.id);
    assert_eq!(verified.bytes(), b"original");
    assert!(core::ptr::eq(must_ok(verified.code_record(), "verified code record").bytes(), verified.bytes()));
    assert_eq!(verified.content_id(), s.extent.id);
}

// Subtract runs differing only in payload length. This removes the fixed-size BZEX01
// metadata, directory and commit hashes from the thread's blaze-ids byte counter.
fn hash_cost(n: usize) -> [u64; 4] {
    // Freeze the worker contribution so only this thread's hash meter advances.
    let io = Io::sim(13);
    let cx = must_ok(io.cx(Duration::MAX, bstd::mem::TASK_FRAME), "simulated worker");
    let tally = cx.on_worker(|worker| *worker.meter());
    let hashed = || Brief::now(&tally).get(Field::Hashed);
    let root = test_root();
    let payload = vec![31; n];
    let s = spec(ExtentFamily::CodeRecord, &payload);
    let mut w = open(Sim::new(13, Faults::default()), 0, 1, &root);
    let before = hashed();
    let admitted = must_ok(w.admit_extent(NS, s, &payload), "admit extent");
    let admission = hashed() - before;
    let check_mapped = |store: &mut Driven<Sim, &Frame>| {
        let got = must_some(must_ok(store.get_extent(admitted.key()), "read extent"), "extent present");
        let verified = got.verified_bytes();
        assert_eq!(verified.bytes(), payload.as_slice());
        assert_eq!(verified.content_id(), s.extent.id);
        let ptr = verified.bytes().as_ptr();
        let (_, map) = must_some(store.core().segment(admitted.segment()), "admitted segment");
        assert_eq!(ptr, must_some(map, "mapped segment")[PAGE..].as_ptr());
    };
    let before = hashed();
    for _ in 0..4 {
        check_mapped(&mut w);
    }
    let repeat = hashed() - before;
    let before = hashed();
    let mut r = open(w.into_driver(), 1, 1, &root);
    check_mapped(&mut r);
    let same = hashed() - before;
    assert_eq!(r.core().checks().full, 0);
    r.set_commit_durability(super::CommitDurability::Full);
    assert!(must_ok(r.seal_foreground(), "seal foreground"));
    let mut disk = r.into_driver();
    disk.crash();
    let before = hashed();
    let mut next = open(disk, 2, 2, &root);
    check_mapped(&mut next);
    let sealed = hashed() - before;
    assert_eq!(next.core().checks().full, 0);
    [admission, repeat, same, sealed]
}

#[test]
fn admission_hashes_one_extent_and_one_blps_prefix_and_reads_hash_no_payload() {
    let [admit, repeat, same, sealed] = hash_cost(PAGE);
    assert_eq!(hash_cost(2 * PAGE), [admit + 2 * STORE_EXTENT_ALIGNMENT, repeat, same, sealed]);
}

#[test]
fn unknown_and_different_boot_check_the_unsealed_segment_once() {
    for (from, to) in [(0, 0), (3, 4)] {
        let root = test_root();
        let mut w = open(Sim::new(14, Faults::default()), 0, from, &root);
        let s = spec(ExtentFamily::ApiShard, b"tail");
        let key = must_ok(w.admit_extent(NS, s, b"tail"), "admit extent").key();
        let mut reader = open(w.into_driver(), 1, to, &root);
        for _ in 0..3 {
            assert_eq!(must_some(must_ok(reader.get_extent(key), "read extent"), "extent present").bytes, b"tail");
            assert_eq!(reader.core().checks().full, 1);
        }
    }
}

#[test]
fn directory_hit_maps_only_the_extent_even_after_ordinary_commits() {
    for unrelated in [0u8, 32] {
        let root = test_root();
        let mut w = open(Sim::new(15, Faults::default()), 0, 1, &root);
        w.disable_auto_merge();
        let s = spec(ExtentFamily::PgoPatricia, b"tree");
        let key = must_ok(w.admit_extent(NS, s, b"tree"), "admit extent").key();
        for i in 0..unrelated {
            must_ok(w.put(Key(ContentId([i; 32])), NS, Tag(1), &[i]), "put ordinary record");
            must_ok(w.commit_with(&[]), "commit records");
        }
        let mut r = open(w.into_driver(), 1, 1, &root);
        assert_eq!(r.mapped_of_named(), (0, u32::from(unrelated) + 1));
        let before = r.probes().probes;
        for _ in 0..8 {
            assert_eq!(must_some(must_ok(r.get_extent(key), "read extent"), "extent present").bytes, b"tree");
        }
        assert_eq!(r.mapped_of_named().0, 1);
        assert!(r.probes().probes - before <= 8);
    }
}

#[test]
fn missing_torn_or_foreign_directory_cannot_supply_a_value() {
    let root = test_root();
    let file = must_some(FileName::new("plain/extents"), "extent directory name");
    let mut other = open(Sim::new(16, Faults::default()), 0, 1, &root);
    let foreign = must_ok(other.admit_extent(NS, spec(ExtentFamily::ApiShard, b"other"), b"other"), "admit extent").key();
    let foreign_bytes = other.driver().contents(&file);
    assert!(!foreign_bytes.is_empty());
    for damage in 0..3 {
        let mut w = open(Sim::new(17, Faults::default()), 0, 1, &root);
        let key = must_ok(w.admit_extent(NS, spec(ExtentFamily::ApiShard, b"local"), b"local"), "admit extent").key();
        let mut sim = w.into_driver();
        if damage == 0 {
            sim.delete(&file);
        } else if damage == 1 {
            let mut bytes = sim.contents(&file);
            let end = must_some(bytes.last_mut(), "nonempty directory");
            *end ^= 1;
            sim.change(&file, &bytes);
        } else {
            sim.change(&file, &foreign_bytes);
        }
        let mut reader = open(sim, 1, 1, &root);
        assert!(must_ok(reader.get_extent(foreign), "read extent").is_none());
        assert_eq!(must_some(must_ok(reader.get_extent(key), "read extent"), "extent present").bytes, b"local");
    }
}

// Observe the exact buffer Sim handed to Driven before any producer code runs.
struct Watched<'a> {
    sim: Sim,
    write_base: &'a Cell<usize>,
    private: Option<FileName>,
    refused: Option<Completion>,
    refuse: bool,
    staging: Option<Staging>,
}

#[derive(Default)]
struct Staging {
    allocated: u64,
    payload_end: u64,
    pairs: usize,
    syncing: Option<blaze_core::Tag>,
    synced: bool,
    flip: bool,
}

impl Driver for Watched<'_> {
    fn submit(&mut self, effects: &mut Vec<Effect>) {
        let mut pair = false;
        if let Some(stage) = &mut self.staging {
            for effect in effects.iter() {
                if let Effect::Truncate { file, len, .. } = effect {
                    if file.as_str().contains("/stage-") {
                        assert_eq!(*len, 0);
                        assert!(!self.sim.exists(file), "reused another writer's private file");
                        // A prior boot could have left a longer file at this name.
                        self.sim.change(file, &vec![0xa5; 8 * PAGE]);
                        self.private = Some(file.share());
                    }
                } else if let Effect::Allocate { file, len, .. } = effect {
                    if file.as_str().contains("/stage-") {
                        assert_eq!(self.private.as_ref(), Some(file));
                        assert!(self.sim.contents(file).is_empty());
                        assert_eq!(stage.allocated, 0);
                        stage.allocated = *len;
                    }
                } else if let Effect::Sync { file, tag } = effect {
                    if Some(file) == self.private.as_ref() {
                        assert_eq!(stage.pairs, 2);
                        stage.syncing = Some(*tag);
                    }
                } else if let Effect::Lock { file, .. } = effect {
                    if file.as_str().ends_with("/flip") {
                        assert!(stage.synced, "flip requested before the private sync completed");
                        stage.flip = true;
                    }
                }
            }
            if let [
                Effect::WriteAt { file, at, bytes, tag },
                Effect::WriteAt { file: second, at: next, bytes: rest, tag: other },
            ] = effects.as_slice() {
                if Some(file) == self.private.as_ref() {
                    assert!(!stage.flip && !stage.synced);
                    assert_eq!(file, second);
                    assert_ne!(tag, other);
                    let end = *at + must_ok(u64::try_from(bytes.len()), "write length");
                    let limit = *next + must_ok(u64::try_from(rest.len()), "write length");
                    assert!(!bytes.is_empty() && !rest.is_empty());
                    if stage.pairs == 0 {
                        assert_eq!(must_ok(u64::try_from(self.sim.contents(file).len()), "allocated length"), stage.allocated);
                        assert_eq!(*at, STORE_EXTENT_ALIGNMENT);
                        assert_eq!(end, *next);
                        stage.payload_end = limit;
                    } else {
                        assert_eq!(*at, 0);
                        assert_eq!(end, STORE_EXTENT_ALIGNMENT);
                        assert_eq!(*next, stage.payload_end);
                        assert_eq!(limit, stage.allocated);
                    }
                    stage.pairs += 1;
                    pair = true;
                }
            }
        }
        effects.retain(|effect| {
            if let Effect::MapWrite { file, tag, .. } = effect {
                self.private = Some(file.share());
                if self.refuse {
                    self.refused = Some(Completion { tag: *tag, done: Done::Failed(IoError("MapWrite unsupported".into())) });
                    return false;
                }
            }
            true
        });
        self.sim.submit(effects);
        if pair {
            assert_eq!(self.sim.in_flight(), 2, "both disjoint writes must be outstanding before polling");
        }
    }

    fn poll(&mut self, out: &mut Vec<Completion>, until: Deadline) -> usize {
        if let Some(completion) = self.refused.take() {
            out.push(completion);
            return 1;
        }
        let first = out.len();
        let n = self.sim.poll(out, until);
        for completion in &mut out[first..] {
            if let Some(stage) = &mut self.staging {
                if stage.syncing == Some(completion.tag) {
                    assert!(matches!(completion.done, Done::Synced));
                    stage.synced = true;
                    stage.syncing = None;
                }
            }
            if let Done::MappedWrite(map) = &mut completion.done {
                self.write_base.set(map.bytes_mut().as_ptr().addr());
            }
        }
        n
    }

    fn in_flight(&self) -> usize {
        self.sim.in_flight() + usize::from(self.refused.is_some())
    }

    fn now(&self) -> Duration {
        self.sim.now()
    }

    fn wall_ns(&self) -> u64 {
        self.sim.wall_ns()
    }

    fn boot(&self) -> Result<blaze_core::Boot, blaze_core::NoBoot> {
        self.sim.boot()
    }
}

#[test]
fn producer_writes_the_mapping_or_abandons_without_publishing() {
    let root = test_root();
    let base = Cell::new(0);
    let driver = Watched {
        sim: Sim::new(18, Faults::default()), write_base: &base, private: None, refused: None, refuse: false, staging: None,
    };
    let mut w = must_ok(Driven::with(driver, Path::new("/sim"), cfg(0, 1, &root), &root), "open watched store");
    let s = spec(ExtentFamily::VerifiedSourceTree, b"bytes");
    let before = w.core().generation();
    let failed = w.write_extent(NS, s, |dest| {
        dest[0] = b'b';
        Err(ExtentError::InvalidSpec)
    });
    assert!(matches!(failed, Err(ExtentError::InvalidSpec)));
    let d = w.driver();
    assert!(!d.sim.exists(must_some(d.private.as_ref(), "private file")));
    assert!(matches!(w.write_extent(NS, s, |dest| {
        dest.fill(0);
        Ok(())
    }), Err(ExtentError::DigestMismatch)));
    let d = w.driver();
    assert!(!d.sim.exists(must_some(d.private.as_ref(), "private file")));
    d.refuse = true;
    let refused = w.write_extent(NS, s, |_| panic!("producer ran without a mapping"));
    assert!(matches!(refused, Err(ExtentError::Store(blaze_keyed::store::StoreError::Io {
        doing: "mapping a private extent", error, ..
    })) if error.contains("MapWrite unsupported")));
    assert_eq!(w.core().generation(), before);
    assert!(must_ok(w.get_extent(must_ok(s.key(), "extent key")), "look up failed extent").is_none());
    // A borrowed payload must never request MapWrite, even below one page.
    w.driver().private = None;
    let tiny = must_ok(w.admit_extent(NS, spec(ExtentFamily::ApiShard, b"x"), b"x"), "admit extent");
    assert!(w.driver().private.is_none());
    assert_eq!(must_some(must_ok(w.get_extent(tiny.key()), "read extent"), "extent present").bytes, b"x");
    w.driver().refuse = false;
    let admitted = must_ok(w.write_extent(NS, s, |dest| {
        assert_eq!(dest.as_ptr().addr(), base.get() + PAGE);
        dest.copy_from_slice(b"bytes");
        Ok(())
    }), "write mapped extent");
    assert_eq!(must_some(must_ok(w.get_extent(admitted.key()), "read extent"), "extent present").bytes, b"bytes");
}

#[test]
fn disjoint_extent_writes_overlap_before_the_flip_lock() {
    let root = test_root();
    let base = Cell::new(0);
    let driver = Watched {
        sim: Sim::new(23, Faults::default()), write_base: &base, private: None, refused: None, refuse: false, staging: None,
    };
    let mut writer = must_ok(Driven::with(driver, Path::new("/sim"), cfg(1, 1, &root), &root), "open watched store");
    let mut previous = None;
    for n in [PAGE, PAGE + 1, 4 * PAGE + 37] {
        let data: Vec<u8> = (0..n).map(|i| i.to_le_bytes()[0]).collect();
        let record = spec(ExtentFamily::CodeRecord, &data);
        writer.driver().staging = Some(Staging::default());
        let receipt = must_ok(writer.admit_extent(NS, record, &data), "admit extent");
        let observed = must_some(writer.driver().staging.take(), "staging observations");
        assert!(observed.flip && observed.synced);
        assert_eq!(observed.pairs, 2);
        let private = must_some(writer.driver().private.take(), "private file");
        assert_ne!(previous.as_ref(), Some(&private));
        previous = Some(private);
        let file = writer.core().segment_file(receipt.segment());
        let stored = writer.driver().sim.contents(&file);
        assert_eq!(must_ok(check_segment(&stored), "check segment").digest, receipt.segment_digest());
        assert_eq!(must_some(must_ok(writer.get_extent(receipt.key()), "read extent"), "extent present").bytes, data.as_slice());
    }
}

#[test]
fn same_process_writers_keep_private_files_disjoint() {
    let root = test_root();
    let base = Cell::new(0);
    let driver = Watched {
        sim: Sim::new(24, Faults::default()), write_base: &base, private: None, refused: None, refuse: false, staging: None,
    };
    let mut first = must_ok(Driven::with(driver, Path::new("/sim"), cfg(1, 1, &root), &root), "open watched store");
    first.set_pid(42);
    first.driver().staging = Some(Staging::default());
    // Stop after Sim synced the first private file but before the flip.
    first.cut(Some(super::driven::Cut::After(PRIVATE_SYNC)));
    let data = vec![0x41; PAGE];
    let record = spec(ExtentFamily::ApiShard, &data);
    assert!(matches!(first.admit_extent(NS, record, &data),
        Err(ExtentError::Store(blaze_keyed::store::StoreError::Unfinished { .. }))));
    let mut driver = first.into_driver();
    let stage = must_some(driver.staging.take(), "staging observations");
    assert!(stage.synced && !stage.flip);
    let private = must_some(driver.private.take(), "private file");
    let original = driver.sim.contents(&private);
    assert_eq!(&original[PAGE..2 * PAGE], data.as_slice());

    // A separate handle has the same PID, configuration nonce and first local ticket.
    let mut second = must_ok(Driven::with(driver, Path::new("/sim"), cfg(1, 1, &root), &root), "open watched store");
    second.set_pid(42);
    second.driver().staging = Some(Staging::default());
    let other = vec![0x42; PAGE + 1];
    let receipt = must_ok(second.admit_extent(NS, spec(ExtentFamily::ApiShard, &other), &other), "admit extent");
    assert_ne!(second.driver().private.as_ref(), Some(&private));
    assert_eq!(second.driver().sim.contents(&private), original);
    assert!(must_ok(second.get_extent(must_ok(record.key(), "first extent key")), "look up unpublished extent").is_none());
    assert_eq!(must_some(must_ok(second.get_extent(receipt.key()), "read extent"), "extent present").bytes, other.as_slice());
}

#[test]
fn a_well_framed_wrong_location_cannot_redirect_a_read() {
    let root = test_root();
    let mut writer = open(Sim::new(20, Faults::default()), 0, 1, &root);
    let one = must_ok(writer.admit_extent(NS, spec(ExtentFamily::ApiShard, b"one"), b"one"), "admit extent");
    let two = must_ok(writer.admit_extent(NS, spec(ExtentFamily::ApiShard, b"two"), b"two"), "admit extent");
    let wrong = ExtentLoc {
        segment: two.segment(),
        segment_digest: two.segment_digest(),
        record_at: two.record_at(),
        payload_at: two.payload_at(),
        payload_len: two.payload_len(),
        spec: one.spec(),
    };
    let frame = super::extent_frames::encode(
        writer.core().generation(), writer.core().segment_set_checksum(), core::iter::once((one.key(), wrong)),
    );
    writer.driver().change(&must_some(FileName::new("plain/extents"), "extent directory name"), &frame);
    let mut reader = open(writer.into_driver(), 1, 1, &root);
    assert_eq!(must_some(must_ok(reader.get_extent(one.key()), "read extent"), "extent present").bytes, b"one");
    assert_eq!(must_some(must_ok(reader.get_extent(two.key()), "read extent"), "extent present").bytes, b"two");
}

mod recovery;
