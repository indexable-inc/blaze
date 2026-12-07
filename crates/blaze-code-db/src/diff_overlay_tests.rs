//! Public CodeDb and source-tree tests for the differential overlay.
#![blaze::driver]
#![allow(blaze::std_use, reason = "The performance test measures elapsed wall-clock time")]

extern crate std;

use core::str;
use std::time::Instant;

use blaze_item_merkle::ItemKind;
use blaze_own::cap::CompactVec;
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{BrandedAlloc, DropWith, Erased, LinearGuard, with_brand};
use blaze_sim::{Config, check};
use blaze_surface::Edition;
use blaze_world::Tree;
use bstd::block::{Blocks, SimBlockIo};

use crate::diff_overlay::OverlayWork;
use crate::{
    CodeDb, CodeDbConfig, CodeDbTx, DeltaKind, IngestOpts, RustFile, SnapshotDigest,
    WorkspaceFile, derive_item_key, import_workspace,
};

const EDIT_WARMUP: usize = 8;
const EDIT_SAMPLES: usize = 17;

#[test]
fn diff_overlay_one_edit_over_10_000_files() {
    let small = measure_single_file_edits(100, true);
    let large = measure_single_file_edits(10_000, false);
    // The counters below enforce constant work. The warmed median is a coarse
    // wall-clock guard with room for JIT tiering and scheduling on busy hosts.
    assert!(large <= 8 * small + 500_000 && large < 25_000_000,
        "median edit latency: 100 files {small} ns, 10,000 files {large} ns");
}

fn measure_single_file_edits(file_count: usize, compare_fresh_import: bool) -> u128 {
    let counting = Counting::new(TestHeap);
    let median_ns = with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let erased = Erased::new(alloc.alloc());
        let cap = erased.handle();
        let io = SimBlockIo::new_4k(Blocks(512), 1, &counting).unwrap();
        let mut db = LinearGuard::new(CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).unwrap(), |db| {
            let _io = db.free(&alloc);
        });
        let mut paths = LinearGuard::new(CompactVec::new(), |v: CompactVec<[u8; 9]>| v.drop_with(cap));
        for i in 0..file_count {
            let mut path = *b"f0000.txt";
            let mut digits = i;
            for byte in path[1..5].iter_mut().rev() {
                *byte += (digits % 10) as u8;
                digits /= 10;
            }
            with alloc = cap { paths.try_push(path) }.unwrap();
        }
        let mut files = LinearGuard::new(CompactVec::new(), |v: CompactVec<WorkspaceFile<'_>>| v.drop_with(cap));
        for path in paths.as_slice() {
            with alloc = cap { files.try_push(WorkspaceFile {
                crate_name: "demo",
                rel_path: str::from_utf8(path).unwrap(),
                bytes: b"old",
            }) }.unwrap();
        }
        let mut tx = LinearGuard::new(db.begin_tx(), |tx| tx.abort(&alloc));
        import_workspace(&mut tx, files.as_slice(), IngestOpts::DEFAULT, &alloc).unwrap();
        db.commit_tx(LinearGuard::dismiss(tx), &alloc).unwrap();
        let base = LinearGuard::new(db.open_base_tree(&alloc).unwrap(), |base| base.free(&alloc));
        assert_eq!(base.file_count(), file_count);
        let middle = file_count / 2;
        let path = files.as_slice()[middle].rel_path;

        let mut overlay = LinearGuard::new(base.overlay(), |overlay| overlay.free(&alloc));
        overlay.put(path, b"new", None, &alloc).unwrap();
        assert_eq!(*overlay.work(), OverlayWork { base_lookups: 1, hash_updates: 2, drained_rows: 0 });
        assert_eq!(overlay.dirty_len(), 1);
        assert_eq!(Tree::file(&*overlay, path), Some(b"new".as_slice()));
        assert_eq!(base.lookup(path), Some(b"old".as_slice()));
        assert_ne!(overlay.root(), base.root());
        assert_eq!(overlay.drain_delta(|delta| {
            assert_eq!(delta.path, path);
            assert_eq!(delta.kind, DeltaKind::Modify);
            assert!(delta.contributions().map(|change| change.multiplicity()).eq([-1, 1]));
            assert!(delta.items.is_empty());
        }, &alloc), 1);
        assert_eq!(*overlay.work(), OverlayWork { base_lookups: 1, hash_updates: 2, drained_rows: 1 });

        let mut samples_ns = [0; EDIT_SAMPLES];
        for i in 0..(EDIT_WARMUP + EDIT_SAMPLES) {
            let path = files.as_slice()[(i % EDIT_SAMPLES) * file_count / EDIT_SAMPLES].rel_path;
            let mut sample = LinearGuard::new(base.overlay(), |overlay| overlay.free(&alloc));
            // Warm this call site before measuring, including any lazy JIT work.
            let start = Instant::now();
            sample.put(path, b"new", None, &alloc).unwrap();
            let ns = start.elapsed().as_nanos();
            if i >= EDIT_WARMUP {
                samples_ns[i - EDIT_WARMUP] = ns;
            }
            assert_eq!(*sample.work(), OverlayWork { base_lookups: 1, hash_updates: 2, drained_rows: 0 });
            assert_eq!(sample.drain_delta(|_| {}, &alloc), 1);
            assert_eq!(*sample.work(), OverlayWork { base_lookups: 1, hash_updates: 2, drained_rows: 1 });
            sample.delete(path, &alloc).unwrap();
            assert_eq!(*sample.work(), OverlayWork { base_lookups: 2, hash_updates: 3, drained_rows: 1 });
            assert_eq!(sample.drain_delta(|delta| assert_eq!(delta.kind, DeltaKind::Delete), &alloc), 1);
            assert_eq!(sample.drain_delta(|_| panic!("empty drain emitted a row"), &alloc), 0);
            assert_eq!(*sample.work(), OverlayWork { base_lookups: 2, hash_updates: 3, drained_rows: 2 });
        }
        samples_ns.sort_unstable();

        let mut tx = LinearGuard::new(db.begin_tx(), |tx| tx.abort(&alloc));
        let flushed = overlay.flush_to_snapshot(&mut db, &mut tx, &alloc).unwrap();
        assert_eq!(db.head_snapshot(), base.snapshot_digest());
        assert_eq!(db.commit_tx(LinearGuard::dismiss(tx), &alloc).unwrap(), flushed);
        let flushed_tree = LinearGuard::new(db.open_base_tree(&alloc).unwrap(), |base| base.free(&alloc));
        assert_eq!(flushed_tree.file_count(), file_count);
        assert_eq!(overlay.root(), flushed_tree.root());
        for (i, file) in files.as_slice().iter().enumerate() {
            let expected = if i == middle { b"new".as_slice() } else { file.bytes };
            assert_eq!(flushed_tree.lookup(file.rel_path), Some(expected), "{}", file.rel_path);
        }

        // Check equivalence with a fresh import on the small fixture. The large
        // fixture already rebuilds the root from the committed snapshot above.
        if compare_fresh_import {
            files.as_mut_slice()[middle].bytes = b"new";
            let mut tx = LinearGuard::new(CodeDbTx::begin(SnapshotDigest::EMPTY), |tx| tx.abort(&alloc));
            import_workspace(&mut tx, files.as_slice(), IngestOpts::DEFAULT, &alloc).unwrap();
            db.commit_tx(LinearGuard::dismiss(tx), &alloc).unwrap();
            let fresh = LinearGuard::new(db.open_base_tree(&alloc).unwrap(), |base| base.free(&alloc));
            assert_eq!(overlay.root(), fresh.root());
        }
        samples_ns[EDIT_SAMPLES / 2]
    });
    counting.assert_empty();
    median_ns
}

#[test]
fn diff_overlay_dst_matches_reference() {
    const PATHS: [&str; 4] = ["a.txt", "b.txt", "c.txt", "d.txt"];
    const BASE: [Option<&[u8]>; 4] = [Some(b"base"), Some(b"base"), None, None];
    let files: [[Option<&[u8]>; 4]; 4] =
        core::array::from_fn(|i| [None, Some(b"red".as_slice()), Some(b"blue".as_slice()), BASE[i]]);
    // The oracle still sums every live path at each step. Each path and content
    // pair has a fixed contribution, so expand its digest once for all cases.
    let contributions: [[[u8; 2048]; 4]; 4] = core::array::from_fn(|i| {
        files[i].map(|bytes| expanded_contribution(PATHS[i], bytes))
    });
    let counting = Counting::new(TestHeap);
    check(Config::cases(64), |tape| {
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let io = SimBlockIo::new_4k(Blocks(128), 1, &counting).unwrap();
            let mut db = LinearGuard::new(CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).unwrap(), |db| {
                let _io = db.free(&alloc);
            });
            let mut tx = LinearGuard::new(db.begin_tx(), |tx| tx.abort(&alloc));
            for path in &PATHS[..2] {
                tx.put_asset(path, b"base", &alloc).unwrap();
            }
            db.commit_tx(LinearGuard::dismiss(tx), &alloc).unwrap();
            let base = LinearGuard::new(db.open_base_tree(&alloc).unwrap(), |base| base.free(&alloc));
            let mut overlay = LinearGuard::new(base.overlay(), |overlay| overlay.free(&alloc));
            let mut reference = BASE;
            let mut drained = BASE;
            let mut edits = [3; 4];
            for _ in 0..tape.range(1..33, "steps") {
                let index = tape.range(0..4, "path") as usize;
                edits[index] = tape.range(0..4, "edit") as usize;
                let next = files[index][edits[index]];
                match next {
                    Some(bytes) => overlay.put(PATHS[index], bytes, None, &alloc).unwrap(),
                    None => overlay.delete(PATHS[index], &alloc).unwrap(),
                }
                reference[index] = next;
                for (i, path) in PATHS.iter().enumerate() {
                    assert_eq!(Tree::file(&*overlay, path), reference[i]);
                }
                assert_eq!(overlay.dirty_len(), (0..4).filter(|&i| reference[i] != BASE[i]).count());
                assert_eq!(overlay.root().to_bytes(), reference_root(&contributions, &edits));
                if tape.bool("drain") {
                    let mut seen = [false; 4];
                    overlay.drain_delta(|delta| {
                        let i = PATHS.iter().position(|&path| path == delta.path).unwrap();
                        assert_ne!(reference[i], drained[i]);
                        assert!(!seen[i]);
                        seen[i] = true;
                        let kind = match (drained[i], reference[i]) {
                            (None, Some(_)) => DeltaKind::Insert,
                            (Some(_), None) => DeltaKind::Delete,
                            _ => DeltaKind::Modify,
                        };
                        assert_eq!(delta.kind, kind);
                        assert_eq!(delta.before, overlay_digest_for_oracle(delta.path, drained[i]));
                        assert_eq!(delta.after, overlay_digest_for_oracle(delta.path, reference[i]));
                        assert!(delta.items.is_empty());
                    }, &alloc);
                    assert_eq!(seen, core::array::from_fn(|i| reference[i] != drained[i]));
                    drained = reference;
                }
            }
            let mut tx = LinearGuard::new(db.begin_tx(), |tx| tx.abort(&alloc));
            overlay.flush_to_snapshot(&mut db, &mut tx, &alloc).unwrap();
            db.commit_tx(LinearGuard::dismiss(tx), &alloc).unwrap();
            let flushed = LinearGuard::new(db.open_base_tree(&alloc).unwrap(), |base| base.free(&alloc));
            assert_eq!(overlay.root(), flushed.root());
            for (i, path) in PATHS.iter().enumerate() {
                assert_eq!(flushed.lookup(path), reference[i]);
            }
            let mut tx = LinearGuard::new(db.begin_tx(), |tx| tx.abort(&alloc));
            tx.set_head_snapshot(base.snapshot_digest());
            db.commit_tx(LinearGuard::dismiss(tx), &alloc).unwrap();
            for (i, path) in PATHS.iter().enumerate() {
                match BASE[i] {
                    Some(bytes) => overlay.put(path, bytes, None, &alloc).unwrap(),
                    None => overlay.delete(path, &alloc).unwrap(),
                }
            }
            assert_eq!(overlay.root(), base.root());
            assert_eq!(overlay.dirty_len(), 0);
            overlay.drain_delta(|_| {}, &alloc);
            overlay.put("a.txt", b"temporary", None, &alloc).unwrap();
            overlay.put("a.txt", b"base", None, &alloc).unwrap();
            assert_eq!(overlay.drain_delta(|_| panic!("reverted edit leaked into delta"), &alloc), 0);
            assert_eq!(overlay.root(), base.root());
        });
        counting.assert_empty();
    });
}

#[test]
fn diff_overlay_rust_item_stream_and_flush() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = SimBlockIo::new_4k(Blocks(256), 1, &counting).unwrap();
        let mut db = LinearGuard::new(CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).unwrap(), |db| {
            let _io = db.free(&alloc);
        });
        let path = "src/lib.rs";
        let old = b"pub fn keep() -> u8 { 1 }\npub fn gone() {}\n";
        let new = b"pub fn keep() -> u8 { 2 }\npub fn added() {}\n";
        let opts = IngestOpts { preserve_origin_map: true, ..IngestOpts::DEFAULT };
        let mut tx = LinearGuard::new(db.begin_tx(), |tx| tx.abort(&alloc));
        import_workspace(&mut tx, &[WorkspaceFile { crate_name: "demo", rel_path: path, bytes: old }], opts, &alloc).unwrap();
        db.commit_tx(LinearGuard::dismiss(tx), &alloc).unwrap();
        let base = LinearGuard::new(db.open_base_tree(&alloc).unwrap(), |base| base.free(&alloc));
        let mut overlay = LinearGuard::new(base.overlay(), |overlay| overlay.free(&alloc));
        let rust = Some(RustFile { crate_name: "demo", edition: Edition::E2024 });
        let keep = derive_item_key("demo", path, ItemKind::Fn, "keep", 0);
        let gone = derive_item_key("demo", path, ItemKind::Fn, "gone", 0);
        let added = derive_item_key("demo", path, ItemKind::Fn, "added", 0);
        let before = overlay.item_digest(path, keep).unwrap();
        overlay.put(path, new, rust, &alloc).unwrap();
        let after = overlay.item_digest(path, keep).unwrap();
        assert_eq!(before.surface, after.surface);
        assert_ne!(before.body, after.body);
        assert_eq!(overlay.drain_delta(|delta| {
            assert_eq!(delta.kind, DeltaKind::Modify);
            assert_eq!(delta.items.len(), 3);
            for item in delta.items {
                match item.key {
                    key if key == keep => assert_eq!((item.before, item.after), (Some(before), Some(after))),
                    key if key == gone => assert!(item.before.is_some() && item.after.is_none()),
                    key if key == added => assert!(item.before.is_none() && item.after.is_some()),
                    key => panic!("unexpected item {key:?}"),
                }
            }
        }, &alloc), 1);
        let mut tx = LinearGuard::new(db.begin_tx(), |tx| tx.abort(&alloc));
        overlay.flush_to_snapshot(&mut db, &mut tx, &alloc).unwrap();
        db.commit_tx(LinearGuard::dismiss(tx), &alloc).unwrap();
        let flushed = LinearGuard::new(db.open_base_tree(&alloc).unwrap(), |base| base.free(&alloc));
        assert_eq!(flushed.lookup(path), Some(new.as_slice()));
        assert_eq!(overlay.root(), flushed.root());
        overlay.put(path, old, rust, &alloc).unwrap();
        assert_eq!(overlay.root(), base.root());
        assert_eq!(overlay.dirty_len(), 0);
    });
    counting.assert_empty();
}

fn expanded_contribution(path: &str, bytes: Option<&[u8]>) -> [u8; 2048] {
    let mut expanded = [0; 2048];
    if let Some(key) = overlay_digest_for_oracle(path, bytes) {
        let mut hash = blaze_blake3::Hasher::new();
        hash.update(&key);
        hash.finalize_xof().fill(&mut expanded);
    }
    expanded
}

fn reference_root(contributions: &[[[u8; 2048]; 4]; 4], edits: &[usize; 4]) -> [u8; 2048] {
    let mut total = [0; 2048];
    for (path_contributions, &edit) in contributions.iter().zip(edits) {
        let expanded = &path_contributions[edit];
        for (sum, add) in total.chunks_exact_mut(2).zip(expanded.chunks_exact(2)) {
            let lane = u16::from_le_bytes([sum[0], sum[1]]);
            sum.copy_from_slice(&lane.wrapping_add(u16::from_le_bytes([add[0], add[1]])).to_le_bytes());
        }
    }
    total
}

fn overlay_digest_for_oracle(path: &str, bytes: Option<&[u8]>) -> Option<[u8; 32]> {
    bytes.map(|bytes| {
        let mut hash = blaze_blake3::Hasher::new_derive_key("blaze-code-db source contribution v1");
        hash.update(&blaze_blake3::hash(path.as_bytes()));
        hash.update(&[0]);
        hash.update(bytes);
        hash.finalize()
    })
}
