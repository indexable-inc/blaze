//! The effects of blaze-core that bstd has no call of its own for yet, each through bstd's
//! `Io` in a simulated world: what it completes with, which files it is recorded as naming,
//! and what the disk's ledger counts for it. `Io`, the ledger and `Pending` each match on
//! every `Effect` or `Done` with no catch-all, so an effect added to blaze-core fails bstd's
//! build until it has an arm in each; this file is where that arm's behaviour is then shown.
//!
//! - [`Effect::Barrier`]: orders what was written before what is written after, with no wait
//!   for the device's flush. The ledger counts a write-back and no flush, and the file is
//!   written out, so a clone after it forces nothing.
//! - [`Effect::Prewarm`]: asks the page cache to read ahead in a file what it holds of
//!   another. The simulation has no page cache: nothing is read, written or changed, both
//!   files are named, and a file that is not there fails.

use blaze_core::{Done, Effect, FileName};

use super::{root, world};
use crate::{Cx, Plant, io::Io};

fn name(raw: &str) -> FileName {
    FileName::new(raw).expect("a test's name is a name of blaze-core's")
}

/// `bytes` appended to `file`, not flushed.
fn append(io: &Io, cx: &Cx, file: &FileName, bytes: &[u8]) {
    // clone: the effect's name of the file, a refcount. alloc: the effect owns its bytes.
    let done = io.call(cx, |tag| Effect::Append { file: file.clone(), bytes: bytes.to_vec(), tag });
    assert!(matches!(done, Ok(Done::Appended)), "an append of {file}: {done:?}");
}

/// The bytes a clone of `file` forces out, in a world where `before` ran after an append of
/// three bytes to it.
fn forced_by_a_clone_after(seed: u64, before: impl FnOnce(&Io, &Cx, &FileName)) -> u64 {
    let io = world(seed, Plant::None);
    let cx = root(&io);
    let file = name("data/log");
    append(&io, &cx, &file, b"abc");
    before(&io, &cx, &file);
    let was = io.disk().expect("a simulated disk").forced_writeback;
    // clone: the effect's name of the file, a refcount.
    let done = io.call(&cx, |tag| Effect::Clone { from: file.clone(), to: name("data/copy"), tag });
    assert!(matches!(done, Ok(Done::Cloned)), "a clone of {file}: {done:?}");
    io.disk().expect("a simulated disk").forced_writeback - was
}

#[test]
fn a_barrier_orders_a_file_without_a_flush() {
    let io = world(31, Plant::None);
    let cx = root(&io);
    let file = name("data/log");
    append(&io, &cx, &file, b"abc");
    let before = io.disk().expect("a simulated disk");
    io.record();
    // clone: the effect's name of the file, a refcount.
    let done = io.call(&cx, |tag| Effect::Barrier { file: file.clone(), tag });
    assert!(matches!(done, Ok(Done::Ordered)), "a barrier: {done:?}");
    let after = io.disk().expect("a simulated disk");
    assert_eq!(
        (after.writebacks - before.writebacks, after.flushes, after.device_waits, after.written),
        (1, before.flushes, before.device_waits, before.written),
        "a barrier is a write-back: no flush, no wait for the device, no byte written"
    );
    assert_eq!(io.touched(), [(file, true)], "a barrier names its file");
    // The cause shown by removing it: the same clone with no barrier forces the three bytes.
    let barrier = |io: &Io, cx: &Cx, file: &FileName| {
        // clone: the effect's name of the file, a refcount.
        let done = io.call(cx, |tag| Effect::Barrier { file: file.clone(), tag });
        assert!(matches!(done, Ok(Done::Ordered)), "a barrier: {done:?}");
    };
    assert_eq!(forced_by_a_clone_after(32, barrier), 0, "the barrier wrote the file out");
    assert_eq!(forced_by_a_clone_after(32, |_, _, _| {}), 3, "with no barrier the clone does");
}

#[test]
fn a_prewarm_names_two_files_and_changes_nothing() {
    let io = world(33, Plant::None);
    let cx = root(&io);
    let (like, file) = (name("data/old"), name("data/new"));
    append(&io, &cx, &like, b"old image");
    append(&io, &cx, &file, b"new image");
    let before = io.disk().expect("a simulated disk");
    io.record();
    // clone: the effect's names of the files, refcounts.
    let done = io.call(&cx, |tag| Effect::Prewarm { like: like.clone(), file: file.clone(), tag });
    assert!(
        matches!(done, Ok(Done::Prewarmed { bytes: 0 })),
        "the simulation has no page cache, so nothing is asked for: {done:?}"
    );
    assert_eq!(io.disk().expect("a simulated disk"), before, "a hint: the ledger counts nothing");
    // clone: the expected names, refcounts.
    assert_eq!(io.touched(), [(like.clone(), false), (file.clone(), false)]);
    // A file like one that is not there holds nothing of it: 0 bytes, no failure.
    // clone: the effect's name of the file, a refcount.
    let fresh = io.call(&cx, |tag| Effect::Prewarm { like: name("data/never"), file: file.clone(), tag });
    assert!(matches!(fresh, Ok(Done::Prewarmed { bytes: 0 })), "the first file at a path: {fresh:?}");
    // The file to read ahead in has to be there.
    let missing = io.call(&cx, |tag| Effect::Prewarm { like, file: name("data/none"), tag });
    assert!(matches!(missing, Ok(Done::Failed(_))), "a prewarm of no file: {missing:?}");
}

#[test]
fn publish_bytes_unsynced_emits_single_write_unsynced_effect() {
    use crate::fs::{Content, Durable, FsKind, How};
    let io = world(34, Plant::None);
    let cx = root(&io);
    let dir = io.need_fs().expect("fs").open_dir(&cx, &super::path("data")).expect("dir");
    let before = io.disk().expect("sim disk");
    io.record();
    io.asked();
    let published = dir
        .publish(&cx, &super::path("item.bin"), Content::bytes(b"hello-world"), Durable::No)
        .expect("unsynced bytes publish");
    let asked = io.asked();
    assert_eq!(published.how, How::Written);
    assert_eq!(asked.len(), 1, "expected single WriteUnsynced effect, got {asked:?}");
    assert!(
        matches!(&asked[0], Effect::WriteUnsynced { file, bytes, .. } if file.as_str() == "data/item.bin" && bytes == b"hello-world"),
        "unexpected effect: {:?}",
        asked[0]
    );
    let after = io.disk().expect("sim disk");
    assert_eq!(after.written - before.written, 11);
    assert_eq!((after.flushes, after.device_waits), (before.flushes, before.device_waits));
    let mut got = cx.bytes();
    dir.read_all(&cx, &super::path("item.bin"), &mut got).expect("read");
    assert_eq!(got.as_slice(), b"hello-world");

    // Quota is enforced before submitting `Effect::WriteUnsynced`.
    let limited = dir.quota(4);
    let over = limited
        .publish(&cx, &super::path("too-big.bin"), Content::bytes(b"12345"), Durable::No)
        .expect_err("over quota");
    assert!(matches!(over.kind, FsKind::OverQuota(_)), "{over}");
    assert!(dir.stat(&cx, &super::path("too-big.bin")).expect("stat").is_none());
}

#[test]
fn prewarm_and_read_advise_via_bstd_fs() {
    use crate::fs::{Content, Durable, FsOp};
    let io = world(35, Plant::None);
    let cx = root(&io);
    let dir = io.need_fs().expect("fs").open_dir(&cx, &super::path("data")).expect("dir");
    dir.publish(&cx, &super::path("old.bin"), Content::bytes(b"old-image"), Durable::No).expect("old");
    dir.publish(&cx, &super::path("new.bin"), Content::bytes(b"new-image"), Durable::No).expect("new");
    let ro = dir.read_only();

    io.record();
    let warmed = ro.prewarm(&cx, &super::path("new.bin"), &super::path("old.bin")).expect("prewarm");
    assert_eq!(warmed, 0);
    assert_eq!(ro.prewarm(&cx, &super::path("new.bin"), &super::path("absent.bin")).expect("prewarm missing like"), 0);
    let missing_prewarm = ro.prewarm(&cx, &super::path("missing.bin"), &super::path("old.bin")).expect_err("missing target");
    assert_eq!(missing_prewarm.op, FsOp::Prewarm);

    ro.read_advise(&cx, &super::path("new.bin"), 0, 9).expect("dir read_advise");
    let file = ro.open(&cx, &super::path("new.bin")).expect("open read");
    file.read_advise(&cx, 0, 9).expect("file read_advise");
    let missing_advise = ro.read_advise(&cx, &super::path("missing.bin"), 0, 4).expect_err("missing read_advise");
    assert_eq!(missing_advise.op, FsOp::ReadAdvise);
    // Read-only hints never record write touches.
    let touched = io.touched();
    assert!(touched.iter().all(|(_, changes)| !changes), "hints must not mark write touches: {touched:?}");
}

#[test]
fn preallocate_and_punch_hole_via_bstd_fs() {
    use crate::fs::{Durable, FsKind, FsOp, Unsynced};
    let io = world(36, Plant::None);
    let cx = root(&io);
    let dir = io.need_fs().expect("fs").open_dir(&cx, &super::path("data")).expect("dir");

    // Preallocate through Dir and File, never shrinking an existing file.
    dir.preallocate(&cx, &super::path("slab.bin"), 8192).expect("dir preallocate");
    assert_eq!(dir.stat(&cx, &super::path("slab.bin")).expect("stat").expect("exists").len, 8192);
    dir.preallocate(&cx, &super::path("slab.bin"), 1024).expect("preallocate smaller does not shrink");
    assert_eq!(dir.stat(&cx, &super::path("slab.bin")).expect("stat").expect("exists").len, 8192);

    // Fill with non-zero bytes, then punch a 4 KiB hole at offset 4096.
    let file = match dir.open(&cx, &super::path("slab.bin")) {
        Ok(f) => f,
        Err(e) => panic!("open slab: {e}"),
    };
    let wrote = file.write_at(&cx, 0, &vec![0x7Au8; 8192], Durable::No);
    let pre = file.preallocate(&cx, 12_288);
    let hole = file.punch_hole(&cx, 4096, 4096);
    let closed = file.close_unsynced(Unsynced::No);
    wrote.expect("write");
    pre.expect("file preallocate");
    hole.expect("file punch_hole");
    closed.expect("close");

    let mut got = cx.bytes();
    dir.read_all(&cx, &super::path("slab.bin"), &mut got).expect("read slab");
    assert_eq!(got.len(), 12_288);
    assert!(got.as_slice()[..4096].iter().all(|&b| b == 0x7A));
    assert!(got.as_slice()[4096..8192].iter().all(|&b| b == 0), "punched hole must read back zeros");
    assert!(got.as_slice()[8192..].iter().all(|&b| b == 0));

    // Dir::punch_hole works on existing file and errors on missing file.
    dir.punch_hole(&cx, &super::path("slab.bin"), 0, 4096).expect("dir punch_hole");
    let mut after = cx.bytes();
    dir.read_all(&cx, &super::path("slab.bin"), &mut after).expect("read after dir punch_hole");
    assert!(after.as_slice()[..4096].iter().all(|&b| b == 0));
    let missing = dir.punch_hole(&cx, &super::path("absent.bin"), 0, 4096).expect_err("missing punch_hole");
    assert_eq!(missing.op, FsOp::PunchHole);

    // Quota is enforced on preallocate.
    let tight = dir.quota(512);
    let over = tight.preallocate(&cx, &super::path("over.bin"), 4096).expect_err("over quota");
    assert!(matches!(over.kind, FsKind::OverQuota(_)), "{over}");
}

#[test]
fn swap_exchanges_files_and_tracks_dirty_and_stale_flushed() {
    use crate::fs::{Content, Durable, FsKind, FsOp};
    let io = world(37, Plant::None);
    let cx = root(&io);
    let dir = io.need_fs().expect("fs").open_dir(&cx, &super::path("data")).expect("dir");

    let flushed_a = dir.publish_synced(&cx, &super::path("a"), Content::bytes(b"alpha-flushed")).expect("pub a").file;
    dir.publish(&cx, &super::path("b"), Content::bytes(b"beta-dirty"), Durable::No).expect("pub b");
    assert!(!flushed_a.is_stale());

    // Swap `a` and `b` with Durable::No: contents exchange and `flushed_a` becomes stale.
    dir.swap(&cx, &super::path("a"), &super::path("b"), Durable::No).expect("swap no");
    assert!(flushed_a.is_stale(), "swapping `a` must invalidate prior Flushed handle");
    let stale_err = flushed_a.clone_to(&cx, &dir, &super::path("bad-clone")).expect_err("stale clone refused");
    assert!(matches!(stale_err.kind, FsKind::Stale { .. }), "{stale_err}");

    let mut buf_a = cx.bytes();
    let mut buf_b = cx.bytes();
    dir.read_all(&cx, &super::path("a"), &mut buf_a).expect("read a");
    dir.read_all(&cx, &super::path("b"), &mut buf_b).expect("read b");
    assert_eq!(buf_a.as_slice(), b"beta-dirty");
    assert_eq!(buf_b.as_slice(), b"alpha-flushed");

    // Swap back with Durable::Barrier (emits barriers, zero device_waits).
    let before_barrier = io.disk().expect("sim disk");
    dir.swap(&cx, &super::path("a"), &super::path("b"), Durable::Barrier).expect("swap barrier");
    let after_barrier = io.disk().expect("sim disk");
    assert_eq!(after_barrier.device_waits, before_barrier.device_waits);
    assert_eq!(after_barrier.writebacks - before_barrier.writebacks, 2);

    // Swap across distinct subdirectories with Durable::Yes syncs both parent directories.
    dir.publish_synced(&cx, &super::path("d1/x"), Content::bytes(b"xxx")).expect("d1/x");
    dir.publish_synced(&cx, &super::path("d2/y"), Content::bytes(b"yyy")).expect("d2/y");
    let before_sync = io.disk().expect("sim disk");
    dir.swap(&cx, &super::path("d1/x"), &super::path("d2/y"), Durable::Yes).expect("swap synced");
    let after_sync = io.disk().expect("sim disk");
    assert_eq!(after_sync.name_syncs - before_sync.name_syncs, 2);

    let missing = dir.swap(&cx, &super::path("a"), &super::path("missing"), Durable::No).expect_err("missing swap");
    assert_eq!(missing.op, FsOp::Swap);
}

#[test]
fn write_many_at_gathers_chunks_and_respects_durability_and_quota() {
    use crate::fs::{Durable, FsKind, Unsynced};
    let io = world(38, Plant::None);
    let cx = root(&io);
    let dir = io.need_fs().expect("fs").open_dir(&cx, &super::path("data")).expect("dir");
    let file = match dir.create(&cx, &super::path("gathered.bin")) {
        Ok(f) => f,
        Err(e) => panic!("create: {e}"),
    };
    let before = io.disk().expect("sim disk");
    let n1 = file.write_many_at_unsynced(
        &cx,
        0,
        vec![b"head-".to_vec(), Vec::new(), b"mid-".to_vec()],
        Unsynced::No,
    );
    let n2 = file.write_many_at(&cx, 9, vec![b"tail!".to_vec()], Durable::Barrier);
    let closed = file.close_barrier(&cx);
    assert_eq!(n1.expect("write_many_at_unsynced"), 9);
    assert_eq!(n2.expect("write_many_at barrier"), 5);
    let written = closed.expect("close_barrier");
    written.barrier(&cx).expect("written barrier");
    let after = io.disk().expect("sim disk");
    assert_eq!(after.written - before.written, 14);
    assert_eq!(after.device_waits, before.device_waits);
    assert_eq!(after.writebacks - before.writebacks, 3);

    let mut got = cx.bytes();
    dir.read_all(&cx, &super::path("gathered.bin"), &mut got).expect("read gathered");
    assert_eq!(got.as_slice(), b"head-mid-tail!");

    // Quota enforced on write_many_at.
    let tight = dir.quota(4);
    let tf = match tight.create(&cx, &super::path("q.bin")) {
        Ok(f) => f,
        Err(e) => panic!("create q: {e}"),
    };
    let over = tf.write_many_at(&cx, 0, vec![b"123".to_vec(), b"45".to_vec()], Durable::No);
    let _ = tf.close_unsynced(Unsynced::No);
    assert!(matches!(over, Err(ref e) if matches!(e.kind, FsKind::OverQuota(_))), "{over:?}");
}

#[test]
fn over_file_preallocates_and_discards_holes() {
    use blaze_core::planted::NoPlant;
    use crate::block::{Aligned, AlignedMut, Block, BlockSize, Blocks, Lba, OverFile};
    use crate::fs::Durable;

    let io = world(39, Plant::None);
    let cx = root(&io);
    let dir = io.need_fs().expect("fs").open_dir(&cx, &super::path("blk")).expect("dir");
    io.record();
    io.asked();
    let device = match OverFile::create(&cx, &dir, &super::path("dev.img"), Blocks(16)) {
        Ok(device) => device,
        Err(error) => panic!("OverFile::create: {error}"),
    };
    let create_asked = io.asked();
    assert!(
        create_asked.iter().any(|e| matches!(e, Effect::Allocate { len: 8192, .. })),
        "OverFile::create must preallocate via Effect::Allocate: {create_asked:?}"
    );
    let mut blk = Block::new(device, NoPlant);
    let mut page = AlignedMut::in_frame(cx.frame(), Blocks(1), BlockSize::PAGE, "block page").expect("aligned");
    page.bytes_mut().fill(0xCD);
    blk.write(&cx, Lba(0), page.as_aligned(), Durable::Barrier).expect("barrier write");
    blk.write(&cx, Lba(8), page.as_aligned(), Durable::Yes).expect("synced write");

    // Discard first 4 KiB (8 logical sectors) via Effect::Discard (`OverFile::discard`).
    io.asked();
    blk.discard(&cx, Lba(0), Blocks(8)).expect("OverFile::discard");
    let discard_asked = io.asked();
    assert!(
        matches!(discard_asked.as_slice(), [Effect::Discard { offset: 0, len: 4096, .. }]),
        "OverFile::discard must emit Effect::Discard: {discard_asked:?}"
    );
    let mut read_back = AlignedMut::in_frame(cx.frame(), Blocks(2), BlockSize::PAGE, "read back").expect("aligned");
    blk.read(&cx, Lba(0), read_back.as_aligned_mut_reborrow()).expect("read back");
    assert!(read_back.bytes()[..4096].iter().all(|&b| b == 0), "discarded page reads as zeros");
    assert!(read_back.bytes()[4096..].iter().all(|&b| b == 0xCD), "untouched page keeps data");
    blk.into_device().close(&cx).expect("close");
    let _ = Aligned::new(read_back.bytes(), BlockSize::PAGE).expect("aligned");
}
