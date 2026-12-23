use std::{num::NonZero, time::Duration};

use super::{path, root, world};
use crate::{
    blobs::{Blobs, BlobsKind},
    fs::{Dir, ReadWrite, Unsynced},
    io::Io,
    kv::{Key, Kv},
    local::{Pair, pair},
};

fn data(io: &Io) -> (crate::Cx, Dir<ReadWrite>) {
    let cx = root(io);
    let dir = io.need_fs().expect("a file tree").open_dir(&cx, &path("data")).expect("a directory");
    (cx, dir)
}

#[test]
fn unsynced_stores_do_not_wait_for_the_device() {
    let io = world(7);
    let (cx, dir) = data(&io);
    let kv = Kv::beneath(&dir.subdir(&path("kv")));
    kv.put_unsynced(&cx, &Key::new("k").expect("a key"), b"v", Unsynced::No).expect("a put");
    kv.delete_unsynced(&cx, &Key::new("k").expect("a key"), Unsynced::No).expect("a delete");
    let blobs = Blobs::beneath(&dir.subdir(&path("blobs")));
    let id = blobs.put_unsynced(&cx, b"blob", Unsynced::No).expect("a put");
    blobs.delete_unsynced(&cx, &id, Unsynced::No).expect("a delete");
    let counts = io.disk().expect("a simulated disk");
    assert_eq!((counts.device_waits, counts.flushes, counts.name_syncs), (0, 0, 0), "an _unsynced call asked the device");
}

#[test]
fn a_blob_torn_by_a_crash_is_refused_not_handed_back() {
    let mut torn = 0;
    for seed in 0..64 {
        let io = world(seed);
        let (cx, dir) = data(&io);
        let blobs = Blobs::beneath(&dir);
        let id = blobs.put_unsynced(&cx, &[5; 200], Unsynced::No).expect("a put");
        assert!(io.crash());
        let mut into = cx.bytes();
        match blobs.get(&cx, &id, &mut into) {
            Ok(None) => {}
            Ok(Some(read)) => assert_eq!((read, into.as_slice()), (200, &[5u8; 200][..]), "seed {seed}"),
            Err(error) => {
                assert!(matches!(error.kind, BlobsKind::Corrupt { .. }), "seed {seed}: {error}");
                assert!(into.is_empty(), "seed {seed}: bytes of a torn blob were handed back");
                torn += 1;
            }
        }
    }
    assert!(torn > 0, "no crash of 64 tore an unsynced blob");
}

#[test]
fn a_local_pair_has_the_capacity_it_was_given_and_write_all_says_how_far_it_got() {
    let io = world(15);
    let cx = root(&io);
    let clock = io.need_clock().expect("a clock");
    let Pair { first, second } = pair("explicit", NonZero::new(4).expect("a capacity"));
    let short = cx.until(clock.after(Duration::from_millis(1)));
    let stopped = first.write_all(&short, b"0123456").expect_err("seven bytes do not fit four");
    assert_eq!(stopped.moved, 4);
    let mut into = cx.bytes();
    assert_eq!(second.read(&cx, 16, &mut into).expect("a read"), 4);
    assert_eq!(into.as_slice(), b"0123");
    first.finish(&cx);
    second.finish(&cx);
}
