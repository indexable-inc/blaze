use super::{path, root, world};
use crate::{Key, Kv, blobs::{Blobs, BlobsKind}};
use blaze_runtime::{Cx, fs::{Dir, ReadWrite, Unsynced}, io::Io};

fn data(io: &Io) -> (Cx, Dir<ReadWrite>) {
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
