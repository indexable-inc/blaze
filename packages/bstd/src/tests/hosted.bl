use super::{path, root, world, write_synced};
use crate::blobs::{BlobId, Blobs, BlobsKind};

#[test]
fn blobs_are_kept_under_what_they_are_and_checked_as_they_are_read() {
    let io = world(7);
    let cx = root(&io);
    let dir = io.need_fs().expect("a file tree").open_dir(&cx, &path("objects")).expect("a directory");
    let blobs = Blobs::beneath(&dir);
    let id = blobs.put_synced(&cx, b"some bytes").expect("a put");
    assert_eq!(id, BlobId::of(b"some bytes"));
    let mut read = cx.bytes();
    assert_eq!(blobs.get(&cx, &id, &mut read).expect("a get"), Some(10));
    assert_eq!(read.as_slice(), b"some bytes");
    assert!(blobs.has(&cx, &id).expect("a has"));
    assert_eq!(blobs.list(&cx, cx.frame()).expect("a list").as_slice(), [id]);
    assert_eq!(blobs.get(&cx, &BlobId::of(b"other"), &mut read).expect("a get"), None);
    // Bytes under an id that are not its are refused, and nothing of them is handed back.
    write_synced(&cx, &dir, &path(&id.to_string()), b"tampered").expect("a write behind the store's back");
    let corrupt = blobs.read_only().get(&cx, &id, &mut read).expect_err("the bytes are not the blob");
    assert_eq!(corrupt.kind, BlobsKind::Corrupt { found: BlobId::of(b"tampered") });
    assert_eq!(read.as_slice(), b"some bytes");
    blobs.delete_synced(&cx, &id).expect("a delete");
    assert!(!blobs.has(&cx, &id).expect("a has"));
}
