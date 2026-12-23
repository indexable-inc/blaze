use core::sync::atomic::AtomicBool;

use super::{
    LockFault, LockStep, NativeRootDir, SharedBoundedRead, open_and_try_lock_beneath,
    publish_under_lock_sync, read_bounded_under_lock_sync, std,
};

/// Exercise Darwin's flag validation on real descriptors, including the missing-parent retry.
#[test]
fn darwin_lock_publish_read_rejects_symlinks() {
    let tid = blaze_sys::posix::thread::thread_id();
    let dir = std::path::PathBuf::from(std::format!(".runtime-darwin-lock-{tid}"));
    std::fs::create_dir(&dir).expect("create fresh root");
    let root = NativeRootDir::open(&dir, blaze_own::testing::heap().shared()).expect("pin root");
    let lock = open_and_try_lock_beneath(&root, "refs/head.lock").expect("open lock").expect("uncontended");
    let cancelled = AtomicBool::new(false);
    publish_under_lock_sync(&root, "refs/head", b"main", false, &cancelled).expect("publish ref");
    let read = |path: &str| read_bounded_under_lock_sync(&root, path, 4, false, &cancelled);
    assert!(matches!(read("refs/head").expect("read ref"), SharedBoundedRead::Whole(bytes) if bytes.as_slice() == b"main"));

    // Both links point at existing targets, so following either would succeed.
    std::os::unix::fs::symlink("refs", dir.join("alias")).expect("directory link");
    std::os::unix::fs::symlink("head", dir.join("refs/link")).expect("file link");
    let refused = |step| LockFault::Os { step, errno: blaze_sys::Errno::Loop };
    assert_eq!(open_and_try_lock_beneath(&root, "alias/new.lock").err(), Some(refused(LockStep::OpenParent)));
    assert_eq!(open_and_try_lock_beneath(&root, "refs/link").err(), Some(refused(LockStep::OpenLockFile)));
    assert_eq!(read("alias/head").err(), Some(refused(LockStep::OpenReadParent)));
    assert_eq!(read("refs/link").err(), Some(refused(LockStep::OpenReadFile)));
    drop((lock, root));
    std::fs::remove_dir_all(dir).expect("remove test root");
}
