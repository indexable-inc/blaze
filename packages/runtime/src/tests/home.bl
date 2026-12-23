//! The user's home as a second tree (`Fs::home`): natively a driver over the home, wherever it
//! is relative to the start folder; in the simulation a folder beneath its one root. A home
//! that is not absolute, has `.` or `..` in it, or has a file where the folder should be, is a
//! typed `HomeError` naming the home.

use std::sync::Arc;

use super::{path, root, write_synced};
use crate::{
    fs::{FsKind, HomeWhy},
    io::{Io, Limits, NativeWorld, SimWorld},
};

/// A home outside the start folder, natively: a file written through the home's folder lands
/// at `<home>/.blaze/<name>` on the real disk, and nothing under the start folder.
#[test]
fn a_native_home_outside_the_start_folder_is_written() {
    let base = std::env::temp_dir().join(std::format!("runtime-home-{}", std::process::id()));
    let (start, home) = (base.join("proj"), base.join("home"));
    std::fs::create_dir_all(&start).expect("the start folder is made");
    std::fs::create_dir_all(&home).expect("the home is made");
    let io = Io::native(NativeWorld {
        root: &start,
        threads: 1,
        env: crate::env::Vars::given(Vec::new()),
        args: crate::args::ArgList::given(Vec::new()),
        host_name: Arc::from(""),
        seed: Some(7),
        above: 0,
        limits: Limits::USUAL,
    })
    .expect("a native world");
    let cx = root(&io);
    let fs = io.need_fs().expect("fs");
    let home_text = home.to_str().expect("a UTF-8 temporary path");
    let dir = fs.home(&cx, home_text, &path(blaze_paths::ROOT)).expect("the home's folder");
    write_synced(&cx, &dir, &path("shared/x"), b"made").expect("a file in the home's folder");
    assert_eq!(std::fs::read(home.join(blaze_paths::ROOT).join("shared/x")).expect("the file is on the disk"), b"made");
    assert!(!start.join(blaze_paths::ROOT).exists(), "nothing was written under the start folder");

    // A file where the folder should be: refused, naming the home.
    std::fs::write(home.join("plain"), b"").expect("a plain file");
    let refused = fs.home(&cx, home_text, &path("plain")).expect_err("a file is not a folder");
    assert_eq!(refused.home, home_text);
    assert!(matches!(refused.why, HomeWhy::Fs(ref error) if error.kind == FsKind::NotADirectory), "{refused}");
    assert!(std::format!("{refused}").contains(home_text), "{refused}");

    let relative = fs.home(&cx, "home/x", &path(".blaze")).expect_err("a relative home");
    assert_eq!(relative.why, HomeWhy::NotAbsolute);
    let dotted = fs.home(&cx, "/tmp/../etc", &path(".blaze")).expect_err("a dotted home");
    assert_eq!(dotted.why, HomeWhy::Dotted);
    drop(dir);
    std::fs::remove_dir_all(&base).expect("the test's folder is removed");
}

/// In the simulation the home is a folder beneath its root, apart from the project's folder;
/// a file in the way is the same typed refusal.
#[test]
fn a_simulated_home_is_a_folder_beneath_the_root() {
    let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
    let cx = root(&io);
    let fs = io.need_fs().expect("fs");
    let dir = fs.home(&cx, "/home/sim", &path(blaze_paths::ROOT)).expect("the home's folder");
    write_synced(&cx, &dir, &path("x"), b"made").expect("a file in the home's folder");
    let sim_x = std::format!("home/sim/{}/x", blaze_paths::ROOT);
    let seen = fs.root().stat(&cx, &path(&sim_x)).expect("a stat");
    assert!(seen.is_some_and(|meta| meta.len == 4), "the file is at {sim_x}: {seen:?}");
    let other_root = std::format!("home/other/{}", blaze_paths::ROOT);
    write_synced(&cx, &fs.root(), &path(&other_root), b"in the way").expect("a file in the way");
    let refused = fs.home(&cx, "/home/other", &path(blaze_paths::ROOT)).expect_err("a file is not a folder");
    assert!(matches!(refused.why, HomeWhy::Fs(ref error) if error.kind == FsKind::NotADirectory), "{refused}");
}

/// Issue #1617: on macOS, `Fs::home` accepts a clean `0700` `BLAZE_HOME` directory and refuses one
/// carrying an extended ACL (`ACL_TYPE_EXTENDED`) with an actionable `chmod -N` fix hint.
#[cfg(target_os = "macos")]
#[test]
fn a_native_home_with_macos_extended_acl_is_refused_with_hint() {
    use std::os::unix::fs::PermissionsExt as _;

    let base = std::env::temp_dir().join(std::format!("runtime-home-acl-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let (start, home) = (base.join("proj"), base.join("home"));
    let blaze_dir = home.join(blaze_paths::ROOT);
    std::fs::create_dir_all(&start).expect("start");
    std::fs::create_dir_all(&blaze_dir).expect("blaze dir");
    std::fs::set_permissions(&blaze_dir, std::fs::Permissions::from_mode(0o700)).expect("0700");

    let io = Io::native(NativeWorld {
        root: &start,
        threads: 1,
        env: crate::env::Vars::given(Vec::new()),
        args: crate::args::ArgList::given(Vec::new()),
        host_name: Arc::from(""),
        seed: Some(9),
        above: 0,
        limits: Limits::USUAL,
    })
    .expect("native world");
    let cx = root(&io);
    let fs = io.need_fs().expect("fs");
    let home_text = home.to_str().expect("utf8");

    // Clean 0700 dir passes.
    let dir = fs.private_home(&cx, home_text, &path(blaze_paths::ROOT)).expect("clean 0700 BLAZE_HOME passes");
    drop(dir);

    // Add a macOS extended ACL entry: must be refused with actionable `chmod -N` hint.
    let added = std::process::Command::new("/bin/chmod")
        .args(["+a", "everyone allow list"])
        .arg(&blaze_dir)
        .status()
        .expect("run /bin/chmod +a");
    assert!(added.success(), "/bin/chmod +a failed: {added}");

    let refused = fs.private_home(&cx, home_text, &path(blaze_paths::ROOT)).expect_err("extended ACL must be refused");
    assert!(
        matches!(refused.why, HomeWhy::NotPrivate { access: blaze_core::Access::ExtendedAcl, .. }),
        "expected NotPrivate(ExtendedAcl), got: {refused:?}"
    );
    let msg = std::format!("{refused}");
    assert!(msg.contains("chmod -N"), "expected actionable chmod -N hint in: {msg}");

    // Clearing the ACL makes `Fs::home` succeed again.
    let cleared = std::process::Command::new("/bin/chmod")
        .arg("-N")
        .arg(&blaze_dir)
        .status()
        .expect("run /bin/chmod -N");
    assert!(cleared.success(), "/bin/chmod -N failed: {cleared}");
    fs.home(&cx, home_text, &path(blaze_paths::ROOT)).expect("BLAZE_HOME passes after chmod -N");

    std::fs::remove_dir_all(&base).expect("cleanup");
}
