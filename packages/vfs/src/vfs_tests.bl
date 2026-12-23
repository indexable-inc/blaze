use alloc::string::String;
use alloc::vec::Vec;
use core::time::Duration;

use super::{
    FileKind, FileSystem, FsError, MAX_NAME_LEN, MAX_PATH_LEN, MemFs, OsFs, OverlayFs,
    ReadOnlyFileSystem, ReadOnlyFs, SubtreeFs, VfsPath, VfsPathBuf, VfsPathError,
};
use crate::block_fs::BlockFs;
use blaze_runtime::io::Io;
use blaze_runtime::mem::TASK_FRAME;
use blaze_storage::{SimBlockVol, TimeTravelVolume};

fn p(raw: &str) -> VfsPath<'_> {
    VfsPath::parse(raw).expect("valid test VfsPath")
}

/// Shared VFS contract suite executed verbatim against EVERY [`FileSystem`] implementation:
/// `MemFs`, `BlockFs<SimBlockVol>`, `SubtreeFs<&mut BlockFs<SimBlockVol>>`,
/// `OverlayFs<BlockFs<SimBlockVol>, MemFs>`, and `OsFs` (native temp dir).
fn run_vfs_conformance<F: FileSystem>(fs: &mut F) {
    // 1. Root invariants.
    let root_meta = fs.stat(VfsPath::ROOT).expect("stat root");
    assert_eq!(root_meta.kind, FileKind::Dir);
    assert!(fs.exists(VfsPath::ROOT).expect("root exists"));
    assert!(matches!(fs.remove_dir(VfsPath::ROOT), Err(FsError::InvalidOperation(_))));
    assert!(matches!(fs.remove_dir_all(VfsPath::ROOT), Err(FsError::InvalidOperation(_))));
    assert!(matches!(fs.rename(VfsPath::ROOT, p("x")), Err(FsError::InvalidOperation(_))));
    assert_eq!(fs.create_dir(VfsPath::ROOT), Err(FsError::AlreadyExists));
    assert_eq!(fs.write_all(VfsPath::ROOT, b"nope"), Err(FsError::IsADirectory));

    // 2. Basic write_all, read_all, stat, overwrite shrink & grow.
    assert!(!fs.exists(p("hello.txt")).expect("exists missing"));
    assert_eq!(fs.stat(p("hello.txt")), Err(FsError::NotFound));
    fs.write_all(p("hello.txt"), b"hello world!").expect("write_all");
    assert!(fs.exists(p("hello.txt")).expect("exists present"));
    let m1 = fs.stat(p("hello.txt")).expect("stat hello");
    assert_eq!(m1.kind, FileKind::File);
    assert_eq!(m1.size, 12);
    assert_eq!(fs.read_all(p("hello.txt")).expect("read_all"), b"hello world!");

    // Overwrite with shorter payload and grow via truncate to confirm zero stale tail bytes.
    fs.write_all(p("hello.txt"), b"hi").expect("overwrite shorter");
    assert_eq!(fs.read_all(p("hello.txt")).expect("read shorter"), b"hi");
    fs.truncate(p("hello.txt"), 6).expect("truncate grow");
    assert_eq!(fs.read_all(p("hello.txt")).expect("read grown"), b"hi\0\0\0\0");
    fs.truncate(p("hello.txt"), 1).expect("truncate shrink");
    assert_eq!(fs.read_all(p("hello.txt")).expect("read shrunk"), b"h");

    // 3. Positional write_file (middle overwrite, sparse gap) & read_file.
    fs.write_file(p("sparse.bin"), 8, b"ABCD").expect("sparse write_file");
    assert_eq!(fs.stat(p("sparse.bin")).expect("stat sparse").size, 12);
    assert_eq!(
        fs.read_all(p("sparse.bin")).expect("read sparse"),
        b"\0\0\0\0\0\0\0\0ABCD"
    );
    fs.write_file(p("sparse.bin"), 2, b"XY").expect("middle write_file");
    assert_eq!(
        fs.read_all(p("sparse.bin")).expect("read patched"),
        b"\0\0XY\0\0\0\0ABCD"
    );
    let mut slice_buf = [0u8; 4];
    assert_eq!(fs.read_file(p("sparse.bin"), 8, &mut slice_buf).expect("read_file"), 4);
    assert_eq!(&slice_buf, b"ABCD");
    assert_eq!(fs.read_file(p("sparse.bin"), 100, &mut slice_buf).expect("read past eof"), 0);

    // 4. Directories: create_dir, create_dir_all, parent checks, sorted read_dir.
    assert_eq!(fs.create_dir(p("missing/child")), Err(FsError::NotFound));
    assert_eq!(fs.write_all(p("missing/file"), b"x"), Err(FsError::NotFound));
    assert_eq!(fs.create_dir(p("hello.txt/child")), Err(FsError::NotADirectory));
    fs.create_dir(p("alpha")).expect("create_dir alpha");
    assert_eq!(fs.create_dir(p("alpha")), Err(FsError::AlreadyExists));
    fs.create_dir_all(p("alpha/beta/gamma")).expect("create_dir_all");
    fs.create_dir_all(p("alpha/beta/gamma")).expect("create_dir_all idempotent");
    assert_eq!(fs.create_dir_all(p("hello.txt/sub")), Err(FsError::NotADirectory));

    fs.write_all(p("alpha/beta/gamma/leaf.txt"), b"deep-leaf").expect("write deep");
    fs.write_all(p("alpha/z.txt"), b"z").expect("write z");
    fs.write_all(p("alpha/a.txt"), b"a").expect("write a");

    let alpha_entries = fs.read_dir(p("alpha")).expect("read_dir alpha");
    let names: Vec<&str> = alpha_entries.iter().map(|e| e.name.as_str()).collect();
    assert_eq!(names, ["a.txt", "beta", "z.txt"]);
    assert_eq!(alpha_entries[0].kind, FileKind::File);
    assert_eq!(alpha_entries[1].kind, FileKind::Dir);
    assert_eq!(alpha_entries[2].kind, FileKind::File);
    assert_eq!(fs.read_dir(p("alpha/a.txt")), Err(FsError::NotADirectory));
    assert_eq!(fs.read_all(p("alpha")), Err(FsError::IsADirectory));

    // 5. Atomic POSIX rename: file->file (replace), cross-dir file, dir->dir, error guards.
    fs.rename(p("alpha/a.txt"), p("alpha/a.txt")).expect("self rename");
    assert_eq!(fs.rename(p("alpha/a.txt"), p("alpha/beta")), Err(FsError::IsADirectory));
    assert_eq!(fs.rename(p("alpha/beta"), p("alpha/a.txt")), Err(FsError::NotADirectory));
    assert!(matches!(
        fs.rename(p("alpha"), p("alpha/beta/inside")),
        Err(FsError::InvalidOperation(_))
    ));
    // Overwrite existing file atomically.
    fs.rename(p("alpha/a.txt"), p("alpha/z.txt")).expect("rename replacing file");
    assert!(!fs.exists(p("alpha/a.txt")).expect("old gone"));
    assert_eq!(fs.read_all(p("alpha/z.txt")).expect("replaced content"), b"a");

    // Cross-directory file rename.
    fs.create_dir(p("dest")).expect("mkdir dest");
    fs.rename(p("alpha/z.txt"), p("dest/moved.txt")).expect("cross-dir rename");
    assert_eq!(fs.read_all(p("dest/moved.txt")).expect("moved content"), b"a");

    // Directory rename & non-empty destination refusal.
    fs.create_dir(p("nonempty")).expect("mkdir nonempty");
    fs.write_all(p("nonempty/keep"), b"k").expect("write keep");
    assert_eq!(fs.rename(p("alpha/beta"), p("nonempty")), Err(FsError::DirectoryNotEmpty));
    fs.create_dir(p("empty_dst")).expect("mkdir empty_dst");
    fs.rename(p("alpha/beta"), p("empty_dst")).expect("rename dir onto empty dir");
    assert!(!fs.exists(p("alpha/beta")).expect("old dir gone"));
    assert_eq!(
        fs.read_all(p("empty_dst/gamma/leaf.txt")).expect("nested leaf moved"),
        b"deep-leaf"
    );

    // 6. Removal semantics: remove_file, remove_dir, remove_dir_all.
    assert_eq!(fs.remove_file(p("dest")), Err(FsError::IsADirectory));
    assert_eq!(fs.remove_file(p("no_such_file")), Err(FsError::NotFound));
    fs.remove_file(p("dest/moved.txt")).expect("remove_file");
    assert!(!fs.exists(p("dest/moved.txt")).expect("removed file gone"));

    assert_eq!(fs.remove_dir(p("hello.txt")), Err(FsError::NotADirectory));
    assert_eq!(fs.remove_dir(p("nonempty")), Err(FsError::DirectoryNotEmpty));
    fs.remove_dir(p("dest")).expect("remove empty dir");
    assert!(!fs.exists(p("dest")).expect("removed dir gone"));

    fs.remove_dir_all(p("empty_dst")).expect("remove_dir_all");
    assert!(!fs.exists(p("empty_dst")).expect("removed subtree gone"));

    // 7. Dyn-dispatch check (`&mut dyn FileSystem` & `&dyn ReadOnlyFileSystem`).
    let dyn_fs: &mut dyn FileSystem = fs;
    dyn_fs.write_all(p("dyn.txt"), b"via-dyn").expect("dyn write_all");
    dyn_fs.sync().expect("dyn sync");
    let dyn_ro: &dyn ReadOnlyFileSystem = dyn_fs;
    assert_eq!(dyn_ro.read_all(p("dyn.txt")).expect("dyn read_all"), b"via-dyn");
}

#[test]
fn vfs_path_rejects_traversal_and_non_canonical_inputs() {
    assert!(VfsPath::parse("").expect("root").is_root());
    assert_eq!(VfsPath::parse("a/b/c").expect("rel").as_str(), "a/b/c");
    assert_eq!(VfsPath::parse(".hidden/..two/a..b").expect("dots").file_name(), Some("a..b"));

    assert_eq!(VfsPath::parse("/etc/passwd"), Err(VfsPathError::AbsolutePath));
    assert_eq!(VfsPath::parse("/"), Err(VfsPathError::AbsolutePath));
    assert_eq!(VfsPath::parse("C:foo"), Err(VfsPathError::AbsolutePath));
    assert_eq!(VfsPath::parse(".."), Err(VfsPathError::ParentTraversal));
    assert_eq!(VfsPath::parse("a/../b"), Err(VfsPathError::ParentTraversal));
    assert_eq!(VfsPath::parse("a/.."), Err(VfsPathError::ParentTraversal));
    assert_eq!(VfsPath::parse("."), Err(VfsPathError::DotSegment));
    assert_eq!(VfsPath::parse("a/./b"), Err(VfsPathError::DotSegment));
    assert_eq!(VfsPath::parse("a//b"), Err(VfsPathError::EmptySegment));
    assert_eq!(VfsPath::parse("a/"), Err(VfsPathError::EmptySegment));
    assert_eq!(VfsPath::parse("a\0b"), Err(VfsPathError::NulByte));
    assert_eq!(VfsPath::parse("a\\b"), Err(VfsPathError::Backslash));

    let long_seg = "x".repeat(MAX_NAME_LEN + 1);
    assert_eq!(
        VfsPath::parse(long_seg.as_str()),
        Err(VfsPathError::SegmentTooLong { len: MAX_NAME_LEN + 1, max: MAX_NAME_LEN })
    );

    let mut long_path = String::new();
    while long_path.len() <= MAX_PATH_LEN {
        if !long_path.is_empty() {
            long_path.push('/');
        }
        long_path.push_str("segment");
    }
    assert!(matches!(
        VfsPath::parse(long_path.as_str()),
        Err(VfsPathError::PathTooLong { .. })
    ));

    let base = VfsPathBuf::parse("a/b").expect("base");
    let joined = base.join(p("c/d")).expect("join");
    assert_eq!(joined.as_str(), "a/b/c/d");
    assert!(joined.is_descendant_of(p("a/b")));
    assert!(!p("a/bc").is_descendant_of(p("a/b")));

    // Non-root segments containing `:` stay valid under both `parse` and `join_segment`.
    assert_eq!(VfsPath::parse("a/x:y").expect("colon in non-root seg").as_str(), "a/x:y");
    let joined_colon = VfsPathBuf::parse("a").expect("a").join_segment("x:y").expect("join x:y");
    assert_eq!(joined_colon.as_str(), "a/x:y");
    assert_eq!(VfsPathBuf::root().join_segment("C:foo"), Err(VfsPathError::AbsolutePath));
}

#[test]
fn conformance_mem_fs() {
    let mut fs = MemFs::new();
    run_vfs_conformance(&mut fs);
    // Regression: huge sizes must return `FileTooLarge`, never panic inside `Vec::resize`.
    assert_eq!(fs.truncate(p("dyn.txt"), u64::MAX), Err(FsError::FileTooLarge));
    assert_eq!(fs.write_file(p("dyn.txt"), u64::MAX - 2, b"abc"), Err(FsError::FileTooLarge));
}

#[test]
fn conformance_block_fs_over_sim_block_vol() {
    let sim = SimBlockVol::<128, 64>::new();
    let mut fs = BlockFs::format(sim).expect("format BlockFs");
    run_vfs_conformance(&mut fs);
    let _ = fs.audit_invariants().expect("BlockFs invariants after conformance");
}

#[test]
fn conformance_subtree_fs_over_block_fs() {
    let sim = SimBlockVol::<128, 64>::new();
    let mut base = BlockFs::format(sim).expect("format BlockFs");
    base.write_all(p("outside.txt"), b"protected-host-secret").expect("write outside");
    base.create_dir_all(p("jail/work")).expect("create jail dir");

    {
        let mut jailed = SubtreeFs::open(&mut base, p("jail/work")).expect("open SubtreeFs");
        run_vfs_conformance(&mut jailed);
    }

    assert_eq!(
        base.read_all(p("outside.txt")).expect("outside file intact"),
        b"protected-host-secret"
    );
    assert_eq!(
        base.read_all(p("jail/work/dyn.txt")).expect("jailed file under prefix"),
        b"via-dyn"
    );
    let _ = base.audit_invariants().expect("BlockFs invariants after SubtreeFs");
}

#[test]
fn conformance_and_copy_up_whiteouts_overlay_fs_over_block_fs_and_mem_fs() {
    // 1. Run full generic VFS conformance on OverlayFs<BlockFs<SimBlockVol>, MemFs>.
    let upper = BlockFs::format(SimBlockVol::<128, 64>::new()).expect("format upper");
    let mut lower = MemFs::new();
    lower.write_all(p("base_only.txt"), b"from-lower").expect("lower file");
    let mut overlay = OverlayFs::new(upper, lower);
    run_vfs_conformance(&mut overlay);
    assert_eq!(overlay.read_all(p("base_only.txt")).expect("lower still visible"), b"from-lower");

    // 2. Copy-up, whiteouts, opaque directory recreate, and read-only lower isolation.
    let upper2 = BlockFs::format(SimBlockVol::<128, 64>::new()).expect("format upper2");
    let mut lower2 = MemFs::new();
    lower2.create_dir_all(p("etc/conf")).expect("lower mkdir");
    lower2.write_all(p("etc/conf/app.toml"), b"port = 8080\n").expect("lower write");
    lower2.write_all(p("etc/conf/old.toml"), b"stale").expect("lower old");
    lower2.write_all(p("readme.md"), b"hello lower world").expect("lower readme");

    let mut ov = OverlayFs::new(upper2, lower2);

    // Partial write_file copies up lazily without touching lower.
    ov.write_file(p("readme.md"), 6, b"UPPER").expect("copy-up write_file");
    assert_eq!(ov.read_all(p("readme.md")).expect("merged readme"), b"hello UPPER world");
    assert_eq!(
        ov.lower().read_all(p("readme.md")).expect("lower untouched"),
        b"hello lower world"
    );

    // Deleting a lower file records a whiteout without mutating lower.
    ov.remove_file(p("etc/conf/old.toml")).expect("whiteout remove");
    assert_eq!(ov.stat(p("etc/conf/old.toml")), Err(FsError::NotFound));
    assert!(ov.lower().exists(p("etc/conf/old.toml")).expect("lower still has old"));
    assert_eq!(ov.whiteout_count(), 1);

    // Removing a lower directory tree and recreating it makes it opaque (old children stay hidden!).
    ov.remove_dir_all(p("etc/conf")).expect("remove lower dir");
    assert_eq!(ov.stat(p("etc/conf")), Err(FsError::NotFound));
    assert_eq!(ov.stat(p("etc/conf/app.toml")), Err(FsError::NotFound));
    ov.create_dir(p("etc/conf")).expect("recreate opaque dir");
    assert!(ov.read_dir(p("etc/conf")).expect("opaque dir empty").is_empty());
    assert_eq!(ov.stat(p("etc/conf/app.toml")), Err(FsError::NotFound));
    ov.write_all(p("etc/conf/fresh.toml"), b"new = true").expect("write in opaque dir");
    let entries = ov.read_dir(p("etc/conf")).expect("list opaque dir");
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].name, "fresh.toml");

    // Lower remains 100% untouched throughout.
    assert_eq!(
        ov.lower().read_all(p("etc/conf/app.toml")).expect("lower intact"),
        b"port = 8080\n"
    );

    // Regression: replacing a lower file with an upper directory must allow creating children
    // under that directory without falling through to lower's `NotADirectory`.
    ov.remove_file(p("readme.md")).expect("remove lower file readme.md");
    ov.create_dir(p("readme.md")).expect("replace with upper dir");
    ov.write_all(p("readme.md/child.txt"), b"under-dir").expect("create child under upper dir");
    assert_eq!(ov.read_all(p("readme.md/child.txt")).expect("read child"), b"under-dir");

    let _ = ov.upper().audit_invariants().expect("upper BlockFs invariants");
}

#[test]
fn read_only_fs_refuses_all_mutations() {
    let mut mem = MemFs::new();
    mem.write_all(p("doc.txt"), b"immutable").expect("seed doc");
    let mut ro = ReadOnlyFs::new(mem);

    assert_eq!(ro.read_all(p("doc.txt")).expect("read ok"), b"immutable");
    assert_eq!(ro.write_file(p("doc.txt"), 0, b"x"), Err(FsError::ReadOnly));
    assert_eq!(ro.write_all(p("doc.txt"), b"x"), Err(FsError::ReadOnly));
    assert_eq!(ro.truncate(p("doc.txt"), 0), Err(FsError::ReadOnly));
    assert_eq!(ro.create_dir(p("d")), Err(FsError::ReadOnly));
    assert_eq!(ro.create_dir_all(p("d/e")), Err(FsError::ReadOnly));
    assert_eq!(ro.remove_file(p("doc.txt")), Err(FsError::ReadOnly));
    assert_eq!(ro.remove_dir(p("d")), Err(FsError::ReadOnly));
    assert_eq!(ro.remove_dir_all(p("d")), Err(FsError::ReadOnly));
    assert_eq!(ro.rename(p("doc.txt"), p("other.txt")), Err(FsError::ReadOnly));
    assert_eq!(ro.sync(), Err(FsError::ReadOnly));
}

#[test]
fn conformance_os_fs_native_temp_dir() {
    let dir = std::env::temp_dir().join(std::format!(
        "bstd-vfs-osfs-conformance-{}",
        std::process::id()
    ));
    if dir.exists() {
        std::fs::remove_dir_all(&dir).expect("clean stale OsFs test temp dir");
    }
    std::fs::create_dir_all(&dir).expect("create OsFs test temp dir");

    let io = blaze_runtime::test::native(&dir).expect("native world over temp dir");
    let cx = io.cx(Duration::from_secs(60), TASK_FRAME).expect("root cx");
    let fs_cap = io.need_fs().expect("native fs capability");
    let mut os_fs = OsFs::new(fs_cap.root(), cx);

    run_vfs_conformance(&mut os_fs);

    drop((os_fs, fs_cap, io));
    std::fs::remove_dir_all(&dir).expect("clean up OsFs test temp dir");
}

#[test]
fn os_fs_smoke_over_sim_io() {
    let io = Io::sim(77);
    let cx = io.cx(Duration::from_secs(60), TASK_FRAME).expect("sim root cx");
    let fs_cap = io.need_fs().expect("sim fs capability");
    let mut os_fs = OsFs::new(fs_cap.root(), cx);

    // Focused `OsFs` smoke over deterministic `Io::sim` (full POSIX conformance including
    // directory rename runs in `conformance_os_fs_native_temp_dir`).
    os_fs.create_dir_all(p("sim/dir")).expect("sim create_dir_all");
    os_fs.write_all(p("sim/dir/hello.txt"), b"sim-world").expect("sim write_all");
    assert_eq!(os_fs.read_all(p("sim/dir/hello.txt")).expect("sim read_all"), b"sim-world");
    os_fs.rename(p("sim/dir/hello.txt"), p("sim/dir/moved.txt")).expect("sim file rename");
    assert_eq!(os_fs.read_all(p("sim/dir/moved.txt")).expect("sim read moved"), b"sim-world");
    os_fs.remove_file(p("sim/dir/moved.txt")).expect("sim remove");
    os_fs.sync().expect("sim sync");
}

#[test]
fn block_fs_over_time_travel_volume_reads_historical_snapshot() {
    let backing = SimBlockVol::<160, 32>::new();
    let ttv = TimeTravelVolume::format(backing, 32).expect("format TimeTravelVolume");
    let mut fs = BlockFs::format(ttv).expect("format BlockFs over TimeTravelVolume");

    fs.write_all(p("history.txt"), b"snapshot-v1-payload").expect("write historical file");
    let snap = fs
        .driver_mut()
        .expect("writable BlockFs driver")
        .checkpoint(b"v1", 1_000, 0)
        .expect("checkpoint v1");

    // Mutate and delete the file on the live filesystem.
    fs.write_all(p("history.txt"), b"mutated-v2").expect("overwrite live file");
    fs.remove_file(p("history.txt")).expect("delete live file");
    assert_eq!(fs.stat(p("history.txt")), Err(FsError::NotFound));

    // Mount the O(1) read-only historical block snapshot directly via `BlockFs::open_read_only`.
    let mut hist_fs = BlockFs::open_read_only(fs.driver().open_at(snap).expect("open_at snap"))
        .expect("open_read_only BlockFs on TimeTravelVolume snapshot");
    assert_eq!(
        hist_fs.read_all(p("history.txt")).expect("read historical file"),
        b"snapshot-v1-payload"
    );
    assert_eq!(hist_fs.write_all(p("history.txt"), b"nope"), Err(FsError::ReadOnly));
}
