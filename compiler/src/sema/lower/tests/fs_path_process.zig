const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "path buffers preserve component boundaries and independent storage" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "paths",
        \\#[test] fn check_paths() {
        \\    let os = std::ffi::OsStr::new("/tmp/config").to_os_string();
        \\    let config = std::path::PathBuf::from(os);
        \\    assert_eq!(config.as_path().to_str().unwrap(), "/tmp/config");
        \\    let path = std::path::Path::new("/tmp//./a.tar.gz");
        \\    assert!(path.is_absolute());
        \\    assert!(!path.starts_with("/tm"));
        \\    assert!(path.ends_with("tmp/a.tar.gz"));
        \\    assert_eq!(path.components().count(), 3usize);
        \\    assert_eq!(path.strip_prefix("/tmp").unwrap().to_str().unwrap(), "a.tar.gz");
        \\    assert_eq!(path.file_stem().unwrap().to_str().unwrap(), "a.tar");
        \\    let mut buf = path.to_path_buf();
        \\    assert!(buf.pop());
        \\    buf.push("b");
        \\    assert_eq!(buf.as_path().to_str().unwrap(), "/tmp/b");
        \\    assert_eq!(path.with_extension("xz").to_str().unwrap(), "/tmp//./a.tar.xz");
        \\    assert_eq!(buf.with_file_name(".hidden").to_str().unwrap(), "/tmp/.hidden");
        \\    assert_eq!(path.extension().unwrap().to_str().unwrap(), "gz");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic PathBuf borrow takes precedence over AsRef on str" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "path_borrow",
        \\use std::path::{Path, PathBuf};
        \\struct Other;
        \\impl AsRef<Other> for str {
        \\    fn as_ref(&self) -> &Other { &Other }
        \\}
        \\struct Paths { items: Vec<PathBuf> }
        \\impl Paths {
        \\    fn add<P: AsRef<Path>>(&mut self, path: P) {
        \\        self.items.push(path.as_ref().to_path_buf());
        \\    }
        \\}
        \\#[test] fn check_path_borrow() {
        \\    let input = vec![PathBuf::from("first"), PathBuf::from("second")];
        \\    let mut paths = Paths { items: vec![] };
        \\    paths.add(&input[0]);
        \\    for path in input.iter().skip(1) { paths.add(path); }
        \\    assert_eq!(paths.items.len(), 2usize);
        \\    assert_eq!(paths.items[0].as_path().to_str().unwrap(), "first");
        \\    assert_eq!(paths.items[1].as_path().to_str().unwrap(), "second");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "command builder owns arguments and distinguishes a nonzero exit from spawn failure" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "process",
        \\use std::process::{Command, Stdio};
        \\use std::io::Read;
        \\#[test] fn check_command() {
        \\    let mut cmd = Command::new("/bin/sh");
        \\    cmd.arg("-c").args(["exit 7"]).stdin(Stdio::null());
        \\    assert_eq!(format!("{:?}", cmd), "\"/bin/sh\" \"-c\" \"exit 7\"");
        \\    let status = cmd.status().unwrap();
        \\    assert!(!status.success());
        \\    assert_eq!(status.code().unwrap(), 7i32);
        \\    let mut child = cmd.stdout(Stdio::piped()).stderr(Stdio::inherit()).spawn().unwrap();
        \\    drop(cmd);
        \\    let pipe = child.stdout.take().unwrap();
        \\    drop(pipe);
        \\    assert_eq!(child.wait().unwrap().code().unwrap(), 7i32);
        \\    assert_eq!(child.wait().unwrap().code().unwrap(), 7i32);
        \\    assert!(Command::new("/no/such/program").spawn().is_err());
        \\    let out = Command::new("/bin/sh").arg("-c").arg("printf hi; printf err >&2").output().unwrap();
        \\    assert!(out.status.success());
        \\    assert_eq!(out.stdout.len(), 2usize);
        \\    assert_eq!(out.stderr.len(), 3usize);
        \\    let file = std::fs::File::open("build.zig").unwrap();
        \\    let mut cat = Command::new("/bin/cat");
        \\    cat.stdin(Stdio::from(file)).stdout(Stdio::piped());
        \\    let mut reader = cat.spawn().unwrap();
        \\    drop(cat);
        \\    let mut pipe = reader.stdout.take().unwrap();
        \\    let mut bytes = Vec::new();
        \\    let count = pipe.read_to_end(&mut bytes).unwrap();
        \\    drop(pipe);
        \\    assert!(reader.wait().unwrap().success());
        \\    assert_eq!(count, std::fs::read("build.zig").unwrap().len());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "borrowed and owned Cow paths display through format" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "cow_path",
        \\use std::borrow::Cow;
        \\use std::path::{Path, PathBuf};
        \\#[test] fn check_cow_path() {
        \\    assert_eq!(format!("{}", Cow::Borrowed(Path::new("a/b")).display()), "a/b");
        \\    assert_eq!(format!("{}", Cow::Owned(PathBuf::from("c/d")).display()), "c/d");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "local DirEntry methods coexist with std::fs::DirEntry methods" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dir_entry_scope",
        \\struct DirEntry { symlink: bool }
        \\impl DirEntry {
        \\    fn new_raw(symlink: bool) -> DirEntry { DirEntry { symlink } }
        \\    fn path_is_symlink(&self) -> bool { self.symlink }
        \\}
        \\fn check_entry(raw: Option<std::fs::DirEntry>) -> bool {
        \\    if let Some(entry) = raw {
        \\        let _name = entry.file_name();
        \\    }
        \\    let local: DirEntry = DirEntry::new_raw(true);
        \\    local.path_is_symlink()
        \\}
        \\#[test] fn check_dir_entry_scope() {
        \\    assert!(check_entry(None));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "env lookup matches whole keys and distinguishes absent empty and non-Unicode values" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "environment",
        \\use std::env;
        \\use std::ffi::OsStr;
        \\#[test] fn check_env_paths() {
        \\    assert_eq!(std::env::home_dir().unwrap().as_path().to_str().unwrap(), "/home/test");
        \\    assert_eq!(std::env::temp_dir().as_path().to_str().unwrap(), "/tmp");
        \\    let mut i = 0usize;
        \\    let expected = ["/a", "/b", "", "/c"];
        \\    for p in std::env::split_paths(OsStr::new("/a:/b::/c")) {
        \\        assert_eq!(p.as_path().to_str().unwrap(), expected[i]);
        \\        i += 1;
        \\    }
        \\    assert_eq!(i, 4usize);
        \\    let paths = env::var_os("HOME").unwrap();
        \\    for p in env::split_paths(&paths) {
        \\        assert_eq!(p.join("child").as_path().to_str().unwrap(), "/home/test/child");
        \\    }
        \\}
        \\#[test] fn check_env() {
        \\    let os = std::env::var_os("KEY").unwrap();
        \\    assert_eq!(os.into_string().unwrap().as_str(), "a=b");
        \\    assert_eq!(std::env::var("KEY").unwrap().as_str(), "a=b");
        \\    assert_eq!(std::env::var("EMPTY").unwrap().len(), 0usize);
        \\    assert!(std::env::var_os("KE").is_none());
        \\    assert!(std::env::var("MISSING").is_err());
        \\    assert!(std::env::var_os("BAD").is_some());
        \\    assert!(std::env::var("BAD").is_err());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "ReadDir entry errors resolve overloaded From for io::Error" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "read_dir_from",
        \\enum MyError { Io(std::io::Error), Other }
        \\impl From<std::io::Error> for MyError {
        \\    fn from(err: std::io::Error) -> Self { MyError::Io(err) }
        \\}
        \\impl From<&str> for MyError {
        \\    fn from(_msg: &str) -> Self { MyError::Other }
        \\}
        \\#[test] fn check_entries() {
        \\    for entry in std::fs::read_dir(".").unwrap() {
        \\        match entry {
        \\            Ok(_) => {},
        \\            Err(err) => { let _ = MyError::from(err); }
        \\        }
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Unix directory entries and path metadata expose inode numbers" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dir_entry_inode",
        \\use std::fs;
        \\use std::os::unix::fs::{DirEntryExt, MetadataExt};
        \\#[test] fn check_inode() {
        \\    let mut entries = fs::read_dir(".").unwrap();
        \\    let ent = entries.next().unwrap().unwrap();
        \\    assert_ne!(ent.ino(), 0u64);
        \\    assert_eq!(ent.ino(), ent.metadata().unwrap().ino());
        \\    let md = fs::metadata("build.zig").unwrap();
        \\    assert_eq!(md.ino(), fs::symlink_metadata("build.zig").unwrap().ino());
        \\    assert!(md.dev() != 0u64 || md.mode() != 0u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "File metadata and path metadata identify the same Unix file" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "file_identity",
        \\use std::os::unix::fs::MetadataExt;
        \\use std::os::unix::io::{AsRawFd, FromRawFd, IntoRawFd, RawFd};
        \\#[test] fn check_identity() {
        \\    let file = std::fs::File::open("build.zig").unwrap();
        \\    let fd: RawFd = file.as_raw_fd();
        \\    let owned = file.into_raw_fd();
        \\    assert_eq!(fd, owned);
        \\    let restored = unsafe { std::fs::File::from_raw_fd(owned) };
        \\    let md = restored.metadata().unwrap();
        \\    drop(restored);
        \\    let path = std::fs::metadata("build.zig").unwrap();
        \\    let dir = std::fs::metadata(".").unwrap();
        \\    assert_eq!(md.dev(), path.dev());
        \\    assert_eq!(md.ino(), path.ino());
        \\    assert_eq!(md.dev(), dir.dev());
        \\    assert_ne!(md.ino(), dir.ino());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower regression ip" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "ip",
        \\use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
        \\#[test] fn check_ip() {
        \\    let a = IpAddr::V4(Ipv4Addr::new(127,0,0,1));
        \\    let b = IpAddr::V6(Ipv6Addr::from([0u8;16]));
        \\    match a { IpAddr::V4(Ipv4Addr::UNSPECIFIED) => assert!(false), IpAddr::V4(v4) => assert!(v4.is_loopback()), _ => assert!(false) }
        \\    match b { IpAddr::V6(Ipv6Addr::LOCALHOST) => assert!(false), IpAddr::V6(v6) => assert!(v6.is_unspecified()), _ => assert!(false) }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "OpenOptions chains open readable and writable Unix descriptors" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "open_options",
        \\use std::io::{Read, Write};
        \\use std::os::unix::io::AsRawFd;
        \\#[test] fn check_options() {
        \\    let mut file = std::fs::OpenOptions::new().read(true).open("build.zig").unwrap();
        \\    assert!(file.as_raw_fd() >= 0);
        \\    let mut buf = [0u8; 1];
        \\    assert_eq!(file.read(&mut buf[..]).unwrap(), 1usize);
        \\    assert_ne!(buf[0], 0u8);
        \\    let mut out = std::fs::File::options().write(true).create(true).truncate(true).open("/dev/null").unwrap();
        \\    out.write_all(b"x").unwrap();
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Unix borrowed descriptors clone independently and preserve file type" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "borrowed_fd",
        \\use std::fs::File;
        \\use std::os::fd::{AsFd, AsRawFd, FromRawFd, IntoRawFd, OwnedFd};
        \\use std::os::unix::fs::FileTypeExt;
        \\#[test] fn check_descriptors() {
        \\    let stdin = std::io::stdin();
        \\    assert_eq!(stdin.as_fd().as_raw_fd(), 0);
        \\    assert_eq!(std::io::stdout().as_fd().as_raw_fd(), 1);
        \\    assert_eq!(std::io::stderr().as_fd().as_raw_fd(), 2);
        \\    let fd = stdin.as_fd().try_clone_to_owned().unwrap();
        \\    assert_ne!(fd.as_fd().as_raw_fd(), 0);
        \\    let file = File::from(fd);
        \\    assert!(file.metadata().is_ok());
        \\    drop(file);
        \\    let null = File::open("/dev/null").unwrap();
        \\    let copy = null.as_fd().as_fd().try_clone_to_owned().unwrap();
        \\    let raw = copy.into_raw_fd();
        \\    assert_ne!(raw, null.as_raw_fd());
        \\    let owned = unsafe { OwnedFd::from_raw_fd(raw) };
        \\    assert_eq!(owned.as_raw_fd(), raw);
        \\    let restored = File::from(owned);
        \\    assert_eq!(restored.as_raw_fd(), raw);
        \\    let ft = restored.metadata().unwrap().file_type();
        \\    assert!(ft.is_char_device());
        \\    assert!(!ft.is_file());
        \\    assert!(!ft.is_fifo());
        \\    assert!(!ft.is_socket());
        \\    assert!(!ft.is_block_device());
        \\    drop(restored);
        \\    drop(null);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Unix path separator as a function item and lexical absolute paths" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "path_functions",
        \\use std::path::{Path, is_separator};
        \\#[test] fn check_separator() {
        \\    assert!(!is_separator('\\'));
        \\    assert!(std::path::is_separator(std::path::MAIN_SEPARATOR));
        \\    assert_eq!(std::path::MAIN_SEPARATOR_STR, "/");
        \\    assert!("/child".starts_with(std::path::is_separator));
        \\    let pred: fn(char) -> bool = is_separator;
        \\    assert!(pred('/'));
        \\    assert!(Some('/').map(is_separator).unwrap_or(false));
        \\    assert!(!Some('x').map_or(true, is_separator));
        \\}
        \\#[test] fn check_absolute() {
        \\    assert!(std::path::absolute("").is_err());
        \\    let p = std::path::absolute(Path::new("/a//./b/../c/")).unwrap();
        \\    assert_eq!(p.as_path().to_str().unwrap(), "/a/b/../c/");
        \\    let rel = std::path::absolute("./child").unwrap();
        \\    let expected = std::env::current_dir().unwrap().join("child");
        \\    assert_eq!(rel.as_path().to_str().unwrap(), expected.as_path().to_str().unwrap());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "block import of path separator without a module import" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "block_separator",
        \\#[test] fn check_block() {
        \\    use std::path::is_separator;
        \\    assert!(is_separator(char::from(47u8)));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
