//! Makes and tests what a release holds. Everything is read and written here, so that a runner's own tar, gzip or xz
//! decides nothing, and the same input gives the same bytes on every machine.
//!   release library PATCH OUT               the standard library's source that blaze fetches: Rust's, with PATCH
//!   release zig OUT                         the Zig that blaze fetches, as its makers published it
//!   release archive VERSION TRIPLE BIN OUT  blaze-vVERSION-TRIPLE.tar.gz, of the programs in BIN
//!   release installed BLAZE VERSION DIR     uses an installed blaze as a new user does; DIR is for the packages
//!   release programs BLAZE                  builds every program of packages/ at full speed
const std = @import("std");
const builtin = @import("builtin");
const pins = @import("pins");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const cwd = Io.Dir.cwd;
const flate = std.compress.flate;
const print = std.debug.print;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const process = std.process;
const testing = std.testing;
const ArrayList = std.ArrayList;

const digest_mark = "DIGEST";
const library_name = "library";
const build_word = "build";
const old_version = "0.20261202.0";
const new_version = "0.20261222.0";
const packages_folder = "packages";
const change_file = ".git/change";

const File = struct { bytes: S, executable: bool = false };
const Files = std.array_hash_map.String(File);

fn sha256(bytes: S) [64]u8 {
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
    return fmt.bytesToHex(digest, .lower);
}

fn get(a: A, io: Io, url: S, want: S) !S {
    var client: std.http.Client = .{ .allocator = a, .io = io };
    defer client.deinit();
    var body: Io.Writer.Allocating = .init(a);
    const got = try client.fetch(.{
        .location = .{ .url = url },
        .response_writer = &body.writer,
        .headers = .{ .accept_encoding = .{ .override = "identity" } },
    });
    if (got.status != .ok) {
        print("release: {s}: {d}\n", .{ url, @backingInt(got.status) });
        return error.NotFetched;
    }
    const bytes = body.written();
    if (!mem.eql(u8, &sha256(bytes), want)) {
        print("release: {s} has SHA-256 {s}, not {s}\n", .{ url, sha256(bytes), want });
        return error.ChecksumMismatch;
    }
    return bytes;
}

/// The files below `prefix`, by their path in it.
fn unpack(a: A, reader: *Io.Reader, prefix: S) !Files {
    var files: Files = .empty;
    var name: [4096]u8 = undefined;
    var link: [4096]u8 = undefined;
    var it: std.tar.Iterator = .init(reader, .{ .file_name_buffer = &name, .link_name_buffer = &link });
    while (try it.next()) |entry| {
        const path = mem.cutPrefix(u8, entry.name, prefix) orelse continue;
        switch (entry.kind) {
            .directory => {},
            .sym_link => return error.LinkInLibrary,
            .file => {
                var body: Io.Writer.Allocating = .init(a);
                try it.streamRemaining(entry, &body.writer);
                try files.put(a, try a.dupe(u8, path), .{
                    .bytes = body.written(),
                    .executable = entry.mode & 0o100 != 0,
                });
            },
        }
    }
    return files;
}

fn unfit(path: []const u8, line: usize) error{PatchDoesNotFit} {
    if (!builtin.is_test) print("The patch does not fit {s}:{d}.\n", .{ path, line });
    return error.PatchDoesNotFit;
}

/// A replacement must supply new lines immediately after its old ones.
/// Keep the writer and release builder on the same subset of git diffs.
fn validatePatch(text: S) !void {
    var lines = mem.splitScalar(u8, text, '\n');
    var hunk = false;
    var replacing = false;
    while (lines.next()) |line| {
        if (replacing and !mem.startsWith(u8, line, "-") and !mem.startsWith(u8, line, "+")) {
            return error.PatchTakesAway;
        }
        if (mem.startsWith(u8, line, "diff --git ")) hunk = false;
        if (mem.startsWith(u8, line, "@@ -")) hunk = true;
        if (mem.startsWith(u8, line, "\\") or
            mem.startsWith(u8, line, "Binary files") or
            mem.startsWith(u8, line, "+<<<<<<<"))
        {
            return error.UnsupportedLibraryPatch;
        }
        if (!hunk and (mem.eql(u8, line, "+++ /dev/null") or mem.startsWith(u8, line, "rename "))) {
            return error.UnsupportedLibraryPatch;
        }
        replacing = hunk and mem.startsWith(u8, line, "-");
    }
    if (replacing) return error.PatchTakesAway;
}

fn patch(a: A, files: *Files, text: S) !void {
    try validatePatch(text);
    var lines = mem.splitScalar(u8, text, '\n');
    var path: S = "";
    var old = mem.splitScalar(u8, "", '\n');
    var at: usize = 1;
    var out: ArrayList(u8) = .empty;
    while (true) {
        const line = lines.next();
        if (line == null or mem.startsWith(u8, line.?, "diff --git ")) {
            if (path.len != 0) {
                if (old.index) |_| try out.appendSlice(a, old.rest());
                try files.put(a, path, .{ .bytes = try out.toOwnedSlice(a) });
            }
            path = "";
            if (line == null) return;
        } else if (path.len == 0 and mem.startsWith(u8, line.?, "+++ b/")) {
            path = line.?["+++ b/".len..];
            old = mem.splitScalar(u8, if (files.get(path)) |f| f.bytes else "", '\n');
            at = 1;
        } else if (mem.cutPrefix(u8, line.?, "@@ -")) |hunk| {
            const start = try fmt.parseInt(
                usize,
                hunk[0 .. mem.findAny(u8, hunk, ", ") orelse return error.BadPatch],
                10,
            );
            while (at < start) : (at += 1) try out.print(a, "{s}\n", .{old.next() orelse return unfit(path, at)});
        } else if (path.len == 0 or line.?.len == 0) {
            // What git says about the file, or the end of the patch.
        } else switch (line.?[0]) {
            '+' => try out.print(a, "{s}\n", .{line.?[1..]}),
            ' ', '-' => {
                const same = old.next() orelse return unfit(path, at);
                if (!mem.eql(u8, same, line.?[1..])) return unfit(path, at);
                if (line.?[0] == ' ') try out.print(a, "{s}\n", .{same});
                at += 1;
            },
            else => return error.PatchTakesAway,
        }
    }
}

const ByPath = struct {
    keys: []const S,

    pub fn lessThan(s: ByPath, x: usize, y: usize) bool {
        return mem.lessThan(u8, s.keys[x], s.keys[y]);
    }
};

/// The files in one folder, in the order of their paths, and without a time or an owner.
fn pack(a: A, files: *Files, folder: S) !S {
    files.sort(ByPath{ .keys = files.keys() });
    var out: Io.Writer.Allocating = try .initCapacity(a, 1 << 20);
    const window = try a.alloc(u8, flate.max_window_len);
    var gzip: flate.Compress = try .init(&out.writer, window, .gzip, .best);
    var tar: std.tar.Writer = .{ .underlying_writer = &gzip.writer };
    try tar.writeDir(folder, .{ .mode = 0o755 });
    var made: std.array_hash_map.String(void) = .empty;
    for (files.keys(), files.values()) |path, file| {
        for (path, 0..) |c, i| {
            if (c == '/' and !(try made.getOrPut(a, path[0..i])).found_existing) {
                try tar.writeDir(try mem.concat(a, u8, &.{ folder, "/", path[0..i] }), .{ .mode = 0o755 });
            }
        }
        try tar.writeFileBytes(try mem.concat(a, u8, &.{ folder, "/", path }), file.bytes, .{
            .mode = if (file.executable) 0o755 else 0o644,
        });
    }
    try tar.finishPedantically();
    try gzip.finish();
    return out.written();
}

fn write(a: A, io: Io, out: S, name: S, bytes: S) !void {
    try cwd().createDirPath(io, out);
    try cwd().writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ out, name }), .data = bytes });
    print("{s}  {s}\n", .{ sha256(bytes), name });
}

/// What `DIGEST` must say: the patch is all that changes the library, and `DIGEST` is its first file.
fn libraryDigest(text: S) ![64]u8 {
    const next = mem.findPos(u8, text, 1, "diff --git ") orelse return error.BadPatch;
    if (mem.find(u8, text[0..next], "\n+++ b/DIGEST\n") == null) return error.LibraryHasNoDigest;
    return sha256(text[next..]);
}

fn library(a: A, io: Io, patch_file: S, out: S) !void {
    const text = try cwd().readFileAlloc(io, patch_file, a, .unlimited);
    const right = try libraryDigest(text);
    // The patch adds UPSTREAM, which names the source.
    const start = (mem.find(u8, text, "\n+rust-src ") orelse return error.PatchNamesNoSource) + "\n+rust-src ".len;
    var words = mem.tokenizeAny(u8, text[start..], " \n");
    const url = words.next().?;
    const bytes = try get(a, io, url, words.next() orelse return error.PatchNamesNoSource);
    var in: Io.Reader = .fixed(bytes);
    var xz = try std.compress.xz.Decompress.init(&in, a, &.{});
    var files = try unpack(a, &xz.reader, "rust-src-nightly/rust-src/lib/rustlib/src/rust/library/");
    try patch(a, &files, text);
    const digest = mem.trimEnd(u8, (files.get(digest_mark) orelse return error.LibraryHasNoDigest).bytes, "\n");
    if (!mem.eql(u8, digest, &right) or !mem.eql(u8, digest, pins.library_digest)) {
        print(
            "release: the digest of the library is {s}; put it in DIGEST in the patch and in src/store/pins.zig\n",
            .{right},
        );
        return error.WrongLibrary;
    }
    const packed_ = try pack(a, &files, library_name);
    if (!mem.eql(u8, &sha256(packed_), pins.library.sha256)) {
        print("release: the library has SHA-256 {s}; put it in src/store/pins.zig\n", .{sha256(packed_)});
        return error.ChecksumMismatch;
    }
    try write(a, io, out, comptime pins.library.file(), packed_);
}

/// The checksum of the archive that `library` makes, from a patched library on this disk, without a download.
fn librarySum(a: A, io: Io, from: S, expected: S) ![64]u8 {
    // The archive says which files are executable, and Windows keeps no such bit.
    if (builtin.os.tag == .windows) return error.NoExecutableBit;
    var files: Files = .empty;
    var dir = try cwd().openDir(io, from, .{ .iterate = true });
    defer dir.close(io);
    const digest = mem.trim(u8, try dir.readFileAlloc(io, digest_mark, a, .limited(256)), " \n");
    if (!mem.eql(u8, digest, expected)) return error.WrongLibrary;
    var it = try dir.walk(a);
    defer it.deinit();
    while (try it.next(io)) |e| switch (e.kind) {
        .directory => {},
        .file => {
            const mode = (try e.dir.statFile(io, e.basename, .{})).permissions.toMode();
            try files.put(a, try a.dupe(u8, e.path), .{
                .bytes = try e.dir.readFileAlloc(io, e.basename, a, .unlimited),
                .executable = mode & 0o100 != 0,
            });
        },
        else => return error.LinkInLibrary,
    };
    return sha256(try pack(a, &files, library_name));
}

fn checkLibrary(a: A, io: Io, path: S, digest: S, sum: S) !void {
    if (librarySum(a, io, path, digest)) |actual| {
        if (mem.eql(u8, &actual, sum)) return;
    } else |err| switch (err) {
        error.WrongLibrary, error.FileNotFound, error.NotDir => {},
        else => return err,
    }
    if (!builtin.is_test) print("{s} is not the library of its pins. Remove it and repeat.\n", .{path});
    return error.WrongLibrary;
}

/// A file that waits beside `path` with its bytes already written, so that only a rename is left to fail.
fn staged(io: Io, path: S, bytes: S) !Io.File.Atomic {
    var next = try cwd().createFileAtomic(io, path, .{ .replace = true });
    errdefer next.deinit(io);
    try next.file.writeStreamingAll(io, bytes);
    return next;
}

fn archive(a: A, io: Io, version: S, triple: S, bin: S, out: S) !void {
    var files: Files = .empty;
    for ([_]S{ "LICENSE-APACHE", "LICENSE-MIT", "README.md" }) |name| {
        try files.put(a, name, .{ .bytes = try cwd().readFileAlloc(
            io,
            try fs.path.join(a, &.{ "..", name }),
            a,
            .unlimited,
        ) });
    }
    const dir = try cwd().openDir(io, bin, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind != .file) return error.UnexpectedInPrograms;
        const name = if (mem.eql(u8, entry.name, "blaze-user"))
            "blaze"
        else if (mem.eql(u8, entry.name, "blaze-user.exe"))
            "blaze.exe"
        else
            try a.dupe(u8, entry.name);
        try files.put(a, name, .{ .bytes = try dir.readFileAlloc(io, entry.name, a, .unlimited), .executable = true });
    }
    if (!files.contains(if (mem.find(u8, triple, "-windows-") != null) "blaze.exe" else "blaze")) return error.NoBlaze;
    const folder = try fmt.allocPrint(a, "blaze-v{s}-{s}", .{ version, triple });
    try write(a, io, out, try fmt.allocPrint(a, "{s}.tar.gz", .{folder}), try pack(a, &files, folder));
}

fn put(a: A, io: Io, to: S, name: S, text: S) !void {
    try cwd().writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ to, name }), .data = text });
}

/// The cc-rs tool requests without a registry dependency. A local header must survive -MD and invalidate the archive.
fn installedNative(a: A, io: Io, program: S, dir: S) !u8 {
    const at = try fs.path.join(a, &.{ dir, "native" });
    try cwd().deleteTree(io, at);
    try cwd().createDirPath(io, try fs.path.join(a, &.{ at, "src" }));
    try put(a, io, at, "Cargo.toml", "[package]\nname = \"native\"\nversion = \"0.1.0\"\nedition = \"2021\"\n");
    try put(a, io, at, "src/main.rs",
        \\extern "C" { fn answer() -> i32; }
        \\fn main() { println!("native={}", unsafe { answer() }); }
    );
    try put(a, io, at, "src/answer.c",
        \\extern int value(void);
        \\extern const int assembled;
        \\int answer(void) { return value() + assembled; }
    );
    // #5227. A .S file needs both the preprocessor and the assembler on either Linux architecture.
    try put(a, io, at, "src/value.S",
        \\#include "value.h"
        \\.section .rodata
        \\.balign 4
        \\.globl assembled
        \\assembled:
        \\.long VALUE
    );
    try put(a, io, at, "src/value.cpp",
        \\#include <type_traits>
        \\#include "../value.h"
        \\static_assert(std::is_integral<decltype(VALUE)>::value, "integer");
        \\extern "C" int value() { return VALUE; }
    );
    try put(a, io, at, "build.rs",
        \\use std::process::Command;
        \\fn main() {
        \\    let out = std::env::var("OUT_DIR").unwrap();
        \\    let mut cc = Command::new("cc");
        \\    // cc-rs restores a snapshot, forcing the PATH-searching fork path on Linux.
        \\    cc.env_clear().envs(std::env::vars_os());
        \\    if cfg!(target_arch = "x86_64") { cc.args(["-m64", "-march=x86-64"]); }
        \\    assert!(cc.args(["-c", "src/answer.c", "-o"]).arg(format!("{out}/answer.o")).status().unwrap().success());
        \\    assert!(Command::new("cc").args(["-I", ".", "-Werror", "-MD", "-MF"]).arg(format!("{out}/asm.d"))
        \\        .args(["-c", "src/value.S", "-o"]).arg(format!("{out}/asm.o")).status().unwrap().success());
        \\    let asm_deps = std::fs::read_to_string(format!("{out}/asm.d")).unwrap();
        \\    assert!(asm_deps.contains("asm.o:") && asm_deps.contains("value.h"));
        \\    assert!(Command::new("c++").args(["-MD", "-MF"]).arg(format!("{out}/value.d"))
        \\        .args(["-c", "src/value.cpp", "-o"]).arg(format!("{out}/value.o")).status().unwrap().success());
        \\    let deps = std::fs::read_to_string(format!("{out}/value.d")).unwrap();
        \\    assert!(deps.contains("value.h") && !deps.contains("type_traits"));
        \\    assert!(Command::new("ar").arg("crs").arg(format!("{out}/libanswer.a"))
        \\        .arg(format!("{out}/answer.o")).arg(format!("{out}/value.o")).arg(format!("{out}/asm.o")).status().unwrap().success());
        \\    println!("cargo:rustc-link-search=native={out}");
        \\    println!("cargo:rustc-link-lib=static=answer");
        \\    println!("cargo:rerun-if-changed=value.h");
        \\}
    );
    for ([_]S{ "41", "42" }, [_]S{ "native=82\n", "native=84\n" }) |value, expected| {
        try put(a, io, at, "value.h", try mem.concat(a, u8, &.{ "#define VALUE ", value, "\n" }));
        const ran = try execute(a, io, &.{ program, "run" }, at);
        if (!passes(ran) or !mem.eql(u8, expected, ran.stdout)) {
            print("native: expected {s}got {any}\n{s}{s}\n", .{
                expected,
                ran.term,
                tail(ran.stdout),
                tail(ran.stderr),
            });
            return 1;
        }
    }
    print("native: C, C++ and preprocessed assembly with a changed header pass\n", .{});
    return 0;
}

/// #3361. Match the two metadata requests without downloading either package.
fn installedProbes(a: A, io: Io, program: S, dir: S) !u8 {
    const at = try fs.path.join(a, &.{ dir, "probes" });
    try cwd().deleteTree(io, at);
    try cwd().createDirPath(io, try fs.path.join(a, &.{ at, "src", "probe" }));
    try put(a, io, at, "Cargo.toml", "[package]\nname = \"probes\"\nversion = \"0.1.0\"\nedition = \"2021\"\n");
    try put(a, io, at, "src/nightly.rs", "#[cfg(not(anyhow_build_probe))] pub fn bad() -> bool { 0u8 }\n");
    try put(
        a,
        io,
        at,
        "src/probe/proc_macro_span.rs",
        "#[cfg(not(procmacro2_build_probe))] pub fn bad() -> bool { 0u8 }\n",
    );
    try put(a, io, at, "build.rs",
        \\use std::{env, fs, process::Command};
        \\fn main() {
        \\    let out = env::var("OUT_DIR").unwrap();
        \\    let probe = format!("{out}/probe");
        \\    fs::create_dir_all(&probe).unwrap();
        \\    for (cfg, edition, name, file) in [
        \\        ("--cfg=anyhow_build_probe", "--edition=2018", "--crate-name=anyhow", "src/nightly.rs"),
        \\        ("--cfg=procmacro2_build_probe", "--edition=2021", "--crate-name=proc_macro2", "src/probe/proc_macro_span.rs"),
        \\    ] {
        \\        let status = Command::new(env::var_os("RUSTC").unwrap())
        \\            .args([cfg, edition, name, "--crate-type=lib", "--cap-lints=allow", "--emit=dep-info,metadata"])
        \\            .arg("--out-dir").arg(&probe).arg(file).arg("--target").arg(env::var_os("TARGET").unwrap())
        \\            .status().unwrap();
        \\        assert!(status.success());
        \\        println!("cargo:rerun-if-changed={file}");
        \\    }
        \\    fs::write(format!("{out}/made.rs"), "pub const PROBED: bool = true;").unwrap();
        \\}
    );
    try put(a, io, at, "src/main.rs",
        \\include!(concat!(env!("OUT_DIR"), "/made.rs"));
        \\fn main() { assert!(PROBED); }
    );
    for ([_]bool{ true, false }) |should_run| {
        const result = try execute(a, io, &.{ program, build_word }, at);
        const ran = mem.find(u8, result.stderr, "  ran 1 build script\n") != null;
        if (!passes(result) or ran != should_run) {
            print("probes: expected script execution={}, got {any}\n{s}{s}\n", .{
                should_run,
                result.term,
                tail(result.stdout),
                tail(result.stderr),
            });
            return 1;
        }
    }
    print("probes: unchanged build reused both metadata probes\n", .{});
    return 0;
}

fn make(a: A, io: Io, dir: S) !S {
    const at = try fs.path.join(a, &.{ dir, "hello" });
    try cwd().deleteTree(io, at);
    try cwd().createDirPath(io, try fs.path.join(a, &.{ at, "src" }));
    try put(a, io, at, "project.bl", "name: \"hello\",\n");
    try put(a, io, at, "src/main.rs",
        \\fn main() {
        \\    #[cfg(target_os = "linux")]
        \\    modes();
        \\    println!("hello from blaze");
        \\}
        \\#[test] fn adds() { assert_eq!(1 + 1, 2); }
        \\#[cfg(target_os = "linux")]
        \\fn modes() {
        \\    use std::fs::{self, OpenOptions, Permissions};
        \\    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
        \\    let path = std::env::temp_dir().join("new-script");
        \\    let file = OpenOptions::new().write(true).create_new(true).mode(0o700).open(&path).unwrap();
        \\    assert_eq!(file.metadata().unwrap().permissions().mode() & 0o7777, 0o700);
        \\    // A program may change the mode of its own files, but no file may run as another user or group.
        \\    fs::set_permissions(&path, Permissions::from_mode(0o600)).unwrap();
        \\    for foreign in [0o4700, 0o2700] {
        \\        let denied = fs::set_permissions(&path, Permissions::from_mode(foreign)).unwrap_err();
        \\        assert_eq!(denied.raw_os_error(), Some(1)); // EPERM
        \\    }
        \\    fs::set_permissions("/etc/hostname", Permissions::from_mode(0o600)).unwrap_err();
        \\    assert_eq!(file.metadata().unwrap().permissions().mode() & 0o7777, 0o600);
        \\    fs::remove_file(path).unwrap();
        \\}
        \\#[cfg(target_os = "linux")]
        \\#[test] fn new_script() { modes(); }
    );
    return at;
}

/// A program that people have, with dependencies, build scripts and procedural macros.
const ripgrep = .{
    .url = "https://static.crates.io/crates/ripgrep/ripgrep-14.1.1.crate",
    .sha256 = "f77b8032dc584527975f34aa5a897d0ef5a785573fda778771a614ff9da501d9",
    .folder = "ripgrep-14.1.1",
};

const Failing = struct { version: S = "", os: std.Target.Os.Tag };
const Use = struct {
    of: enum { hello, ripgrep },
    words: []const S,
    /// A line that it must print.
    prints: S = "",
    /// Where it is known to fail. It fails the run when it passes there, so that this list and
    /// packages/site-web/guides/install.md stay true.
    fails: []const Failing = &.{},
};
/// Published before `blaze eval` had sessions and could ask about a project.
const no_sessions: []const Failing = &.{
    .{ .os = .linux, .version = old_version },
    .{ .os = .linux, .version = new_version },
    .{ .os = .linux, .version = "0.20261222.1" },
    .{ .os = .linux, .version = "0.20261222.2" },
    .{ .os = .macos, .version = old_version },
    .{ .os = .macos, .version = new_version },
    .{ .os = .macos, .version = "0.20261222.1" },
    .{ .os = .macos, .version = "0.20261222.2" },
};
/// Published before a program could change the mode of its own files on Linux.
const no_modes: []const Failing = &.{
    .{ .os = .linux, .version = old_version },
    .{ .os = .linux, .version = new_version },
    .{ .os = .linux, .version = "0.20261222.1" },
    .{ .os = .linux, .version = "0.20261222.2" },
};
const uses = [_]Use{
    .{ .of = .hello, .words = &.{"check"} },
    .{ .of = .hello, .words = &.{"run"}, .prints = "hello from blaze", .fails = no_modes },
    .{ .of = .hello, .words = &.{ build_word, "-o", "app" } },
    .{ .of = .hello, .words = &.{"test"}, .fails = no_modes },
    // Editors and other tools read the tests' results from this.
    .{
        .of = .hello,
        .words = &.{ "test", ".", "--", "-Z", "unstable-options", "--format", "json" },
        .prints = "{ \"type\": \"test\", \"name\": \"adds\", \"event\": \"ok\" }",
        .fails = no_modes,
    },
    // A test build of the compiler loads no library, so cells are tested here.
    .{ .of = .hello, .words = &.{ "eval", "--session", "release", "let n = 84" }, .fails = no_sessions },
    .{ .of = .hello, .words = &.{ "eval", "--session", "release", "n / 2" }, .prints = "42", .fails = no_sessions },
    .{
        .of = .hello,
        .words = &.{ "eval", "project.check().where(.code == \"E0507\")" },
        .prints = "[]",
        .fails = no_sessions,
    },
    .{
        .of = .ripgrep,
        .words = &.{"check"},
        .fails = &.{
            .{ .os = .windows },
            .{ .os = .linux, .version = old_version },
            .{ .os = .linux, .version = new_version },
            .{ .os = .macos, .version = old_version },
        },
    },
    .{
        .of = .ripgrep,
        .words = &.{build_word},
        .fails = &.{
            .{ .os = .windows },
            .{ .os = .linux, .version = old_version },
            .{ .os = .linux, .version = new_version },
        },
    },
    .{
        .of = .ripgrep,
        .words = &.{ "run", "--", "--version" },
        .prints = "ripgrep 14.1.1",
        .fails = &.{
            .{ .os = .windows },
            .{ .os = .linux, .version = old_version },
            .{ .os = .linux, .version = new_version },
        },
    },
    .{
        .of = .ripgrep,
        .words = &.{"test"},
        .fails = &.{
            .{ .os = .windows },
            .{ .os = .linux, .version = old_version },
            .{ .os = .linux, .version = new_version },
            .{ .os = .macos, .version = old_version },
            .{ .os = .macos, .version = new_version },
        },
    },
};

fn execute(a: A, io: Io, argv: []const S, at: S) !process.RunResult {
    return process.run(a, io, .{ .argv = argv, .cwd = .{ .path = at } });
}

fn passes(ran: process.RunResult) bool {
    return ran.term == .exited and ran.term.exited == 0;
}

fn fixtureDir(a: A, io: Io, dir: S, name: S) !S {
    var nonce: [8]u8 = undefined;
    io.random(&nonce);
    const at = try fmt.allocPrint(a, "{s}/{s}-{s}", .{ dir, name, &fmt.bytesToHex(nonce, .lower) });
    try cwd().createDir(io, at, .fromMode(0o700));
    return at;
}

/// Run only the checked-in libraries and their local dependencies. The full
/// repository project also names registry packages unrelated to this test.
fn installedPackages(a: A, io: Io, program: S, dir: S) !u8 {
    const compiler = try cwd().realPathFileAlloc(io, ".", a);
    const repo = fs.path.dirname(compiler) orelse return error.MissingCheckout;
    const at = try fixtureDir(a, io, dir, "package-smoke");
    try cwd().createDirPath(io, try fs.path.join(a, &.{ at, packages_folder, "smoke", "src" }));
    try put(a, io, at, "project.bl",
        \\name: "blaze",
        \\older: ("2021": ["miniz"], "2024": ["int", "memchr"]),
    );
    for ([_]S{ "int", "memchr", "miniz" }) |name| {
        const source = try fs.path.join(a, &.{ repo, packages_folder, name });
        const dest = try fs.path.join(a, &.{ at, packages_folder, name });
        try LibraryEdit.copy(a, io, source, dest);
    }
    try put(a, io, at, "packages/smoke/src/main.rs", @embedFile("smoke.rs"));
    const ran = try execute(a, io, &.{ program, "run", "./packages/smoke" }, at);
    if (!passes(ran) or !mem.eql(u8, ran.stdout, "memchr deflate adler32 ok\n")) {
        print("package smoke failed ({any})\n{s}{s}\n", .{ ran.term, tail(ran.stdout), tail(ran.stderr) });
        return 1;
    }
    print("{s}", .{ran.stdout});
    return 0;
}

const ElfFixture = struct {
    name: S,
    source: S,
    status: u8 = 0,
    stdout: S = "",

    fn matches(self: ElfFixture, ran: process.RunResult) bool {
        return ran.term == .exited and ran.term.exited == self.status and
            mem.eql(u8, ran.stdout, self.stdout) and ran.stderr.len == 0;
    }
};

const elf_fixtures = [_]ElfFixture{
    .{ .name = "empty", .source = "fn main() {}\n" },
    .{ .name = "exit7", .source = "fn main() { std::process::exit(7); }\n", .status = 7 },
    .{ .name = "hi", .source = "fn main() { println!(\"hi\"); }\n", .stdout = "hi\n" },
    .{
        .name = "sum",
        .source = "fn main() { let x: u64 = (1..=10).sum(); println!(\"sum={}\", x); }\n",
        .stdout = "sum=55\n",
    },
};

// Only these fixed sources run directly. Build in a fresh private directory
// before unpacking external crates, so a stale executable cannot pass a test.
fn installedElf(a: A, io: Io, program: S, dir: S) !u8 {
    const at = try fixtureDir(a, io, dir, "elf");
    var bad: u8 = 0;
    for (elf_fixtures) |fixture| {
        const source = try fmt.allocPrint(a, "{s}.rs", .{fixture.name});
        try cwd().writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ at, source }), .data = fixture.source });
        const output = try fs.path.join(a, &.{ at, fixture.name });
        const built = try execute(a, io, &.{ program, build_word, source, "-o", output }, at);
        if (!passes(built)) {
            print("ELF {s}: build failed ({any})\n{s}{s}\n", .{
                source,
                built.term,
                tail(built.stdout),
                tail(built.stderr),
            });
            bad = 1;
            continue;
        }
        // A loader uses program headers. A packager's strip also needs the
        // allocated sections, and can silently discard them even on success.
        for ([_]bool{ false, true }) |stripped| {
            if (stripped) {
                const result = try execute(a, io, &.{ "strip", "--strip-all", output }, at);
                if (!passes(result)) {
                    print("ELF {s}: strip failed ({any})\n{s}{s}\n", .{
                        source,
                        result.term,
                        tail(result.stdout),
                        tail(result.stderr),
                    });
                    bad = 1;
                    break;
                }
            }
            const stage: S = if (stripped) "after strip" else "as built";
            const ran = execute(a, io, &.{output}, at) catch |err| {
                print("ELF {s} {s}: cannot launch ({t})\n", .{ source, stage, err });
                return err;
            };
            if (!fixture.matches(ran)) {
                print(
                    "ELF {s} {s}: expected exit {d}, stdout \"{f}\", empty stderr; got {any}, stdout \"{f}\", stderr \"{f}\"\n",
                    .{
                        source,                              stage,
                        fixture.status,                      std.zig.fmtString(fixture.stdout),
                        ran.term,                            std.zig.fmtString(tail(ran.stdout)),
                        std.zig.fmtString(tail(ran.stderr)),
                    },
                );
                bad = 1;
            } else print("ELF {s} {s}: passes\n", .{ source, stage });
        }
    }
    try cwd().deleteTree(io, at);
    return bad;
}

fn installed(a: A, io: Io, blaze: S, version: S, given: S) !u8 {
    try cwd().createDirPath(io, given);
    const dir = try cwd().realPathFileAlloc(io, given, a);
    const program = try cwd().realPathFileAlloc(io, blaze, a);
    const says = try execute(a, io, &.{ program, "--version" }, dir);
    var words = mem.tokenizeAny(u8, says.stdout, " \n");
    _ = words.next();
    if (!mem.eql(u8, words.next() orelse "", version)) {
        print("release: blaze --version prints {s}\n", .{says.stdout});
        return 1;
    }
    var bad: u8 = 0;
    if (builtin.os.tag == .linux) {
        if (builtin.cpu.arch == .x86_64) bad |= try installedPackages(a, io, program, dir);
        bad |= try installedElf(a, io, program, dir);
        bad |= try installedNative(a, io, program, dir);
        bad |= try installedProbes(a, io, program, dir);
    }
    var bytes: Io.Reader = .fixed(try get(a, io, ripgrep.url, ripgrep.sha256));
    var gzip: flate.Decompress = .init(&bytes, .gzip, try a.alloc(u8, flate.max_window_len));
    const root = try cwd().openDir(io, dir, .{});
    defer root.close(io);
    try root.deleteTree(io, ripgrep.folder);
    try std.tar.extract(io, root, &gzip.reader, .{});
    const hello = try make(a, io, dir);
    for (uses) |use| {
        const at = switch (use.of) {
            .hello => hello,
            .ripgrep => try fs.path.join(a, &.{ dir, ripgrep.folder }),
        };
        const start: Io.Timestamp = .now(io, .awake);
        const ran = try execute(a, io, try mem.concat(a, S, &.{ &.{program}, use.words }), at);
        const seconds = @as(f64, @floatFromInt(start.untilNow(io, .awake).toMilliseconds())) / 1000;
        const good = passes(ran) and mem.find(u8, ran.stdout, use.prints) != null;
        const known = for (use.fails) |f| {
            if (f.os == builtin.os.tag and (f.version.len == 0 or mem.eql(u8, f.version, version))) break true;
        } else false;
        print("{t}: blaze {s}: {s}{s} after {d:.1} s\n", .{
            use.of,
            try mem.join(a, " ", use.words),
            if (good) "passes" else "fails",
            if (known) ", and is known to fail" else "",
            seconds,
        });
        if (!good) print("{s}{s}\n", .{ tail(ran.stdout), tail(ran.stderr) });
        if (good == known) bad = 1;
    }
    return bad;
}

/// The names of the packages that have a program, in order.
fn withProgram(a: A, io: Io, packages: S) ![]const S {
    var names: ArrayList(S) = .empty;
    var dir = try cwd().openDir(io, packages, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind == .directory) {
            for ([_]S{ "src/main.bl", "src/bin" }) |file| {
                dir.access(io, try fs.path.join(a, &.{ entry.name, file }), .{}) catch |err|
                    if (err == error.FileNotFound) continue else return err;
                break try names.append(a, try a.dupe(u8, entry.name));
            }
        }
    }
    mem.sort(S, names.items, {}, struct {
        fn before(_: void, x: S, y: S) bool {
            return mem.lessThan(u8, x, y);
        }
    }.before);
    return names.items;
}

/// Packages with a program that cannot be built yet, and why. A name goes as soon as its programs are built on the Mac.
const waiting = [_][2]S{
    .{ "bfind", "a pointer inside the formatting of a panic counts as state" },
    .{ "bgit", "slices made inside derived formatting count as state" },
    .{ "gpu", "casts of pointers inside iterators count as state" },
    .{ "shell", "core sorts, and own ends vectors of triples, without using up what has to be" },
    .{ "site-gen", "casts and slices count as state, and the end of a capability as alloc, in limited functions" },
};

fn whyNot(name: S) ?S {
    for (waiting) |row| if (mem.eql(u8, row[0], name)) return row[1];
    return null;
}

/// `blaze check` and the tests of a package make no program at full speed, so a fault there showed only at the user's.
fn programs(a: A, io: Io, blaze: S) !u8 {
    const program = try cwd().realPathFileAlloc(io, blaze, a);
    const repo = fs.path.dirname(try cwd().realPathFileAlloc(io, ".", a)) orelse return error.MissingCheckout;
    const packages = try fs.path.join(a, &.{ repo, packages_folder });
    const names = try withProgram(a, io, packages);
    var bad: usize = 0;
    for (names) |name| {
        const from = Io.Timestamp.now(io, .awake);
        const ran = try execute(a, io, &.{ program, build_word, name, "--opt", "speed" }, packages);
        print("{s} {s} in {d} s\n", .{
            name,
            if (passes(ran)) "built" else "NOT BUILT",
            from.untilNow(io, .awake).toSeconds(),
        });
        const why = whyNot(name);
        if (passes(ran)) {
            if (why == null or builtin.os.tag != .macos) continue;
            print("{s} is built now: take it out of `waiting`\n", .{name});
        } else {
            print("{any}\n{s}{s}\n", .{ ran.term, tail(ran.stdout), tail(ran.stderr) });
            if (why) |reason| {
                print("{s} is known: {s}\n", .{ name, reason });
                continue;
            }
        }
        bad += 1;
    }
    print("{d} of {d} packages are not as expected\n", .{ bad, names.len });
    return @intFromBool(bad != 0 or names.len == 0);
}

fn tail(text: S) S {
    return text[text.len -| 3000..];
}

pub fn main(init: process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    const command = if (args.len > 1) args[1] else "";
    const rest = args[@min(2, args.len)..];
    if ((mem.eql(u8, command, "merge-library") and rest.len == 0) or
        (mem.eql(u8, command, "write-library") and rest.len == 1))
    {
        try LibraryEdit.run(
            a,
            io,
            init.environ_map,
            ".",
            init.environ_map.get("HOME") orelse return error.NoHome,
            if (rest.len == 1) rest[0] else null,
        );
        return 0;
    }
    if (mem.eql(u8, command, library_name) and rest.len == 2) {
        try library(a, io, rest[0], rest[1]);
    } else if (mem.eql(u8, command, "sum") and rest.len == 1) {
        print("{s}\n", .{try librarySum(a, io, rest[0], pins.library_digest)});
    } else if (mem.eql(u8, command, "zig") and rest.len == 1) {
        inline for (pins.zigs) |zig| {
            try write(a, io, rest[0], comptime zig.input.file(), try get(a, io, zig.source, zig.input.sha256));
        }
    } else if (mem.eql(u8, command, "archive") and rest.len == 4) {
        try archive(a, io, rest[0], rest[1], rest[2], rest[3]);
    } else if (mem.eql(u8, command, "installed") and rest.len == 3) {
        return installed(a, io, rest[0], rest[1], rest[2]);
    } else if (mem.eql(u8, command, "programs") and rest.len == 1) {
        return programs(a, io, rest[0]);
    } else {
        print(
            "usage: release merge-library | write-library DIR | library PATCH OUT | sum LIBRARY | zig OUT | archive VERSION TRIPLE BIN OUT | installed BLAZE VERSION DIR | programs BLAZE\n",
            .{},
        );
        return 2;
    }
    return 0;
}

test "release: a package has a program with a main file or a folder of them" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_]S{ "two/src/bin", "one/src", "none/src" }) |path| try tmp.dir.createDirPath(t.io, path);
    for ([_]S{ "one/src/main.bl", "none/src/lib.bl", "project.bl" }) |path| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = path, .data = "" });
    }
    const names = try withProgram(a, t.io, try tmp.dir.realPathFileAlloc(t.io, ".", a));
    try t.expectEqual(2, names.len);
    try t.expectEqualStrings("one", names[0]);
    try t.expectEqualStrings("two", names[1]);
}

test "release: standalone ELF requires exact exit, stdout and stderr" {
    const t = testing;
    var hi = "hi\n".*;
    var sum = "sum=55\n".*;
    var ran: process.RunResult = .{ .term = .{ .exited = 0 }, .stdout = &.{}, .stderr = &.{} };
    try t.expect(elf_fixtures[0].matches(ran));
    try t.expect(!elf_fixtures[1].matches(ran));
    ran.term = .{ .exited = 7 };
    try t.expect(elf_fixtures[1].matches(ran));
    ran.term = .{ .exited = 0 };
    ran.stdout = &hi;
    try t.expect(elf_fixtures[2].matches(ran));
    ran.stdout = hi[0..2];
    try t.expect(!elf_fixtures[2].matches(ran));
    ran.stdout = &sum;
    try t.expect(elf_fixtures[3].matches(ran));
    ran.stderr = &hi;
    try t.expect(!elf_fixtures[3].matches(ran));
    ran.stderr = &.{};
    ran.term = .{ .signal = .SEGV };
    try t.expect(!elf_fixtures[3].matches(ran));
}

// The patch without this gives the changed library the name of the old one, and only main's tests on Linux would tell.
test "release: the library that is pinned is the one that the patch makes" {
    const t = testing;
    const text = @embedFile("library.patch");
    const right = try libraryDigest(text);
    try t.expectEqualStrings(&right, pins.library_digest);
    try t.expect(mem.find(u8, text, "\n+" ++ pins.library_digest ++ "\ndiff --git ") != null);
    try t.expectError(error.LibraryHasNoDigest, libraryDigest("diff --git a/x b/x\ndiff --git a/y b/y\n"));
}

test "release: additions and replacements must match the upstream source" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const text =
        "diff --git a/x b/x\n--- a/x\n+++ b/x\n@@ -2,2 +2,3 @@ f\n two\n+new\n three\ndiff --git a/y b/y\n--- /dev/null\n+++ b/y\n@@ -0,0 +1 @@\n+all\n";
    var files: Files = .empty;
    try files.put(a, "x", .{ .bytes = "one\ntwo\nthree\nfour\n" });
    try patch(a, &files, text);
    try t.expectEqualStrings("one\ntwo\nnew\nthree\nfour\n", files.get("x").?.bytes);
    try t.expectEqualStrings("all\n", files.get("y").?.bytes);
    try t.expectError(error.PatchDoesNotFit, patch(a, &files, text));
    const replace = "diff --git a/x b/x\n--- a/x\n+++ b/x\n@@ -2,2 +2 @@\n-two\n-new\n+changed\n";
    try patch(a, &files, replace);
    try t.expectEqualStrings("one\nchanged\nthree\nfour\n", files.get("x").?.bytes);
    try t.expectError(error.PatchDoesNotFit, patch(a, &files, replace));
    try t.expectError(error.UnsupportedLibraryPatch, validatePatch("diff --git a/x b/x\n--- a/x\n+++ /dev/null\n"));
    try t.expectError(error.UnsupportedLibraryPatch, validatePatch("diff --git a/x b/y\nrename from x\nrename to y\n"));
    try t.expectError(error.PatchTakesAway, patch(a, &files, "diff --git a/x b/x\n+++ b/x\n@@ -1 +0,0 @@\n-one\n"));
}

test "release: what is packed unpacks to the same, and twice to the same bytes" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var files: Files = .empty;
    try files.put(a, "src/one", .{ .bytes = "1" });
    try files.put(a, "blaze", .{ .bytes = "program", .executable = true });
    const bytes = try pack(a, &files, "top");
    try t.expectEqualStrings(bytes, try pack(a, &files, "top"));
    var in: Io.Reader = .fixed(bytes);
    var gzip: flate.Decompress = .init(&in, .gzip, try a.alloc(u8, flate.max_window_len));
    const got = try unpack(a, &gzip.reader, "top/");
    try t.expectEqual(2, got.count());
    try t.expect(got.get("blaze").?.executable and !got.get("src/one").?.executable);
    try t.expectEqualStrings("1", got.get("src/one").?.bytes);
}

const LibraryEdit = struct {
    a: A,
    io: Io,
    root: S,
    git_env: *const process.Environ.Map,

    /// What git gets for a repository that this tool makes. Without a home it finds none of the user's settings, which
    /// change the bytes of a diff, or with `core.fsmonitor` lose what `write-library` stages from another folder.
    fn isolatedGitEnv(a: A, user: *const process.Environ.Map) !process.Environ.Map {
        var env: process.Environ.Map = .init(a);
        if (user.get("PATH")) |path| try env.put("PATH", path);
        try env.put("GIT_CONFIG_NOSYSTEM", "1");
        try env.put("GIT_ATTR_NOSYSTEM", "1");
        return env;
    }

    fn git(self: LibraryEdit, args: []const S) !S {
        const who = [_]S{ "git", "-c", "user.name=release", "-c", "user.email=release@localhost" };
        const r = try process.run(self.a, self.io, .{
            .argv = try mem.concat(self.a, S, &.{ &who, args }),
            .cwd = .{ .path = self.root },
            .environ_map = self.git_env,
        });
        if (!passes(r)) {
            if (!builtin.is_test) print("{s}{s}", .{ r.stdout, r.stderr });
            return error.GitFailed;
        }
        return mem.cutSuffix(u8, r.stdout, "\n") orelse r.stdout;
    }

    fn snapshot(self: LibraryEdit, up: S, parent: S, p: S) !S {
        try put(self.a, self.io, self.root, change_file, p);
        _ = try self.git(&.{ "read-tree", up });
        _ = try self.git(&.{ "apply", "--cached", change_file });
        _ = try self.git(&.{ "update-index", "--force-remove", digest_mark });
        return self.git(&.{ "commit-tree", try self.git(&.{"write-tree"}), "-p", parent, "-m", "source" });
    }

    fn diff(self: LibraryEdit, algorithm: S, context: S, path: S) !S {
        const text = try self.git(&.{
            "-c",           "core.quotePath=false", "diff",            "--cached", "--no-renames", algorithm, context,
            "--full-index", "--src-prefix=a/",      "--dst-prefix=b/", "up",       "--",           path,
        });
        return mem.concat(self.a, u8, &.{ text, "\n" });
    }

    fn supported(text: S) bool {
        validatePatch(text) catch return false;
        return true;
    }

    fn take(rest: *S, next: S) S {
        const end = if (mem.find(u8, rest.*, next)) |at| at + 1 else rest.len;
        const part = rest.*[0..end];
        rest.* = rest.*[end..];
        return part;
    }

    // Between hunks, every old line maps to the new line at the same offset. Two diffs of the same index
    // can switch there if they agree on both coordinates, even if their hunks include different context.
    const Gap = struct {
        first: i64,
        last: i64,
        offset: i64,

        fn after(range: S) !i64 {
            var parts = mem.splitScalar(u8, range, ',');
            const start: i64 = try fmt.parseInt(u32, parts.first(), 10);
            return start + if (parts.next()) |n| try fmt.parseInt(u32, n, 10) else @as(u32, 1);
        }

        fn next(rest: *S) !Gap {
            const hunk = take(rest, "\n@@ -");
            const eof = std.math.maxInt(i64);
            if (rest.len == 0) return .{ .first = eof, .last = eof, .offset = 0 };
            var ranges = mem.tokenizeAny(u8, hunk, "@ -+");
            const old = try after(ranges.next() orelse return error.BadPatch);
            const new = try after(ranges.next() orelse return error.BadPatch);
            var following = mem.tokenizeAny(u8, rest.*, "@ -,");
            const last = try fmt.parseInt(u32, following.next() orelse return error.BadPatch, 10);
            return .{ .first = old, .last = last, .offset = new - old };
        }
    };

    fn matchingHunks(file: *S, alt: *S) !S {
        const first = file.*;
        const other = alt.*;
        var left = try Gap.next(file);
        var right = try Gap.next(alt);
        while (left.offset != right.offset or left.first > right.last or right.first > left.last) {
            if (left.last < right.last) left = try Gap.next(file) else right = try Gap.next(alt);
        }
        const original = first[0 .. first.len - file.len];
        const replacement = other[0 .. other.len - alt.len];
        return if (!supported(original) and supported(replacement)) replacement else original;
    }

    fn replacements(a: A, first: S, other: S, narrower: bool) !S {
        var out: ArrayList(u8) = .empty;
        var files = first;
        var alternatives = other;
        while (files.len != 0) {
            var file = take(&files, "\ndiff --git ");
            var alt = take(&alternatives, "\ndiff --git ");
            if (!mem.eql(u8, mem.sliceTo(file, '\n'), mem.sliceTo(alt, '\n'))) return error.BadPatch;
            if (supported(file)) {
                try out.appendSlice(a, file);
            } else if (narrower or supported(alt)) {
                try out.appendSlice(a, alt);
            } else {
                try out.appendSlice(a, take(&file, "\n@@ -"));
                _ = take(&alt, "\n@@ -");
                while (file.len != 0) try out.appendSlice(a, try matchingHunks(&file, &alt));
            }
        }
        if (alternatives.len != 0) return error.BadPatch;
        return out.items;
    }

    fn body(self: LibraryEdit) !S {
        const methods = [_]S{ "--histogram", "--diff-algorithm=myers", "--patience", "--minimal" };
        var text: S = "";
        for ([_]S{ "-U3", "-U2", "-U1" }) |context| {
            for (methods, 0..) |method, i| {
                const other = try self.diff(method, context, ".");
                text = if (text.len == 0) other else try replacements(self.a, text, other, i == 0);
                if (supported(text)) return text;
            }
        }
        try validatePatch(text);
        return text;
    }

    fn filesOf(self: LibraryEdit, tree: S) !Files {
        var tar: Io.Reader = .fixed(try self.git(&.{ "archive", "--format=tar", tree }));
        return unpack(self.a, &tar, "");
    }

    /// The checksum of the archive that `library` will make. It has only upstream and the patch, so an edit that its
    /// reader loses, such as an executable bit, must stop here, before a pin names an archive that nobody can make.
    fn archiveSum(self: LibraryEdit, text: S) ![64]u8 {
        const want = try self.filesOf(try self.git(&.{"write-tree"}));
        var made = try self.filesOf("up");
        try patch(self.a, &made, text);
        for (want.keys(), want.values()) |path, file| {
            if (made.get(path)) |same| {
                if (same.executable == file.executable and mem.eql(u8, same.bytes, file.bytes)) continue;
            }
            if (!builtin.is_test) print("The patch cannot carry the change of {s}.\n", .{path});
            return error.UnsupportedLibraryPatch;
        }
        if (made.count() != want.count()) return error.UnsupportedLibraryPatch;
        return sha256(try pack(self.a, &made, library_name));
    }

    fn run(a: A, io: Io, user: *const process.Environ.Map, at: S, home: S, edit: ?S) !void {
        // The archive says which files are executable, and Windows keeps no such bit.
        if (builtin.os.tag == .windows) return error.NoExecutableBit;
        const here: LibraryEdit = .{ .a = a, .io = io, .root = at, .git_env = user };
        const ours = try here.git(&.{ "rev-parse", "HEAD" });
        const theirs = if (edit == null) try here.git(&.{ "rev-parse", "MERGE_HEAD" }) else "";
        const base = if (edit == null) try here.git(&.{ "merge-base", ours, theirs }) else ours;
        var changes: [3]S = undefined;
        var cached: ?struct { path: S, change: S, rev: S } = null;
        for ([_]S{ base, ours, theirs }, 0..) |rev, i| {
            if (edit != null and i != 0) break;
            changes[i] = if (edit != null)
                try cwd().readFileAlloc(io, try fs.path.join(a, &.{ at, "library.patch" }), a, .unlimited)
            else
                try mem.concat(
                    a,
                    u8,
                    &.{ try here.git(&.{ "show", try mem.concat(a, u8, &.{ rev, ":compiler/library.patch" }) }), "\n" },
                );
            const dir = try fs.path.join(a, &.{ home, ".blaze/library", &try libraryDigest(changes[i]), library_name });
            cwd().access(io, dir, .{}) catch |err| switch (err) {
                error.FileNotFound => continue,
                else => return err,
            };
            cached = .{ .path = dir, .change = changes[i], .rev = rev };
        }
        var random: [8]u8 = undefined;
        io.random(&random);
        const root = try fmt.allocPrint(a, "{s}/.zig-cache/library-{s}-{s}", .{
            at,
            ours,
            if (edit == null) theirs else &fmt.bytesToHex(random, .lower),
        });
        const env = try isolatedGitEnv(a, user);
        const work: LibraryEdit = .{ .a = a, .io = io, .root = root, .git_env = &env };
        const continuing = edit == null and
            if (cwd().access(io, try fs.path.join(a, &.{ root, ".git/MERGE_HEAD" }), .{}))
                true
            else |err| switch (err) {
                error.FileNotFound => false,
                else => return err,
            };
        if (!continuing) {
            const source = cached orelse return error.NeedInstalledLibrary;
            const original = try libraryDigest(source.change);
            const expected = if (edit != null)
                try cwd().readFileAlloc(io, try fs.path.join(a, &.{ at, "src/store/pins.zig" }), a, .unlimited)
            else
                try here.git(&.{ "show", try mem.concat(a, u8, &.{ source.rev, ":compiler/src/store/pins.zig" }) });
            const pinned = try LibraryPins.parse(a, expected);
            if (!mem.eql(u8, pinned.digest.bytes, &original)) {
                if (!builtin.is_test) print("library.patch and pins.zig disagree. Restore both and repeat.\n", .{});
                return error.WrongLibrary;
            }
            try checkLibrary(a, io, source.path, &original, pinned.sum.bytes);
            try cwd().createDir(io, root, .default_dir);
            try copy(a, io, source.path, root);
            _ = try work.git(&.{ "init", "-q" });
            _ = try work.git(&.{ "add", "-Af" });
            try put(a, io, root, change_file, source.change);
            _ = try work.git(&.{ "apply", "--cached", "-R", change_file });
            const up = try work.git(&.{"write-tree"});
            _ = try work.git(&.{ "update-ref", "refs/tags/up", up });
            if (edit) |dir| {
                _ = try work.git(&.{ "read-tree", "--empty" });
                const abs = try cwd().realPathFileAlloc(io, dir, a);
                _ = try work.git(&.{ try mem.concat(a, u8, &.{ "--work-tree=", abs }), "add", "-Af", "." });
            } else {
                const ancestor = try work.snapshot(
                    up,
                    try work.git(&.{ "commit-tree", up, "-m", "upstream" }),
                    changes[0],
                );
                const left = try work.snapshot(up, ancestor, changes[1]);
                const right = try work.snapshot(up, ancestor, changes[2]);
                _ = try work.git(&.{ "reset", "--hard", left });
                _ = try work.git(&.{ "clean", "-fdx" });
                _ = work.git(&.{ "merge", "--no-commit", "--no-ff", right }) catch |err| {
                    if ((try work.git(&.{ "ls-files", "-u" })).len == 0) return err;
                };
            }
        }
        const conflicts = try work.git(&.{ "diff", "--name-only", "--diff-filter=U" });
        if (conflicts.len != 0) {
            if (!builtin.is_test) print("Resolve in {s}, git add and repeat:\n{s}\n", .{ root, conflicts });
            return error.SourceConflict;
        }
        if (continuing) {
            if ((try work.git(&.{ "diff", "--name-only" })).len != 0 or
                (try work.git(&.{ "ls-files", "--others" })).len != 0)
            {
                return error.UnstagedResolution;
            }
        }
        _ = try work.git(&.{ "update-index", "--force-remove", digest_mark });
        const edits = try work.body();
        const digest = sha256(edits);
        // The installed marker is read-only, and so is its copy.
        var marker = try staged(io, try fs.path.join(a, &.{ root, digest_mark }), digest ++ "\n");
        defer marker.deinit(io);
        try marker.replace(io);
        _ = try work.git(&.{ "add", "-f", digest_mark });
        const text = try mem.concat(a, u8, &.{ try work.diff("--histogram", "-U3", digest_mark), edits });
        if (!mem.eql(u8, &try libraryDigest(text), &digest)) return error.WrongLibrary;
        const sum = try work.archiveSum(text);
        try work.install(home, &digest, &sum, random);
        try publish(a, io, at, text, &digest, &sum);
        if (!builtin.is_test) print("library {s}\n", .{digest});
        try cwd().deleteTree(io, root);
    }

    fn install(self: LibraryEdit, home: S, digest: S, sum: S, random: [8]u8) !void {
        const a = self.a;
        const io = self.io;
        const parent = try fs.path.join(a, &.{ home, ".blaze/library", digest });
        const dest = try fs.path.join(a, &.{ parent, library_name });
        const out = try fmt.allocPrint(a, "{s}.tmp-{s}", .{ dest, fmt.bytesToHex(random, .lower) });
        try cwd().createDirPath(io, parent);
        try cwd().createDir(io, out, .default_dir);
        defer cwd().deleteTree(io, out) catch |err| print("cleanup {s}: {s}\n", .{ out, @errorName(err) });
        _ = try self.git(&.{
            "checkout-index",
            "-a",
            try mem.concat(a, u8, &.{ "--prefix=", try cwd().realPathFileAlloc(io, out, a), "/" }),
        });
        cwd().renamePreserve(out, cwd(), dest, io) catch |err| switch (err) {
            error.PathAlreadyExists, error.DirNotEmpty => {},
            else => return err,
        };
        try checkLibrary(a, io, dest, digest, sum);
    }

    /// Changes the patch and its pins together. A run that finds only one of them changed has no library to start from.
    fn publish(a: A, io: Io, at: S, text: S, digest: S, sum: S) !void {
        const patch_path = try fs.path.join(a, &.{ at, "library.patch" });
        const pins_path = try fs.path.join(a, &.{ at, "src/store/pins.zig" });
        const old = try cwd().readFileAlloc(io, patch_path, a, .unlimited);
        const updated = try repin(a, try cwd().readFileAlloc(io, pins_path, a, .unlimited), digest, sum);
        var next_patch = try staged(io, patch_path, text);
        defer next_patch.deinit(io);
        var next_pins = try staged(io, pins_path, updated);
        defer next_pins.deinit(io);
        var undo = try staged(io, patch_path, old);
        defer undo.deinit(io);
        try next_patch.replace(io);
        next_pins.replace(io) catch |err| {
            try undo.replace(io);
            return err;
        };
    }

    fn copy(a: A, io: Io, source: S, dest: S) !void {
        const r = try execute(a, io, &.{ "cp", "-R", try fs.path.join(a, &.{ source, "." }), dest }, ".");
        if (!passes(r)) {
            print("{s}", .{r.stderr});
            return error.CopyFailed;
        }
    }
};

fn repin(a: A, text: S, digest: S, sum: S) !S {
    // Git can group nearby pins and the unchanged lines between them.
    // Both sides must agree on everything except the regenerated values.
    const left = try pinSide(a, text, digest, sum, .ours);
    if (mem.find(u8, text, "<<<<<<< ") != null) {
        const right = try pinSide(a, text, digest, sum, .theirs);
        if (!mem.eql(u8, left, right)) return error.ResolveOtherPins;
    }
    return left;
}

const LibraryPins = struct {
    digest: Literal,
    sum: Literal,

    const Literal = struct {
        start: usize,
        bytes: S,

        fn read(tree: *const std.zig.Ast, node: std.zig.Ast.Node.Index) !Literal {
            if (tree.nodeTag(node) != .string_literal) return error.BadPins;
            const token = tree.nodeMainToken(node);
            const quoted = tree.tokenSlice(token);
            return .{ .start = tree.tokenStart(token) + 1, .bytes = quoted[1 .. quoted.len - 1] };
        }
    };

    fn parse(a: A, text: S) !LibraryPins {
        const source = try a.dupeSentinel(u8, text, 0);
        var tree = try std.zig.Ast.parse(a, source, .{ .recover = false });
        defer tree.deinit(a);
        if (tree.errors.len != 0) return error.BadPins;
        var digest: ?Literal = null;
        var sum: ?Literal = null;
        for (tree.rootDecls()) |node| {
            const decl = tree.fullVarDecl(node) orelse continue;
            const name = tree.tokenSlice(decl.ast.mut_token + 1);
            const value = decl.ast.init_node.unwrap() orelse continue;
            if (mem.eql(u8, name, "library_digest")) {
                if (digest != null) return error.BadPins;
                digest = try Literal.read(&tree, value);
            } else if (mem.eql(u8, name, library_name)) {
                if (sum != null) return error.BadPins;
                var buffer: [2]std.zig.Ast.Node.Index = undefined;
                const init = tree.fullStructInit(&buffer, value) orelse return error.BadPins;
                for (init.ast.fields) |field| {
                    if (!mem.eql(u8, tree.tokenSlice(tree.firstToken(field) - 2), "sha256")) continue;
                    if (sum != null) return error.BadPins;
                    sum = try Literal.read(&tree, field);
                }
                if (sum == null) return error.BadPins;
            }
        }
        return .{ .digest = digest orelse return error.BadPins, .sum = sum orelse return error.BadPins };
    }
};

const Part = enum { common, ours, base, theirs };

fn pinSide(a: A, text: S, digest: S, sum: S, side: Part) !S {
    var out: ArrayList(u8) = .empty;
    var part: Part = .common;
    var lines = mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        if (mem.startsWith(u8, line, "<<<<<<< ")) {
            if (part != .common) return error.BadPins;
            part = .ours;
            continue;
        }
        if (mem.startsWith(u8, line, "||||||| ")) {
            if (part != .ours) return error.BadPins;
            part = .base;
            continue;
        }
        if (mem.eql(u8, line, "=======")) {
            if (part != .ours and part != .base) return error.BadPins;
            part = .theirs;
            continue;
        }
        if (mem.startsWith(u8, line, ">>>>>>> ")) {
            if (part != .theirs) return error.BadPins;
            part = .common;
            continue;
        }
        if (part != .common and part != side) continue;
        try out.appendSlice(a, line);
        if (lines.peek() != null) try out.append(a, '\n');
    }
    if (part != .common) return error.BadPins;
    const old = try LibraryPins.parse(a, out.items);
    const first, const last, const first_bytes, const last_bytes = if (old.digest.start < old.sum.start)
        .{ old.digest, old.sum, digest, sum }
    else
        .{ old.sum, old.digest, sum, digest };
    try out.replaceRange(a, last.start, last.bytes.len, last_bytes);
    try out.replaceRange(a, first.start, first.bytes.len, first_bytes);
    return out.items;
}

test "release: merge and diff3 preserve shared lines and refuse unrelated pin changes" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const shared = "\n\npub const library: Input = .{\n";
    const left = "pub const library_digest = \"a\";" ++ shared ++ "    .sha256 = \"b\",\n";
    const right = "pub const library_digest = \"c\";" ++ shared ++ "    .sha256 = \"d\",\n";
    for ([_]S{ "", "||||||| base\n" ++ left }) |base| {
        const prefix = "<<<<<<< ours\n" ++ left;
        const suffix = ">>>>>>> theirs\n};\n";
        const input = try mem.concat(a, u8, &.{ prefix, base, "=======\n", right, suffix });
        try testing.expectEqualStrings(left ++ "};\n", try repin(a, input, "a", "b"));
        const other = try mem.concat(a, u8, &.{ prefix, base, "=======\n", right, "    .form = .gz,\n", suffix });
        try testing.expectError(error.ResolveOtherPins, repin(a, other, "a", "b"));
    }
    try testing.expectError(error.BadPins, repin(a, "<<<<<<< ours\n" ++ left, "a", "b"));
}

const LibrarySample = struct {
    a: A,
    io: Io,
    home: S,
    at: S,
    env: process.Environ.Map,

    fn init(a: A, io: Io, dir: Io.Dir) !LibrarySample {
        try dir.createDirPath(io, "compiler/.zig-cache");
        try dir.createDirPath(io, "compiler/src/store");
        const home = try dir.realPathFileAlloc(io, ".", a);
        const user = try testing.environ.createMap(a);
        const sample: LibrarySample = .{
            .a = a,
            .io = io,
            .home = home,
            .at = try fs.path.join(a, &.{ home, "compiler" }),
            .env = try LibraryEdit.isolatedGitEnv(a, &user),
        };
        _ = try sample.repo().git(&.{ "init", "-q", home });
        return sample;
    }

    fn repo(self: *const LibrarySample) LibraryEdit {
        return .{ .a = self.a, .io = self.io, .root = self.at, .git_env = &self.env };
    }

    fn commit(self: *const LibrarySample, line: S, cache: ?Files) !S {
        const a = self.a;
        const body = try mem.concat(a, u8, &.{
            "diff --git a/src b/src\nnew file mode 100644\n--- /dev/null\n+++ b/src\n@@ -0,0 +1 @@\n+",
            line,
            "\n",
        });
        const digest = sha256(body);
        try put(a, self.io, self.at, "library.patch", try mem.concat(a, u8, &.{
            "diff --git a/DIGEST b/DIGEST\nnew file mode 100644\n--- /dev/null\n+++ b/DIGEST\n@@ -0,0 +1 @@\n+",
            &digest,
            "\n",
            body,
        }));
        const sum = if (cache) |files| blk: {
            const lib = try self.install(line);
            for (files.keys(), files.values()) |name, file| {
                try put(a, self.io, lib, name, file.bytes);
                if (file.executable) {
                    const path = try fs.path.join(a, &.{ lib, name });
                    try cwd().setFilePermissions(self.io, path, .fromMode(0o555), .{});
                }
            }
            break :blk try librarySum(a, self.io, lib, &digest);
        } else digest;
        try put(a, self.io, self.at, "src/store/pins.zig", try fmt.allocPrint(
            a,
            "pub const library_digest = \"{s}\";\npub const library: Input = .{{\n    .name = \"library\",\n    .sha256 = \"{s}\",\n}};\n",
            .{ digest, sum },
        ));
        _ = try self.repo().git(&.{ "add", "library.patch", "src/store/pins.zig" });
        _ = try self.repo().git(&.{ "commit", "-qm", line });
        return self.repo().git(&.{ "rev-parse", "HEAD" });
    }

    fn installed(self: *const LibrarySample) !S {
        const digest = try libraryDigest(try self.patch());
        return fs.path.join(self.a, &.{ self.home, ".blaze/library", &digest, library_name });
    }

    fn install(self: *const LibrarySample, line: S) !S {
        const lib = try self.installed();
        try cwd().createDirPath(self.io, lib);
        const digest = try libraryDigest(try self.patch());
        try put(self.a, self.io, lib, digest_mark, try mem.concat(self.a, u8, &.{ &digest, "\n" }));
        const marker = try fs.path.join(self.a, &.{ lib, digest_mark });
        try cwd().setFilePermissions(self.io, marker, .fromMode(0o444), .{});
        try put(self.a, self.io, lib, "src", try mem.concat(self.a, u8, &.{ line, "\n" }));
        return lib;
    }

    fn patch(self: *const LibrarySample) !S {
        const path = try fs.path.join(self.a, &.{ self.at, "library.patch" });
        return cwd().readFileAlloc(self.io, path, self.a, .unlimited);
    }
};

test "release: merge source conflicts once and resume from the resolved index" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const sample: LibrarySample = try .init(a, io, tmp.dir);
    const repo = sample.repo();
    const base = try sample.commit("base", null);
    const left = try sample.commit("left", .empty);
    _ = try repo.git(&.{ "checkout", "-q", "--detach", base });
    const right = try sample.commit("right", null);
    try t.expectError(error.GitFailed, repo.git(&.{ "merge", "--no-commit", left }));
    try t.expectError(error.SourceConflict, LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, null));
    var work = repo;
    work.root = try fmt.allocPrint(a, "{s}/.zig-cache/library-{s}-{s}", .{ sample.at, right, left });
    try put(a, io, work.root, "src", "both\n");
    _ = try work.git(&.{ "add", "src" });
    try LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, null);
    const lib = try sample.installed();
    try t.expectEqualStrings(
        "both\n",
        try cwd().readFileAlloc(io, try fs.path.join(a, &.{ lib, "src" }), a, .unlimited),
    );
    const merged = try sample.patch();
    try LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, lib);
    try t.expectEqualStrings(merged, try sample.patch());
}

test "release: write-library makes the same patch whatever the user set for git" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var patches: [2]S = undefined;
    for (&patches, [_]bool{ false, true }) |*made, set| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const sample: LibrarySample = try .init(a, io, tmp.dir);
        const old = "title\n\nold\na\nb\nb\nstop\n";
        const new = "title\n\nnew\nb\na\nfinish\n";
        var files: Files = .empty;
        try files.put(a, "notes", .{ .bytes = old });
        _ = try sample.commit("left", files);
        const edited = try fs.path.join(a, &.{ sample.home, "edited" });
        const lib = try sample.installed();
        try LibraryEdit.copy(a, io, lib, edited);
        try put(a, io, edited, "notes", new);
        try put(a, io, edited, "Acafé.rs", "ok\n");
        try put(a, io, edited, "src", "more\n");
        var user = try LibraryEdit.isolatedGitEnv(a, &sample.env);
        if (set) {
            try tmp.dir.writeFile(io, .{ .sub_path = "config", .data =
                \\[core]
                \\    fsmonitor = true
                \\[diff]
                \\    suppressBlankEmpty = true
                \\    context = 0
                \\    algorithm = minimal
                \\
            });
            try user.put("GIT_CONFIG_GLOBAL", try fs.path.join(a, &.{ sample.home, "config" }));
        }
        try LibraryEdit.run(a, io, &user, sample.at, sample.home, edited);
        made.* = try sample.patch();
        try t.expect(mem.find(u8, made.*, "\n \n-old\n+new\n") != null);
        try t.expect(mem.endsWith(u8, made.*, "\n+more\n"));
        try patch(a, &files, made.*);
        try t.expectEqualStrings(new, files.get("notes").?.bytes);
        try t.expectEqualStrings("ok\n", (files.get("Acafé.rs") orelse return error.MissingFile).bytes);
        const sum = sha256(try pack(a, &files, library_name));
        const pinned = try tmp.dir.readFileAlloc(io, "compiler/src/store/pins.zig", a, .unlimited);
        try t.expect(mem.find(u8, pinned, &sum) != null);
    }
    try t.expectEqualStrings(patches[0], patches[1]);
}

test "release: write-library keeps replacements even when Git splits off a deletion" {
    const notes = "old\nitem\nitem\nend\n";
    const changed = "new\nitem\nitem\nold\nend\n";
    const letters = "A\nB\nB\n";
    const reordered = "B\nA\nC\n";
    const near = "1\n2\n3\n4\n5\n";
    const far = near ++ "6\n7\n8\n9\n10\n";
    try checkLibraryEdits(&.{
        .{ .name = "notes", .old = notes, .new = changed },
        .{ .name = "letters", .old = letters, .new = reordered },
        .{ .name = "values", .old = "60\n200\n", .new = "200\n200\n60\n201\n" },
        .{ .name = "separate", .old = notes ++ far ++ letters, .new = changed ++ far ++ reordered },
        .{ .name = "nearby", .old = notes ++ near ++ letters, .new = changed ++ near ++ reordered },
    });
}

test "release: write-library combines replacements with different amounts of context" {
    const gap = "1\n2\n3\n4\n5\n6\n7\n8\n9\n10\n";
    try checkLibraryEdits(&.{.{
        .name = "sort",
        .old = "a\nb\nc\n" ++ gap ++ "min\nfive\nmin\nmax\nsixty\ntwo hundred\n",
        .new = "d\nc\na\nc\nc\nb\n" ++ gap ++ "five\nmin\nfour\nfive\nsix\nfive\nsix\nmin\nmax\nsixty\ntwo hundred\n",
    }});
}

test "release: write-library omits an unchanged final line without a newline from the context" {
    try checkLibraryEdits(&.{.{
        .name = "bindings",
        .old = "first\nsecond\nlast",
        .new = "first\nextra\nsecond\nlast",
    }});
}

fn checkLibraryEdits(files: []const struct { name: S, old: S, new: S }) !void {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const sample: LibrarySample = try .init(a, io, tmp.dir);
    const edited = try fs.path.join(a, &.{ sample.home, "edited" });
    var applied: Files = .empty;
    for (files) |file| try applied.put(a, file.name, .{ .bytes = file.old });
    _ = try sample.commit("left", applied);
    const lib = try sample.installed();
    try LibraryEdit.copy(a, io, lib, edited);
    for (files) |file| try put(a, io, edited, file.name, file.new);
    const user: process.Environ.Map = .init(a);
    try LibraryEdit.run(a, io, &user, sample.at, sample.home, edited);
    const made = try sample.patch();
    try patch(a, &applied, made);
    for (files) |file| try t.expectEqualStrings(file.new, applied.get(file.name).?.bytes);
    try LibraryEdit.run(a, io, &user, sample.at, sample.home, try sample.installed());
    try t.expectEqualStrings(made, try sample.patch());
}

test "release: write-library leaves the pins, patch and cache alone if the reader loses an edit" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    const cases = [_]struct { name: S, file: File }{
        .{ .name = "A café.rs", .file = .{ .bytes = "spaced\n" } },
        .{ .name = "A\".rs", .file = .{ .bytes = "quoted\n" } },
        .{ .name = ".keep", .file = .{ .bytes = "" } },
        .{ .name = "A.sh", .file = .{ .bytes = "run\n", .executable = true } },
    };
    for (cases) |case| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const sample: LibrarySample = try .init(a, io, tmp.dir);
        _ = try sample.commit("left", .empty);
        const before = try sample.patch();
        const pin_path = "compiler/src/store/pins.zig";
        const old_pins = try tmp.dir.readFileAlloc(io, pin_path, a, .unlimited);
        const digest = try libraryDigest(before);
        const lib = try sample.installed();
        const edited = try fs.path.join(a, &.{ sample.home, "edited" });
        try LibraryEdit.copy(a, io, lib, edited);
        try put(a, io, edited, case.name, case.file.bytes);
        if (case.file.executable) {
            try cwd().setFilePermissions(io, try fs.path.join(a, &.{ edited, case.name }), .executable_file, .{});
        }
        try t.expectError(
            error.UnsupportedLibraryPatch,
            LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, edited),
        );
        try t.expectEqualStrings(before, try sample.patch());
        try t.expectEqualStrings(old_pins, try tmp.dir.readFileAlloc(io, pin_path, a, .unlimited));
        try t.expectEqualStrings(&digest ++ "\n", try tmp.dir.readFileAlloc(io, "edited/DIGEST", a, .unlimited));
        var cache = try tmp.dir.openDir(io, ".blaze/library", .{ .iterate = true });
        defer cache.close(io);
        var entries = cache.iterate();
        try t.expectEqualStrings(&digest, (try entries.next(io)).?.name);
        try t.expect(try entries.next(io) == null);
    }
}

test "release: a cached library that lost an executable bit cannot change the pins" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const sample: LibrarySample = try .init(a, io, tmp.dir);
    var files: Files = .empty;
    try files.put(a, "tool", .{ .bytes = "echo ok\n", .executable = true });
    _ = try sample.commit("left", files);
    const before = try sample.patch();
    const path = "compiler/src/store/pins.zig";
    const pin = try tmp.dir.readFileAlloc(io, path, a, .unlimited);
    const lib = try sample.installed();
    try cwd().setFilePermissions(io, try fs.path.join(a, &.{ lib, "tool" }), .fromMode(0o444), .{});
    try t.expectError(error.WrongLibrary, LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, lib));
    try t.expectEqualStrings(before, try sample.patch());
    try t.expectEqualStrings(pin, try tmp.dir.readFileAlloc(io, path, a, .unlimited));
}

test "release: write-library checks the destination before it changes either pin" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const sample: LibrarySample = try .init(a, io, tmp.dir);
    _ = try sample.commit("before", .empty);
    const before = try sample.patch();
    const path = "compiler/src/store/pins.zig";
    const pin = try tmp.dir.readFileAlloc(io, path, a, .unlimited);
    const edited = try fs.path.join(a, &.{ sample.home, "edited" });
    try cwd().createDir(io, edited, .default_dir);
    try put(a, io, edited, "src", "after\n");
    try LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, edited);
    const dest = try sample.installed();
    try put(a, io, dest, "src", "stale\n");
    try put(a, io, sample.at, "library.patch", before);
    try tmp.dir.writeFile(io, .{ .sub_path = path, .data = pin });
    try t.expectError(error.WrongLibrary, LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, edited));
    try t.expectEqualStrings(before, try sample.patch());
    try t.expectEqualStrings(pin, try tmp.dir.readFileAlloc(io, path, a, .unlimited));
    try put(a, io, dest, "src", "after\n");
    try LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, edited);
    try t.expectEqualStrings(dest, try sample.installed());
}

test "release: a failed pins replacement leaves write-library retryable" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const sample: LibrarySample = try .init(a, io, tmp.dir);
    _ = try sample.commit("before", .empty);
    const before = try sample.patch();
    const path = "compiler/src/store/pins.zig";
    const pin = try tmp.dir.readFileAlloc(io, path, a, .unlimited);
    const edited = try fs.path.join(a, &.{ sample.home, "edited" });
    try cwd().createDir(io, edited, .default_dir);
    try put(a, io, edited, "src", "after\n");
    var ops = io.vtable.*;
    ops.dirRename = struct {
        fn rename(ctx: ?*anyopaque, from: Io.Dir, old: S, to: Io.Dir, new: S) Io.Dir.RenameError!void {
            if (mem.eql(u8, fs.path.basename(new), "pins.zig")) return error.AccessDenied;
            return testing.io.vtable.dirRename(ctx, from, old, to, new);
        }
    }.rename;
    var denied = io;
    denied.vtable = &ops;
    try t.expectError(error.AccessDenied, LibraryEdit.run(a, denied, &sample.env, sample.at, sample.home, edited));
    try t.expectEqualStrings(before, try sample.patch());
    try t.expectEqualStrings(pin, try tmp.dir.readFileAlloc(io, path, a, .unlimited));
    try LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, edited);
    try t.expect(mem.endsWith(u8, try sample.patch(), "\n+after\n"));
    try put(a, io, sample.at, "library.patch", before);
    try t.expectError(error.WrongLibrary, LibraryEdit.run(a, io, &sample.env, sample.at, sample.home, edited));
}

test "release: repinning preserves comments, spacing and unrelated checksums" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source =
        \\pub const library_digest = "{s}"; // Source
        \\pub const library: Input = .{{
        \\  .sha256  =  "{s}", // Archive
        \\}};
        \\pub const other: Input = .{{ .sha256 = "b" }};
    ;
    const old = try fmt.allocPrint(a, source, .{ "a", "b" });
    const new = try fmt.allocPrint(a, source, .{ "x", "y" });
    try testing.expectEqualStrings(new, try repin(a, old, "x", "y"));
}
