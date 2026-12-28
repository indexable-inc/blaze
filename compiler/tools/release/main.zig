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
const library_edit = @import("library_edit.zig");
const shared = @import("shared.zig");
const Files = shared.Files;
const digest_mark = shared.digest_mark;
const libraryDigest = shared.libraryDigest;
const library_name = shared.library_name;
const pack = shared.pack;
const passes = shared.passes;
const put = shared.put;
const sha256 = shared.sha256;

const build_word = "build";
const old_version = "0.20261202.0";
const new_version = "0.20261222.0";
const packages_folder = "packages";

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

fn write(a: A, io: Io, out: S, name: S, bytes: S) !void {
    try cwd().createDirPath(io, out);
    try cwd().writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ out, name }), .data = bytes });
    print("{s}  {s}\n", .{ sha256(bytes), name });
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
    var files = try shared.unpack(a, &xz.reader, "rust-src-nightly/rust-src/lib/rustlib/src/rust/library/");
    try shared.patch(a, &files, text);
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

fn copy(a: A, io: Io, source: S, dest: S) !void {
    const r = try execute(a, io, &.{ "cp", "-R", try fs.path.join(a, &.{ source, "." }), dest }, ".");
    if (!passes(r)) {
        print("{s}", .{r.stderr});
        return error.CopyFailed;
    }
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
        try copy(a, io, source, dest);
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
    if (mem.eql(u8, command, "write-library") and rest.len == 1) {
        const home = init.environ_map.get("HOME") orelse return error.NoHome;
        try library_edit.write(a, io, init.environ_map, ".", home, rest[0]);
    } else if (mem.eql(u8, command, "merge-library") and rest.len == 0) {
        const home = init.environ_map.get("HOME") orelse return error.NoHome;
        try library_edit.merge(a, io, init.environ_map, ".", home);
    } else if (mem.eql(u8, command, library_name) and rest.len == 2) {
        try library(a, io, rest[0], rest[1]);
    } else if (mem.eql(u8, command, "sum") and rest.len == 1) {
        var files = try shared.libraryFiles(a, io, rest[0], pins.library_digest);
        print("{s}\n", .{try shared.librarySum(a, &files)});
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

test {
    _ = library_edit;
}
