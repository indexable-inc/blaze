//! What rustc's program says, for a comparison with ours. Only the compiler's own programs run
//! unconfined. A program with code of a package goes through `confined.capture`, rustc's too, and
//! rustc builds it through `Confined`, since the macros of a package run inside rustc.
const std = @import("std");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
pub const Result = std.process.RunResult;
const Panic = @import("package/cfg.zig").Panic;
const Env = @import("package/model.zig").Env;
const Plan = @import("session.zig").Plan;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const fs = std.fs;
const log = std.log;
const mem = std.mem;
const process = std.process;

fn after(io: Io, seconds: i64) Io.Timeout {
    const timeout: Io.Timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(seconds) } };
    return timeout.toDeadline(io);
}

/// Runs a program of the compiler's own, unconfined.
fn fixture(a: A, io: Io, argv: []const S) !Result {
    return process.run(a, io, .{
        .argv = argv,
        .timeout = after(io, 5),
        .stdout_limit = .limited(1 << 20),
        .stderr_limit = .limited(1 << 20),
    });
}

pub fn match(expected: Result, actual: Result) !void {
    if (!std.meta.eql(expected.term, actual.term)) return error.StatusMismatch;
    if (!mem.eql(u8, expected.stdout, actual.stdout)) return error.StdoutMismatch;
    if (!samePanics(expected.stderr, actual.stderr)) return error.StderrMismatch;
}

/// Equal text, but for the number of the thread in each panic message, which every run has anew.
fn samePanics(expected: S, actual: S) bool {
    const end = ") panicked at ";
    var a = mem.splitSequence(u8, expected, end);
    var b = mem.splitSequence(u8, actual, end);
    while (a.next()) |x| {
        const y = b.next() orelse return false;
        const last = a.peek() == null;
        if (last != (b.peek() == null)) return false;
        if (last) return mem.eql(u8, x, y);
        const i = mem.trimEnd(u8, x, "0123456789");
        const j = mem.trimEnd(u8, y, "0123456789");
        if (i.len == x.len or j.len == y.len or !mem.eql(u8, i, j)) return false;
    }
    unreachable;
}

/// The caller supplies a built-in source. An empty worker command skips the
/// JIT and compares only the linked executable. No path from a package is allowed here.
/// `panic` is what the image does. False after `w` says what differs.
pub fn compare(
    a: A,
    io: Io,
    oracles: Oracles,
    source: S,
    worker_argv: []const S,
    image: *const Image,
    entry: u32,
    panic: Panic,
    w: *Io.Writer,
) !bool {
    const cwd = Io.Dir.cwd();
    const dir = try scratchDir(a, io);
    defer cwd.deleteTree(io, dir) catch |err| log.err("remove {s}: {t}", .{ dir, err });
    const src = try fs.path.join(a, &.{ dir, "entry.rs" });
    const exe = try fs.path.join(a, &.{ dir, if (@import("builtin").os.tag == .windows) "oracle.exe" else "oracle" });
    const argv = try command(
        a,
        panic,
        &.{ "--edition=2024", "-lSystem", try fmt.allocPrint(a, "--remap-path-prefix={s}/=", .{dir}), src, "-o", exe },
        &.{},
    );
    const id = try digest(a, dir, &.{argv}, &.{source});
    const oracle = try oracles.load(a, io, id) orelse blk: {
        try cwd.writeFile(io, .{ .sub_path = src, .data = source });
        try build(a, io, argv);
        const said = try fixture(a, io, &.{exe});
        try oracles.keep(a, io, id, said);
        break :blk said;
    };
    if (worker_argv.len != 0 and !try agree(oracle, try fixture(a, io, worker_argv), w)) return false;
    const linked = try fs.path.join(a, &.{ dir, "linked" });
    try image.write(a, io, linked, entry, "fixture");
    return agree(oracle, try fixture(a, io, &.{linked}), w);
}

/// False after `w` shows both sides of a mismatch.
pub fn agree(expected: Result, actual: Result, w: *Io.Writer) !bool {
    match(expected, actual) catch |err| {
        try w.print("{t}: rustc's {f}, ours {f}\n--- rustc's stdout, stderr\n{s}\n{s}\n--- ours\n{s}\n{s}\n", .{
            err,           expected.term, actual.term, expected.stdout, expected.stderr, actual.stdout,
            actual.stderr,
        });
        return false;
    };
    return true;
}

const Image = @import("../codegen/executable.zig").Image;
pub const Digest = [32]u8;
const add = @import("host/cache.zig").add;
const finish = @import("host/cache.zig").finish;
const Hash = std.crypto.hash.Blake3;

/// Of all that decides what rustc's program says: the commands, which name the compiler, and `inputs`,
/// the text or the digest of every file that they read. `scratch` is a new path in each run.
pub fn digest(a: A, scratch: S, commands: []const []const S, inputs: []const S) !Digest {
    var h = Hash.init(.{});
    add(&h, "oracle-v1");
    for (commands) |argv| {
        add(&h, "command");
        for (argv) |arg| add(&h, try mem.replaceOwned(u8, a, arg, scratch, ""));
    }
    for (inputs) |text| {
        add(&h, "input");
        add(&h, text);
    }
    return finish(&h);
}

/// What rustc's programs said, by the digest of what they were built from.
pub const Oracles = struct {
    dir: Io.Dir,

    pub fn open(io: Io, home: S) !Oracles {
        return .{ .dir = try Io.Dir.cwd().createDirPathOpen(io, home, .{}) };
    }

    pub fn load(o: Oracles, a: A, io: Io, id: Digest) !?Result {
        const bytes = o.dir.readFileAlloc(
            io,
            &fmt.bytesToHex(id, .lower),
            a,
            .limited(4 << 20),
        ) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        if (bytes.len < 41 or !mem.eql(u8, bytes[0..32], &checksum(id, bytes[32..]))) return error.CorruptOracle;
        const code = mem.readInt(u32, bytes[33..37], .little);
        const text = bytes[41..];
        const split = mem.readInt(u32, bytes[37..41], .little);
        if (split > text.len) return error.CorruptOracle;
        return .{ .stdout = text[0..split], .stderr = text[split..], .term = switch (bytes[32]) {
            0 => .{ .exited = std.math.cast(u8, code) orelse return error.CorruptOracle },
            1 => .{ .signal = @fromBackingInt(@as(@typeInfo(std.posix.SIG).@"enum".tag_type, @intCast(code))) },
            else => return error.CorruptOracle,
        } };
    }

    /// Whether the last run found that our compiler does not build this program. Only the grouping depends on it.
    pub fn marked(o: Oracles, io: Io, name: S) !bool {
        var buf: [256]u8 = undefined;
        o.dir.access(io, try fmt.bufPrint(&buf, "stopped-{s}", .{name}), .{}) catch |err|
            return if (err == error.FileNotFound) false else err;
        return true;
    }

    pub fn mark(o: Oracles, io: Io, name: S, stopped: bool) !void {
        var buf: [256]u8 = undefined;
        const path = try fmt.bufPrint(&buf, "stopped-{s}", .{name});
        if (stopped) return o.dir.writeFile(io, .{ .sub_path = path, .data = "" });
        o.dir.deleteFile(io, path) catch |err| if (err != error.FileNotFound) return err;
    }

    pub fn keep(o: Oracles, a: A, io: Io, id: Digest, r: Result) !void {
        var body: ArrayList(u8) = .empty;
        const kind: u8, const code: u32 = switch (r.term) {
            .exited => |n| .{ 0, n },
            .signal => |n| .{ 1, @intCast(@backingInt(n)) },
            .stopped, .unknown => return error.AbnormalTermination,
        };
        try body.append(a, kind);
        for ([_]u32{ code, @intCast(r.stdout.len) }) |n| {
            var word: [4]u8 = undefined;
            mem.writeInt(u32, &word, n, .little);
            try body.appendSlice(a, &word);
        }
        try body.appendSlice(a, r.stdout);
        try body.appendSlice(a, r.stderr);
        var tmp = try o.dir.createFileAtomic(io, &fmt.bytesToHex(id, .lower), .{ .replace = true });
        defer tmp.deinit(io);
        try tmp.file.writeStreamingAll(io, &checksum(id, body.items));
        try tmp.file.writeStreamingAll(io, body.items);
        try tmp.replace(io);
    }

    fn checksum(id: Digest, body: S) Digest {
        var h = Hash.init(.{});
        add(&h, &id);
        add(&h, body);
        return finish(&h);
    }
};

test "rust.rustc records keep the status and refuse another key or a changed byte" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const o: Oracles = .{ .dir = tmp.dir };
    const id = try digest(a, "/tmp/x", &.{&.{ "rustc", "/tmp/x/a.rs" }}, &.{"fn main() {}"});
    try t.expectEqual(id, try digest(a, "/tmp/yy", &.{&.{ "rustc", "/tmp/yy/a.rs" }}, &.{"fn main() {}"}));
    try t.expect(!mem.eql(u8, &id, &try digest(a, "/tmp/x", &.{&.{ "rustc", "/tmp/x/a.rs" }}, &.{"fn main() { }"})));
    try t.expect(!mem.eql(
        u8,
        &id,
        &try digest(a, "/tmp/x", &.{&.{ "rustc", "-g", "/tmp/x/a.rs" }}, &.{"fn main() {}"}),
    ));
    try t.expectEqual(null, try o.load(a, t.io, id));
    for ([_]process.Child.Term{ .{ .exited = 101 }, .{ .signal = .ABRT } }) |term| {
        const said: Result = .{ .term = term, .stdout = @constCast("out"), .stderr = @constCast("err!") };
        try o.keep(a, t.io, id, said);
        try match(said, (try o.load(a, t.io, id)).?);
    }
    const name = fmt.bytesToHex(id, .lower);
    const bytes = try tmp.dir.readFileAlloc(t.io, &name, a, .limited(1024));
    const other: Digest = @splat(1);
    try tmp.dir.writeFile(t.io, .{ .sub_path = &fmt.bytesToHex(other, .lower), .data = bytes });
    try t.expectError(error.CorruptOracle, o.load(a, t.io, other));
    bytes[bytes.len - 1] ^= 1;
    try tmp.dir.writeFile(t.io, .{ .sub_path = &name, .data = bytes });
    try t.expectError(error.CorruptOracle, o.load(a, t.io, id));
}

pub fn scratchDir(a: A, io: Io) !S {
    const windows = @import("builtin").os.tag == .windows;
    var nonce: [16]u8 = undefined;
    try io.randomSecure(&nonce);
    // The confined runner takes canonical paths only, and /tmp is a link on macOS.
    const root = if (windows) ".\\" else if (@import("builtin").os.tag == .macos) "/private/tmp/" else "/tmp/";
    const dir = try fmt.allocPrint(a, "{s}blaze-oracle-{s}", .{ root, fmt.bytesToHex(nonce, .lower) });
    try Io.Dir.cwd().createDir(io, dir, if (windows) .default_dir else .fromMode(0o700));
    return dir;
}

const nightly = "nightly-2026-11-15";
/// Under Rosetta this program is an x86_64 one and the toolchain is still the machine's, so its own processor names
/// none.
const triples: []const S = switch (@import("builtin").os.tag) {
    .macos => &.{ "aarch64-apple-darwin", "x86_64-apple-darwin" },
    .windows => &.{@tagName(@import("builtin").cpu.arch) ++ "-pc-windows-msvc"},
    else => &.{@tagName(@import("builtin").cpu.arch) ++ "-unknown-linux-gnu"},
};

/// The folder of the pinned toolchain. Nothing here starts rustup: its `rustc` loads a toolchain that it does not find
/// from the network, and with another HOME it finds none. So a missing one is an error, and a person installs it.
pub fn toolchain(a: A, io: Io) !S {
    const homes = try rustupHomes(a);
    return installed(a, io, homes) catch |err| {
        if (err == error.MissingToolchain) {
            log.err("{s} is not in the toolchains of {f}; a person installs it: rustup toolchain install {s}", .{
                nightly,
                std.json.fmt(homes, .{}),
                nightly,
            });
        }
        return err;
    };
}

fn rustupHomes(a: A) ![]const S {
    const os = @import("../fast/os_fast.zig");
    var homes: ArrayList(S) = .empty;
    if (os.getenv("RUSTUP_HOME")) |set| try homes.append(a, mem.span(set)) else {
        for ([_][*:0]const u8{ "HOME", "USERPROFILE" }) |name| {
            if (os.getenv(name)) |home| try homes.append(a, try fs.path.join(a, &.{ mem.span(home), ".rustup" }));
        }
        // A run with a HOME of its own still has the person's toolchains.
        if (@import("builtin").os.tag == .macos) {
            if (std.c.getpwuid(std.c.getuid())) |person| {
                if (person.dir) |home| try homes.append(a, try fs.path.join(a, &.{ mem.span(home), ".rustup" }));
            }
        }
    }
    return homes.items;
}

fn installed(a: A, io: Io, homes: []const S) !S {
    for (homes) |home| {
        for (triples) |triple| {
            const dir = try fs.path.join(
                a,
                &.{ home, "toolchains", try mem.concat(a, u8, &.{ nightly, "-", triple }) },
            );
            return Io.Dir.cwd().realPathFileAlloc(io, dir, a) catch |err| switch (err) {
                error.FileNotFound => continue,
                else => |e| return e,
            };
        }
    }
    return error.MissingToolchain;
}

test "rust.rustc a missing toolchain is an error, and no search installs one" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try t.expectError(error.MissingToolchain, installed(a, t.io, &.{}));
    try t.expectError(error.MissingToolchain, installed(a, t.io, &.{ home, "/nowhere" }));
    var entries = tmp.dir.iterate();
    try t.expectEqual(null, try entries.next(t.io));
    for (triples) |triple| {
        const dir = try fs.path.join(a, &.{ "toolchains", try mem.concat(a, u8, &.{ nightly, "-", triple }) });
        try tmp.dir.createDirPath(t.io, dir);
        try t.expectEqualStrings(try fs.path.join(a, &.{ home, dir }), try installed(a, t.io, &.{ "/nowhere", home }));
        try tmp.dir.deleteTree(t.io, "toolchains");
    }
}

/// Where the words `rustc +nightly` of a `command` are in it.
fn compiler(argv: []const S) !usize {
    for (argv, 0..) |arg, i| {
        if (mem.eql(u8, arg, "rustc")) {
            std.debug.assert(mem.eql(u8, argv[i + 1], "+" ++ nightly));
            return i;
        }
    }
    return error.NotRustc;
}

/// The rustc command for `build`, in words that name the toolchain and not its place, since they are part of the key of
/// a kept answer. `env` is what the source can read, beside this process's own.
pub fn command(a: A, panic: Panic, args: []const S, env: []const Env) ![]const S {
    const fixed = [_]S{ "rustc", "+" ++ nightly, switch (panic) {
        .abort => "-Cpanic=abort",
        .unwind => "-Cpanic=unwind",
    }, "-Ccodegen-units=1" };
    var argv: ArrayList(S) = .empty;
    if (env.len != 0) try argv.append(a, "/usr/bin/env");
    for (env) |v| try argv.append(a, try fmt.allocPrint(a, "{s}={s}", .{ v.name, v.value }));
    try argv.appendSlice(a, &fixed);
    try argv.appendSlice(a, args);
    return argv.items;
}

/// Builds a source of the compiler's own, unconfined. For a package there is `Confined`: its macros run in rustc.
fn build(a: A, io: Io, argv: []const S) !void {
    const at = try compiler(argv);
    const program = try fs.path.join(a, &.{ try toolchain(a, io), "bin", "rustc" });
    const done = try process.run(a, io, .{
        .argv = try mem.concat(a, S, &.{ argv[0..at], &.{program}, argv[at + 2 ..] }),
        .timeout = after(io, 120),
        .stdout_limit = .limited(1 << 20),
        .stderr_limit = .limited(1 << 20),
    });
    if (done.term.success()) return;
    log.err("rustc {f}: {s}", .{ done.term, done.stderr });
    return error.OracleCompilationFailed;
}

/// rustc for the code of packages. It and their macros read the toolchain, the system and `reads`,
/// write below `top` only, and have no network and none of the caller's environment.
pub const Confined = struct {
    top: S,
    toolchain: S,
    profile: S,

    /// For the packages of `plan`. `top` is canonical.
    pub fn of(a: A, io: Io, top: S, plan: Plan) !Confined {
        var reads: ArrayList(S) = .empty;
        for (plan.units) |u| try reads.append(a, try Io.Dir.cwd().realPathFileAlloc(io, u.package.dir, a));
        for (plan.scripts) |script| {
            if (script) |done| try reads.append(a, try Io.Dir.cwd().realPathFileAlloc(io, done.out_dir, a));
        }
        return .init(a, io, top, reads.items);
    }

    /// The paths are canonical.
    pub fn init(a: A, io: Io, top: S, reads: []const S) !Confined {
        if (@import("builtin").os.tag != .macos) return error.GapConfinedRunner;
        const home = try toolchain(a, io);
        var text: ArrayList(u8) = .empty;
        try text.appendSlice(a, fixed);
        for ([_][]const S{ &.{ home, top }, reads }) |list| {
            for (list) |path| {
                for (path) |c| if (c == '"' or c == '\\' or c == '\n') return error.UnsupportedPath;
                try text.print(a, "(allow file-read* (subpath \"{s}\"))\n", .{path});
            }
        }
        try text.print(a, "(allow process-exec (subpath \"{s}\"))\n(allow file-write* (subpath \"{s}\"))\n", .{
            home,
            top,
        });
        return .{ .top = top, .toolchain = home, .profile = text.items };
    }

    // The Command Line Tools, unlike Xcode, link without reading the settings of a person.
    const tools = "/Library/Developer/CommandLineTools";
    const fixed =
        \\(version 1)
        \\(deny default)
        \\(allow process-fork)
        \\(allow process-exec (literal "/usr/bin/cc") (literal "/usr/bin/xcrun") (subpath "
    ++ tools ++
        \\"))
        \\(allow file-read-metadata)
        \\(allow file-read* (literal "/") (subpath "/usr/lib") (subpath "/usr/share") (subpath "/usr/bin") (subpath "/System")
        \\    (subpath "/dev") (subpath "/private/var/db") (subpath "/private/var/select") (subpath "
    ++ tools ++
        \\"))
        \\(allow file-write* (literal "/dev/null"))
        \\(allow sysctl-read)
        \\(allow signal (target self))
        \\
    ;

    /// `argv` is of `command`.
    pub fn build(c: Confined, a: A, io: Io, argv: []const S) !void {
        const text = try c.refusal(a, io, argv) orelse return;
        log.err("rustc {s}", .{text});
        return error.OracleCompilationFailed;
    }

    /// How rustc ended and what it said, or null when it built what `argv` asks for.
    pub fn refusal(c: Confined, a: A, io: Io, argv: []const S) !?S {
        const done = try c.run(a, io, argv);
        if (done.term.success()) return null;
        return try fmt.allocPrint(a, "{f}: {s}", .{ done.term, done.stderr });
    }

    pub fn run(c: Confined, a: A, io: Io, argv: []const S) !Result {
        const at = try compiler(argv);
        const program = try fs.path.join(a, &.{ c.toolchain, "bin", "rustc" });
        // The linker has two architectures, and would take that of a translated parent, whose translator it cannot
        // read.
        const real = try mem.concat(
            a,
            S,
            &.{ &.{ "/usr/bin/arch", "-arm64", "/usr/bin/sandbox-exec", "-p", c.profile, program }, argv[at + 2 ..] },
        );
        var env: process.Environ.Map = .init(a);
        // The words before it are `env` and what it sets.
        if (at != 0) {
            for (argv[1..at]) |pair| {
                const name, const value = mem.cutScalar(u8, pair, '=') orelse return error.InvalidEnvironment;
                try env.put(name, value);
            }
        }
        try env.put("PATH", "/usr/bin");
        try env.put("TMPDIR", c.top);
        try env.put("DEVELOPER_DIR", tools);
        return try process.run(a, io, .{
            .argv = real,
            .environ_map = &env,
            .cwd = .{ .path = c.top },
            .timeout = after(io, 120),
            .stdout_limit = .limited(1 << 20),
            .stderr_limit = .limited(1 << 20),
        });
    }
};

test "rust.rustc a macro in rustc reads its package and reaches nothing else" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    _ = installed(a, t.io, try rustupHomes(a)) catch |err| switch (err) {
        error.MissingToolchain => {
            std.debug.print("the next test needs the toolchain {s}, which this machine lacks\n", .{nightly});
            return error.SkipZigTest;
        },
        else => |e| return e,
    };
    const cwd = Io.Dir.cwd();
    const top = try scratchDir(a, t.io);
    defer cwd.deleteTree(t.io, top) catch |err| log.err("remove {s}: {t}", .{ top, err });
    const package = try scratchDir(a, t.io);
    defer cwd.deleteTree(t.io, package) catch |err| log.err("remove {s}: {t}", .{ package, err });
    const other = try scratchDir(a, t.io);
    defer cwd.deleteTree(t.io, other) catch |err| log.err("remove {s}: {t}", .{ other, err });
    const macro = try fs.path.join(a, &.{ package, "probe.rs" });
    try cwd.writeFile(t.io, .{ .sub_path = try fs.path.join(a, &.{ other, "secret" }), .data = "x" });
    try cwd.writeFile(t.io, .{ .sub_path = macro, .data = try fmt.allocPrint(a,
        \\extern crate proc_macro;
        \\#[proc_macro] pub fn probe(_: proc_macro::TokenStream) -> proc_macro::TokenStream {{
        \\    assert!(std::fs::read("{s}/probe.rs").is_ok());
        \\    assert!(std::fs::read("{s}/secret").is_err());
        \\    assert!(std::fs::write("{s}/made", "x").is_err());
        \\    assert!(std::fs::write("{s}/made", "x").is_err());
        \\    assert!(std::net::TcpListener::bind("127.0.0.1:0").is_err());
        \\    assert!(std::process::Command::new("/bin/ls").output().is_err());
        \\    assert!(std::env::var("HOME").is_err());
        \\    "fn main() {{}}".parse().unwrap()
        \\}}
    , .{ package, other, package, other }) });
    const user = try fs.path.join(a, &.{ top, "user.rs" });
    try cwd.writeFile(t.io, .{ .sub_path = user, .data = "probe::probe!();" });
    const c = try Confined.init(a, t.io, top, &.{package});
    const lib = try fs.path.join(a, &.{ top, "libprobe.dylib" });
    try c.build(
        a,
        t.io,
        try command(
            a,
            .unwind,
            &.{ "--crate-type=proc-macro", "--edition=2021", macro, "-o", lib },
            &.{.{ .name = "SEEN", .value = "1" }},
        ),
    );
    try c.build(
        a,
        t.io,
        try command(
            a,
            .unwind,
            &.{
                "--edition=2021",
                user,
                "--extern",
                try fmt.allocPrint(a, "probe={s}", .{lib}),
                "-o",
                try fs.path.join(a, &.{ top, "user" }),
            },
            &.{},
        ),
    );
}

test "rust.ladder a comparison covers both streams and termination" {
    const t = std.testing;
    var bytes = [_]u8{ 'a', 'b' };
    const original: Result = .{ .term = .{ .exited = 17 }, .stdout = bytes[0..1], .stderr = bytes[1..] };
    try match(original, original);
    var changed = original;
    changed.stdout = &.{};
    try t.expectError(error.StdoutMismatch, match(original, changed));
    changed = original;
    changed.stderr = &.{};
    try t.expectError(error.StderrMismatch, match(original, changed));
    changed = original;
    changed.term = .{ .exited = 0 };
    try t.expectError(error.StatusMismatch, match(original, changed));
    const panic = "\nthread 'main' (71) panicked at entry.rs:1:5:\nno\n";
    try t.expect(samePanics(panic, "\nthread 'main' (9) panicked at entry.rs:1:5:\nno\n"));
    for ([_]S{
        "",
        "\nthread 'main' (9) panicked at entry.rs:1:6:\nno\n",
        "\nthread 'work' (71) panicked at entry.rs:1:5:\nno\n",
        "\nthread 'main' () panicked at entry.rs:1:5:\nno\n",
        panic ++ panic,
    }) |other| try t.expect(!samePanics(panic, other));
}
