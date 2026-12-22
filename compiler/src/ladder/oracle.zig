//! What rustc's program says, for a comparison with ours. Only the compiler's own programs run
//! unconfined. A program with code of a package goes through `confined.capture`, rustc's too.
const std = @import("std");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const Result = std.process.RunResult;
const Panic = @import("../rust/package/cfg.zig").Panic;
const Env = @import("../rust/package/model.zig").Env;

fn after(io: Io, seconds: i64) Io.Timeout {
    const timeout: Io.Timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(seconds) } };
    return timeout.toDeadline(io);
}

/// Runs a program of the compiler's own, unconfined.
fn fixture(a: A, io: Io, argv: []const S) !Result {
    return std.process.run(a, io, .{
        .argv = argv,
        .timeout = after(io, 5),
        .stdout_limit = .limited(1 << 20),
        .stderr_limit = .limited(1 << 20),
    });
}

pub fn match(expected: Result, actual: Result) !void {
    if (!std.meta.eql(expected.term, actual.term)) return error.StatusMismatch;
    if (!std.mem.eql(u8, expected.stdout, actual.stdout)) return error.StdoutMismatch;
    if (!samePanics(expected.stderr, actual.stderr)) return error.StderrMismatch;
}

/// Equal text, but for the number of the thread in each panic message, which every run has anew.
fn samePanics(expected: S, actual: S) bool {
    const end = ") panicked at ";
    var a = std.mem.splitSequence(u8, expected, end);
    var b = std.mem.splitSequence(u8, actual, end);
    while (a.next()) |x| {
        const y = b.next() orelse return false;
        const last = a.peek() == null;
        if (last != (b.peek() == null)) return false;
        if (last) return std.mem.eql(u8, x, y);
        const i = std.mem.trimEnd(u8, x, "0123456789");
        const j = std.mem.trimEnd(u8, y, "0123456789");
        if (i.len == x.len or j.len == y.len or !std.mem.eql(u8, i, j)) return false;
    }
    unreachable;
}

/// The caller supplies a built-in source. An empty worker command skips the
/// JIT and compares only the linked executable. No path from a package is allowed here.
/// `panic` is what the image does. False after `w` says what differs.
pub fn compare(a: A, io: Io, oracles: Oracles, source: S, worker_argv: []const S, image: *const Image, entry: u32, panic: Panic, w: *Io.Writer) !bool {
    const cwd = Io.Dir.cwd();
    const dir = try scratchDir(a, io);
    defer cwd.deleteTree(io, dir) catch |err| std.log.err("remove {s}: {t}", .{ dir, err });
    const src = try std.fs.path.join(a, &.{ dir, "entry.rs" });
    const exe = try std.fs.path.join(a, &.{ dir, if (@import("builtin").os.tag == .windows) "oracle.exe" else "oracle" });
    const argv = try command(a, panic, &.{ "--edition=2024", "-lSystem", try std.fmt.allocPrint(a, "--remap-path-prefix={s}/=", .{dir}), src, "-o", exe }, &.{});
    const id = try digest(a, dir, &.{argv}, &.{source});
    const oracle = try oracles.load(a, io, id) orelse blk: {
        try cwd.writeFile(io, .{ .sub_path = src, .data = source });
        try build(a, io, argv);
        const said = try fixture(a, io, &.{exe});
        try oracles.keep(a, io, id, said);
        break :blk said;
    };
    if (worker_argv.len != 0 and !try agree(oracle, try fixture(a, io, worker_argv), w)) return false;
    const linked = try std.fs.path.join(a, &.{ dir, "linked" });
    try image.write(a, io, linked, entry, "fixture");
    return agree(oracle, try fixture(a, io, &.{linked}), w);
}

/// False after `w` shows both sides of a mismatch.
pub fn agree(expected: Result, actual: Result, w: *Io.Writer) !bool {
    match(expected, actual) catch |err| {
        try w.print("{t}: rustc's {f}, ours {f}\n--- rustc's stdout, stderr\n{s}\n{s}\n--- ours\n{s}\n{s}\n", .{ err, expected.term, actual.term, expected.stdout, expected.stderr, actual.stdout, actual.stderr });
        return false;
    };
    return true;
}

const Image = @import("../codegen/executable.zig").Image;
const Digest = [32]u8;
const add = @import("../rust/host/cache.zig").add;
const finish = @import("../rust/host/cache.zig").finish;
const Hash = std.crypto.hash.Blake3;

/// Of all that decides what rustc's program says: the commands, which name the compiler, and `inputs`,
/// the text or the digest of every file that they read. `scratch` is a new path in each run.
pub fn digest(a: A, scratch: S, commands: []const []const S, inputs: []const S) !Digest {
    var h = Hash.init(.{});
    add(&h, "oracle-v1");
    for (commands) |argv| {
        add(&h, "command");
        for (argv) |arg| add(&h, try std.mem.replaceOwned(u8, a, arg, scratch, ""));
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
        const bytes = o.dir.readFileAlloc(io, &std.fmt.bytesToHex(id, .lower), a, .limited(4 << 20)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        if (bytes.len < 41 or !std.mem.eql(u8, bytes[0..32], &checksum(id, bytes[32..]))) return error.CorruptOracle;
        const code = std.mem.readInt(u32, bytes[33..37], .little);
        const text = bytes[41..];
        const split = std.mem.readInt(u32, bytes[37..41], .little);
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
        o.dir.access(io, try std.fmt.bufPrint(&buf, "stopped-{s}", .{name}), .{}) catch |err| return if (err == error.FileNotFound) false else err;
        return true;
    }
    pub fn mark(o: Oracles, io: Io, name: S, stopped: bool) !void {
        var buf: [256]u8 = undefined;
        const path = try std.fmt.bufPrint(&buf, "stopped-{s}", .{name});
        if (stopped) return o.dir.writeFile(io, .{ .sub_path = path, .data = "" });
        o.dir.deleteFile(io, path) catch |err| if (err != error.FileNotFound) return err;
    }

    pub fn keep(o: Oracles, a: A, io: Io, id: Digest, r: Result) !void {
        var body: std.ArrayList(u8) = .empty;
        const kind: u8, const code: u32 = switch (r.term) {
            .exited => |n| .{ 0, n },
            .signal => |n| .{ 1, @intCast(@backingInt(n)) },
            .stopped, .unknown => return error.AbnormalTermination,
        };
        try body.append(a, kind);
        for ([_]u32{ code, @intCast(r.stdout.len) }) |n| {
            var word: [4]u8 = undefined;
            std.mem.writeInt(u32, &word, n, .little);
            try body.appendSlice(a, &word);
        }
        try body.appendSlice(a, r.stdout);
        try body.appendSlice(a, r.stderr);
        var tmp = try o.dir.createFileAtomic(io, &std.fmt.bytesToHex(id, .lower), .{ .replace = true });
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

test "rust.ladder oracle records keep the status and refuse another key or a changed byte" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const o: Oracles = .{ .dir = tmp.dir };
    const id = try digest(a, "/tmp/x", &.{&.{ "rustc", "/tmp/x/a.rs" }}, &.{"fn main() {}"});
    try t.expectEqual(id, try digest(a, "/tmp/yy", &.{&.{ "rustc", "/tmp/yy/a.rs" }}, &.{"fn main() {}"}));
    try t.expect(!std.mem.eql(u8, &id, &try digest(a, "/tmp/x", &.{&.{ "rustc", "/tmp/x/a.rs" }}, &.{"fn main() { }"})));
    try t.expect(!std.mem.eql(u8, &id, &try digest(a, "/tmp/x", &.{&.{ "rustc", "-g", "/tmp/x/a.rs" }}, &.{"fn main() {}"})));
    try t.expectEqual(null, try o.load(a, t.io, id));
    for ([_]std.process.Child.Term{ .{ .exited = 101 }, .{ .signal = .ABRT } }) |term| {
        const said: Result = .{ .term = term, .stdout = @constCast("out"), .stderr = @constCast("err!") };
        try o.keep(a, t.io, id, said);
        try match(said, (try o.load(a, t.io, id)).?);
    }
    const name = std.fmt.bytesToHex(id, .lower);
    const bytes = try tmp.dir.readFileAlloc(t.io, &name, a, .limited(1024));
    const other: Digest = @splat(1);
    try tmp.dir.writeFile(t.io, .{ .sub_path = &std.fmt.bytesToHex(other, .lower), .data = bytes });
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
    const dir = try std.fmt.allocPrint(a, "{s}blaze-oracle-{s}", .{ root, std.fmt.bytesToHex(nonce, .lower) });
    try Io.Dir.cwd().createDir(io, dir, if (windows) .default_dir else .fromMode(0o700));
    return dir;
}

/// The rustc command for `build`. `env` is what the source can read, beside this process's own.
pub fn command(a: A, panic: Panic, args: []const S, env: []const Env) ![]const S {
    const fixed = [_]S{ "rustc", "+nightly-2026-11-15", switch (panic) {
        .abort => "-Cpanic=abort",
        .unwind => "-Cpanic=unwind",
    }, "-Ccodegen-units=1" };
    var argv: std.ArrayList(S) = .empty;
    if (env.len != 0) try argv.append(a, "/usr/bin/env");
    for (env) |v| try argv.append(a, try std.fmt.allocPrint(a, "{s}={s}", .{ v.name, v.value }));
    try argv.appendSlice(a, &fixed);
    try argv.appendSlice(a, args);
    return argv.items;
}

pub fn build(a: A, io: Io, argv: []const S) !void {
    const text = try refusal(a, io, argv) orelse return;
    std.log.err("rustc {s}", .{text});
    return error.OracleCompilationFailed;
}

/// How rustc ended and what it said, or null when it built what `argv` asks for.
pub fn refusal(a: A, io: Io, argv: []const S) !?S {
    const done = try std.process.run(a, io, .{
        .argv = argv,
        .timeout = after(io, 120),
        .stdout_limit = .limited(1 << 20),
        .stderr_limit = .limited(1 << 20),
    });
    if (done.term.success()) return null;
    return try std.fmt.allocPrint(a, "{f}: {s}", .{ done.term, done.stderr });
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
