//! Zig for many workers on one machine. A heavy `zig build` waits for a machine-wide slot; everything else runs at
//! once. `ladder` holds its slot while it builds, not while the ladder runs.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const mains = @import("mains.zig");
const trim = @import("trim.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev zig ARGS                  Zig, and a heavy `zig build` queues machine-wide; also `zig` in compiler/tools/bin
    \\  Pools, so that a short build never waits behind a long one: test, test-bench, gate: HEAVY slots (default 4);
    \\  ladder-dev: 3; ladder-score, user, host-* and -Doptimize=: 2, as their code generation is one thread each.
    \\  ZIG_SLOT=1 builds without a slot. ZIG_REAL names the Zig (default: ~/.local/zig/zig, then PATH).
    \\
;

const Pool = enum { heavy, build, optimised, ladder };

fn poolOf(args: []const S) ?Pool {
    if (args.len == 0 or !r.eql(args[0], "build")) return null;
    var pool: ?Pool = null;
    for (args[1..]) |arg| {
        if (r.eql(arg, "--")) break;
        if (r.eql(arg, "ladder-score") or
            r.eql(arg, "user") or
            r.starts(arg, "host-") or
            r.starts(arg, "-Doptimize="))
        {
            pool = .optimised;
        }
        if (r.eql(arg, "ladder-dev")) pool = .build;
        if (pool != null) continue;
        if (r.eql(arg, "ladder")) pool = .ladder;
        if (r.eql(arg, "test") or r.eql(arg, "test-bench") or r.eql(arg, "gate")) pool = .heavy;
    }
    return pool;
}

pub fn run(d: *Dev, args: []const S) !r.Exit {
    const zig = try std.mem.concat(d.a, S, &.{ &.{try real(d)}, args });
    const pool = poolOf(args) orelse return d.become(zig);
    // Everyone yields to the full score and to the build of its program, whose code generation is one thread.
    if (pool != .optimised) niceTo(10);
    if (d.isSet("ZIG_SLOT") or builtin.os.tag == .windows) return d.become(zig);
    if (pool == .ladder) {
        try d.run(.{ .argv = try d.self(&.{ "zig", "build", "ladder-dev" }), .input = true });
        const at = for (args, 0..) |arg, i| {
            if (r.eql(arg, "--")) break i + 1;
        } else args.len;
        return d.become(try std.mem.concat(d.a, S, &.{ &.{"zig-out/bin/blaze-ladder-dev"}, args[at..] }));
    }
    try mains.wait(d);
    // An optimised build leaves 7.5 GB: ten parts of each program, and each part is nearly the whole module.
    if (pool == .optimised) try trim.trim(d, ".", 30) else try trim.now_and_then(d);
    const slots: usize = switch (pool) {
        .heavy => try d.number("HEAVY") orelse 4,
        .build => 3,
        .optimised => 2,
        .ladder => unreachable,
    };
    if (slots == 0) return error.Usage;
    const slot = try take(d, pool, slots);
    defer slot.close(d.io);
    return d.passOn(.{ .argv = zig, .env = &.{.{ "ZIG_SLOT", "1" }}, .input = true });
}

/// Held until this process ends. The names and the kind of lock are those that lockf(1) used before.
fn take(d: *Dev, pool: Pool, slots: usize) !std.Io.File {
    while (true) {
        for (1..slots + 1) |i| {
            const name = try d.fmt("/tmp/blaze-{t}-{d}.lock", .{ pool, i });
            return std.Io.Dir.cwd().createFile(d.io, name, .{
                .truncate = false,
                .lock = .exclusive,
                .lock_nonblocking = true,
            }) catch |err| switch (err) {
                error.WouldBlock => continue,
                else => return err,
            };
        }
        try d.sleep(1);
    }
}

pub fn real(d: *Dev) !S {
    if (d.env.get("ZIG_REAL")) |given| if (given.len > 0) return given;
    const program = if (builtin.os.tag == .windows) "zig.exe" else "zig";
    const pinned = try d.path(&.{ d.home, ".local", "zig", program });
    if (try d.exists(pinned)) return pinned;
    const own = try d.path(&.{ d.compiler, "tools", "bin" });
    var dirs = std.mem.tokenizeScalar(u8, d.env.get("PATH") orelse "", std.fs.path.delimiter);
    while (dirs.next()) |dir| {
        if (r.eql(dir, own)) continue;
        const found = try d.path(&.{ dir, program });
        if (try d.exists(found)) return found;
    }
    try d.note("dev: no zig at {s} and none on PATH\n", .{pinned});
    return error.Refused;
}

const c = struct {
    extern "c" fn getpriority(which: c_int, who: c_uint) c_int;
    extern "c" fn setpriority(which: c_int, who: c_uint, value: c_int) c_int;
};

/// Never raises the priority. Without the right to lower it the work only runs at its old one.
pub fn niceTo(value: c_int) void {
    if (builtin.os.tag == .windows) return;
    if (c.getpriority(0, 0) >= value) return;
    if (c.setpriority(0, 0, value) != 0) std.log.warn("the priority stays as it is", .{});
}

test "the pool of a build" {
    const T = struct { ?Pool, []const S };
    for ([_]T{
        .{ null, &.{ "fmt", "test" } },
        .{ null, &.{ "build", "check" } },
        .{ .heavy, &.{ "build", "test", "-Dfilter=x" } },
        .{ .optimised, &.{ "build", "test", "-Doptimize=safe" } },
        .{ .optimised, &.{ "build", "ladder-score", "user" } },
        .{ .build, &.{ "build", "ladder-dev" } },
        .{ .ladder, &.{ "build", "ladder", "--", "test", "-Doptimize=x" } },
    }) |case| try std.testing.expectEqual(case[0], poolOf(case[1]));
}
