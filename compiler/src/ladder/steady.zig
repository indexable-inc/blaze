//! One package gives the same program, byte for byte, whatever the process that builds it: with any number of threads,
//! from nothing or with all that earlier builds saved. The run rung builds its programs again in processes of their own,
//! each with another byte in all memory that it did not write yet, and compares the files. Both builds run at once.
const std = @import("std");
const general = @import("../fast/general.zig").general;
const commands = @import("../project/commands.zig");
const Library = @import("../project/library.zig").Library;
const files = @import("../project/files.zig");
const work = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const flag = "--build-from-nothing";

pub fn isWorker(args: []const S) bool {
    return args.len == 5 and std.mem.eql(u8, args[0], flag);
}

/// `args`: the package, an empty directory in the place of the user's saved code, the output and the threads.
pub fn worker(a: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    const threads = try std.fmt.parseInt(u32, args[4], 10);
    // Another one for each of the two builds. A byte that no code writes then differs between them.
    @import("../fast/general.zig").rest = if (threads == 1) 0xa5 else 0x5a;
    const lease = try work.acquirePool(io, threads);
    defer lease.release();
    const backing = general;
    // Not `load`, which takes the saved library.
    var lib = try Library.open(a, backing, io, try @import("../rust/session.zig").pinned(a), .{}, try files.corpus(a), lease.pool);
    _ = try lib.index(a, backing, @intCast(lease.pool.threadCount()));
    return (try commands.make(a, io, args[2], &lib, .{ .dir = args[1], .output = args[3], .target = .aarch64_macos }, lease.pool, w)).status;
}

/// Whether the builds of `app` with one thread and with `jobs` equal the program `ours`, or without that each other.
/// `top` is for their files.
pub fn check(a: A, io: Io, app: S, ours: ?S, top: S, jobs: u32, w: *Io.Writer) !bool {
    const cwd = Io.Dir.cwd();
    const limit: Io.Limit = .limited(1 << 30);
    var want: ?S = if (ours) |file| try cwd.readFileAlloc(io, file, a, limit) else null;
    var same = true;
    const start = now();
    const counts = [_]u32{ 1, @max(2, jobs) };
    const exe = try std.process.executablePathAlloc(io, a);
    var tasks: [counts.len]Io.Future(std.process.RunError!std.process.RunResult) = undefined;
    var started: usize = 0;
    defer for (tasks[0..started]) |*task| if (task.cancel(io)) |ran| {
        general.free(ran.stdout);
        general.free(ran.stderr);
    } else |_| {};
    var outputs: [counts.len]S = undefined;
    for (counts, &outputs, &tasks) |n, *output, *task| {
        const home = try std.fmt.allocPrint(a, "{s}/nothing-{d}", .{ top, n });
        output.* = try std.fmt.allocPrint(a, "{s}/steady-{d}", .{ top, n });
        try cwd.createDirPath(io, home);
        const argv = try a.dupe(S, &.{ exe, flag, app, home, output.*, try std.fmt.allocPrint(a, "{d}", .{n}) });
        task.* = try io.concurrent(std.process.run, .{ general, io, std.process.RunOptions{ .argv = argv, .stdout_limit = .limited(1 << 20), .stderr_limit = .limited(1 << 20) } });
        started += 1;
    }
    for (counts, outputs, &tasks) |n, output, *task| {
        const ran = try task.await(io);
        if (!std.meta.eql(ran.term, .{ .exited = 0 })) {
            try w.print("{s}{s}steady: FAILED to build from nothing with {d} threads: {any}\n", .{ ran.stdout, ran.stderr, n, ran.term });
            same = false;
            continue;
        }
        const have = try cwd.readFileAlloc(io, output, a, limit);
        const first = want orelse {
            want = have;
            continue;
        };
        if (difference(first, have)) |d| {
            try w.print("steady: FAILED: {d} bytes differ between the program and one built from nothing with {d} threads, first at {x} of {d} and {d} bytes: {x} and {x}\n", .{ d.count, n, d.first, first.len, have.len, near(first, d.first), near(have, d.first) });
            same = false;
        }
    }
    if (same) try w.print("steady: {d} bytes are the same from nothing with 1 and {d} threads, {d:.1}s\n", .{ want.?.len, @max(2, jobs), @as(f64, @floatFromInt(now() - start)) / 1e9 });
    try w.flush();
    return same;
}

/// `--steady APP..`: the comparison alone. Only a ladder without safety checks can show what reads memory that nobody
/// wrote: in one with them, Zig fills all of it with one byte.
pub fn main(a: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    const root = try std.fs.path.join(a, &.{ try files.corpus(a), "..", "steady" });
    var failed = false;
    for (args) |app| {
        const top = try std.fmt.allocPrint(a, "{s}/{d}", .{ root, @import("../store/gc.zig").processId() });
        try Io.Dir.cwd().createDirPath(io, top);
        defer Io.Dir.cwd().deleteTree(io, top) catch {};
        if (!try check(a, io, try Io.Dir.cwd().realPathFileAlloc(io, app, a), null, try Io.Dir.cwd().realPathFileAlloc(io, top, a), 2, w)) failed = true;
    }
    return @intFromBool(failed);
}

const Difference = struct { count: usize, first: usize };

fn difference(x: S, y: S) ?Difference {
    if (std.mem.eql(u8, x, y)) return null;
    const n = @min(x.len, y.len);
    var d: Difference = .{ .count = @max(x.len, y.len) - n, .first = n };
    for (x[0..n], y[0..n], 0..) |p, q, i| if (p != q) {
        d.first = @min(d.first, i);
        d.count += 1;
    };
    return d;
}

fn near(x: S, at: usize) S {
    return x[@min(at, x.len)..@min(at + 16, x.len)];
}

test "rust.ladder steady names the first byte that differs" {
    const t = std.testing;
    for ([_]struct { S, S, ?Difference }{
        .{ "abcd", "abcd", null },
        .{ "abcd", "aXcY", .{ .count = 2, .first = 1 } },
        .{ "abc", "abcde", .{ .count = 2, .first = 3 } },
        .{ "Xbc", "abcde", .{ .count = 3, .first = 0 } },
    }) |row| try t.expectEqualDeep(row[2], difference(row[0], row[1]));
}
