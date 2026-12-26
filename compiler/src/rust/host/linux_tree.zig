//! The processes of one run on Linux. The supervisor is the reaper of all that its guest starts, so none can leave.
const std = @import("std");
const linux = std.os.linux;
const S = []const u8;
const Pid = linux.pid_t;
const fmt = std.fmt;
const mem = std.mem;
const assert = std.debug.assert;

/// How many processes a run may have by default.
pub const most = 16;
/// Highest process limit accepted by the worker.
pub const max = 1024;
comptime {
    assert(most > 0);
    assert(most <= max);
}

/// Of the living ones.
pub const Sum = struct { count: usize = 0, bytes: u64 = 0, ticks: u64 = 0 };

const Facts = struct { pid: Pid, parent: Pid, ticks: u64, pages: u64, ended: bool, threads: u64 };

pub const Tree = struct {
    self: Pid,
    a: mem.Allocator,
    all: std.AutoHashMapUnmanaged(Pid, Facts) = .empty,
    last: Sum = .{ .count = 1 },
    /// Forks that the guest asked for since `last`.
    forks: usize = 0,
    most: usize = most,

    pub fn of(a: mem.Allocator, limit: usize) Tree {
        assert(limit > 0);
        assert(limit <= max);
        return .{ .self = linux.getpid(), .a = a, .most = limit };
    }

    /// Looks at every process of the machine, a few milliseconds of work.
    pub fn look(t: *Tree) !Sum {
        t.all.clearRetainingCapacity();
        t.forks = 0;
        const opened = linux.open("/proc", .{ .DIRECTORY = true, .CLOEXEC = true }, 0);
        if (linux.errno(opened) != .SUCCESS) return error.NoProcessTable;
        defer _ = linux.close(@intCast(opened));
        var buffer: [16384]u8 align(8) = undefined;
        while (true) {
            const n = linux.getdents64(@intCast(opened), &buffer, buffer.len);
            if (linux.errno(n) != .SUCCESS) return error.NoProcessTable;
            if (n == 0) break;
            var at: usize = 0;
            while (at < n) {
                const size = mem.readInt(u16, buffer[at + 16 ..][0..2], .native);
                const name = mem.sliceTo(buffer[at + 19 .. at + size], 0);
                at += size;
                const pid = fmt.parseInt(Pid, name, 10) catch continue;
                const facts = ask(pid) orelse continue;
                try t.all.put(t.a, pid, facts);
            }
        }
        t.last = .{};
        var it = t.all.valueIterator();
        while (it.next()) |f| {
            if (t.has(f.pid)) {
                // Its first thread ended and others work on, and then the system says nothing of its memory.
                if (f.ended and f.threads > 1) return error.ProcessWithoutFirstThread;
                t.last.ticks += f.ticks;
                if (f.ended) continue;
                t.last.count += 1;
                t.last.bytes += f.pages * std.heap.pageSize();
            }
        }
        return t.last;
    }

    /// By the last look.
    fn has(t: *const Tree, process: Pid) bool {
        var pid = process;
        // Two looks at a table that changes could make a ring.
        for (0..t.all.count()) |_| {
            const f = t.all.get(pid) orelse return false;
            if (f.parent == t.self) return true;
            pid = f.parent;
        }
        return false;
    }

    /// Whether one more process is within the limit.
    pub fn room(t: *Tree) !bool {
        assert(t.most > 0);
        assert(t.most <= max);
        if (t.last.count + t.forks >= t.most) _ = try t.look();
        t.forks += 1;
        return t.last.count + t.forks <= t.most;
    }

    /// Whether `process` is one of the run now.
    pub fn contains(t: *const Tree, process: Pid) bool {
        var pid = process;
        for (0..4096) |_| {
            if (pid <= 1) return false;
            const f = ask(pid) orelse return false;
            if (f.parent == t.self) return true;
            pid = f.parent;
        }
        return false;
    }

    /// Ends all of them. One that forks meanwhile is seen in the next round.
    pub fn clear(t: *Tree) !void {
        for (0..2000) |_| {
            _ = try t.look();
            var it = t.all.valueIterator();
            // A child of the run stays one until this process has waited for it, so its number is still its own.
            while (it.next()) |f| {
                if (t.has(f.pid)) {
                    _ = linux.kill(f.pid, .KILL);
                }
            }
            var status: i32 = 0;
            while (true) {
                const pid = linux.waitpid(-1, &status, linux.W.NOHANG);
                if (linux.errno(pid) == .CHILD) return;
                if (linux.errno(pid) != .SUCCESS or pid == 0) break;
            }
            const pause = linux.timespec{ .sec = 0, .nsec = std.time.ns_per_ms };
            _ = linux.nanosleep(&pause, null);
        }
        return error.ProcessesLeft;
    }
};

fn ask(pid: Pid) ?Facts {
    var path: [32]u8 = undefined;
    var text: [1024]u8 = undefined;
    return parse(
        pid,
        read(fmt.bufPrintSentinel(&path, "/proc/{d}/stat", .{pid}, 0) catch unreachable, &text) orelse return null,
    );
}

fn parse(pid: Pid, text: S) ?Facts {
    // Its name can hold anything, also a parenthesis.
    const start = mem.findScalarLast(u8, text, ')') orelse return null;
    var words = mem.tokenizeScalar(u8, text[start + 1 ..], ' ');
    var f: Facts = .{ .pid = pid, .parent = 0, .ticks = 0, .pages = 0, .ended = false, .threads = 0 };
    // Numbered as in proc_pid_stat(5).
    var i: usize = 3;
    while (words.next()) |word| : (i += 1) switch (i) {
        3 => f.ended = word[0] == 'Z' or word[0] == 'X',
        4 => f.parent = fmt.parseInt(Pid, word, 10) catch return null,
        // Its own time, and that of the children which it waited for.
        14, 15, 16, 17 => f.ticks += fmt.parseInt(u64, word, 10) catch return null,
        20 => f.threads = fmt.parseInt(u64, word, 10) catch return null,
        24 => {
            f.pages = fmt.parseInt(u64, word, 10) catch return null;
            return f;
        },
        else => {},
    };
    return null;
}

/// What a small file of the system says.
pub fn read(path: [*:0]const u8, to: []u8) ?S {
    const opened = linux.open(path, .{ .CLOEXEC = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return null;
    defer _ = linux.close(@intCast(opened));
    const n = linux.read(@intCast(opened), to.ptr, to.len);
    return if (linux.errno(n) == .SUCCESS) to[0..n] else null;
}

test "rust.host a process with any name has its numbers read" {
    const f = parse(
        7,
        "7 (a ) R 9) S 5 7 7 0 -1 4194304 1 2 3 4 10 20 30 40 20 0 1 0 99 1000 55 18446744073709551615 1",
    ).?;
    try std.testing.expectEqualDeep(
        Facts{ .pid = 7, .parent = 5, .ticks = 100, .pages = 55, .ended = false, .threads = 1 },
        f,
    );
    try std.testing.expectEqual(null, parse(7, "7 (cut) S 5"));
}

test "rust.host process tree enforces its configured limit" {
    if (@import("builtin").os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    var tree: Tree = .of(t.allocator, 24);
    defer tree.all.deinit(t.allocator);
    // Starts assuming the single root guest process is alive; 23 forks fit without scanning /proc.
    for (0..23) |_| try t.expect(try tree.room());
    try t.expectEqual(@as(usize, 23), tree.forks);
    // The 24th fork triggers a /proc scan (which sees 0 real children of this test process) and resets forks.
    try t.expect(try tree.room());
    try t.expectEqual(@as(usize, 1), tree.forks);

    // With one live child and a limit of 1, room() scans /proc and refuses a second process until the child is reaped.
    const child = linux.fork();
    if (child == 0) {
        while (true) _ = linux.nanosleep(&.{ .sec = 60, .nsec = 0 }, null);
    }
    try t.expectEqual(linux.E.SUCCESS, linux.errno(child));
    const pid: Pid = @intCast(child);
    var reaped = false;
    defer if (!reaped) {
        var status: i32 = 0;
        _ = linux.kill(pid, .KILL);
        _ = linux.waitpid(pid, &status, 0);
    };
    var capped: Tree = .of(t.allocator, 1);
    defer capped.all.deinit(t.allocator);
    try t.expect(!(try capped.room()));
    var status: i32 = 0;
    _ = linux.kill(pid, .KILL);
    try t.expectEqual(linux.E.SUCCESS, linux.errno(linux.waitpid(pid, &status, 0)));
    reaped = true;
    try t.expect(try capped.room());
}
