//! Instructions retired: unlike time, the same on an idle and on a loaded machine.
const std = @import("std");
const os = @import("builtin").os.tag;
const counters = @import("os_fast.zig").counters;
const atomic = std.atomic;

/// The process counts every thread, so it is right only while nothing else runs.
pub const Scope = enum { thread, process };

/// Null where the system has no counter. A virtual Mac answers the calls, with zero.
fn read(scope: Scope) ?u64 {
    if (os != .macos) return null;
    const n = switch (scope) {
        .thread => blk: {
            var out: [2]u64 = undefined;
            break :blk if (counters.thread_selfcounts(counters.cpi, &out, @sizeOf(@TypeOf(out))) == 0) out[0] else 0;
        },
        .process => return retired(std.c.getpid()),
    };
    return if (n == 0) null else n;
}

/// By all threads of a process of this user since it began. Null where the system has no counter.
pub fn retired(pid: c_int) ?u64 {
    if (os != .macos) return null;
    var out: counters.Usage = undefined;
    return if (counters.proc_pid_rusage(pid, 4, &out) != 0 or out.instructions == 0) null else out.instructions;
}

pub const Meter = struct {
    scope: Scope,
    from: ?u64,

    pub fn start(scope: Scope) Meter {
        return .{ .scope = scope, .from = read(scope) };
    }

    /// 0 where the system has no counter.
    pub fn spent(m: Meter) u64 {
        return (read(m.scope) orelse return 0) -| (m.from orelse return 0);
    }

    /// What was spent since the start or the last lap: one reading for each piece of work, where `start` and `spent`
    /// take two. A reading is a call into the system.
    pub fn lap(m: *Meter) u64 {
        const now = read(m.scope);
        defer m.from = now;
        return (now orelse return 0) -| (m.from orelse return 0);
    }
};

/// What a thread has done, which any thread of the process may read: the instructions it retired. Where the system does
/// not count them it is processor time at four a nanosecond, which a loaded machine changes. It stands still on
/// Windows.
pub const Work = packed struct(u64) {
    thread: u64,

    pub fn current() Work {
        return .{ .thread = switch (os) {
            .macos => id: {
                var id: u64 = 0;
                break :id if (std.c.pthread_threadid_np(null, &id) == 0) id else 0;
            },
            .linux => @intCast(std.os.linux.gettid()),
            else => 0,
        } };
    }

    fn info(w: Work) ?counters.ThreadInfo {
        if (os != .macos) return null;
        var i: counters.ThreadInfo = .{};
        return if (counters.proc_pidinfo(std.c.getpid(), counters.thread_info, w.thread, &i, @sizeOf(@TypeOf(i))) <= 0)
            null
        else
            i;
    }

    /// Whether it waits for something other than a core. Null where the system does not say.
    pub fn blocked(w: Work) ?bool {
        return (w.info() orelse return null).state != counters.running;
    }

    /// Four for each nanosecond that macOS says the thread ran.
    fn ran(w: Work) u64 {
        const i = w.info() orelse return 0;
        return (i.user +| i.system) *| 4;
    }

    /// The processor time of the calling thread.
    pub fn time() u64 {
        if (os == .windows) return 0;
        var t: std.posix.timespec = undefined;
        if (std.posix.errno(std.posix.system.clock_gettime(.THREAD_CPUTIME_ID, &t)) != .SUCCESS) return 0;
        return @as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.nsec));
    }

    pub fn done(w: Work) u64 {
        switch (os) {
            .macos => {
                var c: counters.ThreadCounts = .{};
                if (counters.proc_pidinfo(
                    std.c.getpid(),
                    counters.thread_counts,
                    w.thread,
                    &c,
                    @sizeOf(@TypeOf(c)),
                ) <= 0) {
                    return w.ran();
                }
                var instructions: u64 = 0;
                for (c.levels[0..@min(c.len, c.levels.len)]) |l| instructions += l.instructions;
                // A virtual Mac answers with zeros, the times of the levels included.
                return if (instructions != 0) instructions else w.ran();
            },
            .linux => {
                // The kernel's number for the scheduler clock (2) of one thread (4).
                const id: isize = (~@as(isize, @intCast(w.thread)) << 3) | 6;
                var t: std.os.linux.timespec = undefined;
                if (std.os.linux.errno(std.os.linux.syscall2(
                    .clock_gettime,
                    @bitCast(id),
                    @intFromPtr(&t),
                )) != .SUCCESS) {
                    return 0;
                }
                return (@as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.nsec))) * 4;
            },
            else => return 0,
        }
    }
};

test "rust.session another thread can read how much a thread did" {
    if (os != .macos and os != .linux) return error.SkipZigTest;
    const Spin = struct {
        work: Work = undefined,
        ready: atomic.Value(bool) = .init(false),
        stop: atomic.Value(bool) = .init(false),

        fn run(s: *@This()) void {
            s.work = .current();
            s.ready.store(true, .release);
            while (!s.stop.load(.acquire)) atomic.spinLoopHint();
        }
    };
    var spin: Spin = .{};
    const thread = try std.Thread.spawn(.{}, Spin.run, .{&spin});
    defer thread.join();
    defer spin.stop.store(true, .release);
    while (!spin.ready.load(.acquire)) atomic.spinLoopHint();
    const from = spin.work.done();
    // Any amount will do, however busy the machine is; a count that stands still never ends this.
    while (spin.work.done() -| from < 1_000_000) try std.testing.io.sleep(.fromMilliseconds(1), .awake);
    if (os != .macos) return;
    const ran = spin.work.ran();
    while (spin.work.ran() -| ran < 1_000_000) try std.testing.io.sleep(.fromMilliseconds(1), .awake);
}

test "rust.session a meter counts the instructions of its scope" {
    if (os != .macos) return error.SkipZigTest;
    for ([_]Scope{ .thread, .process }) |scope| {
        const m = Meter.start(scope);
        if (m.from == null) return error.SkipZigTest;
        var x: u64 = 1;
        for (0..1_000_000) |i| {
            x = x *% 31 +% i;
            std.mem.doNotOptimizeAway(x);
        }
        try std.testing.expect(m.spent() > 1_000_000);
    }
}
