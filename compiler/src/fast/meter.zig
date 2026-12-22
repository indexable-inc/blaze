//! Instructions retired: unlike time, the same on an idle and on a loaded machine.
const std = @import("std");
const os = @import("builtin").os.tag;
const counters = @import("os_fast.zig").counters;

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
        .process => blk: {
            var out: counters.Usage = undefined;
            break :blk if (counters.proc_pid_rusage(std.c.getpid(), 4, &out) == 0) out.instructions else 0;
        },
    };
    return if (n == 0) null else n;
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
};

/// Processor time of a thread, which any thread of the process may read. Time on the wall would count what other
/// programs do on a loaded machine. It stands still on Windows, where nothing asks.
pub const Clock = packed struct(u64) {
    thread: u64,

    pub fn current() Clock {
        return .{ .thread = switch (os) {
            .macos => counters.pthread_mach_thread_np(std.c.pthread_self()),
            .linux => @intCast(std.os.linux.gettid()),
            else => 0,
        } };
    }

    pub fn ns(c: Clock) u64 {
        switch (os) {
            .macos => {
                var info: std.c.thread_basic_info = undefined;
                var count = std.c.THREAD.BASIC.INFO_COUNT;
                if (std.c.thread_info(@intCast(c.thread), std.c.THREAD.BASIC.INFO, @ptrCast(&info), &count) != 0) return 0;
                var sum: u64 = 0;
                for ([_]std.c.time_value_t{ info.user_time, info.system_time }) |t| sum += @as(u64, @intCast(t.seconds)) * std.time.ns_per_s + @as(u64, @intCast(t.microseconds)) * std.time.ns_per_us;
                return sum;
            },
            .linux => {
                // The kernel's number for the scheduler clock (2) of one thread (4).
                const id: isize = (~@as(isize, @intCast(c.thread)) << 3) | 6;
                var t: std.os.linux.timespec = undefined;
                if (std.os.linux.errno(std.os.linux.syscall2(.clock_gettime, @bitCast(id), @intFromPtr(&t))) != .SUCCESS) return 0;
                return @as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.nsec));
            },
            else => return 0,
        }
    }
};

test "rust.session another thread can read how long a thread worked" {
    if (os != .macos and os != .linux) return error.SkipZigTest;
    const Spin = struct {
        clock: Clock = undefined,
        ready: std.atomic.Value(bool) = .init(false),
        stop: std.atomic.Value(bool) = .init(false),

        fn run(s: *@This()) void {
            s.clock = .current();
            s.ready.store(true, .release);
            while (!s.stop.load(.acquire)) std.atomic.spinLoopHint();
        }
    };
    var spin: Spin = .{};
    const thread = try std.Thread.spawn(.{}, Spin.run, .{&spin});
    defer thread.join();
    defer spin.stop.store(true, .release);
    while (!spin.ready.load(.acquire)) std.atomic.spinLoopHint();
    const from = spin.clock.ns();
    // Any amount will do, however busy the machine is; a clock that stands still never ends this.
    while (spin.clock.ns() -| from < std.time.ns_per_ms) try std.testing.io.sleep(.fromMilliseconds(1), .awake);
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
