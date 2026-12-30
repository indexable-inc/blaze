const std = @import("std");
const Io = std.Io;
const posix = std.posix;

pub fn timing() bool {
    return !@import("builtin").is_test and @import("../fast/os_fast.zig").envVar("BLAZE_TIMES") != null;
}

pub const Timer = struct {
    started: u64,

    pub fn start() Timer {
        return .{ .started = if (timing()) now() else 0 };
    }

    pub fn lap(t: *Timer, comptime phase: []const u8) void {
        t.report(phase);
        t.* = start();
    }

    pub fn report(t: Timer, comptime phase: []const u8) void {
        if (t.started != 0) std.debug.print("us " ++ phase ++ " {d}\n", .{(now() - t.started) / 1000});
    }
};

pub inline fn now() u64 {
    if (@import("builtin").os.tag == .macos) {
        const Darwin = struct {
            const clock_gettime_nsec_np = @import("../fast/os_fast.zig").clock_gettime_nsec_np;
        };
        return Darwin.clock_gettime_nsec_np(.UPTIME_RAW);
    }
    return @intCast(Io.Clock.awake.now(Io.Threaded.global_single_threaded.io()).toNanoseconds());
}

/// Nanoseconds of processor time that this process used on every thread, or its children that ended and were waited
/// for. Null where the system does not say.
pub fn processor(of: enum { own, children }) ?u64 {
    if (@import("builtin").os.tag == .windows) return null;
    const use = posix.getrusage(if (of == .own) posix.rusage.SELF else posix.rusage.CHILDREN);
    var total: u64 = 0;
    for ([_]posix.timeval{ use.utime, use.stime }) |t| {
        total += @as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.usec)) * std.time.ns_per_us;
    }
    return total;
}
