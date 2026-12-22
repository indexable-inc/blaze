const std = @import("std");

pub inline fn now() u64 {
    if (@import("builtin").os.tag == .macos) {
        const Darwin = struct {
            const clock_gettime_nsec_np = @import("../fast/os_fast.zig").clock_gettime_nsec_np;
        };
        return Darwin.clock_gettime_nsec_np(.UPTIME_RAW);
    }
    return @intCast(std.Io.Clock.awake.now(std.Io.Threaded.global_single_threaded.io()).toNanoseconds());
}

/// Nanoseconds of processor time that this process used on every thread, or its children that ended and were waited
/// for. Null where the system does not say.
pub fn processor(of: enum { own, children }) ?u64 {
    if (@import("builtin").os.tag == .windows) return null;
    const use = std.posix.getrusage(if (of == .own) std.posix.rusage.SELF else std.posix.rusage.CHILDREN);
    var total: u64 = 0;
    for ([_]std.posix.timeval{ use.utime, use.stime }) |t| total += @as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.usec)) * std.time.ns_per_us;
    return total;
}
