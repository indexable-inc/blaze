const std = @import("std");

pub inline fn now() u64 {
    if (@import("builtin").os.tag == .macos) {
        const Darwin = struct {
            const clock_gettime_nsec_np = @import("../store/os_fast.zig").clock_gettime_nsec_np;
        };
        return Darwin.clock_gettime_nsec_np(.UPTIME_RAW);
    }
    return @intCast(std.Io.Clock.awake.now(std.Io.Threaded.global_single_threaded.io()).toNanoseconds());
}
