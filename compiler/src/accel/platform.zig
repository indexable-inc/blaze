const std = @import("std");

pub inline fn now() u64 {
    if (@import("builtin").os.tag == .macos) {
        const Darwin = struct {
            extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;
        };
        return Darwin.clock_gettime_nsec_np(.UPTIME_RAW);
    }
    return @intCast(std.Io.Clock.awake.now(std.Io.Threaded.global_single_threaded.io()).toNanoseconds());
}

/// The caller owns a freshly opened descriptor and maps at explicit offset zero.
pub fn mappingSize(fd: std.c.fd_t) error{SeekFailed}!i64 {
    if (@import("builtin").os.tag == .linux) {
        const size = std.c.lseek(fd, 0, std.c.SEEK.END);
        if (size < 0) return error.SeekFailed;
        return size;
    }
    var stat: std.c.Stat = undefined;
    if (std.c.fstat(fd, &stat) != 0) return error.SeekFailed;
    return stat.size;
}
