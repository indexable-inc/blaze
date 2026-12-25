const std = @import("std");
const Io = std.Io;
pub const Bytes = []const u8;

pub fn diagnose(comptime fmt: Bytes, values: anytype) error{Diagnosed} {
    std.debug.print("blaze: " ++ fmt ++ "\n", values);
    return error.Diagnosed;
}

pub inline fn elapsedMs(t0: Io.Clock.Timestamp, t1: Io.Clock.Timestamp) f64 {
    const ns: i96 = @max(@as(i96, 1), t0.durationTo(t1).raw.nanoseconds);
    return @as(f64, @floatFromInt(ns)) / @as(f64, std.time.ns_per_ms);
}

pub fn eq(a: Bytes, b: Bytes) bool {
    return std.mem.eql(u8, a, b);
}

pub fn nextValue(args: []const Bytes, i: *usize) !Bytes {
    const flag = args[i.*];
    i.* += 1;
    if (i.* >= args.len or args[i.*].len == 0 or std.mem.startsWith(u8, args[i.*], "-")) {
        return diagnose("missing value for {s}", .{flag});
    }
    return args[i.*];
}
