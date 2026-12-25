const std = @import("std");

pub fn now() std.Io.Clock.Timestamp {
    return std.Io.Clock.Timestamp.now(std.testing.io, .boot);
}

pub fn elapsed(start: std.Io.Clock.Timestamp) u64 {
    return @intCast(start.durationTo(now()).raw.toNanoseconds());
}

pub fn sliceMillis(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / 1e6;
}

pub fn median(samples: []u64) u64 {
    std.mem.sortUnstable(u64, samples, {}, std.sort.asc(u64));
    return samples[samples.len / 2];
}
