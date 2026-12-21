const std = @import("std");
const item_store = @import("../item_store.zig");

pub fn now() std.Io.Clock.Timestamp {
    return std.Io.Clock.Timestamp.now(std.testing.io, .boot);
}
pub fn elapsed(start: std.Io.Clock.Timestamp) u64 {
    return @intCast(start.durationTo(now()).raw.toNanoseconds());
}

pub const fixtures = blk: {
    @setEvalBranchQuota(500000);
    var entries: [100]item_store.ExportEntry = undefined;
    for (&entries, 0..) |*e, i| e.* = .{ .item_name = std.fmt.comptimePrint("item_{d}", .{i}), .sig_hash = @splat(i), .export_slice = std.fmt.comptimePrint("value_{d}", .{i}) };
    break :blk entries;
};

pub fn sliceMillis(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / 1e6;
}

pub fn median(samples: []u64) u64 {
    std.mem.sortUnstable(u64, samples, {}, std.sort.asc(u64));
    return samples[samples.len / 2];
}
