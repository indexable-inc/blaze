//! Numbers of 32 bits of which those beside each other differ little, in half the room. Nothing can be added.
const std = @import("std");
const A = std.mem.Allocator;

pub const Near = union(enum) {
    /// Where they lie too far from each other.
    wide: []const u32,
    /// How far each is past the lowest of its group.
    close: struct { groups: []const u32, past: []const u16 },

    pub const empty: Near = .{ .wide = &.{} };
    /// Usual for "no value", and near to nothing.
    const none = std.math.maxInt(u32);
    const absent = std.math.maxInt(u16);
    const group = 32;

    pub fn len(s: Near) usize {
        return switch (s) {
            .wide => |x| x.len,
            .close => |x| x.past.len,
        };
    }

    pub inline fn at(s: Near, i: usize) u32 {
        switch (s) {
            .wide => |x| return x[i],
            .close => |x| {
                const past = x.past[i];
                return if (past == absent) none else x.groups[i / group] + past;
            },
        }
    }

    /// `a` holds the copy.
    pub fn of(a: A, list: []const u32) A.Error!Near {
        const past = try a.alloc(u16, list.len);
        const groups = try a.alloc(u32, (list.len + group - 1) / group);
        for (groups, 0..) |*base, g| {
            const here = list[g * group .. @min(list.len, (g + 1) * group)];
            var low: u32 = none;
            var high: u32 = 0;
            for (here) |x| if (x != none) {
                low = @min(low, x);
                high = @max(high, x);
            };
            base.* = low;
            if (high > low and high - low >= absent) {
                a.free(groups);
                a.free(past);
                return .{ .wide = try a.dupe(u32, list) };
            }
            for (here, past[g * group ..][0..here.len]) |x, *p| p.* = if (x == none) absent else @intCast(x - low);
        }
        return .{ .close = .{ .groups = groups, .past = past } };
    }
};

test "store.near every number is the one that was given" {
    const t = std.testing;
    for ([_]struct { u32, bool }{ .{ 0, true }, .{ 65534 - 31, true }, .{ 65535 - 31, false } }) |case| {
        var list: [100]u32 = undefined;
        for (&list, 0..) |*x, i| x.* = @intCast(5 + i + if (i > 40) case[0] else 0);
        // The first and the last of one group.
        list[32] = 37;
        list[63] = 68 + case[0];
        list[70] = Near.none;
        for (list[96..]) |*x| x.* = Near.none;
        for ([_]usize{ 100, 64, 0 }) |n| {
            var arena = std.heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const s = try Near.of(arena.allocator(), list[0..n]);
            try t.expectEqual(case[1] or n == 0, s == .close);
            try t.expectEqual(n, s.len());
            for (list[0..n], 0..) |x, i| try t.expectEqual(x, s.at(i));
        }
    }
}
