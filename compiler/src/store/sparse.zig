//! Values for few of many small numbers, in the order of the numbers. A read is one load, a count of bits and one more
//! load. Nothing can be added.
const std = @import("std");
const A = std.mem.Allocator;

pub fn Sparse(comptime T: type) type {
    return struct {
        const Self = @This();
        /// 32 numbers: which have a value, and how many values come before them.
        const Group = extern struct { has: u32, before: u32 };

        /// How many numbers one group has.
        pub const group = 32;

        groups: []const Group = &.{},
        values: []const T = &.{},

        pub inline fn get(s: Self, i: u32) ?T {
            return if (s.at(i)) |x| x.* else null;
        }

        pub inline fn at(s: Self, i: u32) ?*const T {
            const g = i / group;
            if (g >= s.groups.len) return null;
            const here = s.groups[g];
            const bit = @as(u32, 1) << @truncate(i);
            if (here.has & bit == 0) return null;
            return &s.values[here.before + @popCount(here.has & (bit - 1))];
        }

        /// The values of a list, where `none` says that a number has none.
        pub fn of(a: A, list: []const T, none: T) A.Error!Self {
            const Row = @Vector(group, u32);
            const count = list.len - std.mem.countScalar(T, list, none);
            const groups = try a.alloc(Group, if (count == 0) 0 else (list.len + group - 1) / group);
            const values = try a.alloc(T, count);
            var before: u32 = 0;
            for (groups, 0..) |*to, g| {
                const from = list[g * group .. @min(list.len, (g + 1) * group)];
                var own: [group]T = @splat(none);
                if (from.len != group) @memcpy(own[0..from.len], from);
                const here: *const [group]T = if (from.len == group) from[0..group] else &own;
                const words: *align(@alignOf(T)) const [group]u32 = @ptrCast(here);
                const has: u32 = @bitCast(@as(Row, words.*) != @as(Row, @splat(@as(*align(@alignOf(T)) const u32, @ptrCast(&none)).*)));
                to.* = .{ .has = has, .before = before };
                var left = has;
                while (left != 0) : (left &= left - 1) {
                    values[before] = here[@ctz(left)];
                    before += 1;
                }
            }
            return .{ .groups = groups, .values = values };
        }

        /// Takes numbers in rising order.
        pub const Builder = struct {
            groups: []Group,
            values: std.ArrayList(T) = .empty,
            next: usize = 0,

            /// For numbers below `n`, of which `count` get a value.
            pub fn init(a: A, n: usize, count: usize) A.Error!Builder {
                return .{ .groups = try a.alloc(Group, if (count == 0) 0 else (n + group - 1) / group), .values = try .initCapacity(a, count) };
            }

            pub fn put(b: *Builder, i: u32, value: T) void {
                b.reach(i / group + 1);
                const here = &b.groups[i / group];
                const bit = @as(u32, 1) << @truncate(i);
                std.debug.assert(here.has < bit);
                here.has |= bit;
                b.values.appendAssumeCapacity(value);
            }

            fn reach(b: *Builder, n: usize) void {
                while (b.next < n) : (b.next += 1) b.groups[b.next] = .{ .has = 0, .before = @intCast(b.values.items.len) };
            }

            pub fn finish(b: *Builder) Self {
                std.debug.assert(b.values.items.len == b.values.capacity or @sizeOf(T) == 0);
                b.reach(b.groups.len);
                return .{ .groups = b.groups, .values = b.values.items };
            }
        };
    };
}

test "store.sparse every number finds its own value or none" {
    const t = std.testing;
    var random = std.Random.DefaultPrng.init(7);
    for ([_]u32{ 0, 1, 31, 32, 33, 64, 300 }) |n| for ([_]u8{ 0, 20, 200, 255 }) |chance| {
        var want: [300]?u32 = @splat(null);
        var count: usize = 0;
        for (want[0..n]) |*w| if (random.random().int(u8) <= chance and chance != 0) {
            w.* = random.random().int(u32);
            count += 1;
        };
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        var b: Sparse(u32).Builder = try .init(arena.allocator(), n, count);
        for (want[0..n], 0..) |w, i| if (w) |x| b.put(@intCast(i), x);
        var list: [300]u32 = undefined;
        for (&list, want) |*x, w| x.* = w orelse 7;
        for ([_]Sparse(u32){ b.finish(), try .of(arena.allocator(), list[0..n], 7) }) |s| {
            for (want, 0..) |w, i| try t.expectEqual(w, s.get(@intCast(i)));
        }
    };
}
