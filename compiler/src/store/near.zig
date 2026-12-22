//! Numbers of 32 bits of which those beside each other differ little, in half the room. Nothing can be added.
const std = @import("std");
const A = std.mem.Allocator;

/// There are many short lists, so this has 24 bytes and not two slices.
/// Do not pack the numbers to as many bits as each group needs. That took the image of the library's names from 164 to
/// 140 MB and its first build no more memory, but each read is a shift across two words: a warm hello world, which reads
/// millions, went from 0.80 to 0.86 G instructions, and to 0.82 at best with the texts of tokens left as they were.
pub const Near = struct {
    /// The numbers themselves where `far` is `wide`. Else the lowest of each group, and then `far` pairs of a place
    /// and the number there, in the order of the places.
    words: [*]const u32,
    /// How far each is past the lowest of its group. Not where `far` is `wide`.
    past: [*]const u16,
    n: u32,
    /// How many numbers lie far from those beside them, as that of a file's first node does.
    far: u32,

    pub const empty: Near = .{ .words = &.{}, .past = &.{}, .n = 0, .far = wide };
    const wide = std.math.maxInt(u32);
    /// Usual for "no value", and near to nothing.
    const none = std.math.maxInt(u32);
    const absent = std.math.maxInt(u16);
    /// It is one of the pairs.
    const elsewhere = absent - 1;
    const group = 32;

    pub fn len(s: Near) usize {
        return s.n;
    }

    pub inline fn at(s: Near, i: usize) u32 {
        std.debug.assert(i < s.n);
        if (s.far == wide) return s.words[i];
        const past = s.past[i];
        if (past >= elsewhere) return if (past == absent) none else s.distant(i);
        return s.words[i / group] + past;
    }

    fn distant(s: Near, i: usize) u32 {
        const pairs: []const [2]u32 = @ptrCast(s.words[groupsOf(s.n)..][0 .. 2 * s.far]);
        return pairs[std.sort.binarySearch([2]u32, pairs, i, order).?][1];
    }

    fn order(i: usize, x: [2]u32) std.math.Order {
        return std.math.order(i, x[0]);
    }

    fn groupsOf(n: usize) usize {
        return (n + group - 1) / group;
    }

    pub fn imaged(s: *const Near, w: anytype, start: usize) @TypeOf(w.*).Error!void {
        const close = s.far != wide;
        w.point(start + @offsetOf(Near, "words"), try w.place(u32, s.words[0..if (close) groupsOf(s.n) + 2 * s.far else s.n]));
        w.point(start + @offsetOf(Near, "past"), try w.place(u16, s.past[0..if (close) s.n else 0]));
    }

    /// `a` holds the copy.
    pub fn of(a: A, list: []const u32) A.Error!Near {
        // Tokens and nodes, which 32 bits count.
        const n: u32 = @intCast(list.len);
        const past = try a.alloc(u16, n);
        const groups = try a.alloc(u32, groupsOf(n));
        var far: std.ArrayList([2]u32) = .empty;
        const Row = @Vector(group, u32);
        const nothing: Row = @splat(none);
        for (groups, 0..) |*base, g| {
            const here = list[g * group .. @min(list.len, (g + 1) * group)];
            const row: Row = if (here.len == group) here[0..group].* else part: {
                var own: [group]u32 = @splat(none);
                @memcpy(own[0..here.len], here);
                break :part own;
            };
            const low = @reduce(.Min, row);
            const high = @reduce(.Max, @select(u32, row == nothing, @as(Row, @splat(0)), row));
            const to = past[g * group ..][0..here.len];
            if (high > low and high - low >= elsewhere) {
                base.* = crowd(row);
                for (here, to, g * group..) |x, *p, i| {
                    p.* = if (x == none) absent else if (x >= base.* and x - base.* < elsewhere) @intCast(x - base.*) else p: {
                        try far.append(a, .{ @intCast(i), x });
                        break :p elsewhere;
                    };
                }
                // Each takes as much room as four that are close, and the search takes time.
                if (far.items.len > list.len / 16) {
                    far.deinit(a);
                    a.free(groups);
                    a.free(past);
                    return .{ .words = (try a.dupe(u32, list)).ptr, .past = &.{}, .n = n, .far = wide };
                }
                continue;
            }
            base.* = low;
            const near: [group]u16 = @as(@Vector(group, u16), @truncate(@select(u32, row == nothing, nothing, row -% @as(Row, @splat(low)))));
            @memcpy(to, near[0..here.len]);
        }
        var words = groups;
        if (far.items.len != 0) {
            words = try a.alloc(u32, groups.len + 2 * far.items.len);
            @memcpy(words[0..groups.len], groups);
            @memcpy(words[groups.len..], @as([]const u32, @ptrCast(far.items)));
            far.deinit(a);
            a.free(groups);
        }
        return .{ .words = words.ptr, .past = past.ptr, .n = n, .far = @intCast((words.len - groups.len) / 2) };
    }

    /// The number of the row that has the most others close past it.
    fn crowd(row: [group]u32) u32 {
        var sorted = row;
        std.mem.sort(u32, &sorted, {}, std.sort.asc(u32));
        var best: u32 = sorted[0];
        var most: usize = 0;
        for (sorted, 0..) |low, i| {
            var n = i;
            while (n < group and sorted[n] != none and sorted[n] - low < elsewhere) n += 1;
            if (n - i > most) {
                most = n - i;
                best = low;
            }
        }
        return best;
    }
};

test "store.near every number is the one that was given" {
    const t = std.testing;
    const Kind = enum { close, most, wide };
    for ([_]struct { u32, usize, Kind }{ .{ 0, 100, .close }, .{ 65533 - 31, 100, .close }, .{ 65534 - 31, 1000, .most }, .{ 1 << 30, 1000, .most }, .{ 1 << 30, 100, .wide }, .{ 1 << 30, 4000, .wide } }) |case| {
        var list: [4000]u32 = undefined;
        // In a long list half of each group is far.
        for (&list, 0..) |*x, i| x.* = @intCast(5 + i + if (i > 40 and (i < 1000 or i % 2 == 0)) case[0] else 0);
        // The first and the last of one group.
        list[32] = 37;
        list[63] = 68 + case[0];
        list[70] = Near.none;
        for (list[96..100]) |*x| x.* = Near.none;
        for ([_]usize{ case[1], 64, 0 }) |n| {
            var arena = std.heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const s = try Near.of(arena.allocator(), list[0..n]);
            if (n != 64) try t.expectEqual(@as(Kind, if (n == 0) .close else case[2]), switch (s.far) {
                0 => Kind.close,
                Near.wide => .wide,
                else => .most,
            });
            try t.expectEqual(n, s.len());
            for (list[0..n], 0..) |x, i| try t.expectEqual(x, s.at(i));
        }
    }
}
