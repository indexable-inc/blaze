//! The order in which crates are scored: each comes after one that uses the same packages. What they share is
//! then in use, and nothing has freed it. A lane takes a run of neighbours, since lanes that make the same thing at the
//! same moment share nothing.
const std = @import("std");
const A = std.mem.Allocator;

/// What a crate has in common with these many before it counts.
const near = 3;

/// `uses[i]` has a number below `packages` for each package of crate i. Returns all crates in their new order.
pub fn order(a: A, uses: []const []const u32, packages: usize) ![]const u32 {
    const words = std.math.divCeil(usize, packages, 64) catch unreachable;
    const sets = try a.alloc(u64, try std.math.mul(usize, uses.len, words));
    @memset(sets, 0);
    const sizes = try a.alloc(u32, uses.len);
    const left = try a.alloc(u32, uses.len);
    for (uses, sizes, left, 0..) |list, *size, *l, i| {
        for (list) |p| sets[i * words + p / 64] |= @as(u64, 1) << @intCast(p % 64);
        size.* = count(sets[i * words ..][0..words]);
        l.* = @intCast(i);
    }
    const out = try a.alloc(u32, uses.len);
    const warm = try a.alloc(u64, words);
    for (out, 0..) |*slot, n| {
        @memset(warm, 0);
        for (out[n -| near..n]) |i| for (warm, sets[i * words ..][0..words]) |*w, x| {
            w.* |= x;
        };
        var best: usize = 0;
        var most: struct { share: f32, size: u32, crate: u32 } = .{ .share = -1, .size = 0, .crate = 0 };
        for (left[0 .. uses.len - n], 0..) |i, at| {
            var both: u32 = 0;
            for (warm, sets[i * words ..][0..words]) |w, x| both += @popCount(w & x);
            // Two that share their only package are worth less than two that share a hundred of a hundred and ten.
            const share = @as(f32, @floatFromInt(both)) / @as(f32, @floatFromInt(sizes[i] + 2));
            if (share < most.share) continue;
            if (share == most.share and (sizes[i] < most.size or sizes[i] == most.size and i > most.crate)) continue;
            most = .{ .share = share, .size = sizes[i], .crate = i };
            best = at;
        }
        slot.* = most.crate;
        left[best] = left[uses.len - n - 1];
    }
    return out;
}

fn count(set: []const u64) u32 {
    var n: u32 = 0;
    for (set) |x| n += @popCount(x);
    return n;
}

test "rust.session crates that use the same packages are scored one after another" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Two families, mixed, one that uses both a little, and two that use nothing.
    const uses = [_][]const u32{ &.{ 1, 2, 3, 4 }, &.{}, &.{ 70, 71, 72 }, &.{ 1, 2, 3 }, &.{ 4, 70 }, &.{ 70, 71, 72, 73, 74 }, &.{ 1, 2, 3, 4, 5, 6 }, &.{} };
    try t.expectEqualSlices(u32, &.{ 6, 0, 3, 4, 2, 5, 1, 7 }, try order(a, &uses, 75));
    try t.expectEqual(0, (try order(a, &.{}, 0)).len);
}
