//! Mutable instruction order over a fixed pool of ValueIds. The block marker
//! and terminator stay put. Each terminator's unused link holds its tail.
const std = @import("std");
const ssa = @import("mod.zig");
const Id = ssa.ValueId;
const Order = @This();

/// Grow a dense result around replaced IDs without copying unchanged runs.
/// Fill each reserved slot once, after forward references have a destination.
pub const Expansion = struct {
    slots: []Id,

    pub fn initSlots(a: std.mem.Allocator, len: usize) !Expansion {
        const slots = try a.alloc(Id, len);
        @memset(slots, ssa.NONE);
        return .{ .slots = slots };
    }

    pub fn reserve(e: Expansion, a: std.mem.Allocator, out: *ssa.Function, begin: usize, end: usize) !void {
        if (begin == end) return;
        const first = out.insts.len;
        try out.insts.resize(a, first + (end - begin));
        for (e.slots[begin..end], first..) |*slot, id| slot.* = @intCast(id);
    }
};

scratch: std.mem.Allocator,
blocks: []const ssa.BlockInfo,
owner: []ssa.BlockId,
links: ?[]Id = null,

pub fn init(scratch: std.mem.Allocator, blocks: []const ssa.BlockInfo, len: usize) !Order {
    const owner = try scratch.alloc(ssa.BlockId, len);
    for (blocks, 0..) |blk, b| @memset(owner[blk.inst_start..blk.inst_end], @intCast(b));
    return .{ .scratch = scratch, .blocks = blocks, .owner = owner };
}

fn materialize(o: *Order) ![]Id {
    if (o.links) |links| return links;
    const links = try o.scratch.alloc(Id, o.owner.len);
    for (links, 0..) |*link, i| link.* = @intCast(i + 1);
    for (o.blocks) |blk| links[blk.inst_end - 1] = blk.inst_end - 2;
    o.links = links;
    return links;
}

pub fn body(o: *Order, block: ssa.BlockId) Cursor {
    const blk = o.blocks[block];
    return .{ .order = o, .current = blk.inst_start, .term = blk.inst_end - 1 };
}

pub const Cursor = struct {
    order: *Order,
    current: Id,
    term: Id,
    // Carry the predecessor here instead of storing it for every instruction.
    previous: Id = ssa.NONE,

    pub fn next(c: *Cursor) ?Id {
        const following = if (c.order.links) |links| links[c.current] else c.current + 1;
        if (following == c.term) return null;
        c.previous = c.current;
        c.current = following;
        return following;
    }

    /// Move the last yielded value in O(1) after the first edit. Iteration
    /// resumes at its old successor, including after consecutive removals.
    pub fn moveToEnd(c: *Cursor, block: ssa.BlockId) !void {
        const o = c.order;
        const term = o.blocks[block].inst_end - 1;
        std.debug.assert(c.previous != ssa.NONE and term != c.term);
        const links = try o.materialize();
        links[c.previous] = links[c.current];
        if (links[c.current] == c.term) links[c.term] = c.previous;
        links[links[term]] = c.current;
        links[c.current] = term;
        links[term] = c.current;
        o.owner[c.current] = block;
        c.current = c.previous;
        c.previous = ssa.NONE;
    }
};

/// Consume the links as an old ID -> dense slot map. Only this boundary
/// changes ranges. An unchanged pass needs neither links nor a remap.
pub fn finish(o: Order, blocks: []ssa.BlockInfo) ?[]Id {
    const links = o.links orelse return null;
    var dest: Id = 0;
    for (blocks) |*blk| {
        var id = blk.inst_start;
        const term = blk.inst_end - 1;
        blk.inst_start = dest;
        while (id != term) {
            const following = links[id];
            links[id] = dest;
            dest += 1;
            id = following;
        }
        links[term] = dest;
        dest += 1;
        blk.inst_end = dest;
    }
    std.debug.assert(dest == links.len);
    return links;
}

test "LICM order moves a chain twice without changing its IDs or block ranges" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var blocks = [_]ssa.BlockInfo{
        .{ .inst_start = 0, .inst_end = 2 },
        .{ .inst_start = 2, .inst_end = 6 },
        .{ .inst_start = 6, .inst_end = 9 },
    };
    const original = blocks;
    var order = try init(arena.allocator(), &blocks, 9);
    try std.testing.expect(order.finish(&blocks) == null);
    var middle = order.body(1);
    for ([_]Id{ 3, 4 }) |id| {
        try std.testing.expectEqual(id, middle.next().?);
        try middle.moveToEnd(0);
    }
    try std.testing.expect(middle.next() == null);
    var first = order.body(0);
    for ([_]Id{ 3, 4 }) |id| {
        try std.testing.expectEqual(id, first.next().?);
        try first.moveToEnd(2);
    }
    var last = order.body(2);
    try std.testing.expectEqual(7, last.next().?);
    try last.moveToEnd(1);
    for ([_]Id{ 3, 4 }) |id| {
        try std.testing.expectEqual(id, last.next().?);
        try std.testing.expectEqual(2, order.owner[id]);
    }
    try std.testing.expect(last.next() == null);
    try std.testing.expectEqualDeep(original, blocks);
    const map = order.finish(&blocks).?;
    try std.testing.expectEqualSlices(Id, &.{ 0, 1, 2, 6, 7, 4, 5, 3, 8 }, map);
    try std.testing.expectEqual(5, blocks[1].inst_end);
    try std.testing.expectEqual(5, blocks[2].inst_start);
}
