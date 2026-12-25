//! The blocks of a body in the order in which an analysis settles fastest.
const std = @import("std");
const g = @import("graph.zig");
const A = std.mem.Allocator;
const testing = std.testing;

pub const none = std.math.maxInt(u32);

/// The blocks that the entry reaches, each before its successors where no loop forbids it.
/// A place in this order is a position; an analysis counts in positions, not blocks.
pub const Order = struct {
    blocks: []const g.Block,
    /// Position of each block, or `none`.
    at: []const u32,
    starts: []const u32,
    links: []const u32,

    pub fn init(a: A, b: *const g.Body) A.Error!Order {
        const at = try a.alloc(u32, b.blocks.len);
        @memset(at, none);
        var walk: std.ArrayList(struct { block: g.Block, next: Next }) = .empty;
        defer walk.deinit(a);
        var blocks: std.ArrayList(g.Block) = .empty;
        var edges: usize = 0;
        at[0] = 0;
        try walk.append(a, .{ .block = .entry, .next = .of(b, .entry) });
        while (walk.items.len != 0) {
            const top = &walk.items[walk.items.len - 1];
            const to = top.next.next() orelse {
                try blocks.append(a, top.block);
                _ = walk.pop();
                continue;
            };
            edges += 1;
            if (at[@backingInt(to)] != none) continue;
            at[@backingInt(to)] = 0;
            try walk.append(a, .{ .block = to, .next = .of(b, to) });
        }
        const sorted = try blocks.toOwnedSlice(a);
        std.mem.reverse(g.Block, sorted);
        for (sorted, 0..) |id, i| at[@backingInt(id)] = @intCast(i);
        const starts = try a.alloc(u32, sorted.len + 1);
        @memset(starts, 0);
        const links = try a.alloc(u32, edges);
        for (sorted) |id| {
            var next: Next = .of(b, id);
            while (next.next()) |to| starts[at[@backingInt(to)]] += 1;
        }
        var sum: u32 = 0;
        for (starts) |*n| {
            sum += n.*;
            n.* = sum;
        }
        for (sorted, 0..) |id, i| {
            var next: Next = .of(b, id);
            while (next.next()) |to| {
                const start = &starts[at[@backingInt(to)]];
                start.* -= 1;
                links[start.*] = @intCast(i);
            }
        }
        return .{ .blocks = sorted, .at = at, .starts = starts, .links = links };
    }

    pub fn deinit(o: Order, a: A) void {
        a.free(o.blocks);
        a.free(o.at);
        a.free(o.starts);
        a.free(o.links);
    }

    /// Positions of the blocks that lead to position `i`.
    pub fn before(o: Order, i: usize) []const u32 {
        return o.links[o.starts[i]..o.starts[i + 1]];
    }
};

/// Positions to visit again. The nearest to the start of the analysis comes first, so what follows
/// a join is visited after everything that joins there.
pub const Work = struct {
    words: []u64,
    len: usize,
    back: bool,
    /// No word before it has a bit.
    at: usize,

    pub fn init(a: A, len: usize, direction: enum { forward, backward }) A.Error!Work {
        const words = try a.alloc(u64, len / 64 + 1);
        @memset(words, 0);
        return .{ .words = words, .len = len, .back = direction == .backward, .at = words.len };
    }

    pub fn deinit(w: Work, a: A) void {
        a.free(w.words);
    }

    pub fn put(w: *Work, position: usize) void {
        const i = if (w.back) w.len - 1 - position else position;
        w.words[i / 64] |= @as(u64, 1) << @truncate(i);
        w.at = @min(w.at, i / 64);
    }

    pub fn pop(w: *Work) ?usize {
        while (w.at < w.words.len) : (w.at += 1) {
            const word = &w.words[w.at];
            if (word.* == 0) continue;
            const i = w.at * 64 + @ctz(word.*);
            word.* &= word.* - 1;
            return if (w.back) w.len - 1 - i else i;
        }
        return null;
    }
};

/// The blocks that a terminator leads to.
pub const Next = struct {
    b: *const g.Body,
    t: g.Terminator,
    at: usize = 0,

    pub fn of(b: *const g.Body, block: g.Block) Next {
        return .{ .b = b, .t = b.blocks[@backingInt(block)].terminator };
    }

    pub fn next(n: *Next) ?g.Block {
        while (true) {
            const i = n.at;
            n.at += 1;
            const found: ?g.Block = switch (n.t) {
                .goto => |to| if (i == 0) to else return null,
                .switch_int => |x| if (i < x.targets.len)
                    n.b.targets[x.targets.start + i].block
                else if (i == x.targets.len)
                    x.otherwise
                else
                    return null,
                inline .drop, .assert => |x| if (i == 0) x.target else if (i == 1) cleanup(x.unwind) else return null,
                .call => |x| if (i == 0) x.target else if (i == 1) cleanup(x.unwind) else return null,
                .yield => |x| if (i == 0) x.resume_at else if (i == 1) x.on_drop else return null,
                .false_edge => |x| if (i == 0) x.real else if (i == 1) x.imaginary else return null,
                .false_unwind => |x| if (i == 0) x.real else if (i == 1) cleanup(x.unwind) else return null,
                .return_, .canceled, .unwind_resume, .unwind_terminate, .unreachable_, .tail_call => return null,
            };
            if (found) |to| return to;
        }
    }

    fn cleanup(u: g.Unwind) ?g.Block {
        return if (u == .cleanup) u.cleanup else null;
    }
};

test "rust.flow block order and predecessors, with loops and blocks that nothing reaches" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const origin: @import("../body/hir.zig").Origin = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(0) },
        .token = @fromBackingInt(0),
    };
    // 0 -> 3 | 1, 3 -> 4, 4 -> 3 | 1, 1 ends, 2 is not reached.
    const ends = [_]g.Terminator{
        .{ .false_edge = .{ .real = @fromBackingInt(3), .imaginary = @fromBackingInt(1) } },
        .return_,
        .{ .goto = @fromBackingInt(1) },
        .{ .goto = @fromBackingInt(4) },
        .{ .false_edge = .{ .real = @fromBackingInt(3), .imaginary = @fromBackingInt(1) } },
    };
    var blocks: [ends.len]g.BlockInfo = undefined;
    for (&blocks, ends) |*block, end| block.* = .{ .origin = origin, .statements = .{}, .terminator = end };
    const o: Order = try .init(
        a,
        &.{
            .owner = .none,
            .phase = .built,
            .args = 0,
            .locals = &.{},
            .blocks = &blocks,
            .statements = &.{},
            .statement_origins = &.{},
            .operands = &.{},
            .projections = &.{},
            .targets = &.{},
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        },
    );
    try testing.expectEqualSlices(u32, &.{ 0, 3, none, 1, 2 }, o.at);
    try testing.expectEqualSlices(u32, &.{ 2, 0 }, o.before(1));
    try testing.expectEqualSlices(u32, &.{ 2, 0 }, o.before(3));
    try testing.expectEqual(0, o.before(0).len);

    for ([_]Work{
        try .init(a, 130, .forward),
        try .init(a, 130, .backward),
    }, [_][3]usize{ .{ 3, 64, 129 }, .{ 129, 64, 3 } }) |start, want| {
        var w = start;
        for ([_]usize{ 64, 129, 3, 64 }) |i| w.put(i);
        try testing.expectEqual(want[0], w.pop());
        w.put(want[0]);
        for (want) |i| try testing.expectEqual(i, w.pop());
        try testing.expectEqual(null, w.pop());
    }
}
