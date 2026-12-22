//! The order in which a check visits the blocks of a graph. With every block before those it leads to, except
//! round a loop, a check meets a join once all that enters it is known, and one more time for each loop.
const std = @import("std");
const g = @import("graph.zig");
const A = std.mem.Allocator;
const Set = std.DynamicBitSetUnmanaged;

/// The reached blocks in reverse postorder.
pub fn sort(a: A, b: *const g.Body) ![]const g.Block {
    var seen: Set = try .initEmpty(a, b.blocks.len);
    defer seen.deinit(a);
    const out = try a.alloc(g.Block, b.blocks.len);
    var left = out.len;
    var stack: std.ArrayList(struct { block: g.Block, next: Next }) = .empty;
    defer stack.deinit(a);
    seen.set(0);
    try stack.append(a, .{ .block = .entry, .next = .{ .b = b, .t = b.blocks[0].terminator } });
    while (stack.items.len != 0) {
        const top = &stack.items[stack.items.len - 1];
        const to = top.next.next() orelse {
            left -= 1;
            out[left] = top.block;
            _ = stack.pop();
            continue;
        };
        if (seen.isSet(@backingInt(to))) continue;
        seen.set(@backingInt(to));
        try stack.append(a, .{ .block = to, .next = .{ .b = b, .t = b.blocks[@backingInt(to)].terminator } });
    }
    return out[left..];
}

/// Blocks that wait for a visit. The first in the order comes next.
pub const Worklist = struct {
    order: []const g.Block,
    /// Of a reached block, its place in the order.
    places: []u32,
    waiting: Set,
    /// No block waits before this word.
    word: usize = 0,

    pub fn init(a: A, b: *const g.Body) !Worklist {
        const order = try sort(a, b);
        const places = try a.alloc(u32, b.blocks.len);
        for (order, 0..) |block, i| places[@backingInt(block)] = @intCast(i);
        return .{ .order = order, .places = places, .waiting = try .initEmpty(a, order.len) };
    }

    pub fn push(w: *Worklist, block: g.Block) void {
        const at = w.places[@backingInt(block)];
        w.waiting.set(at);
        w.word = @min(w.word, at / @bitSizeOf(Set.MaskInt));
    }

    pub fn pop(w: *Worklist) ?g.Block {
        const words = (w.order.len + @bitSizeOf(Set.MaskInt) - 1) / @bitSizeOf(Set.MaskInt);
        while (w.word < words) : (w.word += 1) {
            const mask = w.waiting.masks[w.word];
            if (mask == 0) continue;
            const at = w.word * @bitSizeOf(Set.MaskInt) + @ctz(mask);
            w.waiting.unset(at);
            return w.order[at];
        }
        return null;
    }
};

/// The blocks that a terminator leads to.
pub const Next = struct {
    b: *const g.Body,
    t: g.Terminator,
    at: usize = 0,

    pub fn next(n: *Next) ?g.Block {
        while (true) {
            const i = n.at;
            n.at += 1;
            const found: ?g.Block = switch (n.t) {
                .goto => |to| if (i == 0) to else return null,
                .switch_int => |x| if (i < x.targets.len) n.b.targets[x.targets.start + i].block else if (i == x.targets.len) x.otherwise else return null,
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
