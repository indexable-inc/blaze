//! A failed end returns an error after running the same remaining cleanups as
//! a panic. The two paths need different blocks because only one is unwinding.
const std = @import("std");
const g = @import("../graph.zig");
const Origin = @import("../../body/hir.zig").Origin;
const Map = @import("../../map.zig").Map;
const Blocks = std.ArrayList(g.BlockInfo);
const A = std.mem.Allocator;

pub const Copies = struct {
    seen: Map(g.Block, g.Block) = .empty,
    done: ?g.Block = null,

    fn copy(c: *Copies, a: A, blocks: *Blocks, source: g.Block) !g.Block {
        const slot = try c.seen.getOrPut(a, source);
        if (!slot.found_existing) {
            const block = blocks.items[@backingInt(source)];
            if (!block.cleanup) return error.InvalidLoweredTerminator;
            slot.value_ptr.* = @fromBackingInt(try index(blocks.items.len));
            try blocks.append(a, block);
        }
        return slot.value_ptr.*;
    }

    pub fn route(
        c: *Copies,
        a: A,
        blocks: *Blocks,
        targets: *std.ArrayList(g.Target),
        unwind: g.Unwind,
        origin: Origin,
    ) !g.Block {
        var i = blocks.items.len;
        const entry = switch (unwind) {
            .cleanup => |to| try c.copy(a, blocks, to),
            .resume_ => {
                if (c.done) |id| return id;
                c.done = @fromBackingInt(try index(i));
                try blocks.append(a, .{ .origin = origin, .statements = .{}, .terminator = .return_ });
                return c.done.?;
            },
            .terminate, .unreachable_ => return error.InvalidLoweredTerminator,
        };
        // Only first visits append. The new blocks themselves are the work queue.
        while (i < blocks.items.len) : (i += 1) {
            var block = blocks.items[i];
            block.cleanup = false;
            switch (block.terminator) {
                .unwind_resume => block.terminator = .return_,
                .goto => |*to| to.* = try c.copy(a, blocks, to.*),
                .switch_int => |*x| {
                    const old = x.targets;
                    x.targets.start = try index(targets.items.len);
                    for (0..old.len) |j| {
                        const t = targets.items[old.start + j];
                        try targets.append(a, .{ .value = t.value, .block = try c.copy(a, blocks, t.block) });
                    }
                    if (x.otherwise) |to| x.otherwise = try c.copy(a, blocks, to);
                },
                inline .drop, .assert => |*x| {
                    x.target = try c.copy(a, blocks, x.target);
                    x.unwind = .terminate;
                },
                .call => |*x| {
                    if (x.target) |to| x.target = try c.copy(a, blocks, to);
                    x.unwind = .terminate;
                },
                .unreachable_ => {},
                .unwind_terminate,
                .return_,
                .canceled,
                .tail_call,
                .yield,
                .false_edge,
                .false_unwind,
                => return error.InvalidLoweredTerminator,
            }
            blocks.items[i] = block;
        }
        return entry;
    }
};

fn index(n: usize) !u32 {
    return std.math.cast(u32, n) orelse error.TooManyDropBlocks;
}

test "rust.flow failed ends share the remaining guarded cleanup and leave unwind intact" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const o: Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = .none }, .token = @fromBackingInt(0) };
    const drop: g.Block = @fromBackingInt(1);
    const resume_block: g.Block = @fromBackingInt(2);
    var blocks: Blocks = .empty;
    var targets: std.ArrayList(g.Target) = .empty;
    try targets.append(a, .{ .value = 1, .block = drop });
    try blocks.appendSlice(a, &.{
        .{
            .origin = o,
            .statements = .{},
            .cleanup = true,
            .terminator = .{ .switch_int = .{
                .value = .{ .copy = .of(.ret) },
                .ty = .bool,
                .targets = .{ .len = 1 },
                .otherwise = resume_block,
            } },
        },
        .{
            .origin = o,
            .statements = .{},
            .cleanup = true,
            .terminator = .{ .drop = .{ .place = .of(.ret), .target = resume_block, .unwind = .terminate } },
        },
        .{ .origin = o, .statements = .{}, .cleanup = true, .terminator = .unwind_resume },
    });
    var copies: Copies = .{};
    const guard = try copies.route(a, &blocks, &targets, .{ .cleanup = .entry }, o);
    const next = try copies.route(a, &blocks, &targets, .{ .cleanup = drop }, o);
    const gate = blocks.items[@backingInt(guard)].terminator.switch_int;
    try t.expectEqual(next, targets.items[gate.targets.start].block);
    try t.expectEqual(drop, targets.items[0].block);
    try t.expectEqual(gate.otherwise.?, blocks.items[@backingInt(next)].terminator.drop.target);
    try t.expect(blocks.items[@backingInt(gate.otherwise.?)].terminator == .return_);
    try t.expect(blocks.items[@backingInt(resume_block)].terminator == .unwind_resume);
    try t.expectEqual(6, blocks.items.len);
    for (blocks.items[3..]) |block| try t.expect(!block.cleanup);
}
