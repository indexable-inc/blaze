//! Which places a call may hand to the function that it calls.
//!
//! A result in memory is made where the caller says. The callee writes there from its first statement on, so the place
//! has to be new: nobody else can reach it, no argument lies in it, and nobody needs what it held before, also when the
//! callee panics half way. A call whose destination is not new gets a place of its own, and its result is copied.
const std = @import("std");
const g = @import("../flow/graph.zig");
const flow = @import("../flow/visit.zig");
const ty = @import("../types/ty.zig");
const records = @import("records.zig");
const values = @import("values.zig");
const A = std.mem.Allocator;
const Bits = std.DynamicBitSetUnmanaged;

pub const Handover = struct {
    /// By block: its call makes the result in its destination.
    results: Bits = .{},

    pub fn deinit(h: *Handover, a: A) void {
        h.results.deinit(a);
    }
};

/// More words of state than this cost more than the copies that they save.
const most = 1 << 21;
const none = std.math.maxInt(u32);

/// What is known of the destinations at one point. Both facts are of the kind "on some way here".
const Facts = struct {
    /// The local holds a value, or a part of one.
    held: Bits.MaskInt,
    /// The address of the local, or of a part of it, was taken since its storage began.
    lent: Bits.MaskInt,

    const nothing: Facts = .{ .held = 0, .lent = 0 };
    const everything: Facts = .{ .held = std.math.maxInt(Bits.MaskInt), .lent = std.math.maxInt(Bits.MaskInt) };

    fn either(x: Facts, y: Facts) Facts {
        return .{ .held = x.held | y.held, .lent = x.lent | y.lent };
    }
    fn both(x: Facts, y: Facts) Facts {
        return .{ .held = x.held & y.held, .lent = x.lent & y.lent };
    }
};
const width = @bitSizeOf(Bits.MaskInt);

/// Follows the places of one block. `row` is the state, `width` destinations in each element.
const Walk = struct {
    /// By local, its number among the destinations, or `none`.
    names: []const u32,
    row: []Facts,

    pub fn at(w: Walk, p: g.Place, how: flow.How) !void {
        const n = w.names[@backingInt(p.local)];
        // A destination lies in memory, so no path through a pointer starts at one.
        if (n == none) return;
        const facts = &w.row[n / width];
        const bit = @as(Bits.MaskInt, 1) << @intCast(n % width);
        switch (how) {
            .write, .set => facts.held |= bit,
            .borrow => facts.lent |= bit,
            .move, .drop => if (p.path.len == 0) {
                facts.held &= ~bit;
            },
            .live, .dead => {
                facts.held &= ~bit;
                facts.lent &= ~bit;
            },
            // The result is there only on the way of a normal return: `Plan.follow` adds it.
            .result, .copy, .tag, .index => {},
        }
    }
};

const Plan = struct {
    a: A,
    b: *const g.Body,
    names: []u32,
    /// Elements of a row.
    n: usize,
    /// One row for each block: the state where it starts, and what its statements and terminator do to any state.
    before: []Facts,
    always: []Facts,
    keeps: []Facts,
    seen: Bits,
    queued: Bits,
    todo: std.ArrayList(u32),
    /// The state that leaves the block at hand, and its call's destination on the way at hand.
    after: []Facts,
    from: u32 = 0,

    fn row(p: *const Plan, all: []Facts, block: usize) []Facts {
        return all[block * p.n ..][0..p.n];
    }

    /// The block's effect on every state: what holds after it even if nothing did before, and all that can.
    fn summarize(p: *Plan) !void {
        for (p.b.blocks, 0..) |block, i| for ([_][]Facts{ p.row(p.always, i), p.row(p.keeps, i) }, [_]Facts{ .nothing, .everything }) |to, start| {
            @memset(to, start);
            const w: Walk = .{ .names = p.names, .row = to };
            for (p.b.statements[block.statements.start..][0..block.statements.len]) |st| try flow.visit(p.b, st, w);
            try flow.visit(p.b, block.terminator, w);
        };
    }

    fn follow(p: *Plan, to: g.Block) A.Error!void {
        const block = p.b.blocks[p.from];
        const i = @backingInt(to);
        const n = if (block.terminator == .call and block.terminator.call.target == to) p.names[@backingInt(block.terminator.call.dest.local)] else none;
        var changed = !p.seen.isSet(i);
        p.seen.set(i);
        for (p.row(p.before, i), p.after, 0..) |*old, new, k| {
            var facts = old.either(new);
            if (n != none and n / width == k) facts.held |= @as(Bits.MaskInt, 1) << @intCast(n % width);
            changed = changed or !std.meta.eql(facts, old.*);
            old.* = facts;
        }
        if (!changed or p.queued.isSet(i)) return;
        p.queued.set(i);
        p.todo.appendAssumeCapacity(i);
    }

    /// Facts are only ever added to a row, so this ends after at most one round for each fact.
    fn solve(p: *Plan) !void {
        p.seen.set(0);
        p.queued.set(0);
        p.todo.appendAssumeCapacity(0);
        while (p.todo.pop()) |i| {
            p.queued.unset(i);
            p.from = i;
            for (p.after, p.row(p.before, i), p.row(p.always, i), p.row(p.keeps, i)) |*to, in, gives, keeps| to.* = in.both(keeps).either(gives);
            try flow.successors(p.b.targets, p.b.blocks[i].terminator, p, follow);
        }
    }

    /// Whether the destination of the call that ends block `i` is new. Its operands were read by then.
    fn isNew(p: *Plan, i: usize) bool {
        const call = p.b.blocks[i].terminator.call;
        const local = call.dest.local;
        for (p.b.operands[call.args.start..][0..call.args.len]) |op| switch (op) {
            .copy, .move => |x| if (x.local == local) return false,
            .constant => {},
        };
        const n = p.names[@backingInt(local)];
        const in = p.row(p.before, i)[n / width];
        const out = in.both(p.row(p.keeps, i)[n / width]).either(p.row(p.always, i)[n / width]);
        return (out.held | out.lent) >> @intCast(n % width) & 1 == 0;
    }
};

/// Whether the call's result is in memory and its destination a whole local. A part of a local may be less aligned
/// than its type, and a place behind a pointer has others who reach it.
fn asks(ts: ty.Types, known: ?*const records.Table, b: *const g.Body, block: g.BlockInfo) !bool {
    if (block.terminator != .call) return false;
    const dest = block.terminator.call.dest;
    return dest.path.len == 0 and try values.inMemory(ts, known, b.locals[@backingInt(dest.local)].ty);
}

pub fn plan(a: A, ts: ty.Types, known: ?*const records.Table, b: *const g.Body) !Handover {
    var out: Handover = .{};
    const names = try a.alloc(u32, b.locals.len);
    defer a.free(names);
    @memset(names, none);
    var count: u32 = 0;
    for (b.blocks) |block| if (try asks(ts, known, b, block)) {
        const name = &names[@backingInt(block.terminator.call.dest.local)];
        if (name.* != none) continue;
        name.* = count;
        count += 1;
    };
    if (count == 0) return out;
    const n = std.math.divCeil(usize, count, width) catch unreachable;
    if (n > most / b.blocks.len) return out;

    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const s = arena.allocator();
    var p: Plan = .{
        .a = s,
        .b = b,
        .names = names,
        .n = n,
        .before = try s.alloc(Facts, n * b.blocks.len),
        .always = try s.alloc(Facts, n * b.blocks.len),
        .keeps = try s.alloc(Facts, n * b.blocks.len),
        .seen = try .initEmpty(s, b.blocks.len),
        .queued = try .initEmpty(s, b.blocks.len),
        .todo = try .initCapacity(s, b.blocks.len),
        .after = try s.alloc(Facts, n),
    };
    @memset(p.before, .nothing);
    // The caller made the arguments.
    for (names[1..][0..b.args]) |name| if (name != none) {
        p.before[name / width].held |= @as(Bits.MaskInt, 1) << @intCast(name % width);
    };
    try p.summarize();
    try p.solve();
    out.results = try .initEmpty(a, b.blocks.len);
    for (b.blocks, 0..) |block, i| if (try asks(ts, known, b, block) and p.isNew(i)) out.results.set(i);
    return out;
}
