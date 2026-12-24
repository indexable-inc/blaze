//! Writes out a loop that takes a few turns, when their number is known. A rehearsal runs the loop on what is known of
//! its counters, a constant or a distance from a value, until a test that every turn makes says to leave. As many
//! copies of a turn then stand before the loop, each with the answers of its own turn, so nobody comes to the loop.
//!
//! Two digits, the fields of an array, the rounds of a hash: written as loops, they become straight code, and what one
//! turn stores the next one knows.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cost = @import("cost.zig");
const repair = @import("repair.zig");
const thread = @import("thread.zig");
const relocate = @import("inliner.zig").relocate;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

const Loop = struct {
    header: Block,
    /// The one edge into the loop starts here, and the one back.
    pre: Block,
    latch: Block,
    /// In an order in which each comes after the blocks that dominate it.
    blocks: []const Block,
    /// For each turn, what the branch at the end of each block says.
    turns: []const []const ?bool,
};

pub fn run(a: A, f: *F, scratch: A) !bool {
    if (f.blocks.items.len < 2 or f.insts.len > cost.flow_insts) return false;
    // A function without a phi of two ways has no counter.
    if (std.mem.findScalar(ssa.Op, f.insts.items(.op), .phi) == null) return false;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();
    const tree = try ssa.computeDominators(s, f);
    var budget = cost.shortLoopGrowth(f.insts.len);
    var found: std.ArrayList(Loop) = .empty;
    for (tree.rpo_order) |h| if (try match(s, f, &tree, h, &budget)) |loop| try found.append(s, loop);
    var copies: std.ArrayList(repair.Copy) = .empty;
    var scopes: u32 = 0;
    for (f.insts.items(.op), 0..) |op, i| {
        if (op == .copy and ssa.Borrow.decode(f.insts.get(i)) != null) scopes = @max(scopes, f.insts.items(.aux)[i]);
    }
    var changed = false;
    for (found.items) |loop| {
        // The loop before it may end here, and then its copies do as well.
        if (f.predsOf(loop.header).len != 2) continue;
        try write(a, f, s, loop, &copies, &scopes);
        changed = true;
    }
    if (!changed) return false;
    std.mem.sort(repair.Copy, copies.items, {}, struct {
        fn less(_: void, x: repair.Copy, y: repair.Copy) bool {
            return if (x.value != y.value) x.value < y.value else x.block < y.block;
        }
    }.less);
    try repair.run(a, f, copies.items, scratch);
    return true;
}

fn match(s: A, f: *const F, tree: *const ssa.DomInfo, h: Block, budget: *usize) !?Loop {
    const preds = f.predsOf(h);
    if (h == 0 or preds.len != 2) return null;
    const back = [2]bool{ tree.dominates(h, preds[0]), tree.dominates(h, preds[1]) };
    if (back[0] == back[1]) return null;
    const latch = preds[@intFromBool(back[1])];
    const pre = preds[@intFromBool(back[0])];
    if (tree.rpo_num[pre] == NONE) return null;
    if (double(f.terminator(pre)) or double(f.terminator(latch))) return null;

    var blocks: std.ArrayList(Block) = .empty;
    try blocks.append(s, h);
    if (latch != h) try blocks.append(s, latch);
    var next: usize = 1;
    while (next < blocks.items.len) : (next += 1) for (f.predsOf(blocks.items[next])) |b| {
        if (tree.rpo_num[b] == NONE or !tree.dominates(h, b)) return null;
        // An edge back to a block other than the header is a loop inside of this one.
        if (tree.dominates(blocks.items[next], b)) return null;
        if (std.mem.findScalar(Block, blocks.items, b) != null) continue;
        if (blocks.items.len == cost.short_loop_blocks) return null;
        try blocks.append(s, b);
    };
    std.mem.sort(Block, blocks.items, tree, struct {
        fn less(t: *const ssa.DomInfo, x: Block, y: Block) bool {
            return t.rpo_num[x] < t.rpo_num[y];
        }
    }.less);
    var size: usize = 0;
    for (blocks.items) |b| {
        const info = f.blocks.items[b];
        if (double(f.terminator(b))) return null;
        for (info.inst_start + 1..info.inst_end) |i| switch (f.insts.items(.op)[i]) {
            .phi, .const_u64, .copy, .nop, .jump => {},
            // One slot serves all turns, and an edge of the unwinder is no edge of a copy.
            .stack_alloc, .unwind, .caught, .argument_area, .param => return null,
            .call, .call_indirect, .syscall => size += cost.short_loop_call,
            else => size += 1,
        };
    }
    const most = @min(cost.short_loop_turns, @min(budget.*, cost.short_loop_insts) / @max(size, 1));
    const turns = try rehearse(s, f, tree, h, latch, blocks.items, most) orelse return null;
    budget.* -= turns.len * size;
    return .{ .header = h, .pre = pre, .latch = latch, .blocks = blocks.items, .turns = turns };
}

/// Two edges between the same blocks.
fn double(end: ssa.Inst) bool {
    return end.op == .branch and end.rhs == end.aux;
}

/// `from + also + by`, `from + by`, or the constant `by`. Two sums are the same in whichever order they were made.
const Known = struct {
    from: Id,
    /// The larger number of two.
    also: Id = NONE,
    by: u64,

    fn constant(c: u64) Known {
        return .{ .from = NONE, .by = c };
    }

    fn plus(x: Known, by: u64) Known {
        return .{ .from = x.from, .also = x.also, .by = x.by +% by };
    }

    fn sum(x: Known, y: Known) ?Known {
        if (y.from == NONE) return x.plus(y.by);
        if (x.from == NONE) return y.plus(x.by);
        if (x.also != NONE or y.also != NONE) return null;
        return .{ .from = @min(x.from, y.from), .also = @max(x.from, y.from), .by = x.by +% y.by };
    }

    fn near(x: Known, y: Known) bool {
        return x.from == y.from and x.also == y.also;
    }

    fn word(x: ?Known) ?u64 {
        const k = x orelse return null;
        return if (k.from == NONE) k.by else null;
    }
};

/// Null when the loop takes more than `most` turns, or nobody can tell.
fn rehearse(s: A, f: *const F, tree: *const ssa.DomInfo, h: Block, latch: Block, blocks: []const Block, most: usize) !?[]const []const ?bool {
    if (most == 0) return null;
    var known: std.AutoHashMapUnmanaged(Id, ?Known) = .empty;
    const head = f.blocks.items[h];
    var phis: std.ArrayList(struct { start: Id, again: Id, value: ?Known }) = .empty;
    var phi = head.inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        const args = f.phiArgsOf(phi);
        const again = @intFromBool(args[1].block == latch);
        try phis.append(s, .{ .start = args[1 - again].value, .again = args[again].value, .value = outside(f, args[1 - again].value) });
    }
    if (phis.items.len == 0) return null;
    var turns: std.ArrayList([]const ?bool) = .empty;
    while (turns.items.len < most) {
        for (phis.items, head.inst_start + 1..) |p, id| try known.put(s, @intCast(id), p.value);
        const says = try s.alloc(?bool, blocks.len);
        var leaves = false;
        for (blocks, says) |b, *said| {
            const info = f.blocks.items[b];
            for (info.inst_start + 1..info.inst_end - 1) |i| {
                if (b == h and f.insts.items(.op)[i] == .phi) continue;
                try known.put(s, @intCast(i), value(f, &known, @intCast(i)));
            }
            const end = f.terminator(b);
            said.* = null;
            if (end.op != .branch) continue;
            const c = Known.word(of(f, &known, end.lhs)) orelse continue;
            said.* = c != 0;
            const to = if (c != 0) end.rhs else end.aux;
            if (std.mem.findScalar(Block, blocks, to) == null and tree.dominates(b, latch)) leaves = true;
        }
        try turns.append(s, says);
        if (leaves) return turns.items;
        // All of them step at once.
        for (phis.items) |*p| p.value = of(f, &known, p.again);
        // Without a counter that moves, the next turn tells no more than this one.
        const moves = for (phis.items) |p| {
            if (p.value != null) break true;
        } else false;
        if (!moves) return null;
    }
    return null;
}

/// What an operand in the loop is in this turn.
fn of(f: *const F, known: *const std.AutoHashMapUnmanaged(Id, ?Known), id: Id) ?Known {
    return if (known.get(id)) |k| k else outside(f, id);
}

/// A sum of two values gives those two, a number added to either or to both counted apart. The two themselves are not
/// taken apart further, so the same sum gives the same pair wherever it is asked for.
fn outside(f: *const F, id: Id) Known {
    const all = peeled(f, id);
    if (all.from == NONE) return all;
    const x = f.insts.get(all.from);
    if (x.op != .add) return all;
    return (peeled(f, x.lhs).sum(peeled(f, x.rhs)) orelse return all).plus(all.by);
}

/// Without the numbers that are added to it.
fn peeled(f: *const F, id: Id) Known {
    var k: Known = .{ .from = id, .by = 0 };
    // Chains of these are folded, so few are left in one.
    for (0..8) |_| {
        const x = f.insts.get(k.from);
        switch (x.op) {
            .const_u64 => return .constant(x.constVal() +% k.by),
            .copy => k.from = x.lhs,
            .add, .sub, .gep => {
                const c = f.insts.get(x.rhs);
                if (c.op != .const_u64) return k;
                k = .{ .from = x.lhs, .by = k.by +% switch (x.op) {
                    .add => c.constVal(),
                    .sub => -%c.constVal(),
                    else => c.constVal() *% x.aux,
                } };
            },
            else => return k,
        }
    }
    return k;
}

fn value(f: *const F, known: *const std.AutoHashMapUnmanaged(Id, ?Known), id: Id) ?Known {
    const x = f.insts.get(id);
    if (x.op == .const_u64) return .constant(x.constVal());
    if (x.op == .copy) return of(f, known, x.lhs);
    if (x.op == .select) {
        const c = Known.word(of(f, known, x.lhs)) orelse return null;
        return of(f, known, if (c != 0) x.rhs else x.aux);
    }
    if (x.op == .gep) {
        const base = of(f, known, x.lhs) orelse return null;
        return base.plus((Known.word(of(f, known, x.rhs)) orelse return null) *% x.aux);
    }
    if (!x.op.isBinary()) return null;
    const l = of(f, known, x.lhs) orelse return null;
    const r = of(f, known, x.rhs) orelse return null;
    if (l.from == NONE and r.from == NONE) {
        return .constant(ssa.meaning.typed(x.op, f.insts.items(.ty)[x.lhs], l.by, r.by) orelse return null);
    }
    return switch (x.op) {
        .add => l.sum(r),
        .sub => if (r.from == NONE) l.plus(-%r.by) else if (l.near(r)) .constant(l.by -% r.by) else null,
        .cmp_eq => if (l.near(r)) .constant(@intFromBool(l.by == r.by)) else null,
        .cmp_ne => if (l.near(r)) .constant(@intFromBool(l.by != r.by)) else null,
        else => null,
    };
}

fn write(a: A, f: *F, s: A, loop: Loop, copies: *std.ArrayList(repair.Copy), scopes: *u32) !void {
    const map = try s.alloc(Id, f.insts.len);
    for (map, 0..) |*id, i| id.* = @intCast(i);
    const to = try s.alloc(Block, f.blocks.items.len);
    const head = f.blocks.items[loop.header];
    const first: Block = @intCast(f.blocks.items.len);
    var before = loop.pre;
    for (loop.turns, 0..) |says, turn| {
        // Two borrows of one scope are apart, and those of two turns need not be. So each turn has scopes of its own.
        const outer = scopes.*;
        for (to, 0..) |*b, i| b.* = @intCast(i);
        const base: Block = @intCast(f.blocks.items.len);
        for (loop.blocks, base..) |b, new| to[b] = @intCast(new);
        const starts = try s.alloc(Id, head.inst_end - head.inst_start);
        var phis: usize = 0;
        while (f.insts.items(.op)[head.inst_start + 1 + phis] == .phi) : (phis += 1) {
            const back = turn != 0;
            for (f.phiArgsOf(head.inst_start + 1 + phis)) |arg| {
                if ((arg.block == loop.latch) == back) starts[phis] = map[arg.value];
            }
        }
        // Where each value of this turn will be, before any of them is there.
        var id: Id = @intCast(f.insts.len);
        for (loop.blocks, says) |b, said| {
            const info = f.blocks.items[b];
            for (info.inst_start..info.inst_end - 1) |i| {
                map[i] = id;
                id += 1;
            }
            id += 1 + @as(Id, @intFromBool(said != null));
        }
        for (loop.blocks, says) |b, said| {
            const info = f.blocks.items[b];
            const new = to[b];
            const start: u32 = @intCast(f.insts.len);
            for (info.inst_start..info.inst_end - 1) |i| {
                var x = f.insts.get(i);
                if (b == loop.header and x.op == .phi) {
                    x.lhs = @intCast(f.phi_incomings.items.len);
                    x.rhs = 1;
                    x.aux = new;
                    try f.phi_incomings.append(a, .{ .block = before, .value = starts[i - info.inst_start - 1] });
                } else {
                    try relocated(a, f, i, &x, map, to);
                    if (x.op == .copy and ssa.Borrow.decode(x) != null) {
                        x.aux +|= outer;
                        scopes.* = @max(scopes.*, x.aux);
                        if (x.aux == NONE) x.rhs = NONE;
                    }
                }
                std.debug.assert(map[i] == f.insts.len);
                try f.insts.append(a, x);
                if (x.op != .block) try copies.append(s, .{ .value = @intCast(i), .block = new, .copy = map[i] });
            }
            var end = f.terminator(b);
            const old = end;
            const asked: Id = @intCast(f.insts.len);
            if (said) |c| try f.insts.append(a, .makeConst(.u64, @intFromBool(c)));
            try relocated(a, f, info.inst_end - 1, &end, map, to);
            if (said != null) end.lhs = asked;
            // The way back goes on to the next turn, and from the last one to the loop.
            if (b == loop.latch) for (end.targets()) |target| if (target) |t| {
                if (t.* != to[loop.header]) continue;
                t.* = if (turn + 1 == loop.turns.len) loop.header else base + @as(Block, @intCast(loop.blocks.len));
            };
            try f.insts.append(a, end);
            const preds: u32 = @intCast(f.block_preds.items.len);
            if (b == loop.header) try f.block_preds.append(a, before) else for (0..info.preds_len) |i| {
                try f.block_preds.append(a, to[f.predsOf(b)[i]]);
            }
            try f.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(f.insts.len), .preds_start = preds, .preds_len = @intCast(f.block_preds.items.len - preds) });
            for (old.edges()) |out| {
                if (out != NONE and std.mem.findScalar(Block, loop.blocks, out) == null) try thread.arrive(a, f, out, b, new, map, 0);
            }
        }
        before = to[loop.latch];
    }
    thread.retarget(f, loop.pre, loop.header, first);
    // Into the loop as from the last turn.
    const preds = f.block_preds.items[head.preds_start..][0..head.preds_len];
    preds[std.mem.findScalar(Block, preds, loop.pre).?] = before;
    var phi = head.inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        const args = f.phi_incomings.items[f.insts.items(.lhs)[phi]..][0..2];
        const again = @intFromBool(args[1].block == loop.latch);
        args[1 - again] = .{ .block = before, .value = map[args[again].value] };
    }
}

fn relocated(a: A, f: *F, i: usize, x: *ssa.Inst, map: []const Id, to: []const Block) !void {
    // The tables that both sides are in may move while they grow.
    try f.phi_incomings.ensureUnusedCapacity(a, if (x.op == .phi) x.rhs else 0);
    try f.call_args.ensureUnusedCapacity(a, switch (x.op.operands()) {
        .arguments, .indirect => x.rhs,
        else => 0,
    });
    try relocate(a, f, f, i, x, map, .{ .starts = to, .ends = to });
}

test "digits that a loop writes from the last to the first need no loop" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "digits", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const start = try b.param(0);
    try b.writeVar(0, entry, try b.gep(start, try b.constU64(3), 1));
    try b.writeVar(1, entry, try b.param(1));
    try b.jump(header);
    b.switchToBlock(header);
    const end = try b.readVar(0, header);
    try b.branch(try b.cmp(.cmp_eq, end, start), exit, body);
    b.switchToBlock(body);
    const place = try b.gep(end, try b.constU64(std.math.maxInt(u64)), 1);
    const n = try b.readVar(1, body);
    try b.store8(place, try b.add(try b.urem(n, try b.constU64(10)), try b.constU64('0')), 0);
    try b.writeVar(0, body, place);
    try b.writeVar(1, body, try b.udiv(n, try b.constU64(10)));
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(try b.readVar(1, exit));
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(try run(a, &f, a));
    try ssa.validateFunc(a, &f, null);
    _ = try @import("cfg.zig").simplify(a, &f, a, null);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try t.expectEqual(1, f.blocks.items.len);
    try t.expectEqual(3, std.mem.countScalar(ssa.Op, ops, .store8));
    try t.expectEqual(null, std.mem.findScalar(ssa.Op, ops, .phi));
}

test "the ends of a loop are as far apart as the numbers in their sums, however those are written" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |far| {
        var b = try ssa.SsaBuilder.init(a, "sums", &.{ .u64, .u64, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x, const y = .{ try b.param(0), try b.param(1) };
        // y + (x + 8), and (x + y) + 11 or another sum.
        try b.writeVar(0, entry, try b.add(y, try b.add(x, try b.constU64(8))));
        const end = try b.add(try b.add(x, if (far) try b.param(2) else y), try b.constU64(11));
        try b.jump(header);
        b.switchToBlock(header);
        const place = try b.readVar(0, header);
        try b.store8(try b.reinterpret(place, .ptr), x, 0);
        const next = try b.add(place, try b.constU64(1));
        try b.writeVar(0, header, next);
        try b.branch(try b.cmp(.cmp_eq, next, end), exit, header);
        b.switchToBlock(exit);
        try b.ret(ssa.NONE);
        var f = try b.finish();
        defer f.deinit(a);
        try t.expectEqual(!far, try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        _ = try @import("cfg.zig").simplify(a, &f, a, null);
        try t.expectEqual(@as(usize, if (far) 1 else 3), std.mem.countScalar(ssa.Op, f.insts.items(.op), .store8));
    }
}

test "a loop whose length only the caller knows stays" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "sum", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(header);
    b.switchToBlock(header);
    const next = try b.add(try b.readVar(0, header), try b.constU64(1));
    try b.writeVar(0, header, next);
    try b.branch(try b.cmp(.cmp_ult, next, try b.param(0)), header, exit);
    b.switchToBlock(exit);
    try b.ret(next);
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(!try run(a, &f, a));
}

test "the borrows of one turn say nothing of those of another" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "pairs", &.{.ptr}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const words = try b.param(0);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(body);
    b.switchToBlock(body);
    const i = try b.readVar(0, body);
    const here = try b.gep(words, i, 8);
    // Each word goes into the next one, so the target of a turn is the source of the turn after it.
    const sides = [2]Id{ try b.know(here, .{ .nonzero = true }), try b.know(try b.gep(here, try b.constU64(1), 8), .{ .nonzero = true }) };
    for (sides, 0..) |side, input| {
        b.insts.items(.rhs)[side] = @bitCast(ssa.Borrow{ .input = @intCast(input), .exclusive = true });
        b.insts.items(.aux)[side] = 1;
    }
    try b.store64(sides[1], try b.load64(sides[0], 0), 0);
    const next = try b.add(i, try b.constU64(1));
    try b.writeVar(0, body, next);
    try b.branch(try b.cmp(.cmp_ult, next, try b.constU64(3)), body, exit);
    b.switchToBlock(exit);
    try b.ret(null);
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(try run(a, &f, a));
    try ssa.validateFunc(a, &f, null);
    _ = try @import("cfg.zig").simplify(a, &f, a, null);
    var named: std.ArrayList(Id) = .empty;
    defer named.deinit(a);
    for (0..f.insts.len) |k| if (f.insts.items(.op)[k] == .copy and f.borrow(@intCast(k)) != null) try named.append(a, @intCast(k));
    try t.expectEqual(6, named.items.len);
    for (named.items, 0..) |x, n| for (named.items[n + 1 ..], n + 1..) |y, m| {
        try t.expectEqual(n / 2 == m / 2, f.separate(x, y));
    };
}
