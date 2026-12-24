//! `if a < b && c < d` is two blocks, of which the second asks the second question. If asking it costs no more than the
//! branch before it, one block asks both, and one branch reads the answer. This is for a target that compares under a
//! condition, so that both questions are one sequence without a truth value in a register (`Sequence`).
//!
//! It runs on a function that is about to be emitted. Everything before it learns from the branches as they were written.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

/// Whether a tree of "and" and "or" over integer comparisons can be one compare and then conditional compares, each of
/// which asks only if all before it said yes. "Any of these" is the opposite of "all of the opposites", and nothing can
/// stand before an opposite.
pub const Sequence = struct {
    /// How many comparisons.
    len: u8,
    /// Where the tree can stand, and where its opposite can.
    place: [2]Place,

    pub const Place = enum { anywhere, first, nowhere };

    /// The most comparisons in one. Each waits for the one before it, so a longer one takes longer than comparisons
    /// beside each other.
    pub const most = 4;

    pub const one: Sequence = .{ .len = 1, .place = .{ .anywhere, .anywhere } };

    /// Null: no sequence says it.
    pub fn both(l: Sequence, r: Sequence, op: ssa.Op) ?Sequence {
        if (l.len + r.len > most) return null;
        // "or" is "and" of the opposites.
        const not = @intFromBool(op == .bit_or);
        const x = l.place[not];
        const y = r.place[not];
        if (x == .nowhere or y == .nowhere or (x == .first and y == .first)) return null;
        var place: [2]Place = undefined;
        place[not] = if (x == .first or y == .first) .first else .anywhere;
        place[1 - not] = .first;
        return .{ .len = l.len + r.len, .place = place };
    }
};

pub fn isComparison(op: ssa.Op) bool {
    return switch (op) {
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        else => false,
    };
}

pub fn isJoin(op: ssa.Op) bool {
    return op == .bit_and or op == .bit_or;
}

/// The sequence of the tree at `v`. Null: it is none, or `inside` does not have all of it.
pub fn describe(f: *const F, v: Id, inside: anytype) ?Sequence {
    return describeTo(f, v, inside, Sequence.most);
}

fn describeTo(f: *const F, v: Id, inside: anytype, depth: u8) ?Sequence {
    const op = f.insts.items(.op)[v];
    if (depth == 0 or !inside.has(v)) return null;
    if (isComparison(op)) return .one;
    if (!isJoin(op)) return null;
    const l = describeTo(f, f.insts.items(.lhs)[v], inside, depth - 1) orelse return null;
    const r = describeTo(f, f.insts.items(.rhs)[v], inside, depth - 1) orelse return null;
    return Sequence.both(l, r, op);
}

/// `lowered` is a copy of `original` that may change. It is made here when there was none.
pub fn lower(scratch: A, original: *const F, lowered: *?F) !void {
    if (!@import("../passes.zig").runs(.joined_branches)) return;
    const seen: *const F = if (lowered.*) |*f| f else original;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    var work = try Work.init(arena.allocator(), seen);
    if (!try work.join()) return;
    if (lowered.* == null) lowered.* = try original.clone(scratch);
    try work.write(scratch, &lowered.*.?);
}

/// For a function that is its own copy. False: it stays as it is.
pub fn run(a: A, f: *F, scratch: A) !bool {
    var work = try Work.init(scratch, f);
    if (!try work.join()) return false;
    try work.write(a, f);
    return true;
}

/// A block that ends with a branch on a sequence, and with the blocks that it took over.
const Chain = struct {
    /// The condition, in the function or in `Work.joins`.
    asks: Id,
    sequence: Sequence,
    yes: Block,
    no: Block,
    /// The block from which these two edges go.
    last: Block,
    /// How much it computes besides the comparisons, if all of it may run although nobody asked for it.
    extra: ?u32,
};

const Join = struct { op: ssa.Op, l: Id, r: Id };

const Work = struct {
    a: A,
    f: *const F,
    chains: []?Chain,
    /// The block that runs after this one, whatever its branch said.
    next: []Block,
    joins: std.ArrayList(Join) = .empty,
    /// Comparisons and joins of the function that say the opposite from now on.
    turned: std.ArrayList(Id) = .empty,

    fn init(a: A, f: *const F) !Work {
        const uses = try a.alloc(u32, f.insts.len);
        @memset(uses, 0);
        for (0..uses.len) |i| {
            var inputs = f.operands(i);
            while (inputs.next()) |input| uses[input.value] += 1;
        }
        const n = f.blocks.items.len;
        const w: Work = .{ .a = a, .f = f, .chains = try a.alloc(?Chain, n), .next = try a.alloc(Block, n) };
        @memset(w.next, NONE);
        for (w.chains, 0..) |*c, b| c.* = alone(f, uses, @intCast(b));
        return w;
    }

    fn join(w: *Work) !bool {
        var any = false;
        var again = true;
        // Every step takes a block away.
        while (again) {
            again = false;
            for (0..w.chains.len) |b| while (try w.step(@intCast(b))) {
                again = true;
                any = true;
            };
        }
        return any;
    }

    /// Lets `b` take over one of the two blocks after it.
    fn step(w: *Work, b: Block) !bool {
        const c = w.chains[b] orelse return false;
        for ([_]Block{ c.yes, c.no }, [_]Block{ c.no, c.yes }) |second, other| {
            if (second == b or second == 0 or w.f.predsOf(second).len != 1) continue;
            const s = w.chains[second] orelse continue;
            if ((s.yes == other) == (s.no == other) or (s.extra orelse continue) > @import("choices.zig").limits.joined) continue;
            const op: ssa.Op = if (second == c.yes) .bit_and else .bit_or;
            // What goes to `other` has to be the same answer of both.
            const turn = (s.yes == other) == (op == .bit_and);
            var sequence = s.sequence;
            if (turn) std.mem.swap(Sequence.Place, &sequence.place[0], &sequence.place[1]);
            const both = Sequence.both(c.sequence, sequence, op) orelse continue;
            if (!sameInputs(w.f, other, c.last, s.last)) continue;
            if (turn) try w.opposite(s.asks);
            const asks: Id = @intCast(w.f.insts.len + w.joins.items.len);
            try w.joins.append(w.a, .{ .op = op, .l = c.asks, .r = s.asks });
            const rest = if (s.yes == other) s.no else s.yes;
            w.next[c.last] = second;
            w.chains[second] = null;
            w.chains[b] = .{
                .asks = asks,
                .sequence = both,
                .yes = if (op == .bit_and) rest else other,
                .no = if (op == .bit_and) other else rest,
                .last = s.last,
                .extra = if (c.extra) |x| x + s.extra.? else null,
            };
            return true;
        }
        return false;
    }

    fn opposite(w: *Work, v: Id) !void {
        const f = w.f;
        const base = f.insts.len;
        if (v < base) {
            try w.turned.append(w.a, v);
            if (!isJoin(f.insts.items(.op)[v])) return;
            try w.opposite(f.insts.items(.lhs)[v]);
            return w.opposite(f.insts.items(.rhs)[v]);
        }
        const j = &w.joins.items[v - base];
        j.op = if (j.op == .bit_and) .bit_or else .bit_and;
        const sides = j.*;
        try w.opposite(sides.l);
        try w.opposite(sides.r);
    }

    /// `f` is what was looked at, or a copy.
    fn write(w: *Work, a: A, f: *F) !void {
        for (w.turned.items) |v| {
            var x = f.insts.get(v);
            x.op = switch (x.op) {
                .bit_and => .bit_or,
                .bit_or => .bit_and,
                .cmp_eq => .cmp_ne,
                .cmp_ne => .cmp_eq,
                .cmp_lt => .cmp_le,
                .cmp_le => .cmp_lt,
                .cmp_ult => .cmp_ule,
                .cmp_ule => .cmp_ult,
                else => unreachable,
            };
            // Not less is less or equal the other way round.
            if (x.op != .cmp_eq and x.op != .cmp_ne and isComparison(x.op)) std.mem.swap(Id, &x.lhs, &x.rhs);
            f.insts.set(v, x);
        }
        var p: Plan = .{ .a = w.a, .base = f.insts.len };
        for (w.chains, 0..) |chain, head| {
            const c = chain orelse continue;
            if (c.last == head) continue;
            var b: Block = @intCast(head);
            while (b != c.last) : (b = w.next[b]) {
                const info = f.blocks.items[w.next[b]];
                for (info.inst_start + 1..info.inst_end - 1) |i| ssa.unsay(f, @intCast(i));
                f.insts.set(f.blocks.items[b].inst_end - 1, .{ .op = .jump, .ty = .void, .aux = w.next[b] });
            }
            const end = f.blocks.items[c.last].inst_end - 1;
            const asks = try w.emit(&p, c.asks);
            try p.stage(end, .insert);
            f.insts.set(end, .{ .op = .branch, .ty = .void, .lhs = asks, .rhs = c.yes, .aux = c.no });
        }
        _ = try p.commit(a, f);
        // Takes the lost edges out of the phis and makes each chain one block.
        _ = try cfg.simplify(a, f, w.a, null);
    }

    fn emit(w: *Work, p: *Plan, v: Id) !Id {
        if (v < p.base) return v;
        const j = w.joins.items[v - p.base];
        const l = try w.emit(p, j.l);
        const r = try w.emit(p, j.r);
        return p.emit(.{ .op = j.op, .ty = .i1, .lhs = l, .rhs = r });
    }
};

/// Whether it only computes: no trap, no memory, and no harm where nobody asked for it.
fn runsAnyway(op: ssa.Op) bool {
    return switch (op) {
        .const_u64, .copy, .select, .nop, .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .reinterpret => true,
        else => false,
    };
}

/// The values of one block that nothing but one other value or the branch reads.
const Private = struct {
    uses: []const u32,
    from: Id,
    to: Id,

    pub fn has(p: Private, v: Id) bool {
        return v > p.from and v < p.to and p.uses[v] == 1;
    }
};

fn alone(f: *const F, uses: []const u32, b: Block) ?Chain {
    const info = f.blocks.items[b];
    const t = f.terminator(b);
    if (t.op != .branch or t.rhs == t.aux) return null;
    const sequence = describe(f, t.lhs, Private{ .uses = uses, .from = info.inst_start, .to = info.inst_end - 1 }) orelse return null;
    var extra: ?u32 = 0;
    for (info.inst_start + 1..info.inst_end - 1) |i| {
        const op = f.insts.items(.op)[i];
        if (!runsAnyway(op)) {
            extra = null;
            break;
        }
        extra.? += switch (op) {
            .copy, .nop => 0,
            // One that a comparison under a condition has no field for takes an instruction.
            .const_u64 => @intFromBool(f.constValueAt(@intCast(i)) > 31),
            else => 1,
        };
    }
    if (extra) |*x| x.* -= 2 * sequence.len - 1;
    return .{ .asks = t.lhs, .sequence = sequence, .yes = t.rhs, .no = t.aux, .last = b, .extra = extra };
}

/// Whether `to` gets the same values on both edges.
fn sameInputs(f: *const F, to: Block, one: Block, two: Block) bool {
    var i = f.blocks.items[to].inst_start + 1;
    while (f.insts.items(.op)[i] == .phi) : (i += 1) {
        var found: [2]Id = @splat(NONE);
        for (f.phiArgsOf(i)) |inc| {
            if (inc.block == one) found[0] = inc.value;
            if (inc.block == two) found[1] = inc.value;
        }
        if (found[0] != found[1]) return false;
    }
    return true;
}

const Second = enum { comparison, sum, load, other_input, shared };

/// `first` goes to the second question with the answer `through`, and there the answer `common` goes where the other
/// answer of `first` goes.
fn example(a: A, ops: [2]ssa.Op, through: bool, common: bool, second: Second) !F {
    var b = try ssa.SsaBuilder.init(a, "two", &.{ .u64, .u64, .u64, .u64, .ptr }, .u64);
    const start = try b.createBlock();
    b.switchToBlock(start);
    const p = [4]Id{ try b.param(0), try b.param(1), try b.param(2), try b.param(3) };
    const ptr = try b.param(4);
    const asks = try b.createBlock();
    const alike = try b.createBlock();
    const own = try b.createBlock();
    try b.declareVar(0, .u64);
    try b.writeVar(0, start, p[0]);
    const x = try b.cmp(ops[0], p[0], p[1]);
    if (through) try b.branch(x, asks, alike) else try b.branch(x, alike, asks);
    b.switchToBlock(asks);
    if (second == .other_input) try b.writeVar(0, asks, p[3]);
    const l = switch (second) {
        .sum => try b.add(p[2], p[1]),
        .load => try b.load64(ptr, 0),
        else => p[2],
    };
    const y = try b.cmp(ops[1], l, p[3]);
    if (common) try b.branch(y, alike, own) else try b.branch(y, own, alike);
    b.switchToBlock(own);
    if (second == .shared) try b.ret(try b.reinterpret(y, .u64)) else try b.ret(try b.constU64(7));
    b.switchToBlock(alike);
    try b.ret(try b.add(try b.readVar(0, alike), try b.constU64(100)));
    return b.finish();
}

fn branches(f: *const F) usize {
    return std.mem.countScalar(ssa.Op, f.insts.items(.op), .branch);
}

test "two questions with one way out are one branch, whichever answers lead there" {
    const t = std.testing;
    const compares = [_]ssa.Op{ .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule };
    const max = std.math.maxInt(u64);
    const sides = [_][2]u64{ .{ 7, 7 }, .{ 7, 8 }, .{ 8, 7 }, .{ max, 0 }, .{ 0, max }, .{ 1 << 63, 1 } };
    for (compares) |one| for (compares) |two| for (0..4) |way| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const before = try example(a, .{ one, two }, way & 1 != 0, way & 2 != 0, .comparison);
        var after = try before.clone(a);
        try t.expect(try run(a, &after, a));
        try ssa.validateFunc(a, &after, null);
        try t.expectEqual(1, branches(&after));
        const m: ssa.Module = .{};
        for (sides) |l| for (sides) |r| {
            const args = [_]ssa.Interp.Value{ .{ .word = l[0] }, .{ .word = l[1] }, .{ .word = r[0] }, .{ .word = r[1] }, .unknown };
            var i = ssa.Interp.init(a, &m, .{});
            var j = ssa.Interp.init(a, &m, .{});
            try t.expectEqual(try (try i.run(&before, &args)).bits(), try (try j.run(&after, &args)).bits());
        };
    };
}

test "the second question stays behind its branch if it does more than compare" {
    const t = std.testing;
    for (std.enums.values(Second)) |second| for (0..4) |way| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var f = try example(a, .{ .cmp_ult, .cmp_lt }, way & 1 != 0, way & 2 != 0, second);
        try t.expectEqual(second == .comparison, try run(a, &f, a));
        try t.expectEqual(if (second == .comparison) @as(usize, 1) else 2, branches(&f));
    };
}

test "a sequence has at most one part that can only be first, and four comparisons" {
    const t = std.testing;
    const all = Sequence.both(.one, .one, .bit_and).?;
    const some = Sequence.both(.one, .one, .bit_or).?;
    try t.expectEqual(.anywhere, all.place[0]);
    try t.expectEqual(.first, some.place[0]);
    try t.expectEqual(null, Sequence.both(some, some, .bit_and));
    try t.expectEqual(null, Sequence.both(all, all, .bit_or));
    try t.expectEqual(4, Sequence.both(some, all, .bit_and).?.len);
    try t.expectEqual(null, Sequence.both(Sequence.both(all, all, .bit_and).?, .one, .bit_and));
}
