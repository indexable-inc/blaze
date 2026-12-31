//! `if a < b && c < d` is two blocks, of which the second asks the second question. If asking it costs no more than the
//! branch before it, one block asks both, and one branch reads the answer. Under `.conditional_compare`, this targets
//! an ISA that compares under a condition so both questions become one sequence without a truth value in a register
//! (`Sequence`). Under `.collapsed_only`, it joins only pairs that an algebraic rule collapses into a single
//! comparison, leaving unrelated short-circuiting branches intact.
//!
//! It runs on a function that is about to be emitted. Everything before it learns from the branches as they were
//! written.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const Plan = @import("rewrite.zig");
const rules = @import("rules.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const heap = std.heap;
const mem = std.mem;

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

pub const Mode = enum {
    /// Join sequences of comparisons within budget for targets with conditional compares.
    conditional_compare,
    /// Join only pairs that algebraically collapse into a single comparison.
    collapsed_only,
};

/// `lowered` is a copy of `original` that may change. It is made here when there was none.
pub fn lower(scratch: A, original: *const F, lowered: *?F, mode: Mode) !void {
    if (!@import("../passes.zig").runs(.joined_branches)) return;
    const seen: *const F = if (lowered.*) |*f| f else original;
    var arena = heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    var work = try Work.init(arena.allocator(), seen, mode);
    if (!try work.join()) return;
    if (lowered.* == null) lowered.* = try original.clone(scratch);
    try work.write(scratch, &lowered.*.?);
}

/// For a function that is its own copy. False: it stays as it is.
pub fn run(a: A, f: *F, scratch: A, mode: Mode) !bool {
    var work = try Work.init(scratch, f, mode);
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
    mode: Mode,
    chains: []?Chain,
    /// The block that runs after this one, whatever its branch said.
    next: []Block,
    joins: std.ArrayList(Join) = .empty,
    /// Comparisons and joins of the function that say the opposite from now on.
    turned: std.ArrayList(Id) = .empty,
    uses: []const u32,
    /// The function as the rules see it, with what is turned. Made when two questions could be one.
    known: ?Known = null,

    const Known = struct {
        facts: rules.Facts,
        ops: []ssa.Op,
        lhs: []Id,
        rhs: []Id,

        fn of(a: A, f: *const F) !Known {
            var k: Known = .{
                .facts = try .of(a, f),
                .ops = try a.dupe(ssa.Op, f.insts.items(.op)),
                .lhs = try a.dupe(Id, f.insts.items(.lhs)),
                .rhs = try a.dupe(Id, f.insts.items(.rhs)),
            };
            k.facts.ops = k.ops;
            k.facts.lhs = k.lhs;
            k.facts.rhs = k.rhs;
            return k;
        }

        fn flip(k: *const Known, v: Id) void {
            k.ops[v] = opposed(k.ops[v]);
            if (swaps(k.ops[v])) mem.swap(Id, &k.lhs[v], &k.rhs[v]);
        }
    };

    fn init(a: A, f: *const F, mode: Mode) !Work {
        const uses = try a.alloc(u32, f.insts.len);
        @memset(uses, 0);
        for (0..uses.len) |i| {
            var inputs = f.operands(i);
            while (inputs.next()) |input| uses[input.value] += 1;
        }
        const n = f.blocks.items.len;
        const w: Work = .{
            .a = a,
            .f = f,
            .mode = mode,
            .uses = uses,
            .chains = try a.alloc(?Chain, n),
            .next = try a.alloc(Block, n),
        };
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
            for (0..w.chains.len) |b| {
                while (try w.step(@intCast(b))) {
                    again = true;
                    any = true;
                }
            }
        }
        return any;
    }

    /// Lets `b` take over one of the two blocks after it.
    fn step(w: *Work, b: Block) !bool {
        const c = w.chains[b] orelse return false;
        if (w.mode == .collapsed_only and c.asks >= w.f.insts.len) return false;
        for ([_]Block{ c.yes, c.no }, [_]Block{ c.no, c.yes }) |second, other| {
            if (second == b or second == 0 or w.f.predsOf(second).len != 1) continue;
            const s = w.chains[second] orelse continue;
            if ((s.yes == other) == (s.no == other)) continue;
            const op: ssa.Op = if (second == c.yes) .bit_and else .bit_or;
            // What goes to `other` has to be the same answer of both.
            const turn = (s.yes == other) == (op == .bit_and);
            var sequence = s.sequence;
            if (turn) mem.swap(Sequence.Place, &sequence.place[0], &sequence.place[1]);
            const all = Sequence.both(c.sequence, sequence, op) orelse continue;
            if (!sameInputs(w.f, other, c.last, s.last)) continue;
            const mate = w.partner(c.asks, op);
            var extra = s.extra orelse continue;
            const free = try w.saved(op, mate, s.asks, turn, w.f.blocks.items[second].inst_start);
            if (w.mode == .collapsed_only and free == null) continue;
            if (free) |constants| extra -= constants;
            if (extra > @import("choices.zig").limits.joined) continue;
            if (turn) try w.opposite(s.asks);
            // The two that are one question stand together.
            const asks = if (free != null and mate != c.asks) blk: {
                const before = w.joins.items[c.asks - w.f.insts.len].l;
                break :blk try w.both(op, before, try w.both(op, mate, s.asks));
            } else try w.both(op, c.asks, s.asks);
            const rest = if (s.yes == other) s.no else s.yes;
            w.next[c.last] = second;
            w.chains[second] = null;
            w.chains[b] = .{
                .asks = asks,
                .sequence = all,
                .yes = if (op == .bit_and) rest else other,
                .no = if (op == .bit_and) other else rest,
                .last = s.last,
                .extra = if (c.extra) |x| x + extra else null,
            };
            return true;
        }
        return false;
    }

    fn both(w: *Work, op: ssa.Op, l: Id, r: Id) !Id {
        try w.joins.append(w.a, .{ .op = op, .l = l, .r = r });
        return @intCast(w.f.insts.len + w.joins.items.len - 1);
    }

    /// The question that the next one of a chain can be one with: the last, if all are joined by `op`.
    fn partner(w: *const Work, asks: Id, op: ssa.Op) Id {
        if (asks < w.f.insts.len) return asks;
        const j = w.joins.items[asks - w.f.insts.len];
        return if (j.op == op) j.r else asks;
    }

    /// How many instructions for constants the second question needs no more, if a rule makes one of the two: a number
    /// that is too large for a comparison under a condition is none for a sum or a plain comparison. `turn`: the second
    /// one is asked for its opposite. `from`: where its block starts; only what stands in it was counted. Null: they
    /// stay two.
    fn saved(w: *Work, op: ssa.Op, l: Id, r: Id, turn: bool, from: Id) !?u32 {
        const f = w.f;
        if (l >= f.insts.len or r >= f.insts.len) return null;
        for ([_]Id{ l, r }) |v| if (!isComparison(f.insts.items(.op)[v])) return null;
        if (w.known == null) w.known = try .of(w.a, f);
        const known = &w.known.?.facts;
        if (turn) w.known.?.flip(r);
        defer if (turn) w.known.?.flip(r);
        const found = rules.apply(known, op, l, r) orelse return null;
        if (found != .op or found.op.third != null) return null;
        if (w.mode == .collapsed_only and !found.op.op.isCompare()) return null;
        for ([_]rules.Replacement.Operand{ found.op.l, found.op.r }) |side| {
            if (!short(known, side) or mentions(side, l) or mentions(side, r)) return null;
        }
        var constants: u32 = 0;
        for ([_]Id{ known.lhs[r], known.rhs[r] }) |v| {
            if (known.is_const.get(v) and known.values[v] > 31 and w.uses[v] == 1 and v > from and v < r) {
                constants += 1;
            }
        }
        return constants;
    }

    fn opposite(w: *Work, v: Id) !void {
        const f = w.f;
        const base = f.insts.len;
        if (v < base) {
            try w.turned.append(w.a, v);
            if (w.known) |known| known.flip(v);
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
            x.op = opposed(x.op);
            if (swaps(x.op)) mem.swap(Id, &x.lhs, &x.rhs);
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
            const asks = try w.emit(&p, f, c.asks);
            try p.stage(end, .insert);
            f.insts.set(end, .{ .op = .branch, .ty = .void, .lhs = asks, .rhs = c.yes, .aux = c.no });
        }
        _ = try p.commit(a, f);
        // Takes the lost edges out of the phis and makes each chain one block.
        _ = try cfg.simplify(a, f, w.a, null);
    }

    /// No pass comes after this one, so what the two questions are together is asked of the rules here.
    fn emit(w: *Work, p: *Plan, f: *F, v: Id) !Id {
        if (v < p.base) return v;
        const j = w.joins.items[v - p.base];
        const l = try w.emit(p, f, j.l);
        const r = try w.emit(p, f, j.r);
        if (try w.saved(j.op, l, r, false, NONE) != null) {
            const to = rules.apply(&w.known.?.facts, j.op, l, r).?.op;
            if (w.mode == .collapsed_only) std.debug.assert(to.op.isCompare());
            const left = try word(p, to.l);
            const right = try word(p, to.r);
            // Nobody else reads them.
            for ([_]Id{ l, r }) |old| f.insts.set(old, .{ .op = .nop, .ty = .void });
            return p.emit(.{ .op = to.op, .ty = .i1, .lhs = left, .rhs = right });
        }
        std.debug.assert(w.mode != .collapsed_only);
        return p.emit(.{ .op = j.op, .ty = .i1, .lhs = l, .rhs = r });
    }
};

fn opposed(op: ssa.Op) ssa.Op {
    return switch (op) {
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
}

/// Not less is less or equal the other way round.
fn swaps(op: ssa.Op) bool {
    return isComparison(op) and op != .cmp_eq and op != .cmp_ne;
}

/// Whether each number in it fits the field of a sum or of a comparison.
fn short(known: *const rules.Facts, operand: rules.Replacement.Operand) bool {
    return switch (operand) {
        .value => |id| !known.is_const.get(id) or known.values[id] < 4096,
        .constant => |c| c < 4096,
        .inner => |to| short(known, .of(to.l)) and short(known, .of(to.r)),
    };
}

fn mentions(operand: rules.Replacement.Operand, id: Id) bool {
    return switch (operand) {
        .value => |v| v == id,
        .constant => false,
        .inner => |to| mentions(.of(to.l), id) or mentions(.of(to.r), id),
    };
}

fn word(p: *Plan, operand: rules.Replacement.Operand) !Id {
    return switch (operand) {
        .value => |id| id,
        .constant => |c| p.emit(ssa.Inst.makeConst(.u64, c)),
        .inner => |to| p.emit(.{
            .op = to.op,
            .ty = if (to.op.isCompare()) .i1 else .u64,
            .lhs = try word(p, .of(to.l)),
            .rhs = try word(p, .of(to.r)),
        }),
    };
}

/// Whether it only computes: no trap, no memory, and no harm where nobody asked for it.
fn runsAnyway(op: ssa.Op) bool {
    return switch (op) {
        .const_u64,
        .copy,
        .select,
        .nop,
        .add,
        .sub,
        .mul,
        .umulh,
        .smulh,
        .adds_c,
        .subs_b,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        .reinterpret,
        => true,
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
    const sequence = describe(f, t.lhs, Private{
        .uses = uses,
        .from = info.inst_start,
        .to = info.inst_end - 1,
    }) orelse return null;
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
    return mem.countScalar(ssa.Op, f.insts.items(.op), .branch);
}

test "two questions with one way out are one branch, whichever answers lead there" {
    const t = std.testing;
    const compares = [_]ssa.Op{ .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule };
    const max = std.math.maxInt(u64);
    const sides = [_][2]u64{ .{ 7, 7 }, .{ 7, 8 }, .{ 8, 7 }, .{ max, 0 }, .{ 0, max }, .{ 1 << 63, 1 } };
    for (compares) |one| {
        for (compares) |two| {
            for (0..4) |way| {
                var arena = heap.ArenaAllocator.init(t.allocator);
                defer arena.deinit();
                const a = arena.allocator();
                const before = try example(a, .{ one, two }, way & 1 != 0, way & 2 != 0, .comparison);
                var after = try before.clone(a);
                try t.expect(try run(a, &after, a, .conditional_compare));
                try ssa.validateFunc(a, &after, null);
                try t.expectEqual(1, branches(&after));
                const m: ssa.Module = .{};
                for (sides) |l| {
                    for (sides) |r| {
                        const args = [_]ssa.Interp.Value{
                            .{ .word = l[0] }, .{ .word = l[1] }, .{ .word = r[0] }, .{ .word = r[1] },
                            .unknown,
                        };
                        var i = ssa.Interp.init(a, &m, .{});
                        var j = ssa.Interp.init(a, &m, .{});
                        try t.expectEqual(
                            try (try i.run(&before, &args)).bits(),
                            try (try j.run(&after, &args)).bits(),
                        );
                    }
                }
            }
        }
    }
}

test "the second question stays behind its branch if it does more than compare" {
    const t = std.testing;
    for (std.enums.values(Second)) |second| {
        for (0..4) |way| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var f = try example(a, .{ .cmp_ult, .cmp_lt }, way & 1 != 0, way & 2 != 0, second);
            try t.expectEqual(second == .comparison, try run(a, &f, a, .conditional_compare));
            try t.expectEqual(if (second == .comparison) @as(usize, 1) else 2, branches(&f));
        }
    }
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

test "two questions about one word are one about its distance from the first end" {
    const t = std.testing;
    // The questions in both orders, and each with the answer that goes on.
    for (0..8) |way| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "range", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const asks = try b.createBlock();
        const inside = try b.createBlock();
        const outside = try b.createBlock();
        for ([_]bool{
            way & 1 == 0,
            way & 1 != 0,
        }, [_]Block{ asks, inside }, [_]bool{ way & 2 != 0, way & 4 != 0 }) |low, next, turned| {
            const end = try b.constU64(if (low) 40 else 90);
            // `turned` asks whether it is outside.
            const l, const r = if (low != turned) .{ end, x } else .{ x, end };
            const says = try b.cmp(if (turned) .cmp_ult else .cmp_ule, l, r);
            if (turned) try b.branch(says, outside, next) else try b.branch(says, next, outside);
            b.switchToBlock(next);
        }
        try b.ret(try b.constU64(1));
        b.switchToBlock(outside);
        try b.ret(try b.constU64(0));
        const before = try b.finish();
        for ([_]Mode{ .conditional_compare, .collapsed_only }) |mode| {
            var after = try before.clone(a);
            try t.expect(try run(a, &after, a, mode));
            try ssa.validateFunc(a, &after, null);
            var compares: usize = 0;
            var joins: usize = 0;
            for (after.insts.items(.op)) |op| {
                compares += @intFromBool(isComparison(op));
                joins += @intFromBool(isJoin(op));
            }
            try t.expectEqual([3]usize{ 1, 0, 1 }, .{ compares, joins, branches(&after) });
            const m: ssa.Module = .{};
            for ([_]u64{ 0, 39, 40, 41, 89, 90, 91, 130, 1 << 63, std.math.maxInt(u64) }) |word_| {
                var i = ssa.Interp.init(a, &m, .{});
                try t.expectEqual(
                    @intFromBool(word_ >= 40 and word_ <= 90),
                    try (try i.run(&after, &.{.{ .word = word_ }})).bits(),
                );
            }
        }
    }
}

test "collapsed_only keeps unrelated branches short-circuiting and collapses adjacent range checks" {
    const t = std.testing;
    // Unrelated comparisons must stay two short-circuiting branches with no bit_and/bit_or join.
    for (0..4) |way| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var f = try example(a, .{ .cmp_eq, .cmp_ult }, way & 1 != 0, way & 2 != 0, .comparison);
        try t.expect(!try run(a, &f, a, .collapsed_only));
        try t.expectEqual(@as(usize, 2), branches(&f));
        for (f.insts.items(.op)) |op| try t.expect(!isJoin(op));
    }

    // Leading unrelated check + trailing range check: first stays a branch, trailing pair collapses.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "guard_then_range", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const tag = try b.param(0);
        const x = try b.param(1);
        const check_lo = try b.createBlock();
        const check_hi = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(92)), check_lo, no);
        b.switchToBlock(check_lo);
        try b.branch(try b.cmp(.cmp_ule, try b.constU64(40), x), check_hi, no);
        b.switchToBlock(check_hi);
        try b.branch(try b.cmp(.cmp_ule, x, try b.constU64(90)), yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.constU64(1));
        b.switchToBlock(no);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        try t.expect(try run(a, &f, a, .collapsed_only));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(usize, 2), branches(&f));
        for (f.insts.items(.op)) |op| try t.expect(!isJoin(op));
        const m: ssa.Module = .{};
        for ([_]u64{ 0, 92 }) |tag_v| {
            for ([_]u64{ 0, 39, 40, 90, 91 }) |x_v| {
                var i = ssa.Interp.init(a, &m, .{});
                try t.expectEqual(
                    @intFromBool(tag_v == 92 and x_v >= 40 and x_v <= 90),
                    try (try i.run(&f, &.{ .{ .word = tag_v }, .{ .word = x_v } })).bits(),
                );
            }
        }
    }

    // Three overlapping range bounds: first pair collapses, third stays its own branch with no join op.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "triple_range", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const c2 = try b.createBlock();
        const c3 = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ule, try b.constU64(10), x), c2, no);
        b.switchToBlock(c2);
        try b.branch(try b.cmp(.cmp_ule, x, try b.constU64(50)), c3, no);
        b.switchToBlock(c3);
        try b.branch(try b.cmp(.cmp_ule, try b.constU64(20), x), yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.constU64(1));
        b.switchToBlock(no);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        try t.expect(try run(a, &f, a, .collapsed_only));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(usize, 2), branches(&f));
        for (f.insts.items(.op)) |op| try t.expect(!isJoin(op));
        const m: ssa.Module = .{};
        for ([_]u64{ 0, 9, 10, 19, 20, 50, 51 }) |x_v| {
            var i = ssa.Interp.init(a, &m, .{});
            try t.expectEqual(
                @intFromBool(x_v >= 20 and x_v <= 50),
                try (try i.run(&f, &.{.{ .word = x_v }})).bits(),
            );
        }
    }

    // Reverse-numbered blocks where the successor range collapses first (blocks 1+2 before block 3):
    // block 3 (`x <= 80`) would pair with block 1 (`40 <= x`), but must not merge after block 1 already collapsed.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "reverse_order_range", &.{.u64}, .u64);
        const entry = try b.createBlock();
        const check_lo = try b.createBlock();
        const check_hi = try b.createBlock();
        const guard = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.jump(guard);
        b.switchToBlock(guard);
        try b.branch(try b.cmp(.cmp_ule, x, try b.constU64(80)), check_lo, no);
        b.switchToBlock(check_lo);
        try b.branch(try b.cmp(.cmp_ule, try b.constU64(40), x), check_hi, no);
        b.switchToBlock(check_hi);
        try b.branch(try b.cmp(.cmp_ule, x, try b.constU64(90)), yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.constU64(1));
        b.switchToBlock(no);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        try t.expect(try run(a, &f, a, .collapsed_only));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(usize, 2), branches(&f));
        for (f.insts.items(.op)) |op| try t.expect(!isJoin(op));
        const m: ssa.Module = .{};
        for ([_]u64{ 0, 39, 40, 80, 81, 90, 91 }) |x_v| {
            var i = ssa.Interp.init(a, &m, .{});
            try t.expectEqual(
                @intFromBool(x_v >= 40 and x_v <= 80),
                try (try i.run(&f, &.{.{ .word = x_v }})).bits(),
            );
        }
    }

    // Eligible range pair whose common exit has differing phi inputs must not collapse.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "phi_diff_range", &.{.u64}, .u64);
        const entry = try b.createBlock();
        const check_hi = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        try b.declareVar(0, .u64);
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(10));
        try b.branch(try b.cmp(.cmp_ule, try b.constU64(40), x), check_hi, no);
        b.switchToBlock(check_hi);
        try b.writeVar(0, check_hi, try b.constU64(20));
        try b.branch(try b.cmp(.cmp_ule, x, try b.constU64(90)), yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.constU64(1));
        b.switchToBlock(no);
        try b.ret(try b.readVar(0, no));
        var f = try b.finish();
        try t.expect(!try run(a, &f, a, .collapsed_only));
        try t.expectEqual(@as(usize, 2), branches(&f));
    }
}
