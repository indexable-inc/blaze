//! What a loop's counter and its sums can be, by induction over the turns of the loop.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const facts = @import("facts.zig");
const Range = facts.Range;
const F = ssa.Function;
const Op = ssa.Op;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const full = std.math.maxInt(u64);

/// A loop that adds one to a counter on every way back, and goes on only while the counter is below a bound.
const Counted = struct {
    phi: Id,
    /// The counter, or its low bits when the source counts in a narrower type.
    tested: Id,
    mask: u64,
    from: Id,
    bound: Id,
    inclusive: bool,
    outside: Block,
    /// The test is for the next turn, at the end of this one.
    ahead: bool = false,
};

/// Before the walk reads the phis of block `h`. Every value from outside of the loop has its range by then.
pub fn prove(s: *facts.Store, h: Block) !void {
    const l = find(s, h) orelse return;
    const because: facts.Because = .{ .induction = h };
    const from = s.of(l.from);
    const limit = s.estimate(l.bound, 3).umax;
    // The counter is below its bound when one is added, so it does not wrap, and it only grows.
    if (l.inclusive and limit == full) return;
    // A counter above its mask would start again from its low bits.
    if (l.tested != l.phi and (limit > l.mask or from.umax > l.mask)) return;
    try s.settle(l.phi, .{ .umin = from.umin }, because);
    try s.precede(l.from, l.phi, 0, because);
    if (from.umax > limit) return;
    const past = if (l.ahead) @max(from.umax, limit -| 1) else limit +| @intFromBool(l.inclusive);
    const gap: i128 = if (l.ahead) -1 else @intFromBool(l.inclusive);
    const fixed = l.bound < s.home.len and !s.tree.dominates(h, s.home[l.bound]);
    if (fixed and s.bounded(l.from, l.bound, gap)) try s.precede(l.phi, l.bound, gap, because);
    try s.settle(l.phi, .{ .umin = from.umin, .umax = past }, because);
    const turns = @as(u128, past - from.umin);
    const b = s.f.blocks.items[h];
    const ops = s.f.insts.items(.op);
    var phi = b.inst_start + 1;
    while (ops[phi] == .phi) : (phi += 1) {
        if (phi != l.phi) try sum(s, l, phi, turns, because);
    }
}

/// What one turn does to a value: it adds something to it, or starts again from something else and adds to that.
const Turn = struct {
    again: ?Range = null,
    /// The most that is added, over words without a sign.
    up: u128 = 0,
    /// The least and the most that is added, over words with a sign.
    low: i128 = 0,
    high: i128 = 0,

    fn either(a: Turn, b: Turn) Turn {
        const again = if (a.again) |x| if (b.again) |y| x.join(y) else x else b.again;
        return .{ .again = again, .up = @max(a.up, b.up), .low = @min(a.low, b.low), .high = @max(a.high, b.high) };
    }

    fn plus(a: Turn, r: Range) Turn {
        return .{ .again = a.again, .up = a.up + r.umax, .low = a.low + r.smin, .high = a.high + r.smax };
    }
};

/// A value that each turn adds something to. If the bounds of the whole sum are words, no turn before wrapped either.
fn sum(s: *facts.Store, l: Counted, phi: Id, turns: u128, because: facts.Because) !void {
    if (s.f.insts.items(.ty)[phi] != .u64) return;
    var from: ?Range = null;
    var turn: ?Turn = null;
    for (s.f.phiArgsOf(phi)) |arg| {
        if (arg.block == l.outside) {
            from = s.of(arg.value);
        } else {
            const one = step(s, phi, arg.value, 6) orelse return;
            turn = if (turn) |t| t.either(one) else one;
        }
    }
    const t = turn orelse return;
    const first = if (t.again) |r| r.join(from orelse return) else from orelse return;
    // A product that does not fit stays at the end of its type, so what is added to it must too.
    const most = first.umax +| turns *| t.up;
    if (most <= full) try s.settle(phi, .{ .umin = first.umin, .umax = @intCast(most) }, because);
    // It grows by one at most when the counter does, so it stays as far from it as at the start.
    if (t.up <= 1 and t.again == null) try s.precede(phi, l.phi, @as(i128, first.umax) - s.of(l.from).umin, because);
    const count: i128 = @intCast(turns);
    const low = first.smin +| count *| @min(t.low, 0);
    const high = first.smax +| count *| @max(t.high, 0);
    try s.settle(phi, .within(low, high), because);
}

/// Null when nothing is known of what `v` has to do with `phi`.
fn step(s: *const facts.Store, phi: Id, v: Id, left: u8) ?Turn {
    if (v == phi) return .{};
    if (left == 0 or v >= s.f.insts.len) return null;
    const x = s.f.insts.get(v);
    if (x.ty == .u64) switch (x.op) {
        .copy => return step(s, phi, x.lhs, left - 1),
        .add => for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
            const before = step(s, phi, pair[0], left - 1) orelse continue;
            // Something that has nothing to do with `phi` is its own range, sum and all.
            if (before.again != null and !moved(before)) break;
            return before.plus(s.estimate(pair[1], 4));
        },
        .select => {
            const yes = step(s, phi, x.rhs, left - 1) orelse return null;
            return yes.either(step(s, phi, x.aux, left - 1) orelse return null);
        },
        .phi => {
            if (x.rhs == 0 or x.rhs > 8) return null;
            var all: ?Turn = null;
            for (s.f.phiArgsOf(v)) |arg| {
                const one = step(s, phi, arg.value, left - 1) orelse return null;
                all = if (all) |a| a.either(one) else one;
            }
            return all;
        },
        else => {},
    };
    const r = s.estimate(v, 4);
    return if (r.eql(.top)) null else .{ .again = r };
}

fn moved(t: Turn) bool {
    return t.up != 0 or t.low != 0 or t.high != 0;
}

fn find(s: *const facts.Store, h: Block) ?Counted {
    return above(s, h) orelse below(s, h);
}

/// The test is at the only way back.
fn below(s: *const facts.Store, h: Block) ?Counted {
    const f = s.f;
    const preds = f.predsOf(h);
    if (preds.len != 2) return null;
    const last = if (s.tree.dominates(h, preds[0])) preds[0] else preds[1];
    const end = f.terminator(last);
    if (end.op != .branch or end.rhs == end.aux or end.lhs >= f.insts.len) return null;
    const guard = f.insts.get(end.lhs);
    if (guard.op == .cmp_eq or guard.op == .cmp_ne) return until(s, h, last, guard, end);
    if (guard.op != .cmp_ult or end.rhs != h) return null;
    const l = counter(s, h, last, guard.lhs, guard.rhs) orelse return null;
    // The first turn is not tested. From the last word it would go on at zero.
    return if (s.of(l.from).umax == full) null else l;
}

/// A loop that goes on until its counter is the bound. It gets there if the counter starts below it.
fn until(s: *const facts.Store, h: Block, at: ?Block, guard: ssa.Inst, end: ssa.Inst) ?Counted {
    const f = s.f;
    const on = if (guard.op == .cmp_ne) end.rhs else end.aux;
    for ([_][2]Id{ .{ guard.lhs, guard.rhs }, .{ guard.rhs, guard.lhs } }) |pair| {
        if (pair[0] >= f.insts.len) continue;
        if (at) |last| {
            if (on != h) continue;
            const l = counter(s, h, last, pair[0], pair[1]) orelse continue;
            if (s.bounded(l.from, l.bound, -1)) return l;
            continue;
        }
        if (f.predsOf(on).len != 1) continue;
        const l = counter(s, h, null, pair[0], pair[1]) orelse continue;
        if (!s.bounded(l.from, l.bound, 0)) continue;
        // Only where the test let the counter in.
        for (f.predsOf(h)) |from| {
            if (from != l.outside and !s.tree.dominates(on, from)) break;
        } else return l;
    }
    return null;
}

/// `tested` is the counter of the loop at `h`, or what it is in the next turn if the test is `at` the way back.
fn counter(s: *const facts.Store, h: Block, at: ?Block, tested: Id, bound: Id) ?Counted {
    const f = s.f;
    if (tested >= f.insts.len) return null;
    var phi = tested;
    if (at != null) {
        const x = f.insts.get(tested);
        if (x.op != .add or x.ty != .u64) return null;
        phi = if (s.of(x.rhs).single() == 1) x.lhs else if (s.of(x.lhs).single() == 1) x.rhs else return null;
    }
    if (phi >= f.insts.len or bound >= f.insts.len or s.tree.dominates(h, s.home[bound])) return null;
    const x = f.insts.get(phi);
    if (x.op != .phi or x.aux != h or x.ty != .u64) return null;
    var l: Counted = .{
        .phi = phi,
        .tested = phi,
        .mask = full,
        .from = NONE,
        .bound = bound,
        .inclusive = false,
        .outside = NONE,
        .ahead = at != null,
    };
    for (f.phiArgsOf(phi)) |arg| {
        if (s.tree.rpo_num[arg.block] == NONE) return null;
        if (!s.tree.dominates(h, arg.block)) {
            if (l.outside != NONE) return null;
            l.outside = arg.block;
            l.from = arg.value;
            continue;
        }
        if (at != null) {
            if (arg.value != tested) return null;
            continue;
        }
        if (arg.value >= f.insts.len) return null;
        const step_ = f.insts.get(arg.value);
        if (step_.op != .add or step_.ty != .u64) return null;
        const by = if (step_.lhs == phi) step_.rhs else if (step_.rhs == phi) step_.lhs else return null;
        if (s.of(by).single() != 1) return null;
    }
    return if (l.outside == NONE) null else l;
}

/// The test is in the header.
fn above(s: *const facts.Store, h: Block) ?Counted {
    const f = s.f;
    if (f.predsOf(h).len < 2) return null;
    const end = f.terminator(h);
    if (end.op != .branch or end.rhs == end.aux or end.lhs >= f.insts.len) return null;
    const guard = f.insts.get(end.lhs);
    if (guard.op == .cmp_eq or guard.op == .cmp_ne) return until(s, h, null, guard, end);
    if (guard.op != .cmp_ult and guard.op != .cmp_ule or guard.lhs >= f.insts.len) return null;
    if (f.predsOf(end.rhs).len != 1) return null;
    var l: Counted = .{
        .phi = guard.lhs,
        .tested = guard.lhs,
        .mask = full,
        .from = NONE,
        .bound = guard.rhs,
        .inclusive = guard.op == .cmp_ule,
        .outside = NONE,
    };
    const tested = f.insts.get(guard.lhs);
    if (tested.op == .bit_and) {
        l.mask = s.of(tested.rhs).single() orelse return null;
        if (l.inclusive or tested.ty != .u64 or l.mask == 0 or l.mask & (l.mask +% 1) != 0) return null;
        l.phi = tested.lhs;
    }
    if (l.phi >= f.insts.len) return null;
    const phi = f.insts.get(l.phi);
    if (phi.op != .phi or phi.aux != h or phi.ty != .u64) return null;
    for (f.phiArgsOf(l.phi)) |arg| {
        if (s.tree.rpo_num[arg.block] == NONE) return null;
        if (!s.tree.dominates(h, arg.block)) {
            if (l.outside != NONE) return null;
            l.outside = arg.block;
            l.from = arg.value;
            continue;
        }
        // Only where the test let the counter in.
        if (!s.tree.dominates(end.rhs, arg.block) or arg.value >= f.insts.len) return null;
        const next = f.insts.get(arg.value);
        if (next.op != .add or next.ty != .u64) return null;
        const by = if (next.lhs == l.tested) next.rhs else if (next.rhs == l.tested) next.lhs else return null;
        // The test is one where it let the counter in.
        if (by != end.lhs and s.of(by).single() != 1) return null;
    }
    return if (l.outside == NONE) null else l;
}
