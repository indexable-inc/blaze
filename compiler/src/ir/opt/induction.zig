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

/// A loop whose header lets a counter in as long as it is below a bound, and that adds one on every way back.
const Counted = struct {
    phi: Id,
    /// The counter, or its low bits when the source counts in a narrower type.
    tested: Id,
    mask: u64,
    from: Id,
    bound: Id,
    inclusive: bool,
    outside: Block,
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
    const past = limit +| @intFromBool(l.inclusive);
    try s.settle(l.phi, .{ .umin = from.umin, .umax = past }, because);
    if (limit == full) return;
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
    // `turns` is at most 2^64 and each step is less than 2^67.
    const most = first.umax + turns *| t.up;
    if (most <= full) try s.settle(phi, .{ .umin = first.umin, .umax = @intCast(most) }, because);
    const count: i128 = @intCast(turns);
    const low = first.smin + count *| @min(t.low, 0);
    const high = first.smax + count *| @max(t.high, 0);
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
    const f = s.f;
    if (f.predsOf(h).len < 2) return null;
    const end = f.terminator(h);
    if (end.op != .branch or end.rhs == end.aux or end.lhs >= f.insts.len) return null;
    const guard = f.insts.get(end.lhs);
    if (guard.op != .cmp_ult and guard.op != .cmp_ule or guard.lhs >= f.insts.len) return null;
    if (f.predsOf(end.rhs).len != 1) return null;
    var l: Counted = .{ .phi = guard.lhs, .tested = guard.lhs, .mask = full, .from = NONE, .bound = guard.rhs, .inclusive = guard.op == .cmp_ule, .outside = NONE };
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
