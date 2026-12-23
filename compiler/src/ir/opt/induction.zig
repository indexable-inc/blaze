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
    if (limit == full or l.tested != l.phi) return;
    const turns = @as(u128, past - from.umin);
    const b = s.f.blocks.items[h];
    const ops = s.f.insts.items(.op);
    var phi = b.inst_start + 1;
    while (ops[phi] == .phi) : (phi += 1) {
        if (phi != l.phi) try sum(s, l, phi, turns, because);
    }
}

/// A value that each turn adds something to.
fn sum(s: *facts.Store, l: Counted, phi: Id, turns: u128, because: facts.Because) !void {
    if (s.f.insts.items(.ty)[phi] != .u64) return;
    var from: ?Range = null;
    var step: u64 = 0;
    for (s.f.phiArgsOf(phi)) |arg| {
        if (arg.block == l.outside) {
            from = s.of(arg.value);
        } else {
            step = @max(step, added(s, phi, arg.value, 4) orelse return);
        }
    }
    const first = from orelse return;
    const most = @as(u128, first.umax) + turns * step;
    if (most <= full) try s.settle(phi, .{ .umin = first.umin, .umax = @intCast(most) }, because);
}

/// The most that `v` is above `phi` in one turn. Null when it is not `phi` with something added.
fn added(s: *const facts.Store, phi: Id, v: Id, left: u8) ?u64 {
    if (v == phi) return 0;
    if (left == 0 or v >= s.f.insts.len) return null;
    const x = s.f.insts.get(v);
    if (x.ty != .u64) return null;
    switch (x.op) {
        .copy => return added(s, phi, x.lhs, left - 1),
        .add => {
            for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
                const before = added(s, phi, pair[0], left - 1) orelse continue;
                const most = std.math.add(u64, before, s.estimate(pair[1], 4).umax) catch return null;
                return if (most == full) null else most;
            }
            return null;
        },
        .select => return @max(added(s, phi, x.rhs, left - 1) orelse return null, added(s, phi, x.aux, left - 1) orelse return null),
        .phi => {
            if (x.rhs == 0 or x.rhs > 8) return null;
            var most: u64 = 0;
            for (s.f.phiArgsOf(v)) |arg| most = @max(most, added(s, phi, arg.value, left - 1) orelse return null);
            return most;
        },
        else => return null,
    }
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
        const step = f.insts.get(arg.value);
        if (step.op != .add or step.ty != .u64) return null;
        const by = if (step.lhs == l.tested) step.rhs else if (step.rhs == l.tested) step.lhs else return null;
        // The test is one where it let the counter in.
        if (by != end.lhs and s.of(by).single() != 1) return null;
    }
    return if (l.outside == NONE) null else l;
}
