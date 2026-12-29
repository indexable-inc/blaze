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
const assert = std.debug.assert;
const full = std.math.maxInt(u64);

/// A loop that adds a constant step to a counter on every way back, and goes on only while the counter is below a
/// bound.
const Counted = struct {
    phi: Id,
    /// The counter, or its low/sign-extended bits when the source counts in a narrower type.
    tested: Id,
    mask: u64,
    from: Id,
    bound: Id,
    step: u64 = 1,
    inclusive: bool,
    outside: Block,
    /// Block entered only when the loop guard admits an iteration (`h` itself for latch-tested loops).
    body: Block = NONE,
    /// The test is for the next turn, at the end of this one.
    ahead: bool = false,
    /// The loop guard is signed (`cmp_lt` / `cmp_le`).
    signed: bool = false,
    /// Non-zero when `tested` is `asr(shl(phi, narrow_shift), narrow_shift)` (e.g. 32 for `i32`).
    narrow_shift: u6 = 0,
};

/// Before the walk reads the phis of block `h`. Every value from outside of the loop has its range by then.
pub fn prove(s: *facts.Store, h: Block) !void {
    const because: facts.Because = .{ .induction = h };
    var counted_phi: Id = NONE;
    if (find(s, h)) |l| {
        if (try proveCounted(s, h, l, because)) counted_phi = l.phi;
    }
    try proveBoundedPhis(s, h, counted_phi, because);
}

fn proveCounted(s: *facts.Store, h: Block, l: Counted, because: facts.Because) !bool {
    assert(l.step >= 1);
    assert(l.body != NONE);
    assert(s.tree.dominates(h, l.body));
    const from = s.of(l.from);
    const bound_est = s.estimate(l.bound, 3);
    const overshoot = (l.step - 1) +| @intFromBool(l.inclusive);
    const limit: u64 = if (l.signed) blk: {
        // Signed induction requires both start and bound to be non-negative so signed and unsigned order coincide.
        if (from.smin < 0 or bound_est.smin < 0 or bound_est.smax < 0) return false;
        const max_pos: u64 = if (l.narrow_shift != 0)
            (@as(u64, 1) << @intCast(63 - l.narrow_shift)) - 1
        else
            @intCast(std.math.maxInt(i64));
        const lim: u64 = @intCast(bound_est.smax);
        if (lim > max_pos or overshoot > max_pos - lim) return false;
        if (from.umax > max_pos) return false;
        if (l.ahead and l.step > max_pos - from.umax) return false;
        break :blk lim;
    } else blk: {
        const lim = bound_est.umax;
        // The counter is below its bound when `step` is added, so it does not wrap, and it only grows.
        if (lim > full - overshoot) return false;
        // A counter above its mask would start again from its low bits.
        if (l.tested != l.phi and (l.step != 1 or lim > l.mask or from.umax > l.mask)) return false;
        break :blk lim;
    };
    try s.settle(l.phi, .{ .umin = from.umin }, because);
    try s.precede(l.from, l.phi, 0, because);
    if (from.umax > limit) return true;
    const past = if (l.ahead)
        @max(from.umax, if (l.inclusive) limit else limit -| 1)
    else
        limit +| overshoot;
    const gap: i128 = if (l.ahead) (if (l.inclusive) 0 else -1) else overshoot;
    const fixed = l.bound < s.home.len and !s.tree.dominates(h, s.home[l.bound]);
    if (fixed and s.bounded(l.from, l.bound, gap)) try s.precede(l.phi, l.bound, gap, because);
    try s.settle(l.phi, .{ .umin = from.umin, .umax = past }, because);
    assert(past >= from.umin);
    const turns = @as(u128, (past - from.umin) / l.step);
    const b = s.f.blocks.items[h];
    const ops = s.f.insts.items(.op);
    var phi = b.inst_start + 1;
    while (ops[phi] == .phi) : (phi += 1) {
        if (phi != l.phi) try sum(s, h, l, phi, turns, because);
    }
    try proveCondInvariantPhis(s, h, l, because);
    return true;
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
fn sum(s: *facts.Store, h: Block, l: Counted, phi: Id, turns: u128, because: facts.Because) !void {
    if (s.f.insts.items(.ty)[phi] != .u64) return;
    var from: ?Range = null;
    var from_id: Id = NONE;
    var turn: ?Turn = null;
    for (s.f.phiArgsOf(phi)) |arg| {
        if (s.tree.rpo_num[arg.block] == NONE) return;
        if (!s.tree.dominates(h, arg.block)) {
            if (arg.block != l.outside or from_id != NONE) return;
            from_id = arg.value;
            from = s.of(arg.value);
        } else {
            const one = step(s, h, phi, arg.value, 6) orelse return;
            turn = if (turn) |t| t.either(one) else one;
        }
    }
    const t = turn orelse return;
    const from_r = from orelse return;
    const first = if (t.again) |r| r.join(from_r) else from_r;
    // A product that does not fit stays at the end of its type, so what is added to it must too.
    const most = first.umax +| turns *| t.up;
    if (most <= full) {
        try s.settle(phi, .{ .umin = first.umin, .umax = @intCast(most) }, because);
        if (t.again == null and isInvariant(s, h, from_id)) {
            try s.precede(from_id, phi, 0, because);
        }
    }
    // It grows no faster than the counter, so it stays as far from it as at the start.
    if (t.up <= l.step and t.again == null) {
        try s.precede(phi, l.phi, @as(i128, first.umax) - s.of(l.from).umin, because);
    }
    const count: i128 = @intCast(turns);
    const low = first.smin +| count *| @min(t.low, 0);
    const high = first.smax +| count *| @max(t.high, 0);
    try s.settle(phi, .within(low, high), because);
    if (t.again == null and t.up <= 1 and isInvariant(s, h, from_id)) {
        try proveSymbolicCoupled(s, h, l, phi, from_id, because);
    }
}

/// Null when nothing is known of what `v` has to do with `phi`.
fn step(s: *const facts.Store, h: Block, phi: Id, v: Id, left: u8) ?Turn {
    if (v == phi) return .{};
    if (left == 0 or v >= s.f.insts.len) return null;
    const x = s.f.insts.get(v);
    if (x.ty == .u64) switch (x.op) {
        .copy => return step(s, h, phi, x.lhs, left - 1),
        .add => for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
            const before = step(s, h, phi, pair[0], left - 1) orelse continue;
            // Something that has nothing to do with `phi` is its own range, sum and all.
            if (before.again != null and !moved(before)) break;
            return before.plus(s.estimate(pair[1], 4));
        },
        .select => {
            const yes = step(s, h, phi, x.rhs, left - 1) orelse return null;
            return yes.either(step(s, h, phi, x.aux, left - 1) orelse return null);
        },
        .phi => {
            const inner_blk = s.home[v];
            if (inner_blk == h or !s.tree.dominates(h, inner_blk) or x.rhs == 0 or x.rhs > 8) return null;
            var all: ?Turn = null;
            for (s.f.phiArgsOf(v)) |arg| {
                if (s.tree.rpo_num[arg.block] == NONE or s.tree.dominates(inner_blk, arg.block)) return null;
                const one = step(s, h, phi, arg.value, left - 1) orelse return null;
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

/// If `id` is `asr(shl(src, sh), sh)` for `1 <= sh <= 63`, returns `{ src, sh }`.
fn signExtended(s: *const facts.Store, id: Id) ?struct { src: Id, shift: u6 } {
    const f = s.f;
    if (id >= f.insts.len) return null;
    const x = f.insts.get(id);
    if (x.op != .asr or x.ty != .u64 or x.lhs >= f.insts.len) return null;
    const by = s.of(x.rhs).single() orelse return null;
    if (by == 0 or by >= 64) return null;
    const up = f.insts.get(x.lhs);
    if (up.op != .shl or up.ty != .u64 or s.of(up.rhs).single() != by) return null;
    return .{ .src = unwrapCopy(f, up.lhs), .shift = @intCast(by) };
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
    if (end.rhs != h) return null;
    if (guard.op == .cmp_ult or guard.op == .cmp_ule) {
        var l = counter(s, h, last, guard.lhs, guard.rhs, false) orelse return null;
        l.inclusive = guard.op == .cmp_ule;
        // The first turn is not tested. If `from + step` can wrap, it would go on past zero.
        return if (s.of(l.from).umax > full - l.step) null else l;
    }
    if (guard.op == .cmp_lt or guard.op == .cmp_le) {
        var tested = guard.lhs;
        var sh: u6 = 0;
        if (signExtended(s, guard.lhs)) |se| {
            tested = se.src;
            sh = se.shift;
        }
        var l = counter(s, h, last, tested, guard.rhs, false) orelse return null;
        l.signed = true;
        l.inclusive = guard.op == .cmp_le;
        l.narrow_shift = sh;
        if (sh != 0) l.mask = (@as(u64, 1) << @intCast(63 - sh)) - 1;
        return l;
    }
    return null;
}

/// A loop that goes on until its counter is the bound. It gets there if the counter starts below it.
fn until(s: *const facts.Store, h: Block, at: ?Block, guard: ssa.Inst, end: ssa.Inst) ?Counted {
    const f = s.f;
    const on = if (guard.op == .cmp_ne) end.rhs else end.aux;
    for ([_][2]Id{ .{ guard.lhs, guard.rhs }, .{ guard.rhs, guard.lhs } }) |pair| {
        if (pair[0] >= f.insts.len) continue;
        if (at) |last| {
            if (on != h) continue;
            const l = counter(s, h, last, pair[0], pair[1], true) orelse continue;
            if (s.bounded(l.from, l.bound, -1)) return l;
            continue;
        }
        if (f.predsOf(on).len != 1) continue;
        var l = counter(s, h, null, pair[0], pair[1], true) orelse continue;
        if (!s.bounded(l.from, l.bound, 0)) continue;
        l.body = on;
        // Only where the test let the counter in.
        for (f.predsOf(h)) |from| {
            if (from != l.outside and !s.tree.dominates(on, from)) break;
        } else return l;
    }
    return null;
}

/// `tested` is the counter of the loop at `h`, or what it is in the next turn if the test is `at` the way back.
fn counter(s: *const facts.Store, h: Block, at: ?Block, tested: Id, bound: Id, unit_only: bool) ?Counted {
    const f = s.f;
    if (tested >= f.insts.len) return null;
    var phi = tested;
    var step_val: u64 = 0;
    if (at != null) {
        const x = f.insts.get(tested);
        if (x.op != .add or x.ty != .u64) return null;
        if (s.of(x.rhs).single()) |c| {
            phi = x.lhs;
            step_val = c;
        } else if (s.of(x.lhs).single()) |c| {
            phi = x.rhs;
            step_val = c;
        } else return null;
        if (step_val == 0 or (unit_only and step_val != 1)) return null;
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
        .step = if (step_val != 0) step_val else 1,
        .inclusive = false,
        .outside = NONE,
        .body = if (at != null) h else NONE,
        .ahead = at != null,
    };
    var saw_back = false;
    for (f.phiArgsOf(phi)) |arg| {
        if (s.tree.rpo_num[arg.block] == NONE) return null;
        if (!s.tree.dominates(h, arg.block)) {
            if (l.outside != NONE) return null;
            l.outside = arg.block;
            l.from = arg.value;
            continue;
        }
        saw_back = true;
        if (at != null) {
            if (arg.value != tested) return null;
            continue;
        }
        if (arg.value >= f.insts.len) return null;
        const step_ = f.insts.get(arg.value);
        if (step_.op != .add or step_.ty != .u64) return null;
        const by = if (step_.lhs == phi) step_.rhs else if (step_.rhs == phi) step_.lhs else return null;
        const c = s.of(by).single() orelse return null;
        if (c == 0 or (unit_only and c != 1)) return null;
        if (step_val == 0) step_val = c else if (step_val != c) return null;
    }
    if (l.outside == NONE or !saw_back) return null;
    l.step = if (step_val != 0) step_val else 1;
    return l;
}

/// The test is in the header.
fn above(s: *const facts.Store, h: Block) ?Counted {
    const f = s.f;
    if (f.predsOf(h).len < 2) return null;
    const end = f.terminator(h);
    if (end.op != .branch or end.rhs == end.aux or end.lhs >= f.insts.len) return null;
    const guard = f.insts.get(end.lhs);
    if (guard.op == .cmp_eq or guard.op == .cmp_ne) return until(s, h, null, guard, end);
    const is_signed = guard.op == .cmp_lt or guard.op == .cmp_le;
    if (!is_signed and guard.op != .cmp_ult and guard.op != .cmp_ule) return null;
    if (guard.lhs >= f.insts.len or f.predsOf(end.rhs).len != 1) return null;
    var l: Counted = .{
        .phi = guard.lhs,
        .tested = guard.lhs,
        .mask = full,
        .from = NONE,
        .bound = guard.rhs,
        .inclusive = guard.op == .cmp_ule or guard.op == .cmp_le,
        .outside = NONE,
        .body = end.rhs,
        .signed = is_signed,
    };
    const tested = f.insts.get(guard.lhs);
    if (!is_signed and tested.op == .bit_and) {
        l.mask = s.of(tested.rhs).single() orelse return null;
        if (l.inclusive or tested.ty != .u64 or l.mask == 0 or l.mask & (l.mask +% 1) != 0) return null;
        l.phi = tested.lhs;
    } else if (is_signed) {
        if (signExtended(s, guard.lhs)) |se| {
            l.phi = se.src;
            l.narrow_shift = se.shift;
            l.mask = (@as(u64, 1) << @intCast(63 - se.shift)) - 1;
        }
    }
    if (l.phi >= f.insts.len) return null;
    const phi = f.insts.get(l.phi);
    if (phi.op != .phi or phi.aux != h or phi.ty != .u64) return null;
    var step_val: u64 = 0;
    var saw_back = false;
    const narrow_low_mask: u64 = if (l.narrow_shift != 0) @as(u64, full) >> l.narrow_shift else full;
    for (f.phiArgsOf(l.phi)) |arg| {
        if (s.tree.rpo_num[arg.block] == NONE) return null;
        if (!s.tree.dominates(h, arg.block)) {
            if (l.outside != NONE) return null;
            l.outside = arg.block;
            l.from = arg.value;
            continue;
        }
        saw_back = true;
        // Only where the test let the counter in.
        if (!s.tree.dominates(end.rhs, arg.block) or arg.value >= f.insts.len) return null;
        var next_id = unwrapCopy(f, arg.value);
        if (l.narrow_shift != 0 and next_id < f.insts.len) {
            const nx = f.insts.get(next_id);
            if (nx.op == .bit_and and nx.ty == .u64) {
                if (s.of(nx.rhs).single() == narrow_low_mask) {
                    next_id = unwrapCopy(f, nx.lhs);
                } else if (s.of(nx.lhs).single() == narrow_low_mask) {
                    next_id = unwrapCopy(f, nx.rhs);
                }
            }
        }
        const next = f.insts.get(next_id);
        if (next.op != .add or next.ty != .u64) return null;
        const n_lhs = unwrapCopy(f, next.lhs);
        const n_rhs = unwrapCopy(f, next.rhs);
        const by = if (n_lhs == l.tested or (l.narrow_shift != 0 and n_lhs == l.phi))
            next.rhs
        else if (n_rhs == l.tested or (l.narrow_shift != 0 and n_rhs == l.phi))
            next.lhs
        else
            return null;
        // The test is one where it let the counter in.
        const c: u64 = if (by == end.lhs) 1 else (s.of(by).single() orelse return null);
        if (c == 0) return null;
        if (step_val == 0) step_val = c else if (step_val != c) return null;
    }
    if (l.outside == NONE or !saw_back or step_val == 0) return null;
    l.step = step_val;
    return l;
}

/// Proves loop-invariant upper/lower bounds on monotonic header phis guarded inside the loop body:
/// - Upward strided/offset-guarded counters (`phi + k <= bound` or `bound - phi >= step`, `phi += step`)
/// - Downward countdown counters (`phi >= step`, `phi -= step`)
fn proveBoundedPhis(s: *facts.Store, h: Block, counted_phi: Id, because: facts.Because) !void {
    const f = s.f;
    const preds = f.predsOf(h);
    if (preds.len < 2) return;
    var is_header = false;
    for (preds) |p| {
        if (s.tree.rpo_num[p] != NONE and s.tree.dominates(h, p)) {
            is_header = true;
            break;
        }
    }
    if (!is_header) return;

    const b = f.blocks.items[h];
    const ops = f.insts.items(.op);
    var phi = b.inst_start + 1;
    while (ops[phi] == .phi) : (phi += 1) {
        if (phi == counted_phi) continue;
        const ty = f.insts.items(.ty)[phi];
        if (ty == .u64) {
            try proveBoundedPhi(s, h, phi, because);
            try proveShrinkingPhi(s, h, phi, because);
        } else if (ty == .ptr) {
            try proveBoundedPtrPhi(s, h, phi, because);
        }
    }
}

/// Proves non-null / lower-bound invariance for pointer-stepping header phis (`ptr = phi(from, gep(ptr, c, stride))`)
/// guarded by `ptr < bound` before each step so the pointer cannot wrap across 0.
fn proveBoundedPtrPhi(s: *facts.Store, h: Block, phi: Id, because: facts.Because) !void {
    const f = s.f;
    var from: Id = NONE;
    var max_step: u64 = 0;
    var updates: [16]Block = undefined;
    var n_updates: usize = 0;
    for (f.phiArgsOf(phi)) |arg| {
        if (s.tree.rpo_num[arg.block] == NONE) return;
        if (!s.tree.dominates(h, arg.block)) {
            if (from != NONE) return;
            from = arg.value;
            continue;
        }
        const val = unwrapCopy(f, arg.value);
        if (val == phi) continue;
        if (val >= f.insts.len) return;
        const x = f.insts.get(val);
        const step_bytes: u64 = if (x.op == .gep and unwrapCopy(f, x.lhs) == phi) blk: {
            const c = s.of(x.rhs).single() orelse return;
            const prod = @as(u128, c) * x.aux;
            if (prod == 0 or prod > full) return;
            break :blk @intCast(prod);
        } else if (x.op == .add and unwrapCopy(f, x.lhs) == phi) blk: {
            const c = s.of(x.rhs).single() orelse return;
            if (c == 0) return;
            break :blk c;
        } else return;
        if (n_updates >= updates.len) return;
        updates[n_updates] = arg.block;
        n_updates += 1;
        max_step = @max(max_step, step_bytes);
    }
    if (from == NONE or n_updates == 0) return;
    const from_r = s.of(from);
    if (from_r.umin == 0) return;
    // Check that every advancing backedge is guarded by `phi < bound` with `bound` unable to let `phi + step` wrap.
    const end = f.terminator(h);
    if (end.op != .branch or end.rhs == end.aux or end.lhs >= f.insts.len) return;
    const guard = f.insts.get(end.lhs);
    if (guard.op != .cmp_ult or unwrapCopy(f, guard.lhs) != phi) return;
    if (f.predsOf(end.rhs).len != 1) return;
    for (updates[0..n_updates]) |blk| if (!s.tree.dominates(end.rhs, blk)) return;
    const bound_max = s.estimate(guard.rhs, 3).umax;
    if (max_step > 1 and bound_max > full - (max_step - 1)) return;
    try s.settle(phi, .{ .umin = from_r.umin }, because);
    try s.precede(from, phi, 0, because);
}

const BackUpdate = struct {
    edge_blk: Block,
    step: u64,
    down: bool,
};

fn proveBoundedPhi(s: *facts.Store, h: Block, phi: Id, because: facts.Because) !void {
    const f = s.f;
    var from: Id = NONE;
    var updates: [16]BackUpdate = undefined;
    var n_updates: usize = 0;

    for (f.phiArgsOf(phi)) |arg| {
        if (s.tree.rpo_num[arg.block] == NONE) return;
        if (!s.tree.dominates(h, arg.block)) {
            if (from != NONE) return;
            from = arg.value;
            continue;
        }
        if (!collectUpdate(s, h, phi, arg.block, arg.value, &updates, &n_updates)) return;
    }
    if (from == NONE or n_updates == 0) return;

    const down = updates[0].down;
    for (updates[1..n_updates]) |u| if (u.down != down) return;

    if (down) {
        for (updates[0..n_updates]) |u| {
            if (!hasLowerGuard(s, h, phi, u.edge_blk, u.step)) return;
        }
        try s.precede(phi, from, 0, because);
        try s.settle(phi, .upTo(s.of(from).umax), because);
        return;
    }

    var bounds: [8]Id = undefined;
    const n_bounds = collectCandidateBounds(s, h, phi, updates[0].edge_blk, &bounds);
    for (bounds[0..n_bounds]) |bound| {
        if (!s.bounded(from, bound, 0)) continue;
        const bound_max = s.estimate(bound, 3).umax;
        var all_ok = true;
        var all_nowrap = true;
        for (updates[0..n_updates]) |u| {
            const verdict = checkUpperGuard(s, h, phi, bound, bound_max, u.edge_blk, u.step);
            if (!verdict.preserves) {
                all_ok = false;
                break;
            }
            all_nowrap = all_nowrap and verdict.nowrap;
        }
        if (!all_ok) continue;
        try s.precede(phi, bound, 0, because);
        if (all_nowrap) {
            try s.precede(from, phi, 0, because);
            try s.settle(phi, .{ .umin = s.of(from).umin, .umax = bound_max }, because);
        } else {
            try s.settle(phi, .upTo(bound_max), because);
        }
        return;
    }
}

const ShrinkProp = struct {
    /// `val <= phi` unconditionally over unsigned 64-bit words.
    le_phi: bool = false,
    /// `val <= max(phi, entry_umax)` under the induction hypothesis `phi <= entry_umax`.
    le_entry: bool = false,
    /// `val & entry_zeros == 0` under the induction hypothesis `phi & entry_zeros == 0`.
    keeps_zeros: bool = false,

    fn allTrue() ShrinkProp {
        return .{ .le_phi = true, .le_entry = true, .keeps_zeros = true };
    }

    fn both(a: ShrinkProp, b: ShrinkProp) ShrinkProp {
        return .{
            .le_phi = a.le_phi and b.le_phi,
            .le_entry = a.le_entry and b.le_entry,
            .keeps_zeros = a.keeps_zeros and b.keeps_zeros,
        };
    }

    fn either(a: ShrinkProp, b: ShrinkProp) ShrinkProp {
        return .{
            .le_phi = a.le_phi or b.le_phi,
            .le_entry = a.le_entry or b.le_entry,
            .keeps_zeros = a.keeps_zeros or b.keeps_zeros,
        };
    }

    fn any(p: ShrinkProp) bool {
        return p.le_phi or p.le_entry or p.keeps_zeros;
    }
};

/// Proves loop-invariant upper bounds and known-zero bit masks for header phis whose backedges
/// only clear bits or shrink unsigned values (`phi & _`, `phi >> _`, `phi / _`, `phi % _`).
fn proveShrinkingPhi(s: *facts.Store, h: Block, phi: Id, because: facts.Because) !void {
    const f = s.f;
    const phi_inst = f.insts.get(phi);
    assert(phi_inst.op == .phi);
    assert(phi_inst.ty == .u64);

    var entry_count: usize = 0;
    var back_count: usize = 0;
    var single_entry: Id = NONE;
    var entry_umax: u64 = 0;
    var entry_zeros: u64 = full;

    for (f.phiArgsOf(phi), 0..) |arg, idx| {
        if (s.tree.rpo_num[arg.block] == NONE) return;
        if (s.tree.dominates(h, arg.block)) {
            back_count += 1;
            continue;
        }
        entry_count += 1;
        single_entry = arg.value;
        const entry_r = s.incoming[phi_inst.lhs + idx] orelse
            if (arg.value < s.home.len and s.home[arg.value] != h and s.tree.dominates(s.home[arg.value], h))
                s.of(arg.value)
            else
                facts.opRange(f, arg.value);
        entry_umax = @max(entry_umax, entry_r.umax);
        entry_zeros &= entry_r.zeros;
    }
    if (entry_count == 0 or back_count == 0) return;
    if (entry_umax == full and entry_zeros == 0 and entry_count != 1) return;

    var all = ShrinkProp.allTrue();
    for (f.phiArgsOf(phi)) |arg| {
        if (!s.tree.dominates(h, arg.block)) continue;
        var fuel: u8 = 32;
        all = all.both(shrinkStep(s, h, phi, arg.value, entry_umax, entry_zeros, 8, &fuel));
        if (!all.any()) return;
    }

    if (all.le_phi and entry_count == 1 and single_entry < s.home.len and
        s.home[single_entry] != h and s.tree.dominates(s.home[single_entry], h))
    {
        try s.precede(phi, single_entry, 0, because);
    }
    var r: Range = .{};
    if (all.le_entry and entry_umax < full) r.umax = entry_umax;
    if (all.keeps_zeros and entry_zeros != 0) r.zeros = entry_zeros;
    r.tighten();
    if (!r.eql(.top)) try s.settle(phi, r, because);
}

fn shrinkStep(
    s: *const facts.Store,
    h: Block,
    phi: Id,
    raw_val: Id,
    entry_umax: u64,
    entry_zeros: u64,
    left: u8,
    fuel: *u8,
) ShrinkProp {
    const f = s.f;
    const val = unwrapCopy(f, raw_val);
    if (val == phi) return ShrinkProp.allTrue();
    if (val >= f.insts.len or f.insts.items(.ty)[val] != .u64) return .{};

    const leaf_r = if (s.home[val] != h and s.tree.dominates(s.home[val], h))
        s.of(val)
    else
        facts.opRange(f, val);
    const prop: ShrinkProp = .{
        .le_phi = leaf_r.umax == 0,
        .le_entry = leaf_r.umax <= entry_umax,
        .keeps_zeros = (leaf_r.zeros & entry_zeros) == entry_zeros,
    };
    if ((prop.le_phi and prop.le_entry and prop.keeps_zeros) or left == 0 or fuel.* == 0) return prop;
    fuel.* -= 1;

    const x = f.insts.get(val);
    return switch (x.op) {
        .bit_and => blk: {
            const a = prop.either(shrinkStep(s, h, phi, x.lhs, entry_umax, entry_zeros, left - 1, fuel));
            if (a.le_phi and a.le_entry and a.keeps_zeros) break :blk a;
            break :blk a.either(shrinkStep(s, h, phi, x.rhs, entry_umax, entry_zeros, left - 1, fuel));
        },
        .lsr, .udiv, .urem => blk: {
            const a = shrinkStep(s, h, phi, x.lhs, entry_umax, entry_zeros, left - 1, fuel);
            var le_entry = prop.le_entry or a.le_entry;
            if (x.op == .urem) {
                if (s.of(x.rhs).single()) |c| {
                    if (c > 0 and c - 1 <= entry_umax) le_entry = true;
                }
            }
            break :blk .{ .le_phi = prop.le_phi or a.le_phi, .le_entry = le_entry, .keeps_zeros = prop.keeps_zeros };
        },
        .select => blk: {
            const t = shrinkStep(s, h, phi, x.rhs, entry_umax, entry_zeros, left - 1, fuel);
            const e = shrinkStep(s, h, phi, x.aux, entry_umax, entry_zeros, left - 1, fuel);
            break :blk prop.either(t.both(e));
        },
        .phi => blk: {
            const inner_blk = s.home[val];
            if (inner_blk == h or !s.tree.dominates(h, inner_blk) or x.rhs == 0 or x.rhs > 8) break :blk prop;
            var merged = ShrinkProp.allTrue();
            for (f.phiArgsOf(val)) |inc| {
                if (s.tree.rpo_num[inc.block] == NONE or s.tree.dominates(inner_blk, inc.block)) break :blk prop;
                merged = merged.both(shrinkStep(s, h, phi, inc.value, entry_umax, entry_zeros, left - 1, fuel));
                if (!merged.any()) break :blk prop;
            }
            break :blk prop.either(merged);
        },
        else => prop,
    };
}

/// Unwraps copies and at most one loop-internal merge phi to record constant add/sub steps on `phi`.
fn collectUpdate(
    s: *const facts.Store,
    h: Block,
    phi: Id,
    edge_blk: Block,
    raw_val: Id,
    updates: *[16]BackUpdate,
    n_updates: *usize,
) bool {
    const f = s.f;
    const val = unwrapCopy(f, raw_val);
    if (val == phi) return true;
    if (val >= f.insts.len) return false;
    const inst = f.insts.get(val);
    if (inst.op == .phi) {
        const inner_blk = s.home[val];
        if (inner_blk == h or !s.tree.dominates(h, inner_blk) or inst.rhs == 0 or inst.rhs > 8) return false;
        for (f.phiArgsOf(val)) |inc| {
            if (s.tree.rpo_num[inc.block] == NONE) return false;
            if (s.tree.dominates(inner_blk, inc.block)) return false;
            const inc_val = unwrapCopy(f, inc.value);
            if (inc_val == phi) continue;
            const one = matchStep(s, phi, inc_val) orelse return false;
            if (n_updates.* >= updates.len) return false;
            updates[n_updates.*] = .{ .edge_blk = inc.block, .step = one.step, .down = one.down };
            n_updates.* += 1;
        }
        return true;
    }
    const one = matchStep(s, phi, val) orelse return false;
    if (n_updates.* >= updates.len) return false;
    updates[n_updates.*] = .{ .edge_blk = edge_blk, .step = one.step, .down = one.down };
    n_updates.* += 1;
    return true;
}

fn unwrapCopy(f: *const F, id: Id) Id {
    var v = id;
    for (0..8) |_| {
        if (v >= f.insts.len or f.insts.items(.op)[v] != .copy) return v;
        v = f.insts.items(.lhs)[v];
    }
    return v;
}

fn matchStep(s: *const facts.Store, phi: Id, val: Id) ?struct { step: u64, down: bool } {
    const f = s.f;
    if (val >= f.insts.len) return null;
    const x = f.insts.get(val);
    if (x.ty != .u64) return null;
    if (x.op == .add) {
        if (unwrapCopy(f, x.lhs) == phi) {
            const c = s.of(x.rhs).single() orelse return null;
            return if (c >= 1) .{ .step = c, .down = false } else null;
        }
        if (unwrapCopy(f, x.rhs) == phi) {
            const c = s.of(x.lhs).single() orelse return null;
            return if (c >= 1) .{ .step = c, .down = false } else null;
        }
    } else if (x.op == .sub and unwrapCopy(f, x.lhs) == phi) {
        const c = s.of(x.rhs).single() orelse return null;
        return if (c >= 1) .{ .step = c, .down = true } else null;
    }
    return null;
}

const Cond = struct { id: Id, truth: bool };

/// Extracts up to 4 conjunctive condition literals implied when `root.id == root.truth`.
fn expandConds(s: *const facts.Store, root: Cond, out: *[4]Cond) usize {
    const f = s.f;
    var stack: [4]Cond = undefined;
    stack[0] = root;
    var top: usize = 1;
    var n: usize = 0;
    for (0..8) |_| {
        if (top == 0 or n >= out.len) break;
        top -= 1;
        const item = stack[top];
        const id = unwrapCopy(f, item.id);
        if (id >= f.insts.len) continue;
        const x = f.insts.get(id);
        if (s.flag(x)) |fl| {
            if (top < stack.len) {
                stack[top] = .{ .id = fl.id, .truth = fl.truth == item.truth };
                top += 1;
                continue;
            }
        }
        if ((x.op == .bit_and or x.op == .bit_or) and (x.op == .bit_and) == item.truth and
            x.lhs < f.insts.len and x.rhs < f.insts.len and top + 2 <= stack.len)
        {
            stack[top] = .{ .id = x.lhs, .truth = item.truth };
            stack[top + 1] = .{ .id = x.rhs, .truth = item.truth };
            top += 2;
            continue;
        }
        out[n] = .{ .id = id, .truth = item.truth };
        n += 1;
    }
    return n;
}

/// Extracts up to 4 conjunctive condition literals that hold on the edge `parent -> cur`.
fn edgeConds(s: *const facts.Store, parent: Block, cur: Block, out: *[4]Cond) usize {
    const f = s.f;
    const term = f.terminator(parent);
    if (term.op != .branch or term.rhs == term.aux or term.lhs >= f.insts.len) return 0;
    if (term.rhs != cur and term.aux != cur) return 0;
    return expandConds(s, .{ .id = term.lhs, .truth = term.rhs == cur }, out);
}

fn unsignedOrder(f: *const F, cond: Cond) ?struct { small: Id, great: Id, strict: bool } {
    const x = f.insts.get(cond.id);
    if (x.lhs >= f.insts.len or x.rhs >= f.insts.len) return null;
    if (f.insts.items(.ty)[x.lhs] != .u64 or f.insts.items(.ty)[x.rhs] != .u64) return null;
    return switch (x.op) {
        .cmp_ult, .cmp_ule => .{
            .small = unwrapCopy(f, if (cond.truth) x.lhs else x.rhs),
            .great = unwrapCopy(f, if (cond.truth) x.rhs else x.lhs),
            .strict = (x.op == .cmp_ult) == cond.truth,
        },
        .subs_b => if (x.ty == .u64 or x.ty == .i1) .{
            .small = unwrapCopy(f, if (cond.truth) x.lhs else x.rhs),
            .great = unwrapCopy(f, if (cond.truth) x.rhs else x.lhs),
            .strict = cond.truth,
        } else null,
        else => null,
    };
}

fn isInvariant(s: *const facts.Store, h: Block, v: Id) bool {
    return v < s.home.len and s.f.insts.items(.ty)[v] == .u64 and s.home[v] != h and s.tree.dominates(s.home[v], h);
}

/// Walks up the dominator tree from `edge_blk` to `h` collecting candidate invariant upper bounds for `phi`.
fn collectCandidateBounds(s: *const facts.Store, h: Block, phi: Id, edge_blk: Block, bounds: *[8]Id) usize {
    const f = s.f;
    var n: usize = 0;
    var cur = edge_blk;
    for (0..16) |_| {
        if (cur == h or cur == NONE) break;
        const parent = s.tree.idom[cur];
        if (parent == NONE or !s.tree.dominates(h, parent)) break;
        if (f.predsOf(cur).len == 1 and f.predsOf(cur)[0] == parent) {
            var conds: [4]Cond = undefined;
            const nc = edgeConds(s, parent, cur, &conds);
            for (conds[0..nc]) |c| {
                const ord = unsignedOrder(f, c) orelse continue;
                var cand: Id = NONE;
                if (isInvariant(s, h, ord.great)) {
                    if (ord.small == phi) {
                        cand = ord.great;
                    } else if (matchStep(s, phi, ord.small)) |st| {
                        if (!st.down) cand = ord.great;
                    }
                }
                if (cand == NONE and ord.great < f.insts.len) {
                    const gv = f.insts.get(ord.great);
                    if (gv.op == .sub and gv.ty == .u64 and unwrapCopy(f, gv.rhs) == phi and
                        isInvariant(s, h, unwrapCopy(f, gv.lhs)) and s.of(ord.small).single() != null)
                    {
                        cand = unwrapCopy(f, gv.lhs);
                    }
                }
                if (cand != NONE and std.mem.indexOfScalar(Id, bounds[0..n], cand) == null and n < bounds.len) {
                    bounds[n] = cand;
                    n += 1;
                }
            }
        }
        cur = parent;
    }
    return n;
}

/// Inductive step checker for `phi <= bound` (caller verifies base case `from <= bound` and single entry at `h`).
/// Under induction hypothesis `phi_t <= bound`:
/// - Form A (`(phi_t +% k) <= bound`): when `k == step_val`, the exact u64 backedge value `phi_t +% step_val` satisfies
///   `<= bound` unconditionally (even if modular addition wrapped), while `nowrap` (needed for `from <= phi`) requires
///   `bound_max <= full - k` or a dominating no-wrap guard. When `k != step_val`, `off_nowrap` is required so
///   `phi_t + step_val <= phi_t + k <= bound`.
/// - Form B (`(bound -% phi_t) >= need` with `need >= step_val`): by induction hypothesis `phi_t <= bound`, the
///   subtraction cannot underflow, so `bound - phi_t >= step_val` implies `phi_t + step_val <= bound <= full` with
///   neither underflow nor overflow on any reachable iteration.
fn checkUpperGuard(
    s: *const facts.Store,
    h: Block,
    phi: Id,
    bound: Id,
    bound_max: u64,
    edge_blk: Block,
    step_val: u64,
) struct { preserves: bool, nowrap: bool } {
    const f = s.f;
    var preserves = false;
    var nowrap = false;
    var nowrap_k: u64 = 0;
    var cur = edge_blk;
    // First pass: check if an explicit add-no-wrap guard on `phi + k` dominates `edge_blk`.
    for (0..16) |_| {
        if (cur == h or cur == NONE) break;
        const parent = s.tree.idom[cur];
        if (parent == NONE or !s.tree.dominates(h, parent)) break;
        if (f.predsOf(cur).len == 1 and f.predsOf(cur)[0] == parent) {
            var conds: [4]Cond = undefined;
            const nc = edgeConds(s, parent, cur, &conds);
            for (conds[0..nc]) |c| {
                if (unsignedOrder(f, c)) |ord| {
                    if (!ord.strict and ord.small == phi) {
                        if (matchStep(s, phi, ord.great)) |st| {
                            if (!st.down and st.step > nowrap_k) nowrap_k = st.step;
                        }
                    }
                } else {
                    const cx = f.insts.get(c.id);
                    if (cx.op == .adds_c and !c.truth) {
                        if (unwrapCopy(f, cx.lhs) == phi) {
                            if (s.of(cx.rhs).single()) |k| {
                                if (k > nowrap_k) {
                                    nowrap_k = k;
                                }
                            }
                        } else if (unwrapCopy(f, cx.rhs) == phi) {
                            if (s.of(cx.lhs).single()) |k| {
                                if (k > nowrap_k) {
                                    nowrap_k = k;
                                }
                            }
                        }
                    }
                }
            }
        }
        cur = parent;
    }

    cur = edge_blk;
    for (0..16) |_| {
        if (cur == h or cur == NONE) break;
        const parent = s.tree.idom[cur];
        if (parent == NONE or !s.tree.dominates(h, parent)) break;
        if (f.predsOf(cur).len == 1 and f.predsOf(cur)[0] == parent) {
            var conds: [4]Cond = undefined;
            const nc = edgeConds(s, parent, cur, &conds);
            for (conds[0..nc]) |c| {
                const ord = unsignedOrder(f, c) orelse continue;
                // Form A: `phi + k <= bound` / `phi + k < bound` (or `phi < bound` for `step == 1`).
                if (ord.great == bound) {
                    const k: u64 = if (ord.small == phi)
                        0
                    else if (matchStep(s, phi, ord.small)) |st|
                        if (!st.down) st.step else continue
                    else
                        continue;
                    const off_nowrap = k == 0 or bound_max <= full - k or nowrap_k >= k;
                    if (k == step_val) {
                        preserves = true;
                        nowrap = nowrap or off_nowrap;
                    } else if (k +| @intFromBool(ord.strict) >= step_val and off_nowrap) {
                        preserves = true;
                        nowrap = true;
                    }
                }
                // Form B: `bound - phi >= need` with `need >= step`.
                if (ord.great < f.insts.len) {
                    const gv = f.insts.get(ord.great);
                    if (gv.op == .sub and gv.ty == .u64 and unwrapCopy(f, gv.lhs) == bound and
                        unwrapCopy(f, gv.rhs) == phi)
                    {
                        const c_val = s.of(ord.small).single() orelse continue;
                        if (ord.strict and c_val == full) continue;
                        const need = c_val + @intFromBool(ord.strict);
                        if (need >= step_val) {
                            preserves = true;
                            nowrap = true;
                        }
                    }
                }
            }
        }
        cur = parent;
    }
    return .{ .preserves = preserves, .nowrap = nowrap };
}

/// Checks whether a guard dominating `edge_blk` proves `phi >= step` (so `phi - step` cannot underflow).
fn hasLowerGuard(s: *const facts.Store, h: Block, phi: Id, edge_blk: Block, step_val: u64) bool {
    const f = s.f;
    var cur = edge_blk;
    for (0..16) |_| {
        if (cur == h or cur == NONE) break;
        const parent = s.tree.idom[cur];
        if (parent == NONE or !s.tree.dominates(h, parent)) break;
        if (f.predsOf(cur).len == 1 and f.predsOf(cur)[0] == parent) {
            var conds: [4]Cond = undefined;
            const nc = edgeConds(s, parent, cur, &conds);
            for (conds[0..nc]) |c| {
                if (unsignedOrder(f, c)) |ord| {
                    if (ord.great == phi) {
                        const c_val = s.of(ord.small).single() orelse continue;
                        if (ord.strict and c_val == full) continue;
                        if (c_val + @intFromBool(ord.strict) >= step_val) return true;
                    }
                } else if (step_val == 1) {
                    const cx = f.insts.get(c.id);
                    if ((cx.op == .cmp_ne and c.truth) or (cx.op == .cmp_eq and !c.truth)) {
                        const lhs = unwrapCopy(f, cx.lhs);
                        const rhs = unwrapCopy(f, cx.rhs);
                        if ((lhs == phi and s.of(rhs).single() == 0) or (rhs == phi and s.of(lhs).single() == 0)) {
                            return true;
                        }
                    }
                }
            }
        }
        cur = parent;
    }
    return false;
}

const order_walk_max: u8 = 16;
const dom_walk_max: usize = 16;
const header_phis_max: usize = 32;
const mut_leaves_max: usize = 8;
const mut_work_max: usize = 32;
const partners_max: usize = 4;
const edge_guards_max: usize = 16;
const step_fuel_max: u8 = 32;
const step_depth_max: u8 = 6;

/// True when `l` advances by 1 per iteration with invariant endpoints, and every execution of `l.body`
/// has iteration index `0 <= t < T` where `T = bound - from + inclusive` (no unchecked 0-trip latch loop).
fn canBoundBodyTrip(s: *const facts.Store, h: Block, l: Counted) bool {
    assert(l.body != NONE);
    assert(s.tree.dominates(h, l.body));
    if (l.step != 1) return false;
    if (!isInvariant(s, h, l.bound) or !isInvariant(s, h, l.from)) return false;
    if (l.ahead) {
        const req: i128 = if (l.inclusive) 0 else -1;
        if (!s.bounded(l.from, l.bound, req)) return false;
    }
    return true;
}

fn pairsAdd(f: *const F, x: ssa.Inst, a: Id, b: Id) bool {
    if (x.lhs >= f.insts.len or x.rhs >= f.insts.len) return false;
    const xl = unwrapCopy(f, x.lhs);
    const xr = unwrapCopy(f, x.rhs);
    const pa = unwrapCopy(f, a);
    const pb = unwrapCopy(f, b);
    return (xl == pa and xr == pb) or (xl == pb and xr == pa);
}

/// Returns an invariant SSA value equal to `l.bound - l.from` (when `l.from <= l.bound`), if one exists.
fn symbolicTripCount(s: *const facts.Store, h: Block, l: Counted) ?Id {
    if (s.of(l.from).single() == 0) return l.bound;
    const f = s.f;
    const pb = unwrapCopy(f, l.bound);
    const pf = unwrapCopy(f, l.from);
    if (pb < f.insts.len and s.bounded(l.from, l.bound, 0)) {
        const bx = f.insts.get(pb);
        if (bx.op == .add and bx.ty == .u64 and bx.lhs < f.insts.len and bx.rhs < f.insts.len) {
            if (unwrapCopy(f, bx.lhs) == pf and isInvariant(s, h, bx.rhs)) return bx.rhs;
            if (unwrapCopy(f, bx.rhs) == pf and isInvariant(s, h, bx.lhs)) return bx.lhs;
        }
        if (s.difference(l.bound, l.from)) |d| {
            if (isInvariant(s, h, d)) return d;
        }
    }
    return null;
}

/// True when `T <= rem` over mathematical integers, where `T = bound - from + inclusive` (when `from <= bound`).
fn fitsTrip(s: *const facts.Store, h: Block, l: Counted, rem: Id) bool {
    const incl: i128 = @intFromBool(l.inclusive);
    const from_min: i128 = s.of(l.from).umin;
    if (s.bounded(l.bound, rem, from_min - incl)) return true;
    if (symbolicTripCount(s, h, l)) |trip| {
        if (s.bounded(trip, rem, -incl)) return true;
    }
    return false;
}

/// Proves `entry + T <= bound_id <= u64::MAX` (non-wrapping) from dominating facts before `h`,
/// where `T` is the maximum body iteration count of `l`.
fn provesRoom(s: *const facts.Store, h: Block, l: Counted, entry: Id, bound_id: Id) bool {
    assert(l.step == 1);
    if (!isInvariant(s, h, entry) or !isInvariant(s, h, bound_id)) return false;
    const incl: i128 = @intFromBool(l.inclusive);
    const trip_opt = symbolicTripCount(s, h, l);
    if (trip_opt) |trip| {
        const e_max: u128 = @min(s.of(entry).umax, s.most(entry, null));
        const t_max: u128 = @min(s.of(trip).umax, s.most(trip, null));
        if (e_max + t_max + @intFromBool(l.inclusive) <= s.of(bound_id).umin) return true;
    }
    if (!s.bounded(entry, bound_id, 0)) return false;
    const f = s.f;
    // Form 1: dominating `rem = sub(bound_id, entry)` (non-underflowing by `entry <= bound_id`) with `T <= rem`.
    const p_entry = s.plain(entry);
    const p_bound = unwrapCopy(f, bound_id);
    if (p_entry < s.taken.len) {
        var rem = s.taken[p_entry];
        var steps: u8 = 0;
        while (rem != NONE and steps < order_walk_max) : (steps += 1) {
            if (s.home[rem] != h and s.tree.dominates(s.home[rem], h) and
                unwrapCopy(f, f.insts.items(.lhs)[rem]) == p_bound and fitsTrip(s, h, l, rem))
            {
                return true;
            }
            rem = s.sooner.get(rem) orelse break;
        }
    }
    // Form 2: constant `entry = c` with `T + c <= bound_id`.
    if (s.of(entry).single()) |c| {
        const from_min: i128 = s.of(l.from).umin;
        if (s.bounded(l.bound, bound_id, from_min - @as(i128, c) - incl)) return true;
        if (trip_opt) |trip| {
            if (s.bounded(trip, bound_id, -@as(i128, c) - incl)) return true;
        }
    }
    // Form 3: dominating non-wrapping `sum = add(entry, trip)` with `sum + incl <= bound_id`.
    return if (trip_opt) |trip| provesRoomBySum(s, h, entry, p_entry, trip, bound_id, incl) else false;
}

fn provesRoomBySum(
    s: *const facts.Store,
    h: Block,
    entry: Id,
    p_entry: Id,
    trip: Id,
    bound_id: Id,
    incl: i128,
) bool {
    const f = s.f;
    for ([_]Id{ entry, p_entry }, 0..) |st, si| {
        if (si == 1 and st == entry) continue;
        if (st >= s.first.len) continue;
        var next = s.first[st];
        var steps: u8 = 0;
        while (next != NONE and steps < order_walk_max) : (steps += 1) {
            const o = s.orders.items[next];
            next = o.next;
            if (o.signed or o.gap > 0 or !s.holds(o, null)) continue;
            const cand = s.plain(o.b);
            if (cand >= s.home.len or s.home[cand] == h or !s.tree.dominates(s.home[cand], h)) continue;
            const cx = f.insts.get(cand);
            if (cx.op == .add and cx.ty == .u64 and pairsAdd(f, cx, entry, trip) and s.bounded(o.b, bound_id, -incl)) {
                return true;
            }
        }
    }
    for ([_]Id{ bound_id, s.plain(bound_id) }, 0..) |en, ei| {
        if (ei == 1 and en == bound_id) continue;
        if (en >= s.last.len) continue;
        var next = s.last[en];
        var steps: u8 = 0;
        while (next != NONE and steps < order_walk_max) : (steps += 1) {
            const o = s.orders.items[next];
            next = o.before;
            if (o.signed or o.gap > -incl or !s.holds(o, null)) continue;
            const cand = s.plain(o.a);
            if (cand >= s.home.len or s.home[cand] == h or !s.tree.dominates(s.home[cand], h)) continue;
            const cx = f.insts.get(cand);
            if (cx.op == .add and cx.ty == .u64 and pairsAdd(f, cx, entry, trip)) {
                if (s.bounded(entry, cand, 0) or @as(u128, s.most(entry, null)) + s.most(trip, null) <= full) {
                    return true;
                }
            }
        }
    }
    return false;
}

fn recordCoupledBound(
    s: *facts.Store,
    l: Counted,
    phi: Id,
    entry: Id,
    bound_id: Id,
    because: facts.Because,
) !void {
    assert(l.body != NONE);
    assert(s.tree.dominates(s.block, l.body));
    try s.precede(entry, phi, 0, because);
    try s.precede(phi, bound_id, 0, because);
    try s.precedeAt(phi, bound_id, -1, l.body, because);
    try s.settle(phi, .{ .umin = s.of(entry).umin, .umax = s.most(bound_id, null) }, because);
}

/// Proves `from_id <= phi <= B` at `h` and `phi < B` in `l.body` for a coupled additive phi (`step in 0..=1`)
/// whenever dominating facts prove `from_id + T <= B` without unsigned wrap.
fn proveSymbolicCoupled(
    s: *facts.Store,
    h: Block,
    l: Counted,
    phi: Id,
    from_id: Id,
    because: facts.Because,
) !void {
    if (!canBoundBodyTrip(s, h, l)) return;
    const f = s.f;
    const p_from = s.plain(from_id);
    if (p_from < s.taken.len) {
        var rem = s.taken[p_from];
        var steps: u8 = 0;
        while (rem != NONE and steps < order_walk_max) : (steps += 1) {
            if (s.home[rem] != h and s.tree.dominates(s.home[rem], h)) {
                const bound_id = f.insts.items(.lhs)[rem];
                if (isInvariant(s, h, bound_id) and s.bounded(from_id, bound_id, 0) and fitsTrip(s, h, l, rem)) {
                    try recordCoupledBound(s, l, phi, from_id, bound_id, because);
                }
            }
            rem = s.sooner.get(rem) orelse break;
        }
    }
    const trip_opt = symbolicTripCount(s, h, l);
    if (!l.inclusive) {
        if (trip_opt) |trip| {
            for ([_]Id{ from_id, p_from }, 0..) |st, si| {
                if (si == 1 and st == from_id) continue;
                if (st >= s.first.len) continue;
                var next = s.first[st];
                var steps: u8 = 0;
                while (next != NONE and steps < order_walk_max) : (steps += 1) {
                    const o = s.orders.items[next];
                    next = o.next;
                    if (o.signed or o.gap > 0 or !s.holds(o, null)) continue;
                    const cand = s.plain(o.b);
                    if (cand >= s.home.len or s.home[cand] == h or !s.tree.dominates(s.home[cand], h)) continue;
                    const cx = f.insts.get(cand);
                    if (cx.op == .add and cx.ty == .u64 and pairsAdd(f, cx, from_id, trip)) {
                        try recordCoupledBound(s, l, phi, from_id, o.b, because);
                    }
                }
            }
        }
    }
    if (s.of(from_id).single() != null) {
        for ([_]Id{ l.bound, trip_opt orelse l.bound }, 0..) |rt, ri| {
            if (ri == 1 and rt == l.bound) continue;
            if (rt >= s.first.len) continue;
            var next = s.first[rt];
            var steps: u8 = 0;
            while (next != NONE and steps < order_walk_max) : (steps += 1) {
                const o = s.orders.items[next];
                next = o.next;
                if (o.signed or !s.holds(o, null) or !isInvariant(s, h, o.b)) continue;
                if (provesRoom(s, h, l, from_id, o.b)) {
                    try recordCoupledBound(s, l, phi, from_id, o.b, because);
                }
            }
        }
    }
}

const HeaderPhi = struct { id: Id, entry: Id };
const MutLeaf = struct { src: Block, dst: Block, sel_cond: ?Cond = null };

fn collectHeaderPhis(s: *const facts.Store, h: Block, outside: Block, out: *[header_phis_max]HeaderPhi) usize {
    const f = s.f;
    const b = f.blocks.items[h];
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    var n: usize = 0;
    var cur_phi = b.inst_start + 1;
    while (ops[cur_phi] == .phi) : (cur_phi += 1) {
        if (tys[cur_phi] != .u64 or n >= out.len) continue;
        var entry: Id = NONE;
        var back_count: usize = 0;
        var ok = true;
        for (f.phiArgsOf(cur_phi)) |arg| {
            if (s.tree.rpo_num[arg.block] == NONE) {
                ok = false;
                break;
            }
            if (!s.tree.dominates(h, arg.block)) {
                if (arg.block != outside or entry != NONE or !isInvariant(s, h, arg.value)) {
                    ok = false;
                    break;
                }
                entry = arg.value;
            } else {
                back_count += 1;
            }
        }
        if (ok and entry != NONE and back_count > 0) {
            out[n] = .{ .id = cur_phi, .entry = entry };
            n += 1;
        }
    }
    return n;
}

/// Proves conditional-invariant header phis `v` (entry `v0`) whose only mutations occur behind guards
/// contradicted by `p < v`, where coupled phi `p` (entry `e`) advances by `0..=1` on unguarded paths
/// and dominating facts prove `e + T <= v0` without unsigned wrap.
fn proveCondInvariantPhis(s: *facts.Store, h: Block, l: Counted, because: facts.Because) !void {
    if (!canBoundBodyTrip(s, h, l)) return;
    var phis: [header_phis_max]HeaderPhi = undefined;
    const n_phis = collectHeaderPhis(s, h, l.outside, &phis);
    if (n_phis < 2) return;

    for (phis[0..n_phis]) |cand| {
        if (cand.id == l.phi) continue;
        var leaves: [mut_leaves_max]MutLeaf = undefined;
        var n_leaves: usize = 0;
        if (!collectMutLeaves(s, h, l.body, cand.id, &leaves, &n_leaves) or n_leaves == 0) continue;
        var partners: [partners_max]HeaderPhi = undefined;
        const n_partners = collectGuardPartners(s, l.body, leaves[0], cand.id, phis[0..n_phis], &partners);
        for (partners[0..n_partners]) |partner| {
            if (!provesRoom(s, h, l, partner.entry, cand.entry)) continue;
            var all_guarded = true;
            for (leaves[0..n_leaves]) |leaf| {
                if (!leafDisprovedByLt(s, l.body, leaf, partner.id, cand.id)) {
                    all_guarded = false;
                    break;
                }
            }
            if (!all_guarded) continue;
            if (!hasGuardedUnitStep(s, h, l.body, partner.id, cand.id, l.phi)) continue;
            try s.equal(cand.id, cand.entry, because);
            try recordCoupledBound(s, l, partner.id, partner.entry, cand.entry, because);
            try s.precede(partner.id, cand.id, 0, because);
            try s.precedeAt(partner.id, cand.id, -1, l.body, because);
            break;
        }
    }
}

fn collectMutLeaves(
    s: *const facts.Store,
    h: Block,
    body: Block,
    v: Id,
    leaves: *[mut_leaves_max]MutLeaf,
    n_leaves: *usize,
) bool {
    const f = s.f;
    const Work = struct { src: Block, dst: Block, val: Id, sel_cond: ?Cond };
    var work: [16]Work = undefined;
    var top: usize = 0;
    for (f.phiArgsOf(v)) |arg| {
        if (!s.tree.dominates(h, arg.block)) continue;
        if (top >= work.len) return false;
        work[top] = .{ .src = arg.block, .dst = h, .val = arg.value, .sel_cond = null };
        top += 1;
    }
    for (0..mut_work_max) |_| {
        if (top == 0) return true;
        top -= 1;
        const item = work[top];
        const val = unwrapCopy(f, item.val);
        if (val == v) continue;
        if (val >= f.insts.len) return false;
        const x = f.insts.get(val);
        if (x.op == .phi) {
            const inner_blk = s.home[val];
            if (inner_blk == h or !s.tree.dominates(h, inner_blk) or x.rhs == 0 or x.rhs > 8) return false;
            for (f.phiArgsOf(val)) |inc| {
                if (s.tree.rpo_num[inc.block] == NONE or s.tree.dominates(inner_blk, inc.block)) return false;
                if (top >= work.len) return false;
                work[top] = .{ .src = inc.block, .dst = inner_blk, .val = inc.value, .sel_cond = item.sel_cond };
                top += 1;
            }
        } else if (x.op == .select and item.sel_cond == null and s.tree.dominates(body, s.home[val]) and
            (unwrapCopy(f, x.rhs) == v or unwrapCopy(f, x.aux) == v))
        {
            if (top >= work.len) return false;
            const rhs_is_v = unwrapCopy(f, x.rhs) == v;
            work[top] = .{
                .src = item.src,
                .dst = item.dst,
                .val = if (rhs_is_v) x.aux else x.rhs,
                .sel_cond = .{ .id = x.lhs, .truth = !rhs_is_v },
            };
            top += 1;
        } else {
            if (n_leaves.* >= leaves.len) return false;
            leaves[n_leaves.*] = .{ .src = item.src, .dst = item.dst, .sel_cond = item.sel_cond };
            n_leaves.* += 1;
        }
    }
    return top == 0;
}

/// If literal `c` is provably false whenever `p < v` (strict unsigned), returns `p`.
fn guardPartnerOfCond(s: *const facts.Store, c: Cond, v: Id) ?Id {
    const f = s.f;
    if (c.id >= f.insts.len) return null;
    const x = f.insts.get(c.id);
    if (x.lhs >= f.insts.len or x.rhs >= f.insts.len) return null;
    if (f.insts.items(.ty)[x.lhs] != .u64 or f.insts.items(.ty)[x.rhs] != .u64) return null;
    const lhs = unwrapCopy(f, x.lhs);
    const rhs = unwrapCopy(f, x.rhs);
    if ((x.op == .cmp_eq and c.truth) or (x.op == .cmp_ne and !c.truth)) {
        if (lhs == v and rhs != v) return rhs;
        if (rhs == v and lhs != v) return lhs;
        for ([_][2]Id{ .{ lhs, rhs }, .{ rhs, lhs } }) |pair| {
            if (s.of(pair[1]).single() == 0 and pair[0] < f.insts.len) {
                const sub_x = f.insts.get(pair[0]);
                if (sub_x.op == .sub and sub_x.ty == .u64 and unwrapCopy(f, sub_x.lhs) == v) {
                    return unwrapCopy(f, sub_x.rhs);
                }
            }
        }
        return null;
    }
    if (unsignedOrder(f, c)) |ord| {
        if (ord.small == v and ord.great != v) return ord.great;
        if (ord.small < f.insts.len) {
            const sub_x = f.insts.get(ord.small);
            if (sub_x.op == .sub and sub_x.ty == .u64 and unwrapCopy(f, sub_x.lhs) == v) {
                const rhs_c = s.of(ord.great).single() orelse return null;
                if ((!ord.strict and rhs_c == 0) or (ord.strict and rhs_c == 1)) return unwrapCopy(f, sub_x.rhs);
            }
        }
    }
    return null;
}

fn condDisprovedByLt(s: *const facts.Store, root: Cond, p: Id, v: Id) bool {
    var conds: [4]Cond = undefined;
    const nc = expandConds(s, root, &conds);
    for (conds[0..nc]) |c| {
        if (guardPartnerOfCond(s, c, v) == p) return true;
    }
    return false;
}

/// Collects conjunctive branch literals that hold along `src -> dst` and single-pred edges dominating `src`
/// inside `body`.
fn collectEdgeGuardConds(
    s: *const facts.Store,
    body: Block,
    src: Block,
    dst: Block,
    out: *[edge_guards_max]Cond,
) usize {
    const f = s.f;
    var n: usize = 0;
    if (s.tree.dominates(body, src)) {
        var conds: [4]Cond = undefined;
        const nc = edgeConds(s, src, dst, &conds);
        for (conds[0..nc]) |c| {
            if (n < out.len) {
                out[n] = c;
                n += 1;
            }
        }
    }
    var cur = src;
    for (0..dom_walk_max) |_| {
        if (cur == body or cur == NONE or n >= out.len) break;
        const parent = s.tree.idom[cur];
        if (parent == NONE or !s.tree.dominates(body, parent)) break;
        if (f.predsOf(cur).len == 1 and f.predsOf(cur)[0] == parent) {
            var conds: [4]Cond = undefined;
            const nc = edgeConds(s, parent, cur, &conds);
            for (conds[0..nc]) |c| {
                if (n < out.len) {
                    out[n] = c;
                    n += 1;
                }
            }
        }
        cur = parent;
    }
    return n;
}

fn addPartner(phis: []const HeaderPhi, cand_p: Id, v: Id, out: *[partners_max]HeaderPhi, n: *usize) void {
    if (cand_p == v or n.* >= out.len) return;
    for (out[0..n.*]) |existing| if (existing.id == cand_p) return;
    for (phis) |hp| {
        if (hp.id == cand_p) {
            out[n.*] = hp;
            n.* += 1;
            return;
        }
    }
}

fn collectGuardPartners(
    s: *const facts.Store,
    body: Block,
    leaf: MutLeaf,
    v: Id,
    phis: []const HeaderPhi,
    out: *[partners_max]HeaderPhi,
) usize {
    var n: usize = 0;
    if (leaf.sel_cond) |sc| {
        var conds: [4]Cond = undefined;
        const nc = expandConds(s, sc, &conds);
        for (conds[0..nc]) |c| {
            if (guardPartnerOfCond(s, c, v)) |p| addPartner(phis, p, v, out, &n);
        }
    }
    var guards: [edge_guards_max]Cond = undefined;
    const ng = collectEdgeGuardConds(s, body, leaf.src, leaf.dst, &guards);
    for (guards[0..ng]) |c| {
        if (guardPartnerOfCond(s, c, v)) |p| addPartner(phis, p, v, out, &n);
    }
    return n;
}

/// True when every path from `body` across `src -> dst` must pass a branch guard contradicted by `p < v`.
fn edgeDisprovedByLt(s: *const facts.Store, body: Block, src: Block, dst: Block, p: Id, v: Id) bool {
    var guards: [edge_guards_max]Cond = undefined;
    const ng = collectEdgeGuardConds(s, body, src, dst, &guards);
    for (guards[0..ng]) |c| {
        if (guardPartnerOfCond(s, c, v) == p) return true;
    }
    return false;
}

fn leafDisprovedByLt(s: *const facts.Store, body: Block, leaf: MutLeaf, p: Id, v: Id) bool {
    if (leaf.sel_cond) |sc| if (condDisprovedByLt(s, sc, p, v)) return true;
    return edgeDisprovedByLt(s, body, leaf.src, leaf.dst, p, v);
}

const StepKind = enum { skipped, zero, one };

fn joinStep(a: StepKind, b: StepKind) StepKind {
    if (a == .skipped) return b;
    if (b == .skipped) return a;
    return if (a == .one or b == .one) .one else .zero;
}

/// Verifies that every backedge path of `p` not disproved by `p < v` advances `p` by at most `+1`.
fn hasGuardedUnitStep(s: *const facts.Store, h: Block, body: Block, p: Id, v: Id, counted_phi: Id) bool {
    if (p == counted_phi) return true;
    var fuel: u8 = step_fuel_max;
    var combined: StepKind = .skipped;
    for (s.f.phiArgsOf(p)) |arg| {
        if (!s.tree.dominates(h, arg.block)) continue;
        const one = guardedStep(s, h, body, p, v, arg.block, h, arg.value, true, step_depth_max, &fuel) orelse
            return false;
        combined = joinStep(combined, one);
    }
    return combined != .skipped;
}

fn guardedSelectStep(
    s: *const facts.Store,
    h: Block,
    body: Block,
    p: Id,
    v: Id,
    src: Block,
    dst: Block,
    val: Id,
    x: ssa.Inst,
    left: u8,
    fuel: *u8,
) ?StepKind {
    const in_body = s.tree.dominates(body, s.home[val]);
    const true_dead = in_body and condDisprovedByLt(s, .{ .id = x.lhs, .truth = true }, p, v);
    const false_dead = in_body and condDisprovedByLt(s, .{ .id = x.lhs, .truth = false }, p, v);
    var combined: StepKind = .skipped;
    if (!true_dead) {
        const t = guardedStep(s, h, body, p, v, src, dst, x.rhs, false, left - 1, fuel) orelse return null;
        combined = joinStep(combined, t);
    }
    if (!false_dead) {
        const e = guardedStep(s, h, body, p, v, src, dst, x.aux, false, left - 1, fuel) orelse return null;
        combined = joinStep(combined, e);
    }
    return combined;
}

fn guardedStep(
    s: *const facts.Store,
    h: Block,
    body: Block,
    p: Id,
    v: Id,
    src: Block,
    dst: Block,
    raw_val: Id,
    check_edge: bool,
    left: u8,
    fuel: *u8,
) ?StepKind {
    if (check_edge and edgeDisprovedByLt(s, body, src, dst, p, v)) return .skipped;
    const f = s.f;
    const val = unwrapCopy(f, raw_val);
    if (val == p) return .zero;
    if (left == 0 or fuel.* == 0 or val >= f.insts.len) return null;
    fuel.* -= 1;
    const x = f.insts.get(val);
    if (x.ty != .u64) return null;
    return switch (x.op) {
        .add => blk: {
            for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
                const add_max = s.estimate(pair[1], 4).umax;
                if (add_max > 1) continue;
                const base = guardedStep(s, h, body, p, v, src, dst, pair[0], false, left - 1, fuel) orelse continue;
                if (base == .skipped) break :blk .skipped;
                if (base == .one and add_max == 1) continue;
                break :blk if (base == .one or add_max == 1) .one else .zero;
            }
            break :blk null;
        },
        .select => guardedSelectStep(s, h, body, p, v, src, dst, val, x, left, fuel),
        .phi => blk: {
            const inner_blk = s.home[val];
            if (inner_blk == h or !s.tree.dominates(h, inner_blk) or x.rhs == 0 or x.rhs > 8) return null;
            var combined: StepKind = .skipped;
            for (f.phiArgsOf(val)) |inc| {
                if (s.tree.rpo_num[inc.block] == NONE or s.tree.dominates(inner_blk, inc.block)) return null;
                const one = guardedStep(s, h, body, p, v, inc.block, inner_blk, inc.value, true, left - 1, fuel) orelse
                    return null;
                combined = joinStep(combined, one);
            }
            break :blk combined;
        },
        else => null,
    };
}
