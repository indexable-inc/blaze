//! What holds of each value at the place a pass stands. A pass walks the
//! dominator tree, enters each block, and takes back on leaving what that
//! block taught. Every fact is proved or written by the front end, and
//! keeps the reason, so that a refused or a removed check can be explained.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const bit_count = @import("bit_count.zig");
const choices = @import("choices.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Op = ssa.Op;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const math = std.math;
const ArrayList = std.ArrayList;
const mem = std.mem;
const assert = std.debug.assert;
const full = math.maxInt(u64);
const lowest = math.minInt(i64);
const highest = math.maxInt(i64);

/// The words that a value can be.
pub const Range = struct {
    umin: u64 = 0,
    umax: u64 = full,
    /// The same words, read with a sign.
    smin: i64 = lowest,
    smax: i64 = highest,
    /// Bits provably 0.
    zeros: u64 = 0,
    /// Bits provably 1.
    ones: u64 = 0,

    pub const top: Range = .{};

    pub fn exact(c: u64) Range {
        return .{ .umin = c, .umax = c, .smin = @bitCast(c), .smax = @bitCast(c), .zeros = ~c, .ones = c };
    }

    pub fn upTo(max: u64) Range {
        var r: Range = .{ .umax = max };
        r.tighten();
        return r;
    }

    pub fn within(low: i128, high: i128) Range {
        if (low < lowest or high > highest) return .top;
        var r: Range = .{ .smin = @intCast(low), .smax = @intCast(high) };
        r.tighten();
        return r;
    }

    pub fn single(r: Range) ?u64 {
        return if (r.umin == r.umax) r.umin else null;
    }

    pub fn has(r: Range, c: u64) bool {
        const signed: i64 = @bitCast(c);
        return r.umin <= c and
            c <= r.umax and
            r.smin <= signed and
            signed <= r.smax and
            c & r.zeros == 0 and
            ~c & r.ones == 0;
    }

    /// A contradiction means that the place is never reached. Claim nothing there.
    pub fn tighten(r: *Range) void {
        if (!r.agree()) r.* = .top else if (r.umin == r.umax) r.* = exact(r.umin);
    }

    /// Each reading of the words narrows the others. False if no word is left.
    fn agree(r: *Range) bool {
        // One turn carries a sign to the bits, the second the bits to the sign.
        for (0..2) |_| {
            if (r.umin > r.umax or r.smin > r.smax) return false;
            // On one side of zero both orders are the same.
            if (r.umax <= highest or r.umin > highest) {
                r.smin = @max(r.smin, @as(i64, @bitCast(r.umin)));
                r.smax = @min(r.smax, @as(i64, @bitCast(r.umax)));
            }
            if (r.smin > r.smax) return false;
            if (r.smin >= 0 or r.smax < 0) {
                r.umin = @max(r.umin, @as(u64, @bitCast(r.smin)));
                r.umax = @min(r.umax, @as(u64, @bitCast(r.smax)));
            }
            r.zeros |= if (r.umax == 0) full else ~(@as(u64, full) >> @intCast(@clz(r.umax)));
            if (r.zeros & r.ones != 0) return false;
            r.umax = @min(r.umax, ~r.zeros);
            r.umin = @max(r.umin, r.ones);
        }
        return r.umin <= r.umax and r.smin <= r.smax;
    }

    pub fn join(a: Range, b: Range) Range {
        var r = Range{
            .umin = @min(a.umin, b.umin),
            .umax = @max(a.umax, b.umax),
            .smin = @min(a.smin, b.smin),
            .smax = @max(a.smax, b.smax),
            .zeros = a.zeros & b.zeros,
            .ones = a.ones & b.ones,
        };
        r.tighten();
        return r;
    }

    pub fn meet(a: Range, b: Range) Range {
        var r = Range{
            .umin = @max(a.umin, b.umin),
            .umax = @min(a.umax, b.umax),
            .smin = @max(a.smin, b.smin),
            .smax = @min(a.smax, b.smax),
            .zeros = a.zeros | b.zeros,
            .ones = a.ones | b.ones,
        };
        r.tighten();
        return r;
    }

    pub fn eql(a: Range, b: Range) bool {
        return a.umin == b.umin and
            a.umax == b.umax and
            a.smin == b.smin and
            a.smax == b.smax and
            a.zeros == b.zeros and
            a.ones == b.ones;
    }
};

/// Why a fact holds.
pub const Because = union(enum) {
    /// The instruction, whatever its inputs are.
    operation,
    /// The front end wrote it on this definition.
    definition: Id,
    /// Control came through this branch.
    edge: struct { branch: Id, taken: bool },
    /// The counter of the loop with this header stays within its bound.
    induction: Block,
};

pub const Answer = struct { truth: bool, because: Because };

/// `a - b <= gap`, wherever `block` dominates. One that was only supposed for an edge has no block.
/// Over the integers that the words are, or that they are with a sign.
pub const Order = struct {
    a: Id,
    b: Id,
    gap: i128,
    signed: bool,
    block: ?Block,
    because: Because,
    next: u32,
    before: u32,
    active_next: u32,
    active_before: u32,
};

pub const Store = @This();
a: A,
f: *const F,
tree: *const ssa.DomInfo,
/// Block of each definition.
home: []const Block,
/// Parameter instruction ID by parameter index (`NONE` if unread).
params: []Id,
ranges: []Range,
/// The range at the definition, which later branches do not narrow.
settled: []Range,
why: []Because,
orders: ArrayList(Order) = .empty,
/// The newest order that starts at each value, and the newest that ends there.
first: []u32,
last: []u32,
/// Dominator-stack-scoped subsets of `first`/`last` unwound on `leave`/`forget` while `scoped` is true.
active_first: []u32,
active_last: []u32,
active_orders: ArrayList(u32) = .empty,
/// Bitmask over `0..8` idom steps marking single-predecessor conditional branch edges.
dom_branch_mask: []u8,
/// Monotonic fact/IR state epoch; comparisons stamped with `state_epoch` remain undecided until state changes.
state_epoch: u32 = 1,
undecided_epoch: []u32,
/// True during dominator-tree DFS walks so active-stack order lists are exact for `at == null` and non-left-sibling `at`.
scoped: bool = false,
/// The newest difference that takes each value away, and for each difference the one before it.
taken: []Id,
sooner: std.AutoHashMapUnmanaged(Id, Id) = .empty,
/// Words that a value was compared with and is not, where its range has room for them, as for the tag of an enum.
bars: ArrayList(struct { id: Id, not: u64 }) = .empty,
/// Non-constant value pairs proved unequal (`a != b`) along the current path.
ne_pairs: ArrayList(struct { a: Id, b: Id }) = .empty,
/// Signed intervals proved for sign-extended narrow integers (`asr(shl(id, shift), shift)`).
narrow: ArrayList(struct { id: Id, shift: u6, smin: i64, smax: i64 }) = .empty,
/// Unsigned products `(a, b)` proved not to overflow 64 bits (`umulh(a, b) == 0`), with optional `mul(a, b)` value.
mul_safe: ArrayList(struct { a: Id, b: Id, prod: Id }) = .empty,
/// What each input of a phi is on its edge. `null` until the walk has left that predecessor.
incoming: []?Range,
/// The arms of a `select` when its condition is false and when it is true, as its definition found them.
arms: std.AutoHashMapUnmanaged(Id, struct { of: ssa.Inst, ranges: [2]Range }) = .empty,
undo: ArrayList(Undo) = .empty,
block: Block = 0,
/// Set while a pass asks what an edge would mean, and so what is learned holds nowhere else.
supposing: bool = false,

const Undo = struct { id: Id, range: Range, because: Because };
pub const Mark = struct {
    undo: usize,
    bars: usize,
    ne_pairs: usize,
    narrow: usize,
    mul_safe: usize,
    active_orders: usize,
    block: Block,
};

pub fn init(a: A, f: *const F, tree: *const ssa.DomInfo) !Store {
    const n = f.insts.len;
    const home = try a.alloc(Block, n);
    errdefer a.free(home);
    for (f.blocks.items, 0..) |b, i| @memset(home[b.inst_start..b.inst_end], @intCast(i));
    const params = try a.alloc(Id, f.param_count);
    errdefer a.free(params);
    @memset(params, NONE);
    if (f.blocks.items.len != 0) {
        const start = f.blocks.items[0];
        const ops = f.insts.items(.op);
        const auxs = f.insts.items(.aux);
        for (start.inst_start + 1..start.inst_end) |i| {
            if (ops[i] == .param and auxs[i] < params.len) params[auxs[i]] = @intCast(i);
        }
    }
    const ranges = try a.alloc(Range, n);
    errdefer a.free(ranges);
    const settled = try a.alloc(Range, n);
    errdefer a.free(settled);
    const why = try a.alloc(Because, n);
    errdefer a.free(why);
    const first = try a.alloc(u32, n);
    errdefer a.free(first);
    const last = try a.alloc(u32, n);
    errdefer a.free(last);
    const active_first = try a.alloc(u32, n);
    errdefer a.free(active_first);
    const active_last = try a.alloc(u32, n);
    errdefer a.free(active_last);
    const undecided_epoch = try a.alloc(u32, n);
    errdefer a.free(undecided_epoch);
    const nb = f.blocks.items.len;
    const dom_branch_mask = try a.alloc(u8, nb);
    errdefer a.free(dom_branch_mask);
    const single_branch = try a.alloc(bool, nb);
    defer a.free(single_branch);
    for (0..nb) |bi| {
        const b: Block = @intCast(bi);
        if (b == 0 or tree.idom[b] == NONE) {
            single_branch[bi] = false;
            continue;
        }
        const parent = tree.idom[b];
        const preds = f.predsOf(b);
        if (preds.len == 1 and preds[0] == parent) {
            const term = f.terminator(parent);
            single_branch[bi] = term.op == .branch and term.rhs != term.aux and term.lhs < n;
        } else {
            single_branch[bi] = false;
        }
    }
    for (0..nb) |bi| {
        var mask: u8 = 0;
        var cur: Block = @intCast(bi);
        for (0..8) |step_i| {
            if (cur == 0 or cur == NONE) break;
            if (single_branch[cur]) mask |= @as(u8, 1) << @intCast(step_i);
            const parent = tree.idom[cur];
            if (parent == NONE or parent == cur) break;
            cur = parent;
        }
        dom_branch_mask[bi] = mask;
    }
    const taken = try a.alloc(Id, n);
    errdefer a.free(taken);
    const incoming = try a.alloc(?Range, f.phi_incomings.items.len);
    errdefer a.free(incoming);
    @memset(incoming, null);
    @memset(first, NONE);
    @memset(last, NONE);
    @memset(active_first, NONE);
    @memset(active_last, NONE);
    @memset(undecided_epoch, 0);
    @memset(taken, NONE);
    @memset(why, .operation);
    for (ranges, settled, 0..) |*r, *s, i| {
        r.* = if (f.insts.items(.op)[i] == .const_u64) .exact(f.constValueAt(i)) else .top;
        s.* = r.*;
    }
    return .{
        .a = a,
        .f = f,
        .tree = tree,
        .home = home,
        .params = params,
        .ranges = ranges,
        .settled = settled,
        .why = why,
        .first = first,
        .last = last,
        .active_first = active_first,
        .active_last = active_last,
        .dom_branch_mask = dom_branch_mask,
        .undecided_epoch = undecided_epoch,
        .taken = taken,
        .incoming = incoming,
    };
}

pub fn deinit(s: *Store) void {
    s.orders.deinit(s.a);
    s.active_orders.deinit(s.a);
    s.arms.deinit(s.a);
    s.bars.deinit(s.a);
    s.ne_pairs.deinit(s.a);
    s.narrow.deinit(s.a);
    s.mul_safe.deinit(s.a);
    s.undo.deinit(s.a);
    s.a.free(s.home);
    s.a.free(s.params);
    s.a.free(s.ranges);
    s.a.free(s.settled);
    s.a.free(s.why);
    s.a.free(s.first);
    s.a.free(s.last);
    s.a.free(s.active_first);
    s.a.free(s.active_last);
    s.a.free(s.dom_branch_mask);
    s.a.free(s.undecided_epoch);
    s.a.free(s.taken);
    s.sooner.deinit(s.a);
    s.a.free(s.incoming);
}

pub fn bumpEpoch(s: *Store) void {
    s.state_epoch +%= 1;
    if (s.state_epoch == 0) {
        @memset(s.undecided_epoch, 0);
        s.state_epoch = 1;
    }
}

pub fn setBlock(s: *Store, b: Block) void {
    if (s.block != b) {
        s.block = b;
        s.bumpEpoch();
    }
}

/// While walking the dominator tree in Euler-tour DFS order (`scoped`), any order already unwound by `leave`
/// belongs to a finished subtree with `tout[o.block] < tin[s.block]`, so it cannot dominate `s.block` or any
/// block `blk` with `tout[blk] >= tin[s.block]` (ancestors, descendants, loop latches, and unvisited siblings).
inline fn useActive(s: *const Store, at: ?Block) bool {
    if (!s.scoped) return false;
    const blk = at orelse return true;
    return s.tree.tout[blk] >= s.tree.tin[s.block];
}

pub fn mark(s: *const Store) Mark {
    return .{
        .undo = s.undo.items.len,
        .bars = s.bars.items.len,
        .ne_pairs = s.ne_pairs.items.len,
        .narrow = s.narrow.items.len,
        .mul_safe = s.mul_safe.items.len,
        .active_orders = s.active_orders.items.len,
        .block = s.block,
    };
}

pub fn leave(s: *Store, m: Mark) void {
    const changed = s.undo.items.len > m.undo or
        s.bars.items.len > m.bars or
        s.ne_pairs.items.len > m.ne_pairs or
        s.narrow.items.len > m.narrow or
        s.mul_safe.items.len > m.mul_safe or
        s.active_orders.items.len > m.active_orders or
        s.block != m.block;
    while (s.undo.items.len > m.undo) {
        const u = s.undo.pop().?;
        s.ranges[u.id] = u.range;
        s.why[u.id] = u.because;
    }
    while (s.active_orders.items.len > m.active_orders) {
        const idx = s.active_orders.pop().?;
        const o = s.orders.items[idx];
        assert(s.active_first[o.a] == idx);
        assert(s.active_last[o.b] == idx);
        s.active_first[o.a] = o.active_next;
        s.active_last[o.b] = o.active_before;
    }
    s.bars.shrinkRetainingCapacity(m.bars);
    s.ne_pairs.shrinkRetainingCapacity(m.ne_pairs);
    s.narrow.shrinkRetainingCapacity(m.narrow);
    s.mul_safe.shrinkRetainingCapacity(m.mul_safe);
    s.block = m.block;
    if (changed) s.bumpEpoch();
}

/// What would hold on one edge, or behind it on the next. Ends with `forget`, the inner one first.
pub const Case = struct { mark: Mark, orders: usize, inside: bool };

pub fn suppose(s: *Store) Case {
    const inside = s.supposing;
    s.supposing = true;
    // `Walk.room` admits same-block differences only while `supposing`, so transitioning changes `decide`.
    if (!inside) s.bumpEpoch();
    return .{ .mark = s.mark(), .orders = s.orders.items.len, .inside = inside };
}

pub fn forget(s: *Store, c: Case) void {
    assert(s.supposing);
    s.supposing = c.inside;
    const popped_orders = s.orders.items.len > c.orders;
    while (s.orders.items.len > c.orders) {
        const idx: u32 = @intCast(s.orders.items.len - 1);
        const o = s.orders.pop().?;
        assert(o.block == null);
        s.first[o.a] = o.next;
        s.last[o.b] = o.before;
        if (s.active_orders.items.len > c.mark.active_orders and s.active_orders.getLast() == idx) {
            _ = s.active_orders.pop();
            assert(s.active_first[o.a] == idx);
            assert(s.active_last[o.b] == idx);
            s.active_first[o.a] = o.active_next;
            s.active_last[o.b] = o.active_before;
        }
    }
    s.leave(c.mark);
    if (popped_orders or !c.inside) s.bumpEpoch();
}

pub fn of(s: *const Store, id: Id) Range {
    return if (id < s.ranges.len) s.ranges[id] else .top;
}

fn settledOf(s: *const Store, id: Id) Range {
    return if (id < s.settled.len) s.settled[id] else .top;
}

/// The one word that `id` is here. What was learned since a comparison ran may decide it now.
pub fn known(s: *const Store, id: Id) ?u64 {
    if (s.of(id).single()) |c| return c;
    if (id >= s.f.insts.len) return null;
    if (s.undecided_epoch[id] == s.state_epoch) return null;
    const x = s.f.insts.get(id);
    if (!x.op.isCompare()) return null;
    if (s.decide(x.op, x.lhs, x.rhs)) |v| return @intFromBool(v);
    if (s.overflowTest(x)) |test_| if (s.overflows(test_)) |v| return @intFromBool(v == test_.truth);
    return null;
}

/// Like `known`, stamping undecided comparisons with `state_epoch` so repeated queries in the same fact state
/// avoid re-running `decide`.
pub fn knownCached(s: *Store, id: Id) ?u64 {
    if (s.known(id)) |c| return c;
    if (id < s.undecided_epoch.len and s.f.insts.items(.op)[id].isCompare()) {
        s.undecided_epoch[id] = s.state_epoch;
    }
    return null;
}

/// The range of a value whose definition the walk may not have reached, or did before it learned more, from what it is
/// made of.
pub fn estimate(s: *const Store, id: Id, left: u8) Range {
    const now = s.of(id);
    if (left == 0 or !s.word(id)) return now;
    const x = s.f.insts.get(id);
    if (x.op.isCompare()) return if (s.known(id)) |c| .exact(c) else now.meet(.upTo(1));
    if (x.op == .lsr and s.known(x.rhs) == 56) {
        if (bit_count.init(s.f).count(id)) |n| {
            if (n.wide) {
                // The steps in between are more than anyone wants to walk.
                if (s.estimate(n.src, left - 1).single()) |c| return .exact(switch (n.kind) {
                    .ones => @popCount(c),
                    .leading => @clz(c),
                    .trailing => @ctz(c),
                });
            }
        }
    }
    if (x.op.operands() == .pair and x.op.isPureValue() and !s.wide(x))
        return now.meet(arithmetic(x.op, s.estimate(x.lhs, left - 1), s.estimate(x.rhs, left - 1)));
    if (x.op == .select) {
        if (s.known(x.lhs)) |c| return now.meet(s.estimate(if (c != 0) x.rhs else x.aux, left - 1));
        return now.meet(s.estimate(x.rhs, left - 1).join(s.estimate(x.aux, left - 1)));
    }
    if (x.op == .phi) return now;
    return now.meet(s.transfer(id));
}

/// Whether the whole register is the value. Narrower types may leave anything above it.
fn word(s: *const Store, id: Id) bool {
    if (id >= s.f.insts.len) return false;
    const ty = s.f.insts.items(.ty)[id];
    return ty == .u64 or ty == .ptr or ty == .i1;
}

pub fn learn(s: *Store, id: Id, r: Range, because: Because) !void {
    var at = id;
    // A pointer and its address are one word under two names, and so is a copy.
    for (0..8) |_| {
        if (!s.word(at)) return;
        const old = s.ranges[at];
        const new = old.meet(r);
        if (!new.eql(old)) {
            try s.undo.append(s.a, .{ .id = at, .range = old, .because = s.why[at] });
            s.ranges[at] = new;
            s.why[at] = because;
            s.bumpEpoch();
            try s.recordNarrowSigned(at, new);
        }
        const op = s.f.insts.items(.op)[at];
        if (op != .copy and op != .reinterpret) return;
        at = s.f.insts.items(.lhs)[at];
    }
}

/// If `at` is `asr(shl(src, k), k)` (sign-extension of a narrow signed integer), remember its narrowed
/// signed interval on `src` (and through any redundant low-bit mask) so signed overflow checks on `src`
/// can prove safety when `src` is stored zero-extended in a 64-bit register.
fn recordNarrowSigned(s: *Store, at: Id, r: Range) !void {
    const x = s.f.insts.get(at);
    if (x.op != .asr or s.wide(x)) return;
    const by = s.settledOf(x.rhs).single() orelse return;
    if (by == 0 or by >= 64 or x.lhs >= s.f.insts.len) return;
    const up = s.f.insts.get(x.lhs);
    if (up.op != .shl or s.wide(up) or s.settledOf(up.rhs).single() != by) return;
    const sh: u6 = @intCast(by);
    const bound = @as(i128, 1) << @intCast(63 - sh);
    if (r.smin < -bound or r.smax >= bound) return;
    if (r.smin <= -bound and r.smax >= bound - 1) return;
    const src = s.plain(up.lhs);
    try s.narrow.append(s.a, .{ .id = src, .shift = sh, .smin = r.smin, .smax = r.smax });
    const mask: u64 = @as(u64, full) >> sh;
    if (checks.made(s.f, src, .bit_and)) |masked| {
        const inner = if (s.settledOf(masked.rhs).single() == mask)
            masked.lhs
        else if (s.settledOf(masked.lhs).single() == mask)
            masked.rhs
        else
            return;
        try s.narrow.append(s.a, .{ .id = s.plain(inner), .shift = sh, .smin = r.smin, .smax = r.smax });
    }
}

/// The definition of `id` runs now. What an earlier walk settled stays true.
pub fn define(s: *Store, id: Id) !void {
    if (!s.word(id)) return;
    const x = s.f.insts.get(id);
    if (x.op.isCompare()) {
        // Every comparison produces 0 or 1; settling `[0, 1]` before `transfer` ensures `decide` evaluates
        // against the post-definition state so self-feeding loop phis see `[0, 1]` and epoch stamping stays exact.
        try s.learn(id, .upTo(1), .operation);
        if (!s.supposing) {
            const base_settled = s.settled[id].meet(s.ranges[id]);
            if (!base_settled.eql(s.settled[id])) {
                s.settled[id] = base_settled;
                s.bumpEpoch();
            }
        }
    }
    const eval_epoch = s.state_epoch;
    try s.learn(id, s.transfer(id), .operation);
    if (x.op == .select and !s.supposing) {
        try s.learn(id, try s.chosen(id, x), .operation);
        try s.rememberSelect(id, x);
    }
    const next_settled = s.settled[id].meet(s.ranges[id]);
    if (!next_settled.eql(s.settled[id])) {
        s.settled[id] = next_settled;
        s.bumpEpoch();
    }
    if (x.op.isCompare() and !s.supposing) {
        if (s.of(id).single()) |c| {
            try s.assume(id, c != 0, .operation);
        } else if (s.state_epoch == eval_epoch) {
            s.undecided_epoch[id] = eval_epoch;
        }
    }
    try s.remember(id, x);
    if (x.op == .add and !s.supposing and x.ty == .u64 and s.word(x.lhs) and s.word(x.rhs)) {
        if (s.boundedMulAdd(x.lhs, x.rhs)) |info| {
            try s.precede(id, info.prod, -1, .operation);
            try s.precede(info.mul_side, id, 0, .operation);
        }
    }
    if (x.op == .sub and !s.supposing and !s.wide(x) and s.word(x.rhs) and s.of(x.rhs).single() == null) {
        const rhs_base = s.plain(x.rhs);
        if (s.taken[rhs_base] != id) {
            const entry = try s.sooner.getOrPut(s.a, id);
            if (entry.found_existing) return;
            entry.value_ptr.* = s.taken[rhs_base];
            s.taken[rhs_base] = id;
            s.bumpEpoch();
        }
    }
}

/// Records `min(a, b) <= a, b` and `a, b <= max(a, b)` (unsigned and signed) as difference orders so
/// transitive bounds checks through `n.min(slice.len())` or `a.max(b)` need no extra walk.
fn rememberSelect(s: *Store, id: Id, x: ssa.Inst) !void {
    if (s.wide(x) or x.lhs >= s.f.insts.len or !s.word(x.rhs) or !s.word(x.aux)) return;
    const c = s.f.insts.get(x.lhs);
    const signed = switch (c.op) {
        .cmp_ult, .cmp_ule => false,
        .cmp_lt, .cmp_le => true,
        else => return,
    };
    const cl = s.plain(c.lhs);
    const cr = s.plain(c.rhs);
    const r = s.plain(x.rhs);
    const a = s.plain(x.aux);
    if (cl == r and cr == a) {
        if (!s.ordered(id, x.rhs, 0, signed, s.block)) try s.order(id, x.rhs, 0, signed, .operation);
        if (!s.ordered(id, x.aux, 0, signed, s.block)) try s.order(id, x.aux, 0, signed, .operation);
    } else if (cl == a and cr == r) {
        if (!s.ordered(x.rhs, id, 0, signed, s.block)) try s.order(x.rhs, id, 0, signed, .operation);
        if (!s.ordered(x.aux, id, 0, signed, s.block)) try s.order(x.aux, id, 0, signed, .operation);
    }
}

/// What a sum or a difference is to its base, if it cannot wrap here and later nobody could tell: that a branch
/// let control come to the definition is true wherever the value is read.
fn remember(s: *Store, id: Id, x: ssa.Inst) !void {
    if ((x.op != .add and x.op != .sub and x.op != .gep) or
        s.supposing or s.wide(x) or !s.word(x.lhs) or !s.word(x.rhs)) return;
    if (s.shiftOf(id, x, s.block) != null) return;
    if (s.shiftOf(id, x, null)) |sh| {
        if (!s.ordered(id, sh.base, sh.step, false, null)) try s.precede(id, sh.base, sh.step, .operation);
        if (!s.ordered(sh.base, id, -sh.step, false, null)) try s.precede(sh.base, id, -sh.step, .operation);
        return;
    }
    if (x.op == .sub and !s.fits(id, x, s.block) and s.fits(id, x, null)) {
        const gap = -@as(i128, s.of(x.rhs).umin);
        if (!s.ordered(id, x.lhs, gap, false, null)) try s.precede(id, x.lhs, gap, .operation);
    }
}

/// A proof about a definition as such, for all places below it.
pub fn settle(s: *Store, id: Id, r: Range, because: Because) !void {
    if (!s.word(id)) return;
    try s.learn(id, r, because);
    const next_settled = s.settled[id].meet(r);
    if (!next_settled.eql(s.settled[id])) {
        s.settled[id] = next_settled;
        s.bumpEpoch();
    }
}

pub fn precede(s: *Store, x: Id, y: Id, gap: i128, because: Because) !void {
    return s.orderAt(x, y, gap, false, s.block, because);
}

pub fn precedeAt(s: *Store, x: Id, y: Id, gap: i128, at: Block, because: Because) !void {
    assert(s.tree.dominates(s.block, at));
    return s.orderAt(x, y, gap, false, at, because);
}

fn order(s: *Store, x: Id, y: Id, gap: i128, signed: bool, because: Because) !void {
    return s.orderAt(x, y, gap, signed, s.block, because);
}

fn orderAt(s: *Store, x: Id, y: Id, gap: i128, signed: bool, at: Block, because: Because) !void {
    if (x == y or !s.word(x) or !s.word(y)) return;
    const ops = s.f.insts.items(.op);
    if (ops[x] == .const_u64 and ops[y] == .const_u64) return;
    const place = if (s.supposing) null else at;
    // Skip recent equal-or-weaker duplicates so repeated checks do not starve `Walk.fuel` or hide older orders.
    var next = s.first[x];
    var steps: u8 = 0;
    while (next != NONE and steps < 16) : (steps += 1) {
        const o = s.orders.items[next];
        next = o.next;
        if (o.b == y and o.gap <= gap and o.signed == signed and s.holds(o, place)) return;
    }
    try s.orders.ensureUnusedCapacity(s.a, 1);
    if (s.scoped) try s.active_orders.ensureUnusedCapacity(s.a, 1);
    const idx: u32 = @intCast(s.orders.items.len);
    const active_next = if (s.scoped) s.active_first[x] else NONE;
    const active_before = if (s.scoped) s.active_last[y] else NONE;
    s.orders.appendAssumeCapacity(.{
        .a = x,
        .b = y,
        .gap = gap,
        .signed = signed,
        .block = place,
        .because = because,
        .next = s.first[x],
        .before = s.last[y],
        .active_next = active_next,
        .active_before = active_before,
    });
    s.first[x] = idx;
    s.last[y] = idx;
    if (s.scoped) {
        s.active_orders.appendAssumeCapacity(idx);
        s.active_first[x] = idx;
        s.active_last[y] = idx;
    }
    s.bumpEpoch();
}

/// Control passes a branch on `id`, so this is what it was. Follows the
/// condition back to the values that it tested.
pub fn assume(s: *Store, id: Id, truth: bool, because: Because) !void {
    var list: [16]struct { id: Id, truth: bool } = undefined;
    list[0] = .{ .id = id, .truth = truth };
    var n: usize = 1;
    // Each step looks at one operand of the last, and SSA has no cycle without a phi.
    for (0..32) |_| {
        if (n == 0) return;
        n -= 1;
        const at = list[n];
        if (!s.word(at.id)) continue;
        if (at.truth) {
            if (s.of(at.id).umax == 1) {
                try s.learn(at.id, .exact(1), because);
            } else {
                try s.learn(at.id, .{ .umin = 1 }, because);
            }
        } else try s.learn(at.id, .exact(0), because);
        const x = s.f.insts.get(at.id);
        if (s.overflow(x)) |test_| {
            if (test_.truth != at.truth) {
                // The integers gave this word.
                const low, const high = ends(test_.of.op, s.of(test_.of.a), s.of(test_.of.b));
                if (low <= highest and high >= lowest) {
                    try s.learn(test_.of.result, .within(@max(low, lowest), @min(high, highest)), because);
                }
            }
        }
        if (n + 2 > list.len) continue;
        switch (x.op) {
            .copy, .reinterpret => if (s.word(x.lhs)) {
                list[n] = .{ .id = x.lhs, .truth = at.truth };
                n += 1;
            },
            .bit_and, .bit_or => if ((x.op == .bit_and) == at.truth and
                s.of(x.lhs).umax <= 1 and
                s.of(x.rhs).umax <= 1)
            {
                list[n] = .{ .id = x.lhs, .truth = at.truth };
                list[n + 1] = .{ .id = x.rhs, .truth = at.truth };
                n += 2;
            },
            .bit_xor => if (s.of(x.lhs).umax <= 1 and s.of(x.rhs).single() == 1) {
                list[n] = .{ .id = x.lhs, .truth = !at.truth };
                n += 1;
            },
            .select => if (s.arm(at.id, if (at.truth) .{ .umin = 1 } else .exact(0))) |taken| {
                list[n] = .{ .id = x.lhs, .truth = taken };
                n += 1;
            },
            .cmp_eq, .cmp_ne => if (s.flag(x)) |test_| {
                list[n] = .{ .id = test_.id, .truth = test_.truth == at.truth };
                n += 1;
            } else if ((x.op == .cmp_eq) == at.truth) {
                try s.equal(x.lhs, x.rhs, because);
                for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
                    const c = s.of(pair[1]).single() orelse continue;
                    if (s.f.insts.items(.op)[pair[0]] == .select) {
                        if (s.arm(pair[0], .exact(c))) |taken| {
                            list[n] = .{ .id = s.f.insts.items(.lhs)[pair[0]], .truth = taken };
                            n += 1;
                            break;
                        }
                    }
                }
            } else try s.unequal(x.lhs, x.rhs, because),
            .cmp_ult, .cmp_ule => {
                const strict = (x.op == .cmp_ult) == at.truth;
                const small = if (at.truth) x.lhs else x.rhs;
                const great = if (at.truth) x.rhs else x.lhs;
                try s.less(small, great, strict, because);
                for ([_]Id{ small, great }) |side| {
                    try s.moved(side, because);
                    const ps = s.plain(side);
                    if (s.word(ps) and s.f.insts.items(.op)[ps] == .select) {
                        if (s.arm(ps, s.of(side))) |taken| {
                            const sel = s.f.insts.get(ps);
                            const arm_val = if (taken) sel.rhs else sel.aux;
                            if (n < list.len and s.word(sel.lhs)) {
                                list[n] = .{ .id = sel.lhs, .truth = taken };
                                n += 1;
                            }
                            try s.equal(side, arm_val, because);
                        }
                    }
                }
            },
            .cmp_lt, .cmp_le => {
                const gap = -@as(i128, @intFromBool((x.op == .cmp_lt) == at.truth));
                try s.lower(if (at.truth) x.lhs else x.rhs, if (at.truth) x.rhs else x.lhs, gap, because);
            },
            .adds_c => if (!s.wide(x) and s.word(x.lhs) and s.word(x.rhs)) {
                const l = s.of(x.lhs);
                const r = s.of(x.rhs);
                if (!at.truth) {
                    if (r.umin > 0) try s.learn(x.lhs, .upTo(full - r.umin), because);
                    if (l.umin > 0) try s.learn(x.rhs, .upTo(full - l.umin), because);
                    try s.linkAddsNoCarry(at.id, x, l, r, because);
                } else {
                    if (r.umax > 0) try s.learn(x.lhs, .{ .umin = (full - r.umax) + 1 }, because);
                    if (l.umax > 0) try s.learn(x.rhs, .{ .umin = (full - l.umax) + 1 }, because);
                }
            },
            .subs_b => if (!s.wide(x)) {
                try s.less(if (at.truth) x.lhs else x.rhs, if (at.truth) x.rhs else x.lhs, at.truth, because);
                for ([_]Id{ x.lhs, x.rhs }) |side| try s.moved(side, because);
            },
            else => {},
        }
    }
}

/// The truth value behind a widened boolean or a comparison with 0 or 1.
pub fn flag(s: *const Store, x: ssa.Inst) ?struct { id: Id, truth: bool } {
    if (x.op == .reinterpret and x.ty.isInt() and s.f.insts.items(.ty)[x.lhs] == .i1)
        return .{ .id = x.lhs, .truth = true };
    if (x.op != .cmp_eq and x.op != .cmp_ne) return null;
    for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
        const c = s.of(pair[1]).single() orelse continue;
        if (c > 1 or s.settledOf(pair[0]).umax > 1) continue;
        return .{ .id = pair[0], .truth = (c == 1) == (x.op == .cmp_eq) };
    }
    return null;
}

/// Which condition the `select` `id` had, if only one arm can be in `r`.
pub fn arm(s: *const Store, id: Id, r: Range) ?bool {
    const yes = disjoint(s.armOf(id, true), r);
    const no = disjoint(s.armOf(id, false), r);
    return if (yes != no) no else null;
}

/// The range of the `select` `id` when its condition is `truth`.
pub fn armOf(s: *const Store, id: Id, truth: bool) Range {
    const x = s.f.insts.get(id);
    const now = s.of(if (truth) x.rhs else x.aux);
    const arms = s.arms.get(id) orelse return now;
    return if (std.meta.eql(arms.of, x)) now.meet(arms.ranges[@intFromBool(truth)]) else now;
}

fn disjoint(q: Range, r: Range) bool {
    return q.umax < r.umin or
        r.umax < q.umin or
        q.smax < r.smin or
        r.smax < q.smin or
        q.ones & r.zeros != 0 or
        q.zeros & r.ones != 0;
}

pub fn equal(s: *Store, x: Id, y: Id, because: Because) !void {
    const both = s.of(x).meet(s.of(y));
    if (s.word(x) and s.word(y)) {
        try s.learn(x, both, because);
        try s.learn(y, both, because);
        const before = s.bars.items.len;
        for (before -| barred_most..before) |i| {
            const one = s.bars.items[i];
            for ([_][2]Id{ .{ x, y }, .{ y, x } }) |p| {
                if (one.id == s.plain(p[0])) {
                    try s.bars.append(s.a, .{ .id = s.plain(p[1]), .not = one.not });
                    s.bumpEpoch();
                }
            }
        }
        const before_ne = s.ne_pairs.items.len;
        for (before_ne -| barred_most..before_ne) |i| {
            const one = s.ne_pairs.items[i];
            for ([_][2]Id{ .{ x, y }, .{ y, x } }) |p| {
                const src = s.plain(p[0]);
                const dst = s.plain(p[1]);
                if (src == dst) continue;
                if (one.a == src and one.b != dst) {
                    try s.ne_pairs.append(s.a, .{ .a = dst, .b = one.b });
                    s.bumpEpoch();
                }
                if (one.b == src and one.a != dst) {
                    try s.ne_pairs.append(s.a, .{ .a = one.a, .b = dst });
                    s.bumpEpoch();
                }
            }
        }
        for ([_][2]Id{ .{ x, y }, .{ y, x } }) |p| {
            if (s.threeWayExcluded(p[0])) |not_val| {
                try s.bars.append(s.a, .{ .id = s.plain(p[1]), .not = not_val });
                s.bumpEpoch();
            }
        }
    }
    try s.precede(x, y, 0, because);
    try s.precede(y, x, 0, because);
    try s.order(x, y, 0, true, because);
    try s.order(y, x, 0, true, because);
    // `v & mask == c` and `v >> k == c` tell the bits of `v`.
    for ([_][2]Id{ .{ x, y }, .{ y, x } }) |pair| {
        const c = s.of(pair[1]).single() orelse continue;
        if (!s.word(pair[0])) continue;
        const v = s.f.insts.get(pair[0]);
        if (s.wide(v)) continue;
        if (v.op == .bit_and) {
            if (s.of(v.rhs).single()) |mask| {
                try s.learn(v.lhs, .{ .zeros = mask & ~c, .ones = mask & c }, because);
            } else if (s.of(v.lhs).single()) |mask| {
                try s.learn(v.rhs, .{ .zeros = mask & ~c, .ones = mask & c }, because);
            }
        } else if (v.op == .lsr) {
            const by = s.of(v.rhs).single() orelse continue;
            if (by >= 64) continue;
            const k: u6 = @intCast(by);
            if (c > @as(u64, full) >> k) continue;
            const low_mask: u64 = if (k == 0) 0 else (@as(u64, 1) << k) - 1;
            // High bits from k up match `c`; left-shifting fills the low k bits with 0 (unconstrained in both masks).
            const high_zeros = (~c) << k;
            assert(high_zeros & low_mask == 0);
            var r: Range = .{
                .umin = c << k,
                .umax = (c << k) | low_mask,
                .zeros = high_zeros,
                .ones = c << k,
            };
            r.tighten();
            try s.learn(v.lhs, r, because);
        } else if (v.op == .umulh and c == 0) {
            const la = s.of(v.lhs);
            const lb = s.of(v.rhs);
            if (lb.umin > 0) try s.learn(v.lhs, .upTo(full / lb.umin), because);
            if (la.umin > 0) try s.learn(v.rhs, .upTo(full / la.umin), because);
            // Record relational no-overflow product `(a, b)` and any adjacent `mul(a, b)` value.
            const blk = s.f.blocks.items[s.home[pair[0]]];
            const lo = @max(blk.inst_start + 1, pair[0] -| 3);
            const hi = @min(blk.inst_end - 1, pair[0] + 4);
            var prod: Id = NONE;
            for (lo..hi) |k| {
                const m = s.f.insts.get(k);
                if (m.op == .mul and m.ty == .u64 and pairs(m, v.lhs, v.rhs)) {
                    prod = @intCast(k);
                    break;
                }
            }
            try s.mul_safe.append(s.a, .{ .a = s.plain(v.lhs), .b = s.plain(v.rhs), .prod = prod });
            s.bumpEpoch();
        }
    }
}

fn unequal(s: *Store, x: Id, y: Id, because: Because) !void {
    for ([_][2]Id{ .{ x, y }, .{ y, x } }) |pair| {
        const c = s.of(pair[1]).single() orelse continue;
        var r = s.of(pair[0]);
        if (r.umin == r.umax) continue;
        if (r.umin < c and c < r.umax and s.word(pair[0])) {
            try s.bars.append(s.a, .{ .id = s.plain(pair[0]), .not = c });
            s.bumpEpoch();
        }
        if (r.umin == c) r.umin += 1;
        if (r.umax == c) r.umax -= 1;
        const sc: i64 = @bitCast(c);
        if (r.smin == sc and r.smin < r.smax) r.smin += 1;
        if (r.smax == sc and r.smin < r.smax) r.smax -= 1;
        r.tighten();
        try s.learn(pair[0], r, because);
        // One bit that is not clear is set; `a >> k != 0` means `a >= 1 << k`.
        const v = pair[0];
        if (c != 0 or !s.word(v)) continue;
        const inst = s.f.insts.get(v);
        if (s.wide(inst)) continue;
        if (inst.op == .bit_and) {
            const mask = s.of(inst.rhs).single() orelse continue;
            if (@popCount(mask) == 1) try s.learn(inst.lhs, .{ .ones = mask, .umin = mask }, because);
        } else if (inst.op == .lsr) {
            const by = s.of(inst.rhs).single() orelse continue;
            if (by < 64) try s.learn(inst.lhs, .{ .umin = @as(u64, 1) << @intCast(by) }, because);
        }
    }
    // What gives another word than it was added to is not zero.
    for ([_][2]Id{ .{ x, y }, .{ y, x } }) |p| {
        if (!s.word(p[0])) continue;
        const v = s.f.insts.get(p[0]);
        if (v.op != .add and v.op != .gep or s.wide(v)) continue;
        if (v.lhs == p[1]) try s.learn(v.rhs, .{ .umin = 1 }, because);
        // Either of two values may be the one that was added.
        if (v.op == .add and v.rhs == p[1]) try s.learn(v.lhs, .{ .umin = 1 }, because);
    }
    // Different and in order is strictly in order.
    for ([_][2]Id{ .{ x, y }, .{ y, x } }) |p| if (s.bounded(p[0], p[1], 0)) try s.less(p[0], p[1], true, because);
    if (s.word(x) and s.word(y) and s.of(x).single() == null and s.of(y).single() == null) {
        const px = s.plain(x);
        const py = s.plain(y);
        if (px != py) {
            try s.ne_pairs.append(s.a, .{ .a = px, .b = py });
            s.bumpEpoch();
        }
    }
}

/// How many of the newest are looked at.
const barred_most = 64;

fn hasExplicitBar(s: *const Store, id: Id, c: u64) bool {
    for (s.bars.items[s.bars.items.len -| barred_most..]) |one| if (one.id == id and one.not == c) return true;
    return false;
}

fn areUnequal(s: *const Store, x: Id, y: Id) bool {
    if (!s.word(x) or !s.word(y)) return false;
    const a = s.plain(x);
    const b = s.plain(y);
    if (a == b) return false;
    if (disjoint(s.of(x), s.of(y)) or disjoint(s.of(a), s.of(b))) return true;
    if (s.of(x).single()) |c| if (s.hasExplicitBar(b, c)) return true;
    if (s.of(y).single()) |c| if (s.hasExplicitBar(a, c)) return true;
    if (s.bounded(x, y, -1) or s.bounded(y, x, -1)) return true;
    if ((a != x or b != y) and (s.bounded(a, b, -1) or s.bounded(b, a, -1))) return true;
    for (s.ne_pairs.items[s.ne_pairs.items.len -| barred_most..]) |pair| {
        if ((pair.a == a and pair.b == b) or (pair.a == b and pair.b == a)) return true;
    }
    return false;
}

/// If `id` is a materialized three-way comparison `(a < b) - (b < a)` (with optional mask,
/// sign-extension, or negation wrappers) whose operands are known unequal along this path,
/// returns its unique equality sentinel whenever it differs from both ordered outcomes.
fn threeWayExcluded(s: *const Store, id: Id) ?u64 {
    const Wrap = union(enum) { mask: u64, sext: u6, neg };
    var wraps: [4]Wrap = undefined;
    var n_wraps: usize = 0;
    var v = s.plain(id);
    const ops = s.f.insts.items(.op);
    const tys = s.f.insts.items(.ty);
    const lhs = s.f.insts.items(.lhs);
    const rhs = s.f.insts.items(.rhs);
    while (n_wraps < wraps.len and v < ops.len and tys[v] == .u64) {
        switch (ops[v]) {
            .bit_and => {
                if (s.of(rhs[v]).single()) |m| {
                    wraps[n_wraps] = .{ .mask = m };
                    n_wraps += 1;
                    v = s.plain(lhs[v]);
                } else if (s.of(lhs[v]).single()) |m| {
                    wraps[n_wraps] = .{ .mask = m };
                    n_wraps += 1;
                    v = s.plain(rhs[v]);
                } else break;
            },
            .asr => {
                const by = s.of(rhs[v]).single() orelse break;
                const up = s.plain(lhs[v]);
                if (up >= ops.len or ops[up] != .shl or tys[up] != .u64) break;
                const sh = s.of(rhs[up]).single() orelse break;
                const k: u6 = @intCast(by & 63);
                if (k == 0 or k != @as(u6, @intCast(sh & 63))) break;
                wraps[n_wraps] = .{ .sext = k };
                n_wraps += 1;
                v = s.plain(lhs[up]);
            },
            .sub => {
                if (lhs[v] < ops.len and ops[lhs[v]] == .const_u64 and s.f.constValueAt(lhs[v]) == 0) {
                    wraps[n_wraps] = .neg;
                    n_wraps += 1;
                    v = s.plain(rhs[v]);
                } else break;
            },
            else => break,
        }
    }
    if (v >= ops.len or ops[v] != .sub or tys[v] != .u64) return null;
    const c0 = lhs[v];
    const c1 = rhs[v];
    if (c0 >= ops.len or c1 >= ops.len) return null;
    const op0 = ops[c0];
    if (op0 != ops[c1]) return null;
    switch (op0) {
        .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le => {},
        else => return null,
    }
    const a = lhs[c0];
    const b = rhs[c0];
    if (a >= ops.len or b >= ops.len) return null;
    if ((tys[a] != .u64 and tys[a] != .ptr) or (tys[b] != .u64 and tys[b] != .ptr)) return null;
    if (lhs[c1] >= ops.len or rhs[c1] >= ops.len) return null;
    if ((tys[lhs[c1]] != .u64 and tys[lhs[c1]] != .ptr) or (tys[rhs[c1]] != .u64 and tys[rhs[c1]] != .ptr)) {
        return null;
    }
    if (s.plain(lhs[c1]) != s.plain(b) or s.plain(rhs[c1]) != s.plain(a)) return null;
    if (!s.areUnequal(a, b)) return null;
    var lt_val: u64 = 1;
    var eq_val: u64 = 0;
    var gt_val: u64 = full;
    while (n_wraps > 0) {
        n_wraps -= 1;
        const w = wraps[n_wraps];
        inline for (.{ &lt_val, &eq_val, &gt_val }) |slot| {
            slot.* = switch (w) {
                .mask => |m| slot.* & m,
                .sext => |k| @bitCast(@as(i64, @bitCast(slot.* << k)) >> k),
                .neg => 0 -% slot.*,
            };
        }
    }
    return if (eq_val != lt_val and eq_val != gt_val) eq_val else null;
}

fn barred(s: *const Store, x: Id, c: u64) bool {
    if (!s.word(x)) return false;
    const id = s.plain(x);
    if (s.hasExplicitBar(id, c)) return true;
    if (s.threeWayExcluded(id)) |not_val| if (not_val == c) return true;
    // A signed interval can straddle zero. From its start, the distance to the
    // first value with low bits c is (c - start) modulo (mask + 1).
    const bits = checks.made(s.f, id, .bit_and) orelse return false;
    for ([_][2]Id{ .{ bits.lhs, bits.rhs }, .{ bits.rhs, bits.lhs } }) |pair| {
        const mask = s.of(pair[1]).single() orelse continue;
        if (mask & (mask +% 1) != 0) continue;
        const range = s.of(pair[0]);
        const start: u64 = @bitCast(range.smin);
        const span = @as(u64, @bitCast(range.smax)) -% start;
        if ((c -% start) & mask > span) return true;
    }
    return false;
}

/// `v - 48 <= 9` says that `v` is from 48 to 57: the range of a word that is another one moved by a constant is that
/// one's too, moved back, if it does not go around the end.
fn moved(s: *Store, id: Id, because: Because) !void {
    const x = s.f.insts.get(id);
    if (x.op != .add and x.op != .sub or s.wide(x) or !s.word(x.lhs) or !s.word(x.rhs)) return;
    const by = s.of(x.rhs).single() orelse return;
    const r = s.of(id);
    const back = if (x.op == .sub) by else 0 -% by;
    if (r.umin +% back > r.umax +% back) return;
    var there: Range = .{ .umin = r.umin +% back, .umax = r.umax +% back };
    there.tighten();
    try s.learn(x.lhs, there, because);
}

fn less(s: *Store, x: Id, y: Id, strict: bool, because: Because) !void {
    if (!s.word(x) or !s.word(y)) return;
    const step: u64 = @intFromBool(strict);
    const high = s.of(y).umax;
    const low = s.of(x).umin;
    if (high >= step) try s.learn(x, .upTo(high - step), because);
    if (low <= full - step) try s.learn(y, .{ .umin = low + step }, because);
    try s.precede(x, y, -@as(i128, step), because);
    try s.checkedOrder(x, y, strict, because);
    try s.propagateAffine(x, y, step, because);
    // What is left of p without q is at least that: q is as far below p.
    if (s.remainder(y)) |v| {
        const min_rem = s.of(y).umin;
        if (min_rem > 0) {
            try s.learnShiftedOrder(v.rhs, v.lhs, -@as(i128, min_rem), because);
            const pr = s.plain(v.rhs);
            if (s.word(pr)) {
                if (s.shiftOf(pr, s.f.insts.get(pr), null)) |sh| {
                    try s.learnShiftedOrder(sh.base, v.lhs, -@as(i128, min_rem) - sh.step, because);
                }
            }
        }
    }
    if (s.remainder(x)) |v| if (s.of(x).umax <= highest) try s.precede(v.lhs, v.rhs, s.of(x).umax, because);
}

/// Links a proven-no-carry `adds_c(a, b) == 0` to an adjacent `add(a, b)` in the same block so
/// non-constant sums know `a <= sum` and `b <= sum` without wrapping.
fn linkAddsNoCarry(s: *Store, carry_id: Id, x: ssa.Inst, l: Range, r: Range, because: Because) !void {
    const blk = s.f.blocks.items[s.home[carry_id]];
    const lo = @max(blk.inst_start + 1, carry_id -| 4);
    const hi = @min(blk.inst_end - 1, carry_id + 5);
    for (lo..hi) |k| {
        const m = s.f.insts.get(k);
        if (m.op != .add or s.wide(m) or !pairs(m, x.lhs, x.rhs)) continue;
        const sum_id: Id = @intCast(k);
        if (!s.ordered(x.lhs, sum_id, -@as(i128, r.umin), false, null)) {
            try s.precede(x.lhs, sum_id, -@as(i128, r.umin), because);
        }
        if (!s.ordered(x.rhs, sum_id, -@as(i128, l.umin), false, null)) {
            try s.precede(x.rhs, sum_id, -@as(i128, l.umin), because);
        }
        if (r.single()) |c| {
            if (!s.ordered(sum_id, x.lhs, c, false, null)) try s.precede(sum_id, x.lhs, c, because);
        }
        if (l.single()) |c| {
            if (!s.ordered(sum_id, x.rhs, c, false, null)) try s.precede(sum_id, x.rhs, c, because);
        }
        return;
    }
}

/// Records `a - b <= gap` over unsigned integers and tightens `a.umax` / `b.umin` when representable.
fn learnShiftedOrder(s: *Store, a: Id, b: Id, gap: i128, because: Because) !void {
    if (!s.word(a) or !s.word(b)) return;
    const high = @as(i128, s.of(b).umax) + gap;
    if (high >= 0 and high <= full) try s.learn(a, .upTo(@intCast(high)), because);
    const low = @as(i128, s.of(a).umin) - gap;
    if (low >= 0 and low <= full) try s.learn(b, .{ .umin = @intCast(low) }, because);
    if (a != b and !s.ordered(a, b, gap, false, null)) try s.precede(a, b, gap, because);
}

/// Propagates `x - y <= -step` through proven non-wrapping constant shifts and non-wrapping sums.
fn propagateAffine(s: *Store, x: Id, y: Id, step: u64, because: Because) !void {
    const gap0: i128 = -@as(i128, step);
    var bx = s.plain(x);
    var sx: i128 = 0;
    for (0..2) |_| {
        if (!s.word(bx)) break;
        const sh = s.shiftOf(bx, s.f.insts.get(bx), null) orelse break;
        sx += sh.step;
        bx = s.plain(sh.base);
        try s.learnShiftedOrder(bx, y, gap0 - sx, because);
    }
    var by = s.plain(y);
    var sy: i128 = 0;
    for (0..2) |_| {
        if (!s.word(by)) break;
        const sh = s.shiftOf(by, s.f.insts.get(by), null) orelse break;
        sy += sh.step;
        by = s.plain(sh.base);
        try s.learnShiftedOrder(x, by, gap0 + sy, because);
    }
    if (sx != 0 and sy != 0) try s.learnShiftedOrder(bx, by, gap0 - sx + sy, because);
    const px = s.plain(x);
    if (s.word(px)) {
        const xv = s.f.insts.get(px);
        if (xv.op == .add and !s.wide(xv) and s.word(xv.lhs) and s.word(xv.rhs) and s.fits(px, xv, null)) {
            const la = s.of(xv.lhs);
            const lb = s.of(xv.rhs);
            if (la.single() == null and lb.single() == null) {
                const high = s.of(y).umax;
                const need_a: u128 = @as(u128, lb.umin) + step;
                if (high >= need_a) try s.learn(xv.lhs, .upTo(@intCast(high - need_a)), because);
                const need_b: u128 = @as(u128, la.umin) + step;
                if (high >= need_b) try s.learn(xv.rhs, .upTo(@intCast(high - need_b)), because);
            }
        }
    }
}

fn constAddOf(s: *const Store, id: Id) ?struct { base: Id, off: u64 } {
    if (!s.word(id)) return null;
    const v = s.f.insts.get(id);
    if (v.op != .add or v.ty != .u64 or !s.word(v.lhs) or !s.word(v.rhs)) return null;
    if (s.of(v.rhs).single()) |c| return .{ .base = s.plain(v.lhs), .off = c };
    if (s.of(v.lhs).single()) |c| return .{ .base = s.plain(v.rhs), .off = c };
    return null;
}

/// Unsigned wrap checks for `low < high` (`strict`) or `low <= high` (`!strict`):
/// - `a <= a +% b` (and `a < a +% b`) iff `a + b <= full` (no unsigned wrap)
/// - `(p +% c1) <= (p +% c2)` (`c1 != c2`, `d = c2 -% c1`) iff `(p +% c1) + d <= full`
/// - `(a +% b) < a` iff `a + b >= 2^64` (unsigned wrap)
/// - `(a -% b) <= a` (and `< a`) iff `b <= a` (no unsigned underflow)
fn checkedOrder(s: *Store, low: Id, high: Id, strict: bool, because: Because) !void {
    const plow = s.plain(low);
    const phigh = s.plain(high);
    const yv = s.f.insts.get(phigh);
    if (yv.op == .add and yv.ty == .u64 and s.word(yv.lhs) and s.word(yv.rhs) and
        (plow == s.plain(yv.lhs) or plow == s.plain(yv.rhs)))
    {
        if (strict) {
            const other = if (plow == s.plain(yv.lhs)) yv.rhs else yv.lhs;
            try s.learn(other, .{ .umin = 1 }, because);
        }
        const la = s.of(yv.lhs);
        const lb = s.of(yv.rhs);
        if (lb.umin > 0) try s.learn(yv.lhs, .upTo(full - lb.umin), because);
        if (la.umin > 0) try s.learn(yv.rhs, .upTo(full - la.umin), because);
        if (!s.ordered(yv.lhs, phigh, -@as(i128, lb.umin), false, null)) {
            try s.precede(yv.lhs, phigh, -@as(i128, lb.umin), because);
        }
        if (!s.ordered(yv.rhs, phigh, -@as(i128, la.umin), false, null)) {
            try s.precede(yv.rhs, phigh, -@as(i128, la.umin), because);
        }
        if (lb.single()) |c| {
            if (!s.ordered(phigh, yv.lhs, c, false, null)) try s.precede(phigh, yv.lhs, c, because);
        }
        if (la.single()) |c| {
            if (!s.ordered(phigh, yv.rhs, c, false, null)) try s.precede(phigh, yv.rhs, c, because);
        }
        const sum_min = @as(u128, la.umin) + lb.umin;
        const sum_max = @as(u128, la.umax) + lb.umax;
        if (sum_min <= full) {
            var yr: Range = .{ .umin = @intCast(sum_min), .umax = @intCast(@min(sum_max, full)) };
            yr.tighten();
            try s.learn(phigh, yr, because);
        }
    } else if (s.constAddOf(plow)) |la_off| {
        if (s.constAddOf(phigh)) |ha_off| {
            if (la_off.base == ha_off.base and la_off.off != ha_off.off) {
                const d = ha_off.off -% la_off.off;
                try s.learn(plow, .upTo(full - d), because);
                const lr = s.of(plow);
                const sum_min = @as(u128, lr.umin) + d;
                const sum_max = @as(u128, lr.umax) + d;
                if (sum_min <= full) {
                    var hr: Range = .{ .umin = @intCast(sum_min), .umax = @intCast(@min(sum_max, full)) };
                    hr.tighten();
                    try s.learn(phigh, hr, because);
                }
                if (!s.ordered(plow, phigh, -@as(i128, d), false, null)) {
                    try s.precede(plow, phigh, -@as(i128, d), because);
                }
                if (!s.ordered(phigh, plow, d, false, null)) {
                    try s.precede(phigh, plow, d, because);
                }
                // Only if `base + c1` itself cannot wrap does `base + c1 <= full - (c2 - c1)` imply `base <= full -
                // c2`.
                const base = la_off.base;
                if (la_off.off < ha_off.off and
                    (s.of(base).umax <= full - la_off.off or s.most(base, null) <= full - la_off.off or
                        s.ordered(base, plow, 0, false, null)))
                {
                    try s.learn(base, .upTo(full - ha_off.off), because);
                    if (!s.ordered(base, phigh, -@as(i128, ha_off.off), false, null)) {
                        try s.precede(base, phigh, -@as(i128, ha_off.off), because);
                    }
                    if (!s.ordered(phigh, base, ha_off.off, false, null)) {
                        try s.precede(phigh, base, ha_off.off, because);
                    }
                }
            }
        }
    }
    const xv = s.f.insts.get(plow);
    if (xv.op == .sub and xv.ty == .u64 and s.word(xv.lhs) and s.word(xv.rhs) and phigh == s.plain(xv.lhs)) {
        if (strict) try s.learn(xv.rhs, .{ .umin = 1 }, because);
        const lb = s.of(xv.rhs);
        if (!s.ordered(xv.rhs, xv.lhs, 0, false, null)) try s.precede(xv.rhs, xv.lhs, 0, because);
        if (!s.ordered(plow, xv.lhs, -@as(i128, lb.umin), false, null)) {
            try s.precede(plow, xv.lhs, -@as(i128, lb.umin), because);
        }
        if (lb.single()) |c| {
            if (!s.ordered(xv.lhs, plow, c, false, null)) try s.precede(xv.lhs, plow, c, because);
        }
    }
    if (!strict) return;
    // `low < high` with `low == add(a, b)` and `high == a` (or `b`) means `(a +% b) < a`, i.e. `a + b >= 2^64`.
    if (xv.op == .add and xv.ty == .u64 and s.word(xv.lhs) and s.word(xv.rhs) and
        (phigh == s.plain(xv.lhs) or phigh == s.plain(xv.rhs)))
    {
        const la = s.of(xv.lhs);
        const lb = s.of(xv.rhs);
        if (lb.umax > 0) try s.learn(xv.lhs, .{ .umin = (full - lb.umax) + 1 }, because);
        if (la.umax > 0) try s.learn(xv.rhs, .{ .umin = (full - la.umax) + 1 }, because);
    }
}

/// A value from before that is `p - q`.
pub fn difference(s: *const Store, p: Id, q: Id) ?Id {
    if (!s.word(q)) return null;
    const pp = s.plain(p);
    var next = s.taken[s.plain(q)];
    while (next != NONE) : (next = s.sooner.get(next).?) {
        if (s.plain(s.f.insts.items(.lhs)[next]) == pp and s.tree.dominates(s.home[next], s.block)) return next;
    }
    return null;
}

/// The difference of two values that `id` is over the integers too.
fn remainder(s: *const Store, id: Id) ?ssa.Inst {
    const pid = s.plain(id);
    if (!s.word(pid)) return null;
    const v = s.f.insts.get(pid);
    if (v.op != .sub or s.wide(v) or !s.word(v.lhs) or !s.word(v.rhs) or s.of(v.rhs).single() != null) return null;
    return if (s.bounded(v.rhs, v.lhs, 0)) v else null;
}

/// `x - y <= gap` with a sign, for a gap of 0 or -1.
fn lower(s: *Store, x: Id, y: Id, gap: i128, because: Because) !void {
    if (!s.word(x) or !s.word(y)) return;
    const high = s.of(y).smax + gap;
    const low = s.of(x).smin - gap;
    if (high >= lowest) try s.learn(x, .within(lowest, high), because);
    if (low <= highest) try s.learn(y, .within(low, highest), because);
    try s.order(x, y, gap, true, because);
}

const checks = ssa.overflow;
pub const Overflow = checks.Overflow;
const pairs = checks.pairs;

pub fn overflow(s: *const Store, x: ssa.Inst) ?checks.Test {
    // A loop or a branch that learns about a full word needs a test of that word.
    const t = s.overflowTest(x) orelse return null;
    return if (t.sign == checks.word_sign) t else null;
}

fn overflowTest(s: *const Store, x: ssa.Inst) ?checks.Test {
    if (x.op == .cmp_eq or x.op == .cmp_ne) {
        if (s.product(x.lhs, x.rhs) orelse s.product(x.rhs, x.lhs)) |prod_ovf| {
            return .{ .of = prod_ovf, .truth = x.op == .cmp_ne };
        }
    }
    const left = s.of(x.lhs);
    const right = s.of(x.rhs);
    return checks.addSub(s.f, x, left.single(), right.single(), @max(left.umax, right.umax));
}

fn product(s: *const Store, high: Id, sign: Id) ?Overflow {
    const h = checks.made(s.f, high, .smulh) orelse return null;
    const spread = checks.made(s.f, sign, .asr) orelse return null;
    if (s.of(spread.rhs).single() != 63) return null;
    const low = checks.made(s.f, spread.lhs, .mul) orelse return null;
    return if (pairs(low, h.lhs, h.rhs)) .{ .op = .mul, .a = h.lhs, .b = h.rhs, .result = spread.lhs } else null;
}

/// Tightest signed range `[smin, smax]` of `id` interpreted at width `sign` (`1 << (width - 1)`).
fn signedAt(s: *const Store, id: Id, sign: u64) ?Range {
    const r = s.of(id);
    if (sign == checks.word_sign) return r;
    const bound: i128 = sign;
    const mask = sign | (sign - 1);
    const sh: u6 = @intCast(@clz(sign));
    var smin: i64 = @intCast(-bound);
    var smax: i64 = @intCast(bound - 1);
    if (r.smin >= -bound and r.smax < bound) {
        smin = @max(smin, r.smin);
        smax = @min(smax, r.smax);
    } else if (r.umin >= sign and r.umax <= mask) {
        smin = @max(smin, @as(i64, @intCast(@as(i128, r.umin) - 2 * bound)));
        smax = @min(smax, @as(i64, @intCast(@as(i128, r.umax) - 2 * bound)));
    }
    const base = s.plain(id);
    const narrow_items = s.narrow.items;
    for (narrow_items[narrow_items.len -| barred_most..]) |one| {
        if (one.id == base and one.shift == sh) {
            smin = @max(smin, one.smin);
            smax = @min(smax, one.smax);
        }
    }
    if (smin > smax) return null;
    return .within(smin, smax);
}

/// Whether `a op b` overflows, if it is the same whenever control is here.
fn overflows(s: *const Store, t: checks.Test) ?bool {
    const a = s.signedAt(t.of.a, t.sign) orelse return null;
    const b = s.signedAt(t.of.b, t.sign) orelse return null;
    const bound: i128 = t.sign;
    const low, const high = ends(t.of.op, a, b);
    if (low >= -bound and high < bound) return false;
    return if (high < -bound or low >= bound) true else null;
}

/// The least and the most that the integers give, with a sign.
fn ends(op: Op, a: Range, b: Range) struct { i128, i128 } {
    switch (op) {
        .add => return .{ @as(i128, a.smin) + b.smin, @as(i128, a.smax) + b.smax },
        .sub => return .{ @as(i128, a.smin) - b.smax, @as(i128, a.smax) - b.smin },
        .mul => {
            var low: i128 = math.maxInt(i128);
            var high: i128 = math.minInt(i128);
            for ([_]i128{ a.smin, a.smax }) |x| {
                for ([_]i128{ b.smin, b.smax }) |y| {
                    low = @min(low, x * y);
                    high = @max(high, x * y);
                }
            }
            return .{ low, high };
        },
        else => unreachable,
    }
}

/// Whether the comparison comes out the same whenever control is here.
pub fn decide(s: *const Store, op: Op, x: Id, y: Id) ?bool {
    if (!s.word(x) or !s.word(y)) return null;
    const l = s.of(x);
    const r = s.of(y);
    switch (op) {
        .cmp_eq, .cmp_ne => {
            const same: ?bool = if (x == y)
                true
            else if (l.umin == l.umax and r.umin == r.umax)
                l.umin == r.umin
            else if (disjoint(s.of(x), r))
                false
            else
                null;
            if (same) |v| return v == (op == .cmp_eq);
            if (l.umin == l.umax and s.barred(y, l.umin) or r.umin == r.umax and s.barred(x, r.umin)) {
                return op == .cmp_ne;
            }
            if (s.areUnequal(x, y)) return op == .cmp_ne;
            if (s.bounded(x, y, 0) and s.bounded(y, x, 0)) return op == .cmp_eq;
            return null;
        },
        .cmp_ult, .cmp_ule, .subs_b => {
            const gap: i128 = if (op == .cmp_ule) 0 else -1;
            if (s.bounded(x, y, gap)) return true;
            // Not x <= y + gap is y < x - gap.
            return if (s.bounded(y, x, -1 - gap)) false else null;
        },
        .cmp_lt, .cmp_le => {
            const gap = -@as(i128, @intFromBool(op == .cmp_lt));
            if (x == y) return gap == 0;
            if (@as(i128, l.smax) - r.smin <= gap) return true;
            if (@as(i128, l.smin) - r.smax > gap) return false;
            if (s.signedBounded(x, y, gap)) return true;
            if (s.signedBounded(y, x, -1 - gap)) return false;
            // Below the sign bit both orders are the same.
            const top = @as(u64, 1) << 63;
            if (l.umax >= top or r.umax >= top) return null;
            return s.decide(if (op == .cmp_lt) .cmp_ult else .cmp_ule, x, y);
        },
        .adds_c => {
            if (@as(u128, s.most(x, null)) + s.most(y, null) <= full) return false;
            if (s.boundedMulAdd(x, y) != null) return false;
            return if (@as(u128, l.umin) + r.umin > full) true else null;
        },
        else => return null,
    }
}

/// Shows `x - y <= gap` over the integers from differences, as in Bodik,
/// Gupta and Sarkar, "ABCD" (2000): a walk from x to y along statements of
/// this form. A phi needs all its inputs, and may use itself as long as a
/// turn of the loop does not make the claim stronger.
pub fn bounded(s: *const Store, x: Id, y: Id, gap: i128) bool {
    var walk: Walk = .{ .s = s, .goal = y, .fuel = @intCast(choices.limits.proof) };
    return walk.show(x, y, gap, null, @intCast(choices.limits.reach));
}

fn signedBounded(s: *const Store, x: Id, y: Id, gap: i128) bool {
    var fuel: u8 = 32;
    return s.signedWalk(x, y, gap, 6, &fuel);
}

fn signedWalk(s: *const Store, x: Id, y: Id, gap: i128, left: u8, fuel: *u8) bool {
    if (x == y) return gap >= 0;
    if (!s.word(x) or !s.word(y)) return false;
    if (@as(i128, s.of(x).smax) - s.of(y).smin <= gap) return true;
    if (left == 0 or fuel.* == 0) return false;
    fuel.* -= 1;
    const ops = s.f.insts.items(.op);
    const use_active = s.scoped;
    if (ops[x] != .const_u64) {
        var next = if (use_active) s.active_first[x] else s.first[x];
        while (next != NONE) {
            const o = s.orders.items[next];
            next = if (use_active) o.active_next else o.next;
            if (o.signed and s.holds(o, null) and s.signedWalk(o.b, y, gap - o.gap, left - 1, fuel)) return true;
        }
    }
    if (ops[y] != .const_u64) {
        var next = if (use_active) s.active_last[y] else s.last[y];
        while (next != NONE) {
            const o = s.orders.items[next];
            next = if (use_active) o.active_before else o.before;
            if (o.signed and s.holds(o, null) and s.signedWalk(x, o.a, gap - o.gap, left - 1, fuel)) return true;
        }
    }
    return false;
}

const Walk = struct {
    s: *const Store,
    goal: Id,
    fuel: u16,
    active: [4]struct { x: Id, y: Id, gap: i128, block: Block } = undefined,
    depth: usize = 0,

    /// `at` is the block whose end is meant, null for where the pass stands.
    fn show(w: *Walk, x: Id, y: Id, gap: i128, at: ?Block, left: u8) bool {
        const s = w.s;
        if (x == y) return gap >= 0;
        if (!s.word(x) or !s.word(y)) return false;
        const here = at orelse s.block;
        for (w.active[0..w.depth]) |a| {
            if (a.x == x and a.y == y and gap >= a.gap and s.tree.dominates(a.block, here)) return true;
        }
        const l = if (at == null) s.of(x) else s.settled[x];
        const r = if (at == null) s.of(y) else s.settled[y];
        if (@as(i128, l.umax) - r.umin <= gap) return true;
        const ops = s.f.insts.items(.op);
        const y_const = ops[y] == .const_u64;
        const use_active = s.useActive(at);
        const y_last = if (y_const) NONE else if (use_active) s.active_last[y] else s.last[y];
        if (!y_const and (y_last != NONE or (at != null and s.dom_branch_mask[at.?] != 0))) {
            if (@as(i128, l.umax) - s.least(y, at) <= gap) return true;
        }
        if (at) |blk| if (s.dom_branch_mask[blk] != 0 and s.domEdgeHolds(x, y, gap, blk)) return true;
        if (left == 0 or w.fuel == 0) return false;
        w.fuel -= 1;
        if (w.cancel(x, y, gap, at, left)) return true;
        if (ops[x] != .const_u64) {
            var next = if (use_active) s.active_first[x] else s.first[x];
            while (next != NONE) {
                const o = s.orders.items[next];
                next = if (use_active) o.active_next else o.next;
                if (!o.signed and s.holds(o, at) and w.show(o.b, y, gap - o.gap, at, left - 1)) return true;
            }
        }
        var next = y_last;
        while (next != NONE) {
            const o = s.orders.items[next];
            next = if (use_active) o.active_before else o.before;
            if (!o.signed and s.holds(o, at) and w.show(x, o.a, gap - o.gap, at, left - 1)) return true;
        }
        return w.above(x, y, gap, at, left) or w.below(x, y, gap, at, left);
    }

    /// Cancels a shared addend or subtrahend/minuend between `x` and `y` when non-wrapping.
    fn cancel(w: *Walk, x: Id, y: Id, gap: i128, at: ?Block, left: u8) bool {
        const s = w.s;
        const px = s.plain(x);
        const py = s.plain(y);
        const xv = s.f.insts.get(px);
        const yv = s.f.insts.get(py);
        if (s.wide(xv) or s.wide(yv)) return false;
        if (xv.op == .add and yv.op == .add and s.word(xv.lhs) and s.word(xv.rhs) and
            s.word(yv.lhs) and s.word(yv.rhs))
        {
            // When `y = a + c` does not wrap, `x = (a +% b) <= a + b`, so `b - c <= gap`
            // implies `x - y <= (a + b) - (a + c) = b - c <= gap`.
            if (!s.fits(py, yv, at)) return false;
            const xl = s.plain(xv.lhs);
            const xr = s.plain(xv.rhs);
            const yl = s.plain(yv.lhs);
            const yr = s.plain(yv.rhs);
            if (xl == yl and w.show(xv.rhs, yv.rhs, gap, at, left - 1)) return true;
            if (xl == yr and w.show(xv.rhs, yv.lhs, gap, at, left - 1)) return true;
            if (xr == yl and w.show(xv.lhs, yv.rhs, gap, at, left - 1)) return true;
            if (xr == yr and w.show(xv.lhs, yv.lhs, gap, at, left - 1)) return true;
            return false;
        }
        if (xv.op == .sub and yv.op == .sub and s.word(xv.lhs) and s.word(xv.rhs) and
            s.word(yv.lhs) and s.word(yv.rhs) and s.fits(px, xv, at))
        {
            // When `x = a - b` does not underflow, `y = (c -% d) >= c - d` unconditionally.
            if (s.plain(xv.rhs) == s.plain(yv.rhs)) return w.show(xv.lhs, yv.lhs, gap, at, left - 1);
            if (s.plain(xv.lhs) == s.plain(yv.lhs)) return w.show(yv.rhs, xv.rhs, gap, at, left - 1);
        }
        return false;
    }

    /// From what `x` was made of.
    fn above(w: *Walk, x: Id, y: Id, gap: i128, at: ?Block, left: u8) bool {
        const s = w.s;
        const v = s.f.insts.get(x);
        if (v.op != .phi and s.wide(v)) return false;
        switch (v.op) {
            .copy => return w.show(v.lhs, y, gap, at, left),
            .add, .sub => {
                const sh = s.shiftOf(x, v, at) orelse {
                    if (v.op == .sub) {
                        return s.fits(x, v, at) and
                            w.show(v.lhs, y, gap + @as(i128, s.rangeAt(v.rhs, at).umin), at, left - 1);
                    }
                    const need = @min(gap, 0);
                    if (w.room(v, need, at, left)) |p| if (w.show(p, y, gap - need, at, left - 1)) return true;
                    if (!s.word(v.lhs) or !s.word(v.rhs)) return false;
                    // Modular unsigned addition only wraps down, so `u(a +% b) <= u(a) + u(b)` unconditionally.
                    const r_max = s.rangeAt(v.rhs, at).umax;
                    if (r_max < full and w.show(v.lhs, y, gap - @as(i128, r_max), at, left - 1)) return true;
                    const l_max = s.rangeAt(v.lhs, at).umax;
                    if (l_max < full and w.show(v.rhs, y, gap - @as(i128, l_max), at, left - 1)) return true;
                    // `a + (y - c)` is not above `y` where `a` is not above `c`: a place in what is left of a slice.
                    for ([_][2]Id{ .{ v.lhs, v.rhs }, .{ v.rhs, v.lhs } }) |pair| {
                        const part = s.f.insts.get(pair[1]);
                        if (part.op != .sub or part.ty != .u64) continue;
                        if (w.show(part.lhs, y, 0, at, left - 1) and w.show(pair[0], part.rhs, gap, at, left - 1) and
                            (s.fits(pair[1], part, at) or w.show(part.rhs, part.lhs, 0, at, left - 1))) return true;
                    }
                    return false;
                };
                return w.show(sh.base, y, gap - sh.step, at, left - 1);
            },
            .gep => {
                if (s.shiftOf(x, v, at)) |sh| return w.show(sh.base, y, gap - sh.step, at, left - 1);
                if (!s.word(v.lhs) or !s.word(v.rhs)) return false;
                const c = s.rangeAt(v.rhs, at).single() orelse return false;
                const off = c *% @as(u64, v.aux);
                return off < full and w.show(v.lhs, y, gap - @as(i128, off), at, left - 1);
            },
            .bit_and => return w.show(v.lhs, y, gap, at, left - 1) or w.show(v.rhs, y, gap, at, left - 1),
            .lsr, .udiv => return w.show(v.lhs, y, gap, at, left - 1),
            .urem => return s.settledOf(v.rhs).umin > 0 and w.show(v.rhs, y, gap + 1, at, left - 1) or
                at == null and s.of(v.rhs).umin > 0 and w.show(v.rhs, y, gap + 1, at, left - 1) or
                w.show(v.lhs, y, gap, at, left - 1),
            .select => {
                if (s.rangeAt(v.lhs, at).single()) |c| {
                    return w.show(if (c != 0) v.rhs else v.aux, y, gap, at, left - 1);
                }
                if (s.minimum(v)) return w.show(v.rhs, y, gap, at, left - 1) or w.show(v.aux, y, gap, at, left - 1);
                for ([_]bool{ true, false }) |truth| {
                    const taken = if (truth) v.rhs else v.aux;
                    const t = s.unwrapped(.sub, v.lhs, truth, taken) orelse {
                        if (w.show(taken, y, gap, at, left - 1)) continue;
                        return false;
                    };
                    if (!w.show(t.lhs, y, gap + s.settledOf(t.rhs).umin, at, left - 1)) return false;
                }
                return true;
            },
            .phi => return w.merge(x, y, gap, at, left, true),
            else => return false,
        }
    }

    /// From what `y` was made of.
    fn below(w: *Walk, x: Id, y: Id, gap: i128, at: ?Block, left: u8) bool {
        const s = w.s;
        const v = s.f.insts.get(y);
        if (v.op != .phi and s.wide(v)) return false;
        switch (v.op) {
            .copy => return w.show(x, v.lhs, gap, at, left),
            .add, .sub => {
                const sh = s.shiftOf(y, v, at) orelse {
                    if (v.op == .sub) {
                        if (!s.word(v.lhs) or !s.word(v.rhs)) return false;
                        // Modular unsigned subtraction only wraps up, so `u(a -% b) >= u(a) - u(b)` unconditionally.
                        const r_max = s.rangeAt(v.rhs, at).umax;
                        return r_max < full and w.show(x, v.lhs, gap - @as(i128, r_max), at, left - 1);
                    }
                    return (s.fits(y, v, at) or w.room(v, 0, at, left) != null) and
                        (w.show(x, v.lhs, gap + @as(i128, s.rangeAt(v.rhs, at).umin), at, left - 1) or
                            w.show(x, v.rhs, gap + @as(i128, s.rangeAt(v.lhs, at).umin), at, left - 1));
                };
                return w.show(x, sh.base, gap + sh.step, at, left - 1);
            },
            .gep => {
                if (s.shiftOf(y, v, at)) |sh| return w.show(x, sh.base, gap + sh.step, at, left - 1);
                if (!s.word(v.lhs) or !s.word(v.rhs)) return false;
                const c = s.rangeAt(v.rhs, at).single() orelse return false;
                const down = 0 -% (c *% @as(u64, v.aux));
                return down != 0 and down <= highest and w.show(x, v.lhs, gap - @as(i128, down), at, left - 1);
            },
            .select => {
                if (s.rangeAt(v.lhs, at).single()) |c| {
                    return w.show(x, if (c != 0) v.rhs else v.aux, gap, at, left - 1);
                }
                for ([_]bool{ true, false }) |truth| {
                    const taken = if (truth) v.rhs else v.aux;
                    const t = s.unwrapped(.add, v.lhs, truth, taken) orelse {
                        if (w.show(x, taken, gap, at, left - 1)) continue;
                        return false;
                    };
                    if (w.show(x, t.lhs, gap + s.settledOf(t.rhs).umin, at, left - 1)) continue;
                    if (!w.show(x, t.rhs, gap + s.settledOf(t.lhs).umin, at, left - 1)) return false;
                }
                return true;
            },
            .phi => return w.merge(x, y, gap, at, left, false),
            else => return false,
        }
    }

    /// For `v = a + b` and `need <= 0`: a `p` with `a <= p` and `b <= (p - a) + need` (or `a = p - q`
    /// with `q <= p` and `b <= q + need`). Then `a + b <= p + need <= p <= full`, so the sum cannot wrap.
    fn room(w: *Walk, v: ssa.Inst, need: i128, at: ?Block, left: u8) ?Id {
        assert(need <= 0);
        const s = w.s;
        for ([_][2]Id{ .{ v.lhs, v.rhs }, .{ v.rhs, v.lhs } }) |pair| {
            if (!s.word(pair[0])) continue;
            const p0 = s.plain(pair[0]);
            const rest = s.f.insts.get(p0);
            if (rest.op == .sub and !s.wide(rest) and s.word(rest.lhs) and s.word(rest.rhs) and
                w.show(rest.rhs, rest.lhs, 0, at, left - 1) and w.show(pair[1], rest.rhs, need, at, left - 1))
            {
                return rest.lhs;
            }
            // Those are about where the pass stands.
            if (at != null) continue;
            var next = s.taken[p0];
            while (next != NONE) : (next = s.sooner.get(next).?) {
                // An earlier walk may have met one that has not run yet here.
                const home = s.home[next];
                if (!s.tree.dominates(home, s.block) or home == s.block and !s.supposing) continue;
                const p = s.f.insts.items(.lhs)[next];
                if (w.show(p0, p, 0, at, left - 1) and w.show(pair[1], next, need, at, left - 1)) return p;
            }
        }
        return null;
    }

    const max_phi_fallback_scan: usize = 32;

    /// Finds `pred` in `args`, trying `hint` first for O(1) lookup when phis share predecessor order.
    fn phiIncoming(args: []const ssa.PhiIncoming, pred: Block, hint: usize) ?Id {
        if (hint < args.len and args[hint].block == pred) return args[hint].value;
        if (args.len > max_phi_fallback_scan) return null;
        for (args) |inc| {
            if (inc.block == pred) return inc.value;
        }
        return null;
    }

    /// True when edge facts `inc_block -> block` prove `inc_x - inc_y <= gap`.
    fn matchEdge(w: *Walk, inc_block: Block, block: Block, inc_x: Id, inc_y: Id, gap: i128, left: u8) bool {
        const s = w.s;
        var edges: [4]EdgeOrder = undefined;
        const n_edges = s.edgeOrders(inc_block, block, &edges);
        if (n_edges == 0) return false;
        const px = s.plain(inc_x);
        const py = s.plain(inc_y);
        for (edges[0..n_edges]) |e| {
            if (e.a == px and w.show(e.b, inc_y, gap - e.gap, inc_block, left - 1)) return true;
            if (e.b == py and w.show(inc_x, e.a, gap - e.gap, inc_block, left - 1)) return true;
        }
        if (n_edges > 1) {
            for (edges[0..n_edges]) |e1| {
                if (e1.a != px) continue;
                for (edges[0..n_edges]) |e2| {
                    if (e2.a == e1.b and e2.b == py and e1.gap + e2.gap <= gap) return true;
                }
            }
        }
        return false;
    }

    /// Every way into the phi's block. When both `x` and `y` are phis in that same block, matches
    /// their incoming values per predecessor edge in lockstep; otherwise the non-phi operand must
    /// strictly dominate the block so it holds one value across all incoming edges.
    fn merge(w: *Walk, x: Id, y: Id, gap: i128, at: ?Block, left: u8, from_x: bool) bool {
        const s = w.s;
        const primary = if (from_x) x else y;
        const other = if (from_x) y else x;
        const block = s.home[primary];
        if (!s.tree.dominates(block, at orelse s.block)) return false;
        const both_phi = s.home[other] == block and s.f.insts.items(.op)[other] == .phi;
        if (both_phi) {
            if (!from_x) return false;
        } else if (s.home[other] == block or !s.tree.dominates(s.home[other], block)) {
            return false;
        }
        for (w.active[0..w.depth]) |a| {
            if (a.x == x and a.y == y and a.block == block) return gap >= a.gap;
        }
        if (w.depth == w.active.len) return false;
        const pv = s.f.insts.get(primary);
        assert(pv.op == .phi);
        const p_args = s.f.phi_incomings.items[pv.lhs..][0..pv.rhs];
        var y_args: []const ssa.PhiIncoming = &.{};
        if (both_phi) {
            const yv = s.f.insts.get(y);
            assert(yv.op == .phi);
            y_args = s.f.phi_incomings.items[yv.lhs..][0..yv.rhs];
        }
        w.active[w.depth] = .{ .x = x, .y = y, .gap = gap, .block = block };
        w.depth += 1;
        defer w.depth -= 1;
        var saw_pred: usize = 0;
        for (p_args, 0..) |inc, idx| {
            if (s.tree.rpo_num[inc.block] == NONE) continue;
            saw_pred += 1;
            const inc_x, const inc_y = if (both_phi) blk: {
                const y_val = phiIncoming(y_args, inc.block, idx) orelse return false;
                break :blk .{ inc.value, y_val };
            } else if (from_x)
                .{ inc.value, y }
            else
                .{ x, inc.value };
            if (w.matchEdge(inc.block, block, inc_x, inc_y, gap, left)) continue;
            if (!w.show(inc_x, inc_y, gap, inc.block, left - 1)) return false;
        }
        if (saw_pred == 0) return false;
        if (both_phi) {
            var y_live: usize = 0;
            for (y_args) |y_inc| {
                if (s.tree.rpo_num[y_inc.block] != NONE) y_live += 1;
            }
            if (y_live != saw_pred) return false;
        }
        return true;
    }
};

/// Arithmetic on fewer bits than the register holds means something else.
fn wide(_: *const Store, v: ssa.Inst) bool {
    return v.ty != .u64 and v.ty != .ptr and v.ty != .i1;
}

fn rangeAt(s: *const Store, id: Id, at: ?Block) Range {
    return if (at == null) s.of(id) else s.settledOf(id);
}

/// The `op` that `id` is, a sum or a difference, if it is one over the integers whenever `asked` is `truth`: that is
/// how a saturating operation asks whether it has to stop at the end.
fn unwrapped(s: *const Store, op: Op, asked: Id, truth: bool, id: Id) ?ssa.Inst {
    if (!s.word(asked) or !s.word(id)) return null;
    const c = s.f.insts.get(asked);
    const v = s.f.insts.get(id);
    if (v.op != op or s.wide(v) or !s.word(v.lhs) or !s.word(v.rhs)) return null;
    // As a comparison that is false.
    const low, const high = switch (c.op) {
        .cmp_ult => if (truth) return null else .{ c.lhs, c.rhs },
        .cmp_ule => if (truth) .{ c.rhs, c.lhs } else return null,
        .adds_c => return if (!truth and op == .add and pairs(v, c.lhs, c.rhs)) v else null,
        .subs_b => return if (!truth and op == .sub and v.lhs == c.lhs and v.rhs == c.rhs) v else null,
        else => return null,
    };
    return if (if (op == .add) low == id and (high == v.lhs or high == v.rhs) else low == v.lhs and high == v.rhs)
        v
    else
        null;
}

const Shift = struct { base: Id, step: i128 };

/// The step of `v = base + step` over the integers, if one operand is a constant and the operation cannot wrap.
fn shiftOf(s: *const Store, id: Id, v: ssa.Inst, at: ?Block) ?Shift {
    if ((v.op != .add and v.op != .sub and v.op != .gep) or s.wide(v) or !s.word(v.lhs) or !s.word(v.rhs)) {
        return null;
    }
    if (v.op == .gep) {
        const c = s.rangeAt(v.rhs, at).single() orelse return null;
        const off = c *% @as(u64, v.aux);
        if (off == 0) return .{ .base = v.lhs, .step = 0 };
        return s.addShift(id, v.lhs, off, at);
    }
    if (v.op == .sub) {
        const c = s.rangeAt(v.rhs, at).single() orelse return null;
        const x = s.rangeAt(v.lhs, at);
        if (x.umin >= c or s.least(v.lhs, at) >= c or (id != NONE and s.ordered(id, v.lhs, 0, false, at))) {
            return .{ .base = v.lhs, .step = -@as(i128, c) };
        }
        return null;
    }
    const base, const c = if (s.rangeAt(v.rhs, at).single()) |c|
        .{ v.lhs, c }
    else if (s.rangeAt(v.lhs, at).single()) |c|
        .{ v.rhs, c }
    else
        return null;
    return s.addShift(id, base, c, at);
}

fn addShift(s: *const Store, id: Id, base: Id, c: u64, at: ?Block) ?Shift {
    const x = s.rangeAt(base, at);
    if (x.umax <= full - c or s.most(base, at) <= full - c or
        (id != NONE and s.ordered(base, id, 0, false, at)))
    {
        return .{ .base = base, .step = c };
    }
    // Adding 2^64 - k takes k away when `base >= k` (equivalently `id <= base` when `c != 0`).
    const down = 0 -% c;
    if (down != 0 and (x.umin >= down or s.least(base, at) >= down or
        (id != NONE and s.ordered(id, base, 0, false, at))))
    {
        return .{ .base = base, .step = -@as(i128, down) };
    }
    return null;
}

/// Whether the result is what the integers give.
fn fits(s: *const Store, id: Id, v: ssa.Inst, at: ?Block) bool {
    const l = s.rangeAt(v.lhs, at);
    const r = s.rangeAt(v.rhs, at);
    if (v.op == .add) {
        if (@as(u128, l.umax) + r.umax <= full) return true;
        if (id != NONE and (s.ordered(v.lhs, id, 0, false, at) or s.ordered(v.rhs, id, 0, false, at))) return true;
        return @as(u128, s.most(v.lhs, at)) + s.most(v.rhs, at) <= full;
    }
    if (l.umin >= r.umax) return true;
    if (v.lhs != NONE and s.ordered(v.rhs, v.lhs, 0, false, at)) return true;
    return id != NONE and v.lhs != NONE and s.ordered(id, v.lhs, 0, false, at);
}

/// The greatest that `id` can be at the end of `at` or where the pass stands, also by what it is known to be below.
pub fn most(s: *const Store, id: Id, at: ?Block) u64 {
    var fuel: u8 = 24;
    return s.mostDepth(id, at, 3, &fuel);
}

fn mostDepth(s: *const Store, id: Id, at: ?Block, depth: u8, fuel: *u8) u64 {
    var all: i128 = s.rangeAt(id, at).umax;
    if (depth == 0 or fuel.* == 0 or id >= s.first.len) return @intCast(@max(all, 0));
    fuel.* -= 1;
    const v = s.f.insts.get(id);
    if (v.op == .const_u64) return @intCast(@max(all, 0));
    if (v.op == .copy and s.word(v.lhs)) {
        all = @min(all, s.mostDepth(v.lhs, at, depth - 1, fuel));
    } else if (v.op == .sub and !s.wide(v) and s.word(v.lhs) and s.word(v.rhs)) {
        if (s.rangeAt(v.rhs, at).single()) |c| {
            if (s.rangeAt(v.lhs, at).umin >= c or s.least(v.lhs, at) >= c) {
                all = @min(all, @as(i128, s.mostDepth(v.lhs, at, depth - 1, fuel)) - c);
            }
        }
    }
    const use_active = s.useActive(at);
    var next = if (use_active) s.active_first[id] else s.first[id];
    var steps: u8 = 0;
    while (next != NONE and steps < 16 and fuel.* != 0) : (steps += 1) {
        const o = s.orders.items[next];
        next = if (use_active) o.active_next else o.next;
        if (!o.signed and s.holds(o, at)) {
            all = @min(all, @as(i128, s.mostDepth(o.b, at, depth - 1, fuel)) + o.gap);
        }
    }
    return @intCast(@max(all, 0));
}

/// The least that `id` can be there by what it is known to be above.
fn least(s: *const Store, id: Id, at: ?Block) i128 {
    if (id < s.f.insts.len and s.f.insts.items(.op)[id] == .const_u64) return s.f.constValueAt(id);
    var all: i128 = 0;
    const use_active = s.useActive(at);
    var next = if (id < s.last.len) (if (use_active) s.active_last[id] else s.last[id]) else NONE;
    while (next != NONE) {
        const o = s.orders.items[next];
        next = if (use_active) o.active_before else o.before;
        if (!o.signed and s.holds(o, at)) all = @max(all, @as(i128, s.rangeAt(o.a, at).umin) - o.gap);
    }
    if (at) |blk| {
        var mask = s.dom_branch_mask[blk];
        if (mask != 0) {
            const pid = s.plain(id);
            var cur = blk;
            while (mask != 0) : (mask >>= 1) {
                const parent = s.tree.idom[cur];
                if ((mask & 1) != 0) {
                    var edges: [4]EdgeOrder = undefined;
                    for (edges[0..s.edgeOrders(parent, cur, &edges)]) |e| {
                        if (e.b == pid) all = @max(all, @as(i128, s.settledOf(e.a).umin) - e.gap);
                    }
                }
                cur = parent;
            }
        }
    }
    return all;
}

/// True when a single-predecessor branch dominating `at` directly implies `x - y <= gap`,
/// even if the dominator-tree walk has not yet visited that branch's target block.
fn domEdgeHolds(s: *const Store, x: Id, y: Id, gap: i128, at: Block) bool {
    var mask = s.dom_branch_mask[at];
    if (mask == 0) return false;
    const px = s.plain(x);
    const py = s.plain(y);
    var cur = at;
    while (mask != 0) : (mask >>= 1) {
        const parent = s.tree.idom[cur];
        if ((mask & 1) != 0) {
            var edges: [4]EdgeOrder = undefined;
            for (edges[0..s.edgeOrders(parent, cur, &edges)]) |e| {
                if (e.a == px and e.b == py and e.gap <= gap) return true;
            }
        }
        cur = parent;
    }
    return false;
}

/// Whether a branch said just this, on every way to the end of `at` or to where the pass stands.
fn ordered(s: *const Store, x: Id, y: Id, gap: i128, signed: bool, at: ?Block) bool {
    const use_active = s.useActive(at);
    var next = if (use_active) s.active_first[x] else s.first[x];
    while (next != NONE) {
        const o = s.orders.items[next];
        next = if (use_active) o.active_next else o.next;
        if (o.b == y and o.gap <= gap and o.signed == signed and s.holds(o, at)) return true;
    }
    return false;
}

/// Whether the order was learned on every way to the end of `at`, or to where the pass stands.
pub fn holds(s: *const Store, o: Order, at: ?Block) bool {
    const block = o.block orelse return at == null;
    return s.tree.dominates(block, at orelse s.block);
}

/// `x < y ? x : y`, however it is written.
fn minimum(s: *const Store, v: ssa.Inst) bool {
    if (v.lhs >= s.f.insts.len) return false;
    const c = s.f.insts.get(v.lhs);
    if (c.op != .cmp_ult and c.op != .cmp_ule) return false;
    return c.lhs == v.rhs and c.rhs == v.aux;
}

/// Operand-independent range guaranteed by the instruction opcode itself.
pub fn opRange(f: *const F, id: Id) Range {
    if (id >= f.insts.len) return .top;
    const x = f.insts.get(id);
    if (x.ty != .u64 and x.ty != .ptr and x.ty != .i1) return .top;
    return switch (x.op) {
        .const_u64 => .exact(x.constVal()),
        .load8 => .upTo(0xff),
        .load16 => .upTo(0xffff),
        .load32 => .upTo(0xffffffff),
        // Numbers that are made from 16, 32, or 64 bytes.
        .v128, .vector => switch (ssa.VectorOp.decode(x.aux) orelse return .top) {
            .max, .min => .upTo(0xff),
            .vmask_u8x16 => if (ssa.VectorOp.isWide512(x.aux))
                .top
            else if (ssa.VectorOp.isWide(x.aux))
                .upTo(0xffff_ffff)
            else
                .upTo(0xffff),
            .vpopcnt128 => .upTo(128),
            else => .top,
        },
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        .adds_c,
        .subs_b,
        .fcmp_eq,
        .fcmp_ne,
        .fcmp_lt,
        .fcmp_le,
        => .upTo(1),
        else => .top,
    };
}

/// The range of an instruction from the ranges of its operands.
pub fn transfer(s: *const Store, id: Id) Range {
    const x = s.f.insts.get(id);
    switch (x.op) {
        .const_u64, .load8, .load16, .load32, .v128, .vector, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => return opRange(
            s.f,
            id,
        ),
        .param => return s.written(id).meet(.upTo(s.elements(x))),
        .copy => return s.of(x.lhs).meet(s.written(id)),
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .adds_c, .subs_b => {
            if (s.decide(x.op, x.lhs, x.rhs)) |v| return .exact(@intFromBool(v));
            if (s.overflowTest(x)) |test_| if (s.overflows(test_)) |v| return .exact(@intFromBool(v == test_.truth));
            return .upTo(1);
        },
        .select => return s.choice(x),
        .reinterpret => return if (x.ty == .u64 and s.f.insts.items(.ty)[x.lhs] == .f32)
            .upTo(0xffffffff)
        else if (s.word(x.lhs))
            s.of(x.lhs)
        else
            .top,
        .phi => return s.joined(x, s.home[id]).meet(s.settled[id]),
        .add, .sub, .mul, .umulh, .udiv, .urem, .sdiv, .bit_and, .bit_or, .bit_xor, .lsr, .asr, .shl => {},
        // The object is somewhere, and nothing is at address zero.
        .stack_alloc => {
            // A larger alignment is made with arithmetic (`aligned_slots.zig`).
            var r: Range = .{ .umin = 1, .zeros = @min(@max(x.rhs, 1), 16) - 1 };
            r.tighten();
            return r;
        },
        .global_addr, .str_ptr => return .{ .umin = 1 },
        .gep => {
            const base_r = s.of(x.lhs);
            if (x.aux == 0 or s.of(x.rhs).single() == 0) return base_r;
            const off_r = arithmetic(.mul, s.of(x.rhs), .exact(x.aux));
            var r = arithmetic(.add, base_r, off_r);
            if (r.umin == 0 and s.within(x.lhs, x.rhs, x.aux)) {
                r.umin = 1;
                r.tighten();
            }
            return r;
        },
        else => return .top,
    }
    if (x.ty != .u64 and x.ty != .i1 and x.ty != .ptr) return .top;
    var r = arithmetic(x.op, s.of(x.lhs), s.of(x.rhs));
    // Every bit of a word was counted.
    if (x.op == .lsr) {
        if (s.of(x.rhs).single()) |by| {
            const pattern = bit_count.init(s.f);
            if (by == 56 and pattern.source(id, u64) != null) r.umax = @min(r.umax, 64);
            if (by == 24 and pattern.source(id, u32) != null) r.umax = @min(r.umax, 32);
        }
    }
    if (x.op == .add and r.umin == 0 and (s.within(x.lhs, x.rhs, 1) or s.within(x.rhs, x.lhs, 1))) r.umin = 1;
    if (x.op == .sub and s.bounded(x.rhs, x.lhs, 0)) {
        r.umax = @min(r.umax, s.of(x.lhs).umax -| s.of(x.rhs).umin);
        if (s.bounded(x.rhs, x.lhs, -1)) r.umin = @max(r.umin, 1);
    }
    // For any power-of-two mask M = 2^k - 1, `((p +% M) & ~M) -% p == (-%p) & M <= M` for all 64-bit `p`.
    if (x.op == .sub and (x.ty == .u64 or x.ty == .ptr)) {
        if (alignSlackMask(s, x.lhs, x.rhs)) |mask| r.umax = @min(r.umax, mask);
    }
    if (x.op == .umulh or x.op == .mul) {
        if (x.op == .umulh and s.mulNoOverflow(x.lhs, x.rhs)) return .exact(0);
        const l_max = @min(s.of(x.lhs).umax, s.most(x.lhs, null));
        const r_max = @min(s.of(x.rhs).umax, s.most(x.rhs, null));
        const prod = @as(u128, l_max) * r_max;
        if (x.op == .umulh) {
            r.umax = @min(r.umax, @as(u64, @intCast(prod >> 64)));
        } else if (prod <= full) {
            r.umax = @min(r.umax, @as(u64, @intCast(prod)));
        }
    }
    r.tighten();
    return r;
}

/// If `lhs` is `((rhs +% M) & ~M)` for a power-of-two alignment mask `M = 2^k - 1`, returns `M`.
fn alignSlackMask(s: *const Store, lhs: Id, rhs: Id) ?u64 {
    if (lhs >= s.f.insts.len) return null;
    const masked = s.f.insts.get(lhs);
    if (masked.op != .bit_and or s.wide(masked)) return null;
    const base_rhs = s.plain(rhs);
    for ([_][2]Id{ .{ masked.lhs, masked.rhs }, .{ masked.rhs, masked.lhs } }) |and_pair| {
        const hi_mask = s.of(and_pair[1]).single() orelse continue;
        const m = ~hi_mask;
        if (m == 0 or m == full or (m & (m +% 1)) != 0) continue;
        if (and_pair[0] >= s.f.insts.len) continue;
        const added = s.f.insts.get(and_pair[0]);
        if (added.op != .add or s.wide(added)) continue;
        for ([_][2]Id{ .{ added.lhs, added.rhs }, .{ added.rhs, added.lhs } }) |add_pair| {
            if (s.of(add_pair[1]).single() == m and s.plain(add_pair[0]) == base_rhs) return m;
        }
    }
    return null;
}

/// True when an active dominating `umulh(a, b) == 0` proves `x * y <= a * b <= full`.
fn mulNoOverflow(s: *const Store, x: Id, y: Id) bool {
    const items = s.mul_safe.items;
    const start = items.len -| 32;
    var i = items.len;
    while (i > start) {
        i -= 1;
        const e = items[i];
        if ((s.bounded(x, e.a, 0) and s.bounded(y, e.b, 0)) or
            (s.bounded(x, e.b, 0) and s.bounded(y, e.a, 0))) return true;
    }
    return false;
}

/// Recognizes `mul(r, stride) + col` where an active dominating `umulh(a, b) == 0` with `prod = mul(a, b)` proves
/// `r < a`, `stride == b`, `col < b` (or symmetric), hence `r * b + col <= a * b - 1 = prod - 1 < 2^64`.
fn boundedMulAdd(s: *const Store, lhs: Id, rhs: Id) ?struct { prod: Id, mul_side: Id } {
    const items = s.mul_safe.items;
    if (items.len == 0) return null;
    const start = items.len -| 32;
    for ([_][2]Id{ .{ lhs, rhs }, .{ rhs, lhs } }) |pair| {
        const m_id = s.plain(pair[0]);
        if (m_id >= s.f.insts.len) continue;
        const m = s.f.insts.get(m_id);
        if (m.op != .mul or m.ty != .u64) continue;
        const col = pair[1];
        var i = items.len;
        while (i > start) {
            i -= 1;
            const e = items[i];
            if (e.prod == NONE or !s.tree.dominates(s.home[e.prod], s.block)) continue;
            if (s.of(e.a).umax == 0 or s.of(e.b).umax == 0) continue;
            for ([_][2]Id{ .{ m.lhs, m.rhs }, .{ m.rhs, m.lhs } }) |mp| {
                const r = mp[0];
                const stride = s.plain(mp[1]);
                if (stride == e.b and s.bounded(r, e.a, -1) and s.bounded(col, e.b, -1)) {
                    return .{ .prod = e.prod, .mul_side = pair[0] };
                }
                if (stride == e.a and s.bounded(r, e.b, -1) and s.bounded(col, e.a, -1)) {
                    return .{ .prod = e.prod, .mul_side = pair[0] };
                }
            }
        }
    }
    return null;
}

/// Whether `base + at * size` lies strictly within a live non-null object (slice, borrowed aggregate, stack slot,
/// string literal, or field inside a valid slice element). Such an address cannot wrap to zero.
fn within(s: *const Store, base: Id, at: Id, size: u32) bool {
    if (size == 0) return false;
    if (withinBase(s, base, at, size, 0)) return true;
    // Field offset within a valid element of a slice/object: `gep(gep(base, idx, elem_size), field, size)`.
    const root = s.plain(base);
    if (root < s.f.insts.len) {
        const x = s.f.insts.get(root);
        if (x.op == .gep and x.aux > 0) {
            const field_bytes = @as(u128, s.of(at).umax) * size;
            if (field_bytes < x.aux and withinBase(s, x.lhs, x.rhs, x.aux, field_bytes)) return true;
        }
    }
    return false;
}

fn withinBase(s: *const Store, base: Id, at: Id, size: u32, extra_bytes: u128) bool {
    if (base >= s.f.insts.len or size == 0) return false;
    // Check borrow annotations on `base` directly before peeling plain copies.
    if (s.f.borrow(base)) |proof| {
        if (withinBorrow(s, base, proof, at, size, extra_bytes)) return true;
    }
    const root = s.plain(base);
    if (root != base) {
        if (s.f.borrow(root)) |proof| {
            if (withinBorrow(s, root, proof, at, size, extra_bytes)) return true;
        }
    }
    const x = s.f.insts.get(root);
    const total_bytes = (@as(u128, s.of(at).umax) * size) +| extra_bytes;
    return switch (x.op) {
        .stack_alloc => total_bytes < x.lhs,
        .str_ptr => total_bytes < x.rhs,
        else => false,
    };
}

fn withinBorrow(s: *const Store, base: Id, proof: ssa.Borrow, at: Id, size: u32, extra_bytes: u128) bool {
    if (proof.counted) {
        if (s.f.insts.items(.op)[base] != .param) return false;
        const count = s.input(@as(u32, proof.input) + 1) orelse return false;
        if (proof.bytes == size and extra_bytes < size) return s.bounded(at, count, -1);
        // Byte offset `idx * elem_size` into a counted slice parameter.
        if (size == 1 and proof.bytes > 0 and extra_bytes < proof.bytes) {
            const at_root = s.plain(at);
            if (at_root < s.f.insts.len) {
                const mx = s.f.insts.get(at_root);
                if (mx.op == .mul and mx.ty == .u64) {
                    if (s.of(mx.rhs).single() == proof.bytes and s.bounded(mx.lhs, count, -1)) return true;
                    if (s.of(mx.lhs).single() == proof.bytes and s.bounded(mx.rhs, count, -1)) return true;
                }
            }
        }
        return false;
    }
    const whole = proof.whole();
    return whole > 0 and (@as(u128, s.of(at).umax) * size) +| extra_bytes < whole;
}

/// How many elements there are at most in the slice whose length the parameter is: no value is larger than half of
/// memory.
fn elements(s: *const Store, x: ssa.Inst) u64 {
    if (x.aux == 0) return full;
    const proof = s.f.borrow(s.input(x.aux - 1) orelse return full) orelse return full;
    return if (proof.counted) @as(u64, highest) / proof.bytes else full;
}

/// The parameter with this index, if anything reads it.
fn input(s: *const Store, index: u32) ?Id {
    if (index >= s.params.len) return null;
    const id = s.params[index];
    return if (id == NONE) null else id;
}

/// Nothing is known of a phi before every way into its block was seen, unless a proof by induction settled it.
fn joined(s: *const Store, x: ssa.Inst, block: Block) Range {
    var all: ?Range = null;
    for (s.incoming[x.lhs..][0..x.rhs], s.f.phi_incomings.items[x.lhs..][0..x.rhs]) |r, inc| {
        if (s.tree.rpo_num[inc.block] == NONE) continue;
        const asked = s.across(inc, block);
        // The branch may ask another copy of the word than the one that comes in.
        const one = if (r) |here| here.meet(asked orelse .top) else asked orelse return .top;
        all = if (all) |a| a.join(one) else one;
    }
    return all orelse .top;
}

/// What the branch at the end of `inc.block` says of the input, whoever has been there. A loop that asks before each
/// turn has the answer in every turn, and the walk comes to its header first.
fn across(s: *const Store, inc: ssa.PhiIncoming, to: Block) ?Range {
    const e = s.edge(inc.block, to) orelse return null;
    const small, const great = .{ s.settledOf(e.a), s.settledOf(e.b) };
    var r: Range = .top;
    if (e.a == s.plain(inc.value)) {
        const high = @as(i128, great.umax) + e.gap;
        if (high >= 0) r = r.meet(.upTo(@intCast(@min(high, full))));
    }
    if (e.b == s.plain(inc.value)) {
        const low = @as(i128, small.umin) - e.gap;
        if (low <= full) r = r.meet(.{ .umin = @intCast(@max(low, 0)) });
    }
    return if (r.eql(.top)) null else r;
}

const EdgeOrder = struct { a: Id, b: Id, gap: i128 };

/// The order `a - b <= gap` that a branch asks for on its way from one block to the other.
fn edge(s: *const Store, from: Block, to: Block) ?EdgeOrder {
    var edges: [4]EdgeOrder = undefined;
    return if (s.edgeOrders(from, to, &edges) != 0) edges[0] else null;
}

/// Extracts up to 4 unsigned order facts `a - b <= gap` implied by taking edge `from -> to`.
fn edgeOrders(s: *const Store, from: Block, to: Block, out: *[4]EdgeOrder) usize {
    const end = s.f.terminator(from);
    if (end.op != .branch or end.rhs == end.aux or end.lhs >= s.f.insts.len) return 0;
    if (end.rhs != to and end.aux != to) return 0;
    var work: [4]struct { id: Id, truth: bool } = undefined;
    work[0] = .{ .id = end.lhs, .truth = end.rhs == to };
    var top: usize = 1;
    var n: usize = 0;
    for (0..8) |_| {
        if (top == 0 or n >= out.len) break;
        top -= 1;
        const item = work[top];
        const id = s.plain(item.id);
        if (id >= s.f.insts.len) continue;
        const x = s.f.insts.get(id);
        if (s.flag(x)) |fl| {
            if (top < work.len) {
                work[top] = .{ .id = fl.id, .truth = fl.truth == item.truth };
                top += 1;
            }
            continue;
        }
        if (x.op == .bit_xor and s.settledOf(x.lhs).meet(opRange(s.f, x.lhs)).umax <= 1 and
            s.settledOf(x.rhs).single() == 1)
        {
            if (top < work.len) {
                work[top] = .{ .id = x.lhs, .truth = !item.truth };
                top += 1;
            }
            continue;
        }
        if ((x.op == .bit_and or x.op == .bit_or) and (x.op == .bit_and) == item.truth and
            s.settledOf(x.lhs).meet(opRange(s.f, x.lhs)).umax <= 1 and
            s.settledOf(x.rhs).meet(opRange(s.f, x.rhs)).umax <= 1)
        {
            if (top + 2 <= work.len) {
                work[top] = .{ .id = x.lhs, .truth = item.truth };
                work[top + 1] = .{ .id = x.rhs, .truth = item.truth };
                top += 2;
            }
            continue;
        }
        if (x.op != .cmp_ult and x.op != .cmp_ule) continue;
        const l = s.plain(x.lhs);
        const r = s.plain(x.rhs);
        if (!s.word(l) or !s.word(r)) continue;
        const strict = -@as(i128, @intFromBool((x.op == .cmp_ult) == item.truth));
        out[n] = if (item.truth) .{ .a = l, .b = r, .gap = strict } else .{ .a = r, .b = l, .gap = strict };
        n += 1;
    }
    return n;
}

/// The word that a copy is.
pub fn plain(s: *const Store, id: Id) Id {
    var at = id;
    for (0..8) |_| {
        if (!s.word(at) or s.f.insts.items(.op)[at] != .copy) return at;
        const from = s.f.insts.items(.lhs)[at];
        if (!s.word(from)) return at;
        at = from;
    }
    return at;
}

/// What the front end put on the definition itself.
fn written(s: *const Store, id: Id) Range {
    if (s.f.borrow(id)) |proof| {
        if (proof.alignment != 0) {
            var r: Range = .{ .umin = 1, .zeros = proof.alignment - 1 };
            r.tighten();
            return r;
        }
    }
    if (ssa.Known.decode(s.f.insts.get(id))) |k| {
        var r: Range = .{ .umin = @intFromBool(k.nonzero), .umax = if (k.below != 0) k.below - 1 else full };
        r.tighten();
        return r;
    }
    return .top;
}

fn choice(s: *const Store, x: ssa.Inst) Range {
    if (s.known(x.lhs)) |c| return s.of(if (c != 0) x.rhs else x.aux);
    if (!s.word(x.rhs) or !s.word(x.aux)) return .top;
    return s.of(x.rhs).join(s.of(x.aux));
}

/// The range of a `select` whose arms are each read only when the condition lets them.
fn chosen(s: *Store, id: Id, x: ssa.Inst) !Range {
    if (!s.word(x.rhs) or !s.word(x.aux) or s.of(x.lhs).single() != null) return .top;
    var arms: [2]Range = undefined;
    for (&arms, [_]Id{ x.aux, x.rhs }, [_]bool{ false, true }) |*r, taken, truth| {
        const case = s.suppose();
        defer s.forget(case);
        try s.assume(x.lhs, truth, .operation);
        r.* = s.estimate(taken, 3);
    }
    try s.arms.put(s.a, id, .{ .of = x, .ranges = arms });
    s.bumpEpoch();
    return arms[0].join(arms[1]);
}

/// Sound for every pair of words in the two ranges; the test tries them all on small ones.
pub fn arithmetic(op: Op, a: Range, b: Range) Range {
    var r: Range = .top;
    switch (op) {
        .bit_and => {
            r.zeros = a.zeros | b.zeros;
            r.ones = a.ones & b.ones;
            r.umin = r.ones;
            r.umax = @min(a.umax, @min(b.umax, ~r.zeros));
        },
        .bit_or => {
            r.ones = a.ones | b.ones;
            r.zeros = a.zeros & b.zeros;
            r.umin = @max(a.umin, @max(b.umin, r.ones));
            r.umax = ~r.zeros;
        },
        .bit_xor => {
            r.zeros = (a.zeros & b.zeros) | (a.ones & b.ones);
            r.ones = (a.zeros & b.ones) | (a.ones & b.zeros);
            r.umin = r.ones;
            r.umax = ~r.zeros;
        },
        .lsr => if (b.single()) |by| {
            const k: u6 = @truncate(by);
            r.umin = a.umin >> k;
            r.umax = a.umax >> k;
            r.zeros = (a.zeros >> k) | if (k == 0) 0 else ~(@as(u64, full) >> k);
            r.ones = a.ones >> k;
        } else if (b.umax < 64) {
            r.umin = a.umin >> @intCast(b.umax);
            r.umax = a.umax >> @intCast(b.umin);
        } else {
            r.umax = a.umax;
        },
        .shl => if (b.single()) |by| {
            const k: u6 = @truncate(by);
            r.zeros = (a.zeros << k) | ((@as(u64, 1) << k) - 1);
            r.ones = a.ones << k;
            if (@as(u128, a.umax) << k <= full) {
                r.umin = a.umin << k;
                r.umax = a.umax << k;
            }
        } else if (b.umax < 64 and @as(u128, a.umax) << @intCast(b.umax) <= full) {
            r.umin = a.umin << @intCast(b.umin);
            r.umax = a.umax << @intCast(b.umax);
        },
        .asr => if (b.single()) |by| {
            const k: u6 = @truncate(by);
            r = .within(a.smin >> k, a.smax >> k);
        } else {
            // It moves towards 0 or -1.
            r = .within(@min(a.smin, 0), @max(a.smax, -1));
        },
        .sdiv => if (b.smin > 0) {
            const low = @min(@divTrunc(a.smin, b.smin), @divTrunc(a.smin, b.smax));
            r = .within(low, @max(@divTrunc(a.smax, b.smin), @divTrunc(a.smax, b.smax)));
        },
        .add => {
            const top = @as(u128, a.umax) + b.umax;
            const low = @as(u128, a.umin) + b.umin;
            // Both ends wrap or neither does.
            if (top >> 64 == low >> 64) {
                r.umin = @truncate(low);
                r.umax = @truncate(top);
            }
            const small = @min(@ctz(~a.zeros), @ctz(~b.zeros));
            r.zeros = if (small == 64) full else (@as(u64, 1) << @intCast(small)) - 1;
        },
        .sub => if (a.umin >= b.umax) {
            r.umin = a.umin - b.umax;
            r.umax = a.umax - b.umin;
        },
        .mul => {
            const top = @as(u128, a.umax) * b.umax;
            if (top <= full) {
                r.umin = a.umin * b.umin;
                r.umax = @intCast(top);
            }
        },
        .umulh => {
            r.umin = @intCast((@as(u128, a.umin) * b.umin) >> 64);
            r.umax = @intCast((@as(u128, a.umax) * b.umax) >> 64);
        },
        .udiv => if (b.umin > 0) {
            r.umin = a.umin / b.umax;
            r.umax = a.umax / b.umin;
        },
        .urem => if (b.umin > 0) {
            r.umax = @min(a.umax, b.umax - 1);
        },
        else => {},
    }
    r.tighten();
    if (op != .add and op != .sub and op != .mul) return r;
    const low, const high = ends(op, a, b);
    return r.meet(.within(low, high));
}

test "facts arithmetic holds for every word of small ranges" {
    const ops = [_]Op{ .bit_and, .bit_or, .bit_xor, .lsr, .asr, .shl, .add, .sub, .mul, .umulh, .udiv, .urem, .sdiv };
    const edges = [_]u64{ 0, 1, 2, 3, 7, 8, 63, 64, 65, highest - 1, highest, highest + 1, full - 7, full - 2, full };
    for (edges) |a0| {
        for (edges) |b0| {
            for (0..4) |da| {
                for (0..4) |db| {
                    const a: Range = .{ .umin = a0, .umax = a0 +| da };
                    const b: Range = .{ .umin = b0, .umax = b0 +| db };
                    var x = a;
                    var y = b;
                    x.tighten();
                    y.tighten();
                    for (ops) |op| {
                        const r = arithmetic(op, x, y);
                        for (0..da + 1) |i| {
                            for (0..db + 1) |j| {
                                const l = a0 +| i;
                                const h = b0 +| j;
                                if (h == 0 and (op == .udiv or op == .urem or op == .sdiv)) continue;
                                // The least word over -1 is no word.
                                try std.testing.expect(r.has(ssa.meaning.binary(op, l, h) orelse continue));
                            }
                        }
                    }
                }
            }
        }
    }
}

test "facts proves relational umulh zero, bounded 2D index and non-null stack gep" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "grid_safe", &.{ .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const checked = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    const fail = try b.createBlock();
    b.switchToBlock(entry);
    const rows = try b.param(0);
    const cols = try b.param(1);
    const col = try b.param(2);
    const len = try b.param(3);
    const prod = try b.mul(rows, cols);
    const hi = try b.umulh(rows, cols);
    const no_ovf = try b.cmp(.cmp_eq, hi, try b.constU64(0));
    const col_ok = try b.cmp(.cmp_ult, col, cols);
    const len_ok = try b.cmp(.cmp_ule, prod, len);
    try b.branch(try b.bitAnd(try b.bitAnd(no_ovf, col_ok), len_ok), checked, fail);
    b.switchToBlock(checked);
    const slot = try b.stackAlloc(64, 8);
    try b.writeVar(0, checked, try b.constU64(0));
    try b.writeVar(1, checked, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const r = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, r, rows), body, exit);
    b.switchToBlock(body);
    const r_hi = try b.umulh(r, cols);
    const idx = try b.add(try b.mul(r, cols), col);
    const carry = try b.addsC(try b.mul(r, cols), col);
    const in_bounds = try b.cmp(.cmp_ult, idx, len);
    const slot_elem = try b.gep(slot, try b.bitAnd(r, try b.constU64(7)), 8);
    const ptr_nonnull = try b.cmp(.cmp_ne, try b.reinterpret(slot_elem, .u64), try b.constU64(0));
    const next_acc = try b.add(acc, try b.add(try b.add(r_hi, carry), try b.add(in_bounds, ptr_nonnull)));
    try b.writeVar(1, body, next_acc);
    try b.writeVar(0, body, try b.add(r, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.ret(acc);
    b.switchToBlock(fail);
    try b.ret(try b.constU64(0));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try @import("flow.zig").run(a, &f, a, false);
    try ssa.validateFunc(a, &f, null);
    // `r_hi` folds to 0, `carry` folds to 0, `in_bounds` folds to 1, `ptr_nonnull` folds to 1.
    try t.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .umulh));
    try t.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .adds_c));
}

test "signed narrow i32 counted loop proves 7 * i < 64" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "i32_shift_bound", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    const i_sext = try b.asr(try b.shl(i, try b.constU64(32)), try b.constU64(32));
    try b.branch(try b.cmp(.cmp_lt, i_sext, try b.constU64(10)), body, exit);
    b.switchToBlock(body);
    const shift_amt = try b.mul(i, try b.constU64(7));
    const shift_ok = try b.cmp(.cmp_ult, shift_amt, try b.constU64(64));
    try b.writeVar(1, body, try b.add(acc, try b.add(x, shift_ok)));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.ret(acc);
    var f = try b.finish();
    defer f.deinit(a);
    _ = try @import("flow.zig").run(a, &f, a, false);
    try ssa.validateFunc(a, &f, null);
    // Header `cmp_lt` narrows to signless `cmp_ult`; body `cmp_ult(7 * i, 64)` folds away to constant 1.
    try t.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .cmp_lt));
    try t.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .cmp_ult));
}

test "nested gep exceeding fixed-size object extent is not claimed non-null" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "oob_nested_gep", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const slot = try b.stackAlloc(9, 1);
    const inner = try b.gep(slot, try b.constU64(1), 8); // byte offset 8 < 9
    const outer = try b.gep(inner, try b.constU64(1), 4); // combined offset 12 >= 9
    const cmp = try b.cmp(.cmp_ne, try b.reinterpret(outer, .u64), try b.constU64(0));
    try b.ret(cmp);
    var f = try b.finish();
    defer f.deinit(a);
    var tree = try ssa.computeDominators(a, &f);
    defer tree.deinit(a);
    var st = try init(a, &f, &tree);
    defer st.deinit();
    const info = f.blocks.items[0];
    var outer_id: Id = NONE;
    for (info.inst_start + 1..info.inst_end - 1) |i| {
        try st.define(@intCast(i));
        if (f.insts.items(.op)[i] == .gep and f.insts.items(.aux)[i] == 4) outer_id = @intCast(i);
    }
    try t.expect(outer_id != NONE);
    try t.expectEqual(@as(u64, 0), st.of(outer_id).umin);
}

test "chained three-way tuple comparison threads both equality and ordering branches" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "tuple_cmp_branch", &.{ .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const b0 = try b.createBlock();
    const b_eq = try b.createBlock();
    const b_ne = try b.createBlock();
    const b_join = try b.createBlock();
    const b_not_gt = try b.createBlock();
    const b_gt = try b.createBlock();
    const b_lt = try b.createBlock();
    const b_found = try b.createBlock();
    b.switchToBlock(b0);
    const a0 = try b.param(0);
    const a1 = try b.param(1);
    const k0 = try b.param(2);
    const k1 = try b.param(3);
    const c_255 = try b.constU64(255);
    const c_0 = try b.constU64(0);
    const c_1 = try b.constU64(1);
    const ord0 = try b.sub(try b.cmp(.cmp_ult, k0, a0), try b.cmp(.cmp_ult, a0, k0));
    try b.branch(try b.cmp(.cmp_eq, a0, k0), b_eq, b_ne);
    b.switchToBlock(b_ne);
    const m0 = try b.bitAnd(ord0, c_255);
    try b.writeVar(0, b_ne, m0);
    try b.jump(b_join);
    b.switchToBlock(b_eq);
    const ord1 = try b.sub(try b.cmp(.cmp_ult, k1, a1), try b.cmp(.cmp_ult, a1, k1));
    const m1 = try b.bitAnd(ord1, c_255);
    try b.writeVar(0, b_eq, m1);
    try b.jump(b_join);
    b.switchToBlock(b_join);
    try b.sealBlock(b_join);
    const ord = try b.readVar(0, b_join);
    try b.branch(try b.cmp(.cmp_eq, ord, c_1), b_gt, b_not_gt);
    b.switchToBlock(b_not_gt);
    try b.branch(try b.cmp(.cmp_ne, ord, c_0), b_lt, b_found);
    b.switchToBlock(b_gt);
    try b.ret(try b.constU64(10));
    b.switchToBlock(b_lt);
    try b.ret(try b.constU64(20));
    b.switchToBlock(b_found);
    try b.ret(try b.constU64(30));

    var m: ssa.Module = .{};
    defer m.deinit(a);
    const orig_id = try m.addFunction(a, try b.finish());
    const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
    const f = &m.functions.items[opt_id];
    _ = try @import("pipeline.zig").optimizeFunc(a, f);
    try ssa.validateFunc(a, f, null);
    try t.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .sub));
    try t.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .bit_and));
    var interp = ssa.Interp.init(a, &m, .{});
    const vals = [_]u64{ 0, 5, 10 };
    for (vals) |va0| {
        for (vals) |vk0| {
            for (vals) |va1| {
                for (vals) |vk1| {
                    const want = try interp.call(
                        orig_id,
                        &.{ .{ .word = va0 }, .{ .word = va1 }, .{ .word = vk0 }, .{ .word = vk1 } },
                    );
                    const got = try interp.call(
                        opt_id,
                        &.{ .{ .word = va0 }, .{ .word = va1 }, .{ .word = vk0 }, .{ .word = vk1 } },
                    );
                    try t.expectEqual(want.word, got.word);
                }
            }
        }
    }
}

test "three-way exclusion rejects collapsing masks and narrow u16 operands" {
    const t = std.testing;
    const a = t.allocator;
    // Collapsing masks `& 0` and `& 2` map at least one ordered outcome onto `eq_val` (0), so `a != b` cannot bar 0.
    for ([_]u64{ 0, 2 }) |mask| {
        var b = try ssa.SsaBuilder.init(a, "collapse_mask", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const ord = try b.sub(try b.cmp(.cmp_ult, y, x), try b.cmp(.cmp_ult, x, y));
        const masked = try b.bitAnd(ord, try b.constU64(mask));
        _ = try b.cmp(.cmp_ne, x, y);
        try b.ret(masked);
        var f = try b.finish();
        defer f.deinit(a);
        const ne_id: Id = @intCast(mem.findScalar(Op, f.insts.items(.op), .cmp_ne).?);
        const mask_id: Id = @intCast(mem.findScalar(Op, f.insts.items(.op), .bit_and).?);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        var st = try init(a, &f, &tree);
        defer st.deinit();
        try st.assume(ne_id, true, .operation);
        try t.expectEqual(@as(?u64, null), st.threeWayExcluded(mask_id));
        try t.expect(!st.barred(mask_id, 0));
    }
    // Non-collapsing mask `& 1` maps lt -> 1, eq -> 0, gt -> 1, so `a != b` still excludes 0.
    {
        var b = try ssa.SsaBuilder.init(a, "noncollapse_mask", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const ord = try b.sub(try b.cmp(.cmp_lt, y, x), try b.cmp(.cmp_lt, x, y));
        const masked = try b.bitAnd(ord, try b.constU64(1));
        _ = try b.cmp(.cmp_ne, x, y);
        try b.ret(masked);
        var f = try b.finish();
        defer f.deinit(a);
        const ne_id: Id = @intCast(mem.findScalar(Op, f.insts.items(.op), .cmp_ne).?);
        const mask_id: Id = @intCast(mem.findScalar(Op, f.insts.items(.op), .bit_and).?);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        var st = try init(a, &f, &tree);
        defer st.deinit();
        try st.assume(ne_id, true, .operation);
        try t.expectEqual(@as(?u64, 0), st.threeWayExcluded(mask_id));
        try t.expect(st.barred(mask_id, 0));
    }
    // Narrow `.u16` operands are not full-word values and must never be claimed excluded.
    {
        var b = try ssa.SsaBuilder.init(a, "narrow_u16", &.{ .u16, .u16 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const ord = try b.sub(try b.cmp(.cmp_ult, y, x), try b.cmp(.cmp_ult, x, y));
        const masked = try b.bitAnd(ord, try b.constU64(0xff));
        _ = try b.cmp(.cmp_ne, x, y);
        try b.ret(masked);
        var f = try b.finish();
        defer f.deinit(a);
        const ne_id: Id = @intCast(mem.findScalar(Op, f.insts.items(.op), .cmp_ne).?);
        const mask_id: Id = @intCast(mem.findScalar(Op, f.insts.items(.op), .bit_and).?);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        var st = try init(a, &f, &tree);
        defer st.deinit();
        try st.assume(ne_id, true, .operation);
        try t.expectEqual(@as(?u64, null), st.threeWayExcluded(mask_id));
    }
}

test "facts proves two-cursor phi pair bounds in backward match and filter loops" {
    const t = std.testing;
    const a = t.allocator;
    // Backward match extension: `cand < ip <= n`, both decrement under `cand > 0 && ip > anchor`.
    {
        var b = try ssa.SsaBuilder.init(a, "backward_match", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const check_cand = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const c0 = try b.param(0);
        const ip0 = try b.param(1);
        const anchor = try b.param(2);
        const n = try b.param(3);
        const pre = try b.bitAnd(try b.cmp(.cmp_ult, c0, ip0), try b.cmp(.cmp_ule, ip0, n));
        try b.writeVar(0, entry, c0);
        try b.writeVar(1, entry, ip0);
        try b.writeVar(2, entry, try b.constU64(0));
        try b.branch(pre, head, exit);
        b.switchToBlock(head);
        const cand = try b.readVar(0, head);
        const ip = try b.readVar(1, head);
        const acc = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, anchor, ip), check_cand, exit);
        b.switchToBlock(check_cand);
        try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), cand), body, exit);
        b.switchToBlock(body);
        const c1 = try b.sub(cand, try b.constU64(1));
        const ip1 = try b.sub(ip, try b.constU64(1));
        // Both checks follow from `cand < ip <= n` across every iteration of the loop.
        const pair_ok = try b.cmp(.cmp_ult, cand, ip);
        const cand_in = try b.cmp(.cmp_ult, c1, n);
        try b.writeVar(0, body, c1);
        try b.writeVar(1, body, ip1);
        try b.writeVar(2, body, try b.add(acc, try b.add(pair_ok, cand_in)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(try b.constU64(0));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("flow.zig").run(a, f, a, false);
        try ssa.validateFunc(a, f, null);
        // Only the 3 real guards (`c0 < ip0`, `anchor < ip`, `0 < cand`) remain as `cmp_ult`.
        try t.expectEqual(@as(usize, 3), mem.countScalar(Op, f.insts.items(.op), .cmp_ult));
        var vm = ssa.Interp.init(a, &m, .{});
        for ([_][4]u64{ .{ 3, 7, 1, 10 }, .{ 0, 5, 0, 5 }, .{ 8, 4, 0, 10 } }) |args| {
            const want = try vm.call(
                orig_id,
                &.{ .{ .word = args[0] }, .{ .word = args[1] }, .{ .word = args[2] }, .{ .word = args[3] } },
            );
            const got = try vm.call(
                opt_id,
                &.{ .{ .word = args[0] }, .{ .word = args[1] }, .{ .word = args[2] }, .{ .word = args[3] } },
            );
            try t.expectEqual(want.word, got.word);
        }
    }
    // Diamond two-cursor filter: `write <= read < n` with conditional `write += 1` and `read += 1`
    // without relying on counted-loop induction (`read` has a variable step 1 or 2 under `n <= 1000`).
    {
        var b = try ssa.SsaBuilder.init(a, "filter_diamond", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const pre = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const keep = try b.createBlock();
        const skip = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const mask = try b.param(1);
        const c0 = try b.constU64(0);
        const c1 = try b.constU64(1);
        const c2 = try b.constU64(2);
        const safe_n = try b.cmp(.cmp_ule, n, try b.constU64(1000));
        try b.writeVar(2, entry, c0);
        try b.branch(safe_n, pre, exit);
        b.switchToBlock(pre);
        try b.writeVar(0, pre, c0);
        try b.writeVar(1, pre, c0);
        try b.writeVar(2, pre, c0);
        try b.jump(head);
        b.switchToBlock(head);
        const read = try b.readVar(0, head);
        const write = try b.readVar(1, head);
        const acc = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, read, n), body, exit);
        b.switchToBlock(body);
        const write_ok = try b.cmp(.cmp_ult, write, n);
        const bit = try b.bitAnd(try b.add(read, mask), c1);
        try b.branch(bit, keep, skip);
        b.switchToBlock(keep);
        const write_ovf = try b.addsC(write, c1);
        try b.writeVar(0, keep, try b.add(read, c1));
        try b.writeVar(1, keep, try b.add(write, c1));
        try b.writeVar(2, keep, try b.add(acc, try b.add(write_ok, write_ovf)));
        try b.jump(latch);
        b.switchToBlock(skip);
        try b.writeVar(0, skip, try b.add(read, c2));
        try b.writeVar(1, skip, write);
        try b.writeVar(2, skip, try b.add(acc, write_ok));
        try b.jump(latch);
        b.switchToBlock(latch);
        try b.sealBlock(latch);
        const r_next = try b.readVar(0, latch);
        const w_next = try b.readVar(1, latch);
        const acc_next = try b.readVar(2, latch);
        try b.writeVar(0, latch, r_next);
        try b.writeVar(1, latch, w_next);
        try b.writeVar(2, latch, acc_next);
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(try b.readVar(2, exit));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("flow.zig").run(a, f, a, false);
        try ssa.validateFunc(a, f, null);
        // `write_ok = cmp_ult(write, n)` folds to 1 and propagates `write < n`, folding `adds_c(write, 1)` to 0.
        try t.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .cmp_ult));
        try t.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .adds_c));
        var vm = ssa.Interp.init(a, &m, .{});
        for ([_][2]u64{ .{ 0, 0 }, .{ 7, 1 }, .{ 12, 0 } }) |args| {
            const want = try vm.call(orig_id, &.{ .{ .word = args[0] }, .{ .word = args[1] } });
            const got = try vm.call(opt_id, &.{ .{ .word = args[0] }, .{ .word = args[1] } });
            try t.expectEqual(want.word, got.word);
        }
    }
}

test "facts proves two-pointer partition phi pair, right-phi bound, and gep shift" {
    const t = std.testing;
    const a = t.allocator;
    // Two-pointer partition: `lo` increments on one arm, `hi` decrements on the other under `lo < hi`.
    {
        var b = try ssa.SsaBuilder.init(a, "partition_pair", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const left_arm = try b.createBlock();
        const right_arm = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const mask = try b.param(1);
        const c0 = try b.constU64(0);
        const c1 = try b.constU64(1);
        try b.writeVar(0, entry, c0);
        try b.writeVar(1, entry, n);
        try b.jump(head);
        b.switchToBlock(head);
        const lo = try b.readVar(0, head);
        const hi = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, lo, hi), body, exit);
        b.switchToBlock(body);
        const take_left = try b.bitAnd(try b.add(lo, mask), c1);
        try b.branch(take_left, left_arm, right_arm);
        b.switchToBlock(left_arm);
        try b.writeVar(0, left_arm, try b.add(lo, c1));
        try b.writeVar(1, left_arm, hi);
        try b.jump(latch);
        b.switchToBlock(right_arm);
        try b.writeVar(0, right_arm, lo);
        try b.writeVar(1, right_arm, try b.sub(hi, c1));
        try b.jump(latch);
        b.switchToBlock(latch);
        try b.sealBlock(latch);
        const lo_n = try b.readVar(0, latch);
        const hi_n = try b.readVar(1, latch);
        try b.writeVar(0, latch, lo_n);
        try b.writeVar(1, latch, hi_n);
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        // At loop exit, `lo <= hi` (by phi pair induction) and `!(lo < hi)` imply `lo == hi`.
        try b.ret(try b.cmp(.cmp_eq, lo, hi));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("flow.zig").run(a, f, a, false);
        try ssa.validateFunc(a, f, null);
        try t.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .cmp_eq));
        var vm = ssa.Interp.init(a, &m, .{});
        for ([_][2]u64{ .{ 0, 0 }, .{ 5, 1 }, .{ 9, 0 } }) |args| {
            const want = try vm.call(orig_id, &.{ .{ .word = args[0] }, .{ .word = args[1] } });
            const got = try vm.call(opt_id, &.{ .{ .word = args[0] }, .{ .word = args[1] } });
            try t.expectEqual(@as(u64, 1), want.word);
            try t.expectEqual(want.word, got.word);
        }
    }
    // Right-phi lower bound (`base <= hi` where `hi` steps down under `base < hi`) and `gep` shift (`p + 4*8 <= end =>
    // p < end`).
    {
        var b = try ssa.SsaBuilder.init(a, "right_phi_and_gep", &.{ .u64, .u64, .ptr, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        const ptr_ok = try b.createBlock();
        const ptr_fail = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.param(0);
        const start = try b.param(1);
        const p = try b.param(2);
        const end_p = try b.param(3);
        const c1 = try b.constU64(1);
        try b.writeVar(0, entry, start);
        try b.branch(try b.cmp(.cmp_ule, base, start), head, ptr_fail);
        b.switchToBlock(head);
        const hi = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, base, hi), body, exit);
        b.switchToBlock(body);
        try b.writeVar(0, body, try b.sub(hi, c1));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        const eq_base = try b.cmp(.cmp_eq, base, hi);
        const p_plus = try b.gep(p, try b.constU64(4), 8);
        const guard = try b.bitAnd(try b.cmp(.cmp_ule, p, p_plus), try b.cmp(.cmp_ule, p_plus, end_p));
        try b.branch(guard, ptr_ok, ptr_fail);
        b.switchToBlock(ptr_ok);
        const p_lt = try b.cmp(.cmp_ult, p, end_p);
        try b.ret(try b.add(eq_base, p_lt));
        b.switchToBlock(ptr_fail);
        try b.ret(try b.constU64(0));

        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("flow.zig").run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        // `eq_base` folds to 1 via right-phi join; `p_lt` folds to 1 via non-wrapping `gep` affine propagation.
        try t.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .cmp_eq));
        try t.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .cmp_ult));
    }
}

test "facts phi pair rejects swapped, diverging, wrapping, underflowing, and partial loops" {
    const t = std.testing;
    const a = t.allocator;
    const BadCase = enum { swapped, diverging, wrap_right, underflow_left, bad_second_backedge, non_phi_same_block };
    for ([_]BadCase{
        .swapped,            .diverging, .wrap_right, .underflow_left, .bad_second_backedge,
        .non_phi_same_block,
    }) |kind| {
        var b = try ssa.SsaBuilder.init(a, @tagName(kind), &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const alt = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const flag_p = try b.param(0);
        const c0 = try b.constU64(0);
        const c1 = try b.constU64(1);
        const c2 = try b.constU64(2);
        const c10 = try b.constU64(10);
        const y0 = if (kind == .wrap_right) try b.constU64(full - 1) else c10;
        try b.writeVar(0, entry, c0);
        try b.writeVar(1, entry, y0);
        try b.jump(head);
        b.switchToBlock(head);
        const x = try b.readVar(0, head);
        const y_phi = try b.readVar(1, head);
        const y = if (kind == .non_phi_same_block) try b.sub(x, c1) else y_phi;
        const cond = try b.cmp(.cmp_ne, flag_p, c0);
        try b.branch(cond, body, exit);
        b.switchToBlock(body);
        switch (kind) {
            .swapped => {
                try b.writeVar(0, body, y_phi);
                try b.writeVar(1, body, x);
                try b.jump(head);
            },
            .diverging => {
                try b.writeVar(0, body, try b.add(x, c2));
                try b.writeVar(1, body, try b.add(y_phi, c1));
                try b.jump(head);
            },
            .wrap_right => {
                try b.writeVar(0, body, try b.add(x, c1));
                try b.writeVar(1, body, try b.add(y_phi, c2));
                try b.jump(head);
            },
            .underflow_left => {
                try b.writeVar(0, body, try b.sub(x, c1));
                try b.writeVar(1, body, try b.sub(y_phi, c1));
                try b.jump(head);
            },
            .bad_second_backedge => {
                const pick = try b.bitAnd(flag_p, c1);
                try b.writeVar(0, body, try b.add(x, c1));
                try b.writeVar(1, body, try b.add(y_phi, c1));
                try b.branch(pick, head, alt);
                b.switchToBlock(alt);
                try b.writeVar(0, alt, try b.add(x, c2));
                try b.writeVar(1, alt, try b.add(y_phi, c1));
                try b.jump(head);
            },
            .non_phi_same_block => {
                try b.writeVar(0, body, x);
                try b.writeVar(1, body, y_phi);
                try b.jump(head);
            },
        }
        try b.sealBlock(head);
        if (kind != .bad_second_backedge) {
            b.switchToBlock(alt);
            try b.ret(c0);
        }
        b.switchToBlock(exit);
        try b.ret(try b.cmp(.cmp_ule, x, y));

        var f = try b.finish();
        defer f.deinit(a);
        try ssa.validateFunc(a, &f, null);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        var st = try init(a, &f, &tree);
        defer st.deinit();
        st.block = head;
        try t.expect(!st.bounded(x, y, 0));
    }
}

test "facts.opRange respects 128-, 256-, and 512-bit vmask_u8x16 widths" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "wide_mask_ranges", &.{.ptr}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    const v16 = try b.load128(.u8x16, p, 0);
    const m16 = try b.v128(.vmask_u8x16, v16, NONE);
    try b.ret(m16);
    var f = try b.finish();
    defer f.deinit(a);
    const m16_id = f.insts.items(.lhs)[f.insts.len - 1];
    try t.expectEqual(@as(u64, 0xffff), opRange(&f, m16_id).umax);

    const slot = try f.insts.append(a, .{ .op = .stack_alloc, .ty = .ptr, .lhs = 64, .rhs = 16 });
    _ = slot;
    const arg_idx: u32 = @intCast(f.call_args.items.len);
    try f.call_args.append(a, @intCast(f.insts.len - 1));
    const m32: Id = @intCast(f.insts.len);
    try f.insts.append(a, .{
        .op = .vector,
        .ty = .u64,
        .lhs = arg_idx,
        .rhs = 1,
        .aux = ssa.VectorOp.vmask_u8x16.encodeWide(),
    });
    const m64: Id = @intCast(f.insts.len);
    try f.insts.append(a, .{
        .op = .vector,
        .ty = .u64,
        .lhs = arg_idx,
        .rhs = 1,
        .aux = ssa.VectorOp.vmask_u8x16.encodeWide512(),
    });
    try t.expectEqual(@as(u64, 0xffff_ffff), opRange(&f, m32).umax);
    try t.expectEqual(math.maxInt(u64), opRange(&f, m64).umax);
}

test "facts scoped active orders unwind sibling branches while preserving left-sibling queries" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "scoped_orders", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const cond = try b.param(0);
    const px = try b.param(1);
    const py = try b.param(2);
    const cmp_raw = try b.cmp(.cmp_ult, px, py);
    try b.branch(cond, left, right);
    b.switchToBlock(left);
    try b.jump(join);
    b.switchToBlock(right);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(cmp_raw);
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);
    var tree = try ssa.computeDominators(a, &f);
    defer tree.deinit(a);

    // Recover finalized IDs after `finish()` block compaction.
    const c_lt = f.insts.items(.lhs)[f.insts.len - 1];
    const cmp_inst = f.insts.get(c_lt);
    try t.expectEqual(Op.cmp_ult, cmp_inst.op);
    const x = cmp_inst.lhs;
    const y = cmp_inst.rhs;

    var st = try init(a, &f, &tree);
    defer st.deinit();
    st.scoped = true;

    const m_entry = st.mark();
    st.setBlock(entry);
    // Undecided comparison caches at current epoch and invalidates on nested suppositions and orders.
    try t.expectEqual(@as(?u64, null), st.knownCached(c_lt));
    try t.expectEqual(st.state_epoch, st.undecided_epoch[c_lt]);
    {
        const outer = st.suppose();
        try st.precede(x, y, 0, .operation);
        {
            const inner = st.suppose();
            try st.precede(x, y, -1, .operation);
            try t.expectEqual(@as(?u64, 1), st.knownCached(c_lt));
            st.forget(inner);
        }
        try t.expectEqual(@as(?u64, null), st.knownCached(c_lt));
        try t.expect(st.bounded(x, y, 0));
        st.forget(outer);
    }
    try t.expectEqual(@as(?u64, null), st.knownCached(c_lt));
    try t.expectEqual(NONE, st.active_first[x]);
    try t.expectEqual(NONE, st.active_last[y]);

    // Visit the two children of `entry` in dominator Euler-tour DFS order (`tin[first_arm] < tin[second_arm]`).
    const first_arm = if (tree.tin[left] < tree.tin[right]) left else right;
    const second_arm = if (first_arm == left) right else left;
    // `precedeAt` targeting `first_arm` is inactive at `entry`, active inside `first_arm`, and unwound on `leave`.
    const m_first_scope = st.mark();
    try st.precedeAt(x, y, -1, first_arm, .operation);
    try t.expect(!st.bounded(x, y, -1));
    st.setBlock(first_arm);
    try t.expect(st.bounded(x, y, -1));
    try t.expectEqual(@as(?u64, 1), st.knownCached(c_lt));
    st.leave(m_first_scope);

    st.setBlock(second_arm);
    try t.expectEqual(NONE, st.active_first[x]);
    try t.expectEqual(NONE, st.active_last[y]);
    try t.expect(!st.bounded(x, y, -1));
    try t.expectEqual(@as(?u64, null), st.knownCached(c_lt));
    // Finished left-sibling query (`tout[first_arm] < tin[second_arm]`) falls back to `first`/`last`.
    try t.expect(st.ordered(x, y, -1, false, first_arm));

    // Epoch wraparound clears `undecided_epoch` and resumes cleanly at epoch 1.
    st.state_epoch = math.maxInt(u32);
    st.undecided_epoch[c_lt] = math.maxInt(u32);
    st.bumpEpoch();
    try t.expectEqual(@as(u32, 1), st.state_epoch);
    try t.expectEqual(@as(u32, 0), st.undecided_epoch[c_lt]);

    // `dom_branch_mask` marks single-predecessor branch edges and `domEdgeHolds` stays sound after collapse.
    try t.expectEqual(@as(u8, 1), st.dom_branch_mask[left]);
    try t.expectEqual(@as(u8, 1), st.dom_branch_mask[right]);
    try t.expectEqual(@as(u8, 0), st.dom_branch_mask[join]);
    // Switch entry's branch condition to `c_lt` (`x < y`), verify `domEdgeHolds` on `left`, then collapse it.
    const term_idx = f.blocks.items[entry].inst_end - 1;
    var term = f.insts.get(term_idx);
    term.lhs = c_lt;
    f.insts.set(term_idx, term);
    st.bumpEpoch();
    try t.expect(st.domEdgeHolds(x, y, -1, left));
    term.aux = term.rhs;
    f.insts.set(term_idx, term);
    st.bumpEpoch();
    try t.expect(!st.domEdgeHolds(x, y, -1, left));

    st.leave(m_entry);
}

test "facts suppose transition invalidates cached comparison for same-block room proof" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "suppose_room", &.{ .u64, .u64 }, .i1);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    const x_raw = try b.param(0);
    const p_raw = try b.param(1);
    const r = try b.sub(p_raw, x_raw);
    const half = try b.lsr(r, try b.constU64(1));
    const mid = try b.add(x_raw, half);
    const cmp_raw = try b.cmp(.cmp_ule, mid, p_raw);
    try b.ret(cmp_raw);
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);
    var tree = try ssa.computeDominators(a, &f);
    defer tree.deinit(a);

    const cmp_id = f.insts.items(.lhs)[f.insts.len - 1];
    const p_id = f.insts.get(cmp_id).rhs;
    const mid_id = f.insts.get(cmp_id).lhs;
    const x_id = f.insts.get(mid_id).lhs;

    var st = try init(a, &f, &tree);
    defer st.deinit();
    st.scoped = true;
    st.setBlock(entry);
    try st.precede(x_id, p_id, 0, .operation);
    const info = f.blocks.items[entry];
    for (info.inst_start + 1..info.inst_end - 1) |i| try st.define(@intCast(i));

    // Outside `suppose`, `define` already stamped `cmp_id` as undecided in the current epoch.
    try t.expectEqual(st.state_epoch, st.undecided_epoch[cmp_id]);
    try t.expectEqual(@as(?u64, null), st.knownCached(cmp_id));
    // Entering `suppose` must bump `state_epoch` so `Walk.room` can now prove `mid <= p`.
    const case = st.suppose();
    const epoch_in_suppose = st.state_epoch;
    try t.expectEqual(@as(?u64, 1), st.knownCached(cmp_id));
    st.forget(case);
    // Exiting `suppose` must also bump `state_epoch` so `cmp_id` returns to undecided.
    try t.expect(st.state_epoch != epoch_in_suppose);
    try t.expectEqual(@as(?u64, null), st.knownCached(cmp_id));
}

test "facts skips shared const_u64 hubs during order walks without starving fuel" {
    const t = std.testing;
    const a = t.allocator;
    const hi_val: u64 = @as(u64, 1) << 63;
    var b = try ssa.SsaBuilder.init(a, "const_hub", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    const p0 = try b.param(0);
    const p1 = try b.param(1);
    const p2 = try b.param(2);
    const c0_raw = try b.constU64(0);
    const c100_raw = try b.constU64(100);
    const hi_raw = try b.constU64(hi_val);
    var acc = p0;
    for (0..120) |_| {
        acc = try b.bitXor(acc, p2);
    }
    const res = try b.add(acc, try b.add(p1, try b.add(c0_raw, try b.add(c100_raw, hi_raw))));
    try b.ret(res);
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);
    var tree = try ssa.computeDominators(a, &f);
    defer tree.deinit(a);

    var c0: Id = NONE;
    var c100: Id = NONE;
    var c_hi: Id = NONE;
    var x: Id = NONE;
    var y: Id = NONE;
    var z: Id = NONE;
    var noise: [120]Id = undefined;
    var n_noise: usize = 0;
    const ops = f.insts.items(.op);
    for (0..ops.len) |i| {
        const id: Id = @intCast(i);
        switch (ops[i]) {
            .const_u64 => {
                const v = f.constValueAt(i);
                if (v == 0) c0 = id else if (v == 100) c100 = id else if (v == hi_val) c_hi = id;
            },
            .param => {
                const aux = f.insts.items(.aux)[i];
                if (aux == 0) x = id else if (aux == 1) y = id else if (aux == 2) z = id;
            },
            .bit_xor => if (n_noise < noise.len) {
                noise[n_noise] = id;
                n_noise += 1;
            },
            else => {},
        }
    }
    try t.expect(c0 != NONE and c100 != NONE and c_hi != NONE and x != NONE and y != NONE and z != NONE);
    try t.expectEqual(@as(usize, 120), n_noise);

    var st = try init(a, &f, &tree);
    defer st.deinit();
    st.scoped = true;
    st.setBlock(entry);

    // Const-vs-const orders are ignored; `most` and `least` return literal values directly (including high-bit u64).
    try st.precede(c0, c100, -100, .operation);
    try t.expectEqual(@as(usize, 0), st.orders.items.len);
    try t.expectEqual(@as(u64, 100), st.most(c100, null));
    try t.expectEqual(@as(i128, hi_val), st.least(c_hi, null));
    try t.expectEqual(@as(i128, hi_val), st.least(c_hi, entry));

    // Add 3-step unsigned and signed chains (`c0 < x < y < z` and `x < y < c100`), then flood `c0`/`c100` with
    // 120 unrelated orders (> Walk.fuel 96 and signedWalk fuel 32).
    try st.precede(c0, x, -1, .operation);
    try st.precede(x, y, -1, .operation);
    try st.precede(y, z, -1, .operation);
    try st.precede(y, c100, -1, .operation);
    try st.order(c0, x, -1, true, .operation);
    try st.order(x, y, -1, true, .operation);
    try st.order(y, z, -1, true, .operation);
    try st.order(y, c100, -1, true, .operation);
    for (noise) |v| {
        try st.precede(c0, v, 0, .operation);
        try st.precede(v, c100, 0, .operation);
        try st.order(c0, v, 0, true, .operation);
        try st.order(v, c100, 0, true, .operation);
    }

    // Walks reach the real chains from the non-constant endpoint without fanning out on `c0`/`c100`.
    try t.expect(st.bounded(c0, z, -3));
    try t.expect(!st.bounded(c0, z, -4));
    try t.expect(st.bounded(x, c100, -2));
    try t.expect(!st.bounded(x, c100, -3));
    try t.expect(st.signedBounded(c0, z, -3));
    try t.expect(!st.signedBounded(c0, z, -4));
    try t.expect(st.signedBounded(x, c100, -2));
    try t.expect(!st.signedBounded(x, c100, -3));
    // Explicit-block walk (`at != null`) also succeeds without fanning out on `c0`.
    var w: Walk = .{ .s = &st, .goal = z, .fuel = @intCast(choices.limits.proof) };
    try t.expect(w.show(c0, z, -3, entry, @intCast(choices.limits.reach)));
}
