//! What holds of each value at the place a pass stands. A pass walks the
//! dominator tree, enters each block, and takes back on leaving what that
//! block taught. Every fact is proved or written by the front end, and
//! keeps the reason, so that a refused or a removed check can be explained.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const dom = @import("dom.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Op = ssa.Op;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const full = std.math.maxInt(u64);

/// The words that a value can be.
pub const Range = struct {
    umin: u64 = 0,
    umax: u64 = full,
    /// Bits provably 0.
    zeros: u64 = 0,
    /// Bits provably 1.
    ones: u64 = 0,

    pub const top: Range = .{};

    pub fn exact(c: u64) Range {
        return .{ .umin = c, .umax = c, .zeros = ~c, .ones = c };
    }

    pub fn upTo(max: u64) Range {
        var r: Range = .{ .umax = max };
        r.tighten();
        return r;
    }

    pub fn single(r: Range) ?u64 {
        return if (r.umin == r.umax) r.umin else null;
    }

    pub fn has(r: Range, c: u64) bool {
        return r.umin <= c and c <= r.umax and c & r.zeros == 0 and ~c & r.ones == 0;
    }

    /// A contradiction means that the place is never reached. Claim nothing there.
    pub fn tighten(r: *Range) void {
        if (r.umax < r.umin) {
            r.* = .top;
            return;
        }
        const high: u64 = if (r.umax == 0) 0 else @as(u64, full) >> @intCast(@clz(r.umax));
        r.zeros |= ~high;
        if (r.zeros & r.ones != 0) {
            r.* = .top;
            return;
        }
        r.umax = @min(r.umax, ~r.zeros);
        r.umin = @max(r.umin, r.ones);
        if (r.umin > r.umax) {
            r.* = .top;
        } else if (r.umin == r.umax) {
            r.* = exact(r.umin);
        }
    }

    pub fn join(a: Range, b: Range) Range {
        var r = Range{ .umin = @min(a.umin, b.umin), .umax = @max(a.umax, b.umax), .zeros = a.zeros & b.zeros, .ones = a.ones & b.ones };
        r.tighten();
        return r;
    }

    pub fn meet(a: Range, b: Range) Range {
        var r = Range{ .umin = @max(a.umin, b.umin), .umax = @min(a.umax, b.umax), .zeros = a.zeros | b.zeros, .ones = a.ones | b.ones };
        r.tighten();
        return r;
    }

    pub fn eql(a: Range, b: Range) bool {
        return a.umin == b.umin and a.umax == b.umax and a.zeros == b.zeros and a.ones == b.ones;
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

/// `a - b <= gap` over the integers, wherever `block` dominates. One that was only supposed for an edge has no block.
pub const Order = struct { b: Id, gap: i128, block: ?Block, because: Because, next: u32 };

pub const Store = @This();
a: A,
f: *const F,
tree: *const dom.DomInfo,
/// Block of each definition.
home: []const Block,
ranges: []Range,
/// The range at the definition, which later branches do not narrow.
settled: []Range,
why: []Because,
orders: std.ArrayList(Order) = .empty,
/// The newest order that starts at each value.
first: []u32,
undo: std.ArrayList(Undo) = .empty,
block: Block = 0,
/// Set while a pass asks what an edge would mean, and so what is learned holds nowhere else.
supposing: bool = false,

const Undo = struct { id: Id, range: Range, because: Because };
pub const Mark = struct { undo: usize, block: Block };

pub fn init(a: A, f: *const F, tree: *const dom.DomInfo) !Store {
    const n = f.insts.len;
    const home = try a.alloc(Block, n);
    for (f.blocks.items, 0..) |b, i| @memset(home[b.inst_start..b.inst_end], @intCast(i));
    const ranges = try a.alloc(Range, n);
    const settled = try a.alloc(Range, n);
    const why = try a.alloc(Because, n);
    const first = try a.alloc(u32, n);
    @memset(first, NONE);
    @memset(why, .operation);
    for (ranges, settled, 0..) |*r, *s, i| {
        r.* = if (f.insts.items(.op)[i] == .const_u64) .exact(f.constValueAt(i)) else .top;
        s.* = r.*;
    }
    return .{ .a = a, .f = f, .tree = tree, .home = home, .ranges = ranges, .settled = settled, .why = why, .first = first };
}

pub fn deinit(s: *Store) void {
    s.orders.deinit(s.a);
    s.undo.deinit(s.a);
    s.a.free(s.home);
    s.a.free(s.ranges);
    s.a.free(s.settled);
    s.a.free(s.why);
    s.a.free(s.first);
}

pub fn mark(s: *const Store) Mark {
    return .{ .undo = s.undo.items.len, .block = s.block };
}

pub fn leave(s: *Store, m: Mark) void {
    while (s.undo.items.len > m.undo) {
        const u = s.undo.pop().?;
        s.ranges[u.id] = u.range;
        s.why[u.id] = u.because;
    }
    s.block = m.block;
}

/// What would hold on one edge. Ends with `forget`.
pub const Case = struct { mark: Mark, orders: usize };

pub fn suppose(s: *Store) Case {
    std.debug.assert(!s.supposing);
    s.supposing = true;
    return .{ .mark = s.mark(), .orders = s.orders.items.len };
}

pub fn forget(s: *Store, c: Case) void {
    std.debug.assert(s.supposing);
    s.supposing = false;
    while (s.orders.items.len > c.orders) {
        const o = s.orders.pop().?;
        s.first[o.block orelse unreachable] = o.next;
    }
    s.leave(c.mark);
}

pub fn of(s: *const Store, id: Id) Range {
    return if (id < s.ranges.len) s.ranges[id] else .top;
}

/// Whether the whole register is the value. Narrower types may leave anything above it.
fn word(s: *const Store, id: Id) bool {
    if (id >= s.f.insts.len) return false;
    const ty = s.f.insts.items(.ty)[id];
    return ty == .u64 or ty == .ptr or ty == .i1;
}

pub fn learn(s: *Store, id: Id, r: Range, because: Because) !void {
    if (!s.word(id)) return;
    const old = s.ranges[id];
    const new = old.meet(r);
    if (new.eql(old)) return;
    try s.undo.append(s.a, .{ .id = id, .range = old, .because = s.why[id] });
    s.ranges[id] = new;
    s.why[id] = because;
}

/// The definition of `id` runs now. What an earlier walk settled stays true.
pub fn define(s: *Store, id: Id) !void {
    if (!s.word(id)) return;
    try s.learn(id, s.transfer(id), .operation);
    s.settled[id] = s.settled[id].meet(s.ranges[id]);
}

/// A proof about a definition as such, for all places below it.
pub fn settle(s: *Store, id: Id, r: Range, because: Because) !void {
    if (!s.word(id)) return;
    try s.learn(id, r, because);
    s.settled[id] = s.settled[id].meet(r);
}

pub fn precede(s: *Store, x: Id, y: Id, gap: i128, because: Because) !void {
    if (x == y or !s.word(x) or !s.word(y)) return;
    try s.orders.append(s.a, .{ .a = x, .b = y, .gap = gap, .block = s.block, .because = because });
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
            if (s.of(at.id).umax == 1) try s.learn(at.id, .exact(1), because) else try s.learn(at.id, .{ .umin = 1 }, because);
        } else try s.learn(at.id, .exact(0), because);
        const x = s.f.insts.get(at.id);
        if (n + 2 > list.len) continue;
        switch (x.op) {
            .copy => {
                list[n] = .{ .id = x.lhs, .truth = at.truth };
                n += 1;
            },
            .bit_and, .bit_or => if ((x.op == .bit_and) == at.truth and s.of(x.lhs).umax <= 1 and s.of(x.rhs).umax <= 1) {
                list[n] = .{ .id = x.lhs, .truth = at.truth };
                list[n + 1] = .{ .id = x.rhs, .truth = at.truth };
                n += 2;
            },
            .bit_xor => if (s.of(x.lhs).umax <= 1 and s.of(x.rhs).single() == 1) {
                list[n] = .{ .id = x.lhs, .truth = !at.truth };
                n += 1;
            },
            .select => if (s.arm(x, if (at.truth) .{ .umin = 1 } else .exact(0))) |taken| {
                list[n] = .{ .id = x.lhs, .truth = taken };
                n += 1;
            },
            .cmp_eq, .cmp_ne => if ((x.op == .cmp_eq) == at.truth) {
                try s.equal(x.lhs, x.rhs, because);
                for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
                    const c = s.of(pair[1]).single() orelse continue;
                    if (s.f.insts.items(.op)[pair[0]] == .select) if (s.arm(s.f.insts.get(pair[0]), .exact(c))) |taken| {
                        list[n] = .{ .id = s.f.insts.items(.lhs)[pair[0]], .truth = taken };
                        n += 1;
                        break;
                    };
                }
            } else try s.unequal(x.lhs, x.rhs, because),
            .cmp_ult, .cmp_ule => {
                const strict = (x.op == .cmp_ult) == at.truth;
                try s.less(if (at.truth) x.lhs else x.rhs, if (at.truth) x.rhs else x.lhs, strict, because);
            },
            else => {},
        }
    }
}

/// Which condition a `select` had, if only one arm can be in `r`.
fn arm(s: *const Store, x: ssa.Inst, r: Range) ?bool {
    const yes = s.disjoint(x.rhs, r);
    const no = s.disjoint(x.aux, r);
    return if (yes != no) no else null;
}

fn disjoint(s: *const Store, id: Id, r: Range) bool {
    const q = s.of(id);
    return q.umax < r.umin or r.umax < q.umin or q.ones & r.zeros != 0 or q.zeros & r.ones != 0;
}

fn equal(s: *Store, x: Id, y: Id, because: Because) !void {
    const both = s.of(x).meet(s.of(y));
    if (s.word(x) and s.word(y)) {
        try s.learn(x, both, because);
        try s.learn(y, both, because);
    }
    try s.precede(x, y, 0, because);
    try s.precede(y, x, 0, because);
    // `x & mask == c` tells the bits under the mask.
    const c = s.of(y).single() orelse return;
    if (!s.word(x) or s.f.insts.items(.op)[x] != .bit_and) return;
    const mask = s.of(s.f.insts.items(.rhs)[x]).single() orelse return;
    try s.learn(s.f.insts.items(.lhs)[x], .{ .zeros = mask & ~c, .ones = mask & c }, because);
}

fn unequal(s: *Store, x: Id, y: Id, because: Because) !void {
    for ([_][2]Id{ .{ x, y }, .{ y, x } }) |pair| {
        const c = s.of(pair[1]).single() orelse continue;
        var r = s.of(pair[0]);
        if (r.umin == r.umax) continue;
        if (r.umin == c) r.umin += 1;
        if (r.umax == c) r.umax -= 1;
        r.tighten();
        try s.learn(pair[0], r, because);
        // One bit that is not clear is set.
        const v = pair[0];
        if (c != 0 or !s.word(v) or s.f.insts.items(.op)[v] != .bit_and) continue;
        const mask = s.of(s.f.insts.items(.rhs)[v]).single() orelse continue;
        if (@popCount(mask) == 1) try s.learn(s.f.insts.items(.lhs)[v], .{ .ones = mask, .umin = mask }, because);
    }
    // Different and in order is strictly in order.
    for ([_][2]Id{ .{ x, y }, .{ y, x } }) |p| if (s.bounded(p[0], p[1], 0)) try s.precede(p[0], p[1], -1, because);
}

fn less(s: *Store, x: Id, y: Id, strict: bool, because: Because) !void {
    if (!s.word(x) or !s.word(y)) return;
    const step = @intFromBool(strict);
    const high = s.of(y).umax;
    const low = s.of(x).umin;
    if (high >= step) try s.learn(x, .upTo(high - step), because);
    if (low <= full - @as(u64, step)) try s.learn(y, .{ .umin = low + step }, because);
    try s.precede(x, y, -@as(i128, step), because);
}

/// Whether the comparison comes out the same whenever control is here.
pub fn decide(s: *const Store, op: Op, x: Id, y: Id) ?bool {
    if (!s.word(x) or !s.word(y)) return null;
    const l = s.of(x);
    const r = s.of(y);
    switch (op) {
        .cmp_eq, .cmp_ne => {
            const same: ?bool = if (x == y) true else if (l.umin == l.umax and r.umin == r.umax) l.umin == r.umin else if (s.disjoint(x, r)) false else null;
            if (same) |v| return v == (op == .cmp_eq);
            if (s.bounded(x, y, -1) or s.bounded(y, x, -1)) return op == .cmp_ne;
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
            // Below the sign bit both orders are the same.
            const top = @as(u64, 1) << 63;
            if (l.umax >= top or r.umax >= top) return null;
            return s.decide(if (op == .cmp_lt) .cmp_ult else .cmp_ule, x, y);
        },
        .adds_c => {
            if (@as(u128, l.umax) + r.umax <= full) return false;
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
    var walk: Walk = .{ .s = s, .goal = y };
    return walk.show(x, y, gap, null, 6);
}

const Walk = struct {
    s: *const Store,
    goal: Id,
    fuel: u16 = 96,
    active: [4]struct { phi: Id, y: Id, gap: i128 } = undefined,
    depth: usize = 0,

    /// `at` is the block whose end is meant, null for where the pass stands.
    fn show(w: *Walk, x: Id, y: Id, gap: i128, at: ?Block, left: u8) bool {
        const s = w.s;
        if (x == y) return gap >= 0;
        if (!s.word(x) or !s.word(y)) return false;
        const l = if (at == null) s.of(x) else s.settled[x];
        const r = if (at == null) s.of(y) else s.settled[y];
        if (@as(i128, l.umax) - r.umin <= gap) return true;
        if (left == 0 or w.fuel == 0) return false;
        w.fuel -= 1;
        for (s.orders.items) |o| {
            if (o.a != x) continue;
            if (at) |b| if (!s.tree.dominates(o.block, b)) continue;
            if (w.show(o.b, y, gap - o.gap, at, left - 1)) return true;
        }
        return w.above(x, y, gap, at, left) or w.below(x, y, gap, at, left);
    }

    /// From what `x` was made of.
    fn above(w: *Walk, x: Id, y: Id, gap: i128, at: ?Block, left: u8) bool {
        const s = w.s;
        const v = s.f.insts.get(x);
        if (v.op != .phi and s.wide(v)) return false;
        switch (v.op) {
            .copy => return w.show(v.lhs, y, gap, at, left),
            .add, .sub => {
                const step = s.shift(v, at) orelse return v.op == .sub and s.fits(v, at) and w.show(v.lhs, y, gap, at, left - 1);
                return w.show(v.lhs, y, gap - step, at, left - 1);
            },
            .bit_and => return w.show(v.lhs, y, gap, at, left - 1) or w.show(v.rhs, y, gap, at, left - 1),
            .lsr, .udiv => return w.show(v.lhs, y, gap, at, left - 1),
            .urem => return s.settled[v.rhs].umin > 0 and w.show(v.rhs, y, gap + 1, at, left - 1) or
                at == null and s.of(v.rhs).umin > 0 and w.show(v.rhs, y, gap + 1, at, left - 1) or w.show(v.lhs, y, gap, at, left - 1),
            .select => {
                if (s.minimum(v)) return w.show(v.rhs, y, gap, at, left - 1) or w.show(v.aux, y, gap, at, left - 1);
                return w.show(v.rhs, y, gap, at, left - 1) and w.show(v.aux, y, gap, at, left - 1);
            },
            .phi => return w.merge(x, v, y, gap, left),
            else => return false,
        }
    }

    /// From what `y` was made of.
    fn below(w: *Walk, x: Id, y: Id, gap: i128, at: ?Block, left: u8) bool {
        const s = w.s;
        const v = s.f.insts.get(y);
        if (s.wide(v)) return false;
        switch (v.op) {
            .copy => return w.show(x, v.lhs, gap, at, left),
            .add, .sub => {
                const step = s.shift(v, at) orelse return v.op == .add and s.fits(v, at) and
                    (w.show(x, v.lhs, gap, at, left - 1) or w.show(x, v.rhs, gap, at, left - 1));
                return w.show(x, v.lhs, gap + step, at, left - 1);
            },
            .select => return w.show(x, v.rhs, gap, at, left - 1) and w.show(x, v.aux, gap, at, left - 1),
            else => return false,
        }
    }

    /// Every way into the block. `y` must be one value for all of them.
    fn merge(w: *Walk, x: Id, v: ssa.Inst, y: Id, gap: i128, left: u8) bool {
        const s = w.s;
        const block = s.home[x];
        if (s.home[y] == block or !s.tree.dominates(s.home[y], block)) return false;
        for (w.active[0..w.depth]) |a| if (a.phi == x and a.y == y) return gap >= a.gap;
        if (w.depth == w.active.len) return false;
        w.active[w.depth] = .{ .phi = x, .y = y, .gap = gap };
        w.depth += 1;
        defer w.depth -= 1;
        for (s.f.phi_incomings.items[v.lhs..][0..v.rhs]) |inc| {
            if (s.tree.rpo_num[inc.block] == NONE) continue;
            if (!w.show(inc.value, y, gap, inc.block, left - 1)) return false;
        }
        return true;
    }
};

/// Arithmetic on fewer bits than the register holds means something else.
fn wide(_: *const Store, v: ssa.Inst) bool {
    return v.ty != .u64 and v.ty != .ptr and v.ty != .i1;
}

fn rangeAt(s: *const Store, id: Id, at: ?Block) Range {
    return if (at == null) s.of(id) else s.settled[id];
}

/// The step of `v = lhs + step` over the integers, if it is a constant and cannot wrap.
fn shift(s: *const Store, v: ssa.Inst, at: ?Block) ?i128 {
    const c = s.settled[v.rhs].single() orelse return null;
    const x = s.rangeAt(v.lhs, at);
    if (v.op == .sub) return if (x.umin >= c) -@as(i128, c) else null;
    if (x.umax <= full - c) return c;
    // Adding 2^64 - k takes k away.
    const down = 0 -% c;
    return if (down != 0 and x.umin >= down) -@as(i128, down) else null;
}

/// Whether the result is what the integers give.
fn fits(s: *const Store, v: ssa.Inst, at: ?Block) bool {
    const l = s.rangeAt(v.lhs, at);
    const r = s.rangeAt(v.rhs, at);
    if (v.op == .add) return @as(u128, l.umax) + r.umax <= full;
    return l.umin >= r.umax or at == null and v.lhs != NONE and s.ordered(v.rhs, v.lhs);
}

fn ordered(s: *const Store, x: Id, y: Id) bool {
    for (s.orders.items) |o| if (o.a == x and o.b == y and o.gap <= 0) return true;
    return false;
}

/// `x < y ? x : y`, however it is written.
fn minimum(s: *const Store, v: ssa.Inst) bool {
    if (v.lhs >= s.f.insts.len) return false;
    const c = s.f.insts.get(v.lhs);
    if (c.op != .cmp_ult and c.op != .cmp_ule) return false;
    return c.lhs == v.rhs and c.rhs == v.aux;
}

/// The range of an instruction from the ranges of its operands.
pub fn transfer(s: *const Store, id: Id) Range {
    const x = s.f.insts.get(id);
    switch (x.op) {
        .const_u64 => return .exact(x.constVal()),
        .param => return s.written(id),
        .copy => return s.of(x.lhs).meet(s.written(id)),
        .load8 => return .upTo(0xff),
        .load16 => return .upTo(0xffff),
        .load32 => return .upTo(0xffffffff),
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .adds_c, .subs_b => {
            if (s.decide(x.op, x.lhs, x.rhs)) |v| return .exact(@intFromBool(v));
            return .upTo(1);
        },
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => return .upTo(1),
        .select => return s.choice(x),
        .reinterpret => return if (x.ty == .u64 and s.f.insts.items(.ty)[x.lhs] == .f32) .upTo(0xffffffff) else if (s.word(x.lhs)) s.of(x.lhs) else .top,
        .phi => return s.settled[id],
        .add, .sub, .mul, .umulh, .udiv, .urem, .bit_and, .bit_or, .bit_xor, .lsr, .shl => {},
        // The object is somewhere, and nothing is at address zero.
        .stack_alloc, .global_addr, .str_ptr => return .{ .umin = 1 },
        else => return .top,
    }
    if (x.ty != .u64 and x.ty != .i1 and x.ty != .ptr) return .top;
    var r = arithmetic(x.op, s.of(x.lhs), s.of(x.rhs));
    if (x.op == .sub and s.ordered(x.rhs, x.lhs)) r.umax = @min(r.umax, s.of(x.lhs).umax -| s.of(x.rhs).umin);
    r.tighten();
    return r;
}

/// What the front end put on the definition itself.
fn written(s: *const Store, id: Id) Range {
    if (s.f.borrow(id)) |proof| if (proof.alignment != 0) {
        var r: Range = .{ .umin = 1, .zeros = proof.alignment - 1 };
        r.tighten();
        return r;
    };
    if (ssa.Known.decode(s.f.insts.get(id))) |k| {
        var r: Range = .{ .umin = @intFromBool(k.nonzero), .umax = if (k.below != 0) k.below - 1 else full };
        r.tighten();
        return r;
    }
    return .top;
}

/// Each arm is only read when the condition lets it.
fn choice(s: *const Store, x: ssa.Inst) Range {
    if (s.of(x.lhs).single()) |c| return s.of(if (c != 0) x.rhs else x.aux);
    if (!s.word(x.rhs) or !s.word(x.aux)) return .top;
    var yes = s.of(x.rhs);
    var no = s.of(x.aux);
    const c = s.f.insts.get(x.lhs);
    if (c.op == .cmp_ult or c.op == .cmp_ule) {
        if (c.lhs == x.rhs) yes = yes.meet(.upTo(s.of(c.rhs).umax));
        if (c.rhs == x.aux) no = no.meet(.upTo(s.of(c.lhs).umax));
    }
    return yes.join(no);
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
    return r;
}

test "facts arithmetic holds for every word of small ranges" {
    const ops = [_]Op{ .bit_and, .bit_or, .bit_xor, .lsr, .shl, .add, .sub, .mul, .umulh, .udiv, .urem };
    const edges = [_]u64{ 0, 1, 2, 3, 7, 8, 63, 64, 65, full - 2, full };
    for (edges) |a0| for (edges) |b0| for (0..4) |da| for (0..4) |db| {
        const a: Range = .{ .umin = a0, .umax = a0 +| da };
        const b: Range = .{ .umin = b0, .umax = b0 +| db };
        var x = a;
        var y = b;
        x.tighten();
        y.tighten();
        for (ops) |op| {
            const r = arithmetic(op, x, y);
            for (0..da + 1) |i| for (0..db + 1) |j| {
                const l = a0 +| i;
                const h = b0 +| j;
                if (h == 0 and (op == .udiv or op == .urem)) continue;
                try std.testing.expect(r.has(@import("const_fold.zig").foldBinop(op, l, h).?));
            };
        }
    };
}
