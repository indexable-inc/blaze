//! Writes out a loop that takes a few turns, when their number is known. A rehearsal runs the loop on what is known of
//! its counters, a constant or a distance from a value, and of constant data, until the way back is closed. As many
//! copies of a turn then stand before the loop, each with the answers of its own turn, so nobody comes to the loop.
//!
//! Two digits, the fields of an array, the rounds of a hash: written as loops, they become straight code, and what one
//! turn stores the next one knows. An interpreter whose program is a constant becomes what the program says: so
//! `f"{x}\n"` is a call that writes `x` and one that writes the end of the line.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const cost = @import("cost.zig");
const facts = @import("facts.zig");
const induction = @import("induction.zig");
const repair = @import("repair.zig");
const thread = @import("thread.zig");
const relocate = @import("inliner.zig").relocate;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const mem = std.mem;

const Loop = struct {
    header: Block,
    /// The one edge into the loop starts here, and the one back.
    pre: Block,
    latch: Block,
    /// In an order in which each comes after the blocks that dominate it. The pads of its calls come last: the unwinder
    /// goes to a pad from one call only, so each copy of a call has a copy of its pad.
    blocks: []const Block,
    turns: []const Turn,
};

const Turn = struct {
    /// What the branch at the end of each block says.
    says: []const ?bool,
    /// What the loads of constant data give.
    reads: []const Read,
};

const Read = struct { id: Id, word: u64 };

pub fn run(a: A, f: *F, module: ?*const ssa.Module, scratch: A) !bool {
    if (f.blocks.items.len < 2 or f.insts.len > cost.flow_insts) return false;
    // A function without a phi of two ways has no counter.
    if (mem.findScalar(ssa.Op, f.insts.items(.op), .phi) == null) return false;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();
    const tree = try ssa.computeDominators(s, f);
    var budget = cost.shortLoopGrowth(f.insts.len);
    var raw_budget = cost.shortLoopGrowth(f.insts.len);
    var found: ArrayList(Loop) = .empty;
    // An outer turn can give a nested loop its own starting counter. Rehearse that loop
    // on the next pass, after the copies have acquired those constants.
    var claimed = try std.DynamicBitSetUnmanaged.initEmpty(s, f.blocks.items.len);
    var store: ?facts.Store = null;
    for (tree.rpo_order) |h| {
        if (claimed.isSet(h)) continue;
        const loop = try match(s, f, module, &tree, &store, h, &budget, &raw_budget) orelse continue;
        for (loop.blocks) |b| claimed.set(b);
        try found.append(s, loop);
    }
    var copies: ArrayList(repair.Copy) = .empty;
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
    mem.sort(repair.Copy, copies.items, {}, struct {
        fn less(_: void, x: repair.Copy, y: repair.Copy) bool {
            return if (x.value != y.value) x.value < y.value else x.block < y.block;
        }
    }.less);
    try repair.run(a, f, copies.items, scratch);
    return true;
}

fn match(
    s: A,
    f: *const F,
    module: ?*const ssa.Module,
    tree: *const ssa.DomInfo,
    store: *?facts.Store,
    h: Block,
    budget: *usize,
    raw_budget: *usize,
) !?Loop {
    const preds = f.predsOf(h);
    if (h == 0 or preds.len != 2) return null;
    const back = [2]bool{ tree.dominates(h, preds[0]), tree.dominates(h, preds[1]) };
    if (back[0] == back[1]) return null;
    const latch = preds[@intFromBool(back[1])];
    const pre = preds[@intFromBool(back[0])];
    if (tree.rpo_num[pre] == NONE) return null;
    if (double(f.terminator(pre)) or double(f.terminator(latch))) return null;

    var blocks: ArrayList(Block) = .empty;
    try blocks.append(s, h);
    if (latch != h) try blocks.append(s, latch);
    var nested = false;
    var next: usize = 1;
    while (next < blocks.items.len) : (next += 1) {
        for (f.predsOf(blocks.items[next])) |b| {
            if (tree.rpo_num[b] == NONE or !tree.dominates(h, b)) return null;
            // An edge back to a block other than the header is a loop inside of this one.
            if (tree.dominates(blocks.items[next], b)) {
                // A final inner test can go round its one body or start the next outer turn.
                // Keep both edges. A value carried by the inner loop is never a constant of this turn.
                if (blocks.items[next] != latch or nested or b == latch or f.predsOf(latch).len != 2 or
                    f.terminator(latch).op != .branch or f.terminator(b).op != .jump or
                    f.predsOf(b).len != 1 or f.predsOf(b)[0] != latch) return null;
                nested = true;
            }
            if (mem.findScalar(Block, blocks.items, b) != null) continue;
            if (blocks.items.len == cost.short_loop_blocks) return null;
            try blocks.append(s, b);
        }
    }
    mem.sort(Block, blocks.items, tree, struct {
        fn less(t: *const ssa.DomInfo, x: Block, y: Block) bool {
            return t.rpo_num[x] < t.rpo_num[y];
        }
    }.less);
    // Reject irreducible inner cycles: every non-header predecessor (other than the single allowed
    // inner test backedge into `latch`) must precede its successor in RPO order so rehearsal sees
    // all phi inputs before evaluating the block.
    for (blocks.items[1..]) |m| {
        for (f.predsOf(m)) |p| {
            if (tree.rpo_num[p] >= tree.rpo_num[m] and !(nested and m == latch)) return null;
        }
    }
    // A cleanup can itself call a function that unwinds. Each new unwind
    // edge needs a pad of its own, all the way down the cleanup chain.
    var k: usize = 0;
    while (k < blocks.items.len) : (k += 1) {
        const end = f.terminator(blocks.items[k]);
        if (end.op != .unwind or mem.findScalar(Block, blocks.items, end.rhs) != null) continue;
        if (blocks.items.len == cost.short_loop_blocks) return null;
        try blocks.append(s, end.rhs);
    }
    const sizes = try s.alloc(usize, blocks.items.len);
    for (blocks.items, sizes) |b, *size| {
        size.* = 0;
        const info = f.blocks.items[b];
        if (double(f.terminator(b))) return null;
        for (info.inst_start + 1..info.inst_end) |i| switch (f.insts.items(.op)[i]) {
            .phi, .const_u64, .copy, .nop, .jump, .unwind, .caught => {},
            // One slot serves all turns.
            .stack_alloc, .argument_area, .param => return null,
            .call, .call_indirect, .syscall => size.* += cost.short_loop_call,
            else => size.* += 1,
        };
    }
    var left: usize = @min(budget.*, cost.short_local_insts);
    const before = left;
    var raw_left: usize = @min(raw_budget.*, cost.short_local_insts);
    const raw_before = raw_left;
    const turns = try rehearse(
        s,
        f,
        module,
        tree,
        store,
        h,
        pre,
        latch,
        nested,
        blocks.items,
        sizes,
        &left,
        &raw_left,
    ) orelse return null;
    budget.* -= before - left;
    raw_budget.* -= raw_before - raw_left;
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

/// Null when the turns together compute more than `left`, or nobody can tell when the last one is over.
fn rehearse(
    s: A,
    f: *const F,
    module: ?*const ssa.Module,
    tree: *const ssa.DomInfo,
    store: *?facts.Store,
    h: Block,
    pre: Block,
    latch: Block,
    nested: bool,
    blocks: []const Block,
    sizes: []const usize,
    left: *usize,
    raw_left: *usize,
) !?[]const Turn {
    var known: AutoHashMapUnmanaged(Id, ?Known) = .empty;
    var bounds: ?HeaderBounds = null;
    const head = f.blocks.items[h];
    var phis: ArrayList(struct { start: Id, again: Id, value: ?Known }) = .empty;
    var phi = head.inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        const args = f.phiArgsOf(phi);
        const again = @intFromBool(args[1].block == latch);
        try phis.append(s, .{
            .start = args[1 - again].value,
            .again = args[again].value,
            .value = outside(f, args[1 - again].value),
        });
    }
    if (phis.items.len == 0) return null;
    var turns: ArrayList(Turn) = .empty;
    const before = left.*;
    var direct = false;
    var ways: Ways = .{ .f = f, .blocks = blocks, .says = &.{}, .reached = try s.alloc(bool, blocks.len) };
    while (turns.items.len < cost.short_loop_turns) {
        for (phis.items, head.inst_start + 1..) |p, id| try known.put(s, @intCast(id), p.value);
        const says = try s.alloc(?bool, blocks.len);
        var reads: ArrayList(Read) = .empty;
        @memset(says, null);
        @memset(ways.reached, false);
        ways.says = says;
        for (blocks, says, sizes, 0..) |b, *said, size, k| {
            const info = f.blocks.items[b];
            ways.reached[k] = b == h or for (f.predsOf(b)) |from| {
                if (ways.open(from, b)) break true;
            } else false;
            if (!ways.reached[k]) continue;
            if (size > raw_left.*) return null;
            raw_left.* -= size;
            var residual: usize = 0;
            for (info.inst_start + 1..info.inst_end - 1) |i| {
                const id: Id = @intCast(i);
                const op = f.insts.items(.op)[i];
                if (op == .phi) {
                    if (b != h) try known.put(s, id, if (nested and b == latch) null else ways.phi(&known, id));
                    continue;
                }
                const read = if (op.isLoad()) constantAt(f, module, &known, id) else null;
                if (!direct and op.isStore()) {
                    const ptr = f.insts.items(.lhs)[i];
                    if (of(f, &known, ptr)) |place| {
                        direct = place.from != NONE and
                            place.also == NONE and
                            f.insts.items(.op)[place.from] == .stack_alloc and
                            @import("address.zig").of(f, ptr) != null;
                    }
                }
                if (read) |word| try reads.append(s, .{ .id = id, .word = word });
                const val = if (read) |word| Known.constant(word) else try evalInst(
                    s,
                    f,
                    tree,
                    store,
                    &bounds,
                    h,
                    pre,
                    blocks,
                    &known,
                    id,
                );
                try known.put(s, id, val);
                if (Known.word(val) == null) {
                    residual += switch (op) {
                        .phi, .const_u64, .copy, .nop, .jump, .unwind, .caught => 0,
                        .call, .call_indirect, .syscall => cost.short_loop_call,
                        else => 1,
                    };
                }
            }
            const end = f.terminator(b);
            if (end.op == .branch) {
                if (Known.word(of(f, &known, end.lhs))) |c| {
                    said.* = c != 0;
                } else {
                    residual += 1;
                }
            } else if (end.op != .jump and end.op != .unwind) {
                residual += 1;
            }
            if (residual > left.*) return null;
            left.* -= residual;
        }
        if (!direct and before - left.* > cost.short_loop_insts) return null;
        try turns.append(s, .{ .says = says, .reads = reads.items });
        if (!ways.open(latch, h)) return turns.items;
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

/// Ranges of loop-invariant values valid on entry to header `h` (dominator chain + unique entry edge `pre -> h`).
const HeaderBounds = struct {
    store: *facts.Store,
    ranges: AutoHashMapUnmanaged(Id, facts.Range) = .empty,

    fn query(hb: *HeaderBounds, s: A, f: *const F, tree: *const ssa.DomInfo, h: Block, pre: Block, v: Id) !facts.Range {
        if (hb.ranges.get(v)) |r| return r;
        const case = hb.store.suppose();
        defer hb.store.forget(case);
        var chain: ArrayList(Block) = .empty;
        var cur = h;
        while (cur != 0 and chain.items.len < f.blocks.items.len) {
            try chain.append(s, cur);
            const dom = tree.idom[cur];
            if (dom == NONE or dom == cur) break;
            cur = dom;
        }
        try chain.append(s, 0);
        var idx = chain.items.len;
        while (idx > 0) {
            idx -= 1;
            const blk = chain.items[idx];
            hb.store.block = blk;
            const preds = f.predsOf(blk);
            if (blk != 0 and preds.len == 1) try assumeEdge(hb.store, f, preds[0], blk);
            if (blk != h) {
                const info = f.blocks.items[blk];
                for (info.inst_start + 1..info.inst_end - 1) |i| {
                    const id: Id = @intCast(i);
                    try hb.store.learn(id, hb.store.settled[id], .operation);
                }
            }
        }
        hb.store.block = h;
        try assumeEdge(hb.store, f, pre, h);
        const r = hb.store.estimate(v, 3).meet(hb.store.settled[v]);
        try hb.ranges.put(s, v, r);
        return r;
    }
};

fn assumeEdge(st: *facts.Store, f: *const F, from: Block, to: Block) !void {
    const x = f.terminator(from);
    if (x.op != .branch or x.rhs == x.aux) return;
    const taken = x.rhs == to;
    try st.assume(x.lhs, taken, .{ .edge = .{ .branch = f.blocks.items[from].inst_end - 1, .taken = taken } });
}

fn ensureFacts(s: A, f: *const F, tree: *const ssa.DomInfo, slot: *?facts.Store) !*facts.Store {
    if (slot.*) |*st| return st;
    var st = try facts.init(s, f, tree);
    const order = try s.alloc(Block, tree.rpo_order.len);
    for (tree.rpo_order) |b| order[tree.tin[b]] = b;
    var open: ArrayList(struct { last: u32, before: facts.Mark }) = .empty;
    for (order, 0..) |b, at| {
        while (open.items.len != 0 and open.getLast().last < at) st.leave(open.pop().?.before);
        try open.append(s, .{ .last = tree.tout[b], .before = st.mark() });
        st.block = b;
        const preds = f.predsOf(b);
        if (b != 0 and preds.len == 1) try assumeEdge(&st, f, preds[0], b);
        try induction.prove(&st, b);
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| try st.define(@intCast(i));
        for (f.terminator(b).edges()) |to| {
            if (to == NONE or f.insts.items(.op)[f.blocks.items[to].inst_start + 1] != .phi) continue;
            const case = st.suppose();
            defer st.forget(case);
            try assumeEdge(&st, f, b, to);
            var phi = f.blocks.items[to].inst_start + 1;
            while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
                const px = f.insts.get(phi);
                for (f.phiArgsOf(phi), st.incoming[px.lhs..][0..px.rhs]) |arg, *range| {
                    if (arg.block == b) range.* = st.of(arg.value);
                }
            }
        }
    }
    while (open.items.len != 0) st.leave(open.pop().?.before);
    slot.* = st;
    return &slot.*.?;
}

fn evalInst(
    s: A,
    f: *const F,
    tree: *const ssa.DomInfo,
    store: *?facts.Store,
    bounds: *?HeaderBounds,
    h: Block,
    pre: Block,
    blocks: []const Block,
    known: *const AutoHashMapUnmanaged(Id, ?Known),
    id: Id,
) !?Known {
    if (value(f, known, id)) |k| return k;
    const x = f.insts.get(id);
    switch (x.op) {
        .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le => {},
        else => return null,
    }
    if (x.lhs >= f.insts.len or x.rhs >= f.insts.len) return null;
    if (f.insts.items(.ty)[x.lhs] != .u64 or f.insts.items(.ty)[x.rhs] != .u64) return null;
    const lc = Known.word(of(f, known, x.lhs));
    const rc = Known.word(of(f, known, x.rhs));
    if ((lc == null) == (rc == null)) return null;
    const inv = if (lc != null) x.rhs else x.lhs;
    // Only query range bounds for strictly loop-invariant operands dominating `h`.
    if (inBlocks(f, blocks, inv)) return null;
    const hb = if (bounds.*) |*b_ptr| b_ptr else blk: {
        bounds.* = .{ .store = try ensureFacts(s, f, tree, store) };
        break :blk &bounds.*.?;
    };
    const r = try hb.query(s, f, tree, h, pre, inv);
    if (lc) |c| {
        return switch (x.op) {
            .cmp_ult => if (c >= r.umax) .constant(0) else if (c < r.umin) .constant(1) else null,
            .cmp_ule => if (c > r.umax) .constant(0) else if (c <= r.umin) .constant(1) else null,
            .cmp_lt => blk: {
                const sc: i64 = @bitCast(c);
                break :blk if (sc >= r.smax) .constant(0) else if (sc < r.smin) .constant(1) else null;
            },
            .cmp_le => blk: {
                const sc: i64 = @bitCast(c);
                break :blk if (sc > r.smax) .constant(0) else if (sc <= r.smin) .constant(1) else null;
            },
            else => unreachable,
        };
    }

    const c = rc.?;
    return switch (x.op) {
        .cmp_ult => if (r.umax < c) .constant(1) else if (r.umin >= c) .constant(0) else null,
        .cmp_ule => if (r.umax <= c) .constant(1) else if (r.umin > c) .constant(0) else null,
        .cmp_lt => blk: {
            const sc: i64 = @bitCast(c);
            break :blk if (r.smax < sc) .constant(1) else if (r.smin >= sc) .constant(0) else null;
        },
        .cmp_le => blk: {
            const sc: i64 = @bitCast(c);
            break :blk if (r.smax <= sc) .constant(1) else if (r.smin > sc) .constant(0) else null;
        },
        else => unreachable,
    };
}

fn inBlocks(f: *const F, blocks: []const Block, v: Id) bool {
    for (blocks) |b| {
        const info = f.blocks.items[b];
        if (v >= info.inst_start and v < info.inst_end) return true;
    }
    return false;
}

/// Where one turn can go.
const Ways = struct {
    f: *const F,
    blocks: []const Block,
    says: []const ?bool,
    /// Of the blocks so far.
    reached: []bool,

    fn open(w: Ways, from: Block, to: Block) bool {
        const k = mem.findScalar(Block, w.blocks, from) orelse return false;
        if (!w.reached[k]) return false;
        const end = w.f.terminator(from);
        const said = w.says[k] orelse return true;
        return (if (said) end.rhs else end.aux) == to;
    }

    fn phi(w: Ways, known: *const AutoHashMapUnmanaged(Id, ?Known), id: Id) ?Known {
        var all: ?Known = null;
        for (w.f.phiArgsOf(id)) |arg| {
            if (!w.open(arg.block, w.f.insts.items(.aux)[id])) continue;
            const one = of(w.f, known, arg.value) orelse return null;
            if (all) |x| if (!x.near(one) or x.by != one.by) return null;
            all = one;
        }
        return all;
    }
};

/// What a load gives, if the data is constant and the image knows it already.
fn constantAt(f: *const F, module: ?*const ssa.Module, known: *const AutoHashMapUnmanaged(Id, ?Known), id: Id) ?u64 {
    const m = module orelse return null;
    const x = f.insts.get(id);
    const width = x.op.accessWidth();
    if (width == 0 or width > 8 or !x.ty.isInt()) return null;
    const at = of(f, known, x.lhs) orelse return null;
    if (at.from == NONE or at.also != NONE) return null;
    var place = f.insts.get(at.from);
    const offset = at.by +% x.rhs;
    if (place.op == .str_ptr) {
        if (offset > place.rhs or width > place.rhs - offset) return null;
        place.rhs = width;
    } else if (place.op != .global_addr or offset > std.math.maxInt(u32) - place.lhs) return null;
    place.lhs += @intCast(offset);
    const there = m.constant(place);
    // What the loader fills in, nobody knows.
    if (there.bytes.len < width) return null;
    for (there.pointers) |p| if (p.at < place.lhs + width) return null;
    const bytes = there.bytes[0..width];
    var word: u64 = 0;
    for (bytes, 0..) |byte, k| word |= @as(u64, byte) << @intCast(8 * k);
    return word;
}

/// What an operand in the loop is in this turn.
fn of(f: *const F, known: *const AutoHashMapUnmanaged(Id, ?Known), id: Id) ?Known {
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
    for (0..16) |_| {
        const x = f.insts.get(k.from);
        switch (x.op) {
            .const_u64 => return .constant(x.constVal() +% k.by),
            .copy => k.from = x.lhs,
            .reinterpret => if (address(f, x)) {
                k.from = x.lhs;
            } else return k,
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

/// A pointer read as a word, or the other way round.
fn address(f: *const F, x: ssa.Inst) bool {
    const from = f.insts.items(.ty)[x.lhs];
    return (x.ty == .u64 or x.ty == .ptr) and (from == .u64 or from == .ptr);
}

fn value(f: *const F, known: *const AutoHashMapUnmanaged(Id, ?Known), id: Id) ?Known {
    const x = f.insts.get(id);
    if (x.op == .const_u64) return .constant(x.constVal());
    if (x.op == .copy or x.op == .reinterpret and address(f, x)) return of(f, known, x.lhs);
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

fn write(a: A, f: *F, s: A, loop: Loop, copies: *ArrayList(repair.Copy), scopes: *u32) !void {
    const old_inst_len = f.insts.len;
    const old_blk_len = f.blocks.items.len;
    // Identify loop-defined `const_u64` values used outside `loop.blocks` so they are hoisted into the
    // turn-0 header block (which strictly dominates every turn and exit) rather than merged by
    // SSA repair into exit phis (which would invalidate mandatory-constant operands like `vshuf_u32x4`).
    const hoisted_const = try s.alloc(Id, old_inst_len);
    @memset(hoisted_const, NONE);
    var escaped_consts: ArrayList(Id) = .empty;
    for (0..old_blk_len) |bi| {
        if (mem.findScalar(Block, loop.blocks, @intCast(bi)) != null) continue;
        const info = f.blocks.items[bi];
        for (info.inst_start + 1..info.inst_end) |u| {
            var inputs = f.operands(u);
            while (inputs.next()) |input| {
                const v = input.value;
                if (v >= old_inst_len or hoisted_const[v] != NONE) continue;
                if (f.insts.items(.op)[v] != .const_u64) continue;
                if (inBlocks(f, loop.blocks, v)) {
                    hoisted_const[v] = v;
                    try escaped_consts.append(s, v);
                }
            }
        }
    }

    const map = try s.alloc(Id, old_inst_len);
    for (map, 0..) |*id, i| id.* = @intCast(i);
    const to = try s.alloc(Block, old_blk_len);
    const head = f.blocks.items[loop.header];
    // The constants stand before what ends the header: its terminator, and the call of an `unwind`.
    const first_end = head.inst_end - 1 - @intFromBool(f.terminator(loop.header).op == .unwind);
    var before = loop.pre;
    for (loop.turns, 0..) |now, turn| {
        const says = now.says;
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
            for (info.inst_start..info.inst_end) |i| {
                if (turn == 0 and i == first_end) {
                    for (escaped_consts.items) |c| {
                        hoisted_const[c] = id;
                        id += 1;
                    }
                }
                if (i == info.inst_end - 1) break;
                map[i] = id;
                id += 1;
            }
            id += 1 + @as(Id, @intFromBool(said != null));
        }
        // Redirect all outside uses before `thread.arrive` copies exit phi inputs.
        if (turn == 0 and escaped_consts.items.len != 0) {
            for (0..old_blk_len) |b| {
                if (mem.findScalar(Block, loop.blocks, @intCast(b)) != null) continue;
                const info = f.blocks.items[b];
                for (info.inst_start + 1..info.inst_end) |i| {
                    var inputs = f.operands(i);
                    while (inputs.next()) |input| {
                        if (input.value < old_inst_len and hoisted_const[input.value] != NONE) {
                            input.set(f, @intCast(i), hoisted_const[input.value]);
                        }
                    }
                }
            }
        }
        for (loop.blocks, says) |b, said| {
            const info = f.blocks.items[b];
            const new = to[b];
            const start: u32 = @intCast(f.insts.len);
            for (info.inst_start..info.inst_end) |i| {
                if (turn == 0 and i == first_end) for (escaped_consts.items) |c| try f.insts.append(a, f.insts.get(c));
                if (i == info.inst_end - 1) break;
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
                for (now.reads) |read| {
                    if (read.id == i) {
                        x = .makeConst(x.ty, read.word);
                    }
                }
                std.debug.assert(map[i] == f.insts.len);
                try f.insts.append(a, x);
                if (x.op != .block and f.insts.items(.op)[i] != .const_u64) {
                    try copies.append(s, .{ .value = @intCast(i), .block = new, .copy = map[i] });
                }
            }
            var end = f.terminator(b);
            const old = end;
            const asked: Id = @intCast(f.insts.len);
            if (said) |c| try f.insts.append(a, .makeConst(.u64, @intFromBool(c)));
            try relocated(a, f, info.inst_end - 1, &end, map, to);
            if (said != null) end.lhs = asked;
            try f.insts.append(a, end);
            const preds: u32 = @intCast(f.block_preds.items.len);
            if (b == loop.header) try f.block_preds.append(a, before) else for (0..info.preds_len) |i| {
                try f.block_preds.append(a, to[f.predsOf(b)[i]]);
            }
            try f.blocks.append(a, .{
                .inst_start = start,
                .inst_end = @intCast(f.insts.len),
                .preds_start = preds,
                .preds_len = @intCast(f.block_preds.items.len - preds),
            });
            for (old.edges()) |out| {
                if (out != NONE and mem.findScalar(Block, loop.blocks, out) == null) {
                    try thread.arrive(a, f, out, b, new, map, 0);
                }
            }
        }
        // The way back goes to the loop, until the next turn stands in front of it.
        cfg.retarget(f, to[loop.latch], to[loop.header], loop.header);
        cfg.retarget(f, before, loop.header, to[loop.header]);
        before = to[loop.latch];
    }
    // Into the loop as from the last turn.
    const preds = f.block_preds.items[head.preds_start..][0..head.preds_len];
    preds[mem.findScalar(Block, preds, loop.pre).?] = before;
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

test "extra turns need an indexed local that becomes a known field" {
    const t = std.testing;
    for ([_]bool{ true, false }) |fixed| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "local", &.{ .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const seed = try b.param(0);
        const offset = try b.param(1);
        const slot = try b.stackAlloc(128, 8);
        const one = try b.constU64(1);
        const limit = try b.constU64(8);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, limit), body, exit);
        b.switchToBlock(body);
        var sum = seed;
        for (0..cost.short_loop_insts / 8) |_| sum = try b.add(sum, i);
        const index = if (fixed) i else try b.add(i, offset);
        try b.store64(try b.gep(slot, index, 8), sum, 0);
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(try b.load64(slot, 56));
        var f = try b.finish();
        try t.expectEqual(fixed, try run(a, &f, null, a));
        try ssa.validateFunc(a, &f, null);
        const m: ssa.Module = .{};
        var interp = ssa.Interp.init(a, &m, .{});
        const result = try interp.run(&f, &.{ .{ .word = 2 }, .{ .word = 0 } });
        try t.expectEqual(2 + 7 * (cost.short_loop_insts / 8), try result.bits());
    }
}

test "the outer counter fixes the start of each inner loop" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "pairs", &.{.u64}, .u64);
    const entry = try b.createBlock();
    const outer = try b.createBlock();
    const start = try b.createBlock();
    const inner = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const one = try b.constU64(1);
    const limit = try b.constU64(4);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(2, entry, try b.param(0));
    try b.jump(outer);
    b.switchToBlock(outer);
    const i = try b.readVar(0, outer);
    try b.branch(try b.cmp(.cmp_ult, i, limit), start, exit);
    b.switchToBlock(start);
    const next = try b.add(i, one);
    try b.writeVar(0, start, next);
    try b.writeVar(1, start, next);
    try b.jump(inner);
    b.switchToBlock(inner);
    const j = try b.readVar(1, inner);
    try b.branch(try b.cmp(.cmp_ult, j, limit), body, outer);
    b.switchToBlock(body);
    try b.writeVar(2, body, try b.add(try b.readVar(2, body), try b.mul(j, next)));
    try b.writeVar(1, body, try b.add(j, one));
    try b.jump(inner);
    b.switchToBlock(exit);
    try b.ret(try b.readVar(2, exit));
    var f = try b.finish();
    const m: ssa.Module = .{};
    var interp = ssa.Interp.init(a, &m, .{});
    const args = [_]ssa.Interp.Value{.{ .word = 17 }};
    const want = try (try interp.run(&f, &args)).bits();
    try t.expectEqual(42, want);
    try t.expect(try run(a, &f, &m, a));
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(want, try (try interp.run(&f, &args)).bits());
    _ = try @import("pipeline.zig").optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(want, try (try interp.run(&f, &args)).bits());
    try t.expectEqual(null, mem.findScalar(ssa.Op, f.insts.items(.op), .phi));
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
    try t.expect(try run(a, &f, null, a));
    try ssa.validateFunc(a, &f, null);
    _ = try cfg.simplify(a, &f, a, null);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try t.expectEqual(1, f.blocks.items.len);
    try t.expectEqual(3, mem.countScalar(ssa.Op, ops, .store8));
    try t.expectEqual(null, mem.findScalar(ssa.Op, ops, .phi));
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
        try t.expectEqual(!far, try run(a, &f, null, a));
        try ssa.validateFunc(a, &f, null);
        _ = try cfg.simplify(a, &f, a, null);
        try t.expectEqual(@as(usize, if (far) 1 else 3), mem.countScalar(ssa.Op, f.insts.items(.op), .store8));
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
    try t.expect(!try run(a, &f, null, a));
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
    const sides = [2]Id{
        try b.know(here, .{ .nonzero = true }),
        try b.know(try b.gep(here, try b.constU64(1), 8), .{ .nonzero = true }),
    };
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
    try t.expect(try run(a, &f, null, a));
    try ssa.validateFunc(a, &f, null);
    _ = try cfg.simplify(a, &f, a, null);
    var named: ArrayList(Id) = .empty;
    defer named.deinit(a);
    for (0..f.insts.len) |k| {
        if (f.insts.items(.op)[k] == .copy and f.borrow(@intCast(k)) != null) try named.append(a, @intCast(k));
    }
    try t.expectEqual(6, named.items.len);
    for (named.items, 0..) |x, n| {
        for (named.items[n + 1 ..], n + 1..) |y, m| {
            try t.expectEqual(n / 2 == m / 2, f.separate(x, y));
        }
    }
}

test "a cleanup that can unwind has its own landing pad on every turn" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "nested", &.{}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const latch = try b.createBlock();
    const cleanup = try b.createBlock();
    const nested = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(2)), body, exit);
    b.switchToBlock(body);
    _ = try b.call(0, .void, &.{});
    try b.unwind(latch, cleanup);
    b.switchToBlock(latch);
    try b.writeVar(0, latch, try b.add(i, try b.constU64(1)));
    try b.jump(header);
    b.switchToBlock(cleanup);
    _ = try b.caught(.cleanup);
    _ = try b.call(1, .void, &.{});
    try b.unwind(exit, nested);
    b.switchToBlock(nested);
    _ = try b.caught(.cleanup);
    try b.trap();
    b.switchToBlock(exit);
    try b.ret(null);
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);
    try t.expect(try run(a, &f, null, a));
    try ssa.validateFunc(a, &f, null);
    _ = try cfg.simplify(a, &f, a, null);
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(4, mem.countScalar(ssa.Op, f.insts.items(.op), .caught));
}

test "a loop behind a call that can unwind is written out like any other" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "behind", &.{.ptr}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const pad = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const words = try b.param(0);
    try b.writeVar(0, entry, try b.constU64(0));
    _ = try b.call(0, .void, &.{});
    try b.unwind(loop, pad);
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    try b.store64(try b.gep(words, i, 8), i, 0);
    const next = try b.add(i, try b.constU64(1));
    try b.writeVar(0, loop, next);
    try b.branch(try b.cmp(.cmp_ult, next, try b.constU64(3)), loop, exit);
    b.switchToBlock(pad);
    _ = try b.caught(.cleanup);
    try b.trap();
    b.switchToBlock(exit);
    try b.ret(null);
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(try run(a, &f, null, a));
    try ssa.validateFunc(a, &f, null);
    _ = try cfg.simplify(a, &f, a, null);
    try t.expectEqual(null, mem.findScalar(ssa.Op, f.insts.items(.op), .phi));
    try t.expectEqual(3, mem.countScalar(ssa.Op, f.insts.items(.op), .store64));
}

test "an interpreter with a constant program becomes what the program says" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ true, false }) |given| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        for ([_][]const u8{ "first", "second" }) |name| {
            var g = try ssa.SsaBuilder.init(a, name, &.{.u64}, .void);
            defer g.deinit();
            g.switchToBlock(try g.createBlock());
            try g.ret(null);
            _ = try m.addFunction(a, try g.finish());
        }
        const program = try m.addRodata(a, &.{ 1, 2, 2, 1, 0 });
        var b = try ssa.SsaBuilder.init(a, "runs", &.{.ptr}, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const which = try b.createBlock();
        const calls = [2]Block{ try b.createBlock(), try b.createBlock() };
        const pads = [2]Block{ try b.createBlock(), try b.createBlock() };
        const latch = try b.createBlock();
        const cleanup = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        try b.writeVar(0, entry, try b.reinterpret(if (given) try b.strPtr(program, 5) else try b.param(0), .u64));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(header);
        b.switchToBlock(header);
        const at = try b.readVar(0, header);
        const op = try b.load8(at, 0);
        try b.branch(try b.cmp(.cmp_eq, op, try b.constU64(0)), exit, which);
        b.switchToBlock(which);
        try b.branch(try b.cmp(.cmp_eq, op, try b.constU64(1)), calls[0], calls[1]);
        for (calls, pads, 0..) |block, pad, callee| {
            b.switchToBlock(block);
            _ = try b.call(@intCast(callee), .void, &.{try b.readVar(1, block)});
            try b.unwind(latch, pad);
            b.switchToBlock(pad);
            try b.writeVar(2, pad, try b.caught(.cleanup));
            try b.jump(cleanup);
        }
        b.switchToBlock(latch);
        try b.writeVar(0, latch, try b.add(at, try b.constU64(1)));
        try b.writeVar(1, latch, try b.add(try b.readVar(1, latch), try b.constU64(1)));
        try b.jump(header);
        b.switchToBlock(cleanup);
        const panic = try b.readVar(2, cleanup);
        _ = try b.call(0, .void, &.{try b.reinterpret(panic, .u64)});
        try b.trap();
        b.switchToBlock(exit);
        try b.ret(null);
        const id = try m.addFunction(a, try b.finish());
        try ssa.validateModule(a, &m);
        const f = &m.functions.items[id];
        try t.expectEqual(given, try run(a, f, &m, a));
        if (!given) continue;
        try ssa.validateModule(a, &m);
        _ = try cfg.simplify(a, f, a, null);
        try ssa.validateModule(a, &m);
        var order: ArrayList(u32) = .empty;
        defer order.deinit(a);
        for (0..f.insts.len) |i| {
            const x = f.insts.get(i);
            try t.expect(!x.op.isLoad());
            if (x.op == .call and f.unwinds(i)) try order.append(a, x.aux);
        }
        try t.expectEqualSlices(u32, &.{ 0, 1, 1, 0 }, order.items);
    }
}

test "small upper-bounded early-exit loop fully unrolls and folds 7 * i shifts" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "varint_min10", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const early = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const ptr = try b.param(0);
    const len = try b.param(1);
    const ten = try b.constU64(10);
    const limit = try b.select(.u64, try b.cmp(.cmp_ult, len, ten), len, ten);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, limit), body, exit);
    b.switchToBlock(body);
    const byte = try b.load8(try b.gep(ptr, i, 1), 0);
    const next_acc = try b.bitOr(
        acc,
        try b.shl(try b.bitAnd(byte, try b.constU64(0x7f)), try b.mul(i, try b.constU64(7))),
    );
    try b.branch(try b.cmp(.cmp_ult, byte, try b.constU64(0x80)), early, latch);
    b.switchToBlock(early);
    try b.ret(next_acc);
    b.switchToBlock(latch);
    try b.writeVar(1, latch, next_acc);
    try b.writeVar(0, latch, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.ret(try b.constU64(0));

    const orig = try b.finish();
    defer {
        var o = orig;
        o.deinit(a);
    }
    var opt = try orig.clone(a);
    defer opt.deinit(a);

    try t.expect(try run(a, &opt, null, a));
    try ssa.validateFunc(a, &opt, null);
    _ = try @import("pipeline.zig").optimizeFunc(a, &opt);
    try ssa.validateFunc(a, &opt, null);
    // Fully unrolled: no `mul` remains and no natural loop headers remain.
    try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, opt.insts.items(.op), .mul));
    var tree = try ssa.computeDominators(a, &opt);
    defer tree.deinit(a);
    const nodes = try @import("loop_tree.zig").build(a, &opt, &tree);
    defer a.free(nodes);
    for (nodes) |n| try t.expect(!n.header);

    const m: ssa.Module = .{};
    const samples = [_][]const u8{
        &.{0x42},
        &.{ 0xa1, 0x7e },
        &.{ 0xef, 0xfd, 0xb5, 0xf5, 0x0f },
        &.{ 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01 },
        &.{ 0x80, 0x80 },
    };
    for (samples) |bytes| {
        var interp_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 16 });
        var interp_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 16 });
        const s0 = try interp_orig.allocate(@intCast(bytes.len), 1);
        const s1 = try interp_opt.allocate(@intCast(bytes.len), 1);
        for (bytes, 0..) |byte_val, idx| {
            try interp_orig.store(.{ .slot = s0 }, @intCast(idx), 1, .{ .word = byte_val });
            try interp_opt.store(.{ .slot = s1 }, @intCast(idx), 1, .{ .word = byte_val });
        }
        const r0 = try interp_orig.run(&orig, &.{ .{ .slot = s0 }, .{ .word = bytes.len } });
        const r1 = try interp_opt.run(&opt, &.{ .{ .slot = s1 }, .{ .word = bytes.len } });
        try t.expectEqual(try r0.bits(), try r1.bits());
    }
}

test "short_loops refuses irreducible inner cycles instead of folding incomplete phis" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "irred", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const blk_a = try b.createBlock();
    const blk_b = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const mode = try b.param(0);
    const n = try b.param(1);
    const limit = try b.add(try b.bitAnd(n, try b.constU64(1)), try b.constU64(1));
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    try b.writeVar(2, head, try b.constU64(0));
    try b.branch(mode, blk_a, blk_b);
    b.switchToBlock(blk_a);
    const tv = try b.readVar(2, blk_a);
    try b.branch(try b.cmp(.cmp_ult, tv, limit), blk_b, latch);
    b.switchToBlock(blk_b);
    try b.writeVar(1, blk_b, try b.add(try b.readVar(1, blk_b), try b.constU64(1)));
    try b.writeVar(2, blk_b, try b.constU64(2));
    try b.jump(blk_a);
    b.switchToBlock(latch);
    const next_i = try b.add(i, try b.constU64(1));
    try b.writeVar(0, latch, next_i);
    try b.branch(try b.cmp(.cmp_ult, next_i, try b.constU64(2)), head, exit);
    try b.sealBlock(head);
    try b.sealBlock(blk_a);
    try b.sealBlock(blk_b);
    b.switchToBlock(exit);
    try b.ret(acc);
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(!try run(a, &f, null, a));
}

test "a bounded loop behind a call that can unwind is written out, and an escaping constant stays one" {
    const t = std.testing;
    const a = t.allocator;
    // 1. The block before the loop ends in `call; unwind(head, pad)`. The second turn knows that it is the last.
    {
        var b = try ssa.SsaBuilder.init(a, "unwind_pre_short", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const pad = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const lim = try b.bitAnd(try b.param(0), try b.constU64(1));
        try b.writeVar(0, entry, try b.constU64(0));
        _ = try b.call(0, .void, &.{});
        try b.unwind(head, pad);
        b.switchToBlock(pad);
        _ = try b.caught(.cleanup);
        try b.trap();
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, lim), body, exit);
        b.switchToBlock(body);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(i);
        var f = try b.finish();
        defer f.deinit(a);
        try t.expect(try run(a, &f, null, a));
        try ssa.validateFunc(a, &f, null);
        _ = try cfg.simplify(a, &f, a, null);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(1, mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
    }
    // 2. Escaping header-defined `const_u64` used by `vshuf_u32x4` after unrolled bounded loop stays a constant.
    {
        var b = try ssa.SsaBuilder.init(a, "vshuf_short", &.{ .u64, .ptr }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const lim = try b.bitAnd(try b.param(0), try b.constU64(3));
        const ptr = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const mask = try b.constU64(0x1b);
        try b.branch(try b.cmp(.cmp_ult, i, lim), body, exit);
        b.switchToBlock(body);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        const vec = try b.load128(.u8x16, ptr, 0);
        const shuf = try b.v128(.vshuf_u32x4, vec, mask);
        try b.store128(ptr, shuf, 0);
        try b.ret(null);
        var f = try b.finish();
        defer f.deinit(a);
        try ssa.validateFunc(a, &f, null);
        try t.expect(try run(a, &f, null, a));
        try ssa.validateFunc(a, &f, null);
    }
}

test "a constant that leaves a short loop does not come between a call and its landing pad" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |behind| {
        var b = try ssa.SsaBuilder.init(a, "f", &.{}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const pad = try b.createBlock();
        const head = try b.createBlock();
        const after = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        try b.writeVar(0, entry, try b.constU64(0));
        if (behind) {
            const outer = try b.createBlock();
            _ = try b.call(0, .void, &.{});
            try b.unwind(head, outer);
            b.switchToBlock(outer);
            _ = try b.caught(.cleanup);
            try b.trap();
        } else try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const word = try b.constU64(77);
        _ = try b.call(0, .void, &.{});
        try b.unwind(after, pad);
        b.switchToBlock(after);
        try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(2)), body, exit);
        b.switchToBlock(body);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(word);
        b.switchToBlock(pad);
        _ = try b.caught(.cleanup);
        try b.trap();
        var f = try b.finish();
        defer f.deinit(a);
        try t.expect(try run(a, &f, null, a));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        for (ops, 0..) |op, at| if (op == .call) try t.expectEqual(.unwind, ops[at + 1]);
    }
}
