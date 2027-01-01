//! Moves a computation closer to its uses without making it run more often.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cost = @import("cost.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

const Move = struct { at: Id, from: u32, id: Id };

/// Blocks keep their numbers and edges, so `tree` stays right.
pub fn run(a: A, f: *F, tree: *const ssa.DomInfo, scratch: A) !bool {
    // The nearest block that dominates every use of a value.
    const uses = try scratch.alloc(Block, f.insts.len);
    defer scratch.free(uses);
    @memset(uses, NONE);
    for (tree.rpo_order) |b| {
        var phi = f.blocks.items[b].inst_start + 1;
        while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
            for (f.phiArgsOf(phi)) |arg| {
                if (tree.rpo_num[arg.block] != NONE) use(tree, uses, arg.value, arg.block);
            }
        }
    }
    var moves: std.ArrayList(Move) = .empty;
    defer moves.deinit(scratch);
    // Users come before what they use: every other use is below its definition.
    var n = tree.rpo_order.len;
    while (n > 0) {
        n -= 1;
        const b = tree.rpo_order[n];
        const info = f.blocks.items[b];
        var id = info.inst_end;
        while (id > info.inst_start + 1) {
            id -= 1;
            const x = f.insts.get(id);
            if (x.op == .phi) continue;
            var to = side(f, tree, uses, b, id, x);
            if (to != b) {
                try moves.append(scratch, .{ .at = f.bodyOf(to), .from = @intCast(n), .id = id });
            } else if (update(f, b, id, x, uses[id])) |at| {
                to = uses[id];
                try moves.append(scratch, .{ .at = at, .from = @intCast(n), .id = id });
            }
            var inputs = f.operands(id);
            while (inputs.next()) |input| use(tree, uses, input.value, to);
        }
    }
    var changed = false;
    if (moves.items.len != 0) {
        try move(a, f, scratch, moves.items);
        changed = true;
    }
    if (try sinkLocalLoads(a, f, scratch)) changed = true;
    return changed;
}

fn isPlainLoad(op: ssa.Op) bool {
    return switch (op) {
        .load8, .load16, .load32, .load64 => true,
        else => false,
    };
}

fn isLocalAddrOp(op: ssa.Op) bool {
    return switch (op) {
        .add, .sub, .gep => true,
        else => false,
    };
}

/// Strictly pure, total, non-trapping, non-floating-point, non-memory ops that a plain load can
/// cross within a single basic block without altering fault ordering or FP state.
fn isPureTotalInt(op: ssa.Op) bool {
    return switch (op) {
        .nop,
        .const_u64,
        .fn_ptr,
        .str_ptr,
        .global_addr,
        .copy,
        .reinterpret,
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
        .ror,
        .ror32,
        .gep,
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        .select,
        => true,
        else => false,
    };
}

/// Sinks same-block plain loads (and any single-use local address op feeding them) directly before
/// their first use when separated only by pure total integer ops (or later loads already sunk past
/// that use), shortening live ranges and enabling backend memory-operand folding.
fn sinkLocalLoads(a: A, f: *F, scratch: A) !bool {
    const n = f.insts.len;
    if (n == 0) return false;
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);

    const use_count = try scratch.alloc(u32, n);
    defer scratch.free(use_count);
    @memset(use_count, 0);

    const first_local_use = try scratch.alloc(Id, n);
    defer scratch.free(first_local_use);
    @memset(first_local_use, NONE);

    for (f.blocks.items) |info| {
        var u = info.inst_start + 1;
        while (u < info.inst_end) : (u += 1) {
            if (ops[u] == .phi) {
                for (f.phiArgsOf(u)) |arg| {
                    if (arg.value < n) use_count[arg.value] +|= 1;
                }
                continue;
            }
            var inputs = f.operands(u);
            while (inputs.next()) |input| {
                const v = input.value;
                if (v >= n) continue;
                use_count[v] +|= 1;
                if (v > info.inst_start and v < u and first_local_use[v] == NONE) {
                    first_local_use[v] = u;
                }
            }
        }
    }

    const moved_to = try scratch.alloc(Id, n);
    defer scratch.free(moved_to);
    @memset(moved_to, NONE);

    var moves: std.ArrayList(Move) = .empty;
    defer moves.deinit(scratch);

    const max_scan: u32 = 128;
    for (f.blocks.items, 0..) |info, b| {
        if (info.inst_end <= info.inst_start + 3) continue;
        var id = info.inst_end - 1;
        while (id > info.inst_start + 1) {
            id -= 1;
            if (!isPlainLoad(ops[id])) continue;
            const target = first_local_use[id];
            if (target == NONE or target <= id + 1 or target >= info.inst_end) continue;
            if (target - id > max_scan) continue;
            if (ops[target] == .unwind or moved_to[target] != NONE) continue;

            const clear = blk: {
                var mid = id + 1;
                while (mid < target) : (mid += 1) {
                    const mop = ops[mid];
                    if (isPureTotalInt(mop)) {
                        // Never sink a load that directly reads an induction phi past that phi's counter update,
                        // which `update()` intentionally sinks after the last read of the old phi value.
                        if ((mop == .add or mop == .sub) and ops[lhs[mid]] == .phi and ops[rhs[mid]] == .const_u64 and
                            lhs[id] == lhs[mid])
                        {
                            break :blk false;
                        }
                        continue;
                    }
                    if (isPlainLoad(mop) and moved_to[mid] != NONE and moved_to[mid] >= target) continue;
                    break :blk false;
                }
                break :blk true;
            };
            if (!clear) continue;

            moved_to[id] = target;
            try moves.append(scratch, .{ .at = target, .from = @intCast(b), .id = id });

            const addr_id = lhs[id];
            if (addr_id > info.inst_start and
                addr_id < id and
                use_count[addr_id] == 1 and
                moved_to[addr_id] == NONE and
                isLocalAddrOp(ops[addr_id]))
            {
                const addr_crosses_counter = blk: {
                    var mid = addr_id + 1;
                    while (mid < target) : (mid += 1) {
                        const mop = ops[mid];
                        if ((mop == .add or mop == .sub) and ops[lhs[mid]] == .phi and ops[rhs[mid]] == .const_u64) {
                            const phi = lhs[mid];
                            if (lhs[addr_id] == phi or rhs[addr_id] == phi) break :blk true;
                        }
                    }
                    break :blk false;
                };
                if (!addr_crosses_counter) {
                    moved_to[addr_id] = target;
                    try moves.append(scratch, .{ .at = target, .from = @intCast(b), .id = addr_id });
                }
            }
        }
    }

    if (moves.items.len == 0) return false;
    try move(a, f, scratch, moves.items);
    return true;
}

fn use(tree: *const ssa.DomInfo, uses: []Block, id: Id, at: Block) void {
    if (id >= uses.len) return;
    var both = uses[id];
    if (both == NONE) {
        uses[id] = at;
        return;
    }
    while (!tree.dominates(both, at)) both = tree.idom[both];
    uses[id] = both;
}

/// Where the value of `id` is best made. Each step goes from a branch to a side that nothing else reaches, so it
/// never goes into a loop.
fn side(f: *const F, tree: *const ssa.DomInfo, uses: []const Block, b: Block, id: Id, x: ssa.Inst) Block {
    // A slot has its place in the frame wherever it is named, and nothing is in it yet.
    if (!x.op.isPureValue() and x.op != .stack_alloc or x.op == .const_u64 or uses[id] == NONE or uses[id] == b) {
        return b;
    }
    if (x.ty != .u64 and x.ty != .i1 and x.ty != .ptr) return b;
    var at = b;
    for (0..cost.sink_steps) |_| {
        const end = f.terminator(at);
        if (end.op != .branch) break;
        for (end.edges()) |to| {
            if (f.predsOf(to).len == 1 and tree.dominates(to, uses[id])) break;
        } else break;
        if (at == b and x.op != .stack_alloc and !cost.sinks(f, x, end.lhs)) break;
        at = for (end.edges()) |to| {
            if (f.predsOf(to).len == 1 and tree.dominates(to, uses[id])) break to;
        } else unreachable;
    }
    return at;
}

/// Make the next counter after the old one dies, in the same block or where
/// two paths meet. Then the update can reuse the old counter's register.
/// Across blocks the destination needs several predecessors so that side()
/// cannot move a user ahead of us. Within a block we stop at the first use.
fn update(f: *const F, b: Block, id: Id, x: ssa.Inst, join: Block) ?Id {
    if (join == NONE or (x.op != .add and x.op != .sub) or x.ty != .u64) return null;
    const ops = f.insts.items(.op);
    if (ops[x.lhs] != .phi or ops[x.rhs] != .const_u64) return null;
    for (f.phiArgsOf(x.lhs)) |arg| {
        if (arg.block == join and arg.value == id) break;
    } else return null;
    if (join != b) {
        // Every path back to the join passes through b, so the update runs at most once.
        if (f.predsOf(join).len != 2) return null;
        for (f.predsOf(join)) |pred| {
            var at = pred;
            for (0..cost.sink_steps) |_| {
                if (at == b) break;
                const preds = f.predsOf(at);
                if (preds.len != 1) return null;
                at = preds[0];
            } else return null;
        }
    }
    var at = if (join == b) id + 1 else f.bodyOf(join);
    var old = false;
    while (at < f.blocks.items[join].inst_end) : (at += 1) {
        var inputs = f.operands(at);
        while (inputs.next()) |input| {
            if (input.value == id) return if (old) at else null;
            if (input.value == x.lhs) old = true;
        }
    }
    // A use only on the back edge belongs just before the jump. Never
    // separate a call from the unwind instruction that follows it.
    return if (old and ops[at - 1] != .unwind) at - 1 else null;
}

fn earlier(_: void, x: Move, y: Move) bool {
    if (x.at != y.at) return x.at < y.at;
    return if (x.from != y.from) x.from < y.from else x.id < y.id;
}

fn move(a: A, f: *F, scratch: A, moves: []Move) !void {
    std.mem.sortUnstable(Move, moves, {}, earlier);
    var plan: Plan = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    const base: Id = @intCast(f.insts.len);
    var first: usize = 0;
    for (moves, 0..) |m, i| {
        _ = try plan.emit(f.insts.get(m.id));
        if (i + 1 != moves.len and moves[i + 1].at == m.at) continue;
        try plan.stage(m.at, .insert);
        for (moves[first .. i + 1], first..) |done, k| try plan.replace(done.id, base + @as(Id, @intCast(k)));
        first = i + 1;
    }
    _ = try plan.commit(a, f);
}

test "a loop updates its counter after the last store of the old value" {
    try checkCounter(true, true);
    try checkCounter(false, true);
}

test "a single block updates its counter after the old value dies" {
    try checkCounter(true, false);
    try checkCounter(false, false);
}

fn checkCounter(compare_at_end: bool, split: bool) !void {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "update", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const check = if (compare_at_end) head else try b.createBlock();
    const slow = if (split) try b.createBlock() else head;
    const join = if (split) try b.createBlock() else check;
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const limit = try b.param(1);
    const when = try b.param(2);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const current = try b.readVar(0, head);
    if (!compare_at_end) {
        try b.branch(try b.cmp(.cmp_ult, current, limit), check, exit);
        b.switchToBlock(check);
    }
    const next = try b.add(current, one);
    if (split) {
        try b.branch(try b.cmp(.cmp_eq, current, when), slow, join);
        b.switchToBlock(slow);
        try b.store64(p, current, 8);
        try b.jump(join);
        b.switchToBlock(join);
    }
    try b.store64(p, current, 0);
    try b.writeVar(0, join, next);
    if (compare_at_end) try b.branch(try b.cmp(.cmp_ult, next, limit), head, exit) else try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(if (compare_at_end) next else current);
    var f = try b.finish();
    defer f.deinit(a);
    var tree = try ssa.computeDominators(a, &f);
    defer tree.deinit(a);
    try t.expect(try run(a, &f, &tree, a));
    try ssa.validateFunc(a, &f, null);
    const info = f.blocks.items[join];
    const ops: []const ssa.Op = if (compare_at_end)
        &.{ .store64, .add, .cmp_ult, .branch }
    else
        &.{ .store64, .add, .jump };
    try t.expectEqualSlices(ssa.Op, ops, f.insts.items(.op)[f.bodyOf(join)..info.inst_end]);
    try t.expect(!try run(a, &f, &tree, a));
}

test "a value that one side of a branch uses is made there, with what it is made of" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "sink", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const yes = try b.createBlock();
    const no = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    const less = try b.cmp(.cmp_ult, x, y);
    const next = try b.add(x, less);
    const twice = try b.mul(next, next);
    const both = try b.add(x, try b.constU64(3));
    // The branch asks by the name that says that the word is a bool.
    const c = try b.know(less, .{ .below = 2 });
    try b.branch(c, yes, no);
    b.switchToBlock(yes);
    try b.ret(try b.add(twice, both));
    b.switchToBlock(no);
    try b.ret(both);
    var f = try b.finish();
    defer f.deinit(a);
    var tree = try ssa.computeDominators(a, &f);
    defer tree.deinit(a);
    try t.expect(try run(a, &f, &tree, a));
    try ssa.validateFunc(a, &f, null);
    const info = f.blocks.items[1];
    try t.expectEqualSlices(
        ssa.Op,
        &.{ .block, .add, .mul, .add, .ret },
        f.insts.items(.op)[info.inst_start..info.inst_end],
    );
    try t.expect(!try run(a, &f, &tree, a));
}

test "the slot of a message is made where the message is" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "refuse", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const good = blk: {
        b.switchToBlock(try b.createBlock());
        const good = try b.createBlock();
        const bad = try b.createBlock();
        const x = try b.param(0);
        const text = try b.stackAlloc(16, 8);
        const both = try b.stackAlloc(8, 8);
        try b.store64(both, x, 0);
        try b.branch(try b.cmp(.cmp_ult, x, try b.param(1)), good, bad);
        b.switchToBlock(bad);
        try b.store64(text, x, 8);
        _ = try b.call(0, .void, &.{text});
        try b.ret(x);
        break :blk .{ good, both };
    };
    b.switchToBlock(good[0]);
    try b.ret(try b.load64(good[1], 0));
    var f = try b.finish();
    defer f.deinit(a);
    var tree = try ssa.computeDominators(a, &f);
    defer tree.deinit(a);
    try t.expect(try run(a, &f, &tree, a));
    try ssa.validateFunc(a, &f, null);
    // The one that the entry writes stays there.
    for ([_]usize{ 1, 0, 1 }, f.blocks.items) |slots, info|
        try t.expectEqual(
            slots,
            std.mem.countScalar(ssa.Op, f.insts.items(.op)[info.inst_start..info.inst_end], .stack_alloc),
        );
}

test "same-block loads sink past pure integer ops to their first use while preserving load and store order" {
    const t = std.testing;
    const a = t.allocator;
    // 1. Positive: two loads before pure ALU sink in order right before their respective `add` consumers,
    //    bringing single-use address `add` ops along and reaching fixpoint on the second run.
    {
        var b = try ssa.SsaBuilder.init(a, "sink_loads", &.{ .ptr, .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const idx = try b.param(2);
        const acc = try b.param(3);
        const off = try b.shl(idx, try b.constU64(2));
        const a0 = try b.add(p0, off);
        const k = try b.load32(a0, 0);
        const a1 = try b.add(p1, off);
        const w = try b.load32(a1, 0);
        const s1 = try b.bitXor(try b.lsr(acc, try b.constU64(6)), try b.shl(acc, try b.constU64(26)));
        const t1 = try b.add(s1, k);
        const t2 = try b.add(t1, w);
        try b.ret(t2);
        var f = try b.finish();
        defer f.deinit(a);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        try t.expect(try run(a, &f, &tree, a));
        try ssa.validateFunc(a, &f, null);
        // Each `load32` now sits immediately before its exact consuming `add`, with `k` still before `w`,
        // and each single-use address `add` sits immediately before its `load32`.
        const ops = f.insts.items(.op);
        const lhss = f.insts.items(.lhs);
        const rhss = f.insts.items(.rhs);
        var load_pos: [2]usize = .{ 0, 0 };
        var found: usize = 0;
        for (ops, 0..) |op, i| {
            if (op == .load32) {
                load_pos[found] = i;
                found += 1;
            }
        }
        try t.expectEqual(@as(usize, 2), found);
        try t.expectEqual(ssa.Op.add, ops[load_pos[0] - 1]);
        try t.expectEqual(@as(Id, @intCast(load_pos[0] - 1)), lhss[load_pos[0]]);
        try t.expectEqual(ssa.Op.add, ops[load_pos[0] + 1]);
        try t.expectEqual(@as(Id, @intCast(load_pos[0])), rhss[load_pos[0] + 1]);
        try t.expectEqual(ssa.Op.add, ops[load_pos[1] - 1]);
        try t.expectEqual(@as(Id, @intCast(load_pos[1] - 1)), lhss[load_pos[1]]);
        try t.expectEqual(ssa.Op.add, ops[load_pos[1] + 1]);
        try t.expectEqual(@as(Id, @intCast(load_pos[1])), rhss[load_pos[1] + 1]);
        try t.expect(!try run(a, &f, &tree, a));
    }

    // 1b. Positive: two loads with the same consumer sink together in original order, while a shared address stays put.
    {
        var b = try ssa.SsaBuilder.init(a, "sink_equal_target", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const x = try b.param(1);
        const shared = try b.add(p, try b.constU64(8));
        const l0 = try b.load32(shared, 0);
        const l1 = try b.load32(shared, 4);
        const mixed = try b.bitXor(x, try b.constU64(0x55));
        const sum = try b.add(l0, l1);
        try b.ret(try b.add(sum, mixed));
        var f = try b.finish();
        defer f.deinit(a);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        try t.expect(try run(a, &f, &tree, a));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        const rhss = f.insts.items(.rhs);
        var load_pos: [2]usize = .{ 0, 0 };
        var found: usize = 0;
        for (ops, 0..) |op, i| {
            if (op == .load32) {
                load_pos[found] = i;
                found += 1;
            }
        }
        try t.expectEqual(@as(usize, 2), found);
        try t.expectEqual(load_pos[0] + 1, load_pos[1]);
        try t.expectEqual(@as(u32, 0), rhss[load_pos[0]]);
        try t.expectEqual(@as(u32, 4), rhss[load_pos[1]]);
        try t.expectEqual(ssa.Op.add, ops[load_pos[1] + 1]);
        try t.expect(!try run(a, &f, &tree, a));
    }

    // 1c. Regression: induction counter `update()` + `sinkLocalLoads` must reach fixpoint without oscillating.
    {
        var b = try ssa.SsaBuilder.init(a, "sink_counter_fixpoint", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const limit = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const next = try b.add(i, try b.constU64(1));
        const addr = try b.gep(p, i, 8);
        const v = try b.load64(addr, 0);
        const cont = try b.cmp(.cmp_ult, next, v);
        try b.writeVar(0, head, next);
        try b.branch(cont, head, exit);
        b.switchToBlock(exit);
        try b.ret(limit);
        var f = try b.finish();
        defer f.deinit(a);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        try t.expect(try run(a, &f, &tree, a));
        try ssa.validateFunc(a, &f, null);
        // Must reach fixpoint immediately on the second run (no oscillation between `update` and `sinkLocalLoads`).
        try t.expect(!try run(a, &f, &tree, a));
    }

    // 2. Negative: a load must NOT cross a store, integer division, FP op, or an unsunk load.
    {
        var b = try ssa.SsaBuilder.init(a, "sink_store_barrier", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const d = try b.param(2);
        const v0 = try b.load64(p0, 0);
        try b.store64(p1, d, 0);
        try b.ret(try b.add(v0, d));
        var f = try b.finish();
        defer f.deinit(a);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        try t.expect(!try run(a, &f, &tree, a));
    }
    {
        var b = try ssa.SsaBuilder.init(a, "sink_div_barrier", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const d = try b.param(1);
        const v0 = try b.load64(p0, 0);
        const q = try b.udiv(d, try b.constU64(3));
        try b.ret(try b.add(v0, q));
        var f = try b.finish();
        defer f.deinit(a);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        try t.expect(!try run(a, &f, &tree, a));
    }
    {
        var b = try ssa.SsaBuilder.init(a, "sink_fp_barrier", &.{ .ptr, .f64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const x = try b.param(1);
        const v0 = try b.load64(p0, 0);
        const r = try b.fsqrt(x);
        const bits = try b.reinterpret(r, .u64);
        try b.ret(try b.add(v0, bits));
        var f = try b.finish();
        defer f.deinit(a);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        try t.expect(!try run(a, &f, &tree, a));
    }
    {
        // Reversed load consumption order (`w` used before `k`): `k` must NOT cross `w`.
        var b = try ssa.SsaBuilder.init(a, "sink_loads_no_reorder", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const x = try b.param(2);
        const k = try b.load32(p0, 0);
        const w = try b.load32(p1, 0);
        const y = try b.add(x, w);
        try b.ret(try b.add(y, k));
        var f = try b.finish();
        defer f.deinit(a);
        var tree = try ssa.computeDominators(a, &f);
        defer tree.deinit(a);
        try t.expect(!try run(a, &f, &tree, a));
    }
}
