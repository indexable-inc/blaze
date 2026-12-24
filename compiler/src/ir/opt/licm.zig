//! Move invariants in stable SSA order. Compact once at the pass boundary.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Order = ssa.order;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Allocator = std.mem.Allocator;
const NONE = ssa.NONE;

pub fn runLicm(allocator: Allocator, func: *ssa.Function) !bool {
    if (func.blocks.items.len < 2) return false;
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    return runLicmWithScratch(allocator, func, arena.allocator());
}

fn invariantOperands(inst: ssa.Inst, owner: []const ssa.BlockId, inside: Bitset) bool {
    var inputs = inst.directOperands();
    while (inputs.next()) |input| if (inside.get(owner[input.value])) return false;
    return true;
}

fn earlier(nums: []const u32, a: u32, b: u32) bool {
    return nums[a] < nums[b];
}

/// Scratch is reset by the caller between passes.
pub fn runLicmWithScratch(a: Allocator, func: *ssa.Function, scratch: Allocator) !bool {
    return runLicmWithFacts(a, func, scratch, &.{});
}

pub fn runLicmWithFacts(_: Allocator, func: *ssa.Function, scratch: Allocator, callees: ssa.CalleeFacts) !bool {
    const blocks = func.blocks.items;
    if (blocks.len < 2) return false;
    // Cold-block layout creates backward edges even in acyclic functions.
    // A movable loop also needs a jump preheader entering a join.
    var backward = false;
    var preheader = false;
    for (blocks, 0..) |blk, b| {
        for (func.predsOf(@intCast(b))) |p| {
            backward = backward or p >= b;
            if (blk.preds_len > 1 and func.insts.items(.op)[blocks[p].inst_end - 1] == .jump) preheader = true;
        }
        if (backward and preheader) break;
    } else return false;

    const tree = try ssa.computeDominators(scratch, func);
    const body = try scratch.alloc(u32, blocks.len);
    const inside = try Bitset.init(scratch, blocks.len);
    var order = try Order.init(scratch, blocks, func.insts.len);
    const owner = order.owner;

    const ops = func.insts.items(.op);
    const aux = func.insts.items(.aux);
    // Outer loops first. Group every latch before testing memory effects.
    headers: for (tree.rpo_order[1..]) |h| {
        var pre: u32 = NONE;
        var count: usize = 1;
        var backedge = false;
        body[0] = h;
        inside.set(h);
        defer for (body[0..count]) |b| inside.clear(b);
        for (func.predsOf(h)) |p| {
            if (tree.dominates(h, p)) {
                backedge = true;
                if (!inside.testAndSet(p)) {
                    body[count] = p;
                    count += 1;
                }
            } else {
                if (pre != NONE or tree.idom[p] == NONE) continue :headers;
                pre = p;
            }
        }
        if (pre == NONE or !backedge) continue;
        const term = blocks[pre].inst_end - 1;
        if (ops[term] != .jump or aux[term] != h) continue;

        var cursor: usize = 1;
        while (cursor < count) : (cursor += 1) {
            for (func.predsOf(body[cursor])) |p| {
                if (tree.idom[p] == NONE or inside.testAndSet(p)) continue;
                body[count] = p;
                count += 1;
            }
        }
        const members = body[0..count];
        // Movable instructions never write. The dense scan remains valid
        // after an enclosing loop has lifted some of the original loads.
        const writes = @import("memory_ssa.zig").LoopWrites.collect(func, members, callees);
        const read_only = writes != null and writes.?.len == 0;

        // Dominators precede uses in RPO. Phis never move, so one sweep
        // computes the invariant fixed point even across block boundaries.
        std.mem.sortUnstable(u32, members, tree.rpo_num, earlier);
        // Follow the mandatory prefix of each iteration. A block reached
        // through only unconditional jumps executes even on a zero-trip exit.
        var mandatory = h;
        for (members) |b| {
            const blk = blocks[b];
            var instructions = order.body(b);
            while (instructions.next()) |i| {
                const inst = func.insts.get(i);
                const invariant = switch (inst.op) {
                    .udiv, .sdiv, .urem => read_only and b == mandatory and invariantOperands(inst, owner, inside),
                    // Only where every iteration has it: a test of the processor may stand before it.
                    .encoded => b == mandatory and for (func.callArgsOf(i)) |arg| {
                        if (inside.get(owner[arg])) break false;
                    } else true,
                    .load8, .load16, .load32, .load64, .load128 => blk: {
                        if (inside.get(owner[inst.lhs])) break :blk false;
                        const access = @import("memory_ssa.zig").Access.init(func, inst.lhs, inst.rhs, inst.op.accessWidth());
                        if (access.literal(func)) break :blk true;
                        if (!access.frozen(func) and (writes == null or !writes.?.unchanged(func, inst))) break :blk false;
                        if (b == mandatory) break :blk true;
                        // In-bounds loads from a function-local stack_alloc cannot trap on a zero-trip loop.
                        const ptr = inst.lhs;
                        break :blk ptr < ops.len and ops[ptr] == .stack_alloc and
                            @as(u64, inst.rhs) + inst.op.accessWidth() <= func.insts.items(.lhs)[ptr];
                    },
                    .call => movable: {
                        if (!ssa.Attributes.movable(callees, func, i)) break :movable false;
                        for (func.callArgsOf(i)) |arg| if (inside.get(owner[arg])) break :movable false;
                        break :movable true;
                    },
                    // Behind a branch it may say what only holds there.
                    .copy => (inst.rhs == NONE or b == mandatory) and invariantOperands(inst, owner, inside),
                    else => inst.op.isPureValue() and invariantOperands(inst, owner, inside),
                };
                if (!invariant) {
                    // Even a disjoint store before a fault must remain observable.
                    if (inst.op.isSideEffecting()) mandatory = NONE;
                    switch (inst.op) {
                        .udiv, .sdiv, .urem, .load8, .load16, .load32, .load64, .load128, .sfi_load8, .sfi_load64 => mandatory = NONE,
                        else => {},
                    }
                    continue;
                }
                // What it says of its word holds only where the program reads it.
                if (b != mandatory) ssa.unsay(func, i);
                try instructions.moveToEnd(pre);
            }
            if (mandatory == b) {
                const end = blk.inst_end - 1;
                mandatory = if (ops[end] == .jump) aux[end] else NONE;
            }
        }
    }
    const links = order.links orelse return false;
    @import("rewrite.zig").compact(func, links, &.{}, &.{}, &.{});
    return true;
}

test "LICM keeps the entry memory version only across disjoint writes" {
    const a = std.testing.allocator;
    const Case = enum { exclusive_load, exclusive_store, independent_field, overlap, unknown, same_param, indirect, prior_store, fence, call, budget, frozen, short };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var b = try ssa.SsaBuilder.init(a, "version", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const source = try b.param(0);
        const dest = try b.param(if (case == .same_param) 0 else 1);
        const len = try b.param(2);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        if (case == .prior_store) try b.store64(dest, i, 0);
        const result = try b.add(try b.load64(source, 0), one);
        try b.branch(try b.cmp(.cmp_ult, i, len), body, exit);
        b.switchToBlock(body);
        switch (case) {
            .independent_field => try b.store32(source, i, 8),
            .overlap => try b.store32(source, i, 7),
            // The place is computed from `dest`, and `source` is exclusive, so it is not in what `source` points to.
            .indirect, .frozen, .short => try b.store64(try b.gep(dest, i, 8), i, 0),
            .fence => try b.atomicFence(),
            .call => _ = try b.call(0, .u64, &.{source}),
            .budget => for (0..9) |at| try b.store64(dest, i, @intCast(at * 8)),
            .exclusive_load, .exclusive_store, .unknown, .same_param, .prior_store => try b.store64(dest, i, 0),
        }
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(result);
        var f = try b.finish();
        defer f.deinit(a);
        f.param_noalias_mask = if (case == .unknown) 0 else if (case == .exclusive_store) 2 else 1;
        if (case == .frozen or case == .short) {
            f.param_noalias_mask = 0;
            f.insts.items(.rhs)[1] = @bitCast(ssa.Borrow{ .input = 0, .frozen = true, .alignment = 8, .bytes = if (case == .short) 7 else 8 });
        }
        const moves = case == .exclusive_load or case == .exclusive_store or case == .independent_field or case == .indirect or case == .frozen;
        var data: [64]u64 = @splat(9);
        const execute = @import("autovec.zig").executeLoop;
        const compare = moves or case == .unknown;
        const expected = if (compare) try execute(&f, 3, if (case == .unknown) 0 else 8, &data) else 0;
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const target = f.blocks.items[if (moves) entry else header];
        const ops = f.insts.items(.op)[target.inst_start..target.inst_end];
        try std.testing.expect(std.mem.findScalar(ssa.Op, ops, .load64) != null);
        try std.testing.expect(std.mem.findScalar(ssa.Op, ops, .add) != null);
        if (compare) {
            var actual: [64]u64 = @splat(9);
            try std.testing.expectEqual(expected, try execute(&f, 3, if (case == .unknown) 0 else 8, &actual));
            try std.testing.expectEqualSlices(u64, &data, &actual);
        }
    }
}

test "LICM never speculates a disjoint load on a zero-trip path" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "guarded", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const src = try b.param(0);
    const dest = try b.param(1);
    const cond = try b.param(2);
    try b.jump(header);
    b.switchToBlock(header);
    try b.branch(cond, body, exit);
    b.switchToBlock(body);
    try b.store64(dest, try b.load64(src, 0), 0);
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(cond);
    var f = try b.finish();
    defer f.deinit(a);
    f.param_noalias_mask = 2;
    try std.testing.expect(!try runLicm(a, &f));
    try ssa.validateFunc(a, &f, null);
}

test "LICM hoists invariant float math and in-bounds local stack loads from guarded body" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "float_stack", &.{ .f64, .u64 }, .f64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const n = try b.param(1);
    const slot = try b.stackAlloc(8, 8);
    try b.store64(slot, try b.constU64(3), 0);
    try b.declareVar(1, .f64);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, x);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    const acc = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    const scale_i = try b.load64(slot, 0);
    const scale_f = try b.convertFloat(scale_i, .f64, false);
    const inv = try b.fadd(scale_f, x);
    try b.writeVar(1, body, try b.fadd(acc, inv));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(acc);
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try runLicm(a, &f));
    try ssa.validateFunc(a, &f, null);
    const pre = f.blocks.items[entry];
    const pre_ops = f.insts.items(.op)[pre.inst_start..pre.inst_end];
    try std.testing.expect(std.mem.findScalar(ssa.Op, pre_ops, .load64) != null);
    try std.testing.expect(std.mem.findScalar(ssa.Op, pre_ops, .u64_to_f64) != null);
    try std.testing.expect(std.mem.findScalar(ssa.Op, pre_ops, .fadd) != null);
}

test "LICM leaves what is known behind a branch behind it" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |always| {
        var b = try ssa.SsaBuilder.init(a, "known", &.{ .u64, .u64, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const dest = try b.param(2);
        try b.jump(header);
        b.switchToBlock(header);
        const early = if (always) try b.know(p, .{ .nonzero = true }) else p;
        try b.branch(p, body, latch);
        b.switchToBlock(body);
        try b.store64(dest, if (always) early else try b.know(p, .{ .nonzero = true }), 0);
        try b.jump(latch);
        b.switchToBlock(latch);
        try b.branch(try b.load64(dest, 8), header, exit);
        b.switchToBlock(exit);
        try b.ret(p);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const at = std.mem.findScalar(ssa.Op, f.insts.items(.op), .copy).?;
        try std.testing.expectEqual(always, at < f.blocks.items[entry].inst_end);
    }
}

test "LICM takes a load from behind a branch without what it says of its word" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |always| {
        // slot = p; loop { if p != 0 { *slot is not zero } }
        var b = try ssa.SsaBuilder.init(a, "said", &.{ .u64, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const out = try b.param(1);
        const slot = try b.stackAlloc(8, 8);
        try b.store64(slot, p, 0);
        try b.jump(header);
        b.switchToBlock(header);
        const early = if (always) try b.loadKnown(slot, 0, .{ .nonzero = true }) else p;
        try b.branch(p, body, latch);
        b.switchToBlock(body);
        try b.store64(out, if (always) early else try b.loadKnown(slot, 0, .{ .nonzero = true }), 0);
        try b.jump(latch);
        b.switchToBlock(latch);
        try b.branch(try b.load8(out, 8), header, exit);
        b.switchToBlock(exit);
        try b.ret(p);
        var f = try b.finish();
        defer f.deinit(a);
        try std.testing.expect(try runLicm(a, &f));
        try ssa.validateFunc(a, &f, null);
        const at = std.mem.findScalar(ssa.Op, f.insts.items(.op), .load64).?;
        try std.testing.expect(at < f.blocks.items[entry].inst_end);
        try std.testing.expectEqual(always, ssa.Known.decode(f.insts.get(at)) != null);
    }
}
