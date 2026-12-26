//! Move invariants in stable SSA order. Compact once at the pass boundary.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Order = ssa.order;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Allocator = std.mem.Allocator;
const NONE = ssa.NONE;
const mem = std.mem;
const testing = std.testing;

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
    const memory = @import("memory_ssa.zig");
    const private = try memory.Private.init(scratch, func, callees);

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
        const writes = memory.LoopWrites.collect(func, members, callees);
        const read_only = writes != null and writes.?.isReadOnly();

        // Dominators precede uses in RPO. Phis never move, so one sweep
        // computes the invariant fixed point even across block boundaries.
        mem.sortUnstable(u32, members, tree.rpo_num, earlier);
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
                        const access = memory.Access.init(
                            func,
                            inst.lhs,
                            inst.rhs,
                            inst.op.accessWidth(),
                        );
                        if (access.literal(func)) break :blk true;
                        if (!access.frozen(func) and
                            (writes == null or !writes.?.unchanged(func, callees, &private, inst)))
                        {
                            break :blk false;
                        }
                        if (b == mandatory) break :blk true;
                        // Speculative stack loads also require an unescaped slot so zero-trip paths cannot race.
                        break :blk access.safe(func) and
                            (ops[access.origin.from] != .stack_alloc or private.alone(func, access));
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
                        .udiv,
                        .sdiv,
                        .urem,
                        .load8,
                        .load16,
                        .load32,
                        .load64,
                        .load128,
                        .memchr,
                        .peek128,
                        .sfi_load8,
                        .sfi_load64,
                        => mandatory = NONE,
                        else => {},
                    }
                    continue;
                }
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

/// Three turns with two arrays, which are one if they `meet`. `data` is what they hold before and after.
fn run3(a: Allocator, f: *const ssa.Function, meet: bool, data: *[64]u64) !u64 {
    var module: ssa.Module = .{};
    defer module.deinit(a);
    _ = try module.addFunction(a, try f.clone(a));
    var i = ssa.Interp.init(a, &module, .{});
    const object = try i.allocate(@sizeOf(@TypeOf(data.*)), 8);
    for (data, 0..) |word, k| try i.store(.{ .slot = object }, @intCast(8 * k), 8, .{ .word = word });
    var other = object;
    if (!meet) other.off += 64;
    const got = try i.call(0, &.{ .{ .slot = object }, .{ .slot = other }, .{ .word = 3 } });
    for (data, 0..) |*word, k| word.* = try (try i.load(.{ .slot = object }, @intCast(8 * k), 8)).bits();
    return got.bits();
}

test "LICM keeps the entry memory version only across disjoint writes" {
    const a = testing.allocator;
    const Case = enum {
        exclusive_load,
        exclusive_store,
        independent_field,
        overlap,
        unknown,
        same_param,
        indirect,
        prior_store,
        fence,
        call,
        budget,
        frozen,
        short,
    };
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
            .budget => for (0..@import("memory_ssa.zig").LoopWrites.max_defs + 1) |at|
                try b.store64(dest, i, @intCast(at * 8)),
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
            f.insts.items(.rhs)[1] = @bitCast(ssa.Borrow{
                .input = 0,
                .frozen = true,
                .alignment = 8,
                .bytes = if (case == .short) 7 else 8,
            });
        }
        const moves = case == .exclusive_load or
            case == .exclusive_store or
            case == .independent_field or
            case == .indirect or
            case == .frozen;
        var data: [64]u64 = @splat(9);
        const compare = moves or case == .unknown;
        const expected = if (compare) try run3(a, &f, case == .unknown, &data) else 0;
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const target = f.blocks.items[if (moves) entry else header];
        const ops = f.insts.items(.op)[target.inst_start..target.inst_end];
        try testing.expect(mem.findScalar(ssa.Op, ops, .load64) != null);
        try testing.expect(mem.findScalar(ssa.Op, ops, .add) != null);
        if (compare) {
            var actual: [64]u64 = @splat(9);
            try testing.expectEqual(expected, try run3(a, &f, case == .unknown, &actual));
            try testing.expectEqualSlices(u64, &data, &actual);
        }
    }
}

test "LICM never speculates a disjoint load on a zero-trip path" {
    const a = testing.allocator;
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
    try testing.expect(!try runLicm(a, &f));
    try ssa.validateFunc(a, &f, null);
}

test "LICM hoists invariant float math and in-bounds local stack loads from guarded body" {
    const a = testing.allocator;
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
    try testing.expect(try runLicm(a, &f));
    try ssa.validateFunc(a, &f, null);
    const pre = f.blocks.items[entry];
    const pre_ops = f.insts.items(.op)[pre.inst_start..pre.inst_end];
    try testing.expect(mem.findScalar(ssa.Op, pre_ops, .load64) != null);
    try testing.expect(mem.findScalar(ssa.Op, pre_ops, .u64_to_f64) != null);
    try testing.expect(mem.findScalar(ssa.Op, pre_ops, .fadd) != null);
}

test "LICM leaves what is known behind a branch behind it" {
    const a = testing.allocator;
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
        const at = mem.findScalar(ssa.Op, f.insts.items(.op), .copy).?;
        try testing.expectEqual(always, at < f.blocks.items[entry].inst_end);
    }
}

test "LICM hoists disjoint struct fields across unknown bases, borrows, calls, and heap, with negative soundness controls" {
    const a = testing.allocator;
    // 1. Struct { ptr: 0, len: 8, sum: 16 } accessed via &mut State (Borrow) in a guarded loop:
    // both `len` (header) and `ptr` (guarded body) hoist while `sum` is updated in memory,
    // and dereferencing `ptr` (loaded pointer) in the guarded body does NOT speculatively hoist!
    {
        var b = try ssa.SsaBuilder.init(a, "struct_loop", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const state = try b.param(0);
        b.insts.items(.rhs)[state] = @bitCast(ssa.Borrow{
            .input = 0,
            .exclusive = true,
            .alignment = 8,
            .bytes = 24,
        });
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, zero);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const len = try b.load64(state, 8);
        try b.branch(try b.cmp(.cmp_ult, i, len), body, exit);
        b.switchToBlock(body);
        const ptr = try b.load64(state, 0);
        const first_elem = try b.load64(ptr, 0);
        const elem = try b.load64(try b.gep(ptr, i, 8), 0);
        const cur = try b.load64(state, 16);
        try b.store64(state, try b.add(cur, try b.add(elem, first_elem)), 16);
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(try b.load64(state, 16));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        f.param_noalias_mask = 1;

        var orig = try f.clone(a);
        defer orig.deinit(a);

        try testing.expect(try runLicm(a, &f));
        try ssa.validateFunc(a, &f, null);

        // Entry now holds both hoisted loads (`len` and `ptr`).
        const pre = f.blocks.items[entry];
        try testing.expectEqual(2, mem.countScalar(ssa.Op, f.insts.items(.op)[pre.inst_start..pre.inst_end], .load64));
        // Header no longer loads `len`.
        const hdr = f.blocks.items[header];
        try testing.expectEqual(0, mem.countScalar(ssa.Op, f.insts.items(.op)[hdr.inst_start..hdr.inst_end], .load64));
        // Body still holds `first_elem`, `elem`, and `cur` (loaded `ptr` must NOT be speculatively dereferenced!).
        const bdy = f.blocks.items[body];
        try testing.expectEqual(3, mem.countScalar(ssa.Op, f.insts.items(.op)[bdy.inst_start..bdy.inst_end], .load64));

        // Differential interpreter check: both 0-trip (with null `ptr`!) and 4-trip executions match!
        for ([_]u64{ 0, 4 }) |n| {
            var m0: ssa.Module = .{};
            defer m0.deinit(a);
            _ = try m0.addFunction(a, try orig.clone(a));
            var m1: ssa.Module = .{};
            defer m1.deinit(a);
            _ = try m1.addFunction(a, try f.clone(a));
            var interp0 = ssa.Interp.init(a, &m0, .{});
            var interp1 = ssa.Interp.init(a, &m1, .{});
            const s0 = try interp0.allocate(24, 8);
            const s1 = try interp1.allocate(24, 8);
            if (n != 0) {
                const buf0 = try interp0.allocate(32, 8);
                const buf1 = try interp1.allocate(32, 8);
                for (0..4) |k| {
                    const v: u64 = 10 + k * 7;
                    try interp0.store(.{ .slot = buf0 }, @intCast(k * 8), 8, .{ .word = v });
                    try interp1.store(.{ .slot = buf1 }, @intCast(k * 8), 8, .{ .word = v });
                }
                try interp0.store(.{ .slot = s0 }, 0, 8, .{ .slot = buf0 });
                try interp1.store(.{ .slot = s1 }, 0, 8, .{ .slot = buf1 });
            } else {
                // Null `ptr` with `len == 0`: speculative dereference of `ptr` would fault!
                try interp0.store(.{ .slot = s0 }, 0, 8, .{ .word = 0 });
                try interp1.store(.{ .slot = s1 }, 0, 8, .{ .word = 0 });
            }
            try interp0.store(.{ .slot = s0 }, 8, 8, .{ .word = n });
            try interp1.store(.{ .slot = s1 }, 8, 8, .{ .word = n });
            try interp0.store(.{ .slot = s0 }, 16, 8, .{ .word = 5 });
            try interp1.store(.{ .slot = s1 }, 16, 8, .{ .word = 5 });
            const r0 = try (try interp0.call(0, &.{.{ .slot = s0 }})).bits();
            const r1 = try (try interp1.call(0, &.{.{ .slot = s1 }})).bits();
            try testing.expectEqual(r0, r1);
            try testing.expectEqual(
                try (try interp0.load(.{ .slot = s0 }, 16, 8)).bits(),
                try (try interp1.load(.{ .slot = s1 }, 16, 8)).bits(),
            );
        }
    }

    // 2. Loaded (unknown-base) pointer struct disjoint field vs overlapping partial-width store,
    // plus negative controls: interior-mutable borrow, slice borrow, escaped stack slot, private across call.
    const Case = enum {
        loaded_disjoint,
        loaded_overlap,
        derived_stack_vs_unknown,
        escaped_stack_vs_unknown,
        interior_mutable_guarded,
        slice_borrow_guarded,
        private_across_other_call,
        private_passed_to_call,
        fresh_heap_disjoint,
    };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const malloc_sym = try m.internExternSym(a, "malloc");
        var b = try ssa.SsaBuilder.init(a, "alias_licm", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const n = try b.param(2);
        const one = try b.constU64(1);
        const loaded_s = try b.load64(p0, 0);
        const slot = try b.stackAlloc(16, 8);
        try b.store64(slot, one, 8);
        if (case == .escaped_stack_vs_unknown) try b.store64(p1, slot, 0);
        const slot_field = try b.add(slot, try b.constU64(8));
        const malloc_fn = try b.externAddr(malloc_sym);
        const heap_ptr = if (case == .fresh_heap_disjoint)
            try b.callIndirect(malloc_fn, .ptr, &.{try b.constU64(64)})
        else
            p1;
        if (case == .interior_mutable_guarded or case == .slice_borrow_guarded) {
            b.insts.items(.rhs)[p0] = @bitCast(ssa.Borrow{
                .input = 0,
                .frozen = case == .slice_borrow_guarded,
                .exclusive = false,
                .alignment = 8,
                .bytes = 24,
                .counted = case == .slice_borrow_guarded,
            });
        }
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, one);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        const hdr_val = switch (case) {
            .loaded_disjoint, .loaded_overlap => try b.load64(loaded_s, 0),
            .private_across_other_call, .private_passed_to_call, .fresh_heap_disjoint => try b.load64(p0, 0),
            else => acc,
        };
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const body_val = switch (case) {
            .derived_stack_vs_unknown, .escaped_stack_vs_unknown => blk: {
                const v = try b.load64(slot_field, 0);
                try b.store64(loaded_s, v, 0);
                break :blk v;
            },
            .interior_mutable_guarded, .slice_borrow_guarded => try b.load64(p0, 0),
            .loaded_disjoint => blk: {
                try b.store64(loaded_s, i, 8);
                break :blk hdr_val;
            },
            .loaded_overlap => blk: {
                try b.store32(loaded_s, i, 4);
                break :blk hdr_val;
            },
            .private_across_other_call => blk: {
                _ = try b.call(0, .void, &.{p1});
                break :blk hdr_val;
            },
            .private_passed_to_call => blk: {
                _ = try b.call(0, .void, &.{p0});
                break :blk hdr_val;
            },
            .fresh_heap_disjoint => blk: {
                try b.store64(heap_ptr, i, 8);
                break :blk hdr_val;
            },
        };
        try b.writeVar(0, body, try b.add(i, one));
        try b.writeVar(1, body, try b.add(acc, body_val));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        if (case == .private_across_other_call or case == .private_passed_to_call) f.param_noalias_mask = 1;
        if (case == .fresh_heap_disjoint) {
            for (0..f.insts.len) |k| {
                var x = f.insts.get(k);
                @import("cfg.zig").heapOrigin(&m, .allocate, (&x)[0..1]);
                f.insts.set(k, x);
            }
        }
        const should_hoist = switch (case) {
            .loaded_disjoint, .derived_stack_vs_unknown, .private_across_other_call, .fresh_heap_disjoint => true,
            .loaded_overlap,
            .escaped_stack_vs_unknown,
            .interior_mutable_guarded,
            .slice_borrow_guarded,
            .private_passed_to_call,
            => false,
        };
        const pre_before = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const pre_after = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        try testing.expectEqual(should_hoist, pre_after > pre_before);
    }

    // 3. Zero-trip loop reading an escaped stack slot (no loop writes) must NOT speculatively hoist,
    // and exceeding LoopWrites.max_calls opaque calls sets the barrier cleanly.
    for ([_]enum { escaped_stack_zero_trip, opaque_call_budget }{ .escaped_stack_zero_trip, .opaque_call_budget }) |c| {
        var b = try ssa.SsaBuilder.init(a, "licm_guards", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p0 = try b.param(0);
        const n = try b.param(1);
        const one = try b.constU64(1);
        const slot = try b.stackAlloc(16, 8);
        const field = try b.add(slot, try b.constU64(8));
        try b.store64(field, one, 0);
        if (c == .escaped_stack_zero_trip) _ = try b.call(0, .void, &.{ slot, n });
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, one);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        const hdr_v = if (c == .opaque_call_budget) try b.load64(p0, 0) else acc;
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const val = if (c == .escaped_stack_zero_trip) try b.load64(field, 0) else hdr_v;
        if (c == .opaque_call_budget) {
            for (0..@import("memory_ssa.zig").LoopWrites.max_calls + 1) |_| {
                _ = try b.call(0, .void, &.{n});
            }
        }
        try b.writeVar(0, body, try b.add(i, one));
        try b.writeVar(1, body, try b.add(acc, val));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        if (c == .opaque_call_budget) f.param_noalias_mask = 1;
        const pre_before = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const pre_after = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        try testing.expectEqual(pre_before, pre_after);
    }
}

test "licm does not hoist a potentially faulting load past earlier memchr or peek128" {
    const a = testing.allocator;
    inline for ([_]enum { memchr, peek128 }{ .memchr, .peek128 }) |kind| {
        var b = try ssa.SsaBuilder.init(a, "licm_fault_barrier", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const wp = try b.param(1);
        const n = try b.param(2);
        const q = try b.reinterpret(try b.load64(wp, 0), .ptr);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        const probed = switch (kind) {
            .memchr => try b.memchr(p, one, n),
            .peek128 => blk: {
                const v = try b.peek128(p, 0);
                break :blk try b.v128(.vmask_u8x16, v, ssa.NONE);
            },
        };
        const val = try b.load64(q, 0);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        try b.store64(q, val, 8);
        try b.writeVar(0, body, try b.add(i, one));
        try b.writeVar(1, body, try b.add(acc, try b.add(probed, val)));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        const pre_before = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const pre_after = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        try testing.expectEqual(pre_before, pre_after);
    }
}
