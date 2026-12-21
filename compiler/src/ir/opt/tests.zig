const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const opt = @import("../opt.zig");
const Module = ssa.Module;
const Op = ssa.Op;
const NONE = ssa.NONE;
const BlockId = ssa.BlockId;
const computeDominators = opt.computeDominators;
const optimizeFunc = opt.optimizeFunc;
const optimizeFuncDev = opt.optimizeFuncDev;
const optimizeModule = opt.optimizeModule;
const optimizeModuleWithOptions = opt.optimizeModuleWithOptions;
const orderHotColdBlocks = opt.orderHotColdBlocks;
const pruneUnreachableFunctions = opt.pruneUnreachableFunctions;
const validateFunc = opt.validateFunc;
const validateModule = opt.validateModule;

test "parallel optimization eliminates forwarded slots but respects overlap and truncation" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    for (0..12) |i| {
        var b = try ssa.SsaBuilder.init(a, "slot", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const input = try b.param(0);
        const slot = try b.stackAlloc(16, 8);
        try b.store64(slot, input, 0);
        // A byte at offset 8 is disjoint. At offset 7 it kills the wide store.
        try b.store8(slot, input, if (i % 3 == 1) 7 else 8);
        try b.ret(if (i % 3 == 2) try b.load8(slot, 8) else try b.load64(slot, 0));
        _ = try module.addFunction(a, try b.finish());
    }
    try validateModule(a, &module);
    _ = try optimizeModule(a, &module);
    try validateModule(a, &module);
    for (module.functions.items, 0..) |*func, i| {
        const ops = func.insts.items(.op);
        const result = func.insts.items(.lhs)[ops.len - 1];
        if (i % 3 == 0) {
            try std.testing.expectEqual(Op.param, ops[result]);
            try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
        } else if (i % 3 == 1) {
            try std.testing.expectEqual(Op.load64, ops[result]);
            try std.testing.expect(std.mem.findScalar(Op, ops, .store64) != null);
            try std.testing.expect(std.mem.findScalar(Op, ops, .store8) != null);
        } else {
            try std.testing.expect(ops[result] != .param);
        }
    }
}

test "dominator intervals separate siblings and exclude unreachable blocks" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "diamond", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    const dead = try b.createBlock();
    b.switchToBlock(entry);
    const cond = try b.param(0);
    try b.branch(cond, left, right);
    b.switchToBlock(left);
    try b.jump(join);
    b.switchToBlock(right);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(cond);
    b.switchToBlock(dead);
    try b.ret(try b.constU64(0));
    var f = try b.finish();
    defer f.deinit(a);
    var dom = try computeDominators(a, &f);
    defer dom.deinit(a);
    try std.testing.expect(dom.dominates(entry, join));
    try std.testing.expect(!dom.dominates(left, right));
    try std.testing.expect(!dom.dominates(right, join));
    try std.testing.expect(!dom.dominates(entry, dead));
    try std.testing.expect(dom.dominates(dead, dead));
    try std.testing.expectEqual(NONE, dom.tin[dead]);
    try std.testing.expectEqual(NONE, dom.tout[dead]);
}

test "packed local stores forward little-endian values until an overlapping write" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |overlap| {
        var b = try ssa.SsaBuilder.init(a, "pack", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const input = try b.param(0);
        const slot = try b.stackAlloc(16, 8);
        for (0..8) |k| try b.store8(slot, try b.constU64(k + 1), @intCast(k));
        try b.store8(slot, input, if (overlap) 7 else 8);
        try b.ret(try b.load64(slot, 0));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try optimizeFunc(a, &f);
        try validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        const result = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
        if (overlap) {
            try std.testing.expectEqual(Op.load64, result.op);
            try std.testing.expect(std.mem.findScalar(Op, ops, .store64) != null);
        } else {
            try std.testing.expectEqual(Op.const_u64, result.op);
            try std.testing.expectEqual(@as(u64, 0x0807060504030201), result.constVal());
        }
    }
}

test "pruning walks calls, function pointers and only referenced vtable ranges" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const table = try m.addVtable(a, &.{ 0, 4, 5 });
    for (0..6) |i| {
        var b = try ssa.SsaBuilder.init(a, "node", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        if (i == 1) _ = try b.call(2, .u64, &.{});
        if (i == 2) _ = try b.fnPtr(3);
        if (i == 3) _ = try b.strPtr(table + 4, 4);
        try b.ret(try b.constU64(i));
        var finished = try b.finish();
        errdefer finished.deinit(a);
        _ = try m.addFunction(a, finished);
    }
    const identity = try pruneUnreachableFunctions(a, &m, &.{});
    defer a.free(identity);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ 0, 1, 2, 3, 4, 5 }, identity);
    const map = try pruneUnreachableFunctions(a, &m, &.{1});
    defer a.free(map);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ NONE, 0, 1, 2, 3, NONE }, map);
    try std.testing.expectEqual(4, m.functions.items.len);
    try std.testing.expectEqual(1, m.functions.items[0].insts.items(.aux)[1]);
    try std.testing.expectEqual(2, m.functions.items[1].insts.items(.aux)[1]);
    try std.testing.expectEqual(1, m.vtable_entries.items.len);
    try std.testing.expectEqual(3, m.vtable_entries.items[0].callee);
    try std.testing.expectEqual(table + 4, m.vtable_entries.items[0].rodata_offset);
}

test "dev batch folds arithmetic without inlining" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    for (0..2) |i| {
        var b = try ssa.SsaBuilder.init(a, "dev", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const result = if (i == 0) try b.add(try b.constU64(40), try b.constU64(2)) else try b.call(0, .u64, &.{});
        try b.ret(result);
        var finished = try b.finish();
        errdefer finished.deinit(a);
        _ = try m.addFunction(a, finished);
    }
    _ = try optimizeModuleWithOptions(a, &m, .{ .level = .dev, .jobs = 2 });
    try validateModule(a, &m);
    const callee = m.functions.items[0].insts;
    try std.testing.expectEqualSlices(Op, &.{ .block, .const_u64, .ret }, callee.items(.op));
    try std.testing.expectEqual(42, callee.get(1).constVal());
    try std.testing.expectEqualSlices(Op, &.{ .block, .call, .ret }, m.functions.items[1].insts.items(.op));
}

test "large release prepass forwards packed four-byte prefix beyond 128 stores" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "large", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const slot = try b.stackAlloc(8 * 16385, 8);
    for (0..7) |k| try b.store8(slot, try b.constU64(k + 1), @intCast(k));
    for (1..16385) |k| try b.store64(slot, try b.constU64(k), @intCast(k * 8));
    try b.ret(try b.load32(slot, 0));
    var f = try b.finish();
    defer f.deinit(a);
    const stats = try optimizeFunc(a, &f);
    try validateFunc(a, &f, null);
    try std.testing.expect(stats.dce_removed > 32768);
    try std.testing.expectEqualSlices(Op, &.{ .block, .const_u64, .ret }, f.insts.items(.op));
    try std.testing.expectEqual(0x04030201, f.insts.get(1).constVal());
}

test "one dev pass removes a folded stack copy but preserves a gep passed to a call" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "stack_copy", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const input = try b.param(0);
    const index = try b.constU64(1);
    const local_ptr = try b.gep(try b.stackAlloc(16, 8), index, 8);
    try b.store64(local_ptr, input, 0);
    const escaped = try b.gep(try b.stackAlloc(16, 8), index, 8);
    try b.store64(escaped, try b.load64(local_ptr, 0), 0);
    try b.ret(try b.call(0, .u64, &.{escaped}));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try optimizeFuncDev(a, &f);
    try validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try std.testing.expectEqualSlices(Op, &.{ .block, .param, .const_u64, .stack_alloc, .gep, .store64, .call, .ret }, ops);
    const store = f.insts.get(5);
    try std.testing.expectEqual(3, store.lhs);
    try std.testing.expectEqual(1, store.rhs);
    try std.testing.expectEqual(8, store.aux);
    try std.testing.expectEqual(4, f.call_args.items[0]);
}

test "hot RPO preserves phi edges before panic, exit and unreachable blocks" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const panic_id = try m.addFunction(a, .{ .name = "runtime_panic" });
    var b = try ssa.SsaBuilder.init(a, "layout", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const dead = try b.createBlock();
    const fail = try b.createBlock();
    const exit = try b.createBlock();
    const check = try b.createBlock();
    const split = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const cond = try b.param(0);
    try b.branch(cond, fail, check);
    b.switchToBlock(dead);
    try b.ret(try b.constU64(99));
    b.switchToBlock(fail);
    try b.ret(try b.call(panic_id, .u64, &.{}));
    b.switchToBlock(exit);
    _ = try b.syscall(1, &.{cond});
    try b.ret(cond);
    b.switchToBlock(check);
    try b.branch(cond, exit, split);
    b.switchToBlock(split);
    try b.branch(cond, left, right);
    for ([_]BlockId{ left, right }, 0..) |arm, i| {
        b.switchToBlock(arm);
        try b.writeVar(0, arm, try b.constU64(40 + i));
        try b.jump(join);
    }
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try orderHotColdBlocks(a, &f, &m));
    try validateFunc(a, &f, &m);
    for (0..9) |i| try std.testing.expectEqual(i == 6 or i == 7, f.isColdBlock(@intCast(i), &m));
    try std.testing.expectEqual(99, f.insts.get(f.blocks.items[8].inst_start + 1).constVal());
    const phi = f.blocks.items[5].inst_start + 1;
    try std.testing.expectEqual(Op.phi, f.insts.items(.op)[phi]);
    const args = f.phiArgsOf(phi);
    try std.testing.expectEqual(2, args.len);
    for (args, f.predsOf(5), 0..) |arg, pred, i| {
        try std.testing.expectEqual(pred, arg.block);
        try std.testing.expectEqual(40 + i, f.insts.get(arg.value).constVal());
        try std.testing.expectEqual(5, f.insts.items(.aux)[f.blocks.items[pred].inst_end - 1]);
    }
}

test "module optimization reports scratch slab hits" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "main", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.add(try b.param(0), try b.constU64(1)));
    {
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try m.addFunction(a, f);
    }
    const stats = try optimizeModule(a, &m);
    try std.testing.expect(stats.l1_slab_hits > 0);
    try validateModule(a, &m);
}

test "boolean comparisons collapse around unsigned nonzero and inverted order" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |invert| {
        var b = try ssa.SsaBuilder.init(a, "bool", &.{ .u64, .u64 }, .i1);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const inner = if (invert) try b.cmp(.cmp_lt, x, y) else try b.cmp(.cmp_ult, zero, x);
        const identity = try b.cmp(.cmp_ne, zero, inner);
        try b.ret(try b.cmp(if (invert) .cmp_ne else .cmp_eq, one, identity));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try optimizeFunc(a, &f);
        try validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try std.testing.expectEqual(if (invert) Op.cmp_le else Op.cmp_ne, result.op);
        try std.testing.expectEqual(Op.param, f.insts.items(.op)[result.lhs]);
        try std.testing.expectEqual(@intFromBool(invert), f.insts.items(.aux)[result.lhs]);
        if (invert) {
            try std.testing.expectEqual(Op.param, f.insts.items(.op)[result.rhs]);
            try std.testing.expectEqual(0, f.insts.items(.aux)[result.rhs]);
        } else {
            try std.testing.expectEqual(Op.const_u64, f.insts.items(.op)[result.rhs]);
            try std.testing.expectEqual(0, f.insts.get(result.rhs).constVal());
        }
    }
}

test "CFG folds nonzero branch and threads a chain of empty jumps" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "thread", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const dead = try b.createBlock();
    const first = try b.createBlock();
    const second = try b.createBlock();
    const live = try b.createBlock();
    b.switchToBlock(entry);
    try b.branch(try b.constU64(2), first, dead);
    b.switchToBlock(dead);
    try b.ret(try b.constU64(10));
    b.switchToBlock(first);
    try b.jump(second);
    b.switchToBlock(second);
    try b.jump(live);
    b.switchToBlock(live);
    try b.ret(try b.constU64(20));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("cfg.zig").simplifyCfg(a, &f));
    try validateFunc(a, &f, null);
    try std.testing.expectEqual(2, f.blocks.items.len);
    try std.testing.expectEqualSlices(BlockId, &.{0}, f.predsOf(1));
    try std.testing.expectEqual(20, f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]).constVal());
    try std.testing.expect(!try @import("cfg.zig").simplifyCfg(a, &f));
}

test "SROA extracts a high byte and packs dynamic byte stores without stack traffic" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |pack| {
        var b = try ssa.SsaBuilder.init(a, "subword", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const slot = try b.stackAlloc(8, 8);
        if (pack) {
            for (0..8) |k| try b.store8(slot, x, @intCast(k));
            try b.ret(try b.load64(slot, 0));
        } else {
            try b.store64(slot, x, 0);
            try b.ret(try b.load8(slot, 5));
        }
        var f = try b.finish();
        defer f.deinit(a);
        _ = try optimizeFunc(a, &f);
        try validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
        try std.testing.expect(std.mem.findScalar(Op, ops, .bit_and) != null);
        if (pack) {
            try std.testing.expect(std.mem.findScalar(Op, ops, .bit_or) != null);
            try std.testing.expect(std.mem.findScalar(Op, ops, .shl) != null);
        } else {
            const shift = std.mem.findScalar(Op, ops, .lsr) orelse return error.MissingShift;
            try std.testing.expectEqual(40, f.insts.get(f.insts.items(.rhs)[shift]).constVal());
        }
    }
}

test "mem2reg merges entry and backedge stores in a loop phi" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "counter", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const limit = try b.param(0);
    const slot = try b.stackAlloc(8, 8);
    try b.store64(slot, try b.constU64(0), 0);
    try b.jump(header);
    b.switchToBlock(header);
    const count = try b.load64(slot, 0);
    try b.branch(try b.cmp(.cmp_ult, count, limit), body, exit);
    b.switchToBlock(body);
    try b.store64(slot, try b.add(count, try b.constU64(1)), 0);
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(count);
    var f = try b.finish();
    defer f.deinit(a);
    _ = try optimizeFunc(a, &f);
    try validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
    const phi = std.mem.findScalar(Op, ops, .phi) orelse return error.MissingPhi;
    try std.testing.expectEqual(2, f.phiArgsOf(phi).len);
    try std.testing.expectEqual(phi, f.insts.items(.lhs)[std.mem.findScalar(Op, ops, .ret).?]);
}

test "inlining two returns creates a continuation phi before the caller's add" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var callee = try ssa.SsaBuilder.init(a, "choose", &.{.u64}, .u64);
    defer callee.deinit();
    const entry = try callee.createBlock();
    const left = try callee.createBlock();
    const right = try callee.createBlock();
    callee.switchToBlock(entry);
    try callee.branch(try callee.param(0), left, right);
    callee.switchToBlock(left);
    try callee.ret(try callee.constU64(11));
    callee.switchToBlock(right);
    try callee.ret(try callee.constU64(22));
    const id = try m.addFunction(a, try callee.finish());
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    const x = try caller.param(0);
    try caller.ret(try caller.add(try caller.call(id, .u64, &.{x}), x));
    _ = try m.addFunction(a, try caller.finish());
    try std.testing.expectEqual(1, try @import("inliner.zig").inlineSmallFunctions(a, &m, 260));
    try validateModule(a, &m);
    const f = &m.functions.items[1];
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .call) == null);
    const add = std.mem.findScalar(Op, ops, .add) orelse return error.MissingAdd;
    const phi = f.insts.items(.lhs)[add];
    try std.testing.expectEqual(Op.phi, ops[phi]);
    try std.testing.expectEqual(2, f.phiArgsOf(phi).len);
}

test "LICM moves a header load and dependent arithmetic only in a read-only loop" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |writes| {
        var b = try ssa.SsaBuilder.init(a, "invariant", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const x = try b.param(1);
        try b.jump(header);
        b.switchToBlock(header);
        const sum = try b.add(try b.udiv(try b.load64(ptr, 0), x), x);
        try b.branch(sum, latch, exit);
        b.switchToBlock(latch);
        if (writes) try b.store64(ptr, sum, 0);
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(sum);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("licm.zig").runLicm(a, &f);
        try validateFunc(a, &f, null);
        const blk = f.blocks.items[if (writes) header else entry];
        const ops = f.insts.items(.op)[blk.inst_start..blk.inst_end];
        try std.testing.expect(std.mem.findScalar(Op, ops, .load64) != null);
        try std.testing.expect(std.mem.findScalar(Op, ops, .udiv) != null);
        try std.testing.expect(std.mem.findScalar(Op, ops, .add) != null);
    }
}

test "CFG drops a dead incoming value when a branch becomes a jump" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "pruned_phi", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    try b.branch(try b.constU64(0), left, right);
    for ([_]BlockId{ left, right }, 0..) |arm, i| {
        b.switchToBlock(arm);
        try b.writeVar(0, arm, try b.constU64(40 + i));
        try b.jump(join);
    }
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("cfg.zig").simplifyCfg(a, &f));
    try validateFunc(a, &f, null);
    try std.testing.expectEqual(0, f.phi_incomings.items.len);
    try std.testing.expect(std.mem.findScalar(Op, f.insts.items(.op), .phi) == null);
    _ = try optimizeFunc(a, &f);
    try validateFunc(a, &f, null);
    try std.testing.expectEqual(41, f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]).constVal());
}

test "single dominating narrow store forwards only the truncated bits across a block" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "narrow", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const slot = try b.stackAlloc(8, 8);
    try b.store8(slot, x, 3);
    try b.jump(exit);
    b.switchToBlock(exit);
    try b.ret(try b.load8(slot, 3));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try optimizeFunc(a, &f);
    try validateFunc(a, &f, null);
    try std.testing.expect(std.mem.findScalar(Op, f.insts.items(.op), .stack_alloc) == null);
    const mask = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
    try std.testing.expectEqual(Op.bit_and, mask.op);
    try std.testing.expectEqual(255, f.insts.get(mask.rhs).constVal());
}

test "SROA packs byte equality masks across source slot reuse" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "byte_eq", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const src = try b.stackAlloc(16, 8);
    const dst = try b.stackAlloc(8, 8);
    const yes = try b.constU64(255);
    const no = try b.constU64(0);
    try b.store64(src, x, 3);
    var bytes: [8]ssa.ValueId = undefined;
    for (&bytes, 0..) |*v, k| v.* = try b.load8(src, @intCast(k + 3));
    try b.store64(src, y, 3);
    for (bytes, 0..) |v, k| {
        const other = try b.load8(src, @intCast(k + 3));
        const eq = if (k % 2 == 0) try b.cmp(.cmp_eq, v, other) else try b.cmp(.cmp_eq, other, v);
        try b.store8(dst, try b.select(.u64, eq, yes, no), @intCast(k));
    }
    try b.ret(try b.load64(dst, 0));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("sroa.zig").runSroa(a, &f));
    _ = try optimizeFunc(a, &f);
    try validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    for ([_]Op{ .select, .cmp_eq, .stack_alloc }) |op| try std.testing.expect(std.mem.findScalar(Op, ops, op) == null);
    try std.testing.expect(std.mem.findScalar(Op, ops, .sub) != null);
}

fn appendPackByte(b: *ssa.SsaBuilder, prev: ssa.ValueId, byte: ssa.ValueId, k: usize) !ssa.ValueId {
    if (k == 0) return byte;
    const shifted = try b.shl(byte, try b.constU64(k * 8));
    return if (k % 2 == 0) b.bitOr(prev, shifted) else b.bitOr(shifted, prev);
}

test "SROA reduces a pure SSA byteEqMask64 pack" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "ssa_byte_eq", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const mask = try b.constU64(255);
    const zero = try b.constU64(0);
    var result = zero;
    for (0..8) |k| {
        const shift = try b.constU64(k * 8);
        const lhs = try b.bitAnd(if (k == 0) x else try b.lsr(x, shift), mask);
        const rhs = try b.bitAnd(if (k == 0) y else try b.lsr(y, shift), mask);
        const byte = try b.select(.u64, try b.cmp(.cmp_eq, lhs, rhs), mask, zero);
        result = try appendPackByte(&b, result, if (k % 2 == 0) byte else try b.bitAnd(mask, byte), k);
    }
    try b.ret(result);
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("sroa.zig").runSroa(a, &f));
    try validateFunc(a, &f, null);
    const root = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
    try std.testing.expectEqual(Op.bit_or, root.op);
    try std.testing.expectEqual(Op.sub, f.insts.get(root.lhs).op);
}

test "SROA narrows shifted halfwords with one final left shift" {
    try checkShrn4Pack(.stack);
}

test "SROA reduces a pure SSA shrn4 pack with masked lanes" {
    try checkShrn4Pack(.ssa);
}

fn checkShrn4Pack(comptime form: enum { stack, ssa }) !void {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "shrn4", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const words = [_]ssa.ValueId{ try b.param(0), try b.param(1) };
    const dst: ?ssa.ValueId = if (form == .stack) try b.stackAlloc(8, 8) else null;
    const mask = try b.constU64(255);
    const eight = try b.constU64(8);
    const four = try b.constU64(4);
    var result = mask;
    for (0..8) |k| {
        const word = words[k / 4];
        const shift = (k % 4) * 16;
        const lo = try b.bitAnd(mask, if (shift == 0) word else try b.lsr(word, try b.constU64(shift)));
        const high = try b.lsr(word, try b.constU64(shift + 8));
        const hi = try b.shl(if (shift == 48) high else try b.bitAnd(high, mask), eight);
        const pair = if (k % 2 == 0) try b.bitOr(lo, hi) else try b.bitOr(hi, lo);
        const shifted = try b.lsr(pair, four);
        if (dst) |slot| {
            try b.store8(slot, shifted, @intCast(k));
        } else {
            const byte = if (k % 2 == 0) try b.bitAnd(mask, shifted) else try b.bitAnd(shifted, mask);
            result = try appendPackByte(&b, result, byte, k);
        }
    }
    try b.ret(if (dst) |slot| try b.load64(slot, 0) else result);
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("sroa.zig").runSroa(a, &f));
    try validateFunc(a, &f, null);
    _ = try optimizeFunc(a, &f);
    try validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
    try std.testing.expectEqual(1, std.mem.countScalar(Op, ops, .shl));
    const shift = std.mem.findScalar(Op, ops, .shl) orelse return error.MissingShift;
    try std.testing.expectEqual(32, f.constValueAt(f.insts.items(.rhs)[shift]));
}

test "inlining relocates a loop phi and its backedge after a caller jump" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "countdown", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.writeVar(0, entry, try b.param(0));
    try b.jump(header);
    b.switchToBlock(header);
    const count = try b.readVar(0, header);
    try b.branch(count, body, exit);
    b.switchToBlock(body);
    try b.writeVar(0, body, try b.sub(count, try b.constU64(1)));
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(count);
    const id = try m.addFunction(a, try b.finish());
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    const x = try caller.param(0);
    const site = try caller.createBlock();
    try caller.jump(site);
    caller.switchToBlock(site);
    try caller.ret(try caller.call(id, .u64, &.{x}));
    _ = try m.addFunction(a, try caller.finish());
    try validateModule(a, &m);
    try std.testing.expectEqual(1, try @import("inliner.zig").inlineSmallFunctions(a, &m, 260));
    try validateModule(a, &m);
    const f = &m.functions.items[1];
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .call) == null);
    const phi = std.mem.findScalar(Op, ops, .phi) orelse return error.MissingPhi;
    try std.testing.expectEqualSlices(BlockId, &.{ 1, 3 }, f.predsOf(2));
    for (f.phiArgsOf(phi)) |inc| {
        if (inc.block == 3) {
            try std.testing.expectEqual(Op.sub, ops[inc.value]);
            try std.testing.expectEqual(phi, f.insts.items(.lhs)[inc.value]);
            break;
        }
    } else return error.MissingBackedge;
}

test "specialization folds bool and tag branches, reuses clones and bounds growth" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    // System calls keep these graphs out of the ordinary inliner.
    for (0..10) |i| {
        const ty: ssa.IrType = if (i == 0) .i1 else .u64;
        var b = try ssa.SsaBuilder.init(a, "choose", &.{ty}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const yes = try b.createBlock();
        const no = try b.createBlock();
        const flag = try b.param(0);
        try b.branch(if (i == 0) flag else try b.cmp(.cmp_eq, flag, try b.constU64(1)), yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.syscall(20, &.{}));
        b.switchToBlock(no);
        try b.ret(try b.syscall(24, &.{}));
        const id = try m.addFunction(a, try b.finish());

        var c = try ssa.SsaBuilder.init(a, "calls", &.{ty}, .u64);
        defer c.deinit();
        c.switchToBlock(try c.createBlock());
        for ([_]u64{ 1, 1, 0, 2 }) |v| {
            if (ty == .i1 and v == 2) continue;
            _ = try c.call(id, .u64, &.{try c.constTyped(ty, v)});
        }
        try c.ret(try c.call(id, .u64, &.{try c.param(0)}));
        _ = try m.addFunction(a, try c.finish());
    }
    _ = try optimizeModuleWithOptions(a, &m, .{ .level = .dev });
    try std.testing.expectEqual(20, m.functions.items.len);
    _ = try optimizeModuleWithOptions(a, &m, .{ .jobs = 18 });
    try validateModule(a, &m);
    try std.testing.expectEqual(36, m.functions.items.len);
    for (0..10) |i| {
        const generic = &m.functions.items[2 * i];
        try std.testing.expect(std.mem.findScalar(Op, generic.insts.items(.op), .branch) != null);
        const caller = &m.functions.items[2 * i + 1];
        var calls: usize = 0;
        for (caller.insts.items(.op), caller.insts.items(.aux)) |op, target| {
            if (op != .call) continue;
            const expected = if (i >= 8 or calls >= 3) 2 * i else 20 + 2 * i + @as(usize, @intFromBool(calls == 2));
            try std.testing.expectEqual(expected, target);
            calls += 1;
        }
        try std.testing.expectEqual(@as(usize, if (i == 0) 4 else 5), calls);
    }
    for (m.functions.items[20..], 0..) |*clone, i| {
        try std.testing.expect(clone.insts.len < m.functions.items[i / 2 * 2].insts.len);
        const ops = clone.insts.items(.op);
        try std.testing.expect(std.mem.findScalar(Op, ops, .branch) == null);
        try std.testing.expectEqual(1, std.mem.countScalar(Op, ops, .syscall));
        const call = std.mem.findScalar(Op, ops, .syscall).?;
        try std.testing.expectEqual(@as(u32, if (i % 2 == 0) 20 else 24), clone.insts.items(.aux)[call]);
    }
}

test "specialization binds multiple discriminants and preserves dynamic payload" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "dispatch", &.{ .i1, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const check = try b.createBlock();
    const yes = try b.createBlock();
    const no = try b.createBlock();
    const flag = try b.param(0);
    const tag = try b.param(1);
    const payload = try b.param(2);
    try b.branch(flag, check, no);
    b.switchToBlock(check);
    try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(0x100000001)), yes, no);
    b.switchToBlock(yes);
    try b.ret(try b.syscall(20, &.{payload}));
    b.switchToBlock(no);
    try b.ret(try b.syscall(24, &.{}));
    const id = try m.addFunction(a, try b.finish());
    var c = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer c.deinit();
    c.switchToBlock(try c.createBlock());
    try c.ret(try c.call(id, .u64, &.{ try c.constTyped(.i1, 1), try c.constU64(0x100000001), try c.param(0) }));
    _ = try m.addFunction(a, try c.finish());
    _ = try optimizeModule(a, &m);
    try validateModule(a, &m);
    try std.testing.expectEqual(3, m.functions.items.len);
    const f = &m.functions.items[2];
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .branch) == null);
    const call = std.mem.findScalar(Op, ops, .syscall) orelse return error.MissingCall;
    try std.testing.expectEqual(20, f.insts.items(.aux)[call]);
    const input = f.insts.get(f.callArgsOf(call)[0]);
    try std.testing.expectEqual(Op.param, input.op);
    try std.testing.expectEqual(2, input.aux);
}

test "devirt resolves equal targets, guards a mixed select and leaves opaque parameters alone" {
    const a = std.testing.allocator;
    const Source = enum { known, mixed, unknown };
    for ([_]Source{ .known, .mixed, .unknown }) |source| {
        var m: Module = .{};
        defer m.deinit(a);
        var target = try ssa.SsaBuilder.init(a, "identity", &.{.u64}, .u64);
        defer target.deinit();
        target.switchToBlock(try target.createBlock());
        try target.ret(try target.param(0));
        const id = try m.addFunction(a, try target.finish());
        var b = try ssa.SsaBuilder.init(a, "dispatch", &.{ .i1, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const cond = try b.param(0);
        const other = try b.param(1);
        const arg = try b.param(2);
        const expected = try b.fnPtr(id);
        const callee = switch (source) {
            .known => try b.select(.ptr, cond, expected, try b.fnPtr(id)),
            .mixed => try b.select(.ptr, cond, expected, other),
            .unknown => other,
        };
        try b.ret(try b.callIndirect(callee, .u64, &.{arg}));
        const caller = try m.addFunction(a, try b.finish());
        try validateModule(a, &m);
        const changed = try @import("devirt.zig").run(a, &m, caller);
        try std.testing.expectEqual(source != .unknown, changed != 0);
        try validateModule(a, &m);
        const f = &m.functions.items[caller];
        const ops = f.insts.items(.op);
        const direct = std.mem.findScalar(Op, ops, .call);
        try std.testing.expectEqual(source != .unknown, direct != null);
        if (direct) |index| try std.testing.expectEqual(id, f.insts.items(.aux)[index]);
        try std.testing.expectEqual(source != .known, std.mem.findScalar(Op, ops, .call_indirect) != null);
    }
}

test "byte search and sum reject loop-carried stores" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |search| {
        for ([_]bool{ false, true }) |write| {
            for ([_]bool{ false, true }) |bounded| {
                if (bounded and !search) continue;
                var b = try ssa.SsaBuilder.init(a, "scan", &.{ .ptr, .u64 }, .u64);
                defer b.deinit();
                const entry = try b.createBlock();
                const header = try b.createBlock();
                const body = try b.createBlock();
                const exit = try b.createBlock();
                b.switchToBlock(entry);
                const ptr = if (bounded) try b.stackAlloc(32, 16) else try b.param(0);
                const len = if (bounded) try b.constU64(32) else try b.param(1);
                const zero = try b.constU64(0);
                const one = try b.constU64(1);
                const needle = if (search) try b.constU64('z') else NONE;
                try b.writeVar(0, entry, zero);
                if (!search) try b.writeVar(1, entry, zero);
                try b.jump(header);
                b.switchToBlock(header);
                const index = try b.readVar(0, header);
                const sum = if (search) NONE else try b.readVar(1, header);
                try b.branch(try b.cmp(.cmp_ult, index, len), body, exit);
                b.switchToBlock(body);
                const addr = try b.gep(ptr, index, 1);
                const byte = try b.load8(addr, 0);
                if (write) try b.store8(addr, byte, 1);
                const step = if (search) try b.createBlock() else body;
                if (search) {
                    const hit = try b.createBlock();
                    try b.branch(try b.cmp(.cmp_eq, byte, needle), hit, step);
                    b.switchToBlock(hit);
                    try b.ret(index);
                    b.switchToBlock(step);
                } else try b.writeVar(1, body, try b.add(sum, byte));
                try b.writeVar(0, step, try b.add(index, one));
                try b.jump(header);
                b.switchToBlock(exit);
                try b.ret(if (search) len else sum);
                var f = try b.finish();
                defer f.deinit(a);
                try validateFunc(a, &f, null);
                if (bounded) {
                    _ = try optimizeFunc(a, &f);
                    try validateFunc(a, &f, null);
                    try std.testing.expectEqual(!write, std.mem.findScalar(Op, f.insts.items(.op), .memchr) != null);
                    continue;
                }
                const reductions = @import("reductions.zig");
                var sum_mode: reductions.Sum = .wrapping;
                const changed = if (search) blk: {
                    try std.testing.expect(!@import("autovec.zig").run(&f));
                    break :blk @import("autovec.zig").runPageSafe(&f);
                } else if (try reductions.lower(a, &f, &sum_mode)) |result| blk: {
                    f.deinit(a);
                    f = result;
                    try std.testing.expectEqual(reductions.Sum.bytes, sum_mode);
                    break :blk true;
                } else false;
                try std.testing.expectEqual(!write, changed);
                try validateFunc(a, &f, null);
                const ops = f.insts.items(.op);
                try std.testing.expectEqual(write, std.mem.findScalar(Op, ops, .store8) != null);
                if (!write) {
                    if (search) {
                        try std.testing.expect(std.mem.findScalar(Op, ops, .memchr) != null);
                    } else {
                        const site = std.mem.findScalar(Op, ops, .syscall) orelse return error.MissingReduction;
                        try std.testing.expect(ssa.Neon.decode(f.insts.items(.aux)[site]) == .sum);
                    }
                }
            }
        }
    }
}

test "function edges preserve order across SIMD boundaries and scalar tails" {
    const Edges = @import("remap.zig").Edges;
    var ops: [67]Op = @splat(.nop);
    ops[16] = .fn_ptr;
    ops[31] = .call;
    ops[32] = .call;
    ops[65] = .fn_ptr;
    ops[66] = .call;
    inline for (.{ false, true }) |pointers| {
        for (0..ops.len + 1) |len| {
            var edges = Edges{ .ops = ops[0..len] };
            for (ops[0..len], 0..) |op, i| {
                if (op == .call or (pointers and op == .fn_ptr))
                    try std.testing.expectEqual(@as(?usize, i), edges.next(pointers));
            }
            try std.testing.expectEqual(@as(?usize, null), edges.next(pointers));
        }
    }
}

test "release bit identities preserve word boundaries after GVN and compaction" {
    const a = std.testing.allocator;
    const Case = enum { masks, shift, discard, rotate, sign, positive, quotient, remainder, signed };
    for (std.enums.values(Case)) |case| {
        var b = try ssa.SsaBuilder.init(a, "word", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const result = switch (case) {
            .masks => try b.bitAnd(try b.bitAnd(x, try b.constU64(0xff0f)), try b.constU64(0x0fff)),
            .shift, .discard => try b.shl(try b.shl(x, try b.constU64(31)), try b.constU64(if (case == .shift) 32 else 33)),
            .rotate => blk: {
                const k = try b.constU64(13);
                const r = try b.constU64(51);
                const rot = try b.bitOr(try b.shl(x, k), try b.lsr(x, r));
                break :blk try b.bitOr(try b.lsr(rot, k), try b.shl(rot, r));
            },
            .sign, .positive => try b.cmp(if (case == .sign) .cmp_ne else .cmp_eq, try b.bitAnd(x, try b.constU64(1 << 63)), try b.constU64(0)),
            .quotient => try b.udiv(x, try b.add(try b.constU64(3), try b.constU64(4))),
            .remainder => try b.binop(.urem, .u64, x, try b.constU64(100)),
            .signed => try b.sdiv(x, try b.constU64(0 -% @as(u64, 7))),
        };
        try b.ret(result);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try optimizeFunc(a, &f);
        try validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expect(std.mem.countScalar(Op, ops, .bit_and) <= @as(usize, @intFromBool(case == .masks)));
        try std.testing.expect(std.mem.countScalar(Op, ops, .shl) <= @as(usize, @intFromBool(case == .shift)));
        for ([_]Op{ .sdiv, .udiv, .urem, .bit_or }) |op| try std.testing.expect(std.mem.findScalar(Op, ops, op) == null);
        for ([_]u64{ 0, 1, 6, 7, 8, 99, 100, 101, 0x123456789abcdef0, 1 << 63, std.math.maxInt(u64) - 1, std.math.maxInt(u64) }) |word| {
            const expected: u64 = switch (case) {
                .masks => word & 0xf0f,
                .shift => word << 63,
                .discard => 0,
                .rotate => word,
                .sign => word >> 63,
                .positive => 1 - (word >> 63),
                .quotient => word / 7,
                .remainder => word % 100,
                .signed => @bitCast(@divTrunc(@as(i64, @bitCast(word)), -7)),
            };
            var values: [64]u64 = undefined;
            for (ops, 0..) |op, i| {
                const inst = f.insts.get(i);
                values[i] = switch (op) {
                    .block => continue,
                    .param => word,
                    .syscall => blk: {
                        try std.testing.expectEqual(ssa.SMULH, inst.aux);
                        const args = f.callArgsOf(i);
                        const lhs: i64 = @bitCast(values[args[0]]);
                        const rhs: i64 = @bitCast(values[args[1]]);
                        break :blk @bitCast(@as(i64, @intCast((@as(i128, lhs) * rhs) >> 64)));
                    },
                    .const_u64 => inst.constVal(),
                    .ret => {
                        try std.testing.expectEqual(expected, values[inst.lhs]);
                        break;
                    },
                    else => @import("const_fold.zig").foldBinop(op, values[inst.lhs], values[inst.rhs]) orelse return error.UnexpectedInstruction,
                };
            }
        }
    }
}

test "release converts min max and wrapping abs diamonds to a select" {
    const a = std.testing.allocator;
    for (0..3) |mode| {
        var b = try ssa.SsaBuilder.init(a, "choose", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = if (mode == 2) try b.constU64(0) else try b.param(1);
        try b.branch(try b.cmp(.cmp_lt, x, y), yes, no);
        b.switchToBlock(yes);
        try b.writeVar(0, yes, if (mode == 2) try b.sub(y, x) else if (mode == 1) y else x);
        try b.jump(join);
        b.switchToBlock(no);
        try b.writeVar(0, no, if (mode == 0) y else x);
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try optimizeFunc(a, &f);
        try validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(0, std.mem.countScalar(Op, ops, .branch));
        try std.testing.expectEqual(1, std.mem.countScalar(Op, ops, .select));
        const select = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
        const cmp = f.insts.get(select.lhs);
        if (mode == 2) {
            const neg = f.insts.get(select.rhs);
            try std.testing.expectEqual(Op.sub, neg.op);
            try std.testing.expectEqual(cmp.lhs, neg.rhs);
            try std.testing.expectEqual(cmp.rhs, neg.lhs);
        } else try std.testing.expectEqual(if (mode == 0) cmp.lhs else cmp.rhs, select.rhs);
        try std.testing.expectEqual(if (mode == 0) cmp.rhs else cmp.lhs, select.aux);
    }
}

test "loop egraph extracts shifts, xor cancellation and fused masks before GVN" {
    const a = std.testing.allocator;
    const Case = enum { scale, cancel, mask };
    for ([_]Case{ .scale, .cancel, .mask }) |case| {
        var b = try ssa.SsaBuilder.init(a, "small", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const y = try b.param(1);
        try b.jump(head);
        b.switchToBlock(head);
        const x = try b.load64(ptr, 0);
        const partial = switch (case) {
            .scale => try b.add(try b.mul(x, try b.constU64(2)), x),
            .cancel => try b.bitXor(x, y),
            .mask => try b.bitAnd(x, try b.constU64(0xff33)),
        };
        try b.jump(latch);
        b.switchToBlock(latch);
        const result = switch (case) {
            .scale => try b.add(partial, x),
            .cancel => try b.bitXor(partial, y),
            .mask => try b.bitAnd(partial, try b.constU64(0x33ff)),
        };
        try b.store64(ptr, result, 0);
        try b.branch(y, head, exit);
        b.switchToBlock(exit);
        try b.ret(result);
        var f = try b.finish();
        defer f.deinit(a);
        const stats = try optimizeFunc(a, &f);
        try validateFunc(a, &f, null);
        try std.testing.expectEqual(0, stats.l1_overflow_allocs);
        const ops = f.insts.items(.op);
        const ret = std.mem.findScalar(Op, ops, .ret) orelse return error.MissingReturn;
        const root = f.insts.get(f.insts.items(.lhs)[ret]);
        try std.testing.expectEqual(switch (case) {
            .scale => Op.shl,
            .cancel => Op.load64,
            .mask => Op.bit_and,
        }, root.op);
        if (case != .cancel) {
            try std.testing.expectEqual(Op.load64, ops[root.lhs]);
            try std.testing.expectEqual(Op.const_u64, ops[root.rhs]);
            try std.testing.expectEqual(@as(u64, if (case == .scale) 2 else 0x3333), f.constValueAt(root.rhs));
        }
    }
}

test "loop egraph bounds hot self loops at 64 instructions" {
    const a = std.testing.allocator;
    var slab = try @import("../../l1_frontier.zig").L1ScratchSlab.init(a);
    defer slab.deinit(a);
    for ([_]usize{ 64, 65, 64 }, 0..) |size, case| {
        var b = try ssa.SsaBuilder.init(a, if (case == 2) "panic_path" else "hot", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        try b.jump(head);
        b.switchToBlock(head);
        var v = x;
        for (0..size - 2) |_| v = try b.bitXor(v, y);
        try b.branch(y, head, exit);
        b.switchToBlock(exit);
        try b.ret(v);
        var f = try b.finish();
        defer f.deinit(a);
        const blk = f.blocks.items[head];
        try std.testing.expectEqual(size, blk.inst_end - blk.inst_start);
        slab.reset();
        const start = std.Io.Clock.Timestamp.now(std.testing.io, .boot);
        const edits = try @import("loop_egraph.zig").run(slab.allocator(), &f, null);
        const ns = start.durationTo(.now(std.testing.io, .boot)).raw.toNanoseconds();
        if (case == 0) std.debug.print("loop egraph 64 instructions {d} ns\n", .{ns});
        try std.testing.expectEqual(case == 0, edits != 0);
        try std.testing.expectEqual(0, slab.stats.overflow_allocs);
    }
}

test "loop egraph skips outer loops and preserves an intermediate used after exit" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "nested", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const outer = try b.createBlock();
    const inner = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    try b.jump(outer);
    b.switchToBlock(outer);
    const outside = try b.bitXor(try b.bitXor(x, y), y);
    try b.jump(inner);
    b.switchToBlock(inner);
    const inside = try b.bitXor(y, try b.bitXor(y, outside));
    const shared = try b.bitAnd(inside, try b.constU64(0xff33));
    const masked = try b.bitAnd(shared, try b.constU64(0x33ff));
    try b.branch(masked, inner, latch);
    b.switchToBlock(latch);
    try b.branch(y, outer, exit);
    b.switchToBlock(exit);
    try b.ret(shared);
    var f = try b.finish();
    defer f.deinit(a);
    var slab = try @import("../../l1_frontier.zig").L1ScratchSlab.init(a);
    defer slab.deinit(a);
    try std.testing.expectEqual(1, try @import("loop_egraph.zig").run(slab.allocator(), &f, null));
    try validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    // finish() renumbers builder values when it emits block markers.
    const lhs = f.insts.items(.lhs);
    const saved = lhs[f.blocks.items[exit].inst_end - 1];
    const result = lhs[f.blocks.items[inner].inst_end - 1];
    const alias = lhs[saved];
    const original = f.blocks.items[outer].inst_end - 2;
    try std.testing.expectEqual(Op.bit_xor, ops[original]);
    try std.testing.expectEqual(Op.copy, ops[alias]);
    try std.testing.expectEqual(original, lhs[alias]);
    try std.testing.expectEqual(Op.bit_and, ops[saved]);
    try std.testing.expectEqual(saved, lhs[result]);
}
