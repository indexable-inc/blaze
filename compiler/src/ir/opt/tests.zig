const std = @import("std");
const ssa = @import("../ssa.zig");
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
