//! Fast Dominator-Scoped `aegraph` Optimizer (GVN / CSE / Constant Folding /
//! Algebraic Simplification / Strength Reduction / DCE / Small-Fn Inlining)
//! and Rattle-Style `O(n)` Linear SSA Validator.

const std = @import("std");
const l1 = @import("../l1_frontier.zig");

pub const DomInfo = @import("opt/dom.zig").DomInfo;
pub const computeDominators = @import("opt/dom.zig").computeDominators;
pub const ValidateError = @import("opt/validate.zig").ValidateError;
pub const validateFunc = @import("opt/validate.zig").validateFunc;
pub const validateModule = @import("opt/validate.zig").validateModule;
const ssa = @import("ssa/mod.zig");
pub const pruneUnreachableFunctions = @import("opt/prune.zig").pruneUnreachableFunctions;
pub const orderHotColdBlocks = @import("opt/dce_layout.zig").orderHotColdBlocks;
pub const inlineSmallFunctions = @import("opt/inliner.zig").inlineSmallFunctions;
pub const InlineCall = @import("opt/inliner.zig").Call;
pub const InlineDecision = @import("opt/inliner.zig").Decision;
pub const why_inlined = @import("opt/inliner.zig").why_inlined;
pub const whyOrdered = @import("opt/effects.zig").whyOrdered;
pub const OptStats = @import("opt/driver.zig").OptStats;
pub const layoutPrivate = @import("opt/private_layout.zig").run;
pub const layoutHeap = @import("opt/private_layout.zig").heap;
pub const explainHeapLayout = @import("opt/private_layout.zig").explain;
pub const optimizeFunc = @import("opt/driver.zig").optimizeFunc;
pub const optimizeFuncDev = @import("opt/driver.zig").optimizeFuncDev;
pub const OptLevel = @import("opt/driver.zig").OptLevel;
pub const OptimizeOptions = @import("opt/driver.zig").OptimizeOptions;
pub const optimizeModule = @import("opt/driver.zig").optimizeModule;
pub const optimizeModuleWithOptions = @import("opt/driver.zig").optimizeModuleWithOptions;

test {
    std.testing.refAllDecls(l1);
    _ = @import("opt/tests.zig");
}

test "closed graph compaction preserves root and canonical metadata positions" {
    const a = std.testing.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    for (0..5) |i| {
        var b = try ssa.SsaBuilder.init(a, "instance", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        if (i == 4) {
            const left = try b.call(1, .u64, &.{});
            const right = try b.call(2, .u64, &.{});
            try b.ret(try b.add(left, right));
        } else try b.ret(try b.constU64(21));
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try module.addFunction(a, f);
    }
    const map = try pruneUnreachableFunctions(a, &module, &.{ 3, 4 });
    defer a.free(map);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ ssa.NONE, 0, ssa.NONE, 1, 2 }, map);
    const caller = &module.functions.items[2];
    for (caller.insts.items(.op), caller.insts.items(.aux)) |op, target| {
        if (op == .call) try std.testing.expectEqual(0, target);
    }
}
