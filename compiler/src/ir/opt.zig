//! What the optimizer offers. Everything else in `opt/` is its own, and `layers.zig` keeps it so.
const std = @import("std");
const ssa = @import("ssa/mod.zig");

// One function by itself.
const pipeline = @import("opt/pipeline.zig");
pub const OptStats = pipeline.OptStats;
pub const OptLevel = pipeline.OptLevel;
pub const optimizeFunc = pipeline.optimizeFunc;
pub const optimizeFuncDev = pipeline.optimizeFuncDev;
pub const optimizeScalar = pipeline.optimizeScalar;

/// By name, so that a build can go without some.
pub const passes = @import("opt/passes.zig");

// A module.
const driver = @import("opt/driver.zig");
pub const Kept = driver.Kept;
pub const compactModule = driver.compactModule;
pub const finish = driver.finish;
pub const optimizeModule = driver.optimizeModule;
pub const optimizeModuleWithOptions = driver.optimizeModuleWithOptions;
pub const rounds = driver.rounds;
pub const max_clones = @import("opt/specialize.zig").max_clones;

// Single steps, for builds that take no more than these.
pub const inlineSingle = @import("opt/inliner.zig").inlineSingle;
pub const pruneUnreachableFunctions = @import("opt/prune.zig").pruneUnreachableFunctions;
pub const deduplicateModule = @import("opt/poly_dedup.zig").deduplicateModule;

// For the code generators.
const cpu_loops = @import("opt/cpu_loops.zig");
pub const lowerLoops = cpu_loops.lower;
pub const mapModule = cpu_loops.mapModule;
pub const BitCount = @import("opt/bit_count.zig");

// What was counted while a program ran.
pub const profile = @import("opt/profile.zig");

// Answers for a person.
pub const explainOrder = @import("opt/effects.zig").explain;

/// Single passes, for tests of what a code generator makes of their output.
pub const testing = if (@import("builtin").is_test) struct {
    pub const autovec = @import("opt/autovec.zig");
    pub const distributeDispatch = @import("opt/cfg.zig").distributeDispatch;
    pub const forwardStores = @import("opt/dse.zig").run;
    pub const inlineSmallFunctions = @import("opt/inliner.zig").inlineSmallFunctions;
    pub const periodic = @import("opt/periodic.zig").run;
    pub const valId = @import("opt/poly_dedup.zig").valId;
} else struct {};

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
