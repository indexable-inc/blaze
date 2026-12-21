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
pub const pruneUnreachableFunctions = @import("opt/prune.zig").pruneUnreachableFunctions;
pub const orderHotColdBlocks = @import("opt/dce_layout.zig").orderHotColdBlocks;
pub const inlineSmallFunctions = @import("opt/inliner.zig").inlineSmallFunctions;
pub const OptStats = @import("opt/driver.zig").OptStats;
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
