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
    _ = @import("opt/reach.zig");
    _ = @import("opt/settled.zig");
}
