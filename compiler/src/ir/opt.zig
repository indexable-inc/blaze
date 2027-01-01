//! What the optimizer offers. Everything else in `opt/` is its own, and `layers.zig` keeps it so.
const std = @import("std");
const ssa = @import("ssa/mod.zig");

// One function by itself.
const pipeline = @import("opt/pipeline.zig");
pub const OptStats = pipeline.OptStats;
pub const OptLevel = pipeline.OptLevel;
pub const optimizeFunc = pipeline.optimizeFunc;
pub const optimizeFuncFor = pipeline.optimizeFuncFor;
pub const optimizeFuncDev = pipeline.optimizeFuncDev;
pub const optimizeBuildFunc = pipeline.optimizeBuildFunc;
pub const optimizeScalar = pipeline.optimizeScalar;

/// By name, so that a build can go without some.
pub const passes = @import("passes.zig");

/// Limits and single decisions, for a search that tries others.
pub const choices = @import("opt/choices.zig");
pub const tried = @import("opt/tried.zig");

// A module.
const driver = @import("opt/driver.zig");
pub const Kept = driver.Kept;
pub const compactModule = driver.compactModule;
pub const optimizeBuildModule = driver.optimizeBuildModule;
pub const finish = driver.finish;
pub const optimizeModule = driver.optimizeModule;
pub const optimizeModuleWithOptions = driver.optimizeModuleWithOptions;
pub const rounds = driver.rounds;
pub const max_clones = driver.max_clones;

// Single steps, for builds that take no more than these.
pub const inlineSingle = @import("opt/inliner.zig").inlineSingle;
pub const reach = @import("opt/reach.zig").run;
pub const settle = @import("opt/settled.zig").run;
pub const deduplicateModule = @import("opt/poly_dedup.zig").deduplicateModule;
const stack_coloring = @import("opt/stack_coloring.zig");
pub const stackColoring = stack_coloring.runModule;
pub const stackColoringFunc = stack_coloring.runFunc;
pub const stackColoringHasCandidates = stack_coloring.hasCandidates;
pub const Library = @import("opt/derived.zig").Library;

/// For measurements.
pub const dropPads = @import("opt/cfg.zig").dropPads;

/// Give the edge its own block when it can take ordinary instructions.
pub fn splitEdge(a: std.mem.Allocator, f: *ssa.Function, from: ssa.BlockId, to: ssa.BlockId) !?ssa.BlockId {
    const cfg = @import("opt/cfg.zig");
    const edge = cfg.Edge{ .from = from, .to = to };
    if (!cfg.splits(f, edge)) return null;
    return try cfg.split(a, f, edge);
}

// For the code generators.
const cpu_loops = @import("opt/cpu_loops.zig");
pub const joined_branches = @import("opt/joined_branches.zig");
pub const lowerLoops = cpu_loops.lower;
pub const writeLoops = @import("opt/loop_text.zig").write;
pub const inferEffects = @import("opt/effects.zig").infer;
pub const mapModule = cpu_loops.mapModule;
pub const mapModuleNonDeferrable = cpu_loops.mapModuleNonDeferrable;
pub const mapFunc = cpu_loops.mapFunc;
pub const mayMap = cpu_loops.mayMap;
pub const canDeferMap = cpu_loops.canDeferMap;
pub const BitCount = @import("opt/bit_count.zig");
pub const Facts = @import("opt/rules.zig").Facts;
pub const Rewrite = @import("opt/rewrite.zig");
pub const vector_rules = @import("opt/vector_rules.zig");
/// Which bits of a word anything reads.
pub const wanted = @import("opt/wanted.zig");

/// Which blocks are the loops of a function, and which loop is in which.
pub const loop_tree = @import("opt/loop_tree.zig");

// What was counted while a program ran.
pub const profile = @import("opt/profile.zig");

// Answers for a person.
pub const explainOrder = @import("opt/effects.zig").explain;

/// Single passes, for tests of what a code generator makes of their output.
pub const testing = if (@import("builtin").is_test) struct {
    pub const devirt = @import("opt/devirt.zig");
    pub const forwardStores = @import("opt/dse.zig").run;
    pub const loop_lanes = @import("opt/loop_lanes.zig");
    pub const slp = @import("opt/slp.zig");
    pub const random_loops = @import("opt/tests/loop_lanes.zig");
    pub const inlineSmallFunctions = @import("opt/inliner.zig").inlineSmallFunctions;
    pub const orderHotColdBlocks = @import("opt/dce_layout.zig").orderHotColdBlocks;
    pub const valId = @import("opt/poly_dedup.zig").valId;
} else struct {};
