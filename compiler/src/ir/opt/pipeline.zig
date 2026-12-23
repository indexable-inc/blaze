//! The passes over one function, in their order.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ssa/mod.zig");
const Function = ssa.Function;
const Trace = @import("../explain.zig").Trace;
const cfg = @import("cfg.zig");
const licm = @import("licm.zig");
const sroa = @import("sroa.zig");
const optimizePass = @import("pass.zig").optimizePass;

pub const OptLevel = enum { dev, release };

pub const OptStats = struct {
    folded: u32 = 0,
    cse_hits: u32 = 0,
    strength_reduced: u32 = 0,
    dce_removed: u32 = 0,
    blocks_reordered: u32 = 0,

    pub fn merge(total: *OptStats, s: OptStats) void {
        inline for (comptime std.meta.fieldNames(OptStats)) |name| @field(total, name) += @field(s, name);
    }
};

/// Without its module: nothing is known of what it calls.
pub fn optimizeFunc(allocator: Allocator, func: *Function) !OptStats {
    return alone(.release, allocator, func);
}

/// One pass and no loops.
pub fn optimizeFuncDev(allocator: Allocator, func: *Function) !OptStats {
    return alone(.dev, allocator, func);
}

fn alone(comptime level: OptLevel, allocator: Allocator, func: *Function) !OptStats {
    var scratch: ssa.jobs.Scratch = undefined;
    scratch.init(allocator);
    defer scratch.deinit();
    return optimize(level, allocator, func, &scratch, &.{}, true, null);
}

/// Scalar code only, in the order it was written, for a target without the vectors and the layout of a CPU.
pub fn optimizeScalar(allocator: Allocator, func: *Function, scratch: Allocator) !void {
    _ = try optimizePass(.release, allocator, func, scratch, &.{}, false, null);
    const simplified = try cfg.simplifyTracked(allocator, func, scratch, null);
    const promoted = try sroa.runTracked(allocator, func, scratch, null);
    if (simplified or promoted) _ = try optimizePass(.release, allocator, func, scratch, &.{}, false, null);
}

/// Makes `func` small. Its columns are borrowed, so only the copy that `output` gets takes their place.
pub fn compact(output: Allocator, func: *Function, scratch: Allocator, trace: ?*Trace) !void {
    var copy = try func.clone(scratch);
    _ = try optimizePass(.release, scratch, &copy, scratch, &.{}, false, trace);
    const changed = try cfg.simplifyTracked(scratch, &copy, scratch, trace);
    if (copy.blocks.items.len > 1) try cfg.joinTracked(scratch, &copy, trace);
    if (changed) _ = try optimizePass(.dev, scratch, &copy, scratch, &.{}, false, trace);
    func.* = try copy.clone(output);
}

pub fn optimize(comptime level: OptLevel, allocator: Allocator, func: *Function, scratch: *ssa.jobs.Scratch, callees: ssa.CalleeFacts, layout: bool, trace: ?*Trace) !OptStats {
    if (level == .dev) return optimizePass(.dev, allocator, func, scratch.allocator(), callees, layout, trace);
    var total: OptStats = .{};
    if (func.insts.len == 0 or func.blocks.items.len == 0) return total;
    total.strength_reduced += try @import("loop_egraph.zig").run(scratch.allocator(), func, callees);
    if (trace) |t| try t.record(func, "loop_egraph");
    scratch.reset();
    _ = @import("autovec.zig").run(func);
    if (trace) |t| try t.record(func, "autovec");
    if (func.insts.len > 32768) {
        total = try optimizePass(.dev, allocator, func, scratch.allocator(), callees, false, trace);
        scratch.reset();
    }

    // Reuse the worker's memory between phases. Only repeat GVN and DCE when
    // rewrites exposed new copies, arithmetic or dead stores.
    total.merge(try optimizePass(.release, allocator, func, scratch.allocator(), callees, layout, trace));
    scratch.reset();
    _ = try @import("fast_math.zig").selectDiamonds(allocator, func);
    if (trace) |t| try t.record(func, "fast_math");
    const cfg_changed = try cfg.simplifyTracked(allocator, func, scratch.allocator(), trace);
    if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
    scratch.reset();
    // Seven shift/OR pairs plus a block and terminator need at least
    // 16 ops. Smaller bodies can only benefit from stack forwarding.
    const candidate = func.insts.len >= 16 or (func.param_noalias_mask != 0 and func.blocks.items.len > 1) or std.mem.findScalar(ssa.Op, func.insts.items(.op), .stack_alloc) != null;
    const promoted = candidate and try sroa.runTracked(allocator, func, scratch.allocator(), trace);
    if (trace) |t| try t.record(func, "swar");
    scratch.reset();
    if (cfg_changed or promoted) {
        total.merge(try optimizePass(.release, allocator, func, scratch.allocator(), callees, layout, trace));
        scratch.reset();
        // Forwarded loads and pruned phis can make a second branch constant.
        // Remove its dead edge before computing natural loops.
        _ = try cfg.simplifyTracked(allocator, func, scratch.allocator(), trace);
        if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
        scratch.reset();
    }
    const range = @import("range.zig");
    var range_rounds: usize = 0;
    while (range_rounds < 3) : (range_rounds += 1) {
        const narrowed = try range.run(allocator, func, scratch.allocator());
        if (trace) |t| try t.record(func, "range");
        scratch.reset();
        if (!narrowed) break;
        total.merge(try optimizePass(.release, allocator, func, scratch.allocator(), callees, layout, trace));
        scratch.reset();
        if (try cfg.simplifyTracked(allocator, func, scratch.allocator(), trace)) {
            if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
            scratch.reset();
            total.merge(try optimizePass(.release, allocator, func, scratch.allocator(), callees, layout, trace));
            scratch.reset();
        }
    }
    if (try @import("fast_math.zig").selectDiamonds(allocator, func)) {
        if (trace) |t| try t.record(func, "fast_math");
        _ = try cfg.simplifyTracked(allocator, func, scratch.allocator(), trace);
        if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
        scratch.reset();
        total.merge(try optimizePass(.release, allocator, func, scratch.allocator(), callees, layout, trace));
        scratch.reset();
    }
    var changed = try @import("private_layout.zig").run(allocator, func, scratch.allocator());
    if (trace) |t| try t.record(func, "private_layout");
    scratch.reset();
    if (func.blocks.items.len >= 4) {
        if (try @import("periodic.zig").runWithFacts(allocator, func, scratch.allocator(), callees)) {
            if (trace) |t| try t.record(func, "periodic");
            scratch.reset();
            total.merge(try optimizePass(.release, allocator, func, scratch.allocator(), callees, layout, trace));
            scratch.reset();
            changed = true;
        }
        changed = try @import("autovec.zig").unroll(allocator, func, scratch.allocator()) or changed;
        if (trace) |t| try t.record(func, "autovec");
        scratch.reset();
        const simplified = try @import("scev.zig").run(allocator, func, scratch.allocator());
        if (trace) |t| try t.record(func, "scev");
        scratch.reset();
        changed = changed or simplified;
    }
    const reduced = try @import("fast_math.zig").run(allocator, func, scratch.allocator());
    if (trace) |t| try t.record(func, "fast_math");
    total.strength_reduced += reduced;
    scratch.reset();
    const moved = try licm.runLicmWithFacts(allocator, func, scratch.allocator(), callees);
    if (trace) |t| try t.record(func, "licm");
    if (moved or changed or reduced != 0) {
        scratch.reset();
        total.merge(try optimizePass(.release, allocator, func, scratch.allocator(), callees, layout, trace));
    }
    return total;
}
