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
const runs = @import("passes.zig").runs;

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
    return optimize(level, allocator, func, &scratch, &.{}, .{}, null);
}

/// Scalar code only, in the order it was written, for a target without the vectors and the layout of a CPU.
pub fn optimizeScalar(allocator: Allocator, func: *Function, scratch: Allocator) !void {
    _ = try optimizePass(.release, allocator, func, scratch, &.{}, false, null);
    const simplified = try cfg.simplify(allocator, func, scratch, null);
    const promoted = try sroa.runTracked(allocator, func, scratch, null);
    if (simplified or promoted) _ = try optimizePass(.release, allocator, func, scratch, &.{}, false, null);
}

/// Makes `func` small. Its columns are borrowed, so only the copy that `output` gets takes their place.
pub fn compact(output: Allocator, func: *Function, scratch: Allocator, trace: ?*Trace) !void {
    var copy = try func.clone(scratch);
    _ = try optimizePass(.release, scratch, &copy, scratch, &.{}, false, trace);
    const changed = try cfg.simplify(scratch, &copy, scratch, trace);
    if (changed) _ = try optimizePass(.dev, scratch, &copy, scratch, &.{}, false, trace);
    func.* = try copy.clone(output);
}

pub const To = struct {
    /// Put cold blocks last.
    layout: bool = true,
    /// Nothing looks at a division after this, so it may become what is cheaper.
    last: bool = true,
    /// Where the read-only data is that the function points at.
    module: ?*const ssa.Module = null,
};

pub fn optimize(comptime level: OptLevel, allocator: Allocator, func: *Function, scratch: *ssa.jobs.Scratch, callees: ssa.CalleeFacts, to: To, trace: ?*Trace) !OptStats {
    if (level == .dev) return optimizePass(.dev, allocator, func, scratch.allocator(), callees, to.layout, trace);
    if (func.insts.len == 0 or func.blocks.items.len == 0) return .{};
    var passes: Passes = .{ .allocator = allocator, .func = func, .scratch = scratch, .callees = callees, .module = to.module, .layout = to.layout, .trace = trace };
    try passes.straighten();
    try passes.narrow(6);
    if (try passes.select()) try passes.narrow(5);
    const loops = try passes.loops();
    const cheaper = to.last and try passes.divisions();
    // A caller that has the bytes as values wants to see them read one by one, so not before everything is inlined.
    const gathered = to.last and runs(.gathers) and try @import("gathers.zig").run(allocator, func, scratch.allocator());
    try passes.done("gathers");
    const moved = runs(.hoisting) and try licm.runLicmWithFacts(allocator, func, scratch.allocator(), callees);
    try passes.done("licm");
    const told = to.last and forget(func);
    if (moved or loops or cheaper or gathered or told) try passes.scalar();
    return passes.stats;
}

/// Nobody asks any more what the front end knew of a word, so the copies that say it have no readers.
pub fn forget(f: *Function) bool {
    const ops = f.insts.items(.op);
    const values = f.insts.items(.lhs);
    var any = false;
    for (0..ops.len) |i| any = any or ssa.Known.decode(f.insts.get(i)) != null;
    if (!any) return false;
    for (0..ops.len) |user| {
        var inputs = f.operands(user);
        while (inputs.next()) |input| {
            var v = input.value;
            while (v < ops.len and ops[v] == .copy and ssa.Known.decode(f.insts.get(v)) != null) v = values[v];
            if (v != input.value) input.set(f, @intCast(user), v);
        }
    }
    return true;
}

const Passes = struct {
    allocator: Allocator,
    func: *Function,
    scratch: *ssa.jobs.Scratch,
    callees: ssa.CalleeFacts,
    module: ?*const ssa.Module,
    layout: bool,
    trace: ?*Trace,
    stats: OptStats = .{},

    /// The worker's memory is free again.
    fn done(p: *Passes, name: []const u8) !void {
        if (p.trace) |t| try t.record(p.func, name);
        p.scratch.reset();
    }

    fn scalar(p: *Passes) !void {
        p.stats.merge(try optimizePass(.release, p.allocator, p.func, p.scratch.allocator(), p.callees, p.layout, p.trace));
        p.scratch.reset();
    }

    fn blocks(p: *Passes) !bool {
        defer p.scratch.reset();
        return cfg.simplify(p.allocator, p.func, p.scratch.allocator(), p.trace);
    }

    fn slots(p: *Passes) !bool {
        defer p.scratch.reset();
        if (!runs(.slots)) return false;
        return sroa.runTracked(p.allocator, p.func, p.scratch.allocator(), p.trace);
    }

    fn hasSlots(p: *const Passes) bool {
        return std.mem.findScalar(ssa.Op, p.func.insts.items(.op), .stack_alloc) != null;
    }

    /// Known kernels, then values, blocks and stack slots for the first time.
    fn straighten(p: *Passes) !void {
        if (runs(.loop_kernels)) p.stats.strength_reduced += try @import("loop_egraph.zig").run(p.scratch.allocator(), p.func, p.callees);
        try p.done("loop_egraph");
        if (runs(.vector_maps)) _ = @import("autovec.zig").run(p.func);
        try p.done("autovec");
        if (p.func.insts.len > 32768) {
            p.stats.merge(try optimizePass(.dev, p.allocator, p.func, p.scratch.allocator(), p.callees, false, p.trace));
            p.scratch.reset();
        }
        try p.scalar();
        if (runs(.diamonds)) _ = try @import("fast_math.zig").selectDiamonds(p.allocator, p.func);
        try p.done("fast_math");
        const joined = try p.blocks();
        // Seven shift/OR pairs plus a block and terminator need at least
        // 16 ops. Smaller bodies can only benefit from stack forwarding.
        const candidate = p.func.insts.len >= 16 or (p.func.param_noalias_mask != 0 and p.func.blocks.items.len > 1) or p.hasSlots();
        const promoted = candidate and try p.slots();
        if (!joined and !promoted) return;
        try p.scalar();
        // Forwarded loads and pruned phis can make a second branch constant.
        // Remove its dead edge before computing natural loops.
        _ = try p.blocks();
    }

    /// What holds at each place decides comparisons and branches, which makes more hold.
    fn narrow(p: *Passes, limit: usize) !void {
        if (try p.loads()) try p.scalar();
        if (!runs(.facts)) return;
        var moved = false;
        for (0..limit) |_| {
            const changed = try @import("flow.zig").run(p.allocator, p.func, p.scratch.allocator(), false);
            try p.done("flow");
            if (!changed) {
                // Ways that no longer meet leave one load above the other, and then the same tests of both words.
                if (!moved or !try p.loads()) return;
                moved = false;
                try p.scalar();
                continue;
            }
            moved = true;
            try p.scalar();
            if (!try p.blocks()) continue;
            if (p.hasSlots()) _ = try p.slots();
            try p.scalar();
            _ = try p.blocks();
        }
    }

    fn loads(p: *Passes) !bool {
        const known = runs(.loads) and try @import("loads.zig").run(p.allocator, p.func, p.callees, p.module, p.scratch.allocator());
        try p.done("loads");
        return known;
    }

    fn select(p: *Passes) !bool {
        const found = runs(.diamonds) and try @import("fast_math.zig").selectDiamonds(p.allocator, p.func);
        try p.done("fast_math");
        if (!found) return false;
        _ = try p.blocks();
        try p.scalar();
        return true;
    }

    fn loops(p: *Passes) !bool {
        var changed = runs(.private_layout) and try @import("private_layout.zig").run(p.allocator, p.func, p.scratch.allocator());
        try p.done("private_layout");
        if (p.func.blocks.items.len < 4) return changed;
        if (runs(.periodic) and try @import("periodic.zig").runWithFacts(p.allocator, p.func, p.scratch.allocator(), p.callees)) {
            try p.done("periodic");
            try p.scalar();
            _ = try p.select();
            changed = true;
        }
        p.scratch.reset();
        changed = runs(.unroll) and try @import("autovec.zig").unroll(p.allocator, p.func, p.scratch.allocator()) or changed;
        try p.done("autovec");
        if (runs(.joined_checks) and try @import("checked.zig").run(p.allocator, p.func, p.scratch.allocator())) {
            try p.done("checked");
            try p.scalar();
            changed = true;
        }
        p.scratch.reset();
        changed = runs(.scalar_evolution) and try @import("scev.zig").run(p.allocator, p.func, p.scratch.allocator()) or changed;
        try p.done("scev");
        return changed;
    }

    fn divisions(p: *Passes) !bool {
        if (!runs(.divisions)) return false;
        const smaller = runs(.facts) and try @import("flow.zig").run(p.allocator, p.func, p.scratch.allocator(), true);
        try p.done("flow");
        const reduced = try @import("fast_math.zig").run(p.allocator, p.func, p.scratch.allocator());
        try p.done("fast_math");
        p.stats.strength_reduced += reduced;
        return smaller or reduced != 0;
    }
};
