const Trace = @import("../explain.zig").Trace;
const spec = @import("specialize.zig");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const licm = @import("licm.zig");
const sroa = @import("sroa.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const l1 = @import("../../l1_frontier.zig");
const Function = ssa.Function;
const Module = ssa.Module;
const ValidateError = @import("validate.zig").ValidateError;
const validateFuncWithScratch = @import("validate.zig").validateFuncWithScratch;
const optimizePass = @import("pass.zig").optimizePass;
const inlineActive = @import("inliner.zig").inlineActive;

pub const OptStats = struct {
    folded: u32 = 0,
    cse_hits: u32 = 0,
    strength_reduced: u32 = 0,
    dce_removed: u32 = 0,
    blocks_reordered: u32 = 0,
    l1_slab_hits: u64 = 0,
    l1_overflow_allocs: u64 = 0,

    fn recordSlab(self: *OptStats, stats: l1.SlabStats) void {
        self.l1_slab_hits += stats.slab_hits;
        self.l1_overflow_allocs += stats.overflow_allocs;
    }
};

/// Runs dominator-scoped `aegraph` (constant folding, algebraic identities,
/// strength reduction, GVN/CSE) followed by `O(n)` dead-code elimination & compaction.
pub fn optimizeFunc(allocator: Allocator, func: *Function) !OptStats {
    return optimizeStandalone(.release, allocator, func);
}

pub fn optimizeFuncDev(allocator: Allocator, func: *Function) !OptStats {
    return optimizeStandalone(.dev, allocator, func);
}

fn optimizeStandalone(comptime level: OptLevel, allocator: Allocator, func: *Function) !OptStats {
    var slab = try l1.L1ScratchSlab.init(allocator);
    defer slab.deinit(allocator);
    var total = try optimizeFuncWithSlab(level, allocator, func, &slab, &.{}, true, true, null);
    total.recordSlab(slab.stats);
    return total;
}

fn optimizeFuncWithSlab(comptime level: OptLevel, allocator: Allocator, func: *Function, slab: anytype, callees: ssa.CalleeFacts, layout: bool, lower_div: bool, trace: ?*Trace) !OptStats {
    if (level == .dev) return optimizePass(.dev, allocator, func, slab.allocator(), callees, layout, trace);
    var total: OptStats = .{};
    if (func.insts.len == 0 or func.blocks.items.len == 0) return total;
    total.strength_reduced += try @import("loop_egraph.zig").run(slab.allocator(), func, callees);
    if (trace) |t| try t.record(func, "loop_egraph");
    slab.reset();
    _ = @import("autovec.zig").run(func);
    if (trace) |t| try t.record(func, "autovec");
    if (func.insts.len > 32768) {
        total = try optimizePass(.dev, allocator, func, slab.allocator(), callees, false, trace);
        slab.reset();
    }

    // Reuse the worker slab between phases. Only repeat GVN and DCE when
    // rewrites exposed new copies, arithmetic or dead stores.
    mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
    slab.reset();
    _ = try @import("fast_math.zig").selectDiamonds(allocator, func);
    if (trace) |t| try t.record(func, "fast_math");
    const cfg_changed = try cfg.simplifyTracked(allocator, func, slab.allocator(), trace);
    if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
    slab.reset();
    // Seven shift/OR pairs plus a block and terminator need at least
    // 16 ops. Smaller bodies can only benefit from stack forwarding.
    const candidate = func.insts.len >= 16 or (func.param_noalias_mask != 0 and func.blocks.items.len > 1) or std.mem.findScalar(ssa.Op, func.insts.items(.op), .stack_alloc) != null;
    const promoted = candidate and try sroa.runTracked(allocator, func, slab.allocator(), trace);
    if (trace) |t| try t.record(func, "swar");
    slab.reset();
    if (cfg_changed or promoted) {
        mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
        slab.reset();
        // Forwarded loads and pruned phis can make a second branch constant.
        // Remove its dead edge before computing natural loops.
        _ = try cfg.simplifyTracked(allocator, func, slab.allocator(), trace);
        if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
        slab.reset();
    }
    const range = @import("range.zig");
    var range_rounds: usize = 0;
    while (range_rounds < 6) : (range_rounds += 1) {
        const narrowed = try range.runWithDiv(allocator, func, slab.allocator(), false);
        if (trace) |t| try t.record(func, "range");
        slab.reset();
        if (!narrowed) break;
        mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
        slab.reset();
        if (try cfg.simplifyTracked(allocator, func, slab.allocator(), trace)) {
            if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
            slab.reset();
            if (std.mem.findScalar(ssa.Op, func.insts.items(.op), .stack_alloc) != null) {
                _ = try sroa.runTracked(allocator, func, slab.allocator(), trace);
                slab.reset();
            }
            mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
            slab.reset();
            _ = try cfg.simplifyTracked(allocator, func, slab.allocator(), trace);
            if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
            slab.reset();
        }
    }
    if (try @import("fast_math.zig").selectDiamonds(allocator, func)) {
        if (trace) |t| try t.record(func, "fast_math");
        _ = try cfg.simplifyTracked(allocator, func, slab.allocator(), trace);
        if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
        slab.reset();
        mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
        slab.reset();
        var post_rounds: usize = 0;
        while (post_rounds < 5) : (post_rounds += 1) {
            if (!try range.runWithDiv(allocator, func, slab.allocator(), false)) break;
            if (trace) |t| try t.record(func, "range");
            slab.reset();
            mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
            slab.reset();
            if (try cfg.simplifyTracked(allocator, func, slab.allocator(), trace)) {
                if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
                slab.reset();
                mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
                slab.reset();
            }
        }
    }
    var changed = try @import("private_layout.zig").run(allocator, func, slab.allocator());
    if (trace) |t| try t.record(func, "private_layout");
    slab.reset();
    if (func.blocks.items.len >= 4) {
        if (try @import("periodic.zig").runWithFacts(allocator, func, slab.allocator(), callees)) {
            if (trace) |t| try t.record(func, "periodic");
            slab.reset();
            mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
            slab.reset();
            if (try @import("fast_math.zig").selectDiamonds(allocator, func)) {
                if (trace) |t| try t.record(func, "fast_math");
                _ = try cfg.simplifyTracked(allocator, func, slab.allocator(), trace);
                if (func.blocks.items.len > 1) try cfg.joinTracked(allocator, func, trace);
                slab.reset();
                mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
                slab.reset();
            }
            changed = true;
        }
        changed = try @import("autovec.zig").unroll(allocator, func, slab.allocator()) or changed;
        if (trace) |t| try t.record(func, "autovec");
        slab.reset();
        const simplified = try @import("scev.zig").run(allocator, func, slab.allocator());
        if (trace) |t| try t.record(func, "scev");
        slab.reset();
        changed = changed or simplified;
    }
    var reduced: u32 = 0;
    if (lower_div) {
        if (try range.runWithDiv(allocator, func, slab.allocator(), true)) {
            if (trace) |t| try t.record(func, "range");
            changed = true;
            slab.reset();
        }
        reduced = try @import("fast_math.zig").run(allocator, func, slab.allocator());
        if (trace) |t| try t.record(func, "fast_math");
        total.strength_reduced += reduced;
        slab.reset();
    }
    const moved = try licm.runLicmWithFacts(allocator, func, slab.allocator(), callees);
    if (trace) |t| try t.record(func, "licm");
    if (moved or changed or reduced != 0) {
        slab.reset();
        mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), callees, layout, trace));
    }
    return total;
}

const work_pool = @import("../../fast/work_pool.zig");

// Only durable output buffers use the potentially single-threaded module allocator.
pub const OutputAllocator = struct {
    child: Allocator,
    mutex: std.Io.Mutex = .init,

    fn alloc(ctx: *anyopaque, len: usize, alignment: std.mem.Alignment, ra: usize) ?[*]u8 {
        const self: *@This() = @ptrCast(@alignCast(ctx));
        const io = std.Io.Threaded.global_single_threaded.io();
        self.mutex.lockUncancelable(io);
        defer self.mutex.unlock(io);
        return self.child.rawAlloc(len, alignment, ra);
    }

    fn free(ctx: *anyopaque, bytes: []u8, alignment: std.mem.Alignment, ra: usize) void {
        const self: *@This() = @ptrCast(@alignCast(ctx));
        const io = std.Io.Threaded.global_single_threaded.io();
        self.mutex.lockUncancelable(io);
        defer self.mutex.unlock(io);
        self.child.rawFree(bytes, alignment, ra);
    }

    pub fn allocator(self: *@This()) Allocator {
        // Release CLI allocations already synchronize inside libc. Avoid
        // serializing every worker on one mutex for durable SSA buffers.
        if (@import("builtin").link_libc and self.child.vtable == std.heap.c_allocator.vtable) return self.child;
        if (self.child.vtable == std.heap.smp_allocator.vtable) return self.child;
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = Allocator.noResize, .remap = Allocator.noRemap, .free = free } };
    }
};

fn mergeStats(total: *OptStats, s: OptStats) void {
    total.folded += s.folded;
    total.cse_hits += s.cse_hits;
    total.strength_reduced += s.strength_reduced;
    total.dce_removed += s.dce_removed;
    total.blocks_reordered += s.blocks_reordered;
    total.l1_slab_hits += s.l1_slab_hits;
    total.l1_overflow_allocs += s.l1_overflow_allocs;
}

pub const OptLevel = enum { dev, release };
const reuse = @import("cache.zig");
pub const OptimizeOptions = struct {
    /// Cache hits replace borrowed columns. Clone only misses on the worker.
    borrowed: bool = false,
    cache: ?*reuse.Session = null,
    level: OptLevel = .release,
    jobs: u32 = 0,
    hot_cold_layout: bool = true,
};

pub const chase = @import("../../fast/chase_lev.zig");
// Count common body sizes in one linear pass. Only outliers need a
// comparison sort. Claim large jobs singly, then amortize the shared
// cursor over groups of small bodies. Every claimed range is exclusive,
// including the lookahead used to prefetch mutable SSA.
pub fn dispatch(team: *work_pool.WorkPool, mod: *const Module, order: []const usize, ctx: anytype, comptime run: anytype) !void {
    const Batch = struct {
        cursor: std.atomic.Value(usize) align(128) = .init(0),
        jobs: []const usize,
        small: usize,
        module: *const Module,
        context: @TypeOf(ctx),

        fn larger(m: *const Module, x: usize, y: usize) bool {
            return m.functions.items[x].insts.len > m.functions.items[y].insts.len;
        }

        fn drive(self: *@This(), id: usize, _: *work_pool.WorkerCtx) void {
            var core: chase.CoreScratch = undefined;
            core.init(std.heap.smp_allocator);
            defer core.deinit();
            var width: usize = 1;
            while (true) {
                const start = self.cursor.fetchAdd(width, .monotonic);
                if (start >= self.jobs.len) break;
                const stop = @min(start + width, self.jobs.len);
                for (start..stop) |k| {
                    if (k + 1 < stop) prefetch(&self.module.functions.items[self.jobs[k + 1]]);
                    run(self.context, self.jobs[k], id, &core);
                    core.reset();
                }
                if (stop >= self.small) width = 8;
            }
        }
    };
    const limit = 2048;
    var ends: [limit + 1]usize = @splat(0);
    for (order) |i| ends[@min(limit, mod.functions.items[i].insts.len)] += 1;
    const large = ends[limit];
    var k: usize = limit;
    while (k > 0) {
        k -= 1;
        ends[k] += ends[k + 1];
    }
    const a = std.heap.smp_allocator;
    const jobs = try a.alloc(usize, order.len);
    defer a.free(jobs);
    var batch = Batch{ .jobs = jobs, .module = mod, .context = ctx, .small = ends[256] };
    for (order) |i| {
        const end = &ends[@min(limit, mod.functions.items[i].insts.len)];
        end.* -= 1;
        jobs[end.*] = i;
    }
    std.mem.sortUnstable(usize, jobs[0..large], mod, Batch.larger);
    team.parallelFor(team.threadCount(), &batch, Batch.drive);
}

// Keep the existing per-allocation stats when borrowing a scheduler lane.
const Meter = struct {
    core: *chase.CoreScratch,
    stats: *OptStats,
    fn reset(self: *Meter) void {
        self.core.reset();
    }
    fn allocator(self: *Meter) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = Allocator.noResize, .remap = Allocator.noRemap, .free = Allocator.noFree } };
    }
    fn alloc(ctx: *anyopaque, len: usize, alignment: std.mem.Alignment, ra: usize) ?[*]u8 {
        const self: *Meter = @ptrCast(@alignCast(ctx));
        const ptr = self.core.allocator().rawAlloc(len, alignment, ra) orelse return null;
        if (@intFromPtr(ptr) -% @intFromPtr(&self.core.buf) < self.core.buf.len) self.stats.l1_slab_hits += 1 else self.stats.l1_overflow_allocs += 1;
        return ptr;
    }
};

pub fn prefetch(f: *const Function) void {
    if (f.insts.len != 0) @prefetch(f.insts.items(.op).ptr, .{ .locality = 3, .rw = .read });
}

pub fn finish(allocator: Allocator, func: *Function, core: *chase.CoreScratch, trace: ?*Trace) !void {
    _ = try optimizeFuncWithSlab(.release, allocator, func, core, &.{}, true, true, trace);
    core.reset();
}

// Size builds borrow input columns. Publish only the final copy
// before the worker resets its scratch space.
fn compactCopy(output: Allocator, f: *Function, scratch: Allocator, trace: ?*Trace) !void {
    const clone = @import("../verify_packet.zig").cloneFunction;
    var copy = try clone(scratch, f);
    _ = try optimizePass(.release, scratch, &copy, scratch, &.{}, false, trace);
    const changed = try cfg.simplifyTracked(scratch, &copy, scratch, trace);
    if (copy.blocks.items.len > 1) try cfg.joinTracked(scratch, &copy, trace);
    if (changed) _ = try optimizePass(.dev, scratch, &copy, scratch, &.{}, false, trace);
    f.* = try clone(output, &copy);
}

const BatchMode = enum { dev, release, compact };

// A null level selects read-only validation.
pub fn runBatch(
    comptime level: ?BatchMode,
    allocator: Allocator,
    module: if (level != null) *Module else *const Module,
    modified: ?[]const bool,
    jobs: u32,
    pool_opt: ?*work_pool.WorkPool,
    round_key: ?reuse.Round,
    policy: struct { layout: bool = false, borrowed: bool = false, lower_div: bool = true },
) (if (level != null) anyerror else ValidateError)!OptStats {
    const Failure = if (level != null) anyerror else ValidateError;

    const Batch = struct {
        functions: if (level != null) []Function else []const Function,
        validation: if (level == null) *const Module else void,
        callees: ssa.CalleeFacts,
        traces: ?[]Trace,
        cache: ?*reuse.Cache,
        output: OutputAllocator,
        stats: []OptStats,
        errors: []?Failure,

        layout_enabled: bool,
        borrowed: bool,
        lower_div: bool,
        fn one(self: *@This(), i: usize, id: usize, core: *chase.CoreScratch) void {
            if (self.errors[id] != null) return;
            const f = &self.functions[i];
            const trace = Trace.at(self.traces, i);
            if (level) |mode| {
                if (self.cache) |c| {
                    if (c.take(self.output.allocator(), i, f) catch |err| {
                        self.errors[id] = err;
                        return;
                    }) return;
                }
                if (self.borrowed) {
                    f.* = @import("../verify_packet.zig").cloneFunction(self.output.allocator(), f) catch |err| {
                        self.errors[id] = err;
                        return;
                    };
                }
                if (mode == .compact) {
                    compactCopy(self.output.allocator(), f, core.allocator(), trace) catch |err| {
                        self.errors[id] = err;
                    };
                    return;
                }
                var meter = Meter{ .core = core, .stats = &self.stats[id] };
                const stats = optimizeFuncWithSlab(if (mode == .dev) .dev else .release, self.output.allocator(), f, &meter, self.callees, self.layout_enabled, self.lower_div, trace) catch |err| {
                    self.errors[id] = err;
                    return;
                };
                mergeStats(&self.stats[id], stats);
            } else validateFuncWithScratch(core.allocator(), f, self.validation) catch |err| {
                self.errors[id] = err;
            };
        }
    };
    const indices = try allocator.alloc(usize, module.functions.items.len);
    defer allocator.free(indices);
    var n: usize = 0;
    for (0..indices.len) |i| {
        if (modified) |mask| if (!mask[i]) continue;
        if (level == .compact and module.functions.items[i].insts.len < 5) continue;
        indices[n] = i;
        n += 1;
    }
    const order = indices[0..n];
    if (n == 0) return .{};
    const lease = if (n >= 16 and pool_opt == null) work_pool.acquirePool(std.Io.Threaded.global_single_threaded.io(), jobs) catch |err| {
        if (level != null) return err;
        return error.OutOfMemory;
    } else null;
    defer if (lease) |owned| owned.release();
    const team = if (lease) |owned| owned.pool else pool_opt;
    const lanes = if (n < 16) 1 else team.?.threadCount();
    const errors = try allocator.alloc(?Failure, lanes);
    defer allocator.free(errors);
    @memset(errors, null);
    const stats = try allocator.alloc(OptStats, lanes);
    defer allocator.free(stats);
    @memset(stats, .{});
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    // Workers may replace whole functions. Freeze callee facts before cache lookup.
    const callees: ssa.CalleeFacts = if (level == .dev or level == .release)
        try @import("effects.zig").infer(arena.allocator(), module)
    else
        &.{};
    var pack: ?reuse.Cache = if (level != null and round_key != null) try .open(arena.allocator(), round_key.?, module, callees, policy.layout) else null;
    var batch = Batch{
        .cache = if (pack) |*c| c else null,
        .functions = module.functions.items,
        .validation = if (level == null) module else {},
        .callees = callees,
        .traces = module.traces,
        .output = .{ .child = allocator },
        .stats = stats,
        .errors = errors,
        .layout_enabled = policy.layout,
        .borrowed = policy.borrowed,
        .lower_div = policy.lower_div,
    };
    if (lanes == 1) {
        var core: chase.CoreScratch = undefined;
        core.init(std.heap.smp_allocator);
        defer core.deinit();
        for (order, 0..) |i, k| {
            if (k + 1 < n) prefetch(&module.functions.items[order[k + 1]]);
            batch.one(i, 0, &core);
            core.reset();
        }
    } else {
        dispatch(team.?, module, order, &batch, Batch.one) catch |err| {
            if (level != null) return err;
            return error.OutOfMemory;
        };
    }
    var total: OptStats = .{};
    for (errors, stats) |failure, st| {
        if (failure) |err| return err;
        mergeStats(&total, st);
    }
    if (level != null) {
        if (pack) |*c| try c.finish(round_key.?.session, module);
    }
    return total;
}

pub fn optimizeModule(allocator: Allocator, module: *Module) !OptStats {
    return optimizeModuleWithOptions(allocator, module, .{ .level = .release });
}

pub fn optimizeModuleWithOptions(allocator: Allocator, module: *Module, opts: OptimizeOptions) !OptStats {
    if (opts.level == .dev) return runBatch(.dev, allocator, module, null, opts.jobs, null, null, .{ .layout = opts.hot_cold_layout, .borrowed = opts.borrowed });
    return rounds(allocator, module, opts, null);
}

pub fn rounds(allocator: Allocator, module: *Module, opts: OptimizeOptions, pending: ?*[]bool) !OptStats {
    const lease = if (module.functions.items.len >= 16) try work_pool.acquirePool(std.Io.Threaded.global_single_threaded.io(), opts.jobs) else null;
    defer if (lease) |owned| owned.release();
    var total: OptStats = .{};
    const changes = try allocator.alloc(bool, module.functions.items.len + spec.max_clones);
    errdefer if (pending != null) allocator.free(changes);
    defer if (pending == null) allocator.free(changes);
    if (pending) |p| p.* = changes;
    @memset(changes, true);
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    const scratch = arena.allocator();
    const team = if (lease) |owned| owned.pool else null;
    const Work = @import("call_graph.zig").Work;
    var work: ?Work = null;
    var round: usize = 0;
    while (true) : (round += 1) {
        const funcs = module.functions.items;
        const modified = changes[0..funcs.len];
        if (pending != null) {
            // Once all calls are gone, the emitter can own the final cleanup.
            for (funcs) |*f| {
                const ops = f.insts.items(.op);
                if (std.mem.findScalar(ssa.Op, ops, .call) != null or std.mem.findScalar(ssa.Op, ops, .call_indirect) != null) break;
            } else break;
        }
        const key: ?reuse.Round = if (opts.cache) |session| .{ .session = session, .index = round } else null;
        mergeStats(&total, try runBatch(.release, allocator, module, modified, opts.jobs, team, key, .{ .layout = opts.hot_cold_layout, .borrowed = round == 0 and opts.borrowed, .lower_div = false }));
        const peval_mod = try scratch.alloc(bool, funcs.len);
        @memcpy(peval_mod, modified);
        const peval_hits = try @import("peval.zig").runModule(allocator, module, peval_mod);
        if (peval_hits != 0) {
            for (modified, peval_mod) |*m, p| m.* = m.* or p;
        }
        if (work) |*w| {
            try w.refresh(scratch, funcs, modified, round == 1);
        } else {
            work = try Work.init(scratch, changes.len);
        }
        const before = funcs.len;
        const inlined = try inlineActive(allocator, module, 155, modified, round == 0, team, &work.?);
        if (peval_hits != 0) {
            for (modified[0..peval_mod.len], peval_mod) |*m, p| m.* = m.* or p;
        }
        try Trace.capture(module, "specialize");
        // Only the first pass can introduce specialized copies. Subsequent
        // rewrites consume caller fuel, remove pads or resolve indirect edges.
        @memset(changes[before..module.functions.items.len], true);
        try @import("reach.zig").run(allocator, module, .functions);
        // It never takes back what it did, so this ends: each hit removes a load.
        const settled = try @import("settled.zig").run(module, changes);
        if (peval_hits == 0 and inlined == 0 and settled == 0 and module.functions.items.len == before) break;
    }
    try @import("tail_cycle.zig").run(allocator, scratch, module, changes);
    try Trace.capture(module, "tail-cycle");
    for (module.functions.items, 0..) |*f, i| {
        if (try cfg.distributeDispatch(allocator, f)) changes[i] = true;
    }
    try Trace.capture(module, "dispatch");
    // Charge stack space to the final caller, after all inlining, and lower
    // constant divisions/remainders now that range/periodic/peval have converged.
    var needs_div = false;
    for (module.functions.items, 0..) |*f, i| {
        sroa.promoteLocal(f, module.functions.items);
        var local = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer local.deinit();
        if (try @import("private_layout.zig").heap(allocator, f, local.allocator(), module.functions.items)) changes[i] = true;
        for (f.insts.items(.op)) |op| switch (op) {
            .udiv, .sdiv, .urem, .fdiv, .fmul, .fadd, .mul => {
                changes[i] = true;
                needs_div = true;
                break;
            },
            else => {},
        };
    }
    if (pending == null and needs_div) {
        const final_mod = changes[0..module.functions.items.len];
        mergeStats(&total, try runBatch(.release, allocator, module, final_mod, opts.jobs, team, null, .{ .layout = opts.hot_cold_layout, .borrowed = false, .lower_div = true }));
    }
    return total;
}
