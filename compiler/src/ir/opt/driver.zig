const spec = @import("specialize.zig");
const ssa = @import("../ssa.zig");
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
const inlineSmallFunctionsTracked = @import("inliner.zig").inlineSmallFunctionsTracked;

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
    var total = try optimizeFuncWithSlab(level, allocator, func, &slab, null, true);
    total.recordSlab(slab.stats);
    return total;
}

fn optimizeFuncWithSlab(comptime level: OptLevel, allocator: Allocator, func: *Function, slab: *l1.L1ScratchSlab, module: ?*const Module, layout: bool) !OptStats {
    if (level == .dev) return optimizePass(.dev, allocator, func, slab.allocator(), module, layout);
    var total: OptStats = .{};
    if (func.insts.len == 0 or func.blocks.items.len == 0) return total;
    _ = @import("autovec.zig").run(func);
    if (func.insts.len > 32768) {
        total = try optimizePass(.dev, allocator, func, slab.allocator(), module, false);
        slab.reset();
    }

    // Reuse the worker slab between phases. Only repeat GVN and DCE when
    // rewrites exposed new copies, arithmetic or dead stores.
    mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), module, layout));
    slab.reset();
    const cfg_changed = try cfg.simplifyCfgWithScratch(allocator, func, slab.allocator());
    slab.reset();
    // Seven shift/OR pairs plus a block and terminator need at least
    // 16 ops. Smaller bodies can only benefit from stack forwarding.
    const candidate = func.insts.len >= 16 or std.mem.findScalar(ssa.Op, func.insts.items(.op), .stack_alloc) != null;
    if (!candidate and !cfg_changed and func.blocks.items.len == 1 and func.predsOf(0).len == 0) return total;
    const promoted = candidate and try sroa.runSroaWithScratch(allocator, func, slab.allocator());
    slab.reset();
    if (cfg_changed or promoted) {
        mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), module, layout));
        slab.reset();
        // Forwarded loads and pruned phis can make a second branch constant.
        // Remove its dead edge before computing natural loops.
        _ = try cfg.simplifyCfgWithScratch(allocator, func, slab.allocator());
        slab.reset();
    }
    if (try licm.runLicmWithScratch(allocator, func, slab.allocator())) {
        slab.reset();
        mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), module, layout));
    }
    return total;
}

const work_pool = @import("../../fast/work_pool.zig");

// Only durable output buffers use the potentially single-threaded module allocator.
const OutputAllocator = struct {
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

    fn allocator(self: *@This()) Allocator {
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
pub const OptimizeOptions = struct {
    level: OptLevel = .release,
    jobs: u32 = 0,
    hot_cold_layout: bool = true,
};

// A null level selects read-only validation.
pub fn runBatch(
    comptime level: ?OptLevel,
    allocator: Allocator,
    module: if (level != null) *Module else *const Module,
    modified: ?[]const bool,
    jobs: u32,
    pool_opt: ?*work_pool.WorkPool,
    slabs_opt: ?*l1.L1SlabPool,
    layout: bool,
) (if (level != null) anyerror else ValidateError)!OptStats {
    const Failure = if (level != null) anyerror else ValidateError;
    const Batch = struct {
        order: []usize,
        claimed: []std.atomic.Value(bool),
        mod: @TypeOf(module),
        output: OutputAllocator,
        slabs: *l1.L1SlabPool,
        layout_enabled: bool,
        errors: []?Failure,
        stats: []OptStats,

        fn heavier(mod: *const Module, a: usize, b: usize) bool {
            return mod.functions.items[a].insts.len > mod.functions.items[b].insts.len;
        }

        fn run(self: *@This(), index: usize, worker: *work_pool.WorkerCtx) void {
            const id = worker.worker_id;
            if (self.errors[id] != null) return;
            // An optimizer permanently claims its index before replacing buffers.
            // The one lookahead reader can borrow an unclaimed index briefly.
            if (level == null) {
                l1.FrontierPrefetch.prefetchFunctionAhead(self.mod.functions.items, self.order, index);
            } else {
                const ahead = index + l1.PREFETCH_DISTANCE;
                if (ahead < self.order.len and !self.claimed[ahead].swap(true, .acquire)) {
                    l1.FrontierPrefetch.prefetchFunctionAhead(self.mod.functions.items, self.order, index);
                    self.claimed[ahead].store(false, .release);
                }
                while (self.claimed[index].swap(true, .acquire)) std.atomic.spinLoopHint();
            }
            const slab = self.slabs.slabFor(id);
            defer slab.reset();
            const f = &self.mod.functions.items[self.order[index]];
            if (level) |mode| {
                const stats = optimizeFuncWithSlab(mode, self.output.allocator(), f, slab, self.mod, self.layout_enabled) catch |err| {
                    self.errors[id] = err;
                    return;
                };
                mergeStats(&self.stats[id], stats);
            } else {
                validateFuncWithScratch(slab.allocator(), f, self.mod) catch |err| {
                    self.errors[id] = err;
                };
            }
        }
    };
    const indices = try allocator.alloc(usize, module.functions.items.len);
    defer allocator.free(indices);
    var count: usize = 0;
    for (0..indices.len) |i| {
        if (modified) |mask| if (!mask[i]) continue;
        indices[count] = i;
        count += 1;
    }
    const order = indices[0..count];
    const claimed = try allocator.alloc(std.atomic.Value(bool), if (level == null) 0 else count);
    defer allocator.free(claimed);
    @memset(claimed, .init(false));
    std.mem.sortUnstable(usize, order, module, Batch.heavier);
    const lease = if (pool_opt == null) work_pool.acquirePool(std.Io.Threaded.global_single_threaded.io(), jobs) catch |err| {
        if (level != null) return err;
        return error.OutOfMemory;
    } else null;
    defer if (lease) |owned| owned.release();
    const pool = pool_opt orelse lease.?.pool;
    var local_slabs = if (slabs_opt == null) try l1.L1SlabPool.init(std.heap.smp_allocator, std.heap.smp_allocator, pool.threadCount()) else null;
    defer if (local_slabs) |*owned| owned.deinit();
    const errors = try allocator.alloc(?Failure, pool.threadCount());
    defer allocator.free(errors);
    @memset(errors, null);
    const worker_stats = try allocator.alloc(OptStats, pool.threadCount());
    defer allocator.free(worker_stats);
    @memset(worker_stats, .{});
    var batch = Batch{
        .errors = errors,
        .stats = worker_stats,
        .order = order,
        .claimed = claimed,
        .mod = module,
        .output = .{ .child = allocator },
        .slabs = slabs_opt orelse &local_slabs.?,
        .layout_enabled = layout,
    };
    pool.parallelForLpt(order.len, &batch, Batch.run);
    var total: OptStats = .{};
    for (batch.errors, batch.stats) |failure, stats| {
        if (failure) |err| return err;
        mergeStats(&total, stats);
    }
    if (local_slabs) |*owned| total.recordSlab(owned.collectStats());
    return total;
}

pub fn optimizeModule(allocator: Allocator, module: *Module) !OptStats {
    return optimizeModuleWithOptions(allocator, module, .{ .level = .release });
}

pub fn optimizeModuleWithOptions(allocator: Allocator, module: *Module, opts: OptimizeOptions) !OptStats {
    if (opts.level == .dev) return runBatch(.dev, allocator, module, null, opts.jobs, null, null, opts.hot_cold_layout);
    const parallel = opts.jobs != 0 or module.functions.items.len >= 12;
    const lease = if (parallel) try work_pool.acquirePool(std.Io.Threaded.global_single_threaded.io(), opts.jobs) else null;
    defer if (lease) |owned| owned.release();
    const workers = if (lease) |owned| owned.pool.threadCount() else 1;
    var slab_pool = try l1.L1SlabPool.init(std.heap.smp_allocator, std.heap.smp_allocator, workers);
    defer slab_pool.deinit();
    var total: OptStats = .{};
    const changes = try allocator.alloc(bool, module.functions.items.len + spec.max_clones);
    defer allocator.free(changes);
    @memset(changes, true);
    for (0..4) |round| {
        if (round != 0) {
            const before = module.functions.items.len;
            const inlined = try inlineSmallFunctionsTracked(allocator, module, 155, changes[0..before], round == 1);
            // New bodies join the same parallel cleanup batch.
            if (inlined == 0 and module.functions.items.len == before) break;
        }
        const modified = changes[0..module.functions.items.len];
        if (lease) |owned| {
            mergeStats(&total, try runBatch(.release, allocator, module, modified, opts.jobs, owned.pool, &slab_pool, opts.hot_cold_layout));
        } else {
            for (module.functions.items, modified) |*f, changed| {
                if (!changed) continue;
                const slab = slab_pool.slabFor(0);
                defer slab.reset();
                mergeStats(&total, try optimizeFuncWithSlab(.release, allocator, f, slab, module, opts.hot_cold_layout));
            }
        }
    }
    total.recordSlab(slab_pool.collectStats());
    return total;
}
