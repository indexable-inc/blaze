//! Loops written with the instructions of the CPU that will run them. Module passes keep code that every target can
//! emit, so what is here runs after them.
const std = @import("std");
const Allocator = std.mem.Allocator;
const heap = std.heap;
const ssa = @import("../ssa/mod.zig");
const Function = ssa.Function;
const rotate = @import("rotate.zig");
const sets = @import("sets.zig");
const pipeline = @import("pipeline.zig");
const runs = @import("../passes.zig").runs;

/// For one function that is about to be emitted. `f` may belong to someone else. None if it stays as it is.
pub fn lower(a: Allocator, f: *const Function) !?Function {
    var made: ?Function = null;
    errdefer if (made) |*g| g.deinit(a);
    if (runs(.sets) and sets.candidate(if (made) |*g| g else f)) {
        if (made == null) made = try f.clone(a);
        _ = try sets.run(a, &made.?, a);
    }
    const f_now = if (made) |*g| g else f;
    const bounds = runs(.sets) and sets.bounded(f_now);
    if (!bounds and (!runs(.rotation) or !rotate.candidate(f_now.*))) return made;
    if (made == null) made = try f.clone(a);
    const g = &made.?;
    // The top asks once now, so its phis are copies. Each would be a move of its own in front of the loop.
    if (runs(.rotation) and try rotate.run(a, g, a)) try pipeline.unname(g, a);
    if (bounds) _ = try sets.ranges(a, g, a);
    return made;
}

fn vectorsOf(f: *const Function) usize {
    const ops = f.insts.items(.op);
    return std.mem.countScalar(ssa.Op, ops, .vector) + std.mem.countScalar(ssa.Op, ops, .store128);
}

/// Attempts loop auto-vectorization on one function; returns null if no new vectors were emitted.
pub fn mapFunc(a: Allocator, scratch: Allocator, f: *const Function) !?Function {
    if (!mayMap(f)) return null;
    var candidate = try f.clone(scratch);
    _ = try pipeline.optimizeFuncFor(scratch, &candidate, true);
    if (vectorsOf(&candidate) <= vectorsOf(f)) return null;
    _ = try pipeline.optimizeFuncDev(scratch, &candidate);
    return try candidate.clone(a);
}

/// Vectors for the loops that map one array to another, for builds that skip the other passes. Columns may belong
/// to someone else, and only a function that got a map is replaced.
pub fn mapModule(a: Allocator, temp: Allocator, module: *ssa.Module, vectors: bool) !void {
    if (!vectors) return;
    try mapModuleFiltered(a, temp, module, false);
}

/// Maps only reachable candidates that cannot be deferred behind `RefSites` in codegen.
pub fn mapModuleNonDeferrable(a: Allocator, temp: Allocator, module: *ssa.Module) !void {
    try mapModuleFiltered(a, temp, module, true);
}

fn mapModuleFiltered(a: Allocator, temp: Allocator, module: *ssa.Module, only_non_deferrable: bool) !void {
    const n_fns = module.functions.items.len;
    if (n_fns == 0) return;
    var work_arena = heap.ArenaAllocator.init(temp);
    defer work_arena.deinit();
    const wa = work_arena.allocator();
    const order = try wa.alloc(usize, n_fns);
    var count: usize = 0;
    for (module.functions.items, 0..) |*f, id| {
        if (f.absent() or !mayMap(f)) continue;
        if (only_non_deferrable and canDeferMap(f)) continue;
        order[count] = id;
        count += 1;
    }
    if (count == 0) return;
    const lease = try ssa.jobs.lease(count, 0);
    defer if (lease) |owned| owned.release();
    const workers = if (lease) |owned| owned.pool else null;
    const Batch = struct {
        module: *ssa.Module,
        output: ssa.jobs.Output,
        failed: ssa.jobs.First(anyerror),

        fn work(self: *@This(), id: usize, lane: usize, core: *ssa.jobs.Scratch) void {
            if (self.failed.skips(id)) return;
            const out_a = self.output.lane(lane);
            const f = &self.module.functions.items[id];
            if (mapFunc(out_a, core.allocator(), f) catch |err| {
                self.failed.put(lane, id, err);
                return;
            }) |mapped| f.* = mapped;
        }
    };
    var batch: Batch = .{
        .module = module,
        .output = .{ .child = a },
        .failed = try .init(wa, workers),
    };
    try ssa.jobs.each(workers, module, order[0..count], &batch, Batch.work);
    try batch.failed.check();
}

/// A small function that writes in a loop, as these builds should not pay for more.
pub fn mayMap(f: *const Function) bool {
    const edges = f.phi_incomings.items.len;
    if (f.blocks.items.len < 4 or edges < 2 or edges > 14 or f.insts.len > 24 * edges + 48) return false;
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(ssa.Op, ops, .stack_alloc) != null) return false;
    for (ops) |op| if (op.isStore()) return true;
    return false;
}

/// Whether `mapFunc` can run lazily after `native-1` lookup behind `RefSites` provenance tracking.
/// With at most one instruction of each module-reference kind, tagging ref sites cannot alter GVN,
/// block merging, or cross-root `memory_ssa.offsetFrom` deltas.
pub fn canDeferMap(f: *const Function) bool {
    var seen: [6]u8 = @splat(0);
    for (f.insts.items(.op)) |op| {
        const idx: usize = switch (op) {
            .call => 0,
            .fn_ptr => 1,
            .str_ptr => 2,
            .global_addr => 3,
            .extern_addr => 4,
            .thread_addr => 5,
            else => continue,
        };
        if (seen[idx] != 0) return false;
        seen[idx] = 1;
    }
    return true;
}
