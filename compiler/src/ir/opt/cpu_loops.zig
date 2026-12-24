//! Loops written with the instructions of the CPU that will run them. Module passes keep code that every target can
//! emit, so what is here runs after them.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ssa/mod.zig");
const Function = ssa.Function;
const autovec = @import("autovec.zig");
const byte_search = @import("byte_search.zig");
const rotate = @import("rotate.zig");
const sets = @import("sets.zig");
const pipeline = @import("pipeline.zig");
const runs = @import("../passes.zig").runs;

pub const Lowered = struct {
    /// None if the function stays as it is.
    function: ?Function = null,
    /// It reads past the end of an array, but never into the next page.
    page_safe: bool = false,
};

/// For one function that is about to be emitted. `f` may belong to someone else.
pub fn lower(a: Allocator, f: *const Function) !Lowered {
    var made: Lowered = .{ .function = if (runs(.reductions)) try @import("reductions.zig").lower(a, f) else null };
    errdefer if (made.function) |*g| g.deinit(a);
    if (runs(.byte_search) and autovec.searchCandidate(if (made.function) |*g| g else f)) {
        if (made.function == null) made.function = try f.clone(a);
        made.page_safe = autovec.runPageSafe(&made.function.?);
    }
    if (runs(.sets) and sets.candidate(if (made.function) |*g| g else f)) {
        if (made.function == null) made.function = try f.clone(a);
        _ = try sets.run(a, &made.function.?, a);
    }
    const f_now = if (made.function) |*g| g else f;
    const search = runs(.byte_search) and byte_search.candidate(f_now);
    const bounds = runs(.sets) and sets.bounded(f_now);
    if (!search and !bounds and (!runs(.rotation) or !rotate.candidate(f_now.*))) return made;
    if (made.function == null) made.function = try f.clone(a);
    const g = &made.function.?;
    // The top asks once now, so its phis are copies. Each would be a move of its own in front of the loop.
    if (runs(.rotation) and try rotate.run(a, g, a)) try pipeline.unname(g, a);
    if (search) _ = try byte_search.run(a, g, a);
    // The search reads a set of bytes from its bounds, so they stay as they are written until here.
    if (bounds) _ = try sets.ranges(a, g, a);
    return made;
}

fn vectorsOf(f: *const Function) usize {
    const ops = f.insts.items(.op);
    return std.mem.countScalar(ssa.Op, ops, .vector) + std.mem.countScalar(ssa.Op, ops, .store128);
}

/// Vectors for the loops that map one array to another, for builds that skip the other passes. Columns may belong
/// to someone else, and only a function that got a map is replaced.
pub fn mapModule(a: Allocator, temp: Allocator, module: *ssa.Module, vectors: bool) !void {
    var arena = std.heap.ArenaAllocator.init(temp);
    defer arena.deinit();
    for (module.functions.items) |*f| {
        const counted = f.blocks.items.len == 4 and f.phi_incomings.items.len == 2 and std.mem.findScalar(ssa.Op, f.insts.items(.op), .store8) != null;
        if (!counted and !autovec.mayMapElements(f)) continue;
        defer _ = arena.reset(.retain_capacity);
        const scratch = arena.allocator();
        var candidate = try f.clone(scratch);
        _ = try pipeline.optimizeFuncFor(scratch, &candidate, vectors);
        // With the checks of the index gone, the optimizer has already made the map, and none is left to find.
        const mapped = vectorsOf(&candidate) > vectorsOf(f);
        if (!try autovec.elementMap(scratch, &candidate) and !mapped) continue;
        _ = try pipeline.optimizeFuncDev(scratch, &candidate);
        f.* = try candidate.clone(a);
    }
}
