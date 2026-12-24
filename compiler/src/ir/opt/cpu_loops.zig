//! Loops written with the instructions of the CPU that will run them. Module passes keep code that every target can
//! emit, so what is here runs after them.
const std = @import("std");
const Allocator = std.mem.Allocator;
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

/// Vectors for the loops that map one array to another, for builds that skip the other passes. Columns may belong
/// to someone else, and only a function that got a map is replaced.
pub fn mapModule(a: Allocator, temp: Allocator, module: *ssa.Module, vectors: bool) !void {
    if (!vectors) return;
    var arena = std.heap.ArenaAllocator.init(temp);
    defer arena.deinit();
    for (module.functions.items) |*f| {
        if (!mayMap(f)) continue;
        defer _ = arena.reset(.retain_capacity);
        const scratch = arena.allocator();
        var candidate = try f.clone(scratch);
        _ = try pipeline.optimizeFuncFor(scratch, &candidate, true);
        if (vectorsOf(&candidate) <= vectorsOf(f)) continue;
        _ = try pipeline.optimizeFuncDev(scratch, &candidate);
        f.* = try candidate.clone(a);
    }
}

/// A small function that writes in a loop, as these builds should not pay for more.
fn mayMap(f: *const Function) bool {
    const edges = f.phi_incomings.items.len;
    if (f.blocks.items.len < 4 or edges < 2 or edges > 14 or f.insts.len > 24 * edges + 48) return false;
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(ssa.Op, ops, .stack_alloc) != null) return false;
    for (ops) |op| if (op.isStore()) return true;
    return false;
}
