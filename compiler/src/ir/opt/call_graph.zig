//! Persistent inlining summaries. Only cleanup can expose new callees after
//! a rewrite, so refresh the edges of those bodies before scheduling callers.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const l1 = @import("../../l1_frontier.zig");
const A = std.mem.Allocator;

pub const Graph = struct {
    call: u32 = ssa.NONE,
    pair_words: u8 = 0,
    returns: u8 = 0,
};
pub const growth_limit = 4096;
const State = enum { fresh, visiting, done };

pub const Work = struct {
    active: []bool,
    remaining: []u16,
    program_remaining: ?usize = null,
    leaves: l1.DenseBitset,
    graphs: []?Graph,
    targets: []std.ArrayList(u32),

    /// All storage, including the cached edges, lives in the round driver's arena.
    pub fn init(a: A, capacity: usize) !Work {
        const active = try a.alloc(bool, capacity);
        @memset(active, true);
        const remaining = try a.alloc(u16, capacity);
        // Preserve the old aggregate import ceiling even if cleanup repeatedly shrinks a caller.
        @memset(remaining, 3 * growth_limit);
        const targets = try a.alloc(std.ArrayList(u32), capacity);
        @memset(targets, .empty);
        return .{
            .active = active,
            .remaining = remaining,
            .leaves = try l1.DenseBitset.init(a, capacity),
            .graphs = try a.alloc(?Graph, capacity),
            .targets = targets,
        };
    }

    pub fn refresh(w: *Work, a: A, funcs: []const ssa.Function, changed: []const bool, first: bool) !void {
        for (funcs, changed, 0..) |*f, dirty, i| {
            const targets = &w.targets[i];
            if (first or dirty) {
                targets.clearRetainingCapacity();
                var edges = @import("remap.zig").Edges{ .ops = f.insts.items(.op) };
                while (edges.next(false)) |site| {
                    const id = f.insts.items(.aux)[site];
                    if (id < funcs.len) try targets.append(a, id);
                }
            }
            w.active[i] = dirty;
            if (dirty) continue;
            for (targets.items) |id| {
                if (!changed[id]) continue;
                w.active[i] = true;
                break;
            }
        }
    }
};

/// Every eligible non-leaf has at most one direct edge. A visiting successor
/// closes an SCC. Keep its bodies callable, without expanding a cycle on each
/// sweep. An acyclic prefix can still inline up to that boundary.
pub fn stopCycles(a: A, graphs: []?Graph) !void {
    const state = try a.alloc(State, graphs.len);
    defer a.free(state);
    @memset(state, .fresh);
    for (0..graphs.len) |start| {
        if (state[start] != .fresh or graphs[start] == null) continue;
        var id: usize = start;
        while (id < graphs.len and state[id] == .fresh) {
            const graph = graphs[id] orelse break;
            state[id] = .visiting;
            id = graph.call;
        }
        while (id < graphs.len and state[id] == .visiting) {
            const next = graphs[id].?.call;
            graphs[id] = null;
            state[id] = .done;
            id = next;
        }
        id = start;
        while (id < graphs.len and state[id] == .visiting) {
            state[id] = .done;
            id = graphs[id].?.call;
        }
    }
}
