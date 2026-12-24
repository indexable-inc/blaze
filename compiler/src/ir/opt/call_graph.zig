//! Persistent inlining summaries. Only cleanup can expose new callees after
//! a rewrite, so refresh the edges of those bodies before scheduling callers.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const A = std.mem.Allocator;

pub const max_calls = 16;

/// Why a call stays a call.
pub const Refusal = enum {
    /// Its body is not here.
    external,
    /// The source says so.
    never,
    /// It can reach itself.
    recursion,
    /// More than any call may bring in.
    size,
    /// It calls too many different functions.
    calls,
    /// It calls what only the running program knows.
    indirect,
    /// It gives out the address of a local that would live on in the caller.
    stack,
    /// It does not come back.
    diverges,
    /// Its own calls would need the landing pad of this one, or it has landing pads.
    unwinds,
    /// It asks the kernel, or reads its arguments by address.
    system,
    /// The call does not pass what the body takes.
    signature,
    cold,
    /// Samples say that it hardly runs.
    rare,
    /// Too long for what is saved.
    cost,
    /// The caller, or the program, has grown enough.
    budget,
};

/// What the inliner knows of a body with branches or calls.
pub const Graph = struct {
    /// Nothing else is set then, except the calls of a recursive one.
    refused: ?Refusal = null,
    calls: [max_calls]u32 = @splat(ssa.NONE),
    call_count: u8 = 0,
    pair_words: u8 = 0,
    returns: u8 = 0,

    pub fn hasCall(self: Graph, id: u32) bool {
        for (self.calls[0..self.call_count]) |c| if (c == id) return true;
        return false;
    }

    pub fn addCall(self: *Graph, id: u32) bool {
        if (self.hasCall(id)) return true;
        if (self.call_count == max_calls) return false;
        self.calls[self.call_count] = id;
        self.call_count += 1;
        return true;
    }
};
const choices = @import("choices.zig");
const State = enum { fresh, visiting, done };

pub const Work = struct {
    active: []bool,
    remaining: []u16,
    program_remaining: ?usize = null,
    leaves: Bitset,
    graphs: []Graph,
    targets: []std.ArrayList(u32),

    /// All storage, including the cached edges, lives in the round driver's arena.
    pub fn init(a: A, capacity: usize) !Work {
        const active = try a.alloc(bool, capacity);
        @memset(active, true);
        const remaining = try a.alloc(u16, capacity);
        // Preserve the old aggregate import ceiling even if cleanup repeatedly shrinks a caller.
        @memset(remaining, 3 * choices.limits.caller);
        const targets = try a.alloc(std.ArrayList(u32), capacity);
        @memset(targets, .empty);
        return .{
            .active = active,
            .remaining = remaining,
            .leaves = try Bitset.init(a, capacity),
            .graphs = try a.alloc(Graph, capacity),
            .targets = targets,
        };
    }

    pub fn refresh(w: *Work, a: A, funcs: []const ssa.Function, changed: []const bool, first: bool) !void {
        for (funcs, changed, 0..) |*f, dirty, i| {
            const targets = &w.targets[i];
            if (first or dirty) {
                targets.clearRetainingCapacity();
                var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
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

/// An eligible non-leaf can carry up to `max_calls` direct edges. Any edge
/// reaching a visiting ancestor closes a cycle; keep every body on that cycle
/// callable without expanding it on each sweep, while acyclic prefixes still inline.
pub fn stopCycles(a: A, graphs: []Graph) !void {
    const state = try a.alloc(State, graphs.len);
    defer a.free(state);
    @memset(state, .fresh);
    const Frame = struct { id: usize, next: u8 = 0 };
    const stack = try a.alloc(Frame, graphs.len);
    defer a.free(stack);
    for (0..graphs.len) |start| {
        if (state[start] != .fresh or graphs[start].refused != null) continue;
        state[start] = .visiting;
        stack[0] = .{ .id = start };
        var depth: usize = 1;
        while (depth != 0) {
            const top = &stack[depth - 1];
            const g = graphs[top.id];
            if (g.refused != null or top.next >= g.call_count) {
                state[top.id] = .done;
                depth -= 1;
                continue;
            }
            const next = g.calls[top.next];
            top.next += 1;
            if (next >= graphs.len or graphs[next].refused != null) continue;
            switch (state[next]) {
                .done => {},
                .fresh => {
                    state[next] = .visiting;
                    stack[depth] = .{ .id = next };
                    depth += 1;
                },
                .visiting => {
                    // Unwind every active frame in the cycle back through `next`.
                    while (depth != 0) {
                        depth -= 1;
                        const member = stack[depth].id;
                        graphs[member].refused = .recursion;
                        state[member] = .done;
                        if (member == next) break;
                    }
                },
            }
        }
    }
}

test "stopCycles breaks multi-edge cycles while preserving acyclic prefixes and diamonds" {
    const t = std.testing;
    // 0 -> {1, 2}, 1 -> {3}, 2 -> {3} (diamond), 3 -> {4}, 4 -> {3} (cycle)
    var g0 = Graph{};
    try t.expect(g0.addCall(1) and g0.addCall(2));
    var g1 = Graph{};
    try t.expect(g1.addCall(3));
    var g2 = Graph{};
    try t.expect(g2.addCall(3));
    var g3 = Graph{};
    try t.expect(g3.addCall(4));
    var g4 = Graph{};
    try t.expect(g4.addCall(3));
    var graphs = [_]Graph{ g0, g1, g2, g3, g4 };
    try stopCycles(t.allocator, &graphs);
    try t.expectEqual(null, graphs[0].refused);
    try t.expectEqual(null, graphs[1].refused);
    try t.expectEqual(null, graphs[2].refused);
    try t.expectEqual(.recursion, graphs[3].refused);
    try t.expectEqual(.recursion, graphs[4].refused);
}
