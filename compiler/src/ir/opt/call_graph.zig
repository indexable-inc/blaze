//! Persistent inlining summaries. Only cleanup can expose new callees after
//! a rewrite, so refresh the edges of those bodies before scheduling callers.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;

pub const max_calls = 16;

/// Why a call stays a call.
pub const Refusal = enum {
    /// Its body is not here.
    external,
    /// The source says so.
    never,
    /// It can reach itself.
    recursion,
    /// A tail call, which gives its own frame to the callee.
    tail,
    /// More than any call may bring in.
    size,
    /// It calls too many different functions.
    calls,
    /// Its stack allocation cannot move into the caller without escaping or inflating a recursive frame.
    stack,
    /// It does not come back.
    diverges,
    /// It cannot panic, so the landing pad of this call goes first.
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

pub const Edge = packed struct(u32) {
    target: u30,
    kind: Kind,

    pub const Kind = enum(u2) { call, tail_call, fn_ptr };
};

pub const Work = struct {
    a: A,
    active: []bool,
    remaining: []u16,
    program_remaining: ?usize = null,
    leaves: Bitset,
    graphs: []Graph,
    edges: []ArrayList(Edge),
    edges_ready: []bool,

    /// All storage, including the cached edges, lives in the round driver's arena.
    pub fn init(a: A, capacity: usize) !Work {
        const active = try a.alloc(bool, capacity);
        @memset(active, true);
        const remaining = try a.alloc(u16, capacity);
        // Preserve the old aggregate import ceiling even if cleanup repeatedly shrinks a caller.
        @memset(remaining, 3 * choices.limits.caller);
        const edges = try a.alloc(ArrayList(Edge), capacity);
        @memset(edges, .empty);
        const edges_ready = try a.alloc(bool, capacity);
        @memset(edges_ready, false);
        return .{
            .a = a,
            .active = active,
            .remaining = remaining,
            .leaves = try Bitset.init(a, capacity),
            .graphs = try a.alloc(Graph, capacity),
            .edges = edges,
            .edges_ready = edges_ready,
        };
    }

    pub fn syncEdgesRestricted(
        w: *Work,
        funcs: []const ssa.Function,
        dirty: ?[]const bool,
        restrict: ?[]const bool,
    ) !void {
        assert(funcs.len <= std.math.maxInt(u30));
        assert(funcs.len <= w.edges.len);
        for (funcs, 0..) |*f, i| {
            if (restrict) |r| if (i >= r.len or !r[i]) continue;
            if (w.edges_ready[i] and (dirty == null or i >= dirty.?.len or !dirty.?[i])) continue;
            const list = &w.edges[i];
            list.clearRetainingCapacity();
            const ops = f.insts.items(.op);
            const auxs = f.insts.items(.aux);
            var iter = ssa.remap.Edges{ .ops = ops };
            while (iter.next(true)) |site| {
                const id = auxs[site];
                if (id >= funcs.len) continue;
                const kind: Edge.Kind = if (ops[site] == .fn_ptr)
                    .fn_ptr
                else if (f.tailCall(site))
                    .tail_call
                else
                    .call;
                try list.append(w.a, .{ .target = @intCast(id), .kind = kind });
            }
            w.edges_ready[i] = true;
        }
    }

    pub fn syncEdges(w: *Work, funcs: []const ssa.Function, dirty: ?[]const bool) !void {
        return w.syncEdgesRestricted(funcs, dirty, null);
    }

    pub fn refreshRestricted(
        w: *Work,
        funcs: []const ssa.Function,
        changed: []const bool,
        restrict: ?[]const bool,
    ) !void {
        try w.syncEdgesRestricted(funcs, changed, restrict);
        for (0..funcs.len) |i| {
            if (restrict) |r| {
                if (i >= r.len or !r[i]) {
                    w.active[i] = false;
                    continue;
                }
            }
            const dirty = changed[i];
            w.active[i] = dirty;
            if (dirty) continue;
            for (w.edges[i].items) |edge| {
                if (edge.kind == .fn_ptr) continue;
                if (!changed[edge.target]) continue;
                w.active[i] = true;
                break;
            }
        }
    }

    pub fn refresh(w: *Work, _: A, funcs: []const ssa.Function, changed: []const bool) !void {
        return w.refreshRestricted(funcs, changed, null);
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

/// Cached-edge variant of `findRecursive`, reading pre-extracted `Work.edges` instead of rescanning instructions.
pub fn findRecursiveEdges(a: A, edge_lists: []const ArrayList(Edge), n: usize) !Bitset {
    return findRecursiveImpl(a, n, .{ .edges = edge_lists }, null);
}

/// Restricted cached-edge variant of `findRecursive` scanning only nodes marked in `restrict`.
pub fn findRecursiveEdgesRestricted(
    a: A,
    edge_lists: []const ArrayList(Edge),
    n: usize,
    restrict: ?[]const bool,
) !Bitset {
    return findRecursiveImpl(a, n, .{ .edges = edge_lists }, restrict);
}

/// Returns a bitset of functions participating in a direct call cycle with at least one
/// non-tail call (growing the stack per cycle iteration). Iterative Tarjan SCC, O(V + E).
pub fn findRecursive(a: A, funcs: []const ssa.Function) !Bitset {
    return findRecursiveImpl(a, funcs.len, .{ .funcs = funcs }, null);
}

const RecursiveSource = union(enum) {
    edges: []const ArrayList(Edge),
    funcs: []const ssa.Function,
};

fn findRecursiveImpl(a: A, n: usize, source: RecursiveSource, restrict: ?[]const bool) !Bitset {
    var recursive = try Bitset.init(a, n);
    errdefer recursive.deinit(a);
    if (n == 0) return recursive;

    const unvisited = ssa.NONE;
    const index = try a.alloc(u32, n);
    defer a.free(index);
    @memset(index, unvisited);
    const low = try a.alloc(u32, n);
    defer a.free(low);
    const comp = try a.alloc(u32, n);
    defer a.free(comp);
    @memset(comp, unvisited);
    var on_stack = try Bitset.init(a, n);
    defer on_stack.deinit(a);

    const tarjan = try a.alloc(u32, n);
    defer a.free(tarjan);
    var tarjan_len: usize = 0;

    const Frame = struct { id: u32, pos: usize = 0, child: u32 = ssa.NONE };
    const stack = try a.alloc(Frame, n);
    defer a.free(stack);

    var next_index: u32 = 0;
    var next_comp: u32 = 0;
    for (0..n) |start| {
        if (restrict) |r| if (start >= r.len or !r[start]) continue;
        if (index[start] != unvisited) continue;
        index[start] = next_index;
        low[start] = next_index;
        next_index += 1;
        tarjan[tarjan_len] = @intCast(start);
        tarjan_len += 1;
        on_stack.set(start);
        stack[0] = .{ .id = @intCast(start) };
        var depth: usize = 1;
        while (depth != 0) {
            const top = &stack[depth - 1];
            const u = top.id;
            if (top.child != ssa.NONE) {
                low[u] = @min(low[u], low[top.child]);
                top.child = ssa.NONE;
            }
            const next_edge: ?struct { target: u32, is_tail: bool } = switch (source) {
                .edges => |edge_lists| blk: {
                    const list = edge_lists[u].items;
                    while (top.pos < list.len and list[top.pos].kind == .fn_ptr) top.pos += 1;
                    if (top.pos >= list.len) break :blk null;
                    const edge = list[top.pos];
                    top.pos += 1;
                    break :blk .{ .target = edge.target, .is_tail = edge.kind == .tail_call };
                },
                .funcs => |funcs| blk: {
                    var iter = ssa.remap.Edges{ .ops = funcs[u].insts.items(.op), .cursor = top.pos };
                    const site = iter.next(false) orelse {
                        top.pos = iter.cursor;
                        break :blk null;
                    };
                    top.pos = iter.cursor;
                    break :blk .{ .target = funcs[u].insts.items(.aux)[site], .is_tail = funcs[u].tailCall(site) };
                },
            };
            if (next_edge) |edge| {
                const target = edge.target;
                if (target >= n) continue;
                if (restrict) |r| if (target >= r.len or !r[target]) continue;
                if (target == u) {
                    if (!edge.is_tail) recursive.set(u);
                    continue;
                }
                if (index[target] == unvisited) {
                    top.child = target;
                    index[target] = next_index;
                    low[target] = next_index;
                    next_index += 1;
                    tarjan[tarjan_len] = target;
                    tarjan_len += 1;
                    on_stack.set(target);
                    stack[depth] = .{ .id = target };
                    depth += 1;
                } else if (on_stack.get(target)) {
                    low[u] = @min(low[u], index[target]);
                }
            } else {
                if (low[u] == index[u]) {
                    const scc_id = next_comp;
                    next_comp += 1;
                    const scc_end = tarjan_len;
                    while (tarjan_len != 0) {
                        tarjan_len -= 1;
                        const w = tarjan[tarjan_len];
                        on_stack.clear(w);
                        comp[w] = scc_id;
                        if (w == u) break;
                    }
                    const members = tarjan[tarjan_len..scc_end];
                    if (members.len > 1) {
                        var grows_stack = false;
                        outer: for (members) |m| switch (source) {
                            .edges => |edge_lists| for (edge_lists[m].items) |edge| {
                                if (edge.kind == .call and edge.target < n and comp[edge.target] == scc_id) {
                                    grows_stack = true;
                                    break :outer;
                                }
                            },
                            .funcs => |funcs| {
                                var e = ssa.remap.Edges{ .ops = funcs[m].insts.items(.op) };
                                while (e.next(false)) |site| {
                                    const target = funcs[m].insts.items(.aux)[site];
                                    if (target < n and comp[target] == scc_id and !funcs[m].tailCall(site)) {
                                        grows_stack = true;
                                        break :outer;
                                    }
                                }
                            },
                        };
                        if (grows_stack) {
                            for (members) |m| recursive.set(m);
                        }
                    }
                }
                depth -= 1;
            }
        }
    }
    assert(tarjan_len == 0);
    if (restrict == null) assert(next_index == n);
    return recursive;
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

test "findRecursive detects self, 3-node, and mixed tail cycles while ignoring pure tail cycles and CFG loops" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};

    // 0: self-recursive (non-tail)
    var f0 = try ssa.SsaBuilder.init(a, "self_rec", &.{.u64}, .u64);
    f0.switchToBlock(try f0.createBlock());
    try f0.ret(try f0.add(try f0.call(0, .u64, &.{try f0.param(0)}), try f0.constU64(1)));
    _ = try m.addFunction(a, try f0.finish());

    // 1: pure tail self-recursive (frame reused -> not stack-growing recursive)
    var f1 = try ssa.SsaBuilder.init(a, "self_tail", &.{.u64}, .u64);
    f1.switchToBlock(try f1.createBlock());
    try f1.tailRet(try f1.call(1, .u64, &.{try f1.param(0)}));
    _ = try m.addFunction(a, try f1.finish());

    // 2 -> 3 -> 4 -> 2: 3-node mutual cycle (4 -> 2 is tail, 2 -> 3 and 3 -> 4 are normal -> grows stack)
    var f2 = try ssa.SsaBuilder.init(a, "cyc_a", &.{.u64}, .u64);
    f2.switchToBlock(try f2.createBlock());
    try f2.ret(try f2.call(3, .u64, &.{try f2.param(0)}));
    var f2_fn = try f2.finish();
    f2_fn.attrs.inlining = .never;
    _ = try m.addFunction(a, f2_fn);

    var f3 = try ssa.SsaBuilder.init(a, "cyc_b", &.{.u64}, .u64);
    f3.switchToBlock(try f3.createBlock());
    try f3.ret(try f3.call(4, .u64, &.{try f3.param(0)}));
    _ = try m.addFunction(a, try f3.finish());

    var f4 = try ssa.SsaBuilder.init(a, "cyc_c", &.{.u64}, .u64);
    f4.switchToBlock(try f4.createBlock());
    try f4.tailRet(try f4.call(2, .u64, &.{try f4.param(0)}));
    _ = try m.addFunction(a, try f4.finish());

    // 5 <-> 6: pure tail mutual cycle (frame reused -> not stack-growing recursive)
    var f5 = try ssa.SsaBuilder.init(a, "tail_a", &.{.u64}, .u64);
    f5.switchToBlock(try f5.createBlock());
    try f5.tailRet(try f5.call(6, .u64, &.{try f5.param(0)}));
    _ = try m.addFunction(a, try f5.finish());

    var f6 = try ssa.SsaBuilder.init(a, "tail_b", &.{.u64}, .u64);
    f6.switchToBlock(try f6.createBlock());
    try f6.tailRet(try f6.call(5, .u64, &.{try f6.param(0)}));
    _ = try m.addFunction(a, try f6.finish());

    // 7: non-recursive function with an entry-block CFG loop
    var f7 = try ssa.SsaBuilder.init(a, "cfg_loop", &.{.u64}, .u64);
    const e7 = try f7.createBlock();
    const x7 = try f7.createBlock();
    f7.switchToBlock(e7);
    const p7 = try f7.param(0);
    try f7.branch(try f7.cmp(.cmp_eq, p7, try f7.constU64(0)), x7, e7);
    f7.switchToBlock(x7);
    try f7.ret(p7);
    _ = try m.addFunction(a, try f7.finish());

    var rec = try findRecursive(t.allocator, m.functions.items);
    defer rec.deinit(t.allocator);
    var work = try Work.init(a, m.functions.items.len);
    try work.syncEdges(m.functions.items, null);
    var rec_edges = try findRecursiveEdges(t.allocator, work.edges, m.functions.items.len);
    defer rec_edges.deinit(t.allocator);
    for (0..m.functions.items.len) |idx| try t.expectEqual(rec.get(idx), rec_edges.get(idx));
    try t.expect(rec.get(0));
    try t.expect(!rec.get(1));
    try t.expect(rec.get(2));
    try t.expect(rec.get(3));
    try t.expect(rec.get(4));
    try t.expect(!rec.get(5));
    try t.expect(!rec.get(6));
    try t.expect(!rec.get(7));
}
