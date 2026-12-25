//! Resolves what blocks read before their predecessors were known, with the whole graph at hand: phis at the iterated
//! dominance frontier of the writes, and only where a read asks for one. Walking back block by block takes a map
//! entry for each variable at each block between a write and its read.
const std = @import("std");
const ssa = @import("mod.zig");
const graph = @import("graph.zig");
const Allocator = std.mem.Allocator;
const SsaBuilder = ssa.SsaBuilder;
const BlockId = ssa.BlockId;
const ValueId = ssa.ValueId;
const VarId = ssa.VarId;
const NONE = ssa.NONE;
const ArrayList = std.ArrayList;
const heap = std.heap;

const Read = struct { block: BlockId, phi: ValueId };
const Write = struct { block: BlockId, value: ValueId };
const Variable = struct { id: VarId, reads: ArrayList(Read) = .empty, writes: ArrayList(Write) = .empty };

/// Seals every block that is still open.
pub fn settle(b: *SsaBuilder) Allocator.Error!void {
    var arena: heap.ArenaAllocator = .init(b.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // By variable: its place in `variables`, if a block asked for it.
    const index = try a.alloc(u32, b.vars.items.len);
    @memset(index, NONE);
    var variables: ArrayList(Variable) = .empty;
    for (b.blocks.items, 0..) |*block, i| {
        if (!block.sealed) {
            for (block.incomplete_phis.items) |x| {
                const slot = &index[x.var_id];
                if (slot.* == NONE) {
                    slot.* = @intCast(variables.items.len);
                    try variables.append(a, .{ .id = x.var_id });
                }
                try variables.items[slot.*].reads.append(a, .{ .block = @intCast(i), .phi = x.phi });
            }
        }
        block.sealed = true;
        block.incomplete_phis.clearAndFree(b.allocator);
    }
    if (variables.items.len == 0) return;
    for (variables.items) |*v| {
        const latest = b.vars.items[v.id];
        try v.writes.append(a, .{ .block = latest.block, .value = latest.value });
    }
    var older = b.older.iterator();
    while (older.next()) |x| {
        const i = index[x.key_ptr.var_id];
        if (i == NONE or b.vars.items[x.key_ptr.var_id].block == x.key_ptr.block) continue;
        try variables.items[i].writes.append(a, .{ .block = x.key_ptr.block, .value = x.value_ptr.* });
    }
    // Nobody reads a variable by name any more.
    b.older.clearAndFree(b.allocator);
    var s: Solver = .{ .b = b, .a = a, .tree = try .init(a, b) };
    const n = b.blocks.items.len;
    s.marks = try a.alloc(Mark, n);
    @memset(s.marks, .{});
    for (variables.items, 1..) |*v, epoch| try s.variable(v, @intCast(epoch));
}

/// What one variable knows about a block. A field counts only with the variable's number beside it.
const Mark = struct {
    written: u32 = 0,
    joins: u32 = 0,
    placed: u32 = 0,
    has_phi: u32 = 0,
    /// The value at the end of a block that writes.
    value: ValueId = NONE,
    /// At the start of the block: made by a read there, or placed.
    phi: ValueId = NONE,
};

/// From this place in the order of the tree on, up to the next: the nearest block above that writes or joins.
const Reach = struct { from: u32, block: BlockId };

const Solver = struct {
    b: *SsaBuilder,
    a: Allocator,
    tree: Tree,
    marks: []Mark = &.{},
    work: ArrayList(BlockId) = .empty,
    /// The blocks that write the variable or join its values.
    sources: ArrayList(BlockId) = .empty,
    open: ArrayList(BlockId) = .empty,
    reach: ArrayList(Reach) = .empty,
    placed: ArrayList(Read) = .empty,

    fn variable(s: *Solver, v: *const Variable, epoch: u32) !void {
        s.work.clearRetainingCapacity();
        s.placed.clearRetainingCapacity();
        s.sources.clearRetainingCapacity();
        for (v.reads.items) |r| {
            const m = &s.marks[r.block];
            m.phi = r.phi;
            m.has_phi = epoch;
        }
        for (v.writes.items) |w| {
            const m = &s.marks[w.block];
            // A block that only reads has its own phi there.
            if (m.has_phi == epoch and m.phi == w.value) continue;
            m.written = epoch;
            m.value = w.value;
            try s.work.append(s.a, w.block);
            try s.sources.append(s.a, w.block);
        }
        while (s.work.pop()) |x| {
            for (s.tree.frontier(x)) |y| {
                const m = &s.marks[y];
                if (m.joins == epoch) continue;
                m.joins = epoch;
                if (m.written == epoch) continue;
                try s.work.append(s.a, y);
                try s.sources.append(s.a, y);
            }
        }
        try s.spread();
        const ty = try s.b.typeOf(v.id);
        for (v.reads.items) |r| {
            const value = try s.start(r.block, epoch, ty);
            if (value != r.phi) try graph.forward(s.b, r.phi, value);
        }
        // Each asks for the values at the ends of its predecessors, which can place more.
        var i: usize = 0;
        while (i < s.placed.items.len) : (i += 1) {
            const at = s.placed.items[i];
            const preds = s.b.blocks.items[at.block].preds.items;
            const from = s.b.inputs.items.len;
            try s.b.inputs.resize(s.b.allocator, from + preds.len);
            for (preds, from..) |pred, k| s.b.inputs.items[k] = .{ .block = pred, .value = try s.end(pred, epoch, ty) };
            try graph.publish(s.b, at.phi, from, preds.len);
        }
        for (s.placed.items) |at| _ = try graph.tryRemoveTrivialPhi(s.b, at.phi);
    }

    fn end(s: *Solver, block: BlockId, epoch: u32, ty: ssa.IrType) !ValueId {
        return if (s.marks[block].written == epoch) s.marks[block].value else s.start(block, epoch, ty);
    }

    /// The value where `block` starts: of its own phi, else of the nearest source above. Found by place and not by a
    /// walk up, which costs the length of the function for each variable written at its start.
    fn start(s: *Solver, block: BlockId, epoch: u32, ty: ssa.IrType) !ValueId {
        var at = block;
        const above = s.tree.idom[block];
        if (s.marks[block].joins != epoch and above != NONE) {
            at = s.nearest(above);
            if (at == NONE) {
                // Nothing wrote it on the way, and the phi has no input but itself.
                at = s.tree.root[block];
            } else if (s.marks[at].written == epoch) return s.marks[at].value;
        }
        const m = &s.marks[at];
        if (m.placed != epoch) {
            if (m.has_phi != epoch) m.phi = try s.b.createPhiNode(at, ty);
            m.has_phi = epoch;
            m.placed = epoch;
            try s.placed.append(s.a, .{ .block = at, .phi = m.phi });
        }
        return m.phi;
    }

    /// Fills `reach` from `sources`.
    fn spread(s: *Solver) !void {
        const tree = &s.tree;
        s.reach.clearRetainingCapacity();
        s.open.clearRetainingCapacity();
        std.mem.sortUnstable(BlockId, s.sources.items, tree, struct {
            fn before(t: *const Tree, x: BlockId, y: BlockId) bool {
                return t.place[x] < t.place[y];
            }
        }.before);
        for (s.sources.items) |x| {
            try s.close(tree.place[x]);
            try s.open.append(s.a, x);
            try s.reach.append(s.a, .{ .from = tree.place[x], .block = x });
        }
        try s.close(std.math.maxInt(u32));
    }

    /// Ends what lies before `place`.
    fn close(s: *Solver, place: u32) !void {
        while (s.open.getLastOrNull()) |x| {
            const end_of = s.tree.place[x] + s.tree.size[x];
            if (end_of > place) return;
            _ = s.open.pop();
            try s.reach.append(s.a, .{ .from = end_of, .block = s.open.getLastOrNull() orelse NONE });
        }
    }

    /// The source nearest to `block` on the way up, itself included.
    fn nearest(s: *const Solver, block: BlockId) BlockId {
        const after = std.sort.upperBound(Reach, s.reach.items, s.tree.place[block], struct {
            fn order(place: u32, x: Reach) std.math.Order {
                return std.math.order(place, x.from);
            }
        }.order);
        return if (after == 0) NONE else s.reach.items[after - 1].block;
    }
};

/// Which block all ways to another go through, and where such ways join.
const Tree = struct {
    /// None for a block that no other is on every way to: the entry, the start of an unreachable part, and what two of
    /// these reach.
    idom: []BlockId,
    /// What a block dominates has the `size` places from its own on.
    place: []u32,
    size: []u32,
    /// The last block on the way up.
    root: []BlockId,
    starts: []u32,
    list: []BlockId,

    fn frontier(t: *const Tree, x: BlockId) []const BlockId {
        return t.list[t.starts[x]..t.starts[x + 1]];
    }

    fn init(a: Allocator, b: *const SsaBuilder) !Tree {
        const n = b.blocks.items.len;
        const found = try dominators(a, b);
        const idom = found.idom;
        const next = try a.alloc(u32, n);
        const place = try a.alloc(u32, n);
        const size = try a.alloc(u32, n);
        const root = try a.alloc(BlockId, n);
        @memset(size, 1);
        var i = n;
        while (i != 0) {
            i -= 1;
            const x = found.order[i];
            if (idom[x] != NONE) size[idom[x]] += size[x];
        }
        var free: u32 = 0;
        for (found.order) |x| {
            const from = if (idom[x] == NONE) &free else &next[idom[x]];
            place[x] = from.*;
            from.* += size[x];
            next[x] = place[x] + 1;
            root[x] = if (idom[x] == NONE) x else root[idom[x]];
        }

        const counts = try a.alloc(u32, n + 1);
        @memset(counts, 0);
        var out: []BlockId = &.{};
        const seen = try a.alloc(BlockId, n);
        for ([_]bool{ false, true }) |fill| {
            @memset(seen, NONE);
            for (b.blocks.items, 0..) |block, y| {
                if (block.preds.items.len < 2 and idom[y] != NONE) continue;
                for (block.preds.items) |p| {
                    var x = p;
                    while (x != idom[y] and x != NONE and seen[x] != y) : (x = idom[x]) {
                        seen[x] = @intCast(y);
                        if (fill) {
                            out[next[x]] = @intCast(y);
                            next[x] += 1;
                        } else counts[x + 1] += 1;
                    }
                }
            }
            if (!fill) {
                for (counts[1..], 0..) |*x, k| x.* += counts[k];
                @memcpy(next, counts[0..n]);
                out = try a.alloc(BlockId, counts[n]);
            }
        }
        return .{ .idom = idom, .place = place, .size = size, .root = root, .starts = counts, .list = out };
    }
};

/// `order` has a block after the one that dominates it.
const Dominators = struct { idom: []BlockId, order: []const BlockId };

/// After Lengauer and Tarjan, with paths that get shorter: each edge costs the logarithm of the blocks at most. Walking
/// up from two blocks until they meet costs the length of the function for each early return.
fn dominators(a: Allocator, b: *const SsaBuilder) !Dominators {
    const blocks = b.blocks.items;
    const n = blocks.len;
    const starts = try a.alloc(u32, n + 1);
    @memset(starts, 0);
    for (blocks) |block| {
        for (block.preds.items) |p| {
            starts[p + 1] += 1;
        }
    }
    for (starts[1..], 0..) |*x, i| x.* += starts[i];
    const successors = try a.alloc(BlockId, starts[n]);
    const next = try a.dupe(u32, starts[0..n]);
    for (blocks, 0..) |block, i| {
        for (block.preds.items) |p| {
            successors[next[p]] = @intCast(i);
            next[p] += 1;
        }
    }
    @memcpy(next, starts[0..n]);

    // From here on blocks have their numbers in the order of a walk. Number 0 is above the entry and all other roots.
    const number = try a.alloc(u32, n);
    @memset(number, 0);
    const order = try a.alloc(BlockId, n + 1);
    const parent = try a.alloc(u32, n + 1);
    var count: u32 = 0;
    var stack: ArrayList(BlockId) = .empty;
    for ([_]bool{ true, false }) |only_sources| {
        for (blocks, 0..) |block, i| {
            if (number[i] != 0 or only_sources and i != 0 and block.preds.items.len != 0) continue;
            count += 1;
            number[i] = count;
            order[count] = @intCast(i);
            parent[count] = 0;
            try stack.append(a, @intCast(i));
            while (stack.getLastOrNull()) |x| {
                if (next[x] == starts[x + 1]) {
                    _ = stack.pop();
                    continue;
                }
                const y = successors[next[x]];
                next[x] += 1;
                if (number[y] != 0) continue;
                count += 1;
                number[y] = count;
                order[count] = y;
                parent[count] = number[x];
                try stack.append(a, y);
            }
        }
    }
    std.debug.assert(count == n);

    var forest: Forest = .{
        .a = a,
        .above = try a.alloc(u32, n + 1),
        .least = try a.alloc(u32, n + 1),
        .semi = try a.alloc(u32, n + 1),
    };
    @memset(forest.above, NONE);
    for (forest.least, forest.semi, 0..) |*least, *semi, i| {
        least.* = @intCast(i);
        semi.* = @intCast(i);
    }
    const semi = forest.semi;
    const dom = try a.alloc(u32, n + 1);
    // Those that wait for the block they have as `semi`: a list through `after`.
    const first = try a.alloc(u32, n + 1);
    @memset(first, 0);
    const after = try a.alloc(u32, n + 1);
    var w = count;
    while (w != 0) : (w -= 1) {
        if (parent[w] == 0) semi[w] = 0;
        for (blocks[order[w]].preds.items) |p| semi[w] = @min(semi[w], semi[try forest.lowest(number[p])]);
        after[w] = first[semi[w]];
        first[semi[w]] = w;
        forest.above[w] = parent[w];
        var v = first[parent[w]];
        first[parent[w]] = 0;
        while (v != 0) : (v = after[v]) {
            const u = try forest.lowest(v);
            dom[v] = if (semi[u] < semi[v]) u else parent[w];
        }
    }
    const idom = try a.alloc(BlockId, n);
    for (1..n + 1) |i| {
        if (dom[i] != semi[i]) dom[i] = dom[dom[i]];
        idom[order[i]] = if (dom[i] == 0) NONE else order[dom[i]];
    }
    return .{ .idom = idom, .order = order[1..] };
}

const Forest = struct {
    a: Allocator,
    above: []u32,
    /// The number with the lowest `semi` on the way up that `above` leaves out.
    least: []u32,
    semi: []u32,
    path: ArrayList(u32) = .empty,

    /// The number with the lowest `semi` from `v` up to the root of its tree, without that root.
    fn lowest(f: *Forest, v: u32) !u32 {
        if (f.above[v] == NONE) return v;
        var x = v;
        while (f.above[f.above[x]] != NONE) : (x = f.above[x]) try f.path.append(f.a, x);
        while (f.path.pop()) |y| {
            const up = f.above[y];
            if (f.semi[f.least[up]] < f.semi[f.least[y]]) f.least[y] = f.least[up];
            f.above[y] = f.above[up];
        }
        return f.least[v];
    }
};

test "ir.ssa reads through random graphs see the last write, and memory grows with the reads" {
    const t = std.testing;
    var prng = std.Random.DefaultPrng.init(17);
    const r = prng.random();
    const Step = struct { read: bool, id: VarId, value: u64 };
    for (0..300) |_| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const n = r.intRangeAtMost(u32, 2, 14);
        var b: SsaBuilder = try .init(a, "f", &.{}, .u64);
        for (0..n) |_| _ = try b.createBlock();
        const next = try a.alloc([2]BlockId, n);
        const steps = try a.alloc([]const Step, n);
        for (0..n) |i| {
            const block: BlockId = @intCast(i);
            b.switchToBlock(block);
            var list: ArrayList(Step) = .empty;
            // Nothing reads a variable that has no value yet.
            if (i == 0) {
                for (0..4) |id| {
                    try list.append(a, .{ .read = false, .id = @intCast(id), .value = @as(u64, 3) * r.int(u32) + 1 });
                }
            }
            for (0..r.uintLessThan(usize, 6)) |_| {
                try list.append(a, .{ .read = r.boolean(), .id = r.uintLessThan(u32, 4), .value = r.int(u32) });
            }
            for (list.items) |s| if (s.read) {
                _ = try b.add(try b.readVar(s.id, block), try b.constU64(s.value));
            } else if (s.value % 3 == 0) {
                // A copy of another variable.
                try b.writeVar(s.id, block, try b.readVar((s.id + 1) % 4, block));
            } else try b.writeVar(s.id, block, try b.constU64(s.value));
            if (i == 0) for (0..4) |id| try b.writeVar(@intCast(id), block, try b.constU64(id));
            steps[i] = list.items;
            next[i] = .{ r.intRangeLessThan(u32, 1, n), r.intRangeLessThan(u32, 1, n) };
            try b.branch(try b.constU64(1), next[i][0], next[i][1]);
        }
        const f = try b.finish();
        const ops = f.insts.items(.op);
        const values = try a.alloc(u64, ops.len);
        @memset(values, 0);
        for (0..8) |_| {
            var vars: [4]u64 = undefined;
            var at: BlockId = 0;
            var from: BlockId = NONE;
            for (0..24) |_| {
                const block = f.blocks.items[at];
                var phis: ArrayList([2]u64) = .empty;
                for (block.inst_start..block.inst_end) |i| {
                    if (ops[i] == .phi) {
                        const x = f.insts.get(i);
                        for (f.phi_incomings.items[x.lhs..][0..x.rhs]) |in| {
                            if (in.block == from) try phis.append(a, .{ i, values[in.value] });
                        }
                    }
                }
                for (phis.items) |p| values[@intCast(p[0])] = p[1];
                var sums: ArrayList(u64) = .empty;
                for (block.inst_start..block.inst_end) |i| {
                    const x = f.insts.get(i);
                    if (x.op == .const_u64) values[i] = x.constVal();
                    if (x.op != .add) continue;
                    values[i] = values[x.lhs] +% values[x.rhs];
                    try sums.append(a, values[i]);
                }
                var seen: usize = 0;
                for (steps[at]) |s| {
                    if (s.read) {
                        try t.expectEqual(vars[s.id] +% s.value, sums.items[seen]);
                        seen += 1;
                    } else {
                        vars[s.id] = if (s.value % 3 == 0) vars[(s.id + 1) % 4] else s.value;
                    }
                }
                if (at == 0) {
                    for (&vars, 0..) |*v, id| {
                        v.* = id;
                    }
                }
                try t.expectEqual(seen, sums.items.len);
                from = at;
                at = next[at][@intFromBool(r.boolean())];
            }
        }
    }
    // Every value of a long chain of blocks is read at its end. A map from variable and block has n * n entries.
    var sizes: [3]usize = undefined;
    for (&sizes, 1..) |*size, k| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const n: u32 = @intCast(1000 * k);
        var b: SsaBuilder = try .init(arena.allocator(), "f", &.{}, .u64);
        for (0..n) |_| _ = try b.createBlock();
        for (0..n) |i| {
            b.switchToBlock(@intCast(i));
            try b.writeVar(@intCast(i), @intCast(i), try b.constU64(i));
            if (i + 1 < n) try b.jump(@intCast(i + 1));
        }
        var sum = try b.constU64(0);
        for (0..n) |i| sum = try b.add(sum, try b.readVar(@intCast(i), n - 1));
        try b.ret(sum);
        const f = try b.finish();
        try t.expectEqual(0, f.phi_incomings.items.len);
        size.* = arena.queryCapacity();
    }
    try t.expect(sizes[2] < 5 * sizes[0]);
}

test "ir.ssa a chain of blocks twice as long costs twice as much" {
    // As a function whose every step can return early or panic: all leave to the same few blocks.
    const t = std.testing;
    const Meter = @import("../../fast/meter.zig").Meter;
    var cost: [3]u64 = undefined;
    for (&cost, [_]u32{ 4000, 8000, 16000 }) |*c, n| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        var b: SsaBuilder = try .init(arena.allocator(), "f", &.{}, .u64);
        const start = try b.createBlock();
        const exit = try b.createBlock();
        const pad = try b.createBlock();
        b.switchToBlock(start);
        const meter: Meter = .start(.thread);
        try b.writeVar(0, start, try b.constU64(1));
        // Written at the start and read in one step, as the flag that says whether to drop something.
        for (1..n + 1) |i| try b.writeVar(@intCast(n + i), start, try b.constU64(i));
        for (1..n + 1) |i| {
            const at = b.current_block;
            const id: VarId = @intCast(i);
            const early = try b.createBlock();
            const more = try b.createBlock();
            const next = try b.createBlock();
            // Written here, read after the next join.
            try b.writeVar(id, at, try b.constU64(i));
            try b.branch(try b.readVar(0, at), early, more);
            b.switchToBlock(early);
            try b.writeVar(0, early, try b.constU64(i));
            try b.jump(exit);
            b.switchToBlock(more);
            try b.branch(try b.constU64(i), pad, next);
            b.switchToBlock(next);
            _ = try b.add(try b.readVar(id, next), try b.readVar(n + id, next));
        }
        try b.jump(exit);
        b.switchToBlock(exit);
        try b.ret(try b.readVar(0, exit));
        b.switchToBlock(pad);
        try b.ret(try b.readVar(0, pad));
        const f = try b.finish();
        c.* = meter.spent();
        try t.expectEqual(n + 1, f.phi_incomings.items.len);
    }
    if (cost[0] == 0) return;
    errdefer std.debug.print("instructions for 4000, 8000 and 16000 steps: {any}\n", .{cost});
    // 2 when the cost is linear, 4 when each step walks all before it. Growing lists move the first by a tenth.
    try t.expect(cost[2] - cost[1] <= 3 * (cost[1] - cost[0]));
}

test "ir.ssa a dominator is on every way from a root" {
    const t = std.testing;
    var prng = std.Random.DefaultPrng.init(5);
    const r = prng.random();
    for (0..500) |_| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const n = r.intRangeAtMost(u32, 1, 12);
        var b: SsaBuilder = try .init(a, "f", &.{}, .u64);
        for (0..n) |_| _ = try b.createBlock();
        // Few edges leave blocks that nothing reaches.
        for (0..n) |i| {
            b.switchToBlock(@intCast(i));
            switch (r.uintLessThan(u8, 3)) {
                0 => try b.ret(null),
                1 => try b.jump(r.uintLessThan(u32, n)),
                else => try b.branch(try b.constU64(1), r.uintLessThan(u32, n), r.uintLessThan(u32, n)),
            }
        }
        const idom = (try dominators(a, &b)).idom;
        // The roots, found as `dominators` does: the entry, what has no predecessor, then what none of them reaches.
        var root: [12]bool = @splat(false);
        for ([_]bool{ true, false }) |only_sources| {
            for (0..n) |i| {
                if (reaches(&b, &root, NONE)[i]) continue;
                if (!only_sources or i == 0 or b.blocks.items[i].preds.items.len == 0) root[i] = true;
            }
        }
        for (0..n) |i| {
            // All blocks that every way to `i` goes through, by leaving each out.
            var want: u16 = 0;
            for (0..n) |x| {
                if (x != i and !reaches(&b, &root, @intCast(x))[i]) {
                    want |= @as(u16, 1) << @intCast(x);
                }
            }
            var got: u16 = 0;
            var x = idom[i];
            while (x != NONE) : (x = idom[x]) got |= @as(u16, 1) << @intCast(x);
            try t.expectEqual(want, got);
        }
    }
}

/// What the roots reach without going through `left_out`.
fn reaches(b: *const SsaBuilder, root: *const [12]bool, left_out: BlockId) [12]bool {
    var seen: [12]bool = root.*;
    if (left_out != NONE) seen[left_out] = false;
    var changed = true;
    while (changed) {
        changed = false;
        for (b.blocks.items, 0..) |block, i| {
            if (!seen[i] and i != left_out) {
                for (block.preds.items) |p| {
                    if (seen[p]) {
                        seen[i] = true;
                        changed = true;
                    }
                }
            }
        }
    }
    return seen;
}
