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

const Read = struct { block: BlockId, phi: ValueId };
const Write = struct { block: BlockId, value: ValueId };
const Variable = struct { id: VarId, reads: std.ArrayList(Read) = .empty, writes: std.ArrayList(Write) = .empty };

/// Seals every block that is still open.
pub fn settle(b: *SsaBuilder) Allocator.Error!void {
    var arena: std.heap.ArenaAllocator = .init(b.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // By variable: its place in `variables`, if a block asked for it.
    const index = try a.alloc(u32, b.vars.items.len);
    @memset(index, NONE);
    var variables: std.ArrayList(Variable) = .empty;
    for (b.blocks.items, 0..) |*block, i| {
        if (!block.sealed) for (block.incomplete_phis.items) |x| {
            const slot = &index[x.var_id];
            if (slot.* == NONE) {
                slot.* = @intCast(variables.items.len);
                try variables.append(a, .{ .id = x.var_id });
            }
            try variables.items[slot.*].reads.append(a, .{ .block = @intCast(i), .phi = x.phi });
        };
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
    known: u32 = 0,
    /// The value at the end of a block that writes, else at its start once `known`.
    value: ValueId = NONE,
    /// The phi that a read made in this block.
    read: ValueId = NONE,
    has_read: u32 = 0,
};

const Solver = struct {
    b: *SsaBuilder,
    a: Allocator,
    tree: Tree,
    marks: []Mark = &.{},
    work: std.ArrayList(BlockId) = .empty,
    path: std.ArrayList(BlockId) = .empty,
    placed: std.ArrayList(Read) = .empty,

    fn variable(s: *Solver, v: *const Variable, epoch: u32) !void {
        s.work.clearRetainingCapacity();
        s.placed.clearRetainingCapacity();
        for (v.reads.items) |r| {
            const m = &s.marks[r.block];
            m.read = r.phi;
            m.has_read = epoch;
        }
        for (v.writes.items) |w| {
            const m = &s.marks[w.block];
            // A block that only reads has its own phi there.
            if (m.has_read == epoch and m.read == w.value) continue;
            m.written = epoch;
            m.value = w.value;
            try s.work.append(s.a, w.block);
        }
        while (s.work.pop()) |x| for (s.tree.frontier(x)) |y| {
            const m = &s.marks[y];
            if (m.joins == epoch) continue;
            m.joins = epoch;
            if (m.written != epoch) try s.work.append(s.a, y);
        };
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

    /// The value where `block` starts: of its own phi, else at the end of what dominates it.
    fn start(s: *Solver, block: BlockId, epoch: u32, ty: ssa.IrType) !ValueId {
        s.path.clearRetainingCapacity();
        var at = block;
        const value = while (true) {
            const m = &s.marks[at];
            if (at != block and m.written == epoch) break m.value;
            if (m.known == epoch) break if (m.written == epoch) m.read else m.value;
            const above = s.tree.idom[at];
            if (m.joins == epoch or above == NONE) {
                // Without a predecessor nothing wrote it, and the phi is empty.
                const phi = if (m.has_read == epoch) m.read else try s.b.createPhiNode(at, ty);
                try s.placed.append(s.a, .{ .block = at, .phi = phi });
                s.know(at, epoch, phi);
                break phi;
            }
            try s.path.append(s.a, at);
            at = above;
        };
        for (s.path.items) |x| s.know(x, epoch, value);
        return value;
    }

    /// `value` of a block that writes is what it has at its end, so its start is kept in `read`.
    fn know(s: *Solver, block: BlockId, epoch: u32, value: ValueId) void {
        const m = &s.marks[block];
        m.known = epoch;
        if (m.written == epoch) {
            m.read = value;
            m.has_read = epoch;
        } else m.value = value;
    }
};

/// Dominators after Cooper, Harvey and Kennedy.
const Tree = struct {
    /// None for a block that no other reaches first: the entry, and one per unreachable part.
    idom: []BlockId,
    starts: []u32,
    list: []BlockId,

    fn frontier(t: *const Tree, x: BlockId) []const BlockId {
        return t.list[t.starts[x]..t.starts[x + 1]];
    }

    fn init(a: Allocator, b: *const SsaBuilder) !Tree {
        const n = b.blocks.items.len;
        const starts = try a.alloc(u32, n + 1);
        @memset(starts, 0);
        for (b.blocks.items) |block| for (block.preds.items) |p| {
            starts[p + 1] += 1;
        };
        for (starts[1..], 0..) |*x, i| x.* += starts[i];
        const successors = try a.alloc(BlockId, starts[n]);
        const next = try a.dupe(u32, starts[0..n]);
        for (b.blocks.items, 0..) |block, i| for (block.preds.items) |p| {
            successors[next[p]] = @intCast(i);
            next[p] += 1;
        };
        @memcpy(next, starts[0..n]);

        // By block: its place in postorder. A root's idom is none, which is above all.
        const place = try a.alloc(u32, n);
        @memset(place, NONE);
        const open = try a.alloc(bool, n);
        @memset(open, false);
        const idom = try a.alloc(BlockId, n);
        @memset(idom, NONE);
        const root = try a.alloc(bool, n);
        @memset(root, false);
        var order: std.ArrayList(BlockId) = try .initCapacity(a, n);
        var stack: std.ArrayList(BlockId) = .empty;
        for ([_]bool{ true, false }) |only_sources| for (b.blocks.items, 0..) |block, i| {
            if (open[i] or only_sources and i != 0 and block.preds.items.len != 0) continue;
            root[i] = true;
            open[i] = true;
            try stack.append(a, @intCast(i));
            while (stack.getLastOrNull()) |x| {
                if (next[x] == starts[x + 1]) {
                    place[x] = @intCast(order.items.len);
                    order.appendAssumeCapacity(x);
                    _ = stack.pop();
                    continue;
                }
                const y = successors[next[x]];
                next[x] += 1;
                if (!open[y]) {
                    open[y] = true;
                    try stack.append(a, y);
                }
            }
        };
        // A block that two roots reach has no dominator, so it is one of the roots.
        var changed = true;
        while (changed) {
            changed = false;
            var i = order.items.len;
            while (i != 0) {
                i -= 1;
                const x = order.items[i];
                if (root[x]) continue;
                var new: BlockId = NONE;
                for (b.blocks.items[x].preds.items) |p| {
                    if (!root[p] and idom[p] == NONE) continue;
                    new = if (new == NONE) p else meet(idom, place, new, p) orelse {
                        root[x] = true;
                        break;
                    };
                }
                if (root[x]) new = NONE;
                if (idom[x] != new or root[x]) {
                    idom[x] = new;
                    changed = true;
                }
            }
        }

        const counts = try a.alloc(u32, n + 1);
        @memset(counts, 0);
        var out: []BlockId = &.{};
        const seen = try a.alloc(BlockId, n);
        for ([_]bool{ false, true }) |fill| {
            @memset(seen, NONE);
            for (b.blocks.items, 0..) |block, i| {
                if (block.preds.items.len < 2 and idom[i] != NONE) continue;
                for (block.preds.items) |p| {
                    var x = p;
                    while (x != idom[i] and x != NONE and seen[x] != i) : (x = idom[x]) {
                        seen[x] = @intCast(i);
                        if (fill) {
                            out[next[x]] = @intCast(i);
                            next[x] += 1;
                        } else counts[x + 1] += 1;
                    }
                }
            }
            if (!fill) {
                for (counts[1..], 0..) |*x, i| x.* += counts[i];
                @memcpy(next, counts[0..n]);
                out = try a.alloc(BlockId, counts[n]);
            }
        }
        return .{ .idom = idom, .starts = counts, .list = out };
    }

    fn meet(idom: []const BlockId, place: []const u32, left: BlockId, right: BlockId) ?BlockId {
        var x = left;
        var y = right;
        while (x != y) {
            if (place[x] < place[y]) x = idom[x] else y = idom[y];
            if (x == NONE or y == NONE) return null;
        }
        return x;
    }
};

test "ir.ssa a float that is read before a later block writes it is a float, and an undeclared one is refused" {
    const t = std.testing;
    for ([_]bool{ true, false }) |declared| {
        var b: SsaBuilder = try .init(t.allocator, "f", &.{}, .f64);
        defer b.deinit();
        for (0..3) |_| _ = try b.createBlock();
        if (declared) try b.declareVar(0, .f64);
        b.switchToBlock(0);
        try b.jump(2);
        b.switchToBlock(1);
        const read = try b.readVar(0, 1);
        try t.expectEqual(@as(ssa.IrType, if (declared) .f64 else .u64), b.insts.items(.ty)[read]);
        try b.ret(read);
        b.switchToBlock(2);
        const wrote = b.writeVar(0, 2, try b.constTyped(.f64, 7));
        try if (declared) wrote else t.expectError(error.VariableChangesType, wrote);
    }
}

test "ir.ssa a variable keeps its class of register and its width" {
    const t = std.testing;
    const types = [_]ssa.IrType{ .u8, .u16, .u32, .u64, .ptr, .f32, .f64, .u8x8, .u8x16, .u32x4, .f32x4, .f64x2, .quad_lo, .quad_hi, .pair64, .pair_ff };
    for (types) |first| for (types) |second| {
        var b: SsaBuilder = try .init(t.allocator, "f", &.{ first, second }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.writeVar(0, 0, try b.param(0));
        const wrote = b.writeVar(0, 0, try b.param(1));
        const words = (first == .u64 or first == .ptr) and (second == .u64 or second == .ptr);
        try if (first == second or words) wrote else t.expectError(error.VariableChangesType, wrote);
    };
}

test "ir.ssa reads through random graphs see the last write, and memory grows with the reads" {
    const t = std.testing;
    var prng = std.Random.DefaultPrng.init(17);
    const r = prng.random();
    const Step = struct { read: bool, id: VarId, value: u64 };
    for (0..300) |_| {
        var arena: std.heap.ArenaAllocator = .init(t.allocator);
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
            var list: std.ArrayList(Step) = .empty;
            // Nothing reads a variable that has no value yet.
            if (i == 0) for (0..4) |id| try list.append(a, .{ .read = false, .id = @intCast(id), .value = @as(u64, 3) * r.int(u32) + 1 });
            for (0..r.uintLessThan(usize, 6)) |_| try list.append(a, .{ .read = r.boolean(), .id = r.uintLessThan(u32, 4), .value = r.int(u32) });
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
                var phis: std.ArrayList([2]u64) = .empty;
                for (block.inst_start..block.inst_end) |i| if (ops[i] == .phi) {
                    const x = f.insts.get(i);
                    for (f.phi_incomings.items[x.lhs..][0..x.rhs]) |in| if (in.block == from) try phis.append(a, .{ i, values[in.value] });
                };
                for (phis.items) |p| values[@intCast(p[0])] = p[1];
                var sums: std.ArrayList(u64) = .empty;
                for (block.inst_start..block.inst_end) |i| {
                    const x = f.insts.get(i);
                    if (x.op == .const_u64) values[i] = x.constVal();
                    if (x.op != .add) continue;
                    values[i] = values[x.lhs] +% values[x.rhs];
                    try sums.append(a, values[i]);
                }
                var seen: usize = 0;
                for (steps[at]) |s| if (s.read) {
                    try t.expectEqual(vars[s.id] +% s.value, sums.items[seen]);
                    seen += 1;
                } else {
                    vars[s.id] = if (s.value % 3 == 0) vars[(s.id + 1) % 4] else s.value;
                };
                if (at == 0) for (&vars, 0..) |*v, id| {
                    v.* = id;
                };
                try t.expectEqual(seen, sums.items.len);
                from = at;
                at = next[at][@intFromBool(r.boolean())];
            }
        }
    }
    // Every value of a long chain of blocks is read at its end. A map from variable and block has n * n entries.
    var sizes: [3]usize = undefined;
    for (&sizes, 1..) |*size, k| {
        var arena: std.heap.ArenaAllocator = .init(t.allocator);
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
