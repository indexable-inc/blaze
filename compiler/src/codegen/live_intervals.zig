const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Op = ssa.Op;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const Bits = @Vector(2, u64);
const Row = struct {
    use: Bits = @splat(0),
    def: Bits = @splat(0),
    live_in: Bits = @splat(0),
    live_out: Bits = @splat(0),
};

fn bit(index: usize) Bits {
    return @bitCast(@as(u128, 1) << @intCast(index));
}

// Forward edges prove block order is topological. For shuffled layouts
// peel sinks using predecessor lists. Only a cyclic residue needs CHK.
fn acyclic(func: *const Function, work: []BlockId, remaining: []u32) bool {
    for (0..work.len) |b| {
        for (func.predsOf(@intCast(b))) |p| {
            if (p == b) return false;
            if (p > b) break;
        } else continue;
        break;
    } else return true;

    @memset(remaining, 0);
    for (0..work.len) |b| {
        for (func.predsOf(@intCast(b))) |p| remaining[p] += 1;
    }
    var len: usize = 0;
    for (remaining, 0..) |count, b| {
        if (count != 0) continue;
        work[len] = @intCast(b);
        len += 1;
    }
    var cursor: usize = 0;
    while (cursor < len) : (cursor += 1) {
        for (func.predsOf(work[cursor])) |p| {
            remaining[p] -= 1;
            if (remaining[p] == 0) {
                work[len] = p;
                len += 1;
            }
        }
    }
    return len == work.len;
}

// Count natural loops, not backedges. Latches that share a header seed a
// single reverse walk. Dominance excludes backward edges in shuffled DAGs.
pub fn loopDepths(scratch: Allocator, func: *const Function, work: []BlockId, depth: []u32) !void {
    const dag = acyclic(func, work, depth);
    @memset(depth, 0);
    if (dag) return;
    var dom = try @import("../ir/opt/dom.zig").computeDominators(scratch, func);
    defer dom.deinit(scratch);
    var seen = try @import("../l1_frontier.zig").DenseBitset.init(scratch, depth.len);
    defer seen.deinit(scratch);
    for (dom.rpo_order) |header| {
        var len: usize = 0;
        for (func.predsOf(header)) |tail| {
            if (!dom.dominates(header, tail)) continue;
            if (len == 0) {
                work[0] = header;
                seen.set(header);
                len = 1;
            }
            if (seen.testAndSet(tail)) continue;
            work[len] = tail;
            len += 1;
        }
        // Skip the header so we never walk into the preheader.
        var cursor: usize = 1;
        while (cursor < len) : (cursor += 1) {
            for (func.predsOf(work[cursor])) |pred| {
                if (dom.rpo_num[pred] == NONE or seen.testAndSet(pred)) continue;
                work[len] = pred;
                len += 1;
            }
        }
        for (work[0..len]) |b| {
            depth[b] += 1;
            seen.clear(b);
        }
    }
}

pub fn useCost(depth: u32) u32 {
    const costs = [_]u32{ 1, 10, 100, 1000, 10000 };
    return costs[@min(depth, costs.len - 1)];
}

// Seed the stack in ascending order so forward layouts converge in one
// reverse traversal. Monotone inputs let us accumulate outputs by OR.
fn propagate(func: *const Function, rows: []Row, work: []BlockId, queued: []bool, ids: []const ValueId, starts: []u32, ends: []u32) bool {
    for (work, 0..) |*b, i| b.* = @intCast(i);
    @memset(queued, true);
    var len = rows.len;
    while (len != 0) {
        len -= 1;
        const b = work[len];
        queued[b] = false;
        const row = &rows[b];
        const input = row.use | (row.live_out & ~row.def);
        if (@reduce(.And, input == row.live_in)) continue;
        row.live_in = input;
        for (func.predsOf(b)) |p| {
            rows[p].live_out |= input;
            if (!queued[p]) {
                work[len] = p;
                len += 1;
                queued[p] = true;
            }
        }
    }
    var unordered = false;
    for (func.blocks.items, rows) |blk, row| {
        var input: u128 = @bitCast(row.live_in);
        while (input != 0) : (input &= input - 1) {
            const i = @ctz(input);
            const v = if (ids.len == 0) i else ids[i];
            starts[v] = @min(starts[v], blk.inst_start);
            unordered = unordered or starts[v] < v;
        }
        var output: u128 = @bitCast(row.live_out);
        while (output != 0) : (output &= output - 1) {
            const i = @ctz(output);
            const v = if (ids.len == 0) i else ids[i];
            ends[v] = @max(ends[v], blk.inst_end - 1);
        }
    }
    return unordered;
}

const Hint = struct { phi: ValueId = NONE, depth: u32 = 0 };
pub const Intervals = struct {
    iv_start: []u32,
    iv_end: []u32,
    killed: []u16,
    use_count: []u32,
    use_weight: []u32,
    single_user: []u32,
    loop_depth: []const u32,
    hints: []const Hint,
    alloc_order: ?[]const u32,
};

/// Instructions other than ordinary calls that require call-clobber tracking.
pub fn slowClobber(op: Op) bool {
    return op == .vector or op == .syscall or op == .memchr or op == .atomic_cas or op == .atomic_rmw_add or op == .atomic_rmw_sub or op == .atomic_rmw_xchg or op == .atomic_rmw_and or op == .atomic_rmw_or or op == .atomic_rmw_xor;
}

pub fn analyze(scratch: Allocator, func: *const Function, native: bool, callee_clobbers: ?[]const u32, comptime callMask: fn (*const Function, usize, usize, ?[]const u32) u16) !Intervals {
    const n_insts = func.insts.len;
    const n_blocks = func.blocks.items.len;
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    const iv_start = try scratch.alloc(u32, n_insts);
    const iv_end = try scratch.alloc(u32, n_insts);
    const killed = try scratch.alloc(u16, n_insts);
    const use_count = try scratch.alloc(u32, n_insts);
    const use_weight = try scratch.alloc(u32, n_insts);
    const loop_depth = try scratch.alloc(u32, n_blocks);
    @memset(use_count, 0);
    @memset(use_weight, 0);

    const single_user = try scratch.alloc(u32, if (native) n_insts else 0);
    @memset(single_user, NONE);
    const hints = try scratch.alloc(Hint, single_user.len);
    @memset(hints, .{});

    var local_work: [128]BlockId = undefined;
    const work = if (n_blocks <= local_work.len) local_work[0..n_blocks] else try scratch.alloc(BlockId, n_blocks);
    if (native) try loopDepths(scratch, func, work, loop_depth) else @memset(loop_depth, 0);

    @memset(iv_start, NONE);
    @memset(iv_end, 0);
    @memset(killed, 0);

    var call_positions: std.ArrayListUnmanaged(u32) = .empty;

    var any_out_of_order = false;
    const entry_has_preds = func.predsOf(0).len != 0;
    // ValueIds index instructions. Compact only when non-value
    // instructions would otherwise push a small function over 128.
    const multi = n_blocks > 1 or entry_has_preds;
    var local_heads: [128]u32 = undefined;
    const heads = if (!multi) local_heads[0..0] else if (n_insts <= 128) local_heads[0..n_insts] else try scratch.alloc(u32, n_insts);
    var ids: [128]ValueId = undefined;
    var count: usize = 0;
    const use_matrix = multi and fits: {
        if (n_insts <= 128) break :fits true;
        for (ops, 0..) |op, v| {
            if (!op.producesValue()) continue;
            if (count == ids.len) break :fits false;
            ids[count] = @intCast(v);
            heads[v] = @intCast(count);
            count += 1;
        }
        break :fits true;
    };
    var local_rows: [128]Row = undefined;
    const rows = if (!use_matrix) local_rows[0..0] else if (n_blocks <= 128) local_rows[0..n_blocks] else try scratch.alloc(Row, n_blocks);
    @memset(rows, .{});
    const CrossUse = struct { block: BlockId, next: u32 };
    const Uses = struct {
        alloc: Allocator,
        function: *const Function,
        ops: []const Op,
        entry_has_preds: bool,
        heads: []u32,
        rows: []Row,

        list: std.ArrayListUnmanaged(CrossUse) = .empty,
        counts: []u32,
        users: []u32,
        weights: []u32,
        depths: []const u32,
        starts: []u32,
        ends: []u32,
        unordered: *bool,

        fn record(self: *@This(), block: usize, v: ValueId, pos: u32) !void {
            if (v >= self.ends.len) return;
            const blk = self.function.blocks.items[block];
            if (self.heads.len != 0 and (v < blk.inst_start or v >= blk.inst_end or (self.entry_has_preds and self.ops[v] == .param))) {
                if (self.rows.len != 0) {
                    self.rows[block].use |= bit(if (self.ops.len <= 128) v else self.heads[v]);
                } else {
                    try self.list.append(self.alloc, .{ .block = @intCast(block), .next = self.heads[v] });
                    self.heads[v] = @intCast(self.list.items.len - 1);
                }
            }
            if (self.users.len != 0) self.users[v] = pos;
            self.counts[v] +|= 1;
            self.weights[v] +|= useCost(self.depths[block]);
            self.ends[v] = @max(self.ends[v], pos);
            if (pos < v) self.unordered.* = true;
            self.starts[v] = @min(self.starts[v], pos);
        }
    };
    var uses = Uses{
        .alloc = scratch,
        .function = func,
        .ops = ops,
        .entry_has_preds = entry_has_preds,
        .heads = heads,
        .rows = rows,
        .counts = use_count,
        .users = single_user,
        .weights = use_weight,
        .depths = loop_depth,
        .starts = iv_start,
        .ends = iv_end,
        .unordered = &any_out_of_order,
    };
    if (!use_matrix) @memset(heads, NONE);

    for (func.blocks.items, 0..) |blk, b_idx| {
        var i: u32 = blk.inst_start;
        while (i < blk.inst_end) : (i += 1) {
            const op = ops[i];
            // Parameters originate in the prologue, outside every loop.
            if (use_matrix and op != .param and op.producesValue())
                rows[b_idx].def |= bit(if (n_insts <= 128) i else heads[i]);
            if (op.producesValue() and op != .stack_alloc) {
                if (iv_start[i] == NONE or i < iv_start[i]) {
                    iv_start[i] = i;
                } else if (iv_start[i] < i) {
                    any_out_of_order = true;
                }
                if (i > iv_end[i]) iv_end[i] = i;
            }

            if (op == .call or op == .call_indirect or op == .thread_addr or slowClobber(op)) try call_positions.append(scratch, i);
            const operands = op.operands();
            switch (operands) {
                .none => if (op == .phi) {
                    // Phi incoming values are read at the end of their predecessor block.
                    for (func.phiArgsOf(i)) |inc| {
                        const pred_end = func.blocks.items[inc.block].inst_end - 1;
                        try uses.record(inc.block, inc.value, pred_end);
                        if (inc.value < hints.len) {
                            single_user[inc.value] = i;
                            const hint = &hints[inc.value];
                            if (hint.phi == NONE or loop_depth[inc.block] > hint.depth)
                                hint.* = .{ .phi = i, .depth = loop_depth[inc.block] };
                        }
                    }
                },

                .lhs => try uses.record(b_idx, lhss[i], i),
                .pair, .triple => {
                    try uses.record(b_idx, lhss[i], i);
                    try uses.record(b_idx, rhss[i], i);
                    if (operands == .triple) try uses.record(b_idx, auxs[i], i);
                },
                .arguments, .indirect => {
                    if (op == .call_indirect) try uses.record(b_idx, auxs[i], i);
                    for (func.callArgsOf(i)) |arg| try uses.record(b_idx, arg, i);
                },
            }
        }
    }

    if (use_matrix) {
        const queued = try scratch.alloc(bool, n_blocks);
        if (propagate(func, rows, work, queued, ids[0..count], iv_start, iv_end)) any_out_of_order = true;
    }
    // Transpose live-in sets: propagate one SSA value at a time, stopping
    // at its unique definition. Phi inputs were seeded at predecessor exits.
    // Reuse the block bitset, clearing only reached blocks between values.
    if (uses.list.items.len != 0) {
        const live_in = try @import("../l1_frontier.zig").DenseBitset.init(scratch, n_blocks);
        const queue = work;
        for (uses.heads, 0..) |head, v| {
            if (head == NONE) continue;
            var len: usize = 0;
            var edge = head;
            while (edge != NONE) {
                const use = uses.list.items[edge];
                edge = use.next;
                if (!live_in.testAndSet(use.block)) {
                    queue[len] = use.block;
                    len += 1;
                }
            }
            var cursor: usize = 0;
            while (cursor < len) : (cursor += 1) {
                const b = queue[cursor];
                iv_start[v] = @min(iv_start[v], func.blocks.items[b].inst_start);
                for (func.predsOf(b)) |pred| {
                    const blk = func.blocks.items[pred];
                    iv_end[v] = @max(iv_end[v], blk.inst_end - 1);
                    if (ops[v] != .param and blk.inst_start <= v and v < blk.inst_end) continue;
                    if (!live_in.testAndSet(pred)) {
                        queue[len] = pred;
                        len += 1;
                    }
                }
            }
            for (queue[0..len]) |b| live_in.clear(b);
            if (iv_start[v] < v) any_out_of_order = true;
        }
    }

    // Count calls strictly inside each interval. Parameters are materialized
    // in the prologue, so they also cross a call at position zero.
    if (call_positions.items.len > 0) {
        const calls_before = try scratch.alloc(u32, n_insts + 1);
        @memset(calls_before, 0);
        for (call_positions.items) |pos| calls_before[pos + 1] = 1;
        for (1..calls_before.len) |pos| calls_before[pos] += calls_before[pos - 1];
        // Range OR tree over calls, so long live ranges never rescan a loop.
        const n = call_positions.items.len;
        const tree = try scratch.alloc(u16, 2 * n);
        for (call_positions.items, tree[n..]) |pos, *mask| {
            mask.* = callMask(func, pos, if (ops[pos] == .call) func.callArgsOf(pos).len else 0, callee_clobbers);
        }
        var k = n;
        while (k > 1) {
            k -= 1;
            tree[k] = tree[k * 2] | tree[k * 2 + 1];
        }
        for (iv_start, 0..) |start, v| {
            if (start == NONE) continue;
            const first = if (ops[v] == .param) 0 else if (start == v) start + 1 else start;
            var l = n + calls_before[first];
            var r = n + calls_before[iv_end[v]];
            while (l < r) {
                if (l & 1 != 0) {
                    killed[v] |= tree[l];
                    l += 1;
                }
                if (r & 1 != 0) {
                    r -= 1;
                    killed[v] |= tree[r];
                }
                l >>= 1;
                r >>= 1;
            }
        }
    }
    const alloc_order = if (any_out_of_order) blk: {
        const ord = try scratch.alloc(u32, n_insts);
        // Stable scatter by start retains ValueId order for ties.
        // Cross-use heads are dead. NONE intervals never enter the scan.
        const buckets = if (heads.len == n_insts) heads else try scratch.alloc(u32, n_insts);
        @memset(buckets, 0);
        for (iv_start) |start| {
            if (start != NONE) buckets[start] += 1;
        }
        var total: u32 = 0;
        for (buckets) |*bucket| {
            const size = bucket.*;
            bucket.* = total;
            total += size;
        }
        for (iv_start, 0..) |start, v| {
            if (start == NONE) continue;
            ord[buckets[start]] = @intCast(v);
            buckets[start] += 1;
        }
        break :blk ord[0..total];
    } else null;
    return .{
        .iv_start = iv_start,
        .iv_end = iv_end,
        .killed = killed,
        .use_count = use_count,
        .use_weight = use_weight,
        .single_user = single_user,
        .loop_depth = loop_depth,
        .hints = hints,
        .alloc_order = alloc_order,
    };
}
