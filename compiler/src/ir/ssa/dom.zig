const ssa = @import("mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Function = ssa.Function;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;

pub const DomInfo = struct {
    idom: []u32,
    rpo_order: []u32,
    rpo_num: []u32,
    tin: []u32,
    tout: []u32,

    pub fn deinit(self: *DomInfo, allocator: Allocator) void {
        allocator.free(self.idom);
        // The public RPO slice excludes the unreachable tail.
        allocator.free(self.rpo_order.ptr[0..self.rpo_num.len]);
        allocator.free(self.rpo_num);
        allocator.free(self.tin);
        allocator.free(self.tout);
    }

    /// Returns true iff block `a` dominates block `b`.
    pub inline fn dominates(self: *const DomInfo, a: BlockId, b: BlockId) bool {
        if (a == b) return true;
        const ta = self.tin[a];
        const tb = self.tin[b];
        return ta != NONE and tb != NONE and ta <= tb and tb <= self.tout[a];
    }
};

pub fn computeRpo(allocator: Allocator, func: *const Function, rpo_order: []u32, rpo_num: []u32) !usize {
    const n_blocks = func.blocks.items.len;
    @memset(rpo_num, NONE);
    if (n_blocks == 0) return 0;
    var visited = try Bitset.init(allocator, n_blocks);
    defer visited.deinit(allocator);
    const Frame = struct { block: u32, edge: u2 = 0 };
    const stack = try allocator.alloc(Frame, n_blocks);
    defer allocator.free(stack);
    stack[0] = .{ .block = 0 };
    visited.set(0);
    var depth: usize = 1;
    var count: usize = 0;
    while (depth != 0) {
        const frame = &stack[depth - 1];
        const info = func.blocks.items[frame.block];
        if (info.inst_end > info.inst_start) {
            // Following the next block last places it first in the order.
            const e = func.insts.get(info.inst_end - 1).edges();
            const target = if (frame.edge == 2)
                NONE
            else if (e[1] == NONE)
                (if (frame.edge == 0) e[0] else NONE)
            else
                e[1 - frame.edge];
            if (target != NONE) {
                frame.edge += 1;
                if (target < n_blocks and !visited.get(target)) {
                    visited.set(target);
                    stack[depth] = .{ .block = target };
                    depth += 1;
                }
                continue;
            }
        }
        depth -= 1;
        rpo_order[count] = frame.block;
        count += 1;
    }
    std.mem.reverse(u32, rpo_order[0..count]);
    for (rpo_order[0..count], 0..) |block, i| rpo_num[block] = @intCast(i);
    var tail = count;
    for (rpo_num, 0..) |num, block| {
        if (num == NONE) {
            rpo_order[tail] = @intCast(block);
            tail += 1;
        }
    }
    return count;
}

/// Computes RPO traversal and Cooper-Harvey-Kennedy immediate dominators in flat arrays.
pub fn computeDominators(allocator: Allocator, func: *const Function) !DomInfo {
    const n_blocks = func.blocks.items.len;
    const idom = try allocator.alloc(u32, n_blocks);
    errdefer allocator.free(idom);
    const rpo_order = try allocator.alloc(u32, n_blocks);
    errdefer allocator.free(rpo_order);
    const rpo_num = try allocator.alloc(u32, n_blocks);
    errdefer allocator.free(rpo_num);
    const tin = try allocator.alloc(u32, n_blocks);
    errdefer allocator.free(tin);
    const tout = try allocator.alloc(u32, n_blocks);
    errdefer allocator.free(tout);

    @memset(tin, NONE);
    @memset(tout, NONE);
    @memset(idom, NONE);

    if (n_blocks == 0) {
        return .{ .idom = idom, .rpo_order = rpo_order, .rpo_num = rpo_num, .tin = tin, .tout = tout };
    }

    const rpo_len = try computeRpo(allocator, func, rpo_order, rpo_num);

    // Cooper-Harvey-Kennedy iterative dominator algorithm.
    idom[0] = 0;
    var changed = true;
    while (changed) {
        changed = false;
        for (1..rpo_len) |idx| {
            const b = rpo_order[idx];
            const preds = func.predsOf(b);
            var new_idom: u32 = NONE;
            for (preds) |p| {
                if (p < n_blocks and idom[p] != NONE) {
                    if (new_idom == NONE) {
                        new_idom = p;
                    } else {
                        new_idom = intersect(idom, rpo_num, p, new_idom);
                    }
                }
            }
            if (new_idom != NONE and idom[b] != new_idom) {
                idom[b] = new_idom;
                changed = true;
            }
        }
    }

    const first_child = try allocator.alloc(u32, n_blocks);
    defer allocator.free(first_child);
    @memset(first_child, NONE);
    const next_sibling = try allocator.alloc(u32, n_blocks);
    defer allocator.free(next_sibling);
    // The last one linked is the first child, so siblings keep the order of the blocks: a walk over the tree sees
    // every forward edge into a block before the block.
    var next = rpo_len;
    while (next > 1) {
        next -= 1;
        const b = rpo_order[next];
        const parent = idom[b];
        if (parent == NONE) continue;
        next_sibling[b] = first_child[parent];
        first_child[parent] = b;
    }

    // Consume each child list in DFS order, ascending via idom on exit.
    var cur: u32 = 0;
    var stamp: u32 = 0;
    tin[0] = stamp;
    while (true) {
        const child = first_child[cur];
        if (child != NONE) {
            first_child[cur] = next_sibling[child];
            cur = child;
            stamp += 1;
            tin[cur] = stamp;
        } else {
            tout[cur] = stamp;
            if (cur == 0) break;
            cur = idom[cur];
        }
    }

    return .{
        .idom = idom,
        .tin = tin,
        .tout = tout,
        .rpo_order = rpo_order[0..rpo_len],
        .rpo_num = rpo_num,
    };
}

inline fn intersect(idom: []const u32, rpo_num: []const u32, b1_in: u32, b2_in: u32) u32 {
    var f1 = b1_in;
    var f2 = b2_in;
    while (f1 != f2) {
        while (rpo_num[f1] > rpo_num[f2]) {
            f1 = idom[f1];
        }
        while (rpo_num[f2] > rpo_num[f1]) {
            f2 = idom[f2];
        }
    }
    return f1;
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
    var dom = try computeDominators(scratch, func);
    defer dom.deinit(scratch);
    var seen = try Bitset.init(scratch, depth.len);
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
