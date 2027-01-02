const Trace = @import("../explain.zig").Trace;
const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Inst = ssa.Inst;
const Function = ssa.Function;
const PhiIncoming = ssa.PhiIncoming;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const DomInfo = ssa.DomInfo;
const computeRpo = ssa.computeRpo;
const OptStats = @import("pipeline.zig").OptStats;
const Added = @import("scalar.zig").Added;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const mem = std.mem;
const assert = std.debug.assert;
const math = std.math;

const BlockOrder = struct {
    order: []BlockId = &.{},
    inverse: []BlockId = &.{},

    fn map(self: BlockOrder, id: BlockId) BlockId {
        return if (self.inverse.len == 0) id else self.inverse[id];
    }

    // Consume the permutation one cycle at a time without copying the block table.
    fn apply(self: BlockOrder, func: *Function) void {
        for (self.order, 0..) |src, dst| {
            if (src == dst) continue;
            const first = func.blocks.items[dst];
            var i = dst;
            while (self.order[i] != dst) {
                const next = self.order[i];
                func.blocks.items[i] = func.blocks.items[next];
                self.order[i] = @intCast(i);
                i = next;
            }
            func.blocks.items[i] = first;
            self.order[i] = @intCast(i);
        }
        for (func.block_preds.items) |*pred| pred.* = self.map(pred.*);
    }
};

/// A call guarded by a loop value reaching a particular index usually runs
/// less often than the code both paths share. Leave that code in line.
fn guardedCall(f: *const Function, b: BlockId) bool {
    const preds = f.predsOf(b);
    if (preds.len != 1) return false;
    const branch = f.terminator(preds[0]);
    // During compaction an operand may still name a pending instruction.
    if (branch.op != .branch or branch.lhs >= f.insts.len) return false;
    const cmp = f.insts.get(branch.lhs);
    const join = switch (cmp.op) {
        .cmp_eq => if (branch.rhs == b) branch.aux else return false,
        .cmp_ne => if (branch.aux == b) branch.rhs else return false,
        else => return false,
    };
    const ops = f.insts.items(.op);
    if ((cmp.lhs >= ops.len or ops[cmp.lhs] != .phi) and (cmp.rhs >= ops.len or ops[cmp.rhs] != .phi)) return false;
    const end = f.terminator(b);
    if (end.op == .unwind and f.terminator(end.aux).op == .jump)
        return f.terminator(end.aux).aux == join;
    if (end.op != .jump or end.aux != join) return false;
    for (ops[f.bodyOf(b)..f.blocks.items[b].inst_end]) |op| {
        if (op == .call or op == .call_indirect) return true;
    }
    return false;
}

fn callsRareCallee(func: *const Function, blk_id: BlockId, callees: ssa.CalleeFacts) bool {
    const blk = func.blocks.items[blk_id];
    const ops = func.insts.items(.op);
    const auxs = func.insts.items(.aux);
    for (blk.inst_start..blk.inst_end) |i| {
        if (ops[i] == .call and auxs[i] < callees.len and callees[auxs[i]].rare()) return true;
    }
    return false;
}

fn closeColdBlocks(
    func: *const Function,
    rpo: []const BlockId,
    queue: []BlockId,
    cold: *Bitset,
) void {
    const blocks = func.blocks.items;
    // Walk from entry with the cold seeds blocked. Keep shared joins hot,
    // but move entire loops reached only through a cold edge to the tail.
    queue[0] = 0;
    cold.set(0);
    var count: usize = 1;
    var i: usize = 0;
    while (i < count) : (i += 1) {
        const b = queue[i];
        if (blocks[b].inst_end <= blocks[b].inst_start) continue;
        for (func.terminator(b).edges()) |next| {
            if (next >= blocks.len or cold.testAndSet(next)) continue;
            queue[count] = next;
            count += 1;
        }
    }
    // Reuse the visited bits and the permutation buffer for both walks.
    @memset(cold.words, math.maxInt(u64));
    for (queue[0..count]) |b| cold.clear(b);

    // Pull in guards whose every successor is cold. Each block enters once.
    count = 0;
    for (rpo) |b| {
        if (!cold.get(b)) continue;
        queue[count] = b;
        count += 1;
    }
    i = 0;
    while (i < count) : (i += 1) {
        for (func.predsOf(queue[i])) |p| {
            if (p == 0 or cold.get(p)) continue;
            for (func.terminator(p).edges()) |next| {
                if (next != NONE and !cold.get(next)) break;
            } else {
                cold.set(p);
                queue[count] = p;
                count += 1;
            }
        }
    }
}

fn coldBlocks(
    scratch: Allocator,
    func: *const Function,
    callees: ssa.CalleeFacts,
    callee_counts: []const u64,
    rpo: []const BlockId,
    rpo_num: []const u32,
    queue: []BlockId,
    sink_returns: bool,
    depth: []const u32,
    loop_head: []const u32,
) !Bitset {
    const blocks = func.blocks.items;
    var cold = try Bitset.init(scratch, blocks.len);
    var seeded = false;
    for (rpo) |b| {
        if (blocks[b].inst_end <= blocks[b].inst_start) continue;
        const term = func.terminator(b);
        if (term.op == .unwind and term.rhs != 0) {
            cold.set(term.rhs);
            seeded = true;
        }
        if (b != 0 and
            (term.op == .trap or
                (sink_returns and term.op == .ret) or
                func.isColdBlock(b, callees) or
                callsRareCallee(func, b, callees) or
                (depth[b] != 0 and guardedCall(func, b))))
        {
            cold.set(b);
            seeded = true;
        }
    }
    if (seeded) closeColdBlocks(func, rpo, queue, &cold);

    if (func.profile_count != 0 and callee_counts.len != 0) {
        const n = blocks.len;
        const has_call = try scratch.alloc(bool, n);
        @memset(has_call, false);
        const has_profiled_call = try scratch.alloc(bool, n);
        @memset(has_profiled_call, false);
        const block_heat = try scratch.alloc(u6, n);
        @memset(block_heat, 0);
        const ops = func.insts.items(.op);
        const auxs = func.insts.items(.aux);
        for (rpo) |b| {
            const blk = blocks[b];
            var max_heat: u6 = 0;
            var calls = false;
            var profiled_call = false;
            var unknown_call = false;
            for (blk.inst_start..blk.inst_end) |idx| {
                switch (ops[idx]) {
                    .call => {
                        calls = true;
                        if (auxs[idx] < callee_counts.len) {
                            profiled_call = true;
                            const h = ssa.frequency.encodeHeat(callee_counts[auxs[idx]]);
                            if (h > max_heat) max_heat = h;
                        } else {
                            unknown_call = true;
                        }
                    },
                    .call_indirect => {
                        calls = true;
                        unknown_call = true;
                    },
                    else => {},
                }
            }
            has_call[b] = calls;
            has_profiled_call[b] = profiled_call and !unknown_call;
            block_heat[b] = max_heat;
        }
        const cold_bool = try scratch.alloc(bool, n);
        for (0..n) |b| cold_bool[b] = cold.get(b);
        if (try ssa.frequency.markProfileColdArms(
            scratch,
            func,
            rpo,
            rpo_num,
            depth,
            loop_head,
            has_call,
            has_profiled_call,
            block_heat,
            cold_bool,
            queue,
        )) {
            for (0..n) |b| {
                if (cold_bool[b]) cold.set(b);
            }
            closeColdBlocks(func, rpo, queue, &cold);
        }
    }
    return cold;
}

fn computeLoopRpo(
    scratch: Allocator,
    func: *const Function,
    cold: Bitset,
    loop_depth: []const u32,
    rpo_order: []u32,
    rpo_num: []u32,
) !usize {
    const n_blocks = func.blocks.items.len;
    @memset(rpo_num, NONE);
    if (n_blocks == 0) return 0;
    var visited = try Bitset.init(scratch, n_blocks);
    const Frame = struct { block: u32, edge: u2 = 0, swap: bool = false };
    const stack = try scratch.alloc(Frame, n_blocks);
    stack[0] = .{ .block = 0 };
    visited.set(0);
    var depth: usize = 1;
    var count: usize = 0;
    while (depth != 0) {
        const frame = &stack[depth - 1];
        const info = func.blocks.items[frame.block];
        if (info.inst_end > info.inst_start) {
            const e = func.insts.get(info.inst_end - 1).edges();
            if (frame.edge == 0 and e[0] != NONE and e[1] != NONE and e[0] < n_blocks and e[1] < n_blocks) {
                // Visit the loop-exiting / colder edge first so reverse postorder
                // places loop bodies contiguously right after their header and
                // moves post-loop exit blocks (and their calls) after the loop.
                const c0 = cold.get(e[0]);
                const c1 = cold.get(e[1]);
                frame.swap = (c0 and !c1) or (c0 == c1 and loop_depth[e[1]] > loop_depth[e[0]]);
            }
            const target = if (frame.edge == 2)
                NONE
            else if (e[1] == NONE)
                (if (frame.edge == 0) e[0] else NONE)
            else if (frame.swap)
                e[frame.edge]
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
    mem.reverse(u32, rpo_order[0..count]);
    for (rpo_order[0..count], 0..) |block, i| rpo_num[block] = @intCast(i);
    return count;
}

const max_ext_tsp_blocks: usize = 2048;
const max_ext_tsp_edges: usize = 8192;
const max_split_chain_len: usize = 64;
const max_neighbor_eval: usize = 64;
const max_split_points: usize = 16;
const ext_tsp_fallthrough_weight: u64 = 1024;
const ext_tsp_forward_weight: u64 = 102;
const ext_tsp_backward_weight: u64 = 102;
const ext_tsp_forward_dist: u32 = 1024;
const ext_tsp_backward_dist: u32 = 640;
const base_block_freq: u64 = 1024;
const loop_turn_mult: u64 = 10;
const max_block_freq: u64 = 1 << 30;

const HotEdge = struct {
    from: u32,
    to: u32,
    weight: u64,
};

const MergeMode = enum(u1) { concat, split_insert };

const MergeCandidate = struct {
    gain: i64,
    dst: u32,
    src: u32,
    split_idx: u32,
    dst_gen: u32,
    src_gen: u32,
    head_dst: u32,
    head_src: u32,
    mode: MergeMode,

    fn order(_: void, a: MergeCandidate, b: MergeCandidate) math.Order {
        if (a.gain != b.gain) return if (a.gain > b.gain) .lt else .gt;
        if (a.mode != b.mode) return if (a.mode == .concat) .lt else .gt;
        const a_fwd = a.head_dst < a.head_src;
        const b_fwd = b.head_dst < b.head_src;
        if (a_fwd != b_fwd) return if (a_fwd) .lt else .gt;
        if (a.head_dst != b.head_dst) return if (a.head_dst < b.head_dst) .lt else .gt;
        if (a.head_src != b.head_src) return if (a.head_src < b.head_src) .lt else .gt;
        if (a.split_idx != b.split_idx) return if (a.split_idx < b.split_idx) .lt else .gt;
        return .eq;
    }
};

const ExtTspChain = struct {
    blocks: ArrayListUnmanaged(u32) = .empty,
    offsets: ArrayListUnmanaged(u32) = .empty,
    total_size: u32 = 0,
    total_freq: u64 = 0,
    max_depth: u32 = 0,
    has_loop_header: bool = false,
    gen: u32 = 0,
    alive: bool = true,
};

fn edgeScore(weight: u64, dist: i64) i64 {
    if (weight == 0) return 0;
    if (dist == 0) return @intCast(@as(u128, weight) * ext_tsp_fallthrough_weight);
    if (dist > 0 and dist <= ext_tsp_forward_dist) {
        const rem: u128 = @intCast(ext_tsp_forward_dist - dist);
        return @intCast((@as(u128, weight) * ext_tsp_forward_weight * rem) / ext_tsp_forward_dist);
    }
    if (dist < 0 and -dist <= ext_tsp_backward_dist) {
        const rem: u128 = @intCast(ext_tsp_backward_dist + dist);
        return @intCast((@as(u128, weight) * ext_tsp_backward_weight * rem) / ext_tsp_backward_dist);
    }
    return 0;
}

const BlockSummary = struct {
    size_bytes: u32,
    profile_heat: u64,
};

fn summarizeBlock(func: *const Function, blk_id: BlockId, callee_counts: []const u64) BlockSummary {
    const blk = func.blocks.items[blk_id];
    const ops = func.insts.items(.op);
    const auxs = func.insts.items(.aux);
    var inst_count: u32 = 0;
    var heat: u64 = 0;
    for (blk.inst_start..blk.inst_end) |i| {
        const op = ops[i];
        switch (op) {
            .block, .phi, .nop, .param => {},
            else => inst_count += 1,
        }
        if (op == .call and auxs[i] < callee_counts.len) {
            heat = @max(heat, callee_counts[auxs[i]]);
        }
    }
    return .{
        .size_bytes = @max(@as(u32, 4), @min(@as(u32, 4096), inst_count * 4)),
        .profile_heat = heat,
    };
}

/// Follow at most two forwarding blocks containing only a `.block` header and an unconditional `.jump`.
fn skipEmptyJump(func: *const Function, blk_id: BlockId) BlockId {
    var cur = blk_id;
    for (0..2) |_| {
        const blk = func.blocks.items[cur];
        if (blk.inst_end != blk.inst_start + 2) break;
        const term = func.terminator(cur);
        if (term.op != .jump or term.aux >= func.blocks.items.len or term.aux == cur) break;
        cur = term.aux;
    }
    return cur;
}

fn isImmediateRet(func: *const Function, blk_id: BlockId) bool {
    const target = skipEmptyJump(func, blk_id);
    const blk = func.blocks.items[target];
    return blk.inst_end > blk.inst_start and func.terminator(target).op == .ret;
}

/// True when `target` is a high-fan-in merge/bailout block (`preds >= 3`, e.g. a shared error
/// handler in a `?` or guard cascade) while `sibling` is a unique continuation that does not
/// jump straight to `target`.
fn isSharedBailout(func: *const Function, target: BlockId, sibling: BlockId) bool {
    const resolved_target = skipEmptyJump(func, target);
    const resolved_sibling = skipEmptyJump(func, sibling);
    if (resolved_target == resolved_sibling) return false;
    if (func.predsOf(resolved_sibling).len != 1 or func.predsOf(resolved_target).len < 3) return false;
    const sib_blk = func.blocks.items[resolved_sibling];
    if (sib_blk.inst_end <= sib_blk.inst_start) return false;
    const sib_term = func.terminator(resolved_sibling);
    if (sib_term.op == .jump and skipEmptyJump(func, sib_term.aux) == resolved_target) return false;
    if (sib_term.op == .unwind and sib_term.aux < func.blocks.items.len) {
        const after_blk = func.blocks.items[sib_term.aux];
        if (after_blk.inst_end > after_blk.inst_start) {
            const after = func.terminator(sib_term.aux);
            if (after.op == .jump and skipEmptyJump(func, after.aux) == resolved_target) return false;
        }
    }
    return true;
}

/// Equality against a non-zero sentinel or another runtime value is usually false;
/// zero comparisons frequently test booleans or discriminants (such as `Ok == 0`) and stay neutral.
/// Returns the share (out of 1024) for `first_blk`, or `null` when neutral.
fn eqBranchShare(func: *const Function, src_blk: BlockId, first_blk: BlockId, second_blk: BlockId) ?u64 {
    const blk = func.blocks.items[src_blk];
    if (blk.inst_end <= blk.inst_start) return null;
    const term = func.terminator(src_blk);
    if (term.op != .branch or term.lhs >= func.insts.len) return null;
    const cmp = func.insts.get(term.lhs);
    const true_is_eq = switch (cmp.op) {
        .cmp_eq => true,
        .cmp_ne => false,
        else => return null,
    };
    const ops = func.insts.items(.op);
    const lhs_zero = cmp.lhs < ops.len and ops[cmp.lhs] == .const_u64 and func.insts.get(cmp.lhs).constVal() == 0;
    const rhs_zero = cmp.rhs < ops.len and ops[cmp.rhs] == .const_u64 and func.insts.get(cmp.rhs).constVal() == 0;
    if (lhs_zero or rhs_zero) return null;
    const eq_blk = if (true_is_eq) term.rhs else term.aux;
    if (first_blk == eq_blk) return 341;
    if (second_blk == eq_blk) return 683;
    return null;
}

fn branchShare(
    func: *const Function,
    src_blk: BlockId,
    t_blk: BlockId,
    f_blk: BlockId,
    src_h: u32,
    t_h: u32,
    f_h: u32,
    loop_depth: []const u32,
    profile_heat: []const u64,
    any_profile: bool,
) u64 {
    if (any_profile) {
        const ht = profile_heat[t_h];
        const hf = profile_heat[f_h];
        if (ht != hf and (ht != 0 or hf != 0)) {
            const wt: u128 = @min(ht, max_block_freq) + 1;
            const wf: u128 = @min(hf, max_block_freq) + 1;
            const raw: u64 = @intCast((wt * 1024) / (wt + wf));
            return @max(@as(u64, 64), @min(@as(u64, 960), raw));
        }
    }
    const d_src = loop_depth[src_blk];
    const t_stays = loop_depth[t_blk] >= d_src;
    const f_stays = loop_depth[f_blk] >= d_src;
    if (t_stays != f_stays) return if (t_stays) 922 else 102;
    const t_deeper = loop_depth[t_blk] > d_src;
    const f_deeper = loop_depth[f_blk] > d_src;
    if (t_deeper != f_deeper) return if (t_deeper) 819 else 205;
    const t_back = t_h <= src_h;
    const f_back = f_h <= src_h;
    if (t_back != f_back) return if (t_back) 819 else 205;
    const t_ret = isImmediateRet(func, t_blk);
    const f_ret = isImmediateRet(func, f_blk);
    if (t_ret != f_ret) return if (t_ret) 256 else 768;
    if (eqBranchShare(func, src_blk, t_blk, f_blk)) |share| return share;
    const t_bail = isSharedBailout(func, t_blk, f_blk);
    const f_bail = isSharedBailout(func, f_blk, t_blk);
    if (t_bail != f_bail) return if (t_bail) 128 else 896;
    return 512;
}

const ExtTspGraph = struct {
    hot_count: usize,
    sizes: []const u32,
    freqs: []const u64,
    self_back_weight: []const u64,
    loop_depth: []const u32,
    loop_head: []const u32,
    loop_parent: []const u32,
    edges: []const HotEdge,
    out_start: []const u32,
    out_idx: []const u32,
    in_start: []const u32,
    in_idx: []const u32,
};

fn buildExtTspGraph(
    scratch: Allocator,
    func: *const Function,
    hot_rpo: []const BlockId,
    block_to_hot: []const u32,
    loop_depth: []const u32,
    loop_head: []const u32,
    loop_parent: []const u32,
    callee_counts: []const u64,
) Allocator.Error!?ExtTspGraph {
    const hot_count = hot_rpo.len;
    assert(hot_count >= 2);
    assert(hot_rpo[0] == 0);
    if (hot_count > max_ext_tsp_blocks) return null;

    const any_profile = callee_counts.len != 0;
    const sizes = try scratch.alloc(u32, hot_count);
    const profile_heat = try scratch.alloc(u64, hot_count);
    const hot_depth = try scratch.alloc(u32, hot_count);
    const hot_loop_head = try scratch.alloc(u32, hot_count);
    const hot_loop_parent = try scratch.alloc(u32, hot_count);
    for (hot_rpo, 0..) |b, h_idx| {
        const summary = summarizeBlock(func, b, callee_counts);
        sizes[h_idx] = summary.size_bytes;
        profile_heat[h_idx] = summary.profile_heat;
        hot_depth[h_idx] = loop_depth[b];
        const lh = loop_head[b];
        hot_loop_head[h_idx] = if (lh != NONE) block_to_hot[lh] else NONE;
        const lp = loop_parent[b];
        hot_loop_parent[h_idx] = if (lp != NONE) block_to_hot[lp] else NONE;
    }

    const freqs = try scratch.alloc(u64, hot_count);
    const self_back_weight = try scratch.alloc(u64, hot_count);
    const into = try scratch.alloc(u64, hot_count);
    @memset(self_back_weight, 0);
    @memset(into, 0);
    into[0] = base_block_freq;

    var edges: ArrayListUnmanaged(HotEdge) = .empty;
    try edges.ensureTotalCapacity(scratch, @min(max_ext_tsp_edges, hot_count * 2));

    for (hot_rpo, 0..) |b, h_idx| {
        const h: u32 = @intCast(h_idx);
        var is_header = false;
        if (loop_depth[b] > 0) {
            for (func.predsOf(b)) |p| {
                const ph = block_to_hot[p];
                if (ph != NONE and ph >= h) {
                    is_header = true;
                    break;
                }
            }
        }
        const here = @max(
            @as(u64, 1),
            @min(max_block_freq, into[h_idx] * @as(u64, if (is_header) loop_turn_mult else 1)),
        );
        freqs[h_idx] = here;
        const info = func.blocks.items[b];
        if (info.inst_end <= info.inst_start) continue;
        const e = func.terminator(b).edges();
        const t_h: u32 = if (e[0] < block_to_hot.len) block_to_hot[e[0]] else NONE;
        const f_h: u32 = if (e[1] < block_to_hot.len) block_to_hot[e[1]] else NONE;
        if (t_h == NONE and f_h == NONE) continue;
        if (t_h != NONE and f_h != NONE and t_h != f_h) {
            const share = branchShare(func, b, e[0], e[1], h, t_h, f_h, loop_depth, profile_heat, any_profile);
            const wt = @max(@as(u64, 1), (here * share) >> 10);
            const wf = @max(@as(u64, 1), here -| wt);
            if (t_h > h) into[t_h] = @min(max_block_freq, into[t_h] +| wt);
            if (f_h > h) into[f_h] = @min(max_block_freq, into[f_h] +| wf);
            if (t_h != h) {
                if (edges.items.len >= max_ext_tsp_edges) return null;
                try edges.append(scratch, .{ .from = h, .to = t_h, .weight = wt });
            } else {
                self_back_weight[h_idx] +|= wt;
            }
            if (f_h != h) {
                if (edges.items.len >= max_ext_tsp_edges) return null;
                try edges.append(scratch, .{ .from = h, .to = f_h, .weight = wf });
            } else {
                self_back_weight[h_idx] +|= wf;
            }
        } else {
            const dst = if (t_h != NONE) t_h else f_h;
            if (dst > h) into[dst] = @min(max_block_freq, into[dst] +| here);
            if (dst != h) {
                if (edges.items.len >= max_ext_tsp_edges) return null;
                try edges.append(scratch, .{ .from = h, .to = dst, .weight = here });
            }
        }
    }

    const out_deg = try scratch.alloc(u32, hot_count);
    const in_deg = try scratch.alloc(u32, hot_count);
    @memset(out_deg, 0);
    @memset(in_deg, 0);
    for (edges.items) |edge| {
        out_deg[edge.from] += 1;
        in_deg[edge.to] += 1;
    }

    const out_start = try scratch.alloc(u32, hot_count + 1);
    const in_start = try scratch.alloc(u32, hot_count + 1);
    out_start[0] = 0;
    in_start[0] = 0;
    for (0..hot_count) |i| {
        out_start[i + 1] = out_start[i] + out_deg[i];
        in_start[i + 1] = in_start[i] + in_deg[i];
    }
    const out_idx = try scratch.alloc(u32, edges.items.len);
    const in_idx = try scratch.alloc(u32, edges.items.len);
    @memset(out_deg, 0);
    @memset(in_deg, 0);
    for (edges.items, 0..) |edge, ei| {
        out_idx[out_start[edge.from] + out_deg[edge.from]] = @intCast(ei);
        out_deg[edge.from] += 1;
        in_idx[in_start[edge.to] + in_deg[edge.to]] = @intCast(ei);
        in_deg[edge.to] += 1;
    }

    return .{
        .hot_count = hot_count,
        .sizes = sizes,
        .freqs = freqs,
        .self_back_weight = self_back_weight,
        .loop_depth = hot_depth,
        .loop_head = hot_loop_head,
        .loop_parent = hot_loop_parent,
        .edges = edges.items,
        .out_start = out_start,
        .out_idx = out_idx,
        .in_start = in_start,
        .in_idx = in_idx,
    };
}

fn inLoop(g: *const ExtTspGraph, h: u32, header_h: u32) bool {
    assert(header_h != NONE);
    var cur = g.loop_head[h];
    var steps: usize = 0;
    while (cur != NONE and steps < g.hot_count) : (steps += 1) {
        if (cur == header_h) return true;
        cur = g.loop_parent[cur];
    }
    return false;
}

fn commonLoop(g: *const ExtTspGraph, a: u32, b: u32) u32 {
    var ca = g.loop_head[a];
    var cb = g.loop_head[b];
    var steps: usize = 0;
    while (ca != NONE and cb != NONE and steps < g.hot_count) : (steps += 1) {
        if (ca == cb) return ca;
        if (g.loop_depth[ca] > g.loop_depth[cb]) {
            ca = g.loop_parent[ca];
        } else if (g.loop_depth[cb] > g.loop_depth[ca]) {
            cb = g.loop_parent[cb];
        } else {
            ca = g.loop_parent[ca];
            cb = g.loop_parent[cb];
        }
    }
    return NONE;
}

/// If `tail_h` branches to two targets where one is already in `cx` (including a self-loop)
/// and the other is `head_h`, placing `head_h` immediately after `tail_h` lets codegen invert
/// the branch so `tail_h` falls through to `head_h` and drops the unconditional `jmp` to the
/// already-placed arm.
fn branchInversionWeight(
    g: *const ExtTspGraph,
    tail_h: u32,
    head_h: u32,
    cx: u32,
    block_chain: []const u32,
) u64 {
    const out_edges = g.out_idx[g.out_start[tail_h]..g.out_start[tail_h + 1]];
    if (g.self_back_weight[tail_h] != 0) {
        if (out_edges.len == 1 and g.edges[out_edges[0]].to == head_h) {
            return g.self_back_weight[tail_h];
        }
        return 0;
    }
    if (out_edges.len != 2) return 0;
    const e0 = g.edges[out_edges[0]];
    const e1 = g.edges[out_edges[1]];
    if (e0.to == head_h and block_chain[e1.to] == cx) return e1.weight;
    if (e1.to == head_h and block_chain[e0.to] == cx) return e0.weight;
    return 0;
}

fn hasDirectEdge(g: *const ExtTspGraph, from_h: u32, to_h: u32) bool {
    for (g.out_idx[g.out_start[from_h]..g.out_start[from_h + 1]]) |ei| {
        if (g.edges[ei].to == to_h) return true;
    }
    return false;
}

fn blocksPrecedeHeaderInChain(
    g: *const ExtTspGraph,
    before: []const u32,
    block_chain: []const u32,
    after_cid: u32,
) bool {
    for (before) |u| {
        var cur = g.loop_head[u];
        var steps: usize = 0;
        while (cur != NONE and steps < g.hot_count) : (steps += 1) {
            if (block_chain[cur] == after_cid) return true;
            cur = g.loop_parent[cur];
        }
    }
    return false;
}

fn splitBreaksLoopContiguity(
    g: *const ExtTspGraph,
    x: *const ExtTspChain,
    y: *const ExtTspChain,
    split_idx: usize,
) bool {
    const enclosing = commonLoop(g, x.blocks.items[split_idx - 1], x.blocks.items[split_idx]);
    if (enclosing == NONE) return false;
    for (y.blocks.items) |v| {
        if (!inLoop(g, v, enclosing)) return true;
    }
    return false;
}

fn evalConcatGain(
    g: *const ExtTspGraph,
    chains: []const ExtTspChain,
    block_chain: []const u32,
    block_pos: []const u32,
    cx: u32,
    cy: u32,
) i64 {
    const x = &chains[cx];
    const y = &chains[cy];
    var gain: i64 = 0;
    if (x.blocks.items.len <= y.blocks.items.len) {
        for (x.blocks.items, x.offsets.items) |u, u_off| {
            const u_end: i64 = @as(i64, u_off) + g.sizes[u];
            for (g.out_idx[g.out_start[u]..g.out_start[u + 1]]) |ei| {
                const e = g.edges[ei];
                if (block_chain[e.to] != cy) continue;
                const v_off: i64 = y.offsets.items[block_pos[e.to]];
                const dist = (@as(i64, x.total_size) - u_end) + v_off;
                gain += edgeScore(e.weight, dist);
            }
            for (g.in_idx[g.in_start[u]..g.in_start[u + 1]]) |ei| {
                const e = g.edges[ei];
                if (block_chain[e.from] != cy) continue;
                const v_end: i64 = @as(i64, y.offsets.items[block_pos[e.from]]) + g.sizes[e.from];
                const dist = -((@as(i64, x.total_size) - @as(i64, u_off)) + v_end);
                gain += edgeScore(e.weight, dist);
            }
        }
    } else {
        for (y.blocks.items, y.offsets.items) |v, v_off| {
            const v_end: i64 = @as(i64, v_off) + g.sizes[v];
            for (g.in_idx[g.in_start[v]..g.in_start[v + 1]]) |ei| {
                const e = g.edges[ei];
                if (block_chain[e.from] != cx) continue;
                const u_end: i64 = @as(i64, x.offsets.items[block_pos[e.from]]) + g.sizes[e.from];
                const dist = (@as(i64, x.total_size) - u_end) + @as(i64, v_off);
                gain += edgeScore(e.weight, dist);
            }
            for (g.out_idx[g.out_start[v]..g.out_start[v + 1]]) |ei| {
                const e = g.edges[ei];
                if (block_chain[e.to] != cx) continue;
                const u_off: i64 = x.offsets.items[block_pos[e.to]];
                const dist = -((@as(i64, x.total_size) - u_off) + v_end);
                gain += edgeScore(e.weight, dist);
            }
        }
    }
    const inv_w = branchInversionWeight(
        g,
        x.blocks.items[x.blocks.items.len - 1],
        y.blocks.items[0],
        cx,
        block_chain,
    );
    if (inv_w != 0) gain += edgeScore(inv_w, 0);
    return gain;
}

fn evalSplitInsertGain(
    g: *const ExtTspGraph,
    chains: []const ExtTspChain,
    block_chain: []const u32,
    block_pos: []const u32,
    cx: u32,
    cy: u32,
    split_idx: usize,
) i64 {
    const x = &chains[cx];
    const y = &chains[cy];
    assert(split_idx >= 1);
    assert(split_idx < x.blocks.items.len);
    const split_off: i64 = x.offsets.items[split_idx];
    const y_size: i64 = y.total_size;
    var delta: i64 = 0;

    // Cross edges between X and Y in X[0..split] . Y . X[split..].
    for (y.blocks.items, y.offsets.items) |v, v_off_raw| {
        const v_off = split_off + @as(i64, v_off_raw);
        const v_end = v_off + g.sizes[v];
        for (g.in_idx[g.in_start[v]..g.in_start[v + 1]]) |ei| {
            const e = g.edges[ei];
            if (block_chain[e.from] != cx) continue;
            const pos = block_pos[e.from];
            const u_off: i64 = x.offsets.items[pos] + (if (pos >= split_idx) y_size else 0);
            delta += edgeScore(e.weight, v_off - (u_off + g.sizes[e.from]));
        }
        for (g.out_idx[g.out_start[v]..g.out_start[v + 1]]) |ei| {
            const e = g.edges[ei];
            if (block_chain[e.to] != cx) continue;
            const pos = block_pos[e.to];
            const u_off: i64 = x.offsets.items[pos] + (if (pos >= split_idx) y_size else 0);
            delta += edgeScore(e.weight, u_off - v_end);
        }
    }

    // Internal edges of X that cross the split boundary shift by +/- y_size.
    for (x.blocks.items, x.offsets.items, 0..) |u, u_off_raw, u_pos| {
        const u_left = u_pos < split_idx;
        const old_u_end: i64 = @as(i64, u_off_raw) + g.sizes[u];
        for (g.out_idx[g.out_start[u]..g.out_start[u + 1]]) |ei| {
            const e = g.edges[ei];
            if (block_chain[e.to] != cx) continue;
            const v_pos = block_pos[e.to];
            const v_left = v_pos < split_idx;
            if (u_left == v_left) continue;
            const old_dist: i64 = @as(i64, x.offsets.items[v_pos]) - old_u_end;
            const new_dist = if (u_left) old_dist + y_size else old_dist - y_size;
            delta += edgeScore(e.weight, new_dist) - edgeScore(e.weight, old_dist);
        }
    }
    const lost_inv_w = branchInversionWeight(
        g,
        x.blocks.items[split_idx - 1],
        x.blocks.items[split_idx],
        cx,
        block_chain,
    );
    if (lost_inv_w != 0) delta -= edgeScore(lost_inv_w, 0);
    return delta;
}

fn evalBestMerge(
    g: *const ExtTspGraph,
    chains: []const ExtTspChain,
    block_chain: []const u32,
    block_pos: []const u32,
    cx: u32,
    cy: u32,
) ?MergeCandidate {
    const x = &chains[cx];
    const y = &chains[cy];
    // Never rotate a loop block ahead of its loop header unless the merge creates a direct
    // tail-to-head fallthrough edge; non-fallthrough rotations eliminate zero jumps and can
    // lift inner-loop exits above their loops.
    const x_tail = x.blocks.items[x.blocks.items.len - 1];
    const y_head = y.blocks.items[0];
    const concat_blocked = y.has_loop_header and x.max_depth != 0 and
        !hasDirectEdge(g, x_tail, y_head) and
        blocksPrecedeHeaderInChain(g, x.blocks.items, block_chain, cy);
    var best: MergeCandidate = .{
        .gain = if (concat_blocked) 0 else evalConcatGain(g, chains, block_chain, block_pos, cx, cy),
        .dst = cx,
        .src = cy,
        .split_idx = 0,
        .dst_gen = x.gen,
        .src_gen = y.gen,
        .head_dst = x.blocks.items[0],
        .head_src = y.blocks.items[0],
        .mode = .concat,
    };

    if (x.blocks.items.len >= 2 and x.blocks.items.len <= max_split_chain_len) {
        var splits: [max_split_points]u32 = undefined;
        var split_len: usize = 0;
        for (y.blocks.items) |v| {
            for (g.out_idx[g.out_start[v]..g.out_start[v + 1]]) |ei| {
                const e = g.edges[ei];
                if (block_chain[e.to] != cx) continue;
                const pos = block_pos[e.to];
                if (pos == 0 or pos >= x.blocks.items.len) continue;
                if (mem.findScalar(u32, splits[0..split_len], pos) == null and split_len < max_split_points) {
                    splits[split_len] = pos;
                    split_len += 1;
                }
            }
            for (g.in_idx[g.in_start[v]..g.in_start[v + 1]]) |ei| {
                const e = g.edges[ei];
                if (block_chain[e.from] != cx) continue;
                const pos = block_pos[e.from] + 1;
                if (pos == 0 or pos >= x.blocks.items.len) continue;
                if (mem.findScalar(u32, splits[0..split_len], pos) == null and split_len < max_split_points) {
                    splits[split_len] = pos;
                    split_len += 1;
                }
            }
        }
        mem.sort(u32, splits[0..split_len], {}, std.sort.asc(u32));
        for (splits[0..split_len]) |split_idx| {
            if (splitBreaksLoopContiguity(g, x, y, split_idx)) continue;
            const cand: MergeCandidate = .{
                .gain = evalSplitInsertGain(g, chains, block_chain, block_pos, cx, cy, split_idx),
                .dst = cx,
                .src = cy,
                .split_idx = split_idx,
                .dst_gen = x.gen,
                .src_gen = y.gen,
                .head_dst = x.blocks.items[0],
                .head_src = y.blocks.items[0],
                .mode = .split_insert,
            };
            if (MergeCandidate.order({}, cand, best) == .lt) best = cand;
        }
    }
    return if (best.gain > 0) best else null;
}

fn recomputeChainOffsets(
    g: *const ExtTspGraph,
    chain: *ExtTspChain,
    block_chain: []u32,
    block_pos: []u32,
    cid: u32,
) void {
    var off: u32 = 0;
    for (chain.blocks.items, chain.offsets.items, 0..) |h, *slot, pos| {
        slot.* = off;
        off += g.sizes[h];
        block_chain[h] = cid;
        block_pos[h] = @intCast(pos);
    }
    chain.total_size = off;
}

const MergeQueue = std.PriorityQueue(MergeCandidate, void, MergeCandidate.order);

fn applyChainMerge(
    scratch: Allocator,
    g: *const ExtTspGraph,
    chains: []ExtTspChain,
    block_chain: []u32,
    block_pos: []u32,
    cand: MergeCandidate,
) Allocator.Error!void {
    const dst = &chains[cand.dst];
    const src = &chains[cand.src];
    const new_len = dst.blocks.items.len + src.blocks.items.len;
    try dst.blocks.ensureTotalCapacity(scratch, new_len);
    try dst.offsets.resize(scratch, new_len);
    switch (cand.mode) {
        .concat => dst.blocks.appendSliceAssumeCapacity(src.blocks.items),
        .split_insert => {
            const tail_len = dst.blocks.items.len - cand.split_idx;
            dst.blocks.items.len = new_len;
            mem.copyBackwards(
                u32,
                dst.blocks.items[cand.split_idx + src.blocks.items.len .. new_len],
                dst.blocks.items[cand.split_idx .. cand.split_idx + tail_len],
            );
            @memcpy(dst.blocks.items[cand.split_idx..][0..src.blocks.items.len], src.blocks.items);
        },
    }
    dst.total_freq = @min(max_block_freq * 64, dst.total_freq +| src.total_freq);
    dst.max_depth = @max(dst.max_depth, src.max_depth);
    dst.has_loop_header = dst.has_loop_header or src.has_loop_header;
    dst.gen += 1;
    src.alive = false;
    recomputeChainOffsets(g, dst, block_chain, block_pos, cand.dst);
}

fn enqueueNeighborMerges(
    scratch: Allocator,
    g: *const ExtTspGraph,
    chains: []const ExtTspChain,
    block_chain: []const u32,
    block_pos: []const u32,
    pq: *MergeQueue,
    cid: u32,
) Allocator.Error!void {
    var neighbors: [max_neighbor_eval]u32 = undefined;
    var nb_len: usize = 0;
    for (chains[cid].blocks.items) |u| {
        for (g.out_idx[g.out_start[u]..g.out_start[u + 1]]) |ei| {
            const nb = block_chain[g.edges[ei].to];
            if (nb == cid or !chains[nb].alive) continue;
            if (mem.findScalar(u32, neighbors[0..nb_len], nb) == null) {
                neighbors[nb_len] = nb;
                nb_len += 1;
                if (nb_len == max_neighbor_eval) break;
            }
        }
        if (nb_len == max_neighbor_eval) break;
        for (g.in_idx[g.in_start[u]..g.in_start[u + 1]]) |ei| {
            const nb = block_chain[g.edges[ei].from];
            if (nb == cid or !chains[nb].alive) continue;
            if (mem.findScalar(u32, neighbors[0..nb_len], nb) == null) {
                neighbors[nb_len] = nb;
                nb_len += 1;
                if (nb_len == max_neighbor_eval) break;
            }
        }
        if (nb_len == max_neighbor_eval) break;
    }
    mem.sort(u32, neighbors[0..nb_len], {}, std.sort.asc(u32));
    const cur_entry = block_chain[0];
    for (neighbors[0..nb_len]) |nb| {
        if (nb != cur_entry) {
            if (evalBestMerge(g, chains, block_chain, block_pos, cid, nb)) |c| try pq.push(scratch, c);
        }
        if (cid != cur_entry) {
            if (evalBestMerge(g, chains, block_chain, block_pos, nb, cid)) |c| try pq.push(scratch, c);
        }
    }
}

fn emitExtTspChains(
    scratch: Allocator,
    g: *const ExtTspGraph,
    chains: []const ExtTspChain,
    block_chain: []const u32,
    hot_rpo: []const BlockId,
    out_order: []BlockId,
) Allocator.Error!void {
    const hot_count = hot_rpo.len;
    assert(out_order.len == hot_count);
    var remaining: ArrayListUnmanaged(u32) = .empty;
    try remaining.ensureTotalCapacity(scratch, hot_count);
    const entry_chain = block_chain[0];
    for (chains, 0..) |c, cid| {
        if (c.alive and cid != entry_chain) remaining.appendAssumeCapacity(@intCast(cid));
    }

    var cursor: usize = 0;
    for (chains[entry_chain].blocks.items) |h| {
        out_order[cursor] = hot_rpo[h];
        cursor += 1;
    }
    var last_chain = entry_chain;

    while (remaining.items.len != 0) {
        const last_blocks = chains[last_chain].blocks.items;
        const last_tail = last_blocks[last_blocks.len - 1];
        const tail_loop = g.loop_head[last_tail];
        var best_idx: usize = 0;
        var best_ft_w: u64 = 0;
        var best_in_loop = false;
        var best_edge_w: u64 = 0;
        for (remaining.items, 0..) |cid, idx| {
            const cand_head = chains[cid].blocks.items[0];
            var ft_w: u64 = branchInversionWeight(g, last_tail, cand_head, last_chain, block_chain);
            for (g.out_idx[g.out_start[last_tail]..g.out_start[last_tail + 1]]) |ei| {
                const e = g.edges[ei];
                if (e.to == cand_head) ft_w +|= e.weight;
            }
            const stays_in_loop = tail_loop != NONE and inLoop(g, cand_head, tail_loop);
            var edge_w: u64 = 0;
            for (last_blocks) |u| {
                for (g.out_idx[g.out_start[u]..g.out_start[u + 1]]) |ei| {
                    const e = g.edges[ei];
                    if (block_chain[e.to] == cid) edge_w +|= e.weight;
                }
            }
            if (idx == 0) {
                best_ft_w = ft_w;
                best_in_loop = stays_in_loop;
                best_edge_w = edge_w;
                continue;
            }
            const cur_best = remaining.items[best_idx];
            // Prefer a direct tail-to-head fallthrough edge first so a loop latch stays adjacent
            // to its exit; otherwise finish remaining blocks of the current loop before emitting
            // outside-loop epilogues.
            const better = if (ft_w != best_ft_w)
                ft_w > best_ft_w
            else if (stays_in_loop != best_in_loop)
                stays_in_loop
            else if (edge_w != best_edge_w)
                edge_w > best_edge_w
            else blk: {
                const a = &chains[cid];
                const b = &chains[cur_best];
                const lhs = @as(u128, a.total_freq) * @max(@as(u32, 1), b.total_size);
                const rhs = @as(u128, b.total_freq) * @max(@as(u32, 1), a.total_size);
                break :blk if (lhs != rhs) lhs > rhs else a.blocks.items[0] < b.blocks.items[0];
            };
            if (better) {
                best_idx = idx;
                best_ft_w = ft_w;
                best_in_loop = stays_in_loop;
                best_edge_w = edge_w;
            }
        }
        const chosen = remaining.orderedRemove(best_idx);
        for (chains[chosen].blocks.items) |h| {
            out_order[cursor] = hot_rpo[h];
            cursor += 1;
        }
        last_chain = chosen;
    }
    assert(cursor == hot_count);
    assert(out_order[0] == 0);
}

fn orderHotExtTsp(
    scratch: Allocator,
    func: *const Function,
    hot_rpo: []const BlockId,
    block_to_hot: []const u32,
    loop_depth: []const u32,
    loop_head: []const u32,
    loop_parent: []const u32,
    callee_counts: []const u64,
    out_order: []BlockId,
) Allocator.Error!bool {
    const hot_count = hot_rpo.len;
    assert(out_order.len == hot_count);
    if (hot_count <= 2) return false;
    const g = (try buildExtTspGraph(
        scratch,
        func,
        hot_rpo,
        block_to_hot,
        loop_depth,
        loop_head,
        loop_parent,
        callee_counts,
    )) orelse return false;
    if (g.edges.len == 0) return false;

    const chains = try scratch.alloc(ExtTspChain, hot_count);
    const block_chain = try scratch.alloc(u32, hot_count);
    const block_pos = try scratch.alloc(u32, hot_count);
    for (chains, 0..) |*c, i| {
        const id: u32 = @intCast(i);
        c.* = .{
            .total_size = g.sizes[i],
            .total_freq = g.freqs[i],
            .max_depth = g.loop_depth[i],
            .has_loop_header = g.loop_head[i] == id,
        };
        try c.blocks.append(scratch, id);
        try c.offsets.append(scratch, 0);
        block_chain[i] = id;
        block_pos[i] = 0;
    }

    var pq: MergeQueue = .empty;
    try pq.ensureTotalCapacity(scratch, @min(g.edges.len * 2, max_ext_tsp_edges * 2));
    for (g.edges) |e| {
        if (e.to != 0) {
            if (evalBestMerge(&g, chains, block_chain, block_pos, e.from, e.to)) |cand| try pq.push(scratch, cand);
        }
        if (e.from != 0) {
            if (evalBestMerge(&g, chains, block_chain, block_pos, e.to, e.from)) |cand| try pq.push(scratch, cand);
        }
    }

    const max_queue_pops = max_ext_tsp_edges * 4;
    var pops: usize = 0;
    while (pq.pop()) |cand| {
        pops += 1;
        if (pops > max_queue_pops) break;
        const entry_chain = block_chain[0];
        if (cand.dst == cand.src or cand.src == entry_chain) continue;
        if (!chains[cand.dst].alive or !chains[cand.src].alive) continue;
        if (chains[cand.dst].gen != cand.dst_gen or chains[cand.src].gen != cand.src_gen) continue;
        try applyChainMerge(scratch, &g, chains, block_chain, block_pos, cand);
        try enqueueNeighborMerges(scratch, &g, chains, block_chain, block_pos, &pq, cand.dst);
    }

    try emitExtTspChains(scratch, &g, chains, block_chain, hot_rpo, out_order);
    return true;
}

fn computeHotColdBlockOrder(
    scratch: Allocator,
    func: *const Function,
    callees: ssa.CalleeFacts,
    callee_counts: []const u64,
    dom_opt: ?DomInfo,
    sink_returns: bool,
) !BlockOrder {
    const n = func.blocks.items.len;
    if (n < 2) return .{};
    const order = try scratch.alloc(BlockId, n);
    const inverse = try scratch.alloc(BlockId, n);
    var nums = if (dom_opt) |dom| dom.rpo_num else inverse;
    var rpo = if (dom_opt) |dom| dom.rpo_order else blk: {
        const ids = try scratch.alloc(BlockId, n);
        const len = try computeRpo(scratch, func, ids, nums);
        break :blk ids[0..len];
    };
    const loop_depth = try scratch.alloc(u32, n);
    const loop_head = try scratch.alloc(u32, n);
    const loop_parent = try scratch.alloc(u32, n);
    const max_loop_depth = try ssa.loopForest(scratch, func, order, loop_depth, loop_head, loop_parent);
    const cold = try coldBlocks(
        scratch,
        func,
        callees,
        callee_counts,
        rpo,
        nums,
        order,
        sink_returns,
        loop_depth,
        loop_head,
    );
    if (max_loop_depth != 0 or cold.popCount() != 0) {
        const loop_rpo = try scratch.alloc(BlockId, n);
        const loop_nums = try scratch.alloc(u32, n);
        const len = try computeLoopRpo(scratch, func, cold, loop_depth, loop_rpo, loop_nums);
        rpo = loop_rpo[0..len];
        nums = loop_nums;
    }

    const hot_rpo = try scratch.alloc(BlockId, rpo.len);
    const block_to_hot = try scratch.alloc(u32, n);
    @memset(block_to_hot, NONE);
    var hot_count: usize = 0;
    for (rpo) |b| {
        if (cold.get(b)) continue;
        block_to_hot[b] = @intCast(hot_count);
        hot_rpo[hot_count] = b;
        hot_count += 1;
    }

    var cursor: usize = 0;
    if (hot_count > 2 and
        try orderHotExtTsp(
            scratch,
            func,
            hot_rpo[0..hot_count],
            block_to_hot,
            loop_depth,
            loop_head,
            loop_parent,
            callee_counts,
            order[0..hot_count],
        ))
    {
        cursor = hot_count;
    } else {
        @memcpy(order[0..hot_count], hot_rpo[0..hot_count]);
        cursor = hot_count;
    }
    for (rpo) |b| {
        if (!cold.get(b)) continue;
        order[cursor] = b;
        cursor += 1;
    }
    for (nums, 0..) |num, b| {
        if (num != NONE) continue;
        order[cursor] = @intCast(b);
        cursor += 1;
    }
    assert(cursor == n);
    var changed = false;
    for (order, 0..) |b, i| {
        inverse[b] = @intCast(i);
        changed = changed or b != i;
    }
    return if (changed) .{ .order = order, .inverse = inverse } else .{};
}

pub fn orderHotColdBlocks(allocator: Allocator, func: *Function, callees: ssa.CalleeFacts) !bool {
    return orderBlocksWithProfile(allocator, func, callees, &.{}, false);
}

pub fn orderHotColdBlocksWithProfile(
    allocator: Allocator,
    func: *Function,
    callees: ssa.CalleeFacts,
    callee_counts: []const u64,
) !bool {
    return orderBlocksWithProfile(allocator, func, callees, callee_counts, false);
}

/// In a state cycle a return executes at most once per activation.
/// Keep paths that can take another transition together in RPO.
pub fn orderBlocks(allocator: Allocator, func: *Function, callees: ssa.CalleeFacts, sink_returns: bool) !bool {
    return orderBlocksWithProfile(allocator, func, callees, &.{}, sink_returns);
}

pub fn orderBlocksWithProfile(
    allocator: Allocator,
    func: *Function,
    callees: ssa.CalleeFacts,
    callee_counts: []const u64,
    sink_returns: bool,
) !bool {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const scratch = arena.allocator();
    const layout = try computeHotColdBlockOrder(scratch, func, callees, callee_counts, null, sink_returns);
    if (layout.order.len == 0) return false;
    const canonical = try scratch.alloc(ValueId, func.insts.len);
    const live = try Bitset.init(scratch, func.insts.len);
    for (canonical, 0..) |*v, i| {
        v.* = @intCast(i);
        live.set(i);
    }
    _ = try emitCompact(allocator, scratch, func, &.{}, canonical, live, layout, null);
    return true;
}

const PeeledAddr = struct {
    base: ValueId,
    off: u64,
};

fn resolveCanon(canonical: []const ValueId, orig_n: usize, v_in: ValueId) ValueId {
    var v = v_in;
    var hops: usize = 0;
    while (v < orig_n and canonical[v] != v and hops < 16) : (hops += 1) {
        v = canonical[v];
    }
    return v;
}

fn readConstU64(func: *const Function, added: []const Added, canonical: []const ValueId, v_in: ValueId) ?u64 {
    const orig_n = func.insts.len;
    const v = resolveCanon(canonical, orig_n, v_in);
    if (v >= orig_n + added.len) return null;
    const inst = if (v < orig_n) func.insts.get(v) else added[v - orig_n].inst;
    return if (inst.op == .const_u64) inst.constVal() else null;
}

/// Peels canonical copies and constant non-wrapping `add`/`gep` offsets from a load address.
fn peelConstOffset(
    func: *const Function,
    added: []const Added,
    canonical: []const ValueId,
    ptr_in: ValueId,
    off_in: u64,
) PeeledAddr {
    const orig_n = func.insts.len;
    var ptr = resolveCanon(canonical, orig_n, ptr_in);
    var off = off_in;
    for (0..4) |_| {
        if (ptr >= orig_n + added.len) break;
        const inst = if (ptr < orig_n) func.insts.get(ptr) else added[ptr - orig_n].inst;
        if (inst.ty != .ptr and inst.ty != .u64) break;
        switch (inst.op) {
            .add => {
                if (readConstU64(func, added, canonical, inst.rhs)) |c| {
                    const sum = @addWithOverflow(off, c);
                    if (sum[1] != 0) break;
                    off = sum[0];
                    ptr = resolveCanon(canonical, orig_n, inst.lhs);
                } else if (readConstU64(func, added, canonical, inst.lhs)) |c| {
                    const sum = @addWithOverflow(off, c);
                    if (sum[1] != 0) break;
                    off = sum[0];
                    ptr = resolveCanon(canonical, orig_n, inst.rhs);
                } else break;
            },
            .gep => {
                const idx = readConstU64(func, added, canonical, inst.rhs) orelse break;
                const prod = @mulWithOverflow(idx, @as(u64, inst.aux));
                if (prod[1] != 0) break;
                const sum = @addWithOverflow(off, prod[0]);
                if (sum[1] != 0) break;
                off = sum[0];
                ptr = resolveCanon(canonical, orig_n, inst.lhs);
            },
            else => break,
        }
    }
    return .{ .base = ptr, .off = off };
}

/// The loads that another load stands for if nobody reads them. A load whose result is dead may still
/// trap, and that has to stay unless an earlier load covering `[from, to)` of the same canonical base
/// pointer already ran (with no potentially unmapping op in between) or a later load in the same block
/// covers it with no intervening store, trap, or side effect.
fn coveredLoads(
    scratch: Allocator,
    func: *const Function,
    added: []const Added,
    canonical: []const ValueId,
    dom_opt: ?DomInfo,
) !Bitset {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const covered = try Bitset.init(scratch, ops.len);
    const Near = struct { ptr: ValueId, from: u64, to: u64, id: ValueId, can_kill_earlier: bool };
    const BlockExit = struct { entries: [8]Near = undefined, len: u8 = 0, ready: bool = false };

    const n_blks = func.blocks.items.len;
    const use_cfg = dom_opt != null and n_blks > 1;
    const exits: []BlockExit = if (use_cfg) try scratch.alloc(BlockExit, n_blks) else &.{};
    if (use_cfg) @memset(exits, .{});

    const order_len = if (use_cfg) dom_opt.?.rpo_order.len else n_blks;
    for (0..order_len) |oi| {
        const b_id: BlockId = if (use_cfg) dom_opt.?.rpo_order[oi] else @intCast(oi);
        const block = func.blocks.items[b_id];
        var near: [8]Near = undefined;
        var len: usize = 0;

        // Propagate covered ranges across single-predecessor forward edges (never across unwind edges
        // or multi-predecessor merges); propagated entries can cover later loads but never kill earlier ones.
        if (use_cfg and b_id != 0) {
            const preds = func.predsOf(b_id);
            if (preds.len == 1) {
                const pred = preds[0];
                if (pred < n_blks and exits[pred].ready) {
                    const pblk = func.blocks.items[pred];
                    if (pblk.inst_end > pblk.inst_start) {
                        const pterm = ops[pblk.inst_end - 1];
                        if (pterm == .jump or pterm == .branch) {
                            len = exits[pred].len;
                            @memcpy(near[0..len], exits[pred].entries[0..len]);
                        }
                    }
                }
            }
        }

        for (block.inst_start..block.inst_end) |i| {
            const op = ops[i];
            switch (op) {
                .load8, .load16, .load32, .load64, .load128 => {},
                .block, .jump, .branch => continue,
                .store8,
                .store16,
                .store32,
                .store64,
                .store128,
                .sfi_store8,
                .sfi_store64,
                .memchr,
                .peek128,
                .sfi_load8,
                .sfi_load64,
                .udiv,
                .sdiv,
                .urem,
                => {
                    // Plain stores and local arithmetic/memory traps cannot unmap memory, so earlier
                    // loads still prove later loads non-trapping, but later loads cannot kill earlier ones.
                    for (near[0..len]) |*y| y.can_kill_earlier = false;
                    continue;
                },
                else => {
                    if (op.isSideEffecting()) len = 0;
                    continue;
                },
            }
            const peeled = peelConstOffset(func, added, canonical, lhss[i], rhss[i]);
            const end_ov = @addWithOverflow(peeled.off, @as(u64, op.accessWidth()));
            if (end_ov[1] != 0) continue;
            const x: Near = .{
                .ptr = peeled.base,
                .from = peeled.off,
                .to = end_ov[0],
                .id = @intCast(i),
                .can_kill_earlier = true,
            };
            // Of two that cover each other the earlier one stays.
            const twice = for (near[0..len]) |y| {
                if (y.ptr == x.ptr and y.from <= x.from and x.to <= y.to) break true;
            } else false;
            if (twice) {
                covered.set(i);
                continue;
            }
            var k: usize = 0;
            while (k < len) {
                const y = near[k];
                if (y.ptr == x.ptr and x.from <= y.from and y.to <= x.to) {
                    if (y.can_kill_earlier) covered.set(y.id);
                    len -= 1;
                    near[k] = near[len];
                } else k += 1;
            }
            if (len == near.len) {
                for (1..near.len) |s| near[s - 1] = near[s];
                len = near.len - 1;
            }
            near[len] = x;
            len += 1;
        }

        if (use_cfg) {
            exits[b_id].len = @intCast(len);
            for (0..len) |k| {
                var e = near[k];
                e.can_kill_earlier = false;
                exits[b_id].entries[k] = e;
            }
            exits[b_id].ready = true;
        }
    }
    return covered;
}

/// O(n) backward liveness DCE & dense compaction into a clean `std.MultiArrayList(Inst)`.
pub fn compactAndDce(
    allocator: Allocator,
    scratch: Allocator,
    func: *Function,
    local: Bitset,
    added: []const Added,
    canonical: []const ValueId,
    has_stack_alloc: bool,
    callees: ssa.CalleeFacts,
    callee_counts: []const u64,
    dom_opt: ?DomInfo,
    hot_cold_layout: bool,
    stats: *OptStats,
    trace: ?*Trace,
) !u32 {
    const orig_n = func.insts.len;
    const total_n = orig_n + added.len;

    const live = try Bitset.init(scratch, total_n);

    var worklist: ArrayListUnmanaged(ValueId) = .empty;
    try worklist.ensureTotalCapacity(scratch, total_n);

    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    const mark = struct {
        inline fn f(lv: Bitset, wl: *ArrayListUnmanaged(ValueId), canon: []const ValueId, v_in: ValueId) void {
            if (v_in == NONE or v_in >= lv.bit_len) return;
            var v = v_in;
            while (canon[v] != v) v = canon[v];
            if (!lv.testAndSet(v)) {
                wl.appendAssumeCapacity(v);
            }
        }
    }.f;

    // Slot ids and store ids are disjoint, so heads and links share one array.
    const links: []ValueId = if (has_stack_alloc) try scratch.alloc(ValueId, total_n) else &.{};
    @memset(links, NONE);
    const covered = try coveredLoads(scratch, func, added, canonical, dom_opt);
    // Keep potential traps observable even when their results are dead.
    for (0..orig_n) |i| {
        const op = ops[i];
        // Only dominator-scoped GVN redirects a call. Keep the original
        // trap or loop live even when all uses of its result disappear.
        if (op == .call) switch (ssa.Attributes.callOrder(callees, func, i)) {
            .free => continue,
            .repeat_only => if (canonical[i] != i) continue,
            .barrier => {},
        };
        const store_width: u32 = if (op.isStore()) op.accessWidth() else 0;
        if (store_width != 0 and
            has_stack_alloc and
            local.get(lhss[i]) and
            @as(u64, auxs[i]) + store_width <= lhss[lhss[i]])
        {
            links[i] = links[lhss[i]];
            links[lhss[i]] = @intCast(i);
        } else if (op.isSideEffecting() or switch (op) {
            .sfi_load8, .sfi_load64, .memchr, .peek128 => true,
            .load8, .load16, .load32, .load64, .load128 => blk: {
                if (covered.get(i)) break :blk false;
                const peeled = peelConstOffset(func, added, canonical, lhss[i], rhss[i]);
                const ptr = peeled.base;
                const width: u64 = op.accessWidth();
                if (ptr >= orig_n) break :blk true;
                const bound: u64 = switch (ops[ptr]) {
                    .stack_alloc => lhss[ptr],
                    .str_ptr => rhss[ptr],
                    else => break :blk true,
                };
                break :blk peeled.off > bound or width > bound - peeled.off;
            },
            .udiv, .urem, .sdiv => blk: {
                const rhs = canonical[rhss[i]];
                const divisor = if (rhs < orig_n) func.insts.get(rhs) else added[rhs - orig_n].inst;
                if (divisor.op != .const_u64 or divisor.constVal() == 0) break :blk true;
                if (op != .sdiv or divisor.constVal() != math.maxInt(u64)) break :blk false;
                const lhs = canonical[lhss[i]];
                const dividend = if (lhs < orig_n) func.insts.get(lhs) else added[lhs - orig_n].inst;
                break :blk dividend.op != .const_u64 or dividend.constVal() == 1 << 63;
            },
            else => false,
        }) {
            live.set(i);
            worklist.appendAssumeCapacity(@intCast(i));
        }
    }

    // Backward liveness flood in O(n).
    while (worklist.items.len > 0) {
        const id = worklist.pop().?;
        if (id >= orig_n) {
            const x = added[id - orig_n].inst;
            var inputs = x.directOperands();
            while (inputs.next()) |input| mark(live, &worklist, canonical, input.value);
            continue;
        }
        if (ops[id] == .load8 or
            ops[id] == .load16 or
            ops[id] == .load32 or
            ops[id] == .load64 or
            ops[id] == .load128)
        {
            const slot = lhss[id];
            if (has_stack_alloc and local.get(slot)) {
                var store = links[slot];
                links[slot] = NONE;
                while (store != NONE) : (store = links[store]) {
                    mark(live, &worklist, canonical, store);
                }
            }
        }
        switch (ops[id].operands()) {
            .pair => {
                mark(live, &worklist, canonical, lhss[id]);
                mark(live, &worklist, canonical, rhss[id]);
            },
            .triple => {
                mark(live, &worklist, canonical, lhss[id]);
                mark(live, &worklist, canonical, rhss[id]);
                mark(live, &worklist, canonical, auxs[id]);
            },
            .lhs => {
                mark(live, &worklist, canonical, lhss[id]);
            },
            .none => if (ops[id] == .phi) {
                for (func.phiArgsOf(id)) |inc| mark(live, &worklist, canonical, inc.value);
            },
            .arguments, .indirect => |kind| {
                if (kind == .indirect) mark(live, &worklist, canonical, auxs[id]);
                for (func.callArgsOf(id)) |a| mark(live, &worklist, canonical, a);
            },
        }
    }

    const layout: BlockOrder = if (hot_cold_layout)
        try computeHotColdBlockOrder(scratch, func, callees, callee_counts, dom_opt, false)
    else
        .{};
    if (layout.order.len != 0) stats.blocks_reordered += 1;
    return emitCompact(allocator, scratch, func, added, canonical, live, layout, trace);
}

/// Appends what a pass added, if anybody reads it.
fn place(to: *std.MultiArrayList(Inst), remap: []ValueId, live: Bitset, x: Inst, id: usize) void {
    if (!live.get(id)) return;
    remap[id] = @intCast(to.len);
    to.appendAssumeCapacity(x);
}

fn emitCompact(
    allocator: Allocator,
    scratch: Allocator,
    func: *Function,
    added: []const Added,
    canonical: []const ValueId,
    live: Bitset,
    layout: BlockOrder,
    trace: ?*Trace,
) !u32 {
    const orig_n = func.insts.len;
    const total_n = canonical.len;
    const ops = func.insts.items(.op);
    const live_count = live.popCount();
    const in_place = live_count == orig_n and added.len == 0 and layout.order.len == 0;
    if (in_place) {
        for (canonical, 0..) |v, i| {
            if (v != i) break;
        } else {
            if (trace) |t| try t.compact(func, &.{}, &.{});
            return 0;
        }
    }

    const remap: []ValueId = if (in_place) &.{} else try scratch.alloc(ValueId, total_n);
    @memset(remap, NONE);

    var new_insts: std.MultiArrayList(Inst) = .{};
    // With monotone source blocks and no insertions the write cursor
    // never passes unread instructions, even when whole runs die.
    const reuse = added.len == 0 and layout.order.len == 0 and ordered: {
        var end: usize = 0;
        for (func.blocks.items) |blk| {
            if (blk.inst_start < end) break :ordered false;
            end = blk.inst_end;
        }
        break :ordered true;
    };
    // Reordering needs disjoint input and output, but the final columns
    // usually fit the owned allocation. Stage those writes on the worker slab.
    const stage = !reuse and !in_place and live_count <= func.insts.capacity;
    const dest = if (stage) scratch else allocator;
    errdefer if (!in_place and !reuse) new_insts.deinit(dest);

    var new_phi_incomings: ArrayListUnmanaged(PhiIncoming) = .empty;
    errdefer new_phi_incomings.deinit(scratch);
    var new_call_args: ArrayListUnmanaged(ValueId) = .empty;
    errdefer new_call_args.deinit(scratch);
    if (in_place) {
        new_insts = func.insts;
    } else {
        if (reuse) {
            new_insts = func.insts;
            new_insts.len = 0;
        } else try new_insts.setCapacity(dest, live_count);
        if (func.phi_incomings.items.len > 0)
            try new_phi_incomings.ensureTotalCapacity(scratch, func.phi_incomings.items.len);
        if (func.call_args.items.len > 0)
            try new_call_args.ensureTotalCapacity(scratch, func.call_args.items.len);

        if (layout.order.len != 0) layout.apply(func);
        for (func.blocks.items, 0..) |*blk, b_idx| {
            const old_start = blk.inst_start;
            const old_end = blk.inst_end;
            const new_start: u32 = @intCast(new_insts.len);

            // Emit block header.
            new_insts.appendAssumeCapacity(func.insts.get(old_start));

            // Emit any live phis first (must immediately follow block header).
            var i: u32 = old_start + 1;
            while (i < old_end and ops[i] == .phi) : (i += 1) {
                if (!live.get(i)) continue;
                const new_id: ValueId = @intCast(new_insts.len);
                remap[i] = new_id;
                new_insts.appendAssumeCapacity(func.insts.get(i));
            }

            // In block 0, emit any live hoisted constants right after phis so they dominate all blocks.
            if (b_idx == 0) {
                for (added, orig_n..) |x, id| if (x.before == NONE) place(&new_insts, remap, live, x.inst, id);
            }
            // The walk went through the block in order, so what it added there stands in order.
            var next: usize = for (added, 0..) |x, k| {
                if (x.before != NONE and x.before >= old_start and x.before < old_end) break k;
            } else added.len;

            // Emit remaining live body instructions.
            while (i < old_end) : (i += 1) {
                while (next < added.len and (added[next].before == NONE or added[next].before == i)) : (next += 1) {
                    if (added[next].before == i) place(&new_insts, remap, live, added[next].inst, orig_n + next);
                }
                if (!live.get(i)) continue;
                const new_id: ValueId = @intCast(new_insts.len);
                remap[i] = new_id;
                new_insts.appendAssumeCapacity(func.insts.get(i));
            }

            blk.inst_start = new_start;
            blk.inst_end = @intCast(new_insts.len);
        }
    }
    // Remap all operand references in the compacted instruction stream.
    const resolveNew = struct {
        inline fn f(canon: []const ValueId, map: []const ValueId, v_in: ValueId) ValueId {
            if (v_in == NONE) return NONE;
            var v = v_in;
            while (canon[v] != v) v = canon[v];
            return if (map.len == 0) v else map[v];
        }
    }.f;

    const n_ops = new_insts.items(.op);
    const n_lhss = new_insts.items(.lhs);
    const n_rhss = new_insts.items(.rhs);
    const n_auxs = new_insts.items(.aux);

    for (0..new_insts.len) |idx| {
        switch (n_ops[idx]) {
            .block, .phi, .jump => n_auxs[idx] = layout.map(n_auxs[idx]),
            .branch, .unwind => {
                n_auxs[idx] = layout.map(n_auxs[idx]);
                n_rhss[idx] = layout.map(n_rhss[idx]);
            },
            else => {},
        }
        switch (n_ops[idx].operands()) {
            .pair => {
                n_lhss[idx] = resolveNew(canonical, remap, n_lhss[idx]);
                n_rhss[idx] = resolveNew(canonical, remap, n_rhss[idx]);
            },
            .triple => {
                n_lhss[idx] = resolveNew(canonical, remap, n_lhss[idx]);
                n_rhss[idx] = resolveNew(canonical, remap, n_rhss[idx]);
                n_auxs[idx] = resolveNew(canonical, remap, n_auxs[idx]);
            },
            .lhs => {
                n_lhss[idx] = resolveNew(canonical, remap, n_lhss[idx]);
            },
            .none => if (n_ops[idx] == .phi) {
                const old_start = n_lhss[idx];
                const count = n_rhss[idx];
                if (in_place) {
                    for (func.phi_incomings.items[old_start .. old_start + count]) |*inc| {
                        inc.value = resolveNew(canonical, remap, inc.value);
                    }
                    continue;
                }
                const new_start: u32 = @intCast(new_phi_incomings.items.len);
                for (func.phi_incomings.items[old_start .. old_start + count]) |inc| {
                    try new_phi_incomings.append(scratch, .{
                        .block = layout.map(inc.block),
                        .value = resolveNew(canonical, remap, inc.value),
                    });
                }
                n_lhss[idx] = new_start;
            },
            .arguments, .indirect => |kind| {
                if (kind == .indirect) n_auxs[idx] = resolveNew(canonical, remap, n_auxs[idx]);
                const old_start = n_lhss[idx];
                const argc = n_rhss[idx];
                if (in_place) {
                    for (func.call_args.items[old_start .. old_start + argc]) |*arg| {
                        arg.* = resolveNew(canonical, remap, arg.*);
                    }
                    continue;
                }
                const new_start: u32 = @intCast(new_call_args.items.len);
                for (func.call_args.items[old_start .. old_start + argc]) |a| {
                    try new_call_args.append(scratch, resolveNew(canonical, remap, a));
                }
                n_lhss[idx] = new_start;
            },
        }
    }

    if (in_place) {
        if (trace) |t| try t.compact(func, &.{}, &.{});
        return 0;
    }
    const removed: u32 = if (orig_n > new_insts.len) @intCast(orig_n - new_insts.len) else 0;

    // Repeated ranges can expand a side table. Reserve both before
    // publishing either, then copy back into the existing owned buffers.
    try func.phi_incomings.ensureTotalCapacity(allocator, new_phi_incomings.items.len);
    try func.call_args.ensureTotalCapacity(allocator, new_call_args.items.len);
    if (stage) {
        func.insts.len = new_insts.len;
        inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |field| {
            @memcpy(func.insts.items(field), new_insts.items(field));
        }
        new_insts.deinit(scratch);
    } else {
        if (!reuse) func.insts.deinit(allocator);
        func.insts = new_insts;
    }
    func.phi_incomings.clearRetainingCapacity();
    func.phi_incomings.appendSliceAssumeCapacity(new_phi_incomings.items);
    func.call_args.clearRetainingCapacity();
    func.call_args.appendSliceAssumeCapacity(new_call_args.items);
    new_phi_incomings.deinit(scratch);
    new_call_args.deinit(scratch);

    if (trace) |t| try t.compact(func, remap, layout.inverse);
    return removed;
}

test "layout puts a call made on reaching an index after the normal loop" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "guarded_call", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const slow = try b.createBlock();
    const step = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const at = try b.param(0);
    const end = try b.param(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.branch(try b.cmp(.cmp_eq, i, at), slow, step);
    b.switchToBlock(slow);
    _ = try b.call(0, .u64, &.{ i, end });
    try b.jump(step);
    b.switchToBlock(step);
    const next = try b.add(i, try b.constU64(1));
    try b.writeVar(0, step, next);
    try b.branch(try b.cmp(.cmp_ult, next, end), head, exit);
    b.switchToBlock(exit);
    try b.ret(next);
    var f = try b.finish();
    defer f.deinit(a);
    // DCE can see a pending branch condition or operand before compaction.
    const lhs = f.insts.items(.lhs);
    const branch = f.blocks.items[head].inst_end - 1;
    const cmp = lhs[branch];
    const old = lhs[cmp];
    try t.expect(guardedCall(&f, slow));
    lhs[branch] = @intCast(f.insts.len);
    try t.expect(!guardedCall(&f, slow));
    lhs[branch] = cmp;
    lhs[cmp] = @intCast(f.insts.len);
    try t.expect(!guardedCall(&f, slow));
    lhs[cmp] = old;
    _ = try orderHotColdBlocks(a, &f, &.{});
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(@as(BlockId, 2), f.terminator(1).aux);
    try t.expectEqual(@as(BlockId, 1), f.terminator(2).rhs);
    try t.expectEqual(ssa.Op.call, f.insts.items(.op)[f.bodyOf(f.terminator(1).rhs)]);
    try t.expect(!try orderHotColdBlocks(a, &f, &.{}));
}

test "a load that nobody reads goes where another one fails for it" {
    const t = std.testing;
    const a = t.allocator;
    const Between = enum { nothing, store, call, division };
    for ([_]Between{ .nothing, .store, .call, .division }) |between| {
        for ([_]bool{ false, true }) |wide_first| {
            var b = try ssa.SsaBuilder.init(a, "covered", &.{ .ptr, .ptr, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const p = try b.param(0);
            const q = try b.param(1);
            const x = try b.param(2);
            var wide: ValueId = NONE;
            if (wide_first) wide = try b.load64(p, 8);
            // The one at 12 is covered by `wide` alone. The one at 8 is also covered by the one at 4, which reaches
            // past `wide`.
            if (!wide_first) {
                for ([_]u32{ 8, 12 }) |at| {
                    _ = try b.load32(p, at);
                }
            }
            if (!wide_first) _ = try b.load64(p, 4);
            switch (between) {
                .nothing => {},
                .store => try b.store64(q, x, 0),
                .call => _ = try b.call(0, .u64, &.{p}),
                .division => _ = try b.binop(.udiv, .u64, x, x),
            }
            if (!wide_first) wide = try b.load64(p, 8);
            if (wide_first) {
                for ([_]u32{ 8, 12 }) |at| {
                    _ = try b.load32(p, at);
                }
            }
            if (wide_first) _ = try b.load64(p, 4);
            _ = try b.load8(q, 8);
            try b.ret(wide);
            var f = try b.finish();
            defer f.deinit(a);
            _ = try @import("pipeline.zig").optimizeFunc(a, &f);
            const ops = f.insts.items(.op);
            // When `wide` already ran before a plain store or local division, `[p+8, p+16)` is already
            // proven readable (neither can unmap memory), so the later dead `load32(p, 12)` is eliminated;
            // an earlier dead `load32(p, 12)` before a store/division or anything across a `call` stays.
            const expect_load32: usize = if (between == .nothing or
                (wide_first and (between == .store or between == .division)))
                0
            else
                1;
            try t.expectEqual(expect_load32, mem.countScalar(ssa.Op, ops, .load32));
            try t.expectEqual(2, mem.countScalar(ssa.Op, ops, .load64));
            try t.expectEqual(1, mem.countScalar(ssa.Op, ops, .load8));
        }
    }
}

test "of loads that nobody reads and that take the same bytes one is left" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "same", &.{.ptr}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    for (0..3) |_| _ = try b.load32(p, 4);
    try b.ret(try b.constU64(0));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try @import("pipeline.zig").optimizeFunc(a, &f);
    try t.expectEqual(1, mem.countScalar(ssa.Op, f.insts.items(.op), .load32));
}

test "layout sinks noreturn callee blocks and keeps checked loop hot blocks contiguous" {
    const t = std.testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    // Callee marked `noreturn_` only (not `.cold`), simulating a panic/overflow abort handler.
    const abort_id = try m.addFunction(a, .{
        .name = "abort_overflow",
        .param_count = 1,
        .param_types = blk: {
            var pt: [ssa.MAX_PARAMS]ssa.IrType = undefined;
            pt[0] = .u64;
            break :blk pt;
        },
        .attrs = .{ .noreturn_ = true },
    });
    var b = try ssa.SsaBuilder.init(a, "checked_sum", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const check = try b.createBlock();
    const panic_blk = try b.createBlock();
    const step = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), check, exit);
    b.switchToBlock(check);
    const next_sum = try b.add(sum, i);
    try b.branch(try b.cmp(.cmp_ult, next_sum, sum), panic_blk, step);
    b.switchToBlock(panic_blk);
    _ = try b.call(abort_id, .u64, &.{i});
    try b.ret(try b.constU64(0));
    b.switchToBlock(step);
    try b.writeVar(0, step, try b.add(i, try b.constU64(1)));
    try b.writeVar(1, step, next_sum);
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(sum);
    var f = try b.finish();
    defer f.deinit(a);

    const facts = [_]ssa.Attributes{.{ .noreturn_ = true }};
    try t.expect(try orderHotColdBlocks(a, &f, &facts));
    try ssa.validateFunc(a, &f, &m);
    // Hot order: 0 (entry), 1 (head), 2 (check), 3 (step), 4 (exit), 5 (panic_blk at tail).
    try t.expectEqual(@as(BlockId, 2), f.terminator(1).rhs);
    try t.expectEqual(@as(BlockId, 4), f.terminator(1).aux);
    try t.expectEqual(@as(BlockId, 5), f.terminator(2).rhs);
    try t.expectEqual(@as(BlockId, 3), f.terminator(2).aux);
    try t.expectEqual(@as(BlockId, 1), f.terminator(3).aux);
    try t.expectEqual(ssa.Op.ret, f.terminator(4).op);
    try t.expect(callsRareCallee(&f, 5, &facts));
    try t.expect(!try orderHotColdBlocks(a, &f, &facts));
}

test "ext-tsp orders hot loop fallthrough chain before slower call arm and cold tail" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "loop_hot_chain", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const call_arm = try b.createBlock();
    const fast_arm = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    const trap_blk = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    const k = try b.param(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.branch(try b.cmp(.cmp_eq, n, try b.constU64(0)), trap_blk, head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    // Deliberately put the slower call-containing arm on rhs (true) and the hot call-free arm on aux (false).
    try b.branch(try b.cmp(.cmp_eq, i, k), call_arm, fast_arm);
    b.switchToBlock(call_arm);
    const r0 = try b.call(0, .u64, &.{i});
    try b.writeVar(1, call_arm, r0);
    try b.jump(latch);
    b.switchToBlock(fast_arm);
    try b.writeVar(1, fast_arm, try b.add(i, try b.constU64(1)));
    try b.jump(latch);
    b.switchToBlock(latch);
    const next = try b.readVar(1, latch);
    try b.writeVar(0, latch, next);
    try b.branch(try b.cmp(.cmp_ult, next, n), head, exit);
    b.switchToBlock(exit);
    try b.ret(next);
    b.switchToBlock(trap_blk);
    try b.trap();
    var f = try b.finish();
    defer f.deinit(a);

    try t.expect(try orderHotColdBlocks(a, &f, &.{}));
    try ssa.validateFunc(a, &f, null);
    // Ext-TSP chains all 4 loop blocks (`fast_arm -> latch -> head -> call_arm`) into 3 consecutive
    // fallthrough edges (1 taken branch/iter on both arms), with `trap` strictly at the tail.
    const head_new = f.terminator(0).aux;
    const fast_new = f.terminator(head_new).aux;
    const call_new = f.terminator(head_new).rhs;
    const latch_new = f.terminator(fast_new).aux;
    try t.expectEqual(fast_new + 1, latch_new);
    try t.expectEqual(latch_new + 1, head_new);
    try t.expectEqual(head_new + 1, call_new);
    // Cold trap block must be at the tail (block 6).
    try t.expectEqual(ssa.Op.trap, f.terminator(6).op);
    try t.expect(!try orderHotColdBlocks(a, &f, &.{}));
}

test "ext-tsp respects PGO callee profile counts when choosing fallthrough arm" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |second_hotter| {
        var b = try ssa.SsaBuilder.init(a, "pgo_branch", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const arm_a = try b.createBlock();
        const arm_b = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(x, arm_a, arm_b);
        b.switchToBlock(arm_a);
        try b.writeVar(0, arm_a, try b.call(0, .u64, &.{x}));
        try b.jump(join);
        b.switchToBlock(arm_b);
        try b.writeVar(0, arm_b, try b.call(1, .u64, &.{x}));
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));
        var f = try b.finish();
        defer f.deinit(a);

        const counts = if (second_hotter) [_]u64{ 5, 5000 } else [_]u64{ 5000, 5 };
        _ = try orderHotColdBlocksWithProfile(a, &f, &.{}, &counts);
        try ssa.validateFunc(a, &f, null);
        // The hotter callee's arm must become block 1 (fallthrough after entry) and fall through into join (block 2).
        const expected_callee: u32 = if (second_hotter) 1 else 0;
        const hot_call = f.insts.get(f.bodyOf(1));
        try t.expectEqual(ssa.Op.call, hot_call.op);
        try t.expectEqual(expected_callee, hot_call.aux);
        try t.expectEqual(@as(BlockId, 2), f.terminator(1).aux);
        try t.expectEqual(ssa.Op.ret, f.terminator(2).op);
        try t.expect(!try orderHotColdBlocksWithProfile(a, &f, &.{}, &counts));
    }
}

test "ext-tsp large-CFG cap falls back cleanly while preserving entry and cold tail" {
    const t = std.testing;
    const a = t.allocator;
    const n_hot = max_ext_tsp_blocks + 8;
    var b = try ssa.SsaBuilder.init(a, "large_cfg", &.{.u64}, .u64);
    defer b.deinit();
    const blks = try a.alloc(BlockId, n_hot + 1);
    defer a.free(blks);
    for (blks) |*slot| slot.* = try b.createBlock();
    const trap_id = blks[1];
    b.switchToBlock(blks[0]);
    const x = try b.param(0);
    try b.branch(x, trap_id, blks[2]);
    b.switchToBlock(trap_id);
    try b.trap();
    for (2..n_hot) |idx| {
        b.switchToBlock(blks[idx]);
        try b.jump(blks[idx + 1]);
    }
    b.switchToBlock(blks[n_hot]);
    try b.ret(x);
    var f = try b.finish();
    defer f.deinit(a);

    try t.expect(try orderHotColdBlocks(a, &f, &.{}));
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(ssa.Op.branch, f.terminator(0).op);
    try t.expectEqual(ssa.Op.trap, f.terminator(@intCast(n_hot)).op);
    try t.expect(!try orderHotColdBlocks(a, &f, &.{}));
}

test "ext-tsp keeps result-style call chain contiguous and function epilogue outside loop" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "result_chain", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const c1 = try b.createBlock();
    const e1 = try b.createBlock();
    const c2 = try b.createBlock();
    const e2 = try b.createBlock();
    const c3 = try b.createBlock();
    const e3 = try b.createBlock();
    const c4 = try b.createBlock();
    const e4 = try b.createBlock();
    const ok_join = try b.createBlock();
    const err_blk = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const n = try b.param(0);
    const zero = try b.constU64(0);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.jump(head);

    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), c1, exit);

    const calls = [_]BlockId{ c1, c2, c3, c4 };
    const errs = [_]BlockId{ e1, e2, e3, e4 };
    const nexts = [_]BlockId{ c2, c3, c4, ok_join };
    var v = acc;
    for (calls, errs, nexts) |cb, eb, nb| {
        b.switchToBlock(cb);
        v = try b.call(0, .u64, &.{ v, i });
        try b.branch(try b.cmp(.cmp_eq, v, zero), nb, eb);
        b.switchToBlock(eb);
        try b.writeVar(2, eb, v);
        try b.jump(err_blk);
    }

    b.switchToBlock(ok_join);
    try b.writeVar(3, ok_join, try b.add(acc, v));
    try b.jump(latch);

    b.switchToBlock(err_blk);
    try b.writeVar(3, err_blk, try b.add(acc, try b.readVar(2, err_blk)));
    try b.jump(latch);

    b.switchToBlock(latch);
    try b.writeVar(0, latch, try b.add(i, try b.constU64(1)));
    try b.writeVar(1, latch, try b.readVar(3, latch));
    try b.jump(head);

    b.switchToBlock(exit);
    try b.ret(acc);

    var f = try b.finish();
    defer f.deinit(a);

    _ = try orderHotColdBlocks(a, &f, &.{});
    try ssa.validateFunc(a, &f, null);
    // Find the loop header (reached from entry) and verify the entire 4-call Ok chain is contiguous.
    const head_new = f.terminator(0).aux;
    const c1_new = f.terminator(head_new).rhs;
    const exit_new = f.terminator(head_new).aux;
    const c2_new = f.terminator(c1_new).rhs;
    const c3_new = f.terminator(c2_new).rhs;
    const c4_new = f.terminator(c3_new).rhs;
    try t.expectEqual(head_new + 1, c1_new);
    try t.expectEqual(c1_new + 1, c2_new);
    try t.expectEqual(c2_new + 1, c3_new);
    try t.expectEqual(c3_new + 1, c4_new);
    // The `ret` epilogue must never be placed inside the loop chain.
    try t.expectEqual(ssa.Op.ret, f.terminator(exit_new).op);
    try t.expect(exit_new > c4_new);
    try t.expect(!try orderHotColdBlocks(a, &f, &.{}));
}

test "ext-tsp keeps continuing arm fallthrough for sentinel equality and early return" {
    const t = std.testing;
    const a = t.allocator;
    // Case 1: Both arms return, `cmp_eq(x, u64::MAX)` predicts the non-sentinel arm as fallthrough.
    {
        var b = try ssa.SsaBuilder.init(a, "sentinel_ret", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const err_ret = try b.createBlock();
        const ok_ret = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(math.maxInt(u64))), err_ret, ok_ret);
        b.switchToBlock(err_ret);
        try b.ret(try b.constU64(1));
        b.switchToBlock(ok_ret);
        try b.ret(try b.add(x, try b.constU64(7)));
        var f = try b.finish();
        defer f.deinit(a);

        try t.expect(try orderHotColdBlocks(a, &f, &.{}));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(BlockId, 1), f.terminator(0).aux);
        try t.expectEqual(@as(BlockId, 2), f.terminator(0).rhs);
        try t.expect(!try orderHotColdBlocks(a, &f, &.{}));
    }
    // Case 2: `cmp_eq(x, 0)` early return vs continuing multi-block computation.
    {
        var b = try ssa.SsaBuilder.init(a, "zero_early_ret", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const early_ret = try b.createBlock();
        const step = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(0)), early_ret, step);
        b.switchToBlock(early_ret);
        try b.ret(try b.constU64(0));
        b.switchToBlock(step);
        const y = try b.add(x, try b.constU64(3));
        try b.jump(done);
        b.switchToBlock(done);
        try b.ret(y);
        var f = try b.finish();
        defer f.deinit(a);

        try t.expect(try orderHotColdBlocks(a, &f, &.{}));
        try ssa.validateFunc(a, &f, null);
        // Continuing path `entry -> step -> done` is laid out first; `early_ret` moves to block 3.
        try t.expectEqual(@as(BlockId, 1), f.terminator(0).aux);
        try t.expectEqual(@as(BlockId, 2), f.terminator(1).aux);
        try t.expectEqual(@as(BlockId, 3), f.terminator(0).rhs);
        try t.expectEqual(ssa.Op.ret, f.terminator(3).op);
        try t.expect(!try orderHotColdBlocks(a, &f, &.{}));
    }
}

test "ext-tsp keeps self-loop latch adjacent to its exit for branch inversion" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "self_loop_exit", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const outer = try b.createBlock();
    const detour = try b.createBlock();
    const inner = try b.createBlock();
    const inner_exit = try b.createBlock();
    const done = try b.createBlock();

    b.switchToBlock(entry);
    const n = try b.param(0);
    const m = try b.param(1);
    const zero = try b.constU64(0);
    try b.writeVar(0, entry, zero);
    try b.jump(outer);

    b.switchToBlock(outer);
    const k = try b.readVar(0, outer);
    try b.writeVar(1, outer, zero);
    try b.branch(try b.cmp(.cmp_eq, k, try b.constU64(1)), detour, inner);

    b.switchToBlock(detour);
    _ = try b.call(0, .u64, &.{k});
    try b.writeVar(1, detour, zero);
    try b.jump(inner);

    b.switchToBlock(inner);
    const j = try b.readVar(1, inner);
    const j_next = try b.add(j, try b.constU64(1));
    try b.writeVar(1, inner, j_next);
    try b.branch(try b.cmp(.cmp_ult, j_next, m), inner, inner_exit);

    b.switchToBlock(inner_exit);
    const k_next = try b.add(k, try b.constU64(1));
    try b.writeVar(0, inner_exit, k_next);
    try b.branch(try b.cmp(.cmp_ult, k_next, n), outer, done);

    b.switchToBlock(done);
    try b.ret(k_next);

    var f = try b.finish();
    defer f.deinit(a);

    _ = try orderHotColdBlocks(a, &f, &.{});
    try ssa.validateFunc(a, &f, null);
    // Find the inner self-loop block (`term.rhs == self`) and verify its exit immediately follows it.
    var self_loop: ?BlockId = null;
    for (0..f.blocks.items.len) |idx| {
        const bid: BlockId = @intCast(idx);
        const term = f.terminator(bid);
        if (term.op == .branch and term.rhs == bid) {
            self_loop = bid;
            break;
        }
    }
    try t.expect(self_loop != null);
    const inner_new = self_loop.?;
    try t.expectEqual(inner_new + 1, f.terminator(inner_new).aux);
    try t.expect(!try orderHotColdBlocks(a, &f, &.{}));
}

test "ext-tsp PGO counts override early-return and sentinel equality heuristics" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "pgo_early_ret", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const hot_ret = try b.createBlock();
    const cold_cont = try b.createBlock();
    const cold_done = try b.createBlock();

    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(math.maxInt(u64))), hot_ret, cold_cont);
    b.switchToBlock(hot_ret);
    try b.ret(try b.call(0, .u64, &.{x}));
    b.switchToBlock(cold_cont);
    const y = try b.call(1, .u64, &.{x});
    try b.jump(cold_done);
    b.switchToBlock(cold_done);
    try b.ret(y);

    var f = try b.finish();
    defer f.deinit(a);

    // Without PGO, static heuristics place `cold_cont` at block 1; with PGO, `hot_ret` wins.
    const counts = [_]u64{ 5000, 5 };
    _ = try orderHotColdBlocksWithProfile(a, &f, &.{}, &counts);
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(@as(BlockId, 1), f.terminator(0).rhs);
    try t.expectEqual(ssa.Op.ret, f.terminator(1).op);
    try t.expect(!try orderHotColdBlocksWithProfile(a, &f, &.{}, &counts));
}

test "ext-tsp keeps cold and unwind calls in cold tail while normal calls stay hot" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "cold_vs_normal_call", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const cold_arm = try b.createBlock();
    const normal_arm = try b.createBlock();
    const join = try b.createBlock();

    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.branch(x, cold_arm, normal_arm);
    b.switchToBlock(cold_arm);
    try b.writeVar(0, cold_arm, try b.call(0, .u64, &.{x}));
    try b.jump(join);
    b.switchToBlock(normal_arm);
    try b.writeVar(0, normal_arm, try b.call(1, .u64, &.{x}));
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));

    var f = try b.finish();
    defer f.deinit(a);

    const facts = [_]ssa.Attributes{ .{ .cold = true }, .{} };
    try t.expect(try orderHotColdBlocks(a, &f, &facts));
    try ssa.validateFunc(a, &f, null);
    // Normal call arm stays hot at block 1 -> join at block 2; cold call moves to tail (block 3).
    try t.expectEqual(@as(BlockId, 1), f.terminator(0).aux);
    try t.expectEqual(@as(BlockId, 2), f.terminator(1).aux);
    try t.expectEqual(ssa.Op.ret, f.terminator(2).op);
    try t.expect(f.isColdBlock(3, &facts));
    try t.expect(!try orderHotColdBlocks(a, &f, &facts));
}

test "ext-tsp sinks 0-sample callee arm to cold tail in sampled callers without moving unconditional setup" {
    const t = std.testing;
    const a = t.allocator;

    // 1. Hot caller branching between hot computation and a 0-sample callee arm sinks the 0-sample arm last.
    {
        var b = try ssa.SsaBuilder.init(a, "pgo_zero_tail", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const zero_arm = try b.createBlock();
        const hot_arm = try b.createBlock();
        const join = try b.createBlock();

        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(x, zero_arm, hot_arm);
        b.switchToBlock(zero_arm);
        try b.writeVar(0, zero_arm, try b.call(0, .u64, &.{x}));
        try b.jump(join);
        b.switchToBlock(hot_arm);
        try b.writeVar(0, hot_arm, try b.add(x, try b.constU64(7)));
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));

        var f = try b.finish();
        defer f.deinit(a);
        f.profile_count = 2000;
        const counts = [_]u64{0};
        _ = try orderHotColdBlocksWithProfile(a, &f, &.{}, &counts);
        try ssa.validateFunc(a, &f, null);
        // Hot arm at block 1 -> join at block 2; 0-sample arm sunk to block 3.
        try t.expectEqual(@as(BlockId, 1), f.terminator(0).aux);
        try t.expectEqual(@as(BlockId, 2), f.terminator(1).aux);
        try t.expectEqual(ssa.Op.ret, f.terminator(2).op);
        try t.expectEqual(ssa.Op.call, f.insts.get(f.bodyOf(3)).op);
        try t.expect(!try orderHotColdBlocksWithProfile(a, &f, &.{}, &counts));
    }

    // 2. Unconditional 0-sample setup before a hot loop stays ahead of the loop.
    {
        var b = try ssa.SsaBuilder.init(a, "pgo_setup_loop", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const setup = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.jump(setup);
        b.switchToBlock(setup);
        const y = try b.call(0, .u64, &.{x});
        try b.jump(loop);
        b.switchToBlock(loop);
        try b.branch(y, loop, exit);
        b.switchToBlock(exit);
        try b.ret(y);

        var f = try b.finish();
        defer f.deinit(a);
        f.profile_count = 2000;
        const counts = [_]u64{0};
        _ = try orderHotColdBlocksWithProfile(a, &f, &.{}, &counts);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(BlockId, 1), f.terminator(0).aux);
        try t.expectEqual(ssa.Op.call, f.insts.get(f.bodyOf(1)).op);
    }
}

test "compactAndDce eliminates dead loads across plain stores, single-pred edges, and const-offset stack slots" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const runDce = struct {
        fn go(al: Allocator, f: *Function) !usize {
            const n = f.insts.len;
            const canon = try al.alloc(ValueId, n);
            for (canon, 0..) |*c, i| c.* = @intCast(i);
            const local = try Bitset.init(al, n);
            const dom = try ssa.computeDominators(al, f);
            var stats: OptStats = .{};
            _ = try compactAndDce(al, al, f, local, &.{}, canon, false, &.{}, &.{}, dom, false, &stats, null);
            var loads: usize = 0;
            for (f.insts.items(.op)) |op| {
                switch (op) {
                    .load8, .load16, .load32, .load64, .load128 => loads += 1,
                    else => {},
                }
            }
            return loads;
        }
    }.go;

    // 1. Dead load from `add(stack_alloc(24), 8) + 8` is in-bounds and removed; out-of-bounds `+ 16` stays.
    {
        var b = try ssa.SsaBuilder.init(a, "stack_off", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const slot = try b.stackAlloc(24, 8);
        const p_in = try b.add(slot, try b.constU64(8));
        _ = try b.load64(p_in, 8); // [16, 24) in bounds -> removed
        const p_oob = try b.add(slot, try b.constU64(20));
        _ = try b.load64(p_oob, 0); // [20, 28) out of bounds -> kept
        try b.ret(try b.constU64(1));
        var f = try b.finish();
        try t.expectEqual(@as(usize, 1), try runDce(a, &f));
    }

    // 2. Earlier load covers later dead load across a plain `store64` AND across a single-predecessor branch,
    //    but a `call` clears coverage so a dead load after `call` is preserved.
    {
        var b = try ssa.SsaBuilder.init(a, "store_and_branch", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const arm = try b.createBlock();
        const other = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const q = try b.param(1);
        const cond = try b.param(2);
        const v0 = try b.load64(p, 8);
        try b.store64(q, v0, 0);
        _ = try b.load64(try b.add(p, try b.constU64(8)), 0); // covered by `v0` across store -> removed
        try b.branch(cond, arm, other);
        b.switchToBlock(arm);
        _ = try b.load32(p, 12); // single-pred covered by `v0` ([8,16)) -> removed
        _ = try b.call(0, .u64, &.{v0});
        _ = try b.load64(p, 8); // after call -> MUST stay
        try b.ret(v0);
        b.switchToBlock(other);
        try b.ret(v0);
        var f = try b.finish();
        try t.expectEqual(@as(usize, 2), try runDce(a, &f));
    }

    // 3. Negative control: an earlier dead load before a plain store must NOT be killed by a later load.
    {
        var b = try ssa.SsaBuilder.init(a, "no_kill_before_store", &.{ .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const q = try b.param(1);
        _ = try b.load32(p, 0); // dead before store -> must stay to preserve trap-before-store order
        try b.store64(q, try b.constU64(7), 0);
        const v = try b.load64(p, 0); // wider live load after store
        try b.ret(v);
        var f = try b.finish();
        try t.expectEqual(@as(usize, 2), try runDce(a, &f));
    }
}
