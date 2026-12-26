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

fn coldBlocks(
    scratch: Allocator,
    func: *const Function,
    callees: ssa.CalleeFacts,
    rpo: []const BlockId,
    queue: []BlockId,
    sink_returns: bool,
    depth: []const u32,
) !Bitset {
    const blocks = func.blocks.items;
    const cold = try Bitset.init(scratch, blocks.len);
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
    if (!seeded) return cold;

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
    @memset(cold.words, std.math.maxInt(u64));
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

fn computeHotColdBlockOrder(
    scratch: Allocator,
    func: *const Function,
    callees: ssa.CalleeFacts,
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
    try ssa.loopDepths(scratch, func, order, loop_depth);
    const cold = try coldBlocks(scratch, func, callees, rpo, order, sink_returns, loop_depth);
    var has_loop = false;
    for (loop_depth) |d| {
        if (d > 0) {
            has_loop = true;
            break;
        }
    }
    if (has_loop or cold.popCount() != 0) {
        const loop_rpo = try scratch.alloc(BlockId, n);
        const loop_nums = try scratch.alloc(u32, n);
        const len = try computeLoopRpo(scratch, func, cold, loop_depth, loop_rpo, loop_nums);
        rpo = loop_rpo[0..len];
        nums = loop_nums;
    }
    var cursor: usize = 0;
    for ([_]bool{ false, true }) |tail| {
        for (rpo) |b| {
            if (cold.get(b) != tail) continue;
            order[cursor] = b;
            cursor += 1;
        }
    }
    for (nums, 0..) |num, b| {
        if (num != NONE) continue;
        order[cursor] = @intCast(b);
        cursor += 1;
    }
    var changed = false;
    for (order, 0..) |b, i| {
        inverse[b] = @intCast(i);
        changed = changed or b != i;
    }
    return if (changed) .{ .order = order, .inverse = inverse } else .{};
}

pub fn orderHotColdBlocks(allocator: Allocator, func: *Function, callees: ssa.CalleeFacts) !bool {
    return orderBlocks(allocator, func, callees, false);
}

/// In a state cycle a return executes at most once per activation.
/// Keep paths that can take another transition together in RPO.
pub fn orderBlocks(allocator: Allocator, func: *Function, callees: ssa.CalleeFacts, sink_returns: bool) !bool {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const scratch = arena.allocator();
    const layout = try computeHotColdBlockOrder(scratch, func, callees, null, sink_returns);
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

/// The loads that another load of their block stands for if nobody reads them. A load whose result is dead may still
/// fail, and that has to stay. It fails only where one of the same address that takes all of its bytes fails too, and
/// between the two is nothing that anyone sees.
fn coveredLoads(scratch: Allocator, func: *const Function, canonical: []const ValueId) !Bitset {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const covered = try Bitset.init(scratch, ops.len);
    const Near = struct { ptr: ValueId, from: u64, to: u64, id: ValueId };
    for (func.blocks.items) |block| {
        var near: [8]Near = undefined;
        var len: usize = 0;
        for (block.inst_start..block.inst_end) |i| {
            const op = ops[i];
            switch (op) {
                .load8, .load16, .load32, .load64, .load128 => {},
                .memchr, .peek128, .sfi_load8, .sfi_load64, .udiv, .sdiv, .urem => {
                    len = 0;
                    continue;
                },
                else => {
                    if (op.isSideEffecting()) len = 0;
                    continue;
                },
            }
            const x: Near = .{
                .ptr = canonical[lhss[i]],
                .from = rhss[i],
                .to = @as(u64, rhss[i]) + op.accessWidth(),
                .id = @intCast(i),
            };
            // Of two that cover each other the first one stays. So one is left of any number of them.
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
                    covered.set(y.id);
                    len -= 1;
                    near[k] = near[len];
                } else k += 1;
            }
            if (len == near.len) len = 0;
            near[len] = x;
            len += 1;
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
    const covered = try coveredLoads(scratch, func, canonical);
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
                const ptr = canonical[lhss[i]];
                const width: u32 = op.accessWidth();
                if (ptr >= orig_n) break :blk true;
                if (ops[ptr] == .stack_alloc) break :blk @as(u64, rhss[i]) + width > lhss[ptr];
                if (ops[ptr] == .str_ptr) break :blk @as(u64, rhss[i]) + width > rhss[ptr];
                break :blk true;
            },
            .udiv, .urem, .sdiv => blk: {
                const rhs = canonical[rhss[i]];
                const divisor = if (rhs < orig_n) func.insts.get(rhs) else added[rhs - orig_n].inst;
                if (divisor.op != .const_u64 or divisor.constVal() == 0) break :blk true;
                if (op != .sdiv or divisor.constVal() != std.math.maxInt(u64)) break :blk false;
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
            if (x.op != .const_u64) for ([_]ValueId{ x.lhs, x.rhs }) |v| mark(live, &worklist, canonical, v);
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
        try computeHotColdBlockOrder(scratch, func, callees, dom_opt, false)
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
            try t.expectEqual(@as(usize, if (between == .nothing) 0 else 1), mem.countScalar(ssa.Op, ops, .load32));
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
