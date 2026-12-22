const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const l1 = @import("../../l1_frontier.zig");
const Inst = ssa.Inst;
const Function = ssa.Function;
const Module = ssa.Module;
const PhiIncoming = ssa.PhiIncoming;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const DomInfo = @import("dom.zig").DomInfo;
const computeRpo = @import("dom.zig").computeRpo;
const OptStats = @import("driver.zig").OptStats;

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

fn computeHotColdBlockOrder(scratch: Allocator, func: *const Function, module_opt: ?*const Module, dom_opt: ?DomInfo) !BlockOrder {
    const n = func.blocks.items.len;
    if (n < 2) return .{};
    const order = try scratch.alloc(BlockId, n);
    const inverse = try scratch.alloc(BlockId, n);
    const nums = if (dom_opt) |dom| dom.rpo_num else inverse;
    const rpo = if (dom_opt) |dom| dom.rpo_order else blk: {
        const ids = try scratch.alloc(BlockId, n);
        const len = try computeRpo(scratch, func, ids, nums);
        break :blk ids[0..len];
    };
    const cold = try l1.DenseBitset.init(scratch, n);
    for (nums, 0..) |num, b| {
        if (num == NONE) cold.set(b);
    }
    // Grow a successor-closed set. Entry is never cold, even on a back-edge.
    const ops = func.insts.items(.op);
    const rhs = func.insts.items(.rhs);
    const aux = func.insts.items(.aux);
    // Unwinding is rare: landing pads go last, with all that only they reach.
    var pads = false;
    for (func.blocks.items) |block| {
        if (block.inst_end <= block.inst_start or ops[block.inst_end - 1] != .unwind) continue;
        cold.set(rhs[block.inst_end - 1]);
        pads = true;
    }
    if (pads) for (rpo[1..]) |b| {
        for (func.predsOf(b)) |p| {
            if (!cold.get(p)) break;
        } else cold.set(b);
    };
    for (0..2) |_| {
        var i = rpo.len;
        while (i > 1) {
            i -= 1;
            const b = rpo[i];
            const block = func.blocks.items[b];
            if (cold.get(b) or block.inst_end <= block.inst_start) continue;
            const end = block.inst_end - 1;
            const f = aux[end];
            const t = rhs[end];
            if (switch (ops[end].terminator() orelse continue) {
                .ret => func.isColdBlock(b, module_opt),
                .jump => f < n and f != 0 and cold.get(f),
                .branch => t < n and f < n and t != 0 and f != 0 and cold.get(t) and cold.get(f),
                .unwind => f < n and f != 0 and cold.get(f),
                .trap => false,
            }) cold.set(b);
        }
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

pub fn orderHotColdBlocks(allocator: Allocator, func: *Function, module_opt: ?*const Module) !bool {
    var slab = try l1.L1ScratchSlab.init(allocator);
    defer slab.deinit(allocator);
    const scratch = slab.allocator();
    const layout = try computeHotColdBlockOrder(scratch, func, module_opt, null);
    if (layout.order.len == 0) return false;
    const canonical = try scratch.alloc(ValueId, func.insts.len);
    const live = try l1.DenseBitset.init(scratch, func.insts.len);
    for (canonical, 0..) |*v, i| {
        v.* = @intCast(i);
        live.set(i);
    }
    _ = try emitCompact(allocator, scratch, func, &.{}, canonical, live, layout);
    return true;
}

/// O(n) backward liveness DCE & dense compaction into a clean `std.MultiArrayList(Inst)`.
pub fn compactAndDce(
    allocator: Allocator,
    scratch: Allocator,
    func: *Function,
    local: l1.DenseBitset,
    hoisted_consts: []const Inst,
    canonical: []const ValueId,
    has_stack_alloc: bool,
    module_opt: ?*const Module,
    dom_opt: ?DomInfo,
    hot_cold_layout: bool,
    stats: *OptStats,
) !u32 {
    const orig_n = func.insts.len;
    const total_n = orig_n + hoisted_consts.len;

    const live = try l1.DenseBitset.init(scratch, total_n);

    var worklist: std.ArrayListUnmanaged(ValueId) = .empty;
    try worklist.ensureTotalCapacity(scratch, total_n);

    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    const mark = struct {
        inline fn f(lv: l1.DenseBitset, wl: *std.ArrayListUnmanaged(ValueId), canon: []const ValueId, v_in: ValueId) void {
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
    // Keep potential traps observable even when their results are dead.
    for (0..orig_n) |i| {
        const op = ops[i];
        const store_width: u32 = if (op.isStore()) op.accessWidth() else 0;
        if (store_width != 0 and has_stack_alloc and local.get(lhss[i]) and @as(u64, auxs[i]) + store_width <= lhss[lhss[i]]) {
            links[i] = links[lhss[i]];
            links[lhss[i]] = @intCast(i);
        } else if (op.isSideEffecting() or switch (op) {
            .sfi_load8, .sfi_load64 => true,
            .load8, .load16, .load32, .load64 => blk: {
                const ptr = canonical[lhss[i]];
                const width: u32 = op.accessWidth();
                break :blk ptr >= orig_n or ops[ptr] != .stack_alloc or @as(u64, rhss[i]) + width > lhss[ptr];
            },
            .udiv, .urem, .sdiv => blk: {
                const rhs = canonical[rhss[i]];
                const divisor = if (rhs < orig_n) func.insts.get(rhs) else hoisted_consts[rhs - orig_n];
                if (divisor.op != .const_u64 or divisor.constVal() == 0) break :blk true;
                if (op != .sdiv or divisor.constVal() != std.math.maxInt(u64)) break :blk false;
                const lhs = canonical[lhss[i]];
                const dividend = if (lhs < orig_n) func.insts.get(lhs) else hoisted_consts[lhs - orig_n];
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
        if (id >= orig_n) continue; // Hoisted const has no operands.
        if (ops[id] == .load8 or ops[id] == .load16 or ops[id] == .load32 or ops[id] == .load64) {
            const slot = lhss[id];
            if (has_stack_alloc and local.get(slot)) {
                var store = links[slot];
                links[slot] = NONE;
                while (store != NONE) : (store = links[store]) {
                    mark(live, &worklist, canonical, store);
                }
            }
        }
        switch (ops[id]) {
            .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr, .argument_area, .stack_alloc, .block, .trap, .jump, .unwind, .caught, .atomic_fence, .nop => {},
            .add,
            .sub,
            .mul,
            .umulh,
            .adds_c,
            .subs_b,
            .udiv,
            .sdiv,
            .urem,
            .bit_and,
            .bit_or,
            .bit_xor,
            .shl,
            .lsr,
            .asr,
            .cmp_eq,
            .cmp_ne,
            .cmp_lt,
            .cmp_le,
            .cmp_ult,
            .cmp_ule,
            .fadd,
            .fsub,
            .fmul,
            .fdiv,
            .fcmp_eq,
            .fcmp_ne,
            .fcmp_lt,
            .fcmp_le,
            .store8,
            .store16,
            .store32,
            .store64,
            .gep,
            .sfi_store8,
            .sfi_store64,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            => {
                mark(live, &worklist, canonical, lhss[id]);
                mark(live, &worklist, canonical, rhss[id]);
            },
            .select, .atomic_cas, .memchr => {
                mark(live, &worklist, canonical, lhss[id]);
                mark(live, &worklist, canonical, rhss[id]);
                mark(live, &worklist, canonical, auxs[id]);
            },
            .atomic_load, .load8, .load16, .load32, .load64, .sfi_load8, .sfi_load64, .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
                mark(live, &worklist, canonical, lhss[id]);
            },
            .phi => {
                const start = lhss[id];
                const count = rhss[id];
                for (func.phi_incomings.items[start .. start + count]) |inc| {
                    mark(live, &worklist, canonical, inc.value);
                }
            },
            .call, .call_indirect, .syscall => {
                if (ops[id] == .call_indirect) mark(live, &worklist, canonical, auxs[id]);
                const start = lhss[id];
                const argc = rhss[id];
                for (func.call_args.items[start .. start + argc]) |a| {
                    mark(live, &worklist, canonical, a);
                }
            },
        }
    }

    const layout: BlockOrder = if (hot_cold_layout) try computeHotColdBlockOrder(scratch, func, module_opt, dom_opt) else .{};
    if (layout.order.len != 0) stats.blocks_reordered += 1;
    return emitCompact(allocator, scratch, func, hoisted_consts, canonical, live, layout);
}

fn emitCompact(allocator: Allocator, scratch: Allocator, func: *Function, hoisted_consts: []const Inst, canonical: []const ValueId, live: l1.DenseBitset, layout: BlockOrder) !u32 {
    const orig_n = func.insts.len;
    const total_n = canonical.len;
    const ops = func.insts.items(.op);
    const live_count = live.popCount();
    const in_place = live_count == orig_n and hoisted_consts.len == 0 and layout.order.len == 0;
    if (in_place) {
        for (canonical, 0..) |v, i| {
            if (v != i) break;
        } else return 0;
    }

    const remap: []ValueId = if (in_place) &.{} else try scratch.alloc(ValueId, total_n);
    @memset(remap, NONE);

    var new_insts: std.MultiArrayList(Inst) = .{};
    // With monotone source blocks and no insertions the write cursor
    // never passes unread instructions, even when whole runs die.
    const reuse = hoisted_consts.len == 0 and layout.order.len == 0 and ordered: {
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

    var new_phi_incomings: std.ArrayListUnmanaged(PhiIncoming) = .empty;
    errdefer new_phi_incomings.deinit(scratch);
    var new_call_args: std.ArrayListUnmanaged(ValueId) = .empty;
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
                for (hoisted_consts, 0..) |h_inst, h_idx| {
                    const old_h_id = orig_n + h_idx;
                    if (!live.get(old_h_id)) continue;
                    const new_id: ValueId = @intCast(new_insts.len);
                    remap[old_h_id] = new_id;
                    new_insts.appendAssumeCapacity(h_inst);
                }
            }

            // Emit remaining live body instructions.
            while (i < old_end) : (i += 1) {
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
        switch (n_ops[idx]) {
            .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr, .argument_area, .stack_alloc, .block, .trap, .jump, .unwind, .caught, .atomic_fence, .nop => {},
            .add,
            .sub,
            .mul,
            .umulh,
            .adds_c,
            .subs_b,
            .udiv,
            .sdiv,
            .urem,
            .bit_and,
            .bit_or,
            .bit_xor,
            .shl,
            .lsr,
            .asr,
            .cmp_eq,
            .cmp_ne,
            .cmp_lt,
            .cmp_le,
            .cmp_ult,
            .cmp_ule,
            .fadd,
            .fsub,
            .fmul,
            .fdiv,
            .fcmp_eq,
            .fcmp_ne,
            .fcmp_lt,
            .fcmp_le,
            .store8,
            .store16,
            .store32,
            .store64,
            .gep,
            .sfi_store8,
            .sfi_store64,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            => {
                n_lhss[idx] = resolveNew(canonical, remap, n_lhss[idx]);
                n_rhss[idx] = resolveNew(canonical, remap, n_rhss[idx]);
            },
            .select, .atomic_cas, .memchr => {
                n_lhss[idx] = resolveNew(canonical, remap, n_lhss[idx]);
                n_rhss[idx] = resolveNew(canonical, remap, n_rhss[idx]);
                n_auxs[idx] = resolveNew(canonical, remap, n_auxs[idx]);
            },
            .atomic_load, .load8, .load16, .load32, .load64, .sfi_load8, .sfi_load64, .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
                n_lhss[idx] = resolveNew(canonical, remap, n_lhss[idx]);
            },
            .phi => {
                const old_start = n_lhss[idx];
                const count = n_rhss[idx];
                if (in_place) {
                    for (func.phi_incomings.items[old_start .. old_start + count]) |*inc| inc.value = resolveNew(canonical, remap, inc.value);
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
            .call, .call_indirect, .syscall => {
                if (n_ops[idx] == .call_indirect) n_auxs[idx] = resolveNew(canonical, remap, n_auxs[idx]);
                const old_start = n_lhss[idx];
                const argc = n_rhss[idx];
                if (in_place) {
                    for (func.call_args.items[old_start .. old_start + argc]) |*arg| arg.* = resolveNew(canonical, remap, arg.*);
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

    if (in_place) return 0;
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

    return removed;
}
