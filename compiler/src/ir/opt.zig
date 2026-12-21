//! Fast Dominator-Scoped `aegraph` Optimizer (GVN / CSE / Constant Folding /
//! Algebraic Simplification / Strength Reduction / DCE / Small-Fn Inlining)
//! and Rattle-Style `O(n)` Linear SSA Validator.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("ssa.zig");
const l1 = @import("../l1_frontier.zig");

test {
    std.testing.refAllDecls(l1);
}

const Op = ssa.Op;
const IrType = ssa.IrType;
const Inst = ssa.Inst;
const Function = ssa.Function;
const Module = ssa.Module;
const BlockInfo = ssa.BlockInfo;
const PhiIncoming = ssa.PhiIncoming;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;

pub const ValidateError = error{
    EmptyFunction,
    MissingBlockHeader,
    BlockIdMismatch,
    BlockBoundsInvalid,
    MissingTerminator,
    InstructionAfterTerminator,
    PhiAfterNonPhi,
    InvalidBlockTarget,
    InvalidCallTarget,
    CallArgCountMismatch,
    InvalidParamIndex,
    OperandOutOfBounds,
    OperandProducesNoValue,
    UseNotDominatedByDef,
    TypeMismatch,
    PhiPredInvalid,
    OutOfMemory,
};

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

fn computeRpo(allocator: Allocator, func: *const Function, rpo_order: []u32, rpo_num: []u32) !usize {
    const n_blocks = func.blocks.items.len;
    @memset(rpo_num, NONE);
    if (n_blocks == 0) return 0;
    var visited = try l1.DenseBitset.init(allocator, n_blocks);
    defer visited.deinit(allocator);
    const Frame = struct { block: u32, edge: u2 = 0 };
    const stack = try allocator.alloc(Frame, n_blocks);
    defer allocator.free(stack);
    stack[0] = .{ .block = 0 };
    visited.set(0);
    var depth: usize = 1;
    var count: usize = 0;
    const ops = func.insts.items(.op);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);
    while (depth != 0) {
        const frame = &stack[depth - 1];
        const info = func.blocks.items[frame.block];
        if (info.inst_end > info.inst_start) {
            const term = info.inst_end - 1;
            const target = switch (ops[term]) {
                .jump => if (frame.edge == 0) auxs[term] else NONE,
                .branch => switch (frame.edge) {
                    0 => rhss[term],
                    1 => auxs[term],
                    else => NONE,
                },
                else => NONE,
            };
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
    for (rpo_order[1..rpo_len]) |b| {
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

/// Rattle-style `O(n)` linear SSA validator.
/// Proves block structure, terminator completeness, target bounds, type consistency,
/// and strict def-before-use dominance across all instructions and phis.
pub fn validateFunc(allocator: Allocator, func: *const Function, module_opt: ?*const Module) ValidateError!void {
    var slab = try l1.L1ScratchSlab.init(allocator);
    defer slab.deinit(allocator);
    return validateFuncWithScratch(slab.allocator(), func, module_opt);
}

fn validateFuncWithScratch(scratch: Allocator, func: *const Function, module_opt: ?*const Module) ValidateError!void {
    const n_insts = func.insts.len;
    const n_blocks = func.blocks.items.len;
    if (n_blocks == 0 or n_insts == 0) return error.EmptyFunction;

    const ops = func.insts.items(.op);
    const tys = func.insts.items(.ty);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    const def_block = try scratch.alloc(BlockId, n_insts);
    @memset(def_block, NONE);

    // Pass 1: Verify block layout, headers, phi grouping, terminators, and record def_block.
    var expected_start: u32 = 0;
    for (func.blocks.items, 0..) |blk, b_idx| {
        if (blk.inst_start != expected_start or blk.inst_end <= blk.inst_start or blk.inst_end > n_insts) {
            return error.BlockBoundsInvalid;
        }
        expected_start = blk.inst_end;

        if (ops[blk.inst_start] != .block) return error.MissingBlockHeader;
        if (auxs[blk.inst_start] != b_idx) return error.BlockIdMismatch;
        def_block[blk.inst_start] = @intCast(b_idx);

        var seen_non_phi = false;
        var seen_term = false;
        var i: u32 = blk.inst_start + 1;
        while (i < blk.inst_end) : (i += 1) {
            if (seen_term) return error.InstructionAfterTerminator;
            def_block[i] = @intCast(b_idx);
            const op = ops[i];
            if (op == .block) return error.BlockBoundsInvalid;
            if (op == .phi) {
                if (seen_non_phi) return error.PhiAfterNonPhi;
            } else {
                seen_non_phi = true;
            }
            if (op.isTerminator()) {
                seen_term = true;
            }
        }
        if (!seen_term) return error.MissingTerminator;
    }
    if (expected_start != n_insts) return error.BlockBoundsInvalid;

    // Compute dominators for strict dominance verification.
    var dom = try computeDominators(scratch, func);

    const checkUse = struct {
        inline fn f(
            dom_info: *const DomInfo,
            def_blk_map: []const BlockId,
            op_col: []const Op,
            use_idx: u32,
            use_blk: BlockId,
            val: ValueId,
        ) ValidateError!void {
            if (val >= op_col.len) return error.OperandOutOfBounds;
            if (!op_col[val].producesValue()) return error.OperandProducesNoValue;
            const d_blk = def_blk_map[val];
            if (d_blk == NONE) return error.OperandOutOfBounds;
            if (dom_info.rpo_num[use_blk] == NONE) return;
            if (d_blk == use_blk) {
                if (val >= use_idx) return error.UseNotDominatedByDef;
            } else {
                if (!dom_info.dominates(d_blk, use_blk)) return error.UseNotDominatedByDef;
            }
        }
    }.f;

    // Pass 2: Validate operands, dominance, branch/call targets, and types.
    for (func.blocks.items, 0..) |blk, b_idx_usize| {
        const b_idx: BlockId = @intCast(b_idx_usize);
        // Unreachable blocks are still structurally checked, skip dominance on dead blocks.
        const reachable = dom.rpo_num[b_idx] != NONE;

        var i: u32 = blk.inst_start + 1;
        while (i < blk.inst_end) : (i += 1) {
            const op = ops[i];
            const ty = tys[i];
            switch (op) {
                .block, .nop => {},
                .atomic_fence => if (ty != .void) return error.TypeMismatch,
                .const_u64, .str_ptr, .global_addr, .extern_addr, .stack_alloc => {},
                .param => {
                    if (auxs[i] >= func.param_count) return error.InvalidParamIndex;
                },
                .jump => {
                    if (auxs[i] >= n_blocks) return error.InvalidBlockTarget;
                },
                .branch => {
                    if (rhss[i] >= n_blocks or auxs[i] >= n_blocks) return error.InvalidBlockTarget;
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isInt()) return error.TypeMismatch;
                    }
                },
                .ret => {
                    if (func.ret_type == .void) {
                        if (lhss[i] != NONE) return error.TypeMismatch;
                    } else {
                        if (lhss[i] == NONE) return error.TypeMismatch;
                        if (reachable) {
                            try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                            if (!tys[lhss[i]].isIntOrPtr()) return error.TypeMismatch;
                        }
                    }
                },
                .phi => {
                    const start = lhss[i];
                    const count = rhss[i];
                    if (start + count > func.phi_incomings.items.len) return error.OperandOutOfBounds;
                    const incs = func.phi_incomings.items[start .. start + count];
                    for (incs) |inc| {
                        if (inc.block >= n_blocks) return error.PhiPredInvalid;
                        if (inc.value >= n_insts) return error.OperandOutOfBounds;
                        if (!ops[inc.value].producesValue()) return error.OperandProducesNoValue;
                        if (reachable and dom.rpo_num[inc.block] != NONE) {
                            const d_blk = def_block[inc.value];
                            if (!dom.dominates(d_blk, inc.block)) return error.UseNotDominatedByDef;
                        }
                    }
                },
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
                => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        try checkUse(&dom, def_block, ops, i, b_idx, rhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr() or !tys[rhss[i]].isIntOrPtr()) return error.TypeMismatch;
                    }
                    if (op.isCompare() and ty != .i1) return error.TypeMismatch;
                },
                .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr()) return error.TypeMismatch;
                    }
                },
                .select => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        try checkUse(&dom, def_block, ops, i, b_idx, rhss[i]);
                        try checkUse(&dom, def_block, ops, i, b_idx, auxs[i]);
                        if (!tys[lhss[i]].isInt()) return error.TypeMismatch;
                    }
                },
                .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas => {
                    if (ty != .u8 and ty != .u32 and ty != .u64) return error.TypeMismatch;
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr()) return error.TypeMismatch;
                        if (op != .atomic_load) {
                            try checkUse(&dom, def_block, ops, i, b_idx, rhss[i]);
                            if (!tys[rhss[i]].isInt() and !(ty == .u64 and tys[rhss[i]] == .ptr and (op == .atomic_store or op == .atomic_cas or op == .atomic_rmw_xchg))) return error.TypeMismatch;
                        }
                        if (op == .atomic_cas) {
                            try checkUse(&dom, def_block, ops, i, b_idx, auxs[i]);
                            if (!tys[auxs[i]].isInt() and !(ty == .u64 and tys[auxs[i]] == .ptr)) return error.TypeMismatch;
                        }
                    }
                },
                .load8, .load32, .load64 => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr()) return error.TypeMismatch;
                    }
                },
                .store8, .store32, .store64 => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        try checkUse(&dom, def_block, ops, i, b_idx, rhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr() or !tys[rhss[i]].isIntOrPtr()) return error.TypeMismatch;
                    }
                },
                .gep => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        try checkUse(&dom, def_block, ops, i, b_idx, rhss[i]);
                    }
                },
                .fn_ptr => {
                    if (ty != .ptr) return error.TypeMismatch;
                    if (module_opt) |m| {
                        if (auxs[i] >= m.functions.items.len) return error.InvalidCallTarget;
                    }
                },
                .call, .call_indirect => {
                    const start = lhss[i];
                    const argc = rhss[i];
                    const callee = auxs[i];
                    if (@as(usize, start) + argc > func.call_args.items.len) return error.OperandOutOfBounds;
                    if (op == .call_indirect) {
                        if (argc > ssa.MAX_PARAMS) return error.CallArgCountMismatch;
                        try checkUse(&dom, def_block, ops, i, b_idx, callee);
                    } else if (module_opt) |m| {
                        if (callee >= m.functions.items.len) return error.InvalidCallTarget;
                        if (argc != m.functions.items[callee].param_count) return error.CallArgCountMismatch;
                    }
                    for (func.call_args.items[start .. start + argc]) |a| {
                        try checkUse(&dom, def_block, ops, i, b_idx, a);
                    }
                },
                .syscall => {
                    const start = lhss[i];
                    const argc = rhss[i];
                    if (argc > 6 or start + argc > func.call_args.items.len) return error.OperandOutOfBounds;
                    if (reachable) {
                        for (func.call_args.items[start .. start + argc]) |a| {
                            try checkUse(&dom, def_block, ops, i, b_idx, a);
                        }
                    }
                },
                .memchr => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        try checkUse(&dom, def_block, ops, i, b_idx, rhss[i]);
                        try checkUse(&dom, def_block, ops, i, b_idx, auxs[i]);
                    }
                },
                .sfi_load8, .sfi_load64 => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                    }
                },
                .sfi_store8, .sfi_store64 => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                        try checkUse(&dom, def_block, ops, i, b_idx, rhss[i]);
                    }
                },
                .copy => {
                    if (reachable) {
                        try checkUse(&dom, def_block, ops, i, b_idx, lhss[i]);
                    }
                },
            }
        }
    }
}

pub fn validateModule(allocator: Allocator, module: *const Module) ValidateError!void {
    for (module.vtable_entries.items) |entry| {
        if (entry.callee >= module.functions.items.len) return error.InvalidCallTarget;
        if (entry.rodata_offset % 4 != 0 or @as(usize, entry.rodata_offset) + 4 > module.rodata.items.len) return error.OperandOutOfBounds;
    }
    if (module.functions.items.len >= 12) {
        _ = try runBatch(null, allocator, module, null, 0, null, null, false);
        return;
    }
    var slab = try l1.L1ScratchSlab.init(allocator);
    defer slab.deinit(allocator);
    for (module.functions.items) |*f| {
        defer slab.reset();
        try validateFuncWithScratch(slab.allocator(), f, module);
    }
}

/// Returns a caller-owned old-to-new function map. NONE denotes a removed function.
/// Roots must include all external entry points. An empty list disables pruning.
pub fn pruneUnreachableFunctions(allocator: Allocator, module: *Module, roots: []const ssa.FnId) ![]ssa.FnId {
    const functions = module.functions.items;
    const remap = try allocator.alloc(ssa.FnId, functions.len);
    errdefer allocator.free(remap);
    if (roots.len == 0) {
        for (remap, 0..) |*id, i| id.* = @intCast(i);
        return remap;
    }
    @memset(remap, NONE);

    const Queue = struct {
        ids: []ssa.FnId,
        marks: []ssa.FnId,
        len: usize = 0,

        fn visit(self: *@This(), id: ssa.FnId) !void {
            if (id >= self.marks.len) return error.InvalidCallTarget;
            if (self.marks[id] != NONE) return;
            self.marks[id] = 0;
            self.ids[self.len] = id;
            self.len += 1;
        }
    };
    var queue = Queue{ .ids = try allocator.alloc(ssa.FnId, functions.len), .marks = remap };
    defer allocator.free(queue.ids);
    for (roots) |root| try queue.visit(root);

    const Slot = struct {
        off: u32,
        index: usize,

        fn find(next_unvisited: []usize, from: usize) usize {
            var root = from;
            while (next_unvisited[root] != root) root = next_unvisited[root];
            var i = from;
            while (i != root) {
                const next = next_unvisited[i];
                next_unvisited[i] = root;
                i = next;
            }
            return root;
        }

        fn less(_: void, a: @This(), b: @This()) bool {
            return a.off < b.off;
        }

        fn compare(off: u32, slot: @This()) std.math.Order {
            return std.math.order(off, slot.off);
        }
    };
    const entries = module.vtable_entries.items;
    const slots = try allocator.alloc(Slot, entries.len);
    defer allocator.free(slots);
    var referenced = try l1.DenseBitset.init(allocator, entries.len);
    defer referenced.deinit(allocator);
    for (entries, slots, 0..) |entry, *slot, i| slot.* = .{ .off = entry.rodata_offset, .index = i };
    std.mem.sortUnstable(Slot, slots, {}, Slot.less);
    const next_unvisited = try allocator.alloc(usize, slots.len + 1);
    defer allocator.free(next_unvisited);
    for (next_unvisited, 0..) |*next, i| next.* = i;

    const Address = struct { resolved: bool = false, offset: ?u64 = null };
    var addresses: std.ArrayListUnmanaged(Address) = .empty;
    defer addresses.deinit(allocator);
    var path: std.ArrayListUnmanaged(usize) = .empty;
    defer path.deinit(allocator);
    var head: usize = 0;
    while (head < queue.len) : (head += 1) {
        l1.FrontierPrefetch.prefetchBfsAhead(functions, queue.ids, head, queue.len);
        const func = &functions[queue.ids[head]];
        const insts = func.insts.slice();
        addresses.clearRetainingCapacity();
        for (insts.items(.op), 0..) |op, i| switch (op) {
            .call, .fn_ptr => try queue.visit(insts.items(.aux)[i]),
            .str_ptr, .gep, .load8, .load32, .load64 => {
                if (slots.len == 0) continue;
                const ops = insts.items(.op);
                const lhs = insts.items(.lhs);
                const rhs = insts.items(.rhs);
                const width: u64 = switch (op) {
                    .str_ptr => @max(rhs[i], 1),
                    .load32 => 4,
                    .load64 => 8,
                    else => 1,
                };
                // Track the actual byte address even beyond the literal's declared range.
                const is_load = op != .str_ptr and op != .gep;
                const base = if (is_load) lhs[i] else i;
                if (base >= ops.len) continue;
                var addr: u64 = if (is_load) rhs[i] else 0;
                if (ops[base] == .str_ptr) {
                    addr +%= lhs[base];
                } else {
                    if (ops[base] != .gep and ops[base] != .copy) continue;
                    // Memoize chains including non-rodata bases, independent of block order.
                    if (addresses.items.len == 0) {
                        try addresses.resize(allocator, ops.len);
                        @memset(addresses.items, .{});
                    }
                    var ptr = base;
                    while (ptr < ops.len and !addresses.items[ptr].resolved) {
                        addresses.items[ptr].resolved = true;
                        if (ops[ptr] == .str_ptr) {
                            addresses.items[ptr].offset = lhs[ptr];
                            break;
                        }
                        if (ops[ptr] == .gep) {
                            if (rhs[ptr] >= ops.len or ops[rhs[ptr]] != .const_u64) break;
                        } else if (ops[ptr] != .copy) break;
                        try path.append(allocator, ptr);
                        ptr = lhs[ptr];
                    }
                    var offset = if (ptr < ops.len) addresses.items[ptr].offset else null;
                    while (path.pop()) |node| {
                        if (offset) |*value| {
                            if (ops[node] == .gep) value.* +%= func.constValueAt(rhs[node]) *% insts.items(.aux)[node];
                        }
                        addresses.items[node].offset = offset;
                    }
                    addr +%= offset orelse continue;
                }
                if (addr > std.math.maxInt(u32)) continue;
                const off: u32 = @intCast(addr);
                const end = addr + width;
                // A four-byte slot starting up to three bytes earlier also overlaps.
                const start = std.sort.lowerBound(Slot, slots, off -| 3, Slot.compare);
                var cursor = Slot.find(next_unvisited, start);
                while (cursor < slots.len and slots[cursor].off < end) {
                    const slot = slots[cursor];
                    referenced.set(slot.index);
                    try queue.visit(entries[slot.index].callee);
                    next_unvisited[cursor] = Slot.find(next_unvisited, cursor + 1);
                    cursor = next_unvisited[cursor];
                }
            },
            else => {},
        };
    }

    // Finish all fallible work before moving ownership or rewriting edges.
    var live: ssa.FnId = 0;
    for (remap) |*id| {
        if (id.* == NONE) continue;
        id.* = live;
        live += 1;
    }
    for (functions, remap) |*func, id| {
        if (id == NONE) {
            func.deinit(allocator);
            continue;
        }
        for (func.insts.items(.op), func.insts.items(.aux)) |op, *aux| {
            if (op == .call or op == .fn_ptr) aux.* = remap[aux.*];
        }
        functions[id] = func.*;
    }
    module.functions.items.len = live;
    var kept: usize = 0;
    for (entries, 0..) |entry, index| {
        if (!referenced.get(index)) continue;
        entries[kept] = .{ .rodata_offset = entry.rodata_offset, .callee = remap[entry.callee] };
        kept += 1;
    }
    module.vtable_entries.items.len = kept;
    return remap;
}

// ============================================================================
// Dominator-Scoped Acyclic E-Graph (aegraph) + GVN / Fold / Strength-Red / DCE
// ============================================================================

const GvnKey = struct {
    op: u8,
    ty: u8,
    lhs: u32,
    rhs: u32,
    aux: u32,

    inline fn hash(self: GvnKey) u64 {
        var h: u64 = (@as(u64, self.op) << 56) ^ (@as(u64, self.ty) << 48) ^
            (@as(u64, self.lhs) *% 0x9E37_79B9_7F4A_7C15) ^
            (@as(u64, self.rhs) *% 0xBF58_476D_1CE4_E5B9) ^
            (@as(u64, self.aux) *% 0x94D0_49BB_1331_11EB);
        h ^= h >> 30;
        h *%= 0xBF58_476D_1CE4_E5B9;
        h ^= h >> 27;
        return h;
    }

    inline fn eql(a: GvnKey, b: GvnKey) bool {
        return a.op == b.op and a.ty == b.ty and a.lhs == b.lhs and a.rhs == b.rhs and a.aux == b.aux;
    }
};

const GvnSlot = struct {
    key: GvnKey = .{ .op = 0, .ty = 0, .lhs = 0, .rhs = 0, .aux = 0 },
    val: ValueId = NONE,
};

const StoreKey = struct { slot: ValueId, off: u32 };
const StoreVal = struct { width: u8, val: ValueId, gen: u32 };

const StoreTable = struct {
    allocator: Allocator,
    local: l1.DenseBitset,
    slot_has_narrow: l1.DenseBitset,
    func: *Function,
    is_const: l1.DenseBitset,
    const_val: []u64,
    canonical: []ValueId,
    entries: std.AutoHashMapUnmanaged(StoreKey, StoreVal) = .empty,
    escaping_gen: u32 = 1,
    pending: [8]ValueId = undefined,
    count: u8 = 0,

    fn clear(self: *StoreTable) void {
        std.debug.assert(self.count == 0);
        // Avoid clearing a giant block's backing array for every tiny successor.
        if (self.entries.capacity() > 256) {
            self.entries.deinit(self.allocator);
            self.entries = .empty;
        } else {
            self.entries.clearRetainingCapacity();
        }
        self.escaping_gen = 1;
    }

    fn invalidate(self: *StoreTable) void {
        // Each invalidation consumes at least one instruction in this u32 block.
        self.escaping_gen += 1;
    }

    fn get(self: *const StoreTable, slot: ValueId, off: u32, width: u8) ?ValueId {
        const e = self.entries.get(.{ .slot = slot, .off = off }) orelse return null;
        if (e.width != width or (e.gen != NONE and e.gen != self.escaping_gen)) return null;
        return e.val;
    }

    fn record(self: *StoreTable, i: ValueId, width: u8) !void {
        const inst = self.func.insts.get(i);
        const slot = inst.lhs;
        if (slot >= self.func.insts.len or self.func.insts.items(.op)[slot] != .stack_alloc)
            return self.invalidate();

        const off = inst.aux;
        if (width != 8 or off & 7 != 0 or self.slot_has_narrow.get(slot)) {
            self.slot_has_narrow.set(slot);
            // Inclusive endpoints keep the last representable offset in range.
            var start = off -| 7;
            const last = off +| (width - 1);
            while (true) : (start += 1) {
                const key = StoreKey{ .slot = slot, .off = start };
                if (self.entries.get(key)) |old| {
                    if (@as(u64, start) + old.width > off) _ = self.entries.remove(key);
                }
                if (start == last) break;
            }
        }
        try self.entries.put(self.allocator, .{ .slot = slot, .off = off }, .{
            .width = width,
            .val = inst.rhs,
            .gen = if (self.local.get(slot)) NONE else self.escaping_gen,
        });
    }

    fn store(self: *StoreTable, i: ValueId, width: u8) !void {
        const inst = self.func.insts.get(i);
        if (width != 1 or !self.is_const.get(inst.rhs)) {
            try self.flush();
            return self.record(i, width);
        }
        if (self.count != 0) {
            const first = self.func.insts.get(self.pending[0]);
            if (inst.lhs != first.lhs or inst.aux != @as(u64, first.aux) + self.count)
                try self.flush();
        }
        self.pending[self.count] = i;
        self.count += 1;
        if (self.count == 8) try self.flush();
    }

    fn flush(self: *StoreTable) !void {
        if (self.count == 0) return;
        const ids = self.pending[0..self.count];
        const width: u8 = if (self.count == 8) 8 else if (self.count >= 4) 4 else 0;
        if (width != 0) {
            const insts = &self.func.insts;
            const first = insts.get(ids[0]);
            var bits: u64 = 0;
            for (ids[0..width], 0..) |id, k| {
                const byte = self.const_val[insts.items(.rhs)[id]] & 0xff;
                bits |= byte << @intCast(k * 8);
            }
            for (ids[0 .. width - 2]) |id| insts.set(id, .{ .op = .nop, .ty = .void });
            const value = ids[width - 2];
            const dest = ids[width - 1];
            insts.set(value, Inst.makeConst(.u64, bits));
            self.canonical[value] = value;
            self.is_const.set(value);
            self.const_val[value] = bits;
            insts.set(dest, .{
                .op = if (width == 8) .store64 else .store32,
                .ty = .void,
                .lhs = first.lhs,
                .rhs = value,
                .aux = first.aux,
            });
            try self.record(dest, width);
        }
        for (ids[width..]) |id| try self.record(id, 1);
        self.count = 0;
    }
};

pub const OptStats = struct {
    folded: u32 = 0,
    cse_hits: u32 = 0,
    strength_reduced: u32 = 0,
    dce_removed: u32 = 0,
    blocks_reordered: u32 = 0,
    l1_slab_hits: u64 = 0,
    l1_overflow_allocs: u64 = 0,

    fn recordSlab(self: *OptStats, stats: l1.SlabStats) void {
        self.l1_slab_hits += stats.slab_hits;
        self.l1_overflow_allocs += stats.overflow_allocs;
    }
};

/// Runs dominator-scoped `aegraph` (constant folding, algebraic identities,
/// strength reduction, GVN/CSE) followed by `O(n)` dead-code elimination & compaction.
pub fn optimizeFunc(allocator: Allocator, func: *Function) !OptStats {
    return optimizeStandalone(.release, allocator, func);
}

pub fn optimizeFuncDev(allocator: Allocator, func: *Function) !OptStats {
    return optimizeStandalone(.dev, allocator, func);
}

fn optimizeStandalone(comptime level: OptLevel, allocator: Allocator, func: *Function) !OptStats {
    var slab = try l1.L1ScratchSlab.init(allocator);
    defer slab.deinit(allocator);
    var total = try optimizeFuncWithSlab(level, allocator, func, &slab, null, true);
    total.recordSlab(slab.stats);
    return total;
}

fn optimizeFuncWithSlab(comptime level: OptLevel, allocator: Allocator, func: *Function, slab: *l1.L1ScratchSlab, module: ?*const Module, layout: bool) !OptStats {
    // Giant functions benefit from a linear prepass followed by dominator GVN.
    if (level == .dev or func.insts.len <= 32768) return optimizePass(level, allocator, func, slab.allocator(), module, layout);
    var total = try optimizePass(.dev, allocator, func, slab.allocator(), module, false);
    slab.reset();
    mergeStats(&total, try optimizePass(.release, allocator, func, slab.allocator(), module, layout));
    return total;
}

fn optimizePass(comptime level: OptLevel, allocator: Allocator, func: *Function, scratch: Allocator, module_opt: ?*const Module, hot_cold_layout: bool) !OptStats {
    const release = level == .release;
    var stats: OptStats = .{};
    const orig_n = func.insts.len;
    const n_blocks = func.blocks.items.len;
    if (orig_n == 0 or n_blocks == 0) return stats;

    // Invert Euler numbering for a linear walk with scoped GVN rollback.
    const dom = if (release) try computeDominators(scratch, func) else {};
    const order = if (release) try scratch.alloc(BlockId, dom.rpo_order.len) else {};
    if (release) {
        for (dom.rpo_order) |block| order[dom.tin[block]] = block;
    }

    // Flat per-value metadata (indexed by ValueId; hoisted constants get ids >= orig_n).
    const max_hoisted = 128;
    const cap_vals = orig_n + max_hoisted;
    const canonical = try scratch.alloc(ValueId, cap_vals);
    const is_const = try l1.DenseBitset.init(scratch, cap_vals);
    const const_val = try scratch.alloc(u64, cap_vals);

    for (0..cap_vals) |i| {
        canonical[i] = @intCast(i);
    }

    var hoisted_consts: std.ArrayListUnmanaged(Inst) = .empty;

    const ops = func.insts.items(.op);
    const tys = func.insts.items(.ty);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    // Power-of-two flat GVN table with LIFO rollback (sized to pure ops only so giant
    // store-heavy functions stay cache-resident).
    var table_cap: usize = 64;
    var has_stack_alloc = false;
    var pure_count: usize = 0;
    if (release) {
        for (ops) |op| {
            if (op == .stack_alloc) has_stack_alloc = true;
            if (op.isPureValue()) pure_count += 1;
        }
        while (table_cap < pure_count * 2 + 64) table_cap *= 2;
    } else {
        // Pre-populate const metadata so out-of-order block layouts still fold constants.
        for (ops, lhss, rhss, 0..) |op, lo, hi, idx| {
            if (op == .stack_alloc) has_stack_alloc = true;
            if (op == .const_u64) {
                is_const.set(idx);
                const_val[idx] = (@as(u64, hi) << 32) | @as(u64, lo);
            }
        }
    }
    const gvn_mask: usize = table_cap - 1;
    const gvn_slots = if (release) try scratch.alloc(GvnSlot, table_cap) else &[_]GvnSlot{};
    if (release) @memset(gvn_slots, .{});

    var undo_slots: std.ArrayListUnmanaged(u32) = .empty;
    if (release) try undo_slots.ensureTotalCapacity(scratch, pure_count);

    // Cache small shift/constant hoisted ids for O(1) lookup.
    var small_const_ids: [64]ValueId = @splat(NONE);

    const gvnLookup = struct {
        inline fn f(slots: []const GvnSlot, mask: usize, key: GvnKey) ValueId {
            var idx: usize = @intCast(key.hash() & mask);
            while (true) {
                const s = slots[idx];
                if (s.val == NONE) return NONE;
                if (GvnKey.eql(s.key, key)) return s.val;
                idx = (idx + 1) & mask;
            }
        }
    }.f;

    const gvnInsert = struct {
        inline fn f(slots: []GvnSlot, mask: usize, undo: *std.ArrayListUnmanaged(u32), alloc: Allocator, key: GvnKey, val: ValueId) !void {
            var idx: usize = @intCast(key.hash() & mask);
            while (slots[idx].val != NONE) {
                if (GvnKey.eql(slots[idx].key, key)) return;
                idx = (idx + 1) & mask;
            }
            slots[idx] = .{ .key = key, .val = val };
            try undo.append(alloc, @intCast(idx));
        }
    }.f;

    const getSmallConst = struct {
        fn f(
            alloc: Allocator,
            base: usize,
            hoisted: *std.ArrayListUnmanaged(Inst),
            cache: *[64]ValueId,
            ic: l1.DenseBitset,
            cv: []u64,
            k: u6,
        ) !ValueId {
            if (cache[k] != NONE) return cache[k];
            if (hoisted.items.len >= max_hoisted) return NONE;
            const id: ValueId = @intCast(base + hoisted.items.len);
            try hoisted.append(alloc, Inst.makeConst(.u64, k));
            ic.set(id);
            cv[id] = k;
            cache[k] = id;
            return id;
        }
    }.f;

    // Compute escapes before copies and derived addresses disappear.
    const empty: l1.DenseBitset = .{ .words = &.{}, .bit_len = 0 };
    const local = if (has_stack_alloc) try l1.DenseBitset.init(scratch, cap_vals) else empty;
    const candidate_gep = if (has_stack_alloc) try l1.DenseBitset.init(scratch, cap_vals) else empty;
    var has_candidate = false;
    if (has_stack_alloc) {
        for (ops, 0..) |op, id| {
            if (op == .stack_alloc) local.set(id);
            if (op == .gep and ops[lhss[id]] == .stack_alloc and ops[rhss[id]] == .const_u64) {
                candidate_gep.set(id);
                has_candidate = true;
            }
        }
    }
    const EscapeScan = struct {
        f: @TypeOf(func),
        slots: l1.DenseBitset,
        candidate: l1.DenseBitset,
        base: []const ValueId,
        canon: ?[]const ValueId,
        inline fn use(self: @This(), v: ValueId) void {
            if (self.canon) |map| {
                if (self.candidate.get(v)) self.slots.clear(self.base[v]);
                if (self.candidate.get(map[v])) self.slots.clear(self.base[map[v]]);
            } else {
                self.slots.clear(v);
                self.candidate.clear(v);
            }
        }
        fn scan(self: @This(), comptime final: bool) void {
            for (self.f.insts.items(.op), self.base, self.f.insts.items(.rhs), self.f.insts.items(.aux), 0..) |op, a, b, c, id| {
                switch (op) {
                    .param, .stack_alloc, .block, .atomic_fence, .nop, .jump, .const_u64, .str_ptr, .fn_ptr, .global_addr, .extern_addr => {},

                    .load8, .load32, .load64 => if (final) self.use(a),
                    .store8, .store32, .store64 => {
                        if (final) self.use(a);
                        self.use(b);
                    },
                    .gep => {
                        if (final or !self.candidate.get(id)) self.use(a);
                        self.use(b);
                    },
                    .phi => {
                        for (self.f.phi_incomings.items[a .. a + b]) |inc| self.use(inc.value);
                    },
                    .call, .call_indirect, .syscall => {
                        if (op == .call_indirect) self.use(c);
                        for (self.f.call_args.items[a .. a + b]) |arg| self.use(arg);
                    },
                    .atomic_cas, .memchr, .select => {
                        self.use(a);
                        self.use(b);
                        self.use(c);
                    },
                    .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy, .atomic_load, .sfi_load8, .sfi_load64 => {
                        if (a != NONE) self.use(a);
                    },
                    .add, .sub, .mul, .umulh, .adds_c, .subs_b, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .sfi_store8, .sfi_store64 => {
                        self.use(a);
                        self.use(b);
                    },
                }
            }
        }
    };
    var escapes = EscapeScan{ .f = func, .slots = local, .candidate = candidate_gep, .base = lhss, .canon = null };
    if (has_stack_alloc) escapes.scan(false);
    // Until folding completes, an indirect store may still alias a direct load.
    const forwarding_local = if (has_candidate) try l1.DenseBitset.init(scratch, cap_vals) else local;
    if (has_candidate) {
        forwarding_local.copyFrom(local);
        for (ops, 0..) |op, id| {
            if (op != .gep) continue;
            forwarding_local.clear(lhss[id]);
            if (!candidate_gep.get(id)) local.clear(lhss[id]);
        }
    }
    const slot_has_narrow = if (has_stack_alloc) try l1.DenseBitset.init(scratch, orig_n) else empty;
    var stores: StoreTable = .{ .allocator = scratch, .local = forwarding_local, .slot_has_narrow = slot_has_narrow, .func = func, .canonical = canonical, .is_const = is_const, .const_val = const_val };
    var narrow_masks: [2]ValueId = @splat(NONE);

    const Scope = struct { last: u32, mark: usize };
    var scopes: std.ArrayListUnmanaged(Scope) = .empty;
    for (0..if (release) order.len else n_blocks) |pos| {
        const block: BlockId = if (release) order[pos] else @intCast(pos);
        if (release) {
            while (scopes.items.len != 0 and scopes.items[scopes.items.len - 1].last < pos) {
                const scope = scopes.pop().?;
                while (undo_slots.items.len > scope.mark) gvn_slots[undo_slots.pop().?].val = NONE;
            }
            try scopes.append(scratch, .{ .last = dom.tout[block], .mark = undo_slots.items.len });
        }

        const DevConst = struct { val: u64 = 0, ty: IrType = .void, id: ValueId = NONE };
        var dev_consts: [64]DevConst = if (release) undefined else @splat(.{});
        stores.clear();
        const blk = func.blocks.items[block];
        var i: u32 = blk.inst_start + 1;
        while (i < blk.inst_end) : (i += 1) {
            const op = ops[i];
            const ty = tys[i];
            defer {
                if (!release and ops[i] == .const_u64) {
                    const c = const_val[i];
                    const slot = @as(usize, @truncate(c ^ (c >> 17) ^ @as(u64, @backingInt(ty)) *% 0x9e3779b9)) & 63;
                    const entry = &dev_consts[slot];
                    if (entry.id != NONE and entry.ty == ty and entry.val == c) {
                        canonical[i] = entry.id;
                        stats.cse_hits += 1;
                    } else entry.* = .{ .val = c, .ty = ty, .id = i };
                }
            }
            switch (op) {
                .load8, .load32, .load64, .sfi_load8, .sfi_load64, .udiv, .sdiv, .urem, .branch, .jump, .ret => try stores.flush(),
                .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas, .atomic_fence => {
                    try stores.flush();
                    stores.clear();
                },
                .call, .call_indirect, .syscall, .memchr, .sfi_store8, .sfi_store64 => {
                    try stores.flush();
                    stores.invalidate();
                },
                else => {},
            }

            // First resolve operands through `canonical`.
            switch (op) {
                .const_u64 => {
                    const c = (@as(u64, rhss[i]) << 32) | @as(u64, lhss[i]);
                    is_const.set(i);
                    const_val[i] = c;
                    if (!release) continue;
                    const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = lhss[i], .rhs = rhss[i], .aux = NONE };
                    const existing = gvnLookup(gvn_slots, gvn_mask, key);
                    if (existing != NONE) {
                        canonical[i] = existing;
                        stats.cse_hits += 1;
                    } else {
                        try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                        if (c < 64 and ty == .u64 and block == 0 and small_const_ids[c] == NONE) {
                            small_const_ids[c] = i;
                        }
                    }
                },
                .fn_ptr, .str_ptr, .global_addr, .extern_addr => {
                    if (!release) continue;
                    const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = lhss[i], .rhs = rhss[i], .aux = auxs[i] };
                    const existing = gvnLookup(gvn_slots, gvn_mask, key);
                    if (existing != NONE) {
                        canonical[i] = existing;
                        stats.cse_hits += 1;
                    } else {
                        try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                    }
                },
                .copy => {
                    const src = canonical[lhss[i]];
                    canonical[i] = src;
                    if (is_const.get(src)) {
                        is_const.set(i);
                        const_val[i] = const_val[src];
                    }
                },
                .phi => {
                    const start = lhss[i];
                    const count = rhss[i];
                    const incs = func.phi_incomings.items[start .. start + count];
                    var same: ValueId = NONE;
                    var trivial = true;
                    for (incs) |*inc| {
                        // Only canonicalize values that are already strictly dominated/processed;
                        // back-edge values have canonical[v] == v initially so this is always safe.
                        inc.value = canonical[inc.value];
                        if (inc.value == i or inc.value == same) continue;
                        if (same == NONE) {
                            same = inc.value;
                        } else {
                            trivial = false;
                        }
                    }
                    if (trivial and same != NONE) {
                        canonical[i] = same;
                        if (is_const.get(same)) {
                            is_const.set(i);
                            const_val[i] = const_val[same];
                        }
                        stats.folded += 1;
                    }
                },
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
                => {
                    var a = canonical[lhss[i]];
                    var b = canonical[rhss[i]];
                    var cur_op = op;

                    // Commutative canonicalization: place constants on RHS, otherwise smaller id on LHS.
                    if (cur_op.isCommutative()) {
                        const a_is_c = is_const.get(a);
                        const b_is_c = is_const.get(b);
                        if ((a_is_c and !b_is_c) or (a_is_c == b_is_c and a > b)) {
                            const tmp = a;
                            a = b;
                            b = tmp;
                        }
                    }
                    lhss[i] = a;
                    rhss[i] = b;

                    // 1. Constant folding when both operands are constants.
                    if (is_const.get(a) and is_const.get(b)) {
                        if (foldBinop(cur_op, const_val[a], const_val[b])) |folded_val| {
                            ops[i] = .const_u64;
                            lhss[i] = @truncate(folded_val);
                            rhss[i] = @truncate(folded_val >> 32);
                            auxs[i] = NONE;
                            is_const.set(i);
                            const_val[i] = folded_val;
                            stats.folded += 1;
                            if (!release) continue;
                            const ckey: GvnKey = .{ .op = @backingInt(Op.const_u64), .ty = @backingInt(ty), .lhs = lhss[i], .rhs = rhss[i], .aux = NONE };
                            const ex = gvnLookup(gvn_slots, gvn_mask, ckey);
                            if (ex != NONE) {
                                canonical[i] = ex;
                                stats.cse_hits += 1;
                            } else {
                                try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, ckey, i);
                            }
                            continue;
                        }
                    }

                    // 2. Same-operand identities (x - x, x ^ x, x & x, x | x, x + x, cmp(x, x)).
                    if (!release) continue;
                    if (a == b) {
                        switch (cur_op) {
                            .sub, .subs_b, .bit_xor, .cmp_ne, .cmp_lt, .cmp_ult => {
                                ops[i] = .const_u64;
                                lhss[i] = 0;
                                rhss[i] = 0;
                                auxs[i] = NONE;
                                is_const.set(i);
                                const_val[i] = 0;
                                stats.folded += 1;
                                continue;
                            },
                            .cmp_eq, .cmp_le, .cmp_ule => {
                                ops[i] = .const_u64;
                                lhss[i] = 1;
                                rhss[i] = 0;
                                auxs[i] = NONE;
                                is_const.set(i);
                                const_val[i] = 1;
                                stats.folded += 1;
                                continue;
                            },
                            .bit_and, .bit_or => {
                                canonical[i] = a;
                                if (is_const.get(a)) {
                                    is_const.set(i);
                                    const_val[i] = const_val[a];
                                }
                                stats.folded += 1;
                                continue;
                            },
                            .add => {
                                // E-graph equivalence: x + x -> x << 1; and (y << k) + (y << k) -> y << (k + 1)!
                                if (a < orig_n and ops[a] == .shl and is_const.get(rhss[a])) {
                                    const k = const_val[rhss[a]];
                                    if (k < 63) {
                                        const k1_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, @intCast(k + 1));
                                        if (k1_id != NONE) {
                                            cur_op = .shl;
                                            a = lhss[a];
                                            b = k1_id;
                                            ops[i] = cur_op;
                                            lhss[i] = a;
                                            rhss[i] = b;
                                            stats.strength_reduced += 1;
                                        }
                                    }
                                } else {
                                    const one_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, 1);
                                    if (one_id != NONE) {
                                        cur_op = .shl;
                                        b = one_id;
                                        ops[i] = cur_op;
                                        lhss[i] = a;
                                        rhss[i] = b;
                                        stats.strength_reduced += 1;
                                    }
                                }
                            },
                            else => {},
                        }
                    }

                    // 3. Algebraic identities & strength reductions with constant RHS.
                    if (is_const.get(b)) {
                        const c = const_val[b];
                        var simplified = false;
                        switch (cur_op) {
                            .add, .sub, .bit_or, .bit_xor, .shl, .lsr, .asr => {
                                if (c == 0) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                }
                            },
                            .mul => {
                                if (c == 0) {
                                    ops[i] = .const_u64;
                                    lhss[i] = 0;
                                    rhss[i] = 0;
                                    is_const.set(i);
                                    const_val[i] = 0;
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c == 1) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c > 1 and (c & (c - 1)) == 0) {
                                    const shift: u6 = @intCast(@ctz(c));
                                    const shift_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, shift);
                                    if (shift_id != NONE) {
                                        cur_op = .shl;
                                        b = shift_id;
                                        ops[i] = .shl;
                                        lhss[i] = a;
                                        rhss[i] = b;
                                        stats.strength_reduced += 1;
                                    }
                                }
                            },
                            .udiv => {
                                if (c == 1) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c > 1 and (c & (c - 1)) == 0) {
                                    const shift: u6 = @intCast(@ctz(c));
                                    const shift_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, shift);
                                    if (shift_id != NONE) {
                                        cur_op = .lsr;
                                        b = shift_id;
                                        ops[i] = .lsr;
                                        lhss[i] = a;
                                        rhss[i] = b;
                                        stats.strength_reduced += 1;
                                    }
                                }
                            },
                            .sdiv => {
                                if (c == 1) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                }
                            },
                            .urem => {
                                if (c == 1) {
                                    ops[i] = .const_u64;
                                    lhss[i] = 0;
                                    rhss[i] = 0;
                                    is_const.set(i);
                                    const_val[i] = 0;
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c > 1 and (c & (c - 1)) == 0 and (c - 1) < 64) {
                                    const mask_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, @intCast(c - 1));
                                    if (mask_id != NONE) {
                                        cur_op = .bit_and;
                                        b = mask_id;
                                        ops[i] = .bit_and;
                                        lhss[i] = a;
                                        rhss[i] = b;
                                        stats.strength_reduced += 1;
                                    }
                                }
                            },
                            .bit_and => {
                                if (c == 0) {
                                    ops[i] = .const_u64;
                                    lhss[i] = 0;
                                    rhss[i] = 0;
                                    is_const.set(i);
                                    const_val[i] = 0;
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c == std.math.maxInt(u64)) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                }
                            },
                            else => {},
                        }
                        if (simplified) continue;
                    }

                    // 4. Dominator-scoped GVN / CSE lookup.
                    const key: GvnKey = .{ .op = @backingInt(cur_op), .ty = @backingInt(ty), .lhs = a, .rhs = b, .aux = NONE };
                    const existing = gvnLookup(gvn_slots, gvn_mask, key);
                    if (existing != NONE) {
                        canonical[i] = existing;
                        stats.cse_hits += 1;
                    } else {
                        try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                    }
                },
                .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {
                    const a = canonical[lhss[i]];
                    lhss[i] = a;
                    if (is_const.get(a)) {
                        const cv = const_val[a];
                        const folded: ?u64 = switch (op) {
                            .fneg => @bitCast(-@as(f64, @bitCast(cv))),
                            .fsqrt => blk: {
                                const fv: f64 = @bitCast(cv);
                                break :blk if (fv >= 0.0) @bitCast(@sqrt(fv)) else null;
                            },
                            .u64_to_f64 => @bitCast(@as(f64, @floatFromInt(cv))),
                            .i64_to_f64 => @bitCast(@as(f64, @floatFromInt(@as(i64, @bitCast(cv))))),
                            .f64_to_u64 => blk: {
                                const fv: f64 = @bitCast(cv);
                                break :blk if (std.math.isFinite(fv) and fv >= 0.0 and fv < 18446744073709551616.0) @as(u64, @intFromFloat(fv)) else null;
                            },
                            .f64_to_i64 => blk: {
                                const fv: f64 = @bitCast(cv);
                                break :blk if (std.math.isFinite(fv) and fv >= -9223372036854775808.0 and fv < 9223372036854775808.0) @bitCast(@as(i64, @intFromFloat(fv))) else null;
                            },
                            else => null,
                        };
                        if (folded) |folded_val| {
                            ops[i] = .const_u64;
                            lhss[i] = @truncate(folded_val);
                            rhss[i] = @truncate(folded_val >> 32);
                            auxs[i] = NONE;
                            is_const.set(i);
                            const_val[i] = folded_val;
                            stats.folded += 1;
                            if (!release) continue;
                            const ckey: GvnKey = .{ .op = @backingInt(Op.const_u64), .ty = @backingInt(ty), .lhs = lhss[i], .rhs = rhss[i], .aux = NONE };
                            const ex = gvnLookup(gvn_slots, gvn_mask, ckey);
                            if (ex != NONE) {
                                canonical[i] = ex;
                                stats.cse_hits += 1;
                            } else {
                                try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, ckey, i);
                            }
                            continue;
                        }
                    }
                    if (!release) continue;
                    const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = a, .rhs = NONE, .aux = NONE };
                    const existing = gvnLookup(gvn_slots, gvn_mask, key);
                    if (existing != NONE) {
                        canonical[i] = existing;
                        stats.cse_hits += 1;
                    } else {
                        try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                    }
                },
                .select => {
                    const c = canonical[lhss[i]];
                    const t = canonical[rhss[i]];
                    const f = canonical[auxs[i]];
                    lhss[i] = c;
                    rhss[i] = t;
                    auxs[i] = f;
                    if (is_const.get(c)) {
                        const chosen = if (const_val[c] != 0) t else f;
                        canonical[i] = chosen;
                        if (is_const.get(chosen)) {
                            is_const.set(i);
                            const_val[i] = const_val[chosen];
                        }
                        stats.folded += 1;
                    } else if (t == f) {
                        canonical[i] = t;
                        if (is_const.get(t)) {
                            is_const.set(i);
                            const_val[i] = const_val[t];
                        }
                        stats.folded += 1;
                    } else {
                        if (!release) continue;
                        const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = c, .rhs = t, .aux = f };
                        const existing = gvnLookup(gvn_slots, gvn_mask, key);
                        if (existing != NONE) {
                            canonical[i] = existing;
                            stats.cse_hits += 1;
                        } else {
                            try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                        }
                    }
                },
                .gep => {
                    const base = canonical[lhss[i]];
                    const idx_v = canonical[rhss[i]];
                    lhss[i] = base;
                    rhss[i] = idx_v;
                    if (is_const.get(idx_v) and const_val[idx_v] == 0) {
                        canonical[i] = base;
                        stats.folded += 1;
                    } else {
                        if (!release) continue;
                        const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = base, .rhs = idx_v, .aux = auxs[i] };
                        const existing = gvnLookup(gvn_slots, gvn_mask, key);
                        if (existing != NONE) {
                            canonical[i] = existing;
                            stats.cse_hits += 1;
                        } else {
                            try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                        }
                    }
                },
                .load8, .load32, .load64, .store8, .store32, .store64 => {
                    const is_store = op == .store8 or op == .store32 or op == .store64;
                    const offset = if (is_store) &auxs[i] else &rhss[i];
                    var ptr = canonical[lhss[i]];
                    var hops: usize = 0;
                    while (hops < 4 and ptr < orig_n and ops[ptr] == .gep) : (hops += 1) {
                        const g_idx = rhss[ptr];
                        if (!is_const.get(g_idx)) break;
                        // Widen before scaling so negative index bit patterns and
                        // oversized displacements cannot wrap into a u32 offset.
                        const new_off = @as(u128, const_val[g_idx]) * auxs[ptr] + offset.*;
                        if (new_off > std.math.maxInt(u32)) break;
                        ptr = canonical[lhss[ptr]];
                        offset.* = @intCast(new_off);
                        stats.folded += 1;
                    }
                    lhss[i] = ptr;
                    if (is_store) rhss[i] = canonical[rhss[i]];
                },
                .atomic_load, .sfi_load8, .sfi_load64, .branch => {
                    lhss[i] = canonical[lhss[i]];
                },
                .ret => {
                    if (lhss[i] != NONE) lhss[i] = canonical[lhss[i]];
                },
                .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .sfi_store8, .sfi_store64 => {
                    lhss[i] = canonical[lhss[i]];
                    rhss[i] = canonical[rhss[i]];
                },
                .atomic_cas, .memchr => {
                    lhss[i] = canonical[lhss[i]];
                    rhss[i] = canonical[rhss[i]];
                    auxs[i] = canonical[auxs[i]];
                },
                .call, .call_indirect, .syscall => {
                    if (op == .call_indirect) auxs[i] = canonical[auxs[i]];
                    const start = lhss[i];
                    const argc = rhss[i];
                    for (func.call_args.items[start .. start + argc]) |*a| {
                        a.* = canonical[a.*];
                    }
                },
                .param, .stack_alloc, .block, .jump, .atomic_fence, .nop => {},
            }

            const width: u8 = switch (op) {
                .load8, .store8 => 1,
                .load32, .store32 => 4,
                .load64, .store64 => 8,
                else => 0,
            };
            const ptr = lhss[i];
            if (op == .store8 or op == .store32 or op == .store64) {
                try stores.store(i, width);
            } else if (width != 0 and ptr < orig_n and ops[ptr] == .stack_alloc and @as(u64, rhss[i]) + width <= lhss[ptr]) {
                if (stores.get(ptr, rhss[i], width)) |v| {
                    const mask: u64 = if (width == 1) 0xff else 0xffffffff;
                    if (width == 8 or (is_const.get(v) and const_val[v] <= mask)) {
                        canonical[i] = v;
                        if (is_const.get(v)) {
                            is_const.set(i);
                            const_val[i] = const_val[v];
                        }
                    } else if (is_const.get(v)) {
                        const_val[i] = const_val[v] & mask;
                        is_const.set(i);
                        func.insts.set(i, Inst.makeConst(ty, const_val[i]));
                    } else {
                        const m = &narrow_masks[@intFromBool(width == 4)];
                        if (m.* == NONE) {
                            if (hoisted_consts.items.len == max_hoisted) continue;
                            m.* = @intCast(orig_n + hoisted_consts.items.len);
                            try hoisted_consts.append(scratch, Inst.makeConst(.u64, mask));
                            is_const.set(m.*);
                            const_val[m.*] = mask;
                        }
                        ops[i] = .bit_and;
                        lhss[i] = v;
                        rhss[i] = m.*;
                    }
                    stats.folded += 1;
                }
            }
        }
        try stores.flush();
    }

    // Reuse the dead constant flags as traversal marks.
    const visited = is_const;
    visited.clearAll();
    var path: std.ArrayListUnmanaged(ValueId) = .empty;
    // Forward block references can leave chains. Flatten once before DCE.
    for (canonical[0..orig_n], 0..) |parent, id| {
        if (parent == id) continue;
        var root: ValueId = @intCast(id);
        // Unreachable cycles of trivial phis may have no external value.
        while (canonical[root] != root and !visited.get(root)) {
            visited.set(root);
            try path.append(scratch, root);
            root = canonical[root];
        }
        if (visited.get(root)) canonical[root] = root;
        for (path.items) |v| {
            canonical[v] = root;
            visited.clear(v);
        }
        path.clearRetainingCapacity();
    }
    for (func.phi_incomings.items) |*inc| inc.value = canonical[inc.value];

    if (has_candidate) {
        escapes.canon = canonical;
        escapes.scan(true);
    }
    // Run O(n) Dead Code Elimination + Compaction (integrating any hoisted constants at block 0).
    const removed = try compactAndDce(allocator, scratch, func, local, hoisted_consts.items, canonical[0 .. orig_n + hoisted_consts.items.len], has_stack_alloc, module_opt, if (release) dom else null, hot_cold_layout, &stats);
    stats.dce_removed = removed;
    return stats;
}

fn foldBinop(op: Op, a: u64, b: u64) ?u64 {
    return switch (op) {
        .add => a +% b,
        .sub => a -% b,
        .mul => a *% b,
        .umulh => @intCast((@as(u128, a) * @as(u128, b)) >> 64),
        .adds_c => @addWithOverflow(a, b)[1],
        .subs_b => @subWithOverflow(a, b)[1],
        .udiv => if (b != 0) a / b else null,
        .sdiv => blk: {
            const sa: i64 = @bitCast(a);
            const sb: i64 = @bitCast(b);
            if (sb == 0 or (sa == std.math.minInt(i64) and sb == -1)) break :blk null;
            break :blk @bitCast(@divTrunc(sa, sb));
        },
        .urem => if (b != 0) a % b else null,
        .bit_and => a & b,
        .bit_or => a | b,
        .bit_xor => a ^ b,
        .shl => a << @truncate(b),
        .lsr => a >> @truncate(b),
        .asr => blk: {
            const sa: i64 = @bitCast(a);
            break :blk @bitCast(sa >> @truncate(b));
        },
        .cmp_eq => @intFromBool(a == b),
        .cmp_ne => @intFromBool(a != b),
        .cmp_lt => @intFromBool(@as(i64, @bitCast(a)) < @as(i64, @bitCast(b))),
        .cmp_le => @intFromBool(@as(i64, @bitCast(a)) <= @as(i64, @bitCast(b))),
        .cmp_ult => @intFromBool(a < b),
        .cmp_ule => @intFromBool(a <= b),
        .fadd => @bitCast(@as(f64, @bitCast(a)) + @as(f64, @bitCast(b))),
        .fsub => @bitCast(@as(f64, @bitCast(a)) - @as(f64, @bitCast(b))),
        .fmul => @bitCast(@as(f64, @bitCast(a)) * @as(f64, @bitCast(b))),
        .fdiv => @bitCast(@as(f64, @bitCast(a)) / @as(f64, @bitCast(b))),
        .fcmp_eq => @intFromBool(@as(f64, @bitCast(a)) == @as(f64, @bitCast(b))),
        .fcmp_ne => @intFromBool(@as(f64, @bitCast(a)) != @as(f64, @bitCast(b))),
        .fcmp_lt => @intFromBool(@as(f64, @bitCast(a)) < @as(f64, @bitCast(b))),
        .fcmp_le => @intFromBool(@as(f64, @bitCast(a)) <= @as(f64, @bitCast(b))),
        else => null,
    };
}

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
            if (switch (ops[end]) {
                .ret => func.isColdBlock(b, module_opt),
                .jump => f < n and f != 0 and cold.get(f),
                .branch => t < n and f < n and t != 0 and f != 0 and cold.get(t) and cold.get(f),
                else => false,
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
fn compactAndDce(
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
        const store_width: u32 = switch (op) {
            .store8 => 1,
            .store32 => 4,
            .store64 => 8,
            else => 0,
        };
        if (store_width != 0 and has_stack_alloc and local.get(lhss[i]) and @as(u64, auxs[i]) + store_width <= lhss[lhss[i]]) {
            links[i] = links[lhss[i]];
            links[lhss[i]] = @intCast(i);
        } else if (op.isSideEffecting() or switch (op) {
            .sfi_load8, .sfi_load64 => true,
            .load8, .load32, .load64 => blk: {
                const ptr = canonical[lhss[i]];
                const width: u32 = if (op == .load8) 1 else if (op == .load32) 4 else 8;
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
        if (ops[id] == .load8 or ops[id] == .load32 or ops[id] == .load64) {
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
            .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .atomic_fence, .nop => {},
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
            .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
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
    errdefer if (!in_place) new_insts.deinit(allocator);

    var new_phi_incomings: std.ArrayListUnmanaged(PhiIncoming) = .empty;
    errdefer new_phi_incomings.deinit(allocator);
    var new_call_args: std.ArrayListUnmanaged(ValueId) = .empty;
    errdefer new_call_args.deinit(allocator);
    if (in_place) {
        new_insts = func.insts;
    } else {
        try new_insts.setCapacity(allocator, live_count);
        if (func.phi_incomings.items.len > 0)
            try new_phi_incomings.ensureTotalCapacity(allocator, func.phi_incomings.items.len);
        if (func.call_args.items.len > 0)
            try new_call_args.ensureTotalCapacity(allocator, func.call_args.items.len);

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
            .branch => {
                n_auxs[idx] = layout.map(n_auxs[idx]);
                n_rhss[idx] = layout.map(n_rhss[idx]);
            },
            else => {},
        }
        switch (n_ops[idx]) {
            .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .atomic_fence, .nop => {},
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
            .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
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
                    try new_phi_incomings.append(allocator, .{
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
                    try new_call_args.append(allocator, resolveNew(canonical, remap, a));
                }
                n_lhss[idx] = new_start;
            },
        }
    }

    if (in_place) return 0;
    const removed: u32 = if (orig_n > new_insts.len) @intCast(orig_n - new_insts.len) else 0;

    func.insts.deinit(allocator);
    func.insts = new_insts;
    func.phi_incomings.deinit(allocator);
    func.phi_incomings = new_phi_incomings;
    func.call_args.deinit(allocator);
    func.call_args = new_call_args;

    return removed;
}

/// Inlines small straight-line leaf functions (no calls/syscalls/memchr, <= `max_insts`)
/// directly at call sites across the module, returning the number of inlined call sites.
pub fn inlineSmallFunctions(allocator: Allocator, module: *Module, max_insts: usize) !u32 {
    return inlineSmallFunctionsTracked(allocator, module, max_insts, null);
}

const CalleeMapEntry = struct {
    kind: enum(u8) { none, local, caller } = .none,
    val: ValueId = NONE,
};

fn inlineSmallFunctionsTracked(allocator: Allocator, module: *Module, max_insts: usize, modified: ?[]bool) !u32 {
    if (modified) |mask| @memset(mask, false);
    const n_fns = module.functions.items.len;
    if (n_fns == 0) return 0;

    var scratch_arena = std.heap.ArenaAllocator.init(allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    // Classify eligible straight-line pure/leaf callees (`bb0 -> jump* -> ret`, no branches/loops/calls).
    var eligible = try l1.DenseBitset.init(scratch, n_fns);
    defer eligible.deinit(scratch);
    for (module.functions.items, 0..) |*f, fi| {
        var ok = f.blocks.items.len >= 1 and f.blocks.items.len <= 64 and f.insts.len <= max_insts and f.insts.len >= 2;
        if (ok) {
            const ops = f.insts.items(.op);
            const lhs = f.insts.items(.lhs);
            const aux = f.insts.items(.aux);
            var visited: u64 = 0;
            var cur: BlockId = 0;
            var steps: usize = 0;
            var reached_ret = false;
            while (steps < f.blocks.items.len) : (steps += 1) {
                const bit: u64 = @as(u64, 1) << @intCast(cur);
                if ((visited & bit) != 0) {
                    ok = false;
                    break;
                }
                visited |= bit;
                const binfo = f.blocks.items[cur];
                if (binfo.inst_end <= binfo.inst_start) {
                    ok = false;
                    break;
                }
                var ci = binfo.inst_start + 1;
                while (ci + 1 < binfo.inst_end) : (ci += 1) {
                    const op = ops[ci];
                    if (op == .call or op == .call_indirect or op == .syscall or op == .memchr or op == .phi or op == .jump or op == .branch or op == .ret) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) break;
                const term_idx = binfo.inst_end - 1;
                switch (ops[term_idx]) {
                    .jump => {
                        const tgt = aux[term_idx];
                        if (tgt >= f.blocks.items.len) {
                            ok = false;
                            break;
                        }
                        cur = tgt;
                    },
                    .ret => {
                        var base = lhs[term_idx];
                        while (base != NONE and (ops[base] == .gep or ops[base] == .copy)) {
                            if (lhs[base] >= base) {
                                ok = false;
                                break;
                            }
                            base = lhs[base];
                        }
                        if (base != NONE and ops[base] == .stack_alloc) ok = false;
                        reached_ret = true;
                        break;
                    },
                    else => {
                        ok = false;
                        break;
                    },
                }
            }
            if (!reached_ret) ok = false;
        }
        if (ok) eligible.set(fi);
    }

    var inlined_count: u32 = 0;

    for (module.functions.items, 0..) |*caller, caller_idx| {
        const ahead = caller_idx + l1.PREFETCH_DISTANCE;
        if (ahead < n_fns) l1.FrontierPrefetch.prefetchFunction(&module.functions.items[ahead]);
        if (caller.insts.len > 8192) continue;
        const c_ops = caller.insts.items(.op);
        const c_auxs = caller.insts.items(.aux);
        var added: usize = 0;
        var has_inlineable = false;
        for (0..caller.insts.len) |i| {
            if (c_ops[i] == .call and c_auxs[i] != caller_idx and c_auxs[i] < n_fns and eligible.get(c_auxs[i])) {
                has_inlineable = true;
                added += module.functions.items[c_auxs[i]].insts.len - 2;
                if (added > 4096) break;
            }
        }
        if (!has_inlineable or added > 4096) continue;

        const orig_n = caller.insts.len;
        const remap = try scratch.alloc(ValueId, orig_n);
        @memset(remap, NONE);

        var new_insts: std.MultiArrayList(Inst) = .{};
        errdefer new_insts.deinit(allocator);
        try new_insts.ensureTotalCapacity(allocator, orig_n + added);

        var new_phis: std.ArrayListUnmanaged(PhiIncoming) = .empty;
        errdefer new_phis.deinit(allocator);
        var new_call_args: std.ArrayListUnmanaged(ValueId) = .empty;
        errdefer new_call_args.deinit(allocator);

        const ParamFixup = struct {
            new_inst: u32,
            field: enum { lhs, rhs, aux },
            old_caller_val: ValueId,
        };
        var param_fixups: std.ArrayListUnmanaged(ParamFixup) = .empty;
        const RetParamFixup = struct {
            old_call_id: u32,
            old_caller_val: ValueId,
        };
        var ret_param_fixups: std.ArrayListUnmanaged(RetParamFixup) = .empty;

        const c_lhss = caller.insts.items(.lhs);
        const c_rhss = caller.insts.items(.rhs);

        // Pass 1: Clone caller blocks, splicing eligible callees inline at call sites.
        for (caller.blocks.items) |*blk| {
            const old_start = blk.inst_start;
            const old_end = blk.inst_end;
            const new_start: u32 = @intCast(new_insts.len);

            var i: u32 = old_start;
            while (i < old_end) : (i += 1) {
                const inst = caller.insts.get(i);
                if (inst.op == .call and inst.aux != caller_idx and inst.aux < n_fns and eligible.get(inst.aux)) {
                    const callee = &module.functions.items[inst.aux];
                    const call_args = caller.callArgsOf(i);
                    const callee_map = try scratch.alloc(CalleeMapEntry, callee.insts.len);
                    @memset(callee_map, .{});

                    var ret_val: CalleeMapEntry = .{};
                    var cur_cblk: BlockId = 0;
                    while (true) {
                        const cb = callee.blocks.items[cur_cblk];
                        var next_cblk: ?BlockId = null;
                        for (cb.inst_start..cb.inst_end) |ci| {
                            const cinst = callee.insts.get(ci);
                            switch (cinst.op) {
                                .block, .nop => {},
                                .jump => next_cblk = cinst.aux,
                                .param => {
                                    // Defer caller-value lookup to Pass 2 so non-topological block order is 100% sound.
                                    callee_map[ci] = .{ .kind = .caller, .val = call_args[cinst.aux] };
                                },
                                .ret => {
                                    if (cinst.lhs != NONE) ret_val = callee_map[cinst.lhs];
                                },
                                else => {
                                    var cloned = cinst;
                                    const nid: ValueId = @intCast(new_insts.len);
                                    try remapSingleInstOperandsWithFixups(scratch, &cloned, callee_map, nid, &param_fixups);
                                    callee_map[ci] = .{ .kind = .local, .val = nid };
                                    try new_insts.append(allocator, cloned);
                                },
                            }
                        }
                        if (next_cblk) |nb| {
                            cur_cblk = nb;
                        } else break;
                    }
                    if (ret_val.kind == .caller) {
                        try ret_param_fixups.append(scratch, .{ .old_call_id = i, .old_caller_val = ret_val.val });
                        remap[i] = NONE;
                    } else {
                        remap[i] = ret_val.val;
                    }
                    if (modified) |mask| mask[caller_idx] = true;
                    inlined_count += 1;
                } else {
                    const nid: ValueId = @intCast(new_insts.len);
                    remap[i] = nid;
                    try new_insts.append(allocator, inst);
                }
            }

            blk.inst_start = new_start;
            blk.inst_end = @intCast(new_insts.len);
        }

        // Resolve chained identity-passthrough inlined return values (`fn id(x) { return x; }`)
        // to a fixpoint so arbitrary non-topological block orders resolve cleanly.
        var rp_iter: usize = 0;
        while (rp_iter < ret_param_fixups.items.len) : (rp_iter += 1) {
            var changed = false;
            for (ret_param_fixups.items) |rf| {
                if (remap[rf.old_call_id] == NONE) {
                    const target = remap[rf.old_caller_val];
                    if (target != NONE) {
                        remap[rf.old_call_id] = target;
                        changed = true;
                    }
                }
            }
            if (!changed) break;
        }

        // Patch deferred callee-param operand references now that `remap` is complete for all blocks.
        {
            const n_lhss_fix = new_insts.items(.lhs);
            const n_rhss_fix = new_insts.items(.rhs);
            const n_auxs_fix = new_insts.items(.aux);
            for (param_fixups.items) |pf| {
                const resolved = remap[pf.old_caller_val];
                switch (pf.field) {
                    .lhs => n_lhss_fix[pf.new_inst] = resolved,
                    .rhs => n_rhss_fix[pf.new_inst] = resolved,
                    .aux => n_auxs_fix[pf.new_inst] = resolved,
                }
            }
        }

        // Pass 2: Remap caller's non-inlined instruction operands (only entries originally from caller).
        // Identify caller instructions via `remap` values; actually any caller instruction sits at `remap[old_i]`
        // (and wasn't replaced by an inlined ret_val). Remap using old indices directly!
        const n_ops = new_insts.items(.op);
        const n_lhss = new_insts.items(.lhs);
        const n_rhss = new_insts.items(.rhs);
        const n_auxs = new_insts.items(.aux);

        for (0..orig_n) |old_i| {
            const old_op = c_ops[old_i];
            if (old_op == .call and c_auxs[old_i] != caller_idx and c_auxs[old_i] < n_fns and eligible.get(c_auxs[old_i])) {
                continue; // Already spliced and remapped!
            }
            const ni = remap[old_i];
            if (ni == NONE) continue;
            switch (n_ops[ni]) {
                .atomic_fence, .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .nop => {},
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
                .atomic_store,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .store8,
                .store32,
                .store64,
                .gep,
                .sfi_store8,
                .sfi_store64,
                => {
                    n_lhss[ni] = remap[c_lhss[old_i]];
                    n_rhss[ni] = remap[c_rhss[old_i]];
                },
                .atomic_cas, .select, .memchr => {
                    n_lhss[ni] = remap[c_lhss[old_i]];
                    n_rhss[ni] = remap[c_rhss[old_i]];
                    n_auxs[ni] = remap[c_auxs[old_i]];
                },
                .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .copy => {
                    n_lhss[ni] = remap[c_lhss[old_i]];
                },
                .ret => {
                    if (c_lhss[old_i] != NONE) n_lhss[ni] = remap[c_lhss[old_i]];
                },
                .phi => {
                    const new_start: u32 = @intCast(new_phis.items.len);
                    for (caller.phiArgsOf(old_i)) |inc| {
                        try new_phis.append(allocator, .{ .block = inc.block, .value = remap[inc.value] });
                    }
                    n_lhss[ni] = new_start;
                },
                .call, .call_indirect, .syscall => {
                    if (old_op == .call_indirect) n_auxs[ni] = remap[c_auxs[old_i]];
                    const new_start: u32 = @intCast(new_call_args.items.len);
                    for (caller.callArgsOf(old_i)) |a| {
                        try new_call_args.append(allocator, remap[a]);
                    }
                    n_lhss[ni] = new_start;
                },
            }
        }

        caller.insts.deinit(allocator);
        caller.insts = new_insts;
        caller.phi_incomings.deinit(allocator);
        caller.phi_incomings = new_phis;
        caller.call_args.deinit(allocator);
        caller.call_args = new_call_args;
    }

    return inlined_count;
}

fn remapSingleInstOperandsWithFixups(
    scratch: Allocator,
    inst: *Inst,
    map: []const CalleeMapEntry,
    new_inst_id: u32,
    fixups: anytype,
) !void {
    const apply = struct {
        fn f(sc: Allocator, slot: *u32, m: []const CalleeMapEntry, nid: u32, fld: anytype, fx: anytype) !void {
            const mapped = m[slot.*];
            if (mapped.kind == .caller) {
                try fx.append(sc, .{ .new_inst = nid, .field = fld, .old_caller_val = mapped.val });
                slot.* = NONE;
            } else {
                slot.* = mapped.val;
            }
        }
    }.f;

    switch (inst.op) {
        .atomic_fence, .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .nop, .phi, .call, .call_indirect, .syscall => {},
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
        .atomic_store,
        .atomic_rmw_add,
        .atomic_rmw_sub,
        .atomic_rmw_xchg,
        .atomic_rmw_and,
        .atomic_rmw_or,
        .atomic_rmw_xor,
        .store8,
        .store32,
        .store64,
        .gep,
        .sfi_store8,
        .sfi_store64,
        => {
            try apply(scratch, &inst.lhs, map, new_inst_id, .lhs, fixups);
            try apply(scratch, &inst.rhs, map, new_inst_id, .rhs, fixups);
        },
        .atomic_cas, .select, .memchr => {
            try apply(scratch, &inst.lhs, map, new_inst_id, .lhs, fixups);
            try apply(scratch, &inst.rhs, map, new_inst_id, .rhs, fixups);
            try apply(scratch, &inst.aux, map, new_inst_id, .aux, fixups);
        },
        .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .copy => {
            try apply(scratch, &inst.lhs, map, new_inst_id, .lhs, fixups);
        },
        .ret => {
            if (inst.lhs != NONE) {
                try apply(scratch, &inst.lhs, map, new_inst_id, .lhs, fixups);
            }
        },
    }
}

const work_pool = @import("../fast/work_pool.zig");

// Only durable output buffers use the potentially single-threaded module allocator.
const OutputAllocator = struct {
    child: Allocator,
    mutex: std.Io.Mutex = .init,

    fn alloc(ctx: *anyopaque, len: usize, alignment: std.mem.Alignment, ra: usize) ?[*]u8 {
        const self: *@This() = @ptrCast(@alignCast(ctx));
        const io = std.Io.Threaded.global_single_threaded.io();
        self.mutex.lockUncancelable(io);
        defer self.mutex.unlock(io);
        return self.child.rawAlloc(len, alignment, ra);
    }

    fn free(ctx: *anyopaque, bytes: []u8, alignment: std.mem.Alignment, ra: usize) void {
        const self: *@This() = @ptrCast(@alignCast(ctx));
        const io = std.Io.Threaded.global_single_threaded.io();
        self.mutex.lockUncancelable(io);
        defer self.mutex.unlock(io);
        self.child.rawFree(bytes, alignment, ra);
    }

    fn allocator(self: *@This()) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = Allocator.noResize, .remap = Allocator.noRemap, .free = free } };
    }
};

fn mergeStats(total: *OptStats, s: OptStats) void {
    total.folded += s.folded;
    total.cse_hits += s.cse_hits;
    total.strength_reduced += s.strength_reduced;
    total.dce_removed += s.dce_removed;
    total.blocks_reordered += s.blocks_reordered;
    total.l1_slab_hits += s.l1_slab_hits;
    total.l1_overflow_allocs += s.l1_overflow_allocs;
}

pub const OptLevel = enum { dev, release };
pub const OptimizeOptions = struct {
    level: OptLevel = .release,
    jobs: u32 = 0,
    hot_cold_layout: bool = true,
};

// A null level selects read-only validation.
fn runBatch(
    comptime level: ?OptLevel,
    allocator: Allocator,
    module: if (level != null) *Module else *const Module,
    modified: ?[]const bool,
    jobs: u32,
    pool_opt: ?*work_pool.WorkPool,
    slabs_opt: ?*l1.L1SlabPool,
    layout: bool,
) (if (level != null) anyerror else ValidateError)!OptStats {
    const Failure = if (level != null) anyerror else ValidateError;
    const Batch = struct {
        order: []usize,
        claimed: []std.atomic.Value(bool),
        mod: @TypeOf(module),
        output: OutputAllocator,
        slabs: *l1.L1SlabPool,
        layout_enabled: bool,
        errors: []?Failure,
        stats: []OptStats,

        fn heavier(mod: *const Module, a: usize, b: usize) bool {
            return mod.functions.items[a].insts.len > mod.functions.items[b].insts.len;
        }

        fn run(self: *@This(), index: usize, worker: *work_pool.WorkerCtx) void {
            const id = worker.worker_id;
            if (self.errors[id] != null) return;
            // An optimizer permanently claims its index before replacing buffers.
            // The one lookahead reader can borrow an unclaimed index briefly.
            if (level == null) {
                l1.FrontierPrefetch.prefetchFunctionAhead(self.mod.functions.items, self.order, index);
            } else {
                const ahead = index + l1.PREFETCH_DISTANCE;
                if (ahead < self.order.len and !self.claimed[ahead].swap(true, .acquire)) {
                    l1.FrontierPrefetch.prefetchFunctionAhead(self.mod.functions.items, self.order, index);
                    self.claimed[ahead].store(false, .release);
                }
                while (self.claimed[index].swap(true, .acquire)) std.atomic.spinLoopHint();
            }
            const slab = self.slabs.slabFor(id);
            defer slab.reset();
            const f = &self.mod.functions.items[self.order[index]];
            if (level) |mode| {
                const stats = optimizeFuncWithSlab(mode, self.output.allocator(), f, slab, self.mod, self.layout_enabled) catch |err| {
                    self.errors[id] = err;
                    return;
                };
                mergeStats(&self.stats[id], stats);
            } else {
                validateFuncWithScratch(slab.allocator(), f, self.mod) catch |err| {
                    self.errors[id] = err;
                };
            }
        }
    };
    const indices = try allocator.alloc(usize, module.functions.items.len);
    defer allocator.free(indices);
    var count: usize = 0;
    for (0..indices.len) |i| {
        if (modified) |mask| if (!mask[i]) continue;
        indices[count] = i;
        count += 1;
    }
    const order = indices[0..count];
    const claimed = try allocator.alloc(std.atomic.Value(bool), if (level == null) 0 else count);
    defer allocator.free(claimed);
    @memset(claimed, .init(false));
    std.mem.sortUnstable(usize, order, module, Batch.heavier);
    const lease = if (pool_opt == null) work_pool.acquirePool(std.Io.Threaded.global_single_threaded.io(), jobs) catch |err| {
        if (level != null) return err;
        return error.OutOfMemory;
    } else null;
    defer if (lease) |owned| owned.release();
    const pool = pool_opt orelse lease.?.pool;
    var local_slabs = if (slabs_opt == null) try l1.L1SlabPool.init(std.heap.smp_allocator, std.heap.smp_allocator, pool.threadCount()) else null;
    defer if (local_slabs) |*owned| owned.deinit();
    const errors = try allocator.alloc(?Failure, pool.threadCount());
    defer allocator.free(errors);
    @memset(errors, null);
    const worker_stats = try allocator.alloc(OptStats, pool.threadCount());
    defer allocator.free(worker_stats);
    @memset(worker_stats, .{});
    var batch = Batch{
        .errors = errors,
        .stats = worker_stats,
        .order = order,
        .claimed = claimed,
        .mod = module,
        .output = .{ .child = allocator },
        .slabs = slabs_opt orelse &local_slabs.?,
        .layout_enabled = layout,
    };
    pool.parallelForLpt(order.len, &batch, Batch.run);
    var total: OptStats = .{};
    for (batch.errors, batch.stats) |failure, stats| {
        if (failure) |err| return err;
        mergeStats(&total, stats);
    }
    if (local_slabs) |*owned| total.recordSlab(owned.collectStats());
    return total;
}

pub fn optimizeModule(allocator: Allocator, module: *Module) !OptStats {
    return optimizeModuleWithOptions(allocator, module, .{ .level = .release });
}

pub fn optimizeModuleWithOptions(allocator: Allocator, module: *Module, opts: OptimizeOptions) !OptStats {
    if (opts.level == .dev) return runBatch(.dev, allocator, module, null, opts.jobs, null, null, opts.hot_cold_layout);
    const parallel = opts.jobs != 0 or module.functions.items.len >= 12;
    const lease = if (parallel) try work_pool.acquirePool(std.Io.Threaded.global_single_threaded.io(), opts.jobs) else null;
    defer if (lease) |owned| owned.release();
    const workers = if (lease) |owned| owned.pool.threadCount() else 1;
    var slab_pool = try l1.L1SlabPool.init(std.heap.smp_allocator, std.heap.smp_allocator, workers);
    defer slab_pool.deinit();
    var total: OptStats = .{};
    const modified = try allocator.alloc(bool, module.functions.items.len);
    defer allocator.free(modified);
    @memset(modified, true);
    for (0..4) |round| {
        if (round != 0 and try inlineSmallFunctionsTracked(allocator, module, 155, modified) == 0) break;
        if (lease) |owned| {
            mergeStats(&total, try runBatch(.release, allocator, module, modified, opts.jobs, owned.pool, &slab_pool, opts.hot_cold_layout));
        } else {
            for (module.functions.items, modified) |*f, changed| {
                if (!changed) continue;
                const slab = slab_pool.slabFor(0);
                defer slab.reset();
                mergeStats(&total, try optimizeFuncWithSlab(.release, allocator, f, slab, module, opts.hot_cold_layout));
            }
        }
    }
    total.recordSlab(slab_pool.collectStats());
    return total;
}

test "parallel optimization eliminates forwarded slots but respects overlap and truncation" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    for (0..12) |i| {
        var b = try ssa.SsaBuilder.init(a, "slot", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const input = try b.param(0);
        const slot = try b.stackAlloc(16, 8);
        try b.store64(slot, input, 0);
        // A byte at offset 8 is disjoint. At offset 7 it kills the wide store.
        try b.store8(slot, input, if (i % 3 == 1) 7 else 8);
        try b.ret(if (i % 3 == 2) try b.load8(slot, 8) else try b.load64(slot, 0));
        _ = try module.addFunction(a, try b.finish());
    }
    try validateModule(a, &module);
    _ = try optimizeModule(a, &module);
    try validateModule(a, &module);
    for (module.functions.items, 0..) |*func, i| {
        const ops = func.insts.items(.op);
        const result = func.insts.items(.lhs)[ops.len - 1];
        if (i % 3 == 0) {
            try std.testing.expectEqual(Op.param, ops[result]);
            try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
        } else if (i % 3 == 1) {
            try std.testing.expectEqual(Op.load64, ops[result]);
            try std.testing.expect(std.mem.findScalar(Op, ops, .store64) != null);
            try std.testing.expect(std.mem.findScalar(Op, ops, .store8) != null);
        } else {
            try std.testing.expect(ops[result] != .param);
        }
    }
}

test "dominator intervals separate siblings and exclude unreachable blocks" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "diamond", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    const dead = try b.createBlock();
    b.switchToBlock(entry);
    const cond = try b.param(0);
    try b.branch(cond, left, right);
    b.switchToBlock(left);
    try b.jump(join);
    b.switchToBlock(right);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(cond);
    b.switchToBlock(dead);
    try b.ret(try b.constU64(0));
    var f = try b.finish();
    defer f.deinit(a);
    var dom = try computeDominators(a, &f);
    defer dom.deinit(a);
    try std.testing.expect(dom.dominates(entry, join));
    try std.testing.expect(!dom.dominates(left, right));
    try std.testing.expect(!dom.dominates(right, join));
    try std.testing.expect(!dom.dominates(entry, dead));
    try std.testing.expect(dom.dominates(dead, dead));
    try std.testing.expectEqual(NONE, dom.tin[dead]);
    try std.testing.expectEqual(NONE, dom.tout[dead]);
}

test "packed local stores forward little-endian values until an overlapping write" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |overlap| {
        var b = try ssa.SsaBuilder.init(a, "pack", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const input = try b.param(0);
        const slot = try b.stackAlloc(16, 8);
        for (0..8) |k| try b.store8(slot, try b.constU64(k + 1), @intCast(k));
        try b.store8(slot, input, if (overlap) 7 else 8);
        try b.ret(try b.load64(slot, 0));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try optimizeFunc(a, &f);
        try validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        const result = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
        if (overlap) {
            try std.testing.expectEqual(Op.load64, result.op);
            try std.testing.expect(std.mem.findScalar(Op, ops, .store64) != null);
        } else {
            try std.testing.expectEqual(Op.const_u64, result.op);
            try std.testing.expectEqual(@as(u64, 0x0807060504030201), result.constVal());
        }
    }
}

test "pruning walks calls, function pointers and only referenced vtable ranges" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const table = try m.addVtable(a, &.{ 0, 4, 5 });
    for (0..6) |i| {
        var b = try ssa.SsaBuilder.init(a, "node", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        if (i == 1) _ = try b.call(2, .u64, &.{});
        if (i == 2) _ = try b.fnPtr(3);
        if (i == 3) _ = try b.strPtr(table + 4, 4);
        try b.ret(try b.constU64(i));
        var finished = try b.finish();
        errdefer finished.deinit(a);
        _ = try m.addFunction(a, finished);
    }
    const identity = try pruneUnreachableFunctions(a, &m, &.{});
    defer a.free(identity);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ 0, 1, 2, 3, 4, 5 }, identity);
    const map = try pruneUnreachableFunctions(a, &m, &.{1});
    defer a.free(map);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ NONE, 0, 1, 2, 3, NONE }, map);
    try std.testing.expectEqual(4, m.functions.items.len);
    try std.testing.expectEqual(1, m.functions.items[0].insts.items(.aux)[1]);
    try std.testing.expectEqual(2, m.functions.items[1].insts.items(.aux)[1]);
    try std.testing.expectEqual(1, m.vtable_entries.items.len);
    try std.testing.expectEqual(3, m.vtable_entries.items[0].callee);
    try std.testing.expectEqual(table + 4, m.vtable_entries.items[0].rodata_offset);
}

test "dev batch folds arithmetic without inlining" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    for (0..2) |i| {
        var b = try ssa.SsaBuilder.init(a, "dev", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const result = if (i == 0) try b.add(try b.constU64(40), try b.constU64(2)) else try b.call(0, .u64, &.{});
        try b.ret(result);
        var finished = try b.finish();
        errdefer finished.deinit(a);
        _ = try m.addFunction(a, finished);
    }
    _ = try optimizeModuleWithOptions(a, &m, .{ .level = .dev, .jobs = 2 });
    try validateModule(a, &m);
    const callee = m.functions.items[0].insts;
    try std.testing.expectEqualSlices(Op, &.{ .block, .const_u64, .ret }, callee.items(.op));
    try std.testing.expectEqual(42, callee.get(1).constVal());
    try std.testing.expectEqualSlices(Op, &.{ .block, .call, .ret }, m.functions.items[1].insts.items(.op));
}

test "large release prepass forwards packed four-byte prefix beyond 128 stores" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "large", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const slot = try b.stackAlloc(8 * 16385, 8);
    for (0..7) |k| try b.store8(slot, try b.constU64(k + 1), @intCast(k));
    for (1..16385) |k| try b.store64(slot, try b.constU64(k), @intCast(k * 8));
    try b.ret(try b.load32(slot, 0));
    var f = try b.finish();
    defer f.deinit(a);
    const stats = try optimizeFunc(a, &f);
    try validateFunc(a, &f, null);
    try std.testing.expect(stats.dce_removed > 32768);
    try std.testing.expectEqualSlices(Op, &.{ .block, .const_u64, .ret }, f.insts.items(.op));
    try std.testing.expectEqual(0x04030201, f.insts.get(1).constVal());
}

test "one dev pass removes a folded stack copy but preserves a gep passed to a call" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "stack_copy", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const input = try b.param(0);
    const index = try b.constU64(1);
    const local_ptr = try b.gep(try b.stackAlloc(16, 8), index, 8);
    try b.store64(local_ptr, input, 0);
    const escaped = try b.gep(try b.stackAlloc(16, 8), index, 8);
    try b.store64(escaped, try b.load64(local_ptr, 0), 0);
    try b.ret(try b.call(0, .u64, &.{escaped}));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try optimizeFuncDev(a, &f);
    try validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try std.testing.expectEqualSlices(Op, &.{ .block, .param, .const_u64, .stack_alloc, .gep, .store64, .call, .ret }, ops);
    const store = f.insts.get(5);
    try std.testing.expectEqual(3, store.lhs);
    try std.testing.expectEqual(1, store.rhs);
    try std.testing.expectEqual(8, store.aux);
    try std.testing.expectEqual(4, f.call_args.items[0]);
}

test "hot RPO preserves phi edges before panic, exit and unreachable blocks" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const panic_id = try m.addFunction(a, .{ .name = "runtime_panic" });
    var b = try ssa.SsaBuilder.init(a, "layout", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const dead = try b.createBlock();
    const fail = try b.createBlock();
    const exit = try b.createBlock();
    const check = try b.createBlock();
    const split = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const cond = try b.param(0);
    try b.branch(cond, fail, check);
    b.switchToBlock(dead);
    try b.ret(try b.constU64(99));
    b.switchToBlock(fail);
    try b.ret(try b.call(panic_id, .u64, &.{}));
    b.switchToBlock(exit);
    _ = try b.syscall(1, &.{cond});
    try b.ret(cond);
    b.switchToBlock(check);
    try b.branch(cond, exit, split);
    b.switchToBlock(split);
    try b.branch(cond, left, right);
    for ([_]BlockId{ left, right }, 0..) |arm, i| {
        b.switchToBlock(arm);
        try b.writeVar(0, arm, try b.constU64(40 + i));
        try b.jump(join);
    }
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try orderHotColdBlocks(a, &f, &m));
    try validateFunc(a, &f, &m);
    for (0..9) |i| try std.testing.expectEqual(i == 6 or i == 7, f.isColdBlock(@intCast(i), &m));
    try std.testing.expectEqual(99, f.insts.get(f.blocks.items[8].inst_start + 1).constVal());
    const phi = f.blocks.items[5].inst_start + 1;
    try std.testing.expectEqual(Op.phi, f.insts.items(.op)[phi]);
    const args = f.phiArgsOf(phi);
    try std.testing.expectEqual(2, args.len);
    for (args, f.predsOf(5), 0..) |arg, pred, i| {
        try std.testing.expectEqual(pred, arg.block);
        try std.testing.expectEqual(40 + i, f.insts.get(arg.value).constVal());
        try std.testing.expectEqual(5, f.insts.items(.aux)[f.blocks.items[pred].inst_end - 1]);
    }
}

test "module optimization reports scratch slab hits" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "main", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.add(try b.param(0), try b.constU64(1)));
    {
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try m.addFunction(a, f);
    }
    const stats = try optimizeModule(a, &m);
    try std.testing.expect(stats.l1_slab_hits > 0);
    try validateModule(a, &m);
}
