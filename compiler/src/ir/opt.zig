//! Fast Dominator-Scoped `aegraph` Optimizer (GVN / CSE / Constant Folding /
//! Algebraic Simplification / Strength Reduction / DCE / Small-Fn Inlining)
//! and Rattle-Style `O(n)` Linear SSA Validator.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("ssa.zig");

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

    pub fn deinit(self: *DomInfo, allocator: Allocator) void {
        allocator.free(self.idom);
        allocator.free(self.rpo_order);
        allocator.free(self.rpo_num);
    }

    /// Returns true iff block `a` dominates block `b`.
    pub inline fn dominates(self: *const DomInfo, a: BlockId, b: BlockId) bool {
        if (a == b) return true;
        const rpo_a = self.rpo_num[a];
        if (rpo_a == NONE) return false;
        var cur = b;
        if (self.rpo_num[cur] == NONE) return false;
        while (self.rpo_num[cur] > rpo_a) {
            const parent = self.idom[cur];
            if (parent == cur or parent == NONE) return false;
            cur = parent;
        }
        return cur == a;
    }
};

/// Computes RPO traversal and Cooper-Harvey-Kennedy immediate dominators in flat arrays.
pub fn computeDominators(allocator: Allocator, func: *const Function) !DomInfo {
    const n_blocks = func.blocks.items.len;
    const idom = try allocator.alloc(u32, n_blocks);
    errdefer allocator.free(idom);
    const rpo_order = try allocator.alloc(u32, n_blocks);
    errdefer allocator.free(rpo_order);
    const rpo_num = try allocator.alloc(u32, n_blocks);
    errdefer allocator.free(rpo_num);

    @memset(idom, NONE);
    @memset(rpo_num, NONE);

    if (n_blocks == 0) {
        return .{ .idom = idom, .rpo_order = rpo_order, .rpo_num = rpo_num };
    }

    // Iterative DFS for postorder -> reverse postorder.
    const visited = try allocator.alloc(u8, n_blocks);
    defer allocator.free(visited);
    @memset(visited, 0);

    const StackItem = struct { blk: u32, state: u8 };
    var stack: std.ArrayListUnmanaged(StackItem) = .empty;
    defer stack.deinit(allocator);
    var postorder: std.ArrayListUnmanaged(u32) = .empty;
    defer postorder.deinit(allocator);

    try stack.ensureTotalCapacity(allocator, n_blocks * 2);
    try postorder.ensureTotalCapacity(allocator, n_blocks);

    const ops = func.insts.items(.op);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    visited[0] = 1;
    stack.appendAssumeCapacity(.{ .blk = 0, .state = 0 });

    while (stack.items.len > 0) {
        const top = &stack.items[stack.items.len - 1];
        const b = top.blk;
        if (top.state == 0) {
            top.state = 1;
            const info = func.blocks.items[b];
            if (info.inst_end > info.inst_start) {
                const term = info.inst_end - 1;
                switch (ops[term]) {
                    .jump => {
                        const tgt = auxs[term];
                        if (tgt < n_blocks and visited[tgt] == 0) {
                            visited[tgt] = 1;
                            try stack.append(allocator, .{ .blk = tgt, .state = 0 });
                        }
                    },
                    .branch => {
                        const f_tgt = auxs[term];
                        const t_tgt = rhss[term];
                        if (f_tgt < n_blocks and visited[f_tgt] == 0) {
                            visited[f_tgt] = 1;
                            try stack.append(allocator, .{ .blk = f_tgt, .state = 0 });
                        }
                        if (t_tgt < n_blocks and visited[t_tgt] == 0) {
                            visited[t_tgt] = 1;
                            try stack.append(allocator, .{ .blk = t_tgt, .state = 0 });
                        }
                    },
                    else => {},
                }
            }
        } else {
            _ = stack.pop();
            postorder.appendAssumeCapacity(b);
        }
    }

    const rpo_len = postorder.items.len;
    for (0..rpo_len) |i| {
        const b = postorder.items[rpo_len - 1 - i];
        rpo_order[i] = b;
        rpo_num[b] = @intCast(i);
    }
    // Fill any unreachable blocks at the tail of rpo_order with NONE in rpo_num.
    var tail = rpo_len;
    for (0..n_blocks) |b| {
        if (rpo_num[b] == NONE) {
            rpo_order[tail] = @intCast(b);
            tail += 1;
        }
    }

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

    return .{
        .idom = idom,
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
    const n_insts = func.insts.len;
    const n_blocks = func.blocks.items.len;
    if (n_blocks == 0 or n_insts == 0) return error.EmptyFunction;

    var scratch_arena = std.heap.ArenaAllocator.init(allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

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
                        if (argc > 8) return error.CallArgCountMismatch;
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
        _ = try runBatch(false, allocator, module, null);
        return;
    }
    for (module.functions.items) |*f| {
        try validateFunc(allocator, f, module);
    }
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

pub const OptStats = struct {
    folded: u32 = 0,
    cse_hits: u32 = 0,
    strength_reduced: u32 = 0,
    dce_removed: u32 = 0,
};

/// Runs dominator-scoped `aegraph` (constant folding, algebraic identities,
/// strength reduction, GVN/CSE) followed by `O(n)` dead-code elimination & compaction.
pub fn optimizeFunc(allocator: Allocator, func: *Function) !OptStats {
    var stats: OptStats = .{};
    const orig_n = func.insts.len;
    const n_blocks = func.blocks.items.len;
    if (orig_n == 0 or n_blocks == 0) return stats;

    var scratch_arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    const dom = try computeDominators(scratch, func);

    // Build dominator tree children adjacency lists in flat arrays.
    const first_child = try scratch.alloc(u32, n_blocks);
    const next_sibling = try scratch.alloc(u32, n_blocks);
    @memset(first_child, NONE);
    @memset(next_sibling, NONE);

    for (1..dom.rpo_order.len) |i| {
        const b = dom.rpo_order[i];
        const p = dom.idom[b];
        if (p != NONE and p != b) {
            next_sibling[b] = first_child[p];
            first_child[p] = b;
        }
    }

    // Flat per-value metadata (indexed by ValueId; hoisted constants get ids >= orig_n).
    const max_hoisted = 128;
    const cap_vals = orig_n + max_hoisted;
    const canonical = try scratch.alloc(ValueId, cap_vals);
    const is_const = try scratch.alloc(u8, cap_vals);
    const const_val = try scratch.alloc(u64, cap_vals);

    for (0..cap_vals) |i| {
        canonical[i] = @intCast(i);
    }
    @memset(is_const, 0);
    @memset(const_val, 0);

    var hoisted_consts: std.ArrayListUnmanaged(Inst) = .empty;

    // Power-of-two flat GVN table with LIFO rollback (zero tombstones, zero per-inst allocs).
    var table_cap: usize = 64;
    while (table_cap < orig_n * 2 + 64) table_cap *= 2;
    const gvn_mask: usize = table_cap - 1;
    const gvn_slots = try scratch.alloc(GvnSlot, table_cap);
    @memset(gvn_slots, .{});

    var undo_slots: std.ArrayListUnmanaged(u32) = .empty;
    try undo_slots.ensureTotalCapacity(scratch, orig_n);

    // Cache small shift/constant hoisted ids for O(1) lookup.
    var small_const_ids: [64]ValueId = @splat(NONE);

    const ops = func.insts.items(.op);
    const tys = func.insts.items(.ty);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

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
            ic: []u8,
            cv: []u64,
            k: u6,
        ) !ValueId {
            if (cache[k] != NONE) return cache[k];
            if (hoisted.items.len >= max_hoisted) return NONE;
            const id: ValueId = @intCast(base + hoisted.items.len);
            try hoisted.append(alloc, Inst.makeConst(.u64, k));
            ic[id] = 1;
            cv[id] = k;
            cache[k] = id;
            return id;
        }
    }.f;

    // Compute escapes before copies and derived addresses disappear.
    const local = try scratch.alloc(bool, cap_vals);
    @memset(local, false);
    for (ops, 0..) |op, id| local[id] = op == .stack_alloc;
    for (ops, lhss, rhss, auxs) |op, a, b, c| {
        switch (op) {
            .load8, .load32, .load64, .param, .stack_alloc, .block, .nop, .jump, .const_u64, .str_ptr, .fn_ptr, .global_addr, .extern_addr => {},
            .store8, .store32, .store64 => local[b] = false,
            .phi => {
                for (func.phi_incomings.items[a .. a + b]) |inc| local[inc.value] = false;
            },
            .call, .call_indirect, .syscall => {
                if (op == .call_indirect) local[c] = false;
                for (func.call_args.items[a .. a + b]) |arg| local[arg] = false;
            },
            .memchr, .select => {
                local[a] = false;
                local[b] = false;
                local[c] = false;
            },
            .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy, .sfi_load8, .sfi_load64 => {
                if (a != NONE) local[a] = false;
            },
            .add, .sub, .mul, .umulh, .adds_c, .subs_b, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .gep, .sfi_store8, .sfi_store64 => {
                local[a] = false;
                local[b] = false;
            },
        }
    }
    const Store = struct { slot: ValueId, off: u32, width: u8, val: ValueId };
    var stores: [128]Store = undefined;
    var narrow_masks: [2]ValueId = @splat(NONE);

    // Iterative dominator-tree DFS walk.
    const Frame = struct {
        blk: u32,
        undo_mark: u32,
        next_child: u32,
        entered: bool,
    };
    var dfs: std.ArrayListUnmanaged(Frame) = .empty;
    try dfs.ensureTotalCapacity(scratch, n_blocks);
    dfs.appendAssumeCapacity(.{ .blk = 0, .undo_mark = 0, .next_child = first_child[0], .entered = false });

    while (dfs.items.len > 0) {
        const frame = &dfs.items[dfs.items.len - 1];
        if (!frame.entered) {
            frame.entered = true;
            frame.undo_mark = @intCast(undo_slots.items.len);

            var stored: usize = 0;
            const blk = func.blocks.items[frame.blk];
            var i: u32 = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                const op = ops[i];
                const ty = tys[i];

                // First resolve operands through `canonical`.
                switch (op) {
                    .const_u64 => {
                        const c = (@as(u64, rhss[i]) << 32) | @as(u64, lhss[i]);
                        is_const[i] = 1;
                        const_val[i] = c;
                        const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = lhss[i], .rhs = rhss[i], .aux = NONE };
                        const existing = gvnLookup(gvn_slots, gvn_mask, key);
                        if (existing != NONE) {
                            canonical[i] = existing;
                            stats.cse_hits += 1;
                        } else {
                            try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                            if (c < 64 and ty == .u64 and frame.blk == 0 and small_const_ids[c] == NONE) {
                                small_const_ids[c] = i;
                            }
                        }
                    },
                    .fn_ptr, .str_ptr, .global_addr, .extern_addr => {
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
                        is_const[i] = is_const[src];
                        const_val[i] = const_val[src];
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
                            is_const[i] = is_const[same];
                            const_val[i] = const_val[same];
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
                            const a_is_c = is_const[a] != 0;
                            const b_is_c = is_const[b] != 0;
                            if ((a_is_c and !b_is_c) or (a_is_c == b_is_c and a > b)) {
                                const tmp = a;
                                a = b;
                                b = tmp;
                            }
                        }
                        lhss[i] = a;
                        rhss[i] = b;

                        // 1. Constant folding when both operands are constants.
                        if (is_const[a] != 0 and is_const[b] != 0) {
                            if (foldBinop(cur_op, const_val[a], const_val[b])) |folded_val| {
                                ops[i] = .const_u64;
                                lhss[i] = @truncate(folded_val);
                                rhss[i] = @truncate(folded_val >> 32);
                                auxs[i] = NONE;
                                is_const[i] = 1;
                                const_val[i] = folded_val;
                                stats.folded += 1;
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
                        if (a == b) {
                            switch (cur_op) {
                                .sub, .subs_b, .bit_xor, .cmp_ne, .cmp_lt, .cmp_ult => {
                                    ops[i] = .const_u64;
                                    lhss[i] = 0;
                                    rhss[i] = 0;
                                    auxs[i] = NONE;
                                    is_const[i] = 1;
                                    const_val[i] = 0;
                                    stats.folded += 1;
                                    continue;
                                },
                                .cmp_eq, .cmp_le, .cmp_ule => {
                                    ops[i] = .const_u64;
                                    lhss[i] = 1;
                                    rhss[i] = 0;
                                    auxs[i] = NONE;
                                    is_const[i] = 1;
                                    const_val[i] = 1;
                                    stats.folded += 1;
                                    continue;
                                },
                                .bit_and, .bit_or => {
                                    canonical[i] = a;
                                    is_const[i] = is_const[a];
                                    const_val[i] = const_val[a];
                                    stats.folded += 1;
                                    continue;
                                },
                                .add => {
                                    // E-graph equivalence: x + x -> x << 1; and (y << k) + (y << k) -> y << (k + 1)!
                                    if (a < orig_n and ops[a] == .shl and is_const[rhss[a]] != 0) {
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
                        if (is_const[b] != 0) {
                            const c = const_val[b];
                            var simplified = false;
                            switch (cur_op) {
                                .add, .sub, .bit_or, .bit_xor, .shl, .lsr, .asr => {
                                    if (c == 0) {
                                        canonical[i] = a;
                                        is_const[i] = is_const[a];
                                        const_val[i] = const_val[a];
                                        stats.folded += 1;
                                        simplified = true;
                                    }
                                },
                                .mul => {
                                    if (c == 0) {
                                        ops[i] = .const_u64;
                                        lhss[i] = 0;
                                        rhss[i] = 0;
                                        is_const[i] = 1;
                                        const_val[i] = 0;
                                        stats.folded += 1;
                                        simplified = true;
                                    } else if (c == 1) {
                                        canonical[i] = a;
                                        is_const[i] = is_const[a];
                                        const_val[i] = const_val[a];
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
                                        is_const[i] = is_const[a];
                                        const_val[i] = const_val[a];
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
                                        is_const[i] = is_const[a];
                                        const_val[i] = const_val[a];
                                        stats.folded += 1;
                                        simplified = true;
                                    }
                                },
                                .urem => {
                                    if (c == 1) {
                                        ops[i] = .const_u64;
                                        lhss[i] = 0;
                                        rhss[i] = 0;
                                        is_const[i] = 1;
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
                                        is_const[i] = 1;
                                        const_val[i] = 0;
                                        stats.folded += 1;
                                        simplified = true;
                                    } else if (c == std.math.maxInt(u64)) {
                                        canonical[i] = a;
                                        is_const[i] = is_const[a];
                                        const_val[i] = const_val[a];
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
                        if (is_const[a] != 0) {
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
                                is_const[i] = 1;
                                const_val[i] = folded_val;
                                stats.folded += 1;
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
                        if (is_const[c] != 0) {
                            const chosen = if (const_val[c] != 0) t else f;
                            canonical[i] = chosen;
                            is_const[i] = is_const[chosen];
                            const_val[i] = const_val[chosen];
                            stats.folded += 1;
                        } else if (t == f) {
                            canonical[i] = t;
                            is_const[i] = is_const[t];
                            const_val[i] = const_val[t];
                            stats.folded += 1;
                        } else {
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
                        if (is_const[idx_v] != 0 and const_val[idx_v] == 0) {
                            canonical[i] = base;
                            stats.folded += 1;
                        } else {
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
                    .load8, .load32, .load64 => {
                        var ptr = canonical[lhss[i]];
                        if (ptr < orig_n and ops[ptr] == .gep) {
                            const g_idx = rhss[ptr];
                            if (is_const[g_idx] != 0) {
                                const delta = @as(u64, const_val[g_idx]) * @as(u64, auxs[ptr]);
                                const new_off = @as(u64, rhss[i]) + delta;
                                if (new_off <= std.math.maxInt(u32)) {
                                    ptr = lhss[ptr];
                                    rhss[i] = @intCast(new_off);
                                    stats.folded += 1;
                                }
                            }
                        }
                        lhss[i] = ptr;
                    },
                    .sfi_load8, .sfi_load64, .branch => {
                        lhss[i] = canonical[lhss[i]];
                    },
                    .ret => {
                        if (lhss[i] != NONE) lhss[i] = canonical[lhss[i]];
                    },
                    .store8, .store32, .store64 => {
                        var ptr = canonical[lhss[i]];
                        if (ptr < orig_n and ops[ptr] == .gep) {
                            const g_idx = rhss[ptr];
                            if (is_const[g_idx] != 0) {
                                const delta = @as(u64, const_val[g_idx]) * @as(u64, auxs[ptr]);
                                const new_off = @as(u64, auxs[i]) + delta;
                                if (new_off <= std.math.maxInt(u32)) {
                                    ptr = lhss[ptr];
                                    auxs[i] = @intCast(new_off);
                                    stats.folded += 1;
                                }
                            }
                        }
                        lhss[i] = ptr;
                        rhss[i] = canonical[rhss[i]];
                    },
                    .sfi_store8, .sfi_store64 => {
                        lhss[i] = canonical[lhss[i]];
                        rhss[i] = canonical[rhss[i]];
                    },
                    .memchr => {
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
                    .param, .stack_alloc, .block, .jump, .nop => {},
                }

                const width: u8 = switch (op) {
                    .load8, .store8 => 1,
                    .load32, .store32 => 4,
                    .load64, .store64 => 8,
                    else => 0,
                };
                const ptr = lhss[i];
                const direct = width != 0 and ptr < orig_n and ops[ptr] == .stack_alloc;
                if (op == .load8 or op == .load32 or op == .load64) {
                    if (!direct) continue;
                    for (stores[0..stored]) |e| {
                        if (e.slot != ptr or e.off != rhss[i] or e.width != width) continue;
                        const v = e.val;
                        // Narrow loads zero-extend even when both SSA types are u64.
                        const mask: u64 = if (width == 1) 0xff else 0xffffffff;
                        if (width == 8 or (is_const[v] != 0 and const_val[v] <= mask)) {
                            canonical[i] = v;
                            is_const[i] = is_const[v];
                            const_val[i] = const_val[v];
                        } else if (is_const[v] != 0) {
                            const_val[i] = const_val[v] & mask;
                            is_const[i] = 1;
                            func.insts.set(i, Inst.makeConst(ty, const_val[i]));
                        } else {
                            const m = &narrow_masks[@intFromBool(width == 4)];
                            if (m.* == NONE) {
                                if (hoisted_consts.items.len == max_hoisted) break;
                                m.* = @intCast(orig_n + hoisted_consts.items.len);
                                try hoisted_consts.append(scratch, Inst.makeConst(.u64, mask));
                                is_const[m.*] = 1;
                                const_val[m.*] = mask;
                            }
                            ops[i] = .bit_and;
                            lhss[i] = v;
                            rhss[i] = m.*;
                        }
                        stats.folded += 1;
                        break;
                    }
                } else if (direct or op == .store8 or op == .store32 or op == .store64 or
                    op == .sfi_store8 or op == .sfi_store64 or op == .call or
                    op == .call_indirect or op == .syscall or op == .memchr)
                {
                    const off = auxs[i];
                    var kept: usize = 0;
                    for (stores[0..stored]) |e| {
                        const kill = if (direct)
                            e.slot == ptr and @as(u64, e.off) + e.width > off and @as(u64, off) + width > e.off
                        else
                            !local[e.slot];
                        if (kill) continue;
                        stores[kept] = e;
                        kept += 1;
                    }
                    stored = kept;
                    if (direct) {
                        // Forgetting an old fact on overflow is conservative.
                        if (stored == stores.len) stored -= 1;
                        stores[stored] = .{ .slot = ptr, .off = off, .width = width, .val = rhss[i] };
                        stored += 1;
                    }
                }
            }
        }

        if (frame.next_child != NONE) {
            const child = frame.next_child;
            frame.next_child = next_sibling[child];
            dfs.appendAssumeCapacity(.{
                .blk = child,
                .undo_mark = 0,
                .next_child = first_child[child],
                .entered = false,
            });
        } else {
            // LIFO rollback of dominator-scoped GVN insertions.
            while (undo_slots.items.len > frame.undo_mark) {
                const slot_idx = undo_slots.pop().?;
                gvn_slots[slot_idx].val = NONE;
            }
            _ = dfs.pop();
        }
    }

    // Resolve back-edge phi incoming operands now that all blocks have been canonicalized.
    for (func.phi_incomings.items) |*inc| {
        if (inc.value < cap_vals) {
            var cur = inc.value;
            while (canonical[cur] != cur) cur = canonical[cur];
            inc.value = cur;
        }
    }

    // Run O(n) Dead Code Elimination + Compaction (integrating any hoisted constants at block 0).
    const removed = try compactAndDce(allocator, scratch, func, local, hoisted_consts.items, canonical[0 .. orig_n + hoisted_consts.items.len]);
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

/// O(n) backward liveness DCE & dense compaction into a clean `std.MultiArrayList(Inst)`.
fn compactAndDce(
    allocator: Allocator,
    scratch: Allocator,
    func: *Function,
    local: []const bool,
    hoisted_consts: []const Inst,
    canonical: []const ValueId,
) !u32 {
    const orig_n = func.insts.len;
    const total_n = orig_n + hoisted_consts.len;

    const live = try scratch.alloc(u8, total_n);
    @memset(live, 0);

    var worklist: std.ArrayListUnmanaged(ValueId) = .empty;
    try worklist.ensureTotalCapacity(scratch, total_n);

    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    const mark = struct {
        inline fn f(lv: []u8, wl: *std.ArrayListUnmanaged(ValueId), canon: []const ValueId, v_in: ValueId) void {
            if (v_in == NONE or v_in >= lv.len) return;
            var v = v_in;
            while (canon[v] != v) v = canon[v];
            if (lv[v] == 0) {
                lv[v] = 1;
                wl.appendAssumeCapacity(v);
            }
        }
    }.f;

    // Slot ids and store ids are disjoint, so heads and links share one array.
    const links = try scratch.alloc(ValueId, total_n);
    @memset(links, NONE);
    // Seed with all side-effecting roots and params (preserve params for ABI clarity).
    for (0..orig_n) |i| {
        const op = ops[i];
        if ((op == .store8 or op == .store32 or op == .store64) and local[lhss[i]]) {
            links[i] = links[lhss[i]];
            links[lhss[i]] = @intCast(i);
        } else if (op.isSideEffecting()) {
            live[i] = 1;
            worklist.appendAssumeCapacity(@intCast(i));
        }
    }

    // Backward liveness flood in O(n).
    while (worklist.items.len > 0) {
        const id = worklist.pop().?;
        if (id >= orig_n) continue; // Hoisted const has no operands.
        if (ops[id] == .load8 or ops[id] == .load32 or ops[id] == .load64) {
            const slot = lhss[id];
            if (local[slot]) {
                var store = links[slot];
                links[slot] = NONE;
                while (store != NONE) : (store = links[store]) {
                    mark(live, &worklist, canonical, store);
                }
            }
        }
        switch (ops[id]) {
            .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .nop => {},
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
            => {
                mark(live, &worklist, canonical, lhss[id]);
                mark(live, &worklist, canonical, rhss[id]);
            },
            .select, .memchr => {
                mark(live, &worklist, canonical, lhss[id]);
                mark(live, &worklist, canonical, rhss[id]);
                mark(live, &worklist, canonical, auxs[id]);
            },
            .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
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

    // Compact live instructions into a fresh MultiArrayList(Inst).
    const remap = try scratch.alloc(ValueId, total_n);
    @memset(remap, NONE);

    var new_insts: std.MultiArrayList(Inst) = .{};
    errdefer new_insts.deinit(allocator);
    try new_insts.ensureTotalCapacity(allocator, total_n);

    var new_phi_incomings: std.ArrayListUnmanaged(PhiIncoming) = .empty;
    errdefer new_phi_incomings.deinit(allocator);
    var new_call_args: std.ArrayListUnmanaged(ValueId) = .empty;
    errdefer new_call_args.deinit(allocator);

    for (func.blocks.items, 0..) |*blk, b_idx| {
        const old_start = blk.inst_start;
        const old_end = blk.inst_end;
        const new_start: u32 = @intCast(new_insts.len);

        // Emit block header.
        new_insts.appendAssumeCapacity(func.insts.get(old_start));

        // Emit any live phis first (must immediately follow block header).
        var i: u32 = old_start + 1;
        while (i < old_end and ops[i] == .phi) : (i += 1) {
            if (live[i] == 0) continue;
            const new_id: ValueId = @intCast(new_insts.len);
            remap[i] = new_id;
            new_insts.appendAssumeCapacity(func.insts.get(i));
        }

        // In block 0, emit any live hoisted constants right after phis so they dominate all blocks.
        if (b_idx == 0) {
            for (hoisted_consts, 0..) |h_inst, h_idx| {
                const old_h_id = orig_n + h_idx;
                if (live[old_h_id] == 0) continue;
                const new_id: ValueId = @intCast(new_insts.len);
                remap[old_h_id] = new_id;
                new_insts.appendAssumeCapacity(h_inst);
            }
        }

        // Emit remaining live body instructions.
        while (i < old_end) : (i += 1) {
            if (live[i] == 0) continue;
            const new_id: ValueId = @intCast(new_insts.len);
            remap[i] = new_id;
            new_insts.appendAssumeCapacity(func.insts.get(i));
        }

        blk.inst_start = new_start;
        blk.inst_end = @intCast(new_insts.len);
    }

    // Remap all operand references in the compacted instruction stream.
    const resolveNew = struct {
        inline fn f(canon: []const ValueId, map: []const ValueId, v_in: ValueId) ValueId {
            if (v_in == NONE) return NONE;
            var v = v_in;
            while (canon[v] != v) v = canon[v];
            return map[v];
        }
    }.f;

    const n_ops = new_insts.items(.op);
    const n_lhss = new_insts.items(.lhs);
    const n_rhss = new_insts.items(.rhs);
    const n_auxs = new_insts.items(.aux);

    for (0..new_insts.len) |idx| {
        switch (n_ops[idx]) {
            .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .nop => {},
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
            => {
                n_lhss[idx] = resolveNew(canonical, remap, n_lhss[idx]);
                n_rhss[idx] = resolveNew(canonical, remap, n_rhss[idx]);
            },
            .select, .memchr => {
                n_lhss[idx] = resolveNew(canonical, remap, n_lhss[idx]);
                n_rhss[idx] = resolveNew(canonical, remap, n_rhss[idx]);
                n_auxs[idx] = resolveNew(canonical, remap, n_auxs[idx]);
            },
            .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
                n_lhss[idx] = resolveNew(canonical, remap, n_lhss[idx]);
            },
            .phi => {
                const old_start = n_lhss[idx];
                const count = n_rhss[idx];
                const new_start: u32 = @intCast(new_phi_incomings.items.len);
                for (func.phi_incomings.items[old_start .. old_start + count]) |inc| {
                    try new_phi_incomings.append(allocator, .{
                        .block = inc.block,
                        .value = resolveNew(canonical, remap, inc.value),
                    });
                }
                n_lhss[idx] = new_start;
            },
            .call, .call_indirect, .syscall => {
                if (n_ops[idx] == .call_indirect) n_auxs[idx] = resolveNew(canonical, remap, n_auxs[idx]);
                const old_start = n_lhss[idx];
                const argc = n_rhss[idx];
                const new_start: u32 = @intCast(new_call_args.items.len);
                for (func.call_args.items[old_start .. old_start + argc]) |a| {
                    try new_call_args.append(allocator, resolveNew(canonical, remap, a));
                }
                n_lhss[idx] = new_start;
            },
        }
    }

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

fn inlineSmallFunctionsTracked(allocator: Allocator, module: *Module, max_insts: usize, modified: ?[]bool) !u32 {
    if (modified) |mask| @memset(mask, false);
    const n_fns = module.functions.items.len;
    if (n_fns == 0) return 0;

    var scratch_arena = std.heap.ArenaAllocator.init(allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    // Classify eligible straight-line pure/leaf callees (`bb0 -> jump* -> ret`, no branches/loops/calls).
    const eligible = try scratch.alloc(bool, n_fns);
    for (module.functions.items, 0..) |*f, fi| {
        var ok = f.blocks.items.len >= 1 and f.blocks.items.len <= 8 and f.insts.len <= max_insts and f.insts.len >= 2;
        if (ok) {
            const ops = f.insts.items(.op);
            const lhs = f.insts.items(.lhs);
            const aux = f.insts.items(.aux);
            var visited: u8 = 0;
            var cur: BlockId = 0;
            var steps: usize = 0;
            var reached_ret = false;
            while (steps < f.blocks.items.len) : (steps += 1) {
                const bit: u8 = @as(u8, 1) << @intCast(cur);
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
        eligible[fi] = ok;
    }

    var inlined_count: u32 = 0;

    for (module.functions.items, 0..) |*caller, caller_idx| {
        if (caller.insts.len > 8192) continue;
        const c_ops = caller.insts.items(.op);
        const c_auxs = caller.insts.items(.aux);
        var added: usize = 0;
        var has_inlineable = false;
        for (0..caller.insts.len) |i| {
            if (c_ops[i] == .call and c_auxs[i] != caller_idx and c_auxs[i] < n_fns and eligible[c_auxs[i]]) {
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

        // Sentinel high bit marks a callee value that refers to an unresolved old caller ValueId.
        const CALLER_REF_BIT: u32 = 0x8000_0000;

        // Pass 1: Clone caller blocks, splicing eligible callees inline at call sites.
        for (caller.blocks.items) |*blk| {
            const old_start = blk.inst_start;
            const old_end = blk.inst_end;
            const new_start: u32 = @intCast(new_insts.len);

            var i: u32 = old_start;
            while (i < old_end) : (i += 1) {
                const inst = caller.insts.get(i);
                if (inst.op == .call and inst.aux != caller_idx and inst.aux < n_fns and eligible[inst.aux]) {
                    const callee = &module.functions.items[inst.aux];
                    const call_args = caller.callArgsOf(i);
                    const callee_map = try scratch.alloc(ValueId, callee.insts.len);
                    @memset(callee_map, NONE);

                    var ret_val: ValueId = NONE;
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
                                    callee_map[ci] = CALLER_REF_BIT | call_args[cinst.aux];
                                },
                                .ret => {
                                    if (cinst.lhs != NONE) ret_val = callee_map[cinst.lhs];
                                },
                                else => {
                                    var cloned = cinst;
                                    const nid: ValueId = @intCast(new_insts.len);
                                    try remapSingleInstOperandsWithFixups(scratch, &cloned, callee_map, nid, CALLER_REF_BIT, &param_fixups);
                                    callee_map[ci] = nid;
                                    try new_insts.append(allocator, cloned);
                                },
                            }
                        }
                        if (next_cblk) |nb| {
                            cur_cblk = nb;
                        } else break;
                    }
                    if (ret_val != NONE and (ret_val & CALLER_REF_BIT) != 0) {
                        try ret_param_fixups.append(scratch, .{ .old_call_id = i, .old_caller_val = ret_val & ~CALLER_REF_BIT });
                        remap[i] = NONE;
                    } else {
                        remap[i] = ret_val;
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
            if (old_op == .call and c_auxs[old_i] != caller_idx and c_auxs[old_i] < n_fns and eligible[c_auxs[old_i]]) {
                continue; // Already spliced and remapped!
            }
            const ni = remap[old_i];
            if (ni == NONE) continue;
            switch (n_ops[ni]) {
                .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .nop => {},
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
                => {
                    n_lhss[ni] = remap[c_lhss[old_i]];
                    n_rhss[ni] = remap[c_rhss[old_i]];
                },
                .select, .memchr => {
                    n_lhss[ni] = remap[c_lhss[old_i]];
                    n_rhss[ni] = remap[c_rhss[old_i]];
                    n_auxs[ni] = remap[c_auxs[old_i]];
                },
                .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .copy => {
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
    map: []const ValueId,
    new_inst_id: u32,
    caller_ref_bit: u32,
    fixups: anytype,
) !void {
    const apply = struct {
        fn f(sc: Allocator, slot: *u32, m: []const ValueId, nid: u32, bit: u32, fld: anytype, fx: anytype) !void {
            const mapped = m[slot.*];
            if ((mapped & bit) != 0) {
                try fx.append(sc, .{ .new_inst = nid, .field = fld, .old_caller_val = mapped & ~bit });
                slot.* = NONE;
            } else {
                slot.* = mapped;
            }
        }
    }.f;

    switch (inst.op) {
        .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .nop, .phi, .call, .call_indirect, .syscall => {},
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
        => {
            try apply(scratch, &inst.lhs, map, new_inst_id, caller_ref_bit, .lhs, fixups);
            try apply(scratch, &inst.rhs, map, new_inst_id, caller_ref_bit, .rhs, fixups);
        },
        .select, .memchr => {
            try apply(scratch, &inst.lhs, map, new_inst_id, caller_ref_bit, .lhs, fixups);
            try apply(scratch, &inst.rhs, map, new_inst_id, caller_ref_bit, .rhs, fixups);
            try apply(scratch, &inst.aux, map, new_inst_id, caller_ref_bit, .aux, fixups);
        },
        .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .copy => {
            try apply(scratch, &inst.lhs, map, new_inst_id, caller_ref_bit, .lhs, fixups);
        },
        .ret => {
            if (inst.lhs != NONE) {
                try apply(scratch, &inst.lhs, map, new_inst_id, caller_ref_bit, .lhs, fixups);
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
}

fn runBatch(comptime optimize: bool, allocator: Allocator, module: if (optimize) *Module else *const Module, modified: ?[]const bool) (if (optimize) anyerror else ValidateError)!OptStats {
    const Failure = if (optimize) anyerror else ValidateError;
    const Batch = struct {
        order: []usize,
        mod: @TypeOf(module),
        output: OutputAllocator,
        errors: [64]?Failure = @splat(null),
        stats: [64]OptStats = @splat(.{}),

        fn heavier(mod: *const Module, a: usize, b: usize) bool {
            return mod.functions.items[a].insts.len > mod.functions.items[b].insts.len;
        }

        fn run(self: *@This(), index: usize, worker: *work_pool.WorkerCtx) void {
            const id = worker.worker_id;
            if (self.errors[id] != null) return;
            const f = &self.mod.functions.items[self.order[index]];
            if (optimize) {
                const stats = optimizeFunc(self.output.allocator(), f) catch |err| {
                    self.errors[id] = err;
                    return;
                };
                mergeStats(&self.stats[id], stats);
            } else {
                validateFunc(std.heap.smp_allocator, f, self.mod) catch |err| {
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
    std.mem.sortUnstable(usize, order, module, Batch.heavier);
    const lease = work_pool.acquireSharedPool() catch |err| {
        if (optimize) return err;
        return error.OutOfMemory;
    };
    defer lease.release();
    var batch = Batch{ .order = order, .mod = module, .output = .{ .child = allocator } };
    lease.pool.parallelForLpt(order.len, &batch, Batch.run);
    var total: OptStats = .{};
    for (batch.errors, batch.stats) |failure, stats| {
        if (failure) |err| return err;
        mergeStats(&total, stats);
    }
    return total;
}

pub fn optimizeModule(allocator: Allocator, module: *Module) !OptStats {
    var total: OptStats = .{};
    const modified = try allocator.alloc(bool, module.functions.items.len);
    defer allocator.free(modified);
    @memset(modified, true);
    for (0..4) |round| {
        if (round != 0 and try inlineSmallFunctionsTracked(allocator, module, 155, modified) == 0) break;
        if (module.functions.items.len >= 12) {
            mergeStats(&total, try runBatch(true, allocator, module, modified));
        } else {
            for (module.functions.items, modified) |*f, changed| {
                if (changed) mergeStats(&total, try optimizeFunc(allocator, f));
            }
        }
    }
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
