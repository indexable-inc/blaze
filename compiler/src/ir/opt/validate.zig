const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ssa/mod.zig");
const IrType = ssa.IrType;
const l1 = @import("../../l1_frontier.zig");
const Op = ssa.Op;
const Function = ssa.Function;
const Module = ssa.Module;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const DomInfo = @import("dom.zig").DomInfo;
const computeDominators = @import("dom.zig").computeDominators;
const runBatch = @import("driver.zig").runBatch;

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
    UnwindWithoutCall,
    InvalidLandingPad,
    ResultOfUnwoundCall,
    OutOfMemory,
};

const Uses = struct {
    func: *const Function,
    dom: *const DomInfo,
    def_block: []const BlockId,
    ops: []const Op,
    returned: l1.DenseBitset,

    inline fn check(self: *const Uses, use_idx: u32, use_blk: BlockId, val: ValueId) ValidateError!void {
        if (val >= self.ops.len) return error.OperandOutOfBounds;
        if (!self.ops[val].producesValue()) return error.OperandProducesNoValue;
        const d_blk = self.def_block[val];
        if (d_blk == NONE) return error.OperandOutOfBounds;
        if (self.dom.rpo_num[use_blk] == NONE) return;
        if (d_blk == use_blk) {
            if (val >= use_idx) return error.UseNotDominatedByDef;
            return;
        }
        if (!self.dom.dominates(d_blk, use_blk)) return error.UseNotDominatedByDef;
        try self.result(val, use_blk);
    }

    /// A call that unwinds has no result, so only what its normal edge dominates may read one.
    inline fn result(self: *const Uses, val: ValueId, use_blk: BlockId) ValidateError!void {
        if (!self.func.unwinds(val)) return;
        const d_blk = self.def_block[val];
        if (!self.returned.get(d_blk) or !self.dom.dominates(self.func.terminator(d_blk).aux, use_blk)) return error.ResultOfUnwoundCall;
    }
};

/// Rattle-style `O(n)` linear SSA validator.
/// Proves block structure, terminator completeness, target bounds, type consistency,
/// and strict def-before-use dominance across all instructions and phis.
pub fn validateFunc(allocator: Allocator, func: *const Function, module_opt: ?*const Module) ValidateError!void {
    var slab = try l1.L1ScratchSlab.init(allocator);
    defer slab.deinit(allocator);
    return validateFuncWithScratch(slab.allocator(), func, module_opt);
}

pub fn validateFuncWithScratch(scratch: Allocator, func: *const Function, module_opt: ?*const Module) ValidateError!void {
    const n_insts = func.insts.len;
    const n_blocks = func.blocks.items.len;
    if (func.machine) |m| {
        if (n_blocks != 0 or n_insts != 0 or m.code.len == 0) return error.EmptyFunction;
        for (m.refs) |*r| {
            if (@as(usize, r.at) + 4 > m.code.len) return error.OperandOutOfBounds;
            if (module_opt) |module| if (r.target()) |id| if (id.* >= module.functions.items.len) return error.InvalidCallTarget;
        }
        return;
    }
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

    // Which blocks end in an `unwind` whose normal edge is the only way into its target.
    const returned = try l1.DenseBitset.init(scratch, n_blocks);
    for (func.blocks.items, 0..) |_, b| {
        const term = func.terminator(@intCast(b));
        if (term.op != .unwind or term.aux >= n_blocks) continue;
        for (func.predsOf(term.aux)) |p| {
            if (p >= n_blocks) return error.InvalidBlockTarget;
            if (p != b and dom.rpo_num[p] != NONE and !dom.dominates(term.aux, p)) break;
        } else returned.set(b);
    }
    const uses: Uses = .{ .func = func, .dom = &dom, .def_block = def_block, .ops = ops, .returned = returned };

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
                .atomic_fence => if (ty != .void or ssa.Barrier.decode(auxs[i]) == null) return error.TypeMismatch,
                .const_u64, .str_ptr, .global_addr, .extern_addr, .thread_addr, .stack_alloc => {},
                .argument_area => if (ty != .ptr or lhss[i] == 0 or auxs[i] > 1) return error.TypeMismatch,
                .param => {
                    if (auxs[i] >= func.param_count) return error.InvalidParamIndex;
                },
                .jump => {
                    if (auxs[i] >= n_blocks) return error.InvalidBlockTarget;
                },
                .branch => {
                    if (rhss[i] >= n_blocks or auxs[i] >= n_blocks) return error.InvalidBlockTarget;
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isInt()) return error.TypeMismatch;
                    }
                },
                .unwind => {
                    if (ty != .void or lhss[i] != NONE) return error.TypeMismatch;
                    if (ops[i - 1] != .call and ops[i - 1] != .call_indirect) return error.UnwindWithoutCall;
                    const pad = rhss[i];
                    if (pad >= n_blocks or auxs[i] >= n_blocks) return error.InvalidBlockTarget;
                    // One predecessor and no phis: no pass may ever place a move on this edge.
                    const preds = func.predsOf(pad);
                    if (pad == 0 or pad == auxs[i] or preds.len != 1 or preds[0] != b_idx) return error.InvalidLandingPad;
                    if (ops[func.blocks.items[pad].inst_start + 1] != .caught) return error.InvalidLandingPad;
                },
                .caught => {
                    if (ty != .ptr or std.enums.fromInt(Op.Landing, auxs[i]) == null) return error.TypeMismatch;
                    if (i != blk.inst_start + 1) return error.InvalidLandingPad;
                    const preds = func.predsOf(b_idx);
                    if (preds.len != 1) return error.InvalidLandingPad;
                    const from = func.terminator(preds[0]);
                    if (from.op != .unwind or from.rhs != b_idx) return error.InvalidLandingPad;
                },
                .trap => if (tys[i] != .void) return error.TypeMismatch,
                .ret => {
                    if (func.ret_type == .void) {
                        if (lhss[i] != NONE) return error.TypeMismatch;
                    } else {
                        if (lhss[i] == NONE) return error.TypeMismatch;
                        if (reachable) {
                            try uses.check(i, b_idx, lhss[i]);
                            if (func.ret_type.isPair()) {
                                if (!func.pairSlot(lhss[i], func.ret_type)) return error.TypeMismatch;
                            } else if (tys[lhss[i]] != func.ret_type and !(tys[lhss[i]].isIntOrPtr() and func.ret_type.isIntOrPtr())) return error.TypeMismatch;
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
                            if (!tys[inc.value].sameRegister(ty)) return error.TypeMismatch;
                            const d_blk = def_block[inc.value];
                            if (!dom.dominates(d_blk, inc.block)) return error.UseNotDominatedByDef;
                            if (d_blk != inc.block) {
                                try uses.result(inc.value, inc.block);
                            } else if (func.unwinds(inc.value) and func.terminator(d_blk).aux != b_idx) return error.ResultOfUnwoundCall;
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
                        try uses.check(i, b_idx, lhss[i]);
                        try uses.check(i, b_idx, rhss[i]);
                        const left = tys[lhss[i]];
                        const right = tys[rhss[i]];
                        const fp = switch (op) {
                            .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => true,
                            else => false,
                        };
                        if (fp and left.isFloat()) {
                            if (left != right or (!op.isCompare() and ty != left)) return error.TypeMismatch;
                        } else if (!left.isIntOrPtr() or !right.isIntOrPtr()) return error.TypeMismatch;
                    }
                    if (op.isCompare() and ty != .i1) return error.TypeMismatch;
                },
                .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr() and !tys[lhss[i]].isFloat()) return error.TypeMismatch;
                    }
                },
                .select => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        try uses.check(i, b_idx, rhss[i]);
                        try uses.check(i, b_idx, auxs[i]);
                        if (!tys[lhss[i]].isInt()) return error.TypeMismatch;
                    }
                },
                .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas => {
                    if (ty != .u8 and ty != .u16 and ty != .u32 and ty != .u64) return error.TypeMismatch;
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr()) return error.TypeMismatch;
                        if (op != .atomic_load) {
                            try uses.check(i, b_idx, rhss[i]);
                            if (!tys[rhss[i]].isInt() and !(ty == .u64 and tys[rhss[i]] == .ptr and (op == .atomic_store or op == .atomic_cas or op == .atomic_rmw_xchg))) return error.TypeMismatch;
                        }
                        if (op == .atomic_cas) {
                            try uses.check(i, b_idx, auxs[i]);
                            if (!tys[auxs[i]].isInt() and !(ty == .u64 and tys[auxs[i]] == .ptr)) return error.TypeMismatch;
                        }
                    }
                },
                .load8, .load16, .load32, .load64 => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr()) return error.TypeMismatch;
                    }
                },
                .store8, .store16, .store32, .store64 => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        try uses.check(i, b_idx, rhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr() or (!tys[rhss[i]].isIntOrPtr() and !tys[rhss[i]].isFloat())) return error.TypeMismatch;
                    }
                },
                .gep => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        try uses.check(i, b_idx, rhss[i]);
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
                    const pair = ty.isPair();
                    if (pair and (argc == 0 or !func.pairSlot(func.call_args.items[start], ty))) return error.TypeMismatch;
                    if (reachable and !quadsWhole(tys, func.call_args.items[start .. start + argc])) return error.TypeMismatch;
                    if (op == .call_indirect) {
                        if (argc > ssa.MAX_PARAMS) return error.CallArgCountMismatch;
                        try uses.check(i, b_idx, callee);
                    } else if (module_opt) |m| {
                        if (callee >= m.functions.items.len) return error.InvalidCallTarget;
                        if (m.functions.items[callee].convention != .system) return error.InvalidCallTarget;
                        const free = m.functions.items[callee].machine != null and m.functions.items[callee].param_count == 0 and m.functions.items[callee].ret_type == .void;
                        if (!free and (pair or m.functions.items[callee].ret_type.isPair()) and ty != m.functions.items[callee].ret_type) return error.TypeMismatch;
                        if (!free and argc - @intFromBool(pair) != m.functions.items[callee].param_count) return error.CallArgCountMismatch;
                    }
                    for (func.call_args.items[start .. start + argc]) |a| {
                        try uses.check(i, b_idx, a);
                    }
                },
                .syscall => {
                    const start = lhss[i];
                    const argc = rhss[i];
                    if (argc > 6 or @as(usize, start) + argc > func.call_args.items.len) return error.OperandOutOfBounds;
                    if (ssa.VectorOp.decode(auxs[i])) |vector| {
                        if (argc != vector.arity()) return error.CallArgCountMismatch;
                        if (ty != vector.resultType()) return error.TypeMismatch;
                    } else if (auxs[i] == ssa.SMULH) {
                        if (argc != 2) return error.CallArgCountMismatch;
                        if (ty != .u64) return error.TypeMismatch;
                    }
                    if (reachable) {
                        for (func.call_args.items[start .. start + argc]) |a| {
                            try uses.check(i, b_idx, a);
                        }
                    }
                },
                .memchr => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        try uses.check(i, b_idx, rhss[i]);
                        try uses.check(i, b_idx, auxs[i]);
                    }
                },
                .sfi_load8, .sfi_load64 => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                    }
                },
                .sfi_store8, .sfi_store64 => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        try uses.check(i, b_idx, rhss[i]);
                    }
                },
                .copy => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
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
    if (module.personality) |id| if (id >= module.functions.items.len) return error.InvalidCallTarget;
    for (module.data_pointers.items) |p| if (p.target == .function and p.target.function >= module.functions.items.len) return error.InvalidCallTarget;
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

/// The code generators put `quad_hi` in the register that `quad_lo` just took.
fn quadsWhole(tys: []const IrType, args: []const ssa.ValueId) bool {
    var open = false;
    var floats: usize = 0;
    var quads = false;
    for (args) |v| {
        const ty = tys[v];
        if (open != (ty == .quad_hi)) return false;
        open = ty == .quad_lo;
        quads = quads or open;
        floats += @intFromBool(open or ty.isFloat());
    }
    return !open and (!quads or floats <= 8);
}
