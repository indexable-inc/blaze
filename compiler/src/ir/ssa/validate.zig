const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("mod.zig");
const jobs = @import("jobs.zig");
const IrType = ssa.IrType;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Op = ssa.Op;
const Function = ssa.Function;
const Module = ssa.Module;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const DomInfo = @import("dom.zig").DomInfo;
const computeDominators = @import("dom.zig").computeDominators;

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
    returned: Bitset,

    inline fn definition(self: *const Uses, val: ValueId) ValidateError!BlockId {
        if (val >= self.ops.len) return error.OperandOutOfBounds;
        if (!self.ops[val].producesValue()) return error.OperandProducesNoValue;
        return self.def_block[val];
    }

    inline fn check(self: *const Uses, use_idx: u32, use_blk: BlockId, val: ValueId) ValidateError!void {
        const d_blk = try self.definition(val);
        if (self.func.insts.items(.ty)[val].isVector()) switch (self.ops[use_idx]) {
            .v128, .store128, .phi, .copy => {},
            else => return error.TypeMismatch,
        };
        if (d_blk == NONE) return error.OperandOutOfBounds;
        if (self.dom.rpo_num[use_blk] == NONE) return;
        if (d_blk == use_blk) {
            if (val >= use_idx) return error.UseNotDominatedByDef;
            return;
        }
        if (!self.dom.dominates(d_blk, use_blk)) return error.UseNotDominatedByDef;
        try self.result(val, use_blk);
    }

    // Callers check side table ranges before walking argument lists.
    inline fn operands(self: *const Uses, i: ValueId, block: BlockId) ValidateError!void {
        var inputs = self.func.operands(i);
        while (inputs.next()) |input| try self.check(i, block, input.value);
    }

    /// Phi operands are used on incoming edges, including the normal edge of an unwind.
    fn phi(self: *const Uses, i: ValueId, block: BlockId, seen: []u32, live_preds: usize) ValidateError!void {
        const func = self.func;
        const tys = func.insts.items(.ty);
        const end = std.math.add(u32, func.insts.items(.lhs)[i], func.insts.items(.rhs)[i]) catch return error.OperandOutOfBounds;
        if (end > func.phi_incomings.items.len) return error.OperandOutOfBounds;
        const reachable = self.dom.rpo_num[block] != NONE;
        var covered: usize = 0;
        for (func.phiArgsOf(i)) |inc| {
            if (inc.block >= seen.len) return error.PhiPredInvalid;
            if (reachable) {
                if (seen[inc.block] == i or !hasEdge(func, inc.block, block)) return error.PhiPredInvalid;
                seen[inc.block] = i;
            }
            const def = try self.definition(inc.value);
            if (!reachable or self.dom.rpo_num[inc.block] == NONE) continue;
            covered += 1;
            if (!tys[inc.value].sameRegister(tys[i])) return error.TypeMismatch;
            if (!self.dom.dominates(def, inc.block)) return error.UseNotDominatedByDef;
            if (def != inc.block) {
                try self.result(inc.value, inc.block);
            } else if (func.unwinds(inc.value) and func.terminator(def).aux != block) return error.ResultOfUnwoundCall;
        }
        if (covered != live_preds) return error.PhiPredInvalid;
    }

    /// A call that unwinds has no result, so only what its normal edge dominates may read one.
    inline fn result(self: *const Uses, val: ValueId, use_blk: BlockId) ValidateError!void {
        if (!self.func.unwinds(val)) return;
        const d_blk = self.def_block[val];
        if (!self.returned.get(d_blk) or !self.dom.dominates(self.func.terminator(d_blk).aux, use_blk)) return error.ResultOfUnwoundCall;
    }
};

/// Dominance follows terminators forward but the stored predecessor lists
/// backward. Distinct real edges of equal total count make the two agree.
fn checkEdges(func: *const Function, seen: []u32) ValidateError!void {
    var outgoing: usize = 0;
    var incoming: usize = 0;
    for (func.blocks.items, 0..) |blk, b| {
        var term = func.terminator(@intCast(b));
        for (term.targets()) |target| {
            if (target) |dst| if (dst.* >= seen.len) return error.InvalidBlockTarget;
        }
        if (term.op == .unwind and term.rhs == term.aux) return error.InvalidLandingPad;
        for (term.edges()) |dst| outgoing += @intFromBool(dst != NONE);

        const end = std.math.add(u32, blk.preds_start, blk.preds_len) catch return error.InvalidBlockTarget;
        if (end > func.block_preds.items.len) return error.InvalidBlockTarget;
        for (func.predsOf(@intCast(b))) |p| {
            if (p >= seen.len or seen[p] == blk.inst_start or !hasEdge(func, p, @intCast(b))) return error.InvalidBlockTarget;
            seen[p] = blk.inst_start;
        }
        incoming += blk.preds_len;
    }
    if (incoming != outgoing) return error.InvalidBlockTarget;
}

fn hasEdge(func: *const Function, from: BlockId, to: BlockId) bool {
    const targets = func.terminator(from).edges();
    return targets[0] == to or targets[1] == to;
}

/// Rattle-style `O(n)` linear SSA validator.
/// Proves block structure, terminator completeness, target bounds, type consistency,
/// and strict def-before-use dominance across all instructions and phis.
pub fn validateFunc(allocator: Allocator, func: *const Function, module_opt: ?*const Module) ValidateError!void {
    var scratch = std.heap.ArenaAllocator.init(allocator);
    defer scratch.deinit();
    return validateFuncWithScratch(scratch.allocator(), func, module_opt);
}

/// Validate layout before trusting instruction ranges or reading terminators.
fn definitionBlocks(scratch: Allocator, func: *const Function) ValidateError![]const BlockId {
    const ops = func.insts.items(.op);
    const auxs = func.insts.items(.aux);
    const n_insts = func.insts.len;
    const def_block = try scratch.alloc(BlockId, n_insts);
    var expected_start: u32 = 0;
    for (func.blocks.items, 0..) |blk, b_idx| {
        if (blk.inst_start != expected_start or blk.inst_end <= blk.inst_start or blk.inst_end > n_insts) {
            return error.BlockBoundsInvalid;
        }
        expected_start = blk.inst_end;

        if (ops[blk.inst_start] != .block) return error.MissingBlockHeader;
        if (auxs[blk.inst_start] != b_idx) return error.BlockIdMismatch;
        def_block[blk.inst_start] = @intCast(b_idx);

        var in_phis = true;
        var i = blk.inst_start + 1;
        while (i < blk.inst_end) : (i += 1) {
            def_block[i] = @intCast(b_idx);
            const op = ops[i];
            if (op == .block) return error.BlockBoundsInvalid;
            if (op == .phi and !in_phis) return error.PhiAfterNonPhi;
            in_phis = op == .phi;
            if (op.isTerminator()) {
                if (i + 1 != blk.inst_end) return error.InstructionAfterTerminator;
                break;
            }
        } else return error.MissingTerminator;
    }
    if (expected_start != n_insts) return error.BlockBoundsInvalid;
    return def_block;
}

fn isPacket(ty: IrType) bool {
    return ty.isVector() and ty.byteWidth() == 16;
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

    const def_block = try definitionBlocks(scratch, func);
    // Header and phi instruction IDs are disjoint stamps. No clearing per block or phi.
    const seen = try scratch.alloc(u32, n_blocks);
    @memset(seen, NONE);
    try checkEdges(func, seen);
    var dom = try computeDominators(scratch, func);

    // Which blocks end in an `unwind` whose normal edge is the only way into its target.
    const returned = try Bitset.init(scratch, n_blocks);
    for (func.blocks.items, 0..) |_, b| {
        const term = func.terminator(@intCast(b));
        if (term.op != .unwind) continue;
        for (func.predsOf(term.aux)) |p| {
            if (p != b and dom.rpo_num[p] != NONE and !dom.dominates(term.aux, p)) break;
        } else returned.set(b);
    }
    const uses: Uses = .{ .func = func, .dom = &dom, .def_block = def_block, .ops = ops, .returned = returned };

    for (func.blocks.items, 0..) |blk, b_idx_usize| {
        const b_idx: BlockId = @intCast(b_idx_usize);
        // Unreachable blocks are still structurally checked, skip dominance on dead blocks.
        const reachable = dom.rpo_num[b_idx] != NONE;
        var live_preds: usize = 0;
        if (reachable and ops[blk.inst_start + 1] == .phi) {
            for (func.predsOf(b_idx)) |p| live_preds += @intFromBool(dom.rpo_num[p] != NONE);
        }

        var i: u32 = blk.inst_start + 1;
        while (i < blk.inst_end) : (i += 1) {
            const op = ops[i];
            const ty = tys[i];
            if ((op == .param or op == .copy) and rhss[i] != NONE and ssa.Known.decode(func.insts.get(i)) == null) {
                const proof = ssa.Borrow.decode(func.insts.get(i)) orelse return error.TypeMismatch;
                if (proof.alignment != 0 and !std.math.isPowerOfTwo(proof.alignment)) return error.TypeMismatch;
                if (proof.frozen and proof.exclusive) return error.TypeMismatch;
                if (op == .param and proof.input != auxs[i]) return error.InvalidParamIndex;
                if (op == .copy and (auxs[i] == 0 or auxs[i] == NONE)) return error.TypeMismatch;
            }
            switch (op) {
                .block, .nop => {},
                .atomic_fence => if (ty != .void or ssa.Barrier.decode(auxs[i]) == null) return error.TypeMismatch,
                .const_u64, .str_ptr, .global_addr, .extern_addr, .thread_addr, .stack_alloc => {},
                .argument_area => if (ty != .ptr or lhss[i] == 0 or auxs[i] > 1) return error.TypeMismatch,
                .param => {
                    if (auxs[i] >= func.param_count) return error.InvalidParamIndex;
                },
                .jump => {},
                .branch => {
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isInt()) return error.TypeMismatch;
                    }
                },
                .unwind => {
                    if (ty != .void or lhss[i] != NONE) return error.TypeMismatch;
                    if (ops[i - 1] != .call and ops[i - 1] != .call_indirect) return error.UnwindWithoutCall;
                    const pad = rhss[i];
                    // One predecessor and no phis: no pass may ever place a move on this edge.
                    const preds = func.predsOf(pad);
                    if (pad == 0 or preds.len != 1 or preds[0] != b_idx) return error.InvalidLandingPad;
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
                    const value = lhss[i];
                    const result = func.ret_type;
                    if ((result == .void) != (value == NONE)) return error.TypeMismatch;
                    if (!reachable or value == NONE) continue;
                    try uses.check(i, b_idx, value);
                    if (result.isPair()) {
                        if (!func.pairSlot(value, result)) return error.TypeMismatch;
                    } else if (tys[value] != result and !(tys[value].isIntOrPtr() and result.isIntOrPtr())) return error.TypeMismatch;
                },
                .phi => try uses.phi(i, b_idx, seen, live_preds),
                .add,
                .sub,
                .mul,
                .umulh,
                .smulh,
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
                => {
                    if (reachable) {
                        try uses.operands(i, b_idx);
                        if (!tys[lhss[i]].isIntOrPtr() or !tys[rhss[i]].isIntOrPtr()) return error.TypeMismatch;
                    }
                    if (op == .smulh and ty != .u64) return error.TypeMismatch;
                    if (op.isCompare() and ty != .i1) return error.TypeMismatch;
                },
                .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                    if (reachable) try uses.operands(i, b_idx);
                    if (lhss[i] >= tys.len or rhss[i] >= tys.len) return error.OperandOutOfBounds;
                    const left = tys[lhss[i]];
                    if (!left.isFloat() or left != tys[rhss[i]]) return error.TypeMismatch;
                    if (ty != (if (op.isCompare()) IrType.i1 else left)) return error.TypeMismatch;
                },
                .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {
                    if (reachable) try uses.check(i, b_idx, lhss[i]);
                    if (lhss[i] >= tys.len) return error.OperandOutOfBounds;
                    const src = tys[lhss[i]];
                    const valid = switch (op) {
                        .reinterpret => (src.isIntOrPtr() or src.isFloat()) and (ty.isIntOrPtr() or ty.isFloat()),
                        .float_resize => src != ty and (src == .u16 or src.isFloat()) and (ty == .u16 or ty.isFloat()),
                        .fneg, .fsqrt => src.isFloat() and ty == src,
                        .u64_to_f64, .i64_to_f64 => src.isInt() and ty.isFloat(),
                        .f64_to_u64, .f64_to_i64 => src == .f64 and ty == .u64,
                        else => unreachable,
                    };
                    if (!valid) return error.TypeMismatch;
                },
                .select, .memchr => {
                    if (reachable) {
                        try uses.operands(i, b_idx);
                        if (op == .select and !tys[lhss[i]].isInt()) return error.TypeMismatch;
                    }
                },
                .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas => {
                    if (ty.atomicWidth() == null) return error.TypeMismatch;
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
                .load8, .load16, .load32, .load64, .load128 => {
                    if ((op == .load128) != isPacket(ty)) return error.TypeMismatch;
                    if (reachable) {
                        try uses.check(i, b_idx, lhss[i]);
                        if (!tys[lhss[i]].isIntOrPtr()) return error.TypeMismatch;
                    }
                },
                .store128 => if (reachable) {
                    try uses.operands(i, b_idx);
                    if (!tys[lhss[i]].isIntOrPtr() or !isPacket(tys[rhss[i]])) return error.TypeMismatch;
                },
                .store8, .store16, .store32, .store64 => {
                    if (reachable) {
                        try uses.operands(i, b_idx);
                        if (!tys[lhss[i]].isIntOrPtr() or (!tys[rhss[i]].isIntOrPtr() and !tys[rhss[i]].isFloat())) return error.TypeMismatch;
                    }
                },
                .gep, .sfi_store8, .sfi_store64 => {
                    if (reachable) {
                        try uses.operands(i, b_idx);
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
                    const args = func.callArgsOf(i);
                    const pair = ty.isPair();
                    if (pair and (argc == 0 or !func.pairSlot(args[0], ty))) return error.TypeMismatch;
                    if (reachable) try checkQuads(tys, args);
                    if (op == .call_indirect) {
                        if (argc > ssa.MAX_PARAMS) return error.CallArgCountMismatch;
                    } else if (module_opt) |m| {
                        if (callee >= m.functions.items.len) return error.InvalidCallTarget;
                        if (m.functions.items[callee].convention != .system) return error.InvalidCallTarget;
                        const free = m.functions.items[callee].machine != null and m.functions.items[callee].param_count == 0 and m.functions.items[callee].ret_type == .void;
                        if (!free and (pair or m.functions.items[callee].ret_type.isPair()) and ty != m.functions.items[callee].ret_type) return error.TypeMismatch;
                        if (!free and argc - @intFromBool(pair) != m.functions.items[callee].param_count) return error.CallArgCountMismatch;
                    }
                    try uses.operands(i, b_idx);
                },
                .v128 => {
                    const vector = ssa.VectorOp.decode(auxs[i]) orelse return error.TypeMismatch;
                    if (!vector.valued() or ty != vector.valueType()) return error.TypeMismatch;
                    if (reachable) try uses.operands(i, b_idx);
                    for ([2]ValueId{ lhss[i], rhss[i] }, 0..) |v, j| {
                        const unary = !vector.binary() and vector != .shrn;
                        if (unary and v != lhss[i]) return error.TypeMismatch;
                        const word = vector.scalarInput(if (unary) 0 else j);
                        if (v >= tys.len) return error.OperandOutOfBounds;
                        if (word != tys[v].isIntOrPtr() or (!word and !isPacket(tys[v]))) return error.TypeMismatch;
                    }
                },
                .syscall, .vector => {
                    const start = lhss[i];
                    const argc = rhss[i];
                    if (argc > 6 or @as(usize, start) + argc > func.call_args.items.len) return error.OperandOutOfBounds;
                    if (ssa.VectorOp.decode(auxs[i])) |vector| {
                        if (argc != vector.arity()) return error.CallArgCountMismatch;
                        if (ty != vector.resultType()) return error.TypeMismatch;
                        for (func.call_args.items[start .. start + argc]) |a| {
                            try uses.check(i, b_idx, a);
                            if (tys[a].isVector()) return error.TypeMismatch;
                        }
                        continue;
                    } else if (op == .vector) {
                        return error.TypeMismatch;
                    } else if (auxs[i] == ssa.SMULH) {
                        if (argc != 2) return error.CallArgCountMismatch;
                        if (ty != .u64) return error.TypeMismatch;
                    }
                    if (reachable) try uses.operands(i, b_idx);
                },
                .copy, .sfi_load8, .sfi_load64 => if (reachable) try uses.check(i, b_idx, lhss[i]),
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
    const order = try allocator.alloc(usize, module.functions.items.len);
    defer allocator.free(order);
    for (order, 0..) |*id, i| id.* = i;
    const lease = jobs.lease(order.len, 0) catch return error.OutOfMemory;
    defer if (lease) |owned| owned.release();
    const team = if (lease) |owned| owned.pool else null;
    var batch: Batch = .{ .module = module, .failed = try .init(allocator, team) };
    defer batch.failed.deinit(allocator);
    try jobs.each(team, module, order, &batch, Batch.run);
    try batch.failed.check();
    return places(allocator, module);
}

/// `str_ptr` and `global_addr` name what holds their byte or starts there, never what ends there. This finds an address
/// where an object ends and none starts. Where another starts, the number is right for that one, and nothing here can
/// tell that a pass meant the first.
fn places(a: Allocator, m: *const Module) ValidateError!void {
    if (m.pieces.items.len == 0) return;
    const all = [2]Area{ try .init(a, m, false), try .init(a, m, true) };
    defer for (all) |x| x.deinit(a);
    for (m.functions.items) |*f| for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.rhs)) |op, at, len| switch (op) {
        .str_ptr => try all[0].check(m, at, len),
        .global_addr => try all[1].check(m, at, 0),
        else => {},
    };
}

const Area = struct {
    global: bool,
    /// In order.
    starts: []u32,
    /// How far the pieces up to this one go. Two constants can share bytes.
    ends: []u32,

    fn init(a: Allocator, m: *const Module, global: bool) ValidateError!Area {
        const Piece = Module.Piece;
        var list: std.ArrayList(Piece) = .empty;
        defer list.deinit(a);
        for (m.pieces.items) |p| if (p.global == global) try list.append(a, p);
        std.mem.sortUnstable(Piece, list.items, {}, struct {
            fn less(_: void, x: Piece, y: Piece) bool {
                return x.at < y.at;
            }
        }.less);
        const starts = try a.alloc(u32, list.items.len);
        errdefer a.free(starts);
        const ends = try a.alloc(u32, list.items.len);
        var end: u32 = 0;
        for (list.items, starts, ends) |p, *s, *e| {
            end = @max(end, std.math.add(u32, p.at, p.len) catch std.math.maxInt(u32));
            s.* = p.at;
            e.* = end;
        }
        return .{ .global = global, .starts = starts, .ends = ends };
    }
    fn deinit(x: Area, a: Allocator) void {
        a.free(x.starts);
        a.free(x.ends);
    }

    /// `len`: how many bytes the code may read there, or 0 if it does not say.
    fn check(x: Area, m: *const Module, at: u32, len: u32) ValidateError!void {
        const n = std.sort.upperBound(u32, x.starts, at, struct {
            fn order(key: u32, start: u32) std.math.Order {
                return std.math.order(key, start);
            }
        }.order);
        if (n == 0) return;
        const end = x.ends[n - 1];
        // What the optimizer adds is in no piece.
        if (at > end or at == end and (len != 0 or x.starts[n - 1] == at)) return;
        if (at < end) return if (len > end - at) error.OperandOutOfBounds;
        // A program can name the end of a section.
        for (m.sections.items) |s| if (s.global == x.global and s.at + s.len == at) return;
        return error.OperandOutOfBounds;
    }
};

const Batch = struct {
    module: *const Module,
    failed: jobs.First(ValidateError),

    fn run(self: *Batch, i: usize, lane: usize, scratch: *jobs.Scratch) void {
        if (self.failed.skips(i)) return;
        validateFuncWithScratch(scratch.allocator(), &self.module.functions.items[i], self.module) catch |err| self.failed.put(lane, i, err);
    }
};

/// The code generators put `quad_hi` in the register that `quad_lo` just took.
fn checkQuads(tys: []const IrType, args: []const ValueId) ValidateError!void {
    var open = false;
    var floats: usize = 0;
    var quads = false;
    for (args) |v| {
        if (v >= tys.len) return error.OperandOutOfBounds;
        const ty = tys[v];
        if (open != (ty == .quad_hi)) return error.TypeMismatch;
        open = ty == .quad_lo;
        quads = quads or open;
        floats += @intFromBool(open or ty.isFloat());
    }
    if (open or (quads and floats > 8)) return error.TypeMismatch;
}

test "call argument bounds precede quad type lookup" {
    try std.testing.expectError(error.OperandOutOfBounds, checkQuads(&.{.u64}, &.{ 0, 1 }));
}

test "an address where an object ends and none starts names nothing" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { bool, u32, u32, bool }{
        // The first object has 8 bytes and the second one starts there. A gap follows, then the last one.
        .{ true, 0, 0, true },
        .{ true, 7, 0, true },
        .{ true, 8, 0, true },
        .{ true, 12, 0, false },
        .{ true, 16, 0, true },
        .{ true, 24, 0, false },
        .{ false, 0, 8, true },
        .{ false, 4, 5, false },
        .{ false, 12, 0, false },
        // A table of the optimizer, right behind what the front end placed.
        .{ false, 24, 4, true },
    }) |row| {
        var m: Module = .{};
        for ([_]bool{ false, true }) |global| {
            const start = if (global) try m.addGlobal(a, &@as([32]u8, @splat(0)), 8) else try m.addAlignedRodata(a, &@as([32]u8, @splat(0)), 8);
            for ([_][2]u32{ .{ 16, 8 }, .{ 0, 8 }, .{ 8, 4 } }) |p| try m.pieces.append(a, .{ .at = start + p[0], .len = p[1], .alignment = 8, .global = global });
        }
        var b = try ssa.SsaBuilder.init(a, "names", &.{}, .ptr);
        b.switchToBlock(try b.createBlock());
        const first = for (m.pieces.items) |p| {
            if (p.global == row[0]) break p.at - 16;
        } else unreachable;
        try b.ret(if (row[0]) try b.globalAddr(first + row[1]) else try b.strPtr(first + row[1], row[2]));
        _ = try m.addFunction(a, try b.finish());
        try if (row[3]) validateModule(a, &m) else t.expectError(error.OperandOutOfBounds, validateModule(a, &m));
        if (row[3] or !row[0]) continue;
        // The end of a section is such an address, and the program knows it by name.
        try m.sections.append(a, .{ .name = "own", .global = true, .at = first, .len = row[1], .alignment = 8 });
        try validateModule(a, &m);
    }
}

test "phi coverage follows distinct reachable predecessors in any order" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "diamond", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const dead = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const cond = try b.param(0);
    const other = try b.constU64(42);
    try b.branch(cond, left, right);
    b.switchToBlock(left);
    try b.writeVar(0, left, cond);
    try b.branch(cond, join, join);
    b.switchToBlock(right);
    try b.writeVar(0, right, other);
    try b.jump(join);
    b.switchToBlock(dead);
    try b.writeVar(0, dead, other);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    var f = try b.finish();
    defer f.deinit(a);
    try validateFunc(a, &f, null);

    const phi = f.blocks.items[join].inst_start + 1;
    const count = &f.insts.items(.rhs)[phi];
    const inc = f.phi_incomings.items;
    try std.testing.expectEqual(3, count.*);
    try std.testing.expectEqual(dead, inc[2].block);
    count.* = 2; // The dead edge needs no value.
    std.mem.swap(ssa.PhiIncoming, &inc[0], &inc[1]);
    try validateFunc(a, &f, null);
    count.* = 1;
    try std.testing.expectError(error.PhiPredInvalid, validateFunc(a, &f, null));
    count.* = 2;
    inc[1].block = inc[0].block;
    try std.testing.expectError(error.PhiPredInvalid, validateFunc(a, &f, null));
    inc[1].block = entry;
    try std.testing.expectError(error.PhiPredInvalid, validateFunc(a, &f, null));
}

test "phi coverage validates both CFG directions before dominance" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "edge", &.{}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.jump(exit);
    b.switchToBlock(exit);
    try b.ret(null);
    var f = try b.finish();
    defer f.deinit(a);
    try validateFunc(a, &f, null);
    const target = &f.insts.items(.aux)[f.blocks.items[entry].inst_end - 1];
    target.* = NONE;
    try std.testing.expectError(error.InvalidBlockTarget, validateFunc(a, &f, null));
    target.* = exit;
    f.block_preds.items[0] = exit;
    try std.testing.expectError(error.InvalidBlockTarget, validateFunc(a, &f, null));
    f.blocks.items[exit].preds_len = 0;
    try std.testing.expectError(error.InvalidBlockTarget, validateFunc(a, &f, null));
}

test "float SSA rejects word arithmetic, mixed widths and untyped conversions" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "typed", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const word = try b.param(0);
    try t.expectError(error.TypeMismatch, b.fneg(word));
    const x = try b.convertFloat(word, .f32, false);
    const y = try b.fneg(x);
    const sum = try b.fadd(x, y);
    _ = try b.cmp(.fcmp_lt, x, sum);
    try b.ret(try b.convertFloat(sum, .u64, true));
    var f = try b.finish();
    defer f.deinit(a);
    try validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    const ids = f.insts.items(.lhs);
    const types = f.insts.items(.ty);
    const cast = std.mem.findScalar(Op, ops, .f64_to_i64).?;
    try t.expectEqual(Op.float_resize, ops[ids[cast]]);
    const single = ids[ids[cast]];
    const param = std.mem.findScalar(Op, ops, .param).?;
    for ([_]Op{ .u64_to_f64, .fneg, .fadd, .fcmp_lt, .float_resize, .f64_to_i64 }) |op| {
        const i = std.mem.findScalar(Op, ops, op).?;
        const orig = f.insts.get(i);
        types[i] = if (orig.ty == .u64) .f64 else .u64;
        try t.expectError(error.TypeMismatch, validateFunc(a, &f, null));
        types[i] = orig.ty;
        if (op == .u64_to_f64) continue;
        ids[i] = if (op == .f64_to_i64) single else @intCast(param);
        try t.expectError(error.TypeMismatch, validateFunc(a, &f, null));
        ids[i] = orig.lhs;
    }
}
