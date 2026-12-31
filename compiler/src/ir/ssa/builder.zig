const std = @import("std");
const Allocator = std.mem.Allocator;
const graph = @import("graph.zig");
const ssa = @import("mod.zig");
const ValueId = ssa.ValueId;
const VarId = ssa.VarId;
const BlockId = ssa.BlockId;
const FnId = ssa.FnId;
const IrType = ssa.IrType;
const Op = ssa.Op;
const Neon = ssa.Neon;
const VectorOp = ssa.VectorOp;
const SMULH = ssa.SMULH;
const Inst = ssa.Inst;
const Function = ssa.Function;
const MAX_PARAMS = ssa.MAX_PARAMS;
const NONE = ssa.NONE;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const assert = std.debug.assert;

/// SSA builder backed by flat `MultiArrayList(Inst)`: Braun et al. (2013) for the blocks that a caller seals,
/// `placement.zig` at the end for all others.
///
/// Supports arbitrary forward/backward control flow, unsealed loop headers, automatic
/// minimal phi insertion, and recursive trivial-phi elimination. Calling `finish()`
/// linearizes blocks into a dense, contiguous, block-ordered `Function`.
pub const SsaBuilder = struct {
    pub const VarKey = struct {
        block: BlockId,
        var_id: VarId,
    };

    const DefContext = struct {
        pub fn hash(_: DefContext, k: VarKey) u64 {
            return (@as(u64, k.block) *% 0x9e3779b97f4a7c15) ^ (@as(u64, k.var_id) *% 0xd6e8feb86659fd93);
        }

        pub fn eql(_: DefContext, a: VarKey, b: VarKey) bool {
            return a.block == b.block and a.var_id == b.var_id;
        }
    };

    pub const Variable = struct {
        /// Unknown until it is declared, written or read.
        ty: ?IrType = null,
        block: BlockId = NONE,
        value: ValueId = NONE,
    };

    const IncompletePhi = struct {
        var_id: VarId,
        phi: ValueId,
    };

    const BuilderBlock = struct {
        preds: ArrayListUnmanaged(BlockId) = .empty,
        phis: ArrayListUnmanaged(ValueId) = .empty,
        body: ArrayListUnmanaged(ValueId) = .empty,
        incomplete_phis: ArrayListUnmanaged(IncompletePhi) = .empty,
        sealed: bool = false,
        terminated: bool = false,

        fn deinit(self: *BuilderBlock, allocator: Allocator) void {
            self.preds.deinit(allocator);
            self.phis.deinit(allocator);
            self.body.deinit(allocator);
            self.incomplete_phis.deinit(allocator);
        }
    };

    const PendingStore8 = struct { ptr: ValueId = NONE, base_off: u32 = 0, len: u8 = 0, bytes: [8]u8 = undefined };
    allocator: Allocator,
    name: []const u8,
    attrs: ssa.Attributes = .{},
    param_types: [MAX_PARAMS]IrType = @splat(.void),
    param_count: u8 = 0,
    ret_type: IrType = .u64,
    convention: ssa.convention.Choice = .system,

    insts: std.MultiArrayList(Inst) = .{},
    call_args: ArrayListUnmanaged(ValueId) = .empty,
    blocks: ArrayListUnmanaged(BuilderBlock) = .empty,
    current_block: BlockId = 0,

    pending_store: PendingStore8 = .{},

    // Braun SSA state
    /// By variable, whose numbers are dense: most are written and read in one block, and need no entry in `older`.
    vars: ArrayListUnmanaged(Variable) = .empty,
    /// What a variable is in blocks besides its latest. The entry for the latest block itself, if any, is out of date.
    older: std.HashMapUnmanaged(VarKey, ValueId, DefContext, 80) = .empty,
    phi_nodes: ArrayListUnmanaged(graph.PhiNode) = .empty,
    inputs: ArrayListUnmanaged(ssa.PhiIncoming) = .empty,
    uses: ArrayListUnmanaged(graph.PhiUse) = .empty,
    redirect: ArrayListUnmanaged(ValueId) = .empty,

    pub fn init(allocator: Allocator, name: []const u8, params: []const IrType, ret_type: IrType) !SsaBuilder {
        assert(params.len <= MAX_PARAMS);
        var b: SsaBuilder = .{
            .allocator = allocator,
            .name = name,
            .ret_type = ret_type,
            .param_count = @intCast(params.len),
        };
        for (params, 0..) |pt, i| {
            b.param_types[i] = pt;
        }
        return b;
    }

    /// A function that is called with `sig`.
    pub fn define(allocator: Allocator, name: []const u8, sig: ssa.Signature) !SsaBuilder {
        var b = try init(allocator, name, sig.params, sig.result);
        b.convention = sig.convention;
        return b;
    }

    pub fn deinit(self: *SsaBuilder) void {
        self.insts.deinit(self.allocator);
        self.call_args.deinit(self.allocator);
        for (self.blocks.items) |*blk| blk.deinit(self.allocator);
        self.blocks.deinit(self.allocator);
        self.vars.deinit(self.allocator);
        self.older.deinit(self.allocator);
        self.inputs.deinit(self.allocator);
        self.uses.deinit(self.allocator);
        self.phi_nodes.deinit(self.allocator);
        self.redirect.deinit(self.allocator);
    }

    pub fn createBlock(self: *SsaBuilder) !BlockId {
        const id: BlockId = @intCast(self.blocks.items.len);
        try self.blocks.append(self.allocator, .{});
        return id;
    }

    pub fn switchToBlock(self: *SsaBuilder, blk: BlockId) void {
        self.flushPendingStores();
        self.current_block = blk;
    }

    pub fn sealBlock(self: *SsaBuilder, blk: BlockId) !void {
        if (self.blocks.items[blk].sealed) return;
        // Take ownership of incomplete_phis to allow recursive mutations safely.
        var pending = self.blocks.items[blk].incomplete_phis;
        self.blocks.items[blk].incomplete_phis = .empty;
        defer pending.deinit(self.allocator);

        self.blocks.items[blk].sealed = true;
        for (pending.items) |item| {
            _ = try graph.addPhiOperands(self, item.var_id, item.phi);
        }
    }

    pub fn resolve(self: *const SsaBuilder, val: ValueId) ValueId {
        var cur = val;
        while (cur < self.redirect.items.len and self.redirect.items[cur] != NONE) {
            cur = self.redirect.items[cur];
        }
        return cur;
    }

    fn appendRawInst(self: *SsaBuilder, inst: Inst) !ValueId {
        const id: ValueId = @intCast(self.insts.len);
        if (self.pending_store.len != 0) try self.insts.ensureUnusedCapacity(self.allocator, 9);
        try self.insts.append(self.allocator, inst);
        return id;
    }

    fn emitBody(self: *SsaBuilder, inst: Inst) !ValueId {
        if (self.pending_store.len != 0) {
            try self.blocks.items[self.current_block].body.ensureUnusedCapacity(self.allocator, 9);
        }
        const id = try self.appendRawInst(inst);
        try self.blocks.items[self.current_block].body.append(self.allocator, id);
        return id;
    }

    /// The end of the current block goes to `target`.
    fn addPred(self: *SsaBuilder, target: BlockId) !void {
        const preds = &self.blocks.items[target].preds;
        // A block ends once, so only this end can have named it before.
        if (preds.getLastOrNull() == self.current_block) return;
        try preds.append(self.allocator, self.current_block);
    }

    // --- Braun SSA variable interface ---

    /// The type of a variable that a block can read before another writes it: no write says it by then.
    pub fn declareVar(self: *SsaBuilder, var_id: VarId, ty: IrType) !void {
        const v = try self.variable(var_id);
        if (v.ty) |had| if (had != ty) return error.VariableChangesType;
        v.ty = ty;
    }

    /// Who read the variable already was told its type, and passed it on as that.
    pub fn writeVar(self: *SsaBuilder, var_id: VarId, blk: BlockId, val: ValueId) !void {
        const resolved = self.resolve(val);
        // A comparison fills a whole register, and another block may write the variable from memory.
        const wrote = self.insts.items(.ty)[resolved];
        const ty = if (wrote == .i1) .u64 else wrote;
        const v = try self.variable(var_id);
        if (v.ty) |had| if (!had.sameRegister(ty)) return error.VariableChangesType;
        v.ty = ty;
        try self.hold(var_id, blk, resolved);
    }

    fn variable(self: *SsaBuilder, var_id: VarId) Allocator.Error!*Variable {
        if (var_id >= self.vars.items.len) {
            try self.vars.appendNTimes(self.allocator, .{}, var_id + 1 - self.vars.items.len);
        }
        return &self.vars.items[var_id];
    }

    /// The value of a variable at the end of `blk` from now on.
    pub fn hold(self: *SsaBuilder, var_id: VarId, blk: BlockId, value: ValueId) Allocator.Error!void {
        const v = try self.variable(var_id);
        if (v.block != blk and v.block != NONE) {
            try self.older.put(self.allocator, .{ .block = v.block, .var_id = var_id }, v.value);
        }
        v.block = blk;
        v.value = value;
    }

    /// Who asks passes the variable on as this, so from now on it is.
    pub fn typeOf(self: *SsaBuilder, var_id: VarId) Allocator.Error!IrType {
        const v = try self.variable(var_id);
        if (v.ty == null) v.ty = .u64;
        return v.ty.?;
    }

    pub fn readVar(self: *SsaBuilder, var_id: VarId, blk: BlockId) Allocator.Error!ValueId {
        if (var_id < self.vars.items.len) {
            const latest = &self.vars.items[var_id];
            const known = if (latest.block == blk)
                &latest.value
            else
                self.older.getPtr(.{ .block = blk, .var_id = var_id });
            if (known) |v| {
                if (self.redirect.items.len != 0) v.* = self.resolve(v.*);
                return v.*;
            }
        }
        return graph.readVarRecursive(self, var_id, blk);
    }

    pub fn createPhiNode(self: *SsaBuilder, blk: BlockId, ty: IrType) !ValueId {
        const id = try self.appendRawInst(.{
            .op = .phi,
            .ty = ty,
            .lhs = 0,
            .rhs = @intCast(self.phi_nodes.items.len),
            .aux = blk,
        });
        try self.blocks.items[blk].phis.append(self.allocator, id);
        try self.phi_nodes.append(self.allocator, .{});
        return id;
    }

    // --- Instruction builders ---

    /// Null when `val` is not known to be a constant yet.
    pub fn constantOf(self: *const SsaBuilder, val: ValueId) ?u64 {
        const v = self.resolve(val);
        return if (v < self.insts.len and self.insts.items(.op)[v] == .const_u64)
            self.insts.get(v).constVal()
        else
            null;
    }

    pub fn constU64(self: *SsaBuilder, val: u64) !ValueId {
        return self.constTyped(.u64, val);
    }

    pub fn constTyped(self: *SsaBuilder, ty: IrType, val: u64) !ValueId {
        return self.constant(ty, val, false);
    }

    fn constant(
        self: *SsaBuilder,
        ty: IrType,
        val: u64,
        comptime reserved: bool,
    ) (if (reserved) ValueId else Allocator.Error!ValueId) {
        // Emit a fresh instruction slot: lowering fixups (e.g. Vec element stride patches)
        // mutate placeholder const_u64 instructions in place before finish().
        const inst = Inst.makeConst(ty, val);
        return if (reserved) self.emitReserved(inst) else try self.emitBody(inst);
    }

    fn emitReserved(self: *SsaBuilder, inst: Inst) ValueId {
        const id: ValueId = @intCast(self.insts.len);
        self.insts.appendAssumeCapacity(inst);
        self.blocks.items[self.current_block].body.appendAssumeCapacity(id);
        return id;
    }

    pub fn param(self: *SsaBuilder, idx: u8) !ValueId {
        assert(idx < self.param_count);
        return self.emitBody(.{
            .op = .param,
            .ty = self.param_types[idx],
            .aux = idx,
        });
    }

    pub fn strPtr(self: *SsaBuilder, rodata_offset: u32, len: u32) !ValueId {
        return self.emitBody(.{
            .op = .str_ptr,
            .ty = .ptr,
            .lhs = rodata_offset,
            .rhs = len,
        });
    }

    pub fn binop(self: *SsaBuilder, op: Op, ty: IrType, lhs: ValueId, rhs: ValueId) !ValueId {
        if (op == .udiv or op == .sdiv or op == .urem) self.flushPendingStores();
        return self.emitBody(.{
            .op = op,
            .ty = ty,
            .lhs = self.resolve(lhs),
            .rhs = self.resolve(rhs),
        });
    }

    pub fn add(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.add, .u64, lhs, rhs);
    }

    pub fn sub(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.sub, .u64, lhs, rhs);
    }

    pub fn mul(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.mul, .u64, lhs, rhs);
    }

    pub fn umulh(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.umulh, .u64, lhs, rhs);
    }

    pub fn smulh(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.smulh, .u64, lhs, rhs);
    }

    pub fn addsC(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.adds_c, .u64, lhs, rhs);
    }

    pub fn subsB(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.subs_b, .u64, lhs, rhs);
    }

    pub fn udiv(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.udiv, .u64, lhs, rhs);
    }

    pub fn sdiv(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.sdiv, .u64, lhs, rhs);
    }

    pub fn urem(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.urem, .u64, lhs, rhs);
    }

    pub fn bitAnd(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.bit_and, .u64, lhs, rhs);
    }

    pub fn bitOr(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.bit_or, .u64, lhs, rhs);
    }

    pub fn bitXor(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.bit_xor, .u64, lhs, rhs);
    }

    pub fn shl(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.shl, .u64, lhs, rhs);
    }

    pub fn lsr(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        const a = self.resolve(lhs);
        const b = self.resolve(rhs);
        const ops = self.insts.items(.op);
        if (a < ops.len and b < ops.len and ops[a] == .const_u64 and ops[b] == .const_u64) {
            const va = self.insts.get(a).constVal();
            const vb = self.insts.get(b).constVal();
            return self.constTyped(.u64, va >> @truncate(vb));
        }
        return self.binop(.lsr, .u64, lhs, rhs);
    }

    pub fn asr(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.asr, .u64, lhs, rhs);
    }

    pub fn cmp(self: *SsaBuilder, op: Op, lhs: ValueId, rhs: ValueId) !ValueId {
        assert(op.isCompare());
        return self.binop(op, .i1, lhs, rhs);
    }

    fn floatType(self: *SsaBuilder, lhs: ValueId) !IrType {
        const ty = self.insts.items(.ty)[self.resolve(lhs)];
        if (!ty.isFloat()) return error.TypeMismatch;
        return ty;
    }

    pub fn fadd(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.fadd, try self.floatType(lhs), lhs, rhs);
    }

    pub fn fsub(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.fsub, try self.floatType(lhs), lhs, rhs);
    }

    pub fn fmul(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.fmul, try self.floatType(lhs), lhs, rhs);
    }

    pub fn fdiv(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.fdiv, try self.floatType(lhs), lhs, rhs);
    }

    pub fn fneg(self: *SsaBuilder, lhs: ValueId) !ValueId {
        return self.emitBody(.{ .op = .fneg, .ty = try self.floatType(lhs), .lhs = self.resolve(lhs) });
    }

    pub fn fsqrt(self: *SsaBuilder, lhs: ValueId) !ValueId {
        return self.emitBody(.{ .op = .fsqrt, .ty = try self.floatType(lhs), .lhs = self.resolve(lhs) });
    }

    /// The same word, with what its type says of it.
    pub fn know(self: *SsaBuilder, value: ValueId, known: ssa.Known) !ValueId {
        const v = self.resolve(value);
        return self.emitBody(.{ .op = .copy, .ty = self.insts.items(.ty)[v], .lhs = v, .rhs = @bitCast(known) });
    }

    pub fn reinterpret(self: *SsaBuilder, value: ValueId, to: IrType) !ValueId {
        return self.emitBody(.{ .op = .reinterpret, .ty = to, .lhs = self.resolve(value) });
    }

    pub fn convertFloat(self: *SsaBuilder, value: ValueId, to: IrType, signed: bool) !ValueId {
        const v = self.resolve(value);
        const from = self.insts.items(.ty)[v];
        if (from == to) return v;
        // Integer conversions consume doubles on every backend. Widen once, exactly.
        const input = if (from == .f32 and to.isInt())
            try self.emitBody(.{ .op = .float_resize, .ty = .f64, .lhs = v })
        else
            v;
        const op: Op = if (from.isFloat())
            (if (to.isFloat()) .float_resize else if (signed) .f64_to_i64 else .f64_to_u64)
        else if (signed) .i64_to_f64 else .u64_to_f64;
        return self.emitBody(.{ .op = op, .ty = to, .lhs = input });
    }

    /// Between a half, whose bits are a `u16`, and a wider float.
    pub fn resizeHalf(self: *SsaBuilder, value: ValueId, to: IrType) !ValueId {
        return self.emitBody(.{ .op = .float_resize, .ty = to, .lhs = self.resolve(value) });
    }

    pub fn select(self: *SsaBuilder, ty: IrType, cond: ValueId, true_val: ValueId, false_val: ValueId) !ValueId {
        return self.emitBody(.{
            .op = .select,
            .ty = ty,
            .lhs = self.resolve(cond),
            .rhs = self.resolve(true_val),
            .aux = self.resolve(false_val),
        });
    }

    pub fn registerSave(self: *SsaBuilder, target: ssa.convention.Target) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{
            .op = .stack_alloc,
            .ty = .ptr,
            .lhs = ssa.convention.of(target).saved(),
            .rhs = 16,
            .aux = @backingInt(target),
        });
    }

    pub fn argumentArea(self: *SsaBuilder, area: ssa.Area, size: u32, follows: ssa.convention.Choice) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{
            .op = .argument_area,
            .ty = .ptr,
            .lhs = size,
            .rhs = @backingInt(follows),
            .aux = @backingInt(area),
        });
    }

    pub fn stackAlloc(self: *SsaBuilder, size_bytes: u32, alignment: u32) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{
            .op = .stack_alloc,
            .ty = .ptr,
            .lhs = size_bytes,
            .rhs = if (alignment == 0) 8 else alignment,
        });
    }

    pub fn atomicLoad(self: *SsaBuilder, ty: IrType, ptr: ValueId) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{
            .op = .atomic_load,
            .ty = ty,
            .lhs = self.resolve(ptr),
        });
    }

    pub fn atomicStore(self: *SsaBuilder, ty: IrType, ptr: ValueId, val: ValueId) !void {
        self.flushPendingStores();
        _ = try self.emitBody(.{
            .op = .atomic_store,
            .ty = ty,
            .lhs = self.resolve(ptr),
            .rhs = self.resolve(val),
        });
    }

    fn atomicRmw(self: *SsaBuilder, comptime op: Op, ty: IrType, ptr: ValueId, val: ValueId) !ValueId {
        self.flushPendingStores();
        return self.binop(op, ty, ptr, val);
    }

    pub fn atomicRmwAdd(self: *SsaBuilder, ty: IrType, ptr: ValueId, val: ValueId) !ValueId {
        return self.atomicRmw(.atomic_rmw_add, ty, ptr, val);
    }

    pub fn atomicRmwSub(self: *SsaBuilder, ty: IrType, ptr: ValueId, val: ValueId) !ValueId {
        return self.atomicRmw(.atomic_rmw_sub, ty, ptr, val);
    }

    pub fn atomicRmwXchg(self: *SsaBuilder, ty: IrType, ptr: ValueId, val: ValueId) !ValueId {
        return self.atomicRmw(.atomic_rmw_xchg, ty, ptr, val);
    }

    pub fn atomicRmwAnd(self: *SsaBuilder, ty: IrType, ptr: ValueId, val: ValueId) !ValueId {
        return self.atomicRmw(.atomic_rmw_and, ty, ptr, val);
    }

    pub fn atomicRmwOr(self: *SsaBuilder, ty: IrType, ptr: ValueId, val: ValueId) !ValueId {
        return self.atomicRmw(.atomic_rmw_or, ty, ptr, val);
    }

    pub fn atomicRmwXor(self: *SsaBuilder, ty: IrType, ptr: ValueId, val: ValueId) !ValueId {
        return self.atomicRmw(.atomic_rmw_xor, ty, ptr, val);
    }

    pub fn atomicCas(self: *SsaBuilder, ty: IrType, ptr: ValueId, expected: ValueId, desired: ValueId) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{
            .op = .atomic_cas,
            .ty = ty,
            .lhs = self.resolve(ptr),
            .rhs = self.resolve(expected),
            .aux = self.resolve(desired),
        });
    }

    pub fn atomicFence(self: *SsaBuilder) !void {
        return self.barrier(.{});
    }

    /// Orders memory for the optimizer alone, as a signal handler on this thread needs.
    pub fn compilerFence(self: *SsaBuilder) !void {
        return self.barrier(.{ .kind = .compiler });
    }

    pub fn barrier(self: *SsaBuilder, b: ssa.Barrier) !void {
        self.flushPendingStores();
        _ = try self.emitBody(.{ .op = .atomic_fence, .ty = .void, .aux = @bitCast(b) });
    }

    pub fn load8(self: *SsaBuilder, ptr: ValueId, offset: u32) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{ .op = .load8, .ty = .u64, .lhs = self.resolve(ptr), .rhs = offset });
    }

    pub fn load16(self: *SsaBuilder, ptr: ValueId, offset: u32) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{ .op = .load16, .ty = .u64, .lhs = self.resolve(ptr), .rhs = offset });
    }

    pub fn load32(self: *SsaBuilder, ptr: ValueId, offset: u32) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{ .op = .load32, .ty = .u64, .lhs = self.resolve(ptr), .rhs = offset });
    }

    pub fn load64(self: *SsaBuilder, ptr: ValueId, offset: u32) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{ .op = .load64, .ty = .u64, .lhs = self.resolve(ptr), .rhs = offset });
    }

    fn emitPackedStore(self: *SsaBuilder, op: Op, ptr: ValueId, val: u64, offset: u32) void {
        const id = self.constant(.u64, val, true);
        _ = self.emitReserved(.{ .op = op, .ty = .void, .lhs = ptr, .rhs = id, .aux = offset });
    }

    fn flushPendingStores(self: *SsaBuilder) void {
        if (self.pending_store.len == 0) return;
        const p = self.pending_store;
        self.pending_store.len = 0;
        if (p.len == 8) {
            self.emitPackedStore(.store64, p.ptr, std.mem.readInt(u64, &p.bytes, .little), p.base_off);
            return;
        }
        var off: u32 = 0;
        if (p.len >= 4) {
            self.emitPackedStore(.store32, p.ptr, std.mem.readInt(u32, p.bytes[0..4], .little), p.base_off);
            off = 4;
        }
        while (off < p.len) : (off += 1) {
            self.emitPackedStore(.store8, p.ptr, p.bytes[off], p.base_off + off);
        }
    }

    pub fn store8(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        const p = self.resolve(ptr);
        const v = self.resolve(val);
        if (v >= self.insts.len or self.insts.items(.op)[v] != .const_u64) {
            self.flushPendingStores();
            _ = try self.emitBody(.{ .op = .store8, .ty = .void, .lhs = p, .rhs = v, .aux = offset });
            return;
        }
        const byte: u8 = @truncate(self.insts.items(.lhs)[v]);
        const pending = &self.pending_store;
        if (pending.len != 0 and (pending.ptr != p or offset != @as(u64, pending.base_off) + pending.len)) {
            self.flushPendingStores();
        }
        if (pending.len == 0) {
            // Seven bytes need at most four constant/store pairs. Raw phi
            // and body appends preserve this space until the run is flushed.
            try self.insts.ensureUnusedCapacity(self.allocator, 8);
            try self.blocks.items[self.current_block].body.ensureUnusedCapacity(self.allocator, 8);
            pending.ptr = p;
            pending.base_off = offset;
        }
        pending.bytes[pending.len] = byte;
        pending.len += 1;
        if (pending.len == 8) self.flushPendingStores();
    }

    pub fn store16(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        self.flushPendingStores();
        _ = try self.emitBody(.{
            .op = .store16,
            .ty = .void,
            .lhs = self.resolve(ptr),
            .rhs = self.resolve(val),
            .aux = offset,
        });
    }

    pub fn store32(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        self.flushPendingStores();
        _ = try self.emitBody(.{
            .op = .store32,
            .ty = .void,
            .lhs = self.resolve(ptr),
            .rhs = self.resolve(val),
            .aux = offset,
        });
    }

    pub fn store64(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        self.flushPendingStores();
        _ = try self.emitBody(.{
            .op = .store64,
            .ty = .void,
            .lhs = self.resolve(ptr),
            .rhs = self.resolve(val),
            .aux = offset,
        });
    }

    pub fn gep(self: *SsaBuilder, base: ValueId, idx: ValueId, scale: u32) !ValueId {
        const b = self.resolve(base);
        const i = self.resolve(idx);
        if (self.insts.items(.op)[i] == .const_u64 and
            self.insts.items(.lhs)[i] == 0 and
            self.insts.items(.rhs)[i] == 0)
        {
            return b;
        }
        return self.emitBody(.{
            .op = .gep,
            .ty = .ptr,
            .lhs = b,
            .rhs = i,
            .aux = scale,
        });
    }

    pub fn fnPtr(self: *SsaBuilder, callee_fn_id: FnId) !ValueId {
        return self.emitBody(.{ .op = .fn_ptr, .ty = .ptr, .aux = callee_fn_id });
    }

    pub fn globalAddr(self: *SsaBuilder, byte_offset: u32) !ValueId {
        return self.emitBody(.{ .op = .global_addr, .ty = .ptr, .lhs = byte_offset });
    }

    pub fn threadAddr(self: *SsaBuilder, number: u32) !ValueId {
        return self.emitBody(.{ .op = .thread_addr, .ty = .ptr, .lhs = number });
    }

    pub fn externAddr(self: *SsaBuilder, sym_id: u32) !ValueId {
        return self.emitBody(.{ .op = .extern_addr, .ty = .ptr, .lhs = sym_id });
    }

    pub fn invoke(self: *SsaBuilder, callee: ssa.Callee, sig: ssa.Signature, args: []const ValueId) !ValueId {
        const first: usize = @intFromBool(sig.result.isPair());
        if (sig.params.len + first != args.len) return error.CallArity;
        if (first != 0) {
            if (args[0] >= self.insts.len) return error.InvalidPairSlot;
            const slot = self.insts.get(args[0]);
            if (slot.op != .stack_alloc or slot.lhs < 16) return error.InvalidPairSlot;
        }
        if (args.len > MAX_PARAMS) return error.TooManyCallArgs;
        for (args[first..], sig.params) |arg, expected| {
            if (arg >= self.insts.len or expected == .void or self.insts.items(.ty)[self.resolve(arg)] != expected) {
                return error.CallArgumentType;
            }
        }
        const kind: IrType = switch (sig.convention) {
            .system => if (sig.variadic) .variadic_ptr else .ptr,
            .sysv => .sysv_ptr,
            .win64 => .win64_ptr,
        };
        if (kind != .ptr) {
            const fnptr = switch (callee) {
                .direct => |id| try self.fnPtr(id),
                .indirect => |ptr| ptr,
            };
            if (fnptr >= self.insts.len) return error.InvalidCallee;
            const t = self.insts.items(.ty)[self.resolve(fnptr)];
            if (t != .ptr and t != .u64) return error.InvalidCallee;
            return self.callIndirect(try self.reinterpret(fnptr, kind), sig.result, args);
        }
        return switch (callee) {
            .direct => |id| self.call(id, sig.result, args),
            .indirect => |ptr| blk: {
                if (ptr >= self.insts.len) return error.InvalidCallee;
                const t = self.insts.items(.ty)[self.resolve(ptr)];
                if (t != .ptr and t != .u64) return error.InvalidCallee;
                break :blk self.callIndirect(ptr, sig.result, args);
            },
        };
    }

    pub fn callIndirect(self: *SsaBuilder, callee_ptr: ValueId, ret_type: IrType, args: []const ValueId) !ValueId {
        return self.emitCall(.call_indirect, self.resolve(callee_ptr), ret_type, args);
    }

    pub fn call(self: *SsaBuilder, callee: FnId, ret_type: IrType, args: []const ValueId) !ValueId {
        return self.emitCall(.call, callee, ret_type, args);
    }

    fn emitCall(self: *SsaBuilder, comptime op: Op, callee: u32, ret_type: IrType, args: []const ValueId) !ValueId {
        self.flushPendingStores();
        assert(args.len <= (if (op == .syscall) 6 else MAX_PARAMS));
        const start: u32 = @intCast(self.call_args.items.len);
        try self.call_args.ensureUnusedCapacity(self.allocator, args.len);
        for (args) |a| self.call_args.appendAssumeCapacity(self.resolve(a));
        return self.emitBody(.{
            .op = op,
            .ty = ret_type,
            .lhs = start,
            .rhs = @intCast(args.len),
            .aux = callee,
        });
    }

    pub fn load128(self: *SsaBuilder, t: IrType, ptr: ValueId, offset: u32) !ValueId {
        if (!t.isVector() or t.byteWidth() != 16) return error.InvalidNeonOperands;
        self.flushPendingStores();
        return self.emitBody(.{ .op = .load128, .ty = t, .lhs = self.resolve(ptr), .rhs = offset });
    }

    pub fn peek128(self: *SsaBuilder, ptr: ValueId, offset: u32) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{ .op = .peek128, .ty = .u8x16, .lhs = self.resolve(ptr), .rhs = offset });
    }

    pub fn store128(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        self.flushPendingStores();
        const v = self.resolve(val);
        if (self.insts.items(.ty)[v].byteWidth() != 16 or !self.insts.items(.ty)[v].isVector()) {
            return error.InvalidNeonOperands;
        }
        _ = try self.emitBody(.{ .op = .store128, .ty = .void, .lhs = self.resolve(ptr), .rhs = v, .aux = offset });
    }

    /// A vector operation on values. `rhs` is NONE where the operation has one operand.
    pub fn v128(self: *SsaBuilder, op: VectorOp, lhs: ValueId, rhs: ValueId) !ValueId {
        if (!op.valued() or op.immediate() or (rhs != NONE) != (op.binary() or op.hasConstArg())) {
            return error.InvalidNeonOperands;
        }
        const a = self.resolve(lhs);
        const b = if (rhs == NONE) a else self.resolve(rhs);
        for ([2]ValueId{ a, b }, 0..) |v, i| {
            const t = self.insts.items(.ty)[v];
            if (!op.accepts(if (rhs == NONE) 0 else i, t)) return error.InvalidNeonOperands;
        }
        if (op == .vshuf_u32x4) {
            const imm = self.constantOf(b) orelse return error.InvalidNeonOperands;
            if (!op.validConstArg(imm)) return error.InvalidNeonOperands;
        }
        return self.emitBody(.{ .op = .v128, .ty = op.valueType(), .lhs = a, .rhs = b, .aux = op.encode() });
    }

    /// Fused multiply-add on 128-bit float vectors (`a * b + c`, single rounding, `.f32x4` or `.f64x2`).
    pub fn vfma(self: *SsaBuilder, t: IrType, lhs: ValueId, rhs: ValueId, acc: ValueId) !ValueId {
        if (t != .f32x4 and t != .f64x2) return error.InvalidNeonOperands;
        const a = self.resolve(lhs);
        const b = self.resolve(rhs);
        const c = self.resolve(acc);
        for ([3]ValueId{ a, b, c }) |v| {
            const vt = self.insts.items(.ty)[v];
            if (!vt.isVector() or vt.byteWidth() != 16) return error.InvalidNeonOperands;
        }
        return self.emitBody(.{ .op = .vfma, .ty = t, .lhs = a, .rhs = b, .aux = c });
    }

    /// One instruction of the processor. `t`: the type of the result, a vector or a word as the operands are.
    pub fn encoded(self: *SsaBuilder, x: ssa.Encoded, t: IrType, args: []const ValueId) !ValueId {
        if (!x.takes(args.len) or (t.isVector() and t.byteWidth() != 16)) return error.InvalidNeonOperands;
        for (args) |v| {
            const of = self.insts.items(.ty)[self.resolve(v)];
            if (if (t.isVector()) !of.isVector() or of.byteWidth() != 16 else !of.isInt()) {
                return error.InvalidNeonOperands;
            }
        }
        return self.emitCall(.encoded, x.encode(), t, args);
    }

    /// The same from the memory at each of `sources` to that at `dest`, which with `onto` is an operand too.
    pub fn encodedAt(self: *SsaBuilder, x: ssa.Encoded, sources: []const ValueId, dest: ValueId) !void {
        if (ssa.Encoded.X86.decode(x)) |x86| {
            if (x86.isWide256()) return error.InvalidNeonOperands;
        }
        const count = sources.len + @intFromBool(x.onto);
        if (sources.len == 0 or sources.len > ssa.Encoded.most or !x.takes(count)) return error.InvalidNeonOperands;
        var all: [ssa.Encoded.most + 2]ValueId = undefined;
        @memcpy(all[0..sources.len], sources);
        all[sources.len..][0..2].* = .{ try self.constU64(x.encode()), dest };
        _ = try self.emitCall(.vector, VectorOp.encoded(x.onto, count).encode(), .void, all[0 .. sources.len + 2]);
    }

    /// Every lane by the same constant.
    pub fn turned(self: *SsaBuilder, op: VectorOp, x: ValueId, by: VectorOp.Turn) !ValueId {
        const a = self.resolve(x);
        const t = self.insts.items(.ty)[a];
        if (!op.immediate() or op.binary() or !t.isVector() or t.byteWidth() != 16) return error.InvalidNeonOperands;
        return self.emitBody(.{ .op = .v128, .ty = op.valueType(), .lhs = a, .rhs = a, .aux = by.encode(op) });
    }

    /// The same from the memory at `x` to that at `dest`.
    pub fn turnedAt(self: *SsaBuilder, op: VectorOp, x: ValueId, by: VectorOp.Turn, dest: ValueId) !void {
        if (!op.immediate() or op.binary()) return error.InvalidNeonOperands;
        _ = try self.emitCall(.vector, by.encode(op), .void, &.{ x, dest });
    }

    /// The 16 bytes from byte `by` of x on, with y behind x.
    pub fn window(self: *SsaBuilder, x: ValueId, y: ValueId, by: u4) !ValueId {
        const sides = [2]ValueId{ self.resolve(x), self.resolve(y) };
        for (sides) |v| {
            if (!self.insts.items(.ty)[v].isVector() or self.insts.items(.ty)[v].byteWidth() != 16) {
                return error.InvalidNeonOperands;
            }
        }
        const at: VectorOp.Turn = .{ .width = 16, .by = by };
        return self.emitBody(.{
            .op = .v128,
            .ty = .u8x16,
            .lhs = sides[0],
            .rhs = sides[1],
            .aux = at.encode(.vwindow),
        });
    }

    /// The same from the memory at x and y to that at `dest`.
    pub fn windowAt(self: *SsaBuilder, x: ValueId, y: ValueId, by: u4, dest: ValueId) !void {
        const at: VectorOp.Turn = .{ .width = 16, .by = by };
        _ = try self.emitCall(.vector, at.encode(.vwindow), .void, &.{ x, y, dest });
    }

    pub fn neon(self: *SsaBuilder, op: Neon, a: ValueId, b: ValueId, dest: ValueId) !ValueId {
        return self.vector(op.vectorOp(), a, b, dest);
    }

    pub fn vector(self: *SsaBuilder, op: VectorOp, a: ValueId, b: ValueId, dest: ValueId) !ValueId {
        if (a == NONE or
            op.immediate() or
            (b != NONE) != (op.binary() or op.hasConstArg()) or
            (dest != NONE) != op.vectorResult())
        {
            return error.InvalidNeonOperands;
        }
        if (op == .vshuf_u32x4) {
            const imm = self.constantOf(b) orelse return error.InvalidNeonOperands;
            if (!op.validConstArg(imm)) return error.InvalidNeonOperands;
        }
        var args = [3]ValueId{ a, b, dest };
        if (b == NONE) args[1] = dest;
        const count = op.arity();
        const result = try self.emitCall(.vector, op.encode(), op.resultType(), args[0..count]);
        return if (dest == NONE) result else dest;
    }

    pub fn syscall(self: *SsaBuilder, sys_num: u32, args: []const ValueId) !ValueId {
        if (sys_num == SMULH or VectorOp.decode(sys_num) != null) return error.ReservedSyscall;
        return self.emitCall(.syscall, sys_num, .u64, args);
    }

    pub fn memchr(self: *SsaBuilder, ptr: ValueId, needle_byte: ValueId, len: ValueId) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{
            .op = .memchr,
            .ty = .u64,
            .lhs = self.resolve(ptr),
            .rhs = self.resolve(needle_byte),
            .aux = self.resolve(len),
        });
    }

    pub fn sfiLoad8(self: *SsaBuilder, idx: ValueId) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{ .op = .sfi_load8, .ty = .u64, .lhs = self.resolve(idx) });
    }

    pub fn sfiStore8(self: *SsaBuilder, idx: ValueId, val: ValueId) !void {
        self.flushPendingStores();
        _ = try self.emitBody(.{ .op = .sfi_store8, .ty = .void, .lhs = self.resolve(idx), .rhs = self.resolve(val) });
    }

    pub fn sfiLoad64(self: *SsaBuilder, idx: ValueId) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{ .op = .sfi_load64, .ty = .u64, .lhs = self.resolve(idx) });
    }

    pub fn sfiStore64(self: *SsaBuilder, idx: ValueId, val: ValueId) !void {
        self.flushPendingStores();
        _ = try self.emitBody(.{ .op = .sfi_store64, .ty = .void, .lhs = self.resolve(idx), .rhs = self.resolve(val) });
    }

    pub fn jump(self: *SsaBuilder, target: BlockId) !void {
        self.flushPendingStores();
        assert(!self.blocks.items[self.current_block].terminated);
        try self.addPred(target);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{ .op = .jump, .ty = .void, .aux = target });
    }

    pub fn branch(self: *SsaBuilder, cond: ValueId, true_blk: BlockId, false_blk: BlockId) !void {
        self.flushPendingStores();
        assert(!self.blocks.items[self.current_block].terminated);
        try self.addPred(true_blk);
        try self.addPred(false_blk);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{
            .op = .branch,
            .ty = .void,
            .lhs = self.resolve(cond),
            .rhs = true_blk,
            .aux = false_blk,
        });
    }

    /// Ends the block after the call that was just emitted. `pad` must be new, get no other
    /// predecessor and start with `caught`.
    pub fn unwind(self: *SsaBuilder, normal: BlockId, pad: BlockId) !void {
        const block = &self.blocks.items[self.current_block];
        assert(!block.terminated and self.pending_store.len == 0);
        const last = self.insts.items(.op)[block.body.items[block.body.items.len - 1]];
        assert(last == .call or last == .call_indirect);
        try self.addPred(normal);
        try self.addPred(pad);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{ .op = .unwind, .ty = .void, .rhs = pad, .aux = normal });
    }

    pub fn caught(self: *SsaBuilder, landing: Op.Landing) !ValueId {
        assert(self.blocks.items[self.current_block].body.items.len == 0);
        return self.emitBody(.{ .op = .caught, .ty = .ptr, .aux = @backingInt(landing) });
    }

    pub fn trap(self: *SsaBuilder) !void {
        self.flushPendingStores();
        assert(!self.blocks.items[self.current_block].terminated);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{ .op = .trap, .ty = .void });
    }

    /// Ends a block that the front end proved is never entered.
    pub fn never(self: *SsaBuilder) !void {
        self.flushPendingStores();
        assert(!self.blocks.items[self.current_block].terminated);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{ .op = .trap, .ty = .void, .aux = ssa.proved_away });
    }

    pub fn ret(self: *SsaBuilder, val: ?ValueId) !void {
        self.flushPendingStores();
        assert(!self.blocks.items[self.current_block].terminated);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{
            .op = .ret,
            .ty = .void,
            .lhs = if (val) |v| self.resolve(v) else NONE,
        });
    }

    /// `ret` of the call just emitted, as `become` asks: the function's frame is gone when the callee runs.
    pub fn tailRet(self: *SsaBuilder, val: ?ValueId) !void {
        self.flushPendingStores();
        assert(!self.blocks.items[self.current_block].terminated);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{
            .op = .ret,
            .ty = .void,
            .lhs = if (val) |v| self.resolve(v) else NONE,
            .rhs = ssa.TAIL,
        });
    }

    /// Finalizes the Braun SSA graph into a dense, contiguous, block-ordered `Function`.
    /// All trivial phis are stripped and all operand `ValueId`s are densely remapped in O(n).
    pub fn finish(self: *SsaBuilder) !Function {
        return self.finishLocated(null);
    }

    /// End a source operation before recording its instruction range. A
    /// delayed byte store must not acquire the next operation's location.
    pub fn boundary(self: *SsaBuilder) usize {
        self.flushPendingStores();
        return self.insts.len;
    }

    pub const Lines = struct {
        original: std.ArrayList(u32) = .empty,
        dense: std.ArrayList(u32) = .empty,

        pub fn mark(lines: *Lines, b: *SsaBuilder, start: usize, line: u32) !void {
            const end = b.boundary();
            assert(lines.original.items.len <= start);
            assert(start <= end);
            try lines.original.appendNTimes(b.allocator, 0, start - lines.original.items.len);
            try lines.original.appendNTimes(b.allocator, line, end - start);
        }

        pub fn deinit(lines: *Lines, a: Allocator) void {
            lines.original.deinit(a);
            lines.dense.deinit(a);
        }
    };

    pub fn finishLocated(self: *SsaBuilder, lines: ?*Lines) !Function {
        self.flushPendingStores();

        try @import("placement.zig").settle(self);
        graph.shorten(self);
        return graph.linearize(self, lines);
    }
};
