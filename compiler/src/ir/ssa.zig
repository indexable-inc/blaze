//! Flat-SoA `std.MultiArrayList(Inst)` Columnar SSA LIR & Braun Single-Pass SSA Builder.
//!
//! Every instruction occupies 14 bytes split across 5 contiguous SoA columns
//! (`op: u8`, `ty: u8`, `lhs: u32`, `rhs: u32`, `aux: u32`), keeping 10,000 SSA
//! instructions under 140 KB (L1d/L2-resident) with zero heap allocations per instruction.

const std = @import("std");
const Allocator = std.mem.Allocator;

pub const ValueId = u32;
pub const BlockId = u32;
pub const FnId = u32;
pub const VarId = u32;

pub const NONE: u32 = std.math.maxInt(u32);

pub const IrType = enum(u8) {
    void = 0,
    i1 = 1,
    u8 = 2,
    u32 = 3,
    u64 = 4,
    ptr = 5,

    pub fn isInt(self: IrType) bool {
        return switch (self) {
            .i1, .u8, .u32, .u64 => true,
            .void, .ptr => false,
        };
    }

    pub fn isIntOrPtr(self: IrType) bool {
        return self != .void;
    }
};

pub const Op = enum(u8) {
    // Constants, parameters, and rodata pointers
    const_u64 = 0,
    param = 1,
    str_ptr = 2,

    // Arithmetic & bitwise
    add = 3,
    sub = 4,
    mul = 5,
    udiv = 6,
    sdiv = 7,
    urem = 8,
    bit_and = 9,
    bit_or = 10,
    bit_xor = 11,
    shl = 12,
    lsr = 13,
    asr = 14,

    // Comparisons & conditional select
    cmp_eq = 15,
    cmp_ne = 16,
    cmp_lt = 17,
    cmp_le = 18,
    cmp_ult = 19,
    cmp_ule = 20,
    select = 21,

    // Stack & memory
    stack_alloc = 22,
    load8 = 23,
    load32 = 24,
    load64 = 25,
    store8 = 26,
    store32 = 27,
    store64 = 28,
    gep = 29,

    // Control flow & SSA
    block = 30,
    jump = 31,
    branch = 32,
    phi = 33,
    call = 34,
    ret = 35,

    // Systems intrinsics & SFI 4 GiB uxtw memory ops
    syscall = 36,
    memchr = 37,
    sfi_load8 = 38,
    sfi_store8 = 39,
    sfi_load64 = 40,
    sfi_store64 = 41,

    // Internal forwarding / dead slot used during construction & optimization
    copy = 42,
    nop = 43,

    umulh = 44,
    adds_c = 45,
    subs_b = 46,
    fn_ptr = 47,
    call_indirect = 48,
    global_addr = 49,

    // IEEE-754 f64 scalar ops (bit patterns carried in 64-bit GPRs)
    fadd = 50,
    fsub = 51,
    fmul = 52,
    fdiv = 53,
    fcmp_eq = 54,
    fcmp_ne = 55,
    fcmp_lt = 56,
    fcmp_le = 57,
    fneg = 58,
    fsqrt = 59,
    u64_to_f64 = 60,
    i64_to_f64 = 61,
    f64_to_u64 = 62,
    f64_to_i64 = 63,
    extern_addr = 64, // lhs indexes Module.extern_syms.

    pub fn isTerminator(self: Op) bool {
        return switch (self) {
            .jump, .branch, .ret => true,
            else => false,
        };
    }

    pub fn isSideEffecting(self: Op) bool {
        return switch (self) {
            .block,
            .jump,
            .branch,
            .ret,
            .store8,
            .store32,
            .store64,
            .call,
            .call_indirect,
            .syscall,
            .sfi_store8,
            .sfi_store64,
            => true,
            else => false,
        };
    }

    pub fn isPureValue(self: Op) bool {
        return switch (self) {
            .const_u64,
            .str_ptr,
            .fn_ptr,
            .global_addr,
            .extern_addr,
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
            .fneg,
            .fsqrt,
            .u64_to_f64,
            .i64_to_f64,
            .f64_to_u64,
            .f64_to_i64,
            .select,
            .gep,
            => true,
            else => false,
        };
    }

    pub fn isCommutative(self: Op) bool {
        return switch (self) {
            .add, .mul, .umulh, .adds_c, .bit_and, .bit_or, .bit_xor, .cmp_eq, .cmp_ne => true,
            else => false,
        };
    }

    pub fn isBinary(self: Op) bool {
        return switch (self) {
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
            => true,
            else => false,
        };
    }

    pub fn isCompare(self: Op) bool {
        return switch (self) {
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => true,
            else => false,
        };
    }

    pub fn producesValue(self: Op) bool {
        return switch (self) {
            .block,
            .jump,
            .branch,
            .ret,
            .store8,
            .store32,
            .store64,
            .sfi_store8,
            .sfi_store64,
            .nop,
            => false,
            else => true,
        };
    }
};

/// Flat columnar SSA instruction.
///
/// Operand conventions:
/// - `const_u64`: `lhs` = low 32 bits, `rhs` = high 32 bits (inline, zero pool indirection)
/// - `param`: `aux` = parameter index (`0..7`)
/// - `str_ptr`: `lhs` = rodata byte offset, `rhs` = byte length
/// - binary ops (`add`..`cmp_ule`): `lhs` = ValueId, `rhs` = ValueId
/// - `select`: `lhs` = cond ValueId, `rhs` = true ValueId, `aux` = false ValueId
/// - `stack_alloc`: `lhs` = byte size, `rhs` = alignment (default 8)
/// - `load8/32/64`: `lhs` = ptr ValueId, `rhs` = immediate byte offset
/// - `store8/32/64`: `lhs` = ptr ValueId, `rhs` = val ValueId, `aux` = immediate byte offset
/// - `gep`: `lhs` = base ptr ValueId, `rhs` = index ValueId, `aux` = element scale (1,2,4,8...)
/// - `block`: `aux` = BlockId
/// - `jump`: `aux` = target BlockId
/// - `branch`: `lhs` = cond ValueId, `rhs` = true BlockId, `aux` = false BlockId
/// - `phi`: `lhs` = start in `phi_incomings`, `rhs` = incoming count, `aux` = owning BlockId
/// - `fn_ptr`: `aux` = target FnId
/// - `call_indirect`: same argument slice as `call`, `aux` = callee pointer ValueId
/// - `call`: `lhs` = start in `call_args`, `rhs` = arg count (`0..8`), `aux` = callee FnId
/// - `ret`: `lhs` = return ValueId (or `NONE` for void)
/// - `syscall`: `lhs` = start in `call_args`, `rhs` = arg count (`0..6`), `aux` = Darwin syscall number
/// - `memchr`: `lhs` = ptr ValueId, `rhs` = needle byte ValueId, `aux` = length ValueId
/// - `sfi_load8/64`: `lhs` = 32-bit offset ValueId into 4 GiB `x26` slice
/// - `sfi_store8/64`: `lhs` = 32-bit offset ValueId, `rhs` = value ValueId
/// - `copy`: `lhs` = forwarded ValueId
pub const Inst = struct {
    op: Op,
    ty: IrType,
    lhs: u32 = NONE,
    rhs: u32 = NONE,
    aux: u32 = NONE,

    pub inline fn constVal(self: Inst) u64 {
        return (@as(u64, self.rhs) << 32) | @as(u64, self.lhs);
    }

    pub inline fn makeConst(ty: IrType, value: u64) Inst {
        return .{
            .op = .const_u64,
            .ty = ty,
            .lhs = @truncate(value),
            .rhs = @truncate(value >> 32),
            .aux = NONE,
        };
    }
};

pub const PhiIncoming = struct {
    block: BlockId,
    value: ValueId,
};

pub const BlockInfo = struct {
    inst_start: u32 = 0,
    inst_end: u32 = 0,
    preds_start: u32 = 0,
    preds_len: u32 = 0,
};

pub const Function = struct {
    name: []const u8,
    param_types: [8]IrType = @splat(.void),
    param_count: u8 = 0,
    ret_type: IrType = .u64,

    insts: std.MultiArrayList(Inst) = .{},
    blocks: std.ArrayListUnmanaged(BlockInfo) = .empty,
    block_preds: std.ArrayListUnmanaged(BlockId) = .empty,
    phi_incomings: std.ArrayListUnmanaged(PhiIncoming) = .empty,
    call_args: std.ArrayListUnmanaged(ValueId) = .empty,

    pub fn deinit(self: *Function, allocator: Allocator) void {
        self.insts.deinit(allocator);
        self.blocks.deinit(allocator);
        self.block_preds.deinit(allocator);
        self.phi_incomings.deinit(allocator);
        self.call_args.deinit(allocator);
    }

    pub fn instCount(self: *const Function) usize {
        return self.insts.len;
    }

    pub fn predsOf(self: *const Function, blk: BlockId) []const BlockId {
        const info = self.blocks.items[blk];
        return self.block_preds.items[info.preds_start .. info.preds_start + info.preds_len];
    }

    pub fn phiArgsOf(self: *const Function, inst_idx: usize) []const PhiIncoming {
        const lhss = self.insts.items(.lhs);
        const rhss = self.insts.items(.rhs);
        const start = lhss[inst_idx];
        const count = rhss[inst_idx];
        return self.phi_incomings.items[start .. start + count];
    }

    pub fn callArgsOf(self: *const Function, inst_idx: usize) []const ValueId {
        const lhss = self.insts.items(.lhs);
        const rhss = self.insts.items(.rhs);
        const start = lhss[inst_idx];
        const count = rhss[inst_idx];
        return self.call_args.items[start .. start + count];
    }

    pub inline fn constValueAt(self: *const Function, inst_idx: usize) u64 {
        const lhss = self.insts.items(.lhs);
        const rhss = self.insts.items(.rhs);
        return (@as(u64, rhss[inst_idx]) << 32) | @as(u64, lhss[inst_idx]);
    }
};

pub const VtableEntry = struct { rodata_offset: u32, callee: FnId };

pub const Module = struct {
    functions: std.ArrayListUnmanaged(Function) = .empty,
    vtable_entries: std.ArrayListUnmanaged(VtableEntry) = .empty,
    rodata: std.ArrayListUnmanaged(u8) = .empty,
    rodata_alignment: u32 = 1,
    extern_syms: std.ArrayListUnmanaged([]u8) = .empty,
    extern_sym_map: std.StringHashMapUnmanaged(u32) = .empty,

    pub fn deinit(self: *Module, allocator: Allocator) void {
        for (self.functions.items) |*f| {
            f.deinit(allocator);
        }
        self.functions.deinit(allocator);
        self.rodata.deinit(allocator);
        self.vtable_entries.deinit(allocator);
        self.extern_sym_map.deinit(allocator);
        for (self.extern_syms.items) |name| allocator.free(name);
        self.extern_syms.deinit(allocator);
    }

    pub fn internExternSym(self: *Module, allocator: Allocator, name: []const u8) !u32 {
        if (self.extern_sym_map.get(name)) |id| return id;
        const id: u32 = @intCast(self.extern_syms.items.len);
        try self.extern_syms.ensureUnusedCapacity(allocator, 1);
        const owned = try allocator.dupe(u8, name);
        errdefer allocator.free(owned);
        try self.extern_sym_map.put(allocator, owned, id);
        self.extern_syms.appendAssumeCapacity(owned);
        return id;
    }

    pub fn addRodata(self: *Module, allocator: Allocator, bytes: []const u8) !u32 {
        return self.addAlignedRodata(allocator, bytes, if (bytes.len >= 4) 8 else 1);
    }

    pub fn addAlignedRodata(self: *Module, allocator: Allocator, bytes: []const u8, alignment: u32) !u32 {
        self.rodata_alignment = @max(self.rodata_alignment, alignment);
        if (alignment > 1) {
            const aligned = std.mem.alignForward(usize, self.rodata.items.len, alignment);
            const old_len = self.rodata.items.len;
            if (aligned > old_len) {
                try self.rodata.resize(allocator, aligned);
                @memset(self.rodata.items[old_len..], 0);
            }
        }
        const offset: u32 = @intCast(self.rodata.items.len);
        try self.rodata.appendSlice(allocator, bytes);
        return offset;
    }

    pub fn addVtable(self: *Module, allocator: Allocator, callees: []const FnId) !u32 {
        const start = std.mem.alignForward(usize, self.rodata.items.len, 4);
        if (start > NONE or callees.len > (NONE - start) / 4) return error.RodataTooLarge;
        const end = start + callees.len * 4;
        try self.vtable_entries.ensureUnusedCapacity(allocator, callees.len);
        const old_len = self.rodata.items.len;
        try self.rodata.resize(allocator, end);
        @memset(self.rodata.items[old_len..], 0);
        for (callees, 0..) |callee, i| {
            self.vtable_entries.appendAssumeCapacity(.{
                .rodata_offset = @intCast(start + i * 4),
                .callee = callee,
            });
        }
        return @intCast(start);
    }

    pub fn addFunction(self: *Module, allocator: Allocator, func: Function) !FnId {
        const id: FnId = @intCast(self.functions.items.len);
        try self.functions.append(allocator, func);
        return id;
    }
};

/// Single-pass Braun et al. (2013) SSA builder backed by flat `MultiArrayList(Inst)`.
///
/// Supports arbitrary forward/backward control flow, unsealed loop headers, automatic
/// minimal phi insertion, and recursive trivial-phi elimination. Calling `finish()`
/// linearizes blocks into a dense, contiguous, block-ordered `Function`.
pub const SsaBuilder = struct {
    const VarKey = struct {
        block: BlockId,
        var_id: VarId,
    };

    const IncompletePhi = struct {
        var_id: VarId,
        phi: ValueId,
    };

    const BuilderBlock = struct {
        preds: std.ArrayListUnmanaged(BlockId) = .empty,
        phis: std.ArrayListUnmanaged(ValueId) = .empty,
        body: std.ArrayListUnmanaged(ValueId) = .empty,
        incomplete_phis: std.ArrayListUnmanaged(IncompletePhi) = .empty,
        sealed: bool = false,
        terminated: bool = false,

        fn deinit(self: *BuilderBlock, allocator: Allocator) void {
            self.preds.deinit(allocator);
            self.phis.deinit(allocator);
            self.body.deinit(allocator);
            self.incomplete_phis.deinit(allocator);
        }
    };

    const PhiNode = struct {
        block: BlockId,
        ty: IrType,
        incomings: std.ArrayListUnmanaged(PhiIncoming) = .empty,
        removed: bool = false,

        fn deinit(self: *PhiNode, allocator: Allocator) void {
            self.incomings.deinit(allocator);
        }
    };

    allocator: Allocator,
    name: []const u8,
    param_types: [8]IrType = @splat(.void),
    param_count: u8 = 0,
    ret_type: IrType = .u64,

    insts: std.MultiArrayList(Inst) = .{},
    call_args: std.ArrayListUnmanaged(ValueId) = .empty,
    blocks: std.ArrayListUnmanaged(BuilderBlock) = .empty,
    current_block: BlockId = 0,

    // Braun SSA state
    current_def: std.AutoHashMapUnmanaged(VarKey, ValueId) = .empty,
    var_types: std.AutoHashMapUnmanaged(VarId, IrType) = .empty,
    phi_nodes: std.AutoHashMapUnmanaged(ValueId, PhiNode) = .empty,
    redirect: std.ArrayListUnmanaged(ValueId) = .empty,

    pub fn init(allocator: Allocator, name: []const u8, params: []const IrType, ret_type: IrType) !SsaBuilder {
        std.debug.assert(params.len <= 8);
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

    pub fn deinit(self: *SsaBuilder) void {
        self.insts.deinit(self.allocator);
        self.call_args.deinit(self.allocator);
        for (self.blocks.items) |*blk| blk.deinit(self.allocator);
        self.blocks.deinit(self.allocator);
        self.current_def.deinit(self.allocator);
        self.var_types.deinit(self.allocator);
        var pit = self.phi_nodes.valueIterator();
        while (pit.next()) |pn| pn.deinit(self.allocator);
        self.phi_nodes.deinit(self.allocator);
        self.redirect.deinit(self.allocator);
    }

    pub fn createBlock(self: *SsaBuilder) !BlockId {
        const id: BlockId = @intCast(self.blocks.items.len);
        try self.blocks.append(self.allocator, .{});
        return id;
    }

    pub fn switchToBlock(self: *SsaBuilder, blk: BlockId) void {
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
            _ = try self.addPhiOperands(item.var_id, item.phi);
        }
    }

    fn resolve(self: *const SsaBuilder, val: ValueId) ValueId {
        if (val == NONE) return NONE;
        var cur = val;
        while (cur < self.redirect.items.len and self.redirect.items[cur] != NONE) {
            cur = self.redirect.items[cur];
        }
        return cur;
    }

    fn appendRawInst(self: *SsaBuilder, inst: Inst) !ValueId {
        const id: ValueId = @intCast(self.insts.len);
        try self.insts.append(self.allocator, inst);
        try self.redirect.append(self.allocator, NONE);
        return id;
    }

    fn emitBody(self: *SsaBuilder, inst: Inst) !ValueId {
        const id = try self.appendRawInst(inst);
        try self.blocks.items[self.current_block].body.append(self.allocator, id);
        return id;
    }

    fn addPred(self: *SsaBuilder, target: BlockId, pred: BlockId) !void {
        const preds = &self.blocks.items[target].preds;
        for (preds.items) |p| {
            if (p == pred) return;
        }
        try preds.append(self.allocator, pred);
    }

    // --- Braun SSA variable interface ---

    pub fn writeVar(self: *SsaBuilder, var_id: VarId, blk: BlockId, val: ValueId) !void {
        const resolved = self.resolve(val);
        try self.current_def.put(self.allocator, .{ .block = blk, .var_id = var_id }, resolved);
        const ty = self.insts.items(.ty)[resolved];
        try self.var_types.put(self.allocator, var_id, ty);
    }

    pub fn readVar(self: *SsaBuilder, var_id: VarId, blk: BlockId) Allocator.Error!ValueId {
        if (self.current_def.get(.{ .block = blk, .var_id = var_id })) |v| {
            const r = self.resolve(v);
            if (r != v) {
                try self.current_def.put(self.allocator, .{ .block = blk, .var_id = var_id }, r);
            }
            return r;
        }
        return self.readVarRecursive(var_id, blk);
    }

    fn readVarRecursive(self: *SsaBuilder, var_id: VarId, blk: BlockId) Allocator.Error!ValueId {
        const ty = self.var_types.get(var_id) orelse .u64;
        var val: ValueId = undefined;
        if (!self.blocks.items[blk].sealed) {
            val = try self.createPhiNode(blk, ty);
            try self.blocks.items[blk].incomplete_phis.append(self.allocator, .{ .var_id = var_id, .phi = val });
        } else if (self.blocks.items[blk].preds.items.len == 1) {
            val = try self.readVar(var_id, self.blocks.items[blk].preds.items[0]);
        } else {
            val = try self.createPhiNode(blk, ty);
            // Write phi before recursing to break cyclic dependencies in loops.
            try self.current_def.put(self.allocator, .{ .block = blk, .var_id = var_id }, val);
            val = try self.addPhiOperands(var_id, val);
        }
        try self.current_def.put(self.allocator, .{ .block = blk, .var_id = var_id }, self.resolve(val));
        return self.resolve(val);
    }

    fn createPhiNode(self: *SsaBuilder, blk: BlockId, ty: IrType) !ValueId {
        const id = try self.appendRawInst(.{
            .op = .phi,
            .ty = ty,
            .lhs = 0,
            .rhs = 0,
            .aux = blk,
        });
        try self.blocks.items[blk].phis.append(self.allocator, id);
        try self.phi_nodes.put(self.allocator, id, .{ .block = blk, .ty = ty });
        return id;
    }

    fn addPhiOperands(self: *SsaBuilder, var_id: VarId, phi: ValueId) Allocator.Error!ValueId {
        const blk = self.phi_nodes.get(phi).?.block;
        const pred_count = self.blocks.items[blk].preds.items.len;
        // Copy predecessor ids locally in case recursion grows blocks array.
        const preds_copy = try self.allocator.alloc(BlockId, pred_count);
        defer self.allocator.free(preds_copy);
        @memcpy(preds_copy, self.blocks.items[blk].preds.items);

        for (preds_copy) |pred| {
            const v = try self.readVar(var_id, pred);
            const node = self.phi_nodes.getPtr(phi).?;
            try node.incomings.append(self.allocator, .{ .block = pred, .value = v });
        }
        return self.tryRemoveTrivialPhi(phi);
    }

    fn tryRemoveTrivialPhi(self: *SsaBuilder, phi: ValueId) Allocator.Error!ValueId {
        const node = self.phi_nodes.getPtr(phi) orelse return self.resolve(phi);
        if (node.removed) return self.resolve(phi);

        var same: ValueId = NONE;
        for (node.incomings.items) |inc| {
            const v = self.resolve(inc.value);
            if (v == same or v == phi) continue;
            if (same != NONE) return phi; // Non-trivial: at least two distinct operands
            same = v;
        }
        if (same == NONE) {
            return phi;
        }

        // Trivial phi: redirect all references from `phi` to `same`.
        node.removed = true;
        self.redirect.items[phi] = same;
        self.insts.items(.op)[phi] = .copy;
        self.insts.items(.lhs)[phi] = same;

        // Collect other phis that referenced `phi` and recursively check them.
        var affected: std.ArrayListUnmanaged(ValueId) = .empty;
        defer affected.deinit(self.allocator);

        var it = self.phi_nodes.iterator();
        while (it.next()) |entry| {
            const other_id = entry.key_ptr.*;
            const other = entry.value_ptr;
            if (other.removed or other_id == phi) continue;
            var changed = false;
            for (other.incomings.items) |*inc| {
                if (self.resolve(inc.value) == phi or inc.value == phi) {
                    inc.value = same;
                    changed = true;
                }
            }
            if (changed) {
                try affected.append(self.allocator, other_id);
            }
        }

        for (affected.items) |other_phi| {
            _ = try self.tryRemoveTrivialPhi(other_phi);
        }

        return self.resolve(same);
    }

    // --- Instruction builders ---

    pub fn constU64(self: *SsaBuilder, val: u64) !ValueId {
        return self.emitBody(Inst.makeConst(.u64, val));
    }

    pub fn constTyped(self: *SsaBuilder, ty: IrType, val: u64) !ValueId {
        return self.emitBody(Inst.makeConst(ty, val));
    }

    pub fn param(self: *SsaBuilder, idx: u8) !ValueId {
        std.debug.assert(idx < self.param_count);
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
        return self.binop(.lsr, .u64, lhs, rhs);
    }

    pub fn asr(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.asr, .u64, lhs, rhs);
    }

    pub fn cmp(self: *SsaBuilder, op: Op, lhs: ValueId, rhs: ValueId) !ValueId {
        std.debug.assert(op.isCompare());
        return self.binop(op, .i1, lhs, rhs);
    }

    pub fn fadd(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.fadd, .u64, lhs, rhs);
    }

    pub fn fsub(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.fsub, .u64, lhs, rhs);
    }

    pub fn fmul(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.fmul, .u64, lhs, rhs);
    }

    pub fn fdiv(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.binop(.fdiv, .u64, lhs, rhs);
    }

    pub fn fneg(self: *SsaBuilder, lhs: ValueId) !ValueId {
        return self.emitBody(.{ .op = .fneg, .ty = .u64, .lhs = self.resolve(lhs) });
    }

    pub fn fsqrt(self: *SsaBuilder, lhs: ValueId) !ValueId {
        return self.emitBody(.{ .op = .fsqrt, .ty = .u64, .lhs = self.resolve(lhs) });
    }

    pub fn u64ToF64(self: *SsaBuilder, lhs: ValueId) !ValueId {
        return self.emitBody(.{ .op = .u64_to_f64, .ty = .u64, .lhs = self.resolve(lhs) });
    }

    pub fn i64ToF64(self: *SsaBuilder, lhs: ValueId) !ValueId {
        return self.emitBody(.{ .op = .i64_to_f64, .ty = .u64, .lhs = self.resolve(lhs) });
    }

    pub fn f64ToU64(self: *SsaBuilder, lhs: ValueId) !ValueId {
        return self.emitBody(.{ .op = .f64_to_u64, .ty = .u64, .lhs = self.resolve(lhs) });
    }

    pub fn f64ToI64(self: *SsaBuilder, lhs: ValueId) !ValueId {
        return self.emitBody(.{ .op = .f64_to_i64, .ty = .u64, .lhs = self.resolve(lhs) });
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

    pub fn stackAlloc(self: *SsaBuilder, size_bytes: u32, alignment: u32) !ValueId {
        return self.emitBody(.{
            .op = .stack_alloc,
            .ty = .ptr,
            .lhs = size_bytes,
            .rhs = if (alignment == 0) 8 else alignment,
        });
    }

    pub fn load8(self: *SsaBuilder, ptr: ValueId, offset: u32) !ValueId {
        return self.emitBody(.{ .op = .load8, .ty = .u64, .lhs = self.resolve(ptr), .rhs = offset });
    }

    pub fn load32(self: *SsaBuilder, ptr: ValueId, offset: u32) !ValueId {
        return self.emitBody(.{ .op = .load32, .ty = .u64, .lhs = self.resolve(ptr), .rhs = offset });
    }

    pub fn load64(self: *SsaBuilder, ptr: ValueId, offset: u32) !ValueId {
        return self.emitBody(.{ .op = .load64, .ty = .u64, .lhs = self.resolve(ptr), .rhs = offset });
    }

    pub fn store8(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        _ = try self.emitBody(.{ .op = .store8, .ty = .void, .lhs = self.resolve(ptr), .rhs = self.resolve(val), .aux = offset });
    }

    pub fn store32(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        _ = try self.emitBody(.{ .op = .store32, .ty = .void, .lhs = self.resolve(ptr), .rhs = self.resolve(val), .aux = offset });
    }

    pub fn store64(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        _ = try self.emitBody(.{ .op = .store64, .ty = .void, .lhs = self.resolve(ptr), .rhs = self.resolve(val), .aux = offset });
    }

    pub fn gep(self: *SsaBuilder, base: ValueId, idx: ValueId, scale: u32) !ValueId {
        return self.emitBody(.{
            .op = .gep,
            .ty = .ptr,
            .lhs = self.resolve(base),
            .rhs = self.resolve(idx),
            .aux = scale,
        });
    }

    pub fn fnPtr(self: *SsaBuilder, callee_fn_id: FnId) !ValueId {
        return self.emitBody(.{ .op = .fn_ptr, .ty = .ptr, .aux = callee_fn_id });
    }

    pub fn globalAddr(self: *SsaBuilder, byte_offset: u32) !ValueId {
        return self.emitBody(.{ .op = .global_addr, .ty = .ptr, .lhs = byte_offset });
    }

    pub fn externAddr(self: *SsaBuilder, sym_id: u32) !ValueId {
        return self.emitBody(.{ .op = .extern_addr, .ty = .ptr, .lhs = sym_id });
    }

    pub fn callIndirect(self: *SsaBuilder, callee_ptr: ValueId, ret_type: IrType, args: []const ValueId) !ValueId {
        return self.emitCall(.call_indirect, self.resolve(callee_ptr), ret_type, args);
    }

    pub fn call(self: *SsaBuilder, callee: FnId, ret_type: IrType, args: []const ValueId) !ValueId {
        return self.emitCall(.call, callee, ret_type, args);
    }

    fn emitCall(self: *SsaBuilder, op: Op, callee: u32, ret_type: IrType, args: []const ValueId) !ValueId {
        std.debug.assert(args.len <= 8);
        const start: u32 = @intCast(self.call_args.items.len);
        for (args) |a| {
            try self.call_args.append(self.allocator, self.resolve(a));
        }
        return self.emitBody(.{
            .op = op,
            .ty = ret_type,
            .lhs = start,
            .rhs = @intCast(args.len),
            .aux = callee,
        });
    }

    pub fn syscall(self: *SsaBuilder, sys_num: u32, args: []const ValueId) !ValueId {
        std.debug.assert(args.len <= 6);
        const start: u32 = @intCast(self.call_args.items.len);
        for (args) |a| {
            try self.call_args.append(self.allocator, self.resolve(a));
        }
        return self.emitBody(.{
            .op = .syscall,
            .ty = .u64,
            .lhs = start,
            .rhs = @intCast(args.len),
            .aux = sys_num,
        });
    }

    pub fn memchr(self: *SsaBuilder, ptr: ValueId, needle_byte: ValueId, len: ValueId) !ValueId {
        return self.emitBody(.{
            .op = .memchr,
            .ty = .u64,
            .lhs = self.resolve(ptr),
            .rhs = self.resolve(needle_byte),
            .aux = self.resolve(len),
        });
    }

    pub fn sfiLoad8(self: *SsaBuilder, idx: ValueId) !ValueId {
        return self.emitBody(.{ .op = .sfi_load8, .ty = .u64, .lhs = self.resolve(idx) });
    }

    pub fn sfiStore8(self: *SsaBuilder, idx: ValueId, val: ValueId) !void {
        _ = try self.emitBody(.{ .op = .sfi_store8, .ty = .void, .lhs = self.resolve(idx), .rhs = self.resolve(val) });
    }

    pub fn sfiLoad64(self: *SsaBuilder, idx: ValueId) !ValueId {
        return self.emitBody(.{ .op = .sfi_load64, .ty = .u64, .lhs = self.resolve(idx) });
    }

    pub fn sfiStore64(self: *SsaBuilder, idx: ValueId, val: ValueId) !void {
        _ = try self.emitBody(.{ .op = .sfi_store64, .ty = .void, .lhs = self.resolve(idx), .rhs = self.resolve(val) });
    }

    pub fn jump(self: *SsaBuilder, target: BlockId) !void {
        std.debug.assert(!self.blocks.items[self.current_block].terminated);
        try self.addPred(target, self.current_block);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{ .op = .jump, .ty = .void, .aux = target });
    }

    pub fn branch(self: *SsaBuilder, cond: ValueId, true_blk: BlockId, false_blk: BlockId) !void {
        std.debug.assert(!self.blocks.items[self.current_block].terminated);
        try self.addPred(true_blk, self.current_block);
        try self.addPred(false_blk, self.current_block);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{
            .op = .branch,
            .ty = .void,
            .lhs = self.resolve(cond),
            .rhs = true_blk,
            .aux = false_blk,
        });
    }

    pub fn ret(self: *SsaBuilder, val: ?ValueId) !void {
        std.debug.assert(!self.blocks.items[self.current_block].terminated);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{
            .op = .ret,
            .ty = .void,
            .lhs = if (val) |v| self.resolve(v) else NONE,
        });
    }

    /// Finalizes the Braun SSA graph into a dense, contiguous, block-ordered `Function`.
    /// All trivial phis are stripped and all operand `ValueId`s are densely remapped in O(n).
    pub fn finish(self: *SsaBuilder) !Function {
        // Seal any unsealed blocks cleanly before linearization.
        for (0..self.blocks.items.len) |b_idx| {
            if (!self.blocks.items[b_idx].sealed) {
                try self.sealBlock(@intCast(b_idx));
            }
        }

        const old_len = self.insts.len;
        const remap = try self.allocator.alloc(ValueId, old_len);
        defer self.allocator.free(remap);
        @memset(remap, NONE);

        var out: Function = .{
            .name = self.name,
            .param_types = self.param_types,
            .param_count = self.param_count,
            .ret_type = self.ret_type,
        };
        errdefer out.deinit(self.allocator);

        const total_est = old_len + self.blocks.items.len;
        try out.insts.ensureTotalCapacity(self.allocator, total_est);
        try out.blocks.ensureTotalCapacity(self.allocator, self.blocks.items.len);

        // Pass 1: Lay out blocks contiguously and compute old -> new ValueId mapping.
        for (self.blocks.items, 0..) |*blk, b_idx| {
            const preds_start: u32 = @intCast(out.block_preds.items.len);
            try out.block_preds.appendSlice(self.allocator, blk.preds.items);
            const inst_start: u32 = @intCast(out.insts.len);

            try out.insts.append(self.allocator, .{
                .op = .block,
                .ty = .void,
                .aux = @intCast(b_idx),
            });

            for (blk.phis.items) |phi_id| {
                const node = self.phi_nodes.get(phi_id).?;
                if (node.removed) continue;
                const new_id: ValueId = @intCast(out.insts.len);
                remap[phi_id] = new_id;
                try out.insts.append(self.allocator, .{
                    .op = .phi,
                    .ty = node.ty,
                    .lhs = 0,
                    .rhs = 0,
                    .aux = @intCast(b_idx),
                });
            }

            for (blk.body.items) |old_id| {
                const inst = self.insts.get(old_id);
                if (inst.op == .nop or inst.op == .copy) continue;
                const new_id: ValueId = @intCast(out.insts.len);
                remap[old_id] = new_id;
                try out.insts.append(self.allocator, inst);
            }

            const inst_end: u32 = @intCast(out.insts.len);
            out.blocks.appendAssumeCapacity(.{
                .inst_start = inst_start,
                .inst_end = inst_end,
                .preds_start = preds_start,
                .preds_len = @intCast(blk.preds.items.len),
            });
        }

        // Pass 2: Remap all operands & materialize phi_incomings / call_args cleanly.
        const ops = out.insts.items(.op);
        const lhss = out.insts.items(.lhs);
        const rhss = out.insts.items(.rhs);
        const auxs = out.insts.items(.aux);

        const mapVal = struct {
            inline fn f(builder: *const SsaBuilder, map: []const ValueId, v: ValueId) ValueId {
                if (v == NONE) return NONE;
                const r = builder.resolve(v);
                return map[r];
            }
        }.f;

        // First populate phi incomings from builder phi_nodes.
        for (self.blocks.items) |*blk| {
            for (blk.phis.items) |old_phi_id| {
                const node = self.phi_nodes.get(old_phi_id).?;
                if (node.removed) continue;
                const new_phi_id = remap[old_phi_id];
                const start: u32 = @intCast(out.phi_incomings.items.len);
                for (node.incomings.items) |inc| {
                    try out.phi_incomings.append(self.allocator, .{
                        .block = inc.block,
                        .value = mapVal(self, remap, inc.value),
                    });
                }
                lhss[new_phi_id] = start;
                rhss[new_phi_id] = @intCast(node.incomings.items.len);
            }
        }

        // Remap operands of every non-phi instruction.
        for (0..out.insts.len) |i| {
            switch (ops[i]) {
                .const_u64, .param, .str_ptr, .fn_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .phi, .nop => {},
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
                .sfi_store8,
                .sfi_store64,
                => {
                    lhss[i] = mapVal(self, remap, lhss[i]);
                    rhss[i] = mapVal(self, remap, rhss[i]);
                },
                .select, .memchr => {
                    lhss[i] = mapVal(self, remap, lhss[i]);
                    rhss[i] = mapVal(self, remap, rhss[i]);
                    auxs[i] = mapVal(self, remap, auxs[i]);
                },
                .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
                    lhss[i] = mapVal(self, remap, lhss[i]);
                },
                .store8, .store32, .store64, .gep => {
                    lhss[i] = mapVal(self, remap, lhss[i]);
                    rhss[i] = mapVal(self, remap, rhss[i]);
                },
                .call, .call_indirect, .syscall => {
                    if (ops[i] == .call_indirect) auxs[i] = mapVal(self, remap, auxs[i]);
                    const old_start = lhss[i];
                    const argc = rhss[i];
                    const new_start: u32 = @intCast(out.call_args.items.len);
                    for (self.call_args.items[old_start .. old_start + argc]) |a| {
                        try out.call_args.append(self.allocator, mapVal(self, remap, a));
                    }
                    lhss[i] = new_start;
                },
            }
        }

        return out;
    }
};
