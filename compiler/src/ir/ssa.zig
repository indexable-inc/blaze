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

/// Share the effectful variadic instruction layout for operand remapping,
/// liveness and memory barriers. Reserve a class outside Darwin syscalls.
pub const Neon = enum(u8) {
    load,
    splat,
    eq,
    and_,
    or_,
    xor,
    max,
    min,
    shrn,
    tbl,
    sum,
    pmax,
    rev16,
    pub const decode = VectorOp.decode;
    pub fn binary(self: Neon) bool {
        return self.vectorOp().binary();
    }
    pub fn vectorResult(self: Neon) bool {
        return self.vectorOp().vectorResult();
    }
    fn vectorOp(self: Neon) VectorOp {
        return switch (self) {
            inline else => |op| @field(VectorOp, @tagName(op)),
        };
    }
};

/// Internal operations share the existing variadic operand table. Keep
/// source-level intrinsic overload resolution limited to the Neon subset.
pub const SMULH = 0x534d0000;
pub const VectorOp = enum(u8) {
    load,
    splat,
    eq,
    and_,
    or_,
    xor,
    max,
    min,
    shrn,
    tbl,
    sum,
    pmax,
    rev16,
    vload128,
    vstore128,
    vsplat64,
    vsplat32,
    vadd_u64x2,
    vmul_u64x2,
    vadd_f64x2,
    vmla_f64x2,
    vadd_u32x4,
    vmla_u32x4,
    vsum_u64x2,
    vand128,
    vxor128,
    viota64,
    const base: u32 = 0x4e450000;
    pub fn decode(aux: u32) ?VectorOp {
        if (aux < base or aux >= base + @typeInfo(VectorOp).@"enum".field_names.len) return null;
        return @fromBackingInt(@intCast(aux - base));
    }
    pub fn arity(self: VectorOp) u32 {
        return 1 + @as(u32, @intFromBool(self.binary() or self == .shrn)) + @as(u32, @intFromBool(self.vectorResult()));
    }
    pub fn resultType(self: VectorOp) IrType {
        return if (self.vectorResult() or self == .vstore128) .void else .u64;
    }
    pub fn binary(self: VectorOp) bool {
        return switch (self) {
            .eq, .and_, .or_, .xor, .tbl, .pmax, .vstore128, .vadd_u64x2, .vmul_u64x2, .vadd_f64x2, .vmla_f64x2, .vadd_u32x4, .vmla_u32x4, .vand128, .vxor128 => true,
            .load, .splat, .max, .min, .shrn, .sum, .rev16, .vload128, .vsplat64, .vsplat32, .vsum_u64x2, .viota64 => false,
        };
    }
    pub fn vectorResult(self: VectorOp) bool {
        return switch (self) {
            .max, .min, .shrn, .sum, .vstore128, .vsum_u64x2 => false,
            .load, .splat, .eq, .and_, .or_, .xor, .tbl, .pmax, .rev16, .vload128, .vsplat64, .vsplat32, .vadd_u64x2, .vmul_u64x2, .vadd_f64x2, .vmla_f64x2, .vadd_u32x4, .vmla_u32x4, .vand128, .vxor128, .viota64 => true,
        };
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

    atomic_load = 65,
    atomic_store = 66,
    atomic_rmw_add = 67,
    atomic_rmw_sub = 68,
    atomic_rmw_xchg = 69,
    atomic_rmw_and = 70,
    atomic_rmw_or = 71,
    atomic_rmw_xor = 72,
    atomic_cas = 73,
    atomic_fence = 74,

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
            .atomic_load,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            .atomic_cas,
            .atomic_fence,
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
            .atomic_store,
            .atomic_fence,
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
/// - `syscall`: `lhs` = start in `call_args`, `rhs` = arg count (`0..6`), `aux` = Darwin syscall number or reserved SMULH / VectorOp code
/// - Pointer atomics use lhs for the address, rhs for the input (CAS expected),
///   aux for CAS desired and ty for the access width. RMW and CAS return the old value.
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

pub fn isColdFunctionName(name: []const u8) bool {
    for ([_][]const u8{
        "panic",        "abort",               "unreachable",     "unwrap_failed",     "expect_failed",
        "bounds_check", "index_out_of_bounds", "slice_end_index", "slice_start_index",
    }) |needle| {
        if (std.mem.find(u8, name, needle) != null) return true;
    }
    return false;
}

pub const MAX_PARAMS: usize = 32;

pub const Function = struct {
    // Bit i certifies that pointer parameter i is exclusive for the call.
    param_noalias_mask: u32 = 0,
    name: []const u8,
    param_types: [MAX_PARAMS]IrType = @splat(.void),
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

    pub fn isColdBlock(self: *const Function, blk_id: BlockId, module_opt: ?*const Module) bool {
        const blk = self.blocks.items[blk_id];
        const ops = self.insts.items(.op);
        const auxs = self.insts.items(.aux);
        for (blk.inst_start..blk.inst_end) |i| {
            if (ops[i] == .syscall and auxs[i] == 1) return true;
            if (ops[i] == .call) {
                const module = module_opt orelse continue;
                const funcs = module.functions.items;
                if (auxs[i] < funcs.len and isColdFunctionName(funcs[auxs[i]].name)) return true;
            }
        }
        return false;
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

    const DefContext = struct {
        pub fn hash(_: DefContext, k: VarKey) u64 {
            return (@as(u64, k.block) *% 0x9e3779b97f4a7c15) ^ (@as(u64, k.var_id) *% 0xd6e8feb86659fd93);
        }
        pub fn eql(_: DefContext, a: VarKey, b: VarKey) bool {
            return a.block == b.block and a.var_id == b.var_id;
        }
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

    // During construction rhs indexes this table even after forwarding.
    const PhiNode = struct {
        start: u32 = 0,
        count: u32 = 0,
        first_user: u32 = NONE,

        fn inputs(node: PhiNode, builder: *const SsaBuilder) []const PhiIncoming {
            return builder.inputs.items[node.start..][0..node.count];
        }
    };
    const PhiUse = struct { user: ValueId, next: u32 };

    const PendingStore8 = struct { ptr: ValueId = NONE, base_off: u32 = 0, len: u8 = 0, bytes: [8]u8 = undefined };
    allocator: Allocator,
    name: []const u8,
    param_types: [MAX_PARAMS]IrType = @splat(.void),
    param_count: u8 = 0,
    ret_type: IrType = .u64,

    insts: std.MultiArrayList(Inst) = .{},
    call_args: std.ArrayListUnmanaged(ValueId) = .empty,
    blocks: std.ArrayListUnmanaged(BuilderBlock) = .empty,
    current_block: BlockId = 0,

    pending_store: PendingStore8 = .{},

    // Braun SSA state
    current_def: std.HashMapUnmanaged(VarKey, ValueId, DefContext, 80) = .empty,
    var_types: std.AutoHashMapUnmanaged(VarId, IrType) = .empty,
    phi_nodes: std.ArrayListUnmanaged(PhiNode) = .empty,
    inputs: std.ArrayListUnmanaged(PhiIncoming) = .empty,
    uses: std.ArrayListUnmanaged(PhiUse) = .empty,
    redirect: std.ArrayListUnmanaged(ValueId) = .empty,
    has_redirects: bool = false,

    pub fn init(allocator: Allocator, name: []const u8, params: []const IrType, ret_type: IrType) !SsaBuilder {
        std.debug.assert(params.len <= MAX_PARAMS);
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
            _ = try self.addPhiOperands(item.var_id, item.phi);
        }
    }

    fn resolve(self: *const SsaBuilder, val: ValueId) ValueId {
        if (!self.has_redirects or val == NONE) return val;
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
        if (self.pending_store.len != 0) try self.blocks.items[self.current_block].body.ensureUnusedCapacity(self.allocator, 9);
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
        if (self.current_def.getPtr(.{ .block = blk, .var_id = var_id })) |v| {
            if (self.has_redirects) v.* = self.resolve(v.*);
            return v.*;
        }
        return self.readVarRecursive(var_id, blk);
    }

    fn readVarRecursive(self: *SsaBuilder, var_id: VarId, blk: BlockId) Allocator.Error!ValueId {
        const block = &self.blocks.items[blk];
        if (block.sealed and block.preds.items.len == 1) {
            const v = try self.readVar(var_id, block.preds.items[0]);
            try self.current_def.put(self.allocator, .{ .block = blk, .var_id = var_id }, v);
            return v;
        }
        const ty = self.var_types.get(var_id) orelse .u64;
        var val: ValueId = undefined;
        if (!self.blocks.items[blk].sealed) {
            val = try self.createPhiNode(blk, ty);
            try self.blocks.items[blk].incomplete_phis.append(self.allocator, .{ .var_id = var_id, .phi = val });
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
            .rhs = @intCast(self.phi_nodes.items.len),
            .aux = blk,
        });
        try self.blocks.items[blk].phis.append(self.allocator, id);
        try self.phi_nodes.append(self.allocator, .{});
        return id;
    }

    fn phiNode(self: *const SsaBuilder, phi: ValueId) *PhiNode {
        return &self.phi_nodes.items[self.insts.items(.rhs)[phi]];
    }

    fn addPhiOperands(self: *SsaBuilder, var_id: VarId, phi: ValueId) Allocator.Error!ValueId {
        // Recursive reads grow both flat pools but never change CFG edges.
        const preds = self.blocks.items[self.insts.items(.aux)[phi]].preds.items;
        const start = self.inputs.items.len;
        try self.inputs.resize(self.allocator, start + preds.len);
        for (preds, start..) |pred, i| {
            const v = try self.readVar(var_id, pred);
            self.inputs.items[i] = .{ .block = pred, .value = v };
        }
        // Publish uses only after all inputs are known, so recursive
        // elimination cannot collapse a partially filled phi.
        const node = self.phiNode(phi);
        node.start = @intCast(start);
        node.count = @intCast(preds.len);
        for (node.inputs(self)) |inc| {
            const v = self.resolve(inc.value);
            if (v == phi or self.insts.items(.op)[v] != .phi) continue;
            const source = self.phiNode(v);
            try self.uses.append(self.allocator, .{ .user = phi, .next = source.first_user });
            source.first_user = @intCast(self.uses.items.len - 1);
        }
        return self.tryRemoveTrivialPhi(phi);
    }

    fn tryRemoveTrivialPhi(self: *SsaBuilder, phi: ValueId) Allocator.Error!ValueId {
        if (self.insts.items(.op)[phi] != .phi) return self.resolve(phi);
        const node = self.phiNode(phi);
        var same: ValueId = NONE;
        for (node.inputs(self)) |inc| {
            const v = self.resolve(inc.value);
            if (v == same or v == phi) continue;
            if (same != NONE) return phi; // Non-trivial: at least two distinct operands
            same = v;
        }
        if (same == NONE) {
            return phi;
        }

        // Trivial phi: redirect all references from `phi` to `same`.
        const old_len = self.redirect.items.len;
        if (old_len < self.insts.len) {
            try self.redirect.resize(self.allocator, self.insts.len);
            @memset(self.redirect.items[old_len..], NONE);
        }
        self.has_redirects = true;
        self.redirect.items[phi] = same;
        self.insts.items(.op)[phi] = .copy;
        self.insts.items(.lhs)[phi] = same;

        // Recheck direct users and transfer surviving edges to the new root.
        var edge = node.first_user;
        while (edge != NONE) {
            const use = &self.uses.items[edge];
            const next = use.next;
            const user = use.user;
            _ = try self.tryRemoveTrivialPhi(user);
            const target = self.resolve(same);
            if (target != user and self.insts.items(.op)[user] == .phi and self.insts.items(.op)[target] == .phi) {
                const source = self.phiNode(target);
                use.next = source.first_user;
                source.first_user = edge;
            }
            edge = next;
        }
        return self.resolve(same);
    }

    // --- Instruction builders ---

    pub fn constU64(self: *SsaBuilder, val: u64) !ValueId {
        return self.constTyped(.u64, val);
    }

    pub fn constTyped(self: *SsaBuilder, ty: IrType, val: u64) !ValueId {
        return self.constant(ty, val, false);
    }
    fn constant(self: *SsaBuilder, ty: IrType, val: u64, comptime reserved: bool) (if (reserved) ValueId else Allocator.Error!ValueId) {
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
        self.flushPendingStores();
        _ = try self.emitBody(.{
            .op = .atomic_fence,
            .ty = .void,
        });
    }

    pub fn load8(self: *SsaBuilder, ptr: ValueId, offset: u32) !ValueId {
        self.flushPendingStores();
        return self.emitBody(.{ .op = .load8, .ty = .u64, .lhs = self.resolve(ptr), .rhs = offset });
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
        if (pending.len != 0 and (pending.ptr != p or offset != @as(u64, pending.base_off) + pending.len)) self.flushPendingStores();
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

    pub fn store32(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        self.flushPendingStores();
        _ = try self.emitBody(.{ .op = .store32, .ty = .void, .lhs = self.resolve(ptr), .rhs = self.resolve(val), .aux = offset });
    }

    pub fn store64(self: *SsaBuilder, ptr: ValueId, val: ValueId, offset: u32) !void {
        self.flushPendingStores();
        _ = try self.emitBody(.{ .op = .store64, .ty = .void, .lhs = self.resolve(ptr), .rhs = self.resolve(val), .aux = offset });
    }

    pub fn gep(self: *SsaBuilder, base: ValueId, idx: ValueId, scale: u32) !ValueId {
        const b = self.resolve(base);
        const i = self.resolve(idx);
        if (self.insts.items(.op)[i] == .const_u64 and self.insts.items(.lhs)[i] == 0 and self.insts.items(.rhs)[i] == 0) {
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
        self.flushPendingStores();
        std.debug.assert(args.len <= MAX_PARAMS);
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

    pub fn smulh(self: *SsaBuilder, lhs: ValueId, rhs: ValueId) !ValueId {
        return self.systemOp(SMULH, &.{ lhs, rhs }, .u64);
    }
    pub fn neon(self: *SsaBuilder, op: Neon, a: ValueId, b: ValueId, dest: ValueId) !ValueId {
        return self.vector(op.vectorOp(), a, b, dest);
    }
    pub fn vector(self: *SsaBuilder, op: VectorOp, a: ValueId, b: ValueId, dest: ValueId) !ValueId {
        if (a == NONE or (b != NONE) != (op.binary() or op == .shrn) or (dest != NONE) != op.vectorResult()) return error.InvalidNeonOperands;
        var args = [3]ValueId{ a, b, dest };
        if (b == NONE) args[1] = dest;
        const count = op.arity();
        const result = try self.systemOp(VectorOp.base + @as(u32, @backingInt(op)), args[0..count], op.resultType());
        return if (dest == NONE) result else dest;
    }

    pub fn syscall(self: *SsaBuilder, sys_num: u32, args: []const ValueId) !ValueId {
        if (sys_num == SMULH or VectorOp.decode(sys_num) != null) return error.ReservedSyscall;
        return self.systemOp(sys_num, args, .u64);
    }

    fn systemOp(self: *SsaBuilder, sys_num: u32, args: []const ValueId, ty: IrType) !ValueId {
        self.flushPendingStores();
        std.debug.assert(args.len <= 6);
        const start: u32 = @intCast(self.call_args.items.len);
        for (args) |a| {
            try self.call_args.append(self.allocator, self.resolve(a));
        }
        return self.emitBody(.{
            .op = .syscall,
            .ty = ty,
            .lhs = start,
            .rhs = @intCast(args.len),
            .aux = sys_num,
        });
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
        std.debug.assert(!self.blocks.items[self.current_block].terminated);
        try self.addPred(target, self.current_block);
        self.blocks.items[self.current_block].terminated = true;
        _ = try self.emitBody(.{ .op = .jump, .ty = .void, .aux = target });
    }

    pub fn branch(self: *SsaBuilder, cond: ValueId, true_blk: BlockId, false_blk: BlockId) !void {
        self.flushPendingStores();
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
        self.flushPendingStores();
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
        self.flushPendingStores();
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

        const old_ops = self.insts.items(.op);
        const old_tys = self.insts.items(.ty);
        const old_lhss = self.insts.items(.lhs);
        const old_rhss = self.insts.items(.rhs);
        const old_auxs = self.insts.items(.aux);

        // For large functions (e.g. static table builders), coalesced constant stores and
        // folded shifts leave millions of unreferenced const_u64 slots. Strip dead const_u64s
        // here (after all lowering fixups have run) so out.insts and opt never allocate for them.
        const strip_dead_consts = old_len > 2048;
        var kept_est: usize = self.blocks.items.len + old_len;
        const used_const: ?[]bool = if (strip_dead_consts) blk: {
            const used = try self.allocator.alloc(bool, old_len);
            @memset(used, false);
            var dead_consts: usize = 0;
            const mark = struct {
                inline fn f(builder: *const SsaBuilder, u: []bool, v: ValueId) void {
                    if (v == NONE) return;
                    const r = if (builder.has_redirects) builder.resolve(v) else v;
                    if (r < u.len) u[r] = true;
                }
            }.f;
            for (self.blocks.items) |*b| {
                for (b.phis.items) |phi_id| {
                    if (old_ops[phi_id] != .phi) continue;
                    const node = self.phiNode(phi_id);
                    for (node.inputs(self)) |inc| mark(self, used, inc.value);
                }
                for (b.body.items) |old_id| {
                    switch (old_ops[old_id]) {
                        .const_u64 => dead_consts += 1,
                        .param, .str_ptr, .fn_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .phi, .atomic_fence, .nop, .copy => {},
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
                        .sfi_store8,
                        .sfi_store64,
                        .store8,
                        .store32,
                        .store64,
                        .gep,
                        => {
                            mark(self, used, old_lhss[old_id]);
                            mark(self, used, old_rhss[old_id]);
                        },
                        .select, .memchr, .atomic_cas => {
                            mark(self, used, old_lhss[old_id]);
                            mark(self, used, old_rhss[old_id]);
                            mark(self, used, old_auxs[old_id]);
                        },
                        .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret => {
                            mark(self, used, old_lhss[old_id]);
                        },
                        .call, .call_indirect, .syscall => {
                            if (old_ops[old_id] == .call_indirect) mark(self, used, old_auxs[old_id]);
                            const start = old_lhss[old_id];
                            const argc = old_rhss[old_id];
                            for (self.call_args.items[start .. start + argc]) |a| mark(self, used, a);
                        },
                    }
                }
            }
            var live_consts: usize = 0;
            for (old_ops, used) |op, u| {
                if (op == .const_u64 and u) live_consts += 1;
            }
            kept_est -= (dead_consts -| live_consts);
            break :blk used;
        } else null;
        defer if (used_const) |u| self.allocator.free(u);

        try out.insts.ensureTotalCapacity(self.allocator, kept_est);
        try out.blocks.ensureTotalCapacity(self.allocator, self.blocks.items.len);

        var pred_count: usize = 0;
        for (self.blocks.items) |*blk| pred_count += blk.preds.items.len;
        try out.block_preds.ensureTotalCapacity(self.allocator, pred_count);
        try out.call_args.ensureTotalCapacity(self.allocator, self.call_args.items.len);

        var incoming_count: usize = 0;

        // Pass 1: Lay out blocks contiguously and compute old -> new ValueId mapping.
        for (self.blocks.items, 0..) |*blk, b_idx| {
            const preds_start: u32 = @intCast(out.block_preds.items.len);
            out.block_preds.appendSliceAssumeCapacity(blk.preds.items);
            const inst_start: u32 = @intCast(out.insts.len);

            out.insts.appendAssumeCapacity(.{
                .op = .block,
                .ty = .void,
                .aux = @intCast(b_idx),
            });

            for (blk.phis.items) |phi_id| {
                if (old_ops[phi_id] != .phi) continue;
                const node = self.phiNode(phi_id);
                const new_id: ValueId = @intCast(out.insts.len);
                incoming_count += node.inputs(self).len;
                remap[phi_id] = new_id;
                out.insts.appendAssumeCapacity(.{
                    .op = .phi,
                    .ty = old_tys[phi_id],
                    .lhs = 0,
                    .rhs = 0,
                    .aux = @intCast(b_idx),
                });
            }

            for (blk.body.items) |old_id| {
                const op = old_ops[old_id];
                if (op == .nop or op == .copy) continue;
                if (used_const) |used| if (op == .const_u64 and !used[old_id]) continue;
                const new_id: ValueId = @intCast(out.insts.len);
                remap[old_id] = new_id;
                out.insts.appendAssumeCapacity(.{
                    .op = op,
                    .ty = old_tys[old_id],
                    .lhs = old_lhss[old_id],
                    .rhs = old_rhss[old_id],
                    .aux = old_auxs[old_id],
                });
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

        // Resolve redirects once per forwarded definition, not per operand.
        for (self.redirect.items, 0..) |to, i| {
            if (to != NONE) remap[i] = remap[self.resolve(to)];
        }
        const mapVal = struct {
            inline fn f(map: []const ValueId, v: ValueId) ValueId {
                return if (v == NONE) NONE else map[v];
            }
        }.f;

        // First populate phi incomings from builder phi_nodes.
        try out.phi_incomings.ensureTotalCapacity(self.allocator, incoming_count);
        for (self.blocks.items) |*blk| {
            for (blk.phis.items) |old_phi_id| {
                if (old_ops[old_phi_id] != .phi) continue;
                const node = self.phiNode(old_phi_id);
                const new_phi_id = remap[old_phi_id];
                const start: u32 = @intCast(out.phi_incomings.items.len);
                for (node.inputs(self)) |inc| {
                    out.phi_incomings.appendAssumeCapacity(.{
                        .block = inc.block,
                        .value = mapVal(remap, inc.value),
                    });
                }
                lhss[new_phi_id] = start;
                rhss[new_phi_id] = @intCast(node.inputs(self).len);
            }
        }

        // Remap operands of every non-phi instruction.
        for (0..out.insts.len) |i| {
            switch (ops[i]) {
                .const_u64, .param, .str_ptr, .fn_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .phi, .atomic_fence, .nop => {},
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
                .sfi_store8,
                .sfi_store64,
                => {
                    lhss[i] = mapVal(remap, lhss[i]);
                    rhss[i] = mapVal(remap, rhss[i]);
                },
                .select, .memchr, .atomic_cas => {
                    lhss[i] = mapVal(remap, lhss[i]);
                    rhss[i] = mapVal(remap, rhss[i]);
                    auxs[i] = mapVal(remap, auxs[i]);
                },
                .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
                    lhss[i] = mapVal(remap, lhss[i]);
                },
                .store8, .store32, .store64, .gep => {
                    lhss[i] = mapVal(remap, lhss[i]);
                    rhss[i] = mapVal(remap, rhss[i]);
                },
                .call, .call_indirect, .syscall => {
                    if (ops[i] == .call_indirect) auxs[i] = mapVal(remap, auxs[i]);
                    const old_start = lhss[i];
                    const argc = rhss[i];
                    const new_start: u32 = @intCast(out.call_args.items.len);
                    for (self.call_args.items[old_start .. old_start + argc]) |a| {
                        out.call_args.appendAssumeCapacity(mapVal(remap, a));
                    }
                    lhss[i] = new_start;
                },
            }
        }

        return out;
    }
};
