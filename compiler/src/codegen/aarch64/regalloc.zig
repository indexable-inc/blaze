const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const types = @import("types.zig");
const enc = @import("enc.zig");
const math = std.math;

const Arm = @import("../regalloc.zig").For(struct {
    pub const CodegenMode = types.CodegenMode;
    pub const CodegenError = types.CodegenError;
    pub const MAX_PARAMS = ssa.MAX_PARAMS;
    pub const LINK_REGISTER = true;
    pub const REMAT_CONSTANTS = true;
    /// Whether the back end saves registers around calls.
    pub const SAVES = true;
    pub const NATIVE_CALLER_REGS = CALLER_REGS ++ ARG_REGS;
    pub const savedVector = @import("vector_registers.zig").saved;
    pub const MAX_FRAME = math.maxInt(u24);

    pub fn guardedFrame(mode: types.CodegenMode) bool {
        return mode == .sc_sfi_guard4g;
    }

    pub fn validAlignment(_: u32) bool {
        return true;
    }

    pub fn canFoldConst(func: *const ssa.Function, c: ssa.ValueId, user: u32, is_rhs: bool) bool {
        const val = func.constValueAt(c);
        if (val == 0) return true;
        const ops = func.insts.items(.op);
        return switch (ops[user]) {
            .add, .sub => is_rhs and val <= 4095,
            // With the constant first, the comparison is made the other way round.
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => @import("arithmetic.zig").Field.init(
                func,
                user,
                val,
                false,
            ) != null,
            .shl, .lsr, .asr, .ror, .ror32 => is_rhs,
            .bit_and, .bit_or => is_rhs and enc.encodeLogicalImm64(val) != null,
            .bit_xor => is_rhs and (val == math.maxInt(u64) or enc.encodeLogicalImm64(val) != null),
            .fadd, .fsub, .fmul, .fdiv, .fneg, .fsqrt => enc.encodeFpImm8(
                val,
                func.insts.items(.ty)[user] == .f32,
            ) != null,
            .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => enc.encodeFpImm8(
                val,
                func.insts.items(.ty)[func.insts.items(.lhs)[user]] == .f32,
            ) != null,
            .select => blk: {
                const r = func.insts.items(.rhs)[user];
                const a = func.insts.items(.aux)[user];
                if (c != r and c != a) break :blk false;
                if (val != 1 and val != math.maxInt(u64)) break :blk false;
                // One more than zero, or its inverse. Without flags to ask it takes two more instructions and no
                // register.
                if (ops[func.insts.items(.lhs)[user]].isCompare() and !func.insts.items(.ty)[user].isFloat()) {
                    break :blk true;
                }
                const other = if (c == r) a else r;
                break :blk ops[other] == .const_u64 and func.constValueAt(other) == 0;
            },
            else => false,
        };
    }

    /// A shifted-register form can save the shift only if a register is free.
    pub fn prefersRegister(f: *const ssa.Function, i: u32, counts: []const u32) bool {
        const x = f.insts.get(i);
        return switch (x.op) {
            .bit_and, .bit_or, .bit_xor => counts[x.lhs] == 1 and @import("selection.zig").logicalShift(f, x.lhs),
            else => false,
        };
    }

    /// Whether the constant is in the instruction that fills a vector with it.
    pub fn canRepeat(op: ssa.VectorOp, val: u64) bool {
        return op.repeated(val) != null;
    }

    /// Instruction count of `emitImm64(rd, val, .native)` so register allocation
    /// keeps expensive 3-4 word constants (e.g. 64-bit magic divisors) hoisted
    /// ahead of 1-word small constants.
    pub fn constMaterializeCost(val: u64) u32 {
        if (val == 0 or val == math.maxInt(u64)) return 1;
        const shift: u6 = @intCast(@ctz(val) & 0x30);
        if (val >> shift <= 0xffff) return 1;
        const inv_shift: u6 = @intCast(@ctz(~val) & 0x30);
        if (~val >> inv_shift <= 0xffff) return 1;
        if (enc.encodeLogicalImm64(val) != null) return 1;
        if (val & 0xffff != 0 and val >> 32 != 0 and enc.encodeLogicalImm64(val - 1) != null) return 2;
        var chunks: u32 = 0;
        inline for (0..4) |hw| {
            if (@as(u16, @truncate(val >> (@as(u6, @intCast(hw)) * 16))) != 0) chunks += 1;
        }
        return chunks;
    }

    /// The system's code behind the address of a thread-local returns in x0 and keeps x1 to x15.
    pub const THREAD_LOST: ?u16 = 1;

    /// Whether an operation on vectors leaves all words but its result where they are. See `calls.vector`: only the
    /// exchange of 16 bytes works in registers that a value can have. The others use x16 and x17, which none has.
    pub fn vectorKeepsWords(op: ?ssa.VectorOp) bool {
        return if (op) |x| x != .cas128 else false;
    }

    pub const MAX_REGS = 32;
    pub const CALLER_REGS: []const u5 = &.{ 9, 10, 11, 12, 13, 14, 15 };
    pub const ARG_REGS: []const u5 = ssa.convention.of(.aapcs64).gp;
    pub const RESULT_REGS: []const u5 = ssa.convention.of(.aapcs64).result_gp;
    pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 19, 20, 21, 22, 23, 24, 25, 26, 27, 28 };
    pub const CALLEE_REGS_SFI: []const u5 = &.{ 19, 20, 21, 22 };

    pub fn calleeRegs(_: *const ssa.Function, mode: types.CodegenMode) []const u5 {
        return if (guardedFrame(mode)) &.{} else if (mode.isSfi()) CALLEE_REGS_SFI else CALLEE_REGS_NATIVE;
    }

    comptime {
        const saved = ssa.convention.set(CALLEE_REGS_NATIVE);
        if (saved & ssa.convention.of(.aapcs64).clobbers.gp != 0 or
            ssa.convention.set(CALLER_REGS) & ~ssa.convention.of(.aapcs64).clobbers.gp != 0)
        {
            @compileError("allocator register sets disagree with the calling convention");
        }
    }
});

/// What a thread-local's address may change apart from its result: the link register, and the two that
/// belong to linkers. The vectors from q16 up go too, but only a function without calls keeps values there.
pub const thread_lost: u32 = 1 << 16 | 1 << 17 | 1 << 30;

pub const allocate = Arm.allocate;
pub const settle = Arm.settle;
pub const Allocation = Arm.Allocation;
pub const Clobbers = Arm.Clobbers;
pub const Splits = @import("../splits.zig").For(Arm);
