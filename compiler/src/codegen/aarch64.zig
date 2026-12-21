//! Direct Native Apple Silicon AArch64 Emitter (0-Overhead Linear-Scan + AAPCS64 + SFI `uxtw`).
//!
//! Emits native 32-bit AArch64 machine words directly into a flat `std.ArrayListUnmanaged(u32)`
//! with zero LLVM, zero C, and zero external linker. Supports:
//! - Full AAPCS64 prologue/epilogue (`stp`/`ldp x29, x30`, callee-saved frame)
//! - Direct `BL` multi-function calls & recursion (`x0..x7`)
//! - Sound parallel-move & critical-edge SSA phi lowering
//! - `stack_alloc`, `load8/32/64`, `store8/32/64`, `gep`, `str_ptr` (`ADRP + ADD`)
//! - Fast inline `memchr` byte-scan loop
//! - Raw Darwin `SVC #0x80` syscalls
//! - `SfiAArch64_v1` 4 GiB `uxtw` mode (`[x26, w_idx, uxtw]` + `x27` fuel guard + `BTI c`)

const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa.zig");
const work_pool = @import("../fast/work_pool.zig");

const Op = ssa.Op;
const IrType = ssa.IrType;
const Function = ssa.Function;
const Module = ssa.Module;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const FnId = ssa.FnId;
const NONE = ssa.NONE;

pub const CodegenMode = enum {
    native,
    sfi_aarch64_v1,
    /// `indexable-inc/standard-compute` `sc-sfi-verify` (`GuardPage4GiB`) wire-compatible ARM64 SFI.
    sc_sfi_guard4g,

    pub inline fn isSfi(self: CodegenMode) bool {
        return self == .sfi_aarch64_v1 or self == .sc_sfi_guard4g;
    }
};

pub const CodegenError = error{
    SyscallForbiddenInSfi,
    UnconfinedMemForbiddenInSfi,
    BranchOutOfRange,
    AdrOutOfRange,
    FrameTooLarge,
    TooManyCallArgs,
    UnsupportedOp,
    UnallocatedValue,
    WorkerPoolUnavailable,
    OutOfMemory,
};

// AArch64 condition codes
pub const Cond = enum(u4) {
    eq = 0x0,
    ne = 0x1,
    cs = 0x2, // unsigned >=
    cc = 0x3, // unsigned <
    mi = 0x4,
    pl = 0x5,
    hi = 0x8, // unsigned >
    ls = 0x9, // unsigned <=
    ge = 0xA, // signed >=
    lt = 0xB, // signed <
    gt = 0xC, // signed >
    le = 0xD, // signed <=

    pub inline fn invert(self: Cond) Cond {
        return @fromBackingInt(@intCast(@backingInt(self) ^ 1));
    }
};

pub const FP: u5 = 29;
pub const LR: u5 = 30;
pub const SP: u5 = 31;
pub const XZR: u5 = 31;

// Reserved scratch registers (never allocated to SSA values)
const SCR0: u5 = 16; // x16
const SCR1: u5 = 17; // x17
const SCR2: u5 = 8; // x8

// Pinned SFI ABI registers
pub const SFI_HOSTCALL_REG: u5 = 23;
pub const SFI_LEN_REG: u5 = 24;
pub const SFI_MASK_REG: u5 = 25;
pub const SFI_BASE_REG: u5 = 26;
pub const SFI_FUEL_REG: u5 = 27;

// ============================================================================
// Bit-Exact AArch64 Instruction Encoders
// ============================================================================

pub const enc = struct {
    const Neon = @import("neon_kernels.zig").NeonEnc;
    pub const andByteW = Neon.andByteW;
    pub const prfm = Neon.prfm;
    pub const PLDL1STRM = Neon.PLDL1STRM;
    pub const ldrQ = Neon.ldrQ;
    pub const dup16B = Neon.dup16B;
    pub const cmeq16B = Neon.cmeq16B;
    pub const orr16B = Neon.orr16B;
    pub const umaxv16B = Neon.umaxv16B;
    pub const umovW_B0 = Neon.umovW_B0;
    pub const umovX_D1 = Neon.umovX_D1;
    pub const rbit = Neon.rbit;
    pub const clz = Neon.clz;

    pub inline fn cbnzW(rt: u5, word_delta: i19) u32 {
        return cbnz(rt, word_delta) & 0x7fff_ffff;
    }
    pub const NOP: u32 = 0xD503_201F;
    pub const BTI_C: u32 = 0xD503_245F;
    pub const RET: u32 = 0xD65F_03C0;

    pub inline fn brk(imm16: u16) u32 {
        return 0xD420_0000 | (@as(u32, imm16) << 5);
    }

    pub inline fn svc(imm16: u16) u32 {
        return 0xD400_0001 | (@as(u32, imm16) << 5);
    }

    pub inline fn extrReg(rd: u5, rn: u5, rm: u5, lsb: u6) u32 {
        return 0x93C0_0000 | (@as(u32, rm) << 16) | (@as(u32, lsb) << 10) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn lsrImm(rd: u5, rn: u5, shift: u6) u32 {
        return 0xD340_FC00 | (@as(u32, shift) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn asrImm(rd: u5, rn: u5, shift: u6) u32 {
        return 0x9340_FC00 | (@as(u32, shift) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn lslImm(rd: u5, rn: u5, shift: u6) u32 {
        return 0xD340_0000 | (@as(u32, @as(u6, 0) -% shift) << 16) | (@as(u32, 63 - shift) << 10) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn andMaskImm(rd: u5, rn: u5, ones: u6) u32 {
        return 0x9240_0000 | (@as(u32, ones - 1) << 10) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn ldar64(rt: u5, rn: u5) u32 {
        return 0xC8DF_FC00 | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn ldar32(rt: u5, rn: u5) u32 {
        return 0x88DF_FC00 | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn ldarb(rt: u5, rn: u5) u32 {
        return 0x08DF_FC00 | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn stlr64(rt: u5, rn: u5) u32 {
        return 0xC89F_FC00 | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn stlr32(rt: u5, rn: u5) u32 {
        return 0x889F_FC00 | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn stlrb(rt: u5, rn: u5) u32 {
        return 0x089F_FC00 | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn ldaxr64(rt: u5, rn: u5) u32 {
        return 0xC85F_FC00 | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn ldaxr32(rt: u5, rn: u5) u32 {
        return 0x885F_FC00 | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn ldaxrb(rt: u5, rn: u5) u32 {
        return 0x085F_FC00 | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn stlxr64(rs: u5, rt: u5, rn: u5) u32 {
        return 0xC800_FC00 | (@as(u32, rs) << 16) | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn stlxr32(rs: u5, rt: u5, rn: u5) u32 {
        return 0x8800_FC00 | (@as(u32, rs) << 16) | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn stlxrb(rs: u5, rt: u5, rn: u5) u32 {
        return 0x0800_FC00 | (@as(u32, rs) << 16) | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn clrex() u32 {
        return 0xD503_3F5F;
    }

    pub inline fn dmbIsh() u32 {
        return 0xD503_3BBF;
    }

    pub inline fn movReg(rd: u5, rm: u5) u32 {
        // orr Xd, xzr, Xm
        return 0xAA00_03E0 | (@as(u32, rm) << 16) | rd;
    }

    pub inline fn movz(rd: u5, imm16: u16, hw: u2) u32 {
        return 0xD280_0000 | (@as(u32, hw) << 21) | (@as(u32, imm16) << 5) | rd;
    }

    pub inline fn movk(rd: u5, imm16: u16, hw: u2) u32 {
        return 0xF280_0000 | (@as(u32, hw) << 21) | (@as(u32, imm16) << 5) | rd;
    }

    pub inline fn movn(rd: u5, imm16: u16, hw: u2) u32 {
        return 0x9280_0000 | (@as(u32, hw) << 21) | (@as(u32, imm16) << 5) | rd;
    }

    pub inline fn addReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x8B00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn addRegLsl(rd: u5, rn: u5, rm: u5, shift: u6) u32 {
        return 0x8B00_0000 | (@as(u32, rm) << 16) | (@as(u32, shift) << 10) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn subReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0xCB00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn addImm(rd: u5, rn: u5, imm12: u12, shift12: bool) u32 {
        const sh: u32 = if (shift12) 1 << 22 else 0;
        return 0x9100_0000 | sh | (@as(u32, imm12) << 10) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn subImm(rd: u5, rn: u5, imm12: u12, shift12: bool) u32 {
        const sh: u32 = if (shift12) 1 << 22 else 0;
        return 0xD100_0000 | sh | (@as(u32, imm12) << 10) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn subsImm(rd: u5, rn: u5, imm12: u12) u32 {
        return 0xF100_0000 | (@as(u32, imm12) << 10) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn cmpReg(rn: u5, rm: u5) u32 {
        // subs xzr, Xn, Xm
        return 0xEB00_001F | (@as(u32, rm) << 16) | (@as(u32, rn) << 5);
    }

    pub inline fn cmpImm(rn: u5, imm12: u12) u32 {
        return 0xF100_001F | (@as(u32, imm12) << 10) | (@as(u32, rn) << 5);
    }

    pub inline fn cmpWReg(rn: u5, rm: u5) u32 {
        // subs wzr, Wn, Wm
        return 0x6B00_001F | (@as(u32, rm) << 16) | (@as(u32, rn) << 5);
    }

    pub inline fn umulhReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x9BC0_7C00 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn addsReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0xAB00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn adcReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x9A00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn sbcReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0xDA00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn adcsReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0xBA00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn subsReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0xEB00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn sbcsReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0xFA00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn blr(rn: u5) u32 {
        return 0xD63F_0000 | (@as(u32, rn) << 5);
    }

    pub inline fn mulReg(rd: u5, rn: u5, rm: u5) u32 {
        // madd Xd, Xn, Xm, xzr
        return 0x9B00_7C00 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn msubReg(rd: u5, rn: u5, rm: u5, ra: u5) u32 {
        return 0x9B00_8000 | (@as(u32, rm) << 16) | (@as(u32, ra) << 10) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn udivReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x9AC0_0800 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn sdivReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x9AC0_0C00 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn andReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x8A00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn orrReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0xAA00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn eorReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0xCA00_0000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn lslvReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x9AC0_2000 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn lsrvReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x9AC0_2400 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn asrvReg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x9AC0_2800 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
    }

    pub inline fn cset(rd: u5, cond: Cond) u32 {
        const inv: u32 = @backingInt(cond.invert());
        return 0x9A9F_07E0 | (inv << 12) | rd;
    }

    pub inline fn csel(rd: u5, rn: u5, rm: u5, cond: Cond) u32 {
        return 0x9A80_0000 | (@as(u32, rm) << 16) | (@as(u32, @backingInt(cond)) << 12) | (@as(u32, rn) << 5) | rd;
    }

    // Unsigned-offset memory ops
    pub inline fn ldrbImm(rt: u5, rn: u5, uimm12: u12) u32 {
        return 0x3940_0000 | (@as(u32, uimm12) << 10) | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn strbImm(rt: u5, rn: u5, uimm12: u12) u32 {
        return 0x3900_0000 | (@as(u32, uimm12) << 10) | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn ldr32Imm(rt: u5, rn: u5, uimm12_scaled4: u12) u32 {
        return 0xB940_0000 | (@as(u32, uimm12_scaled4) << 10) | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn str32Imm(rt: u5, rn: u5, uimm12_scaled4: u12) u32 {
        return 0xB900_0000 | (@as(u32, uimm12_scaled4) << 10) | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn ldr64Imm(rt: u5, rn: u5, uimm12_scaled8: u12) u32 {
        return 0xF940_0000 | (@as(u32, uimm12_scaled8) << 10) | (@as(u32, rn) << 5) | rt;
    }

    pub inline fn str64Imm(rt: u5, rn: u5, uimm12_scaled8: u12) u32 {
        return 0xF900_0000 | (@as(u32, uimm12_scaled8) << 10) | (@as(u32, rn) << 5) | rt;
    }

    // Register-offset byte load `[Xn, Xm]` for fast `memchr` loop
    pub inline fn ldrbReg(rt: u5, rn: u5, rm: u5) u32 {
        // size=00, V=0, opc=01, option=011(LSL), S=0
        return 0x3860_6800 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rt;
    }

    // SfiAArch64_v1 4 GiB UXTW unscaled memory ops: `[x26, Wm, uxtw]`
    pub inline fn sfiLdrbUxtw(rt: u5, rm: u5) u32 {
        return 0x3860_4800 | (@as(u32, rm) << 16) | (@as(u32, SFI_BASE_REG) << 5) | rt;
    }

    pub inline fn sfiStrbUxtw(rt: u5, rm: u5) u32 {
        return 0x3820_4800 | (@as(u32, rm) << 16) | (@as(u32, SFI_BASE_REG) << 5) | rt;
    }

    pub inline fn sfiLdr64Uxtw(rt: u5, rm: u5) u32 {
        return 0xF860_4800 | (@as(u32, rm) << 16) | (@as(u32, SFI_BASE_REG) << 5) | rt;
    }

    pub inline fn sfiStr64Uxtw(rt: u5, rm: u5) u32 {
        return 0xF820_4800 | (@as(u32, rm) << 16) | (@as(u32, SFI_BASE_REG) << 5) | rt;
    }

    // Scalar IEEE-754 f64 encoders (d0/d1 scratch, values carried in 64-bit GPRs)
    pub inline fn fmovGprToD(vd: u5, rn: u5) u32 {
        return 0x9E67_0000 | (@as(u32, rn) << 5) | vd;
    }
    pub inline fn fmovDToGpr(rd: u5, vn: u5) u32 {
        return 0x9E66_0000 | (@as(u32, vn) << 5) | rd;
    }
    pub inline fn faddD(vd: u5, vn: u5, vm: u5) u32 {
        return 0x1E60_2800 | (@as(u32, vm) << 16) | (@as(u32, vn) << 5) | vd;
    }
    pub inline fn fsubD(vd: u5, vn: u5, vm: u5) u32 {
        return 0x1E60_3800 | (@as(u32, vm) << 16) | (@as(u32, vn) << 5) | vd;
    }
    pub inline fn fmulD(vd: u5, vn: u5, vm: u5) u32 {
        return 0x1E60_0800 | (@as(u32, vm) << 16) | (@as(u32, vn) << 5) | vd;
    }
    pub inline fn fdivD(vd: u5, vn: u5, vm: u5) u32 {
        return 0x1E60_1800 | (@as(u32, vm) << 16) | (@as(u32, vn) << 5) | vd;
    }
    pub inline fn fnegD(vd: u5, vn: u5) u32 {
        return 0x1E61_4000 | (@as(u32, vn) << 5) | vd;
    }
    pub inline fn fsqrtD(vd: u5, vn: u5) u32 {
        return 0x1E61_C000 | (@as(u32, vn) << 5) | vd;
    }
    pub inline fn fcmpD(vn: u5, vm: u5) u32 {
        return 0x1E60_2000 | (@as(u32, vm) << 16) | (@as(u32, vn) << 5);
    }
    pub inline fn ucvtfD(vd: u5, rn: u5) u32 {
        return 0x9E63_0000 | (@as(u32, rn) << 5) | vd;
    }
    pub inline fn scvtfD(vd: u5, rn: u5) u32 {
        return 0x9E62_0000 | (@as(u32, rn) << 5) | vd;
    }
    pub inline fn fcvtzuD(rd: u5, vn: u5) u32 {
        return 0x9E79_0000 | (@as(u32, vn) << 5) | rd;
    }
    pub inline fn fcvtzsD(rd: u5, vn: u5) u32 {
        return 0x9E78_0000 | (@as(u32, vn) << 5) | rd;
    }

    // Pair load/store (signed offset, scaled by 8)
    pub inline fn stp64(rt1: u5, rt2: u5, rn: u5, imm7_scaled8: i7) u32 {
        const u7_bits: u32 = @as(u7, @bitCast(imm7_scaled8));
        return 0xA900_0000 | (u7_bits << 15) | (@as(u32, rt2) << 10) | (@as(u32, rn) << 5) | rt1;
    }

    pub inline fn ldp64(rt1: u5, rt2: u5, rn: u5, imm7_scaled8: i7) u32 {
        const u7_bits: u32 = @as(u7, @bitCast(imm7_scaled8));
        return 0xA940_0000 | (u7_bits << 15) | (@as(u32, rt2) << 10) | (@as(u32, rn) << 5) | rt1;
    }

    // Control flow & PC-relative addressing
    pub inline fn b(word_delta: i26) u32 {
        const u26_bits: u32 = @as(u26, @bitCast(word_delta));
        return 0x1400_0000 | u26_bits;
    }

    pub inline fn bl(word_delta: i26) u32 {
        const u26_bits: u32 = @as(u26, @bitCast(word_delta));
        return 0x9400_0000 | u26_bits;
    }

    pub inline fn bCond(cond: Cond, word_delta: i19) u32 {
        const u19_bits: u32 = @as(u19, @bitCast(word_delta));
        return 0x5400_0000 | (u19_bits << 5) | @backingInt(cond);
    }

    pub inline fn cbz(rt: u5, word_delta: i19) u32 {
        const u19_bits: u32 = @as(u19, @bitCast(word_delta));
        return 0xB400_0000 | (u19_bits << 5) | rt;
    }

    pub inline fn cbnz(rt: u5, word_delta: i19) u32 {
        const u19_bits: u32 = @as(u19, @bitCast(word_delta));
        return 0xB500_0000 | (u19_bits << 5) | rt;
    }

    pub inline fn adr(rd: u5, byte_delta: i21) u32 {
        const u21_bits: u32 = @as(u21, @bitCast(byte_delta));
        const immlo: u32 = u21_bits & 0x3;
        const immhi: u32 = (u21_bits >> 2) & 0x7FFFF;
        return 0x1000_0000 | (immlo << 29) | (immhi << 5) | rd;
    }

    pub inline fn adrp(rd: u5, page_delta: i21) u32 {
        const u21_bits: u32 = @as(u21, @bitCast(page_delta));
        const immlo: u32 = u21_bits & 0x3;
        const immhi: u32 = (u21_bits >> 2) & 0x7FFFF;
        return 0x9000_0000 | (immlo << 29) | (immhi << 5) | rd;
    }
};

// ============================================================================
// Compiled Artifact (Flat AArch64 Machine Words + Rodata + Entry Offsets)
// ============================================================================

pub const GlobalPatch = struct {
    word_idx: u32,
    offset: u32,
    rd: u5,
};

pub const ExternPatch = struct {
    word_idx: u32,
    sym_id: u32,
    rd: u5,
};

pub const CompiledModule = struct {
    /// Machine code words followed by aligned embedded rodata words.
    words: std.ArrayListUnmanaged(u32) = .empty,
    /// Word count strictly belonging to executable code (rodata starts at `code_words * 4`).
    code_words: u32 = 0,
    /// Byte offset of each function in the flat image (always 4-byte aligned).
    fn_byte_offsets: std.ArrayListUnmanaged(u32) = .empty,
    fn_frame_sizes: std.ArrayListUnmanaged(u32) = .empty,
    /// Patch sites for `.global_addr` (4 reserved instruction words each).
    global_patches: std.ArrayListUnmanaged(GlobalPatch) = .empty,
    extern_syms: std.ArrayListUnmanaged([]u8) = .empty,
    extern_patches: std.ArrayListUnmanaged(ExternPatch) = .empty,

    pub fn deinit(self: *CompiledModule, allocator: Allocator) void {
        self.words.deinit(allocator);
        self.fn_byte_offsets.deinit(allocator);
        self.fn_frame_sizes.deinit(allocator);
        self.global_patches.deinit(allocator);
        for (self.extern_syms.items) |sym| allocator.free(sym);
        self.extern_syms.deinit(allocator);
        self.extern_patches.deinit(allocator);
    }

    pub fn asBytes(self: *const CompiledModule) []const u8 {
        return std.mem.sliceAsBytes(self.words.items);
    }
};

// ============================================================================
// Linear-Scan Register Allocation & Frame Layout
// ============================================================================

const LocTag = enum(u8) {
    none = 0,
    reg = 1,
    spill = 2,
    stack_obj = 3,
    remat = 4,
};

const Loc = struct {
    tag: LocTag = .none,
    /// Register number, byte offset from SP, or constant instruction index (.remat).
    val: u32 = 0,
};

const Interval = struct {
    vreg: ValueId,
    start: u32,
    end: u32,
    crosses_call: bool,
};

const CALLER_REGS = [_]u5{ 9, 10, 11, 12, 13, 14, 15 };
const CALLEE_REGS_NATIVE = [_]u5{ 19, 20, 21, 22, 23, 24, 25, 26, 27, 28 };
const CALLEE_REGS_SFI = [_]u5{ 19, 20, 21, 22 };

const CallPatch = struct {
    word_idx: u32,
    callee: FnId,
};

const FnAddrPatch = struct {
    word_idx: u32,
    target_fn: FnId,
    rd: u5,
};

const RodataPatch = struct {
    word_idx: u32,
    rodata_offset: u32,
    rd: u5,
};

const BranchPatchKind = enum { b, b_cond, cbz, cbnz };

const BranchPatch = struct {
    word_idx: u32,
    target_block: BlockId,
    kind: BranchPatchKind,
    cond: Cond = .eq,
    rt: u5 = 0,
};

const Move = struct {
    dst: Loc,
    src: Loc,
};

const FnCompiled = struct {
    words: std.ArrayListUnmanaged(u32) = .empty,
    calls: std.ArrayListUnmanaged(CallPatch) = .empty,
    addresses: std.ArrayListUnmanaged(FnAddrPatch) = .empty,
    rodata: std.ArrayListUnmanaged(RodataPatch) = .empty,
    globals: std.ArrayListUnmanaged(GlobalPatch) = .empty,
    externs: std.ArrayListUnmanaged(ExternPatch) = .empty,
    frame: CodegenError!u32 = undefined,
};

const CompileBatch = struct {
    module: *const Module,
    mode: CodegenMode,
    order: []usize,
    arenas: []std.heap.ArenaAllocator,
    results: []FnCompiled,

    fn heavier(module: *const Module, a: usize, b: usize) bool {
        return module.functions.items[a].insts.len > module.functions.items[b].insts.len;
    }

    fn run(batch: *const CompileBatch, job: usize, worker: *work_pool.WorkerCtx) void {
        const idx = batch.order[job];
        const result = &batch.results[idx];
        const arena = batch.arenas[worker.worker_id].allocator();
        result.* = .{};
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        result.frame = compileFunction(arena, scratch.allocator(), arena, &batch.module.functions.items[idx], batch.mode, &result.words, &result.calls, &result.addresses, &result.rodata, &result.globals, &result.externs);
    }
};

/// Compiles an entire `Module` into a flat, position-independent AArch64 image
/// usable identically in both `MAP_JIT` and standalone Mach-O executables.
pub fn compileModule(allocator: Allocator, module: *const Module, mode: CodegenMode) CodegenError!CompiledModule {
    var out: CompiledModule = .{};
    errdefer out.deinit(allocator);

    try out.extern_syms.ensureTotalCapacity(allocator, module.extern_syms.items.len);
    for (module.extern_syms.items) |sym| {
        out.extern_syms.appendAssumeCapacity(try allocator.dupe(u8, sym));
    }
    try out.fn_byte_offsets.ensureTotalCapacity(allocator, module.functions.items.len);
    try out.fn_frame_sizes.ensureTotalCapacity(allocator, module.functions.items.len);

    var scratch_arena = std.heap.ArenaAllocator.init(allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    var call_patches: std.ArrayListUnmanaged(CallPatch) = .empty;
    var fn_addr_patches: std.ArrayListUnmanaged(FnAddrPatch) = .empty;
    var rodata_patches: std.ArrayListUnmanaged(RodataPatch) = .empty;

    const count = module.functions.items.len;
    if (count >= 8) {
        const order = try scratch.alloc(usize, count);
        for (order, 0..) |*idx, i| idx.* = i;
        std.mem.sortUnstable(usize, order, module, CompileBatch.heavier);
        const results = try scratch.alloc(FnCompiled, count);
        const active_arenas = blk: {
            const lease = work_pool.acquireSharedPool() catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return error.WorkerPoolUnavailable,
            };
            defer lease.release();
            const workers = try scratch.alloc(std.heap.ArenaAllocator, lease.pool.threadCount());
            for (workers) |*arena| arena.* = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
            const batch: CompileBatch = .{ .module = module, .mode = mode, .order = order, .arenas = workers, .results = results };
            lease.pool.parallelForLpt(count, &batch, CompileBatch.run);
            break :blk workers;
        };
        defer for (active_arenas) |*arena| arena.deinit();

        // Relative branches are already final. Rebase image relocations in source order.
        var total: usize = 0;
        for (results) |*result| {
            out.fn_frame_sizes.appendAssumeCapacity(try result.frame);
            out.fn_byte_offsets.appendAssumeCapacity(@intCast(total * 4));
            total += result.words.items.len;
            if (total > std.math.maxInt(u32) / 4) return error.AdrOutOfRange;
        }
        try out.words.ensureTotalCapacity(allocator, total);
        for (results) |*result| {
            const base: u32 = @intCast(out.words.items.len);
            out.words.appendSliceAssumeCapacity(result.words.items);
            inline for (.{ result.calls.items, result.addresses.items, result.rodata.items, result.globals.items, result.externs.items }) |patches| {
                for (patches) |*patch| patch.word_idx += base;
            }
            try call_patches.appendSlice(scratch, result.calls.items);
            try fn_addr_patches.appendSlice(scratch, result.addresses.items);
            try rodata_patches.appendSlice(scratch, result.rodata.items);
            try out.global_patches.appendSlice(allocator, result.globals.items);
            try out.extern_patches.appendSlice(allocator, result.externs.items);
        }
    } else {
        for (module.functions.items) |*func| {
            const start_word: u32 = @intCast(out.words.items.len);
            out.fn_byte_offsets.appendAssumeCapacity(start_word * 4);
            const frame = try compileFunction(allocator, scratch, scratch, func, mode, &out.words, &call_patches, &fn_addr_patches, &rodata_patches, &out.global_patches, &out.extern_patches);
            out.fn_frame_sizes.appendAssumeCapacity(frame);
        }
    }

    // The loader page-aligns the first instruction. Preserve the alignment
    // requested by the most strictly aligned constant after the last function.
    const data_word = std.mem.alignForward(usize, out.words.items.len, @max(1, module.rodata_alignment / 4));
    while (out.words.items.len < data_word) try out.words.append(allocator, 0xd503201f); // NOP
    out.code_words = @intCast(out.words.items.len);

    // Patch all direct inter-function `BL` instructions.
    for (call_patches.items) |cp| {
        const target_word: i64 = @divExact(@as(i64, out.fn_byte_offsets.items[cp.callee]), 4);
        const delta: i64 = target_word - @as(i64, cp.word_idx);
        if (delta < std.math.minInt(i26) or delta > std.math.maxInt(i26)) {
            return error.BranchOutOfRange;
        }
        out.words.items[cp.word_idx] = enc.bl(@intCast(delta));
    }

    for (fn_addr_patches.items) |fp| {
        try patchAddress(out.words.items, fp.word_idx, fp.rd, out.fn_byte_offsets.items[fp.target_fn]);
    }

    // All relocations use the padded code length.
    const rodata_base_byte: i64 = @as(i64, out.code_words) * 4;
    if (module.rodata.items.len > 0) {
        const pad_words = (module.rodata.items.len + 3) / 4;
        const old_len = out.words.items.len;
        try out.words.resize(allocator, old_len + pad_words);
        const dst_bytes = std.mem.sliceAsBytes(out.words.items[old_len..]);
        @memset(dst_bytes, 0);
        @memcpy(dst_bytes[0..module.rodata.items.len], module.rodata.items);
        for (module.vtable_entries.items) |ve| {
            const target: i64 = out.fn_byte_offsets.items[ve.callee];
            const delta = target - (rodata_base_byte + ve.rodata_offset);
            std.mem.writeInt(i32, dst_bytes[ve.rodata_offset..][0..4], std.math.cast(i32, delta) orelse return error.AdrOutOfRange, .little);
        }
    }

    for (rodata_patches.items) |rp| {
        try patchAddress(out.words.items, rp.word_idx, rp.rd, rodata_base_byte + rp.rodata_offset);
    }

    return out;
}

// Both loaders place the first word on a 4 KiB boundary.
fn patchAddress(words: []u32, word_idx: u32, rd: u5, target_byte: i64) CodegenError!void {
    const pc_byte: i64 = @as(i64, word_idx) * 4;
    const pc_page: i64 = pc_byte >> 12;
    const target_page: i64 = target_byte >> 12;
    const page_delta = std.math.cast(i21, target_page - pc_page) orelse return error.AdrOutOfRange;
    const page_off: u12 = @intCast(target_byte & 0xFFF);
    words[word_idx] = enc.adrp(rd, page_delta);
    words[word_idx + 1] = enc.addImm(rd, rd, page_off, false);
}

fn compileFunction(
    allocator: Allocator,
    scratch: Allocator,
    patch_allocator: Allocator,
    func: *const Function,
    mode: CodegenMode,
    code: *std.ArrayListUnmanaged(u32),
    call_patches: *std.ArrayListUnmanaged(CallPatch),
    fn_addr_patches: *std.ArrayListUnmanaged(FnAddrPatch),
    rodata_patches: *std.ArrayListUnmanaged(RodataPatch),
    global_patches: *std.ArrayListUnmanaged(GlobalPatch),
    extern_patches: *std.ArrayListUnmanaged(ExternPatch),
) CodegenError!u32 {
    const n_insts = func.insts.len;
    const n_blocks = func.blocks.items.len;
    if (n_insts == 0 or n_blocks == 0) return 0;

    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    // ------------------------------------------------------------------------
    // Step 1: Compute live intervals (loop-aware) & crosses_call flags.
    // ------------------------------------------------------------------------
    const iv_start = try scratch.alloc(u32, n_insts);
    const iv_end = try scratch.alloc(u32, n_insts);
    const crosses_call = try scratch.alloc(u8, n_insts);
    const use_count = try scratch.alloc(u32, n_insts);
    const use_weight = try scratch.alloc(u32, n_insts);
    const loop_depth = try scratch.alloc(u32, n_blocks);
    @memset(use_count, 0);
    @memset(use_weight, 0);
    @memset(loop_depth, 0);
    if (mode == .native) {
        for (func.blocks.items, 0..) |blk, b_idx| {
            const term = blk.inst_end - 1;
            const targets: [2]BlockId = switch (ops[term]) {
                .jump => .{ auxs[term], NONE },
                .branch => .{ rhss[term], auxs[term] },
                else => .{ NONE, NONE },
            };
            for (targets) |tgt| {
                if (tgt <= b_idx) {
                    loop_depth[tgt] +%= 1;
                    if (b_idx + 1 < n_blocks) loop_depth[b_idx + 1] -%= 1;
                }
            }
        }
        var nesting: u32 = 0;
        for (loop_depth) |*delta| {
            nesting +%= delta.*;
            delta.* = @min(8, nesting);
        }
    }

    @memset(iv_start, NONE);
    @memset(iv_end, 0);
    @memset(crosses_call, 0);

    var call_positions: std.ArrayListUnmanaged(u32) = .empty;

    var any_out_of_order = false;
    const entry_has_preds = func.predsOf(0).len != 0;
    const CrossUse = struct { block: BlockId, next: u32 };
    const Uses = struct {
        alloc: Allocator,
        function: *const Function,
        ops: []const Op,
        entry_has_preds: bool,
        heads: []u32,
        list: std.ArrayListUnmanaged(CrossUse) = .empty,
        counts: []u32,
        weights: []u32,
        depths: []const u32,
        starts: []u32,
        ends: []u32,
        unordered: *bool,

        fn record(self: *@This(), block: usize, v: ValueId, pos: u32) !void {
            if (v >= self.ends.len) return;
            const blk = self.function.blocks.items[block];
            if (self.heads.len != 0 and (v < blk.inst_start or v >= blk.inst_end or (self.entry_has_preds and self.ops[v] == .param))) {
                try self.list.append(self.alloc, .{ .block = @intCast(block), .next = self.heads[v] });
                self.heads[v] = @intCast(self.list.items.len - 1);
            }
            self.counts[v] +|= 1;
            self.weights[v] +|= @as(u32, 1) << @intCast(self.depths[block] * 3);
            self.ends[v] = @max(self.ends[v], pos);
            if (pos < v) self.unordered.* = true;
            self.starts[v] = @min(self.starts[v], pos);
        }
    };
    var uses = Uses{
        .alloc = scratch,
        .function = func,
        .ops = ops,
        .entry_has_preds = entry_has_preds,
        .heads = try scratch.alloc(u32, if (n_blocks > 1 or entry_has_preds) n_insts else 0),
        .counts = use_count,
        .weights = use_weight,
        .depths = loop_depth,
        .starts = iv_start,
        .ends = iv_end,
        .unordered = &any_out_of_order,
    };
    @memset(uses.heads, NONE);

    for (func.blocks.items, 0..) |blk, b_idx| {
        var i: u32 = blk.inst_start;
        while (i < blk.inst_end) : (i += 1) {
            const op = ops[i];
            if (op.producesValue() and op != .stack_alloc) {
                if (iv_start[i] == NONE or i < iv_start[i]) {
                    iv_start[i] = i;
                } else if (iv_start[i] < i) {
                    any_out_of_order = true;
                }
                if (i > iv_end[i]) iv_end[i] = i;
            }
            if (switch (op) {
                .call,
                .call_indirect,
                .syscall,
                .memchr,
                .atomic_cas,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                => true,
                else => false,
            }) {
                try call_positions.append(scratch, i);
            }
            switch (op) {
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
                    try uses.record(b_idx, lhss[i], i);
                    try uses.record(b_idx, rhss[i], i);
                },
                .select, .memchr, .atomic_cas => {
                    try uses.record(b_idx, lhss[i], i);
                    try uses.record(b_idx, rhss[i], i);
                    try uses.record(b_idx, auxs[i], i);
                },
                .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
                    try uses.record(b_idx, lhss[i], i);
                },
                .call, .call_indirect, .syscall => {
                    if (op == .call_indirect) try uses.record(b_idx, auxs[i], i);
                    for (func.callArgsOf(i)) |a| try uses.record(b_idx, a, i);
                },
                .phi => {
                    // Phi incoming values are read at the end of their predecessor block.
                    for (func.phiArgsOf(i)) |inc| {
                        const pred_end = func.blocks.items[inc.block].inst_end - 1;
                        try uses.record(inc.block, inc.value, pred_end);
                    }
                },
                else => {},
            }
        }
    }

    // Transpose live-in sets: propagate one SSA value at a time, stopping
    // at its unique definition. Phi inputs were seeded at predecessor exits.
    // Reuse the block bitset, clearing only reached blocks between values.
    if (uses.list.items.len != 0) {
        const live_in = try @import("../l1_frontier.zig").DenseBitset.init(scratch, n_blocks);
        const queue = try scratch.alloc(BlockId, n_blocks);
        for (uses.heads, 0..) |head, v| {
            if (head == NONE) continue;
            var len: usize = 0;
            var edge = head;
            while (edge != NONE) {
                const use = uses.list.items[edge];
                edge = use.next;
                if (!live_in.testAndSet(use.block)) {
                    queue[len] = use.block;
                    len += 1;
                }
            }
            var cursor: usize = 0;
            while (cursor < len) : (cursor += 1) {
                const b = queue[cursor];
                iv_start[v] = @min(iv_start[v], func.blocks.items[b].inst_start);
                for (func.predsOf(b)) |pred| {
                    const blk = func.blocks.items[pred];
                    iv_end[v] = @max(iv_end[v], blk.inst_end - 1);
                    if (ops[v] != .param and blk.inst_start <= v and v < blk.inst_end) continue;
                    if (!live_in.testAndSet(pred)) {
                        queue[len] = pred;
                        len += 1;
                    }
                }
            }
            for (queue[0..len]) |b| live_in.clear(b);
            if (iv_start[v] < v) any_out_of_order = true;
        }
    }

    // Count calls strictly inside each interval. Parameters are materialized
    // in the prologue, so they also cross a call at position zero.
    if (call_positions.items.len > 0) {
        const calls_before = try scratch.alloc(u32, n_insts + 1);
        @memset(calls_before, 0);
        for (call_positions.items) |pos| calls_before[pos + 1] = 1;
        for (1..calls_before.len) |pos| calls_before[pos] += calls_before[pos - 1];
        for (iv_start, 0..) |start, v| {
            if (start == NONE) continue;
            const first = if (ops[v] == .param) 0 else if (start == v) start + 1 else start;
            crosses_call[v] = @intFromBool(calls_before[iv_end[v]] > calls_before[first]);
        }
    }

    // ------------------------------------------------------------------------
    // Step 2: Fast Linear-Scan Register Allocation + Stack Slot Sizing
    // ------------------------------------------------------------------------
    const locs = try scratch.alloc(Loc, n_insts);
    @memset(locs, .{});

    // In `sc_sfi_guard4g`, restrict register allocation to caller-saved regs (`x9..x15`) + stack spills
    // so fuel-exhaustion direct exits (`[ldr x30, [sp, #0];] add sp, sp, #frame; ret`) never leave any
    // callee-saved register unrestored for the host caller.
    const callee_pool: []const u5 = switch (mode) {
        .native => &CALLEE_REGS_NATIVE,
        .sfi_aarch64_v1 => &CALLEE_REGS_SFI,
        .sc_sfi_guard4g => &.{},
    };
    if (func.param_count > ssa.MAX_PARAMS or (mode.isSfi() and func.param_count > 8)) return error.TooManyCallArgs;
    var outgoing_bytes: u32 = 0;
    var has_calls = false;
    for (0..n_insts) |i| {
        if (ops[i] == .call or ops[i] == .call_indirect) {
            has_calls = true;
            const argc = func.callArgsOf(i).len;
            if (argc > ssa.MAX_PARAMS or (mode.isSfi() and argc > 8)) return error.TooManyCallArgs;
            outgoing_bytes = @max(outgoing_bytes, alignUp(@intCast((argc -| 8) * 8), 16));
        }
    }

    // Reserve local stack_alloc regions first (offsets finalized after callee-saved count is known).
    var stack_obj_rel: std.ArrayListUnmanaged(struct { vreg: ValueId, rel_off: u32 }) = .empty;
    var local_bytes: u32 = 0;

    for (0..n_insts) |i| {
        if (ops[i] == .stack_alloc) {
            const sz = @max(lhss[i], 8);
            const al = @max(rhss[i], 8);
            if (sz > std.math.maxInt(u24) or al > std.math.maxInt(u24)) return error.FrameTooLarge;
            local_bytes = alignUp(local_bytes, al);
            try stack_obj_rel.append(scratch, .{ .vreg = @intCast(i), .rel_off = local_bytes });
            local_bytes += sz;
            if (local_bytes > std.math.maxInt(u24)) return error.FrameTooLarge;
        }
    }
    local_bytes = alignUp(local_bytes, 8);

    // Active physical register end positions (0..31); 0 means free.
    var reg_free_at: [32]u32 = @splat(0);
    var used_callee_mask: u32 = 0;
    var spill_count: u32 = 0;

    const native_regs = CALLER_REGS ++ [_]u5{ 0, 1, 2, 3, 4, 5, 6, 7 };
    const caller_pool: []const u5 = if (mode == .native) &native_regs else &CALLER_REGS;
    var active_vreg: [32]ValueId = @splat(NONE);

    // Allocate all `.param` instructions FIRST (they are all live simultaneously at function entry `pos = 0`!).
    for (0..n_insts) |i_usize| {
        const i: u32 = @intCast(i_usize);
        if (ops[i] != .param or iv_start[i] == NONE) continue;
        var chosen: ?u5 = null;
        if (crosses_call[i] == 0) {
            for (caller_pool) |r| {
                if (reg_free_at[r] == 0) {
                    chosen = r;
                    break;
                }
            }
        }
        if (chosen == null) {
            for (callee_pool) |r| {
                if (reg_free_at[r] == 0) {
                    chosen = r;
                    used_callee_mask |= (@as(u32, 1) << r);
                    break;
                }
            }
        }
        if (chosen) |r| {
            active_vreg[r] = i;
            reg_free_at[r] = iv_end[i] + 1;
            locs[i] = .{ .tag = .reg, .val = r };
        } else {
            locs[i] = .{ .tag = .spill, .val = spill_count * 8 };
            spill_count += 1;
        }
    }

    const alloc_order = if (any_out_of_order) blk: {
        const ord = try scratch.alloc(u32, n_insts);
        for (ord, 0..) |*slot, idx| slot.* = @intCast(idx);
        const Ctx = struct {
            starts: []const u32,
            fn lessThan(ctx: @This(), a: u32, b: u32) bool {
                if (ctx.starts[a] != ctx.starts[b]) return ctx.starts[a] < ctx.starts[b];
                return a < b;
            }
        };
        std.mem.sort(u32, ord, Ctx{ .starts = iv_start }, Ctx.lessThan);
        break :blk ord;
    } else null;

    for (0..n_insts) |ord_idx| {
        const i: u32 = if (alloc_order) |ord| ord[ord_idx] else @intCast(ord_idx);
        if (ops[i] == .param or iv_start[i] == NONE) continue;
        if (mode == .native and ops[i] == .const_u64) {
            locs[i] = .{ .tag = .remat, .val = i };
            continue;
        }
        if (!ops[i].producesValue() or ops[i] == .stack_alloc) continue;
        const cur_start = iv_start[i];

        var chosen: ?u5 = null;
        if (crosses_call[i] == 0) {
            for (caller_pool) |r| {
                if (reg_free_at[r] <= cur_start) {
                    chosen = r;
                    break;
                }
            }
        }
        if (chosen == null) {
            for (callee_pool) |r| {
                if (reg_free_at[r] <= cur_start) {
                    chosen = r;
                    used_callee_mask |= (@as(u32, 1) << r);
                    break;
                }
            }
        }

        if (mode == .native and chosen == null) {
            var victim = i;
            const eligible: []const u5 = if (crosses_call[i] == 0) caller_pool else &.{};
            for ([_][]const u5{ eligible, callee_pool }) |pool| {
                for (pool) |r| {
                    const v = active_vreg[r];
                    if (use_weight[v] < use_weight[victim] or
                        (use_weight[v] == use_weight[victim] and iv_end[v] > iv_end[victim]))
                    {
                        victim = v;
                        chosen = r;
                    }
                }
            }
            if (chosen != null) locs[victim] = .{ .tag = .spill, .val = 0 };
        }
        if (chosen) |r| {
            active_vreg[r] = i;
            reg_free_at[r] = iv_end[i] + 1;
            locs[i] = .{ .tag = .reg, .val = r };
        } else {
            locs[i] = .{ .tag = .spill, .val = spill_count * 8 };
            spill_count += 1;
        }
    }

    // Assign slots after eviction to cover the entire original interval.
    if (mode == .native) {
        const spill_free_at = try scratch.alloc(u32, n_insts);
        spill_count = 0;
        for ([_]bool{ true, false }) |params| {
            for (0..n_insts) |ord_idx| {
                const i: u32 = if (alloc_order) |ord| ord[ord_idx] else @intCast(ord_idx);
                if ((ops[i] == .param) != params or locs[i].tag != .spill) continue;
                const start = if (params) 0 else iv_start[i];
                var slot: u32 = 0;
                while (slot < spill_count and spill_free_at[slot] > start) slot += 1;
                if (slot == spill_count) spill_count += 1;
                spill_free_at[slot] = iv_end[i] + 1;
                locs[i].val = slot * 8;
            }
        }
    }

    // Collect list of callee-saved registers to save/restore in prologue/epilogue.
    var saved_callee: [12]u5 = undefined;
    var saved_callee_len: usize = 0;
    for (callee_pool) |r| {
        if ((used_callee_mask & (@as(u32, 1) << r)) != 0) {
            saved_callee[saved_callee_len] = r;
            saved_callee_len += 1;
        }
    }

    // Frame layout (all positive offsets from SP after `sub sp, sp, #frame_size`):
    // Outgoing stack arguments, optional frame record, then saved callee registers.
    // [locals_base .. locals_base + local_bytes): stack_alloc objects
    // [spills_base .. spills_base + spill_count * 8): spill slots
    const saved_pairs = (saved_callee_len + 1) / 2;
    const callee_save_bytes: u32 = if (mode.isSfi())
        @intCast(saved_callee_len * 8)
    else
        @intCast(saved_pairs * 16);
    const lr_save_bytes: u32 = if (mode.isSfi()) (if (has_calls) 8 else 0) else if (has_calls) 16 else 0;
    const locals_base: u32 = outgoing_bytes + lr_save_bytes + callee_save_bytes;
    const spills_base: u32 = alignUp(locals_base + local_bytes, 8);
    const raw_frame_size: u32 = alignUp(spills_base + spill_count * 8, 16);
    // In `sc_sfi_guard4g`, `sub sp, sp, #frame` must be a single instruction (`<= 4080`, or 4096-multiple).
    const frame_size: u32 = if (mode == .sc_sfi_guard4g and raw_frame_size > 4080)
        alignUp(raw_frame_size, 4096)
    else
        raw_frame_size;
    // Native SP adjustments encode two 12-bit chunks. SFI fuel and IXTV1 still bound frames to 16 bits.
    if (frame_size > std.math.maxInt(u24) or (mode.isSfi() and frame_size > std.math.maxInt(u16))) return error.FrameTooLarge;

    // Finalize concrete SP-relative offsets for stack objects & spills.
    for (stack_obj_rel.items) |obj| {
        locs[obj.vreg] = .{ .tag = .stack_obj, .val = locals_base + obj.rel_off };
    }
    for (0..n_insts) |i| {
        if (locs[i].tag == .spill) {
            locs[i].val += spills_base;
        }
    }

    // ------------------------------------------------------------------------
    // Step 3: Emit Prologue
    // ------------------------------------------------------------------------
    if (mode.isSfi()) {
        // Strict SFI (IX-7 / SC-22): never write x18 (Darwin platform reg) or x29 (FP).
        if (mode == .sfi_aarch64_v1) {
            try code.append(allocator, enc.BTI_C);
        }
        if (frame_size > 0) {
            try emitSubSp(allocator, code, frame_size);
        }
        if (has_calls) {
            // `SAVE = str x30, [sp, #0]` (0xf900_03fe) must sit at pc == 1 for `sc-sfi-verify`.
            try code.append(allocator, enc.str64Imm(LR, SP, 0));
        }
        for (0..saved_callee_len) |ci| {
            const off_words: u12 = @intCast((lr_save_bytes + ci * 8) / 8);
            try code.append(allocator, enc.str64Imm(saved_callee[ci], SP, off_words));
        }
    } else {
        if (frame_size != 0) try emitSubSp(allocator, code, frame_size);
        if (has_calls) {
            try code.append(allocator, enc.stp64(FP, LR, SP, @intCast(outgoing_bytes / 8)));
            try code.append(allocator, enc.addImm(FP, SP, @intCast(outgoing_bytes), false));
        }

        var p_idx: usize = 0;
        while (p_idx < saved_callee_len) : (p_idx += 2) {
            const r1 = saved_callee[p_idx];
            const r2 = if (p_idx + 1 < saved_callee_len) saved_callee[p_idx + 1] else XZR;
            const off_words: i7 = @intCast((outgoing_bytes + lr_save_bytes + (p_idx / 2) * 16) / 8);
            try code.append(allocator, enc.stp64(r1, r2, SP, off_words));
        }
    }

    var entry_moves: std.ArrayListUnmanaged(Move) = .empty;
    // Move incoming AAPCS64 parameters (x0..x7, then caller SP + 8 * (index - 8)) into their allocated locations immediately
    // at function entry before any instruction can clobber `x0..x7`.
    for (0..n_insts) |i| {
        if (ops[i] == .param) {
            const index = auxs[i];
            if (index >= ssa.MAX_PARAMS or (mode.isSfi() and index >= 8)) return error.TooManyCallArgs;
            if (index >= 8) {
                try entry_moves.append(scratch, .{
                    .dst = locs[i],
                    .src = .{ .tag = .spill, .val = frame_size + (index - 8) * 8 },
                });
                continue;
            }
            const p_reg: u5 = @intCast(index);
            if (mode.isSfi()) {
                try emitStoreToLoc(allocator, code, locs[i], p_reg);
            } else if (locs[i].tag != .reg or locs[i].val != p_reg) {
                try entry_moves.append(scratch, .{ .dst = locs[i], .src = .{ .tag = .reg, .val = p_reg } });
            }
        }
    }
    if (mode == .native) try emitParallelMoves(allocator, code, func, mode, entry_moves.items);

    // ------------------------------------------------------------------------
    // Step 4: Emit Blocks & Instructions
    // ------------------------------------------------------------------------
    const block_word_off = try scratch.alloc(u32, n_blocks);
    @memset(block_word_off, 0);

    var branch_patches: std.ArrayListUnmanaged(BranchPatch) = .empty;
    const dom = if (mode.isSfi()) try @import("../ir/opt.zig").computeDominators(scratch, func) else null;
    var div_trap_patches: std.ArrayListUnmanaged(u32) = .empty;
    var fuel_trap_patches: std.ArrayListUnmanaged(u32) = .empty;
    var phi_moves: std.ArrayListUnmanaged(Move) = .empty;

    for (func.blocks.items, 0..) |blk, b_idx_usize| {
        const b_idx: BlockId = @intCast(b_idx_usize);
        block_word_off[b_idx] = @intCast(code.items.len);

        var i: u32 = blk.inst_start + 1;
        while (i < blk.inst_end) : (i += 1) {
            const op = ops[i];
            const dst = locs[i];
            if (mode == .native and (op == .shl or op == .lsr) and use_count[i] == 1) fuse: {
                // Rematerialized constants emit no code and cannot overwrite either input.
                var second = i + 1;
                while (second < blk.inst_end and locs[second].tag == .remat) second += 1;
                if (second >= blk.inst_end or use_count[second] != 1) break :fuse;
                const left = if (op == .shl) i else second;
                const right = if (op == .lsr) i else second;
                if (ops[left] != .shl or ops[right] != .lsr) break :fuse;
                var join = second + 1;
                while (join < blk.inst_end and locs[join].tag == .remat) join += 1;
                if (join >= blk.inst_end or ops[join] != .bit_or) break :fuse;
                if (!((lhss[join] == left and rhss[join] == right) or
                    (lhss[join] == right and rhss[join] == left))) break :fuse;
                if (ops[rhss[left]] != .const_u64 or ops[rhss[right]] != .const_u64) break :fuse;
                const k = func.constValueAt(rhss[right]);
                if (k == 0 or k >= 64 or func.constValueAt(rhss[left]) != 64 - k) break :fuse;
                const hi = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[left]], SCR0);
                const lo = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[right]], SCR1);
                const rd = dstRegOr(locs[join], SCR0);
                try code.append(allocator, enc.extrReg(rd, hi, lo, @intCast(k)));
                try emitStoreToLoc(allocator, code, locs[join], rd);
                i = join;
                continue;
            }
            if (mode == .native and (op == .add or op == .sub) and blk.inst_end - i >= 2) {
                const sub = op == .sub;
                const carry = i + 1;
                const flag_op: Op = if (sub) .subs_b else .adds_c;
                if (ops[carry] == flag_op and lhss[carry] == lhss[i] and rhss[carry] == rhss[i]) {
                    var last = carry;
                    var x: ?ValueId = null;
                    var y: ?ValueId = null;
                    const next = carry + 1;
                    if (use_count[carry] == 1 and next < blk.inst_end and ops[next] == op) {
                        if (rhss[next] == carry or (!sub and lhss[next] == carry)) {
                            x = if (rhss[next] == carry) lhss[next] else rhss[next];
                            last = next;
                        } else if (use_count[next] == 1 and next + 1 < blk.inst_end and ops[next + 1] == op and
                            ((lhss[next + 1] == next and rhss[next + 1] == carry) or
                                (!sub and lhss[next + 1] == carry and rhss[next + 1] == next)))
                        {
                            x = lhss[next];
                            y = rhss[next];
                            last = next + 1;
                        }
                    }

                    // High inputs are live across the low definition (or use
                    // that result itself). Commit it before reusing scratch.
                    // All spill and rematerialization sequences preserve NZCV.
                    const a = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    const b = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR1);
                    const lo = dstRegOr(dst, SCR0);
                    try code.append(allocator, if (sub) enc.subsReg(lo, a, b) else enc.addsReg(lo, a, b));
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, lo);

                    const rx = if (x) |v| try emitLoadFromLoc(allocator, code, func, mode, locs[v], SCR0) else XZR;
                    const ry = if (y) |v| try emitLoadFromLoc(allocator, code, func, mode, locs[v], SCR1) else XZR;
                    const hi = dstRegOr(locs[last], SCR0);
                    if (sub and last == carry) {
                        try code.append(allocator, enc.sbcReg(SCR2, XZR, XZR));
                        try code.append(allocator, enc.subReg(hi, XZR, SCR2));
                    } else {
                        try code.append(allocator, if (sub) enc.sbcReg(hi, rx, ry) else enc.adcReg(hi, rx, ry));
                    }
                    if (locs[last].tag != .reg) try emitStoreToLoc(allocator, code, locs[last], hi);
                    i = last;
                    continue;
                }
            }
            switch (op) {
                .block, .phi, .param, .stack_alloc, .nop => {},
                .atomic_fence => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    try code.append(allocator, enc.dmbIsh());
                },
                .atomic_load, .atomic_store => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    const ptr = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR1);
                    const load = op == .atomic_load;
                    const rt = if (load) dstRegOr(dst, SCR0) else try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR0);
                    try code.append(allocator, switch (func.insts.items(.ty)[i]) {
                        .u64 => if (load) enc.ldar64(rt, ptr) else enc.stlr64(rt, ptr),
                        .u32 => if (load) enc.ldar32(rt, ptr) else enc.stlr32(rt, ptr),
                        .u8 => if (load) enc.ldarb(rt, ptr) else enc.stlrb(rt, ptr),
                        .void, .ptr, .i1 => return error.UnsupportedOp,
                    });
                    if (load and dst.tag != .none) try emitStoreToLoc(allocator, code, dst, rt);
                },
                .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    // x0 address, x1 operand/expected, x2 replacement, x3 old value, w4 status.
                    const cas = op == .atomic_cas;
                    const ty = func.insts.items(.ty)[i];
                    phi_moves.clearRetainingCapacity();
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 0 }, .src = locs[lhss[i]] });
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 1 }, .src = locs[rhss[i]] });
                    if (cas) try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 2 }, .src = locs[auxs[i]] });
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);
                    if (cas and ty == .u8) try code.append(allocator, enc.andMaskImm(1, 1, 8));
                    const retry = code.items.len;
                    try code.append(allocator, switch (ty) {
                        .u64 => enc.ldaxr64(3, 0),
                        .u32 => enc.ldaxr32(3, 0),
                        .u8 => enc.ldaxrb(3, 0),
                        .void, .ptr, .i1 => return error.UnsupportedOp,
                    });
                    try code.append(allocator, switch (op) {
                        .atomic_cas => if (ty == .u64) enc.cmpReg(3, 1) else enc.cmpWReg(3, 1),
                        .atomic_rmw_add => enc.addReg(2, 3, 1),
                        .atomic_rmw_sub => enc.subReg(2, 3, 1),
                        .atomic_rmw_and => enc.andReg(2, 3, 1),
                        .atomic_rmw_or => enc.orrReg(2, 3, 1),
                        .atomic_rmw_xor => enc.eorReg(2, 3, 1),
                        .atomic_rmw_xchg => enc.movReg(2, 1),
                        else => unreachable,
                    });
                    const mismatch = code.items.len;
                    if (cas) try code.append(allocator, 0);
                    try code.append(allocator, switch (ty) {
                        .u64 => enc.stlxr64(4, 2, 0),
                        .u32 => enc.stlxr32(4, 2, 0),
                        .u8 => enc.stlxrb(4, 2, 0),
                        .void, .ptr, .i1 => unreachable,
                    });
                    try code.append(allocator, enc.cbnzW(4, -@as(i19, @intCast(code.items.len - retry))));
                    if (cas) {
                        try code.append(allocator, enc.b(2));
                        code.items[mismatch] = enc.bCond(.ne, @intCast(code.items.len - mismatch));
                        try code.append(allocator, enc.clrex());
                    }
                    if (dst.tag != .none) try emitStoreToLoc(allocator, code, dst, 3);
                },

                .const_u64 => {
                    if (dst.tag == .remat) continue;
                    const rd = dstRegOr(dst, SCR0);
                    try emitImm64(allocator, code, rd, func.constValueAt(i));
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .fn_ptr => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    const rd = dstRegOr(dst, SCR0);
                    const patch_idx: u32 = @intCast(code.items.len);
                    try code.appendSlice(allocator, &.{ enc.NOP, enc.NOP });
                    try fn_addr_patches.append(patch_allocator, .{ .word_idx = patch_idx, .target_fn = auxs[i], .rd = rd });
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .str_ptr => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    const rd = dstRegOr(dst, SCR0);
                    const patch_idx: u32 = @intCast(code.items.len);
                    try code.appendSlice(allocator, &.{ enc.NOP, enc.NOP });
                    try rodata_patches.append(patch_allocator, .{ .word_idx = patch_idx, .rodata_offset = lhss[i], .rd = rd });
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .global_addr, .extern_addr => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    const rd = dstRegOr(dst, SCR0);
                    const patch_idx: u32 = @intCast(code.items.len);
                    try code.appendSlice(allocator, &.{ enc.NOP, enc.NOP, enc.NOP, enc.NOP });
                    if (op == .extern_addr) {
                        try extern_patches.append(allocator, .{ .word_idx = patch_idx, .sym_id = lhss[i], .rd = rd });
                    } else {
                        try global_patches.append(allocator, .{ .word_idx = patch_idx, .offset = lhss[i], .rd = rd });
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .copy => {
                    const src_r = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    try emitStoreToLoc(allocator, code, dst, src_r);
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
                => {
                    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    const rd = dstRegOr(dst, SCR0);
                    const rhs = locs[rhss[i]];
                    if (rhs.tag == .remat) {
                        const imm = func.constValueAt(rhs.val);
                        const shift: u6 = @truncate(imm);
                        const word: ?u32 = switch (op) {
                            .add => if (imm <= 4095) enc.addImm(rd, ra, @intCast(imm), false) else null,
                            .sub => if (imm <= 4095) enc.subImm(rd, ra, @intCast(imm), false) else null,
                            .lsr => if (shift == 0) enc.movReg(rd, ra) else enc.lsrImm(rd, ra, shift),
                            .shl => if (shift == 0) enc.movReg(rd, ra) else enc.lslImm(rd, ra, shift),
                            .asr => if (shift == 0) enc.movReg(rd, ra) else enc.asrImm(rd, ra, shift),
                            .bit_and => if (imm != 0 and imm != std.math.maxInt(u64) and (imm & (imm + 1)) == 0)
                                enc.andMaskImm(rd, ra, @intCast(@ctz(~imm)))
                            else
                                null,
                            else => null,
                        };
                        if (word) |inst| {
                            try code.append(allocator, inst);
                            if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                            continue;
                        }
                    }
                    const rb = try emitLoadFromLoc(allocator, code, func, mode, rhs, SCR1);
                    if ((op == .udiv or op == .sdiv or op == .urem) and
                        (ops[rhss[i]] != .const_u64 or func.constValueAt(rhss[i]) == 0))
                    {
                        if (mode == .sc_sfi_guard4g) {
                            try code.append(allocator, enc.cbnz(rb, 3));
                            try code.append(allocator, enc.movz(0, 0, 0));
                            try div_trap_patches.append(scratch, @intCast(code.items.len));
                            try code.append(allocator, enc.NOP);
                        } else {
                            try code.append(allocator, enc.cbnz(rb, 2));
                            try code.append(allocator, enc.brk(2));
                        }
                    }
                    switch (op) {
                        .add => try code.append(allocator, enc.addReg(rd, ra, rb)),
                        .sub => try code.append(allocator, enc.subReg(rd, ra, rb)),
                        .umulh => try code.append(allocator, enc.umulhReg(rd, ra, rb)),
                        .adds_c => {
                            try code.append(allocator, enc.addsReg(SCR2, ra, rb));
                            try code.append(allocator, enc.adcsReg(rd, XZR, XZR));
                        },
                        .subs_b => {
                            try code.append(allocator, enc.subsReg(SCR2, ra, rb));
                            try code.append(allocator, enc.sbcsReg(SCR2, XZR, XZR));
                            try code.append(allocator, enc.subReg(rd, XZR, SCR2));
                        },
                        .mul => try code.append(allocator, enc.mulReg(rd, ra, rb)),
                        .udiv => try code.append(allocator, enc.udivReg(rd, ra, rb)),
                        .sdiv => try code.append(allocator, enc.sdivReg(rd, ra, rb)),
                        .urem => {
                            // q = udiv(a, b); rd = a - q * b
                            try code.append(allocator, enc.udivReg(SCR2, ra, rb));
                            try code.append(allocator, enc.msubReg(rd, SCR2, rb, ra));
                        },
                        .bit_and => try code.append(allocator, enc.andReg(rd, ra, rb)),
                        .bit_or => try code.append(allocator, enc.orrReg(rd, ra, rb)),
                        .bit_xor => try code.append(allocator, enc.eorReg(rd, ra, rb)),
                        .shl => try code.append(allocator, enc.lslvReg(rd, ra, rb)),
                        .lsr => try code.append(allocator, enc.lsrvReg(rd, ra, rb)),
                        .asr => try code.append(allocator, enc.asrvReg(rd, ra, rb)),
                        else => unreachable,
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {
                    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    const rhs = locs[rhss[i]];
                    const rd = dstRegOr(dst, SCR0);
                    const cond: Cond = switch (op) {
                        .cmp_eq => .eq,
                        .cmp_ne => .ne,
                        .cmp_lt => .lt,
                        .cmp_le => .le,
                        .cmp_ult => .cc,
                        .cmp_ule => .ls,
                        else => unreachable,
                    };
                    if (rhs.tag == .remat and func.constValueAt(rhs.val) <= 4095) {
                        try code.append(allocator, enc.cmpImm(ra, @intCast(func.constValueAt(rhs.val))));
                    } else {
                        const rb = try emitLoadFromLoc(allocator, code, func, mode, rhs, SCR1);
                        try code.append(allocator, enc.cmpReg(ra, rb));
                    }
                    if (mode == .sc_sfi_guard4g) {
                        // `sc-sfi-verify` whitelists `movz` + `b.cond` (does not whitelist `cset`).
                        try code.append(allocator, enc.movz(rd, 1, 0));
                        try code.append(allocator, enc.bCond(cond, 2));
                        try code.append(allocator, enc.movz(rd, 0, 0));
                    } else {
                        try code.append(allocator, enc.cset(rd, cond));
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .fadd, .fsub, .fmul, .fdiv => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    const rb = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR1);
                    const rd = dstRegOr(dst, SCR0);
                    try code.append(allocator, enc.fmovGprToD(0, ra));
                    try code.append(allocator, enc.fmovGprToD(1, rb));
                    switch (op) {
                        .fadd => try code.append(allocator, enc.faddD(0, 0, 1)),
                        .fsub => try code.append(allocator, enc.fsubD(0, 0, 1)),
                        .fmul => try code.append(allocator, enc.fmulD(0, 0, 1)),
                        .fdiv => try code.append(allocator, enc.fdivD(0, 0, 1)),
                        else => unreachable,
                    }
                    try code.append(allocator, enc.fmovDToGpr(rd, 0));
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    const rb = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR1);
                    const rd = dstRegOr(dst, SCR0);
                    const cond: Cond = switch (op) {
                        .fcmp_eq => .eq,
                        .fcmp_ne => .ne,
                        .fcmp_lt => .mi,
                        .fcmp_le => .ls,
                        else => unreachable,
                    };
                    try code.append(allocator, enc.fmovGprToD(0, ra));
                    try code.append(allocator, enc.fmovGprToD(1, rb));
                    try code.append(allocator, enc.fcmpD(0, 1));
                    try code.append(allocator, enc.cset(rd, cond));
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    const rd = dstRegOr(dst, SCR0);
                    switch (op) {
                        .fneg => {
                            try code.append(allocator, enc.fmovGprToD(0, ra));
                            try code.append(allocator, enc.fnegD(0, 0));
                            try code.append(allocator, enc.fmovDToGpr(rd, 0));
                        },
                        .fsqrt => {
                            try code.append(allocator, enc.fmovGprToD(0, ra));
                            try code.append(allocator, enc.fsqrtD(0, 0));
                            try code.append(allocator, enc.fmovDToGpr(rd, 0));
                        },
                        .u64_to_f64 => {
                            try code.append(allocator, enc.ucvtfD(0, ra));
                            try code.append(allocator, enc.fmovDToGpr(rd, 0));
                        },
                        .i64_to_f64 => {
                            try code.append(allocator, enc.scvtfD(0, ra));
                            try code.append(allocator, enc.fmovDToGpr(rd, 0));
                        },
                        .f64_to_u64 => {
                            try code.append(allocator, enc.fmovGprToD(0, ra));
                            try code.append(allocator, enc.fcvtzuD(rd, 0));
                        },
                        .f64_to_i64 => {
                            try code.append(allocator, enc.fmovGprToD(0, ra));
                            try code.append(allocator, enc.fcvtzsD(rd, 0));
                        },
                        else => unreachable,
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .select => {
                    // Load true/false arms BEFORE condition so a large-offset spill reload of
                    // `rt`/`rf` (which uses SCR2 as address scratch) can never clobber `rc` in SCR2.
                    const rt = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR0);
                    const rf = try emitLoadFromLoc(allocator, code, func, mode, locs[auxs[i]], SCR1);
                    const rc = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR2);
                    const rd = dstRegOr(dst, SCR0);
                    if (mode == .sc_sfi_guard4g) {
                        try code.append(allocator, enc.cbnz(rc, 3));
                        try code.append(allocator, enc.movReg(rd, rf));
                        try code.append(allocator, enc.b(2));
                        try code.append(allocator, enc.movReg(rd, rt));
                    } else {
                        try code.append(allocator, enc.cmpImm(rc, 0));
                        try code.append(allocator, enc.csel(rd, rt, rf, .ne));
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .gep => {
                    const rbase = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    const ridx = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR1);
                    const scale = auxs[i];
                    const rd = dstRegOr(dst, SCR0);
                    switch (scale) {
                        1 => try code.append(allocator, enc.addReg(rd, rbase, ridx)),
                        2 => try code.append(allocator, enc.addRegLsl(rd, rbase, ridx, 1)),
                        4 => try code.append(allocator, enc.addRegLsl(rd, rbase, ridx, 2)),
                        8 => try code.append(allocator, enc.addRegLsl(rd, rbase, ridx, 3)),
                        else => {
                            try emitImm64(allocator, code, SCR2, scale);
                            try code.append(allocator, enc.mulReg(SCR2, ridx, SCR2));
                            try code.append(allocator, enc.addReg(rd, rbase, SCR2));
                        },
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .load8, .load32, .load64 => {
                    const ptr_loc = locs[lhss[i]];
                    if (mode.isSfi() and ptr_loc.tag != .stack_obj) {
                        return error.UnconfinedMemForbiddenInSfi;
                    }
                    const off = rhss[i];
                    const total_off = try memoryOffset(mode, op, ptr_loc, off, lhss[lhss[i]], locals_base, spills_base, frame_size);
                    if (mode == .native and op == .load64 and i + 1 < blk.inst_end and
                        ops[i + 1] == .load64 and lhss[i + 1] == lhss[i] and rhss[i + 1] == off + 8 and
                        dst.tag == .reg and locs[i + 1].tag == .reg and dst.val != locs[i + 1].val and
                        (total_off & 7) == 0 and (total_off >> 3) <= 63)
                    {
                        const base_reg: u5 = if (ptr_loc.tag == .stack_obj) SP else try emitLoadFromLoc(allocator, code, func, mode, ptr_loc, SCR1);
                        try code.append(allocator, enc.ldp64(@intCast(dst.val), @intCast(locs[i + 1].val), base_reg, @intCast(total_off >> 3)));
                        i += 1;
                        continue;
                    }
                    const rd = dstRegOr(dst, SCR0);
                    const base_reg: u5 = if (ptr_loc.tag == .stack_obj) SP else try emitLoadFromLoc(allocator, code, func, mode, ptr_loc, SCR1);
                    try emitLoadMem(allocator, code, op, rd, base_reg, total_off);
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .store8, .store32, .store64 => {
                    const ptr_loc = locs[lhss[i]];
                    if (mode.isSfi() and ptr_loc.tag != .stack_obj) {
                        return error.UnconfinedMemForbiddenInSfi;
                    }
                    const off = auxs[i];
                    const total_off = try memoryOffset(mode, op, ptr_loc, off, lhss[lhss[i]], locals_base, spills_base, frame_size);
                    if (mode == .native and op == .store64 and i + 1 < blk.inst_end and
                        ops[i + 1] == .store64 and lhss[i + 1] == lhss[i] and auxs[i + 1] == off + 8 and
                        locs[rhss[i]].tag == .reg and locs[rhss[i + 1]].tag == .reg and
                        (total_off & 7) == 0 and (total_off >> 3) <= 63)
                    {
                        const base_reg: u5 = if (ptr_loc.tag == .stack_obj) SP else try emitLoadFromLoc(allocator, code, func, mode, ptr_loc, SCR1);
                        try code.append(allocator, enc.stp64(@intCast(locs[rhss[i]].val), @intCast(locs[rhss[i + 1]].val), base_reg, @intCast(total_off >> 3)));
                        i += 1;
                        continue;
                    }
                    const val_reg = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR0);
                    const base_reg: u5 = if (ptr_loc.tag == .stack_obj) SP else try emitLoadFromLoc(allocator, code, func, mode, ptr_loc, SCR1);
                    try emitStoreMem(allocator, code, op, val_reg, base_reg, total_off);
                },
                .sfi_load8, .sfi_load64 => {
                    const ridx = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR1);
                    const rd = dstRegOr(dst, SCR0);
                    if (op == .sfi_load8) {
                        try code.append(allocator, enc.sfiLdrbUxtw(rd, ridx));
                    } else {
                        try code.append(allocator, enc.sfiLdr64Uxtw(rd, ridx));
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .sfi_store8, .sfi_store64 => {
                    const ridx = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR1);
                    const rval = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR0);
                    if (op == .sfi_store8) {
                        try code.append(allocator, enc.sfiStrbUxtw(rval, ridx));
                    } else {
                        try code.append(allocator, enc.sfiStr64Uxtw(rval, ridx));
                    }
                },
                .call, .call_indirect => {
                    if (op == .call_indirect and mode.isSfi()) return error.UnsupportedOp;
                    const args = func.callArgsOf(i);
                    if (mode.isSfi()) {
                        // Charge x27 fuel proportional to stack frame size (1 unit per 16 bytes)
                        // so recursive calls cannot exhaust the stack before fuel runs out.
                        const call_fuel: u12 = @intCast(@max(@as(u32, 1), @min(@as(u32, 4095), frame_size >> 4)));
                        try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, call_fuel);
                    }
                    // Store overflow arguments before shuffling registers. These slots are
                    // disjoint from all sources and this keeps x17 free for indirect calls.
                    const register_count = @min(args.len, 8);
                    for (args[register_count..], 0..) |a, slot| {
                        const src = try emitLoadFromLoc(allocator, code, func, mode, locs[a], SCR0);
                        try code.append(allocator, enc.str64Imm(src, SP, @intCast(slot)));
                    }
                    phi_moves.clearRetainingCapacity();
                    for (args[0..register_count], 0..) |a, ai| {
                        try phi_moves.append(scratch, .{
                            .dst = .{ .tag = .reg, .val = @intCast(ai) },
                            .src = locs[a],
                        });
                    }
                    if (op == .call_indirect) {
                        try phi_moves.append(scratch, .{
                            .dst = .{ .tag = .reg, .val = SCR1 },
                            .src = locs[auxs[i]],
                        });
                    }
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);
                    if (op == .call_indirect) {
                        try code.append(allocator, enc.blr(SCR1));
                    } else {
                        const patch_idx: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try call_patches.append(patch_allocator, .{ .word_idx = patch_idx, .callee = auxs[i] });
                    }

                    if (dst.tag != .none) {
                        try emitStoreToLoc(allocator, code, dst, 0);
                    }
                },
                .syscall => {
                    if (mode.isSfi()) return error.SyscallForbiddenInSfi;
                    const args = func.callArgsOf(i);
                    if (args.len > 6) return error.TooManyCallArgs;
                    phi_moves.clearRetainingCapacity();
                    for (args, 0..) |a, ai| {
                        try phi_moves.append(scratch, .{
                            .dst = .{ .tag = .reg, .val = @intCast(ai) },
                            .src = locs[a],
                        });
                    }
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);
                    // Darwin uses negative trap numbers for Mach and positive
                    // syscall numbers for BSD. SSA stores the low 32 bits.
                    const trap: i32 = @bitCast(auxs[i]);
                    try emitImm64(allocator, code, 16, @bitCast(@as(i64, trap)));
                    try code.append(allocator, enc.svc(0x80));
                    if (trap < 0) {
                        // Mach returns its result directly, without BSD carry.
                        if (dst.tag != .none) try emitStoreToLoc(allocator, code, dst, 0);
                        continue;
                    }
                    // Darwin returns positive errno with carry set.
                    // fork marks the child in x1. pipe returns a pair in
                    // x0/x1, packed low/high for the scalar SSA syscall ABI.
                    // These instructions preserve NZCV for errno handling.
                    if (auxs[i] == 2 or auxs[i] == 42) {
                        try code.append(allocator, enc.bCond(.cs, 3));
                        if (auxs[i] == 2) {
                            try code.append(allocator, enc.cbz(1, 2));
                            try code.append(allocator, enc.movReg(0, XZR));
                        } else {
                            try code.append(allocator, enc.lslImm(1, 1, 32));
                            try code.append(allocator, enc.orrReg(0, 0, 1));
                        }
                    }
                    try code.append(allocator, enc.bCond(.cc, 2));
                    try code.append(allocator, enc.subReg(0, XZR, 0));
                    if (dst.tag != .none) {
                        try emitStoreToLoc(allocator, code, dst, 0);
                    }
                },
                .memchr => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    phi_moves.clearRetainingCapacity();
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 0 }, .src = locs[lhss[i]] });
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 1 }, .src = locs[rhss[i]] });
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 2 }, .src = locs[auxs[i]] });
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);

                    try emitMemchr(allocator, code);
                    if (dst.tag != .none) try emitStoreToLoc(allocator, code, dst, 3);
                },
                .jump => {
                    const target = auxs[i];
                    try collectPhiMoves(scratch, func, b_idx, target, locs, &phi_moves);
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);
                    if (mode.isSfi() and (target <= b_idx or dom.?.dominates(target, b_idx))) {
                        // Place `subs x27, x27, #1; b.lt <exit>` immediately before backward `b`
                        // so `sc-sfi-verify`'s adjacent back-edge guard pattern matches verbatim!
                        try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                    }
                    if (target != b_idx + 1) {
                        const patch_idx: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = patch_idx, .target_block = target, .kind = .b });
                    }
                },
                .branch => {
                    const cond_reg = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR2);
                    const t_blk = rhss[i];
                    const f_blk = auxs[i];

                    // Check whether either edge needs phi moves (handles critical edges cleanly!).
                    var t_moves: std.ArrayListUnmanaged(Move) = .empty;
                    var f_moves: std.ArrayListUnmanaged(Move) = .empty;
                    try collectPhiMoves(scratch, func, b_idx, t_blk, locs, &t_moves);
                    try collectPhiMoves(scratch, func, b_idx, f_blk, locs, &f_moves);

                    // Native functions can exceed the signed 19-bit CBNZ range. Use
                    // the local CBZ skip and two 26-bit B edges even without phi moves.
                    if (mode.isSfi() and t_moves.items.len == 0 and f_moves.items.len == 0) {
                        if (mode.isSfi() and (t_blk <= b_idx or dom.?.dominates(t_blk, b_idx))) {
                            try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                        }
                        const p1: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = p1, .target_block = t_blk, .kind = .cbnz, .rt = cond_reg });
                        if (mode.isSfi() and (f_blk <= b_idx or dom.?.dominates(f_blk, b_idx))) {
                            try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                        }
                        const p2: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = p2, .target_block = f_blk, .kind = .b });
                    } else {
                        // cbz cond_reg, .false_edge
                        const skip_true_idx: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try emitParallelMoves(allocator, code, func, mode, t_moves.items);
                        if (mode.isSfi() and (t_blk <= b_idx or dom.?.dominates(t_blk, b_idx))) {
                            try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                        }
                        const pt: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = pt, .target_block = t_blk, .kind = .b });

                        // .false_edge:
                        const false_edge_idx: u32 = @intCast(code.items.len);
                        const skip_delta: i64 = @as(i64, false_edge_idx) - @as(i64, skip_true_idx);
                        code.items[skip_true_idx] = enc.cbz(cond_reg, @intCast(skip_delta));
                        try emitParallelMoves(allocator, code, func, mode, f_moves.items);
                        if (mode.isSfi() and (f_blk <= b_idx or dom.?.dominates(f_blk, b_idx))) {
                            try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                        }
                        const pf: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = pf, .target_block = f_blk, .kind = .b });
                    }
                },
                .ret => {
                    if (lhss[i] != NONE) {
                        const rret = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], 0);
                        if (rret != 0) try code.append(allocator, enc.movReg(0, rret));
                    }
                    if (mode.isSfi()) {
                        for (0..saved_callee_len) |ci| {
                            const off_words: u12 = @intCast((lr_save_bytes + ci * 8) / 8);
                            try code.append(allocator, enc.ldr64Imm(saved_callee[ci], SP, off_words));
                        }
                        if (has_calls) {
                            try code.append(allocator, enc.ldr64Imm(LR, SP, 0));
                        }
                        if (frame_size > 0) {
                            try emitAddSp(allocator, code, frame_size);
                        }
                        try code.append(allocator, enc.RET);
                    } else {
                        // Emit epilogue: restore callee-saved regs, restore FP/LR, deallocate frame, ret.
                        var rp_idx: usize = 0;
                        while (rp_idx < saved_callee_len) : (rp_idx += 2) {
                            const r1 = saved_callee[rp_idx];
                            const r2 = if (rp_idx + 1 < saved_callee_len) saved_callee[rp_idx + 1] else XZR;
                            const off_words: i7 = @intCast((outgoing_bytes + lr_save_bytes + (rp_idx / 2) * 16) / 8);
                            try code.append(allocator, enc.ldp64(r1, r2, SP, off_words));
                        }
                        if (has_calls) try code.append(allocator, enc.ldp64(FP, LR, SP, @intCast(outgoing_bytes / 8)));
                        if (frame_size != 0) try emitAddSp(allocator, code, frame_size);
                        try code.append(allocator, enc.RET);
                    }
                },
            }
        }
    }

    // Guard4g division failures share the verifier-compatible fuel exit.
    if (fuel_trap_patches.items.len > 0 or div_trap_patches.items.len > 0) {
        const trap_word: u32 = @intCast(code.items.len);
        if (mode == .sc_sfi_guard4g) {
            // Clean `sc-sfi-verify` exit sequence: `[ldr x30, [sp, #0];] [add sp, sp, #frame;] ret`.
            if (has_calls) {
                try code.append(allocator, enc.ldr64Imm(LR, SP, 0));
            }
            if (frame_size > 0) {
                try emitAddSp(allocator, code, frame_size);
            }
            try code.append(allocator, enc.RET);
        } else {
            try code.append(allocator, enc.brk(1));
        }
        for (div_trap_patches.items) |patch| {
            const delta = std.math.cast(i26, trap_word - patch) orelse return error.BranchOutOfRange;
            code.items[patch] = enc.b(delta);
        }
        for (fuel_trap_patches.items) |p_idx_w| {
            const delta: i64 = @as(i64, trap_word) - @as(i64, p_idx_w);
            if (delta < std.math.minInt(i19) or delta > std.math.maxInt(i19)) return error.BranchOutOfRange;
            code.items[p_idx_w] = enc.bCond(.lt, @intCast(delta));
        }
    }

    // Patch all intra-function block branches.
    for (branch_patches.items) |bp| {
        const target_word: i64 = block_word_off[bp.target_block];
        const delta: i64 = target_word - @as(i64, bp.word_idx);
        switch (bp.kind) {
            .b => {
                if (delta < std.math.minInt(i26) or delta > std.math.maxInt(i26)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.b(@intCast(delta));
            },
            .b_cond => {
                if (delta < std.math.minInt(i19) or delta > std.math.maxInt(i19)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.bCond(bp.cond, @intCast(delta));
            },
            .cbz => {
                if (delta < std.math.minInt(i19) or delta > std.math.maxInt(i19)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.cbz(bp.rt, @intCast(delta));
            },
            .cbnz => {
                if (delta < std.math.minInt(i19) or delta > std.math.maxInt(i19)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.cbnz(bp.rt, @intCast(delta));
            },
        }
    }
    return frame_size;
}

// ============================================================================
// Emission Helpers
// ============================================================================

inline fn alignUp(val: u32, alignment: u32) u32 {
    return (val + alignment - 1) & ~(alignment - 1);
}

inline fn dstRegOr(loc: Loc, fallback: u5) u5 {
    return if (loc.tag == .reg) @intCast(loc.val) else fallback;
}

fn emitFuelCheck(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), scratch: Allocator, patches: *std.ArrayListUnmanaged(u32), cost: u12) !void {
    // x0 is reserved in SFI. Clear the result before the verifier-required guard pair.
    try code.append(allocator, enc.movz(0, 0, 0));
    try code.append(allocator, enc.subsImm(SFI_FUEL_REG, SFI_FUEL_REG, cost));
    try patches.append(scratch, @intCast(code.items.len));
    try code.append(allocator, enc.NOP);
}

fn emitImm64(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), rd: u5, val: u64) !void {
    if (val == 0) {
        try code.append(allocator, enc.movz(rd, 0, 0));
        return;
    }
    if (val == std.math.maxInt(u64)) {
        try code.append(allocator, enc.movn(rd, 0, 0));
        return;
    }
    var emitted = false;
    inline for (0..4) |hw_usize| {
        const hw: u2 = @intCast(hw_usize);
        const chunk: u16 = @truncate(val >> (@as(u6, hw) * 16));
        if (chunk != 0) {
            if (!emitted) {
                try code.append(allocator, enc.movz(rd, chunk, hw));
                emitted = true;
            } else {
                try code.append(allocator, enc.movk(rd, chunk, hw));
            }
        }
    }
}

fn emitSubSp(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), bytes: u32) !void {
    const hi: u32 = bytes >> 12;
    const lo: u12 = @truncate(bytes);
    if (hi > 0) try code.append(allocator, enc.subImm(SP, SP, @intCast(hi), true));
    if (lo > 0) try code.append(allocator, enc.subImm(SP, SP, lo, false));
}

fn emitAddSp(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), bytes: u32) !void {
    const hi: u32 = bytes >> 12;
    const lo: u12 = @truncate(bytes);
    if (hi > 0) try code.append(allocator, enc.addImm(SP, SP, @intCast(hi), true));
    if (lo > 0) try code.append(allocator, enc.addImm(SP, SP, lo, false));
}

fn memoryOffset(mode: CodegenMode, op: Op, ptr: Loc, off: u32, size: u32, locals: u32, spills: u32, frame: u32) CodegenError!u32 {
    if (ptr.tag != .stack_obj) return off;
    const denied = error.UnconfinedMemForbiddenInSfi;
    const total = std.math.add(u32, ptr.val, off) catch return denied;
    if (!mode.isSfi()) return total;
    const width: u32 = switch (op) {
        .load8, .store8 => 1,
        .load32, .store32 => 4,
        .load64, .store64 => 8,
        else => unreachable,
    };
    if (off > size or width > size - off) return denied;
    const end = std.math.add(u32, total, width) catch return denied;
    if (total < locals or end > spills or end > frame) return denied;
    if (total % width != 0 or total / width > std.math.maxInt(u12)) return denied;
    return total;
}

fn emitLoadFromLoc(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, loc: Loc, scratch: u5) !u5 {
    switch (loc.tag) {
        .reg => return @intCast(loc.val),
        .remat => {
            try emitImm64(allocator, code, scratch, func.constValueAt(loc.val));
            return scratch;
        },
        .spill => {
            try emitLoadMem(allocator, code, .load64, scratch, SP, loc.val);
            return scratch;
        },
        .stack_obj => {
            if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
            try emitAddImmLarge(allocator, code, scratch, SP, loc.val);
            return scratch;
        },
        .none => return error.UnallocatedValue,
    }
}

fn emitStoreToLoc(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), loc: Loc, src_reg: u5) !void {
    switch (loc.tag) {
        .reg => {
            const dst_r: u5 = @intCast(loc.val);
            if (dst_r != src_reg) try code.append(allocator, enc.movReg(dst_r, src_reg));
        },
        .spill => {
            try emitStoreMem(allocator, code, .store64, src_reg, SP, loc.val);
        },
        .remat => unreachable,
        .stack_obj, .none => {},
    }
}

fn emitAddImmLarge(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), rd: u5, rn: u5, imm: u32) !void {
    if (imm <= 4095) {
        try code.append(allocator, enc.addImm(rd, rn, @intCast(imm), false));
    } else {
        const hi: u32 = imm >> 12;
        if (hi > std.math.maxInt(u12)) return error.FrameTooLarge;
        const lo: u12 = @truncate(imm);
        try code.append(allocator, enc.addImm(rd, rn, @intCast(hi), true));
        if (lo > 0) try code.append(allocator, enc.addImm(rd, rd, lo, false));
    }
}

fn emitLoadMem(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), op: Op, rt: u5, base: u5, offset: u32) !void {
    switch (op) {
        .load8 => {
            if (offset <= 4095) {
                try code.append(allocator, enc.ldrbImm(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.ldrbImm(rt, SCR2, 0));
            }
        },
        .load32 => {
            if ((offset & 3) == 0 and (offset >> 2) <= 4095) {
                try code.append(allocator, enc.ldr32Imm(rt, base, @intCast(offset >> 2)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.ldr32Imm(rt, SCR2, 0));
            }
        },
        .load64 => {
            if ((offset & 7) == 0 and (offset >> 3) <= 4095) {
                try code.append(allocator, enc.ldr64Imm(rt, base, @intCast(offset >> 3)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.ldr64Imm(rt, SCR2, 0));
            }
        },
        else => unreachable,
    }
}

fn emitStoreMem(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), op: Op, rt: u5, base: u5, offset: u32) !void {
    switch (op) {
        .store8 => {
            if (offset <= 4095) {
                try code.append(allocator, enc.strbImm(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.strbImm(rt, SCR2, 0));
            }
        },
        .store32 => {
            if ((offset & 3) == 0 and (offset >> 2) <= 4095) {
                try code.append(allocator, enc.str32Imm(rt, base, @intCast(offset >> 2)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.str32Imm(rt, SCR2, 0));
            }
        },
        .store64 => {
            if ((offset & 7) == 0 and (offset >> 3) <= 4095) {
                try code.append(allocator, enc.str64Imm(rt, base, @intCast(offset >> 3)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.str64Imm(rt, SCR2, 0));
            }
        },
        else => unreachable,
    }
}

fn collectPhiMoves(
    allocator: Allocator,
    func: *const Function,
    pred_blk: BlockId,
    target_blk: BlockId,
    locs: []const Loc,
    out: *std.ArrayListUnmanaged(Move),
) !void {
    out.clearRetainingCapacity();
    const blk = func.blocks.items[target_blk];
    const ops = func.insts.items(.op);
    var i: u32 = blk.inst_start + 1;
    while (i < blk.inst_end and ops[i] == .phi) : (i += 1) {
        const dst = locs[i];
        if (dst.tag == .none) continue;
        for (func.phiArgsOf(i)) |inc| {
            if (inc.block == pred_blk) {
                const src = locs[inc.value];
                if (dst.tag != src.tag or dst.val != src.val) {
                    try out.append(allocator, .{ .dst = dst, .src = src });
                }
                break;
            }
        }
    }
}

/// Resolves simultaneous register/stack parallel moves (including cycles like `(a, b) = (b, a)`).
fn emitParallelMoves(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, moves_in: []const Move) !void {
    if (moves_in.len == 0) return;

    var pending: std.ArrayListUnmanaged(Move) = .empty;
    defer pending.deinit(allocator);
    try pending.appendSlice(allocator, moves_in);

    // Register-only destinations can load spills directly. Keep x17 intact
    // for BLR even when a later argument cycle needs a temporary.
    const cycle_reg: u5 = for (moves_in) |m| {
        if (m.dst.tag != .reg) break SCR1;
    } else SCR0;

    while (pending.items.len > 0) {
        // Find a move whose `dst` is not read as `src` by any remaining pending move.
        var ready_idx: ?usize = null;
        for (pending.items, 0..) |m, idx| {
            var blocked = false;
            for (pending.items) |other| {
                if (other.src.tag == m.dst.tag and other.src.val == m.dst.val) {
                    blocked = true;
                    break;
                }
            }
            if (!blocked) {
                ready_idx = idx;
                break;
            }
        }

        if (ready_idx) |idx| {
            const m = pending.swapRemove(idx);
            const r = try emitLoadFromLoc(allocator, code, func, mode, m.src, dstRegOr(m.dst, SCR0));
            try emitStoreToLoc(allocator, code, m.dst, r);
        } else {
            // Save one source and redirect all reads of it.
            const saved_src = pending.items[0].src;
            const r = try emitLoadFromLoc(allocator, code, func, mode, saved_src, cycle_reg);
            if (r != cycle_reg) try code.append(allocator, enc.movReg(cycle_reg, r));
            for (pending.items) |*m| {
                if (m.src.tag == saved_src.tag and m.src.val == saved_src.val) {
                    m.src = .{ .tag = .reg, .val = cycle_reg };
                }
            }
        }
    }
}

test "native parallel emission preserves function order and fuses carry and immediate masks" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    for (0..12) |i| {
        var b = try ssa.SsaBuilder.init(a, "carry", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        const lo = try b.add(x, y);
        const carry = try b.addsC(x, y);
        const hi = try b.add(z, carry);
        const sum = try b.add(lo, hi);
        const mask = try b.constU64((@as(u64, 1) << @intCast(i + 1)) - 1);
        try b.ret(try b.bitAnd(sum, mask));
        _ = try module.addFunction(a, try b.finish());
    }
    var first = try compileModule(a, &module, .native);
    defer first.deinit(a);
    var second = try compileModule(a, &module, .native);
    defer second.deinit(a);
    try std.testing.expectEqualSlices(u32, first.words.items, second.words.items);
    const offsets = first.fn_byte_offsets.items;
    for (offsets, 0..) |start, i| {
        const end = if (i + 1 < offsets.len) offsets[i + 1] / 4 else first.code_words;
        var adc_count: usize = 0;
        var mask_count: usize = 0;
        for (first.words.items[start / 4 .. end]) |word| {
            if (word & 0xffe0_fc00 == 0x9a00_0000) adc_count += 1;
            if (word >> 10 == (0x9240_0000 >> 10) + i) mask_count += 1;
        }
        try std.testing.expectEqual(@as(usize, 1), adc_count);
        try std.testing.expectEqual(@as(usize, 1), mask_count);
    }
}

test "native frameless leaves extract across two registers in either shift order" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    for ([_]bool{ false, true }) |reverse| {
        var b = try ssa.SsaBuilder.init(a, "extract", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const hi = try b.param(0);
        const lo = try b.param(1);
        const first = if (reverse) try b.lsr(lo, try b.constU64(51)) else try b.shl(hi, try b.constU64(13));
        const second = if (reverse) try b.shl(hi, try b.constU64(13)) else try b.lsr(lo, try b.constU64(51));
        try b.ret(try b.bitOr(second, first));
        _ = try module.addFunction(a, try b.finish());
    }
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    for (out.fn_byte_offsets.items, out.fn_frame_sizes.items) |offset, frame| {
        try std.testing.expectEqual(@as(u32, 0), frame);
        // Two entry moves, then EXTR Xd, X9, X10, #51.
        try std.testing.expectEqual(@as(u32, 0x93ca_cd20), out.words.items[offset / 4 + 2] & 0xffff_ffe0);
    }
}

test "native frames beyond 64 KiB preserve both SP immediate chunks and SFI limits" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "wide_frame", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const ptr = try b.stackAlloc(65552, 16);
    try b.store64(ptr, try b.constU64(42), 65536);
    try b.ret(try b.load64(ptr, 65536));
    _ = try module.addFunction(a, try b.finish());

    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    try std.testing.expectEqual(@as(u32, 65552), out.fn_frame_sizes.items[0]);
    const words = out.words.items;
    try std.testing.expectEqualSlices(u32, &.{ enc.subImm(SP, SP, 16, true), enc.subImm(SP, SP, 16, false) }, words[0..2]);
    try std.testing.expect(std.mem.indexOf(u32, words, &.{ enc.addImm(SP, SP, 16, true), enc.addImm(SP, SP, 16, false) }) != null);
    try std.testing.expectError(error.FrameTooLarge, compileModule(a, &module, .sc_sfi_guard4g));
}

test "native conditional branches use full-range block edges even without phi moves" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "branch", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const yes = try b.createBlock();
    const no = try b.createBlock();
    try b.branch(try b.param(0), yes, no);
    b.switchToBlock(yes);
    try b.ret(try b.constU64(1));
    b.switchToBlock(no);
    try b.ret(try b.constU64(0));
    _ = try module.addFunction(a, try b.finish());
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    const words = out.words.items;
    for (words, 0..) |word, i| {
        if (word & ~@as(u32, 31) != enc.cbz(0, 2)) continue;
        try std.testing.expectEqual(enc.b(2), words[i + 1]);
        try std.testing.expectEqual(enc.b(0), words[i + 2] & 0xfc00_0000);
        return;
    }
    return error.MissingLocalBranch;
}

fn emitMemchr(allocator: Allocator, code: *std.ArrayListUnmanaged(u32)) !void {
    try code.appendSlice(allocator, &.{
        enc.andByteW(1, 1),
        enc.movReg(3, 0),
        enc.movReg(4, 2),
        enc.dup16B(4, 1),
    });
    var hits: [2]usize = undefined;
    inline for (.{ 64, 16 }, 0..) |width, idx| {
        const scan = code.items.len;
        try code.append(allocator, enc.cmpImm(4, width));
        const tail = code.items.len;
        try code.append(allocator, enc.NOP);
        if (width == 64) try code.append(allocator, enc.prfm(enc.PLDL1STRM, 3, 64));
        inline for (0..width / 16) |v| try code.append(allocator, enc.ldrQ(v, 3, v));
        inline for (0..width / 16) |v| try code.append(allocator, enc.cmeq16B(v, v, 4));
        if (width == 64) try code.appendSlice(allocator, &.{
            enc.orr16B(6, 0, 1),
            enc.orr16B(7, 2, 3),
            enc.orr16B(6, 6, 7),
        });
        try code.append(allocator, enc.umaxv16B(7, if (width == 64) 6 else 0));
        try code.append(allocator, enc.umovW_B0(9, 7));
        hits[idx] = code.items.len;
        try code.appendSlice(allocator, &.{
            enc.NOP,
            enc.addImm(3, 3, width, false),
            enc.subImm(4, 4, width, false),
        });
        try code.append(allocator, enc.b(-@as(i26, @intCast(code.items.len - scan))));
        code.items[tail] = enc.bCond(.cc, @intCast(code.items.len - tail));
    }

    const scalar = code.items.len;
    try code.appendSlice(allocator, &.{
        enc.NOP,
        enc.ldrbImm(9, 3, 0),
        enc.cmpWReg(9, 1),
    });
    const found = code.items.len;
    try code.appendSlice(allocator, &.{
        enc.NOP,
        enc.addImm(3, 3, 1, false),
        enc.subImm(4, 4, 1, false),
    });
    try code.append(allocator, enc.b(-@as(i26, @intCast(code.items.len - scalar))));
    code.items[scalar] = enc.cbz(4, @intCast(code.items.len - scalar));
    try code.append(allocator, enc.movn(3, 0, 0));
    const miss = code.items.len;
    try code.append(allocator, enc.NOP);

    // Both reductions prove a nonzero half. A 16-byte hit therefore
    // exits within the first two checks, before touching v1..v3.
    for (hits) |hit| code.items[hit] = enc.cbnzW(9, @intCast(code.items.len - hit));
    var halves: [8]usize = undefined;
    inline for (0..8) |h| {
        if (h != 0) try code.append(allocator, enc.addImm(3, 3, 8, false));
        try code.append(allocator, if (h % 2 == 0) enc.fmovDToGpr(9, h / 2) else enc.umovX_D1(9, h / 2));
        halves[h] = code.items.len;
        try code.append(allocator, enc.NOP);
    }
    for (halves) |half| code.items[half] = enc.cbnz(9, @intCast(code.items.len - half));
    try code.appendSlice(allocator, &.{
        enc.rbit(9, 9),
        enc.clz(9, 9),
        enc.lsrImm(9, 9, 3),
        enc.addReg(3, 3, 9),
    });
    code.items[found] = enc.bCond(.eq, @intCast(code.items.len - found));
    try code.append(allocator, enc.subReg(3, 3, 0));
    code.items[miss] = enc.b(@intCast(code.items.len - miss));
}
