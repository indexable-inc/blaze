//! Bit-exact AArch64 instruction encoders.
const types = @import("types.zig");
pub const Cond = types.Cond;
const SFI_BASE_REG = types.SFI_BASE_REG;
pub const andByteW = TwoRegisters(0x1200_1C00).encode;
pub const andHalfW = TwoRegisters(0x1200_3C00).encode;
pub const dup16B = TwoRegisters(0x4E01_0C00).encode;
pub const umaxv16B = TwoRegisters(0x6E30_A800).encode;
pub const umovW_B0 = TwoRegisters(0x0E01_3C00).encode;
pub const umovX_D1 = TwoRegisters(0x4E18_3C00).encode;
pub const rbit = TwoRegisters(0xDAC0_0000).encode;

pub inline fn rbitW(rd: u5, rn: u5) u32 {
    return rbit(rd, rn) & 0x7FFF_FFFF;
}

pub const rev = TwoRegisters(0xDAC0_0C00).encode;
pub const revW = TwoRegisters(0x5AC0_0800).encode;
pub const rev16W = TwoRegisters(0x5AC0_0400).encode;
pub const clz = TwoRegisters(0xDAC0_1000).encode;

pub inline fn clzW(rd: u5, rn: u5) u32 {
    return clz(rd, rn) & 0x7FFF_FFFF;
}

pub const cnt = TwoRegisters(0xDAC0_1C00).encode;

pub inline fn cntW(rd: u5, rn: u5) u32 {
    return cnt(rd, rn) & 0x7FFF_FFFF;
}

pub const ctz = TwoRegisters(0xDAC0_1800).encode;

pub inline fn ctzW(rd: u5, rn: u5) u32 {
    return ctz(rd, rn) & 0x7FFF_FFFF;
}

pub const abs = TwoRegisters(0xDAC0_2000).encode;

pub inline fn absW(rd: u5, rn: u5) u32 {
    return abs(rd, rn) & 0x7FFF_FFFF;
}

fn ThreeRegisters(comptime opcode: u32) type {
    return struct {
        pub inline fn encode(rd: u5, rn: u5, rm: u5) u32 {
            return opcode | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
        }
    };
}

fn UnsignedOffset(comptime opcode: u32) type {
    return struct {
        pub inline fn encode(rt: u5, rn: u5, offset: u12) u32 {
            return opcode | (@as(u32, offset) << 10) | (@as(u32, rn) << 5) | rt;
        }
    };
}

fn TwoRegisters(comptime opcode: u32) type {
    return struct {
        pub inline fn encode(rd: u5, rn: u5) u32 {
            return opcode | (@as(u32, rn) << 5) | rd;
        }
    };
}

// Both formats use bit 0 of opc for unsigned and bit 1 for minimum.
fn MinMax(comptime opc: u2) type {
    return struct {
        const Imm = if (opc & 1 == 0) i8 else u8;

        inline fn reg(rd: u5, rn: u5, rm: u5) u32 {
            return 0x9AC0_6000 | (@as(u32, rm) << 16) | (@as(u32, opc) << 10) | (@as(u32, rn) << 5) | rd;
        }

        inline fn imm(rd: u5, rn: u5, value: Imm) u32 {
            const bits: u8 = @bitCast(value);
            return 0x91C0_0000 | (@as(u32, opc) << 18) | (@as(u32, bits) << 10) | (@as(u32, rn) << 5) | rd;
        }

        inline fn regW(rd: u5, rn: u5, rm: u5) u32 {
            return reg(rd, rn, rm) & 0x7FFF_FFFF;
        }

        inline fn immW(rd: u5, rn: u5, value: Imm) u32 {
            return imm(rd, rn, value) & 0x7FFF_FFFF;
        }
    };
}

pub const smax = MinMax(0).reg;
pub const umax = MinMax(1).reg;
pub const smin = MinMax(2).reg;
pub const umin = MinMax(3).reg;
pub const smaxImm = MinMax(0).imm;
pub const umaxImm = MinMax(1).imm;
pub const sminImm = MinMax(2).imm;
pub const uminImm = MinMax(3).imm;
pub const sminImmW = MinMax(2).immW;
pub const uminImmW = MinMax(3).immW;

pub inline fn cbnzW(rt: u5, word_delta: i19) u32 {
    return cbnz(rt, word_delta) & 0x7fff_ffff;
}

pub const NOP: u32 = 0xD503_201F;
pub const BTI_C: u32 = 0xD503_245F;
pub const RET = retReg(types.LR);

pub inline fn retReg(rn: u5) u32 {
    return 0xD65F_0000 | (@as(u32, rn) << 5);
}

pub inline fn br(rn: u5) u32 {
    return 0xD61F_0000 | (@as(u32, rn) << 5);
}

pub inline fn brk(imm16: u16) u32 {
    return 0xD420_0000 | (@as(u32, imm16) << 5);
}

pub inline fn svc(imm16: u16) u32 {
    return 0xD400_0001 | (@as(u32, imm16) << 5);
}

pub inline fn extrReg(rd: u5, rn: u5, rm: u5, lsb: u6) u32 {
    return 0x93C0_0000 | (@as(u32, rm) << 16) | (@as(u32, lsb) << 10) | (@as(u32, rn) << 5) | rd;
}

pub inline fn rorW(rd: u5, rn: u5, amount: u5) u32 {
    return 0x1380_0000 | (@as(u32, rn) << 16) | (@as(u32, amount) << 10) | (@as(u32, rn) << 5) | rd;
}

pub inline fn rorvW(rd: u5, rn: u5, rm: u5) u32 {
    return 0x1AC0_2C00 | (@as(u32, rm) << 16) | (@as(u32, rn) << 5) | rd;
}

pub inline fn lsrImm(rd: u5, rn: u5, shift: u6) u32 {
    return 0xD340_FC00 | (@as(u32, shift) << 16) | (@as(u32, rn) << 5) | rd;
}

pub inline fn asrImm(rd: u5, rn: u5, shift: u6) u32 {
    return 0x9340_FC00 | (@as(u32, shift) << 16) | (@as(u32, rn) << 5) | rd;
}

pub inline fn lslImm(rd: u5, rn: u5, shift: u6) u32 {
    return 0xD340_0000 |
        (@as(u32, @as(u6, 0) -% shift) << 16) |
        (@as(u32, 63 - shift) << 10) |
        (@as(u32, rn) << 5) |
        rd;
}

fn atomicFields(width: types.AtomicWidth, rt: u5, rn: u5) u32 {
    return (@as(u32, @backingInt(width)) << 30) | (@as(u32, rn) << 5) | rt;
}

pub inline fn ldar(width: types.AtomicWidth, rt: u5, rn: u5) u32 {
    return 0x08DF_FC00 | atomicFields(width, rt, rn);
}

pub inline fn stlr(width: types.AtomicWidth, rt: u5, rn: u5) u32 {
    return 0x089F_FC00 | atomicFields(width, rt, rn);
}

pub inline fn ldaxr(width: types.AtomicWidth, rt: u5, rn: u5) u32 {
    return 0x085F_FC00 | atomicFields(width, rt, rn);
}

pub inline fn stlxr(width: types.AtomicWidth, rs: u5, rt: u5, rn: u5) u32 {
    return 0x0800_FC00 | (@as(u32, rs) << 16) | atomicFields(width, rt, rn);
}

pub inline fn ldaxp(rt: u5, rt2: u5, rn: u5) u32 {
    return 0xC87F_8000 | (@as(u32, rt2) << 10) | (@as(u32, rn) << 5) | rt;
}

pub inline fn stlxp(rs: u5, rt: u5, rt2: u5, rn: u5) u32 {
    return 0xC820_8000 | (@as(u32, rs) << 16) | (@as(u32, rt2) << 10) | (@as(u32, rn) << 5) | rt;
}

/// Compares where `cond` holds, else makes the flags `nzcv`.
pub inline fn ccmpReg(rn: u5, rm: u5, cond: Cond, nzcv: u4) u32 {
    return 0xFA40_0000 | (@as(u32, rm) << 16) | (@as(u32, @backingInt(cond)) << 12) | (@as(u32, rn) << 5) | nzcv;
}

pub inline fn ccmpImm(rn: u5, imm: u5, cond: Cond, nzcv: u4) u32 {
    return 0xFA40_0800 | (@as(u32, imm) << 16) | (@as(u32, @backingInt(cond)) << 12) | (@as(u32, rn) << 5) | nzcv;
}

pub inline fn clrex() u32 {
    return 0xD503_3F5F;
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

pub const addReg = ThreeRegisters(0x8B00_0000).encode;

pub inline fn addRegLsl(rd: u5, rn: u5, rm: u5, shift: u6) u32 {
    return 0x8B00_0000 | (@as(u32, rm) << 16) | (@as(u32, shift) << 10) | (@as(u32, rn) << 5) | rd;
}

pub const subReg = ThreeRegisters(0xCB00_0000).encode;

pub inline fn addImm(rd: u5, rn: u5, imm12: u12, shift12: bool) u32 {
    const sh: u32 = if (shift12) 1 << 22 else 0;
    return 0x9100_0000 | sh | (@as(u32, imm12) << 10) | (@as(u32, rn) << 5) | rd;
}

pub inline fn subImm(rd: u5, rn: u5, imm12: u12, shift12: bool) u32 {
    const sh: u32 = if (shift12) 1 << 22 else 0;
    return 0xD100_0000 | sh | (@as(u32, imm12) << 10) | (@as(u32, rn) << 5) | rd;
}

pub inline fn addsImm(rd: u5, rn: u5, imm12: u12, shift12: bool) u32 {
    const sh: u32 = if (shift12) 1 << 22 else 0;
    return 0xB100_0000 | sh | (@as(u32, imm12) << 10) | (@as(u32, rn) << 5) | rd;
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

pub const umulhReg = ThreeRegisters(0x9BC0_7C00).encode;
pub const smulhReg = ThreeRegisters(0x9B40_7C00).encode;
pub const addsReg = ThreeRegisters(0xAB00_0000).encode;
pub const adcReg = ThreeRegisters(0x9A00_0000).encode;
pub const sbcReg = ThreeRegisters(0xDA00_0000).encode;
pub const adcsReg = ThreeRegisters(0xBA00_0000).encode;
pub const subsReg = ThreeRegisters(0xEB00_0000).encode;
pub const sbcsReg = ThreeRegisters(0xFA00_0000).encode;

pub inline fn blr(rn: u5) u32 {
    return 0xD63F_0000 | (@as(u32, rn) << 5);
}

pub const mul = mulReg;

pub inline fn mulReg(rd: u5, rn: u5, rm: u5) u32 {
    return maddReg(rd, rn, rm, types.XZR);
}

inline fn multiplyAccumulate(comptime opcode: u32, rd: u5, rn: u5, rm: u5, ra: u5) u32 {
    return opcode | (@as(u32, rm) << 16) | (@as(u32, ra) << 10) | (@as(u32, rn) << 5) | rd;
}

pub inline fn maddReg(rd: u5, rn: u5, rm: u5, ra: u5) u32 {
    return multiplyAccumulate(0x9B00_0000, rd, rn, rm, ra);
}

pub inline fn msubReg(rd: u5, rn: u5, rm: u5, ra: u5) u32 {
    return multiplyAccumulate(0x9B00_8000, rd, rn, rm, ra);
}

pub const udivReg = ThreeRegisters(0x9AC0_0800).encode;
pub const sdivReg = ThreeRegisters(0x9AC0_0C00).encode;
pub const andReg = ThreeRegisters(0x8A00_0000).encode;
pub const orrReg = ThreeRegisters(0xAA00_0000).encode;

pub inline fn mvnReg(rd: u5, rn: u5) u32 {
    return 0xAA20_03E0 | (@as(u32, rn) << 16) | rd;
}

pub const eorReg = ThreeRegisters(0xCA00_0000).encode;
pub const lslvReg = ThreeRegisters(0x9AC0_2000).encode;
pub const lsrvReg = ThreeRegisters(0x9AC0_2400).encode;
pub const asrvReg = ThreeRegisters(0x9AC0_2800).encode;
pub const rorvReg = ThreeRegisters(0x9AC0_2C00).encode;

pub inline fn cset(rd: u5, cond: Cond) u32 {
    const inv: u32 = @backingInt(cond.invert());
    return 0x9A9F_07E0 | (inv << 12) | rd;
}

pub inline fn csel(rd: u5, rn: u5, rm: u5, cond: Cond) u32 {
    return 0x9A80_0000 | (@as(u32, rm) << 16) | (@as(u32, @backingInt(cond)) << 12) | (@as(u32, rn) << 5) | rd;
}

/// `cond ? rn : rm + 1`.
pub inline fn csinc(rd: u5, rn: u5, rm: u5, cond: Cond) u32 {
    return csel(rd, rn, rm, cond) | 0x400;
}

/// `cond ? rn : ~rm`.
pub inline fn csinv(rd: u5, rn: u5, rm: u5, cond: Cond) u32 {
    return csel(rd, rn, rm, cond) | 0x4000_0000;
}

pub inline fn csneg(rd: u5, rn: u5, rm: u5, cond: Cond) u32 {
    return csel(rd, rn, rm, cond) | 0x4000_0400;
}

// Unsigned-offset memory ops
pub const ldrbImm = UnsignedOffset(0x3940_0000).encode;
pub const ldrhImm = UnsignedOffset(0x7940_0000).encode;
pub const strbImm = UnsignedOffset(0x3900_0000).encode;
pub const strhImm = UnsignedOffset(0x7900_0000).encode;
pub const ldr32Imm = UnsignedOffset(0xB940_0000).encode;
pub const str32Imm = UnsignedOffset(0xB900_0000).encode;
pub const ldr64Imm = UnsignedOffset(0xF940_0000).encode;
pub const str64Imm = UnsignedOffset(0xF900_0000).encode;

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

/// Scalar FP arithmetic and compare select single precision with ftype=00.
/// Transfers to and from a GPR also clear sf to select W instead of X.
pub inline fn precision(word: u32, single: bool) u32 {
    return if (single) word & ~@as(u32, 0x8040_0000) else word;
}

pub inline fn fmovGprToD(vd: u5, rn: u5) u32 {
    return 0x9E67_0000 | (@as(u32, rn) << 5) | vd;
}

pub inline fn fmovDToGpr(rd: u5, vn: u5) u32 {
    return 0x9E66_0000 | (@as(u32, vn) << 5) | rd;
}

/// The upper 64 bits of a vector register. The lower ones stay.
pub inline fn fmovGprToHigh(vd: u5, rn: u5) u32 {
    return 0x9EAF_0000 | (@as(u32, rn) << 5) | vd;
}

pub inline fn fmovHighToGpr(rd: u5, vn: u5) u32 {
    return 0x9EAE_0000 | (@as(u32, vn) << 5) | rd;
}

pub inline fn fmovDReg(vd: u5, vn: u5) u32 {
    return 0x1E60_4000 | (@as(u32, vn) << 5) | vd;
}

pub inline fn fmovDImm(vd: u5, imm8: u8) u32 {
    return 0x1E60_1000 | (@as(u32, imm8) << 13) | vd;
}

/// Encodes a representable IEEE-754 float bit pattern as AArch64's 8-bit FP immediate.
/// Single precision requires zero upper bits so the 64-bit constant matches bit-for-bit.
pub fn encodeFpImm8(val: u64, single: bool) ?u8 {
    if (single) {
        if (val >> 32 != 0) return null;
        const bits: u32 = @truncate(val);
        if (bits & 0x7_ffff != 0) return null;
        const top = (bits >> 25) & 0x3f;
        if (top != 0x1f and top != 0x20) return null;
        return @intCast(((bits >> 24) & 0x80) | ((bits >> 23) & 0x40) | ((bits >> 19) & 0x3f));
    }
    if (val & 0xffff_ffff_ffff != 0) return null;
    const top = (val >> 54) & 0x1ff;
    if (top != 0x0ff and top != 0x100) return null;
    return @intCast(((val >> 56) & 0x80) | ((val >> 55) & 0x40) | ((val >> 48) & 0x3f));
}

pub const Precision = enum(u2) { single = 0, double = 1, half = 3 };

pub inline fn fcvt(vd: u5, to: Precision, vn: u5, from: Precision) u32 {
    return 0x1E22_4000 |
        (@as(u32, @backingInt(from)) << 22) |
        (@as(u32, @backingInt(to)) << 15) |
        (@as(u32, vn) << 5) |
        vd;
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

pub inline fn fmaddD(vd: u5, vn: u5, vm: u5, va: u5) u32 {
    return multiplyAccumulate(0x1F40_0000, vd, vn, vm, va);
}

/// Single rounding of Va - Vn * Vm.
pub inline fn fmsubD(vd: u5, vn: u5, vm: u5, va: u5) u32 {
    return multiplyAccumulate(0x1F40_8000, vd, vn, vm, va);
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

// Pair displacements count elements, including for writeback.
fn Pair(comptime opcode: u32) type {
    return struct {
        pub inline fn encode(rt: u5, rt2: u5, rn: u5, offset: i7) u32 {
            const scaled: u32 = @as(u7, @bitCast(offset));
            return opcode | (scaled << 15) | (@as(u32, rt2) << 10) | (@as(u32, rn) << 5) | rt;
        }
    };
}

pub const stp64 = Pair(0xA900_0000).encode;
pub const ldp64 = Pair(0xA940_0000).encode;
pub const stp32 = Pair(0x2900_0000).encode;
pub const ldp32 = Pair(0x2940_0000).encode;
/// The low halves of two vector registers.
pub const stpD = Pair(0x6D00_0000).encode;
pub const ldpD = Pair(0x6D40_0000).encode;

/// The low half of a vector register, at a multiple of 8 bytes.
pub fn strD(t: u5, n: u5, at: u12) u32 {
    return 0xFD00_0000 | @as(u32, at) << 10 | @as(u32, n) << 5 | t;
}

pub fn ldrD(t: u5, n: u5, at: u12) u32 {
    return 0xFD40_0000 | @as(u32, at) << 10 | @as(u32, n) << 5 | t;
}

pub const stpQ = Pair(0xAD00_0000).encode;
pub const ldpQ = Pair(0xAD40_0000).encode;
pub const stpPre = Pair(0xA980_0000).encode;
pub const ldpPost = Pair(0xA8C0_0000).encode;

// Control flow & PC-relative addressing
pub inline fn b(word_delta: i26) u32 {
    const u26_bits: u32 = @as(u26, @bitCast(word_delta));
    return 0x1400_0000 | u26_bits;
}

pub inline fn bl(word_delta: i26) u32 {
    const u26_bits: u32 = @as(u26, @bitCast(word_delta));
    return 0x9400_0000 | u26_bits;
}

/// `word` with another target. Only assembly text jumps to a function. Everything else calls it.
pub inline fn relink(word: u32, word_delta: i26) u32 {
    return if (word >> 26 == 0b000101) b(word_delta) else bl(word_delta);
}

pub inline fn bCond(cond: Cond, word_delta: i19) u32 {
    const u19_bits: u32 = @as(u19, @bitCast(word_delta));
    return 0x5400_0000 | (u19_bits << 5) | @backingInt(cond);
}

pub inline fn bcCond(cond: Cond, word_delta: i19) u32 {
    return bCond(cond, word_delta) | 0x10;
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

/// `word` at address `pc` with its half of the address `target`: see `ssa.Machine.Ref.Part`. Null: it is no
/// instruction that has one, or `target` is too far or not aligned for it.
pub fn half(word: u32, low: bool, pc: u64, target: u64) ?u32 {
    switch (low) {
        false => {
            if (word & 0x9F00_0000 != 0x9000_0000) return null;
            const delta = @as(i64, @intCast(target >> 12)) - @as(i64, @intCast(pc >> 12));
            if (delta < -(1 << 20) or delta >= 1 << 20) return null;
            return adrp(@truncate(word), @intCast(delta));
        },
        true => {
            const rest: u32 = @truncate(target & 0xFFF);
            const scale: u5 = if (word & 0x7FC0_0000 == 0x1100_0000)
                0
            else if (word & 0x3B00_0000 != 0x3900_0000)
                return null
            else if (word & 0x0480_0000 == 0x0480_0000)
                4
            else
                @intCast(word >> 30);
            if (rest & ((@as(u32, 1) << scale) - 1) != 0) return null;
            return word & ~@as(u32, 0xFFF << 10) | (rest >> scale) << 10;
        },
    }
}

pub inline fn adrp(rd: u5, page_delta: i21) u32 {
    const u21_bits: u32 = @as(u21, @bitCast(page_delta));
    const immlo: u32 = u21_bits & 0x3;
    const immhi: u32 = (u21_bits >> 2) & 0x7FFFF;
    return 0x9000_0000 | (immlo << 29) | (immhi << 5) | rd;
}

pub inline fn csetm(rd: u5, cond: Cond) u32 {
    return 0xDA9F_03E0 | (@as(u32, @backingInt(cond.invert())) << 12) | rd;
}

pub const BitRange = struct {
    first: u6,
    last: u6,

    pub fn init(first: u6, width: u7) ?BitRange {
        if (width == 0 or width > 64 - @as(u7, first)) return null;
        return .{ .first = first, .last = @intCast(first + (width - 1)) };
    }
};

/// A range whose first bit comes after its last one means the field that starts at bit 0, moved up over zeros.
pub inline fn ubfx(rd: u5, rn: u5, range: BitRange) u32 {
    return 0xD340_0000 | (@as(u32, range.first) << 16) | (@as(u32, range.last) << 10) | (@as(u32, rn) << 5) | rd;
}

pub inline fn sbfx(rd: u5, rn: u5, range: BitRange) u32 {
    return ubfx(rd, rn, range) & ~@as(u32, 1 << 30);
}

pub const LogicalImm64 = struct {
    n: u1,
    immr: u6,
    imms: u6,

    pub fn lowMask(value: u64) ?LogicalImm64 {
        if (value == 0 or value & (value +% 1) != 0 or value == ~@as(u64, 0)) return null;
        return .{ .n = 1, .immr = 0, .imms = @intCast(@ctz(~value) - 1) };
    }

    inline fn bits(self: LogicalImm64) u32 {
        return (@as(u32, self.n) << 22) | (@as(u32, self.immr) << 16) | (@as(u32, self.imms) << 10);
    }
};

/// The low `size` bytes of `value` in every lane of that size, if one MOVI or MVNI makes them: the same byte
/// everywhere, bytes that are 0 or 255, or one byte of a half or whole word with zeros, or with ones, around it.
pub fn moviSplat(rd: u5, value: u64, size: u7) ?u32 {
    const all: u64 = switch (size) {
        1 => (value & 0xff) * 0x0101_0101_0101_0101,
        2 => (value & 0xffff) * 0x0001_0001_0001_0001,
        4 => (value & 0xffff_ffff) * 0x0000_0001_0000_0001,
        else => value,
    };
    const word = struct {
        fn of(inverted: u1, cmode: u4, byte: u8, to: u5) u32 {
            return 0x4f00_0400 |
                @as(u32, inverted) << 29 |
                @as(u32, byte >> 5) << 16 |
                @as(u32, cmode) << 12 |
                @as(u32, byte & 31) << 5 |
                to;
        }
    }.of;
    const low: u8 = @truncate(all);
    if (all == @as(u64, low) * 0x0101_0101_0101_0101) return word(0, 0xe, low, rd);
    var mask: u8 = 0;
    for (0..8) |i| switch (@as(u8, @truncate(all >> @intCast(8 * i)))) {
        0 => {},
        0xff => mask |= @as(u8, 1) << @intCast(i),
        else => break,
    } else return word(1, 0xe, mask, rd);
    for ([_]u64{ all, ~all }, 0..) |x, inverted| {
        const whole: u32 = @truncate(x);
        if (x >> 32 != whole) return null;
        for (0..4) |i| if (whole & ~(@as(u32, 0xff) << @intCast(8 * i)) == 0)
            return word(@intCast(inverted), @intCast(2 * i), @truncate(whole >> @intCast(8 * i)), rd);
        const lane: u16 = @truncate(x);
        if (whole >> 16 == lane) for (0..2) |i| if (lane & ~(@as(u16, 0xff) << @intCast(8 * i)) == 0)
            return word(@intCast(inverted), @intCast(8 + 2 * i), @truncate(lane >> @intCast(8 * i)), rd);
    }
    return null;
}

pub fn encodeLogicalImm64(val: u64) ?LogicalImm64 {
    const std = @import("std");
    // Rotate the first circular run to bit zero. The next run's start
    // determines the only possible element width (ctz(0) gives 64).
    const starts = val & ~std.math.rotl(u64, val, 1);
    if (starts == 0) return null;
    const start: u6 = @intCast(@ctz(starts));
    const normalized = std.math.rotr(u64, val, start);
    const ones: u6 = @intCast(@ctz(~normalized));
    const width = @ctz(normalized & (normalized + 1));
    if (width & (width - 1) != 0) return null;
    if (width != 64 and std.math.rotr(u64, val, width) != val) return null;

    // DecodeBitMasks takes log2(width) from the highest set bit of N:~imms.
    const levels: u6 = @intCast(width - 1);
    return .{
        .n = @intFromBool(width == 64),
        .immr = (@as(u6, 0) -% start) & levels,
        .imms = ~(levels | (levels << 1)) | (ones - 1),
    };
}

/// What a shifted operand register goes through first. Only `and`, `orr` and `eor` can rotate it.
pub const ShiftKind = @import("../mfunc.zig").Shift.Kind;

pub inline fn addRegShift(rd: u5, rn: u5, rm: u5, how: ShiftKind, amount: u6) u32 {
    return addReg(rd, rn, rm) | (@as(u32, @backingInt(how)) << 22) | (@as(u32, amount) << 10);
}

pub inline fn subRegShift(rd: u5, rn: u5, rm: u5, how: ShiftKind, amount: u6) u32 {
    return subReg(rd, rn, rm) | (@as(u32, @backingInt(how)) << 22) | (@as(u32, amount) << 10);
}

pub inline fn orrRegShift(rd: u5, rn: u5, rm: u5, how: ShiftKind, amount: u6) u32 {
    return orrReg(rd, rn, rm) | (@as(u32, @backingInt(how)) << 22) | (@as(u32, amount) << 10);
}

pub inline fn andRegShift(rd: u5, rn: u5, rm: u5, how: ShiftKind, amount: u6) u32 {
    return andReg(rd, rn, rm) | (@as(u32, @backingInt(how)) << 22) | (@as(u32, amount) << 10);
}

pub inline fn eorRegShift(rd: u5, rn: u5, rm: u5, how: ShiftKind, amount: u6) u32 {
    return eorReg(rd, rn, rm) | (@as(u32, @backingInt(how)) << 22) | (@as(u32, amount) << 10);
}

/// AND, ORR and EOR with the inverse of the second register.
pub inline fn bicReg(rd: u5, rn: u5, rm: u5) u32 {
    return andReg(rd, rn, rm) | 1 << 21;
}

pub inline fn ornReg(rd: u5, rn: u5, rm: u5) u32 {
    return orrReg(rd, rn, rm) | 1 << 21;
}

pub inline fn eonReg(rd: u5, rn: u5, rm: u5) u32 {
    return eorReg(rd, rn, rm) | 1 << 21;
}

pub inline fn andImm(rd: u5, rn: u5, imm: LogicalImm64) u32 {
    return 0x9200_0000 | imm.bits() | (@as(u32, rn) << 5) | rd;
}

pub inline fn orrImm(rd: u5, rn: u5, imm: LogicalImm64) u32 {
    return 0xB200_0000 | imm.bits() | (@as(u32, rn) << 5) | rd;
}

pub inline fn eorImm(rd: u5, rn: u5, imm: LogicalImm64) u32 {
    return 0xD200_0000 | imm.bits() | (@as(u32, rn) << 5) | rd;
}

pub inline fn ldur(rt: u5, rn: u5, simm9: i9) u32 {
    const offset: u32 = @as(u9, @bitCast(simm9));
    return 0xF840_0000 | (offset << 12) | (@as(u32, rn) << 5) | rt;
}

pub inline fn ldurW(rt: u5, rn: u5, simm9: i9) u32 {
    const offset: u32 = @as(u9, @bitCast(simm9));
    return 0xB840_0000 | (offset << 12) | (@as(u32, rn) << 5) | rt;
}

pub inline fn ldurH(rt: u5, rn: u5, simm9: i9) u32 {
    const offset: u32 = @as(u9, @bitCast(simm9));
    return 0x7840_0000 | (offset << 12) | (@as(u32, rn) << 5) | rt;
}

pub inline fn ldurb(rt: u5, rn: u5, simm9: i9) u32 {
    const offset: u32 = @as(u9, @bitCast(simm9));
    return 0x3840_0000 | (offset << 12) | (@as(u32, rn) << 5) | rt;
}

pub inline fn stur(rt: u5, rn: u5, simm9: i9) u32 {
    const offset: u32 = @as(u9, @bitCast(simm9));
    return 0xF800_0000 | (offset << 12) | (@as(u32, rn) << 5) | rt;
}

pub inline fn sturW(rt: u5, rn: u5, simm9: i9) u32 {
    const offset: u32 = @as(u9, @bitCast(simm9));
    return 0xB800_0000 | (offset << 12) | (@as(u32, rn) << 5) | rt;
}

pub inline fn sturH(rt: u5, rn: u5, simm9: i9) u32 {
    const offset: u32 = @as(u9, @bitCast(simm9));
    return 0x7800_0000 | (offset << 12) | (@as(u32, rn) << 5) | rt;
}

pub inline fn sturb(rt: u5, rn: u5, simm9: i9) u32 {
    const offset: u32 = @as(u9, @bitCast(simm9));
    return 0x3800_0000 | (offset << 12) | (@as(u32, rn) << 5) | rt;
}

// option=011 selects Xm, S scales by log2(access size).
inline fn indexed(rt: u5, rn: u5, rm: u5, shifted: bool) u32 {
    return 0x6800 | (@as(u32, rm) << 16) | (@as(u32, @intFromBool(shifted)) << 12) | (@as(u32, rn) << 5) | rt;
}

pub inline fn ldrRegShift(rt: u5, rn: u5, rm: u5, shifted: bool) u32 {
    return 0xF860_0000 | indexed(rt, rn, rm, shifted);
}

pub inline fn ldrWRegShift(rt: u5, rn: u5, rm: u5, shifted: bool) u32 {
    return 0xB860_0000 | indexed(rt, rn, rm, shifted);
}

pub inline fn ldrHRegShift(rt: u5, rn: u5, rm: u5, shifted: bool) u32 {
    return 0x7860_0000 | indexed(rt, rn, rm, shifted);
}

pub inline fn strRegShift(rt: u5, rn: u5, rm: u5, shifted: bool) u32 {
    return 0xF820_0000 | indexed(rt, rn, rm, shifted);
}

pub inline fn strWRegShift(rt: u5, rn: u5, rm: u5, shifted: bool) u32 {
    return 0xB820_0000 | indexed(rt, rn, rm, shifted);
}

pub inline fn strHRegShift(rt: u5, rn: u5, rm: u5, shifted: bool) u32 {
    return 0x7820_0000 | indexed(rt, rn, rm, shifted);
}

pub inline fn strbReg(rt: u5, rn: u5, rm: u5) u32 {
    return 0x3820_0000 | indexed(rt, rn, rm, false);
}

pub const PLDL1STRM: u5 = 0b00001;

/// The offset counts 8 bytes.
pub fn prfm(op: u5, rn: u5, offset: u12) u32 {
    return 0xF980_0000 | (@as(u32, offset) << 10) | (@as(u32, rn) << 5) | op;
}

/// The offset counts 16 bytes.
pub fn ldrQ(d: u5, n: u5, offset: u12) u32 {
    return 0x3DC0_0000 | (@as(u32, offset) << 10) | (@as(u32, n) << 5) | d;
}

pub fn strQ(d: u5, n: u5, offset: u12) u32 {
    return 0x3D80_0000 | (@as(u32, offset) << 10) | (@as(u32, n) << 5) | d;
}

pub fn cmeq16B(d: u5, n: u5, m: u5) u32 {
    return neonBinary(0x6E20_8C00, d, n, m);
}

pub fn orr16B(d: u5, n: u5, m: u5) u32 {
    return neonBinary(0x4EA0_1C00, d, n, m);
}

pub fn eor16B(d: u5, n: u5, m: u5) u32 {
    return neonBinary(0x6E20_1C00, d, n, m);
}

pub const tbl_one: u32 = 0x4e00_0000;

pub fn neonBinary(base: u32, d: u5, n: u5, m: u5) u32 {
    const Fields = packed struct(u32) { rd: u5, rn: u5, low: u6, rm: u5, high: u11 };
    var bits: Fields = @bitCast(base);
    bits.rd = d;
    bits.rn = n;
    bits.rm = m;
    return @bitCast(bits);
}

/// UMOV Wd, V0.H[0] after UADDLV H0, Vn.16B.
pub inline fn umovHalf(rd: u5) u32 {
    return 0x0e023c00 | @as(u32, rd);
}

test "aarch64 prefetch and byte mask instruction words" {
    const equal = @import("std").testing.expectEqual;
    for ([_]u12{ 0, 32, 48, 64 }, [_]u32{ 0xf9800061, 0xf9808061, 0xf980c061, 0xf9810061 }) |offset, word| {
        try equal(word, prfm(PLDL1STRM, 3, offset));
    }
    try equal(0x12001c42, andByteW(2, 2));
}

test "aarch64 multiply and conditional negate instruction words" {
    const expectEqual = @import("std").testing.expectEqual;
    try expectEqual(@as(u32, 0x9B03_1041), maddReg(1, 2, 3, 4));
    try expectEqual(@as(u32, 0x9B03_9041), msubReg(1, 2, 3, 4));
    try expectEqual(@as(u32, 0x1F43_1041), fmaddD(1, 2, 3, 4));
    try expectEqual(@as(u32, 0x1F43_9041), fmsubD(1, 2, 3, 4));
    try expectEqual(@as(u32, 0x9B43_7C41), smulhReg(1, 2, 3));
    try expectEqual(@as(u32, 0x9BC3_7C41), umulhReg(1, 2, 3));
    try expectEqual(@as(u32, 0xDA83_B441), csneg(1, 2, 3, .lt));
    try expectEqual(@as(u32, 0x9A83_B441), csinc(1, 2, 3, .lt));
    try expectEqual(@as(u32, 0xDA9F_3041), csinv(1, 2, 31, .cc));
}

/// NEON has no 64-bit lane multiply. Compute the cross terms modulo 2^32,
/// shift their sum into the high halves, then widen-accumulate low * low.
/// All source reads precede the first write of d, allowing d == n or m.
pub fn mul2D(d: u5, n: u5, m: u5) [7]u32 {
    return .{
        0x4ea00800 | (@as(u32, n) << 5) | 3, // rev64 v3.4s, vn.4s
        neonBinary(0x4ea09c00, 3, 3, m), // mul v3.4s, v3.4s, vm.4s
        neonBinary(0x4e801800, 4, n, n), // uzp1 v4.4s, vn.4s, vn.4s
        neonBinary(0x4e801800, 5, m, m), // uzp1 v5.4s, vm.4s, vm.4s
        neonBinary(0x4ea0bc00, 3, 3, 3), // addp v3.4s, v3.4s, v3.4s
        0x2ea13800 | (3 << 5) | @as(u32, d), // shll vd.2d, v3.2s, #32
        neonBinary(0x2ea08000, d, 4, 5), // umlal vd.2d, v4.2s, v5.2s
    };
}
