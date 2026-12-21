//! Bit-exact AArch64 instruction encoders.
const types = @import("types.zig");
const Cond = types.Cond;
const SFI_BASE_REG = types.SFI_BASE_REG;
const Neon = @import("../neon_kernels.zig").NeonEnc;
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
