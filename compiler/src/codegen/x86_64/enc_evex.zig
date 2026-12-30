//! 4-byte EVEX (`0x62`) encoder for x86-64 AVX-512 instructions across 128-, 256-, and 512-bit vector lengths
//! and the full 32-register vector bank (`xmm0..31`, `ymm0..31`, `zmm0..31`).
const std = @import("std");
const enc = @import("enc.zig");
const assert = std.debug.assert;
const math = std.math;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const Reg = enc.Reg;
const Scale = enc.Scale;

/// Vector length field (`EVEX.L'L`) for 128-bit XMM, 256-bit YMM, and 512-bit ZMM encodings.
pub const VL = enum(u2) {
    v128 = 0,
    v256 = 1,
    v512 = 2,

    pub fn bytes(self: VL) i32 {
        return switch (self) {
            .v128 => 16,
            .v256 => 32,
            .v512 => 64,
        };
    }
};

/// Emits a 4-byte EVEX prefix (`0x62, P0, P1, P2`) with `z = 0`, `b = 0`, and `aaa = 0` (unmasked).
/// For register-register (`mod == 3`) operands, `x_hi` carries bit 4 of `rm` and `b_hi` carries bit 3 of `rm`.
/// For memory operands (`mod != 3`), `x_hi` carries bit 3 of the SIB index and `b_hi` carries bit 3 of the base.
pub fn prefix(
    b: anytype,
    a: Allocator,
    map: u2,
    pp: u2,
    wide_w: bool,
    vl: VL,
    reg: u5,
    x_hi: u1,
    b_hi: u1,
    vvvv: u5,
) !void {
    assert(map >= 1);
    assert(map <= 3);
    const r3: u8 = @as(u8, (reg >> 3) & 1) ^ 1;
    const x_bit: u8 = @as(u8, x_hi) ^ 1;
    const b_bit: u8 = @as(u8, b_hi) ^ 1;
    const r4: u8 = @as(u8, (reg >> 4) & 1) ^ 1;
    const p0: u8 = (r3 << 7) | (x_bit << 6) | (b_bit << 5) | (r4 << 4) | map;
    const v_lo: u8 = (~@as(u8, vvvv & 0xf)) & 0xf;
    const p1: u8 = (@as(u8, @intFromBool(wide_w)) << 7) | (v_lo << 3) | 0x04 | pp;
    const v4: u8 = @as(u8, (vvvv >> 4) & 1) ^ 1;
    const p2: u8 = (@as(u8, @backingInt(vl)) << 5) | (v4 << 3);
    return b.appendSlice(a, &.{ 0x62, p0, p1, p2 });
}

/// EVEX register-register encoding (`mod == 3`).
pub fn rr(
    b: anytype,
    a: Allocator,
    map: u2,
    pp: u2,
    wide_w: bool,
    vl: VL,
    op: u8,
    reg: u5,
    vvvv: u5,
    rm: u5,
) !void {
    try prefix(b, a, map, pp, wide_w, vl, reg, @truncate(rm >> 4), @truncate(rm >> 3), vvvv);
    const modrm: u8 = 0xc0 | (@as(u8, reg & 7) << 3) | (rm & 7);
    return b.appendSlice(a, &.{ op, modrm });
}

/// EVEX register-register encoding with a trailing 8-bit immediate.
pub fn rri(
    b: anytype,
    a: Allocator,
    map: u2,
    pp: u2,
    wide_w: bool,
    vl: VL,
    op: u8,
    reg: u5,
    vvvv: u5,
    rm: u5,
    imm8: u8,
) !void {
    try rr(b, a, map, pp, wide_w, vl, op, reg, vvvv, rm);
    return b.append(a, imm8);
}

/// EVEX immediate vector shift or rotate (`66.0F.W0/W1 op /ext ib`, destination in `vvvv`, source in `rm`).
pub fn shiftImm(
    b: anytype,
    a: Allocator,
    op: u8,
    ext: u3,
    wide_w: bool,
    vl: VL,
    dst: u5,
    src: u5,
    imm8: u8,
) !void {
    return rri(b, a, 1, 1, wide_w, vl, op, ext, dst, src, imm8);
}

fn compressedDisp8(disp: i32, scale: i32) ?i8 {
    assert(scale > 0);
    if (@rem(disp, scale) != 0) return null;
    return math.cast(i8, @divExact(disp, scale));
}

/// EVEX `[base + disp]` memory operand using EVEX compressed `disp8*N` scaling.
pub fn memDisp(
    b: anytype,
    a: Allocator,
    map: u2,
    pp: u2,
    wide_w: bool,
    vl: VL,
    op: u8,
    reg: u5,
    vvvv: u5,
    base: Reg,
    disp: i32,
    disp8_scale: i32,
) !void {
    assert(map >= 1);
    assert(disp8_scale > 0);
    const bm: u4 = @backingInt(base);
    const low_base: u8 = bm & 7;
    const d8 = compressedDisp8(disp, disp8_scale);
    const mode: u8 = if (disp == 0 and low_base != 5) 0 else if (d8 != null) 1 else 2;
    try prefix(b, a, map, pp, wide_w, vl, reg, 0, @truncate(bm >> 3), vvvv);
    try b.appendSlice(a, &.{ op, (mode << 6) | (@as(u8, reg & 7) << 3) | low_base });
    if (low_base == 4) try b.append(a, 0x24);
    if (mode == 1) {
        try b.append(a, @bitCast(d8.?));
    } else if (mode == 2) {
        var bytes: [4]u8 = undefined;
        mem.writeInt(i32, &bytes, disp, .little);
        try b.appendSlice(a, &bytes);
    }
}

/// EVEX `[base + index*scale + disp]` SIB memory operand using EVEX compressed `disp8*N` scaling.
pub fn memIndexed(
    b: anytype,
    a: Allocator,
    map: u2,
    pp: u2,
    wide_w: bool,
    vl: VL,
    op: u8,
    reg: u5,
    vvvv: u5,
    base: Reg,
    index: Reg,
    scale: Scale,
    disp: i32,
    disp8_scale: i32,
) !void {
    assert(map >= 1);
    assert(index != .rsp);
    assert(disp8_scale > 0);
    const bm: u4 = @backingInt(base);
    const xm: u4 = @backingInt(index);
    const low_base: u8 = bm & 7;
    const d8 = compressedDisp8(disp, disp8_scale);
    const mode: u8 = if (disp == 0 and low_base != 5) 0 else if (d8 != null) 1 else 2;
    const sib: u8 = (@as(u8, @backingInt(scale)) << 6) | (@as(u8, xm & 7) << 3) | low_base;
    try prefix(b, a, map, pp, wide_w, vl, reg, @truncate(xm >> 3), @truncate(bm >> 3), vvvv);
    try b.appendSlice(a, &.{ op, (mode << 6) | (@as(u8, reg & 7) << 3) | 4, sib });
    if (mode == 1) {
        try b.append(a, @bitCast(d8.?));
    } else if (mode == 2) {
        var bytes: [4]u8 = undefined;
        mem.writeInt(i32, &bytes, disp, .little);
        try b.appendSlice(a, &bytes);
    }
}

/// `vprold dst, src, imm8` (`66.0F.W0 72 /1 ib`, requires AVX512F + VL for 128/256-bit).
pub fn vprold(b: anytype, a: Allocator, vl: VL, dst: u5, src: u5, imm8: u8) !void {
    return shiftImm(b, a, 0x72, 1, false, vl, dst, src, imm8);
}

/// `vprolq dst, src, imm8` (`66.0F.W1 72 /1 ib`, requires AVX512F + VL for 128/256-bit).
pub fn vprolq(b: anytype, a: Allocator, vl: VL, dst: u5, src: u5, imm8: u8) !void {
    return shiftImm(b, a, 0x72, 1, true, vl, dst, src, imm8);
}

/// `vprord dst, src, imm8` (`66.0F.W0 72 /0 ib`, requires AVX512F + VL for 128/256-bit).
pub fn vprord(b: anytype, a: Allocator, vl: VL, dst: u5, src: u5, imm8: u8) !void {
    return shiftImm(b, a, 0x72, 0, false, vl, dst, src, imm8);
}

/// `vprorq dst, src, imm8` (`66.0F.W1 72 /0 ib`, requires AVX512F + VL for 128/256-bit).
pub fn vprorq(b: anytype, a: Allocator, vl: VL, dst: u5, src: u5, imm8: u8) !void {
    return shiftImm(b, a, 0x72, 0, true, vl, dst, src, imm8);
}

/// `vpmullq dst, lhs, rhs` (`66.0F38.W1 40 /r`, requires AVX512DQ + VL for 128/256-bit).
pub fn vpmullq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0x40, dst, lhs, rhs);
}

/// `vpsraq dst, src, imm8` (`66.0F.W1 72 /4 ib`, requires AVX512F + VL for 128/256-bit).
pub fn vpsraq(b: anytype, a: Allocator, vl: VL, dst: u5, src: u5, imm8: u8) !void {
    return shiftImm(b, a, 0x72, 4, true, vl, dst, src, imm8);
}

/// `vpsravq dst, lhs, rhs` (`66.0F38.W1 46 /r`, requires AVX512F + VL for 128/256-bit).
pub fn vpsravq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0x46, dst, lhs, rhs);
}

/// `vpopcntb dst, src` (`66.0F38.W0 54 /r`, requires AVX512_BITALG + VL for 128/256-bit).
pub fn vpopcntb(b: anytype, a: Allocator, vl: VL, dst: u5, src: u5) !void {
    return rr(b, a, 2, 1, false, vl, 0x54, dst, 0, src);
}

/// `vpopcntq dst, src` (`66.0F38.W1 55 /r`, requires AVX512_VPOPCNTDQ + VL for 128/256-bit).
pub fn vpopcntq(b: anytype, a: Allocator, vl: VL, dst: u5, src: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0x55, dst, 0, src);
}

/// `vpternlogd dst, src2, src3, imm8` (`66.0F3A.W0 25 /r ib`, reads and writes `dst`).
pub fn vpternlogd(b: anytype, a: Allocator, vl: VL, dst: u5, src2: u5, src3: u5, imm8: u8) !void {
    return rri(b, a, 3, 1, false, vl, 0x25, dst, src2, src3, imm8);
}

/// `vpternlogq dst, src2, src3, imm8` (`66.0F3A.W1 25 /r ib`, reads and writes `dst`).
pub fn vpternlogq(b: anytype, a: Allocator, vl: VL, dst: u5, src2: u5, src3: u5, imm8: u8) !void {
    return rri(b, a, 3, 1, true, vl, 0x25, dst, src2, src3, imm8);
}

/// `vmovdqa32 dst, src` (`66.0F.W0 6F /r`).
pub fn vmovdqa32(b: anytype, a: Allocator, vl: VL, dst: u5, src: u5) !void {
    return rr(b, a, 1, 1, false, vl, 0x6f, dst, 0, src);
}

/// `vmovdqa64 dst, src` (`66.0F.W1 6F /r`).
pub fn vmovdqa64(b: anytype, a: Allocator, vl: VL, dst: u5, src: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0x6f, dst, 0, src);
}

/// `vmovdqu8 dst, [base + disp]` (`F2.0F.W0 6F /r`, AVX512BW, FVM `disp8*N`).
pub fn vmovdqu8Load(b: anytype, a: Allocator, vl: VL, dst: u5, base: enc.Reg, disp: i32) !void {
    return memDisp(b, a, 1, 3, false, vl, 0x6f, dst, 0, base, disp, vl.bytes());
}

/// `vmovdqu8 dst, [base + index*scale + disp]` (`F2.0F.W0 6F /r`, AVX512BW, FVM `disp8*N`).
pub fn vmovdqu8LoadIndexed(
    b: anytype,
    a: Allocator,
    vl: VL,
    dst: u5,
    base: Reg,
    index: Reg,
    scale: Scale,
    disp: i32,
) !void {
    return memIndexed(b, a, 1, 3, false, vl, 0x6f, dst, 0, base, index, scale, disp, vl.bytes());
}

/// `vmovdqu32 dst, [base + disp]` (`F3.0F.W0 6F /r`, FVM `disp8*N`).
pub fn vmovdqu32Load(b: anytype, a: Allocator, vl: VL, dst: u5, base: enc.Reg, disp: i32) !void {
    return memDisp(b, a, 1, 2, false, vl, 0x6f, dst, 0, base, disp, vl.bytes());
}

/// `vmovdqu32 [base + disp], src` (`F3.0F.W0 7F /r`, FVM `disp8*N`).
pub fn vmovdqu32Store(b: anytype, a: Allocator, vl: VL, base: enc.Reg, disp: i32, src: u5) !void {
    return memDisp(b, a, 1, 2, false, vl, 0x7f, src, 0, base, disp, vl.bytes());
}

/// `vmovdqu64 dst, [base + disp]` (`F3.0F.W1 6F /r`, FVM `disp8*N` where `N = vl.bytes()`).
pub fn vmovdqu64Load(b: anytype, a: Allocator, vl: VL, dst: u5, base: enc.Reg, disp: i32) !void {
    return memDisp(b, a, 1, 2, true, vl, 0x6f, dst, 0, base, disp, vl.bytes());
}

/// `vmovdqu64 [base + disp], src` (`F3.0F.W1 7F /r`, FVM `disp8*N` where `N = vl.bytes()`).
pub fn vmovdqu64Store(b: anytype, a: Allocator, vl: VL, base: enc.Reg, disp: i32, src: u5) !void {
    return memDisp(b, a, 1, 2, true, vl, 0x7f, src, 0, base, disp, vl.bytes());
}

/// `vmovdqu64 dst, [base + index*scale + disp]` (`F3.0F.W1 6F /r`).
pub fn vmovdqu64LoadIndexed(
    b: anytype,
    a: Allocator,
    vl: VL,
    dst: u5,
    base: Reg,
    index: Reg,
    scale: Scale,
    disp: i32,
) !void {
    return memIndexed(b, a, 1, 2, true, vl, 0x6f, dst, 0, base, index, scale, disp, vl.bytes());
}

/// `vmovdqu64 [base + index*scale + disp], src` (`F3.0F.W1 7F /r`).
pub fn vmovdqu64StoreIndexed(
    b: anytype,
    a: Allocator,
    vl: VL,
    base: Reg,
    index: Reg,
    scale: Scale,
    disp: i32,
    src: u5,
) !void {
    return memIndexed(b, a, 1, 2, true, vl, 0x7f, src, 0, base, index, scale, disp, vl.bytes());
}

/// `vmovd`/`vmovq xmm_dst, gpr_src` (`66.0F.W0/W1 6E /r`, L'L=0).
pub fn vmovGprToXmm(b: anytype, a: Allocator, wide: bool, dst: u5, src: Reg) !void {
    return rr(b, a, 1, 1, wide, .v128, 0x6e, dst, 0, @backingInt(src));
}

/// `vmovd`/`vmovq gpr_dst, xmm_src` (`66.0F.W0/W1 7E /r`, L'L=0).
pub fn vmovXmmToGpr(b: anytype, a: Allocator, wide: bool, dst: Reg, src: u5) !void {
    return rr(b, a, 1, 1, wide, .v128, 0x7e, src, 0, @backingInt(dst));
}

/// `vinserti32x4 ymm_dst, ymm_lo, xmm_hi, lane` (`66.0F3A.W0 38 /r ib`, 256-bit).
pub fn vinserti32x4(b: anytype, a: Allocator, dst: u5, lo: u5, hi: u5, lane: u8) !void {
    return rri(b, a, 3, 1, false, .v256, 0x38, dst, lo, hi, lane);
}

/// `vextracti32x4 xmm_dst, ymm_src, lane` (`66.0F3A.W0 39 /r ib`, 256-bit).
pub fn vextracti32x4(b: anytype, a: Allocator, dst: u5, src: u5, lane: u8) !void {
    return rri(b, a, 3, 1, false, .v256, 0x39, src, 0, dst, lane);
}

/// `vinserti64x4 zmm_dst, zmm_lo, ymm_hi, lane` (`66.0F3A.W1 3A /r ib`, 512-bit).
pub fn vinserti64x4(b: anytype, a: Allocator, dst: u5, lo: u5, hi: u5, lane: u8) !void {
    return rri(b, a, 3, 1, true, .v512, 0x3a, dst, lo, hi, lane);
}

/// `vextracti64x4 ymm_dst, zmm_src, lane` (`66.0F3A.W1 3B /r ib`, 512-bit).
pub fn vextracti64x4(b: anytype, a: Allocator, dst: u5, src: u5, lane: u8) !void {
    return rri(b, a, 3, 1, true, .v512, 0x3b, src, 0, dst, lane);
}

/// `vinsertf64x4 zmm_dst, zmm_lo, ymm_hi, lane` (`66.0F3A.W1 1A /r ib`, 512-bit).
pub fn vinsertf64x4(b: anytype, a: Allocator, dst: u5, lo: u5, hi: u5, lane: u8) !void {
    return rri(b, a, 3, 1, true, .v512, 0x1a, dst, lo, hi, lane);
}

/// `vextractf64x4 ymm_dst, zmm_src, lane` (`66.0F3A.W1 1B /r ib`, 512-bit).
pub fn vextractf64x4(b: anytype, a: Allocator, dst: u5, src: u5, lane: u8) !void {
    return rri(b, a, 3, 1, true, .v512, 0x1b, src, 0, dst, lane);
}

/// `vpbroadcastb dst, gpr32` (`66.0F38.W0 7A /r`, requires AVX512BW + VL for 128/256-bit).
pub fn vpbroadcastbGpr(b: anytype, a: Allocator, vl: VL, dst: u5, src: Reg) !void {
    return rr(b, a, 2, 1, false, vl, 0x7a, dst, 0, @backingInt(src));
}

/// `vpbroadcastd dst, gpr32` (`66.0F38.W0 7C /r`, requires AVX512F + VL for 128/256-bit).
pub fn vpbroadcastdGpr(b: anytype, a: Allocator, vl: VL, dst: u5, src: Reg) !void {
    return rr(b, a, 2, 1, false, vl, 0x7c, dst, 0, @backingInt(src));
}

/// `vpbroadcastq dst, gpr64` (`66.0F38.W1 7C /r`, requires AVX512F + VL for 128/256-bit).
pub fn vpbroadcastqGpr(b: anytype, a: Allocator, vl: VL, dst: u5, src: Reg) !void {
    return rr(b, a, 2, 1, true, vl, 0x7c, dst, 0, @backingInt(src));
}

/// `vpcmpeqb k, lhs, rhs` (`66.0F.W0 74 /r`, requires AVX512BW + VL for 128/256-bit).
pub fn vpcmpeqb(b: anytype, a: Allocator, vl: VL, k: u3, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, false, vl, 0x74, k, lhs, rhs);
}

/// `vpcmpeqw k, lhs, rhs` (`66.0F.W0 75 /r`, requires AVX512BW + VL for 128/256-bit).
pub fn vpcmpeqw(b: anytype, a: Allocator, vl: VL, k: u3, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, false, vl, 0x75, k, lhs, rhs);
}

/// `vpcmpeqd k, lhs, rhs` (`66.0F.W0 76 /r`, requires AVX512F + VL for 128/256-bit).
pub fn vpcmpeqd(b: anytype, a: Allocator, vl: VL, k: u3, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, false, vl, 0x76, k, lhs, rhs);
}

/// `vpcmpeqq k, lhs, rhs` (`66.0F38.W1 29 /r`, requires AVX512F + VL for 128/256-bit).
pub fn vpcmpeqq(b: anytype, a: Allocator, vl: VL, k: u3, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0x29, k, lhs, rhs);
}

/// `vpcmpgtb k, lhs, rhs` (`66.0F.W0 64 /r`, requires AVX512BW + VL for 128/256-bit).
pub fn vpcmpgtb(b: anytype, a: Allocator, vl: VL, k: u3, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, false, vl, 0x64, k, lhs, rhs);
}

/// `vpcmpgtw k, lhs, rhs` (`66.0F.W0 65 /r`, requires AVX512BW + VL for 128/256-bit).
pub fn vpcmpgtw(b: anytype, a: Allocator, vl: VL, k: u3, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, false, vl, 0x65, k, lhs, rhs);
}

/// `vpcmpgtd k, lhs, rhs` (`66.0F.W0 66 /r`, requires AVX512F + VL for 128/256-bit).
pub fn vpcmpgtd(b: anytype, a: Allocator, vl: VL, k: u3, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, false, vl, 0x66, k, lhs, rhs);
}

/// `vpcmpgtq k, lhs, rhs` (`66.0F38.W1 37 /r`, requires AVX512F + VL for 128/256-bit).
pub fn vpcmpgtq(b: anytype, a: Allocator, vl: VL, k: u3, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0x37, k, lhs, rhs);
}

/// `vpmovm2b dst, k` (`F3.0F38.W0 28 /r`, requires AVX512BW + VL for 128/256-bit).
pub fn vpmovm2b(b: anytype, a: Allocator, vl: VL, dst: u5, k: u3) !void {
    return rr(b, a, 2, 2, false, vl, 0x28, dst, 0, k);
}

/// `vpmovm2w dst, k` (`F3.0F38.W1 28 /r`, requires AVX512BW + VL for 128/256-bit).
pub fn vpmovm2w(b: anytype, a: Allocator, vl: VL, dst: u5, k: u3) !void {
    return rr(b, a, 2, 2, true, vl, 0x28, dst, 0, k);
}

/// `vpmovm2d dst, k` (`F3.0F38.W0 38 /r`, requires AVX512DQ + VL for 128/256-bit).
pub fn vpmovm2d(b: anytype, a: Allocator, vl: VL, dst: u5, k: u3) !void {
    return rr(b, a, 2, 2, false, vl, 0x38, dst, 0, k);
}

/// `vpmovm2q dst, k` (`F3.0F38.W1 38 /r`, requires AVX512DQ + VL for 128/256-bit).
pub fn vpmovm2q(b: anytype, a: Allocator, vl: VL, dst: u5, k: u3) !void {
    return rr(b, a, 2, 2, true, vl, 0x38, dst, 0, k);
}

/// `vpmovb2m k, src` (`F3.0F38.W0 29 /r`, requires AVX512BW + VL for 128/256-bit).
pub fn vpmovb2m(b: anytype, a: Allocator, vl: VL, k: u3, src: u5) !void {
    return rr(b, a, 2, 2, false, vl, 0x29, k, 0, src);
}

/// `kmovq gpr64, k` (`VEX.L0.F2.0F.W1 93 /r`, requires AVX512BW).
pub fn kmovqGpr(b: anytype, a: Allocator, dst: Reg, k: u3) !void {
    const d: u4 = @backingInt(dst);
    const r_inv: u8 = ((@as(u8, d) >> 3) & 1) ^ 1;
    const b1: u8 = (r_inv << 7) | 0x61;
    const modrm: u8 = 0xc0 | (@as(u8, d & 7) << 3) | k;
    return b.appendSlice(a, &.{ 0xc4, b1, 0xfb, 0x93, modrm });
}

/// `kmovd gpr32, k` (`VEX.L0.F2.0F.W0 93 /r`, requires AVX512BW).
pub fn kmovdGpr(b: anytype, a: Allocator, dst: Reg, k: u3) !void {
    const d: u4 = @backingInt(dst);
    const r_inv: u8 = ((@as(u8, d) >> 3) & 1) ^ 1;
    const b1: u8 = (r_inv << 7) | 0x7b;
    const modrm: u8 = 0xc0 | (@as(u8, d & 7) << 3) | k;
    return b.appendSlice(a, &.{ 0xc5, b1, 0x93, modrm });
}

pub fn vpmaxsd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, false, vl, 0x3d, dst, lhs, rhs);
}

pub fn vpminsd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, false, vl, 0x39, dst, lhs, rhs);
}

pub fn vpmaxsq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0x3d, dst, lhs, rhs);
}

pub fn vpminsq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0x39, dst, lhs, rhs);
}

pub fn vpmaxud(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, false, vl, 0x3f, dst, lhs, rhs);
}

pub fn vpminud(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, false, vl, 0x3b, dst, lhs, rhs);
}

pub fn vpmaxuq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0x3f, dst, lhs, rhs);
}

pub fn vpminuq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0x3b, dst, lhs, rhs);
}

pub fn vaddps(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 0, false, vl, 0x58, dst, lhs, rhs);
}

pub fn vsubps(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 0, false, vl, 0x5c, dst, lhs, rhs);
}

pub fn vmulps(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 0, false, vl, 0x59, dst, lhs, rhs);
}

pub fn vdivps(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 0, false, vl, 0x5e, dst, lhs, rhs);
}

pub fn vsubpd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0x5c, dst, lhs, rhs);
}

pub fn vdivpd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0x5e, dst, lhs, rhs);
}

pub fn vpaddd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, false, vl, 0xfe, dst, lhs, rhs);
}

pub fn vpaddq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0xd4, dst, lhs, rhs);
}

pub fn vpsubd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, false, vl, 0xfa, dst, lhs, rhs);
}

pub fn vpsubq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0xfb, dst, lhs, rhs);
}

pub fn vpandq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0xdb, dst, lhs, rhs);
}

pub fn vpandnq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0xdf, dst, lhs, rhs);
}

pub fn vporq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0xeb, dst, lhs, rhs);
}

pub fn vpxorq(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0xef, dst, lhs, rhs);
}

pub fn vpmulld(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, false, vl, 0x40, dst, lhs, rhs);
}

pub fn vaddpd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0x58, dst, lhs, rhs);
}

pub fn vmulpd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 1, 1, true, vl, 0x59, dst, lhs, rhs);
}

pub fn vfmadd213pd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0xa8, dst, lhs, rhs);
}

pub fn vfmadd231pd(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, true, vl, 0xb8, dst, lhs, rhs);
}

pub fn vfmadd231ps(b: anytype, a: Allocator, vl: VL, dst: u5, lhs: u5, rhs: u5) !void {
    return rr(b, a, 2, 1, false, vl, 0xb8, dst, lhs, rhs);
}

test "x86 enc_evex matches GNU as across 128/256/512-bit, xmm16..31, and disp8*N scaling" {
    const t = std.testing;
    const a = t.allocator;
    const check = struct {
        fn expect(buf: *std.ArrayListUnmanaged(u8), want: []const u8) !void {
            try t.expectEqualSlices(u8, want, buf.items);
            buf.clearRetainingCapacity();
        }
    }.expect;

    var buf: std.ArrayListUnmanaged(u8) = .empty;
    defer buf.deinit(a);

    // Vector rotates: vprold/vprolq/vprord/vprorq across v128, v256, v512 and regs 0..31.
    try vprold(&buf, a, .v128, 0, 1, 7);
    try check(&buf, &.{ 0x62, 0xf1, 0x7d, 0x08, 0x72, 0xc9, 0x07 });
    try vprold(&buf, a, .v128, 16, 17, 7);
    try check(&buf, &.{ 0x62, 0xb1, 0x7d, 0x00, 0x72, 0xc9, 0x07 });
    try vprold(&buf, a, .v256, 4, 5, 13);
    try check(&buf, &.{ 0x62, 0xf1, 0x5d, 0x28, 0x72, 0xcd, 0x0d });
    try vprold(&buf, a, .v256, 20, 21, 13);
    try check(&buf, &.{ 0x62, 0xb1, 0x5d, 0x20, 0x72, 0xcd, 0x0d });
    try vprold(&buf, a, .v512, 0, 31, 19);
    try check(&buf, &.{ 0x62, 0x91, 0x7d, 0x48, 0x72, 0xcf, 0x13 });
    try vprolq(&buf, a, .v128, 0, 1, 7);
    try check(&buf, &.{ 0x62, 0xf1, 0xfd, 0x08, 0x72, 0xc9, 0x07 });
    try vprolq(&buf, a, .v256, 16, 17, 29);
    try check(&buf, &.{ 0x62, 0xb1, 0xfd, 0x20, 0x72, 0xc9, 0x1d });
    try vprolq(&buf, a, .v512, 2, 30, 31);
    try check(&buf, &.{ 0x62, 0x91, 0xed, 0x48, 0x72, 0xce, 0x1f });
    try vprord(&buf, a, .v128, 2, 3, 5);
    try check(&buf, &.{ 0x62, 0xf1, 0x6d, 0x08, 0x72, 0xc3, 0x05 });
    try vprord(&buf, a, .v256, 18, 19, 11);
    try check(&buf, &.{ 0x62, 0xb1, 0x6d, 0x20, 0x72, 0xc3, 0x0b });
    try vprorq(&buf, a, .v128, 4, 5, 9);
    try check(&buf, &.{ 0x62, 0xf1, 0xdd, 0x08, 0x72, 0xc5, 0x09 });
    try vprorq(&buf, a, .v512, 28, 29, 41);
    try check(&buf, &.{ 0x62, 0x91, 0x9d, 0x40, 0x72, 0xc5, 0x29 });

    // 64-bit vector multiply: vpmullq.
    try vpmullq(&buf, a, .v128, 0, 1, 2);
    try check(&buf, &.{ 0x62, 0xf2, 0xf5, 0x08, 0x40, 0xc2 });
    try vpmullq(&buf, a, .v128, 16, 17, 18);
    try check(&buf, &.{ 0x62, 0xa2, 0xf5, 0x00, 0x40, 0xc2 });
    try vpmullq(&buf, a, .v256, 4, 5, 6);
    try check(&buf, &.{ 0x62, 0xf2, 0xd5, 0x28, 0x40, 0xe6 });
    try vpmullq(&buf, a, .v256, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa2, 0xd5, 0x20, 0x40, 0xe6 });
    try vpmullq(&buf, a, .v512, 0, 16, 31);
    try check(&buf, &.{ 0x62, 0x92, 0xfd, 0x40, 0x40, 0xc7 });

    // 64-bit arithmetic shifts: vpsraq (imm) and vpsravq (var).
    try vpsraq(&buf, a, .v128, 0, 1, 7);
    try check(&buf, &.{ 0x62, 0xf1, 0xfd, 0x08, 0x72, 0xe1, 0x07 });
    try vpsraq(&buf, a, .v128, 16, 17, 63);
    try check(&buf, &.{ 0x62, 0xb1, 0xfd, 0x00, 0x72, 0xe1, 0x3f });
    try vpsraq(&buf, a, .v256, 20, 21, 31);
    try check(&buf, &.{ 0x62, 0xb1, 0xdd, 0x20, 0x72, 0xe5, 0x1f });
    try vpsraq(&buf, a, .v512, 0, 31, 5);
    try check(&buf, &.{ 0x62, 0x91, 0xfd, 0x48, 0x72, 0xe7, 0x05 });
    try vpsravq(&buf, a, .v128, 16, 17, 18);
    try check(&buf, &.{ 0x62, 0xa2, 0xf5, 0x00, 0x46, 0xc2 });
    try vpsravq(&buf, a, .v256, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa2, 0xd5, 0x20, 0x46, 0xe6 });
    try vpsravq(&buf, a, .v512, 0, 16, 31);
    try check(&buf, &.{ 0x62, 0x92, 0xfd, 0x40, 0x46, 0xc7 });

    // Vector popcount: vpopcntb / vpopcntq.
    try vpopcntb(&buf, a, .v128, 0, 1);
    try check(&buf, &.{ 0x62, 0xf2, 0x7d, 0x08, 0x54, 0xc1 });
    try vpopcntb(&buf, a, .v128, 16, 17);
    try check(&buf, &.{ 0x62, 0xa2, 0x7d, 0x08, 0x54, 0xc1 });
    try vpopcntb(&buf, a, .v256, 20, 21);
    try check(&buf, &.{ 0x62, 0xa2, 0x7d, 0x28, 0x54, 0xe5 });
    try vpopcntb(&buf, a, .v512, 0, 31);
    try check(&buf, &.{ 0x62, 0x92, 0x7d, 0x48, 0x54, 0xc7 });
    try vpopcntq(&buf, a, .v128, 0, 1);
    try check(&buf, &.{ 0x62, 0xf2, 0xfd, 0x08, 0x55, 0xc1 });
    try vpopcntq(&buf, a, .v128, 16, 17);
    try check(&buf, &.{ 0x62, 0xa2, 0xfd, 0x08, 0x55, 0xc1 });
    try vpopcntq(&buf, a, .v256, 20, 21);
    try check(&buf, &.{ 0x62, 0xa2, 0xfd, 0x28, 0x55, 0xe5 });
    try vpopcntq(&buf, a, .v512, 0, 31);
    try check(&buf, &.{ 0x62, 0x92, 0xfd, 0x48, 0x55, 0xc7 });

    // 3-input bitwise ternary logic: vpternlogd / vpternlogq.
    try vpternlogd(&buf, a, .v128, 0, 1, 2, 0xca);
    try check(&buf, &.{ 0x62, 0xf3, 0x75, 0x08, 0x25, 0xc2, 0xca });
    try vpternlogd(&buf, a, .v128, 16, 17, 18, 0x96);
    try check(&buf, &.{ 0x62, 0xa3, 0x75, 0x00, 0x25, 0xc2, 0x96 });
    try vpternlogq(&buf, a, .v256, 20, 21, 22, 0xe8);
    try check(&buf, &.{ 0x62, 0xa3, 0xd5, 0x20, 0x25, 0xe6, 0xe8 });
    try vpternlogq(&buf, a, .v512, 0, 16, 31, 0xca);
    try check(&buf, &.{ 0x62, 0x93, 0xfd, 0x40, 0x25, 0xc7, 0xca });

    // EVEX moves, loads, stores, compressed disp8*N, SIB, and special bases (rbp/r13/rsp/r12).
    try vmovdqa64(&buf, a, .v128, 16, 17);
    try check(&buf, &.{ 0x62, 0xa1, 0xfd, 0x08, 0x6f, 0xc1 });
    try vmovdqa64(&buf, a, .v256, 20, 21);
    try check(&buf, &.{ 0x62, 0xa1, 0xfd, 0x28, 0x6f, 0xe5 });
    try vmovdqa64(&buf, a, .v512, 0, 31);
    try check(&buf, &.{ 0x62, 0x91, 0xfd, 0x48, 0x6f, 0xc7 });
    try vmovdqu64Load(&buf, a, .v128, 16, .rdi, 0);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x08, 0x6f, 0x07 });
    try vmovdqu64Load(&buf, a, .v128, 16, .rdi, 16);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x08, 0x6f, 0x47, 0x01 });
    try vmovdqu64Load(&buf, a, .v128, 16, .rdi, 8);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x08, 0x6f, 0x87, 0x08, 0x00, 0x00, 0x00 });
    try vmovdqu64Load(&buf, a, .v256, 20, .rdi, 32);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x28, 0x6f, 0x67, 0x01 });
    try vmovdqu64Load(&buf, a, .v256, 20, .rdi, 16);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x28, 0x6f, 0xa7, 0x10, 0x00, 0x00, 0x00 });
    try vmovdqu64Load(&buf, a, .v512, 31, .rdi, 64);
    try check(&buf, &.{ 0x62, 0x61, 0xfe, 0x48, 0x6f, 0x7f, 0x01 });
    try vmovdqu64Load(&buf, a, .v512, 31, .rdi, 128);
    try check(&buf, &.{ 0x62, 0x61, 0xfe, 0x48, 0x6f, 0x7f, 0x02 });
    try vmovdqu64Store(&buf, a, .v256, .rdi, 32, 20);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x28, 0x7f, 0x67, 0x01 });
    try vmovdqu64Store(&buf, a, .v256, .r12, 32, 20);
    try check(&buf, &.{ 0x62, 0xc1, 0xfe, 0x28, 0x7f, 0x64, 0x24, 0x01 });
    try vmovdqu64Store(&buf, a, .v256, .rbp, 0, 20);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x28, 0x7f, 0x65, 0x00 });
    try vmovdqu64Store(&buf, a, .v256, .r13, 0, 20);
    try check(&buf, &.{ 0x62, 0xc1, 0xfe, 0x28, 0x7f, 0x65, 0x00 });
    try vmovdqu64Store(&buf, a, .v128, .rsp, 16, 16);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x08, 0x7f, 0x44, 0x24, 0x01 });
    try vmovdqu64StoreIndexed(&buf, a, .v256, .rdi, .r12, .x8, 32, 20);
    try check(&buf, &.{ 0x62, 0xa1, 0xfe, 0x28, 0x7f, 0x64, 0xe7, 0x01 });
    // Compressed disp8*N signed boundaries (-128*N, 127*N, -129*N, 128*N, negative non-multiple, ext base+index).
    try vmovdqu64Load(&buf, a, .v128, 16, .rdi, -2048);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x08, 0x6f, 0x47, 0x80 });
    try vmovdqu64Load(&buf, a, .v128, 16, .rdi, 2032);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x08, 0x6f, 0x47, 0x7f });
    try vmovdqu64Load(&buf, a, .v128, 16, .rdi, -2064);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x08, 0x6f, 0x87, 0xf0, 0xf7, 0xff, 0xff });
    try vmovdqu64Load(&buf, a, .v128, 16, .rdi, 2048);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x08, 0x6f, 0x87, 0x00, 0x08, 0x00, 0x00 });
    try vmovdqu64Load(&buf, a, .v128, 16, .rdi, -8);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x08, 0x6f, 0x87, 0xf8, 0xff, 0xff, 0xff });
    try vmovdqu64Load(&buf, a, .v256, 20, .rdi, -4096);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x28, 0x6f, 0x67, 0x80 });
    try vmovdqu64Load(&buf, a, .v256, 20, .rdi, 4064);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x28, 0x6f, 0x67, 0x7f });
    try vmovdqu64Load(&buf, a, .v256, 20, .rdi, -4128);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x28, 0x6f, 0xa7, 0xe0, 0xef, 0xff, 0xff });
    try vmovdqu64Load(&buf, a, .v256, 20, .rdi, 4096);
    try check(&buf, &.{ 0x62, 0xe1, 0xfe, 0x28, 0x6f, 0xa7, 0x00, 0x10, 0x00, 0x00 });
    try vmovdqu64Load(&buf, a, .v512, 31, .rdi, -8192);
    try check(&buf, &.{ 0x62, 0x61, 0xfe, 0x48, 0x6f, 0x7f, 0x80 });
    try vmovdqu64Load(&buf, a, .v512, 31, .rdi, 8128);
    try check(&buf, &.{ 0x62, 0x61, 0xfe, 0x48, 0x6f, 0x7f, 0x7f });
    try vmovdqu64Load(&buf, a, .v512, 31, .rdi, -8256);
    try check(&buf, &.{ 0x62, 0x61, 0xfe, 0x48, 0x6f, 0xbf, 0xc0, 0xdf, 0xff, 0xff });
    try vmovdqu64Load(&buf, a, .v512, 31, .rdi, 8192);
    try check(&buf, &.{ 0x62, 0x61, 0xfe, 0x48, 0x6f, 0xbf, 0x00, 0x20, 0x00, 0x00 });
    try vmovdqu64LoadIndexed(&buf, a, .v256, 20, .r13, .r12, .x8, -32);
    try check(&buf, &.{ 0x62, 0x81, 0xfe, 0x28, 0x6f, 0x64, 0xe5, 0xff });

    // General EVEX ALU, GPR transfers, and 256-bit lane insert/extract.
    try vpaddd(&buf, a, .v128, 16, 17, 18);
    try check(&buf, &.{ 0x62, 0xa1, 0x75, 0x00, 0xfe, 0xc2 });
    try vpaddq(&buf, a, .v256, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0xd5, 0x20, 0xd4, 0xe6 });
    try vpsubd(&buf, a, .v128, 16, 17, 18);
    try check(&buf, &.{ 0x62, 0xa1, 0x75, 0x00, 0xfa, 0xc2 });
    try vpsubq(&buf, a, .v256, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0xd5, 0x20, 0xfb, 0xe6 });
    try vpandq(&buf, a, .v128, 16, 17, 18);
    try check(&buf, &.{ 0x62, 0xa1, 0xf5, 0x00, 0xdb, 0xc2 });
    try vpandnq(&buf, a, .v256, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0xd5, 0x20, 0xdf, 0xe6 });
    try vporq(&buf, a, .v128, 16, 17, 18);
    try check(&buf, &.{ 0x62, 0xa1, 0xf5, 0x00, 0xeb, 0xc2 });
    try vpxorq(&buf, a, .v256, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0xd5, 0x20, 0xef, 0xe6 });
    try vpmulld(&buf, a, .v128, 16, 17, 18);
    try check(&buf, &.{ 0x62, 0xa2, 0x75, 0x00, 0x40, 0xc2 });
    try vaddpd(&buf, a, .v128, 16, 17, 18);
    try check(&buf, &.{ 0x62, 0xa1, 0xf5, 0x00, 0x58, 0xc2 });
    try vmulpd(&buf, a, .v256, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0xd5, 0x20, 0x59, 0xe6 });
    try vfmadd213pd(&buf, a, .v256, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa2, 0xd5, 0x20, 0xa8, 0xe6 });
    try vfmadd231pd(&buf, a, .v256, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa2, 0xd5, 0x20, 0xb8, 0xe6 });
    try vfmadd231pd(&buf, a, .v256, 3, 21, 22);
    try check(&buf, &.{ 0x62, 0xb2, 0xd5, 0x20, 0xb8, 0xde });
    try vinserti32x4(&buf, a, 20, 21, 16, 1);
    try check(&buf, &.{ 0x62, 0xa3, 0x55, 0x20, 0x38, 0xe0, 0x01 });
    try vextracti32x4(&buf, a, 16, 20, 1);
    try check(&buf, &.{ 0x62, 0xa3, 0x7d, 0x28, 0x39, 0xe0, 0x01 });
    try vextracti32x4(&buf, a, 16, 16, 0);
    try check(&buf, &.{ 0x62, 0xa3, 0x7d, 0x28, 0x39, 0xc0, 0x00 });
    try vmovGprToXmm(&buf, a, false, 16, .rax);
    try check(&buf, &.{ 0x62, 0xe1, 0x7d, 0x08, 0x6e, 0xc0 });
    try vmovGprToXmm(&buf, a, true, 16, .rax);
    try check(&buf, &.{ 0x62, 0xe1, 0xfd, 0x08, 0x6e, 0xc0 });
    try vmovXmmToGpr(&buf, a, false, .rax, 16);
    try check(&buf, &.{ 0x62, 0xe1, 0x7d, 0x08, 0x7e, 0xc0 });
    try vmovXmmToGpr(&buf, a, true, .rax, 16);
    try check(&buf, &.{ 0x62, 0xe1, 0xfd, 0x08, 0x7e, 0xc0 });

    // Opmask compares, kmovq/kmovd, vpmovm2*, 512-bit insert/extract, GPR broadcasts, min/max, and 512-bit FP/dqu8/32.
    try vpbroadcastbGpr(&buf, a, .v512, 0, .r10);
    try check(&buf, &.{ 0x62, 0xd2, 0x7d, 0x48, 0x7a, 0xc2 });
    try vpbroadcastbGpr(&buf, a, .v512, 0, .rax);
    try check(&buf, &.{ 0x62, 0xf2, 0x7d, 0x48, 0x7a, 0xc0 });
    try vpbroadcastdGpr(&buf, a, .v512, 0, .rax);
    try check(&buf, &.{ 0x62, 0xf2, 0x7d, 0x48, 0x7c, 0xc0 });
    try vpbroadcastqGpr(&buf, a, .v512, 0, .r10);
    try check(&buf, &.{ 0x62, 0xd2, 0xfd, 0x48, 0x7c, 0xc2 });
    try vmovdqu8LoadIndexed(&buf, a, .v512, 1, .rcx, .rax, .x1, 0);
    try check(&buf, &.{ 0x62, 0xf1, 0x7f, 0x48, 0x6f, 0x0c, 0x01 });
    try vmovdqu8Load(&buf, a, .v512, 1, .rcx, 0);
    try check(&buf, &.{ 0x62, 0xf1, 0x7f, 0x48, 0x6f, 0x09 });
    try vmovdqu32Load(&buf, a, .v512, 20, .rdi, 64);
    try check(&buf, &.{ 0x62, 0xe1, 0x7e, 0x48, 0x6f, 0x67, 0x01 });
    try vmovdqu32Store(&buf, a, .v512, .rdi, 64, 20);
    try check(&buf, &.{ 0x62, 0xe1, 0x7e, 0x48, 0x7f, 0x67, 0x01 });
    try vmovdqa32(&buf, a, .v512, 20, 21);
    try check(&buf, &.{ 0x62, 0xa1, 0x7d, 0x48, 0x6f, 0xe5 });
    try vpcmpeqb(&buf, a, .v512, 1, 1, 0);
    try check(&buf, &.{ 0x62, 0xf1, 0x75, 0x48, 0x74, 0xc8 });
    try vpcmpeqb(&buf, a, .v512, 7, 31, 16);
    try check(&buf, &.{ 0x62, 0xb1, 0x05, 0x40, 0x74, 0xf8 });
    try vpcmpeqw(&buf, a, .v512, 1, 4, 5);
    try check(&buf, &.{ 0x62, 0xf1, 0x5d, 0x48, 0x75, 0xcd });
    try vpcmpeqd(&buf, a, .v512, 1, 4, 5);
    try check(&buf, &.{ 0x62, 0xf1, 0x5d, 0x48, 0x76, 0xcd });
    try vpcmpeqq(&buf, a, .v512, 1, 4, 5);
    try check(&buf, &.{ 0x62, 0xf2, 0xdd, 0x48, 0x29, 0xcd });
    try vpcmpgtb(&buf, a, .v512, 1, 20, 21);
    try check(&buf, &.{ 0x62, 0xb1, 0x5d, 0x40, 0x64, 0xcd });
    try vpcmpgtw(&buf, a, .v512, 1, 20, 21);
    try check(&buf, &.{ 0x62, 0xb1, 0x5d, 0x40, 0x65, 0xcd });
    try vpcmpgtd(&buf, a, .v512, 1, 20, 21);
    try check(&buf, &.{ 0x62, 0xb1, 0x5d, 0x40, 0x66, 0xcd });
    try vpcmpgtq(&buf, a, .v512, 1, 20, 21);
    try check(&buf, &.{ 0x62, 0xb2, 0xdd, 0x40, 0x37, 0xcd });
    try vpmovm2b(&buf, a, .v512, 6, 1);
    try check(&buf, &.{ 0x62, 0xf2, 0x7e, 0x48, 0x28, 0xf1 });
    try vpmovm2w(&buf, a, .v512, 22, 1);
    try check(&buf, &.{ 0x62, 0xe2, 0xfe, 0x48, 0x28, 0xf1 });
    try vpmovm2d(&buf, a, .v512, 22, 1);
    try check(&buf, &.{ 0x62, 0xe2, 0x7e, 0x48, 0x38, 0xf1 });
    try vpmovm2q(&buf, a, .v512, 22, 7);
    try check(&buf, &.{ 0x62, 0xe2, 0xfe, 0x48, 0x38, 0xf7 });
    try vpmovb2m(&buf, a, .v256, 1, 20);
    try check(&buf, &.{ 0x62, 0xb2, 0x7e, 0x28, 0x29, 0xcc });
    try vpmovb2m(&buf, a, .v512, 1, 4);
    try check(&buf, &.{ 0x62, 0xf2, 0x7e, 0x48, 0x29, 0xcc });
    try vpmovb2m(&buf, a, .v512, 1, 25);
    try check(&buf, &.{ 0x62, 0x92, 0x7e, 0x48, 0x29, 0xc9 });
    try kmovqGpr(&buf, a, .rdx, 1);
    try check(&buf, &.{ 0xc4, 0xe1, 0xfb, 0x93, 0xd1 });
    try kmovqGpr(&buf, a, .r15, 7);
    try check(&buf, &.{ 0xc4, 0x61, 0xfb, 0x93, 0xff });
    try kmovdGpr(&buf, a, .rdx, 1);
    try check(&buf, &.{ 0xc5, 0xfb, 0x93, 0xd1 });
    try vextracti64x4(&buf, a, 0, 1, 1);
    try check(&buf, &.{ 0x62, 0xf3, 0xfd, 0x48, 0x3b, 0xc8, 0x01 });
    try vextracti64x4(&buf, a, 16, 31, 1);
    try check(&buf, &.{ 0x62, 0x23, 0xfd, 0x48, 0x3b, 0xf8, 0x01 });
    try vextracti64x4(&buf, a, 16, 16, 0);
    try check(&buf, &.{ 0x62, 0xa3, 0xfd, 0x48, 0x3b, 0xc0, 0x00 });
    try vinserti64x4(&buf, a, 0, 1, 2, 1);
    try check(&buf, &.{ 0x62, 0xf3, 0xf5, 0x48, 0x3a, 0xc2, 0x01 });
    try vinserti64x4(&buf, a, 20, 21, 16, 1);
    try check(&buf, &.{ 0x62, 0xa3, 0xd5, 0x40, 0x3a, 0xe0, 0x01 });
    try vextractf64x4(&buf, a, 0, 1, 1);
    try check(&buf, &.{ 0x62, 0xf3, 0xfd, 0x48, 0x1b, 0xc8, 0x01 });
    try vinsertf64x4(&buf, a, 0, 1, 2, 1);
    try check(&buf, &.{ 0x62, 0xf3, 0xf5, 0x48, 0x1a, 0xc2, 0x01 });
    try vpmaxsd(&buf, a, .v512, 0, 1, 2);
    try check(&buf, &.{ 0x62, 0xf2, 0x75, 0x48, 0x3d, 0xc2 });
    try vpminsd(&buf, a, .v512, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa2, 0x55, 0x40, 0x39, 0xe6 });
    try vpmaxsq(&buf, a, .v512, 0, 1, 2);
    try check(&buf, &.{ 0x62, 0xf2, 0xf5, 0x48, 0x3d, 0xc2 });
    try vpminsq(&buf, a, .v512, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa2, 0xd5, 0x40, 0x39, 0xe6 });
    try vaddps(&buf, a, .v512, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0x54, 0x40, 0x58, 0xe6 });
    try vsubps(&buf, a, .v512, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0x54, 0x40, 0x5c, 0xe6 });
    try vmulps(&buf, a, .v512, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0x54, 0x40, 0x59, 0xe6 });
    try vdivps(&buf, a, .v512, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0x54, 0x40, 0x5e, 0xe6 });
    try vsubpd(&buf, a, .v512, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0xd5, 0x40, 0x5c, 0xe6 });
    try vdivpd(&buf, a, .v512, 20, 21, 22);
    try check(&buf, &.{ 0x62, 0xa1, 0xd5, 0x40, 0x5e, 0xe6 });
}
