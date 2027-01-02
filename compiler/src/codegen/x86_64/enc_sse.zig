//! Scalar floats live in XMM registers when allocated there, with xmm0 and xmm1
//! reserved as scratch across both SysV and Win64 ABIs.
const std = @import("std");
const assert = std.debug.assert;
const enc = @import("enc.zig");
const evex = @import("enc_evex.zig");
const common = @import("../common.zig");
const mir = @import("../mfunc.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const FP = @import("../regalloc_check.zig").FP;
const Allocator = std.mem.Allocator;
const mem = std.mem;

const skip = enc.forward;
const bind = enc.bind;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const math = std.math;

pub fn xmmHome(loc: common.Loc) ?u4 {
    return if (loc.tag == .reg and loc.val >= FP) @intCast(loc.val - FP) else null;
}

/// Emits a zero-dependency 1-instruction vector idiom (`pxor`/`vpxor`/`vpxord` for 0,
/// `pcmpeqd`/`vpcmpeqd`/`vpternlogd 0xff` for all-ones) when `val_id` is a matching constant.
fn emitConstVecSplat(c: anytype, vl: evex.VL, op: ssa.VectorOp, val_id: u32, out: u5) !bool {
    if (c.f.insts.items(.op)[val_id] != .const_u64) return false;
    const lane_mask: u64 = switch (op) {
        .splat => 0xff,
        .vsplat32 => 0xffff_ffff,
        .vsplat64 => math.maxInt(u64),
        else => return false,
    };
    const masked = c.f.constValueAt(val_id) & lane_mask;
    if (masked == 0) {
        if (vl == .v512 or out >= 16) {
            assert(c.cpu.avx512f);
            if (vl != .v512) assert(c.cpu.avx512vl);
            try evex.rr(c.b, c.a, 1, 1, false, vl, 0xef, out, out, out);
        } else if (vl == .v256) {
            try vexRRW(c, 1, 1, false, true, 0xef, @intCast(out), @intCast(out), @intCast(out));
        } else {
            try xmmRR(c, 0x66, 0xef, @intCast(out), @intCast(out));
        }
        return true;
    }
    if (masked == lane_mask) {
        if (vl == .v512 or out >= 16) {
            assert(c.cpu.avx512f);
            if (vl != .v512) assert(c.cpu.avx512vl);
            try evex.vpternlogd(c.b, c.a, vl, out, out, out, 0xff);
        } else if (vl == .v256) {
            if (!c.cpu.avx2) return false;
            try vexRRW(c, 1, 1, false, true, 0x76, @intCast(out), @intCast(out), @intCast(out));
        } else {
            try xmmRR(c, 0x66, 0x76, @intCast(out), @intCast(out));
        }
        return true;
    }
    return false;
}

fn sseRex(b: anytype, a: Allocator, w: bool, r: u4, m: u4) !void {
    const p: u8 = 0x40 | (if (w) @as(u8, 8) else 0) | (@as(u8, r >> 3) << 2) | (m >> 3);
    if (p != 0x40) try b.append(a, p);
}

fn modrmReg(r: u4, m: u4) u8 {
    return 0xc0 | (@as(u8, r & 7) << 3) | (m & 7);
}

/// Emits a 2-byte (`0xC5`) VEX prefix when `map == 1`, `W == 0`, `X == 0`, and `B == 0`,
/// falling back to 3-byte (`0xC4`) otherwise.
fn vexPrefix(
    b: anytype,
    a: Allocator,
    map: u5,
    pp: u2,
    wide_w: bool,
    wide_vec: bool,
    r_hi: u1,
    x_hi: u1,
    b_hi: u1,
    vvvv: u4,
) !void {
    assert(map >= 1);
    assert(map <= 3);
    const low: u8 = ((~@as(u8, vvvv) & 0xf) << 3) | (@as(u8, @intFromBool(wide_vec)) << 2) | pp;
    if (map == 1 and !wide_w and x_hi == 0 and b_hi == 0) {
        const b1: u8 = (@as(u8, r_hi ^ 1) << 7) | low;
        return b.appendSlice(a, &.{ 0xc5, b1 });
    }
    const b1: u8 = (@as(u8, r_hi ^ 1) << 7) |
        (@as(u8, x_hi ^ 1) << 6) |
        (@as(u8, b_hi ^ 1) << 5) |
        map;
    const b2: u8 = (@as(u8, @intFromBool(wide_w)) << 7) | low;
    return b.appendSlice(a, &.{ 0xc4, b1, b2 });
}

fn vexMemW(
    b: anytype,
    a: Allocator,
    map: u5,
    pp: u2,
    wide_w: bool,
    wide_vec: bool,
    op: u8,
    r: u4,
    vvvv: u4,
    base: enc.Reg,
    d: i32,
) !void {
    assert(map == 1 or map == 2);
    const bm: u4 = @backingInt(base);
    const low_base: u8 = bm & 7;
    const fits8 = d >= -128 and d <= 127;
    const mode: u8 = if (d == 0 and low_base != 5) 0 else if (fits8) 1 else 2;
    try vexPrefix(b, a, map, pp, wide_w, wide_vec, @truncate(r >> 3), 0, @truncate(bm >> 3), vvvv);
    try b.appendSlice(a, &.{ op, (mode << 6) | (@as(u8, r & 7) << 3) | low_base });
    if (low_base == 4) try b.append(a, 0x24);
    if (mode == 1) {
        try b.append(a, @bitCast(@as(i8, @intCast(d))));
    } else if (mode == 2) {
        var bytes: [4]u8 = undefined;
        mem.writeInt(i32, &bytes, d, .little);
        try b.appendSlice(a, &bytes);
    }
}

fn vexMem(
    b: anytype,
    a: Allocator,
    map: u5,
    pp: u2,
    wide: bool,
    op: u8,
    r: u4,
    vvvv: u4,
    base: enc.Reg,
    d: i32,
) !void {
    return vexMemW(b, a, map, pp, wide, false, op, r, vvvv, base, d);
}

fn vexIndexedW(
    b: anytype,
    a: Allocator,
    map: u5,
    pp: u2,
    wide_w: bool,
    wide_vec: bool,
    op: u8,
    r: u4,
    vvvv: u4,
    base: enc.Reg,
    index: enc.Reg,
    scale: enc.Scale,
    d: i32,
) !void {
    assert(map == 1 or map == 2);
    assert(index != .rsp);
    const bm: u4 = @backingInt(base);
    const xm: u4 = @backingInt(index);
    const low_base: u8 = bm & 7;
    const fits8 = d >= -128 and d <= 127;
    const mode: u8 = if (d == 0 and low_base != 5) 0 else if (fits8) 1 else 2;
    const sib: u8 = (@as(u8, @backingInt(scale)) << 6) | (@as(u8, xm & 7) << 3) | low_base;
    try vexPrefix(b, a, map, pp, wide_w, wide_vec, @truncate(r >> 3), @truncate(xm >> 3), @truncate(bm >> 3), vvvv);
    try b.appendSlice(a, &.{ op, (mode << 6) | (@as(u8, r & 7) << 3) | 4, sib });
    if (mode == 1) {
        try b.append(a, @bitCast(@as(i8, @intCast(d))));
    } else if (mode == 2) {
        var bytes: [4]u8 = undefined;
        mem.writeInt(i32, &bytes, d, .little);
        try b.appendSlice(a, &bytes);
    }
}

fn vexIndexed(
    b: anytype,
    a: Allocator,
    map: u5,
    pp: u2,
    wide: bool,
    op: u8,
    r: u4,
    vvvv: u4,
    base: enc.Reg,
    index: enc.Reg,
    scale: enc.Scale,
    d: i32,
) !void {
    return vexIndexedW(b, a, map, pp, wide, false, op, r, vvvv, base, index, scale, d);
}

pub fn movaps(c: anytype, dst: u4, src: u4) !void {
    if (dst == src) return;
    if (c.cpu.avx) return vexRR(c, 1, 0, false, 0x28, dst, 0, src);
    try sseRex(c.b, c.a, false, dst, src);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x28, modrmReg(dst, src) });
}

pub fn pxorZero(c: anytype, dst: u4) !void {
    if (c.cpu.avx) return vexRR(c, 1, 1, false, 0xef, dst, dst, dst);
    try c.b.append(c.a, 0x66);
    try sseRex(c.b, c.a, false, dst, dst);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0xef, modrmReg(dst, dst) });
}

pub fn movGprToXmm(c: anytype, dst: u4, src: enc.Reg, single: bool) !void {
    const m: u4 = @backingInt(src);
    if (c.cpu.avx) return vexRR(c, 1, 1, !single, 0x6e, dst, 0, m);
    try c.b.append(c.a, 0x66);
    try sseRex(c.b, c.a, !single, dst, m);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x6e, modrmReg(dst, m) });
}

pub fn movXmmToGpr(c: anytype, dst: enc.Reg, src: u4, single: bool) !void {
    const m: u4 = @backingInt(dst);
    if (c.cpu.avx) return vexRR(c, 1, 1, !single, 0x7e, src, 0, m);
    try c.b.append(c.a, 0x66);
    try sseRex(c.b, c.a, !single, src, m);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x7e, modrmReg(src, m) });
}

pub fn pshufd(c: anytype, dst: u4, src: u4, imm8: u8) !void {
    try xmmRRI(c, 0x66, 0x70, dst, src, imm8);
}

pub fn punpcklqdq(c: anytype, dst: u4, src: u4) !void {
    try xmmRR(c, 0x66, 0x6c, dst, src);
}

pub fn psrldq(c: anytype, dst: u4, count: u8) !void {
    try xmmShiftImm(c, 0x73, 3, dst, count);
}

pub fn loadRspXmm16(c: anytype, index: u4, d: i32) !void {
    if (c.cpu.avx) return vexMem(c.b, c.a, 1, 0, false, 0x10, index, 0, .rsp, d);
    return enc.loadRspXmm(c.b, c.a, index, d);
}

pub fn storeRspXmm16(c: anytype, index: u4, d: i32) !void {
    if (c.cpu.avx) return vexMem(c.b, c.a, 1, 0, false, 0x11, index, 0, .rsp, d);
    return enc.storeRspXmm(c.b, c.a, index, d);
}

fn xmmMem(b: anytype, a: Allocator, single: bool, op: u8, r: u4, base: enc.Reg, d: i32) !void {
    const bm: u4 = @backingInt(base);
    const low_base: u8 = bm & 7;
    const fits8 = d >= -128 and d <= 127;
    const mode: u8 = if (d == 0 and low_base != 5) 0 else if (fits8) 1 else 2;
    try b.append(a, if (single) 0xf3 else 0xf2);
    try sseRex(b, a, false, r, bm);
    try b.appendSlice(a, &.{ 0x0f, op, (mode << 6) | (@as(u8, r & 7) << 3) | low_base });
    if (low_base == 4) try b.append(a, 0x24);
    if (mode == 1) {
        try b.append(a, @bitCast(@as(i8, @intCast(d))));
    } else if (mode == 2) {
        var bytes: [4]u8 = undefined;
        mem.writeInt(i32, &bytes, d, .little);
        try b.appendSlice(a, &bytes);
    }
}

pub fn loadXmmMem(c: anytype, dst: u4, base: enc.Reg, d: i32, single: bool) !void {
    if (c.cpu.avx) return vexMem(c.b, c.a, 1, if (single) 2 else 3, false, 0x10, dst, 0, base, d);
    try xmmMem(c.b, c.a, single, 0x10, dst, base, d);
}

pub fn storeXmmMem(c: anytype, src: u4, base: enc.Reg, d: i32, single: bool) !void {
    if (c.cpu.avx) return vexMem(c.b, c.a, 1, if (single) 2 else 3, false, 0x11, src, 0, base, d);
    try xmmMem(c.b, c.a, single, 0x11, src, base, d);
}

fn xmmIndexed(
    b: anytype,
    a: Allocator,
    single: bool,
    op: u8,
    r: u4,
    base: enc.Reg,
    index: enc.Reg,
    scale: enc.Scale,
    d: i32,
) !void {
    assert(index != .rsp);
    const bm: u4 = @backingInt(base);
    const xm: u4 = @backingInt(index);
    const low_base: u8 = bm & 7;
    const fits8 = d >= -128 and d <= 127;
    const mode: u8 = if (d == 0 and low_base != 5) 0 else if (fits8) 1 else 2;
    try b.append(a, if (single) 0xf3 else 0xf2);
    const p: u8 = 0x40 | (@as(u8, r >> 3) << 2) | (@as(u8, xm >> 3) << 1) | (bm >> 3);
    if (p != 0x40) try b.append(a, p);
    const sib: u8 = (@as(u8, @backingInt(scale)) << 6) | (@as(u8, xm & 7) << 3) | low_base;
    try b.appendSlice(a, &.{ 0x0f, op, (mode << 6) | (@as(u8, r & 7) << 3) | 4, sib });
    if (mode == 1) {
        try b.append(a, @bitCast(@as(i8, @intCast(d))));
    } else if (mode == 2) {
        var bytes: [4]u8 = undefined;
        mem.writeInt(i32, &bytes, d, .little);
        try b.appendSlice(a, &bytes);
    }
}

pub fn loadXmmIndexed(
    c: anytype,
    dst: u4,
    base: enc.Reg,
    index: enc.Reg,
    scale: enc.Scale,
    d: i32,
    single: bool,
) !void {
    if (c.cpu.avx) return vexIndexed(c.b, c.a, 1, if (single) 2 else 3, false, 0x10, dst, 0, base, index, scale, d);
    try xmmIndexed(c.b, c.a, single, 0x10, dst, base, index, scale, d);
}

pub fn storeXmmIndexed(
    c: anytype,
    src: u4,
    base: enc.Reg,
    index: enc.Reg,
    scale: enc.Scale,
    d: i32,
    single: bool,
) !void {
    if (c.cpu.avx) return vexIndexed(c.b, c.a, 1, if (single) 2 else 3, false, 0x11, src, 0, base, index, scale, d);
    try xmmIndexed(c.b, c.a, single, 0x11, src, base, index, scale, d);
}

fn fpOp(b: anytype, a: Allocator, single: bool, opcode: u8, dst: u4, src: u4) !void {
    try b.append(a, if (single) 0xf3 else 0xf2);
    try sseRex(b, a, false, dst, src);
    try b.appendSlice(a, &.{ 0x0f, opcode, modrmReg(dst, src) });
}

fn fpOp3(c: anytype, single: bool, opcode: u8, dst: u4, lhs: u4, rhs: u4) !void {
    assert(c.cpu.avx);
    try vexRR(c, 1, if (single) 2 else 3, false, opcode, dst, lhs, rhs);
}

pub fn fpOpMem(c: anytype, single: bool, opcode: u8, dst: u4, lhs: u4, base: enc.Reg, d: i32) !void {
    if (c.cpu.avx) return vexMem(c.b, c.a, 1, if (single) 2 else 3, false, opcode, dst, lhs, base, d);
    assert(dst == lhs);
    try xmmMem(c.b, c.a, single, opcode, dst, base, d);
}

pub fn fpOpIndexed(
    c: anytype,
    single: bool,
    opcode: u8,
    dst: u4,
    lhs: u4,
    base: enc.Reg,
    index: enc.Reg,
    scale: enc.Scale,
    d: i32,
) !void {
    if (c.cpu.avx) return vexIndexed(c.b, c.a, 1, if (single) 2 else 3, false, opcode, dst, lhs, base, index, scale, d);
    assert(dst == lhs);
    try xmmIndexed(c.b, c.a, single, opcode, dst, base, index, scale, d);
}

fn xorFp(c: anytype, single: bool, dst: u4, lhs: u4, rhs: u4) !void {
    if (c.cpu.avx) return vexRR(c, 1, if (single) 0 else 1, false, 0x57, dst, lhs, rhs);
    assert(dst == lhs);
    if (!single) try c.b.append(c.a, 0x66);
    try sseRex(c.b, c.a, false, dst, rhs);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x57, modrmReg(dst, rhs) });
}

fn ucomi(c: anytype, single: bool, left: u4, right: u4) !void {
    if (c.cpu.avx) return vexRR(c, 1, if (single) 0 else 1, false, 0x2e, left, 0, right);
    if (!single) try c.b.append(c.a, 0x66);
    try sseRex(c.b, c.a, false, left, right);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x2e, modrmReg(left, right) });
}

fn cvtFp(c: anytype, to_single: bool, dst: u4, src: u4) !void {
    if (c.cpu.avx) return vexRR(c, 1, if (to_single) 3 else 2, false, 0x5a, dst, src, src);
    try c.b.append(c.a, if (to_single) 0xf2 else 0xf3);
    try sseRex(c.b, c.a, false, dst, src);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x5a, modrmReg(dst, src) });
}

fn cvtsi2fp(c: anytype, single: bool, dst: u4, src: enc.Reg) !void {
    const m: u4 = @backingInt(src);
    if (c.cpu.avx) {
        // Zero `dst` before VCVTSI2SD/SS to break any false dependency on its upper bits.
        try pxorZero(c, dst);
        return vexRR(c, 1, if (single) 2 else 3, true, 0x2a, dst, dst, m);
    }
    try c.b.append(c.a, if (single) 0xf3 else 0xf2);
    try sseRex(c.b, c.a, true, dst, m);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x2a, modrmReg(dst, m) });
}

fn cvttsd2si64(c: anytype, dst: enc.Reg, src: u4) !void {
    const d: u4 = @backingInt(dst);
    if (c.cpu.avx) return vexRR(c, 1, 3, true, 0x2c, d, 0, src);
    try c.b.append(c.a, 0xf2);
    try sseRex(c.b, c.a, true, d, src);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x2c, modrmReg(d, src) });
}

pub fn storeXmmResult(c: anytype, dst: common.Loc, src: u4, single: bool) !void {
    switch (dst.tag) {
        .none => return,
        .reg => {
            if (xmmHome(dst)) |r| return movaps(c, r, src);
            return movXmmToGpr(c, @fromBackingInt(@intCast(dst.val)), src, single);
        },
        .spill => {
            if (!single) return storeXmmMem(c, src, .rsp, @intCast(dst.val), false);
            try movXmmToGpr(c, .rax, src, true);
            return enc.storeRsp64(c.b, c.a, .rax, @intCast(dst.val));
        },
        .stack_obj, .remat => return error.UnsupportedOp,
    }
}

fn toInteger(c: anytype, unsigned: bool) !void {
    const b = c.b;
    const a = c.a;
    // Match FCVTZS/FCVTZU on NaN and on out-of-range inputs.
    if (unsigned) {
        // MAXSD picks its second operand for unordered inputs.
        try pxorZero(c, 1);
        if (c.cpu.avx) {
            try fpOp3(c, false, 0x5f, 0, 0, 1);
        } else {
            try fpOp(b, a, false, 0x5f, 0, 1);
        }
    }
    try enc.movImm64(b, a, .r10, @bitCast(@as(f64, 0x1p63)));
    try movGprToXmm(c, 1, .r10, false);
    try ucomi(c, false, 0, 1);
    if (!unsigned) {
        // CVTTSD2SI already returns INT_MIN for negative overflow.
        try cvttsd2si64(c, .rax, 0);
        try enc.movImm64(b, a, .r10, 0x7fffffffffffffff);
        try b.appendSlice(a, "\x49\x0f\x43\xc2"); // cmovae rax,r10
        try enc.movImm32(b, a, .r10, 0);
        return b.appendSlice(a, "\x49\x0f\x4a\xc2"); // cmovp rax,r10
    }
    const high = try skip(c, .ae);
    try cvttsd2si64(c, .rax, 0);
    // Conversion preserves flags.
    const done = try skip(c, .b);
    bind(c, high);
    // Subtraction is exact in [2^63,2^64). On overflow, conversion
    // yields INT_MIN, so setting the high bit again gives carry.
    if (c.cpu.avx) {
        try fpOp3(c, false, 0x5c, 0, 0, 1);
    } else {
        try fpOp(b, a, false, 0x5c, 0, 1);
    }
    try cvttsd2si64(c, .rax, 0);
    try b.appendSlice(a, "\x48\x0f\xba\xe8\x3f");
    const valid = try skip(c, .ae);
    try enc.movImm64(b, a, .rax, 0xffffffffffffffff);
    bind(c, valid);
    bind(c, done);
}

pub fn arithmetic(c: anytype, i: usize, row: mir.Inst, held: mir.VReg) !void {
    const b = c.b;
    const a = c.a;
    const single = row.fp.bank == .s;
    const dst = c.loc[i];
    const target: u4 = if (row.fp.forward) 0 else xmmHome(dst) orelse 0;
    if (row.fp.op == .neg) {
        const left_in_xmm = row.lhs == held or xmmHome(c.loc[row.lhs.id()]) != null;
        if (target == 0 and !row.fp.forward and !left_in_xmm) {
            try c.read(row.lhs.id(), .rax);
            try enc.movImmAuto(b, a, .r10, if (single) 1 << 31 else 1 << 63);
            try enc.xorReg64(b, a, .rax, .r10);
            return c.emitMove(dst, .{ .tag = .reg, .val = 0 });
        }
        const left: u4 = if (row.lhs == held) 0 else try c.loadXmm(row.lhs.id(), target, single);
        const mask_xmm: u4 = if (target == 1 or left == 1) 0 else 1;
        assert(mask_xmm != left);
        try enc.movImmAuto(b, a, .r10, if (single) 1 << 31 else 1 << 63);
        try movGprToXmm(c, mask_xmm, .r10, single);
        if (c.cpu.avx) {
            try xorFp(c, single, target, left, mask_xmm);
        } else {
            if (left != target) try movaps(c, target, left);
            try xorFp(c, single, target, target, mask_xmm);
        }
        if (row.fp.forward or xmmHome(dst) != null) return;
        return storeXmmResult(c, dst, 0, single);
    }
    const opcode: u8 = switch (row.fp.op) {
        .add => 0x58,
        .sub => 0x5c,
        .mul => 0x59,
        .div => 0x5e,
        .sqrt => 0x51,
        .neg => unreachable,
    };
    if (row.fp.op == .sqrt) {
        const left: u4 = if (row.lhs == held) 0 else try c.loadXmm(row.lhs.id(), 0, single);
        if (c.cpu.avx) {
            try fpOp3(c, single, opcode, target, left, left);
        } else {
            try fpOp(b, a, single, opcode, target, left);
        }
        if (row.fp.forward or xmmHome(dst) != null) return;
        return storeXmmResult(c, dst, 0, single);
    }
    const lhs_held = row.lhs == held;
    const rhs_held = row.rhs == held;
    const commutative = row.fp.op == .add or row.fp.op == .mul;
    const fold_rhs = row.lhs != row.rhs and !rhs_held and c.loc[row.rhs.id()].tag == .spill;
    const fold_lhs = !fold_rhs and commutative and row.lhs != row.rhs and !lhs_held and
        c.loc[row.lhs.id()].tag == .spill;
    if (fold_rhs or fold_lhs) {
        const mem_id = if (fold_rhs) row.rhs.id() else row.lhs.id();
        const reg_id = if (fold_rhs) row.lhs.id() else row.rhs.id();
        const reg_held = if (fold_rhs) lhs_held else rhs_held;
        const addr = c.spillAddr(c.loc[mem_id].val);
        if (c.cpu.avx) {
            const left: u4 = if (reg_held) 0 else try c.loadXmm(reg_id, 0, single);
            try fpOpMem(c, single, opcode, target, left, addr.base, addr.disp);
        } else {
            const left: u4 = if (reg_held) 0 else try c.loadXmm(reg_id, target, single);
            if (left != target) try movaps(c, target, left);
            try fpOpMem(c, single, opcode, target, target, addr.base, addr.disp);
        }
        if (row.fp.forward or xmmHome(dst) != null) return;
        return storeXmmResult(c, dst, 0, single);
    }
    if (c.cpu.avx) {
        const lhs_scratch: u4 = if (rhs_held) 1 else 0;
        const left: u4 = if (lhs_held) 0 else try c.loadXmm(row.lhs.id(), lhs_scratch, single);
        const rhs_scratch: u4 = if (left == 1) 0 else 1;
        const right: u4 = if (row.rhs == row.lhs)
            left
        else if (rhs_held)
            0
        else
            try c.loadXmm(row.rhs.id(), rhs_scratch, single);
        assert(left != right or row.lhs == row.rhs);
        try fpOp3(c, single, opcode, target, left, right);
        if (row.fp.forward or xmmHome(dst) != null) return;
        return storeXmmResult(c, dst, 0, single);
    }
    const rhs_home = xmmHome(c.loc[row.rhs.id()]);
    const lhs_scratch: u4 = if (target != 0 and rhs_home != target) target else if (rhs_held) 1 else 0;
    const left: u4 = if (lhs_held) 0 else try c.loadXmm(row.lhs.id(), lhs_scratch, single);
    const rhs_scratch: u4 = if (left == 1) 0 else 1;
    const right: u4 = if (row.rhs == row.lhs)
        left
    else if (rhs_held)
        0
    else
        try c.loadXmm(row.rhs.id(), rhs_scratch, single);
    assert(left != right or row.lhs == row.rhs);
    if (left == target) {
        try fpOp(b, a, single, opcode, target, right);
    } else if (right == target and commutative) {
        try fpOp(b, a, single, opcode, target, left);
    } else if (right != target) {
        try movaps(c, target, left);
        try fpOp(b, a, single, opcode, target, right);
    } else {
        const tmp: u4 = if (target == 0) 1 else 0;
        if (left != tmp) try movaps(c, tmp, left);
        try fpOp(b, a, single, opcode, tmp, right);
        try movaps(c, target, tmp);
    }
    if (row.fp.forward or xmmHome(dst) != null) return;
    return storeXmmResult(c, dst, 0, single);
}

fn emitReinterpret(c: anytype, dst: common.Loc, x: ssa.Inst) !void {
    if (dst.tag == .none) return;
    const b = c.b;
    const a = c.a;
    const src = c.loc[x.lhs];
    const single = x.ty == .f32;
    const src_single = c.f.insts.items(.ty)[x.lhs] == .f32;
    if (x.ty == .u16) {
        if (xmmHome(src)) |s| {
            try movXmmToGpr(c, .rax, s, true);
        } else {
            try c.read(x.lhs, .rax);
        }
        try @import("scalar.zig").narrow(c);
        return c.emitMove(dst, .{ .tag = .reg, .val = 0 });
    }
    if (xmmHome(dst)) |d| {
        if (xmmHome(src)) |s| {
            if (!single and !src_single) return movaps(c, d, s);
            // Mask to the low 32 bits across f32 reinterpretation so upper bits never leak.
            try movXmmToGpr(c, .rax, s, true);
            return movGprToXmm(c, d, .rax, true);
        }
        if (src.tag == .spill and (single or src_single)) {
            try c.read(x.lhs, .rax);
            return movGprToXmm(c, d, .rax, true);
        }
        return c.readXmm(x.lhs, d, single or src_single);
    }
    if (xmmHome(src)) |s| {
        if (dst.tag == .reg) {
            return movXmmToGpr(c, @fromBackingInt(@intCast(dst.val)), s, single or src_single);
        }
        if (!single and !src_single and dst.tag == .spill) {
            return storeXmmMem(c, s, .rsp, @intCast(dst.val), false);
        }
        try movXmmToGpr(c, .rax, s, single or src_single);
        return c.emitMove(dst, .{ .tag = .reg, .val = 0 });
    }
    if (single or src_single) {
        const rd: enc.Reg = if (dst.tag == .reg) @fromBackingInt(@intCast(dst.val)) else .rax;
        try c.read(x.lhs, rd);
        try enc.movReg32(b, a, rd, rd);
        if (dst.tag != .reg) return c.emitMove(dst, .{ .tag = .reg, .val = 0 });
        return;
    }
    return c.emitMove(dst, src);
}

fn emitUnsignedToFloat(c: anytype, dst: common.Loc, x: ssa.Inst, single: bool) !void {
    const b = c.b;
    const a = c.a;
    const target = xmmHome(dst) orelse 0;
    try c.read(x.lhs, .rax);
    try enc.testReg64(b, a, .rax, .rax);
    const low = try skip(c, .ns);
    // Round the half to odd to preserve the sticky bit. Doubling
    // after the signed conversion then gives one rounding overall.
    try enc.movReg64(b, a, .r10, .rax);
    try enc.andImm64(b, a, .r10, 1);
    try enc.shrImm64(b, a, .rax, 1);
    try enc.orReg64(b, a, .rax, .r10);
    try cvtsi2fp(c, single, target, .rax);
    if (c.cpu.avx) {
        try fpOp3(c, single, 0x58, target, target, target);
    } else {
        try fpOp(b, a, single, 0x58, target, target);
    }
    try enc.jmpRel8(b, a, 0);
    const done = b.items.len;
    bind(c, low);
    try cvtsi2fp(c, single, target, .rax);
    bind(c, done);
    if (xmmHome(dst) != null) return;
    return storeXmmResult(c, dst, 0, single);
}

pub fn emit(c: anytype, i: usize, x: ssa.Inst) !void {
    const b = c.b;
    const a = c.a;
    const dst = c.loc[i];
    const single = x.ty == .f32;
    switch (x.op) {
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
            // Zero rax before setcc so partial-byte writes do not read stale scratch bits.
            try enc.xorReg32(b, a, .rax, .rax);
            const cc = (try compare(c, x)).?;
            // Unordered sets both ZF and PF.
            if (cc == .e)
                try b.appendSlice(a, "\x0f\x94\xc0\x0f\x9b\xc4\x20\xe0")
            else if (cc == .ne)
                try b.appendSlice(a, "\x0f\x95\xc0\x0f\x9a\xc4\x08\xe0")
            else
                try b.appendSlice(a, &.{ 0x0f, 0x90 | @as(u8, @backingInt(cc)), 0xc0 });
            try b.appendSlice(a, "\x0f\xb6\xc0");
            return c.emitMove(dst, .{ .tag = .reg, .val = 0 });
        },
        .reinterpret => return emitReinterpret(c, dst, x),
        .float_resize => {
            // Halves need F16C, which the baseline lacks: the caller uses library routines.
            const src_ty = c.f.insts.items(.ty)[x.lhs];
            if (!x.ty.isFloat() or !src_ty.isFloat()) return error.UnsupportedOp;
            const src_xmm = try c.loadXmm(x.lhs, 0, src_ty == .f32);
            const target = xmmHome(dst) orelse 0;
            try cvtFp(c, single, target, src_xmm);
            if (xmmHome(dst) != null) return;
            return storeXmmResult(c, dst, 0, single);
        },
        .i64_to_f64 => {
            const target = xmmHome(dst) orelse 0;
            const src_loc = c.loc[x.lhs];
            const gpr: enc.Reg = if (src_loc.tag == .reg and src_loc.val < FP)
                @fromBackingInt(@intCast(src_loc.val))
            else blk: {
                try c.read(x.lhs, .rax);
                break :blk .rax;
            };
            try cvtsi2fp(c, single, target, gpr);
            if (xmmHome(dst) != null) return;
            return storeXmmResult(c, dst, 0, single);
        },
        .u64_to_f64 => return emitUnsignedToFloat(c, dst, x, single),
        .f64_to_u64, .f64_to_i64 => {
            try c.readXmm(x.lhs, 0, false);
            try toInteger(c, x.op == .f64_to_u64);
            return c.emitMove(dst, .{ .tag = .reg, .val = 0 });
        },
        else => unreachable,
    }
}

/// Reverse operands so unordered
/// inputs (CF set) fail both above and above-or-equal.
pub fn compare(c: anytype, x: ssa.Inst) !?enc.Cond {
    const cc: enc.Cond = switch (x.op) {
        .fcmp_eq => .e,
        .fcmp_ne => .ne,
        .fcmp_lt => .a,
        .fcmp_le => .ae,
        else => return null,
    };
    const single = c.f.insts.items(.ty)[x.lhs] == .f32;
    const left = try c.loadXmm(x.lhs, 0, single);
    const right = if (x.rhs == x.lhs) left else try c.loadXmm(x.rhs, 1, single);
    try ucomi(c, single, right, left);
    return cc;
}

/// xmm0 times xmm1 in lanes of 32 bits. SSE2 multiplies only every second one.
fn emitProductU32x4(c: anytype) !void {
    try xmmRRI(c, 0x66, 0x70, 2, 0, 0xb1);
    try xmmRR(c, 0x66, 0xf4, 0, 1);
    try xmmRRI(c, 0x66, 0x70, 1, 1, 0xb1);
    try xmmRR(c, 0x66, 0xf4, 2, 1);
    try xmmRRI(c, 0x66, 0x70, 0, 0, 0x88);
    try xmmRRI(c, 0x66, 0x70, 2, 2, 0x88);
    try xmmRR(c, 0x66, 0x62, 0, 2);
}

fn rexXmm(c: anytype, wide: bool, reg_r: u4, rm_b: u4) !void {
    const p: u8 = 0x40 | (if (wide) @as(u8, 8) else 0) | ((@as(u8, reg_r) >> 3) << 2) | (@as(u8, rm_b) >> 3);
    if (p != 0x40) try c.b.append(c.a, p);
}

fn xmmRR(c: anytype, prefix: ?u8, opcode: u8, dst: u4, src: u4) !void {
    if (c.cpu.avx) {
        const pp: u2 = if (prefix == 0x66) 1 else 0;
        return vexRR(c, 1, pp, false, opcode, dst, dst, src);
    }
    if (prefix) |p| try c.b.append(c.a, p);
    try rexXmm(c, false, dst, src);
    try c.b.appendSlice(c.a, &.{ 0x0f, opcode, 0xc0 | (@as(u8, dst & 7) << 3) | (src & 7) });
}

fn xmmRR38(c: anytype, opcode: u8, dst: u4, src: u4) !void {
    if (c.cpu.avx) return vexRR(c, 2, 1, false, opcode, dst, dst, src);
    try c.b.append(c.a, 0x66);
    try rexXmm(c, false, dst, src);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x38, opcode, 0xc0 | (@as(u8, dst & 7) << 3) | (src & 7) });
}

fn emitEncodedSse(c: anytype, x86: ssa.Encoded.X86, dst: u4, src: u4) !void {
    assert(!x86.isWide256());
    if (c.cpu.avx) switch (x86.kind) {
        .op_66_0f38 => return vexRR(c, 2, 1, false, x86.opcode, dst, if (x86.onto) dst else 0, src),
        .op_66_0f => return vexRR(c, 1, 1, false, x86.opcode, dst, if (x86.onto) dst else 0, src),
        .op_0f38, .op_0f38_xmm0 => {},
        .vex256_66_0f, .vex256_66_0f38, .vex256_66_0f38_w1 => unreachable,
    };
    switch (x86.kind) {
        .op_66_0f38, .op_66_0f => try c.b.append(c.a, 0x66),
        .op_0f38, .op_0f38_xmm0 => {},
        .vex256_66_0f, .vex256_66_0f38, .vex256_66_0f38_w1 => unreachable,
    }
    try rexXmm(c, false, dst, src);
    try c.b.append(c.a, 0x0f);
    switch (x86.kind) {
        .op_0f38, .op_0f38_xmm0, .op_66_0f38 => try c.b.append(c.a, 0x38),
        .op_66_0f => {},
        .vex256_66_0f, .vex256_66_0f38, .vex256_66_0f38_w1 => unreachable,
    }
    try c.b.appendSlice(c.a, &.{ x86.opcode, modrmReg(dst, src) });
}

fn palignrSse(c: anytype, dst: u4, src: u4, imm8: u8) !void {
    try c.b.append(c.a, 0x66);
    try rexXmm(c, false, dst, src);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x3a, 0x0f, modrmReg(dst, src), imm8 });
}

pub fn vzeroupper(b: anytype, a: Allocator) !void {
    try b.appendSlice(a, "\xc5\xf8\x77");
}

/// VEX register-register encoding (`dst = src1 op src2`, L=0 for 128-bit XMM, L=1 for 256-bit YMM).
fn vexRRW(
    c: anytype,
    map: u5,
    pp: u2,
    wide_w: bool,
    wide_vec: bool,
    opcode: u8,
    dst: u4,
    src1: u4,
    src2: u4,
) !void {
    try vexPrefix(c.b, c.a, map, pp, wide_w, wide_vec, @truncate(dst >> 3), 0, @truncate(src2 >> 3), src1);
    try c.b.appendSlice(c.a, &.{ opcode, 0xc0 | (@as(u8, dst & 7) << 3) | (src2 & 7) });
}

/// 128-bit VEX register-register encoding (`dst = src1 op src2`, L=0).
fn vexRR(c: anytype, map: u5, pp: u2, wide: bool, opcode: u8, dst: u4, src1: u4, src2: u4) !void {
    return vexRRW(c, map, pp, wide, false, opcode, dst, src1, src2);
}

/// VEX immediate shift (`dst = shift(src, imm8)`, 66.0F, L=0 or L=1).
fn vexShiftImmW(c: anytype, opcode: u8, ext: u3, wide_vec: bool, dst: u4, src: u4, imm8: u8) !void {
    try vexPrefix(c.b, c.a, 1, 1, false, wide_vec, 0, 0, @truncate(src >> 3), dst);
    try c.b.appendSlice(c.a, &.{ opcode, 0xc0 | (@as(u8, ext) << 3) | (src & 7), imm8 });
}

/// 128-bit VEX immediate shift (`dst = shift(src, imm8)`, L=0, 66.0F).
fn vexShiftImm(c: anytype, opcode: u8, ext: u3, dst: u4, src: u4, imm8: u8) !void {
    return vexShiftImmW(c, opcode, ext, false, dst, src, imm8);
}

fn vexMemDisp(c: anytype, opcode: u8, wide_vec: bool, r: u4, base: enc.Reg, d: i32) !void {
    return vexMemW(c.b, c.a, 1, 2, false, wide_vec, opcode, r, 0, base, d);
}

fn sseVecMemDisp(c: anytype, opcode: u8, r: u4, base: enc.Reg, d: i32) !void {
    const bm: u4 = @backingInt(base);
    const low_base: u8 = bm & 7;
    const fits8 = d >= -128 and d <= 127;
    const mode: u8 = if (d == 0 and low_base != 5) 0 else if (fits8) 1 else 2;
    try c.b.append(c.a, 0xf3);
    try rexXmm(c, false, r, bm);
    try c.b.appendSlice(c.a, &.{ 0x0f, opcode, (mode << 6) | (@as(u8, r & 7) << 3) | low_base });
    if (low_base == 4) try c.b.append(c.a, 0x24);
    if (mode == 1) {
        try c.b.append(c.a, @bitCast(@as(i8, @intCast(d))));
    } else if (mode == 2) {
        var bytes: [4]u8 = undefined;
        mem.writeInt(i32, &bytes, d, .little);
        try c.b.appendSlice(c.a, &bytes);
    }
}

fn vecLoadMem(c: anytype, dst: u5, base: enc.Reg, d: i32, vl: evex.VL) !void {
    if (vl == .v512) {
        assert(c.cpu.avx512f);
        return evex.vmovdqu64Load(c.b, c.a, .v512, dst, base, d);
    }
    if (dst >= 16) {
        assert(c.cpu.avx512f and c.cpu.avx512vl);
        return evex.vmovdqu64Load(c.b, c.a, vl, dst, base, d);
    }
    const r: u4 = @intCast(dst);
    if (vl == .v256) {
        return vexMemDisp(c, 0x6f, true, r, base, d);
    }
    if (c.cpu.avx) return vexMemDisp(c, 0x6f, false, r, base, d);
    return sseVecMemDisp(c, 0x6f, r, base, d);
}

fn vecStoreMem(c: anytype, base: enc.Reg, d: i32, src: u5, vl: evex.VL) !void {
    if (vl == .v512) {
        assert(c.cpu.avx512f);
        return evex.vmovdqu64Store(c.b, c.a, .v512, base, d, src);
    }
    if (src >= 16) {
        assert(c.cpu.avx512f and c.cpu.avx512vl);
        return evex.vmovdqu64Store(c.b, c.a, vl, base, d, src);
    }
    const r: u4 = @intCast(src);
    if (vl == .v256) {
        return vexMemDisp(c, 0x7f, true, r, base, d);
    }
    if (c.cpu.avx) return vexMemDisp(c, 0x7f, false, r, base, d);
    return sseVecMemDisp(c, 0x7f, r, base, d);
}

fn vinserti128(c: anytype, dst: u5, lo: u5, hi: u5, lane: u8) !void {
    if (dst >= 16 or lo >= 16 or hi >= 16) {
        assert(c.cpu.avx512f and c.cpu.avx512vl);
        return evex.vinserti32x4(c.b, c.a, dst, lo, hi, lane);
    }
    const op: u8 = if (c.cpu.avx2) 0x38 else 0x18; // vinserti128 (AVX2) vs vinsertf128 (AVX)
    try vexRRW(c, 3, 1, false, true, op, @intCast(dst), @intCast(lo), @intCast(hi));
    try c.b.append(c.a, lane);
}

fn vextracti128(c: anytype, dst: u5, src: u5, lane: u8) !void {
    if (dst >= 16 or src >= 16) {
        assert(c.cpu.avx512f and c.cpu.avx512vl);
        return evex.vextracti32x4(c.b, c.a, dst, src, lane);
    }
    const op: u8 = if (c.cpu.avx2) 0x39 else 0x19; // vextracti128 (AVX2) vs vextractf128 (AVX)
    try vexRRW(c, 3, 1, false, true, op, @intCast(src), 0, @intCast(dst));
    try c.b.append(c.a, lane);
}

fn vpbroadcast(c: anytype, opcode: u8, dst: u5, src: u5) !void {
    if (dst < 16 and src < 16) {
        return vexRRW(c, 2, 1, false, true, opcode, @intCast(dst), 0, @intCast(src));
    }
    assert(c.cpu.avx512f and c.cpu.avx512vl);
    if (opcode == 0x58 or opcode == 0x59 or (opcode == 0x78 and c.cpu.avx512bw)) {
        return evex.rr(c.b, c.a, 2, 1, opcode == 0x59, .v256, opcode, dst, 0, src);
    }
    const s_lo: u4 = if (src >= 16) blk: {
        try xmmMov(c, 0, src);
        break :blk 0;
    } else @intCast(src);
    const d_lo: u4 = if (dst >= 16) 0 else @intCast(dst);
    try vexRRW(c, 2, 1, false, true, opcode, d_lo, 0, s_lo);
    if (dst >= 16) try ymmMov(c, dst, 0);
}

fn xmmRRI(c: anytype, prefix: ?u8, opcode: u8, dst: u4, src: u4, imm8: u8) !void {
    if (c.cpu.avx) {
        const pp: u2 = if (prefix == 0x66) 1 else 0;
        const vvvv: u4 = if (opcode == 0x70) 0 else dst;
        try vexRR(c, 1, pp, false, opcode, dst, vvvv, src);
        return c.b.append(c.a, imm8);
    }
    try xmmRR(c, prefix, opcode, dst, src);
    try c.b.append(c.a, imm8);
}

fn xmmShiftImm(c: anytype, opcode: u8, ext: u3, dst: u4, imm8: u8) !void {
    if (c.cpu.avx) return vexShiftImm(c, opcode, ext, dst, dst, imm8);
    try c.b.append(c.a, 0x66);
    try rexXmm(c, false, 0, dst);
    try c.b.appendSlice(c.a, &.{ 0x0f, opcode, 0xc0 | (@as(u8, ext) << 3) | (dst & 7), imm8 });
}

fn xmmMov(c: anytype, dst: u5, src: u5) !void {
    if (dst == src) return;
    if (dst >= 16 or src >= 16) {
        assert(c.cpu.avx512f and c.cpu.avx512vl);
        return evex.vmovdqa64(c.b, c.a, .v128, dst, src);
    }
    if (c.cpu.avx) return vexRR(c, 1, 1, false, 0x6f, @intCast(dst), 0, @intCast(src));
    try xmmRR(c, 0x66, 0x6f, @intCast(dst), @intCast(src));
}

fn xmmLoad(c: anytype, dst: u5, base: enc.Reg) !void {
    return vecLoadMem(c, dst, base, 0, .v128);
}

fn xmmStore(c: anytype, base: enc.Reg, src: u5) !void {
    return vecStoreMem(c, base, 0, src, .v128);
}

fn ymmMov(c: anytype, dst: u5, src: u5) !void {
    if (dst == src) return;
    if (dst >= 16 or src >= 16) {
        assert(c.cpu.avx512f and c.cpu.avx512vl);
        return evex.vmovdqa64(c.b, c.a, .v256, dst, src);
    }
    try vexRRW(c, 1, 1, false, true, 0x6f, @intCast(dst), 0, @intCast(src));
}

fn vecMov(c: anytype, vl: evex.VL, dst: u5, src: u5) !void {
    if (dst == src) return;
    return switch (vl) {
        .v128 => xmmMov(c, dst, src),
        .v256 => ymmMov(c, dst, src),
        .v512 => blk: {
            assert(c.cpu.avx512f);
            break :blk evex.vmovdqa64(c.b, c.a, .v512, dst, src);
        },
    };
}

fn vecSlotAddr(
    c: anytype,
    v: u32,
    disp: i32,
    width_bytes: u32,
    scratch: enc.Reg,
) !struct { base: enc.Reg, disp: i32 } {
    if (c.stackSlotAddr(v, disp, width_bytes, true)) |sa| return .{ .base = sa.base, .disp = sa.disp };
    return .{ .base = try c.regOr(v, scratch), .disp = disp };
}

fn readVec(c: anytype, vl: evex.VL, v: u32, dst: u5) !void {
    if (c.vecReg(v)) |r| return vecMov(c, vl, dst, r);
    const addr = try vecSlotAddr(c, v, 0, @intCast(vl.bytes()), .rax);
    try vecLoadMem(c, dst, addr.base, addr.disp, vl);
}

fn storeVec(c: anytype, vl: evex.VL, v: u32, src: u5) !void {
    if (c.vecReg(v)) |r| return vecMov(c, vl, r, src);
    const addr = try vecSlotAddr(c, v, 0, @intCast(vl.bytes()), .rax);
    try vecStoreMem(c, addr.base, addr.disp, src, vl);
}

fn operandVec(c: anytype, vl: evex.VL, v: u32, scratch: u4) !u5 {
    if (c.vecReg(v)) |r| return r;
    const addr = try vecSlotAddr(c, v, 0, @intCast(vl.bytes()), .rax);
    try vecLoadMem(c, scratch, addr.base, addr.disp, vl);
    return scratch;
}

fn broadcastMaskVec(c: anytype, vl: evex.VL, dst: u4, mask: u32) !void {
    try enc.movImm32(c.b, c.a, .rax, mask);
    if (vl == .v512) return evex.vpbroadcastdGpr(c.b, c.a, .v512, dst, .rax);
    try xmmFromGpr(c, false, dst, .rax);
    try vpbroadcast(c, 0x58, dst, dst);
}

fn xmmFromGpr(c: anytype, wide: bool, dst: u5, src: enc.Reg) !void {
    if (dst >= 16) {
        assert(c.cpu.avx512f and c.cpu.avx512vl);
        return evex.vmovGprToXmm(c.b, c.a, wide, dst, src);
    }
    const d: u4 = @intCast(dst);
    if (c.cpu.avx) return vexRR(c, 1, 1, wide, 0x6e, d, 0, @intCast(@backingInt(src)));
    try c.b.append(c.a, 0x66);
    try rexXmm(c, wide, d, @backingInt(src));
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x6e, 0xc0 | (@as(u8, d & 7) << 3) | (@backingInt(src) & 7) });
}

fn gprFromXmm(c: anytype, wide: bool, dst: enc.Reg, src: u5) !void {
    if (src >= 16) {
        assert(c.cpu.avx512f and c.cpu.avx512vl);
        return evex.vmovXmmToGpr(c.b, c.a, wide, dst, src);
    }
    const s: u4 = @intCast(src);
    if (c.cpu.avx) return vexRR(c, 1, 1, wide, 0x7e, s, 0, @intCast(@backingInt(dst)));
    try c.b.append(c.a, 0x66);
    try rexXmm(c, wide, s, @backingInt(dst));
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x7e, 0xc0 | (@as(u8, s & 7) << 3) | (@backingInt(dst) & 7) });
}

fn pmovmskb(c: anytype, dst: enc.Reg, src: u4) !void {
    if (c.cpu.avx) return vexRR(c, 1, 1, false, 0xd7, @intCast(@backingInt(dst)), 0, src);
    try c.b.append(c.a, 0x66);
    try rexXmm(c, false, @backingInt(dst), src);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0xd7, 0xc0 | (@as(u8, @backingInt(dst) & 7) << 3) | (src & 7) });
}

fn readXmm(c: anytype, v: u32, dst: u5) !void {
    if (c.vecReg(v)) |r| return xmmMov(c, dst, r);
    const addr = try vecSlotAddr(c, v, 0, 16, .rax);
    try vecLoadMem(c, dst, addr.base, addr.disp, .v128);
}

fn storeXmm(c: anytype, v: u32, src: u5) !void {
    if (c.vecReg(v)) |r| return xmmMov(c, r, src);
    const addr = try vecSlotAddr(c, v, 0, 16, .rax);
    try vecStoreMem(c, addr.base, addr.disp, src, .v128);
}

fn operandXmm(c: anytype, v: u32, scratch: u4) !u5 {
    if (c.vecReg(v)) |r| return r;
    const addr = try vecSlotAddr(c, v, 0, 16, .rax);
    try vecLoadMem(c, scratch, addr.base, addr.disp, .v128);
    return scratch;
}

const BinaryEvex = struct { pp: u2, wide_w: bool, opcode: u8 };

/// Native EVEX encoding for a `twoOp` instruction on `xmm16..31` / `ymm16..31`, or `null` when VEX-only
/// (`vpcmpeq*`/`vpcmpgt*` write k-masks in EVEX) or gated on AVX512BW when unavailable.
fn evexBinary(cpu: anytype, op: ssa.VectorOp) ?BinaryEvex {
    return switch (op) {
        .vand128 => .{ .pp = 1, .wide_w = true, .opcode = 0xdb },
        .vor128 => .{ .pp = 1, .wide_w = true, .opcode = 0xeb },
        .vxor128 => .{ .pp = 1, .wide_w = true, .opcode = 0xef },
        .vadd_u32x4 => .{ .pp = 1, .wide_w = false, .opcode = 0xfe },
        .vadd_u64x2 => .{ .pp = 1, .wide_w = true, .opcode = 0xd4 },
        .vsub_u32x4 => .{ .pp = 1, .wide_w = false, .opcode = 0xfa },
        .vsub_u64x2 => .{ .pp = 1, .wide_w = true, .opcode = 0xfb },
        .vadd_f32x4 => .{ .pp = 0, .wide_w = false, .opcode = 0x58 },
        .vadd_f64x2 => .{ .pp = 1, .wide_w = true, .opcode = 0x58 },
        .vsub_f32x4 => .{ .pp = 0, .wide_w = false, .opcode = 0x5c },
        .vsub_f64x2 => .{ .pp = 1, .wide_w = true, .opcode = 0x5c },
        .vmul_f32x4 => .{ .pp = 0, .wide_w = false, .opcode = 0x59 },
        .vmul_f64x2 => .{ .pp = 1, .wide_w = true, .opcode = 0x59 },
        .vdiv_f32x4 => .{ .pp = 0, .wide_w = false, .opcode = 0x5e },
        .vdiv_f64x2 => .{ .pp = 1, .wide_w = true, .opcode = 0x5e },
        .vlow_u32x4 => .{ .pp = 1, .wide_w = false, .opcode = 0x62 },
        .vlow_u64x2 => .{ .pp = 1, .wide_w = true, .opcode = 0x6c },
        .vhigh_u32x4 => .{ .pp = 1, .wide_w = false, .opcode = 0x6a },
        .vhigh_u64x2 => .{ .pp = 1, .wide_w = true, .opcode = 0x6d },
        .vadd_u8x16,
        .vadd_u16x8,
        .vsub_u8x16,
        .vsub_u16x8,
        .vmul_u16x8,
        .vqadd_u8x16,
        .vqadd_u16x8,
        .vqadd_i8x16,
        .vqadd_i16x8,
        .vqsub_u8x16,
        .vqsub_u16x8,
        .vqsub_i8x16,
        .vqsub_i16x8,
        .vlow_u8x16,
        .vlow_u16x8,
        .vhigh_u8x16,
        .vhigh_u16x8,
        => if (cpu.avx512bw) .{ .pp = 1, .wide_w = false, .opcode = twoOp(op).?.opcode } else null,
        else => null,
    };
}

/// Emits a 3-operand binary vector op across `0..15` (VEX for 128/256), `16..31` (EVEX), and 512-bit ZMM (EVEX).
fn emitVecTwoOp(c: anytype, op: ssa.VectorOp, sse: BinarySse, vl: evex.VL, out: u5, lhs: u5, rhs: u5) !void {
    const wide_vec = vl == .v256;
    const pp: u2 = if (sse.prefix == 0x66) 1 else 0;
    if (vl != .v512 and out < 16 and lhs < 16 and rhs < 16) {
        return vexRRW(c, 1, pp, false, wide_vec, sse.opcode, @intCast(out), @intCast(lhs), @intCast(rhs));
    }
    assert(c.cpu.avx512f);
    if (vl != .v512) assert(c.cpu.avx512vl);
    if (evexBinary(c.cpu, op)) |e| {
        return evex.rr(c.b, c.a, 1, e.pp, e.wide_w, vl, e.opcode, out, lhs, rhs);
    }
    if (vl == .v512) {
        const b = c.b;
        const a = c.a;
        return switch (op) {
            .veq_u8x16 => {
                if (!c.cpu.avx512bw) return error.UnsupportedOp;
                try evex.vpcmpeqb(b, a, .v512, 1, lhs, rhs);
                return evex.vpmovm2b(b, a, .v512, out, 1);
            },
            .veq_u16x8 => {
                if (!c.cpu.avx512bw) return error.UnsupportedOp;
                try evex.vpcmpeqw(b, a, .v512, 1, lhs, rhs);
                return evex.vpmovm2w(b, a, .v512, out, 1);
            },
            .veq_u32x4 => {
                if (!c.cpu.avx512dq) return error.UnsupportedOp;
                try evex.vpcmpeqd(b, a, .v512, 1, lhs, rhs);
                return evex.vpmovm2d(b, a, .v512, out, 1);
            },
            .vgt_i8x16 => {
                if (!c.cpu.avx512bw) return error.UnsupportedOp;
                try evex.vpcmpgtb(b, a, .v512, 1, lhs, rhs);
                return evex.vpmovm2b(b, a, .v512, out, 1);
            },
            .vgt_i16x8 => {
                if (!c.cpu.avx512bw) return error.UnsupportedOp;
                try evex.vpcmpgtw(b, a, .v512, 1, lhs, rhs);
                return evex.vpmovm2w(b, a, .v512, out, 1);
            },
            .vgt_i32x4 => {
                if (!c.cpu.avx512dq) return error.UnsupportedOp;
                try evex.vpcmpgtd(b, a, .v512, 1, lhs, rhs);
                return evex.vpmovm2d(b, a, .v512, out, 1);
            },
            else => error.UnsupportedOp,
        };
    }
    // VEX-only compare (`vpcmpeq*`/`vpcmpgt*`) or BW op without AVX512BW: stage high regs into scratch 0..1.
    const l_lo: u4 = if (lhs >= 16) blk: {
        if (wide_vec) try ymmMov(c, 0, lhs) else try xmmMov(c, 0, lhs);
        break :blk 0;
    } else @intCast(lhs);
    const r_lo: u4 = if (rhs >= 16) blk: {
        const scratch: u4 = if (l_lo == 1) 2 else 1;
        if (wide_vec) try ymmMov(c, scratch, rhs) else try xmmMov(c, scratch, rhs);
        break :blk scratch;
    } else @intCast(rhs);
    const d_lo: u4 = if (out >= 16) 0 else @intCast(out);
    try vexRRW(c, 1, pp, false, wide_vec, sse.opcode, d_lo, l_lo, r_lo);
    if (out >= 16) {
        if (wide_vec) try ymmMov(c, out, 0) else try xmmMov(c, out, 0);
    }
}

/// Emits a 3-operand immediate shift across `0..15` (VEX for 128/256), `16..31` (EVEX), and 512-bit ZMM (EVEX).
fn vecShiftImm(c: anytype, opcode: u8, ext: u3, wide_w: bool, vl: evex.VL, dst: u5, src: u5, imm8: u8) !void {
    const wide_vec = vl == .v256;
    if (vl != .v512 and dst < 16 and src < 16) {
        return vexShiftImmW(c, opcode, ext, wide_vec, @intCast(dst), @intCast(src), imm8);
    }
    assert(c.cpu.avx512f);
    if (vl != .v512) assert(c.cpu.avx512vl);
    const needs_bw = opcode == 0x71 or (opcode == 0x73 and (ext == 3 or ext == 7));
    if (!needs_bw or c.cpu.avx512bw) {
        return evex.shiftImm(c.b, c.a, opcode, ext, wide_w, vl, dst, src, imm8);
    }
    if (vl == .v512) return error.UnsupportedOp;
    const s_lo: u4 = if (src >= 16) blk: {
        if (wide_vec) try ymmMov(c, 0, src) else try xmmMov(c, 0, src);
        break :blk 0;
    } else @intCast(src);
    const d_lo: u4 = if (dst >= 16) 0 else @intCast(dst);
    try vexShiftImmW(c, opcode, ext, wide_vec, d_lo, s_lo, imm8);
    if (dst >= 16) {
        if (wide_vec) try ymmMov(c, dst, 0) else try xmmMov(c, dst, 0);
    }
}

fn vecOr(c: anytype, vl: evex.VL, dst: u5, lhs: u5, rhs: u5) !void {
    if (vl != .v512 and dst < 16 and lhs < 16 and rhs < 16) {
        assert(c.cpu.avx);
        return vexRRW(c, 1, 1, false, vl == .v256, 0xeb, @intCast(dst), @intCast(lhs), @intCast(rhs));
    }
    return evex.vporq(c.b, c.a, vl, dst, lhs, rhs);
}

fn vecAnd(c: anytype, vl: evex.VL, dst: u5, lhs: u5, rhs: u5) !void {
    if (vl != .v512 and dst < 16 and lhs < 16 and rhs < 16) {
        assert(c.cpu.avx);
        return vexRRW(c, 1, 1, false, vl == .v256, 0xdb, @intCast(dst), @intCast(lhs), @intCast(rhs));
    }
    return evex.vpandq(c.b, c.a, vl, dst, lhs, rhs);
}

fn vecMul32(c: anytype, vl: evex.VL, dst: u5, lhs: u5, rhs: u5) !void {
    if (vl != .v512 and dst < 16 and lhs < 16 and rhs < 16) {
        assert(c.cpu.avx);
        return vexRRW(c, 2, 1, false, vl == .v256, 0x40, @intCast(dst), @intCast(lhs), @intCast(rhs));
    }
    return evex.vpmulld(c.b, c.a, vl, dst, lhs, rhs);
}

fn vecAdd32(c: anytype, vl: evex.VL, dst: u5, lhs: u5, rhs: u5) !void {
    if (vl != .v512 and dst < 16 and lhs < 16 and rhs < 16) {
        assert(c.cpu.avx);
        return vexRRW(c, 1, 1, false, vl == .v256, 0xfe, @intCast(dst), @intCast(lhs), @intCast(rhs));
    }
    return evex.vpaddd(c.b, c.a, vl, dst, lhs, rhs);
}

const BinarySse = struct { prefix: ?u8, opcode: u8 };

/// Single-instruction two-operand SSE2 ops (`op dst, src`).
fn twoOp(op: ssa.VectorOp) ?BinarySse {
    return switch (op) {
        .vand128 => .{ .prefix = 0x66, .opcode = 0xdb },
        .vor128 => .{ .prefix = 0x66, .opcode = 0xeb },
        .vxor128 => .{ .prefix = 0x66, .opcode = 0xef },
        .vadd_u8x16 => .{ .prefix = 0x66, .opcode = 0xfc },
        .vadd_u16x8 => .{ .prefix = 0x66, .opcode = 0xfd },
        .vadd_u32x4 => .{ .prefix = 0x66, .opcode = 0xfe },
        .vadd_u64x2 => .{ .prefix = 0x66, .opcode = 0xd4 },
        .vsub_u8x16 => .{ .prefix = 0x66, .opcode = 0xf8 },
        .vsub_u16x8 => .{ .prefix = 0x66, .opcode = 0xf9 },
        .vsub_u32x4 => .{ .prefix = 0x66, .opcode = 0xfa },
        .vsub_u64x2 => .{ .prefix = 0x66, .opcode = 0xfb },
        .vmul_u16x8 => .{ .prefix = 0x66, .opcode = 0xd5 },
        .veq_u8x16 => .{ .prefix = 0x66, .opcode = 0x74 },
        .veq_u16x8 => .{ .prefix = 0x66, .opcode = 0x75 },
        .veq_u32x4 => .{ .prefix = 0x66, .opcode = 0x76 },
        .vgt_i8x16 => .{ .prefix = 0x66, .opcode = 0x64 },
        .vgt_i16x8 => .{ .prefix = 0x66, .opcode = 0x65 },
        .vgt_i32x4 => .{ .prefix = 0x66, .opcode = 0x66 },
        .vqadd_u8x16 => .{ .prefix = 0x66, .opcode = 0xdc },
        .vqadd_u16x8 => .{ .prefix = 0x66, .opcode = 0xdd },
        .vqadd_i8x16 => .{ .prefix = 0x66, .opcode = 0xec },
        .vqadd_i16x8 => .{ .prefix = 0x66, .opcode = 0xed },
        .vqsub_u8x16 => .{ .prefix = 0x66, .opcode = 0xd8 },
        .vqsub_u16x8 => .{ .prefix = 0x66, .opcode = 0xd9 },
        .vqsub_i8x16 => .{ .prefix = 0x66, .opcode = 0xe8 },
        .vqsub_i16x8 => .{ .prefix = 0x66, .opcode = 0xe9 },
        .vadd_f32x4 => .{ .prefix = null, .opcode = 0x58 },
        .vadd_f64x2 => .{ .prefix = 0x66, .opcode = 0x58 },
        .vsub_f32x4 => .{ .prefix = null, .opcode = 0x5c },
        .vsub_f64x2 => .{ .prefix = 0x66, .opcode = 0x5c },
        .vmul_f32x4 => .{ .prefix = null, .opcode = 0x59 },
        .vmul_f64x2 => .{ .prefix = 0x66, .opcode = 0x59 },
        .vdiv_f32x4 => .{ .prefix = null, .opcode = 0x5e },
        .vdiv_f64x2 => .{ .prefix = 0x66, .opcode = 0x5e },
        .vlow_u8x16 => .{ .prefix = 0x66, .opcode = 0x60 },
        .vlow_u16x8 => .{ .prefix = 0x66, .opcode = 0x61 },
        .vlow_u32x4 => .{ .prefix = 0x66, .opcode = 0x62 },
        .vlow_u64x2 => .{ .prefix = 0x66, .opcode = 0x6c },
        .vhigh_u8x16 => .{ .prefix = 0x66, .opcode = 0x68 },
        .vhigh_u16x8 => .{ .prefix = 0x66, .opcode = 0x69 },
        .vhigh_u32x4 => .{ .prefix = 0x66, .opcode = 0x6a },
        .vhigh_u64x2 => .{ .prefix = 0x66, .opcode = 0x6d },
        else => null,
    };
}

/// Emit a two-operand SSE2 op (or 3-operand VEX/EVEX op when AVX is enabled) directly into its destination register.
fn emitTwoOp(c: anytype, op: ssa.VectorOp, sse: BinarySse, args: []const u32) !void {
    if (c.cpu.avx) {
        const lhs = try operandXmm(c, args[0], 0);
        var rhs = try operandXmm(c, args[1], 1);
        // Self-VPXOR / self-VPCMPEQD decode as immediate idioms without reading their operand; stage rhs in xmm1.
        if ((op == .vxor128 or op == .veq_u32x4) and lhs == rhs) {
            const tmp: u5 = if (lhs == 1) 2 else 1;
            try xmmMov(c, tmp, rhs);
            rhs = tmp;
        }
        const out: u5 = c.vecReg(args[2]) orelse 0;
        try emitVecTwoOp(c, op, sse, .v128, out, lhs, rhs);
        if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
        return;
    }
    const lx: ?u4 = if (c.vecReg(args[0])) |r| @intCast(r) else null;
    const ry: ?u4 = if (c.vecReg(args[1])) |r| @intCast(r) else null;
    const rd: ?u4 = if (c.vecReg(args[2])) |r| @intCast(r) else null;
    // Self-PXOR / self-PCMPEQD decode as immediate idioms without reading their operand; stage rhs in xmm1 instead.
    const self_const_idiom = (op == .vxor128 or op == .veq_u32x4) and rd != null and lx == rd and ry == rd;
    if (rd) |out| {
        if (lx == out and !self_const_idiom) {
            const rhs: u4 = @intCast(try operandXmm(c, args[1], 1));
            return xmmRR(c, sse.prefix, sse.opcode, out, rhs);
        }
        const fp_nan_ordered = op == .vadd_f32x4 or op == .vadd_f64x2 or op == .vmul_f32x4 or op == .vmul_f64x2;
        if (ry == out and !op.ordered() and !fp_nan_ordered and !self_const_idiom) {
            const lhs: u4 = @intCast(try operandXmm(c, args[0], 1));
            return xmmRR(c, sse.prefix, sse.opcode, out, lhs);
        }
        if (ry != out) {
            try readXmm(c, args[0], out);
            const rhs: u4 = @intCast(try operandXmm(c, args[1], 1));
            return xmmRR(c, sse.prefix, sse.opcode, out, rhs);
        }
    }
    try readXmm(c, args[0], 0);
    const rhs: u4 = @intCast(try operandXmm(c, args[1], 1));
    try xmmRR(c, sse.prefix, sse.opcode, 0, rhs);
    try storeXmm(c, args[2], 0);
}

fn gpHome(loc: common.Loc) ?enc.Reg {
    return if (loc.tag == .reg and loc.val < FP) @fromBackingInt(@intCast(loc.val)) else null;
}

/// Reduce exactly with SSE2 (or 128-bit VEX when AVX is enabled). Word sums need 34 bits, byte sums need 12.
fn horizontal(c: anytype, op: ssa.VectorOp, src: u32, dst: common.Loc) !void {
    const b = c.b;
    const a = c.a;
    if (op == .vsum_f64x2) {
        // Bring the high double into xmm1 and add it to the low one.
        if (c.cpu.avx) {
            const sr = try operandXmm(c, src, 0);
            if (sr >= 16) {
                try evex.rri(b, a, 1, 1, false, .v128, 0x70, 1, 0, sr, 0xee);
                if (xmmHome(dst)) |d| return evex.rr(b, a, 1, 3, true, .v128, 0x58, d, sr, 1);
                try evex.rr(b, a, 1, 3, true, .v128, 0x58, 0, sr, 1);
                return storeXmmResult(c, dst, 0, false);
            }
            try xmmRRI(c, 0x66, 0x70, 1, @intCast(sr), 0xee);
            if (xmmHome(dst)) |d| return vexRR(c, 1, 3, false, 0x58, d, @intCast(sr), 1);
            try vexRR(c, 1, 3, false, 0x58, 0, @intCast(sr), 1);
            return storeXmmResult(c, dst, 0, false);
        }
        try readXmm(c, src, 0);
        try xmmRRI(c, 0x66, 0x70, 1, 0, 0xee);
        try b.appendSlice(a, "\xf2\x0f\x58\xc1");
        if (xmmHome(dst)) |d| return movaps(c, d, 0);
        return storeXmmResult(c, dst, 0, false);
    }
    if (op == .vpopcnt128 and c.cpu.avx512f and c.cpu.avx512vl and c.cpu.avx512vpopcntdq) {
        const sr = try operandXmm(c, src, 0);
        const dst_reg: enc.Reg = gpHome(dst) orelse .rax;
        try evex.vpopcntq(b, a, .v128, 0, sr);
        if (c.cpu.avx) {
            try vexShiftImm(c, 0x73, 3, 1, 0, 8);
            try vexRR(c, 1, 1, false, 0xd4, 0, 0, 1);
        } else {
            try xmmRRI(c, 0x66, 0x70, 1, 0, 0xee);
            try xmmRR(c, 0x66, 0xd4, 0, 1);
        }
        try gprFromXmm(c, true, dst_reg, 0);
        return c.emitMove(dst, .{ .tag = .reg, .val = @backingInt(dst_reg) });
    }
    try readXmm(c, src, 0);
    const dst_reg: enc.Reg = gpHome(dst) orelse .rax;
    if (op == .max or op == .min) {
        const opcode: u8 = if (op == .max) 0xde else 0xda;
        for ([_]u8{ 8, 4, 2, 1 }) |shift| {
            try xmmMov(c, 1, 0);
            try xmmShiftImm(c, 0x73, 3, 1, shift);
            try xmmRR(c, 0x66, opcode, 0, 1);
        }
        try gprFromXmm(c, false, dst_reg, 0);
        try enc.movzx8(b, a, dst_reg, dst_reg);
        return c.emitMove(dst, .{ .tag = .reg, .val = @backingInt(dst_reg) });
    }
    if (op == .vpopcnt128) {
        // Pair adjacent bit fields until every byte holds a count in 0..8.
        inline for (.{ 1, 2, 4 }, .{ 0x55555555, 0x33333333, 0x0f0f0f0f }) |shift, mask| {
            try broadcastMask(c, 2, mask);
            try xmmMov(c, 1, 0);
            try shiftImm(c, 1, 16, .shr, shift);
            try xmmRR(c, 0x66, 0xdb, 0, 2);
            try xmmRR(c, 0x66, 0xdb, 1, 2);
            try xmmRR(c, 0x66, 0xfc, 0, 1);
        }
    }
    try xmmRR(c, 0x66, 0xef, 1, 1); // pxor xmm1,xmm1
    if (op == .vsum_u32x4) {
        // Zero-extend both pairs before adding. High bits of each lane matter.
        try xmmMov(c, 2, 0);
        try xmmRR(c, 0x66, 0x62, 0, 1);
        try xmmRR(c, 0x66, 0x6a, 2, 1);
        try xmmRR(c, 0x66, 0xd4, 0, 2);
    } else {
        try xmmRR(c, 0x66, 0xf6, 0, 1); // psadbw xmm0,xmm1
    }
    try xmmRRI(c, 0x66, 0x70, 1, 0, 0xee);
    try xmmRR(c, 0x66, 0xd4, 0, 1);
    try gprFromXmm(c, true, dst_reg, 0);
    if (op == .sum) try enc.movzx8(b, a, dst_reg, dst_reg);
    return c.emitMove(dst, .{ .tag = .reg, .val = @backingInt(dst_reg) });
}

const ShiftKind = enum { shl, shr, sar };

fn broadcastMask(c: anytype, dst: u4, mask: u32) !void {
    try enc.movImm32(c.b, c.a, .rax, mask);
    try xmmFromGpr(c, false, dst, .rax);
    try xmmRRI(c, 0x66, 0x70, dst, dst, 0x00);
}

/// Immediate lane shift for 16-, 32- or 64-bit lanes (not arithmetic 64-bit, which SSE2 lacks).
fn shiftImm(c: anytype, dst: u4, width: u8, kind: ShiftKind, by: u8) !void {
    assert(width == 16 or width == 32 or width == 64);
    assert(by > 0);
    assert(by < width);
    assert(!(width == 64 and kind == .sar));
    const op: u8 = switch (width) {
        16 => 0x71,
        32 => 0x72,
        64 => 0x73,
        else => unreachable,
    };
    const ext: u3 = switch (kind) {
        .shl => 6,
        .shr => 2,
        .sar => 4,
    };
    try xmmShiftImm(c, op, ext, dst, by);
}

/// Immediate byte-lane shift in SSE2 using word shifts and masks (or high/low byte word shifts for arithmetic right).
fn shiftBytes(c: anytype, dst: u4, tmp: u4, kind: ShiftKind, by: u8) !void {
    assert(dst != tmp);
    assert(by > 0);
    assert(by < 8);
    switch (kind) {
        .shl, .shr => {
            try shiftImm(c, dst, 16, kind, by);
            const lane: u8 = if (kind == .shl)
                @truncate(@as(u16, 0xff) << @intCast(by))
            else
                @as(u8, 0xff) >> @intCast(by);
            try broadcastMask(c, tmp, @as(u32, lane) * 0x0101_0101);
            try xmmRR(c, 0x66, 0xdb, dst, tmp);
        },
        .sar => {
            if (by == 7) {
                try xmmRR(c, 0x66, 0xef, tmp, tmp);
                try xmmRR(c, 0x66, 0x64, tmp, dst);
                return xmmMov(c, dst, tmp);
            }
            // High byte sits at bits 15..8 for psraw; move low byte there first, then clear the other byte of each.
            try xmmMov(c, tmp, dst);
            try shiftImm(c, dst, 16, .sar, by);
            try shiftImm(c, dst, 16, .shr, 8);
            try shiftImm(c, dst, 16, .shl, 8);
            try shiftImm(c, tmp, 16, .shl, 8);
            try shiftImm(c, tmp, 16, .sar, 8 + by);
            try shiftImm(c, tmp, 16, .shl, 8);
            try shiftImm(c, tmp, 16, .shr, 8);
            try xmmRR(c, 0x66, 0xeb, dst, tmp);
        },
    }
}

/// 3-operand VEX/EVEX immediate shifts and rotates (16/32/64-bit, excluding 64-bit arithmetic right).
fn turnShiftVex(c: anytype, op: ssa.VectorOp, turn: ssa.VectorOp.Turn, out: u5, src: u5) !void {
    assert(turn.width == 16 or turn.width == 32 or turn.width == 64);
    assert(turn.by > 0);
    assert(turn.by < turn.width);
    assert(out != 1);
    const shift_op: u8 = switch (turn.width) {
        16 => 0x71,
        32 => 0x72,
        64 => 0x73,
        else => unreachable,
    };
    const wide_w = turn.width == 64;
    switch (op) {
        .vshli => try vecShiftImm(c, shift_op, 6, wide_w, .v128, out, src, turn.by),
        .vshri => try vecShiftImm(c, shift_op, 2, wide_w, .v128, out, src, turn.by),
        .vsari => {
            assert(turn.width != 64);
            try vecShiftImm(c, shift_op, 4, false, .v128, out, src, turn.by);
        },
        .vroli => {
            // Safe even when `out == src`: `xmm1` holds the left-shifted half while `out` overwrites with the right
            // half.
            try vecShiftImm(c, shift_op, 6, wide_w, .v128, 1, src, turn.by);
            try vecShiftImm(c, shift_op, 2, wide_w, .v128, out, src, turn.width - turn.by);
            try vecOr(c, .v128, out, out, 1);
        },
        else => unreachable,
    }
}

/// Uniform immediate shifts and rotates (`vshli`, `vshri`, `vsari`, `vroli`) directly into `out`.
fn turnShift(c: anytype, op: ssa.VectorOp, aux: u32, out: u4) !void {
    const turn = ssa.VectorOp.turn(aux) orelse return error.UnsupportedOp;
    assert(turn.by > 0);
    assert(turn.by < turn.width);
    assert(out != 1);
    assert(out != 2);
    switch (op) {
        .vshli => if (turn.width == 8)
            try shiftBytes(c, out, 1, .shl, turn.by)
        else
            try shiftImm(c, out, turn.width, .shl, turn.by),
        .vshri => if (turn.width == 8)
            try shiftBytes(c, out, 1, .shr, turn.by)
        else
            try shiftImm(c, out, turn.width, .shr, turn.by),
        .vsari => if (turn.width == 8)
            try shiftBytes(c, out, 1, .sar, turn.by)
        else if (turn.width == 64) {
            if (turn.by == 63) {
                try shiftImm(c, out, 32, .sar, 31);
                return xmmRRI(c, 0x66, 0x70, out, out, 0xf5);
            }
            // Smear each qword's sign bit into xmm1 via psrad + pshufd 0xf5, then OR in its top `by` bits.
            try xmmMov(c, 1, out);
            try shiftImm(c, 1, 32, .sar, 31);
            try xmmRRI(c, 0x66, 0x70, 1, 1, 0xf5);
            try shiftImm(c, out, 64, .shr, turn.by);
            try shiftImm(c, 1, 64, .shl, 64 - turn.by);
            try xmmRR(c, 0x66, 0xeb, out, 1);
        } else try shiftImm(c, out, turn.width, .sar, turn.by),
        .vroli => {
            try xmmMov(c, 1, out);
            if (turn.width == 8) {
                try shiftImm(c, out, 16, .shl, turn.by);
                try shiftImm(c, 1, 16, .shr, 8 - turn.by);
                const keep: u8 = @truncate(@as(u16, 0xff) << @intCast(turn.by));
                try broadcastMask(c, 2, @as(u32, keep) * 0x0101_0101);
                // `~keep` is `0xff >> (8 - by)`, so one mask isolates both halves.
                try xmmRR(c, 0x66, 0xdb, out, 2);
                try xmmRR(c, 0x66, 0xdf, 2, 1);
                try xmmRR(c, 0x66, 0xeb, out, 2);
            } else {
                try shiftImm(c, out, turn.width, .shl, turn.by);
                try shiftImm(c, 1, turn.width, .shr, turn.width - turn.by);
                try xmmRR(c, 0x66, 0xeb, out, 1);
            }
        },
        else => unreachable,
    }
}

/// Per-lane variable shifts modulo the lane width (operates on `xmm0` and `xmm1`, result in `xmm0`).
fn laneShift(c: anytype, op: ssa.VectorOp) !void {
    const width_bytes = op.shifts().?;
    const kind: ShiftKind = switch (op) {
        .vshl_u8x16, .vshl_u16x8, .vshl_u32x4, .vshl_u64x2 => .shl,
        .vshr_u8x16, .vshr_u16x8, .vshr_u32x4, .vshr_u64x2 => .shr,
        .vshr_i8x16, .vshr_i16x8, .vshr_i32x4, .vshr_i64x2 => .sar,
        else => unreachable,
    };
    if (width_bytes == 8) {
        // Two 64-bit lanes: shift in GPRs where `cl` already wraps modulo 64.
        try xmmRRI(c, 0x66, 0x70, 2, 0, 0xee);
        try xmmRRI(c, 0x66, 0x70, 3, 1, 0xee);
        try gprFromXmm(c, true, .rax, 0);
        try gprFromXmm(c, true, .rcx, 1);
        try shiftCl64(c, kind, .rax);
        try gprFromXmm(c, true, .r10, 2);
        try gprFromXmm(c, true, .rcx, 3);
        try shiftCl64(c, kind, .r10);
        try xmmFromGpr(c, true, 0, .rax);
        try xmmFromGpr(c, true, 1, .r10);
        try xmmShiftImm(c, 0x73, 7, 1, 8);
        return xmmRR(c, 0x66, 0xeb, 0, 1);
    }
    if (width_bytes == 1) {
        // Shift count bits 2..0 into bit 7 of each byte; low-byte overflow stops below bit 7 of the high byte.
        try shiftImm(c, 1, 16, .shl, 5);
        for ([_]u8{ 4, 2, 1 }) |by| {
            try xmmMov(c, 3, 0);
            try shiftBytes(c, 3, 2, kind, by);
            try xmmRR(c, 0x66, 0xef, 3, 0); // pxor xmm3, xmm0 (diff)
            // Blend high bytes of each word using bit 15 of xmm1 as the sign mask.
            try xmmMov(c, 2, 1);
            try shiftImm(c, 2, 16, .sar, 15);
            try shiftImm(c, 2, 16, .shr, 8);
            try shiftImm(c, 2, 16, .shl, 8);
            try xmmRR(c, 0x66, 0xdb, 2, 3);
            try xmmRR(c, 0x66, 0xef, 0, 2);
            // Blend low bytes of each word using bit 7 of xmm1 moved to bit 15.
            try xmmMov(c, 2, 1);
            try shiftImm(c, 2, 16, .shl, 8);
            try shiftImm(c, 2, 16, .sar, 15);
            try shiftImm(c, 2, 16, .shr, 8);
            try xmmRR(c, 0x66, 0xdb, 2, 3);
            try xmmRR(c, 0x66, 0xef, 0, 2);
            if (by > 1) try shiftImm(c, 1, 16, .shl, 1);
        }
        return;
    }
    const width_bits: u8 = 8 * width_bytes;
    const stages: u8 = if (width_bytes == 2) 4 else 5;
    try shiftImm(c, 1, width_bits, .shl, width_bits - stages);
    var k: u8 = stages;
    while (k > 0) {
        k -= 1;
        const by = @as(u8, 1) << @intCast(k);
        try xmmMov(c, 2, 1);
        try shiftImm(c, 2, width_bits, .sar, width_bits - 1);
        if (k > 0) try shiftImm(c, 1, width_bits, .shl, 1);
        try xmmMov(c, 3, 0);
        try shiftImm(c, 3, width_bits, kind, by);
        try xmmRR(c, 0x66, 0xef, 3, 0);
        try xmmRR(c, 0x66, 0xdb, 3, 2);
        try xmmRR(c, 0x66, 0xef, 0, 3);
    }
}

fn shiftCl64(c: anytype, kind: ShiftKind, dst: enc.Reg) !void {
    return switch (kind) {
        .shl => enc.shlCl64(c.b, c.a, dst),
        .shr => enc.shrCl64(c.b, c.a, dst),
        .sar => enc.sarCl64(c.b, c.a, dst),
    };
}

/// Pack even or odd lanes of `dst` then `src` into `dst` (clobbers `src`).
fn packEvenOdd(c: anytype, dst: u4, src: u4, width_bytes: u8, odd: bool) !void {
    assert(dst != src);
    assert(width_bytes == 1 or width_bytes == 2 or width_bytes == 4);
    if (width_bytes == 4) {
        return xmmRRI(c, null, 0xc6, dst, src, if (odd) 0xdd else 0x88);
    }
    if (width_bytes == 2) {
        if (!odd) {
            try shiftImm(c, dst, 32, .shl, 16);
            try shiftImm(c, src, 32, .shl, 16);
        }
        try shiftImm(c, dst, 32, .sar, 16);
        try shiftImm(c, src, 32, .sar, 16);
        return xmmRR(c, 0x66, 0x6b, dst, src); // packssdw
    }
    if (!odd) {
        try shiftImm(c, dst, 16, .shl, 8);
        try shiftImm(c, src, 16, .shl, 8);
    }
    try shiftImm(c, dst, 16, .shr, 8);
    try shiftImm(c, src, 16, .shr, 8);
    try xmmRR(c, 0x66, 0x67, dst, src); // packuswb
}

/// 16-byte lookup table in baseline SSE2: `out[i] = idx[i] < 16 ? table[idx[i]] : 0`.
/// Table is in `xmm0`, indices in `xmm1`; result written to `xmm0`.
fn lookupTable(c: anytype) !void {
    const b = c.b;
    const a = c.a;
    // Move table bytes into r10 (0..7) and r11 (8..15) so xmm0 becomes the zeroed accumulator.
    try gprFromXmm(c, true, .r10, 0);
    try xmmShiftImm(c, 0x73, 3, 0, 8);
    try gprFromXmm(c, true, .r11, 0);
    try xmmRR(c, 0x66, 0xef, 0, 0); // pxor xmm0, xmm0
    for (0..16) |k| {
        const lane_reg: enc.Reg = if (k < 8) .r10 else .r11;
        // Splat the low byte of lane_reg into all 16 bytes of xmm3 without ordered unpacks or GPR constants.
        try enc.movReg64(b, a, .rcx, lane_reg);
        try enc.andImm64(b, a, .rcx, 0xff);
        try enc.movReg64(b, a, .rdx, .rcx);
        try enc.shlImm64(b, a, .rdx, 8);
        try enc.orReg64(b, a, .rcx, .rdx);
        try enc.movReg64(b, a, .rdx, .rcx);
        try enc.shlImm64(b, a, .rdx, 16);
        try enc.orReg64(b, a, .rcx, .rdx);
        try xmmFromGpr(c, false, 3, .rcx);
        try xmmRRI(c, 0x66, 0x70, 3, 3, 0);
        if (k % 8 != 7) try enc.shrImm64(b, a, lane_reg, 8);
        if (k == 0) {
            try xmmRR(c, 0x66, 0xef, 2, 2);
        } else {
            try broadcastMask(c, 2, @as(u32, @intCast(k)) * 0x0101_0101);
        }
        try xmmRR(c, 0x66, 0x74, 2, 1); // pcmpeqb xmm2, xmm1
        try xmmRR(c, 0x66, 0xdb, 3, 2); // pand xmm3, xmm2
        try xmmRR(c, 0x66, 0xeb, 0, 3); // por xmm0, xmm3
    }
}

/// Folded addressing mode (`[base + disp]` or `[base + index*scale + disp]`) for vector loads/stores and
/// 256-bit memory-operand VEX/EVEX ALU/FMA/shuffle ops.
pub const VecMemAddr = struct {
    base: u32,
    index: u32 = ssa.NONE,
    scale: enc.Scale = .x1,
    disp: i32 = 0,
};

/// Single-use 256-bit `vload128` folded directly into operand `arg_idx` (`0` = lhs, `1` = rhs) of a consuming op.
pub const VecMemFold = struct {
    arg_idx: u8,
    addr: VecMemAddr,
};

const ResolvedMem = struct {
    base: enc.Reg,
    index: ?enc.Reg = null,
    scale: enc.Scale = .x1,
    disp: i32 = 0,
};

fn resolveVecMem(c: anytype, addr: VecMemAddr, width_bytes: u32) !ResolvedMem {
    if (addr.index == ssa.NONE) {
        if (c.stackSlotAddr(addr.base, addr.disp, width_bytes, true)) |sa| {
            return .{ .base = sa.base, .disp = sa.disp };
        }
        return .{ .base = try c.regOr(addr.base, .r10), .disp = addr.disp };
    }
    const index = try c.regOr(addr.index, .r11);
    assert(index != .rsp);
    if (c.stackSlotAddr(addr.base, addr.disp, 0, false)) |sa| {
        return .{ .base = sa.base, .index = index, .scale = addr.scale, .disp = sa.disp };
    }
    const base = try c.regOr(addr.base, .r10);
    return .{ .base = base, .index = index, .scale = addr.scale, .disp = addr.disp };
}

fn emitVex256Mem(c: anytype, map: u5, pp: u2, wide_w: bool, opcode: u8, r: u4, vvvv: u4, rm: ResolvedMem) !void {
    if (rm.index) |idx| {
        return vexIndexedW(c.b, c.a, map, pp, wide_w, true, opcode, r, vvvv, rm.base, idx, rm.scale, rm.disp);
    }
    return vexMemW(c.b, c.a, map, pp, wide_w, true, opcode, r, vvvv, rm.base, rm.disp);
}

fn emitEvex256Mem(c: anytype, map: u2, pp: u2, wide_w: bool, opcode: u8, r: u5, vvvv: u5, rm: ResolvedMem) !void {
    if (rm.index) |idx| {
        return evex.memIndexed(c.b, c.a, map, pp, wide_w, .v256, opcode, r, vvvv, rm.base, idx, rm.scale, rm.disp, 32);
    }
    return evex.memDisp(c.b, c.a, map, pp, wide_w, .v256, opcode, r, vvvv, rm.base, rm.disp, 32);
}

fn vecLoadMemAddr(c: anytype, dst: u5, rm: ResolvedMem, vl: evex.VL) !void {
    const idx = rm.index orelse return vecLoadMem(c, dst, rm.base, rm.disp, vl);
    if (vl == .v512 or dst >= 16) {
        assert(c.cpu.avx512f);
        if (vl != .v512) assert(c.cpu.avx512vl);
        return evex.vmovdqu64LoadIndexed(c.b, c.a, vl, dst, rm.base, idx, rm.scale, rm.disp);
    }
    assert(c.cpu.avx);
    return vexIndexedW(c.b, c.a, 1, 2, false, vl == .v256, 0x6f, @intCast(dst), 0, rm.base, idx, rm.scale, rm.disp);
}

fn vecStoreMemAddr(c: anytype, rm: ResolvedMem, src: u5, vl: evex.VL) !void {
    const idx = rm.index orelse return vecStoreMem(c, rm.base, rm.disp, src, vl);
    if (vl == .v512 or src >= 16) {
        assert(c.cpu.avx512f);
        if (vl != .v512) assert(c.cpu.avx512vl);
        return evex.vmovdqu64StoreIndexed(c.b, c.a, vl, rm.base, idx, rm.scale, rm.disp, src);
    }
    assert(c.cpu.avx);
    return vexIndexedW(c.b, c.a, 1, 2, false, vl == .v256, 0x7f, @intCast(src), 0, rm.base, idx, rm.scale, rm.disp);
}

fn emitVecTwoOpMem(c: anytype, op: ssa.VectorOp, sse: BinarySse, out: u5, lhs: u5, rm: ResolvedMem) !void {
    const pp: u2 = if (sse.prefix == 0x66) 1 else 0;
    if (out < 16 and lhs < 16) {
        return emitVex256Mem(c, 1, pp, false, sse.opcode, @intCast(out), @intCast(lhs), rm);
    }
    assert(c.cpu.avx512f and c.cpu.avx512vl);
    if (evexBinary(c.cpu, op)) |e| {
        return emitEvex256Mem(c, 1, e.pp, e.wide_w, e.opcode, out, lhs, rm);
    }
    const l_lo: u4 = if (lhs >= 16) blk: {
        try ymmMov(c, 0, lhs);
        break :blk 0;
    } else @intCast(lhs);
    const d_lo: u4 = if (out >= 16) 0 else @intCast(out);
    try emitVex256Mem(c, 1, pp, false, sse.opcode, d_lo, l_lo, rm);
    if (out >= 16) try ymmMov(c, out, 0);
}

/// Whether 256-bit `op` supports folding a single-use `vload128` directly into its ModRM memory operand.
pub fn supportsWideMemFold(cpu: anytype, op: ssa.VectorOp) bool {
    if (!cpu.avx) return false;
    return switch (op) {
        .vcode2 => true,
        .vf32_to_f64_lo => cpu.avx2,
        .vmla_f32x4, .vmla_f64x2 => cpu.avx2 and cpu.fma,
        .vmul_u32x4 => cpu.avx2,
        else => cpu.avx2 and twoOp(op) != null,
    };
}

/// 256-bit AVX2/AVX-512 YMM and 512-bit AVX-512 ZMM vector operations over promoted homes (`4..15`, or `4..31`
/// with AVX-512VL) or 32/64-byte memory slots. Scratch `0..3` are volatile on both SysV and Win64.
/// Explicit 256-bit vendor lowering (`vpair256`/`vcode2`/`vlo128`/`vhi128`) is allowed even when the baseline
/// target lacks AVX2, because callers guard those ops with `#[target_feature(enable = "avx" / "avx2")]`.
pub fn allowsWideWithoutAvx2(vop: ?ssa.VectorOp) bool {
    const op = vop orelse return false;
    return switch (op) {
        .vcode2, .vpair256, .vlo128, .vhi128 => true,
        else => false,
    };
}

fn vectorWide(
    c: anytype,
    op: ssa.VectorOp,
    aux: u32,
    args: []const u32,
    mem_addr: ?VecMemAddr,
    mem_fold: ?VecMemFold,
    dst: common.Loc,
) !void {
    const is_512 = ssa.VectorOp.isWide512(aux);
    const vl: evex.VL = if (is_512) .v512 else .v256;
    if (is_512 or op == .vpair512 or op == .vlo256 or op == .vhi256) {
        if (!c.cpu.avx or !c.cpu.avx512f) return error.UnsupportedOp;
    } else if (!allowsWideWithoutAvx2(op) and (!c.cpu.avx or !c.cpu.avx2)) {
        return error.UnsupportedOp;
    }
    const b = c.b;
    const a = c.a;
    switch (op) {
        .vpair256 => {
            const lo = try operandXmm(c, args[0], 0);
            const hi = try operandXmm(c, args[1], 1);
            const out: u5 = c.vecReg(args[2]) orelse 0;
            try vinserti128(c, out, lo, hi, 1);
            if (c.vecReg(args[2]) == null) try storeVec(c, .v256, args[2], 0);
            return;
        },
        .vlo128 => {
            const dst_reg = c.vecReg(args[1]);
            if (c.vecReg(args[0])) |sr| {
                if (dst_reg) |dr| {
                    // Always clear upper bits and track the promoted-slot write; for high self-moves use
                    // `vextracti32x4 lane 0` (`.op`, never `.move`) so post-check peephole never drops it.
                    if (dr >= 16 or sr >= 16) {
                        if (dr == sr) return evex.vextracti32x4(b, a, dr, sr, 0);
                        return evex.vmovdqa64(b, a, .v128, dr, sr);
                    }
                    return vexRRW(c, 1, 1, false, false, 0x6f, @intCast(dr), 0, @intCast(sr));
                }
                const dst_addr = try vecSlotAddr(c, args[1], 0, 16, .rax);
                return vecStoreMem(c, dst_addr.base, dst_addr.disp, sr, .v128);
            }
            const src_addr = try vecSlotAddr(c, args[0], 0, 16, .rax);
            const out: u5 = dst_reg orelse 0;
            try vecLoadMem(c, out, src_addr.base, src_addr.disp, .v128);
            if (dst_reg == null) try storeXmm(c, args[1], 0);
            return;
        },
        .vhi128 => {
            const dst_reg = c.vecReg(args[1]);
            if (c.vecReg(args[0])) |sr| {
                const out: u5 = dst_reg orelse 0;
                try vextracti128(c, out, sr, 1);
                if (dst_reg == null) try storeXmm(c, args[1], 0);
                return;
            }
            const src_addr = try vecSlotAddr(c, args[0], 16, 16, .rax);
            const out: u5 = dst_reg orelse 0;
            try vecLoadMem(c, out, src_addr.base, src_addr.disp, .v128);
            if (dst_reg == null) try storeXmm(c, args[1], 0);
            return;
        },
        .vpair512 => {
            const lo = try operandVec(c, .v256, args[0], 0);
            const hi = try operandVec(c, .v256, args[1], 1);
            const out: u5 = c.vecReg(args[2]) orelse 0;
            try evex.vinserti64x4(b, a, out, lo, hi, 1);
            if (c.vecReg(args[2]) == null) try storeVec(c, .v512, args[2], 0);
            return;
        },
        .vlo256 => {
            const dst_reg = c.vecReg(args[1]);
            if (c.vecReg(args[0])) |sr| {
                if (dst_reg) |dr| {
                    if (dr == sr) return evex.vextracti64x4(b, a, dr, sr, 0);
                    return ymmMov(c, dr, sr);
                }
                const dst_addr = try vecSlotAddr(c, args[1], 0, 32, .rax);
                return vecStoreMem(c, dst_addr.base, dst_addr.disp, sr, .v256);
            }
            const src_addr = try vecSlotAddr(c, args[0], 0, 32, .rax);
            const out: u5 = dst_reg orelse 0;
            try vecLoadMem(c, out, src_addr.base, src_addr.disp, .v256);
            if (dst_reg == null) try storeVec(c, .v256, args[1], 0);
            return;
        },
        .vhi256 => {
            const dst_reg = c.vecReg(args[1]);
            if (c.vecReg(args[0])) |sr| {
                const out: u5 = dst_reg orelse 0;
                try evex.vextracti64x4(b, a, out, sr, 1);
                if (dst_reg == null) try storeVec(c, .v256, args[1], 0);
                return;
            }
            const src_addr = try vecSlotAddr(c, args[0], 32, 32, .rax);
            const out: u5 = dst_reg orelse 0;
            try vecLoadMem(c, out, src_addr.base, src_addr.disp, .v256);
            if (dst_reg == null) try storeVec(c, .v256, args[1], 0);
            return;
        },
        .vload128, .load, .vstore128 => {
            const width_bytes: u32 = @intCast(vl.bytes());
            const src_reg = c.vecReg(args[0]);
            const dst_reg = c.vecReg(args[1]);
            if (src_reg) |sr| {
                if (dst_reg) |dr| return vecMov(c, vl, dr, sr);
                const rm = try resolveVecMem(c, mem_addr orelse .{ .base = args[1] }, width_bytes);
                return vecStoreMemAddr(c, rm, sr, vl);
            }
            if (dst_reg) |dr| {
                const rm = try resolveVecMem(c, mem_addr orelse .{ .base = args[0] }, width_bytes);
                return vecLoadMemAddr(c, dr, rm, vl);
            }
            const src_rm = try resolveVecMem(
                c,
                if (op != .vstore128) mem_addr orelse .{ .base = args[0] } else .{ .base = args[0] },
                width_bytes,
            );
            try vecLoadMemAddr(c, 0, src_rm, vl);
            const dst_rm = try resolveVecMem(
                c,
                if (op == .vstore128) mem_addr orelse .{ .base = args[1] } else .{ .base = args[1] },
                width_bytes,
            );
            return vecStoreMemAddr(c, dst_rm, 0, vl);
        },
        else => {},
    }
    if (twoOp(op)) |sse| {
        if (mem_fold) |mf| {
            assert(vl == .v256);
            assert(mf.arg_idx == 1 or !op.ordered());
            const lhs = try operandVec(c, .v256, args[1 - mf.arg_idx], 0);
            const rm = try resolveVecMem(c, mf.addr, 32);
            const out: u5 = c.vecReg(args[2]) orelse 0;
            try emitVecTwoOpMem(c, op, sse, out, lhs, rm);
            if (c.vecReg(args[2]) == null) try storeVec(c, .v256, args[2], 0);
            return;
        }
        const lhs = try operandVec(c, vl, args[0], 0);
        var rhs = try operandVec(c, vl, args[1], 1);
        if ((op == .vxor128 or op == .veq_u32x4) and lhs == rhs) {
            const tmp: u5 = if (lhs == 1) 2 else 1;
            try vecMov(c, vl, tmp, rhs);
            rhs = tmp;
        }
        const out: u5 = c.vecReg(args[2]) orelse 0;
        try emitVecTwoOp(c, op, sse, vl, out, lhs, rhs);
        if (c.vecReg(args[2]) == null) try storeVec(c, vl, args[2], 0);
        return;
    }
    switch (op) {
        .vf32_to_f64_lo => {
            const out: u5 = c.vecReg(args[1]) orelse 0;
            if (mem_fold) |mf| {
                assert(vl == .v256);
                assert(mf.arg_idx == 0);
                const rm = try resolveVecMem(c, mf.addr, 16);
                if (out < 16) {
                    try emitVex256Mem(c, 1, 0, false, 0x5a, @intCast(out), 0, rm);
                } else {
                    assert(c.cpu.avx512f and c.cpu.avx512vl);
                    if (rm.index) |idx| {
                        try evex.memIndexed(
                            b,
                            a,
                            1,
                            0,
                            false,
                            .v256,
                            0x5a,
                            out,
                            0,
                            rm.base,
                            idx,
                            rm.scale,
                            rm.disp,
                            16,
                        );
                    } else {
                        try evex.memDisp(b, a, 1, 0, false, .v256, 0x5a, out, 0, rm.base, rm.disp, 16);
                    }
                }
            } else {
                const src_vl: evex.VL = if (vl == .v512) .v256 else .v128;
                const src = try operandVec(c, src_vl, args[0], 0);
                if (vl == .v512 or out >= 16 or src >= 16) {
                    assert(c.cpu.avx512f);
                    if (vl != .v512) assert(c.cpu.avx512vl);
                    try evex.rr(b, a, 1, 0, false, vl, 0x5a, out, 0, src);
                } else {
                    try vexRRW(c, 1, 0, false, true, 0x5a, @intCast(out), 0, @intCast(src));
                }
            }
            if (c.vecReg(args[1]) == null) try storeVec(c, vl, args[1], 0);
            return;
        },
        .vsplat64, .vsplat32, .splat => {
            const out: u5 = c.vecReg(args[1]) orelse 0;
            if (!try emitConstVecSplat(c, vl, op, args[0], out)) {
                const src_gpr: enc.Reg = if (!c.strict)
                    gpHome(c.loc[args[0]]) orelse blk: {
                        try c.read(args[0], .rax);
                        break :blk .rax;
                    }
                else blk: {
                    try c.read(args[0], .rax);
                    break :blk .rax;
                };
                if (vl == .v512) {
                    switch (op) {
                        .vsplat64 => try evex.vpbroadcastqGpr(b, a, .v512, out, src_gpr),
                        .vsplat32 => try evex.vpbroadcastdGpr(b, a, .v512, out, src_gpr),
                        .splat => {
                            if (!c.cpu.avx512bw) return error.UnsupportedOp;
                            try evex.vpbroadcastbGpr(b, a, .v512, out, src_gpr);
                        },
                        else => unreachable,
                    }
                } else {
                    try xmmFromGpr(c, op == .vsplat64, out, src_gpr);
                    const bc_op: u8 = switch (op) {
                        .vsplat64 => 0x59,
                        .vsplat32 => 0x58,
                        .splat => 0x78,
                        else => unreachable,
                    };
                    try vpbroadcast(c, bc_op, out, out);
                }
            }
            if (c.vecReg(args[1]) == null) try storeVec(c, vl, args[1], 0);
            return;
        },
        .vmul_u32x4 => {
            if (mem_fold) |mf| {
                assert(vl == .v256);
                const lhs = try operandVec(c, .v256, args[1 - mf.arg_idx], 0);
                const rm = try resolveVecMem(c, mf.addr, 32);
                const out: u5 = c.vecReg(args[2]) orelse 0;
                if (out < 16 and lhs < 16) {
                    try emitVex256Mem(c, 2, 1, false, 0x40, @intCast(out), @intCast(lhs), rm);
                } else {
                    try emitEvex256Mem(c, 2, 1, false, 0x40, out, lhs, rm);
                }
                if (c.vecReg(args[2]) == null) try storeVec(c, .v256, args[2], 0);
                return;
            }
            const lhs = try operandVec(c, vl, args[0], 0);
            const rhs = try operandVec(c, vl, args[1], 1);
            const out: u5 = c.vecReg(args[2]) orelse 0;
            try vecMul32(c, vl, out, lhs, rhs);
            if (c.vecReg(args[2]) == null) try storeVec(c, vl, args[2], 0);
            return;
        },
        .vmla_u32x4 => {
            const lhs = try operandVec(c, vl, args[0], 0);
            const rhs = try operandVec(c, vl, args[1], 1);
            const acc = try operandVec(c, vl, args[2], 3);
            const out: u5 = c.vecReg(args[2]) orelse 0;
            try vecMul32(c, vl, 2, lhs, rhs);
            try vecAdd32(c, vl, out, acc, 2);
            if (c.vecReg(args[2]) == null) try storeVec(c, vl, args[2], 0);
            return;
        },
        .vmla_f32x4, .vmla_f64x2 => {
            if (vl != .v512 and !c.cpu.fma) return error.UnsupportedOp;
            const wide_w = op == .vmla_f64x2;
            if (mem_fold) |mf| {
                assert(vl == .v256);
                const lhs = try operandVec(c, .v256, args[1 - mf.arg_idx], 0);
                if (c.vecReg(args[2])) |out| {
                    const rm = try resolveVecMem(c, mf.addr, 32);
                    if (out < 16 and lhs < 16) {
                        return emitVex256Mem(c, 2, 1, wide_w, 0xb8, @intCast(out), @intCast(lhs), rm);
                    }
                    return emitEvex256Mem(c, 2, 1, wide_w, 0xb8, out, lhs, rm);
                }
                try readVec(c, .v256, args[2], 3);
                const rm = try resolveVecMem(c, mf.addr, 32);
                if (lhs < 16) {
                    try emitVex256Mem(c, 2, 1, wide_w, 0xb8, 3, @intCast(lhs), rm);
                } else {
                    try emitEvex256Mem(c, 2, 1, wide_w, 0xb8, 3, lhs, rm);
                }
                return storeVec(c, .v256, args[2], 3);
            }
            const lhs = try operandVec(c, vl, args[0], 0);
            const rhs = try operandVec(c, vl, args[1], 1);
            if (c.vecReg(args[2])) |out| {
                if (vl == .v512 or out >= 16 or lhs >= 16 or rhs >= 16) {
                    return if (wide_w)
                        evex.vfmadd231pd(b, a, vl, out, lhs, rhs)
                    else
                        evex.vfmadd231ps(b, a, vl, out, lhs, rhs);
                }
                return vexRRW(c, 2, 1, wide_w, true, 0xb8, @intCast(out), @intCast(lhs), @intCast(rhs));
            }
            try readVec(c, vl, args[2], 3);
            if (vl == .v512 or lhs >= 16 or rhs >= 16) {
                if (wide_w)
                    try evex.vfmadd231pd(b, a, vl, 3, lhs, rhs)
                else
                    try evex.vfmadd231ps(b, a, vl, 3, lhs, rhs);
            } else {
                try vexRRW(c, 2, 1, wide_w, true, 0xb8, 3, @intCast(lhs), @intCast(rhs));
            }
            return storeVec(c, vl, args[2], 3);
        },
        .vcode2 => {
            if (vl != .v256) return error.UnsupportedOp;
            const word_id = args[2];
            if (c.f.insts.items(.op)[word_id] != .const_u64) return error.UnsupportedOp;
            const raw = math.cast(u32, c.f.constValueAt(word_id)) orelse return error.UnsupportedOp;
            const x86 = ssa.Encoded.X86.decode(@bitCast(raw)) orelse return error.UnsupportedOp;
            if (!x86.isWide256() or x86.onto) return error.UnsupportedOp;
            const map: u5 = if (x86.kind == .vex256_66_0f) 1 else 2;
            const wide_w = x86.kind == .vex256_66_0f38_w1;
            const lhs_v = try operandVec(c, .v256, args[0], 0);
            const dst_home = c.vecReg(args[3]);
            const l_lo: u4 = if (lhs_v >= 16) blk: {
                try ymmMov(c, 0, lhs_v);
                break :blk 0;
            } else @intCast(lhs_v);
            const d_lo: u4 = if (dst_home) |dr| (if (dr >= 16) 2 else @intCast(dr)) else 2;
            if (mem_fold) |mf| {
                assert(mf.arg_idx == 1);
                const rm = try resolveVecMem(c, mf.addr, 32);
                try emitVex256Mem(c, map, 1, wide_w, x86.opcode, d_lo, l_lo, rm);
                if (dst_home) |dr| {
                    if (dr >= 16) try ymmMov(c, dr, d_lo);
                } else {
                    try storeVec(c, .v256, args[3], d_lo);
                }
                return;
            }
            const rhs_v = try operandVec(c, .v256, args[1], 1);
            assert(lhs_v != 1);
            assert(rhs_v != 0);
            // VEX encodes ymm0..ymm15; stage ymm0..ymm2 if AVX-512 allocated ymm16..ymm31 or spilled.
            const r_lo: u4 = if (rhs_v >= 16) blk: {
                try ymmMov(c, 1, rhs_v);
                break :blk 1;
            } else @intCast(rhs_v);
            try vexRRW(c, map, 1, wide_w, true, x86.opcode, d_lo, l_lo, r_lo);
            if (dst_home) |dr| {
                if (dr >= 16) try ymmMov(c, dr, d_lo);
            } else {
                try storeVec(c, .v256, args[3], d_lo);
            }
            return;
        },
        .vmul_u64x2 => {
            if (vl == .v512 or (c.cpu.avx512f and c.cpu.avx512dq and c.cpu.avx512vl)) {
                if (!c.cpu.avx512dq) return error.UnsupportedOp;
                const lhs = try operandVec(c, vl, args[0], 0);
                const rhs = try operandVec(c, vl, args[1], 1);
                const out: u5 = c.vecReg(args[2]) orelse 0;
                try evex.vpmullq(b, a, vl, out, lhs, rhs);
                if (c.vecReg(args[2]) == null) try storeVec(c, vl, args[2], 0);
                return;
            }
            try readVec(c, .v256, args[0], 0);
            try readVec(c, .v256, args[1], 1);
            try vexRRW(c, 1, 1, false, true, 0x70, 2, 0, 0);
            try b.append(a, 0xb1);
            try vexRRW(c, 1, 1, false, true, 0xf4, 2, 2, 1);
            try vexRRW(c, 1, 1, false, true, 0x70, 3, 0, 1);
            try b.append(a, 0xb1);
            try vexRRW(c, 1, 1, false, true, 0xf4, 3, 3, 0);
            try vexRRW(c, 1, 1, false, true, 0xd4, 2, 2, 3);
            try vexShiftImmW(c, 0x73, 6, true, 2, 2, 32);
            try vexRRW(c, 1, 1, false, true, 0xf4, 0, 0, 1);
            try vexRRW(c, 1, 1, false, true, 0xd4, 0, 0, 2);
            return storeVec(c, .v256, args[2], 0);
        },
        .vmul_u8x16 => {
            if (vl == .v512) {
                if (!c.cpu.avx512bw) return error.UnsupportedOp;
                try readVec(c, .v512, args[0], 0);
                try readVec(c, .v512, args[1], 1);
                try evex.rr(b, a, 1, 1, false, .v512, 0xd5, 2, 0, 1);
                try evex.shiftImm(b, a, 0x71, 2, false, .v512, 0, 0, 8);
                try evex.shiftImm(b, a, 0x71, 2, false, .v512, 1, 1, 8);
                try evex.rr(b, a, 1, 1, false, .v512, 0xd5, 0, 0, 1);
                try evex.shiftImm(b, a, 0x71, 6, false, .v512, 0, 0, 8);
                try evex.shiftImm(b, a, 0x71, 6, false, .v512, 2, 2, 8);
                try evex.shiftImm(b, a, 0x71, 2, false, .v512, 2, 2, 8);
                try evex.vporq(b, a, .v512, 0, 0, 2);
                return storeVec(c, .v512, args[2], 0);
            }
            try readVec(c, .v256, args[0], 0);
            try readVec(c, .v256, args[1], 1);
            try vexRRW(c, 1, 1, false, true, 0xd5, 2, 0, 1);
            try vexShiftImmW(c, 0x71, 2, true, 0, 0, 8);
            try vexShiftImmW(c, 0x71, 2, true, 1, 1, 8);
            try vexRRW(c, 1, 1, false, true, 0xd5, 0, 0, 1);
            try vexShiftImmW(c, 0x71, 6, true, 0, 0, 8);
            try vexShiftImmW(c, 0x71, 6, true, 2, 2, 8);
            try vexShiftImmW(c, 0x71, 2, true, 2, 2, 8);
            try vexRRW(c, 1, 1, false, true, 0xeb, 0, 0, 2);
            return storeVec(c, .v256, args[2], 0);
        },
        .vpick128 => {
            const yes = try operandVec(c, vl, args[0], 0);
            const no = try operandVec(c, vl, args[1], 1);
            if (vl == .v512 or (c.cpu.avx512f and c.cpu.avx512vl)) {
                if (c.vecReg(args[2])) |out| {
                    return evex.vpternlogq(b, a, vl, out, yes, no, 0xca);
                }
                try readVec(c, vl, args[2], 2);
                try evex.vpternlogq(b, a, vl, 2, yes, no, 0xca);
                return storeVec(c, vl, args[2], 2);
            }
            const mask = try operandVec(c, .v256, args[2], 3);
            const out: u4 = @intCast(c.vecReg(args[2]) orelse 0);
            try vexRRW(c, 1, 1, false, true, 0xdb, 2, @intCast(yes), @intCast(mask));
            try vexRRW(c, 1, 1, false, true, 0xdf, 3, @intCast(mask), @intCast(no));
            try vexRRW(c, 1, 1, false, true, 0xeb, out, 2, 3);
            if (c.vecReg(args[2]) == null) try storeVec(c, .v256, args[2], 0);
            return;
        },
        .vshli, .vshri, .vsari, .vroli => {
            const turn = ssa.VectorOp.turn(aux) orelse return error.UnsupportedOp;
            const out: u5 = c.vecReg(args[1]) orelse 0;
            const src = try operandVec(c, vl, args[0], 0);
            if (turn.width == 8) {
                if (vl == .v512) {
                    if (!c.cpu.avx512bw) return error.UnsupportedOp;
                    switch (op) {
                        .vshli, .vshri => {
                            const ext: u3 = if (op == .vshli) 6 else 2;
                            const lane: u8 = if (op == .vshli)
                                @truncate(@as(u16, 0xff) << @intCast(turn.by))
                            else
                                @as(u8, 0xff) >> @intCast(turn.by);
                            try evex.shiftImm(b, a, 0x71, ext, false, .v512, 1, src, turn.by);
                            try broadcastMaskVec(c, .v512, 2, @as(u32, lane) * 0x0101_0101);
                            try evex.vpandq(b, a, .v512, out, 1, 2);
                        },
                        .vsari => if (turn.by == 7) {
                            try evex.vpxorq(b, a, .v512, 1, 1, 1);
                            try evex.vpcmpgtb(b, a, .v512, 1, 1, src);
                            try evex.vpmovm2b(b, a, .v512, out, 1);
                        } else {
                            try evex.shiftImm(b, a, 0x71, 4, false, .v512, 1, src, turn.by);
                            try evex.shiftImm(b, a, 0x71, 2, false, .v512, 1, 1, 8);
                            try evex.shiftImm(b, a, 0x71, 6, false, .v512, 1, 1, 8);
                            try evex.shiftImm(b, a, 0x71, 6, false, .v512, 2, src, 8);
                            try evex.shiftImm(b, a, 0x71, 4, false, .v512, 2, 2, 8 + turn.by);
                            try evex.shiftImm(b, a, 0x71, 6, false, .v512, 2, 2, 8);
                            try evex.shiftImm(b, a, 0x71, 2, false, .v512, 2, 2, 8);
                            try evex.vporq(b, a, .v512, out, 1, 2);
                        },
                        .vroli => {
                            const keep: u8 = @truncate(@as(u16, 0xff) << @intCast(turn.by));
                            try evex.shiftImm(b, a, 0x71, 6, false, .v512, 1, src, turn.by);
                            try evex.shiftImm(b, a, 0x71, 2, false, .v512, 3, src, 8 - turn.by);
                            try broadcastMaskVec(c, .v512, 2, @as(u32, keep) * 0x0101_0101);
                            try evex.vpandq(b, a, .v512, 1, 1, 2);
                            try evex.vpandnq(b, a, .v512, 2, 2, 3);
                            try evex.vporq(b, a, .v512, out, 1, 2);
                        },
                        else => unreachable,
                    }
                } else {
                    const s_lo: u4 = if (src >= 16) blk: {
                        try ymmMov(c, 0, src);
                        break :blk 0;
                    } else @intCast(src);
                    const d_lo: u4 = if (out >= 16) 0 else @intCast(out);
                    switch (op) {
                        .vshli, .vshri => {
                            const ext: u3 = if (op == .vshli) 6 else 2;
                            const lane: u8 = if (op == .vshli)
                                @truncate(@as(u16, 0xff) << @intCast(turn.by))
                            else
                                @as(u8, 0xff) >> @intCast(turn.by);
                            try vexShiftImmW(c, 0x71, ext, true, 1, s_lo, turn.by);
                            try broadcastMaskVec(c, .v256, 2, @as(u32, lane) * 0x0101_0101);
                            try vexRRW(c, 1, 1, false, true, 0xdb, d_lo, 1, 2);
                        },
                        .vsari => if (turn.by == 7) {
                            try vexRRW(c, 1, 1, false, true, 0xef, 1, 1, 1);
                            try vexRRW(c, 1, 1, false, true, 0x64, d_lo, 1, s_lo);
                        } else {
                            try vexShiftImmW(c, 0x71, 4, true, 1, s_lo, turn.by);
                            try vexShiftImmW(c, 0x71, 2, true, 1, 1, 8);
                            try vexShiftImmW(c, 0x71, 6, true, 1, 1, 8);
                            try vexShiftImmW(c, 0x71, 6, true, 2, s_lo, 8);
                            try vexShiftImmW(c, 0x71, 4, true, 2, 2, 8 + turn.by);
                            try vexShiftImmW(c, 0x71, 6, true, 2, 2, 8);
                            try vexShiftImmW(c, 0x71, 2, true, 2, 2, 8);
                            try vexRRW(c, 1, 1, false, true, 0xeb, d_lo, 1, 2);
                        },
                        .vroli => {
                            const keep: u8 = @truncate(@as(u16, 0xff) << @intCast(turn.by));
                            try vexShiftImmW(c, 0x71, 6, true, 1, s_lo, turn.by);
                            try vexShiftImmW(c, 0x71, 2, true, 3, s_lo, 8 - turn.by);
                            try broadcastMaskVec(c, .v256, 2, @as(u32, keep) * 0x0101_0101);
                            try vexRRW(c, 1, 1, false, true, 0xdb, 1, 1, 2);
                            try vexRRW(c, 1, 1, false, true, 0xdf, 2, 2, 3);
                            try vexRRW(c, 1, 1, false, true, 0xeb, d_lo, 1, 2);
                        },
                        else => unreachable,
                    }
                    if (out >= 16) try ymmMov(c, out, 0);
                }
            } else if (op == .vroli and (turn.width == 32 or turn.width == 64) and
                (vl == .v512 or (c.cpu.avx512f and c.cpu.avx512vl)))
            {
                if (turn.width == 32)
                    try evex.vprold(b, a, vl, out, src, turn.by)
                else
                    try evex.vprolq(b, a, vl, out, src, turn.by);
            } else if (op == .vsari and turn.width == 64) {
                if (vl == .v512 or (c.cpu.avx512f and c.cpu.avx512vl)) {
                    try evex.vpsraq(b, a, vl, out, src, turn.by);
                } else if (turn.by == 63) {
                    try vexShiftImmW(c, 0x72, 4, true, 1, @intCast(src), 31);
                    try vexRRW(c, 1, 1, false, true, 0x70, @intCast(out), 0, 1);
                    try b.append(a, 0xf5);
                } else {
                    try vexShiftImmW(c, 0x72, 4, true, 1, @intCast(src), 31);
                    try vexRRW(c, 1, 1, false, true, 0x70, 1, 0, 1);
                    try b.append(a, 0xf5);
                    try vexShiftImmW(c, 0x73, 2, true, 2, @intCast(src), turn.by);
                    try vexShiftImmW(c, 0x73, 6, true, 1, 1, 64 - turn.by);
                    try vexRRW(c, 1, 1, false, true, 0xeb, @intCast(out), 2, 1);
                }
            } else {
                const shift_op: u8 = switch (turn.width) {
                    16 => 0x71,
                    32 => 0x72,
                    64 => 0x73,
                    else => unreachable,
                };
                const wide_w = turn.width == 64;
                switch (op) {
                    .vshli => try vecShiftImm(c, shift_op, 6, wide_w, vl, out, src, turn.by),
                    .vshri => try vecShiftImm(c, shift_op, 2, wide_w, vl, out, src, turn.by),
                    .vsari => try vecShiftImm(c, shift_op, 4, false, vl, out, src, turn.by),
                    .vroli => {
                        try vecShiftImm(c, shift_op, 6, wide_w, vl, 1, src, turn.by);
                        try vecShiftImm(c, shift_op, 2, wide_w, vl, out, src, turn.width - turn.by);
                        try vecOr(c, vl, out, out, 1);
                    },
                    else => unreachable,
                }
            }
            if (c.vecReg(args[1]) == null) try storeVec(c, vl, args[1], 0);
            return;
        },
        .vshl_u32x4, .vshr_u32x4, .vshr_i32x4, .vshl_u64x2, .vshr_u64x2, .vshr_i64x2 => {
            if (op == .vshr_i64x2 and (!c.cpu.avx512f or (vl == .v256 and !c.cpu.avx512vl))) {
                return error.UnsupportedOp;
            }
            const wide_lane = op == .vshl_u64x2 or op == .vshr_u64x2 or op == .vshr_i64x2;
            const vex_op: u8 = switch (op) {
                .vshl_u32x4, .vshl_u64x2 => 0x47,
                .vshr_u32x4, .vshr_u64x2 => 0x45,
                .vshr_i32x4, .vshr_i64x2 => 0x46,
                else => unreachable,
            };
            const lhs = try operandVec(c, vl, args[0], 0);
            const rhs = try operandVec(c, vl, args[1], 1);
            if (wide_lane) {
                try enc.movImm32(b, a, .rax, 63);
                if (vl == .v512) {
                    try evex.vpbroadcastqGpr(b, a, .v512, 2, .rax);
                } else {
                    try xmmFromGpr(c, true, 2, .rax);
                    try vpbroadcast(c, 0x59, 2, 2);
                }
            } else {
                try broadcastMaskVec(c, vl, 2, 31);
            }
            try vecAnd(c, vl, 1, rhs, 2);
            const out: u5 = c.vecReg(args[2]) orelse 0;
            if (op == .vshr_i64x2 or vl == .v512 or out >= 16 or lhs >= 16) {
                try evex.rr(b, a, 2, 1, wide_lane, vl, vex_op, out, lhs, 1);
            } else {
                try vexRRW(c, 2, 1, wide_lane, true, vex_op, @intCast(out), @intCast(lhs), 1);
            }
            if (c.vecReg(args[2]) == null) try storeVec(c, vl, args[2], 0);
            return;
        },
        .vmask_u8x16 => {
            const dst_reg: enc.Reg = gpHome(dst) orelse .rax;
            if (vl == .v512) {
                if (!c.cpu.avx512bw) return error.UnsupportedOp;
                const sr = try operandVec(c, .v512, args[0], 0);
                try evex.vpmovb2m(b, a, .v512, 1, sr);
                try evex.kmovqGpr(b, a, dst_reg, 1);
            } else {
                const sr = try operandVec(c, .v256, args[0], 0);
                if (sr >= 16) {
                    if (c.cpu.avx512bw and c.cpu.avx512vl) {
                        try evex.vpmovb2m(b, a, .v256, 1, sr);
                        try evex.kmovdGpr(b, a, dst_reg, 1);
                    } else {
                        try ymmMov(c, 0, sr);
                        try vexRRW(c, 1, 1, false, true, 0xd7, @intCast(@backingInt(dst_reg)), 0, 0);
                    }
                } else {
                    try vexRRW(c, 1, 1, false, true, 0xd7, @intCast(@backingInt(dst_reg)), 0, @intCast(sr));
                }
            }
            return c.emitMove(dst, .{ .tag = .reg, .val = @backingInt(dst_reg) });
        },
        .tbl => {
            const tbl = try operandVec(c, vl, args[0], 0);
            const idx = try operandVec(c, vl, args[1], 1);
            const out: u5 = c.vecReg(args[2]) orelse 0;
            try broadcastMaskVec(c, vl, 2, 0x7070_7070);
            if (vl == .v512) {
                if (!c.cpu.avx512bw) return error.UnsupportedOp;
                try evex.rr(b, a, 1, 1, false, .v512, 0xdc, 1, idx, 2);
                try evex.rr(b, a, 2, 1, false, .v512, 0x00, out, tbl, 1);
            } else if (out < 16 and tbl < 16 and idx < 16) {
                try vexRRW(c, 1, 1, false, true, 0xdc, 1, @intCast(idx), 2);
                try vexRRW(c, 2, 1, false, true, 0x00, @intCast(out), @intCast(tbl), 1);
            } else if (c.cpu.avx512bw) {
                assert(c.cpu.avx512f and c.cpu.avx512vl);
                try evex.rr(b, a, 1, 1, false, .v256, 0xdc, 1, idx, 2);
                try evex.rr(b, a, 2, 1, false, .v256, 0x00, out, tbl, 1);
            } else {
                const t_lo: u4 = if (tbl >= 16) blk: {
                    try ymmMov(c, 0, tbl);
                    break :blk 0;
                } else @intCast(tbl);
                const i_lo: u4 = if (idx >= 16) blk: {
                    try ymmMov(c, 1, idx);
                    break :blk 1;
                } else @intCast(idx);
                const d_lo: u4 = if (out >= 16) 0 else @intCast(out);
                try vexRRW(c, 1, 1, false, true, 0xdc, 1, i_lo, 2);
                try vexRRW(c, 2, 1, false, true, 0x00, d_lo, t_lo, 1);
                if (out >= 16) try ymmMov(c, out, 0);
            }
            if (c.vecReg(args[2]) == null) try storeVec(c, vl, args[2], 0);
            return;
        },
        else => return error.UnsupportedOp,
    }
}

/// 128-bit, 256-bit, and 512-bit vector operations over promoted XMM/YMM/ZMM homes (`4..15`, or `4..31`
/// with AVX-512VL) or unaligned memory slots. Scratch `0..3` are volatile on both SysV and Win64.
pub fn vector(
    c: anytype,
    op: ssa.VectorOp,
    aux: u32,
    args: []const u32,
    mem_addr: ?VecMemAddr,
    mem_fold: ?VecMemFold,
    dst: common.Loc,
) !void {
    const a = c.a;
    const b = c.b;
    const count = op.arity();
    if (args.len != count) return error.UnsupportedOp;
    if (ssa.VectorOp.isWideAny(aux) or op == .vpair256 or op == .vlo128 or op == .vhi128 or
        op == .vpair512 or op == .vlo256 or op == .vhi256)
    {
        return vectorWide(c, op, aux, args, mem_addr, mem_fold, dst);
    }
    assert(mem_fold == null);
    if (op == .cas128) {
        // RBX may hold a value of the function, and either address may be in it.
        try c.read(args[0], .r11);
        try c.read(args[1], .r10);
        try enc.movReg64(b, a, .r8, .rbx);
        for ([_]enc.Reg{ .rax, .rdx, .rbx, .rcx }, 0..) |r, i| try enc.loadBase64(b, a, r, .r11, @intCast(8 * i));
        try b.appendSlice(a, "\xf0\x49\x0f\xc7\x0a"); // lock cmpxchg16b [r10]
        try enc.movReg64(b, a, .rbx, .r8);
        try enc.storeBase64(b, a, .rax, .r11, 0);
        return enc.storeBase64(b, a, .rdx, .r11, 8);
    }
    if (op == .vwords) {
        try c.read(args[0], .rax);
        try c.read(args[1], .r10);
        if (c.vecReg(args[2])) |out| {
            try xmmFromGpr(c, true, out, .rax);
            try xmmFromGpr(c, true, 1, .r10);
            if (out >= 16) return evex.rr(b, a, 1, 1, true, .v128, 0x6c, out, out, 1);
            return xmmRR(c, 0x66, 0x6c, @intCast(out), 1);
        }
        const dst_addr = try vecSlotAddr(c, args[2], 0, 16, .r11);
        try enc.storeBase64(b, a, .rax, dst_addr.base, dst_addr.disp);
        return enc.storeBase64(b, a, .r10, dst_addr.base, dst_addr.disp + 8);
    }
    if (op == .vload128 or op == .load or op == .vstore128) {
        const src_reg = c.vecReg(args[0]);
        const dst_reg = c.vecReg(args[1]);
        if (src_reg) |sr| {
            if (dst_reg) |dr| return xmmMov(c, dr, sr);
            const rm = try resolveVecMem(c, mem_addr orelse .{ .base = args[1] }, 16);
            return vecStoreMemAddr(c, rm, sr, .v128);
        }
        if (dst_reg) |dr| {
            const rm = try resolveVecMem(c, mem_addr orelse .{ .base = args[0] }, 16);
            return vecLoadMemAddr(c, dr, rm, .v128);
        }
        const src_rm = try resolveVecMem(
            c,
            if (op != .vstore128) mem_addr orelse .{ .base = args[0] } else .{ .base = args[0] },
            16,
        );
        try vecLoadMemAddr(c, 0, src_rm, .v128);
        const dst_rm = try resolveVecMem(
            c,
            if (op == .vstore128) mem_addr orelse .{ .base = args[1] } else .{ .base = args[1] },
            16,
        );
        return vecStoreMemAddr(c, dst_rm, 0, .v128);
    }
    if (twoOp(op)) |sse| return emitTwoOp(c, op, sse, args);
    const dst_reg: enc.Reg = gpHome(dst) orelse .rax;
    switch (op) {
        .vword0, .vword1 => {
            const high = op == .vword1;
            if (c.vecReg(args[0])) |sr| {
                if (!high) {
                    try gprFromXmm(c, true, dst_reg, sr);
                } else {
                    if (sr >= 16)
                        try evex.rri(b, a, 1, 1, false, .v128, 0x70, 0, 0, sr, 0xee)
                    else
                        try xmmRRI(c, 0x66, 0x70, 0, @intCast(sr), 0xee);
                    try gprFromXmm(c, true, dst_reg, 0);
                }
            } else {
                const addr = try vecSlotAddr(c, args[0], if (high) 8 else 0, 8, .rax);
                try enc.loadBase64(b, a, dst_reg, addr.base, addr.disp);
            }
            return c.emitMove(dst, .{ .tag = .reg, .val = @backingInt(dst_reg) });
        },
        .sum, .vsum_u8x16, .vsum_u32x4, .vsum_f64x2, .vpopcnt128, .max, .min => return horizontal(c, op, args[0], dst),
        .vsum_u64x2 => {
            if (c.vecReg(args[0])) |sr| {
                try gprFromXmm(c, true, dst_reg, sr);
                if (sr >= 16)
                    try evex.rri(b, a, 1, 1, false, .v128, 0x70, 0, 0, sr, 0xee)
                else
                    try xmmRRI(c, 0x66, 0x70, 0, @intCast(sr), 0xee);
                try gprFromXmm(c, true, .r10, 0);
                try enc.addReg64(b, a, dst_reg, .r10);
            } else {
                const addr = try vecSlotAddr(c, args[0], 0, 16, .rax);
                try enc.loadBase64(b, a, .r10, addr.base, addr.disp + 8);
                try enc.loadBase64(b, a, dst_reg, addr.base, addr.disp);
                try enc.addReg64(b, a, dst_reg, .r10);
            }
            return c.emitMove(dst, .{ .tag = .reg, .val = @backingInt(dst_reg) });
        },
        .vmask_u8x16 => {
            const sr = try operandXmm(c, args[0], 0);
            if (sr >= 16) {
                try xmmMov(c, 0, sr);
                try pmovmskb(c, dst_reg, 0);
            } else {
                try pmovmskb(c, dst_reg, @intCast(sr));
            }
            return c.emitMove(dst, .{ .tag = .reg, .val = @backingInt(dst_reg) });
        },
        .shrn => {
            if (c.f.insts.items(.op)[args[1]] != .const_u64) return error.UnsupportedOp;
            const by = c.f.constValueAt(args[1]);
            if (by == 0 or by > 8) return error.UnsupportedOp;
            try readXmm(c, args[0], 0);
            try shiftImm(c, 0, 16, .shr, @intCast(by));
            if (by < 8) {
                try shiftImm(c, 0, 16, .shl, 8);
                try shiftImm(c, 0, 16, .shr, 8);
            }
            try xmmRR(c, 0x66, 0x67, 0, 0); // packuswb xmm0, xmm0
            try gprFromXmm(c, true, dst_reg, 0);
            return c.emitMove(dst, .{ .tag = .reg, .val = @backingInt(dst_reg) });
        },
        .vsplat64, .vsplat32, .splat, .viota64 => {
            const out: u5 = c.vecReg(args[1]) orelse 0;
            if (op == .viota64 or !try emitConstVecSplat(c, .v128, op, args[0], out)) {
                const src_gpr: enc.Reg = if (op != .viota64 and !c.strict)
                    gpHome(c.loc[args[0]]) orelse blk: {
                        try c.read(args[0], .rax);
                        break :blk .rax;
                    }
                else blk: {
                    try c.read(args[0], .rax);
                    break :blk .rax;
                };
                switch (op) {
                    .vsplat64 => {
                        try xmmFromGpr(c, true, out, src_gpr);
                        if (out >= 16)
                            try evex.rr(b, a, 1, 1, true, .v128, 0x6c, out, out, out)
                        else
                            try xmmRR(c, 0x66, 0x6c, @intCast(out), @intCast(out));
                    },
                    .vsplat32 => {
                        try xmmFromGpr(c, false, out, src_gpr);
                        if (out >= 16)
                            try evex.rri(b, a, 1, 1, false, .v128, 0x70, out, 0, out, 0x00)
                        else
                            try xmmRRI(c, 0x66, 0x70, @intCast(out), @intCast(out), 0x00);
                    },
                    .splat => {
                        if (out >= 16 and c.cpu.avx512bw) {
                            try xmmFromGpr(c, false, out, src_gpr);
                            try evex.rr(b, a, 1, 1, false, .v128, 0x60, out, out, out);
                            try evex.rr(b, a, 1, 1, false, .v128, 0x61, out, out, out);
                            try evex.rri(b, a, 1, 1, false, .v128, 0x70, out, 0, out, 0x00);
                        } else {
                            const work: u4 = if (out >= 16) 0 else @intCast(out);
                            try xmmFromGpr(c, false, work, src_gpr);
                            try xmmRR(c, 0x66, 0x60, work, work);
                            try xmmRR(c, 0x66, 0x61, work, work);
                            try xmmRRI(c, 0x66, 0x70, work, work, 0x00);
                            if (out >= 16) try xmmMov(c, out, 0);
                        }
                    },
                    .viota64 => {
                        try xmmFromGpr(c, true, out, .rax);
                        try enc.addImm64(b, a, .rax, 1);
                        try xmmFromGpr(c, true, 1, .rax);
                        if (out >= 16)
                            try evex.rr(b, a, 1, 1, true, .v128, 0x6c, out, out, 1)
                        else
                            try xmmRR(c, 0x66, 0x6c, @intCast(out), 1);
                    },
                    else => unreachable,
                }
            }
            if (c.vecReg(args[1]) == null) try storeXmm(c, args[1], 0);
            return;
        },
        .vshli, .vshri, .vsari, .vroli => {
            const turn = ssa.VectorOp.turn(aux) orelse return error.UnsupportedOp;
            const out: u5 = c.vecReg(args[1]) orelse 0;
            if (c.cpu.avx512f and c.cpu.avx512vl and op == .vroli and (turn.width == 32 or turn.width == 64)) {
                const src = try operandXmm(c, args[0], 0);
                if (turn.width == 32)
                    try evex.vprold(b, a, .v128, out, src, turn.by)
                else
                    try evex.vprolq(b, a, .v128, out, src, turn.by);
            } else if (c.cpu.avx512f and c.cpu.avx512vl and op == .vsari and turn.width == 64) {
                const src = try operandXmm(c, args[0], 0);
                try evex.vpsraq(b, a, .v128, out, src, turn.by);
            } else if (c.cpu.avx and turn.width != 8 and !(op == .vsari and turn.width == 64)) {
                const src = try operandXmm(c, args[0], 0);
                try turnShiftVex(c, op, turn, out, src);
            } else {
                const work: u4 = if (out >= 16) 0 else @intCast(out);
                try readXmm(c, args[0], work);
                try turnShift(c, op, aux, work);
                if (out >= 16) try xmmMov(c, out, work);
            }
            if (c.vecReg(args[1]) == null) try storeXmm(c, args[1], 0);
            return;
        },
        .vf32_to_f64_lo, .vf32_to_f64_hi => {
            const src = try operandXmm(c, args[0], 0);
            const out: u5 = c.vecReg(args[1]) orelse 0;
            const in_reg: u5 = if (op == .vf32_to_f64_hi) blk: {
                if (src >= 16) {
                    assert(c.cpu.avx512f and c.cpu.avx512vl);
                    try evex.rri(b, a, 1, 1, false, .v128, 0x70, 1, 0, src, 0xee);
                } else {
                    try xmmRRI(c, 0x66, 0x70, 1, @intCast(src), 0xee);
                }
                break :blk 1;
            } else src;
            if (out >= 16 or in_reg >= 16) {
                assert(c.cpu.avx512f and c.cpu.avx512vl);
                try evex.rr(b, a, 1, 0, false, .v128, 0x5a, out, 0, in_reg);
            } else if (c.cpu.avx) {
                try vexRR(c, 1, 0, false, 0x5a, @intCast(out), 0, @intCast(in_reg));
            } else {
                try xmmRR(c, null, 0x5a, @intCast(out), @intCast(in_reg));
            }
            if (c.vecReg(args[1]) == null) try storeXmm(c, args[1], 0);
            return;
        },
        .vcnt128 => {
            if (c.cpu.avx512f and c.cpu.avx512vl and c.cpu.avx512bitalg) {
                const sr = try operandXmm(c, args[0], 0);
                const out: u5 = c.vecReg(args[1]) orelse 0;
                try evex.vpopcntb(b, a, .v128, out, sr);
                if (c.vecReg(args[1]) == null) try storeXmm(c, args[1], 0);
                return;
            }
            try readXmm(c, args[0], 0);
            inline for (.{ 1, 2, 4 }, .{ 0x55555555, 0x33333333, 0x0f0f0f0f }) |shift, mask| {
                try broadcastMask(c, 2, mask);
                try xmmMov(c, 1, 0);
                try shiftImm(c, 1, 16, .shr, shift);
                try xmmRR(c, 0x66, 0xdb, 0, 2);
                try xmmRR(c, 0x66, 0xdb, 1, 2);
                try xmmRR(c, 0x66, 0xfc, 0, 1);
            }
        },
        // SSE2 isolates even and odd bytes in independent word lanes.
        .vpaddl_u8x16 => {
            try readXmm(c, args[0], 0);
            try xmmMov(c, 1, 0);
            try shiftImm(c, 0, 16, .shl, 8);
            try shiftImm(c, 0, 16, .shr, 8);
            try shiftImm(c, 1, 16, .shr, 8);
            try xmmRR(c, 0x66, 0xfd, 0, 1);
        },
        .vmul_u32x4 => {
            if (c.cpu.sse4_1) {
                if (c.cpu.avx) {
                    const lhs = try operandXmm(c, args[0], 0);
                    const rhs = try operandXmm(c, args[1], 1);
                    const out: u5 = c.vecReg(args[2]) orelse 0;
                    try vecMul32(c, .v128, out, lhs, rhs);
                    if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
                    return;
                }
                try readXmm(c, args[0], 0);
                const rhs: u4 = @intCast(try operandXmm(c, args[1], 1));
                try xmmRR38(c, 0x40, 0, rhs);
            } else {
                try readXmm(c, args[0], 0);
                try readXmm(c, args[1], 1);
                try emitProductU32x4(c);
            }
        },
        .vmla_u32x4 => {
            if (c.cpu.sse4_1) {
                if (c.cpu.avx) {
                    const lhs = try operandXmm(c, args[0], 0);
                    const rhs = try operandXmm(c, args[1], 1);
                    const acc = try operandXmm(c, args[2], 3);
                    const out: u5 = c.vecReg(args[2]) orelse 0;
                    try vecMul32(c, .v128, 2, lhs, rhs);
                    try vecAdd32(c, .v128, out, acc, 2);
                    if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
                    return;
                }
                try readXmm(c, args[0], 0);
                const rhs: u4 = @intCast(try operandXmm(c, args[1], 1));
                const acc: u4 = @intCast(try operandXmm(c, args[2], 3));
                try xmmRR38(c, 0x40, 0, rhs);
                try xmmRR(c, 0x66, 0xfe, 0, acc);
            } else {
                try readXmm(c, args[0], 0);
                try readXmm(c, args[1], 1);
                try readXmm(c, args[2], 3);
                try emitProductU32x4(c);
                try xmmRR(c, 0x66, 0xfe, 0, 3);
            }
        },
        .vmul_u64x2 => {
            if (c.cpu.avx512f and c.cpu.avx512dq and c.cpu.avx512vl) {
                const lhs = try operandXmm(c, args[0], 0);
                const rhs = try operandXmm(c, args[1], 1);
                const out: u5 = c.vecReg(args[2]) orelse 0;
                try evex.vpmullq(b, a, .v128, out, lhs, rhs);
                if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
                return;
            }
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            // PMULUDQ takes even dwords. Add both cross products
            // shifted left 32; the high-high product vanishes mod 2^64.
            try xmmRRI(c, 0x66, 0x70, 2, 0, 0xb1);
            try xmmRR(c, 0x66, 0xf4, 2, 1);
            try xmmRRI(c, 0x66, 0x70, 3, 1, 0xb1);
            try xmmRR(c, 0x66, 0xf4, 3, 0);
            try xmmRR(c, 0x66, 0xd4, 2, 3);
            try shiftImm(c, 2, 64, .shl, 32);
            try xmmRR(c, 0x66, 0xf4, 0, 1);
            try xmmRR(c, 0x66, 0xd4, 0, 2);
        },
        .vpick128 => {
            if (c.cpu.avx512f and c.cpu.avx512vl) {
                const yes = try operandXmm(c, args[0], 0);
                const no = try operandXmm(c, args[1], 1);
                if (c.vecReg(args[2])) |out| {
                    return evex.vpternlogq(b, a, .v128, out, yes, no, 0xca);
                }
                try readXmm(c, args[2], 2);
                try evex.vpternlogq(b, a, .v128, 2, yes, no, 0xca);
                return storeXmm(c, args[2], 2);
            }
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            try readXmm(c, args[2], 3);
            try xmmRR(c, 0x66, 0xdb, 0, 3);
            try xmmRR(c, 0x66, 0xdf, 3, 1);
            try xmmRR(c, 0x66, 0xeb, 0, 3);
        },
        .vmla_f32x4, .vmla_f64x2 => {
            const wide_w = op == .vmla_f64x2;
            if (!c.cpu.avx) {
                try readXmm(c, args[0], 0);
                try readXmm(c, args[1], 1);
                try readXmm(c, args[2], 3);
                // VFMADD213PD / VFMADD213PS xmm0,xmm1,xmm3. Explicit fused ops require
                // FMA3; splitting the multiply would round twice.
                try b.appendSlice(a, if (wide_w) "\xc4\xe2\xf1\xa8\xc3" else "\xc4\xe2\x71\xa8\xc3");
                return storeXmm(c, args[2], 0);
            }
            const lhs = try operandXmm(c, args[0], 0);
            const rhs = try operandXmm(c, args[1], 1);
            if (c.vecReg(args[2])) |out| {
                if (out >= 16 or lhs >= 16 or rhs >= 16) {
                    return if (wide_w)
                        evex.vfmadd231pd(b, a, .v128, out, lhs, rhs)
                    else
                        evex.vfmadd231ps(b, a, .v128, out, lhs, rhs);
                }
                return vexRRW(c, 2, 1, wide_w, false, 0xb8, @intCast(out), @intCast(lhs), @intCast(rhs));
            }
            try readXmm(c, args[2], 3);
            if (lhs >= 16 or rhs >= 16) {
                if (wide_w)
                    try evex.vfmadd231pd(b, a, .v128, 3, lhs, rhs)
                else
                    try evex.vfmadd231ps(b, a, .v128, 3, lhs, rhs);
            } else {
                try vexRRW(c, 2, 1, wide_w, false, 0xb8, 3, @intCast(lhs), @intCast(rhs));
            }
            return storeXmm(c, args[2], 3);
        },
        .vmul_u8x16 => {
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            // Products of the even and of the odd bytes as words. Only the low half of each counts.
            try xmmMov(c, 2, 0);
            try xmmRR(c, 0x66, 0xd5, 2, 1);
            try shiftImm(c, 0, 16, .shr, 8);
            try shiftImm(c, 1, 16, .shr, 8);
            try xmmRR(c, 0x66, 0xd5, 0, 1);
            try shiftImm(c, 0, 16, .shl, 8);
            try shiftImm(c, 2, 16, .shl, 8);
            try shiftImm(c, 2, 16, .shr, 8);
            try xmmRR(c, 0x66, 0xeb, 0, 2);
        },
        .vwindow => {
            const by = ssa.VectorOp.turn(aux).?.by;
            assert(by >= 1);
            assert(by <= 15);
            if (c.cpu.avx) {
                const lo = try operandXmm(c, args[0], 0);
                const hi = try operandXmm(c, args[1], 1);
                assert(lo != 1);
                assert(hi != 0);
                const out: u5 = c.vecReg(args[2]) orelse 0;
                if (out < 16 and hi < 16 and lo < 16) {
                    try vexRR(c, 3, 1, false, 0x0f, @intCast(out), @intCast(hi), @intCast(lo));
                    try b.append(a, by);
                } else if (c.cpu.avx512bw) {
                    assert(c.cpu.avx512f and c.cpu.avx512vl);
                    try evex.rri(b, a, 3, 1, false, .v128, 0x0f, out, hi, lo, by);
                } else {
                    const lo_4: u4 = if (lo >= 16) blk: {
                        try xmmMov(c, 0, lo);
                        break :blk 0;
                    } else @intCast(lo);
                    const hi_4: u4 = if (hi >= 16) blk: {
                        try xmmMov(c, 1, hi);
                        break :blk 1;
                    } else @intCast(hi);
                    const out_4: u4 = if (out >= 16) 0 else @intCast(out);
                    try vexRR(c, 3, 1, false, 0x0f, out_4, hi_4, lo_4);
                    try b.append(a, by);
                    if (out >= 16) try xmmMov(c, out, 0);
                }
                if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
                return;
            }
            if (c.cpu.ssse3) {
                const lo_home = c.vecReg(args[0]);
                if (c.vecReg(args[2])) |rd| {
                    if (lo_home != rd) {
                        try readXmm(c, args[1], rd);
                        const lo_4: u4 = @intCast(try operandXmm(c, args[0], 1));
                        return palignrSse(c, @intCast(rd), lo_4, by);
                    }
                }
                try readXmm(c, args[1], 0);
                const lo_4: u4 = @intCast(try operandXmm(c, args[0], 1));
                try palignrSse(c, 0, lo_4, by);
                return storeXmm(c, args[2], 0);
            }
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            // The end of the first moves down, the start of the second up: psrldq xmm0; pslldq xmm1; por.
            try xmmShiftImm(c, 0x73, 3, 0, by);
            try xmmShiftImm(c, 0x73, 7, 1, 16 - by);
            try xmmRR(c, 0x66, 0xeb, 0, 1);
        },
        .vshuf_u32x4 => {
            if (c.f.insts.items(.op)[args[1]] != .const_u64) return error.UnsupportedOp;
            const imm8 = math.cast(u8, c.f.constValueAt(args[1])) orelse return error.UnsupportedOp;
            const src = try operandXmm(c, args[0], 0);
            const out: u5 = c.vecReg(args[2]) orelse 0;
            if (out >= 16 or src >= 16) {
                assert(c.cpu.avx512f and c.cpu.avx512vl);
                try evex.rri(b, a, 1, 1, false, .v128, 0x70, out, 0, src, imm8);
            } else {
                try xmmRRI(c, 0x66, 0x70, @intCast(out), @intCast(src), imm8);
            }
            if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
            return;
        },
        .vshl_u32x4, .vshr_u32x4, .vshr_i32x4, .vshl_u64x2, .vshr_u64x2, .vshr_i64x2 => {
            const has_native_shift = if (op == .vshr_i64x2)
                c.cpu.avx512f and c.cpu.avx512vl
            else
                c.cpu.avx and c.cpu.avx2;
            if (has_native_shift) {
                const wide = op == .vshl_u64x2 or op == .vshr_u64x2 or op == .vshr_i64x2;
                const vex_op: u8 = switch (op) {
                    .vshl_u32x4, .vshl_u64x2 => 0x47,
                    .vshr_u32x4, .vshr_u64x2 => 0x45,
                    .vshr_i32x4, .vshr_i64x2 => 0x46,
                    else => unreachable,
                };
                const lhs = try operandXmm(c, args[0], 0);
                const rhs = try operandXmm(c, args[1], 1);
                // AVX2/AVX-512 variable shifts saturate counts >= width; mask modulo width first.
                if (wide) {
                    try enc.movImm32(b, a, .rax, 63);
                    try xmmFromGpr(c, true, 2, .rax);
                    if (c.cpu.avx)
                        try vexRR(c, 1, 1, false, 0x6c, 2, 2, 2)
                    else
                        try evex.rr(b, a, 1, 1, true, .v128, 0x6c, 2, 2, 2);
                } else {
                    try broadcastMask(c, 2, 31);
                }
                if (c.cpu.avx and rhs < 16)
                    try vexRR(c, 1, 1, false, 0xdb, 1, @intCast(rhs), 2)
                else
                    try evex.vpandq(b, a, .v128, 1, rhs, 2);
                const out: u5 = c.vecReg(args[2]) orelse 0;
                if (op == .vshr_i64x2 or out >= 16 or lhs >= 16) {
                    try evex.rr(b, a, 2, 1, wide, .v128, vex_op, out, lhs, 1);
                } else {
                    try vexRR(c, 2, 1, wide, vex_op, @intCast(out), @intCast(lhs), 1);
                }
                if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
                return;
            }
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            try laneShift(c, op);
        },
        .vshl_u8x16,
        .vshl_u16x8,
        .vshr_u8x16,
        .vshr_u16x8,
        .vshr_i8x16,
        .vshr_i16x8,
        => {
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            try laneShift(c, op);
        },
        .veven_u8x16, .veven_u16x8, .veven_u32x4, .vodd_u8x16, .vodd_u16x8, .vodd_u32x4 => {
            const width_bytes: u8 = switch (op) {
                .veven_u8x16, .vodd_u8x16 => 1,
                .veven_u16x8, .vodd_u16x8 => 2,
                .veven_u32x4, .vodd_u32x4 => 4,
                else => unreachable,
            };
            const odd = op == .vodd_u8x16 or op == .vodd_u16x8 or op == .vodd_u32x4;
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            try packEvenOdd(c, 0, 1, width_bytes, odd);
        },
        .vpairs_u8x16, .vpairs_u16x8, .vpairs_u32x4 => {
            const width_bytes: u8 = switch (op) {
                .vpairs_u8x16 => 1,
                .vpairs_u16x8 => 2,
                .vpairs_u32x4 => 4,
                else => unreachable,
            };
            const add_op: u8 = switch (op) {
                .vpairs_u8x16 => 0xfc,
                .vpairs_u16x8 => 0xfd,
                .vpairs_u32x4 => 0xfe,
                else => unreachable,
            };
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            try xmmMov(c, 2, 0);
            try xmmMov(c, 3, 1);
            try packEvenOdd(c, 0, 1, width_bytes, false);
            try packEvenOdd(c, 2, 3, width_bytes, true);
            try xmmRR(c, 0x66, add_op, 0, 2);
        },
        .tbl => {
            if (c.cpu.ssse3) {
                // Saturating +0x70 keeps 0..15 in 0x70..0x7f (bit 7 clear, low nibble preserved) and sets bit 7 for >=16.
                if (c.cpu.avx) {
                    const tbl = try operandXmm(c, args[0], 0);
                    const idx = try operandXmm(c, args[1], 1);
                    const out: u5 = c.vecReg(args[2]) orelse 0;
                    try broadcastMask(c, 2, 0x7070_7070);
                    if (out < 16 and tbl < 16 and idx < 16) {
                        try vexRR(c, 1, 1, false, 0xdc, 1, @intCast(idx), 2); // vpaddusb xmm1, idx, 0x70
                        try vexRR(c, 2, 1, false, 0x00, @intCast(out), @intCast(tbl), 1); // vpshufb out, tbl, xmm1
                    } else if (c.cpu.avx512bw) {
                        try evex.rr(b, a, 1, 1, false, .v128, 0xdc, 1, idx, 2);
                        try evex.rr(b, a, 2, 1, false, .v128, 0x00, out, tbl, 1);
                    } else {
                        const t_lo: u4 = if (tbl >= 16) blk: {
                            try xmmMov(c, 0, tbl);
                            break :blk 0;
                        } else @intCast(tbl);
                        const i_lo: u4 = if (idx >= 16) blk: {
                            try xmmMov(c, 1, idx);
                            break :blk 1;
                        } else @intCast(idx);
                        const d_lo: u4 = if (out >= 16) 0 else @intCast(out);
                        try vexRR(c, 1, 1, false, 0xdc, 1, i_lo, 2);
                        try vexRR(c, 2, 1, false, 0x00, d_lo, t_lo, 1);
                        if (out >= 16) try xmmMov(c, out, 0);
                    }
                    if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
                    return;
                }
                try readXmm(c, args[0], 0);
                try readXmm(c, args[1], 1);
                try broadcastMask(c, 2, 0x7070_7070);
                try xmmRR(c, 0x66, 0xdc, 1, 2); // paddusb xmm1, xmm2
                try xmmRR38(c, 0x00, 0, 1); // pshufb xmm0, xmm1
            } else {
                try readXmm(c, args[0], 0);
                try readXmm(c, args[1], 1);
                try lookupTable(c);
            }
        },
        .vcode1, .vonto1, .vonto2 => {
            const n_src = op.sources().?;
            const word_id = args[n_src];
            if (c.f.insts.items(.op)[word_id] != .const_u64) return error.UnsupportedOp;
            const raw = math.cast(u32, c.f.constValueAt(word_id)) orelse return error.UnsupportedOp;
            const x86 = ssa.Encoded.X86.decode(@bitCast(raw)) orelse return error.UnsupportedOp;
            if (x86.isWide256()) return error.UnsupportedOp;
            const want_sources: u8 = if (x86.kind == .op_0f38_xmm0) 2 else 1;
            if (x86.onto != op.updates() or n_src != want_sources) return error.UnsupportedOp;
            const dst_id = args[n_src + 1];
            // Legacy SSE only encodes xmm0..xmm15; stage xmm0 for implicit k and xmm1/xmm2 for dst/src >= 16 or spills.
            if (x86.kind == .op_0f38_xmm0) try readXmm(c, args[1], 0);
            const s_lo: u4 = if (c.vecReg(args[0])) |sr| blk: {
                if (sr >= 16) {
                    try xmmMov(c, 2, sr);
                    break :blk 2;
                }
                break :blk @intCast(sr);
            } else blk: {
                try readXmm(c, args[0], 2);
                break :blk 2;
            };
            const dst_home = c.vecReg(dst_id);
            const d_lo: u4 = if (dst_home) |dr| blk: {
                if (dr >= 16) {
                    if (x86.onto) try xmmMov(c, 1, dr);
                    break :blk 1;
                }
                break :blk @intCast(dr);
            } else blk: {
                if (x86.onto) try readXmm(c, dst_id, 1);
                break :blk 1;
            };
            try emitEncodedSse(c, x86, d_lo, s_lo);
            if (dst_home) |dr| {
                if (dr >= 16) try xmmMov(c, dr, d_lo);
            } else {
                try storeXmm(c, dst_id, d_lo);
            }
            return;
        },
        else => return error.UnsupportedOp,
    }
    try storeXmm(c, args[count - 1], 0);
}

test "x86 enc_sse 2-byte VEX compaction boundaries" {
    const t = std.testing;
    const a = t.allocator;
    const Mock = struct {
        b: *ArrayListUnmanaged(u8),
        a: Allocator,
        cpu: struct { avx: bool = true, avx2: bool = true } = .{},
    };
    const checkBytes = struct {
        fn expect(buf: *ArrayListUnmanaged(u8), want: []const u8) !void {
            try t.expectEqualSlices(u8, want, buf.items);
            buf.clearRetainingCapacity();
        }
    }.expect;

    var buf: ArrayListUnmanaged(u8) = .empty;
    defer buf.deinit(a);
    const c: Mock = .{ .b = &buf, .a = a };

    // Register-register: low regs, high dst/vvvv (C5), high rm (C4), W=1 (C4), map=2 (C4), YMM L=1 (C5).
    try vexRR(c, 1, 3, false, 0x58, 0, 1, 2);
    try checkBytes(&buf, &.{ 0xc5, 0xf3, 0x58, 0xc2 });
    try vexRR(c, 1, 3, false, 0x59, 9, 10, 3);
    try checkBytes(&buf, &.{ 0xc5, 0x2b, 0x59, 0xcb });
    try vexRR(c, 1, 3, false, 0x58, 0, 1, 8);
    try checkBytes(&buf, &.{ 0xc4, 0xc1, 0x73, 0x58, 0xc0 });
    try vexRR(c, 1, 3, true, 0x2a, 9, 9, 0);
    try checkBytes(&buf, &.{ 0xc4, 0x61, 0xb3, 0x2a, 0xc8 });
    try vexRRW(c, 2, 1, false, true, 0x40, 6, 4, 5);
    try checkBytes(&buf, &.{ 0xc4, 0xe2, 0x5d, 0x40, 0xf5 });
    try vexRRW(c, 1, 1, false, true, 0xfe, 6, 4, 5);
    try checkBytes(&buf, &.{ 0xc5, 0xdd, 0xfe, 0xf5 });

    // Memory displacements & special bases (rbp, r13, rsp, r12) + signed disp8/disp32 boundaries.
    try vexMemDisp(c, 0x6f, true, 9, .rbp, 0);
    try checkBytes(&buf, &.{ 0xc5, 0x7e, 0x6f, 0x4d, 0x00 });
    try vexMemDisp(c, 0x6f, true, 9, .r13, 0);
    try checkBytes(&buf, &.{ 0xc4, 0x41, 0x7e, 0x6f, 0x4d, 0x00 });
    try vexMemDisp(c, 0x6f, false, 2, .rsp, 0);
    try checkBytes(&buf, &.{ 0xc5, 0xfa, 0x6f, 0x14, 0x24 });
    try vexMemDisp(c, 0x6f, false, 2, .r12, 0);
    try checkBytes(&buf, &.{ 0xc4, 0xc1, 0x7a, 0x6f, 0x14, 0x24 });
    try vexMemDisp(c, 0x6f, false, 0, .rdi, 127);
    try checkBytes(&buf, &.{ 0xc5, 0xfa, 0x6f, 0x47, 0x7f });
    try vexMemDisp(c, 0x6f, false, 0, .rdi, 128);
    try checkBytes(&buf, &.{ 0xc5, 0xfa, 0x6f, 0x87, 0x80, 0x00, 0x00, 0x00 });
    try vexMemDisp(c, 0x6f, false, 0, .rdi, -128);
    try checkBytes(&buf, &.{ 0xc5, 0xfa, 0x6f, 0x47, 0x80 });
    try vexMemDisp(c, 0x6f, false, 0, .rdi, -129);
    try checkBytes(&buf, &.{ 0xc5, 0xfa, 0x6f, 0x87, 0x7f, 0xff, 0xff, 0xff });

    // SIB indexed: low base/index (C5), high base (C4), high index r12 (C4).
    try vexIndexed(&buf, a, 1, 3, false, 0x10, 10, 0, .rax, .rcx, .x8, -128);
    try checkBytes(&buf, &.{ 0xc5, 0x7b, 0x10, 0x54, 0xc8, 0x80 });
    try vexIndexed(&buf, a, 1, 3, false, 0x10, 1, 0, .r8, .rcx, .x8, 0);
    try checkBytes(&buf, &.{ 0xc4, 0xc1, 0x7b, 0x10, 0x0c, 0xc8 });
    try vexIndexed(&buf, a, 1, 3, false, 0x10, 1, 0, .rax, .r12, .x8, 0);
    try checkBytes(&buf, &.{ 0xc4, 0xa1, 0x7b, 0x10, 0x0c, 0xe0 });

    // Immediate shifts: XMM/YMM with high dst (C5) vs high src (C4).
    try vexShiftImmW(c, 0x72, 6, false, 10, 2, 5);
    try checkBytes(&buf, &.{ 0xc5, 0xa9, 0x72, 0xf2, 0x05 });
    try vexShiftImmW(c, 0x72, 6, true, 10, 2, 5);
    try checkBytes(&buf, &.{ 0xc5, 0xad, 0x72, 0xf2, 0x05 });
    try vexShiftImmW(c, 0x72, 6, true, 10, 10, 5);
    try checkBytes(&buf, &.{ 0xc4, 0xc1, 0x2d, 0x72, 0xf2, 0x05 });
}

test "x86 enc_sse 256-bit VEX and EVEX memory-operand encodings" {
    const t = std.testing;
    const a = t.allocator;
    const Mock = struct {
        b: *ArrayListUnmanaged(u8),
        a: Allocator,
        cpu: struct {
            avx: bool = true,
            avx2: bool = true,
            fma: bool = true,
            avx512f: bool = true,
            avx512vl: bool = true,
        } = .{},
    };
    const checkBytes = struct {
        fn expect(buf: *ArrayListUnmanaged(u8), want: []const u8) !void {
            try t.expectEqualSlices(u8, want, buf.items);
            buf.clearRetainingCapacity();
        }
    }.expect;

    var buf: ArrayListUnmanaged(u8) = .empty;
    defer buf.deinit(a);
    const c: Mock = .{ .b = &buf, .a = a };

    // 2-byte C5 VEX 256-bit `[base + disp]`: vaddps ymm4, ymm5, [rdi + 32]; vpaddd ymm6, ymm4, [rbp]; vpxor ymm9,
    // ymm10, [rsp + 128].
    try emitVex256Mem(c, 1, 0, false, 0x58, 4, 5, .{ .base = .rdi, .disp = 32 });
    try checkBytes(&buf, &.{ 0xc5, 0xd4, 0x58, 0x67, 0x20 });
    try emitVex256Mem(c, 1, 1, false, 0xfe, 6, 4, .{ .base = .rbp, .disp = 0 });
    try checkBytes(&buf, &.{ 0xc5, 0xdd, 0xfe, 0x75, 0x00 });
    try emitVex256Mem(c, 1, 1, false, 0xef, 9, 10, .{ .base = .rsp, .disp = 128 });
    try checkBytes(&buf, &.{ 0xc5, 0x2d, 0xef, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00 });

    // 3-byte C4 VEX 256-bit `[base + disp]`: r13/r12 bases, FMA3 ps/pd, vpshufb, vpmulld, vpsllvq (W=1).
    try emitVex256Mem(c, 1, 0, false, 0x58, 4, 5, .{ .base = .r13, .disp = 0 });
    try checkBytes(&buf, &.{ 0xc4, 0xc1, 0x54, 0x58, 0x65, 0x00 });
    try emitVex256Mem(c, 1, 0, false, 0x58, 4, 5, .{ .base = .r12, .disp = 32 });
    try checkBytes(&buf, &.{ 0xc4, 0xc1, 0x54, 0x58, 0x64, 0x24, 0x20 });
    try emitVex256Mem(c, 2, 1, false, 0xb8, 6, 4, .{ .base = .rsi, .disp = -128 });
    try checkBytes(&buf, &.{ 0xc4, 0xe2, 0x5d, 0xb8, 0x76, 0x80 });
    try emitVex256Mem(c, 2, 1, true, 0xb8, 11, 12, .{ .base = .r13, .disp = 256 });
    try checkBytes(&buf, &.{ 0xc4, 0x42, 0x9d, 0xb8, 0x9d, 0x00, 0x01, 0x00, 0x00 });
    try emitVex256Mem(c, 2, 1, false, 0x00, 4, 5, .{ .base = .r8, .disp = 64 });
    try checkBytes(&buf, &.{ 0xc4, 0xc2, 0x55, 0x00, 0x60, 0x40 });
    try emitVex256Mem(c, 2, 1, true, 0x47, 4, 5, .{ .base = .rcx, .disp = 0 });
    try checkBytes(&buf, &.{ 0xc4, 0xe2, 0xd5, 0x47, 0x21 });

    // SIB indexed 256-bit VEX: C5 low base+index, C4 high base, C4 high index r12, rbp/r13 base with disp==0.
    try emitVex256Mem(c, 1, 0, false, 0x58, 4, 5, .{ .base = .rdi, .index = .rcx, .scale = .x4, .disp = 32 });
    try checkBytes(&buf, &.{ 0xc5, 0xd4, 0x58, 0x64, 0x8f, 0x20 });
    try emitVex256Mem(c, 2, 1, false, 0xb8, 6, 4, .{ .base = .r8, .index = .r12, .scale = .x8, .disp = 0 });
    try checkBytes(&buf, &.{ 0xc4, 0x82, 0x5d, 0xb8, 0x34, 0xe0 });
    try emitVex256Mem(c, 1, 1, false, 0xfe, 4, 5, .{ .base = .r13, .index = .rax, .scale = .x4, .disp = 0 });
    try checkBytes(&buf, &.{ 0xc4, 0xc1, 0x55, 0xfe, 0x64, 0x85, 0x00 });
    try emitVex256Mem(c, 1, 1, false, 0xfe, 4, 5, .{ .base = .rsp, .index = .rdx, .scale = .x2, .disp = -129 });
    try checkBytes(&buf, &.{ 0xc5, 0xd5, 0xfe, 0xa4, 0x54, 0x7f, 0xff, 0xff, 0xff });

    // EVEX 256-bit high-register (`ymm16..31`) memory ops with compressed disp8*32 and non-multiple disp32.
    try emitEvex256Mem(c, 1, 0, false, 0x58, 20, 21, .{ .base = .rdi, .disp = 32 });
    try checkBytes(&buf, &.{ 0x62, 0xe1, 0x54, 0x20, 0x58, 0x67, 0x01 });
    try emitEvex256Mem(c, 1, 0, false, 0x58, 20, 21, .{ .base = .rdi, .disp = 16 });
    try checkBytes(&buf, &.{ 0x62, 0xe1, 0x54, 0x20, 0x58, 0xa7, 0x10, 0x00, 0x00, 0x00 });
    try emitEvex256Mem(c, 2, 1, true, 0xb8, 22, 23, .{ .base = .r13, .index = .r12, .scale = .x8, .disp = -32 });
    try checkBytes(&buf, &.{ 0x62, 0x82, 0xc5, 0x20, 0xb8, 0x74, 0xe5, 0xff });
}
