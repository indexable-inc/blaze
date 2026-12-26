//! Scalar floats live in GPRs between instructions. Both ABIs allow
//! clobbering xmm0 and xmm1 without saving them.
const std = @import("std");
const assert = std.debug.assert;
const enc = @import("enc.zig");
const ssa = @import("../../ir/ssa/mod.zig");

const from_rax = "\x66\x48\x0f\x6e\xc0";
const from_r10 = "\x66\x49\x0f\x6e\xca";
const to_rax = "\x66\x48\x0f\x7e\xc0";
const cvtsi2sd = "\xf2\x48\x0f\x2a\xc0";
const cvttsd2si = "\xf2\x48\x0f\x2c\xc0";
const ucomisd = "\x66\x0f\x2e\xc1";

const skip = enc.forward;
const bind = enc.bind;

fn toInteger(c: anytype, unsigned: bool) !void {
    const b = c.b;
    const a = c.a;
    // Match FCVTZS/FCVTZU on NaN and on out-of-range inputs.
    if (unsigned) {
        // MAXSD picks its second operand for unordered inputs.
        try b.appendSlice(a, "\x66\x0f\xef\xc9\xf2\x0f\x5f\xc1");
    }
    try enc.movImm64(b, a, .r10, @bitCast(@as(f64, 0x1p63)));
    try b.appendSlice(a, from_r10 ++ ucomisd);
    if (!unsigned) {
        // CVTTSD2SI already returns INT_MIN for negative overflow.
        try b.appendSlice(a, cvttsd2si);
        try enc.movImm64(b, a, .r10, 0x7fffffffffffffff);
        try b.appendSlice(a, "\x49\x0f\x43\xc2"); // cmovae rax,r10
        try enc.movImm32(b, a, .r10, 0);
        return b.appendSlice(a, "\x49\x0f\x4a\xc2"); // cmovp rax,r10
    }
    const high = try skip(c, .ae);
    try b.appendSlice(a, cvttsd2si);
    // Conversion preserves flags.
    const done = try skip(c, .b);
    bind(c, high);
    // Subtraction is exact in [2^63,2^64). On overflow, conversion
    // yields INT_MIN, so setting the high bit again gives carry.
    try b.appendSlice(a, "\xf2\x0f\x5c\xc1" ++ cvttsd2si ++ "\x48\x0f\xba\xe8\x3f");
    const valid = try skip(c, .ae);
    try enc.movImm64(b, a, .rax, 0xffffffffffffffff);
    bind(c, valid);
    bind(c, done);
}

pub fn arithmetic(c: anytype, row: @import("../mfunc.zig").Inst) !void {
    const b = c.b;
    const a = c.a;
    const single = row.fp.bank == .s;
    try c.read(row.lhs.id(), .rax);
    if (row.fp.op == .neg) {
        try enc.movImmAuto(b, a, .r10, if (single) 1 << 31 else 1 << 63);
        return enc.xorReg64(b, a, .rax, .r10);
    }
    try b.appendSlice(a, from_rax);
    const opcode: u8 = switch (row.fp.op) {
        .add => 0x58,
        .sub => 0x5c,
        .mul => 0x59,
        .div => 0x5e,
        .sqrt => 0x51,
        .neg => unreachable,
    };
    if (row.rhs != .zero) {
        try c.read(row.rhs.id(), .r10);
        try b.appendSlice(a, from_r10);
    }
    try b.appendSlice(a, &.{ if (single) 0xf3 else 0xf2, 0x0f, opcode, if (row.rhs == .zero) 0xc0 else 0xc1 });
    try b.appendSlice(a, to_rax);
}

pub fn emit(c: anytype, x: ssa.Inst) !void {
    const b = c.b;
    const a = c.a;
    const single = x.ty == .f32;
    const to_bits = if (single) "\x66\x0f\x7e\xc0" else to_rax;
    const cvtsi = if (single) "\xf3\x48\x0f\x2a\xc0" else cvtsi2sd;
    if (try compare(c, x)) |cc| {
        // Unordered sets both ZF and PF.
        if (cc == .e)
            try b.appendSlice(a, "\x0f\x94\xc0\x0f\x9b\xc4\x20\xe0")
        else if (cc == .ne)
            try b.appendSlice(a, "\x0f\x95\xc0\x0f\x9a\xc4\x08\xe0")
        else
            try b.appendSlice(a, &.{ 0x0f, 0x90 | @as(u8, @backingInt(cc)), 0xc0 });
        return b.appendSlice(a, "\x0f\xb6\xc0");
    }
    try c.read(x.lhs, .rax);
    switch (x.op) {
        .reinterpret => {
            if (single or c.f.insts.items(.ty)[x.lhs] == .f32) try enc.movReg32(b, a, .rax, .rax);
            return;
        },
        .float_resize => {
            // Halves need F16C, which the baseline lacks: the caller uses library routines.
            if (!x.ty.isFloat() or !c.f.insts.items(.ty)[x.lhs].isFloat()) return error.UnsupportedOp;
            try b.appendSlice(a, from_rax);
            try b.appendSlice(a, if (single) "\xf2\x0f\x5a\xc0" else "\xf3\x0f\x5a\xc0");
            return b.appendSlice(a, to_bits);
        },
        .i64_to_f64 => {
            try b.appendSlice(a, cvtsi);
            return b.appendSlice(a, to_bits);
        },
        .u64_to_f64 => {
            try enc.testReg64(b, a, .rax, .rax);
            const low = try skip(c, .ns);
            // Round the half to odd to preserve the sticky bit. Doubling
            // after the signed conversion then gives one rounding overall.
            try enc.movReg64(b, a, .r10, .rax);
            try enc.andImm64(b, a, .r10, 1);
            try enc.shrImm64(b, a, .rax, 1);
            try enc.orReg64(b, a, .rax, .r10);
            try b.appendSlice(a, cvtsi);
            try b.appendSlice(a, if (single) "\xf3\x0f\x58\xc0" else "\xf2\x0f\x58\xc0");
            try enc.jmpRel8(b, a, cvtsi2sd.len);
            bind(c, low);
            try b.appendSlice(a, cvtsi);
            return b.appendSlice(a, to_bits);
        },
        else => {},
    }
    try b.appendSlice(a, from_rax);
    switch (x.op) {
        .f64_to_u64, .f64_to_i64 => return toInteger(c, x.op == .f64_to_u64),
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
    try c.read(x.lhs, .rax);
    try c.read(x.rhs, .r10);
    try c.b.appendSlice(c.a, from_rax ++ from_r10);
    if (c.f.insts.items(.ty)[x.lhs] != .f32) try c.b.append(c.a, 0x66);
    try c.b.appendSlice(c.a, "\x0f\x2e\xc8");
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

/// 3-byte 128-bit VEX register-register encoding (`dst = src1 op src2`, L=0).
fn vexRR(c: anytype, map: u5, pp: u2, wide: bool, opcode: u8, dst: u4, src1: u4, src2: u4) !void {
    assert(map == 1 or map == 2);
    const b1: u8 = ((~(@as(u8, dst) >> 3) & 1) << 7) | 0x40 | ((~(@as(u8, src2) >> 3) & 1) << 5) | map;
    const b2: u8 = (@as(u8, @intFromBool(wide)) << 7) | ((~@as(u8, src1) & 0xf) << 3) | pp;
    try c.b.appendSlice(c.a, &.{ 0xc4, b1, b2, opcode, 0xc0 | (@as(u8, dst & 7) << 3) | (src2 & 7) });
}

/// 3-byte 128-bit VEX immediate shift (`dst = shift(src, imm8)`, L=0, 66.0F).
fn vexShiftImm(c: anytype, opcode: u8, ext: u3, dst: u4, src: u4, imm8: u8) !void {
    const b1: u8 = 0xc0 | ((~(@as(u8, src) >> 3) & 1) << 5) | 1;
    const b2: u8 = ((~@as(u8, dst) & 0xf) << 3) | 1;
    try c.b.appendSlice(c.a, &.{ 0xc4, b1, b2, opcode, 0xc0 | (@as(u8, ext) << 3) | (src & 7), imm8 });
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

fn xmmMov(c: anytype, dst: u4, src: u4) !void {
    if (dst == src) return;
    if (c.cpu.avx) return vexRR(c, 1, 1, false, 0x6f, dst, 0, src);
    try xmmRR(c, 0x66, 0x6f, dst, src);
}

fn xmmLoad(c: anytype, dst: u4, base: enc.Reg) !void {
    assert(base == .rax or base == .r10);
    if (c.cpu.avx) {
        const b1: u8 = ((~(@as(u8, dst) >> 3) & 1) << 7) | 0x40 | ((~(@as(u8, @backingInt(base)) >> 3) & 1) << 5) | 1;
        return c.b.appendSlice(c.a, &.{ 0xc4, b1, 0x7a, 0x6f, (@as(u8, dst & 7) << 3) | (@backingInt(base) & 7) });
    }
    try c.b.append(c.a, 0xf3);
    try rexXmm(c, false, dst, @backingInt(base));
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x6f, (@as(u8, dst & 7) << 3) | (@backingInt(base) & 7) });
}

fn xmmStore(c: anytype, base: enc.Reg, src: u4) !void {
    assert(base == .rax or base == .r10);
    if (c.cpu.avx) {
        const b1: u8 = ((~(@as(u8, src) >> 3) & 1) << 7) | 0x40 | ((~(@as(u8, @backingInt(base)) >> 3) & 1) << 5) | 1;
        return c.b.appendSlice(c.a, &.{ 0xc4, b1, 0x7a, 0x7f, (@as(u8, src & 7) << 3) | (@backingInt(base) & 7) });
    }
    try c.b.append(c.a, 0xf3);
    try rexXmm(c, false, src, @backingInt(base));
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x7f, (@as(u8, src & 7) << 3) | (@backingInt(base) & 7) });
}

fn xmmFromGpr(c: anytype, wide: bool, dst: u4, src: enc.Reg) !void {
    if (c.cpu.avx) return vexRR(c, 1, 1, wide, 0x6e, dst, 0, @intCast(@backingInt(src)));
    try c.b.append(c.a, 0x66);
    try rexXmm(c, wide, dst, @backingInt(src));
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x6e, 0xc0 | (@as(u8, dst & 7) << 3) | (@backingInt(src) & 7) });
}

fn gprFromXmm(c: anytype, wide: bool, dst: enc.Reg, src: u4) !void {
    if (c.cpu.avx) return vexRR(c, 1, 1, wide, 0x7e, src, 0, @intCast(@backingInt(dst)));
    try c.b.append(c.a, 0x66);
    try rexXmm(c, wide, src, @backingInt(dst));
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x7e, 0xc0 | (@as(u8, src & 7) << 3) | (@backingInt(dst) & 7) });
}

fn pmovmskb(c: anytype, dst: enc.Reg, src: u4) !void {
    if (c.cpu.avx) return vexRR(c, 1, 1, false, 0xd7, @intCast(@backingInt(dst)), 0, src);
    try c.b.append(c.a, 0x66);
    try rexXmm(c, false, @backingInt(dst), src);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0xd7, 0xc0 | (@as(u8, @backingInt(dst) & 7) << 3) | (src & 7) });
}

fn readXmm(c: anytype, v: u32, dst: u4) !void {
    if (c.vecReg(v)) |r| return xmmMov(c, dst, r);
    try c.read(v, .rax);
    try xmmLoad(c, dst, .rax);
}

fn storeXmm(c: anytype, v: u32, src: u4) !void {
    if (c.vecReg(v)) |r| return xmmMov(c, r, src);
    try c.read(v, .rax);
    try xmmStore(c, .rax, src);
}

fn operandXmm(c: anytype, v: u32, scratch: u4) !u4 {
    if (c.vecReg(v)) |r| return r;
    try c.read(v, .rax);
    try xmmLoad(c, scratch, .rax);
    return scratch;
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

/// Emit a two-operand SSE2 op (or 3-operand VEX op when AVX is enabled) directly into its destination register.
fn emitTwoOp(c: anytype, op: ssa.VectorOp, sse: BinarySse, args: []const u32) !void {
    if (c.cpu.avx) {
        const pp: u2 = if (sse.prefix == 0x66) 1 else 0;
        const lhs = try operandXmm(c, args[0], 0);
        var rhs = try operandXmm(c, args[1], 1);
        // Self-VPXOR decodes as a zero immediate without reading its operand; stage rhs in xmm1.
        if (op == .vxor128 and lhs == rhs) {
            const tmp: u4 = if (lhs == 1) 2 else 1;
            try xmmMov(c, tmp, rhs);
            rhs = tmp;
        }
        const out: u4 = c.vecReg(args[2]) orelse 0;
        try vexRR(c, 1, pp, false, sse.opcode, out, lhs, rhs);
        if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
        return;
    }
    const lx = c.vecReg(args[0]);
    const ry = c.vecReg(args[1]);
    const rd = c.vecReg(args[2]);
    // Self-PXOR decodes as a zero immediate without reading its operand; stage rhs in xmm1 instead.
    const self_xor = op == .vxor128 and rd != null and lx == rd and ry == rd;
    if (rd) |out| {
        if (lx == out and !self_xor) {
            const rhs = try operandXmm(c, args[1], 1);
            return xmmRR(c, sse.prefix, sse.opcode, out, rhs);
        }
        if (ry == out and !op.ordered() and !self_xor) {
            const lhs = try operandXmm(c, args[0], 1);
            return xmmRR(c, sse.prefix, sse.opcode, out, lhs);
        }
        if (ry != out) {
            try readXmm(c, args[0], out);
            const rhs = try operandXmm(c, args[1], 1);
            return xmmRR(c, sse.prefix, sse.opcode, out, rhs);
        }
    }
    try readXmm(c, args[0], 0);
    const rhs = try operandXmm(c, args[1], 1);
    try xmmRR(c, sse.prefix, sse.opcode, 0, rhs);
    try storeXmm(c, args[2], 0);
}

/// Reduce exactly with SSE2 (or 128-bit VEX when AVX is enabled). Word sums need 34 bits, byte sums need 12.
fn horizontal(c: anytype, op: ssa.VectorOp, src: u32) !void {
    const b = c.b;
    const a = c.a;
    try readXmm(c, src, 0);
    if (op == .vsum_f64x2) {
        // Bring the high double into xmm1 and add it to the low one.
        try xmmRRI(c, 0x66, 0x70, 1, 0, 0xee);
        if (c.cpu.avx) {
            try vexRR(c, 1, 3, false, 0x58, 0, 0, 1);
        } else {
            try b.appendSlice(a, "\xf2\x0f\x58\xc1");
        }
        return gprFromXmm(c, true, .rax, 0);
    }
    if (op == .max or op == .min) {
        const opcode: u8 = if (op == .max) 0xde else 0xda;
        for ([_]u8{ 8, 4, 2, 1 }) |shift| {
            try xmmMov(c, 1, 0);
            try xmmShiftImm(c, 0x73, 3, 1, shift);
            try xmmRR(c, 0x66, opcode, 0, 1);
        }
        try gprFromXmm(c, false, .rax, 0);
        return b.appendSlice(a, "\x0f\xb6\xc0"); // movzx eax,al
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
    try gprFromXmm(c, true, .rax, 0);
    if (op == .sum) try b.appendSlice(a, "\x0f\xb6\xc0"); // movzx eax,al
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

/// 3-operand VEX immediate shifts and rotates (16/32/64-bit, excluding 64-bit arithmetic right).
fn turnShiftVex(c: anytype, op: ssa.VectorOp, turn: ssa.VectorOp.Turn, out: u4, src: u4) !void {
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
    switch (op) {
        .vshli => try vexShiftImm(c, shift_op, 6, out, src, turn.by),
        .vshri => try vexShiftImm(c, shift_op, 2, out, src, turn.by),
        .vsari => {
            assert(turn.width != 64);
            try vexShiftImm(c, shift_op, 4, out, src, turn.by);
        },
        .vroli => {
            // Safe even when `out == src`: `xmm1` holds the left-shifted half while `out` overwrites with the right
            // half.
            try vexShiftImm(c, shift_op, 6, 1, src, turn.by);
            try vexShiftImm(c, shift_op, 2, out, src, turn.width - turn.by);
            try vexRR(c, 1, 1, false, 0xeb, out, out, 1);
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

/// 128-bit vector operations over promoted XMM homes (`xmm4..xmm15`) or unaligned memory slots.
/// Scratch `xmm0..xmm3` are volatile on both SysV and Win64.
pub fn vector(c: anytype, op: ssa.VectorOp, aux: u32, args: []const u32) !void {
    const a = c.a;
    const b = c.b;
    const count = op.arity();
    if (args.len != count) return error.UnsupportedOp;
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
            return xmmRR(c, 0x66, 0x6c, out, 1);
        }
        try c.read(args[2], .r11);
        try enc.storeBase64(b, a, .rax, .r11, 0);
        return enc.storeBase64(b, a, .r10, .r11, 8);
    }
    if (op == .vload128 or op == .load or op == .vstore128) {
        const src_reg = c.vecReg(args[0]);
        const dst_reg = c.vecReg(args[1]);
        if (src_reg) |sr| {
            if (dst_reg) |dr| return xmmMov(c, dr, sr);
            try c.read(args[1], .rax);
            return xmmStore(c, .rax, sr);
        }
        if (dst_reg) |dr| {
            try c.read(args[0], .rax);
            return xmmLoad(c, dr, .rax);
        }
        try c.read(args[0], .rax);
        try xmmLoad(c, 0, .rax);
        try c.read(args[1], .rax);
        return xmmStore(c, .rax, 0);
    }
    if (twoOp(op)) |sse| return emitTwoOp(c, op, sse, args);
    switch (op) {
        .vword0, .vword1 => {
            const high = op == .vword1;
            if (c.vecReg(args[0])) |sr| {
                if (!high) return gprFromXmm(c, true, .rax, sr);
                try xmmRRI(c, 0x66, 0x70, 0, sr, 0xee);
                return gprFromXmm(c, true, .rax, 0);
            }
            try c.read(args[0], .rax);
            return enc.loadBase64(b, a, .rax, .rax, if (high) 8 else 0);
        },
        .sum, .vsum_u8x16, .vsum_u32x4, .vsum_f64x2, .vpopcnt128, .max, .min => return horizontal(c, op, args[0]),
        .vsum_u64x2 => {
            if (c.vecReg(args[0])) |sr| {
                try gprFromXmm(c, true, .rax, sr);
                try xmmRRI(c, 0x66, 0x70, 0, sr, 0xee);
                try gprFromXmm(c, true, .r10, 0);
                return enc.addReg64(b, a, .rax, .r10);
            }
            try c.read(args[0], .rax);
            try enc.loadBase64(b, a, .r10, .rax, 8);
            try enc.loadBase64(b, a, .rax, .rax, 0);
            return enc.addReg64(b, a, .rax, .r10);
        },
        .vmask_u8x16 => {
            const sr = try operandXmm(c, args[0], 0);
            return pmovmskb(c, .rax, sr);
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
            return gprFromXmm(c, true, .rax, 0);
        },
        .vsplat64, .vsplat32, .splat, .viota64 => {
            const out: u4 = c.vecReg(args[1]) orelse 0;
            try c.read(args[0], .rax);
            switch (op) {
                .vsplat64 => {
                    try xmmFromGpr(c, true, out, .rax);
                    try xmmRR(c, 0x66, 0x6c, out, out);
                },
                .vsplat32 => {
                    try xmmFromGpr(c, false, out, .rax);
                    try xmmRRI(c, 0x66, 0x70, out, out, 0x00);
                },
                .splat => {
                    try xmmFromGpr(c, false, out, .rax);
                    try xmmRR(c, 0x66, 0x60, out, out);
                    try xmmRR(c, 0x66, 0x61, out, out);
                    try xmmRRI(c, 0x66, 0x70, out, out, 0x00);
                },
                .viota64 => {
                    try xmmFromGpr(c, true, out, .rax);
                    try enc.addImm64(b, a, .rax, 1);
                    try xmmFromGpr(c, true, 1, .rax);
                    try xmmRR(c, 0x66, 0x6c, out, 1);
                },
                else => unreachable,
            }
            if (c.vecReg(args[1]) == null) {
                try c.read(args[1], .rax);
                try xmmStore(c, .rax, 0);
            }
            return;
        },
        .vshli, .vshri, .vsari, .vroli => {
            const turn = ssa.VectorOp.turn(aux) orelse return error.UnsupportedOp;
            const out: u4 = c.vecReg(args[1]) orelse 0;
            if (c.cpu.avx and turn.width != 8 and !(op == .vsari and turn.width == 64)) {
                const src = try operandXmm(c, args[0], 0);
                try turnShiftVex(c, op, turn, out, src);
            } else {
                try readXmm(c, args[0], out);
                try turnShift(c, op, aux, out);
            }
            if (c.vecReg(args[1]) == null) {
                try c.read(args[1], .rax);
                try xmmStore(c, .rax, 0);
            }
            return;
        },
        .vcnt128 => {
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
                    const out: u4 = c.vecReg(args[2]) orelse 0;
                    try vexRR(c, 2, 1, false, 0x40, out, lhs, rhs);
                    if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
                    return;
                }
                try readXmm(c, args[0], 0);
                const rhs = try operandXmm(c, args[1], 1);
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
                    const out: u4 = c.vecReg(args[2]) orelse 0;
                    try vexRR(c, 2, 1, false, 0x40, 2, lhs, rhs);
                    try vexRR(c, 1, 1, false, 0xfe, out, acc, 2);
                    if (c.vecReg(args[2]) == null) try storeXmm(c, args[2], 0);
                    return;
                }
                try readXmm(c, args[0], 0);
                const rhs = try operandXmm(c, args[1], 1);
                const acc = try operandXmm(c, args[2], 3);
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
        .vmul_u64x2,
        .vmul_u8x16,
        .vmla_f64x2,
        .vpick128,
        => {
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            if (op.updates()) try readXmm(c, args[2], 3);
            switch (op) {
                .vpick128 => {
                    try xmmRR(c, 0x66, 0xdb, 0, 3);
                    try xmmRR(c, 0x66, 0xdf, 3, 1);
                    try xmmRR(c, 0x66, 0xeb, 0, 3);
                },
                // VFMADD213PD xmm0,xmm1,xmm3. Explicit fused ops require
                // FMA3; splitting the multiply would round twice.
                .vmla_f64x2 => try b.appendSlice(a, "\xc4\xe2\xf1\xa8\xc3"),
                // PMULUDQ takes even dwords. Add both cross products
                // shifted left 32; the high-high product vanishes mod 2^64.
                .vmul_u64x2 => {
                    try xmmRRI(c, 0x66, 0x70, 2, 0, 0xb1);
                    try xmmRR(c, 0x66, 0xf4, 2, 1);
                    try xmmRRI(c, 0x66, 0x70, 3, 1, 0xb1);
                    try xmmRR(c, 0x66, 0xf4, 3, 0);
                    try xmmRR(c, 0x66, 0xd4, 2, 3);
                    try shiftImm(c, 2, 64, .shl, 32);
                    try xmmRR(c, 0x66, 0xf4, 0, 1);
                    try xmmRR(c, 0x66, 0xd4, 0, 2);
                },
                // Products of the even and of the odd bytes as words. Only the low half of each counts.
                .vmul_u8x16 => {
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
                else => unreachable,
            }
        },
        .vwindow => {
            const by = ssa.VectorOp.turn(aux).?.by;
            try readXmm(c, args[0], 0);
            try readXmm(c, args[1], 1);
            // The end of the first moves down, the start of the second up: psrldq xmm0; pslldq xmm1; por.
            try xmmShiftImm(c, 0x73, 3, 0, by);
            try xmmShiftImm(c, 0x73, 7, 1, 16 - by);
            try xmmRR(c, 0x66, 0xeb, 0, 1);
        },
        .vshl_u32x4, .vshr_u32x4, .vshr_i32x4, .vshl_u64x2, .vshr_u64x2 => {
            if (c.cpu.avx and c.cpu.avx2) {
                const wide = op == .vshl_u64x2 or op == .vshr_u64x2;
                const vex_op: u8 = switch (op) {
                    .vshl_u32x4, .vshl_u64x2 => 0x47,
                    .vshr_u32x4, .vshr_u64x2 => 0x45,
                    .vshr_i32x4 => 0x46,
                    else => unreachable,
                };
                const lhs = try operandXmm(c, args[0], 0);
                const rhs = try operandXmm(c, args[1], 1);
                // AVX2 variable shifts saturate counts >= width; mask modulo width first.
                if (wide) {
                    try enc.movImm32(b, a, .rax, 63);
                    try xmmFromGpr(c, true, 2, .rax);
                    try vexRR(c, 1, 1, false, 0x6c, 2, 2, 2); // vpunpcklqdq xmm2, xmm2, xmm2
                } else {
                    try broadcastMask(c, 2, 31);
                }
                try vexRR(c, 1, 1, false, 0xdb, 1, rhs, 2); // vpand xmm1, rhs, mask
                const out: u4 = c.vecReg(args[2]) orelse 0;
                try vexRR(c, 2, 1, wide, vex_op, out, lhs, 1);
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
        .vshr_i64x2,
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
                    try broadcastMask(c, 2, 0x7070_7070);
                    try vexRR(c, 1, 1, false, 0xdc, 1, idx, 2); // vpaddusb xmm1, idx, 0x70
                    const out: u4 = c.vecReg(args[2]) orelse 0;
                    try vexRR(c, 2, 1, false, 0x00, out, tbl, 1); // vpshufb out, tbl, xmm1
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
        else => return error.UnsupportedOp,
    }
    try storeXmm(c, args[count - 1], 0);
}
