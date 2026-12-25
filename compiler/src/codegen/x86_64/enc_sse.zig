//! Scalar floats live in XMM registers when allocated there, with xmm0 and xmm1
//! reserved as scratch across both SysV and Win64 ABIs.
const std = @import("std");
const assert = std.debug.assert;
const enc = @import("enc.zig");
const common = @import("../common.zig");
const mir = @import("../mfunc.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const FP = @import("../regalloc_check.zig").FP;
const Allocator = std.mem.Allocator;

const from_rax = "\x66\x48\x0f\x6e\xc0";
const from_r10 = "\x66\x49\x0f\x6e\xca";
const to_rax = "\x66\x48\x0f\x7e\xc0";
const cvttsd2si = "\xf2\x48\x0f\x2c\xc0";
const ucomisd = "\x66\x0f\x2e\xc1";

const skip = enc.forward;
const bind = enc.bind;

pub fn xmmHome(loc: common.Loc) ?u4 {
    return if (loc.tag == .reg and loc.val >= FP) @intCast(loc.val - FP) else null;
}

fn sseRex(b: anytype, a: Allocator, w: bool, r: u4, m: u4) !void {
    const p: u8 = 0x40 | (if (w) @as(u8, 8) else 0) | (@as(u8, r >> 3) << 2) | (m >> 3);
    if (p != 0x40) try b.append(a, p);
}

fn modrmReg(r: u4, m: u4) u8 {
    return 0xc0 | (@as(u8, r & 7) << 3) | (m & 7);
}

pub fn movaps(b: anytype, a: Allocator, dst: u4, src: u4) !void {
    if (dst == src) return;
    try sseRex(b, a, false, dst, src);
    try b.appendSlice(a, &.{ 0x0f, 0x28, modrmReg(dst, src) });
}

pub fn pxorZero(b: anytype, a: Allocator, dst: u4) !void {
    try b.append(a, 0x66);
    try sseRex(b, a, false, dst, dst);
    try b.appendSlice(a, &.{ 0x0f, 0xef, modrmReg(dst, dst) });
}

pub fn movGprToXmm(b: anytype, a: Allocator, dst: u4, src: enc.Reg, single: bool) !void {
    const m: u4 = @backingInt(src);
    try b.append(a, 0x66);
    try sseRex(b, a, !single, dst, m);
    try b.appendSlice(a, &.{ 0x0f, 0x6e, modrmReg(dst, m) });
}

pub fn movXmmToGpr(b: anytype, a: Allocator, dst: enc.Reg, src: u4, single: bool) !void {
    const m: u4 = @backingInt(dst);
    try b.append(a, 0x66);
    try sseRex(b, a, !single, src, m);
    try b.appendSlice(a, &.{ 0x0f, 0x7e, modrmReg(src, m) });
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
        std.mem.writeInt(i32, &bytes, d, .little);
        try b.appendSlice(a, &bytes);
    }
}

pub fn loadXmmMem(b: anytype, a: Allocator, dst: u4, base: enc.Reg, d: i32, single: bool) !void {
    try xmmMem(b, a, single, 0x10, dst, base, d);
}

pub fn storeXmmMem(b: anytype, a: Allocator, src: u4, base: enc.Reg, d: i32, single: bool) !void {
    try xmmMem(b, a, single, 0x11, src, base, d);
}

fn fpOp(b: anytype, a: Allocator, single: bool, opcode: u8, dst: u4, src: u4) !void {
    try b.append(a, if (single) 0xf3 else 0xf2);
    try sseRex(b, a, false, dst, src);
    try b.appendSlice(a, &.{ 0x0f, opcode, modrmReg(dst, src) });
}

fn xorFp(b: anytype, a: Allocator, single: bool, dst: u4, src: u4) !void {
    if (!single) try b.append(a, 0x66);
    try sseRex(b, a, false, dst, src);
    try b.appendSlice(a, &.{ 0x0f, 0x57, modrmReg(dst, src) });
}

fn ucomi(b: anytype, a: Allocator, single: bool, left: u4, right: u4) !void {
    if (!single) try b.append(a, 0x66);
    try sseRex(b, a, false, left, right);
    try b.appendSlice(a, &.{ 0x0f, 0x2e, modrmReg(left, right) });
}

fn cvtFp(b: anytype, a: Allocator, to_single: bool, dst: u4, src: u4) !void {
    try b.append(a, if (to_single) 0xf2 else 0xf3);
    try sseRex(b, a, false, dst, src);
    try b.appendSlice(a, &.{ 0x0f, 0x5a, modrmReg(dst, src) });
}

fn cvtsi2fp(b: anytype, a: Allocator, single: bool, dst: u4, src: enc.Reg) !void {
    const m: u4 = @backingInt(src);
    try b.append(a, if (single) 0xf3 else 0xf2);
    try sseRex(b, a, true, dst, m);
    try b.appendSlice(a, &.{ 0x0f, 0x2a, modrmReg(dst, m) });
}

fn storeXmmResult(c: anytype, dst: common.Loc, src: u4, single: bool) !void {
    switch (dst.tag) {
        .none => return,
        .reg => {
            if (xmmHome(dst)) |r| return movaps(c.b, c.a, r, src);
            return movXmmToGpr(c.b, c.a, @fromBackingInt(@intCast(dst.val)), src, single);
        },
        .spill => {
            if (!single) return storeXmmMem(c.b, c.a, src, .rsp, @intCast(dst.val), false);
            try movXmmToGpr(c.b, c.a, .rax, src, true);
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
        if (left != target) try movaps(b, a, target, left);
        const mask_xmm: u4 = if (target == 1) 0 else 1;
        try enc.movImmAuto(b, a, .r10, if (single) 1 << 31 else 1 << 63);
        try movGprToXmm(b, a, mask_xmm, .r10, single);
        try xorFp(b, a, single, target, mask_xmm);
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
        try fpOp(b, a, single, opcode, target, left);
        if (row.fp.forward or xmmHome(dst) != null) return;
        return storeXmmResult(c, dst, 0, single);
    }
    const lhs_held = row.lhs == held;
    const rhs_held = row.rhs == held;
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
    } else if (right != target) {
        try movaps(b, a, target, left);
        try fpOp(b, a, single, opcode, target, right);
    } else {
        const tmp: u4 = if (target == 0) 1 else 0;
        if (left != tmp) try movaps(b, a, tmp, left);
        try fpOp(b, a, single, opcode, tmp, right);
        try movaps(b, a, target, tmp);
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
            try movXmmToGpr(b, a, .rax, s, true);
        } else {
            try c.read(x.lhs, .rax);
        }
        try @import("scalar.zig").narrow(c);
        return c.emitMove(dst, .{ .tag = .reg, .val = 0 });
    }
    if (xmmHome(dst)) |d| {
        if (xmmHome(src)) |s| {
            if (!single and !src_single) return movaps(b, a, d, s);
            // Mask to the low 32 bits across f32 reinterpretation so upper bits never leak.
            try movXmmToGpr(b, a, .rax, s, true);
            return movGprToXmm(b, a, d, .rax, true);
        }
        if (src.tag == .spill and (single or src_single)) {
            try c.read(x.lhs, .rax);
            return movGprToXmm(b, a, d, .rax, true);
        }
        return c.readXmm(x.lhs, d, single or src_single);
    }
    if (xmmHome(src)) |s| {
        if (dst.tag == .reg) {
            return movXmmToGpr(b, a, @fromBackingInt(@intCast(dst.val)), s, single or src_single);
        }
        if (!single and !src_single and dst.tag == .spill) {
            return storeXmmMem(b, a, s, .rsp, @intCast(dst.val), false);
        }
        try movXmmToGpr(b, a, .rax, s, single or src_single);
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
    try cvtsi2fp(b, a, single, target, .rax);
    try fpOp(b, a, single, 0x58, target, target);
    try enc.jmpRel8(b, a, 0);
    const done = b.items.len;
    bind(c, low);
    try cvtsi2fp(b, a, single, target, .rax);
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
            try cvtFp(b, a, single, target, src_xmm);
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
            try cvtsi2fp(b, a, single, target, gpr);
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
    try ucomi(c.b, c.a, single, right, left);
    return cc;
}

/// xmm0 times xmm1 in lanes of 32 bits. SSE2 multiplies only every second one.
const product_u32x4 = "\x66\x0f\x70\xd0\xb1" ++
    "\x66\x0f\xf4\xc1" ++
    "\x66\x0f\x70\xc9\xb1\x66\x0f\xf4\xd1" ++
    "\x66\x0f\x70\xc0\x88\x66\x0f\x70\xd2\x88" ++
    "\x66\x0f\x62\xc2";

/// `op xmm0, xmm1`, without ModRM.
fn lanewise(op: ssa.VectorOp) []const u8 {
    return switch (op) {
        .vor128 => "\x66\x0f\xeb",
        .vadd_u8x16 => "\x66\x0f\xfc",
        .vadd_u16x8 => "\x66\x0f\xfd",
        .vsub_u8x16 => "\x66\x0f\xf8",
        .vsub_u16x8 => "\x66\x0f\xf9",
        .vsub_u32x4 => "\x66\x0f\xfa",
        .vsub_u64x2 => "\x66\x0f\xfb",
        .vmul_u16x8 => "\x66\x0f\xd5",
        .veq_u8x16 => "\x66\x0f\x74",
        .veq_u16x8 => "\x66\x0f\x75",
        .veq_u32x4 => "\x66\x0f\x76",
        .vgt_i8x16 => "\x66\x0f\x64",
        .vgt_i16x8 => "\x66\x0f\x65",
        .vgt_i32x4 => "\x66\x0f\x66",
        .vqadd_u8x16 => "\x66\x0f\xdc",
        .vqadd_u16x8 => "\x66\x0f\xdd",
        .vqadd_i8x16 => "\x66\x0f\xec",
        .vqadd_i16x8 => "\x66\x0f\xed",
        .vqsub_u8x16 => "\x66\x0f\xd8",
        .vqsub_u16x8 => "\x66\x0f\xd9",
        .vqsub_i8x16 => "\x66\x0f\xe8",
        .vqsub_i16x8 => "\x66\x0f\xe9",
        .vadd_f32x4 => "\x0f\x58",
        .vsub_f32x4 => "\x0f\x5c",
        .vsub_f64x2 => "\x66\x0f\x5c",
        .vmul_f32x4 => "\x0f\x59",
        .vmul_f64x2 => "\x66\x0f\x59",
        .vdiv_f32x4 => "\x0f\x5e",
        .vdiv_f64x2 => "\x66\x0f\x5e",
        .vlow_u8x16 => "\x66\x0f\x60",
        .vlow_u16x8 => "\x66\x0f\x61",
        .vlow_u32x4 => "\x66\x0f\x62",
        .vlow_u64x2 => "\x66\x0f\x6c",
        .vhigh_u8x16 => "\x66\x0f\x68",
        .vhigh_u16x8 => "\x66\x0f\x69",
        .vhigh_u32x4 => "\x66\x0f\x6a",
        .vhigh_u64x2 => "\x66\x0f\x6d",
        else => unreachable,
    };
}

/// Reduce exactly with SSE2. Word sums need 34 bits, byte sums need 12.
fn horizontal(c: anytype, op: ssa.VectorOp) !void {
    const b = c.b;
    const a = c.a;
    try b.appendSlice(a, "\xf3\x0f\x6f\x00"); // movdqu xmm0,[rax]
    if (op == .vsum_f64x2) {
        // Bring the high double into xmm1 and add it to the low one.
        return b.appendSlice(a, "\x66\x0f\x70\xc8\xee\xf2\x0f\x58\xc1" ++ to_rax);
    }
    if (op == .vpopcnt128) {
        // Pair adjacent bit fields until every byte holds a count in 0..8.
        inline for (.{ 1, 2, 4 }, .{ 0x55555555, 0x33333333, 0x0f0f0f0f }) |shift, mask| {
            try enc.movImm32(b, a, .rax, mask);
            try b.appendSlice(a, "\x66\x0f\x6e\xd0\x66\x0f\x70\xd2\x00" ++ // broadcast mask
                "\x66\x0f\x6f\xc8\x66\x0f\x71\xd1" ++ &[_]u8{shift} ++ // psrlw xmm1,shift
                "\x66\x0f\xdb\xc2\x66\x0f\xdb\xca\x66\x0f\xfc\xc1"); // pand twice, paddb
        }
    }
    try b.appendSlice(a, "\x66\x0f\xef\xc9"); // pxor xmm1,xmm1
    if (op == .vsum_u32x4) {
        // Zero-extend both pairs before adding. High bits of each lane matter.
        try b.appendSlice(a, "\x66\x0f\x6f\xd0\x66\x0f\x62\xc1\x66\x0f\x6a\xd1\x66\x0f\xd4\xc2");
    } else {
        try b.appendSlice(a, "\x66\x0f\xf6\xc1"); // psadbw xmm0,xmm1
    }
    try b.appendSlice(a, "\x66\x0f\x70\xc8\xee\x66\x0f\xd4\xc1" ++ to_rax);
    if (op == .sum) try b.appendSlice(a, "\x0f\xb6\xc0"); // movzx eax,al
}

/// Unaligned 128-bit slots. Load all inputs before storing so the result
/// may alias either source. XMM0..3 are volatile on SysV and Win64.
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
        try c.read(args[2], .r11);
        try enc.storeBase64(b, a, .rax, .r11, 0);
        return enc.storeBase64(b, a, .r10, .r11, 8);
    }
    try c.read(args[0], .rax);
    switch (op) {
        .vword0 => return enc.loadBase64(b, a, .rax, .rax, 0),
        .vword1 => return enc.loadBase64(b, a, .rax, .rax, 8),
        .sum, .vsum_u8x16, .vsum_u32x4, .vsum_f64x2, .vpopcnt128 => return horizontal(c, op),
        .vsplat64 => try b.appendSlice(a, from_rax ++ "\x66\x0f\x6c\xc0"), // punpcklqdq
        .vsplat32 => try b.appendSlice(a, from_rax ++ "\x66\x0f\x70\xc0\x00"), // pshufd
        .viota64 => {
            try b.appendSlice(a, from_rax);
            try enc.addImm64(b, a, .rax, 1);
            try b.appendSlice(a, "\x66\x48\x0f\x6e\xc8\x66\x0f\x6c\xc1");
        },
        .vmask_u8x16 => return b.appendSlice(a, "\xf3\x0f\x6f\x00\x66\x0f\xd7\xc0"),
        .vcnt128 => {
            try b.appendSlice(a, "\xf3\x0f\x6f\x00"); // movdqu xmm0,[rax]
            inline for (.{ 1, 2, 4 }, .{ 0x55555555, 0x33333333, 0x0f0f0f0f }) |shift, mask| {
                try enc.movImm32(b, a, .rax, mask);
                try b.appendSlice(a, "\x66\x0f\x6e\xd0\x66\x0f\x70\xd2\x00" ++
                    "\x66\x0f\x6f\xc8\x66\x0f\x71\xd1" ++ &[_]u8{shift} ++
                    "\x66\x0f\xdb\xc2\x66\x0f\xdb\xca\x66\x0f\xfc\xc1");
            }
        },
        // SSE2 isolates even and odd bytes in independent word lanes.
        .vpaddl_u8x16 => try b.appendSlice(a, "\xf3\x0f\x6f\x00\x66\x0f\x6f\xc8" ++
            "\x66\x0f\x71\xf0\x08\x66\x0f\x71\xd0\x08" ++
            "\x66\x0f\x71\xd1\x08\x66\x0f\xfd\xc1"),
        .vsum_u64x2 => {
            try enc.loadBase64(b, a, .r10, .rax, 8);
            try enc.loadBase64(b, a, .rax, .rax, 0);
            return enc.addReg64(b, a, .rax, .r10);
        },
        .vload128, .vstore128 => try b.appendSlice(a, "\xf3\x0f\x6f\x00"),
        .vadd_u64x2,
        .vadd_u32x4,
        .vadd_f64x2,
        .vand128,
        .vxor128,
        .vmul_u64x2,
        .vmul_u32x4,
        .vmul_u8x16,
        .vmla_u32x4,
        .vmla_f64x2,
        .vpick128,
        => {
            try b.appendSlice(a, "\xf3\x0f\x6f\x00");
            try c.read(args[1], .rax);
            try b.appendSlice(a, "\xf3\x0f\x6f\x08");
            if (op.updates()) {
                try c.read(args[2], .rax);
                try b.appendSlice(a, "\xf3\x0f\x6f\x18"); // movdqu xmm3,[rax]
            }
            try b.appendSlice(a, switch (op) {
                .vadd_u64x2 => "\x66\x0f\xd4\xc1",
                .vadd_u32x4 => "\x66\x0f\xfe\xc1",
                .vadd_f64x2 => "\x66\x0f\x58\xc1",
                .vand128 => "\x66\x0f\xdb\xc1",
                .vxor128 => "\x66\x0f\xef\xc1",
                // pand xmm0,xmm3; pandn xmm3,xmm1; por xmm0,xmm3
                .vpick128 => "\x66\x0f\xdb\xc3\x66\x0f\xdf\xd9\x66\x0f\xeb\xc3",
                // VFMADD213PD xmm0,xmm1,xmm3. Explicit fused ops require
                // FMA3; splitting the multiply would round twice.
                .vmla_f64x2 => "\xc4\xe2\xf1\xa8\xc3",
                // PMULUDQ takes even dwords. Add both cross products
                // shifted left 32; the high-high product vanishes mod 2^64.
                .vmul_u64x2 => "\x66\x0f\x70\xd0\xb1" ++ // swap halves of x into xmm2
                    "\x66\x0f\xf4\xd1" ++ // xhi*ylo
                    "\x66\x0f\x70\xd9\xb1" ++ // swap halves of y into xmm3
                    "\x66\x0f\xf4\xd8" ++ // yhi*xlo
                    "\x66\x0f\xd4\xd3\x66\x0f\x73\xf2\x20" ++
                    "\x66\x0f\xf4\xc1\x66\x0f\xd4\xc2",
                // Products of the even and of the odd bytes as words. Only the low half of each counts.
                .vmul_u8x16 => "\x66\x0f\x6f\xd0\x66\x0f\xd5\xd1" ++ // xmm2 = x * y, right in the even bytes
                    "\x66\x0f\x71\xd0\x08\x66\x0f\x71\xd1\x08\x66\x0f\xd5\xc1" ++ // the odd bytes, moved down
                    "\x66\x0f\x71\xf0\x08" ++ // and back up
                    "\x66\x0f\x71\xf2\x08\x66\x0f\x71\xd2\x08\x66\x0f\xeb\xc2",
                // Compute odd lanes separately. Discard high products
                // with PSHUFD, then interleave low dwords and add.
                .vmul_u32x4 => product_u32x4,
                .vmla_u32x4 => product_u32x4 ++ "\x66\x0f\xfe\xc3",
                else => unreachable,
            });
        },
        .vwindow => {
            const by = ssa.VectorOp.turn(aux).?.by;
            try b.appendSlice(a, "\xf3\x0f\x6f\x00");
            try c.read(args[1], .rax);
            // The end of the first moves down, the start of the second up: psrldq xmm0; pslldq xmm1; por.
            try b.appendSlice(
                a,
                "\xf3\x0f\x6f\x08\x66\x0f\x73\xd8" ++
                    [_]u8{by} ++
                    "\x66\x0f\x73\xf9" ++
                    [_]u8{16 - by} ++
                    "\x66\x0f\xeb\xc1",
            );
        },
        else => {
            if (!op.lanewise()) return error.UnsupportedOp;
            try b.appendSlice(a, "\xf3\x0f\x6f\x00");
            try c.read(args[1], .rax);
            try b.appendSlice(a, "\xf3\x0f\x6f\x08");
            try b.appendSlice(a, lanewise(op));
            try b.append(a, 0xc1);
        },
    }
    try c.read(args[count - 1], .rax);
    try b.appendSlice(a, "\xf3\x0f\x7f\x00");
}
