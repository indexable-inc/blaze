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

const ShiftKind = enum { shl, shr, sar };

fn broadcastMask(c: anytype, dst: u3, mask: u32) !void {
    try enc.movImm32(c.b, c.a, .rax, mask);
    try c.b.appendSlice(c.a, &.{
        0x66, 0x0f, 0x6e, 0xc0 | (@as(u8, dst) << 3),
        0x66, 0x0f, 0x70, 0xc0 | (@as(u8, dst) << 3) | dst,
        0x00,
    });
}

/// Immediate lane shift for 16-, 32- or 64-bit lanes (not arithmetic 64-bit, which SSE2 lacks).
fn shiftImm(c: anytype, dst: u3, width: u8, kind: ShiftKind, by: u8) !void {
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
    const ext: u8 = switch (kind) {
        .shl => 6,
        .shr => 2,
        .sar => 4,
    };
    try c.b.appendSlice(c.a, &.{ 0x66, 0x0f, op, 0xc0 | (ext << 3) | dst, by });
}

/// Immediate byte-lane shift in SSE2 using word shifts and masks (or high/low byte word shifts for arithmetic right).
fn shiftBytes(c: anytype, dst: u3, tmp: u3, kind: ShiftKind, by: u8) !void {
    assert(dst != tmp);
    assert(by > 0);
    assert(by < 8);
    const d: u8 = dst;
    const t: u8 = tmp;
    switch (kind) {
        .shl, .shr => {
            try shiftImm(c, dst, 16, kind, by);
            const lane: u8 = if (kind == .shl)
                @truncate(@as(u16, 0xff) << @intCast(by))
            else
                @as(u8, 0xff) >> @intCast(by);
            try broadcastMask(c, tmp, @as(u32, lane) * 0x0101_0101);
            try c.b.appendSlice(c.a, &.{ 0x66, 0x0f, 0xdb, 0xc0 | (d << 3) | t });
        },
        .sar => {
            if (by == 7) {
                return c.b.appendSlice(c.a, &.{
                    0x66, 0x0f, 0xef, 0xc0 | (t << 3) | t, // pxor tmp, tmp
                    0x66, 0x0f, 0x64, 0xc0 | (t << 3) | d, // pcmpgtb tmp, dst
                    0x66, 0x0f, 0x6f, 0xc0 | (d << 3) | t, // movdqa dst, tmp
                });
            }
            // High byte sits at bits 15..8 for psraw; move low byte there first, then clear the other byte of each.
            try c.b.appendSlice(c.a, &.{ 0x66, 0x0f, 0x6f, 0xc0 | (t << 3) | d });
            try shiftImm(c, dst, 16, .sar, by);
            try shiftImm(c, dst, 16, .shr, 8);
            try shiftImm(c, dst, 16, .shl, 8);
            try shiftImm(c, tmp, 16, .shl, 8);
            try shiftImm(c, tmp, 16, .sar, 8 + by);
            try shiftImm(c, tmp, 16, .shl, 8);
            try shiftImm(c, tmp, 16, .shr, 8);
            try c.b.appendSlice(c.a, &.{ 0x66, 0x0f, 0xeb, 0xc0 | (d << 3) | t });
        },
    }
}

/// Uniform immediate shifts and rotates (`vshli`, `vshri`, `vsari`, `vroli`).
fn turnShift(c: anytype, op: ssa.VectorOp, aux: u32) !void {
    const turn = ssa.VectorOp.turn(aux) orelse return error.UnsupportedOp;
    assert(turn.by > 0);
    assert(turn.by < turn.width);
    try c.b.appendSlice(c.a, "\xf3\x0f\x6f\x00");
    switch (op) {
        .vshli => if (turn.width == 8)
            try shiftBytes(c, 0, 1, .shl, turn.by)
        else
            try shiftImm(c, 0, turn.width, .shl, turn.by),
        .vshri => if (turn.width == 8)
            try shiftBytes(c, 0, 1, .shr, turn.by)
        else
            try shiftImm(c, 0, turn.width, .shr, turn.by),
        .vsari => if (turn.width == 8)
            try shiftBytes(c, 0, 1, .sar, turn.by)
        else if (turn.width == 64) {
            if (turn.by == 63) {
                try shiftImm(c, 0, 32, .sar, 31);
                return c.b.appendSlice(c.a, "\x66\x0f\x70\xc0\xf5");
            }
            // Smear each qword's sign bit into xmm1 via psrad + pshufd 0xf5, then OR in its top `by` bits.
            try c.b.appendSlice(c.a, "\x66\x0f\x6f\xc8");
            try shiftImm(c, 1, 32, .sar, 31);
            try c.b.appendSlice(c.a, "\x66\x0f\x70\xc9\xf5");
            try shiftImm(c, 0, 64, .shr, turn.by);
            try shiftImm(c, 1, 64, .shl, 64 - turn.by);
            try c.b.appendSlice(c.a, "\x66\x0f\xeb\xc1");
        } else try shiftImm(c, 0, turn.width, .sar, turn.by),
        .vroli => {
            try c.b.appendSlice(c.a, "\x66\x0f\x6f\xc8");
            if (turn.width == 8) {
                try shiftImm(c, 0, 16, .shl, turn.by);
                try shiftImm(c, 1, 16, .shr, 8 - turn.by);
                const keep: u8 = @truncate(@as(u16, 0xff) << @intCast(turn.by));
                try broadcastMask(c, 2, @as(u32, keep) * 0x0101_0101);
                // `~keep` is `0xff >> (8 - by)`, so one mask isolates both halves.
                try c.b.appendSlice(c.a, "\x66\x0f\xdb\xc2\x66\x0f\xdf\xd1\x66\x0f\xeb\xc2");
            } else {
                try shiftImm(c, 0, turn.width, .shl, turn.by);
                try shiftImm(c, 1, turn.width, .shr, turn.width - turn.by);
                try c.b.appendSlice(c.a, "\x66\x0f\xeb\xc1");
            }
        },
        else => unreachable,
    }
}

/// Per-lane variable shifts modulo the lane width.
fn laneShift(c: anytype, op: ssa.VectorOp, args: []const u32) !void {
    const width_bytes = op.shifts().?;
    assert(args.len == 3);
    const kind: ShiftKind = switch (op) {
        .vshl_u8x16, .vshl_u16x8, .vshl_u32x4, .vshl_u64x2 => .shl,
        .vshr_u8x16, .vshr_u16x8, .vshr_u32x4, .vshr_u64x2 => .shr,
        .vshr_i8x16, .vshr_i16x8, .vshr_i32x4, .vshr_i64x2 => .sar,
        else => unreachable,
    };
    try c.b.appendSlice(c.a, "\xf3\x0f\x6f\x00");
    try c.read(args[1], .rax);
    try c.b.appendSlice(c.a, "\xf3\x0f\x6f\x08");
    if (width_bytes == 8) {
        // Two 64-bit lanes: shift in GPRs where `cl` already wraps modulo 64.
        try c.b.appendSlice(c.a, "\x66\x0f\x70\xd0\xee\x66\x0f\x70\xd9\xee" ++ to_rax ++ "\x66\x48\x0f\x7e\xc9");
        try shiftCl64(c, kind, .rax);
        try c.b.appendSlice(c.a, "\x66\x49\x0f\x7e\xd2\x66\x48\x0f\x7e\xd9");
        try shiftCl64(c, kind, .r10);
        return c.b.appendSlice(c.a, from_rax ++ from_r10 ++ "\x66\x0f\x73\xf9\x08\x66\x0f\xeb\xc1");
    }
    if (width_bytes == 1) {
        // Shift count bits 2..0 into bit 7 of each byte; low-byte overflow stops below bit 7 of the high byte.
        try shiftImm(c, 1, 16, .shl, 5);
        for ([_]u8{ 4, 2, 1 }) |by| {
            try c.b.appendSlice(c.a, "\x66\x0f\x6f\xd8");
            try shiftBytes(c, 3, 2, kind, by);
            try c.b.appendSlice(c.a, "\x66\x0f\xef\xd8"); // pxor xmm3, xmm0 (diff)
            // Blend high bytes of each word using bit 15 of xmm1 as the sign mask.
            try c.b.appendSlice(c.a, "\x66\x0f\x6f\xd1");
            try shiftImm(c, 2, 16, .sar, 15);
            try shiftImm(c, 2, 16, .shr, 8);
            try shiftImm(c, 2, 16, .shl, 8);
            try c.b.appendSlice(c.a, "\x66\x0f\xdb\xd3\x66\x0f\xef\xc2");
            // Blend low bytes of each word using bit 7 of xmm1 moved to bit 15.
            try c.b.appendSlice(c.a, "\x66\x0f\x6f\xd1");
            try shiftImm(c, 2, 16, .shl, 8);
            try shiftImm(c, 2, 16, .sar, 15);
            try shiftImm(c, 2, 16, .shr, 8);
            try c.b.appendSlice(c.a, "\x66\x0f\xdb\xd3\x66\x0f\xef\xc2");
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
        try c.b.appendSlice(c.a, "\x66\x0f\x6f\xd1");
        try shiftImm(c, 2, width_bits, .sar, width_bits - 1);
        if (k > 0) try shiftImm(c, 1, width_bits, .shl, 1);
        try c.b.appendSlice(c.a, "\x66\x0f\x6f\xd8");
        try shiftImm(c, 3, width_bits, kind, by);
        try c.b.appendSlice(c.a, "\x66\x0f\xef\xd8\x66\x0f\xdb\xda\x66\x0f\xef\xc3");
    }
}

fn shiftCl64(c: anytype, kind: ShiftKind, dst: enc.Reg) !void {
    return switch (kind) {
        .shl => enc.shlCl64(c.b, c.a, dst),
        .shr => enc.shrCl64(c.b, c.a, dst),
        .sar => enc.sarCl64(c.b, c.a, dst),
    };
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
        .vshli, .vshri, .vsari, .vroli => try turnShift(c, op, aux),
        .vshl_u8x16,
        .vshl_u16x8,
        .vshl_u32x4,
        .vshl_u64x2,
        .vshr_u8x16,
        .vshr_u16x8,
        .vshr_u32x4,
        .vshr_u64x2,
        .vshr_i8x16,
        .vshr_i16x8,
        .vshr_i32x4,
        .vshr_i64x2,
        => try laneShift(c, op, args),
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
