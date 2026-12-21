//! Scalar doubles live in GPRs between instructions. Both ABIs allow
//! clobbering xmm0 and xmm1 without saving them.
const enc = @import("enc.zig");
const ssa = @import("../../ir/ssa.zig");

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

pub fn emit(c: anytype, x: ssa.Inst) !void {
    const b = c.b;
    const a = c.a;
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
        .fneg => {
            try enc.movImm64(b, a, .r10, 1 << 63);
            return enc.xorReg64(b, a, .rax, .r10);
        },
        .i64_to_f64 => return b.appendSlice(a, cvtsi2sd ++ to_rax),
        .u64_to_f64 => {
            try enc.testReg64(b, a, .rax, .rax);
            const low = try skip(c, .ns);
            // Round the half to odd to preserve the sticky bit. Doubling
            // after the signed conversion then gives one rounding overall.
            try enc.movReg64(b, a, .r10, .rax);
            try enc.andImm64(b, a, .r10, 1);
            try enc.shrImm64(b, a, .rax, 1);
            try enc.orReg64(b, a, .rax, .r10);
            try b.appendSlice(a, cvtsi2sd ++ "\xf2\x0f\x58\xc0");
            try enc.jmpRel8(b, a, cvtsi2sd.len);
            bind(c, low);
            return b.appendSlice(a, cvtsi2sd ++ to_rax);
        },
        else => {},
    }
    try b.appendSlice(a, from_rax);
    switch (x.op) {
        .fsqrt => return b.appendSlice(a, "\xf2\x0f\x51\xc0" ++ to_rax),
        .f64_to_u64, .f64_to_i64 => return toInteger(c, x.op == .f64_to_u64),
        else => {},
    }
    try c.read(x.rhs, .r10);
    try b.appendSlice(a, from_r10);
    switch (x.op) {
        .fadd, .fsub, .fmul, .fdiv => {
            const opcode: u8 = switch (x.op) {
                .fadd => 0x58,
                .fsub => 0x5c,
                .fmul => 0x59,
                .fdiv => 0x5e,
                else => unreachable,
            };
            try b.appendSlice(a, &.{ 0xf2, 0x0f, opcode, 0xc1 });
            return b.appendSlice(a, to_rax);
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
    try c.read(x.lhs, .rax);
    try c.read(x.rhs, .r10);
    try c.b.appendSlice(c.a, from_rax ++ from_r10 ++ "\x66\x0f\x2e\xc8");
    return cc;
}
