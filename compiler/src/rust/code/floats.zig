const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const lower = @import("lower.zig");
const V = ssa.ValueId;
const B = ssa.SsaBuilder;
const math = std.math;

pub fn kind(t: ty.Ty) ?ssa.IrType {
    if (t == ty.Ty.prim(.f32)) return .f32;
    if (t == ty.Ty.prim(.f64)) return .f64;
    return null;
}

pub fn bits(b: *B, v: V, to: ssa.IrType) !V {
    const from = b.insts.items(.ty)[v];
    if (from == to) return v;
    return b.reinterpret(v, to);
}

pub fn binary(c: *lower.Context, op: g.BinaryOp, x: V, y: V) !V {
    const b = c.b;
    return switch (op) {
        .add => b.fadd(x, y),
        .sub => b.fsub(x, y),
        .mul => b.fmul(x, y),
        .div => b.fdiv(x, y),
        .eq => b.cmp(.fcmp_eq, x, y),
        .ne => b.cmp(.fcmp_ne, x, y),
        .lt => b.cmp(.fcmp_lt, x, y),
        .le => b.cmp(.fcmp_le, x, y),
        .gt => b.cmp(.fcmp_lt, y, x),
        .ge => b.cmp(.fcmp_le, y, x),
        .rem => remainder(c, x, y),
        .cmp => error.GapThreeWayComparison,
        .bit_xor, .bit_or, .bit_and, .shl, .shr, .offset => error.InvalidFloatOperation,
    };
}

pub fn value(c: *lower.Context, dest: ty.Ty, r: g.Rvalue) !?V {
    const to = kind(dest);
    switch (r) {
        .use => |op| if (to != null) {
            if (try c.operandType(op) != dest) return error.FloatOperandMismatch;
            return try c.operand(op);
        },
        .binary => |x| {
            const t = try c.operandType(x.lhs);
            if (kind(t) != null) {
                if (try c.operandType(x.rhs) != t) return error.FloatOperandMismatch;
                return try binary(c, x.op, try c.operand(x.lhs), try c.operand(x.rhs));
            }
        },
        .unary => |x| if (to != null and x.op == .neg) return try c.b.fneg(try c.operand(x.value)),
        .cast => |x| {
            const src = try c.operandType(x.value);
            const from = kind(src);
            if (from == null and to == null) return null;
            if (x.kind == .float_to_float and from != null and to != null) {
                return try c.b.convertFloat(try c.operand(x.value), to.?, false);
            }
            if (x.kind == .int_to_float and to != null) return try fromInt(c, src, try values.read(c, x.value), to.?);
            if (x.kind == .float_to_int and from != null) return (try toInt(c, try c.operand(x.value), dest)).word;
            return error.GapFloatCast;
        },
        else => {},
    }
    if (to != null) return error.GapFloatRvalue;
    return null;
}

pub fn fromInt(c: *lower.Context, source: ty.Ty, v: values.Value, to: ssa.IrType) !V {
    if (lower.wideInteger(c.ts, source)) return fromWide(c.b, v.pair, (try lower.Integer.any(c.ts, source)).signed, to);
    const int = try lower.Integer.of(c.ts, source);
    return c.b.convertFloat(try int.extend(c.b, v.word), to, int.signed);
}

/// Saturates, and gives 0 for a NaN.
pub fn toInt(c: *lower.Context, v: V, dest: ty.Ty) !values.Value {
    if (dest == ty.Ty.bool or dest == ty.Ty.prim(.char)) return error.InvalidCastTarget;
    const b = c.b;
    if (lower.wideInteger(c.ts, dest)) {
        const int = try lower.Integer.any(c.ts, dest);
        return .{ .pair = try limbs.clamp(b, int, try toWide(b, v, int.signed)) };
    }
    const int = try lower.Integer.of(c.ts, dest);
    return .{ .word = try clamp(b, int, try b.convertFloat(try b.convertFloat(v, .f64, false), .u64, int.signed)) };
}

/// From 64 bits to the nearest value of a narrower integer.
pub fn clamp(b: *B, int: lower.Integer, raw: V) !V {
    if (int.bits == 64) return raw;
    const high = (@as(u64, 1) << @intCast(int.bits - @as(u8, @intFromBool(int.signed)))) - 1;
    const max = try b.constU64(high);
    const capped = try b.select(.u64, try b.cmp(if (int.signed) .cmp_lt else .cmp_ult, max, raw), max, raw);
    if (!int.signed) return capped;
    const min = try b.constU64(~high);
    return int.narrow(b, try b.select(.u64, try b.cmp(.cmp_lt, raw, min), min, capped));
}

const values = @import("values.zig");
const limbs = @import("wide.zig");
const Pair = limbs.Pair;

// Shift just enough whole bytes to keep 57..64 significant bits. The
// sticky bit distinguishes halfway cases before the single FP rounding.
fn fromWide(b: *B, x: Pair, signed: bool, to: ssa.IrType) !V {
    const zero = try b.constU64(0);
    const negative = try b.cmp(.cmp_lt, x.hi, zero);
    const mag = if (signed) try limbs.choose(b, negative, try limbs.negate(b, x), x) else x;
    var shift = zero;
    inline for (0..8) |i| {
        const nonzero = try b.cmp(.cmp_ne, try b.lsr(mag.hi, try b.constU64(i * 8)), zero);
        shift = try b.select(.u64, nonzero, try b.constU64(8 + i * 8), shift);
    }
    const top = try limbs.shiftPair(b, mag, shift, true, false);
    const discarded = try b.bitAnd(
        mag.lo,
        try b.sub(try b.shl(try b.constU64(1), try b.bitAnd(shift, try b.constU64(63))), try b.constU64(1)),
    );
    const low = try b.select(.u64, try b.cmp(.cmp_eq, shift, try b.constU64(64)), mag.lo, discarded);
    const rounded = try b.convertFloat(try b.bitOr(top.lo, try b.cmp(.cmp_ne, low, zero)), to, false);
    const exp = try b.add(shift, try b.constU64(if (to == .f32) 127 else 1023));
    const scale = try b.shl(exp, try b.constU64(if (to == .f32) 23 else 52));
    const sign = if (signed) try b.shl(negative, try b.constU64(if (to == .f32) 31 else 63)) else zero;
    return b.fmul(rounded, try bits(b, try b.bitOr(scale, sign), to));
}

// Decode the widened source as an integer significand and exponent.
// The out-of-range paths never issue a trapping conversion.
fn toWide(b: *B, v: V, signed: bool) !Pair {
    const raw = try bits(b, try b.convertFloat(v, .f64, false), .u64);
    const zero = try b.constU64(0);
    const empty: Pair = .{ .lo = zero, .hi = zero };
    const negative = try b.cmp(.cmp_lt, raw, zero);
    const mag = try b.bitAnd(raw, try b.constU64(0x7fff_ffff_ffff_ffff));
    const exponent = try b.lsr(mag, try b.constU64(52));
    const significand = try b.bitOr(try b.bitAnd(raw, try b.constU64((1 << 52) - 1)), try b.constU64(1 << 52));
    const pivot = try b.constU64(1023 + 52);
    const big = try limbs.shiftPair(b, .{ .lo = significand, .hi = zero }, try b.sub(exponent, pivot), false, false);
    const small: Pair = .{
        .lo = try b.lsr(significand, try b.bitAnd(try b.sub(pivot, exponent), try b.constU64(63))),
        .hi = zero,
    };
    var result = try limbs.choose(b, try b.cmp(.cmp_ult, exponent, pivot), small, big);
    const invalid = try b.bitOr(
        try b.cmp(.cmp_ult, exponent, try b.constU64(1023)),
        try b.cmp(.cmp_ult, try b.constU64(0x7ff0_0000_0000_0000), mag),
    );
    const limit = try b.constU64(if (signed) 1023 + 126 else 1023 + 127);
    const overflow = try b.cmp(.cmp_ult, limit, exponent);
    const max: Pair = .{
        .lo = try b.constU64(math.maxInt(u64)),
        .hi = try b.constU64(if (signed) math.maxInt(i64) else math.maxInt(u64)),
    };
    if (signed) {
        const min: Pair = .{ .lo = zero, .hi = try b.constU64(1 << 63) };
        result = try limbs.choose(b, negative, try limbs.negate(b, result), result);
        result = try limbs.choose(b, overflow, try limbs.choose(b, negative, min, max), result);
    } else {
        result = try limbs.choose(b, overflow, max, result);
        result = try limbs.choose(b, negative, empty, result);
    }
    return limbs.choose(b, invalid, empty, result);
}

test "rust.code saturating float casts preserve both integer limbs and sticky bits" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const shift: g.Operand = .{ .constant = .{
        .ty = .prim(.u64),
        .value = .{ .term = try ts.make(.{ .ct_int = .{ .ty = .prim(.u64), .w0 = 64, .w1 = 0, .w2 = 0, .w3 = 0 } }) },
    } };
    for ([_][]const u8{ "i128", "u128" }) |int| {
        for ([_][]const u8{ "f32", "f64" }) |float| {
            const input = try std.fmt.allocPrint(
                a,
                "2 {s} u64 u64 {s} {s}; 3 cast 1; 4 cast 2; 4 shl 4 2; 3 bit_or 3 4; 0 cast 3; ret",
                .{ float, int, int },
            );
            var body = try native.parse(a, input);
            const st = try a.dupe(g.Statement, body.statements);
            body.statements = st;
            st[2].assign.value.binary.rhs = shift;
            st[4].assign.value.cast.kind = .int_to_float;
            try native.runCases(ts, &body, false);
            const output = try std.fmt.allocPrint(a, "2 u64 {s} u64 {s}; 3 cast 1; 3 shr 3 2; 0 cast 3; ret", .{
                float,
                int,
            });
            body = try native.parse(a, output);
            const stmts = try a.dupe(g.Statement, body.statements);
            body.statements = stmts;
            stmts[0].assign.value.cast.kind = .float_to_int;
            stmts[1].assign.value.binary.rhs = shift;
            try native.runCases(ts, &body, false);
            stmts[1].assign.value = .{ .use = .{ .copy = .of(@fromBackingInt(3)) } };
            try native.runCases(ts, &body, false);
        }
    }
}

const Normal = struct {
    magnitude: V,
    significand: V,
    exponent: V,
    sign: V,

    fn decode(b: *B, value_id: V) !Normal {
        const raw = try bits(b, try b.convertFloat(value_id, .f64, false), .u64);
        const magnitude = try b.bitAnd(raw, try b.constU64(0x7fff_ffff_ffff_ffff));
        const sign = try b.bitXor(raw, magnitude);
        const implicit = try b.constU64(1 << 52);
        const sub = try b.cmp(.cmp_ult, magnitude, implicit);
        // Scaling only the subnormal significands avoids overflow and
        // gives every finite nonzero input an implicit leading one.
        const tiny = try bits(b, try b.select(.u64, sub, magnitude, try b.constU64(0)), .f64);
        const scaled = try b.fmul(tiny, try bits(b, try b.constU64((1023 + 54) << 52), .f64));
        const normal = try b.select(.u64, sub, try bits(b, scaled, .u64), magnitude);
        const bias = try b.select(.u64, sub, try b.constU64(0), try b.constU64(54));
        return .{
            .magnitude = magnitude,
            .sign = sign,
            .significand = try b.bitOr(try b.bitAnd(normal, try b.constU64((1 << 52) - 1)), implicit),
            .exponent = try b.add(bias, try b.lsr(normal, try b.constU64(52))),
        };
    }
};

fn remainder(c: *lower.Context, lhs: V, rhs: V) !V {
    const b = c.b;
    const format = b.insts.items(.ty)[lhs];
    const x = try Normal.decode(b, lhs);
    const y = try Normal.decode(b, rhs);
    const z = try b.constU64(0);
    const inf = try b.constU64(0x7ff0_0000_0000_0000);
    const invalid = try b.bitOr(
        try b.cmp(.cmp_ule, inf, x.magnitude),
        try b.bitOr(try b.cmp(.cmp_ult, inf, y.magnitude), try b.cmp(.cmp_eq, y.magnitude, z)),
    );
    const smaller = try b.cmp(.cmp_ult, x.magnitude, y.magnitude);
    const skip = try b.bitOr(invalid, smaller);
    const gap = try b.select(.u64, skip, z, try b.sub(x.exponent, y.exponent));
    const base: u32 = @intCast(c.body.locals.len * lower.stride);
    if (base == math.maxInt(u32)) return error.TooManyLocals;
    const head = try b.createBlock();
    const exit = try b.createBlock();
    try b.writeVar(base, b.current_block, x.significand);
    try b.writeVar(base + 1, b.current_block, gap);
    try b.jump(head);
    b.switchToBlock(head);
    const r = try b.readVar(base, head);
    const n = try b.readVar(base + 1, head);
    // 53 significand bits leave 11 bits per division without losing
    // precision, even when the quotient itself overflows a float.
    const limit = try b.constU64(11);
    const count = try b.select(.u64, try b.cmp(.cmp_ult, n, limit), n, limit);
    const reduced = try b.urem(try b.shl(r, count), y.significand);
    const left = try b.sub(n, count);
    try b.writeVar(base, head, reduced);
    try b.writeVar(base + 1, head, left);
    try b.branch(try b.cmp(.cmp_ne, left, z), head, exit);
    b.switchToBlock(exit);
    // Split the scale so neither power of two underflows. The final
    // product may be subnormal and is still exactly representable.
    const mid = try b.lsr(y.exponent, try b.constU64(1));
    const rest = try b.add(try b.sub(y.exponent, mid), try b.constU64(1023 - 54 - 52));
    const amount = try b.constU64(52);
    const partial = try b.fmul(try b.convertFloat(reduced, .f64, false), try bits(b, try b.shl(mid, amount), .f64));
    const result = try b.fmul(partial, try bits(b, try b.shl(rest, amount), .f64));
    const absolute = try b.select(.u64, smaller, x.magnitude, try bits(b, result, .u64));
    const output = try b.select(.u64, invalid, try b.constU64(0x7ff8_0000_0000_0000), try b.bitOr(x.sign, absolute));
    return b.convertFloat(try bits(b, output, .f64), format, false);
}
