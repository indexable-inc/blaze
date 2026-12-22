const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const lower = @import("lower.zig");
const V = ssa.ValueId;
const B = ssa.SsaBuilder;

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

fn binary(c: *lower.Context, op: g.BinaryOp, left: g.Operand, right: g.Operand) !V {
    if (try c.operandType(left) != try c.operandType(right)) return error.FloatOperandMismatch;
    const x = try c.operand(left);
    const y = try c.operand(right);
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
        .rem => error.GapFloatRemainder,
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
        .binary => |x| if (kind(try c.operandType(x.lhs)) != null) return try binary(c, x.op, x.lhs, x.rhs),
        .unary => |x| if (to != null and x.op == .neg) return try c.b.fneg(try c.operand(x.value)),
        .cast => |x| {
            const src = try c.operandType(x.value);
            const from = kind(src);
            if (from == null and to == null) return null;
            if (x.kind == .transmute) {
                const width = if (from) |f| f.byteWidth() * 8 else (try lower.Integer.of(c.ts, src)).bits;
                const size = if (to) |f| f.byteWidth() * 8 else (try lower.Integer.of(c.ts, dest)).bits;
                if (width != size) return error.TransmuteSizeMismatch;
                return try bits(c.b, try c.operand(x.value), to orelse .u64);
            }
            const b = c.b;
            const v = try c.operand(x.value);
            if (x.kind == .float_to_float and from != null and to != null) return try b.convertFloat(v, to.?, false);
            if (x.kind == .int_to_float and to != null) {
                const int = try lower.Integer.of(c.ts, src);
                return try b.convertFloat(try int.extend(b, v), to.?, int.signed);
            }
            if (x.kind == .float_to_int and from != null) {
                if (dest == ty.Ty.bool or dest == ty.Ty.prim(.char)) return error.InvalidCastTarget;
                const int = try lower.Integer.of(c.ts, dest);
                const extended = try b.convertFloat(v, .f64, false);
                const raw = try b.convertFloat(extended, .u64, int.signed);
                if (int.bits == 64) return raw;
                const high = (@as(u64, 1) << @intCast(int.bits - @as(u8, @intFromBool(int.signed)))) - 1;
                const max = try b.constU64(high);
                const capped = try b.select(.u64, try b.cmp(if (int.signed) .cmp_lt else .cmp_ult, max, raw), max, raw);
                if (!int.signed) return capped;
                const min = try b.constU64(~high);
                return try int.narrow(b, try b.select(.u64, try b.cmp(.cmp_lt, raw, min), min, capped));
            }
            return error.GapFloatCast;
        },
        else => {},
    }
    if (to != null) return error.GapFloatRvalue;
    return null;
}
