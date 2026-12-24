//! What each operation on words means. The rewriting rules are checked against it, and the interpreter runs on it.
const std = @import("std");
const ssa = @import("mod.zig");
const IrType = ssa.IrType;
const Op = ssa.Op;

/// What a binary integer operation means on each lane of words of type T.
/// Shift counts wrap at the width. A zero divisor is the caller's to refuse.
pub fn lanes(comptime T: type, comptime n: usize, comptime op: Op, a: @Vector(n, T), b: @Vector(n, T)) @Vector(n, T) {
    const w = @bitSizeOf(T);
    const V = @Vector(n, T);
    const S = @Vector(n, @Int(.signed, w));
    const count: @Vector(n, std.math.Log2Int(T)) = @truncate(b);
    const yes: V = @splat(1);
    const no: V = @splat(0);
    const sa: S = @bitCast(a);
    const sb: S = @bitCast(b);
    return switch (op) {
        .add => a +% b,
        .sub => a -% b,
        .mul => a *% b,
        .smulh => blk: {
            const D = @Vector(n, @Int(.signed, 2 * w));
            const high: S = @truncate((@as(D, sa) * @as(D, sb)) >> @splat(w));
            break :blk @bitCast(high);
        },
        .umulh => blk: {
            const D = @Vector(n, @Int(.unsigned, 2 * w));
            break :blk @truncate((@as(D, a) * @as(D, b)) >> @splat(w));
        },
        .adds_c => @select(T, a +% b < a, yes, no),
        .subs_b, .cmp_ult => @select(T, a < b, yes, no),
        .udiv => a / b,
        .sdiv => @bitCast(@divTrunc(sa, sb)),
        .urem => a % b,
        .bit_and => a & b,
        .bit_or => a | b,
        .bit_xor => a ^ b,
        .shl => a << count,
        .lsr => a >> count,
        .asr => @bitCast(sa >> count),
        .ror => (a >> count) | (a << (-%count)),
        .cmp_eq => @select(T, a == b, yes, no),
        .cmp_ne => @select(T, a != b, yes, no),
        .cmp_lt => @select(T, sa < sb, yes, no),
        .cmp_le => @select(T, sa <= sb, yes, no),
        .cmp_ule => @select(T, a <= b, yes, no),
        else => @compileError("no integer meaning: " ++ @tagName(op)),
    };
}

/// Null for a zero divisor, a quotient that does not fit, and anything that is not a binary operation.
pub fn binary(op: Op, a: u64, b: u64) ?u64 {
    return switch (op) {
        inline .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .ror, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => |o| word(o, a, b),
        .ror32 => std.math.rotr(u32, @truncate(a), b % 32),
        inline .udiv, .urem => |o| if (b != 0) word(o, a, b) else null,
        .sdiv => if (b == 0 or (a == 1 << 63 and b == std.math.maxInt(u64))) null else word(.sdiv, a, b),
        .fadd => @bitCast(@as(f64, @bitCast(a)) + @as(f64, @bitCast(b))),
        .fsub => @bitCast(@as(f64, @bitCast(a)) - @as(f64, @bitCast(b))),
        .fmul => @bitCast(@as(f64, @bitCast(a)) * @as(f64, @bitCast(b))),
        .fdiv => @bitCast(@as(f64, @bitCast(a)) / @as(f64, @bitCast(b))),
        .fcmp_eq => @intFromBool(@as(f64, @bitCast(a)) == @as(f64, @bitCast(b))),
        .fcmp_ne => @intFromBool(@as(f64, @bitCast(a)) != @as(f64, @bitCast(b))),
        .fcmp_lt => @intFromBool(@as(f64, @bitCast(a)) < @as(f64, @bitCast(b))),
        .fcmp_le => @intFromBool(@as(f64, @bitCast(a)) <= @as(f64, @bitCast(b))),
        else => null,
    };
}

fn word(comptime op: Op, a: u64, b: u64) u64 {
    return lanes(u64, 1, op, .{a}, .{b})[0];
}

/// A binary operation on operands of type `ty`. The upper half of a register that holds an f32 is not read.
pub fn typed(op: Op, ty: IrType, a: u64, b: u64) ?u64 {
    if (ty != .f32) return binary(op, a, b);
    const x: f32 = @bitCast(@as(u32, @truncate(a)));
    const y: f32 = @bitCast(@as(u32, @truncate(b)));
    return switch (op) {
        .fadd => @as(u32, @bitCast(x + y)),
        .fsub => @as(u32, @bitCast(x - y)),
        .fmul => @as(u32, @bitCast(x * y)),
        .fdiv => @as(u32, @bitCast(x / y)),
        .fcmp_eq => @intFromBool(x == y),
        .fcmp_ne => @intFromBool(x != y),
        .fcmp_lt => @intFromBool(x < y),
        .fcmp_le => @intFromBool(x <= y),
        else => null,
    };
}

/// A conversion or a unary operation from `from` to `to`. Null where Rust would saturate and the backends differ.
pub fn unary(op: Op, from: IrType, to: IrType, bits: u64) ?u64 {
    return switch (op) {
        .reinterpret => if (from == .f32 or to == .f32) (bits & 0xffffffff) else bits,
        .fneg => if (to == .f32) (bits ^ 0x8000_0000) & 0xffffffff else bits ^ (@as(u64, 1) << 63),
        // The machines differ in the sign of the NaN that a negative number gives.
        .fsqrt => if (to == .f32) blk: {
            const x: f32 = @bitCast(@as(u32, @truncate(bits)));
            break :blk if (x >= 0) @as(u32, @bitCast(@sqrt(x))) else null;
        } else blk: {
            const x: f64 = @bitCast(bits);
            break :blk if (x >= 0) @bitCast(@sqrt(x)) else null;
        },
        .u64_to_f64 => if (to == .f32) @as(u32, @bitCast(@as(f32, @floatFromInt(bits)))) else @bitCast(@as(f64, @floatFromInt(bits))),
        .i64_to_f64 => if (to == .f32) @as(u32, @bitCast(@as(f32, @floatFromInt(@as(i64, @bitCast(bits)))))) else @bitCast(@as(f64, @floatFromInt(@as(i64, @bitCast(bits))))),
        .f64_to_u64 => blk: {
            const f: f64 = if (from == .f32) @as(f32, @bitCast(@as(u32, @truncate(bits)))) else @bitCast(bits);
            if (!std.math.isFinite(f) or f < 0 or f >= 18446744073709551616.0) return null;
            break :blk @intFromFloat(f);
        },
        .f64_to_i64 => blk: {
            const f: f64 = if (from == .f32) @as(f32, @bitCast(@as(u32, @truncate(bits)))) else @bitCast(bits);
            if (!std.math.isFinite(f) or f < -9223372036854775808.0 or f >= 9223372036854775808.0) return null;
            break :blk @bitCast(@as(i64, @intFromFloat(f)));
        },
        .float_resize => switch (from) {
            .u16 => switch (to) {
                .f32 => @as(u32, @bitCast(@as(f32, @floatCast(@as(f16, @bitCast(@as(u16, @truncate(bits)))))))),
                .f64 => @bitCast(@as(f64, @floatCast(@as(f16, @bitCast(@as(u16, @truncate(bits))))))),
                else => return null,
            },
            .f32 => switch (to) {
                .f64 => @bitCast(@as(f64, @floatCast(@as(f32, @bitCast(@as(u32, @truncate(bits))))))),
                .u16 => @as(u16, @bitCast(@as(f16, @floatCast(@as(f32, @bitCast(@as(u32, @truncate(bits)))))))),
                else => return null,
            },
            .f64 => switch (to) {
                .f32 => @as(u32, @bitCast(@as(f32, @floatCast(@as(f64, @bitCast(bits)))))),
                .u16 => @as(u16, @bitCast(@as(f16, @floatCast(@as(f64, @bitCast(bits)))))),
                else => return null,
            },
            else => return null,
        },
        else => return null,
    };
}
