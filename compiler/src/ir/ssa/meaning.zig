//! What each operation on words means. The rewriting rules are checked against it, and the interpreter runs on it.
const std = @import("std");
const ssa = @import("mod.zig");
const IrType = ssa.IrType;
const Op = ssa.Op;
const math = std.math;

/// What a binary integer operation means on each lane of words of type T.
/// Shift counts wrap at the width. A zero divisor is the caller's to refuse.
pub fn lanes(comptime T: type, comptime n: usize, comptime op: Op, a: @Vector(n, T), b: @Vector(n, T)) @Vector(n, T) {
    const w = @bitSizeOf(T);
    const V = @Vector(n, T);
    const S = @Vector(n, @Int(.signed, w));
    const count: @Vector(n, math.Log2Int(T)) = @truncate(b);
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
        inline .add,
        .sub,
        .mul,
        .umulh,
        .smulh,
        .adds_c,
        .subs_b,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .ror,
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        => |o| word(o, a, b),
        .ror32 => math.rotr(u32, @truncate(a), b % 32),
        inline .udiv, .urem => |o| if (b != 0) word(o, a, b) else null,
        .sdiv => if (b == 0 or (a == 1 << 63 and b == math.maxInt(u64))) null else word(.sdiv, a, b),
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
        .u64_to_f64 => if (to == .f32)
            @as(u32, @bitCast(@as(f32, @floatFromInt(bits))))
        else
            @bitCast(@as(f64, @floatFromInt(bits))),
        .i64_to_f64 => if (to == .f32)
            @as(u32, @bitCast(@as(f32, @floatFromInt(@as(i64, @bitCast(bits))))))
        else
            @bitCast(@as(f64, @floatFromInt(@as(i64, @bitCast(bits))))),
        .f64_to_u64 => blk: {
            const f: f64 = if (from == .f32) @as(f32, @bitCast(@as(u32, @truncate(bits)))) else @bitCast(bits);
            if (!math.isFinite(f) or f < 0 or f >= 18446744073709551616.0) return null;
            break :blk @intFromFloat(f);
        },
        .f64_to_i64 => blk: {
            const f: f64 = if (from == .f32) @as(f32, @bitCast(@as(u32, @truncate(bits)))) else @bitCast(bits);
            if (!math.isFinite(f) or f < -9223372036854775808.0 or f >= 9223372036854775808.0) return null;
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

/// What the vector operation that `aux` encodes gives, or null where nobody has written it down here. A word is the
/// first half of its operand or result, and an operation with one operand does not read `y`.
pub fn packet(aux: u32, x: [2]u64, y: [2]u64) ?[2]u64 {
    const op = ssa.VectorOp.decode(aux) orelse return null;
    if (op.immediate()) {
        const by = ssa.VectorOp.turn(aux).?;
        if (op == .vwindow) {
            const both: [32]u8 = @bitCast([4]u64{ x[0], x[1], y[0], y[1] });
            return @bitCast(both[by.by..][0..16].*);
        }
        return switch (by.width) {
            inline 8, 16, 32, 64 => |w| turned(@Int(.unsigned, w), op, x, @intCast(by.by)),
            else => null,
        };
    }
    return switch (op) {
        .vshl_u8x16 => shifted(u8, .left, x, y),
        .vshl_u16x8 => shifted(u16, .left, x, y),
        .vshl_u32x4 => shifted(u32, .left, x, y),
        .vshl_u64x2 => shifted(u64, .left, x, y),
        .vshr_u8x16 => shifted(u8, .right, x, y),
        .vshr_u16x8 => shifted(u16, .right, x, y),
        .vshr_u32x4 => shifted(u32, .right, x, y),
        .vshr_u64x2 => shifted(u64, .right, x, y),
        .vshr_i8x16 => shifted(i8, .right, x, y),
        .vshr_i16x8 => shifted(i16, .right, x, y),
        .vshr_i32x4 => shifted(i32, .right, x, y),
        .vshr_i64x2 => shifted(i64, .right, x, y),
        .veven_u8x16 => .{ even(u8, x), even(u8, y) },
        .veven_u16x8 => .{ even(u16, x), even(u16, y) },
        .veven_u32x4 => .{ even(u32, x), even(u32, y) },
        .vodd_u8x16 => .{ odd(u8, x), odd(u8, y) },
        .vodd_u16x8 => .{ odd(u16, x), odd(u16, y) },
        .vodd_u32x4 => .{ odd(u32, x), odd(u32, y) },
        inline .vpairs_u8x16, .vpairs_u16x8, .vpairs_u32x4 => |pairs| blk: {
            const T = switch (pairs) {
                .vpairs_u8x16 => u8,
                .vpairs_u16x8 => u16,
                else => u32,
            };
            break :blk @bitCast(split(T, .{ even(T, x), even(T, y) }) +% split(T, .{ odd(T, x), odd(T, y) }));
        },
        .vand128 => .{ x[0] & y[0], x[1] & y[1] },
        .vor128 => .{ x[0] | y[0], x[1] | y[1] },
        .vxor128 => .{ x[0] ^ y[0], x[1] ^ y[1] },
        .vadd_u8x16 => wrapping(u8, .add, x, y),
        .vadd_u16x8 => wrapping(u16, .add, x, y),
        .vadd_u32x4 => wrapping(u32, .add, x, y),
        .vadd_u64x2 => wrapping(u64, .add, x, y),
        .vsub_u8x16 => wrapping(u8, .sub, x, y),
        .vsub_u16x8 => wrapping(u16, .sub, x, y),
        .vsub_u32x4 => wrapping(u32, .sub, x, y),
        .vsub_u64x2 => wrapping(u64, .sub, x, y),
        .vmul_u8x16 => wrapping(u8, .mul, x, y),
        .vmul_u16x8 => wrapping(u16, .mul, x, y),
        .vmul_u32x4 => wrapping(u32, .mul, x, y),
        .vmul_u64x2 => wrapping(u64, .mul, x, y),
        .vadd_f32x4 => singles(.fadd, x, y),
        .vsub_f32x4 => singles(.fsub, x, y),
        .vmul_f32x4 => singles(.fmul, x, y),
        .vdiv_f32x4 => singles(.fdiv, x, y),
        .vadd_f64x2 => doubles(.fadd, x, y),
        .vsub_f64x2 => doubles(.fsub, x, y),
        .vmul_f64x2 => doubles(.fmul, x, y),
        .vdiv_f64x2 => doubles(.fdiv, x, y),
        .vqadd_u8x16 => @bitCast(split(u8, x) +| split(u8, y)),
        .vqadd_u16x8 => @bitCast(split(u16, x) +| split(u16, y)),
        .vqadd_i8x16 => @bitCast(split(i8, x) +| split(i8, y)),
        .vqadd_i16x8 => @bitCast(split(i16, x) +| split(i16, y)),
        .vqsub_u8x16 => @bitCast(split(u8, x) -| split(u8, y)),
        .vqsub_u16x8 => @bitCast(split(u16, x) -| split(u16, y)),
        .vqsub_i8x16 => @bitCast(split(i8, x) -| split(i8, y)),
        .vqsub_i16x8 => @bitCast(split(i16, x) -| split(i16, y)),
        .veq_u8x16 => ones(u8, split(u8, x) == split(u8, y)),
        .veq_u16x8 => ones(u16, split(u16, x) == split(u16, y)),
        .veq_u32x4 => ones(u32, split(u32, x) == split(u32, y)),
        .vgt_i8x16 => ones(u8, split(i8, x) > split(i8, y)),
        .vgt_i16x8 => ones(u16, split(i16, x) > split(i16, y)),
        .vgt_i32x4 => ones(u32, split(i32, x) > split(i32, y)),
        .vlow_u8x16 => interlaced(u8, x[0], y[0]),
        .vlow_u16x8 => interlaced(u16, x[0], y[0]),
        .vlow_u32x4 => interlaced(u32, x[0], y[0]),
        .vlow_u64x2 => .{ x[0], y[0] },
        .vhigh_u8x16 => interlaced(u8, x[1], y[1]),
        .vhigh_u16x8 => interlaced(u16, x[1], y[1]),
        .vhigh_u32x4 => interlaced(u32, x[1], y[1]),
        .vhigh_u64x2 => .{ x[1], y[1] },
        .vsplat64 => .{ x[0], x[0] },
        .vsplat32 => @splat(@as(u64, @as(u32, @truncate(x[0]))) * 0x0000_0001_0000_0001),
        .tbl => blk: {
            const table: [16]u8 = @bitCast(x);
            var out: [16]u8 = @bitCast(y);
            for (&out) |*byte| byte.* = if (byte.* < 16) table[byte.*] else 0;
            break :blk @bitCast(out);
        },
        .splat => @splat(@as(u64, @as(u8, @truncate(x[0]))) * 0x0101_0101_0101_0101),
        .shrn => if (y[0] == 0 or y[0] > 8) null else blk: {
            const by: @Vector(8, u4) = @splat(@intCast(y[0]));
            break :blk .{ @bitCast(@as(@Vector(8, u8), @truncate(split(u16, x) >> by))), 0 };
        },
        .vshuf_u32x4 => if (y[0] > 255) null else blk: {
            const in_lanes: [4]u32 = @bitCast(x);
            const imm: u8 = @intCast(y[0]);
            const out_lanes: [4]u32 = .{
                in_lanes[imm & 3],
                in_lanes[(imm >> 2) & 3],
                in_lanes[(imm >> 4) & 3],
                in_lanes[(imm >> 6) & 3],
            };
            break :blk @bitCast(out_lanes);
        },
        .vwords => .{ x[0], y[0] },
        .vword0 => .{ x[0], 0 },
        .vword1 => .{ x[1], 0 },
        .max => .{ @reduce(.Max, split(u8, x)), 0 },
        .min => .{ @reduce(.Min, split(u8, x)), 0 },
        .vmask_u8x16 => .{ @as(u16, @bitCast(split(i8, x) < @as(@Vector(16, i8), @splat(0)))), 0 },
        .vcnt128 => @bitCast(@as(@Vector(16, u8), @popCount(split(u8, x)))),
        .vsum_u64x2 => .{ x[0] +% x[1], 0 },
        .vsum_f64x2 => .{ binary(.fadd, x[0], x[1]).?, 0 },
        .vsum_u8x16 => .{ @reduce(.Add, @as(@Vector(16, u64), split(u8, x))), 0 },
        .vsum_u32x4 => .{ @reduce(.Add, @as(@Vector(4, u64), split(u32, x))), 0 },
        .vf32_to_f64_lo => blk: {
            const v: [4]u32 = @bitCast(x);
            break :blk .{
                unary(.float_resize, .f32, .f64, v[0]).?,
                unary(.float_resize, .f32, .f64, v[1]).?,
            };
        },
        .vf32_to_f64_hi => blk: {
            const v: [4]u32 = @bitCast(x);
            break :blk .{
                unary(.float_resize, .f32, .f64, v[2]).?,
                unary(.float_resize, .f32, .f64, v[3]).?,
            };
        },
        else => null,
    };
}

/// The number of bits comes modulo the width.
fn shifted(comptime T: type, way: enum { left, right }, x: [2]u64, y: [2]u64) [2]u64 {
    const by: @Vector(16 / @sizeOf(T), math.Log2Int(T)) = @truncate(@as(
        @Vector(16 / @sizeOf(T), @Int(.unsigned, @bitSizeOf(T))),
        @bitCast(y),
    ));
    return @bitCast(if (way == .left) split(T, x) << by else split(T, x) >> by);
}

fn turned(comptime T: type, op: ssa.VectorOp, x: [2]u64, by: math.Log2Int(T)) ?[2]u64 {
    const V = @Vector(16 / @sizeOf(T), math.Log2Int(T));
    const n: V = @splat(by);
    const v = split(T, x);
    return switch (op) {
        .vshli => @bitCast(v << n),
        .vshri => @bitCast(v >> n),
        .vsari => @bitCast(split(@Int(.signed, @bitSizeOf(T)), x) >> n),
        .vroli => @bitCast(v << n | v >> @as(V, @splat(@intCast(@bitSizeOf(T) - @as(u8, by))))),
        else => null,
    };
}

fn split(comptime T: type, x: [2]u64) @Vector(16 / @sizeOf(T), T) {
    return @bitCast(x);
}

fn wrapping(comptime T: type, comptime op: Op, x: [2]u64, y: [2]u64) [2]u64 {
    return @bitCast(lanes(T, 16 / @sizeOf(T), op, split(T, x), split(T, y)));
}

fn singles(comptime op: Op, x: [2]u64, y: [2]u64) [2]u64 {
    const a: [4]u32 = @bitCast(x);
    const b: [4]u32 = @bitCast(y);
    var out: [4]u32 = undefined;
    for (0..4) |k| out[k] = @truncate(typed(op, .f32, a[k], b[k]).?);
    return @bitCast(out);
}

fn doubles(comptime op: Op, x: [2]u64, y: [2]u64) [2]u64 {
    return .{ binary(op, x[0], y[0]).?, binary(op, x[1], y[1]).? };
}

fn ones(comptime T: type, yes: @Vector(16 / @sizeOf(T), bool)) [2]u64 {
    const V = @Vector(16 / @sizeOf(T), T);
    return @bitCast(@select(T, yes, @as(V, @splat(math.maxInt(T))), @as(V, @splat(0))));
}

fn even(comptime T: type, x: [2]u64) u64 {
    const V = @Vector(8 / @sizeOf(T), T);
    return @bitCast(@as(V, @truncate(split(@Int(.unsigned, 2 * @bitSizeOf(T)), x))));
}

fn odd(comptime T: type, x: [2]u64) u64 {
    const Wide = @Int(.unsigned, 2 * @bitSizeOf(T));
    return even(T, @bitCast(split(Wide, x) >> @splat(@bitSizeOf(T))));
}

fn interlaced(comptime T: type, x: u64, y: u64) [2]u64 {
    const V = @Vector(8 / @sizeOf(T), T);
    return @bitCast(std.simd.interlace(.{ @as(V, @bitCast(x)), @as(V, @bitCast(y)) }));
}
