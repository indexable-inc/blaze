//! Keep f32 operations at source precision. Only widen to f64 for integer
//! conversion, where every f32 is exact and the u128 bound is finite.
const std = @import("std");
const graph = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");

pub const Float = enum {
    single,
    double,

    pub fn of(t: ty.Ty) ?Float {
        if (t == ty.Ty.prim(.f32)) return .single;
        if (t == ty.Ty.prim(.f64)) return .double;
        return null;
    }

    pub fn bytes(self: Float) u8 {
        return switch (self) {
            .single => 4,
            .double => 8,
        };
    }

    pub fn negate(self: Float, value: u128) u128 {
        return value ^ (@as(u128, 1) << @intCast(self.bytes() * 8 - 1));
    }

    pub fn binary(self: Float, op: graph.BinaryOp, x: u128, y: u128, dest: ty.Ty) !u128 {
        return switch (self) {
            .single => compute(f32, op, x, y, dest),
            .double => compute(f64, op, x, y, dest),
        };
    }

    pub fn convert(self: Float, bits: u128, to: Float) u128 {
        if (self == to) return bits;
        return switch (self) {
            .single => encode(@as(f64, decode(f32, bits))),
            .double => encode(@as(f32, @floatCast(decode(f64, bits)))),
        };
    }

    pub fn fromInt(self: Float, extended: u128, signed: bool) u128 {
        return switch (self) {
            .single => encode(fromInteger(f32, extended, signed)),
            .double => encode(fromInteger(f64, extended, signed)),
        };
    }

    pub fn toInt(self: Float, bits: u128, width: u8, signed: bool) !u128 {
        const x: f64 = switch (self) {
            .single => decode(f32, bits),
            .double => decode(f64, bits),
        };
        if (std.math.isNan(x)) return 0;
        switch (width) {
            inline 1, 2, 4, 8, 16 => |n| {
                if (signed) return saturate(@Int(.signed, 8 * n), x);
                return saturate(@Int(.unsigned, 8 * n), x);
            },
            else => return error.InvalidIntegerWidth,
        }
    }
};

fn fromInteger(comptime F: type, value: u128, signed: bool) F {
    return if (signed) @floatFromInt(@as(i128, @bitCast(value))) else @floatFromInt(value);
}

fn saturate(comptime T: type, x: f64) u128 {
    const low = std.math.minInt(T);
    const high = std.math.maxInt(T);
    // A rounded high bound is the next power of two, so no representable
    // out-of-range input below it can reach @intFromFloat.
    const value: T = if (x <= @as(f64, @floatFromInt(low)))
        low
    else if (x >= @as(f64, @floatFromInt(high)))
        high
    else
        @intFromFloat(x);
    return @as(@Int(.unsigned, @bitSizeOf(T)), @bitCast(value));
}

fn decode(comptime F: type, bits: u128) F {
    return @bitCast(@as(@Int(.unsigned, @bitSizeOf(F)), @truncate(bits)));
}

fn encode(x: anytype) u128 {
    return @as(@Int(.unsigned, @bitSizeOf(@TypeOf(x))), @bitCast(x));
}

fn compute(comptime F: type, op: graph.BinaryOp, a: u128, b: u128, dest: ty.Ty) !u128 {
    const x = decode(F, a);
    const y = decode(F, b);
    switch (op) {
        .eq, .ne, .lt, .le, .gt, .ge => if (dest != ty.Ty.bool) return error.InvalidComparisonType,
        .add, .sub, .mul, .div, .rem => if (dest != ty.Ty.prim(if (F == f32) .f32 else .f64)) return error.InvalidFloatType,
        .cmp => return error.GapThreeWayComparison,
        .bit_and, .bit_or, .bit_xor, .shl, .shr, .offset => return error.InvalidFloatOperation,
    }
    return switch (op) {
        .add => encode(x + y),
        .sub => encode(x - y),
        .mul => encode(x * y),
        .div => encode(x / y),
        .rem => encode(if (y == 0 or std.math.isInf(x)) std.math.nan(F) else @rem(x, @abs(y))),
        .eq => @intFromBool(x == y),
        .ne => @intFromBool(x != y),
        .lt => @intFromBool(x < y),
        .le => @intFromBool(x <= y),
        .gt => @intFromBool(x > y),
        .ge => @intFromBool(x >= y),
        .cmp, .bit_and, .bit_or, .bit_xor, .shl, .shr, .offset => unreachable,
    };
}

test "rust.code.eval floats preserve signs and saturate integer casts" {
    const t = std.testing;
    inline for (.{ f32, f64 }) |F| {
        const term = ty.Ty.prim(if (F == f32) .f32 else .f64);
        const float = Float.of(term).?;
        const nan = encode(std.math.nan(F));
        const inf = encode(std.math.inf(F));
        const zero = encode(@as(F, 0));
        const negative = encode(@as(F, -3.75));
        try t.expectEqual(0, try float.toInt(nan, 16, true));
        try t.expectEqual(0, try float.toInt(negative, 8, false));
        try t.expectEqual(253, try float.toInt(negative, 1, true));
        try t.expectEqual(std.math.maxInt(u128), try float.toInt(inf, 16, false));
        try t.expectEqual(@as(u128, 1) << 127, try float.toInt(float.negate(inf), 16, true));
        try t.expectEqual(1, try float.binary(.ne, nan, nan, .bool));
        try t.expectEqual(0, try float.binary(.le, nan, zero, .bool));
        try t.expectEqual(float.negate(inf), try float.binary(.div, negative, zero, term));
        try t.expectEqual(encode(@as(F, -1.75)), try float.binary(.rem, negative, encode(@as(F, -2)), term));
        try t.expect(std.math.isNan(decode(F, try float.binary(.rem, negative, zero, term))));
        try t.expectEqual(encode(@as(F, -1)), float.fromInt(std.math.maxInt(u128), true));
    }
}
