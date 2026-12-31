//! The types of integers, by the numbers they hold.
const std = @import("std");
const ty = @import("ty.zig");

pub const Span = struct {
    lo: i130,
    end: i130,

    pub fn has(s: Span, v: i130) bool {
        return v >= s.lo and v < s.end;
    }

    /// The number in the span of a type of integers that has the low bits of `v`.
    pub fn wrap(s: Span, v: i130) i130 {
        // The span of `usize` is a little more than its numbers.
        const size = std.math.floorPowerOfTwo(i130, s.end - s.lo);
        const lo = if (s.lo < 0) -@divExact(size, 2) else 0;
        return lo + @mod(v - lo, size);
    }
};

/// `p` is not a word: `Types.fixed` says which type it is.
pub fn width(p: ty.Prim) u8 {
    return switch (p) {
        .u8, .i8 => 8,
        .u16, .i16 => 16,
        .u32, .i32 => 32,
        .u64, .i64 => 64,
        .u128, .i128 => 128,
        .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => 0,
        .usize, .isize => unreachable,
    };
}

/// The number that a literal writes, before any type holds it.
pub fn written(magnitude: u128, negated: bool) i130 {
    return if (negated) -@as(i130, magnitude) else magnitude;
}

/// A type of integers, by what its numbers are.
pub const Integer = struct {
    bits: u8,
    signed: bool,

    pub fn fits(k: Integer, magnitude: u128, negated: bool) bool {
        return span(k.bits, k.signed).has(written(magnitude, negated));
    }

    /// The number that is left of a written one in this many bits. The same for each that fits.
    pub fn wrapped(k: Integer, magnitude: u128, negated: bool) i130 {
        return span(k.bits, k.signed).wrap(written(magnitude, negated));
    }

    /// Its bits, with the sign in all above them.
    pub fn stored(k: Integer, magnitude: u128, negated: bool) u128 {
        return @truncate(@as(u130, @bitCast(k.wrapped(magnitude, negated))));
    }
};

pub fn integer(ts: ty.Types, t: ty.Ty) ?Integer {
    const k = ts.get(t);
    if (k == .arbitrary_int) return .{ .bits = k.arbitrary_int.value.bits, .signed = k.arbitrary_int.value.signed };
    if (k != .prim) return null;
    return switch (k.prim) {
        .u8, .u16, .u32, .u64, .u128, .usize => .{ .bits = width(ts.fixed(k.prim)), .signed = false },
        .i8, .i16, .i32, .i64, .i128, .isize => .{ .bits = width(ts.fixed(k.prim)), .signed = true },
        .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => null,
    };
}

const Constant = @FieldType(ty.Kind, "ct_int");

fn bitsOf(n: Constant) u128 {
    return @as(u128, n.w3) << 96 | @as(u128, n.w2) << 64 | @as(u128, n.w1) << 32 | n.w0;
}

/// The number that a constant is. What is no integer has its bits.
pub fn value(ts: ty.Types, n: Constant) i130 {
    const bits = bitsOf(n);
    return (integer(ts, n.ty) orelse return bits).wrapped(bits, false);
}

/// The numbers of so many bits.
pub fn span(bits: u8, signed: bool) Span {
    const n = @as(i130, 1) << @intCast(bits);
    return if (signed) .{ .lo = -@divExact(n, 2), .end = @divExact(n, 2) } else .{ .lo = 0, .end = n };
}
