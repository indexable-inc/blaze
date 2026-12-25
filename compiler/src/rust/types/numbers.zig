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

/// `p` is a type of integers and not a word: `Types.fixed` says which type a word is.
fn width(p: ty.Prim) u8 {
    return switch (p) {
        .u8, .i8 => 8,
        .u16, .i16 => 16,
        .u32, .i32 => 32,
        .u64, .i64 => 64,
        .u128, .i128 => 128,
        .usize, .isize, .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => unreachable,
    };
}

/// A type of integers, by what its numbers are.
pub const Integer = struct {
    bits: u8,
    signed: bool,

    pub fn range(k: Integer) Span {
        return span(k.bits, k.signed);
    }

    pub fn fits(k: Integer, magnitude: u128, negated: bool) bool {
        return k.range().has(if (negated) -@as(i130, magnitude) else magnitude);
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

pub const Constant = @FieldType(ty.Kind, "ct_int");

pub fn bitsOf(n: Constant) u128 {
    return @as(u128, n.w3) << 96 | @as(u128, n.w2) << 64 | @as(u128, n.w1) << 32 | n.w0;
}

/// The one term of a number. For an integer type only the low bits of `given` count, as many as the type has, and its
/// sign fills all bits above them.
pub fn integerTerm(ts: ty.Types, t: ty.Ty, given: u128) !ty.Const {
    const bits: u128 = @truncate(@as(u130, @bitCast(number(ts, t, given))));
    return ts.make(.{ .ct_int = .{
        .ty = t,
        .w0 = @truncate(bits),
        .w1 = @truncate(bits >> 32),
        .w2 = @truncate(bits >> 64),
        .w3 = @truncate(bits >> 96),
    } });
}

/// The number that these bits are in type `t`. For a type that is not of integers, that of the bits alone.
pub fn number(ts: ty.Types, t: ty.Ty, bits: u128) i130 {
    return if (integer(ts, ts.bare(t))) |k| k.range().wrap(bits) else bits;
}

/// As `number`, without the sign: zeros stand above the bits that the type has.
pub fn low(ts: ty.Types, t: ty.Ty, bits: u128) u128 {
    const k = integer(ts, ts.bare(t)) orelse return bits;
    return bits & @as(u128, std.math.maxInt(u128)) >> @intCast(128 - k.bits);
}

/// The number that a constant is.
pub fn value(ts: ty.Types, n: Constant) i130 {
    return number(ts, n.ty, bitsOf(n));
}

/// The numbers of so many bits.
pub fn span(bits: u8, signed: bool) Span {
    const n = @as(i130, 1) << @intCast(bits);
    return if (signed) .{ .lo = -@divExact(n, 2), .end = @divExact(n, 2) } else .{ .lo = 0, .end = n };
}
