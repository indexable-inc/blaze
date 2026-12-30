//! The types of integers, by the numbers they hold, and the terms that constants of them are.
const std = @import("std");
const ty = @import("ty.zig");
const assert = std.debug.assert;

pub const Span = struct {
    lo: i130,
    end: i130,

    pub fn has(s: Span, v: i130) bool {
        return v >= s.lo and v < s.end;
    }
};

/// A type of integers, by what its numbers are.
pub const Integer = struct {
    bits: u8,
    signed: bool,

    pub fn range(k: Integer) Span {
        const n = @as(i130, 1) << @intCast(k.bits);
        return if (k.signed) .{ .lo = -@divExact(n, 2), .end = @divExact(n, 2) } else .{ .lo = 0, .end = n };
    }

    /// The number of this type that has the low bits of `v`.
    pub fn wrap(k: Integer, v: i130) i130 {
        const all = k.range();
        return all.lo + @mod(v - all.lo, all.end - all.lo);
    }

    pub fn fits(k: Integer, magnitude: u128, negated: bool) bool {
        return k.range().has(if (negated) -@as(i130, magnitude) else magnitude);
    }
};

/// Null for a type that is not one of integers. A pattern type is not one itself, but `ts.bare` of it can be.
pub fn integer(ts: ty.Types, t: ty.Ty) ?Integer {
    return switch (ts.get(t)) {
        .arbitrary_int => |x| .{ .bits = x.value.bits, .signed = x.value.signed },
        .prim => |p| ofPrim(p, ts.word()),
        else => null,
    };
}

/// `word`: the bytes of a pointer.
pub fn ofPrim(p: ty.Prim, word: u8) ?Integer {
    return switch (p.fixed(word)) {
        .u8 => .{ .bits = 8, .signed = false },
        .u16 => .{ .bits = 16, .signed = false },
        .u32 => .{ .bits = 32, .signed = false },
        .u64 => .{ .bits = 64, .signed = false },
        .u128 => .{ .bits = 128, .signed = false },
        .i8 => .{ .bits = 8, .signed = true },
        .i16 => .{ .bits = 16, .signed = true },
        .i32 => .{ .bits = 32, .signed = true },
        .i64 => .{ .bits = 64, .signed = true },
        .i128 => .{ .bits = 128, .signed = true },
        .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => null,
        .usize, .isize => unreachable,
    };
}

const Constant = @FieldType(ty.Kind, "ct_int");

/// A number in 128 bits, one below zero as two's complement.
pub fn bitsFrom(n: i130) u128 {
    return @truncate(@as(u130, @bitCast(n)));
}

pub fn bitsOf(n: Constant) u128 {
    return @as(u128, n.w3) << 96 | @as(u128, n.w2) << 64 | @as(u128, n.w1) << 32 | n.w0;
}

/// The one term of a number. For an integer type only the low bits of `given` count, as many as the type has, and its
/// sign fills all bits above them.
pub fn integerTerm(ts: ty.Types, t: ty.Ty, given: u128) !ty.Const {
    const bits = bitsFrom(numberOf(ts, t, given));
    return ts.make(.{ .ct_int = .{
        .ty = t,
        .w0 = @truncate(bits),
        .w1 = @truncate(bits >> 32),
        .w2 = @truncate(bits >> 64),
        .w3 = @truncate(bits >> 96),
    } });
}

/// The number that these bits are in type `t`. For a type that is not of integers, that of the bits alone.
pub fn numberOf(ts: ty.Types, t: ty.Ty, bits: u128) i130 {
    return if (integer(ts, ts.bare(t))) |k| k.wrap(bits) else bits;
}

/// As `numberOf`, without the sign: zeros stand above the bits that the type has.
pub fn lowBits(ts: ty.Types, t: ty.Ty, bits: u128) u128 {
    const k = integer(ts, ts.bare(t)) orelse return bits;
    return bits & @as(u128, std.math.maxInt(u128)) >> @intCast(128 - k.bits);
}

/// The number that a constant is.
pub fn value(ts: ty.Types, n: Constant) i130 {
    const found = numberOf(ts, n.ty, bitsOf(n));
    // Two terms of one number would be two types where they are arguments, so each comes from `integerTerm`.
    assert(bitsFrom(found) == bitsOf(n));
    return found;
}
