//! The types of integers, by the numbers they hold, and the terms that constants of them are.
const std = @import("std");
const ty = @import("ty.zig");
const assert = std.debug.assert;
const math = std.math;

pub const Span = struct {
    lo: i130,
    end: i130,

    pub fn last(s: Span) i130 {
        return s.end - 1;
    }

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

pub fn signed(ts: ty.Types, t: ty.Ty) bool {
    return if (integer(ts, t)) |k| k.signed else false;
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
pub fn twosComplement(n: i130) u128 {
    return @truncate(@as(u130, @bitCast(n)));
}

pub fn bitsOf(n: Constant) u128 {
    return @as(u128, n.w3) << 96 | @as(u128, n.w2) << 64 | @as(u128, n.w1) << 32 | n.w0;
}

/// The one term of a number. For an integer type only the low bits of `given` count, as many as the type has, and its
/// sign fills all bits above them.
pub fn integerTerm(ts: ty.Types, t: ty.Ty, given: u128) !ty.Const {
    const bits = twosComplement(numberOf(ts, t, given));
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
    return bits & @as(u128, math.maxInt(u128)) >> @intCast(128 - k.bits);
}

/// The number that a constant is.
pub fn value(ts: ty.Types, n: Constant) i130 {
    const found = numberOf(ts, n.ty, bitsOf(n));
    // Two terms of one number would be two types where they are arguments, so each comes from `integerTerm`.
    assert(twosComplement(found) == bitsOf(n));
    return found;
}

test "rust.types a number of each width wraps, fits and becomes one term" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const signed24 = try ts.make(.{ .arbitrary_int = .{ .value = .{ .bits = 24, .signed = true } } });
    const all = math.maxInt(u128);
    const Case = struct { t: ty.Ty, bits: u128, number: i130, low: u128 };
    for ([_]Case{
        .{ .t = .prim(.i8), .bits = 127, .number = 127, .low = 127 },
        .{ .t = .prim(.i8), .bits = 128, .number = -128, .low = 128 },
        .{ .t = .prim(.i8), .bits = all, .number = -1, .low = 255 },
        .{ .t = .prim(.u8), .bits = 0x1ff, .number = 255, .low = 255 },
        .{ .t = .prim(.i16), .bits = 0x1_8000, .number = -0x8000, .low = 0x8000 },
        .{ .t = signed24, .bits = 0x80_0000, .number = -0x80_0000, .low = 0x80_0000 },
        .{ .t = .prim(.u32), .bits = 0x1_ffff_ffff, .number = 0xffff_ffff, .low = 0xffff_ffff },
        .{ .t = .prim(.usize), .bits = 0x1_0000_0000_0000_0005, .number = 5, .low = 5 },
        .{ .t = .prim(.isize), .bits = 1 << 63, .number = math.minInt(i64), .low = 1 << 63 },
        .{ .t = .prim(.i128), .bits = 1 << 127, .number = math.minInt(i128), .low = 1 << 127 },
        .{ .t = .prim(.i128), .bits = all, .number = -1, .low = all },
        .{ .t = .prim(.u128), .bits = all, .number = all, .low = all },
        // A pattern type holds the numbers of the type below it. What is no integer keeps its bits.
        .{
            .t = try ts.make(.{ .pattern = .{ .ty = .prim(.isize), .kind = .non_null } }),
            .bits = all,
            .number = -1,
            .low = math.maxInt(u64),
        },
        .{ .t = .bool, .bits = 1, .number = 1, .low = 1 },
    }) |case| {
        try t.expectEqual(case.number, numberOf(ts, case.t, case.bits));
        try t.expectEqual(case.low, lowBits(ts, case.t, case.bits));
        const term = try integerTerm(ts, case.t, case.bits);
        try t.expectEqual(case.number, value(ts, ts.get(term).ct_int));
        // However the bits above the type's are set, it is one term.
        try t.expectEqual(term, try integerTerm(ts, case.t, case.low));
    }
    for ([_]struct { ty.Prim, u128, u128 }{
        .{ .i8, 127, 128 },
        .{ .u8, 255, 0 },
        .{ .isize, math.maxInt(i64), 1 << 63 },
        .{ .i128, math.maxInt(i128), 1 << 127 },
        .{ .u128, all, 0 },
    }) |case| {
        const p, const most, const least = case;
        const k = ofPrim(p, 8).?;
        try t.expect(k.fits(most, false) and k.fits(least, true));
        try t.expect(!k.fits(least + 1, true) and (most == all or !k.fits(most + 1, false)));
    }
}
