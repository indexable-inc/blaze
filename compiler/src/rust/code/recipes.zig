//! What one lane of each vector operation is, in steps that a machine gives. There are two machines. `mono/vectors.zig`
//! writes the steps for each lane on the graph, where the constant evaluator reads them; `registers.zig` writes them
//! once for all lanes of a register. So an operation has one meaning, and it has a native form exactly where every
//! step of its recipe has one: nobody keeps a list of such operations.
//!
//! A machine has values `V` and the steps `lit`, `bin`, `cast`, `same`, `mask`, `negate` and `bits`. A comparison is a
//! `bin` whose result is a `bool`. `same` reads the bits as another type, `mask` is all ones where a `bool` holds.
const std = @import("std");
const ty = @import("../types/ty.zig");
const T = ty.Term;
const Op = @import("lanes.zig").Op;

pub const Kind = enum { signed, unsigned, float, other };

/// A scalar: the type of a lane.
pub const Lane = struct {
    t: T,
    kind: Kind,
    /// Bytes.
    width: u32,

    pub fn of(ts: ty.Types, t: T, width: u32) Lane {
        return .{ .t = t, .width = width, .kind = kindOf(ts, t) };
    }
};

pub fn kindOf(ts: ty.Types, t: T) Kind {
    if (ts.tag(t) != .prim) return .other;
    return switch (ts.get(t).prim) {
        .u8, .u16, .u32, .u64, .u128, .usize => .unsigned,
        .i8, .i16, .i32, .i64, .i128, .isize => .signed,
        .f16, .f32, .f64, .f128 => .float,
        .bool, .char, .str, .never => .other,
    };
}

pub fn integer(width: u32, signed: bool) !T {
    return switch (width) {
        1 => .prim(if (signed) .i8 else .u8),
        2 => .prim(if (signed) .i16 else .u16),
        4 => .prim(if (signed) .i32 else .u32),
        8 => .prim(if (signed) .i64 else .u64),
        else => error.GapVectorLane,
    };
}

pub fn Recipes(comptime M: type) type {
    return struct {
        m: M,

        const L = @This();
        const V = M.V;

        /// One lane of the result, whose type is `out`. `in` are the lanes of the operands. The first has the type
        /// `from`; those of `select` after its mask have the type `out`, all others that of the first.
        pub fn lane(l: L, op: Op, from: Lane, out: Lane, in: []const V) !V {
            const m = l.m;
            const x = in[0];
            const y = if (in.len > 1) in[1] else x;
            switch (op) {
                .binary => |b| return m.bin(from.t, b, x, y),
                .compare => |b| return m.mask(out.t, try m.bin(T.bool, b, x, y)),
                .bits => |b| {
                    if (from.kind != .signed and from.kind != .unsigned) return error.InvalidVector;
                    return m.bits(b, from.t, out.t, x, y);
                },
                .neg => return m.negate(from.t, x),
                .abs => {
                    if (from.kind != .float) return error.InvalidVector;
                    const word = try integer(from.width, false);
                    const sign = @as(u128, 1) << @intCast(from.width * 8 - 1);
                    return m.same(from.t, try m.bin(word, .bit_and, try m.same(word, x), try m.lit(word, sign - 1)));
                },
                .round => |f| return l.round(f, from, x),
                .number => |n| {
                    if (from.kind != .float) return error.InvalidVector;
                    const nan = try m.bin(T.bool, .ne, y, y);
                    const first = try m.bin(T.bool, if (n == .min) .lt else .gt, x, y);
                    return l.choose(from, try m.bin(T.bool, .bit_or, nan, first), x, y);
                },
                .cast => return m.cast(from.t, out.t, x),
                .select => return l.choose(out, try m.bin(T.bool, .ne, x, try m.lit(from.t, 0)), y, in[2]),
                .fused => |f| return l.fused(f == .exact, from, x, y, in[2]),
                .funnel => |f| return l.funnel(f == .left, from, x, y, in[2]),
                .sqrt => return error.GapVectorSqrt,
                .shuffle,
                .splat,
                .extract,
                .insert,
                .select_bits,
                .bitmask,
                .memory,
                .fold,
                => return error.InvalidVector,
            }
        }

        /// Two lanes of a reduction as one.
        pub fn join(l: L, op: Op.Fold, t: Lane, x: V, y: V) !V {
            return switch (op) {
                .add, .add_ordered => l.m.bin(t.t, .add, x, y),
                .mul, .mul_ordered => l.m.bin(t.t, .mul, x, y),
                .bit_and => l.m.bin(t.t, .bit_and, x, y),
                .bit_or => l.m.bin(t.t, .bit_or, x, y),
                .bit_xor => l.m.bin(t.t, .bit_xor, x, y),
                // The library's float minimum ignores one NaN, which a comparison does not.
                .min, .max => if (t.kind == .float)
                    error.GapVectorReduction
                else
                    l.choose(t, try l.m.bin(T.bool, .lt, x, y), if (op == .min) x else y, if (op == .min) y else x),
                .all => l.m.bin(T.bool, .bit_and, x, y),
                .any => l.m.bin(T.bool, .bit_or, x, y),
            };
        }

        /// What `all` and `any` ask of a lane.
        pub fn holds(l: L, t: Lane, x: V) !V {
            return l.m.bin(T.bool, .ne, x, try l.m.lit(t.t, 0));
        }

        pub fn choose(l: L, t: Lane, cond: V, x: V, y: V) !V {
            const m = l.m;
            const word = try integer(t.width, false);
            const all = try m.mask(word, cond);
            const a = if (t.t == word) x else try m.same(word, x);
            const b = if (t.t == word) y else try m.same(word, y);
            const picked = try m.bin(
                word,
                .bit_xor,
                b,
                try m.bin(word, .bit_and, all, try m.bin(word, .bit_xor, a, b)),
            );
            return if (t.t == word) picked else m.same(t.t, picked);
        }

        fn float(s: Lane) !struct { word: T, count: T, digits: u7, one: u128 } {
            if (s.kind != .float) return error.InvalidVector;
            return switch (s.width) {
                2 => .{
                    .word = .prim(.u16),
                    .count = .prim(.i16),
                    .digits = 10,
                    .one = @as(u16, @bitCast(@as(f16, 1))),
                },
                4 => .{
                    .word = .prim(.u32),
                    .count = .prim(.i32),
                    .digits = 23,
                    .one = @as(u32, @bitCast(@as(f32, 1))),
                },
                8 => .{
                    .word = .prim(.u64),
                    .count = .prim(.i64),
                    .digits = 52,
                    .one = @as(u64, @bitCast(@as(f64, 1))),
                },
                else => error.GapVectorRounding,
            };
        }

        /// From `2^digits` on, every float is whole, and a NaN is not below it: such a lane stays as it is.
        /// The sign is put back last, because -0.5 rounds to -0.0.
        fn round(l: L, op: Op.Round, s: Lane, x: V) !V {
            const m = l.m;
            const t = s.t;
            const f = try float(s);
            const top = @as(u128, 1) << @intCast(s.width * 8 - 1);
            const word = try m.same(f.word, x);
            const sign = try m.bin(f.word, .bit_and, word, try m.lit(f.word, top));
            const size = try m.same(t, try m.bin(f.word, .bit_and, word, try m.lit(f.word, top - 1)));
            const limit = try m.same(t, try m.lit(f.word, f.one + (@as(u128, f.digits) << f.digits)));
            const whole = try m.cast(f.count, t, try m.cast(t, f.count, size));
            const up: ?V = switch (op) {
                .trunc, .even => null,
                .away => try m.bin(
                    T.bool,
                    .le,
                    try m.same(t, try m.lit(f.word, f.one - (@as(u128, 1) << f.digits))),
                    try m.bin(t, .sub, size, whole),
                ),
                .floor, .ceil => try m.bin(
                    T.bool,
                    .bit_and,
                    try m.bin(T.bool, .lt, whole, size),
                    try m.bin(T.bool, if (op == .floor) .ne else .eq, sign, try m.lit(f.word, 0)),
                ),
            };
            const near = if (op == .even)
                try m.bin(t, .sub, try m.bin(t, .add, size, limit), limit)
            else if (up) |c|
                try m.bin(
                    t,
                    .add,
                    whole,
                    try m.same(t, try m.bin(f.word, .bit_and, try m.mask(f.word, c), try m.lit(f.word, f.one))),
                )
            else
                whole;
            const kept = try l.choose(s, try m.bin(T.bool, .lt, size, limit), near, size);
            return m.same(t, try m.bin(f.word, .bit_or, try m.same(f.word, kept), sign));
        }

        /// `x * y + z`. The product of two singles is exact in a double, as that of two halves is in a single.
        /// The sum there is rounded to odd, so that rounding it back gives what one rounding of the exact value would.
        fn fused(l: L, exact: bool, s: Lane, x: V, y: V, z: V) !V {
            const m = l.m;
            _ = try float(s);
            if (!exact) return m.bin(s.t, .add, try m.bin(s.t, .mul, x, y), z);
            if (s.width > 4) return error.GapVectorFused;
            const d: T = if (s.width == 4) .prim(.f64) else .prim(.f32);
            const w: T = if (s.width == 4) .prim(.u64) else .prim(.u32);
            const zero = try m.same(d, try m.lit(w, 0));
            const p = try m.bin(d, .mul, try m.cast(s.t, d, x), try m.cast(s.t, d, y));
            const q = try m.cast(s.t, d, z);
            const sum = try m.bin(d, .add, p, q);
            // What the sum lost, exactly. It is a NaN, and neither above nor below zero, for an infinite sum.
            const b = try m.bin(d, .sub, sum, p);
            const lost = try m.bin(
                d,
                .add,
                try m.bin(d, .sub, p, try m.bin(d, .sub, sum, b)),
                try m.bin(d, .sub, q, b),
            );
            const above = try m.bin(T.bool, .lt, zero, lost);
            const inexact = try m.bin(T.bool, .bit_or, above, try m.bin(T.bool, .lt, lost, zero));
            const word = try m.same(w, sum);
            const even = try m.bin(T.bool, .eq, try m.bin(w, .bit_and, word, try m.lit(w, 1)), try m.lit(w, 0));
            const outward = try m.bin(T.bool, .eq, above, try m.bin(T.bool, .lt, zero, sum));
            const step = try l.choose(
                .{ .t = w, .kind = .unsigned, .width = 2 * s.width },
                outward,
                try m.lit(w, 1),
                try m.lit(w, if (s.width == 4) std.math.maxInt(u64) else std.math.maxInt(u32)),
            );
            const change = try m.bin(w, .bit_and, step, try m.mask(w, try m.bin(T.bool, .bit_and, inexact, even)));
            return m.cast(d, s.t, try m.same(d, try m.bin(w, .add, word, change)));
        }

        /// Of the lane that is shifted out of, one step is separate: a shift by the whole width has no meaning.
        fn funnel(l: L, left: bool, s: Lane, high: V, low: V, by: V) !V {
            const m = l.m;
            if (s.kind != .signed and s.kind != .unsigned) return error.InvalidVector;
            const w = try integer(s.width, false);
            const n = try m.same(w, by);
            const rest = try m.bin(w, .sub, try m.lit(w, s.width * 8 - 1), n);
            const one = try m.lit(w, 1);
            const a = try m.same(w, high);
            const b = try m.same(w, low);
            const top = if (left) try m.bin(w, .shl, a, n) else try m.bin(w, .shl, try m.bin(w, .shl, a, one), rest);
            const bottom = if (left) try m.bin(w, .shr, try m.bin(w, .shr, b, one), rest) else try m.bin(w, .shr, b, n);
            return m.same(s.t, try m.bin(w, .bit_or, top, bottom));
        }
    };
}
