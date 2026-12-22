//! Bit intrinsics as straight-line arithmetic on the graph. They need no
//! machine instruction, so every back end and the evaluator agree on them.
const std = @import("std");
const rust = @import("../mod.zig");
const g = rust.graph;
const T = rust.ty.Term;

pub const Op = enum {
    count_ones,
    leading_zeros,
    trailing_zeros,
    swap_bytes,
    reverse_bits,
    rotate_left,
    rotate_right,
    saturating_add,
    saturating_sub,

    pub fn arity(op: Op) usize {
        return switch (op) {
            .count_ones, .leading_zeros, .trailing_zeros, .swap_bytes, .reverse_bits => 1,
            .rotate_left, .rotate_right, .saturating_add, .saturating_sub => 2,
        };
    }
};

const Int = struct { bits: u8, signed: bool, unsigned: T };
fn int(ts: rust.ty.Types, t: T) !Int {
    if (ts.tag(t) != .prim) return error.GapNonInteger;
    return switch (ts.get(t).prim) {
        .u8 => .{ .bits = 8, .signed = false, .unsigned = t },
        .u16 => .{ .bits = 16, .signed = false, .unsigned = t },
        .u32 => .{ .bits = 32, .signed = false, .unsigned = t },
        .u64, .usize => .{ .bits = 64, .signed = false, .unsigned = t },
        .u128 => .{ .bits = 128, .signed = false, .unsigned = t },
        .i8 => .{ .bits = 8, .signed = true, .unsigned = .prim(.u8) },
        .i16 => .{ .bits = 16, .signed = true, .unsigned = .prim(.u16) },
        .i32 => .{ .bits = 32, .signed = true, .unsigned = .prim(.u32) },
        .i64, .isize => .{ .bits = 64, .signed = true, .unsigned = .prim(.u64) },
        .i128 => .{ .bits = 128, .signed = true, .unsigned = .prim(.u128) },
        .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => error.GapNonInteger,
    };
}

/// The back end has its own rotation of two machine words.
pub fn wideRotation(ts: rust.ty.Types, op: Op, t: T) !bool {
    return (op == .rotate_left or op == .rotate_right) and (try int(ts, t)).bits == 128;
}

/// `every` ones at the bottom of each group of `period` bits.
fn pattern(every: u32, period: u32, width: u32) u128 {
    var out: u128 = 0;
    var at: u32 = 0;
    while (at < width) : (at += 1) if (at % period < every) {
        out |= @as(u128, 1) << @intCast(at);
    };
    return out;
}

/// Arithmetic in one type at the end of one block.
fn Emit(comptime R: type) type {
    return struct {
        r: R,
        block: *g.BlockInfo,
        t: T,
        width: u32,

        const E = @This();
        const V = g.Operand;

        fn lit(e: E, n: u128) !V {
            return .{ .constant = .{ .ty = e.t, .value = .{ .term = try e.r.integer(e.t, n) } } };
        }
        fn val(e: E, t: T, v: g.Rvalue) !V {
            return .{ .copy = try e.r.temporary(e.block, t, v) };
        }
        fn bin(e: E, op: g.BinaryOp, x: V, y: V) !V {
            return e.val(e.t, .{ .binary = .{ .op = op, .lhs = x, .rhs = y } });
        }
        fn cast(e: E, t: T, x: V) !V {
            return e.val(t, .{ .cast = .{ .kind = .int_to_int, .value = x, .ty = t } });
        }
        fn not(e: E, x: V) !V {
            return e.val(e.t, .{ .unary = .{ .op = .not, .value = x } });
        }
        fn right(e: E, x: V, by: u32) !V {
            return e.bin(.shr, x, try e.lit(by));
        }

        fn ones(e: E, v: V) !V {
            const w = e.width;
            const pairs = try e.bin(.sub, v, try e.bin(.bit_and, try e.right(v, 1), try e.lit(pattern(1, 2, w))));
            const m = try e.lit(pattern(2, 4, w));
            const nibbles = try e.bin(.add, try e.bin(.bit_and, pairs, m), try e.bin(.bit_and, try e.right(pairs, 2), m));
            const bytes = try e.bin(.bit_and, try e.bin(.add, nibbles, try e.right(nibbles, 4)), try e.lit(pattern(4, 8, w)));
            return e.right(try e.bin(.mul, bytes, try e.lit(pattern(1, 8, w))), w - 8);
        }
        fn leading(e: E, x: V) !V {
            var v = x;
            var s: u32 = 1;
            while (s < e.width) : (s *= 2) v = try e.bin(.bit_or, v, try e.right(v, s));
            return e.ones(try e.not(v));
        }
        /// Swaps neighbouring groups of `from` bits, then of twice as many, up to half the value.
        fn reverse(e: E, x: V, from: u32) !V {
            var v = x;
            var s = from;
            while (s < e.width) : (s *= 2) {
                const m = try e.lit(pattern(s, 2 * s, e.width));
                const down = try e.bin(.bit_and, try e.right(v, s), m);
                v = try e.bin(.bit_or, down, try e.bin(.shl, try e.bin(.bit_and, v, m), try e.lit(s)));
            }
            return v;
        }
        fn rotate(e: E, x: V, by: V, left: bool) !V {
            const last = try e.lit(e.width - 1);
            const near = try e.bin(.bit_and, try e.cast(e.t, by), last);
            const far = try e.bin(.bit_and, try e.bin(.sub, try e.lit(0), near), last);
            return e.bin(.bit_or, try e.bin(.shl, x, if (left) near else far), try e.bin(.shr, x, if (left) far else near));
        }
        fn saturate(e: E, x: V, y: V, add: bool, signed: bool) !V {
            const sum = try e.bin(if (add) .add else .sub, x, y);
            if (!signed) {
                const wrapped = try e.val(.bool, .{ .binary = .{ .op = .lt, .lhs = if (add) sum else x, .rhs = if (add) x else y } });
                const one = try e.cast(e.t, wrapped);
                if (add) return e.bin(.bit_or, sum, try e.bin(.sub, try e.lit(0), one));
                return e.bin(.bit_and, sum, try e.bin(.sub, one, try e.lit(1)));
            }
            // The sign is wrong exactly when the result left the range.
            const a = try e.bin(.bit_xor, x, if (add) sum else y);
            const b = try e.bin(.bit_xor, if (add) y else x, sum);
            const over = try e.right(try e.bin(.bit_and, a, b), e.width - 1);
            const limit = try e.bin(.bit_xor, try e.right(x, e.width - 1), try e.lit(pattern(e.width - 1, 128, e.width)));
            return e.bin(.bit_xor, sum, try e.bin(.bit_and, try e.bin(.bit_xor, sum, limit), over));
        }
    };
}

/// `r` supplies locals and constants. The result has type `dest`.
pub fn lower(r: anytype, block: *g.BlockInfo, op: Op, args: []const g.Operand, t: T, dest: T) !g.Rvalue {
    const info = try int(r.ts, t);
    const saturating = op == .saturating_add or op == .saturating_sub;
    if (info.bits == 128 and !saturating) return error.GapWideBitOperation;
    // Counts and rotations are the same for either sign.
    const e: Emit(@TypeOf(r)) = .{ .r = r, .block = block, .t = if (saturating) t else info.unsigned, .width = info.bits };
    const x = if (e.t == t) args[0] else try e.cast(e.t, args[0]);
    const v = switch (op) {
        .count_ones => try e.ones(x),
        .leading_zeros => try e.leading(x),
        .trailing_zeros => try e.ones(try e.bin(.bit_and, try e.not(x), try e.bin(.sub, x, try e.lit(1)))),
        .swap_bytes => try e.reverse(x, 8),
        .reverse_bits => try e.reverse(x, 1),
        .rotate_left, .rotate_right => try e.rotate(x, args[1], op == .rotate_left),
        .saturating_add, .saturating_sub => try e.saturate(x, args[1], op == .saturating_add, info.signed),
    };
    return if (e.t == dest) .{ .use = v } else .{ .cast = .{ .kind = .int_to_int, .value = v, .ty = dest } };
}
