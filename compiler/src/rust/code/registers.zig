//! The recipes of `recipes.zig` for all lanes of a 128-bit register at once. A step that both targets have no
//! instruction for is `error.NoVectorForm`, and then the call goes lane by lane.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const recipes = @import("recipes.zig");
const Bit = @import("lanes.zig").Bit;
const T = ty.Term;
const Lane = recipes.Lane;
const VectorOp = ssa.VectorOp;
const math = std.math;

pub const bytes = 16;

/// The operation for lanes of 1, 2, 4 or 8 bytes.
fn sized(width: u32, ops: [4]?VectorOp) !VectorOp {
    return switch (width) {
        1, 2, 4, 8 => ops[math.log2_int(u32, width)] orelse error.NoVectorForm,
        else => error.NoVectorForm,
    };
}

pub const Machine = struct {
    ts: ty.Types,
    /// Null for a dry run, which finds out whether every step has an instruction and emits none.
    b: ?*ssa.SsaBuilder,
    /// Whether the target has vector shifts.
    shifts: bool,
    /// Whether the target has even-lane narrowing (`veven_*`).
    narrowing: bool = true,

    pub const V = struct {
        id: ssa.ValueId,
        lane: Lane,
        /// A comparison: each lane is zero or all ones, and stands for a `bool`.
        truth: bool = false,
    };

    fn emit(m: Machine, op: VectorOp, x: ssa.ValueId, y: ssa.ValueId) !ssa.ValueId {
        return if (m.b) |b| b.v128(op, x, y) else 0;
    }

    fn typed(m: Machine, t: T, like: Lane) Lane {
        return .of(m.ts, t, like.width);
    }

    fn width(m: Machine, t: T) !u32 {
        if (m.ts.tag(t) != .prim) return error.NoVectorForm;
        return switch (m.ts.fixed(m.ts.get(t).prim)) {
            .u8, .i8 => 1,
            .u16, .i16, .f16 => 2,
            .u32, .i32, .f32 => 4,
            .u64, .i64, .f64 => 8,
            .u128, .i128, .f128, .bool, .char, .str, .never, .usize, .isize => error.NoVectorForm,
        };
    }

    pub fn of(m: Machine, id: ssa.ValueId, t: T) !V {
        return .{ .id = id, .lane = .of(m.ts, t, try m.width(t)) };
    }

    /// `n` in every lane.
    pub fn lit(m: Machine, t: T, n: u128) !V {
        const size = try m.width(t);
        const lane = @as(u64, math.maxInt(u64)) >> @intCast(64 - 8 * size);
        const word = (@as(u64, @truncate(n)) & lane) * (math.maxInt(u64) / lane);
        return m.of(if (m.b) |b| try b.v128(.vsplat64, try b.constU64(word), ssa.NONE) else 0, t);
    }

    fn not(m: Machine, x: V) !V {
        var out = x;
        out.id = try m.emit(.vxor128, x.id, (try m.lit(T.prim(.u64), math.maxInt(u64))).id);
        return out;
    }

    pub fn bin(m: Machine, t: T, op: g.BinaryOp, x: V, y: V) !V {
        const size = x.lane.width;
        if (x.lane.width != y.lane.width or x.truth != y.truth) return error.NoVectorForm;
        if (x.truth) {
            var out = x;
            out.id = try m.emit(switch (op) {
                .bit_and => .vand128,
                .bit_or => .vor128,
                .bit_xor, .ne, .eq => .vxor128,
                else => return error.NoVectorForm,
            }, x.id, y.id);
            return if (op == .eq) m.not(out) else out;
        }
        if (t == T.bool) return m.compare(op, x, y);
        const float = x.lane.kind == .float;
        if (!float and x.lane.kind != .signed and x.lane.kind != .unsigned) return error.NoVectorForm;
        if (float and (op == .shl or op == .shr)) return error.NoVectorForm;
        const found: VectorOp = switch (op) {
            .bit_and => .vand128,
            .bit_or => .vor128,
            .bit_xor => .vxor128,
            .add => try sized(
                size,
                if (float)
                    .{ null, null, .vadd_f32x4, .vadd_f64x2 }
                else
                    .{ .vadd_u8x16, .vadd_u16x8, .vadd_u32x4, .vadd_u64x2 },
            ),
            .sub => try sized(
                size,
                if (float)
                    .{ null, null, .vsub_f32x4, .vsub_f64x2 }
                else
                    .{ .vsub_u8x16, .vsub_u16x8, .vsub_u32x4, .vsub_u64x2 },
            ),
            .mul => try sized(
                size,
                if (float)
                    .{ null, null, .vmul_f32x4, .vmul_f64x2 }
                else
                    .{ .vmul_u8x16, .vmul_u16x8, .vmul_u32x4, .vmul_u64x2 },
            ),
            .div => if (float)
                try sized(size, .{ null, null, .vdiv_f32x4, .vdiv_f64x2 })
            else
                return error.NoVectorForm,
            .shl => if (m.shifts)
                try sized(size, .{ .vshl_u8x16, .vshl_u16x8, .vshl_u32x4, .vshl_u64x2 })
            else
                return error.NoVectorForm,
            .shr => if (!m.shifts)
                return error.NoVectorForm
            else
                try sized(
                    size,
                    if (x.lane.kind == .signed)
                        .{ .vshr_i8x16, .vshr_i16x8, .vshr_i32x4, .vshr_i64x2 }
                    else
                        .{ .vshr_u8x16, .vshr_u16x8, .vshr_u32x4, .vshr_u64x2 },
                ),
            .rem, .eq, .ne, .lt, .le, .gt, .ge, .cmp, .offset => return error.NoVectorForm,
        };
        return .{ .id = try m.emit(found, x.id, y.id), .lane = m.typed(t, x.lane) };
    }

    fn compare(m: Machine, op: g.BinaryOp, x: V, y: V) !V {
        const size = x.lane.width;
        const kind = x.lane.kind;
        if (kind != .signed and kind != .unsigned) return error.NoVectorForm;
        var out: V = .{ .id = undefined, .lane = x.lane, .truth = true };
        switch (op) {
            .eq, .ne => {
                out.id = try m.emit(try sized(size, .{ .veq_u8x16, .veq_u16x8, .veq_u32x4, null }), x.id, y.id);
                return if (op == .ne) m.not(out) else out;
            },
            .lt, .le, .gt, .ge => {
                // `x > y`, or for the other two not `x > y`, with the operands in the order that makes it so.
                const swap = op == .lt or op == .ge;
                const invert = op == .le or op == .ge;
                const a = if (swap) y else x;
                const b = if (swap) x else y;
                if (kind == .unsigned and size <= 2) {
                    // Nothing is left of `a - b`, held at zero, exactly if `a <= b`.
                    const left = try m.emit(try sized(size, .{ .vqsub_u8x16, .vqsub_u16x8, null, null }), a.id, b.id);
                    out.id = try m.emit(
                        try sized(size, .{ .veq_u8x16, .veq_u16x8, null, null }),
                        left,
                        (try m.lit(x.lane.t, 0)).id,
                    );
                    return if (invert) out else m.not(out);
                }
                const greater = try sized(size, .{ .vgt_i8x16, .vgt_i16x8, .vgt_i32x4, null });
                var in = [2]ssa.ValueId{ a.id, b.id };
                // Flipping the sign bits turns the signed order into the unsigned one.
                if (kind == .unsigned) {
                    for (&in) |*v| {
                        v.* = try m.emit(
                            .vxor128,
                            v.*,
                            (try m.lit(x.lane.t, @as(u128, 1) << @intCast(8 * size - 1))).id,
                        );
                    }
                }
                out.id = try m.emit(greater, in[0], in[1]);
                return if (invert) m.not(out) else out;
            },
            else => return error.NoVectorForm,
        }
    }

    pub fn same(m: Machine, to: T, x: V) !V {
        if (x.truth or try m.width(to) != x.lane.width) return error.NoVectorForm;
        return .{ .id = x.id, .lane = m.typed(to, x.lane) };
    }

    pub fn mask(m: Machine, t: T, cond: V) !V {
        if (!cond.truth or try m.width(t) != cond.lane.width) return error.NoVectorForm;
        return .{ .id = cond.id, .lane = m.typed(t, cond.lane) };
    }

    /// Integers of one width differ only in how their bits are read. Other widths take another number of registers.
    pub fn cast(m: Machine, from: T, to: T, x: V) !V {
        if (from == to) return x;
        for ([_]T{ from, to }) |t| switch (recipes.kindOf(m.ts, t)) {
            .signed, .unsigned => {},
            .float, .other => return error.NoVectorForm,
        };
        return m.same(to, x);
    }

    pub fn negate(m: Machine, t: T, x: V) !V {
        if (x.lane.kind == .float) {
            const sign = try m.lit(t, @as(u128, 1) << @intCast(8 * x.lane.width - 1));
            return .{ .id = try m.emit(.vxor128, x.id, sign.id), .lane = x.lane };
        }
        return m.bin(t, .sub, try m.lit(t, 0), x);
    }

    pub fn bits(m: Machine, op: Bit, from: T, to: T, x: V, y: V) !V {
        if (op == .rotate_left or op == .rotate_right) {
            // The number is modulo the width, so what it lacks to the width is its negative.
            const word = try recipes.integer(x.lane.width, false);
            const v = try m.same(word, x);
            const n = try m.same(word, y);
            const rest = try m.negate(word, n);
            const left = op == .rotate_left;
            const up = try m.bin(word, .shl, v, if (left) n else rest);
            return m.same(from, try m.bin(word, .bit_or, up, try m.bin(word, .shr, v, if (left) rest else n)));
        }
        const signed = x.lane.kind == .signed;
        const found = try sized(x.lane.width, switch (op) {
            .saturating_add => if (signed)
                .{ .vqadd_i8x16, .vqadd_i16x8, null, null }
            else
                .{ .vqadd_u8x16, .vqadd_u16x8, null, null },
            .saturating_sub => if (signed)
                .{ .vqsub_i8x16, .vqsub_i16x8, null, null }
            else
                .{ .vqsub_u8x16, .vqsub_u16x8, null, null },
            .count_ones => .{ .vcnt128, null, null, null },
            .leading_zeros,
            .trailing_zeros,
            .swap_bytes,
            .reverse_bits,
            .rotate_left,
            .rotate_right,
            => return error.NoVectorForm,
        });
        if (try m.width(to) != x.lane.width) return error.NoVectorForm;
        return .{ .id = try m.emit(found, x.id, if (op.arity() == 2) y.id else ssa.NONE), .lane = m.typed(to, x.lane) };
    }

    /// Integer lanes as wider ones: those of the low half and those of the high half.
    pub fn widen(m: Machine, x: V) ![2]V {
        if (x.lane.kind != .signed and x.lane.kind != .unsigned) return error.NoVectorForm;
        const size = x.lane.width;
        const zero = try m.lit(x.lane.t, 0);
        const above = if (x.lane.kind == .signed)
            try m.emit(try sized(size, .{ .vgt_i8x16, .vgt_i16x8, .vgt_i32x4, null }), zero.id, x.id)
        else
            zero.id;
        const to = try recipes.integer(2 * size, x.lane.kind == .signed);
        return .{
            try m.of(try m.emit(try sized(size, .{ .vlow_u8x16, .vlow_u16x8, .vlow_u32x4, null }), x.id, above), to),
            try m.of(try m.emit(try sized(size, .{ .vhigh_u8x16, .vhigh_u16x8, .vhigh_u32x4, null }), x.id, above), to),
        };
    }

    /// Integer lanes as lanes of half the width: those of `x`, then those of `y`.
    pub fn narrow(m: Machine, x: V, y: V) !V {
        if (!m.narrowing or x.lane.kind != .signed and x.lane.kind != .unsigned) return error.NoVectorForm;
        const op = try sized(x.lane.width / 2, .{ .veven_u8x16, .veven_u16x8, .veven_u32x4, null });
        return m.of(try m.emit(op, x.id, y.id), try recipes.integer(x.lane.width / 2, x.lane.kind == .signed));
    }

    /// The high half of `x` in both halves, where `half` is 8, or bits `8 * half` and up of its low word.
    pub fn upper(m: Machine, x: V, half: u32) !V {
        var out = x;
        if (half == 8) {
            out.id = try m.emit(.vhigh_u64x2, x.id, x.id);
        } else if (m.b) |b| {
            const word = try b.lsr(try b.v128(.vword0, x.id, ssa.NONE), try b.constU64(8 * half));
            out.id = try b.v128(.vsplat64, word, ssa.NONE);
        }
        return out;
    }
};

pub const Recipe = recipes.Recipes(Machine);
