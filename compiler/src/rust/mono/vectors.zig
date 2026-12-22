//! Vector intrinsics lane by lane on the graph. The scalar rules define every
//! lane, so the constant evaluator and native code cannot disagree about one.
//! `native` replaces a whole call where both targets have the instruction.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const constants = @import("../code/constants.zig");
const calls = @import("../code/lanes.zig");
const T = ty.Term;
const bits = @import("bits.zig");
const code = @import("../code/vectors.zig");
const Native = code.Op;

pub const Op = calls.Op;

/// A `repr(simd)` struct: one array of scalars.
pub const Shape = struct {
    array: T,
    elem: T,
    len: u32,
    /// Bytes in one lane. Padding may follow the last one.
    width: u32,
    size: u32,

    pub fn of(queue: anytype, t: T) !Shape {
        const ts = queue.ts;
        if (ts.tag(t) != .adt) return error.InvalidVector;
        const adt = ts.get(t).adt;
        const def = try queue.q.adt(adt.def);
        if (def.repr.scalable) return error.GapScalableVector;
        if (!def.repr.simd or def.kind != .struct_ or def.variants[0].fields.len != 1) return error.InvalidVector;
        const array = try fold.eraseAll(ts, try queue.layout.fieldType(def.variants[0].fields[0], adt.args));
        if (ts.tag(array) != .array) return error.InvalidVector;
        const info = ts.get(array).array;
        const len = std.math.cast(u32, try @import("../code/arrays.zig").length(ts, info.len)) orelse return error.InvalidVector;
        return .{ .array = array, .elem = info.elem, .len = len, .width = @intCast((try queue.layout.get(info.elem)).size), .size = @intCast((try queue.layout.get(array)).size) };
    }
};

const Kind = enum { signed, unsigned, float, other };
const Target = @import("../../ir/ssa/convention.zig").Target;
fn kindOf(ts: ty.Types, t: T) Kind {
    if (ts.tag(t) != .prim) return .other;
    return switch (ts.get(t).prim) {
        .u8, .u16, .u32, .u64, .u128, .usize => .unsigned,
        .i8, .i16, .i32, .i64, .i128, .isize => .signed,
        .f16, .f32, .f64, .f128 => .float,
        .bool, .char, .str, .never => .other,
    };
}

/// The one operation native code runs for this call, or null to use the lanes.
pub fn native(queue: anytype, op: Op, key: T) !?Native {
    // The evaluator reads the lanes. Memory is read and written lane by lane everywhere.
    if (queue.program != null or op == .memory or op == .select_bits) return null;
    const ts = queue.ts;
    const generics = ts.items(ts.get(key).fn_def.args);
    if (generics.len == 0) return error.InvalidIntrinsic;
    const s = try Shape.of(queue, generics[0].term());
    if (op == .shuffle) {
        const out = try Shape.of(queue, generics[2].term());
        const index = try Shape.of(queue, generics[1].term());
        if (out.elem != s.elem or index.elem != T.prim(.u32) or index.len != out.len) return error.InvalidVector;
        return .{ .size = out.len * s.width, .lane = s.width, .kind = .{ .shuffle = s.len } };
    }
    if (s.len * s.width != s.size) return null;
    return select(queue.out.target, op, s.size, s.width, kindOf(ts, s.elem));
}

fn select(target: ?Target, op: Op, size: u32, width: u32, elem: Kind) ?Native {
    if (elem == .other) return null;
    const bitwise = op == .binary and elem != .float and (op.binary == .bit_and or op.binary == .bit_or or op.binary == .bit_xor);
    if (bitwise and size == 8) return .{ .size = size, .lane = width, .kind = .{ .word = op.binary } };
    // A lane has the instruction even where a whole vector is short.
    if (op == .sqrt and elem == .float and (width == 4 or width == 8 or width == 2 and halves(target))) return .{ .size = size, .lane = width, .kind = .sqrt };
    if (op == .fused and op.fused == .exact and elem == .float and width == 8 and fused(target)) return .{ .size = size, .lane = width, .kind = .fused };
    if (size % 16 != 0) return null;
    const kind: Native.Kind = switch (op) {
        .splat => if (width > 8) return null else .splat,
        .binary => |b| .{ .direct = if (elem == .float) switch (b) {
            .add => Native.sized(width, .{ null, null, .vadd_f32x4, .vadd_f64x2 }),
            .sub => Native.sized(width, .{ null, null, .vsub_f32x4, .vsub_f64x2 }),
            .mul => Native.sized(width, .{ null, null, .vmul_f32x4, .vmul_f64x2 }),
            .div => Native.sized(width, .{ null, null, .vdiv_f32x4, .vdiv_f64x2 }),
            else => null,
        } orelse return null else switch (b) {
            .bit_and => .vand128,
            .bit_or => .vor128,
            .bit_xor => .vxor128,
            .add => Native.sized(width, .{ .vadd_u8x16, .vadd_u16x8, .vadd_u32x4, .vadd_u64x2 }) orelse return null,
            .sub => Native.sized(width, .{ .vsub_u8x16, .vsub_u16x8, .vsub_u32x4, .vsub_u64x2 }) orelse return null,
            .mul => Native.sized(width, .{ null, .vmul_u16x8, null, .vmul_u64x2 }) orelse return null,
            else => return null,
        } },
        .bits => |b| .{ .direct = switch (b) {
            .saturating_add => if (elem == .signed) Native.sized(width, .{ .vqadd_i8x16, .vqadd_i16x8, null, null }) else Native.sized(width, .{ .vqadd_u8x16, .vqadd_u16x8, null, null }),
            .saturating_sub => if (elem == .signed) Native.sized(width, .{ .vqsub_i8x16, .vqsub_i16x8, null, null }) else Native.sized(width, .{ .vqsub_u8x16, .vqsub_u16x8, null, null }),
            else => null,
        } orelse return null },
        .compare => |b| blk: {
            if (elem == .float) return null;
            if (b == .eq or b == .ne) break :blk .{ .compare = .{ .op = Native.sized(width, .{ .veq_u8x16, .veq_u16x8, .veq_u32x4, null }) orelse return null, .invert = b == .ne } };
            break :blk .{ .compare = .{
                .op = Native.sized(width, .{ .vgt_i8x16, .vgt_i16x8, .vgt_i32x4, null }) orelse return null,
                .swap = b == .lt or b == .ge,
                .invert = b == .le or b == .ge,
                .bias = elem == .unsigned,
            } };
        },
        .bitmask => if (size == 16 and width == 1 and elem != .float) .{ .direct = .vmask_u8x16 } else return null,
        .fused, .funnel, .neg, .abs, .round, .number, .sqrt, .cast, .shuffle, .extract, .insert, .select, .select_bits, .memory, .fold => return null,
    };
    return .{ .size = size, .lane = width, .kind = kind };
}

/// The baseline of x86-64 has no fused instruction.
fn fused(target: ?Target) bool {
    return switch (target orelse return false) {
        .apple_arm64, .aapcs64 => true,
        .sysv, .win64 => false,
    };
}

/// Whether an instruction converts between a half and a single.
fn halves(target: ?Target) bool {
    return @import("../../ir/ssa/convention.zig").of(target orelse return false).half == .instruction;
}

fn Lanes(comptime R: type) type {
    return struct {
        r: R,
        queue: *@import("mod.zig").Queue,
        block: *g.BlockInfo,

        const L = @This();
        const V = g.Operand;

        fn val(l: L, t: T, v: g.Rvalue) !V {
            return .{ .copy = try l.r.temporary(l.block, t, v) };
        }
        fn lit(l: L, t: T, n: u128) !V {
            return .{ .constant = .{ .ty = t, .value = .{ .term = try l.r.integer(t, n) } } };
        }
        fn bin(l: L, t: T, op: g.BinaryOp, x: V, y: V) !V {
            return l.val(t, .{ .binary = .{ .op = op, .lhs = x, .rhs = y } });
        }
        fn cast(l: L, from: T, to: T, x: V) !V {
            if (from == to) return x;
            const ts = l.r.ts;
            const a = kindOf(ts, from);
            const b = kindOf(ts, to);
            if (b == .other or (a == .other and from != T.bool)) return error.GapVectorCast;
            const kind: g.CastKind = if (a == .float) (if (b == .float) .float_to_float else .float_to_int) else if (b == .float) .int_to_float else .int_to_int;
            return l.val(to, .{ .cast = .{ .kind = kind, .value = x, .ty = to } });
        }
        fn same(l: L, to: T, x: V) !V {
            return l.val(to, .{ .cast = .{ .kind = .transmute, .value = x, .ty = to } });
        }
        fn integer(_: L, width: u32, signed: bool) !T {
            return switch (width) {
                1 => .prim(if (signed) .i8 else .u8),
                2 => .prim(if (signed) .i16 else .u16),
                4 => .prim(if (signed) .i32 else .u32),
                8 => .prim(if (signed) .i64 else .u64),
                else => error.GapVectorLane,
            };
        }
        /// All ones where `cond` holds.
        fn mask(l: L, t: T, cond: V) !V {
            const bit = try l.cast(T.bool, t, cond);
            return l.bin(t, .sub, try l.lit(t, 0), bit);
        }
        fn choose(l: L, t: T, width: u32, cond: V, x: V, y: V) !V {
            const word = try l.integer(width, false);
            const m = try l.mask(word, cond);
            const a = if (t == word) x else try l.same(word, x);
            const b = if (t == word) y else try l.same(word, y);
            const picked = try l.bin(word, .bit_xor, b, try l.bin(word, .bit_and, m, try l.bin(word, .bit_xor, a, b)));
            return if (t == word) picked else l.same(t, picked);
        }
        fn lane(l: L, s: Shape, x: g.Place, i: usize) !V {
            return .{ .copy = try l.r.extend(x, &.{ .{ .field = .{ .index = 0, .ty = s.array } }, .{ .constant_index = .{ .offset = @intCast(i), .min_len = s.len, .from_end = false } } }) };
        }
        /// A lane whose number is a constant or a `u32` in a local.
        fn numbered(l: L, s: Shape, x: g.Place, index: V) !g.Place {
            if (index == .constant) {
                const n = try constants.bits(l.r.ts, &l.queue.pool, index.constant);
                if (n >= s.len) return error.VectorIndexOutOfBounds;
                return (try l.lane(s, x, @intCast(n))).copy;
            }
            const at = try l.r.temporary(l.block, .prim(.usize), .{ .cast = .{ .kind = .int_to_int, .value = index, .ty = .prim(.usize) } });
            return l.r.extend(x, &.{ .{ .field = .{ .index = 0, .ty = s.array } }, .{ .index = at.local } });
        }
        /// Reads every lane before it writes one, so the result may be an operand.
        fn build(l: L, s: Shape, dest: g.Place, lanes: []const V) !void {
            const first: u32 = @intCast(l.r.operands.items.len);
            try l.r.operands.appendSlice(l.r.a, lanes);
            try l.r.push(l.block, .{ .assign = .{
                .place = try l.r.extend(dest, &.{.{ .field = .{ .index = 0, .ty = s.array } }}),
                .value = .{ .aggregate = .{ .kind = .{ .array = s.elem }, .fields = .{ .start = first, .len = @intCast(lanes.len) } } },
            } });
        }

        fn float(l: L, s: Shape) !struct { word: T, count: T, digits: u7, one: u128 } {
            if (kindOf(l.r.ts, s.elem) != .float) return error.InvalidVector;
            return switch (s.width) {
                2 => .{ .word = .prim(.u16), .count = .prim(.i16), .digits = 10, .one = @as(u16, @bitCast(@as(f16, 1))) },
                4 => .{ .word = .prim(.u32), .count = .prim(.i32), .digits = 23, .one = @as(u32, @bitCast(@as(f32, 1))) },
                8 => .{ .word = .prim(.u64), .count = .prim(.i64), .digits = 52, .one = @as(u64, @bitCast(@as(f64, 1))) },
                else => error.GapVectorRounding,
            };
        }
        /// From `2^digits` on, every float is whole, and a NaN is not below it: such a lane stays as it is.
        /// The sign is put back last, because -0.5 rounds to -0.0.
        fn round(l: L, op: Op.Round, s: Shape, x: V) !V {
            const t = s.elem;
            const f = try l.float(s);
            const top = @as(u128, 1) << @intCast(s.width * 8 - 1);
            const word = try l.same(f.word, x);
            const sign = try l.bin(f.word, .bit_and, word, try l.lit(f.word, top));
            const size = try l.same(t, try l.bin(f.word, .bit_and, word, try l.lit(f.word, top - 1)));
            const limit = try l.same(t, try l.lit(f.word, f.one + (@as(u128, f.digits) << f.digits)));
            const whole = try l.cast(f.count, t, try l.cast(t, f.count, size));
            const up: ?V = switch (op) {
                .trunc, .even => null,
                .away => try l.bin(T.bool, .le, try l.same(t, try l.lit(f.word, f.one - (@as(u128, 1) << f.digits))), try l.bin(t, .sub, size, whole)),
                .floor, .ceil => try l.bin(T.bool, .bit_and, try l.bin(T.bool, .lt, whole, size), try l.bin(T.bool, if (op == .floor) .ne else .eq, sign, try l.lit(f.word, 0))),
            };
            const near = if (op == .even)
                try l.bin(t, .sub, try l.bin(t, .add, size, limit), limit)
            else if (up) |c|
                try l.bin(t, .add, whole, try l.same(t, try l.bin(f.word, .bit_and, try l.mask(f.word, c), try l.lit(f.word, f.one))))
            else
                whole;
            const kept = try l.choose(t, s.width, try l.bin(T.bool, .lt, size, limit), near, size);
            return l.same(t, try l.bin(f.word, .bit_or, try l.same(f.word, kept), sign));
        }
        /// `x * y + z`. The product of two singles is exact in a double, as that of two halves is in a single.
        /// The sum there is rounded to odd, so that rounding it back gives what one rounding of the exact value would.
        fn fused(l: L, exact: bool, s: Shape, x: V, y: V, z: V) !V {
            _ = try l.float(s);
            if (!exact) return l.bin(s.elem, .add, try l.bin(s.elem, .mul, x, y), z);
            if (s.width > 4) return error.GapVectorFused;
            const d: T = if (s.width == 4) .prim(.f64) else .prim(.f32);
            const w: T = if (s.width == 4) .prim(.u64) else .prim(.u32);
            const zero = try l.same(d, try l.lit(w, 0));
            const p = try l.bin(d, .mul, try l.cast(s.elem, d, x), try l.cast(s.elem, d, y));
            const q = try l.cast(s.elem, d, z);
            const sum = try l.bin(d, .add, p, q);
            // What the sum lost, exactly. It is a NaN, and neither above nor below zero, for an infinite sum.
            const b = try l.bin(d, .sub, sum, p);
            const lost = try l.bin(d, .add, try l.bin(d, .sub, p, try l.bin(d, .sub, sum, b)), try l.bin(d, .sub, q, b));
            const above = try l.bin(T.bool, .lt, zero, lost);
            const inexact = try l.bin(T.bool, .bit_or, above, try l.bin(T.bool, .lt, lost, zero));
            const word = try l.same(w, sum);
            const even = try l.bin(T.bool, .eq, try l.bin(w, .bit_and, word, try l.lit(w, 1)), try l.lit(w, 0));
            const outward = try l.bin(T.bool, .eq, above, try l.bin(T.bool, .lt, zero, sum));
            const step = try l.choose(w, 2 * s.width, outward, try l.lit(w, 1), try l.lit(w, if (s.width == 4) std.math.maxInt(u64) else std.math.maxInt(u32)));
            const change = try l.bin(w, .bit_and, step, try l.mask(w, try l.bin(T.bool, .bit_and, inexact, even)));
            return l.cast(d, s.elem, try l.same(d, try l.bin(w, .add, word, change)));
        }

        /// Of the lane that is shifted out of, one step is separate: a shift by the whole width has no meaning.
        fn funnel(l: L, left: bool, s: Shape, high: V, low: V, by: V) !V {
            const kind = kindOf(l.r.ts, s.elem);
            if (kind != .signed and kind != .unsigned) return error.InvalidVector;
            const w = try l.integer(s.width, false);
            const n = try l.same(w, by);
            const rest = try l.bin(w, .sub, try l.lit(w, s.width * 8 - 1), n);
            const one_ = try l.lit(w, 1);
            const a = try l.same(w, high);
            const b = try l.same(w, low);
            const top = if (left) try l.bin(w, .shl, a, n) else try l.bin(w, .shl, try l.bin(w, .shl, a, one_), rest);
            const bottom = if (left) try l.bin(w, .shr, try l.bin(w, .shr, b, one_), rest) else try l.bin(w, .shr, b, n);
            return l.same(s.elem, try l.bin(w, .bit_or, top, bottom));
        }

        fn one(l: L, op: Op, s: Shape, out: Shape, x: V, y: ?V) !V {
            const kind = kindOf(l.r.ts, s.elem);
            switch (op) {
                .binary => |b| return l.bin(s.elem, b, x, y.?),
                .compare => |b| return l.mask(out.elem, try l.bin(T.bool, b, x, y.?)),
                .bits => |b| {
                    if (kind != .signed and kind != .unsigned) return error.InvalidVector;
                    const pair = [2]V{ x, y orelse x };
                    return l.val(out.elem, try bits.lower(l.r, l.block, b, pair[0..b.arity()], s.elem, out.elem));
                },
                .neg => return l.val(s.elem, .{ .unary = .{ .op = .neg, .value = x } }),
                .abs => {
                    if (kind != .float) return error.InvalidVector;
                    const word = try l.integer(s.width, false);
                    const sign = @as(u128, 1) << @intCast(s.width * 8 - 1);
                    return l.same(s.elem, try l.bin(word, .bit_and, try l.same(word, x), try l.lit(word, sign - 1)));
                },
                .round => |f| return l.round(f, s, x),
                .number => |n| {
                    if (kind != .float) return error.InvalidVector;
                    const nan = try l.bin(T.bool, .ne, y.?, y.?);
                    const first = try l.bin(T.bool, if (n == .min) .lt else .gt, x, y.?);
                    return l.choose(s.elem, s.width, try l.bin(T.bool, .bit_or, nan, first), x, y.?);
                },
                .sqrt => return error.GapVectorSqrt,
                .cast => return l.cast(s.elem, out.elem, x),
                .shuffle, .splat, .extract, .insert, .select, .select_bits, .bitmask, .memory, .fold, .fused, .funnel => unreachable,
            }
        }

        fn fold(l: L, op: Op.Fold, s: Shape, x: g.Place, seed: ?V) !V {
            const kind = kindOf(l.r.ts, s.elem);
            const binary: g.BinaryOp = switch (op) {
                .add, .add_ordered => .add,
                .mul, .mul_ordered => .mul,
                .bit_and, .all => .bit_and,
                .bit_or, .any => .bit_or,
                .bit_xor => .bit_xor,
                .min, .max => .lt,
            };
            // The library's float minimum ignores one NaN, which a comparison does not.
            if (kind == .other or (kind == .float and binary == .lt)) return error.GapVectorReduction;
            var sum = seed orelse try l.lane(s, x, 0);
            for (@intFromBool(seed == null)..s.len) |i| {
                const v = try l.lane(s, x, i);
                sum = if (binary == .lt) try l.choose(s.elem, s.width, try l.bin(T.bool, .lt, sum, v), if (op == .min) sum else v, if (op == .min) v else sum) else try l.bin(s.elem, binary, sum, v);
            }
            if (op != .all and op != .any) return sum;
            return l.bin(T.bool, .ne, sum, try l.lit(s.elem, 0));
        }

        /// Where lane `i` lives in memory if the mask has it, and its copy in `whole` if not. Both pointers lie
        /// in an array and the mask is the index, so there is no branch and each pointer keeps its allocation.
        fn target(l: L, s: Shape, whole: g.Place, i: usize, has: V, there: V) !V {
            const ts = l.r.ts;
            const t = try ts.make(.{ .ptr = .{ .ty = s.elem, .mutability = .mut } });
            const here = try l.val(t, .{ .raw_ref = .{ .mutability = .mut, .place = (try l.lane(s, whole, i)).copy } });
            const first: u32 = @intCast(l.r.operands.items.len);
            try l.r.operands.appendSlice(l.r.a, &.{ here, there });
            const both = try l.r.temporary(l.block, try ts.make(.{ .array = .{ .elem = t, .len = try l.r.integer(.prim(.usize), 2) } }), .{ .aggregate = .{ .kind = .{ .array = t }, .fields = .{ .start = first, .len = 2 } } });
            const at = try l.r.temporary(l.block, .prim(.usize), .{ .use = has });
            return .{ .copy = try l.r.extend(both, &.{.{ .index = at.local }}) };
        }
        fn memory(l: L, op: Op.Memory, args: []const V, place: g.Place) !void {
            const ts = l.r.ts;
            const usz: T = .prim(.usize);
            const masked = op == .masked_load or op == .masked_store;
            const value = args[if (masked) 2 else 0];
            const vector = try l.r.typeOf(value);
            const s = try Shape.of(l.queue, vector);
            const mask_home = try l.r.home(l.block, args[if (masked) 0 else 2]);
            const m = try Shape.of(l.queue, try l.r.typeOf(.{ .copy = mask_home }));
            const kind = kindOf(ts, m.elem);
            if (m.len != s.len or (kind != .signed and kind != .unsigned)) return error.InvalidVector;
            const t = try ts.make(.{ .ptr = .{ .ty = s.elem, .mutability = .mut } });
            // A store may write over its own operands.
            const whole = try l.r.temporary(l.block, vector, .{ .use = value });
            const mask_ = try l.r.temporary(l.block, try l.r.typeOf(.{ .copy = mask_home }), .{ .use = .{ .copy = mask_home } });
            const from = try l.r.home(l.block, args[1]);
            const from_type = try l.r.typeOf(.{ .copy = from });
            const pointers: ?Shape = if (masked) null else try Shape.of(l.queue, from_type);
            const pointer = if (pointers) |p| p.elem else from_type;
            if (ts.tag(pointer) != .ptr or ts.get(pointer).ptr.ty != s.elem or (pointers != null and pointers.?.len != s.len)) return error.InvalidVector;
            const start = try l.r.temporary(l.block, from_type, .{ .use = .{ .copy = from } });
            // The lanes of a masked call may be unaligned, so they move as bytes.
            const unit = if (masked) try ts.make(.{ .array = .{ .elem = .prim(.u8), .len = try l.r.integer(usz, s.width) } }) else s.elem;
            const lanes = try l.r.a.alloc(V, s.len);
            defer l.r.a.free(lanes);
            for (lanes, 0..) |*out, i| {
                const has = try l.cast(T.bool, usz, try l.bin(T.bool, .ne, try l.lane(m, mask_, i), try l.lit(m.elem, 0)));
                const base = if (pointers) |p| try l.lane(p, start, i) else V{ .copy = start };
                var there = if (pointer == t) base else try l.val(t, .{ .cast = .{ .kind = .ptr_to_ptr, .value = base, .ty = t } });
                // A lane without its mask bit may lie outside the allocation, so its address is never formed.
                if (masked) there = try l.val(t, .{ .binary = .{ .op = .offset, .lhs = there, .rhs = try l.bin(usz, .mul, has, try l.lit(usz, i)) } });
                var chosen = try l.target(s, whole, i, has, there);
                if (masked) {
                    const bytes = try ts.make(.{ .ptr = .{ .ty = unit, .mutability = .mut } });
                    chosen = try l.val(bytes, .{ .cast = .{ .kind = .ptr_to_ptr, .value = chosen, .ty = bytes } });
                } else chosen = try l.val(t, .{ .use = chosen });
                const cell = try l.r.extend(chosen.copy, &.{.deref});
                if (op == .masked_store or op == .scatter) {
                    const v = try l.lane(s, whole, i);
                    try l.r.push(l.block, .{ .assign = .{ .place = cell, .value = if (masked) .{ .cast = .{ .kind = .transmute, .value = v, .ty = unit } } else .{ .use = v } } });
                } else {
                    const v = try l.val(unit, .{ .use = .{ .copy = cell } });
                    out.* = if (masked) try l.same(s.elem, v) else v;
                }
            }
            if (op == .masked_load or op == .gather) try l.build(s, place, lanes);
        }

        /// Bit `i` is the sign of lane `i`.
        fn signs(l: L, s: Shape, x: g.Place, t: T) !V {
            const kind = kindOf(l.r.ts, t);
            if (kind != .unsigned or kindOf(l.r.ts, s.elem) == .float) return error.GapVectorMask;
            const word = try l.integer(s.width, false);
            var all = try l.lit(t, 0);
            for (0..s.len) |i| {
                const v = try l.lane(s, x, i);
                const sign = try l.bin(word, .shr, if (word == s.elem) v else try l.cast(s.elem, word, v), try l.lit(word, s.width * 8 - 1));
                all = try l.bin(t, .bit_or, all, try l.bin(t, .shl, try l.cast(word, t, sign), try l.lit(t, i)));
            }
            return all;
        }
    };
}

/// Writes `dest`. The caller ends the block.
pub fn lower(r: anytype, queue: anytype, block: *g.BlockInfo, op: Op, args: []const g.Operand, place: g.Place, dest: T) !void {
    const l: Lanes(@TypeOf(r)) = .{ .r = r, .queue = queue, .block = block };
    if (op == .memory) return l.memory(op.memory, args, place);
    const result: ?g.Operand = switch (op) {
        .extract => .{ .copy = try l.numbered(try Shape.of(queue, try r.typeOf(args[0])), try r.home(block, args[0]), args[1]) },
        .fold => |f| try l.fold(f, try Shape.of(queue, try r.typeOf(args[0])), try r.home(block, args[0]), if (args.len == 2) args[1] else null),
        .bitmask => try l.signs(try Shape.of(queue, try r.typeOf(args[0])), try r.home(block, args[0]), dest),
        else => null,
    };
    if (result) |v| return r.push(block, .{ .assign = .{ .place = place, .value = .{ .use = v } } });

    const out = try Shape.of(queue, dest);
    if (op == .insert) {
        const whole = try r.temporary(block, dest, .{ .use = args[0] });
        try r.push(block, .{ .assign = .{ .place = try l.numbered(out, whole, args[1]), .value = .{ .use = args[2] } } });
        return r.push(block, .{ .assign = .{ .place = place, .value = .{ .use = .{ .copy = whole } } } });
    }
    const lanes = try r.a.alloc(g.Operand, out.len);
    defer r.a.free(lanes);
    if (op == .splat) {
        const v = try l.val(out.elem, .{ .use = args[0] });
    if (op == .select_bits) {
        const t = try r.typeOf(args[0]);
        // An array of bytes holds more lanes than a number has bits.
        if (kindOf(r.ts, t) != .unsigned) return error.GapVectorMask;
        if (out.len > 8 * (try queue.layout.get(t)).size) return error.InvalidVector;
        const all = try l.val(t, .{ .use = args[0] });
        const yes = try r.home(block, args[1]);
        const no = try r.home(block, args[2]);
        for (lanes, 0..) |*v, i| {
            const bit = try l.bin(t, .bit_and, try l.bin(t, .shr, all, try l.lit(t, i)), try l.lit(t, 1));
            v.* = try l.choose(out.elem, out.width, try l.bin(T.bool, .ne, bit, try l.lit(t, 0)), try l.lane(out, yes, i), try l.lane(out, no, i));
        }
        return l.build(out, place, lanes);
    }
        @memset(lanes, v);
        return l.build(out, place, lanes);
    }
    const s = try Shape.of(queue, try r.typeOf(args[0]));
    const x = try r.home(block, args[0]);
    const y = if (args.len > 1) try r.home(block, args[1]) else x;
    if (op == .shuffle) {
        if (s.elem != out.elem) return error.InvalidVector;
        const indices = try calls.Indices.of(&queue.pool, args[2], out.len, 2 * s.len);
        for (lanes, 0..) |*v, i| {
            const n = indices.at(i);
            v.* = if (n < s.len) try l.lane(s, x, n) else try l.lane(s, y, n - s.len);
        }
        return l.build(out, place, lanes);
    }
    if (s.len != out.len) return error.InvalidVector;
    const z = if (args.len == 3) try r.home(block, args[2]) else x;
    for (lanes, 0..) |*v, i| {
        const first = try l.lane(s, x, i);
        const second = if (args.len > 1) try l.lane(if (op == .select) out else s, y, i) else null;
        v.* = if (op == .select)
            try l.choose(out.elem, out.width, try l.bin(T.bool, .ne, first, try l.lit(s.elem, 0)), second.?, try l.lane(out, z, i))
        else if (op == .fused)
            try l.fused(op.fused == .exact, s, first, second.?, try l.lane(s, z, i))
        else if (op == .funnel)
            try l.funnel(op.funnel == .left, s, first, second.?, try l.lane(s, z, i))
        else
            try l.one(op, s, out, first, second);
    }
    return l.build(out, place, lanes);
}
