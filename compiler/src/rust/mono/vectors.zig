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
    // The evaluator reads the lanes.
    if (queue.program != null) return null;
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
    return select(op, s.size, s.width, kindOf(ts, s.elem));
}

fn select(op: Op, size: u32, width: u32, elem: Kind) ?Native {
    if (elem == .other) return null;
    const bitwise = op == .binary and elem != .float and (op.binary == .bit_and or op.binary == .bit_or or op.binary == .bit_xor);
    if (bitwise and size == 8) return .{ .size = size, .lane = width, .kind = .{ .word = op.binary } };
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
        .neg, .abs, .cast, .shuffle, .extract, .insert, .select, .fold => return null,
    };
    return .{ .size = size, .lane = width, .kind = kind };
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
                .cast => return l.cast(s.elem, out.elem, x),
                .shuffle, .splat, .extract, .insert, .select, .bitmask, .fold => unreachable,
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
    const z = if (op == .select) try r.home(block, args[2]) else x;
    for (lanes, 0..) |*v, i| {
        const first = try l.lane(s, x, i);
        const second = if (args.len > 1) try l.lane(if (op == .select) out else s, y, i) else null;
        v.* = if (op == .select)
            try l.choose(out.elem, out.width, try l.bin(T.bool, .ne, first, try l.lit(s.elem, 0)), second.?, try l.lane(out, z, i))
        else
            try l.one(op, s, out, first, second);
    }
    return l.build(out, place, lanes);
}
