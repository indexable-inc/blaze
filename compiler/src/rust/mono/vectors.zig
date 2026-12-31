//! Vector intrinsics lane by lane on the graph, from the recipes of `code/recipes.zig`. The scalar rules define
//! every lane, so the constant evaluator and native code cannot disagree about one. `native` replaces a whole call
//! where the same recipe has an instruction for every step.
const std = @import("std");
const ids = @import("../ids.zig");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const constants = @import("../code/constants.zig");
const calls = @import("../code/lanes.zig");
const T = ty.Term;
const bit_calls = @import("bits.zig");
const code = @import("../code/vectors.zig");
const recipes = @import("../code/recipes.zig");
const Lane = recipes.Lane;
const kindOf = recipes.kindOf;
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

    fn lane(s: Shape, ts: ty.Types) Lane {
        return .of(ts, s.elem, s.width);
    }

    pub fn of(queue: anytype, t: T) !Shape {
        const ts = queue.ts;
        if (ts.tag(t) != .adt) return error.InvalidVector;
        const adt = ts.get(t).adt;
        const def = try queue.q.adt(adt.def);
        if (def.repr.scalable) return error.GapScalableVector;
        if (!def.repr.simd or def.kind != .struct_ or def.variants[0].fields.len != 1) return error.InvalidVector;
        const array = try fold.forCode(ts, try queue.layout.fieldType(def.variants[0].fields[0], adt.args));
        if (ts.tag(array) != .array) return error.InvalidVector;
        const info = ts.get(array).array;
        const len = std.math.cast(u32, try @import("../code/arrays.zig").length(ts, info.len)) orelse
            return error.InvalidVector;
        return .{
            .array = array,
            .elem = info.elem,
            .len = len,
            .width = @intCast((try queue.layout.get(info.elem)).size),
            .size = @intCast((try queue.layout.get(array)).size),
        };
    }
};

/// The one operation native code runs for a call in the body of `caller`, or null to use the lanes. Without a
/// caller, what it runs for one that has every instruction.
pub fn native(queue: anytype, op: Op, key: T, caller: ?ids.Def) !?Native {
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
    const kind = kindOf(ts, s.elem);
    if (kind == .other) return null;
    const found: Native = .{
        .size = s.size,
        .lane = s.width,
        .kind = switch (op) {
            .shuffle, .memory, .select_bits => unreachable,
            .extract, .insert => return null,
            .splat => if (s.size % 16 != 0 or s.width > 8) return null else .splat,
            .bitmask => {
                const to = generics[1].term();
                // An array of bytes takes any number of lanes.
                if (s.width != 1 or kind == .float or s.len > 64 or kindOf(ts, to) != .unsigned) return null;
                const bytes = (try queue.layout.get(to)).size;
                return if (bytes <= 8 and s.len <= 8 * bytes)
                    only(queue, .{ .size = s.size, .lane = 1, .kind = .signs })
                else
                    null;
            },
            // A lane has the instruction even where a whole vector is short.
            .sqrt => if (kind == .float and s.width <= 8) .sqrt else return null,
            .fold => |f| if (f == .add_ordered or f == .mul_ordered) return null else .{ .fold = .{
                .op = f,
                .of = s.elem,
                .by = switch (queue.out.target orelse return null) {
                    .apple_arm64, .aapcs64 => .extremes,
                    .sysv, .win64, .wasm32 => .signs,
                },
            } },
            .fused => |f| if (f == .exact) exact: {
                if (caller) |d| if (!fuses(queue, d)) return null;
                if (kind != .float or (s.width != 4 and s.width != 8)) return null;
                break :exact .fused;
            } else .{ .recipe = .{ .op = op, .from = s.elem, .to = s.elem } },
            .binary, .compare, .bits, .neg, .abs, .round, .number, .funnel, .cast, .select => wider: {
                // The result of these has as many lanes, which may be wider.
                const at: usize = if (generics.len > 1) 1 else 0;
                const out = try Shape.of(queue, generics[at].term());
                if (out.len != s.len) return error.InvalidVector;
                if (out.len * out.width != out.size) return null;
                if (out.width > s.width and op == .cast) {
                    return only(queue, .{
                        .size = out.size,
                        .lane = out.width,
                        .kind = .{ .widen = .{ .from = s.elem, .to = out.elem } },
                    });
                }
                if (out.width < s.width and op == .cast) {
                    return only(queue, .{
                        .size = out.size,
                        .lane = out.width,
                        .kind = .{ .narrow = .{ .from = s.elem, .to = out.elem } },
                    });
                }
                break :wider .{ .recipe = .{ .op = op, .from = s.elem, .to = out.elem } };
            },
        },
    };
    return only(queue, found);
}

fn only(queue: anytype, op: Native) ?Native {
    // Without a target there are no registers for vectors. A root has no other form.
    const target = queue.out.target orelse return if (op.kind == .sqrt) op else null;
    return if (op.formed(queue.ts, target)) op else null;
}

/// The baseline of x86-64 has no fused instruction.
fn fuses(queue: anytype, caller: ids.Def) bool {
    return switch (queue.out.target orelse return false) {
        .apple_arm64, .aapcs64 => true,
        .wasm32 => false,
        .sysv, .win64 => @import("../items/processor.zig").has(queue.q, caller, "fma"),
    };
}

fn Lanes(comptime R: type) type {
    return struct {
        r: R,
        queue: *@import("mod.zig").Queue,
        block: *g.BlockInfo,

        const L = @This();
        pub const V = g.Operand;

        fn val(l: L, t: T, v: g.Rvalue) !V {
            return .{ .copy = try l.r.temporary(l.block, t, v) };
        }

        pub fn lit(l: L, t: T, n: u128) !V {
            return .{ .constant = .{ .ty = t, .value = .{ .term = try l.r.integer(t, n) } } };
        }

        pub fn bin(l: L, t: T, op: g.BinaryOp, x: V, y: V) !V {
            return l.val(t, .{ .binary = .{ .op = op, .lhs = x, .rhs = y } });
        }

        pub fn cast(l: L, from: T, to: T, x: V) !V {
            if (from == to) return x;
            const ts = l.r.ts;
            const a = kindOf(ts, from);
            const b = kindOf(ts, to);
            if (b == .other or (a == .other and from != T.bool)) return error.GapVectorCast;
            const kind: g.CastKind = if (a == .float)
                (if (b == .float) .float_to_float else .float_to_int)
            else if (b == .float)
                .int_to_float
            else
                .int_to_int;
            return l.val(to, .{ .cast = .{ .kind = kind, .value = x, .ty = to } });
        }

        pub fn same(l: L, to: T, x: V) !V {
            return l.val(to, .{ .cast = .{ .kind = .transmute, .value = x, .ty = to } });
        }

        /// All ones where `cond` holds.
        pub fn mask(l: L, t: T, cond: V) !V {
            const bit = try l.cast(T.bool, t, cond);
            return l.bin(t, .sub, try l.lit(t, 0), bit);
        }

        pub fn negate(l: L, t: T, x: V) !V {
            return l.val(t, .{ .unary = .{ .op = .neg, .value = x } });
        }

        pub fn bits(l: L, op: calls.Bit, from: T, to: T, x: V, y: V) !V {
            const pair = [2]V{ x, y };
            return l.val(to, try bit_calls.lower(l.r, l.block, op, pair[0..op.arity()], from, to));
        }

        fn recipe(l: L) recipes.Recipes(L) {
            return .{ .m = l };
        }

        fn lane(l: L, s: Shape, x: g.Place, i: usize) !V {
            return .{ .copy = try l.r.extend(
                x,
                &.{
                    .{ .field = .{ .index = 0, .ty = s.array } },
                    .{ .constant_index = .{ .offset = @intCast(i), .min_len = s.len, .from_end = false } },
                },
            ) };
        }

        /// A lane whose number is a constant or a `u32` in a local.
        fn numbered(l: L, s: Shape, x: g.Place, index: V) !g.Place {
            if (index == .constant) {
                const n = try constants.bits(l.r.ts, &l.queue.pool, index.constant);
                if (n >= s.len) return error.VectorIndexOutOfBounds;
                return (try l.lane(s, x, @intCast(n))).copy;
            }
            const at = try l.r.temporary(l.block, .prim(.usize), .{ .cast = .{
                .kind = .int_to_int,
                .value = index,
                .ty = .prim(.usize),
            } });
            return l.r.extend(x, &.{ .{ .field = .{ .index = 0, .ty = s.array } }, .{ .index = at.local } });
        }

        /// Reads every lane before it writes one, so the result may be an operand.
        fn build(l: L, s: Shape, dest: g.Place, lanes: []const V) !void {
            const first: u32 = @intCast(l.r.operands.items.len);
            try l.r.operands.appendSlice(l.r.a, lanes);
            try l.r.push(l.block, .{ .assign = .{
                .place = try l.r.extend(dest, &.{.{ .field = .{ .index = 0, .ty = s.array } }}),
                .value = .{ .aggregate = .{
                    .kind = .{ .array = s.elem },
                    .fields = .{ .start = first, .len = @intCast(lanes.len) },
                } },
            } });
        }

        fn fold(l: L, op: Op.Fold, s: Shape, x: g.Place, seed: ?V) !V {
            const t = s.lane(l.r.ts);
            if (t.kind == .other) return error.GapVectorReduction;
            const truth = op == .all or op == .any;
            var sum = seed;
            for (0..s.len) |i| {
                const v = try l.lane(s, x, i);
                const one = if (truth) try l.recipe().holds(t, v) else v;
                sum = if (sum) |so_far| try l.recipe().join(op, t, so_far, one) else one;
            }
            return sum orelse error.InvalidVector;
        }

        /// Where lane `i` lives in memory if the mask has it, and its copy in `whole` if not. Both pointers lie
        /// in an array and the mask is the index, so there is no branch and each pointer keeps its allocation.
        fn target(l: L, s: Shape, whole: g.Place, i: usize, has: V, there: V) !V {
            const ts = l.r.ts;
            const t = try ts.make(.{ .ptr = .{ .ty = s.elem, .mutability = .mut } });
            const here = try l.val(t, .{ .raw_ref = .{ .mutability = .mut, .place = (try l.lane(s, whole, i)).copy } });
            const first: u32 = @intCast(l.r.operands.items.len);
            try l.r.operands.appendSlice(l.r.a, &.{ here, there });
            const both = try l.r.temporary(
                l.block,
                try ts.make(.{ .array = .{ .elem = t, .len = try l.r.integer(.prim(.usize), 2) } }),
                .{ .aggregate = .{ .kind = .{ .array = t }, .fields = .{ .start = first, .len = 2 } } },
            );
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
            const mask_ = try l.r.temporary(l.block, try l.r.typeOf(.{
                .copy = mask_home,
            }), .{ .use = .{ .copy = mask_home } });
            const from = try l.r.home(l.block, args[1]);
            const from_type = try l.r.typeOf(.{ .copy = from });
            const pointers: ?Shape = if (masked) null else try Shape.of(l.queue, from_type);
            const pointer = if (pointers) |p| p.elem else from_type;
            if (ts.tag(pointer) != .ptr or
                ts.get(pointer).ptr.ty != s.elem or
                (pointers != null and pointers.?.len != s.len))
            {
                return error.InvalidVector;
            }
            const start = try l.r.temporary(l.block, from_type, .{ .use = .{ .copy = from } });
            // The lanes of a masked call may be unaligned, so they move as bytes.
            const unit = if (masked)
                try ts.make(.{ .array = .{ .elem = .prim(.u8), .len = try l.r.integer(usz, s.width) } })
            else
                s.elem;
            const lanes = try l.r.a.alloc(V, s.len);
            defer l.r.a.free(lanes);
            for (lanes, 0..) |*out, i| {
                const has = try l.cast(
                    T.bool,
                    usz,
                    try l.bin(T.bool, .ne, try l.lane(m, mask_, i), try l.lit(m.elem, 0)),
                );
                const base = if (pointers) |p| try l.lane(p, start, i) else V{ .copy = start };
                var there = if (pointer == t)
                    base
                else
                    try l.val(t, .{ .cast = .{ .kind = .ptr_to_ptr, .value = base, .ty = t } });
                // A lane without its mask bit may lie outside the allocation, so its address is never formed.
                if (masked) {
                    there = try l.val(t, .{ .binary = .{
                        .op = .offset,
                        .lhs = there,
                        .rhs = try l.bin(usz, .mul, has, try l.lit(usz, i)),
                    } });
                }
                var chosen = try l.target(s, whole, i, has, there);
                if (masked) {
                    const bytes = try ts.make(.{ .ptr = .{ .ty = unit, .mutability = .mut } });
                    chosen = try l.val(bytes, .{ .cast = .{ .kind = .ptr_to_ptr, .value = chosen, .ty = bytes } });
                } else chosen = try l.val(t, .{ .use = chosen });
                const cell = try l.r.extend(chosen.copy, &.{.deref});
                if (op == .masked_store or op == .scatter) {
                    const v = try l.lane(s, whole, i);
                    try l.r.push(l.block, .{ .assign = .{
                        .place = cell,
                        .value = if (masked)
                            .{ .cast = .{ .kind = .transmute, .value = v, .ty = unit } }
                        else
                            .{ .use = v },
                    } });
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
            const word = try recipes.integer(s.width, false);
            var all = try l.lit(t, 0);
            for (0..s.len) |i| {
                const v = try l.lane(s, x, i);
                const sign = try l.bin(
                    word,
                    .shr,
                    if (word == s.elem) v else try l.cast(s.elem, word, v),
                    try l.lit(word, s.width * 8 - 1),
                );
                all = try l.bin(t, .bit_or, all, try l.bin(t, .shl, try l.cast(word, t, sign), try l.lit(t, i)));
            }
            return all;
        }
    };
}

/// Writes `dest`. The caller ends the block.
pub fn lower(
    r: anytype,
    queue: anytype,
    block: *g.BlockInfo,
    op: Op,
    args: []const g.Operand,
    place: g.Place,
    dest: T,
) !void {
    const l: Lanes(@TypeOf(r)) = .{ .r = r, .queue = queue, .block = block };
    if (op == .memory) return l.memory(op.memory, args, place);
    const result: ?g.Operand = switch (op) {
        .extract => .{ .copy = try l.numbered(
            try Shape.of(queue, try r.typeOf(args[0])),
            try r.home(block, args[0]),
            args[1],
        ) },
        .fold => |f| try l.fold(
            f,
            try Shape.of(queue, try r.typeOf(args[0])),
            try r.home(block, args[0]),
            if (args.len == 2) args[1] else null,
        ),
        .bitmask => try l.signs(try Shape.of(queue, try r.typeOf(args[0])), try r.home(block, args[0]), dest),
        else => null,
    };
    if (result) |v| return r.push(block, .{ .assign = .{ .place = place, .value = .{ .use = v } } });

    const out = try Shape.of(queue, dest);
    if (op == .insert) {
        const whole = try r.temporary(block, dest, .{ .use = args[0] });
        try r.push(block, .{ .assign = .{
            .place = try l.numbered(out, whole, args[1]),
            .value = .{ .use = args[2] },
        } });
        return r.push(block, .{ .assign = .{ .place = place, .value = .{ .use = .{ .copy = whole } } } });
    }
    const lanes = try r.a.alloc(g.Operand, out.len);
    defer r.a.free(lanes);
    if (op == .splat) {
        const v = try l.val(out.elem, .{ .use = args[0] });
        @memset(lanes, v);
        return l.build(out, place, lanes);
    }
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
            v.* = try l.recipe().choose(
                out.lane(r.ts),
                try l.bin(T.bool, .ne, bit, try l.lit(t, 0)),
                try l.lane(out, yes, i),
                try l.lane(out, no, i),
            );
        }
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
    const rest = if (op == .select) out else s;
    for (lanes, 0..) |*v, i| {
        const in = [3]g.Operand{
            try l.lane(s, x, i),
            if (args.len > 1) try l.lane(rest, y, i) else undefined,
            if (args.len == 3) try l.lane(rest, z, i) else undefined,
        };
        v.* = try l.recipe().lane(op, s.lane(r.ts), out.lane(r.ts), in[0..args.len]);
    }
    return l.build(out, place, lanes);
}
