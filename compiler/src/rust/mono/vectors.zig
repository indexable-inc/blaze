//! Vector intrinsics lane by lane on the graph. The scalar rules define every
//! lane, so the constant evaluator and native code cannot disagree about one.
//! `native` replaces a whole call where both targets have the instruction.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const constants = @import("../code/constants.zig");
const T = ty.Term;
const bits = @import("bits.zig");
const code = @import("../code/vectors.zig");
const Native = code.Op;

pub const Op = union(enum) {
    binary: g.BinaryOp,
    /// A lane is all ones for true.
    compare: g.BinaryOp,
    bits: bits.Op,
    neg,
    abs,
    cast,
    shuffle,
    splat,
    extract,
    insert,
    select,
    bitmask,
    fold: Fold,

    pub const Fold = enum { add, mul, bit_and, bit_or, bit_xor, min, max, add_ordered, mul_ordered, all, any };

    pub fn arity(op: Op) usize {
        return switch (op) {
            .bits => |b| b.arity(),
            .neg, .abs, .cast, .splat, .bitmask => 1,
            .binary, .compare, .extract => 2,
            .shuffle, .insert, .select => 3,
            .fold => |f| if (f == .add_ordered or f == .mul_ordered) 2 else 1,
        };
    }
};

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
        const array = try fold.erase(ts, try queue.layout.fieldType(def.variants[0].fields[0], adt.args));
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
        const indices = try code.Indices.of(&queue.pool, args[2], out.len, 2 * s.len);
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

test "rust.code vector lanes, instructions and the evaluator agree" {
    const dispatch = @import("../code/dispatch.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[repr(simd)] struct S<E,const N:usize>([E;N]); impl<E,const N:usize> Duplicable for S<E,N> {}
        \\struct I<const N:usize>([u32;N]);
        \\const fn one(a:[u64;1])->u64{a[0]}
        \\const fn two(a:[u64;2])->u64{a[0]^(a[1]<<1)^(a[1]>>63)}
        \\const fn four(a:[u64;4])->u64{a[0]^(a[1]<<1)^(a[1]>>63)^(a[2]<<2)^(a[2]>>62)^(a[3]<<3)^(a[3]>>61)}
        \\
    ;
    // Lanes at the edges of every width, some equal in both inputs.
    const inputs = [2][]const u8{
        "0x80ff7f0001fe8081u64,0x7fffffff80000000u64,0x0102030405060708u64,0xfffffffffffffffeu64",
        "0x80017f00ff028180u64,0x7fffffff7fffffffu64,0x0107030a05000708u64,0x0000000100000002u64",
    };
    // Ordinary numbers for floats: exact, so both sides round alike.
    const floats = [2][]const u8{ "3.5,-2.0,0.0,1024.0,-0.0,7.0,100.0,-9.25", "0.5,-2.0,4.0,-3.0,8.0,7.0,-1.0,2.0" };
    var failed: usize = 0;
    const Case = struct { ops: []const u8, types: []const u8, sizes: []const u32 = &.{ 8, 16, 32 }, form: enum { two, one, mask, count } = .two };
    for ([_]Case{
        .{ .ops = "add sub mul and or xor saturating_add saturating_sub", .types = "u8 i8 u16 i16 u32 i32 u64 i64" },
        .{ .ops = "eq ne lt le gt ge", .types = "u8 i8 u16 i16 u32 i32 u64 i64", .form = .mask },
        .{ .ops = "neg bswap bitreverse", .types = "i8 i16 i32 i64", .form = .one, .sizes = &.{16} },
        .{ .ops = "ctlz cttz ctpop", .types = "u8 u16 i32 u64", .form = .one, .sizes = &.{16} },
        .{ .ops = "add sub mul div", .types = "f32 f64" },
        .{ .ops = "eq ne lt le gt ge", .types = "f32 f64", .form = .mask, .sizes = &.{16} },
        .{ .ops = "neg fabs", .types = "f32 f64", .form = .one },
        .{ .ops = "bitmask", .types = "i8 u8", .form = .count, .sizes = &.{ 8, 16 } },
    }) |case| {
        var types = std.mem.tokenizeScalar(u8, case.types, ' ');
        while (types.next()) |t| for (case.sizes) |size| {
            const float = t[0] == 'f';
            const width = try std.fmt.parseInt(u32, t[1..], 10) / 8;
            const n = size / width;
            var text: std.Io.Writer.Allocating = .init(a);
            const w = &text.writer;
            try w.writeAll(prelude);
            var ops = std.mem.tokenizeScalar(u8, case.ops, ' ');
            var body: std.Io.Writer.Allocating = .init(a);
            var count: u32 = 0;
            while (ops.next()) |op| : (count += 1) {
                const mask = try std.fmt.allocPrint(a, "S<i{d},{d}>", .{ width * 8, n });
                const vector = try std.fmt.allocPrint(a, "S<{s},{d}>", .{ t, n });
                switch (case.form) {
                    .two => try w.print("#[rustc_intrinsic] const unsafe fn simd_{s}<T>(x:T,y:T)->T;", .{op}),
                    .one => try w.print("#[rustc_intrinsic] const unsafe fn simd_{s}<T>(x:T)->T;", .{op}),
                    .mask => try w.print("#[rustc_intrinsic] const unsafe fn simd_{s}<T,U>(x:T,y:T)->U;", .{op}),
                    .count => try w.print("#[rustc_intrinsic] const unsafe fn simd_{s}<T,U>(x:T)->U;", .{op}),
                }
                const digest = if (size == 8) "one" else if (size == 16) "two" else "four";
                const args = if (case.form == .two or case.form == .mask) "x,y" else "x";
                if (case.form == .count)
                    try body.writer.print("let v:u{d}=unsafe{{simd_{s}::<{s},u{d}>(x)}}; h=(h<<7)^(h>>57)^(v as u64);", .{ n, op, vector, n })
                else
                    try body.writer.print("let v:{s}=unsafe{{simd_{s}({s})}}; h=(h<<7)^(h>>57)^{s}(unsafe{{transmute(v)}});", .{ if (case.form == .mask) mask else vector, op, args, digest });
            }
            try w.writeAll("const fn run()->u64{let mut h=0u64;");
            for ("xy", if (float) floats else inputs) |name, all| {
                var it = std.mem.splitScalar(u8, all, ',');
                try w.print("let {c}:S<{s},{d}>=", .{ name, t, n });
                if (float) try w.writeAll("S([") else try w.writeAll("unsafe{transmute([");
                for (0..if (float) n else size / 8) |_| try w.print("{s},", .{it.next().?});
                try w.writeAll(if (float) "]);" else "])};");
            }
            try w.print("{s} h}} const K:u64=run(); fn f()->i32{{if run()==K {{37}} else {{0}}}} ", .{body.written()});
            dispatch.expectSource(text.written(), 37) catch |err| {
                std.debug.print("vector case {t}: {s} of {s} in {d} bytes\n", .{ err, case.ops, t, size });
                failed += 1;
            };
        };
    }
    try std.testing.expectEqual(0, failed);
}

test "rust.code vector shuffles, casts and lane access" {
    const dispatch = @import("../code/dispatch.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_shuffle<T,U,V>(x:T,y:T,i:U)->V;
        \\#[rustc_intrinsic] const unsafe fn simd_cast<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_splat<T,U>(x:U)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_select<M,T>(m:M,x:T,y:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_extract<T,U>(x:T,i:u32)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_extract_dyn<T,U>(x:T,i:u32)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_insert<T,U>(x:T,i:u32,v:U)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_add_ordered<T,U>(x:T,y:U)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_max<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_bitmask<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_any<T>(x:T)->bool;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_all<T>(x:T)->bool;
        \\#[repr(simd)] struct S<E,const N:usize>([E;N]); impl<E,const N:usize> Duplicable for S<E,N> {}
        \\#[repr(simd)] struct I<const N:usize>([u32;N]);
        \\#[rustc_intrinsic] const fn size_of<T>()->usize; #[rustc_intrinsic] const fn align_of<T>()->usize;
        \\const A:S<u8,16> =S([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]);
        \\const B:S<u8,16> =S([16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]);
        \\const F:S<i32,4> =S([-1,2,-3,400]);
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    // Each `run` gives 37 when compiled and when evaluated.
    for ([_][]const u8{
        // Interleaved low and high halves, in either order of inputs.
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([0,16,1,17,2,18,3,19,4,20,5,21,6,22,7,23])}); (v.0[1]+v.0[3]) as i32+v.0[14] as i32-3",
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([24,8,25,9,26,10,27,11,28,12,29,13,30,14,31,15])}); (v.0[0]+v.0[1]) as i32+v.0[2] as i32-20",
        // Halves, joins, windows across both inputs, and a reversal.
        "let v:S<u8,8> =simd_shuffle(A,A,const{I([8,9,10,11,12,13,14,15])}); (v.0[0]+v.0[7]) as i32+14",
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20])}); (v.0[10]+v.0[11]) as i32+v.0[0] as i32+1",
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0])}); (v.0[0]+v.0[1]) as i32+v.0[15] as i32+8",
        "let v:S<u8,32> =simd_shuffle(A,B,const{I([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])}); v.0[31] as i32+v.0[6] as i32",
        // The result replaces an input.
        "let mut v=F; v=simd_shuffle(v,v,const{I([3,0,1,2])}); v.0[0]+v.0[1]+v.0[2]-364",
        // Padding follows three and six lanes.
        "let v:S<u8,3> =simd_shuffle(A,B,const{I([17,2,1])}); let w:S<u8,6> =simd_shuffle(v,v,const{I([0,3,1,4,2,5])}); let n:S<i32,6> =simd_cast(w); let s:i32=simd_reduce_add_ordered(n,-3); s+n.0[5]-2+simd_bitmask::<S<i8,3>,u8>(S([-1,1,1])) as i32",
        "let v:S<u8,2> =simd_shuffle(A,B,const{I([30,7])}); (v.0[0]+v.0[1]) as i32",
        // Casts widen by the sign of the source, narrow by truncation, and round floats toward zero.
        "let v:S<i64,4> =simd_cast(F); let w:S<u8,4> =simd_cast(v); (v.0[0]+v.0[1]) as i32+w.0[3] as i32+w.0[0] as i32-363",
        "let v:S<u16,16> =simd_cast(B); v.0[15] as i32+v.0[0] as i32-10",
        "let v:S<f64,4> =simd_cast(F); let w:S<f32,4> =simd_cast(v); let u:S<i32,4> =simd_cast(w); u.0[0]+u.0[1]+u.0[2]+u.0[3]-361",
        "let x:S<f32,2> =S([-3.75,40.5]); let v:S<i16,2> =simd_cast(x); (v.0[0]+v.0[1]) as i32",
        "let v:S<u8,16> =simd_splat(9u8); let w:S<u16,8> =simd_splat(300u16); let u:S<f32,4> =simd_splat(2.0f32); let i:S<i32,4> =simd_cast(u); v.0[15] as i32+w.0[7] as i32+i.0[3]-274",
        "let m:S<i32,4> =S([-1,0,-1,0]); let v:S<i32,4> =simd_splat(39); let r=simd_select(m,v,F); r.0[0]+r.0[1]+r.0[2]-43",
        "let v:S<u8,16> =simd_insert(A,const{3},30u8); let x:u8=simd_extract(v,const{3}); let y:u8=simd_extract(v,2); x as i32+y as i32+5",
        "let mut i=5u32; i=i+2; let x:u8=simd_extract_dyn(B,i); x as i32+14",
        "let s:u8=simd_reduce_add_ordered(A,1u8); let m:i32=simd_reduce_max(F); s as i32+m-484",
        "let z:S<i8,16> =simd_splat(0i8); let m:S<i8,16> =simd_splat(-1i8); if simd_reduce_any(z) {0} else if simd_reduce_any(simd_insert(z,9,-1i8)) {if simd_reduce_all(m) {37} else {1}} else {2}",
        // A size is a power of two; a local has its whole alignment.
        "(size_of::<S<u8,3>>()+align_of::<S<u32,3>>()+size_of::<S<u64,2>>()) as i32+1",
        "struct H{n:u8,v:S<u32,8>} let h=H{n:1,v:simd_splat(18u32)}; let g=h.v; let p=&g; (p.0[7]+h.v.0[0]) as i32+h.n as i32",
    }) |case| dispatch.expectSource(try std.mem.concat(a, u8, &.{ prelude, "const fn run()->i32{unsafe{", case, "}} const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}} " }), 37) catch |err| {
        std.debug.print("vector case {t}: {s}\n", .{ err, case });
        failed += 1;
    };
    try std.testing.expectEqual(0, failed);
}
