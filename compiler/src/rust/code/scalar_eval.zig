const std = @import("std");
const graph = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const enums = std.enums;
const math = std.math;

/// Zig's own x86-64 generator reads the f16 of Apple's `__truncdfhf2` from the wrong register. The way through f128
/// rounds once.
pub fn cast(comptime To: type, x: anytype) To {
    if (To == f16 and @TypeOf(x) == f64 and @import("builtin").zig_backend == .stage2_x86_64) {
        return @floatCast(@as(f128, x));
    }
    return @floatCast(x);
}

pub const Float = enum {
    half,
    single,
    double,
    quad,

    pub fn of(t: ty.Ty) ?Float {
        inline for (comptime enums.values(Float)) |f| if (t == ty.Ty.prim(f.prim())) return f;
        return null;
    }

    fn prim(self: Float) ty.Prim {
        return switch (self) {
            .half => .f16,
            .single => .f32,
            .double => .f64,
            .quad => .f128,
        };
    }

    fn Of(comptime self: Float) type {
        return switch (self) {
            .half => f16,
            .single => f32,
            .double => f64,
            .quad => f128,
        };
    }

    pub fn bytes(self: Float) u8 {
        return switch (self) {
            inline else => |f| @sizeOf(f.Of()),
        };
    }

    pub fn isNan(self: Float, value: u128) bool {
        return switch (self) {
            inline else => |f| math.isNan(decode(f.Of(), value)),
        };
    }

    pub fn negate(self: Float, value: u128) u128 {
        return value ^ (@as(u128, 1) << @intCast(self.bytes() * 8 - 1));
    }

    pub fn binary(self: Float, op: graph.BinaryOp, x: u128, y: u128, dest: ty.Ty) !u128 {
        return switch (self) {
            inline else => |f| compute(f, op, x, y, dest),
        };
    }

    pub fn convert(self: Float, bits: u128, to: Float) u128 {
        if (self == to) return bits;
        return switch (self) {
            inline else => |f| switch (to) {
                inline else => |d| encode(cast(d.Of(), decode(f.Of(), bits))),
            },
        };
    }

    pub fn fromInt(self: Float, extended: u128, signed: bool) u128 {
        return switch (self) {
            inline else => |f| encode(fromInteger(f.Of(), extended, signed)),
        };
    }

    pub fn toInt(self: Float, bits: u128, width: u8, signed: bool) !u128 {
        // Widening is exact and makes the bound of u128 finite.
        const x: f128 = switch (self) {
            inline else => |f| decode(f.Of(), bits),
        };
        if (math.isNan(x)) return 0;
        switch (width) {
            inline 1, 2, 4, 8, 16 => |n| {
                if (signed) return saturate(@Int(.signed, 8 * n), x);
                return saturate(@Int(.unsigned, 8 * n), x);
            },
            else => return error.InvalidIntegerWidth,
        }
    }
};

fn fromInteger(comptime F: type, value: u128, signed: bool) F {
    return if (signed) @floatFromInt(@as(i128, @bitCast(value))) else @floatFromInt(value);
}

fn saturate(comptime T: type, x: f128) u128 {
    const low = math.minInt(T);
    const high = math.maxInt(T);
    // A rounded high bound is the next power of two, so no representable
    // out-of-range input below it can reach @intFromFloat.
    const value: T = if (x <= @as(f128, @floatFromInt(low)))
        low
    else if (x >= @as(f128, @floatFromInt(high)))
        high
    else
        @intFromFloat(x);
    return @as(@Int(.unsigned, @bitSizeOf(T)), @bitCast(value));
}

fn decode(comptime F: type, bits: u128) F {
    return @bitCast(@as(@Int(.unsigned, @bitSizeOf(F)), @truncate(bits)));
}

fn encode(x: anytype) u128 {
    return @as(@Int(.unsigned, @bitSizeOf(@TypeOf(x))), @bitCast(x));
}

/// The machines differ in the sign of the NaN that two numbers give, and a constant may not depend on where it was
/// built.
fn made(x: anytype, y: @TypeOf(x), result: @TypeOf(x)) @TypeOf(x) {
    return if (math.isNan(result) and !math.isNan(x) and !math.isNan(y)) math.nan(@TypeOf(x)) else result;
}

fn compute(comptime float: Float, op: graph.BinaryOp, a: u128, b: u128, dest: ty.Ty) !u128 {
    const F = float.Of();
    const x = decode(F, a);
    const y = decode(F, b);
    switch (op) {
        .eq, .ne, .lt, .le, .gt, .ge => if (dest != ty.Ty.bool) return error.InvalidComparisonType,
        .add, .sub, .mul, .div, .rem => if (dest != ty.Ty.prim(float.prim())) return error.InvalidFloatType,
        .cmp => return error.GapThreeWayComparison,
        .bit_and, .bit_or, .bit_xor, .shl, .shr, .offset => return error.InvalidFloatOperation,
    }
    return switch (op) {
        .add => encode(made(x, y, x + y)),
        .sub => encode(made(x, y, x - y)),
        .mul => encode(made(x, y, x * y)),
        .div => encode(made(x, y, x / y)),
        .rem => encode(if (y == 0 or math.isInf(x)) math.nan(F) else @rem(x, @abs(y))),
        .eq => @intFromBool(x == y),
        .ne => @intFromBool(x != y),
        .lt => @intFromBool(x < y),
        .le => @intFromBool(x <= y),
        .gt => @intFromBool(x > y),
        .ge => @intFromBool(x >= y),
        .cmp, .bit_and, .bit_or, .bit_xor, .shl, .shr, .offset => unreachable,
    };
}

test "rust.code.eval floats preserve signs and saturate integer casts" {
    const t = std.testing;
    inline for (.{ f32, f64 }) |F| {
        const term = ty.Ty.prim(if (F == f32) .f32 else .f64);
        const float = Float.of(term).?;
        const nan = encode(math.nan(F));
        const inf = encode(math.inf(F));
        const zero = encode(@as(F, 0));
        const negative = encode(@as(F, -3.75));
        try t.expectEqual(0, try float.toInt(nan, 16, true));
        try t.expectEqual(0, try float.toInt(negative, 8, false));
        try t.expectEqual(253, try float.toInt(negative, 1, true));
        try t.expectEqual(math.maxInt(u128), try float.toInt(inf, 16, false));
        try t.expectEqual(@as(u128, 1) << 127, try float.toInt(float.negate(inf), 16, true));
        try t.expectEqual(1, try float.binary(.ne, nan, nan, .bool));
        try t.expectEqual(0, try float.binary(.le, nan, zero, .bool));
        try t.expectEqual(float.negate(inf), try float.binary(.div, negative, zero, term));
        try t.expectEqual(encode(@as(F, -1.75)), try float.binary(.rem, negative, encode(@as(F, -2)), term));
        for ([_]graph.BinaryOp{ .div, .rem }) |op| try t.expectEqual(nan, try float.binary(op, zero, zero, term));
        try t.expectEqual(nan, try float.binary(.sub, inf, inf, term));
        try t.expectEqual(nan, try float.binary(.mul, inf, zero, term));
        try t.expect(math.isNan(decode(F, try float.binary(.rem, negative, zero, term))));
        try t.expectEqual(encode(@as(F, -1)), float.fromInt(math.maxInt(u128), true));
    }
}

const layout = @import("../layout/mod.zig");
pub const Int = struct {
    bytes: u8,
    signed: bool,
    /// Bits at the top of the storage that repeat the sign, or are zero.
    spare: u8 = 0,

    const Prims = enums.EnumArray(ty.Prim, ?Int);
    const integers = blk: {
        var out: Prims = .initFill(null);
        for (enums.values(ty.Prim)) |p| {
            const signed = switch (p) {
                .bool, .u8, .u16, .char, .u32, .usize, .u64, .u128 => false,
                .i8, .i16, .i32, .isize, .i64, .i128 => true,
                .str, .never, .f16, .f32, .f64, .f128 => continue,
            };
            out.set(p, .{ .bytes = @intCast(layout.primitive(p, 8).size), .signed = signed });
        }
        break :blk out;
    };
    const stored = blk: {
        var out = integers;
        for (enums.values(Float)) |f| out.set(f.prim(), .{ .bytes = f.bytes(), .signed = false });
        break :blk out;
    };

    /// Every step of an evaluation asks this, so a primitive type is one load.
    pub fn primitive(ts: ty.Types, t: ty.Ty) ?Int {
        return stored.get(ts.fixed(ty.primOf(t) orelse return null));
    }

    pub fn integer(ts: ty.Types, p: ty.Prim) ?Int {
        return integers.get(ts.fixed(p));
    }

    pub fn of(ts: ty.Types, whole: ty.Ty) !Int {
        if (ty.primOf(whole)) |p| return integer(ts, p) orelse error.GapNonInteger;
        const t = ts.bare(whole);
        if (ts.tag(t) == .arbitrary_int) {
            const v = ts.get(t).arbitrary_int.value;
            const size: u8 = @intCast((try layout.widths.scalar(ts, t)).size);
            return .{ .bytes = size, .signed = v.signed, .spare = size * 8 - v.bits };
        }
        return integer(ts, ty.primOf(t) orelse return error.GapNonInteger) orelse error.GapNonInteger;
    }

    pub fn storage(ts: ty.Types, t: ty.Ty) !Int {
        return primitive(ts, t) orelse of(ts, t);
    }

    pub fn mask(self: Int) u128 {
        return if (self.bytes > 8) math.maxInt(u128) else @as(u64, math.maxInt(u64)) >> @intCast(64 - self.bytes * 8);
    }

    pub fn extend(self: Int, bits: u128) u128 {
        const high = self.mask() ^ (self.mask() >> 1);
        return if (self.signed and bits & high != 0) bits | ~self.mask() else bits;
    }

    /// The bits of the value itself, without what fills the storage.
    pub fn low(self: Int, bits: u128) u128 {
        return bits & (self.mask() >> @intCast(self.spare));
    }

    /// The low bits as the storage holds them.
    pub fn word(self: Int, bits: u128) u128 {
        if (self.spare == 0) return bits & self.mask();
        const v = self.low(bits);
        const sign = (self.mask() >> @intCast(self.spare)) +% 1 >> 1;
        return if (self.signed and self.spare != 0 and v & sign != 0) (v | ~(sign - 1)) & self.mask() else v;
    }

    /// The nearest value to a value of the storage.
    pub fn clamp(self: Int, bits: u128) u128 {
        if (self.spare == 0 or self.word(bits) == bits) return bits;
        const max = self.mask() >> @intCast(self.spare + @intFromBool(self.signed));
        return if (self.signed and self.extend(bits) >> 127 != 0) ~max & self.mask() else max;
    }

    /// An odd width computes in 128 bits, where only a product can overflow.
    fn odd(self: Int, op: graph.BinaryOp, x: u128, y: u128) !Result {
        const width = self.bytes * 8 - self.spare;
        const shift = op == .shl or op == .shr;
        const a = self.extend(x);
        const b = if (shift) y % width else self.extend(y);
        const r = if (self.signed) try computeInteger(i128, op, a, b) else try computeInteger(u128, op, a, b);
        switch (op) {
            .eq, .ne, .lt, .le, .gt, .ge => return r,
            .shl, .shr => return .{ .bits = self.word(r.bits), .overflow = y >= width },
            .div, .rem => if (self.signed and b == math.maxInt(u128) and self.low(0 -% a) == self.low(a) and a != 0)
                return error.DivisionOverflow,
            .add, .sub, .mul, .bit_and, .bit_or, .bit_xor => {},
            .cmp, .offset => unreachable,
        }
        const bits = self.word(r.bits);
        return .{ .bits = bits, .overflow = r.overflow or self.extend(bits) != r.bits };
    }

    pub fn binary(self: Int, op: graph.BinaryOp, x: u128, y: u128) !Result {
        if (self.spare != 0) return self.odd(op, x, y);
        switch (self.bytes) {
            inline 1, 2, 4, 8, 16 => |n| {
                if (self.signed) return computeInteger(@Int(.signed, 8 * n), op, x, y);
                return computeInteger(@Int(.unsigned, 8 * n), op, x, y);
            },
            else => unreachable,
        }
    }
};

const Result = struct { bits: u128, overflow: bool = false };

fn computeInteger(comptime T: type, op: graph.BinaryOp, x: u128, y: u128) !Result {
    const width = @bitSizeOf(T);
    const U = @Int(.unsigned, width);
    const lhs: T = @bitCast(@as(U, @truncate(x)));
    const rhs: T = @bitCast(@as(U, @truncate(y)));
    const shift: math.Log2Int(T) = @truncate(y);
    var overflow = false;
    const result: T = switch (op) {
        .add, .sub, .mul => blk: {
            const r = if (op == .add)
                @addWithOverflow(lhs, rhs)
            else if (op == .sub)
                @subWithOverflow(lhs, rhs)
            else
                @mulWithOverflow(lhs, rhs);
            overflow = r[1] != 0;
            break :blk r[0];
        },
        .div, .rem => blk: {
            if (rhs == 0) return error.DivisionByZero;
            if (comptime math.minInt(T) < 0) {
                if (lhs == math.minInt(T) and rhs == -1) return error.DivisionOverflow;
            }
            break :blk if (op == .div) @divTrunc(lhs, rhs) else @rem(lhs, rhs);
        },
        .bit_xor => lhs ^ rhs,
        .bit_and => lhs & rhs,
        .bit_or => lhs | rhs,
        .shl, .shr => blk: {
            overflow = y >= width;
            break :blk if (op == .shl) lhs << shift else lhs >> shift;
        },
        .eq => @intFromBool(lhs == rhs),
        .ne => @intFromBool(lhs != rhs),
        .lt => @intFromBool(lhs < rhs),
        .gt => @intFromBool(lhs > rhs),
        .le => @intFromBool(lhs <= rhs),
        .ge => @intFromBool(lhs >= rhs),
        .cmp => return error.GapThreeWayComparison,
        .offset => return error.GapPointerArithmetic,
    };
    return .{ .bits = @as(U, @bitCast(result)), .overflow = overflow };
}

test "rust.code.eval integer boundaries, signed shifts and faults" {
    const t = std.testing;
    const Case = struct { int: Int, op: graph.BinaryOp, a: u128, b: u128, expected: u128, overflow: bool = false };
    const byte: Int = .{ .bytes = 1, .signed = true };
    const wide: Int = .{ .bytes = 16, .signed = false };
    for ([_]Case{
        .{ .int = byte, .op = .add, .a = 127, .b = 1, .expected = 128, .overflow = true },
        .{ .int = byte, .op = .sub, .a = 128, .b = 1, .expected = 127, .overflow = true },
        .{ .int = byte, .op = .shr, .a = 128, .b = 9, .expected = 192, .overflow = true },
        .{ .int = byte, .op = .div, .a = 249, .b = 3, .expected = 254 },
        .{ .int = byte, .op = .rem, .a = 249, .b = 3, .expected = 255 },
        .{ .int = wide, .op = .mul, .a = 1 << 127, .b = 2, .expected = 0, .overflow = true },
    }) |c| {
        const result = try c.int.binary(c.op, c.a, c.b);
        try t.expectEqual(c.expected, result.bits);
        try t.expectEqual(c.overflow, result.overflow);
    }
    try t.expectError(error.DivisionOverflow, byte.binary(.rem, 128, 255));
    try t.expectError(error.DivisionByZero, wide.binary(.div, 1, 0));
}

test "rust.code.eval checked overflow branches through a reference and respects storage death" {
    const t = std.testing;
    const g = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(g);
    try g.init(t.allocator);
    defer g.deinit();
    const ts: ty.Types = .{ .global = g };
    const pair = try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, .i32), .of(.ty, .bool) }) } });
    const ptr = try ts.make(.{ .ref = .{ .ty = .i32, .region = .re_erased, .mutability = .not } });
    const origin: @import("../body/hir.zig").Origin = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = .none },
        .token = @fromBackingInt(0),
    };
    var locals: [5]graph.LocalInfo = undefined;
    for (&locals, [_]ty.Ty{ .i32, .i32, .i32, pair, ptr }) |*local, local_ty| {
        local.* = .{ .ty = local_ty, .mutable = true, .origin = origin };
    }
    const a: graph.Place = .of(@fromBackingInt(1));
    const b: graph.Place = .of(@fromBackingInt(2));
    const c: graph.Place = .of(@fromBackingInt(3));
    const d: graph.Place = .of(@fromBackingInt(4));
    const low: graph.Place = .{ .local = c.local, .path = .{ .len = 1 } };
    const high: graph.Place = .{ .local = c.local, .path = .{ .start = 1, .len = 1 } };
    const deref: graph.Place = .{ .local = d.local, .path = .{ .start = 2, .len = 1 } };
    var statements = [_]graph.Statement{
        .{ .assign = .{
            .place = c,
            .value = .{ .checked = .{ .op = .add, .lhs = .{ .copy = a }, .rhs = .{ .copy = b } } },
        } },
        .{ .assign = .{ .place = d, .value = .{ .ref = .{ .region = .erased, .kind = .shared, .place = low } } } },
        .{ .assume = .{ .copy = high } },
        .{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .copy = deref } } } },
    };
    const body: graph.Body = .{
        .phase = .lowered,
        .owner = .none,
        .args = 2,
        .locals = &locals,
        .blocks = &.{
            .{
                .origin = origin,
                .statements = .{ .len = 2 },
                .terminator = .{ .switch_int = .{
                    .value = .{ .copy = high },
                    .ty = .bool,
                    .targets = .{ .len = 1 },
                    .otherwise = .entry,
                } },
            },
            .{ .origin = origin, .statements = .{ .start = 2, .len = 2 }, .terminator = .return_ },
        },
        .statements = &statements,
        .statement_origins = &@as([4]@TypeOf(origin), @splat(origin)),
        .projections = &.{
            .{ .field = .{ .index = 0, .ty = .i32 } },
            .{ .field = .{ .index = 1, .ty = .bool } },
            .deref,
        },
        .targets = &.{.{ .value = 1, .block = @fromBackingInt(1) }},
        .operands = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    try t.expectEqual(0x80000000, try @import("eval.zig").eval(t.allocator, ts, &body, &.{ 0x7fffffff, 1 }));
    try t.expectError(error.EvalLimit, @import("eval.zig").evalWithFuel(t.allocator, ts, &body, &.{ 0, 0 }, 9));
    statements[2] = .{ .storage_dead = c.local };
    try t.expectError(error.DanglingPointer, @import("eval.zig").eval(t.allocator, ts, &body, &.{ 0x7fffffff, 1 }));
}
