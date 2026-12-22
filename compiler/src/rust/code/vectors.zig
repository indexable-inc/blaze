//! Vector calls that both targets run in 128-bit registers, sixteen bytes at a
//! time. Every other vector call is spelled out by lane in `mono/vectors.zig`.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const g = @import("../flow/graph.zig");
const lower = @import("lower.zig");
const places = @import("places.zig");
const values = @import("values.zig");
const lanes = @import("../mono/vectors.zig");
const C = lower.Context;
const V = ssa.ValueId;
const VectorOp = ssa.VectorOp;

pub const Op = struct {
    /// Bytes in the result, and in one lane.
    size: u32,
    lane: u32,
    kind: Kind,

    const Kind = union(enum) {
        direct: VectorOp,
        /// Eight bytes fit a general register.
        word: g.BinaryOp,
        /// `bias` flips the sign bits, which turns a signed order into the unsigned one.
        compare: struct { op: VectorOp, swap: bool = false, invert: bool = false, bias: bool = false },
        splat,
        /// The number of lanes in each input.
        shuffle: u32,
    };
    const Element = enum { signed, unsigned, float };

    fn sized(width: u32, comptime ops: anytype) ?VectorOp {
        inline for (.{ 1, 2, 4, 8 }, 0..) |w, i| if (w == width) return if (@TypeOf(ops[i]) == @TypeOf(null)) null else @as(VectorOp, ops[i]);
        return null;
    }

    pub fn select(op: lanes.Op, size: u32, width: u32, elem: Element) ?Op {
        const bitwise = op == .binary and elem != .float and (op.binary == .bit_and or op.binary == .bit_or or op.binary == .bit_xor);
        if (bitwise and size == 8) return .{ .size = size, .lane = width, .kind = .{ .word = op.binary } };
        if (size % 16 != 0) return null;
        const kind: Kind = switch (op) {
            .splat => if (width > 8) return null else .splat,
            .binary => |b| .{ .direct = if (elem == .float) switch (b) {
                .add => sized(width, .{ null, null, .vadd_f32x4, .vadd_f64x2 }),
                .sub => sized(width, .{ null, null, .vsub_f32x4, .vsub_f64x2 }),
                .mul => sized(width, .{ null, null, .vmul_f32x4, .vmul_f64x2 }),
                .div => sized(width, .{ null, null, .vdiv_f32x4, .vdiv_f64x2 }),
                else => null,
            } orelse return null else switch (b) {
                .bit_and => .vand128,
                .bit_or => .vor128,
                .bit_xor => .vxor128,
                .add => sized(width, .{ .vadd_u8x16, .vadd_u16x8, .vadd_u32x4, .vadd_u64x2 }) orelse return null,
                .sub => sized(width, .{ .vsub_u8x16, .vsub_u16x8, .vsub_u32x4, .vsub_u64x2 }) orelse return null,
                .mul => sized(width, .{ null, .vmul_u16x8, null, .vmul_u64x2 }) orelse return null,
                else => return null,
            } },
            .bits => |b| .{ .direct = switch (b) {
                .saturating_add => if (elem == .signed) sized(width, .{ .vqadd_i8x16, .vqadd_i16x8, null, null }) else sized(width, .{ .vqadd_u8x16, .vqadd_u16x8, null, null }),
                .saturating_sub => if (elem == .signed) sized(width, .{ .vqsub_i8x16, .vqsub_i16x8, null, null }) else sized(width, .{ .vqsub_u8x16, .vqsub_u16x8, null, null }),
                else => null,
            } orelse return null },
            .compare => |b| blk: {
                if (elem == .float) return null;
                if (b == .eq or b == .ne) break :blk .{ .compare = .{ .op = sized(width, .{ .veq_u8x16, .veq_u16x8, .veq_u32x4, null }) orelse return null, .invert = b == .ne } };
                break :blk .{ .compare = .{
                    .op = sized(width, .{ .vgt_i8x16, .vgt_i16x8, .vgt_i32x4, null }) orelse return null,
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
};

fn at(c: *C, base: V, offset: u32) !V {
    return if (offset == 0) base else c.b.add(base, try c.b.constU64(offset));
}

fn temporary(c: *C) !V {
    return c.b.stackAlloc(16, 16);
}

/// The source is the destination itself or disjoint from it.
pub fn copy(c: *C, dest: V, src: V, size: u64) !void {
    const whole: u32 = @intCast(size & ~@as(u64, 15));
    var i: u32 = 0;
    while (i < whole) : (i += 16) _ = try c.b.vector(.vload128, try at(c, src, i), ssa.NONE, try at(c, dest, i));
    if (whole != size) try @import("arrays.zig").copyBytes(c, try at(c, dest, whole), try at(c, src, whole), size - whole);
}

/// `v` in every lane of `width` bytes.
fn repeated(c: *C, v: V, width: u32) !V {
    if (width == 8) return v;
    return c.b.mul(v, try c.b.constU64(std.math.maxInt(u64) / ((@as(u64, 1) << @intCast(8 * width)) - 1)));
}

fn address(c: *C, op: g.Operand) !V {
    const v = try values.read(c, op);
    return if (v == .memory) v.memory else error.InvalidVector;
}

pub fn emit(c: *C, op: Op, dest: places.Slot, args: []const g.Operand) !void {
    const b = c.b;
    const arity: usize = switch (op.kind) {
        .direct => |d| if (d.binary()) 2 else 1,
        .word, .compare => 2,
        .splat => 1,
        .shuffle => 3,
    };
    if (args.len != arity) return error.CallArity;
    if (op.kind == .splat) {
        const v = try repeated(c, try @import("floats.zig").bits(b, try c.operand(args[0]), .u64), op.lane);
        const base = try dest.address(c);
        var i: u32 = 0;
        while (i < op.size) : (i += 16) _ = try b.vector(.vsplat64, v, ssa.NONE, try at(c, base, i));
        return;
    }
    const x = try address(c, args[0]);
    if (op.kind == .direct and !op.kind.direct.vectorResult()) return dest.put(c, try b.vector(op.kind.direct, x, ssa.NONE, ssa.NONE));
    const y = try address(c, args[1]);
    const base = try dest.address(c);
    switch (op.kind) {
        .splat => unreachable,
        .shuffle => |len| return shuffle(c, op, len, base, x, y, try .of(c.pool orelse return error.GapConstantPool, args[2], op.size / op.lane, 2 * len)),
        .word => |w| try b.store64(base, try lower.binary(b, .{ .bits = 64 }, w, try b.load64(x, 0), try b.load64(y, 0)), 0),
        .direct => |d| {
            var i: u32 = 0;
            while (i < op.size) : (i += 16) _ = try b.vector(d, try at(c, x, i), try at(c, y, i), try at(c, base, i));
        },
        .compare => |k| {
            const flip = if (k.bias) try b.vector(.vsplat64, try repeated(c, try b.constU64(@as(u64, 1) << @intCast(8 * op.lane - 1)), op.lane), ssa.NONE, try temporary(c)) else ssa.NONE;
            const ones = if (k.invert) try b.vector(.vsplat64, try b.constU64(std.math.maxInt(u64)), ssa.NONE, try temporary(c)) else ssa.NONE;
            var i: u32 = 0;
            while (i < op.size) : (i += 16) {
                var in = [2]V{ try at(c, if (k.swap) y else x, i), try at(c, if (k.swap) x else y, i) };
                if (k.bias) for (&in) |*v| {
                    v.* = try b.vector(.vxor128, v.*, flip, try temporary(c));
                };
                const out = try at(c, base, i);
                if (!k.invert) {
                    _ = try b.vector(k.op, in[0], in[1], out);
                } else _ = try b.vector(.vxor128, try b.vector(k.op, in[0], in[1], try temporary(c)), ones, out);
            }
        },
    }
}

/// The instruction that alternates the lanes of one half of each input.
fn interleave(op: Op, len: u32, idx: lanes.Indices) ?struct { op: VectorOp, x: bool, y: bool } {
    const count = op.size / op.lane;
    if (op.size != 16 or len != count) return null;
    const half = count / 2;
    const first = idx.at(0);
    const second = idx.at(1);
    if (first % len % half != 0 or second % len != first % len) return null;
    for (0..half) |i| if (idx.at(2 * i) != first + i or idx.at(2 * i + 1) != second + i) return null;
    const upper = first % len != 0;
    return .{ .x = first < len, .y = second < len, .op = (if (upper)
        Op.sized(op.lane, .{ .vhigh_u8x16, .vhigh_u16x8, .vhigh_u32x4, .vhigh_u64x2 })
    else
        Op.sized(op.lane, .{ .vlow_u8x16, .vlow_u16x8, .vlow_u32x4, .vlow_u64x2 })) orelse return null };
}

/// Lanes that stay neighbours move as one word. Every load comes before the
/// first store, because the result may be an input.
fn shuffle(c: *C, op: Op, len: u32, dest: V, x: V, y: V, idx: lanes.Indices) !void {
    const b = c.b;
    if (interleave(op, len, idx)) |z| {
        _ = try b.vector(z.op, if (z.x) x else y, if (z.y) x else y, dest);
        return;
    }
    const count = op.size / op.lane;
    const Move = struct { home: places.Home, value: V };
    var moves: std.ArrayList(Move) = .empty;
    defer moves.deinit(b.allocator);
    var i: u32 = 0;
    while (i < count) {
        const from = idx.at(i);
        var n: u32 = 1;
        // A run may not cross from the first input into the second.
        while (i + n < count and idx.at(i + n) == from + n and (from + n) % len != 0 and n * op.lane < 8) n += 1;
        while (!std.math.isPowerOfTwo(n)) n -= 1;
        const unit: u8 = std.math.cast(u8, n * op.lane) orelse return error.GapVectorLane;
        if (unit > 8) return error.GapVectorLane;
        const src: places.Home = .{ .base = if (from < len) x else y, .offset = from % len * op.lane, .size = unit };
        try moves.append(b.allocator, .{ .home = .{ .base = dest, .offset = i * op.lane, .size = unit }, .value = try src.load(b) });
        i += n;
    }
    for (moves.items) |m| try m.home.store(b, m.value);
}
