//! Vector calls that both targets run in 128-bit registers, sixteen bytes at a
//! time. Every other vector call arrives here spelled out by lane.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const g = @import("../flow/graph.zig");
const lower = @import("lower.zig");
const places = @import("places.zig");
const floats = @import("floats.zig");
const values = @import("values.zig");
const lanes = @import("lanes.zig");
const soft = @import("soft.zig");
const constants = @import("constants.zig");
const C = lower.Context;
const V = ssa.ValueId;
const VectorOp = ssa.VectorOp;

pub const Op = struct {
    /// Bytes in the result, and in one lane.
    size: u32,
    lane: u32,
    kind: Kind,

    pub const Kind = union(enum) {
        direct: VectorOp,
        /// Eight bytes fit a general register.
        word: g.BinaryOp,
        /// `bias` flips the sign bits, which turns a signed order into the unsigned one.
        compare: struct { op: VectorOp, swap: bool = false, invert: bool = false, bias: bool = false },
        splat,
        sqrt,
        /// Two-lane doubles, rounded once.
        fused,
        /// The number of lanes in each input.
        shuffle: u32,
    };

    /// Whether it computes with halves as singles, which `soft.rooted` prepares.
    pub fn rootsHalves(op: Op) bool {
        return op.kind == .sqrt and op.lane == 2;
    }
    pub fn sized(width: u32, comptime ops: anytype) ?VectorOp {
        inline for (.{ 1, 2, 4, 8 }, 0..) |w, i| if (w == width) return if (@TypeOf(ops[i]) == @TypeOf(null)) null else @as(VectorOp, ops[i]);
        return null;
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
        .splat, .sqrt => 1,
        .shuffle, .fused => 3,
    };
    if (args.len != arity) return error.CallArity;
    if (op.kind == .splat) {
        const v = try repeated(c, try floats.bits(b, try c.operand(args[0]), .u64), op.lane);
        const base = try dest.address(c);
        var i: u32 = 0;
        while (i < op.size) : (i += 16) _ = try b.vector(.vsplat64, v, ssa.NONE, try at(c, base, i));
        return;
    }
    const x = try address(c, args[0]);
    if (op.kind == .direct and !op.kind.direct.vectorResult()) return dest.put(c, try b.vector(op.kind.direct, x, ssa.NONE, ssa.NONE));
    if (op.kind == .sqrt) {
        const base = try dest.address(c);
        // A root rounded to a single and then to a half is the root rounded once.
        const half = op.rootsHalves();
        const lane: ?ssa.IrType = if (half) null else if (op.lane == 4) .f32 else .f64;
        var i: u32 = 0;
        while (i < op.size) : (i += op.lane) {
            const home: places.Home = .{ .base = base, .offset = i, .size = @intCast(op.lane), .float = lane };
            const from: places.Home = .{ .base = x, .offset = i, .size = @intCast(op.lane), .float = lane };
            const v = try from.load(b);
            try home.store(b, if (half) try soft.root(c, v) else try b.fsqrt(v));
        }
        return;
    }
    const y = try address(c, args[1]);
    const base = try dest.address(c);
    switch (op.kind) {
        .splat, .sqrt => unreachable,
        .fused => {
            const z = try address(c, args[2]);
            // The instruction adds to its destination, which may be a factor.
            const sum = try temporary(c);
            var i: u32 = 0;
            while (i < op.size) : (i += 16) {
                if (op.size - i < 16) {
                    // One lane, with zeros beside it.
                    const factors = [2]V{ try temporary(c), try temporary(c) };
                    for ([3]V{ sum, factors[0], factors[1] }, [3]V{ z, x, y }) |to, from| {
                        try b.store64(to, try b.load64(from, i), 0);
                        try b.store64(to, try b.constU64(0), 8);
                    }
                    _ = try b.vector(.vmla_f64x2, factors[0], factors[1], sum);
                    try b.store64(base, try b.load64(sum, 0), i);
                    break;
                }
                _ = try b.vector(.vload128, try at(c, z, i), ssa.NONE, sum);
                _ = try b.vector(.vmla_f64x2, try at(c, x, i), try at(c, y, i), sum);
                _ = try b.vector(.vload128, sum, ssa.NONE, try at(c, base, i));
            }
        },
        .shuffle => |len| return shuffle(c, op, len, base, x, y, try .of(c.pool orelse return error.GapConstantPool, args[2], op.size / op.lane, 2 * len)),
        .word => |w| try b.store64(base, try lower.binary(b, .{ .bits = 64 }, w, try b.load64(x, 0), try b.load64(y, 0)), 0),
        .direct => |d| {
            var i: u32 = 0;
            while (i < op.size) : (i += 16) {
                const lhs = try at(c, x, i);
                const rhs = try at(c, y, i);
                const out = try at(c, base, i);
                if (d.packet()) |t| {
                    const left = try b.load128(t, lhs);
                    const right = try b.load128(t, rhs);
                    _ = try b.vector(.vstore128, try b.binary128(d, left, right), out, ssa.NONE);
                } else _ = try b.vector(d, lhs, rhs, out);
            }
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
