//! Vector calls that both targets run in 128-bit registers, sixteen bytes at a
//! time. What an operation means is in `recipes.zig`. Every other vector call arrives here spelled out by lane.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const g = @import("../flow/graph.zig");
const lower = @import("lower.zig");
const places = @import("places.zig");
const floats = @import("floats.zig");
const values = @import("values.zig");
const lanes = @import("lanes.zig");
const soft = @import("soft.zig");
const registers = @import("registers.zig");
const ty = @import("../types/ty.zig");
const Recipe = registers.Recipe;
const C = lower.Context;
const V = ssa.ValueId;
const VectorOp = ssa.VectorOp;
const ArrayList = std.ArrayList;
const math = std.math;

pub const Op = struct {
    /// Bytes in the result, and in one lane.
    size: u32,
    lane: u32,
    kind: Kind,

    pub const Kind = union(enum) {
        /// The recipe of the operation, for all lanes of a register at once. `from` and `to` are as wide.
        recipe: struct { op: lanes.Op, from: ty.Term, to: ty.Term },
        /// Integers as wider ones.
        widen: struct { from: ty.Term, to: ty.Term },
        /// Integers as shorter ones.
        narrow: struct { from: ty.Term, to: ty.Term },
        /// `size` is that of the operand.
        fold: struct { op: lanes.Op.Fold, of: ty.Term, by: Test },
        /// The sign of each byte as a bit.
        signs,
        splat,
        sqrt,
        /// Two-lane doubles, rounded once.
        fused,
        /// The number of lanes in each input.
        shuffle: u32,
    };
    /// How the target asks whether some or all bytes of a register are ones.
    pub const Test = enum { signs, extremes };

    /// Whether every step has an instruction, which a dry run finds out. Only the kinds that follow a recipe ask.
    pub fn formed(op: Op, ts: ty.Types, target: ssa.convention.Target) bool {
        const m: registers.Machine = .{
            .ts = ts,
            .b = null,
            .shifts = switch (target) {
                .apple_arm64, .aapcs64, .sysv, .win64 => true,
                .wasm32 => false,
            },
            .narrowing = switch (target) {
                .apple_arm64, .aapcs64, .sysv, .win64 => true,
                .wasm32 => false,
            },
        };
        op.dry(m) catch return false;
        return true;
    }

    fn dry(op: Op, m: registers.Machine) !void {
        const r: Recipe = .{ .m = m };
        switch (op.kind) {
            .recipe => |k| {
                const x = try m.of(0, k.from);
                const y = if (k.op == .select) try m.of(0, k.to) else x;
                if (x.lane.width != op.lane or (try m.of(0, k.to)).lane.width != op.lane) return error.NoVectorForm;
                _ = try r.lane(k.op, x.lane, (try m.of(0, k.to)).lane, &.{ x, y, y });
            },
            .widen => |k| {
                const to = (try m.of(0, k.to)).lane;
                if (to.kind != .signed and to.kind != .unsigned) return error.NoVectorForm;
                var x = try m.of(0, k.from);
                while (x.lane.width < to.width) x = (try m.widen(x))[0];
            },
            .narrow => |k| {
                const to = (try m.of(0, k.to)).lane;
                if (to.kind != .signed and to.kind != .unsigned) return error.NoVectorForm;
                var x = try m.of(0, k.from);
                while (x.lane.width > to.width) x = try m.narrow(x, x);
            },
            .fold => |k| {
                const x = try m.of(0, k.of);
                if (!math.isPowerOfTwo(op.size) or op.size <= op.lane) return error.NoVectorForm;
                const v = if (k.op == .any or k.op == .all) try r.holds(x.lane, x) else x;
                // Another order of the sums gives another float.
                if (x.lane.kind == .float) return error.NoVectorForm;
                _ = try r.join(k.op, x.lane, v, v);
            },
            .signs, .splat, .sqrt, .fused, .shuffle => {},
        }
    }

    /// Whether it computes with halves as singles, which `soft.rooted` prepares.
    pub fn rootsHalves(op: Op) bool {
        return op.kind == .sqrt and op.lane == 2;
    }

    fn sized(width: u32, comptime ops: anytype) ?VectorOp {
        inline for (.{ 1, 2, 4, 8 }, 0..) |w, i| {
            if (w == width) return if (@TypeOf(ops[i]) == @TypeOf(null)) null else @as(VectorOp, ops[i]);
        }
        return null;
    }
};

/// Bytes that move at once where `rest` are left.
fn piece(rest: u32) u32 {
    return if (rest >= registers.bytes) registers.bytes else math.floorPowerOfTwo(u32, rest);
}

/// Fewer bytes than a register holds are in it again and again.
fn take(c: *C, base: V, offset: u32, size: u32) !V {
    if (size == registers.bytes) return c.b.load128(.u8x16, base, offset);
    const home: places.Home = .{ .base = base, .offset = offset, .size = @intCast(size) };
    return c.b.v128(.vsplat64, try repeated(c, try home.load(c.b), size), ssa.NONE);
}

/// Up to a register's bytes with their lanes in order from the first, whatever their number. It reads no byte past
/// them. `take` repeats what it reads, so two pieces side by side would not be one run of lanes.
fn gather(c: *C, base: V, offset: u32, size: u32) !V {
    const first = piece(size);
    if (first == size) return take(c, base, offset, size);
    if (first == 8) {
        return c.b.v128(.vlow_u64x2, try take(c, base, offset, 8), try gather(c, base, offset + 8, size - 8));
    }
    var word = try c.b.constU64(0);
    var done: u32 = 0;
    while (done < size) {
        const n = piece(size - done);
        const home: places.Home = .{ .base = base, .offset = offset + done, .size = @intCast(n) };
        word = try c.b.bitOr(word, try c.b.shl(try home.load(c.b), try c.b.constU64(8 * done)));
        done += n;
    }
    return c.b.v128(.vsplat64, word, ssa.NONE);
}

fn give(c: *C, base: V, offset: u32, size: u32, v: V) !void {
    if (size == registers.bytes) return c.b.store128(base, v, offset);
    const home: places.Home = .{ .base = base, .offset = offset, .size = @intCast(size) };
    try home.store(c.b, try c.b.v128(.vword0, v, ssa.NONE));
}

/// Every operand and the result have their lanes at the same places, so the result may be an operand.
fn recipe(c: *C, op: Op, k: @FieldType(Op.Kind, "recipe"), base: V, in: []const V) !void {
    const m: registers.Machine = .{ .ts = c.ts, .b = c.b, .shifts = true };
    const r: Recipe = .{ .m = m };
    const to = try m.of(ssa.NONE, k.to);
    var i: u32 = 0;
    while (i < op.size) {
        const n = piece(op.size - i);
        var x: [3]registers.Machine.V = undefined;
        for (in, 0..) |from, j| {
            x[j] = try m.of(try take(c, from, i, n), if (k.op == .select and j != 0) k.to else k.from);
        }
        try give(c, base, i, n, (try r.lane(k.op, x[0].lane, to.lane, x[0..in.len])).id);
        i += n;
    }
}

/// Reads all of the operand first: the result is longer and may begin where the operand does.
fn widen(c: *C, op: Op, k: @FieldType(Op.Kind, "widen"), base: V, from: V) !void {
    const m: registers.Machine = .{ .ts = c.ts, .b = c.b, .shifts = true };
    var all: ArrayList(registers.Machine.V) = .empty;
    defer all.deinit(c.b.allocator);
    var width = (try m.of(ssa.NONE, k.from)).lane.width;
    const length = op.size / op.lane * width;
    var i: u32 = 0;
    while (i < length) {
        const n = @min(registers.bytes, length - i);
        try all.append(c.b.allocator, try m.of(try gather(c, from, i, n), k.from));
        i += n;
    }
    while (width < op.lane) : (width *= 2) {
        var next: ArrayList(registers.Machine.V) = .empty;
        errdefer next.deinit(c.b.allocator);
        for (all.items) |x| {
            // What lies past the last lane is stored by nobody.
            if (next.items.len * registers.bytes < op.size / op.lane * 2 * width) {
                try next.appendSlice(c.b.allocator, &try m.widen(x));
            }
        }
        all.deinit(c.b.allocator);
        all = next;
    }
    try spread(c, op.size, base, all.items);
}

/// Stores the first `size` bytes of vectors one behind the other.
fn spread(c: *C, size: u32, base: V, all: []const registers.Machine.V) !void {
    const m: registers.Machine = .{ .ts = c.ts, .b = c.b, .shifts = true };
    for (all, 0..) |x, j| {
        const start = @as(u32, @intCast(j)) * registers.bytes;
        if (start >= size) break;
        var offset = start;
        var v = x;
        // A short end goes in words.
        while (offset < @min(size, start + registers.bytes)) {
            const n = piece(@min(size, start + registers.bytes) - offset);
            try give(c, base, offset, n, v.id);
            offset += n;
            if (n == 8) v = try m.upper(v, 8) else if (n < 8) v = try m.upper(v, n);
        }
    }
}

/// Reads all of the operand first, as `widen` does.
fn narrow(c: *C, op: Op, k: @FieldType(Op.Kind, "narrow"), base: V, from: V) !void {
    const m: registers.Machine = .{ .ts = c.ts, .b = c.b, .shifts = true };
    var all: ArrayList(registers.Machine.V) = .empty;
    defer all.deinit(c.b.allocator);
    var width = (try m.of(ssa.NONE, k.from)).lane.width;
    const length = op.size / op.lane * width;
    var i: u32 = 0;
    while (i < length) {
        const n = @min(registers.bytes, length - i);
        try all.append(c.b.allocator, try m.of(try gather(c, from, i, n), k.from));
        i += n;
    }
    while (width > op.lane) : (width /= 2) {
        var len: usize = 0;
        while (2 * len < all.items.len) : (len += 1) {
            // The last one may have no other beside it.
            const y = all.items[@min(2 * len + 1, all.items.len - 1)];
            const narrowed = try m.narrow(all.items[2 * len], y);
            all.items[len] = narrowed;
        }
        all.items.len = len;
    }
    try spread(c, op.size, base, all.items);
}

fn fold(c: *C, op: Op, k: @FieldType(Op.Kind, "fold"), dest: places.Slot, from: V) !void {
    const b = c.b;
    const m: registers.Machine = .{ .ts = c.ts, .b = b, .shifts = true };
    const r: Recipe = .{ .m = m };
    const n = piece(op.size);
    const truth = k.op == .any or k.op == .all;
    var sum: ?registers.Machine.V = null;
    var i: u32 = 0;
    while (i < op.size) : (i += n) {
        const x = try m.of(try take(c, from, i, n), k.of);
        const v = if (truth) try r.holds(x.lane, x) else x;
        sum = if (sum) |s| try r.join(k.op, x.lane, s, v) else v;
    }
    var all = sum.?;
    if (truth) {
        const found = try b.v128(switch (k.by) {
            .signs => .vmask_u8x16,
            .extremes => if (k.op == .any) .max else .min,
        }, all.id, ssa.NONE);
        const every = k.op == .all and k.by == .signs;
        return dest.put(c, try b.cmp(if (every) .cmp_eq else .cmp_ne, found, try b.constU64(if (every) 0xffff else 0)));
    }
    const across: ?VectorOp = if (n != registers.bytes) null else switch (k.op) {
        .add => Op.sized(op.lane, .{ .vsum_u8x16, null, .vsum_u32x4, null }),
        .min, .max => if (k.by == .extremes and all.lane.kind == .unsigned and op.lane == 1)
            (if (k.op == .min) .min else .max)
        else
            null,
        else => null,
    };
    const word = if (across) |x| try b.v128(x, all.id, ssa.NONE) else word: {
        var half = n / 2;
        while (half >= op.lane) : (half /= 2) all = try r.join(k.op, all.lane, all, try m.upper(all, half));
        break :word try b.v128(.vword0, all.id, ssa.NONE);
    };
    return dest.put(c, try (try lower.Integer.of(c.ts, k.of)).narrow(b, word));
}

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
    while (i < whole) : (i += 16) try c.b.store128(dest, try c.b.load128(.u8x16, src, i), i);
    if (whole != size) {
        try @import("arrays.zig").copyBytes(c, try at(c, dest, whole), try at(c, src, whole), size - whole);
    }
}

/// `v` in every lane of `width` bytes.
fn repeated(c: *C, v: V, width: u32) !V {
    if (width == 8) return v;
    return c.b.mul(v, try c.b.constU64(math.maxInt(u64) / ((@as(u64, 1) << @intCast(8 * width)) - 1)));
}

fn address(c: *C, op: g.Operand) !V {
    const v = try values.read(c, op);
    return if (v == .memory) v.memory else error.InvalidVector;
}

pub fn emit(c: *C, op: Op, dest: places.Slot, args: []const g.Operand) !void {
    const b = c.b;
    const arity: usize = switch (op.kind) {
        .recipe => |k| k.op.arity(),
        .widen, .narrow, .fold, .signs, .splat, .sqrt => 1,
        .shuffle, .fused => 3,
    };
    if (args.len != arity) return error.CallArity;
    if (op.kind == .splat) {
        const v = try b.v128(
            .vsplat64,
            try repeated(c, try floats.bits(b, try c.operand(args[0]), .u64), op.lane),
            ssa.NONE,
        );
        const base = try dest.address(c);
        var i: u32 = 0;
        while (i < op.size) : (i += 16) try b.store128(base, v, i);
        return;
    }
    const x = try address(c, args[0]);
    switch (op.kind) {
        .fold => |k| return fold(c, op, k, dest, x),
        .widen => |k| return widen(c, op, k, try dest.address(c), x),
        .narrow => |k| return narrow(c, op, k, try dest.address(c), x),
        .recipe => |k| {
            var in: [3]V = .{ x, ssa.NONE, ssa.NONE };
            for (in[1..args.len], args[1..]) |*v, arg| v.* = try address(c, arg);
            return recipe(c, op, k, try dest.address(c), in[0..args.len]);
        },
        .signs => {
            var all = try b.constU64(0);
            var i: u32 = 0;
            while (i < op.size) {
                const n = piece(op.size - i);
                var found = try b.v128(.vmask_u8x16, try take(c, x, i, n), ssa.NONE);
                if (n < registers.bytes) found = try b.bitAnd(found, try b.constU64((@as(u64, 1) << @intCast(n)) - 1));
                all = try b.bitOr(all, try b.shl(found, try b.constU64(i)));
                i += n;
            }
            return dest.put(c, all);
        },
        .sqrt, .splat, .fused, .shuffle => {},
    }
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
        .splat, .sqrt, .recipe, .widen, .narrow, .fold, .signs => unreachable,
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
                try b.store128(sum, try b.load128(.f64x2, z, i), 0);
                _ = try b.vector(.vmla_f64x2, try at(c, x, i), try at(c, y, i), sum);
                try b.store128(base, try b.load128(.f64x2, sum, 0), i);
            }
        },
        .shuffle => |len| return shuffle(
            c,
            op,
            len,
            base,
            x,
            y,
            try .of(c.pool orelse return error.GapConstantPool, args[2], op.size / op.lane, 2 * len),
        ),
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

/// Lanes in a row that begin inside one input and go on at the start of the other, or of the same one.
fn window(len: u32, idx: lanes.Indices) ?struct { x: bool, y: bool, from: u32 } {
    const first = idx.at(0);
    const from = first % len;
    if (from == 0) return null;
    const next = idx.at(len - from);
    if (next % len != 0) return null;
    for (0..len) |i| if (idx.at(i) != if (i < len - from) first + i else next + i - (len - from)) return null;
    return .{ .x = first < len, .y = next < len, .from = from };
}

/// The instruction that takes every second lane of both inputs.
fn halved(op: Op, idx: lanes.Indices) ?VectorOp {
    const from = idx.at(0);
    if (from > 1) return null;
    for (0..op.size / op.lane) |i| if (idx.at(i) != 2 * i + from) return null;
    return if (from == 0)
        Op.sized(op.lane, .{ .veven_u8x16, .veven_u16x8, .veven_u32x4, null })
    else
        Op.sized(op.lane, .{ .vodd_u8x16, .vodd_u16x8, .vodd_u32x4, null });
}

/// Each byte by its place in an input. What comes from the other input is behind the end of this one, and so zero.
fn table(c: *C, op: Op, len: u32, dest: V, x: V, y: V, idx: lanes.Indices) !void {
    const b = c.b;
    var out: V = ssa.NONE;
    for ([2]V{ x, y }, [2]u32{ 0, len }) |from, start| {
        var places_: [16]u8 = @splat(255);
        for (&places_, 0..) |*to, i| {
            const lane = idx.at(i / op.lane);
            if (lane >= start and lane < start + len) to.* = @intCast((lane - start) * op.lane + i % op.lane);
        }
        const words: [2]u64 = @bitCast(places_);
        if (words[0] & words[1] == math.maxInt(u64)) continue;
        const found = try b.v128(
            .tbl,
            try b.load128(.u8x16, from, 0),
            try b.v128(.vwords, try b.constU64(words[0]), try b.constU64(words[1])),
        );
        out = if (out == ssa.NONE) found else try b.v128(.vor128, out, found);
    }
    return b.store128(dest, out, 0);
}

/// Byte source of output byte `byte_i` (`0..15`): which input (`x` vs `y`) and its byte offset (`0..15`).
fn byteSource(op: Op, len: u32, idx: lanes.Indices, byte_i: usize) struct { from_x: bool, off: u32 } {
    const lane = idx.at(byte_i / op.lane);
    return .{
        .from_x = lane < len,
        .off = (lane % len) * op.lane + @as(u32, @intCast(byte_i)) % op.lane,
    };
}

/// Every 32-bit lane of the 16-byte result comes intact from a single input (`pshufd` / `vpshufd`).
fn shuffle32(op: Op, len: u32, same_input: bool, idx: lanes.Indices) ?struct { from_x: bool, imm8: u8 } {
    const first_x = byteSource(op, len, idx, 0).from_x;
    var imm8: u8 = 0;
    for (0..4) |d| {
        const head = byteSource(op, len, idx, 4 * d);
        if (!same_input and head.from_x != first_x) return null;
        if (head.off % 4 != 0) return null;
        for (1..4) |k| {
            const b = byteSource(op, len, idx, 4 * d + k);
            if ((!same_input and b.from_x != first_x) or b.off != head.off + k) return null;
        }
        imm8 |= @as(u8, @intCast(head.off / 4)) << @intCast(2 * d);
    }
    return .{ .from_x = first_x, .imm8 = imm8 };
}

/// Each 64-bit half of the 16-byte result comes intact from either half of `x` or `y`.
fn halves64(op: Op, len: u32, idx: lanes.Indices) ?struct { x: [2]bool, hi: [2]bool } {
    var from_x: [2]bool = undefined;
    var is_hi: [2]bool = undefined;
    for (0..2) |h| {
        const head = byteSource(op, len, idx, 8 * h);
        if (head.off != 0 and head.off != 8) return null;
        for (1..8) |k| {
            const b = byteSource(op, len, idx, 8 * h + k);
            if (b.from_x != head.from_x or b.off != head.off + k) return null;
        }
        from_x[h] = head.from_x;
        is_hi[h] = head.off == 8;
    }
    return .{ .x = from_x, .hi = is_hi };
}

/// Lanes that stay neighbours move as one word. Every load comes before the
/// first store, because the result may be an input.
fn shuffle(c: *C, op: Op, len: u32, dest: V, x: V, y: V, idx: lanes.Indices) !void {
    const b = c.b;
    if (interleave(op, len, idx)) |z| {
        const t = z.op.valueType();
        const first = try b.load128(t, if (z.x) x else y, 0);
        try b.store128(dest, try b.v128(z.op, first, try b.load128(t, if (z.y) x else y, 0)), 0);
        return;
    }
    if (op.size == 16 and len * op.lane == 16) {
        if (window(len, idx)) |w| {
            const first = try b.load128(.u8x16, if (w.x) x else y, 0);
            return b.store128(
                dest,
                try b.window(first, try b.load128(.u8x16, if (w.y) x else y, 0), @intCast(w.from * op.lane)),
                0,
            );
        }
        if (shuffle32(op, len, x == y, idx)) |sh| {
            const src = try b.load128(.u32x4, if (sh.from_x) x else y, 0);
            const out = if (sh.imm8 == 0xe4) src else try b.v128(.vshuf_u32x4, src, try b.constU64(sh.imm8));
            return b.store128(dest, out, 0);
        }
        if (halves64(op, len, idx)) |h| {
            const first = try b.load128(.u64x2, if (h.x[0]) x else y, 0);
            const second = try b.load128(.u64x2, if (h.x[1]) x else y, 0);
            const out = if (!h.hi[0] and !h.hi[1])
                try b.v128(.vlow_u64x2, first, second)
            else if (h.hi[0] and h.hi[1])
                try b.v128(.vhigh_u64x2, first, second)
            else if (h.hi[0] and !h.hi[1])
                try b.window(first, second, 8)
            else
                try b.v128(.vlow_u64x2, first, try b.v128(.vshuf_u32x4, second, try b.constU64(0xee)));
            return b.store128(dest, out, 0);
        }
    }
    // SSE2 has no table.
    const packed_ = op.size == 16 and len * op.lane == 16 and (c.target == .apple_arm64 or c.target == .aapcs64);
    if (packed_) {
        if (halved(op, idx)) |every| {
            const first = try b.load128(every.valueType(), x, 0);
            return b.store128(dest, try b.v128(every, first, try b.load128(every.valueType(), y, 0)), 0);
        }
    }
    const count = op.size / op.lane;
    const Move = struct { home: places.Home, value: V };
    var moves: ArrayList(Move) = .empty;
    defer moves.deinit(b.allocator);
    var i: u32 = 0;
    while (i < count) {
        const from = idx.at(i);
        var n: u32 = 1;
        // A run may not cross from the first input into the second.
        while (i + n < count and idx.at(i + n) == from + n and (from + n) % len != 0 and n * op.lane < 8) n += 1;
        while (!math.isPowerOfTwo(n)) n -= 1;
        if (packed_ and moves.items.len == 2) return table(c, op, len, dest, x, y, idx);
        const unit: u8 = math.cast(u8, n * op.lane) orelse return error.GapVectorLane;
        if (unit > 8) return error.GapVectorLane;
        const src: places.Home = .{ .base = if (from < len) x else y, .offset = from % len * op.lane, .size = unit };
        try moves.append(b.allocator, .{
            .home = .{ .base = dest, .offset = i * op.lane, .size = unit },
            .value = try src.load(b),
        });
        i += n;
    }
    for (moves.items) |m| try m.home.store(b, m.value);
}
