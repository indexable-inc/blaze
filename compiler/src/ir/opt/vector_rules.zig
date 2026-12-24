//! Algebra on vectors of 16 bytes. What it is for is the mask: a vector that a comparison made, each of whose lanes is
//! zero or all ones. Such a lane is not zero exactly where it is all ones, so asking a mask what it holds gives the
//! mask again. The library asks that at every comparison (`Mask` checks its lanes, a choice tests them), and each
//! rule here takes one of these questions away because the answer is known, not because somebody promised it.
//!
//! A shift by lanes becomes one by a number where all the lanes are that number, and two that together go round
//! become one rotation.
//!
//! `ssa.meaning.packet` says what the operations mean, and the test compares each rewrite with it.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Facts = @import("rules.zig").Facts;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const VectorOp = ssa.VectorOp;

pub const Found = union(enum) {
    /// The same as another value.
    value: Id,
    /// A vector of zeros or of ones. `spelled` gives an operation for it that needs no constant.
    zeros,
    ones,
    /// A general register.
    word: u64,
    /// Every lane of `of` by one number. `aux` is the operation with that number.
    turned: struct { of: Id, aux: u32 },
};

/// `x ^ x`, or `x == x`.
pub fn spelled(found: Found) VectorOp {
    return if (found == .zeros) .vxor128 else .veq_u8x16;
}

const full = std.math.maxInt(u64);
/// Expressions share their parts, so a walk without a limit could take long.
const reach = 4;

fn operation(f: *const Facts, id: Id) ?VectorOp {
    return if (id < f.ops.len and f.ops[id] == .v128) VectorOp.decode(f.aux[id]) else null;
}

/// Both words of a vector that is known, where they are the same.
fn constant(f: *const Facts, id: Id, depth: u8) ?u64 {
    const op = operation(f, id) orelse return null;
    const l = f.lhs[id];
    const r = f.rhs[id];
    switch (op) {
        .vsplat64 => return if (f.is_const.get(l)) f.values[l] else null,
        .vwords => return if (f.is_const.get(l) and f.is_const.get(r) and f.values[l] == f.values[r]) f.values[l] else null,
        .vxor128 => if (l == r) return 0,
        .veq_u8x16, .veq_u16x8, .veq_u32x4 => if (l == r) return full,
        else => {},
    }
    if (depth == 0 or !within(op)) return null;
    const x = constant(f, l, depth - 1) orelse return null;
    const y = constant(f, r, depth - 1) orelse return null;
    const both = ssa.meaning.packet(f.aux[id], @splat(x), @splat(y)) orelse return null;
    return if (both[0] == both[1]) both[0] else null;
}

/// Two operands, and each half of the result comes from the same half of both.
fn within(op: VectorOp) bool {
    return switch (op) {
        .vand128, .vor128, .vxor128 => true,
        .vadd_u8x16, .vadd_u16x8, .vadd_u32x4, .vadd_u64x2, .vsub_u8x16, .vsub_u16x8, .vsub_u32x4, .vsub_u64x2 => true,
        .veq_u8x16, .veq_u16x8, .veq_u32x4, .vgt_i8x16, .vgt_i16x8, .vgt_i32x4 => true,
        .vqadd_u8x16, .vqadd_u16x8, .vqadd_i8x16, .vqadd_i16x8, .vqsub_u8x16, .vqsub_u16x8, .vqsub_i8x16, .vqsub_i16x8 => true,
        else => false,
    };
}

/// The bytes of the widest lanes that are all zero or all ones, or 0. So are all lanes that are shorter.
fn mask(f: *const Facts, id: Id, depth: u8) u8 {
    if (constant(f, id, 1)) |word| {
        inline for (.{ u64, u32, u16, u8 }) |T| {
            const lanes: [8 / @sizeOf(T)]T = @bitCast(word);
            for (lanes) |lane| {
                if (lane != 0 and lane != std.math.maxInt(T)) break;
            } else return @sizeOf(T);
        }
        return 0;
    }
    const op = operation(f, id) orelse return 0;
    if (width(op)) |w| return w;
    return switch (op) {
        .vand128, .vor128, .vxor128 => if (depth == 0) 0 else @min(mask(f, f.lhs[id], depth - 1), mask(f, f.rhs[id], depth - 1)),
        else => 0,
    };
}

/// The bytes of the lanes that a comparison compares.
fn width(op: VectorOp) ?u8 {
    return switch (op) {
        .veq_u8x16, .vgt_i8x16 => 1,
        .veq_u16x8, .vgt_i16x8 => 2,
        .veq_u32x4, .vgt_i32x4 => 4,
        else => null,
    };
}

/// The operand beside a constant.
fn beside(f: *const Facts, x: Id, y: Id, word: u64) ?Id {
    if (constant(f, y, reach) == word) return x;
    if (constant(f, x, reach) == word) return y;
    return null;
}

/// The value whose bits `id` has the other way round: `x ^ ones`, or `x == 0` for a mask.
fn inverted(f: *const Facts, id: Id) ?Id {
    const op = operation(f, id) orelse return null;
    switch (op) {
        .vxor128 => return beside(f, f.lhs[id], f.rhs[id], full),
        .veq_u8x16, .veq_u16x8, .veq_u32x4 => {
            const x = beside(f, f.lhs[id], f.rhs[id], 0) orelse return null;
            return if (mask(f, x, reach) >= width(op).?) x else null;
        },
        else => return null,
    }
}

/// The operands of `id = ~mask | other`, for a mask of bytes.
pub fn outside(f: *const Facts, id: Id) ?struct { mask: Id, other: Id } {
    if (operation(f, id) != .vor128) return null;
    for ([2][2]Id{ .{ f.lhs[id], f.rhs[id] }, .{ f.rhs[id], f.lhs[id] } }) |pair| {
        const m = inverted(f, pair[0]) orelse continue;
        if (mask(f, m, reach) != 0) return .{ .mask = m, .other = pair[1] };
    }
    return null;
}

/// One shift of `x` by the lanes of `y`, if they are all the same modulo the width.
fn turned(f: *const Facts, op: VectorOp, x: Id, y: Id) ?Found {
    const bits: u7 = @intCast(8 * op.shifts().?);
    const word = constant(f, y, reach) orelse return null;
    const by: u8 = @intCast(word & (bits - 1));
    var at: u7 = 0;
    while (at < 64) : (at += bits) if (word >> @intCast(at) & (bits - 1) != by) return null;
    if (by == 0) return .{ .value = x };
    const kind: VectorOp = switch (op) {
        .vshl_u8x16, .vshl_u16x8, .vshl_u32x4, .vshl_u64x2 => .vshli,
        .vshr_u8x16, .vshr_u16x8, .vshr_u32x4, .vshr_u64x2 => .vshri,
        else => .vsari,
    };
    return twice(f, kind, x, .{ .width = bits, .by = by });
}

/// A shift of what another shift the same way gave is one shift by the sum.
fn twice(f: *const Facts, op: VectorOp, x: Id, by: VectorOp.Turn) Found {
    if (operation(f, x) == op) {
        const first = VectorOp.turn(f.aux[x]).?;
        if (first.width == by.width) {
            const sum = first.by + by.by;
            const of = f.lhs[x];
            if (sum < by.width) return .{ .turned = .{ .of = of, .aux = VectorOp.Turn.encode(.{ .width = by.width, .by = sum }, op) } };
            switch (op) {
                .vshli, .vshri => return .zeros,
                // Only copies of the sign are left.
                .vsari => return .{ .turned = .{ .of = of, .aux = VectorOp.Turn.encode(.{ .width = by.width, .by = by.width - 1 }, op) } },
                else => {},
            }
        }
    }
    return .{ .turned = .{ .of = x, .aux = by.encode(op) } };
}

/// `v << n` beside `v >> (w - n)`. No bit is in both, so `or` and `xor` give the same.
fn round(f: *const Facts, x: Id, y: Id) ?Found {
    const left, const right = switch (operation(f, x) orelse return null) {
        .vshli => .{ x, y },
        .vshri => .{ y, x },
        else => return null,
    };
    if (operation(f, left) != .vshli or operation(f, right) != .vshri or f.lhs[left] != f.lhs[right]) return null;
    const up = VectorOp.turn(f.aux[left]).?;
    const down = VectorOp.turn(f.aux[right]).?;
    if (up.width != down.width or up.by + down.by != up.width) return null;
    return .{ .turned = .{ .of = f.lhs[left], .aux = up.encode(.vroli) } };
}

/// `y` is NONE, or the same as `x`, where the operation has one operand.
pub fn rewrite(f: *const Facts, aux: u32, x: Id, y: Id) ?Found {
    const op = VectorOp.decode(aux) orelse return null;
    if (op.shifts() != null) return turned(f, op, x, y);
    switch (op) {
        .vxor128 => {
            if (x == y) return null; // That is how zeros are spelled.
            if (beside(f, x, y, 0)) |other| return .{ .value = other };
            if (beside(f, x, y, full)) |other| if (inverted(f, other)) |first| return .{ .value = first };
            // What a choice between a value and itself leaves.
            for ([2][2]Id{ .{ x, y }, .{ y, x } }) |pair| if (operation(f, pair[1]) == .vxor128) {
                if (f.lhs[pair[1]] == pair[0]) return .{ .value = f.rhs[pair[1]] };
                if (f.rhs[pair[1]] == pair[0]) return .{ .value = f.lhs[pair[1]] };
            };
            if (inverted(f, x) == y or inverted(f, y) == x) return .ones;
            return round(f, x, y);
        },
        .vand128 => {
            // The library takes the number of bits of a shift modulo the width.
            if (constant(f, x, reach)) |a| if (constant(f, y, reach)) |b| {
                if (a & b == a) return .{ .value = x };
                if (a & b == b) return .{ .value = y };
            };
            if (x == y) return .{ .value = x };
            if (beside(f, x, y, full)) |other| return .{ .value = other };
            if (beside(f, x, y, 0) != null or inverted(f, x) == y or inverted(f, y) == x) return .zeros;
        },
        .vor128 => {
            if (x == y) return .{ .value = x };
            if (beside(f, x, y, 0)) |other| return .{ .value = other };
            if (beside(f, x, y, full) != null or inverted(f, x) == y or inverted(f, y) == x) return .ones;
            return round(f, x, y);
        },
        .veq_u8x16, .veq_u16x8, .veq_u32x4 => {
            if (x == y) return null; // That is how ones are spelled.
            if (beside(f, x, y, full)) |other| if (mask(f, other, reach) >= width(op).?) return .{ .value = other };
        },
        // As a signed number all ones is -1, the only one of the two below zero.
        .vgt_i8x16, .vgt_i16x8, .vgt_i32x4 => if (constant(f, x, reach) == 0 and mask(f, y, reach) >= width(op).?) return .{ .value = y },
        .max, .min, .vmask_u8x16, .vword0, .vword1 => if (constant(f, x, reach)) |word| {
            return .{ .word = (ssa.meaning.packet(aux, @splat(word), @splat(0)) orelse return null)[0] };
        },
        else => {},
    }
    return null;
}

const testing = std.testing;

/// An expression over a few leaves, as the arrays that `Facts` reads.
const Sheet = struct {
    const most = 32;
    ops: [most]ssa.Op = @splat(.v128),
    tys: [most]ssa.IrType = @splat(.u8x16),
    lhs: [most]Id = @splat(NONE),
    rhs: [most]Id = @splat(NONE),
    aux: [most]Id = @splat(0),
    known: [1]u64 = .{0},
    values: [most]u64 = @splat(0),
    len: u32 = 0,

    fn leaf(s: *Sheet) void {
        s.ops[s.len] = .load128;
        s.len += 1;
    }
    fn word(s: *Sheet, v: u64) void {
        s.ops[s.len] = .const_u64;
        s.tys[s.len] = .u64;
        s.values[s.len] = v;
        s.known[0] |= @as(u64, 1) << @intCast(s.len);
        s.len += 1;
        s.push(.vsplat64, s.len - 1, s.len - 1);
    }
    fn push(s: *Sheet, op: VectorOp, x: Id, y: Id) void {
        s.encoded(op.encode(), x, y);
    }
    fn encoded(s: *Sheet, aux: u32, x: Id, y: Id) void {
        s.lhs[s.len] = x;
        s.rhs[s.len] = y;
        s.aux[s.len] = aux;
        s.len += 1;
    }
    fn facts(s: *Sheet) Facts {
        const n = s.len;
        return .{ .ops = s.ops[0..n], .tys = s.tys[0..n], .lhs = s.lhs[0..n], .rhs = s.rhs[0..n], .aux = s.aux[0..n], .is_const = .{ .words = &s.known, .bit_len = most }, .is_bool = .{ .words = &.{}, .bit_len = 0 }, .values = s.values[0..n] };
    }
};

test "a rewrite of vectors gives what the operation gives, and the question whether a mask is one is answered" {
    var prng = std.Random.DefaultPrng.init(39);
    const r = prng.random();
    const ops = [_]VectorOp{ .vxor128, .vand128, .vor128, .veq_u8x16, .veq_u16x8, .veq_u32x4, .vgt_i8x16, .vgt_i16x8, .vgt_i32x4, .vadd_u8x16, .vqsub_u8x16, .vshl_u8x16, .vshl_u32x4, .vshr_u16x8, .vshr_u32x4, .vshr_u64x2, .vshr_i8x16, .vshr_i32x4 };
    const ends = [_]VectorOp{ .max, .min, .vmask_u8x16, .vword0, .vword1 };
    var seen = std.EnumArray(std.meta.Tag(Found), u32).initFill(0);
    for (0..40000) |_| {
        var s: Sheet = .{};
        s.leaf();
        s.leaf();
        for ([_]u64{ 0, full, 0xffff_0000_ffff_0000, 0x00ff_ffff_0000_ff01, 0x0303_0303_0303_0303, 0x1000_0000_10 }) |v| s.word(v);
        const made = s.len;
        // Lanes that are often equal, often zero and often all ones.
        var values: [Sheet.most][2]u64 = undefined;
        for (values[0..2]) |*v| {
            var lanes: [16]u8 = undefined;
            for (&lanes) |*lane| lane.* = ([_]u8{ 0, 0, 255, 255, 1, 128 })[r.uintLessThan(usize, 6)];
            v.* = @bitCast(lanes);
        }
        var at: u32 = 2;
        while (at < s.len) : (at += 2) {
            values[at] = .{ s.values[at], 0 };
            values[at + 1] = @splat(s.values[at]);
        }
        while (s.len < Sheet.most) {
            // The vectors so far: the leaves, the constants and what was made of them.
            const pick = struct {
                fn one(rng: std.Random, from: u32, len: u32) Id {
                    const id = rng.uintLessThan(u32, len);
                    return if (id < 2 or id >= from or (id - 2) % 2 == 1) id else id + 1;
                }
            }.one;
            const last = s.len + 1 == Sheet.most;
            const op = if (last) ends[r.uintLessThan(usize, ends.len)] else ops[r.uintLessThan(usize, ops.len)];
            const x = pick(r, made, s.len);
            const y = if (last) x else pick(r, made, s.len);
            const want = ssa.meaning.packet(op.encode(), values[x], values[y]).?;
            var next: struct { u32, Id, Id } = .{ op.encode(), x, y };
            if (rewrite(&s.facts(), op.encode(), x, y)) |found| {
                seen.getPtr(found).* += 1;
                const got: [2]u64 = switch (found) {
                    .value => |id| values[id],
                    .zeros, .ones => ssa.meaning.packet(spelled(found).encode(), values[x], values[x]).?,
                    .word => |v| .{ v, 0 },
                    .turned => |t| turned: {
                        next = .{ t.aux, t.of, t.of };
                        break :turned ssa.meaning.packet(t.aux, values[t.of], values[t.of]).?;
                    },
                };
                errdefer std.debug.print("{t} of {d} and {d} became {any}\n", .{ op, x, y, found });
                try testing.expectEqual(want, got);
            }
            values[s.len] = want;
            s.encoded(next[0], next[1], next[2]);
        }
    }
    for (seen.values) |count| try testing.expect(count > 100);

    // `Mask` asks whether each lane is zero or all ones, for each of its widths, and `all` whether that holds.
    for ([_][2]VectorOp{ .{ .veq_u8x16, .vgt_i8x16 }, .{ .veq_u16x8, .vgt_i16x8 }, .{ .veq_u32x4, .vgt_i32x4 } }) |pair| {
        var s: Sheet = .{};
        s.leaf();
        s.leaf();
        s.word(0);
        s.word(full);
        const zero = 3;
        const one = 5;
        s.push(pair[1], 0, 1);
        const m = s.len - 1;
        s.push(pair[0], m, zero);
        try testing.expectEqual(Found{ .value = m }, rewrite(&s.facts(), VectorOp.vxor128.encode(), s.len - 1, one).?);
        try testing.expectEqual(Found{ .value = m }, rewrite(&s.facts(), pair[0].encode(), m, one).?);
        try testing.expectEqual(Found{ .ones = {} }, rewrite(&s.facts(), VectorOp.vor128.encode(), s.len - 1, m).?);
        s.push(.veq_u8x16, m, m);
        try testing.expectEqual(Found{ .word = 255 }, rewrite(&s.facts(), VectorOp.min.encode(), s.len - 1, s.len - 1).?);
        // A vector from memory may hold anything.
        try testing.expectEqual(null, rewrite(&s.facts(), pair[0].encode(), 0, one));
    }
    // A mask of bytes is none of words.
    var s: Sheet = .{};
    s.leaf();
    s.word(full);
    s.push(.veq_u8x16, 0, 2);
    try testing.expectEqual(null, rewrite(&s.facts(), VectorOp.veq_u16x8.encode(), 3, 2));
}

test "two shifts that go round are one rotation, whatever number the library wrote them with" {
    const kinds = [_]struct { u8, VectorOp, VectorOp }{ .{ 8, .vshl_u8x16, .vshr_u8x16 }, .{ 16, .vshl_u16x8, .vshr_u16x8 }, .{ 32, .vshl_u32x4, .vshr_u32x4 }, .{ 64, .vshl_u64x2, .vshr_u64x2 } };
    const value = [2]u64{ 0x8123_4567_89ab_cdef, 0x0f1e_2d3c_4b5a_6978 };
    for (kinds) |kind| {
        const bits, const left, const right = kind;
        const lane = full / (@as(u64, full) >> @intCast(64 - @as(u7, @intCast(bits))));
        for (1..bits) |by| for ([_]VectorOp{ .vor128, .vxor128 }) |join| for ([_]bool{ false, true }) |swapped| {
            var s: Sheet = .{};
            s.leaf();
            s.word(by * lane);
            s.word((bits - by) * lane);
            s.word((bits - 1) * lane);
            // The number modulo the width is the number.
            const down = rewrite(&s.facts(), VectorOp.vand128.encode(), 4, 6).?;
            try testing.expectEqual(Found{ .value = 4 }, down);
            for ([_]VectorOp{ left, right }, [_]Id{ 2, 4 }) |op, n| {
                const one = rewrite(&s.facts(), op.encode(), 0, n).?.turned;
                try testing.expectEqual(0, one.of);
                s.encoded(one.aux, 0, 0);
            }
            const got = rewrite(&s.facts(), join.encode(), if (swapped) 8 else 7, if (swapped) 7 else 8).?.turned;
            try testing.expectEqual(VectorOp.vroli, VectorOp.decode(got.aux).?);
            const a = ssa.meaning.packet(left.encode(), value, @splat(by * lane)).?;
            const b = ssa.meaning.packet(right.encode(), value, @splat((bits - by) * lane)).?;
            try testing.expectEqual(ssa.meaning.packet(VectorOp.vor128.encode(), a, b).?, ssa.meaning.packet(got.aux, value, value).?);
        };
    }
}
