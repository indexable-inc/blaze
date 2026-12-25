//! What a vector or bit intrinsic asks for, before anyone picks instructions.
const std = @import("std");
const g = @import("../flow/graph.zig");
const constants = @import("constants.zig");

pub const Bit = enum {
    count_ones,
    leading_zeros,
    trailing_zeros,
    swap_bytes,
    reverse_bits,
    rotate_left,
    rotate_right,
    saturating_add,
    saturating_sub,

    pub fn arity(op: Bit) usize {
        return switch (op) {
            .count_ones, .leading_zeros, .trailing_zeros, .swap_bytes, .reverse_bits => 1,
            .rotate_left, .rotate_right, .saturating_add, .saturating_sub => 2,
        };
    }
};

pub const Op = union(enum) {
    binary: g.BinaryOp,
    /// A lane is all ones for true.
    compare: g.BinaryOp,
    bits: Bit,
    neg,
    abs,
    round: Round,
    /// The smaller or larger float, or the other one where one is a NaN. Equal lanes give either.
    number: enum { min, max },
    /// No constant function can ask for it, so it has no lanes for the evaluator.
    sqrt,
    /// `exact` rounds once; the other may round the product too.
    fused: enum { exact, relaxed },
    /// The high or the low half of two lanes that are shifted as one number.
    funnel: enum { left, right },
    cast,
    shuffle,
    splat,
    extract,
    insert,
    select,
    /// `select` with the number that `bitmask` gives as its mask.
    select_bits,
    bitmask,
    memory: Memory,
    fold: Fold,

    /// The masked ones take (mask, pointer, value), the others (value, pointers, mask).
    pub const Memory = enum { masked_load, masked_store, gather, scatter };
    pub const Round = enum { trunc, floor, ceil, away, even };
    pub const Fold = enum { add, mul, bit_and, bit_or, bit_xor, min, max, add_ordered, mul_ordered, all, any };

    pub fn arity(op: Op) usize {
        return switch (op) {
            .bits => |b| b.arity(),
            .neg, .abs, .round, .sqrt, .cast, .splat, .bitmask => 1,
            .binary, .compare, .number, .extract => 2,
            .shuffle, .insert, .select, .select_bits, .fused, .funnel, .memory => 3,
            .fold => |f| if (f == .add_ordered or f == .mul_ordered) 2 else 1,
        };
    }
};

/// The lane numbers that a shuffle's last argument holds.
pub const Indices = struct {
    bytes: []const u8,

    pub fn of(pool: *const constants.Pool, value: g.Operand, len: u32, limit: u32) !Indices {
        if (value != .constant) return error.GapShuffleIndices;
        const found = try constants.find(pool, value.constant) orelse return error.GapShuffleIndices;
        const image = pool.image(found.image);
        for (image.undef) |span| if (span.start < @as(u64, len) * 4) return error.InvalidShuffle;
        if (image.pointers.len != 0 or image.bytes.len < @as(u64, len) * 4) return error.InvalidShuffle;
        const all: Indices = .{ .bytes = image.bytes };
        for (0..len) |i| if (all.at(i) >= limit) return error.ShuffleOutOfBounds;
        return all;
    }

    pub fn at(x: Indices, i: usize) u32 {
        return std.mem.readInt(u32, x.bytes[4 * i ..][0..4], .little);
    }
};
