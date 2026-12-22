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
