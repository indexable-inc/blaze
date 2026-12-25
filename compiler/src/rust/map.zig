//! The hash map of the front end. Its keys are ids or a few ids, where a general
//! byte hash costs more than the lookup.
const std = @import("std");
const testing = std.testing;

pub fn Map(comptime K: type, comptime V: type) type {
    return std.HashMapUnmanaged(K, V, Context(K), std.hash_map.default_max_load_percentage);
}

pub fn Context(comptime K: type) type {
    const size = @sizeOf(K);
    // Padding or a union has no single bit pattern to hash.
    if (!std.meta.hasUniqueRepresentation(K) or size == 0 or size > 16 or size % 4 != 0) {
        return std.hash_map.AutoContext(K);
    }
    return struct {
        /// Twelve bytes are no integer's size: read words, never a wider value.
        fn words(k: K) u128 {
            const w: [size / 4]u32 = @bitCast(std.mem.toBytes(k));
            var out: u128 = 0;
            inline for (w, 0..) |x, i| out |= @as(u128, x) << (32 * i);
            return out;
        }

        /// The map takes its slot from the low bits and its tag from the high ones: both must be mixed.
        pub fn hash(_: @This(), k: K) u64 {
            const w = words(k);
            const r = std.math.mulWide(
                u64,
                @as(u64, @truncate(w)) ^ 0x9e37_79b9_7f4a_7c15,
                @as(u64, @truncate(w >> 64)) ^ 0xe703_7ed1_a0b4_28db,
            );
            return @as(u64, @truncate(r)) ^ @as(u64, @truncate(r >> 64));
        }

        pub fn eql(_: @This(), x: K, y: K) bool {
            return words(x) == words(y);
        }
    };
}

test "rust.map small keys spread over the slots and the tag" {
    const Pair = struct { a: u32, b: u32 };
    const c: Context(Pair) = .{};
    const Triple = struct { a: u32, b: u32, c: u32 };
    // What follows a key in memory is no part of it.
    const rows = [_]Triple{ .{ .a = 1, .b = 2, .c = 3 }, .{ .a = 1, .b = 2, .c = 3 }, .{ .a = 9, .b = 9, .c = 9 } };
    try testing.expectEqual(1 | 2 << 32 | 3 << 64, Context(Triple).words(rows[0]));
    try testing.expect((Context(Triple){}).eql(rows[0], rows[1]) and !(Context(Triple){}).eql(rows[1], rows[2]));
    var low: std.StaticBitSet(1 << 12) = .empty;
    var high: std.StaticBitSet(1 << 7) = .empty;
    for (0..64) |a| {
        for (0..64) |b| {
            const h = c.hash(.{ .a = @intCast(a), .b = @intCast(b) });
            low.set(@as(u12, @truncate(h)));
            high.set(@as(u7, @truncate(h >> 57)));
        }
    }
    // A random function fills 63% of the slots.
    try testing.expect(low.count() > 2400);
    try testing.expectEqual(128, high.count());
}
