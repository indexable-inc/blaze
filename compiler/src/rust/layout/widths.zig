//! Choose storage and niches for integers whose value width may differ from their ABI width.
const std = @import("std");
const layout = @import("mod.zig");
const ty = @import("../types/ty.zig");

pub fn integer(bits: u8, signed: bool) error{InvalidIntegerWidth}!layout.Layout {
    const bytes: u8 = switch (bits) {
        1...8 => 1,
        9...16 => 2,
        17...32 => 4,
        33...64 => 8,
        65...128 => 16,
        else => return error.InvalidIntegerWidth,
    };
    var out: layout.Layout = .{ .size = bytes, .alignment = bytes, .class = .scalar };
    if (bits == bytes * 8) return out;

    // Stored values are extended to the storage, so a signed range wraps.
    const top = @as(u128, 1) << @intCast(bits - @intFromBool(signed));
    out.niche = .{ .width = bytes, .start = if (signed) (0 -% top) & layout.mask(bytes) else 0, .end = top - 1 };
    return out;
}

/// The layout of a primitive or an integer of any width.
pub fn scalar(ts: ty.Types, t: ty.Ty) !layout.Layout {
    return switch (ts.get(ts.bare(t))) {
        .prim => |p| layout.primitive(p, ts.word()),
        .arbitrary_int => |v| integer(v.value.bits, v.value.signed),
        else => error.GapNonScalar,
    };
}

test "rust.ext_types integer storage and enum niches" {
    const t = std.testing;
    for ([_]u8{ 0, 129, 255 }) |bits| try t.expectError(error.InvalidIntegerWidth, integer(bits, false));
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    for (1..129) |n| {
        const bits: u8 = @intCast(n);
        for ([_]bool{ false, true }) |signed| {
            const storage = try integer(bits, signed);
            try t.expect(storage.size * 8 >= n);
            try t.expect(storage.size == 1 or storage.size * 4 < n);
            try t.expectEqual(storage.size, storage.alignment);
            try t.expect(std.math.isPowerOfTwo(storage.size));
            const niche = storage.niche;
            if (n == storage.size * 8) {
                try t.expectEqual(0, niche.count());
                continue;
            }
            const valid = (@as(u128, 1) << @intCast(n)) - 1;
            try t.expectEqual(layout.mask(@intCast(storage.size)) - valid, niche.count());
            const variants = [_]@import("variants.zig").Variant{
                .{ .fields = &.{}, .discriminant = 0 },
                .{ .fields = &.{storage}, .discriminant = 1 },
            };
            const option = try layout.enumeration(arena.allocator(), &variants, .{});
            try t.expectEqual(storage.size, option.size);
            // `None` is a word that no extended value has.
            const none = option.tag.niche.value;
            const extended = if (signed) (none & valid ^ (valid + 1) / 2) -% (valid + 1) / 2 else none & valid;
            try t.expect(none != extended & layout.mask(@intCast(storage.size)));
            try t.expectEqual(niche.count() - 1, option.niche.count());
        }
    }
}
