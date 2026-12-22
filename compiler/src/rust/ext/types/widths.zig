const std = @import("std");
const layout = @import("../../layout/mod.zig");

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

    // On little-endian targets a wide value's high word alone distinguishes
    // all invalid extensions. Keep the niche encoding within one machine word.
    const offset: u8 = if (bytes == 16) 8 else 0;
    const width = bytes - offset;
    const values = @as(u64, 1) << @intCast(bits - 8 * offset);
    const last = @as(u64, std.math.maxInt(u64)) >> @as(u6, @intCast(64 - 8 * width));
    out.niche = .{
        .offset = offset,
        .width = width,
        .first = if (signed) values / 2 else values,
        .count = last - (values - 1),
    };
    return out;
}

test "rust.ext_types integer storage and enum niches" {
    const t = std.testing;
    for ([_]u8{ 0, 129, 255 }) |bits| try t.expectError(error.InvalidIntegerWidth, integer(bits, false));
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
                try t.expectEqual(0, niche.count);
                continue;
            }
            const high: u7 = @intCast(niche.offset * 8);
            try t.expectEqual(@as(u128, 1) << @intCast(n - @as(usize, @intFromBool(signed))), @as(u128, niche.first) << high);
            const valid_mask = (@as(u128, 1) << @intCast(n)) - 1;
            const mask = @as(u128, std.math.maxInt(u128)) >> @as(u7, @intCast(128 - storage.size * 8));
            try t.expectEqual(mask - valid_mask, @as(u128, niche.count) << high);
            const variants = [_]layout.Layout{ .{}, storage };
            const option = try layout.enumeration(t.allocator, &variants, .{});
            try t.expectEqual(storage.size, option.size);
            try t.expectEqual(niche.first, option.tag.niche.encoding.first);
            try t.expectEqual(niche.count - 1, option.niche.count);
        }
    }
}
