//! Decimal text to f128. The standard parser reaches a correct answer by shifting
//! a decimal of thousands of digits: a millisecond for one literal like `f128::MAX`.
const std = @import("std");

/// `m` has its top bit set. The value is `m * 2^e`, short by a few units of `m` at most.
const Wide = struct {
    m: u256,
    e: i32,

    fn mul(x: Wide, y: Wide) Wide {
        const p = std.math.mulWide(u256, x.m, y.m);
        const top: u1 = @truncate(p >> 511);
        return .{ .m = @truncate(p >> (@as(u9, 255) + top)), .e = x.e + y.e + 255 + top };
    }
    fn of(v: u128) Wide {
        const shift: u8 = @intCast(@clz(@as(u256, v)));
        return .{ .m = @as(u256, v) << shift, .e = -@as(i32, shift) };
    }
};

/// Digits as an integer, times a power of ten. Null for anything but a plain decimal of at most 38 digits.
fn scan(text: []const u8) ?struct { digits: u128, exponent: i32 } {
    var digits: u128 = 0;
    var exponent: i32 = 0;
    var used: u32 = 0;
    var point = false;
    for (text, 0..) |ch, i| switch (ch) {
        '0'...'9' => {
            if (digits != 0 or ch != '0') used += 1;
            if (used > 38) return null;
            digits = digits * 10 + (ch - '0');
            if (point) exponent -= 1;
        },
        '_' => {},
        '.' => if (point) return null else {
            point = true;
        },
        'e', 'E' => {
            const written = std.fmt.parseInt(i32, text[i + 1 ..], 10) catch return null;
            if (@abs(written) > 6000) return null;
            exponent += written;
            break;
        },
        else => return null,
    };
    return .{ .digits = digits, .exponent = exponent };
}

/// The nearest f128, or null when this precision cannot decide or the result is not a normal number.
fn normal(text: []const u8) ?f128 {
    const d = scan(text) orelse return null;
    if (d.digits == 0) return 0;
    // Five or a fifth, raised by squaring. Every product drops less than two units, and squaring
    // doubles what was dropped, so 13 bits of exponent leave an error below 2^20 units.
    var power: Wide = if (d.exponent >= 0) .of(5) else .{ .m = std.math.maxInt(u256) / 5 * 4, .e = -258 };
    var left = @abs(d.exponent);
    if (left >= 1 << 13) return null;
    var out: Wide = .of(d.digits);
    while (left != 0) : (left >>= 1) {
        if (left & 1 != 0) out = out.mul(power);
        power = power.mul(power);
    }
    const spare = 256 - 113;
    const half: u256 = 1 << (spare - 1);
    const rest = out.m & ((1 << spare) - 1);
    if (@max(rest, half) - @min(rest, half) < 1 << 20) return null;
    var top: u114 = @intCast(out.m >> spare);
    var exponent = out.e + d.exponent + 255 + 16383;
    if (rest > half) top += 1;
    if (top >> 113 != 0) {
        top >>= 1;
        exponent += 1;
    }
    if (exponent < 1 or exponent >= 0x7fff) return null;
    return @bitCast(@as(u128, @intCast(exponent)) << 112 | @as(u112, @truncate(top)));
}

pub fn parse(text: []const u8) std.fmt.ParseFloatError!f128 {
    return normal(text) orelse std.fmt.parseFloat(f128, text);
}

test "rust.flow quad literals equal the exact parser" {
    const t = std.testing;
    const fixed = [_][]const u8{
        "1.18973149535723176508575932662800702e+4932", "3.36210314311209350626267781732175260e-4932",
        "1.92592994438723585305597794258492732e-34",   "3.14159265358979323846264338327950288",
        "0.1",                                         "1e4932",
        "1.0",                                         "5e-324",
        "1_000.5",                                     "0.0",
        "2.5e-1",                                      "10384593717069655257060992658440193",
        "123456789012345678901234567890123456789.5",
    };
    var fast: usize = 0;
    for (fixed) |s| {
        try t.expectEqual(@as(u128, @bitCast(try std.fmt.parseFloat(f128, s))), @as(u128, @bitCast(try parse(s))));
        fast += @intFromBool(normal(s) != null);
    }
    // The halfway integer and the one with 40 digits go the exact way.
    try t.expectEqual(fixed.len - 2, fast);
    var random = std.Random.DefaultPrng.init(7);
    var buffer: [80]u8 = undefined;
    for (0..200) |_| {
        const digits = random.random().int(u112);
        const s = try std.fmt.bufPrint(&buffer, "{d}e{d}", .{ digits, random.random().intRangeAtMost(i32, -4960, 4890) });
        const fine = normal(s) orelse continue;
        try t.expectEqual(@as(u128, @bitCast(try std.fmt.parseFloat(f128, s))), @as(u128, @bitCast(fine)));
    }
    try t.expect(normal("1e5000") == null and normal("inf") == null and normal("0x1p3") == null);
}
