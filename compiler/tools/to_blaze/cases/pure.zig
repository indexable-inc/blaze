//! Pure functions: checked, wrapping and saturating arithmetic, shifts, casts.
const std = @import("std");

const prime: u32 = 0x01000193;
const limit = 300;

/// FNV-1a.
fn hash(bytes: []const u8) u32 {
    var h: u32 = 0x811c9dc5;
    for (bytes) |b| {
        h ^= b;
        h *%= prime;
    }
    return h;
}

fn mix(a: u64, b: u32) u64 {
    const x = a +% (@as(u64, b) << 7);
    return x ^ (x >> 33);
}

fn collatz(start: u64) u32 {
    var n = start;
    var steps: u32 = 0;
    while (n != 1) : (steps += 1) {
        if (n % 2 == 0) {
            n /= 2;
        } else n = 3 * n + 1;
    }
    return steps;
}

fn low(x: u32) u8 {
    return @truncate(x >> 3);
}

pub fn run() i64 {
    var sum: i64 = hash("hello world");
    sum += collatz(27);
    sum += low(0xabcdef);
    sum += @as(u8, 250) +| 20; // saturates
    sum += @intCast(mix(5, 9) & 0xffff);
    sum -= @divTrunc(-17, 4) * limit;
    sum += @mod(-17, 4);
    sum += @popCount(@as(u32, 0xff0f)) + @clz(@as(u32, 1));
    const small: u8 = 200;
    sum += @min(small, limit) + @max(sum, 4);
    const wide: u32 = 70_000;
    const cut: u8 = @min(wide, 255); // the result takes the smaller type
    sum += @as(u32, cut) + @min(wide, small);
    if (small < limit and wide > limit) sum += 11;
    return sum + std.math.maxInt(u16);
}
