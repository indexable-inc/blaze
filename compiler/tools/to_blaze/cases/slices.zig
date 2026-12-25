//! Slices, arrays, byte order, loops with several inputs.
const std = @import("std");
const mem = std.mem;

fn find(hay: []const u8, needle: u8) ?usize {
    for (hay, 0..) |c, i| if (c == needle) return i;
    return null;
}

fn sum(xs: []const u32) u64 {
    var total: u64 = 0;
    for (xs) |x| total += x;
    return total;
}

fn double(xs: []u32) void {
    for (xs) |*x| x.* *= 2;
}

fn dot(a: []const u32, b: []const u32) u32 {
    var out: u32 = 0;
    for (a, b) |x, y| out += x * y;
    return out;
}

fn reverse(buffer: []u8, from: []const u8) []const u8 {
    var i: usize = from.len;
    var n: usize = 0;
    while (i > 0) {
        i -= 1;
        buffer[n] = from[i];
        n += 1;
    }
    return buffer[0..n];
}

pub fn run() i64 {
    var list = [_]u32{ 1, 2, 3, 4, 5 };
    double(list[1..4]);
    double(&list);
    var total = sum(&list) + sum(list[2..]) + dot(list[0..2], list[3..5]);
    if (find("abcdef", 'd')) |at| total += at;
    if (find("abcdef", 'z') == null) total += 1000;
    var bytes: [16]u8 = undefined;
    @memset(&bytes, 7);
    @memcpy(bytes[2..6], "wxyz");
    mem.writeInt(u32, bytes[8..12], 0x01020304, .big);
    total += mem.readInt(u16, bytes[1..3], .little);
    total += mem.readInt(u32, bytes[8..][0..4], .big);
    var out: [8]u8 = undefined;
    const back = reverse(&out, "live");
    if (mem.eql(u8, back, "evil") and mem.startsWith(u8, back, "ev")) total += 17;
    for (0..3) |k| total += k * bytes[k];
    return @intCast(total);
}
