//! Strings, escapes, character classes, constant tables.
const std = @import("std");

const Word = struct { text: []const u8, id: u16 };

const table = [_]Word{
    .{ .text = "if", .id = 1 },
    .{ .text = "else", .id = 2 },
    .{ .text = "while\n", .id = 3 },
};

const digits = "0123456789abcdef";

fn lookup(text: []const u8) ?u16 {
    for (table) |w| {
        if (std.mem.eql(u8, w.text, text)) return w.id;
    }
    return null;
}

fn hex(out: *[8]u8, value: u32) []const u8 {
    var v = value;
    var i: usize = 8;
    while (true) {
        i -= 1;
        out[i] = digits[v & 15];
        v >>= 4;
        if (v == 0) break;
    }
    return out[i..];
}

fn score(text: []const u8) u32 {
    var n: u32 = 0;
    for (text) |c| {
        if (std.ascii.isDigit(c)) n += 1;
        if (std.ascii.isUpper(c)) n += std.ascii.toLower(c);
    }
    return n;
}

pub fn run() i64 {
    var buffer: [8]u8 = undefined;
    const h = hex(&buffer, 0xCafe5);
    var total: u32 = @intCast(h.len);
    for (h) |c| total = total *% 31 +% c;
    total +%= lookup("else") orelse 50;
    total +%= lookup("while\x0a") orelse 60;
    total +%= lookup("for") orelse 70;
    if (std.mem.findScalar(u8, "a\"b\\", '\\')) |i| total +%= @intCast(i);
    return total +% score("Ab3 \u{e9} Z9");
}
