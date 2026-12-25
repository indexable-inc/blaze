//! Numeric token spelling is preserved for macros. Only value readers apply a scale.
const std = @import("std");
const S = []const u8;
const ascii = std.ascii;
const mem = std.mem;
/// Compared with before each product: Zig 0.17.1's own x86-64 code generator misses some overflows of `@mulWithOverflow`
/// on a `u128`, and with it those of `std.math.mul`.
const most: u128 = std.math.maxInt(u128);

pub fn numericEnd(src: S) usize {
    var i: usize = 0;
    if (src.len > 2 and src[0] == '0' and mem.findScalar(u8, "xob", src[1]) != null) {
        i = 2;
        while (i < src.len and (src[i] == '_' or ascii.isDigit(src[i]) or (src[1] == 'x' and ascii.isHex(src[i])))) {
            i += 1;
        }
        return i;
    }
    while (i < src.len and (ascii.isDigit(src[i]) or src[i] == '_' or src[i] == '.')) i += 1;
    if (i < src.len and (src[i] == 'e' or src[i] == 'E')) {
        i += 1;
        if (i < src.len and (src[i] == '+' or src[i] == '-')) i += 1;
        while (i < src.len and (ascii.isDigit(src[i]) or src[i] == '_')) i += 1;
    }
    return i;
}

/// Null leaves an ordinary literal to its existing type and radix checks.
pub fn parse(raw: S) error{InvalidLiteral}!?u128 {
    const end = numericEnd(raw);
    const suffix = raw[end..];
    if (suffix.len == 0) return null;
    if (suffix[0] == 'u' or suffix[0] == 'i' or suffix[0] == 'f') {
        if (mem.eql(u8, suffix[1..], "size") or
            (suffix.len > 1 and mem.findNone(u8, suffix[1..], "0123456789") == null)) return null;
        return error.InvalidLiteral;
    }
    const unit = suffix[0 .. suffix.len - @as(usize, @intFromBool(suffix[suffix.len - 1] == 'B'))];
    const binary = unit.len == 2 and unit[1] == 'i';
    if (unit.len != 1 and !binary) return error.InvalidLiteral;
    const base: u64 = if (binary) 1024 else 1000;
    const factor: u64 = switch (unit[0]) {
        'k' => if (!binary) base else return error.InvalidLiteral,
        'K' => if (binary) base else return error.InvalidLiteral,
        'M' => base * base,
        'G' => base * base * base,
        'T' => base * base * base * base,
        else => return error.InvalidLiteral,
    };
    const digits = raw[0..end];
    if (end == 0 or !ascii.isDigit(digits[0])) return error.InvalidLiteral;
    const dot = mem.findScalar(u8, digits, '.') orelse end;
    var whole: u128 = 0;
    for (digits[0..dot]) |ch| {
        if (ch == '_') continue;
        if (!ascii.isDigit(ch)) return error.InvalidLiteral;
        const digit = ch - '0';
        if (whole > (most - digit) / 10) return error.InvalidLiteral;
        whole = whole * 10 + digit;
    }
    // Multiply from the right. Each discarded decimal place must be zero.
    // The carry stays below factor even for a fraction longer than 128 bits.
    var carry: u64 = 0;
    if (dot < end) {
        if (dot + 1 == end or !ascii.isDigit(digits[dot + 1])) return error.InvalidLiteral;
        var i = end;
        while (i > dot + 1) {
            i -= 1;
            const ch = digits[i];
            if (ch == '_') continue;
            if (!ascii.isDigit(ch)) return error.InvalidLiteral;
            const product = (ch - '0') * factor + carry;
            if (product % 10 != 0) return error.InvalidLiteral;
            carry = product / 10;
        }
    }
    if (whole > (most - carry) / factor) return error.InvalidLiteral;
    return whole * factor + carry;
}

/// Unsuffixed integer contexts such as attribute arguments and macro depths.
pub fn unsigned(comptime T: type, raw: S, base: u8) !T {
    if (try parse(raw)) |value| return std.math.cast(T, value) orelse error.Overflow;
    return std.fmt.parseUnsigned(T, raw, base);
}

test "rust.syntax scaled literals keep their suffix in one token" {
    const lexer = @import("lexer.zig");
    const t = std.testing;
    const src = "10k 1.5k 1_000k 4KiB";
    var result = try lexer.lex(t.allocator, src);
    defer result.deinit(t.allocator);
    try t.expectEqualSlices(
        lexer.TokenTag,
        &.{ .int_lit, .float_lit, .int_lit, .int_lit, .eof },
        result.tokens.items(.tag),
    );
    var words = mem.splitScalar(u8, src, ' ');
    var i: usize = 0;
    while (words.next()) |word| : (i += 1) try t.expectEqualStrings(word, result.slice(src, i));
}

test "rust.syntax scaled decimal literals are exact untyped integers" {
    const t = std.testing;
    for ([_]struct { S, u128 }{
        .{ "10k", 10000 },
        .{ "1kB", 1000 },
        .{ "1M", 1000000 },
        .{ "2MB", 2000000 },
        .{ "1G", 1000000000 },
        .{ "1GB", 1000000000 },
        .{ "1T", 1000000000000 },
        .{ "1TB", 1000000000000 },
        .{ "1Ki", 1024 },
        .{ "4KiB", 4096 },
        .{ "1Mi", 1 << 20 },
        .{ "2MiB", 2 << 20 },
        .{ "1Gi", 1 << 30 },
        .{ "1GiB", 1 << 30 },
        .{ "1Ti", 1 << 40 },
        .{ "1TiB", 1 << 40 },
        .{ "1_000k", 1000000 },
        .{ "1.5k", 1500 },
        .{ "0.0_01_k", 1 },
        .{ "0.0009765625Ki", 1 },
        .{ "0.0000000000009094947017729282379150390625Ti", 1 },
        .{ "340282366920938463463374607431768211.455k", std.math.maxInt(u128) },
    }) |case| try t.expectEqual(@as(?u128, case[1]), try parse(case[0]));
    for ([_]S{
        "0.1Ki",
        "0.0001k",
        "0x10k",
        "0b10M",
        "0o10G",
        "1e3k",
        "1.0E-1Ki",
        "1K",
        "1ki",
        "1B",
        "1kb",
        "1MiBB",
        "1ku8",
        "1.5f32k",
        "1.k",
        "340282366920938463463374607431768211.456k",
        "340282366920938463463374607431768212k",
        "340282366920938463463374607431768211456k",
    }) |raw| {
        try t.expectError(error.InvalidLiteral, parse(raw));
    }
    for ([_]S{ "1", "5u3", "10i64", "3usize", "1.5f32", "1e3", "0xB" }) |raw| try t.expect(try parse(raw) == null);
}
