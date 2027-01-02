//! A character or a text as Rust source, so that a reader can tell each character from every other one.
const std = @import("std");
const assert = std.debug.assert;
const Io = std.Io;
const W = *Io.Writer;

/// Characters that cannot be seen or told from a space, that join the letter before them, or that turn the text around
/// them. By the data of Unicode 17.0.0: Cc, Cf, Zs, Zl, Zp and Co without NUL and the space, what is ignorable by
/// default, what never is a character, as `char::MAX`, and each mark whose script is Inherited. rustc also escapes the
/// other marks that extend a letter and the rest of what is not assigned.
const unseen = [_][2]u21{
    .{ 0x1, 0x1f },
    .{ 0x7f, 0xa0 },
    .{ 0xad, 0xad },
    .{ 0x300, 0x36f },
    .{ 0x485, 0x486 },
    .{ 0x600, 0x605 },
    .{ 0x61c, 0x61c },
    .{ 0x64b, 0x655 },
    .{ 0x670, 0x670 },
    .{ 0x6dd, 0x6dd },
    .{ 0x70f, 0x70f },
    .{ 0x890, 0x891 },
    .{ 0x8e2, 0x8e2 },
    .{ 0x951, 0x954 },
    .{ 0x115f, 0x1160 },
    .{ 0x1680, 0x1680 },
    .{ 0x17b4, 0x17b5 },
    .{ 0x180b, 0x180f },
    .{ 0x1ab0, 0x1add },
    .{ 0x1ae0, 0x1aeb },
    .{ 0x1cd0, 0x1cd2 },
    .{ 0x1cd4, 0x1ce0 },
    .{ 0x1ce2, 0x1ce8 },
    .{ 0x1ced, 0x1ced },
    .{ 0x1cf4, 0x1cf4 },
    .{ 0x1cf8, 0x1cf9 },
    .{ 0x1dc0, 0x1dff },
    .{ 0x2000, 0x200f },
    .{ 0x2028, 0x202f },
    .{ 0x205f, 0x206f },
    .{ 0x20d0, 0x20f0 },
    .{ 0x3000, 0x3000 },
    .{ 0x302a, 0x302d },
    .{ 0x3099, 0x309a },
    .{ 0x3164, 0x3164 },
    .{ 0xe000, 0xf8ff },
    .{ 0xfdd0, 0xfdef },
    .{ 0xfe00, 0xfe0f },
    .{ 0xfe20, 0xfe2d },
    .{ 0xfeff, 0xfeff },
    .{ 0xffa0, 0xffa0 },
    .{ 0xfff0, 0xfffb },
    .{ 0xfffe, 0xffff },
    .{ 0x101fd, 0x101fd },
    .{ 0x102e0, 0x102e0 },
    .{ 0x110bd, 0x110bd },
    .{ 0x110cd, 0x110cd },
    .{ 0x1133b, 0x1133b },
    .{ 0x13430, 0x1343f },
    .{ 0x1bca0, 0x1bca3 },
    .{ 0x1cf00, 0x1cf2d },
    .{ 0x1cf30, 0x1cf46 },
    .{ 0x1d167, 0x1d169 },
    .{ 0x1d173, 0x1d182 },
    .{ 0x1d185, 0x1d18b },
    .{ 0x1d1aa, 0x1d1ad },
    .{ 0x1fffe, 0x1ffff },
    .{ 0x2fffe, 0x2ffff },
    .{ 0x3fffe, 0x3ffff },
    .{ 0x4fffe, 0x4ffff },
    .{ 0x5fffe, 0x5ffff },
    .{ 0x6fffe, 0x6ffff },
    .{ 0x7fffe, 0x7ffff },
    .{ 0x8fffe, 0x8ffff },
    .{ 0x9fffe, 0x9ffff },
    .{ 0xafffe, 0xaffff },
    .{ 0xbfffe, 0xbffff },
    .{ 0xcfffe, 0xcffff },
    .{ 0xdfffe, 0xdffff },
    .{ 0xe0000, 0xe0fff },
    .{ 0xefffe, 0xeffff },
    .{ 0xf0000, 0x10ffff },
};

comptime {
    var end: u21 = 0;
    for (unseen) |run| {
        assert(end < run[0] and run[0] <= run[1]);
        end = run[1];
    }
}

/// `c` as a `char` literal.
pub fn character(w: W, c: u21) Io.Writer.Error!void {
    try w.writeByte('\'');
    try letter(w, c, '\'');
    try w.writeByte('\'');
}

/// `text`, which is UTF-8, as a string literal.
pub fn string(w: W, text: []const u8) Io.Writer.Error!void {
    try w.writeByte('"');
    var rest = std.unicode.Utf8View.initUnchecked(text).iterator();
    while (rest.nextCodepoint()) |c| try letter(w, c, '"');
    try w.writeByte('"');
}

/// `c` between two of `quote`. ASCII is as rustc writes it, and so is what `unseen` has.
fn letter(w: W, c: u21, quote: u8) Io.Writer.Error!void {
    switch (c) {
        0 => return w.writeAll("\\0"),
        '\t' => return w.writeAll("\\t"),
        '\r' => return w.writeAll("\\r"),
        '\n' => return w.writeAll("\\n"),
        '\\' => return w.writeAll("\\\\"),
        else => if (c == quote) return w.print("\\{u}", .{c}),
    }
    if (!visible(c)) return w.print("\\u{{{x}}}", .{c});
    try w.print("{u}", .{c});
}

pub fn visible(c: u21) bool {
    return c != 0 and std.sort.binarySearch([2]u21, &unseen, c, order) == null;
}

fn order(c: u21, run: [2]u21) std.math.Order {
    return if (c < run[0]) .lt else if (c > run[1]) .gt else .eq;
}

test "rust.types.escape writes a character that a reader can tell from the others" {
    const t = std.testing;
    var buffer: [16]u8 = undefined;
    for ([_]struct { u21, []const u8 }{
        .{ 0xe9, "'é'" },
        .{ '"', "'\"'" },
        .{ '\'', "'\\''" },
        .{ '\\', "'\\\\'" },
        .{ '\n', "'\\n'" },
        .{ 0x1b, "'\\u{1b}'" },
        .{ 0x7f, "'\\u{7f}'" },
        .{ 0xa0, "'\\u{a0}'" },
        .{ 0xa1, "'¡'" },
        .{ 0x2ff, "'\u{2ff}'" },
        .{ 0x300, "'\\u{300}'" },
        .{ 0x36f, "'\\u{36f}'" },
        .{ 0x370, "'\u{370}'" },
        .{ 0x61c, "'\\u{61c}'" },
        .{ 0x2027, "'\u{2027}'" },
        .{ 0x2028, "'\\u{2028}'" },
        .{ 0x202e, "'\\u{202e}'" },
        .{ 0x202f, "'\\u{202f}'" },
        .{ 0x2030, "'\u{2030}'" },
        .{ 0x3099, "'\\u{3099}'" },
        .{ 0xe000, "'\\u{e000}'" },
        .{ 0xe0fff, "'\\u{e0fff}'" },
        .{ 0x10ffff, "'\\u{10ffff}'" },
    }) |case| {
        const c, const expected = case;
        var w: Io.Writer = .fixed(&buffer);
        try character(&w, c);
        try t.expectEqualStrings(expected, w.buffered());
    }
    // rustc 1.100.1 escapes each of them. If their number changes, compare them again.
    var count: u64 = 0;
    for (unseen) |run| count += run[1] - run[0] + 1;
    try t.expectEqual(142247, count);
}

test "rust.types.escape writes a text in one line" {
    var buffer: [64]u8 = undefined;
    var w: Io.Writer = .fixed(&buffer);
    try string(&w, "it's \"\u{e9}\"\n\u{202e}\\");
    try std.testing.expectEqualStrings("\"it's \\\"\u{e9}\\\"\\n\\u{202e}\\\\\"", w.buffered());
}
