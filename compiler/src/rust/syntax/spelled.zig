//! One program for the tests of every edition. Blaze 2027 declares data with `type`, so there the
//! text is what `blaze fix` makes of the older one.
const std = @import("std");
const Edition = @import("../ids.zig").Edition;
const RecordChanges = @import("parse.zig").RecordChanges;
const Symbols = @import("../symbols.zig").Symbols;
const S = []const u8;

/// `source` as `edition` writes it. The names in `a` live as long as the result.
pub fn spelled(a: std.mem.Allocator, edition: Edition, source: S) !S {
    if (edition != .blaze2027) return source;
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const tokens = try @import("source.zig").lex(a, symbols, source, edition);
    var changes: RecordChanges = .{ .typed = false };
    try changes.collect(a, &tokens);
    var out: std.ArrayList(u8) = .empty;
    var end: usize = 0;
    for (changes.edits.items) |change| {
        const start = tokens.starts.?.at(change.token);
        std.debug.assert(start >= end); // The changes come in the order of the source.
        std.debug.assert(std.mem.startsWith(u8, source[start..], change.original));
        try out.appendSlice(a, source[end..start]);
        try out.appendSlice(a, change.text);
        end = start + change.original.len;
    }
    try out.appendSlice(a, source[end..]);
    return out.items;
}

test "rust.syntax a test's program is spelled as its edition declares data" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const older = "struct P { x: u8 } enum E { A, B(u8) } fn f() {}";
    try t.expectEqualStrings(older, try spelled(arena.allocator(), .blaze, older));
    const newer = try spelled(arena.allocator(), .blaze2027, older);
    try t.expect(std.mem.find(u8, newer, "struct") == null and std.mem.find(u8, newer, "enum") == null);
    try t.expectEqualStrings(newer, try spelled(arena.allocator(), .blaze2027, newer));
}
