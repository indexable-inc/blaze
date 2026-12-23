//! One reader for all versions of a path. If any parse fails, compare
//! the original bytes of every version by lines.
const std = @import("std");
const core = @import("../merge/mod.zig");
const A = std.mem.Allocator;
const S = []const u8;

fn read(a: A, path: S, text: S) !?core.Piece {
    const ext = std.fs.path.extension(path);
    if (std.mem.eql(u8, ext, ".rs") or std.mem.eql(u8, ext, ".bl")) return @import("merge_rust.zig").read(a, path, text);
    if (std.mem.eql(u8, ext, ".zig")) return @import("merge_zig.zig").read(a, path, text);
    if (std.mem.eql(u8, ext, ".md")) return @import("merge_markdown.zig").read(a, path, text);
    const name = std.fs.path.basename(path);
    if (std.mem.eql(u8, ext, ".toml") or std.mem.eql(u8, name, "blaze.lock") or std.mem.eql(u8, name, "Cargo.lock")) return @import("merge_toml.zig").read(a, path, text);
    return null;
}

pub fn merge(a: A, path: S, base: S, ours: S, theirs: S) !core.Result {
    if (std.mem.eql(u8, ours, theirs) or std.mem.eql(u8, base, theirs)) return .{ .text = ours };
    if (std.mem.eql(u8, base, ours)) return .{ .text = theirs };
    var roots: [3]core.Piece = undefined;
    for (&roots, [_]S{ base, ours, theirs }) |*root, text| {
        root.* = try read(a, path, text) orelse return core.mergeLines(a, base, ours, theirs);
        root.key = path;
    }
    return core.merge(a, roots[0], roots[1], roots[2]);
}

pub fn diff(a: A, path: S, before: S, after: S) ![]const core.Row {
    var b = try read(a, path, before) orelse core.Piece{ .text = before };
    var o = try read(a, path, after) orelse core.Piece{ .text = after };
    b.key = path;
    o.key = path;
    return core.diff(a, b, o);
}

test "merge preserves unchanged files including invalid syntax and missing final newline" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "f.bl", "f.rs", "f.zig", "f.md", "f.toml", "blaze.lock", "f.txt" }) |path| {
        const base = "x\r\n";
        const edit = "x\r\n{";
        for ([_][3]S{ .{ edit, edit, edit }, .{ base, edit, base }, .{ base, base, edit }, .{ base, edit, edit } }) |inputs| {
            const result = try merge(a, path, inputs[0], inputs[1], inputs[2]);
            try std.testing.expectEqualStrings(edit, result.text);
            try std.testing.expect(result.conflicts.len == 0);
        }
    }
}
test "merge reports a failed parse and prints all three versions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const result = try merge(arena.allocator(), "x.zig", "const a = 0;", "{", "const a = 2;");
    try std.testing.expect(result.used_lines and result.conflicts.len == 1);
    try std.testing.expectEqualStrings("<<<<<<< ours\n{\n||||||| base\nconst a = 0;\n=======\nconst a = 2;\n>>>>>>> theirs\n", result.text);
}
test "same insertion before a surviving key is emitted once" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const result = try merge(arena.allocator(), "x.toml", "x=0\n", "y=1\nx=0\n", "y=1\nx=2\n");
    try std.testing.expectEqualStrings("y=1\nx=2\n", result.text);
}
