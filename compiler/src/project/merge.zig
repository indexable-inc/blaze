//! One reader for all versions of a path. If any parse fails, compare
//! the original bytes of every version by lines.
const std = @import("std");
const core = @import("../merge/mod.zig");
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

pub fn read(a: A, path: S, text: S) !?core.Piece {
    const ext = std.fs.path.extension(path);
    if (mem.eql(u8, ext, ".rs") or mem.eql(u8, ext, ".bl")) return @import("merge_rust.zig").read(a, path, text);
    if (mem.eql(u8, ext, ".zig")) return @import("merge_zig.zig").read(a, path, text);
    if (mem.eql(u8, ext, ".md")) return @import("merge_markdown.zig").read(a, path, text);
    const name = std.fs.path.basename(path);
    if (mem.eql(u8, ext, ".toml") or mem.eql(u8, name, "blaze.lock") or mem.eql(u8, name, "Cargo.lock")) {
        return @import("merge_toml.zig").read(a, path, text);
    }
    return null;
}

pub fn merge(a: A, path: S, base: S, ours: S, theirs: S) !core.Result {
    if (mem.eql(u8, ours, theirs) or mem.eql(u8, base, theirs)) return .{ .text = ours };
    if (mem.eql(u8, base, ours)) return .{ .text = theirs };
    var roots: [3]core.Piece = undefined;
    for (&roots, [_]S{ base, ours, theirs }) |*root, text| {
        root.* = try read(a, path, text) orelse return core.mergeLines(a, base, ours, theirs);
        root.key = path;
    }
    const result = try core.merge(a, roots[0], roots[1], roots[2]);
    if (result.conflicts.len != 0) return result;
    const parsed = try read(a, path, result.text) orelse return core.mergeLines(a, base, ours, theirs);
    if (!try core.covers(a, roots[0], roots[1], roots[2], parsed, 0)) return core.mergeLines(a, base, ours, theirs);
    return result;
}

pub fn diff(a: A, path: S, before: S, after: S) ![]const core.Row {
    const lines = @import("../merge/lines.zig");
    var b = try read(a, path, before) orelse return lines.compare(a, path, before, after);
    var o = try read(a, path, after) orelse return lines.compare(a, path, before, after);
    b.key = path;
    o.key = path;
    return core.diff(a, b, o);
}

test "compare line spans after an insertion" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const rows = try diff(arena.allocator(), "x.txt", "a\nb\nc\n", "z\na\nb\ny\n");
    try testing.expect(rows.len == 2 and rows[0].change == .added and rows[1].change == .body);
    try testing.expectEqualStrings("x.txt:3", rows[1].item);
    try testing.expectEqualStrings("c\n", rows[1].before);
    try testing.expectEqualStrings("y\n", rows[1].after);
}

test "compare named additions, removals and a move" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const rows = try diff(arena.allocator(), "x.toml", "a=1\nb=2\nc=3\n", "b=2\na=1\nd=4\n");
    try testing.expect(rows.len == 3);
    try testing.expect(rows[0].change == .moved and rows[1].change == .removed and rows[2].change == .added);
}

test "merge preserves unchanged files including invalid syntax and missing final newline" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "f.bl", "f.rs", "f.zig", "f.md", "f.toml", "blaze.lock", "f.txt" }) |path| {
        const base = "x\r\n";
        const edit = "x\r\n{";
        for ([_][3]S{
            .{ edit, edit, edit },
            .{ base, edit, base },
            .{ base, base, edit },
            .{ base, edit, edit },
        }) |inputs| {
            const result = try merge(a, path, inputs[0], inputs[1], inputs[2]);
            try testing.expectEqualStrings(edit, result.text);
            try testing.expect(result.conflicts.len == 0);
        }
    }
}

test "merge reports a failed parse and prints all three versions" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const result = try merge(arena.allocator(), "x.zig", "const a = 0;", "{", "const a = 2;");
    try testing.expect(result.used_lines and result.conflicts.len == 1);
    try testing.expectEqualStrings(
        "<<<<<<< ours\n{\n||||||| base\nconst a = 0;\n=======\nconst a = 2;\n>>>>>>> theirs\n",
        result.text,
    );
}

test "same insertion before a surviving key is emitted once" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const result = try merge(arena.allocator(), "x.toml", "x=0\n", "y=1\nx=0\n", "y=1\nx=2\n");
    try testing.expectEqualStrings("y=1\nx=2\n", result.text);
}

test "merge follows moves and isolates a conflict by name" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const x = "fn x() { a(); b(); }\n";
    const y = "fn y() {}\n";
    const z = "fn x() { c(); b(); }\n";
    const moved = try merge(a, "m.bl", x ++ y, y ++ x, z ++ y);
    try testing.expectEqualStrings(y ++ z, moved.text);
    const statements = try merge(a, "m.bl", x, z, "fn x() { a(); d(); }\n");
    try testing.expectEqualStrings("fn x() { c(); d(); }\n", statements.text);
    const conflict = try merge(a, "m.bl", x ++ y, z ++ y, "fn x() { d(); b(); }\n" ++ y);
    try testing.expect(mem.startsWith(u8, conflict.text, "<<<<<<< ours m.bl.x\n" ++ z));
    try testing.expect(mem.endsWith(u8, conflict.text, ">>>>>>> theirs m.bl.x\n" ++ y));
}

test "random independent edits preserve every chosen line exactly once" {
    var rng = std.Random.DefaultPrng.init(0xdef1);
    for (0..128) |_| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var inputs = [_]std.ArrayList(u8){ .empty, .empty, .empty, .empty };
        for (0..16) |i| {
            const old = try fmt.allocPrint(a, "/// original {d}\nconst v{d} = 0;\n", .{ i, i });
            const edit = try fmt.allocPrint(a, "/// edited {d}\nconst v{d} = {d};\n", .{ i, i, rng.next() });
            const extra = try fmt.allocPrint(a, "// added {d}\nconst n{d} = 2;\n", .{ i, i });
            const bits = rng.next();
            const left = bits & 1 != 0;
            const both = bits & 2 != 0;
            const changed = if (bits & 4 != 0) edit else "";
            try inputs[0].appendSlice(a, old);
            try inputs[1].appendSlice(a, if (left or both) changed else old);
            try inputs[2].appendSlice(a, if (!left or both) changed else old);
            try inputs[3].appendSlice(a, changed);
            // An unchanged anchor fixes the gap even after a deletion.
            if (bits & 8 != 0) {
                try inputs[if (left) @as(usize, 1) else 2].appendSlice(a, extra);
                try inputs[3].appendSlice(a, extra);
            }
            const anchor = try fmt.allocPrint(a, "const anchor{d} = 3;\n", .{i});
            for (&inputs) |*input| try input.appendSlice(a, anchor);
        }
        const result = try merge(a, "m.zig", inputs[0].items, inputs[1].items, inputs[2].items);
        try testing.expect(!result.used_lines);
        try testing.expectEqualStrings(inputs[3].items, result.text);
    }
}
