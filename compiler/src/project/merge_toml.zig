//! Keep statement boundaries from the manifest parser. A projected table
//! loses whether a field came from an inline table, a dotted key or a header.
const std = @import("std");
const toml = @import("../rust/package/toml.zig");
const lock = @import("../rust/package/project_lock.zig");
const Piece = @import("../merge/mod.zig").Piece;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

// Quoting and spaces around dots do not change a key. Keep a literal
// dot inside a quoted component distinct from a path separator.
fn identity(a: A, span: toml.Span) !S {
    var key: ArrayList(u8) = .empty;
    for (span.key.parts, 0..) |part, i| {
        if (i != 0) try key.append(a, '.');
        for (part) |c| {
            if (c == '.' or c == '\\') try key.append(a, '\\');
            try key.append(a, c);
        }
    }
    return key.items;
}

fn pins(a: A, text: S) !Piece {
    var rows: ArrayList(Piece) = .empty;
    var lines = mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        const split = mem.findScalarLast(u8, line, ' ') orelse return error.InvalidPin;
        const start = @intFromPtr(line.ptr) - @intFromPtr(text.ptr);
        try rows.append(a, .{
            .kind = "pin",
            .key = line[0..split],
            .text = text[start..][0 .. line.len + 1],
        });
    }
    return .{ .text = text, .ordered = false, .sorted = true, .children = rows.items, .end = text.len };
}

pub fn read(a: A, path: S, text: S) !?Piece {
    const file = std.fs.path.basename(path);
    // Older blaze.lock files are TOML.
    if (mem.eql(u8, file, "blaze.lock") and lock.valid(text)) return try pins(a, text);
    var spans: ArrayList(toml.Span) = .empty;
    const tables = toml.parseWithSpans(a, text, &spans) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return null;
    };
    var groups: ArrayList(Piece) = .empty;
    var pos: usize = if (mem.startsWith(u8, text, "\xef\xbb\xbf")) 3 else 0;
    const begin = pos;
    var i: usize = 0;
    // The first table always exists. Otherwise adding a global after adding
    // the first header on the other side could silently change its scope.
    while (true) {
        const start = pos;
        var group: Piece = .{ .kind = "global", .text = "", .ordered = false, .separator = "\n" };
        if (groups.items.len != 0) {
            const h = spans.items[i];
            if (pos > h.start) return null;
            group.kind = "table";
            group.docs = text[pos..h.start];
            if (h.multiple) {
                // Ordinary arrays of tables have positional semantics.
                if (!mem.eql(u8, file, "Cargo.lock")) return null;
                const row = tables[h.table orelse return null];
                group.key = try mem.join(
                    a,
                    " ",
                    &.{
                        try identity(a, h),                    row.get("name") orelse return null,
                        row.get("version") orelse return null, row.get("source") orelse "",
                    },
                );
            } else {
                group.key = try identity(a, h);
                group.name = h.key.raw;
            }
            pos = h.end;
            i += 1;
        }
        group.begin = pos - start;
        var fields: ArrayList(Piece) = .empty;
        while (i < spans.items.len and spans.items[i].table == null) : (i += 1) {
            const f = spans.items[i];
            if (pos > f.start) return null;
            try fields.append(a, .{
                .kind = "entry",
                .key = try identity(a, f),
                .name = f.key.raw,
                .docs = text[pos..f.start],
                .text = text[pos..f.end],
            });
            pos = f.end;
        }
        group.children = fields.items;
        group.end = pos - start;
        group.text = text[start..pos];
        try groups.append(a, group);
        if (i == spans.items.len) break;
    }
    return .{ .text = text, .begin = begin, .end = pos, .children = groups.items, .ordered = false, .separator = "\n" };
}

fn expect(path: S, base: S, ours: S, theirs: S, want: ?S) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const result = try @import("merge.zig").merge(arena.allocator(), path, base, ours, theirs);
    try std.testing.expectEqual(want == null, result.conflicts.len != 0);
    if (want) |w| try std.testing.expectEqualStrings(w, result.text);
}

test "merge TOML entries, headers, multiline values and attached comments" {
    const path = "p.toml";
    const head = "[x]\n";
    const first = "# a\na = [\n 'v'\n]\n";
    const second = "b = 2\n";
    try expect(path, head, head ++ first, head ++ second, head ++ first ++ second);
    try expect(path, head, head ++ second, head ++ "'b' = 3\n", null);
    try expect(path, "", "x.z = 1\n", "x . 'z' = 2\n", null);
    try expect(path, "", head, "[y]\n", head ++ "[y]\n");
    try expect(path, head, head ++ first, head ++ first, head ++ first);
    try expect(path, head ++ second, head ++ first ++ second, head ++ second ++ first, head ++ first ++ second);
    try expect(path, head ++ first, head ++ first, head ++ second, head ++ second);
    try expect(path, head ++ first ++ second, head ++ first ++ "b = 3\n", head ++ second, head ++ "b = 3\n");
    try expect(path, head ++ second, head ++ "b = 3\n", head ++ "b = 4\n", null);
    try expect(path, head ++ second, head, head ++ "b = 4\n", null);
    try expect(path, head ++ second, head ++ "c = 2\n", head ++ "b = 4\n", head ++ "c = 4\n");
    try expect(path, head ++ second, "[y]\n" ++ second, head ++ "b = 4\n", "[y]\nb = 4\n");
    try expect(path, "[[x]]\n", "[[x]]\na = 0\n", "[[x]]\nb = 1\n", null);
}

test "merge lock pins by package and version in canonical order" {
    const path = "blaze.lock";
    const first = "a 1 " ++ "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" ++ "\n";
    const second = "b 1 " ++ "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" ++ "\n";
    const edited = "a 1 " ++ "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc" ++ "\n";
    try expect(path, "", second, first, first ++ second);
    try expect(path, "", first, first, first);
    try expect(path, first, first, edited, edited);
    try expect(path, first, first ++ second, edited, edited ++ second);
    try expect(path, first, "", edited, null);
    try expect(
        path,
        first,
        "a 1 " ++ "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd" ++ "\n",
        edited,
        null,
    );
}
