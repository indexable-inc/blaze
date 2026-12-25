//! Headings own everything up to the next heading of the same or higher
//! rank. Keep prose in runs so ordinary paragraph edits still merge by line.
const std = @import("std");
const Piece = @import("../merge/mod.zig").Piece;
const A = std.mem.Allocator;
const S = []const u8;
const ascii = std.ascii;
const mem = std.mem;

const Block = struct {
    start: usize,
    content: usize,
    end: usize,
    level: usize = 0,
    kind: S = "prose",
    key: S = "",
};

fn starts(s: S, prefix: S) bool {
    return mem.startsWith(u8, s, prefix);
}

fn run(s: S) usize {
    var n: usize = 0;
    while (n < s.len and s[n] == s[0]) n += 1;
    return n;
}

fn cell(s: S) ?S {
    const v = if (starts(s, "|")) s[1..] else s;
    var escaped = false;
    for (v, 0..) |c, i| {
        if (!escaped and c == '|') return mem.trim(u8, v[0..i], " \t");
        escaped = !escaped and c == '\\';
    }
    return null;
}

fn link(s: S) ?S {
    if (s.len < 3) return null;
    var marker: usize = 0;
    while (marker < s.len and ascii.isDigit(s[marker])) marker += 1;
    if (marker > 9 or marker + 1 >= s.len or !ascii.isWhitespace(s[marker + 1])) return null;
    const markers: S = if (marker == 0) "-*+" else ".)";
    if (mem.findScalar(u8, markers, s[marker]) == null) return null;
    const sep = mem.find(u8, s, "](") orelse return null;
    if (mem.findScalar(u8, s[2..sep], '[') == null) return null;
    const target = s[sep + 2 ..];
    var depth: usize = 0;
    for (target, 0..) |c, i| {
        if (c == '(') depth += 1;
        if (c == ')') {
            if (depth == 0) return target[0..i];
            depth -= 1;
        }
    }
    return null;
}

fn scan(a: A, text: S) ![]const Block {
    var blocks: std.ArrayList(Block) = .empty;
    var pos: usize = 0;
    var start: usize = 0;
    var fence: S = "";
    var comment = false;
    var table = false;
    while (pos < text.len) {
        const content = pos;
        const stop = mem.findScalarPos(u8, text, pos, '\n') orelse text.len;
        const raw = text[pos..stop];
        const line = mem.trim(u8, raw, " \t\r");
        pos = if (stop < text.len) stop + 1 else stop;
        var block: Block = .{ .start = start, .content = content, .end = pos };
        if (fence.len != 0) {
            if (starts(line, fence) and run(line) == line.len) fence = "";
        } else if (comment or starts(line, "<!--")) {
            comment = mem.find(u8, line, "-->") == null;
            continue;
        } else if (line.len == 0) {
            table = false;
            continue;
        } else if (starts(line, "```") or starts(line, "~~~")) {
            fence = line[0..run(line)];
            table = false;
        } else {
            const next = text[pos..][0 .. mem.findScalar(u8, text[pos..], '\n') orelse text.len - pos];
            const separator = cell(mem.trim(u8, next, " \t\r")) orelse "";
            const first = cell(line);
            table = first != null and (table or starts(line, "|") or
                (separator.len != 0 and mem.trim(u8, separator, ":-").len == 0));
            const hashes = run(line);
            if (line[0] == '#' and hashes <= 6 and hashes < line.len and ascii.isWhitespace(line[hashes])) {
                block.kind = "section";
                block.level = hashes;
                block.key = mem.trimStart(u8, line[hashes..], " \t");
                table = false;
            } else if (table) {
                block.kind = "row";
                block.key = first.?;
            } else if (link(line)) |url| {
                block.kind = "link";
                block.key = url;
            }
        }
        if (block.key.len == 0 and blocks.items.len > 0) {
            const prev = &blocks.items[blocks.items.len - 1];
            if (prev.key.len == 0 or
                (mem.eql(u8, prev.kind, "link") and content == start and raw.len > 0 and ascii.isWhitespace(raw[0])))
            {
                prev.end = pos;
                start = pos;
                continue;
            }
        }
        try blocks.append(a, block);
        start = pos;
    }
    return blocks.items;
}

const Reader = struct {
    a: A,
    text: S,
    blocks: []const Block,
    i: usize = 0,

    fn section(r: *Reader, level: usize, start: usize, body: usize) A.Error!Piece {
        var children: std.ArrayList(Piece) = .empty;
        var pos = body;
        var prose: usize = 0;
        while (r.i < r.blocks.len) {
            const b = r.blocks[r.i];
            if (b.level != 0 and b.level <= level) break;
            r.i += 1;
            var child: Piece = if (b.level == 0)
                .{ .text = r.text[b.start..b.end] }
            else
                try r.section(b.level, b.start, b.end);
            child.kind = b.kind;
            child.key = b.key;
            child.docs = r.text[b.start..b.content];
            if (b.key.len == 0) {
                child.key = try std.fmt.allocPrint(r.a, "{d}", .{prose});
                prose += 1;
            } else child.name = b.key;
            try children.append(r.a, child);
            pos = b.start + child.text.len;
        }
        return .{
            .text = r.text[start..if (level == 0) r.text.len else pos],
            .begin = body - start,
            .end = pos - start,
            .children = children.items,
            .ordered = false,
            .separator = "\n",
        };
    }
};

pub fn read(a: A, _: S, text: S) !?Piece {
    var reader: Reader = .{ .a = a, .text = text, .blocks = try scan(a, text) };
    return try reader.section(0, 0, 0);
}

fn expect(base: S, ours: S, theirs: S, want: ?S) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const result = try @import("merge.zig").merge(arena.allocator(), "p.md", base, ours, theirs);
    try std.testing.expectEqual(want == null, result.conflicts.len != 0);
    if (want) |w| try std.testing.expectEqualStrings(w, result.text);
}

test "merge Markdown headings, linked list items and table rows" {
    const h = "# Topics\n";
    const a = "<!-- a -->\n- [A](a)\n";
    const b = "- [B](b)\n";
    const table = "| id | value |\n|----|-------|\n";
    const x = "| x | one |\n";
    const y = "| y | two |\n";
    try expect(h, h ++ a, h ++ b, h ++ a ++ b);
    try expect(h, h ++ "1. [A](a)\n", h ++ "1. [B](b)\n", h ++ "1. [A](a)\n1. [B](b)\n");
    try expect(table, table ++ x, table ++ y, table ++ x ++ y);
    try expect(h, h ++ a, h ++ a, h ++ a);
    try expect(h, h, h ++ b, h ++ b);
    try expect(h ++ a ++ b, h ++ b, h ++ a ++ "- [New](b)\n", h ++ "- [New](b)\n");
    try expect(table ++ x, table ++ "| x | 1 |\n", table ++ "| x | 2 |\n", null);
    try expect(table ++ x, table ++ "| z | one |\n", table ++ "| x | 1 |\n", table ++ "| z | 1 |\n");
    try expect(h ++ b, h, h ++ "- [New](b)\n", null);
    try expect(h ++ b, h ++ "- [New](b)\n", h ++ "- [Other](b)\n", null);
    try expect(h ++ b, "# Links\n" ++ b, h ++ a, "# Links\n" ++ a);
    try expect(h ++ "### X\n", h ++ "### X\n" ++ a, h ++ "### X\n" ++ b, h ++ "### X\n" ++ a ++ b);
    try expect(h, h ++ "one\n", h ++ "two\n", null);
    const code = "```md\n# sample\n";
    try expect(code ++ "```\n", code ++ a ++ "```\n", code ++ b ++ "```\n", null);
}
