//! A paragraph of a comment with a line that is too long is filled again. Tables, code and drawings stay as they are.
const std = @import("std");
const Allocator = std.mem.Allocator;
const mem = std.mem;
const ArrayList = std.ArrayList;
const columns = @import("tidy_layout.zig").columns;
const S = []const u8;

const Line = struct {
    /// Spaces and slashes up to the text.
    lead: S,
    /// The spaces before the first word.
    inset: usize,
    words: S,
    /// `- ` or `1. `, which starts a paragraph of its own.
    bullet: usize,
};

fn read(line: S) ?Line {
    const indent = mem.findNone(u8, line, " ") orelse return null;
    if (!mem.startsWith(u8, line[indent..], "//")) return null;
    var end = indent + 2;
    if (end < line.len and (line[end] == '/' or line[end] == '!')) end += 1;
    const inset = mem.findNone(u8, line[end..], " ") orelse line.len - end;
    const words = line[end + inset ..];
    var bullet: usize = 0;
    if (mem.startsWith(u8, words, "- ") or mem.startsWith(u8, words, "* ")) bullet = 2;
    const digits = mem.findNone(u8, words, "0123456789") orelse 0;
    if (digits != 0 and mem.startsWith(u8, words[digits..], ". ")) bullet = digits + 2;
    return .{ .lead = line[0..end], .inset = inset, .words = words, .bullet = bullet };
}

/// Prose has one space between words, and starts one space after the slashes or below the text of its bullet.
fn isProse(line: Line, inset: usize) bool {
    if (line.inset != inset or line.words.len == 0 or mem.find(u8, line.words, "  ") != null) return false;
    return switch (line.words[0]) {
        '|', '#', '+', '=', '~', '<', '>' => false,
        else => !mem.startsWith(u8, line.words, "```") and !mem.startsWith(u8, line.words, "zig fmt:"),
    };
}

fn width(line: S) usize {
    return std.unicode.utf8CountCodepoints(line) catch line.len;
}

pub fn wrap(a: Allocator, source: [:0]const u8) ![:0]const u8 {
    var lines: ArrayList(S) = .empty;
    var split = mem.splitScalar(u8, source, '\n');
    while (split.next()) |line| try lines.append(a, line);
    var out: ArrayList(u8) = .empty;
    var fenced = false;
    var i: usize = 0;
    while (i < lines.items.len) {
        const start = i;
        i += 1;
        const head = read(lines.items[start]) orelse {
            fenced = false;
            try append(&out, a, lines.items[start]);
            continue;
        };
        if (mem.startsWith(u8, head.words, "```")) fenced = !fenced;
        const inset = head.inset + head.bullet;
        if (!fenced and head.inset == 1 and isProse(head, 1)) {
            while (i < lines.items.len) : (i += 1) {
                const next = read(lines.items[i]) orelse break;
                if (!mem.eql(u8, next.lead, head.lead) or next.bullet != 0 or !isProse(next, inset)) break;
            }
        }
        const long = for (lines.items[start..i]) |line| {
            if (width(line) > columns) break true;
        } else false;
        if (!long or fenced or head.inset != 1 or !isProse(head, 1)) {
            for (lines.items[start..i]) |line| try append(&out, a, line);
            continue;
        }
        try fill(&out, a, head, inset, lines.items[start..i]);
    }
    // The last line has no newline after it.
    _ = out.pop();
    return out.toOwnedSliceSentinel(a, 0);
}

fn append(out: *ArrayList(u8), a: Allocator, line: S) !void {
    try out.appendSlice(a, line);
    try out.append(a, '\n');
}

fn fill(out: *ArrayList(u8), a: Allocator, head: Line, inset: usize, lines: []const S) !void {
    try out.appendSlice(a, head.lead);
    var column = head.lead.len;
    var first = true;
    for (lines) |line| {
        var words = mem.tokenizeScalar(u8, read(line).?.words, ' ');
        while (words.next()) |word| {
            // A line may not start like a bullet or a heading, or it would read as one.
            const starts = mem.findScalar(u8, "-*#+|=~<>0123456789`", word[0]) != null;
            if (!first and column + 1 + width(word) > columns and !starts) {
                try out.append(a, '\n');
                try out.appendSlice(a, head.lead);
                try out.appendNTimes(a, ' ', inset);
                column = head.lead.len + inset;
            } else {
                try out.append(a, ' ');
                column += 1;
            }
            try out.appendSlice(a, word);
            column += width(word);
            first = false;
        }
    }
    try out.append(a, '\n');
}
