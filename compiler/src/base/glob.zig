//! Shell patterns: `case`, `${x#p}`, names of files, `find -name`. A byte after `\` stands for itself.
const std = @import("std");
const tool = @import("tool.zig");
const regex = @import("regex.zig");
const S = []const u8;
const mem = std.mem;

pub fn match(pattern: S, text: S) bool {
    var p: usize = 0;
    var i: usize = 0;
    var star: ?usize = null;
    var from: usize = 0;
    while (true) {
        if (p < pattern.len and pattern[p] == '*') {
            star = p;
            from = i;
            p += 1;
            continue;
        }
        if (i == text.len and p == pattern.len) return true;
        if (i < text.len and p < pattern.len) {
            if (one(pattern[p..], text[i])) |n| {
                p += n;
                i += 1;
                continue;
            }
        }
        if (star == null or from == text.len) return false;
        from += 1;
        i = from;
        p = star.? + 1;
    }
}

/// How much of the pattern `c` takes.
fn one(p: S, c: u8) ?usize {
    switch (p[0]) {
        '?' => return 1,
        '\\' => if (p.len > 1) return if (p[1] == c) 2 else null,
        '[' => if (set(p, c)) |found| return if (found[0]) found[1] else null,
        else => {},
    }
    return if (p[0] == c) 1 else null;
}

/// Whether the set at the start holds `c`, and its length. Null when it has no end.
fn set(p: S, c: u8) ?struct { bool, usize } {
    var i: usize = 1;
    const not = i < p.len and (p[i] == '!' or p[i] == '^');
    i += @intFromBool(not);
    const first = i;
    var in = false;
    while (i < p.len and (p[i] != ']' or i == first)) {
        if (mem.startsWith(u8, p[i..], "[:")) {
            if (mem.findPos(u8, p, i, ":]")) |end| {
                in = in or (regex.member(p[i + 2 .. end], c) catch false);
                i = end + 2;
                continue;
            }
        }
        i += @intFromBool(p[i] == '\\' and i + 1 < p.len);
        const from = p[i];
        i += 1;
        var to = from;
        if (i + 1 < p.len and p[i] == '-' and p[i + 1] != ']') {
            i += 1;
            i += @intFromBool(p[i] == '\\' and i + 1 < p.len);
            to = p[i];
            i += 1;
        }
        in = in or (c >= from and c <= to);
    }
    return if (i < p.len) .{ in != not, i + 1 } else null;
}

pub fn special(text: S) bool {
    var i: usize = 0;
    while (i < text.len) : (i += 1) switch (text[i]) {
        '\\' => i += 1,
        '*', '?', '[' => return true,
        else => {},
    };
    return false;
}

pub fn unquote(a: tool.A, text: S) error{OutOfMemory}!S {
    if (mem.findScalar(u8, text, '\\') == null) return text;
    var out: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < text.len) : (i += 1) {
        i += @intFromBool(text[i] == '\\' and i + 1 < text.len);
        try out.append(a, text[i]);
    }
    return out.items;
}

/// The files that `pattern` names, sorted, or none.
pub fn files(a: tool.A, pattern: S) error{OutOfMemory}![]const S {
    var found: std.ArrayList(S) = .empty;
    try walk(a, "", pattern, &found);
    mem.sortUnstable(S, found.items, {}, tool.less);
    return found.items;
}

fn walk(a: tool.A, before: S, pattern: S, found: *std.ArrayList(S)) error{OutOfMemory}!void {
    var start: usize = 0;
    while (start < pattern.len and pattern[start] == '/') start += 1;
    const end = mem.findScalarPos(u8, pattern, start, '/') orelse pattern.len;
    const head = try mem.concat(a, u8, &.{ before, pattern[0..start] });
    const part = pattern[start..end];
    const rest = pattern[end..];
    if (!special(part)) {
        const path = try mem.concat(a, u8, &.{ head, try unquote(a, part) });
        if (rest.len == 0) {
            if (tool.lstat(a, if (path.len == 0) "." else path) != null) try found.append(a, path);
        } else try walk(a, path, rest, found);
        return;
    }
    const names = tool.list(a, if (head.len == 0) "." else head) catch |err|
        return if (err == error.OutOfMemory) error.OutOfMemory else {};
    for (names) |name| {
        if (name[0] == '.' and part[0] != '.') continue;
        if (!match(part, name)) continue;
        const path = try mem.concat(a, u8, &.{ head, name });
        if (rest.len == 0) {
            try found.append(a, path);
        } else if (tool.stat(a, path)) |s| {
            if (s.kind == .dir) try walk(a, path, rest, found);
        }
    }
}

test "base.glob a pattern takes what the shell's would" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    for ([_]struct { S, S, bool }{
        .{ "*", "", true },            .{ "*.c", "a.c", true },       .{ "*.c", "a.cc", false },
        .{ "a*b*c", "aXbYbc", true },  .{ "[!a-c]x", "dx", true },    .{ "[a-c]x", "dx", false },
        .{ "\\*", "*", true },         .{ "\\*", "x", false },        .{ "[]x]", "]", true },
        .{ "[x", "[x", true },         .{ "-*=*", "--a=b", true },    .{ "??", "a", false },
        .{ "*[!0-9]*", "123", false }, .{ "[[:alpha:]]", "q", true }, .{ "*\\ *", "a b", true },
        .{ "[\\/]*", "/x", true },
    }) |c| {
        errdefer std.debug.print("{s} {s}\n", .{ c[0], c[1] });
        try std.testing.expectEqual(c[2], match(c[0], c[1]));
    }
}
