//! `patch` for unified diffs. A hunk may have moved, but every line of it must fit: what other programs guess at
//! (fuzz, reversed or already applied patches) refuses the script by name.
const std = @import("std");
const tool = @import("tool.zig");
const S = tool.S;
const Tool = tool.Tool;
const Error = tool.Error;
const eql = tool.eql;
const ArrayList = std.ArrayList;
const c = std.c;
const fmt = std.fmt;
const mem = std.mem;

const Options = struct {
    strip: ?usize = null,
    input: S = "-",
    dir: ?S = null,
    silent: bool = false,
    back: bool = false,
    dry: bool = false,
    file: ?S = null,
};
const Hunk = struct { at: usize, to: usize, old: ArrayList(S) = .empty, new: ArrayList(S) = .empty };

pub fn run(t: *Tool) Error!u8 {
    var o: Options = .{};
    var l: tool.Letters = .{ .args = t.args };
    var names: ArrayList(S) = .empty;
    while (l.at < t.args.len or l.rest.len != 0) {
        if (l.rest.len == 0) {
            const word = t.args[l.at];
            if (word.len < 2 or word[0] != '-') {
                try names.append(t.a, word);
                l.at += 1;
                continue;
            }
            if (mem.startsWith(u8, word, "--")) {
                const at = mem.findScalar(u8, word, '=') orelse word.len;
                const value: S = if (at < word.len) word[at + 1 ..] else "";
                const name = word[2..at];
                if (eql(name, "strip")) {
                    o.strip = fmt.parseInt(usize, value, 10) catch return error.Usage;
                } else if (eql(name, "input")) {
                    o.input = value;
                } else if (eql(name, "directory")) {
                    o.dir = value;
                } else if (eql(name, "silent") or eql(name, "quiet")) {
                    o.silent = true;
                } else if (eql(name, "reverse")) {
                    o.back = true;
                } else if (eql(name, "dry-run")) {
                    o.dry = true;
                } else if (!eql(name, "forward") and
                    !eql(name, "force") and
                    !eql(name, "batch") and
                    !eql(name, "unified") and
                    !eql(name, "binary") and
                    !eql(name, "no-backup-if-mismatch"))
                {
                    return t.unsupported("{s}", .{word});
                }
                l.at += 1;
                continue;
            }
        }
        switch (l.next() orelse break) {
            'p' => o.strip = fmt.parseInt(usize, try l.value(), 10) catch return error.Usage,
            'i' => o.input = try l.value(),
            'd' => o.dir = try l.value(),
            's' => o.silent = true,
            'R' => o.back = true,
            'C' => o.dry = true,
            'N', 'f', 't', 'u' => {},
            else => |x| return t.unsupported("-{c}", .{x}),
        }
    }
    if (names.items.len > 2) return error.Usage;
    if (names.items.len > 0) o.file = names.items[0];
    if (names.items.len > 1) o.input = names.items[1];
    if (o.dir) |dir| {
        if (c.chdir(tool.z(t.a, dir)) != 0) {
            t.say("can't cd to {s}: {s}", .{ dir, tool.reason() });
            return 2;
        }
    }
    const text = try t.read(o.input) orelse return 2;
    var lines: ArrayList(S) = .empty;
    var it = mem.splitScalar(u8, text, '\n');
    while (it.next()) |line| {
        try lines.append(
            t.a,
            if (it.index == null) line else text[@intFromPtr(line.ptr) - @intFromPtr(text.ptr) ..][0 .. line.len + 1],
        );
    }
    const all = lines.items;
    var i: usize = 0;
    var found = false;
    while (i < all.len) {
        for ([_]S{ "GIT binary patch", "rename from ", "copy from ", "*** " }) |word| {
            if (mem.startsWith(u8, all[i], word)) return t.unsupported("a patch with \"{s}\"", .{word});
        }
        if (!mem.startsWith(u8, all[i], "--- ") or
            i + 2 >= all.len or
            !mem.startsWith(u8, all[i + 1], "+++ ") or
            !mem.startsWith(u8, all[i + 2], "@@ -"))
        {
            i += 1;
            continue;
        }
        found = true;
        var old = place(all[i][4..], o.strip);
        var new = place(all[i + 1][4..], o.strip);
        i += 2;
        var hunks: ArrayList(Hunk) = .empty;
        while (i < all.len and mem.startsWith(u8, all[i], "@@ -")) try hunks.append(t.a, try hunk(t, all, &i, o.back));
        if (o.back) mem.swap(?S, &old, &new);
        try one(t, &o, old, new, hunks.items);
    }
    if (!found) {
        t.say("no patch in the input", .{});
        return 2;
    }
    return 0;
}

/// Null for /dev/null. Without a number only the last name counts.
fn place(word: S, strip: ?usize) ?S {
    const end = mem.findAny(u8, word, "\t\r\n") orelse word.len;
    var name = word[0..end];
    if (eql(name, "/dev/null")) return null;
    const n = strip orelse return std.fs.path.basenamePosix(name);
    for (0..n) |_| {
        const at = mem.findScalar(u8, name, '/') orelse break;
        name = mem.trimStart(u8, name[at..], "/");
    }
    return name;
}

fn hunk(t: *Tool, all: []const S, i: *usize, back: bool) Error!Hunk {
    const head = all[i.*];
    var words = mem.tokenizeScalar(u8, head, ' ');
    _ = words.next();
    const old = range(words.next() orelse "") orelse return t.unsupported("the line {s}", .{head});
    const new = range(words.next() orelse "") orelse return t.unsupported("the line {s}", .{head});
    i.* += 1;
    var h: Hunk = .{ .at = if (back) new[0] else old[0], .to = if (back) old[0] else new[0] };
    var left = [2]usize{ old[1], new[1] };
    while (left[0] + left[1] != 0) : (i.* += 1) {
        if (i.* >= all.len) return t.unsupported("a hunk that ends early: {s}", .{head});
        const line = all[i.*];
        // Mail programs drop the space of an empty line.
        const kind: u8 = if (line.len == 0 or line[0] == '\n') ' ' else line[0];
        if (kind == '\\') continue;
        const body = if (line.len == 0 or line[0] == '\n') line else line[1..];
        const own = if (i.* + 1 < all.len and mem.startsWith(u8, all[i.* + 1], "\\ "))
            mem.trimEnd(u8, body, "\n")
        else
            body;
        const gone = kind == ' ' or kind == '-';
        const comes = kind == ' ' or kind == '+';
        if (!gone and !comes or gone and left[0] == 0 or comes and left[1] == 0) {
            return t.unsupported("a hunk whose lines do not add up: {s}", .{head});
        }
        if (gone) {
            left[0] -= 1;
            try (if (back) &h.new else &h.old).append(t.a, own);
        }
        if (comes) {
            left[1] -= 1;
            try (if (back) &h.old else &h.new).append(t.a, own);
        }
    }
    if (i.* < all.len and mem.startsWith(u8, all[i.*], "\\ ")) i.* += 1;
    return h;
}

fn range(word: S) ?[2]usize {
    if (word.len < 2) return null;
    const at = mem.findScalar(u8, word, ',') orelse word.len;
    const start = fmt.parseInt(usize, word[1..at], 10) catch return null;
    return .{ start, if (at == word.len) 1 else fmt.parseInt(usize, word[at + 1 ..], 10) catch return null };
}

fn fits(have: []const S, at: usize, want: []const S) bool {
    if (at + want.len > have.len) return false;
    for (have[at..][0..want.len], want) |x, y| if (!eql(x, y)) return false;
    return true;
}

fn one(t: *Tool, o: *const Options, old: ?S, new: ?S, hunks: []const Hunk) Error!void {
    const a = t.a;
    const file = o.file orelse blk: {
        if (old) |name| if (tool.stat(a, name) != null) break :blk name;
        break :blk new orelse old orelse return t.unsupported("a patch of no file", .{});
    };
    // A patch must not name files outside, whatever the sandbox says.
    if (o.file == null and (file.len == 0 or file[0] == '/')) return t.unsupported("the file name {s}", .{file});
    var parts = mem.splitScalar(u8, file, '/');
    while (parts.next()) |part| {
        if (o.file == null and eql(part, "..")) return t.unsupported("the file name {s}", .{file});
    }
    var have: ArrayList(S) = .empty;
    const stat = tool.stat(a, file);
    if (stat != null) {
        const text = try t.read(file) orelse return t.unsupported("{s}, which cannot be read", .{file});
        var at: usize = 0;
        while (at < text.len) {
            const end = if (mem.findScalarPos(u8, text, at, '\n')) |n| n + 1 else text.len;
            try have.append(a, text[at..end]);
            at = end;
        }
    } else if (old != null and !(hunks.len == 1 and hunks[0].at == 0 and hunks[0].old.items.len == 0)) {
        return t.unsupported("{s}, which does not exist", .{file});
    }
    if (!o.silent) try t.out.print(a, "patching file {s}\n", .{file});
    var made: ArrayList(u8) = .empty;
    var used: usize = 0;
    var moved: isize = 0;
    for (hunks, 1..) |h, number| {
        const first: isize = @intCast(if (h.old.items.len == 0) h.at else h.at -| 1);
        const guess: usize = @intCast(@max(first + moved, 0));
        const at = blk: for (0..have.items.len + 1) |far| {
            if (guess + far <= have.items.len and guess + far >= used and fits(have.items, guess + far, h.old.items)) {
                break :blk guess + far;
            }
            if (far != 0 and far <= guess and guess - far >= used and fits(have.items, guess - far, h.old.items)) {
                break :blk guess - far;
            }
        } else return t.unsupported("hunk {d}, which does not fit {s}", .{ number, file });
        moved = @as(isize, @intCast(at)) - first;
        if (moved != 0 and !o.silent) {
            try t.out.print(a, "Hunk #{d} succeeded at {d} (offset {d} line{s}).\n", .{
                number, at + 1,
                moved,  if (@abs(moved) == 1) "" else "s",
            });
        }
        for (have.items[used..at]) |line| try made.appendSlice(a, line);
        for (h.new.items) |line| try made.appendSlice(a, line);
        used = at + h.old.items.len;
    }
    for (have.items[used..]) |line| try made.appendSlice(a, line);
    if (o.dry) return;
    if (made.items.len == 0 and (new == null or hunks.len == 1 and hunks[0].to == 0)) {
        if (c.unlink(tool.z(a, file)) != 0) return t.unsupported("{s}, which cannot be removed", .{file});
        return;
    }
    for (file, 0..) |x, n| {
        if (x == '/' and n != 0) {
            _ = c.mkdir(tool.z(a, file[0..n]), 0o777);
        }
    }
    const fd = tool.open(a, file, .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true }) orelse
        return t.unsupported("{s}, which cannot be written", .{file});
    defer _ = c.close(fd);
    try tool.put(fd, made.items);
}
