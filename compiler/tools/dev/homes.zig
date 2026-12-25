//! One row per concept, one row per unfinished replacement.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;
const mem = std.mem;

pub const usage =
    \\dev homes [BASE]              check compiler/tools/dev/homes.txt and compiler/tools/dev/switches.txt
    \\  Each concept names a crate. Both paths of each unfinished replacement must exist.
    \\  With a git revision, require that removed rows lost their old path and that
    \\  replacements of existing code whose new path already existed do not grow in number.
    \\
;

const homes = "compiler/tools/dev/homes.txt";
const switches = "compiler/tools/dev/switches.txt";
const Row = struct { line: usize, first: S, second: S, key: S };

fn relative(path: S) bool {
    var parts = mem.splitScalar(u8, path, '/');
    while (parts.next()) |part| if (part.len == 0 or r.eql(part, ".") or r.eql(part, "..")) return false;
    return !r.has(path, "\\") and !r.has(path, ":");
}

fn parse(line: S, number: usize, replacement: bool) ?Row {
    var fields = mem.splitScalar(u8, line, '\t');
    var values: [4]S = undefined;
    const count: usize = if (replacement) 4 else 3;
    for (values[0..count]) |*value| {
        value.* = fields.next() orelse return null;
        if (value.*.len == 0 or !r.eql(value.*, mem.trim(u8, value.*, " \r"))) return null;
    }
    if (fields.next() != null or !relative(values[1]) or (replacement and !relative(values[0]))) return null;
    const key_len = if (replacement) values[0].len + 1 + values[1].len else values[0].len;
    return .{ .line = number, .first = values[0], .second = values[1], .key = line[0..key_len] };
}

fn rows(d: *Dev, file: S, text: S) !?[]const Row {
    var list: std.ArrayList(Row) = .empty;
    var lines = r.lines(text);
    var n: usize = 0;
    var previous: S = "";
    while (lines.next()) |raw| {
        n += 1;
        const line = mem.trimEnd(u8, raw, "\r");
        if (r.starts(line, "#") or mem.trim(u8, line, " \t").len == 0) continue;
        const row = parse(line, n, r.eql(file, switches)) orelse {
            try d.note("{s}:{d}: use the tab-separated fields in the header and paths relative to the root\n", .{
                file,
                n,
            });
            return null;
        };
        if (!mem.lessThan(u8, previous, row.key)) {
            try d.note("{s}:{d}: keep one row per key in sorted order at {s}\n", .{ file, n, row.key });
            return null;
        }
        previous = row.key;
        try list.append(d.a, row);
    }
    return list.items;
}

fn contains(list: []const Row, key: S) bool {
    for (list) |row| if (r.eql(row.key, key)) return true;
    return false;
}

fn compare(d: *Dev, base: S, now: []const Row) !bool {
    const files = try d.text(.{ .cwd = d.root, .argv = &.{ "git", "ls-tree", "-r", "-t", "-z", "--name-only", base } });
    var paths: std.StringHashMapUnmanaged(void) = .empty;
    var it = mem.splitScalar(u8, files, 0);
    while (it.next()) |path| try paths.put(d.a, path, {});
    if (!paths.contains(switches)) {
        try d.say(
            "homes switches: {s} has no " ++
                switches ++
                ": the ledger begins with this change, so no row is compared with the base\n",
            .{base},
        );
        return true;
    }
    const blob = try d.fmt("{s}:" ++ switches, .{base});
    const before = try d.text(.{ .cwd = d.root, .argv = &.{ "git", "cat-file", "blob", blob } });
    const then = try rows(d, switches, before) orelse return false;
    for (then) |row| {
        if (!contains(now, row.key) and try d.exists(try d.path(&.{ d.root, row.first }))) {
            try d.note(switches ++ ": restore {s} until {s} is deleted\n", .{ row.key, row.first });
            return false;
        }
    }
    var older: usize = 0;
    for (now) |row| {
        if (!contains(then, row.key) and !paths.contains(row.first)) {
            try d.note(switches ++ ":{d}: {s} did not exist in {s}\n", .{ row.line, row.first, base });
            return false;
        }
        if (paths.contains(row.second)) older += 1;
    }
    if (older <= then.len) return true;
    try d.note(
        switches ++ ": {d} replacements already had their new path in {s}, over its {d} rows. Finish one first.\n",
        .{ older, base, then.len },
    );
    return false;
}

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len > 1 or (args.len == 1 and (args[0].len == 0 or r.starts(args[0], "-")))) return error.Usage;
    const replacements = try rows(d, switches, try d.read(try d.path(&.{ d.root, switches }))) orelse return .fail;
    for (replacements) |row| {
        for ([_]S{ row.first, row.second }) |path| {
            if (!try d.exists(try d.path(&.{ d.root, path }))) {
                try d.note("homes switches: " ++
                    switches ++
                    ":{d}: missing {s} in {s}\n", .{ row.line, path, row.key });
                return .fail;
            }
        }
    }
    if (args.len == 1 and !try compare(d, args[0], replacements)) return .fail;
    try d.say("homes switches: ok: {d} unfinished replacements, each side in the tree\n", .{replacements.len});
    const concepts = try rows(d, homes, try d.read(try d.path(&.{ d.root, homes }))) orelse return .fail;
    for (concepts) |row| {
        const source = try d.path(&.{ d.root, row.second, "src" });
        if (!try d.exists(source) or (try std.Io.Dir.cwd().statFile(d.io, source, .{})).kind != .directory) {
            try d.note(
                "homes homes: " ++
                    homes ++
                    ":{d}: the concept `{s}` names {s}, which holds no src: name the package's folder from the root\n",
                .{ row.line, row.first, row.second },
            );
            return .fail;
        }
    }
    try d.say("homes homes: ok: {d} concepts, each with one home\n", .{concepts.len});
    return .ok;
}

test "a concept is unique by name and a replacement by both paths" {
    const t = std.testing;
    try t.expectEqualStrings(
        "hash",
        (parse("hash\tpackages/a\ta::hash", 1, false) orelse return error.InvalidConcept).key,
    );
    try t.expectEqualStrings(
        "a\tb",
        (parse("a\tb\tdecision\tremove a", 1, true) orelse return error.InvalidReplacement).key,
    );
    try t.expect(parse("hash\t../a\ta::hash", 1, false) == null);
    try t.expect(parse("a\tb\t\tremove a", 1, true) == null);
}
