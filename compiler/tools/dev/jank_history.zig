//! Files that change together, even when they share no tokens.
const std = @import("std");
const r = @import("run.zig");
const S = []const u8;
const mem = std.mem;
const testing = std.testing;

const Pair = struct {
    left: S,
    right: S,
    both: usize,
    either: usize,

    fn before(_: void, x: Pair, y: Pair) bool {
        // Compare exact fractions. Each count is bounded by the 250 commits.
        const p = x.both * y.either;
        const q = y.both * x.either;
        if (p != q) return p > q;
        if (x.both != y.both) return x.both > y.both;
        if (!mem.eql(u8, x.left, y.left)) return mem.lessThan(u8, x.left, y.left);
        return mem.lessThan(u8, x.right, y.right);
    }
};

fn rank(a: mem.Allocator, files: []const S, log: S) ![]Pair {
    var ids: std.StringHashMapUnmanaged(usize) = .empty;
    for (files, 0..) |path, i| {
        const name = if (std.fs.path.sep == '\\') try mem.replaceOwned(u8, a, path, "\\", "/") else path;
        try ids.put(a, if (mem.startsWith(u8, name, "./")) name[2..] else name, i);
    }
    const hits = try a.alloc(usize, files.len);
    @memset(hits, 0);
    var counts: std.AutoHashMapUnmanaged([2]usize, usize) = .empty;
    // --format=%x00 -z marks a boundary with two NULs. Git puts one LF
    // before the first name. Other newlines belong to filenames.
    var commits = mem.splitSequence(u8, log, "\x00\x00");
    while (commits.next()) |record| {
        const body = mem.trim(u8, record, "\x00");
        if (body.len == 0) continue;
        if (body[0] != '\n') return error.InvalidGitNames;
        var changed: [20]usize = undefined;
        if (mem.countScalar(u8, body, 0) >= changed.len) continue;
        var paths = mem.splitScalar(u8, body[1..], 0);
        var n: usize = 0;
        while (paths.next()) |path| {
            const i = ids.get(path) orelse continue;
            hits[i] += 1;
            for (changed[0..n]) |j| {
                const key: [2]usize = if (mem.lessThan(u8, files[i], files[j])) .{ i, j } else .{ j, i };
                const entry = try counts.getOrPut(a, key);
                if (!entry.found_existing) entry.value_ptr.* = 0;
                entry.value_ptr.* += 1;
            }
            changed[n] = i;
            n += 1;
        }
    }
    var pairs: std.ArrayList(Pair) = .empty;
    var it = counts.iterator();
    while (it.next()) |entry| {
        const i, const j = entry.key_ptr.*;
        const both = entry.value_ptr.*;
        const either = hits[i] + hits[j] - both;
        if (both >= 4 and 2 * both >= either)
            try pairs.append(a, .{ .left = files[i], .right = files[j], .both = both, .either = either });
    }
    mem.sort(Pair, pairs.items, {}, Pair.before);
    return pairs.items;
}

pub fn report(d: *r.Dev, files: []const S, limit: usize) !void {
    const log = try @import("git.zig").text(
        d,
        &.{
            "-C",  d.root,          "log",         "--no-renames", "--no-merges", "-n",
            "250", "--format=%x00", "--name-only", "-z",           "HEAD",        "--",
        },
    );
    const pairs = try rank(d.a, files, log);
    try d.say("history {d} pairs in last 250 non-merge commits (ignore edits over 20 files)\n", .{pairs.len});
    for (pairs[0..@min(pairs.len, limit)]) |p|
        try d.say("together {d}/{d} commits {s} {s}\n", .{ p.both, p.either, p.left, p.right });
}

test "jank history excludes broad changes before filtering and ranks by overlap then support and path" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const header = "\x00\x00\n";
    const a = arena.allocator();
    var log: std.ArrayList(u8) = .empty;
    for (0..4) |_| try log.appendSlice(a, header ++ "c\x00a\x00b\x00");
    for (0..4) |_| try log.appendSlice(a, header ++ "b\x00a\x00");
    for (0..3) |_| try log.appendSlice(a, header ++ "d\x00e\x00");
    try log.appendSlice(a, header ++ "a\x00");
    for (0..20) |_| try log.appendSlice(a, "other\x00");
    for (0..5) |_| try log.appendSlice(a, header ++ "f\nname\x00g\x00");
    const pairs = try rank(a, &.{ "b", "c", "a", "d", "e", "g", "f\nname" }, log.items);
    try testing.expectEqual(4, pairs.len);
    try testing.expectEqualStrings("a", pairs[0].left);
    try testing.expectEqual(8, pairs[0].both);
    try testing.expectEqualStrings("f\nname", pairs[1].left);
    try testing.expectEqualStrings("a", pairs[2].left);
    try testing.expectEqualStrings("b", pairs[3].left);
    try testing.expectEqual(8, pairs[3].either);
}
