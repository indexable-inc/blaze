//! Fails when a part of the front end imports a part above it. Usage: layers SRC/rust [--write]
//! `layers.txt` lists the imports that still do; a line whose import is gone must go too, so it only shrinks.
//! Tests may look up: they are counted, not refused.
const std = @import("std");
const S = []const u8;

/// Lowest first. A part may import itself and any part before it.
const order = [_]S{ "base", "syntax", "package", "names", "types", "layout", "items", "body", "flow", "code", "mono", "host", "session", "root", "ext", "tests" };
/// Files beside the parts.
const single = std.StaticStringMap(S).initComptime(.{
    .{ "edition.zig", "base" },    .{ "effect.zig", "base" },   .{ "ids.zig", "base" },       .{ "intern.zig", "base" },
    .{ "map.zig", "base" },        .{ "scratch.zig", "base" },  .{ "symbols.zig", "syntax" }, .{ "session.zig", "session" },
    .{ "compile.zig", "session" }, .{ "probe.zig", "session" }, .{ "mod.zig", "root" },
});

fn part(path: S) ?S {
    if (std.mem.indexOfScalar(u8, path, '/')) |i| return path[0..i];
    return single.get(path);
}
fn rank(name: S) ?usize {
    for (order, 0..) |o, i| if (std.mem.eql(u8, o, name)) return i;
    return null;
}
fn less(_: void, a: S, b: S) bool {
    return std.mem.lessThan(u8, a, b);
}

pub fn main(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    if (args.len < 2) return error.Usage;
    const write = args.len > 2 and std.mem.eql(u8, args[2], "--write");
    var dir = try std.Io.Dir.cwd().openDir(io, args[1], .{ .iterate = true });
    defer dir.close(io);

    var found: std.StringArrayHashMapUnmanaged(void) = .empty;
    var pairs: std.StringArrayHashMapUnmanaged(usize) = .empty;
    var tests: usize = 0;
    var bad = false;
    var walk = try dir.walk(a);
    while (try walk.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.path, ".zig")) continue;
        const path = try a.dupe(u8, entry.path);
        std.mem.replaceScalar(u8, path, '\\', '/');
        const from = part(path) orelse {
            std.debug.print("layers: {s} belongs to no part: add it to layers.zig\n", .{path});
            bad = true;
            continue;
        };
        const low = rank(from) orelse {
            std.debug.print("layers: {s} is a part without a place in the order: add it to layers.zig\n", .{from});
            return 1;
        };
        const text = try dir.readFileAlloc(io, entry.path, a, .limited(16 << 20));
        var in_test = false;
        var lines = std.mem.splitScalar(u8, text, '\n');
        while (lines.next()) |line| {
            if (std.mem.startsWith(u8, line, "test ")) in_test = !std.mem.endsWith(u8, std.mem.trimEnd(u8, line, "\r"), "}");
            defer if (std.mem.startsWith(u8, line, "}")) {
                in_test = false;
            };
            const code = std.mem.trimStart(u8, line, " ");
            if (std.mem.startsWith(u8, code, "//") or std.mem.startsWith(u8, code, "\\\\")) continue;
            var rest = line;
            while (std.mem.indexOf(u8, rest, "@import(\"")) |at| {
                rest = rest[at + 9 ..];
                const name = rest[0 .. std.mem.indexOfScalar(u8, rest, '"') orelse break];
                if (!std.mem.endsWith(u8, name, ".zig")) continue;
                const full = try std.fs.path.resolvePosix(a, &.{ "/", std.fs.path.dirnamePosix(path) orelse "", name });
                // Above rust/: shared with the rest of the compiler.
                if (std.mem.count(u8, name, "../") > std.mem.count(u8, path, "/")) continue;
                const to = part(full[1..]) orelse continue;
                if ((rank(to) orelse continue) <= low) continue;
                if (in_test or std.mem.endsWith(u8, path, "_test.zig")) {
                    tests += 1;
                    continue;
                }
                try found.put(a, try std.fmt.allocPrint(a, "{s} -> {s}", .{ path, full[1..] }), {});
                const p = try pairs.getOrPutValue(a, try std.fmt.allocPrint(a, "{s} -> {s}", .{ from, to }), 0);
                p.value_ptr.* += 1;
            }
        }
    }
    if (write) {
        const rows = try a.dupe(S, found.keys());
        std.mem.sort(S, rows, {}, less);
        var out: std.ArrayList(u8) = .empty;
        for (rows) |k| try out.print(a, "{s}\n", .{k});
        try dir.writeFile(io, .{ .sub_path = "layers.txt", .data = out.items });
        for (pairs.keys(), pairs.values()) |k, n| std.debug.print("{d:4} {s}\n", .{ n, k });
        std.debug.print("layers: {d} imports go up, {d} more in tests\n", .{ found.count(), tests });
        return 0;
    }
    var known: std.StringArrayHashMapUnmanaged(void) = .empty;
    var rows = std.mem.tokenizeAny(u8, try dir.readFileAlloc(io, "layers.txt", a, .limited(1 << 20)), "\r\n");
    while (rows.next()) |row| try known.put(a, row, {});
    for (found.keys()) |k| if (!known.contains(k)) {
        std.debug.print("layers: {s} imports a part above its own: move the code down, or pass it in\n", .{k});
        bad = true;
    };
    for (known.keys()) |k| if (!found.contains(k)) {
        std.debug.print("layers: delete this line of src/rust/layers.txt, its import is gone: {s}\n", .{k});
        bad = true;
    };
    return @intFromBool(bad);
}
