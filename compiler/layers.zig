//! Fails when a part of the front end imports a part above it. Usage: layers SRC/rust
const std = @import("std");
const S = []const u8;

/// Lowest first. A part may import itself and any part before it.
const order = [_]S{ "base", "syntax", "package", "names", "types", "layout", "items", "body", "flow", "code", "mono", "host", "session", "root", "tests" };
/// Files beside the parts.
const single = std.StaticStringMap(S).initComptime(.{
    .{ "edition.zig", "base" },    .{ "effect.zig", "base" },   .{ "ids.zig", "base" },       .{ "intern.zig", "base" },
    .{ "map.zig", "base" },        .{ "scratch.zig", "base" },  .{ "symbols.zig", "syntax" }, .{ "session.zig", "session" },
    .{ "compile.zig", "session" }, .{ "probe.zig", "session" }, .{ "mod.zig", "root" },       .{ "state.zig", "base" },
    .{ "check.zig", "session" },   .{ "paths.zig", "base" },
});

fn part(path: S) ?S {
    if (std.mem.indexOfScalar(u8, path, '/')) |i| return path[0..i];
    return single.get(path);
}
fn rank(name: S) ?usize {
    for (order, 0..) |o, i| if (std.mem.eql(u8, o, name)) return i;
    return null;
}

pub fn main(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    if (args.len != 2) return error.Usage;
    var dir = try std.Io.Dir.cwd().openDir(io, args[1], .{ .iterate = true });
    defer dir.close(io);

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
            bad = true;
            continue;
        };
        const text = try dir.readFileAlloc(io, entry.path, a, .limited(16 << 20));
        var lines = std.mem.splitScalar(u8, text, '\n');
        while (lines.next()) |line| {
            const code = std.mem.trimStart(u8, line, " ");
            if (std.mem.startsWith(u8, code, "//") or std.mem.startsWith(u8, code, "\\\\")) continue;
            var rest = line;
            while (std.mem.indexOf(u8, rest, "@import(\"")) |at| {
                rest = rest[at + 9 ..];
                const name = rest[0 .. std.mem.indexOfScalar(u8, rest, '"') orelse break];
                if (!std.mem.endsWith(u8, name, ".zig")) continue;
                // Above rust/: shared with the rest of the compiler.
                if (std.mem.count(u8, name, "../") > std.mem.count(u8, path, "/")) continue;
                const full = try std.fs.path.resolvePosix(a, &.{ "/", std.fs.path.dirnamePosix(path) orelse "", name });
                const to = part(full[1..]) orelse continue;
                if ((rank(to) orelse continue) <= low) continue;
                std.debug.print("layers: {s} imports {s}, a part above its own: move the code down, pass it in, or move the test to tests/\n", .{ path, full[1..] });
                bad = true;
            }
        }
    }
    return @intFromBool(bad);
}
