//! Zig compiles only what a program or a suite reaches, so a file that nothing imports is never looked at.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev reach [ROOT.zig...]       the files of compiler/src that none of these roots imports (default: every program and
    \\                              suite). `dev reach main.zig ladder_main.zig`: those that only the suites import
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    const src = try d.path(&.{ d.compiler, "src" });
    var dir = try std.Io.Dir.cwd().openDir(d.io, src, .{ .iterate = true });
    defer dir.close(d.io);
    var files: std.ArrayList(S) = .empty;
    var walk = try dir.walk(d.a);
    while (try walk.next(d.io)) |entry| if (entry.kind == .file and std.mem.endsWith(u8, entry.path, ".zig")) try files.append(d.a, try d.a.dupe(u8, entry.path));
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var todo: std.ArrayList(S) = .empty;
    try todo.appendSlice(d.a, if (args.len > 0) args else &.{ "main.zig", "ladder_main.zig", "all_tests.zig", "bench_tests.zig", "dev_lexer.zig" });
    while (todo.pop()) |file| {
        if ((try seen.getOrPut(d.a, file)).found_existing) continue;
        const text = dir.readFileAlloc(d.io, file, d.a, .unlimited) catch |err| {
            try d.note("reach: {s}: {t}\n", .{ file, err });
            return .fail;
        };
        var rest: S = text;
        while (std.mem.find(u8, rest, "@import(\"")) |at| {
            rest = rest[at + "@import(\"".len ..];
            const name = rest[0 .. std.mem.findScalar(u8, rest, '"') orelse break];
            if (!std.mem.endsWith(u8, name, ".zig")) continue;
            const path = try std.fs.path.resolve(d.a, &.{ std.fs.path.dirname(file) orelse ".", name });
            dir.access(d.io, path, .{}) catch |err| {
                try d.note("reach: {s} imports {s}: {t}\n", .{ file, name, err });
                return .fail;
            };
            try todo.append(d.a, path);
        }
    }
    for (r.sorted(files.items)) |file| if (!seen.contains(file)) try d.say("{s}\n", .{file});
    return .ok;
}
