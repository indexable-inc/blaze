const std = @import("std");
const Symbols = @import("../../symbols.zig").Symbols;
const print = @import("../../syntax/printer.zig").print;
const roundTrip = @import("../../syntax/printer.zig").roundTrip;
const testing = std.testing;

fn before(_: void, lhs: []const u8, rhs: []const u8) bool {
    return std.mem.lessThan(u8, lhs, rhs);
}

// BLAZE_SYNTAX_CORPUS points at the directory of unpacked packages.
test "rust.syntax print corpus library roots" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const path = testing.environ.getPosix("BLAZE_SYNTAX_CORPUS") orelse return error.SkipZigTest;
    const io = testing.io;
    const root = try std.Io.Dir.cwd().openDir(io, path, .{ .iterate = true });
    defer root.close(io);
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    var names: std.ArrayList([]const u8) = .empty;
    var it = root.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind == .directory) try names.append(a, try a.dupe(u8, entry.name));
    }
    std.mem.sort([]const u8, names.items, {}, before);
    var count: usize = 0;
    for (names.items) |name| {
        var file = std.heap.ArenaAllocator.init(testing.allocator);
        defer file.deinit();
        const tmp = file.allocator();
        const dir = try root.openDir(io, name, .{});
        defer dir.close(io);
        const bytes = dir.readFileAlloc(io, "src/lib.rs", tmp, .limited(16 << 20)) catch |err| switch (err) {
            error.FileNotFound => continue,
            else => return err,
        };
        errdefer std.debug.print("{s}/src/lib.rs\n", .{name});
        const manifest = try dir.readFileAlloc(io, "Cargo.toml", tmp, .limited(4 << 20));
        const package = (try @import("../../package/manifest.zig").parse(tmp, manifest)).package;
        try roundTrip(tmp, symbols, bytes, if (package.edition.len == 0) .rust2015 else .fromString(package.edition));
        count += 1;
        if (count == 32) return;
    }
    return error.InsufficientSample;
}
