//! Keeps the two lists that a merge makes stale. Usage: lists SRC [--write]
//! - `src/all_tests.zig` imports every file with a named test: Zig collects a file's tests only
//!   once something analysed imports it.
//! - `Gap` in `src/rust/state.zig` names every `Gap*` and `Unsupported*` error that `src/rust` raises.
const std = @import("std");
const Names = std.array_hash_map.String(void);

/// `bench_tests.zig` owns these.
const benches = [_][]const u8{ "accel/", "bench_tests.zig", "codegen/neon_kernels", "all_tests.zig" };

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    if (args.len < 2) return error.MissingSourceDirectory;
    const write = args.len > 2 and std.mem.eql(u8, args[2], "--write");
    var dir = try std.Io.Dir.cwd().openDir(io, args[1], .{ .iterate = true });
    defer dir.close(io);
    var tests: Names = .empty;
    var gaps: Names = .empty;
    var walk = try dir.walk(a);
    while (try walk.next(io)) |file| {
        if (file.kind != .file or !std.mem.endsWith(u8, file.basename, ".zig")) continue;
        const path = try a.dupe(u8, file.path);
        std.mem.replaceScalar(u8, path, '\\', '/');
        const text = try dir.readFileAlloc(io, file.path, a, .unlimited);
        if (std.mem.startsWith(u8, path, "rust/")) try raised(a, &gaps, text);
        const bench = for (benches) |prefix| {
            if (std.mem.startsWith(u8, path, prefix)) break true;
        } else false;
        if (!bench and std.mem.find(u8, text, "\ntest \"") != null) try tests.put(a, try std.fmt.allocPrint(a, "    _ = @import(\"{s}\");\n", .{path}), {});
    }
    const stale = @intFromBool(try list(a, io, dir, write, "all_tests.zig", "comptime {\n", &tests)) + @as(u8, @intFromBool(try list(a, io, dir, write, "rust/state.zig", "Gap = error{\n", &gaps)));
    if (stale != 0 and !write) {
        std.debug.print("lists: run `zig run lists.zig -- src --write` in compiler/\n", .{});
        std.process.exit(1);
    }
}

fn raised(a: std.mem.Allocator, gaps: *Names, text: []const u8) !void {
    var rest = text;
    while (std.mem.find(u8, rest, "error.")) |at| {
        rest = rest[at + "error.".len ..];
        const end = for (rest, 0..) |c, i| {
            if (!std.ascii.isAlphanumeric(c)) break i;
        } else rest.len;
        const name = rest[0..end];
        if (!std.mem.startsWith(u8, name, "Gap") and !std.mem.startsWith(u8, name, "Unsupported")) continue;
        try gaps.put(a, try std.fmt.allocPrint(a, "    {s},\n", .{name}), {});
    }
}

/// The lines between `open` and the next line that starts with `}`, sorted. True when they differ.
fn list(a: std.mem.Allocator, io: std.Io, dir: std.Io.Dir, write: bool, path: []const u8, open: []const u8, want: *Names) !bool {
    const text = try dir.readFileAlloc(io, path, a, .unlimited);
    const from = (std.mem.find(u8, text, open) orelse return error.ListNotFound) + open.len;
    const to = (std.mem.findPos(u8, text, from, "\n}") orelse return error.ListNotFound) + 1;
    std.mem.sortUnstable([]const u8, want.keys(), {}, struct {
        fn less(_: void, x: []const u8, y: []const u8) bool {
            return std.mem.lessThan(u8, x, y);
        }
    }.less);
    try want.reIndex(a);
    const now = text[from..to];
    const lines = try std.mem.concat(a, u8, want.keys());
    if (std.mem.eql(u8, now, lines)) return false;
    if (write) {
        try dir.writeFile(io, .{ .sub_path = path, .data = try std.mem.concat(a, u8, &.{ text[0..from], lines, text[to..] }) });
        return true;
    }
    for (want.keys()) |line| if (std.mem.find(u8, now, line) == null) std.debug.print("lists: src/{s} lacks {s}", .{ path, line[4..] });
    var it = std.mem.splitScalar(u8, now, '\n');
    while (it.next()) |line| if (line.len > 4 and std.mem.find(u8, lines, line) == null) std.debug.print("lists: src/{s} has a stale {s}\n", .{ path, line[4..] });
    return true;
}
