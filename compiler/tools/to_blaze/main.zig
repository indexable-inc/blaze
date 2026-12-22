//! Converts Zig source to Blaze source.
const std = @import("std");
const program = @import("program.zig");
const Converter = @import("convert.zig");

const usage =
    \\to_blaze count PATH [--top=N]              constructs used, most used first
    \\to_blaze convert PATH [--out=DIR] [--released] [--top=N] [--places]
    \\    writes DIR/src/*.rs, then the gaps by construct and the share converted
    \\Both need --lib=DIR, the Zig library directory; `zig build to-blaze` passes it.
    \\
;

pub fn main(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    var buffer: [8192]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const out = &file.interface;
    var top: usize = 40;
    var lib: []const u8 = "";
    var dir: []const u8 = "";
    var released = false;
    var places = false;
    var words: std.ArrayList([]const u8) = .empty;
    for (args[1..]) |arg| {
        if (std.mem.startsWith(u8, arg, "--top=")) {
            top = try std.fmt.parseInt(usize, arg[6..], 10);
        } else if (std.mem.startsWith(u8, arg, "--lib=")) {
            lib = arg[6..];
        } else if (std.mem.startsWith(u8, arg, "--out=")) {
            dir = arg[6..];
        } else if (std.mem.eql(u8, arg, "--released")) {
            released = true;
        } else if (std.mem.eql(u8, arg, "--places")) {
            places = true;
        } else try words.append(a, arg);
    }
    if (words.items.len != 2) {
        try out.writeAll(usage);
        try out.flush();
        return 2;
    }
    var p = try program.Program.open(a, init.io, words.items[1], lib);
    if (std.mem.eql(u8, words.items[0], "count")) {
        try @import("census.zig").run(a, &p, out, top);
    } else if (std.mem.eql(u8, words.items[0], "convert")) {
        try convert(a, &p, out, dir, .{ .released = released }, top, places);
    } else {
        try out.writeAll(usage);
        try out.flush();
        return 2;
    }
    try out.flush();
    return 0;
}

fn convert(a: std.mem.Allocator, p: *program.Program, out: *std.Io.Writer, dir: []const u8, options: Converter.Options, top: usize, places: bool) !void {
    var types: @import("types.zig").Types = .{ .a = a, .program = p };
    var c: Converter.Converter = .{ .a = a, .types = &types, .options = options };
    for (p.files.items) |file| try c.nameFile(try types.root(file));
    // What `anytype` parameters are given shows only at the calls, and those may sit in
    // functions that take `anytype` themselves: each pass before the last carries them one call deeper.
    for ([_]bool{ false, false, false, false, false, true }) |final| {
        c.restart(final);
        for (p.files.items) |file| {
            const text = try c.convertFile(file);
            if (!final or dir.len == 0) continue;
            const stem = try c.modulePath(file);
            try write(a, p.io, try std.fmt.allocPrint(a, "{s}/src/{s}.rs", .{ dir, stem }), text);
        }
    }
    if (dir.len != 0) try write(a, p.io, try std.fmt.allocPrint(a, "{s}/src/errors.rs", .{dir}), try c.errorsFile());
    if (dir.len != 0 and c.support.count() != 0) try write(a, p.io, try std.fmt.allocPrint(a, "{s}/src/zig.rs", .{dir}), try c.supportFile());
    try c.report(out, p, top);
    if (places) try out.writeAll(c.places.items);
}

fn write(a: std.mem.Allocator, io: std.Io, path: []const u8, text: []const u8) !void {
    _ = a;
    const cwd = std.Io.Dir.cwd();
    try cwd.createDirPath(io, std.fs.path.dirname(path).?);
    try cwd.writeFile(io, .{ .sub_path = path, .data = text });
}
