//! Converts Zig source to Blaze source. See README.md.
const std = @import("std");
const program = @import("program.zig");

const usage =
    \\to_blaze count PATH [--top=N]          constructs used, most used first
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
    var words: std.ArrayList([]const u8) = .empty;
    for (args[1..]) |arg| {
        if (std.mem.startsWith(u8, arg, "--top=")) {
            top = try std.fmt.parseInt(usize, arg[6..], 10);
        } else if (std.mem.startsWith(u8, arg, "--lib=")) {
            lib = arg[6..];
        } else try words.append(a, arg);
    }
    if (words.items.len != 2) {
        try out.writeAll(usage);
        try out.flush();
        return 2;
    }
    var p = try program.Program.open(a, init.io, words.items[1], lib);
    if (std.mem.eql(u8, words.items[0], "count")) try @import("census.zig").run(a, &p, out, top);
    try out.flush();
    return 0;
}
