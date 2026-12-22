//! `zig build ladder -- <crates dir>... --rung=<rung>`: the front end's score, without
//! the rest of the compiler, so an optimised build takes seconds.
const std = @import("std");

const parts = @import("ladder/parts.zig");

/// A crash in a scoring worker names its crate first.
pub const panic = std.debug.FullPanic(struct {
    fn call(message: []const u8, address: ?usize) noreturn {
        parts.died();
        std.debug.defaultPanic(message, address);
    }
}.call);
pub const debug = struct {
    pub fn handleSegfault(address: ?usize, name: []const u8, context: ?std.debug.CpuContextPtr) noreturn {
        parts.died();
        std.debug.defaultHandleSegfault(address, name, context);
    }
};

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    var buffer: [4096]u8 = undefined;
    var out = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const code = try @import("ladder/mod.zig").command(a, init.io, args[1..], &out.interface);
    try out.interface.flush();
    // A score below the top is a result, not a failure. A loss is one, and so is a program that does not run as rustc's.
    // --ready answers with it.
    for (args[1..]) |arg| for ([_][]const u8{ "--compare", "--ready", "--rung=run" }) |strict| {
        if (std.mem.eql(u8, arg, strict)) std.process.exit(code);
    };
}
