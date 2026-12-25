//! `zig build ladder -- <crates dir>... --rung=<rung>`: the front end's score, without
//! the rest of the compiler, so an optimised build takes seconds.
const std = @import("std");

const parts = @import("ladder/parts.zig");
const os = @import("fast/os_fast.zig");
const mem = std.mem;

/// Everyone waits for the score of all crates, so any other run gives it the cores. `compiler/tools/bin/zig` does it
/// for builds.
fn yield(args: []const [:0]const u8) void {
    if (@import("builtin").os.tag == .windows) return;
    var score = false;
    var all = false;
    for (args) |arg| {
        // The worker of a score has the priority of the score.
        if (mem.startsWith(u8, arg, "--part=")) return;
        if (mem.eql(u8, arg, "--score")) score = true;
        if (mem.eql(u8, arg, "--all")) all = true;
    }
    if (score and all) return;
    // Being refused costs only time.
    if (os.getpriority(0, 0) < 10) _ = os.setpriority(0, 0, 10);
}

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
    yield(args[1..]);
    var buffer: [4096]u8 = undefined;
    var out = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const code = try @import("ladder/mod.zig").command(a, init.io, args[1..], &out.interface);
    try out.interface.flush();
    // A score below the top is a result, not a failure. A loss is one, and so is a program that does not run as
    // rustc's, or another answer than rustc gives. --ready answers with it, --stored when files changed a program, and --edits
    // when a check after an edit says another thing.
    if (code == @import("ladder/names.zig").nothing_checked) std.process.exit(code);
    for (args[1..]) |arg| {
        for ([_][]const u8{
            "--same",   "--compare",       "--compare-part", "--edits",    "--oracle",
            "--probes", "--probes-stored", "--ready",        "--rung=run", "--rung=tests",
        }) |strict| {
            if (mem.eql(u8, arg, strict) or
                mem.startsWith(u8, arg, "--stored=") or
                mem.startsWith(u8, arg, "--verify-store="))
            {
                std.process.exit(code);
            }
        }
    }
}
