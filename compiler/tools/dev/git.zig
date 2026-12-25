//! Git, for the commands that change a branch.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;

fn argv(d: *Dev, args: []const S) ![]const S {
    return std.mem.concat(d.a, S, &.{ &.{"git"}, args });
}

pub fn text(d: *Dev, args: []const S) !S {
    return d.text(.{ .argv = try argv(d, args) });
}

pub fn run(d: *Dev, args: []const S) !void {
    return d.run(.{ .argv = try argv(d, args) });
}

/// A question that git answers with exit 0 for yes and 1 for no.
pub fn is(d: *Dev, args: []const S) !bool {
    return try d.runFor(.{ .argv = try argv(d, args) }, &.{ 0, 1 }) == 0;
}

/// Goes to the top of the checkout. `dev` changes only its own: one found on PATH may stand in another.
pub fn enter(d: *Dev) !void {
    const top = try d.real(try text(d, &.{ "rev-parse", "--show-toplevel" }));
    if (!r.eql(top, d.root)) {
        try d.note("dev: this program belongs to {s}, and you are in {s}; run {s}/compiler/tools/bin/dev\n", .{
            d.root,
            top,
            top,
        });
        return error.Refused;
    }
    try std.process.setCurrentPath(d.io, d.root);
}
