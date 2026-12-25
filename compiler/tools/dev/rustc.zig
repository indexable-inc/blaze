//! The rustc that answers what Rust says, by path: `rustc` itself is rustup's, which loads a toolchain that it lacks
//! from the network.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev rustc ARGS                the rustc of the toolchain that compiler/src/rust/rustc.zig pins
    \\dev rustc --toolchain         its folder
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len == 1 and r.eql(args[0], "--toolchain")) {
        try d.say("{s}\n", .{try toolchain(d)});
        return .ok;
    }
    return d.become(try std.mem.concat(d.a, S, &.{ &.{try program(d)}, args }));
}

const exe = if (builtin.os.tag == .windows) "rustc.exe" else "rustc";

pub fn program(d: *Dev) !S {
    return d.path(&.{ try toolchain(d), "bin", exe });
}

pub fn toolchain(d: *Dev) !S {
    const oracle = try d.path(&.{ d.compiler, "src", "rust", "rustc.zig" });
    const name = r.between(try d.read(oracle), "\nconst nightly = \"", "\";") orelse {
        try d.note("rustc: no toolchain is named in {s}\n", .{oracle});
        return error.Refused;
    };
    const home = d.env.get("RUSTUP_HOME") orelse try d.path(&.{ d.home, ".rustup" });
    const all = try d.path(&.{ home, "toolchains" });
    missing: {
        var dir = std.Io.Dir.cwd().openDir(d.io, all, .{ .iterate = true }) catch |err|
            if (err == error.FileNotFound) break :missing else return err;
        defer dir.close(d.io);
        var it = dir.iterate();
        while (try it.next(d.io)) |entry| {
            const rest = std.mem.cutPrefix(u8, entry.name, name) orelse continue;
            if (!r.starts(rest, "-")) continue;
            const found = try d.path(&.{ all, entry.name });
            if (try d.exists(try d.path(&.{ found, "bin", exe }))) return found;
        }
    }
    try d.note("rustc: {s} is not in {s}; a person installs it: rustup toolchain install {s}\n", .{ name, all, name });
    return error.Refused;
}
