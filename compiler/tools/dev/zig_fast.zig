//! The Zig that `dev fast` uses: 0.17.1 without LLVM, with its Mach-O linker fixed so that x86_64 Mac programs from its
//! own code generator start. The patch, in compiler/tools/zig-fast, does three things:
//!   - gives __TEXT_ZIG, __CONST_ZIG, __DATA_ZIG, __BSS_ZIG ascending addresses and file offsets (dyld refuses others)
//!   - aligns a global by its type; it got the alignment of a function, 16
//!   - saves rdi before it passes a thread-local's descriptor there; an argument in rdi was lost (tls.zig)
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const slot = @import("slot.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev zig-fast                  build the Zig that `dev fast` needs, once per Mac and patch, 4 to 9 minutes
    \\
;

const version = "0.17.1";
const digest = "1e89bf06610b769a8c77676c6c8d54b093a0db60f4891f2f91014829012f0e24";

/// Where it stands. Each patch has its own directory, so checkouts with different patches work side by side.
pub fn place(d: *Dev) !S {
    const sum = try sha256(d, try patchFile(d));
    return d.path(&.{ d.home, ".local", "zig-fast", sum[0..16], "zig" });
}

fn patchFile(d: *Dev) !S {
    return d.path(&.{ d.compiler, "tools", "zig-fast", "zig-" ++ version ++ ".patch" });
}

fn sha256(d: *Dev, file: S) !S {
    var sum: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(try d.read(file), &sum, .{});
    return d.fmt("{x}", .{&sum});
}

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 0) return error.Usage;
    if (builtin.os.tag != .macos) {
        try d.note("zig-fast: only on a Mac\n", .{});
        return .usage;
    }
    const zig = try slot.real(d);
    const found = try d.text(.{ .argv = &.{ zig, "version" } });
    if (!r.eql(found, version)) {
        try d.note("zig-fast: needs zig {s}; {s} is {s}\n", .{ version, zig, found });
        return .usage;
    }
    const to = try place(d);
    const work = try d.scratch();
    defer d.discard(work);
    const archive = try d.path(&.{ work, "src.tar.xz" });
    try d.run(.{ .argv = &.{
        "curl",
        "-fsS",
        "-A",
        "blaze",
        "https://ziglang.org/download/" ++ version ++ "/zig-" ++ version ++ ".tar.xz",
        "-o",
        archive,
    } });
    const got = try sha256(d, archive);
    if (!r.eql(got, digest)) {
        try d.note("zig-fast: the download has the digest {s}, not {s}\n", .{ got, digest });
        return .fail;
    }
    const src = try d.makeDir(try d.path(&.{ work, "src" }));
    try d.run(.{ .argv = &.{ "tar", "xf", archive, "-C", src, "--strip-components", "1" } });
    try d.run(.{ .argv = &.{ "patch", "-s", "-d", src, "-p1", "-i", try patchFile(d) } });
    slot.niceTo(5);
    try d.run(.{
        .argv = &.{
            zig,                           "build",                        "-Doptimize=fast",
            "-Dno-lib",                    "-Dversion-string=" ++ version, "--prefix",
            try d.path(&.{ work, "out" }),
        },
        .cwd = src,
    });
    const new = try d.path(&.{ work, "out", "bin", "zig" });
    const lib = try d.path(&.{ std.fs.path.dirname(try d.real(zig)) orelse return error.NoZigLib, "lib" });
    const tls = try d.path(&.{ work, "tls" });
    try d.run(.{
        .argv = &.{
            new,
            "build-exe",
            "-fno-llvm",
            "-target",
            "x86_64-macos",
            "-lc",
            try d.path(&.{ d.compiler, "tools", "zig-fast", "tls.zig" }),
            try d.fmt("-femit-bin={s}", .{tls}),
        },
        .cwd = work,
        .env = &.{.{ "ZIG_LIB_DIR", lib }},
    });
    d.run(.{ .argv = &.{tls} }) catch |err| {
        if (err == error.StepFailed) {
            try d.note("zig-fast: the new compiler loses an argument when a thread-local is written (tls.zig)\n", .{});
        }
        return err;
    };
    const dir = try d.makeDir(std.fs.path.dirname(to).?);
    const part = try d.path(&.{ dir, try d.fmt("zig.{d}", .{std.c.getpid()}) });
    try std.Io.Dir.cwd().copyFile(new, .cwd(), part, d.io, .{});
    try std.Io.Dir.cwd().rename(part, .cwd(), to, d.io);
    try d.say("zig-fast: {s}\n", .{to});
    return .ok;
}
