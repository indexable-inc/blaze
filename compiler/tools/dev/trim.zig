//! Zig never removes anything from its cache, and a day of edits is 50 GB a checkout.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;
const Io = std.Io;
const testing = std.testing;

pub const usage =
    \\dev trim [DIR [MINUTES]]      remove from DIR/.zig-cache what is older than MINUTES (default: 120)
    \\  A build runs it by itself, once in 15 minutes, with 45 minutes when under 150 GB of the disk are free.
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len > 2) return error.Usage;
    const minutes = if (args.len == 2) std.fmt.parseInt(i64, args[1], 10) catch return error.Usage else 120;
    try trim(d, if (args.len > 0) args[0] else ".", minutes);
    return .ok;
}

/// Before a build: at most once in 15 minutes.
pub fn now_and_then(d: *Dev) !void {
    const cache = Io.Dir.cwd().openDir(d.io, ".zig-cache", .{}) catch |err|
        return if (err == error.FileNotFound) {} else err;
    defer cache.close(d.io);
    if (cache.statFile(d.io, "trimmed", .{})) |stat| {
        if (stat.mtime.untilNow(d.io, .real).toSeconds() < 15 * 60) return;
    } else |err| if (err != error.FileNotFound) return err;
    try trim(d, ".", if (try short(d)) 45 else 120);
}

fn short(d: *Dev) !bool {
    if (builtin.os.tag == .windows) return false;
    const report = try d.text(.{ .argv = &.{ "df", "-Pk", ".zig-cache" } });
    var words = std.mem.tokenizeScalar(u8, r.tail(report, 1), ' ');
    for (0..3) |_| if (words.next() == null) return error.UnknownDf;
    return try std.fmt.parseInt(u64, words.next() orelse return error.UnknownDf, 10) >> 20 < 150;
}

pub fn trim(d: *Dev, dir: S, minutes: i64) !void {
    const cache = Io.Dir.cwd().openDir(d.io, try d.path(&.{ dir, ".zig-cache" }), .{}) catch |err|
        return if (err == error.FileNotFound) {} else err;
    defer cache.close(d.io);
    try cache.writeFile(d.io, .{ .sub_path = "trimmed", .data = "" });
    // A manifest (h/) is written just after the output (o/) that it names, so it goes a minute earlier: none is left
    // that names a removed output.
    const now = Io.Timestamp.now(d.io, .real).nanoseconds;
    try old(d, cache, "h", .{ .nanoseconds = now - (minutes - 1) * std.time.ns_per_min });
    try old(d, cache, "o", .{ .nanoseconds = now - minutes * std.time.ns_per_min });
}

/// Removes what was last changed before `limit`.
fn old(d: *Dev, cache: Io.Dir, name: S, limit: Io.Timestamp) !void {
    var dir = cache.openDir(d.io, name, .{ .iterate = true }) catch |err|
        return if (err == error.FileNotFound) {} else err;
    defer dir.close(d.io);
    var it = dir.iterate();
    while (try it.next(d.io)) |entry| {
        // Another build may remove or replace it meanwhile.
        const stat = dir.statFile(d.io, entry.name, .{ .follow_symlinks = false }) catch |err|
            if (err == error.FileNotFound) continue else return err;
        if (stat.mtime.nanoseconds >= limit.nanoseconds) continue;
        dir.deleteTree(d.io, entry.name) catch |err|
            try d.note("trim: {s}/{s} stays: {t}\n", .{ name, entry.name, err });
    }
}

test "only what is old goes" {
    const io = testing.io;
    var tmp = testing.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    var d: Dev = .{ .a = testing.allocator, .io = io, .env = undefined, .root = "", .compiler = "", .home = "" };
    try tmp.dir.createDirPath(io, "o/old");
    try tmp.dir.writeFile(io, .{ .sub_path = "o/old/f", .data = "x" });
    const limit = (try tmp.dir.statFile(io, "o/old", .{})).mtime.nanoseconds + 1;
    // Until the file system's clock has passed the limit.
    while (true) {
        try tmp.dir.createDirPath(io, "o/new");
        if ((try tmp.dir.statFile(io, "o/new", .{})).mtime.nanoseconds >= limit) break;
        try tmp.dir.deleteDir(io, "o/new");
    }
    try old(&d, tmp.dir, "o", .{ .nanoseconds = limit });
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "o/old", .{}));
    try tmp.dir.access(io, "o/new", .{});
}
