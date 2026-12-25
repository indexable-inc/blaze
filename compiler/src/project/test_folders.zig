//! The folders that a test program has for what is not source: empty when it starts, and gone when it has ended. So a
//! cache works in a test, no test sees what another run left, and none can touch the real ones of whoever runs it.
//!
//! What names a folder on macOS and does not go by a variable stays as it is: `NSTemporaryDirectory` and
//! `_CS_DARWIN_USER_TEMP_DIR`. A test may write in neither.
const std = @import("std");
const builtin = @import("builtin");
const units = @import("../rust/package/units.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const fs = std.fs;

/// Each variable and the folder below the program's private one. `FOLDERS` of library/std/src/sys/world.rs has the same
/// for a test with a world of its own.
const folders = [_][2]S{
    .{ "HOME", "home" },
    .{ "XDG_CACHE_HOME", "cache" },
    .{ "XDG_CONFIG_HOME", "config" },
    .{ "XDG_DATA_HOME", "data" },
    .{ "XDG_STATE_HOME", "state" },
};
/// What `NSHomeDirectory`, `~` and the folders below it go by. They ignore HOME.
const foundation = "CFFIXED_USER_HOME";

/// Windows' own names stay: a container needs LOCALAPPDATA, and gives a program its own.
pub fn prepare(a: A, io: Io, env: *std.process.Environ.Map, temp: S) !void {
    const temps = @import("confined.zig").temps;
    // Windows has two names for the one folder.
    const own = try make(a, io, temp, "tmp");
    for (temps) |name| try env.put(name, own);
    for (folders) |f| try env.put(f[0], try make(a, io, temp, f[1]));
    if (builtin.os.tag == .macos) try env.put(foundation, env.get("HOME").?);
}

fn make(a: A, io: Io, temp: S, name: S) !S {
    const dir = try fs.path.join(a, &.{ temp, name });
    try Io.Dir.cwd().createDir(io, dir, private);
    return dir;
}

const private: Io.File.Permissions = if (builtin.os.tag == .windows) .default_dir else .fromMode(0o700);

/// CARGO_TARGET_TMPDIR of one test program. It lies in the package, where an earlier test may have put a link in the
/// place of `target`. This process is not confined, so what it empties it reaches from the package's own folder without
/// following a link: otherwise a test chooses what is deleted.
pub const Target = struct {
    parent: Io.Dir,
    name: S,
    path: S,

    pub fn open(a: A, io: Io, package: S, name: S) !Target {
        // A manifest gives the name.
        if (name.len == 0 or name[0] == '.' or std.mem.findAny(u8, name, "/\\:\x00") != null) {
            return error.InvalidTestName;
        }
        const real = try Io.Dir.cwd().realPathFileAlloc(io, package, a);
        var at = try Io.Dir.cwd().openDir(io, real, .{});
        errdefer at.close(io);
        for (units.target_temp_in) |part| {
            at.createDir(io, part, .default_dir) catch |err| if (err != error.PathAlreadyExists) return err;
            const next = try at.openDir(io, part, .{ .follow_symlinks = false });
            at.close(io);
            at = next;
        }
        try at.deleteTree(io, name);
        try at.createDir(io, name, private);
        return .{
            .parent = at,
            .name = name,
            .path = try fs.path.join(a, &(.{real} ++ units.target_temp_in ++ .{name})),
        };
    }

    pub fn close(t: *Target, io: Io) void {
        t.parent.deleteTree(io, t.name) catch |err| std.debug.print("not removed: {s}: {t}\n", .{ t.path, err });
        t.parent.close(io);
    }
};

test "a test program has one empty folder for each purpose, whatever the variables are called" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var env: std.process.Environ.Map = .init(a);
    try prepare(a, t.io, &env, root);
    for (@import("confined.zig").temps) |name| {
        try t.expectEqualStrings(try fs.path.join(a, &.{ root, "tmp" }), env.get(name).?);
    }
    for (folders) |f| try t.expectEqualStrings(try fs.path.join(a, &.{ root, f[1] }), env.get(f[0]).?);
    var made: usize = 0;
    var it = tmp.dir.iterate();
    while (try it.next(t.io)) |_| made += 1;
    try t.expectEqual(folders.len + 1, made);
}

test "the folder of a test's CARGO_TARGET_TMPDIR is emptied, and nothing that a link leads to" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "p/target/blaze/tmp/cli");
    try tmp.dir.createDirPath(t.io, "others/blaze/tmp/cli");
    try tmp.dir.createDirPath(t.io, "others/cli");
    for ([_]S{ "p/target/blaze/tmp/cli/left", "others/blaze/tmp/cli/kept", "others/cli/kept" }) |file| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = "" });
    }
    const package = try tmp.dir.realPathFileAlloc(t.io, "p", a);
    var made: Target = try .open(a, t.io, package, "cli");
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "p/target/blaze/tmp/cli/left", .{}));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "p/target/blaze/tmp/cli/new", .data = "" });
    // The program puts a link there while it runs.
    try tmp.dir.rename("p/target/blaze/tmp", tmp.dir, "p/moved", t.io);
    try tmp.dir.symLink(t.io, "../../../others", "p/target/blaze/tmp", .{});
    made.close(t.io);
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "p/moved/cli", .{}));
    // The next run finds the link.
    try t.expect(std.meta.isError(Target.open(a, t.io, package, "cli")));
    try tmp.dir.deleteTree(t.io, "p/target");
    try tmp.dir.symLink(t.io, "../others", "p/target", .{});
    try t.expect(std.meta.isError(Target.open(a, t.io, package, "cli")));
    for ([_]S{ "others/blaze/tmp/cli/kept", "others/cli/kept" }) |file| try tmp.dir.access(t.io, file, .{});
    // The folder itself is a link: the link goes, and not what it leads to.
    try tmp.dir.deleteFile(t.io, "p/target");
    try tmp.dir.createDirPath(t.io, "p/target/blaze/tmp");
    try tmp.dir.symLink(t.io, "../../../../others", "p/target/blaze/tmp/cli", .{});
    made = try .open(a, t.io, package, "cli");
    made.close(t.io);
    try tmp.dir.access(t.io, "others/cli/kept", .{});
    for ([_]S{ "", "..", "../cli", "a/b" }) |name| {
        try t.expectError(error.InvalidTestName, Target.open(a, t.io, package, name));
    }
}
