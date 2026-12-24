//! Publish complete files in one directory operation. Immutable objects link
//! once, selectors replace. A caller seeing PathAlreadyExists must validate
//! the winner according to its format before accepting it.
const std = @import("std");
const Io = std.Io;
const os = @import("builtin").os.tag;
const windows = os == .windows;
/// `file`: a power cut cannot leave the name with missing bytes. Use it when
/// nothing checks the content on reading. It may still lose the whole write.
const Sync = enum { none, file };
const Options = struct {
    mode: enum { replace, immutable } = .replace,
    kind: union(enum) { data, private, executable, preserve: Io.File.Permissions } = .data,
    sync: Sync = .none,
    make_path: bool = false,
};

pub fn write(io: Io, dir: Io.Dir, path: []const u8, parts: []const []const u8, options: Options) !void {
    var tmp = try stage(io, dir, path, parts, options);
    defer tmp.deinit(io);
    switch (options.mode) {
        .immutable => {
            if (options.sync != .none) try order(io, tmp.file);
            try tmp.link(io);
        },
        .replace => try replace(io, &tmp, options.sync != .none),
    }
}

/// The first half of `write`: all bytes under a name of their own. A process that ends here leaves only that file.
/// `path` outlives the result.
pub fn stage(io: Io, dir: Io.Dir, path: []const u8, parts: []const []const u8, options: Options) !Io.File.Atomic {
    var tmp = try dir.createFileAtomic(io, path, .{
        .replace = options.mode == .replace,
        .permissions = switch (options.kind) {
            .private => if (windows) .default_file else .fromMode(0o600),
            .preserve => |permissions| permissions,
            .executable, .data => .default_file,
        },
        .make_path = options.make_path,
    });
    errdefer tmp.deinit(io);
    for (parts) |part| try tmp.file.writeStreamingAll(io, part);
    if (!windows and options.kind == .executable) try tmp.file.setPermissions(io, .fromMode(0o755));
    return tmp;
}

pub fn replace(io: Io, tmp: *Io.File.Atomic, sync: bool) !void {
    if (sync) try order(io, tmp.file);
    try tmp.replace(io);
}

/// Everything written to `file` reaches the disk before anything written
/// later. On Darwin `fsync` does not promise that: the drive may reorder.
pub fn order(io: Io, file: Io.File) !void {
    if (os == .macos) {
        while (true) switch (std.posix.errno(std.c.fcntl(file.handle, std.c.F.BARRIERFSYNC, @as(c_int, 0)))) {
            .SUCCESS => return,
            .INTR => continue,
            .OPNOTSUPP, .INVAL, .NOTTY => break, // The filesystem has no barrier.
            .NOSPC => return error.NoSpaceLeft,
            .IO => return error.InputOutput,
            else => |err| return std.posix.unexpectedErrno(err),
        };
    }
    try file.sync(io);
}

pub const fail_io = @import("fail_io.zig");

test "store failed immutable publication never exposes a partial executable" {
    try fail_io.check(linkExecutable);
}

fn linkExecutable(io: Io, failure: ?fail_io.Failure) !void {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const result = write(io, tmp.dir, "code", &.{ "first", "second" }, .{ .mode = .immutable, .kind = .executable });
    var buffer: [16]u8 = undefined;
    if (failure) |f| {
        try t.expectError(f.err, result);
        try t.expectError(error.FileNotFound, tmp.dir.readFile(t.io, "code", &buffer));
    } else {
        try result;
        try t.expectEqualStrings("firstsecond", try tmp.dir.readFile(t.io, "code", &buffer));
    }
}
