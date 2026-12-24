//! Publish complete files in one directory operation. Immutable objects link
//! once, selectors replace. A caller seeing PathAlreadyExists must validate
//! the winner according to its format before accepting it.
const std = @import("std");
const Io = std.Io;
const builtin = @import("builtin");
const os = builtin.os.tag;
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

/// Of one system call. Darwin refuses 2 GiB and more in one.
const piece = if (builtin.is_test) 1 << 12 else 1 << 30;

/// All of a file that an earlier run left to save work, or null where that work has to be done again. No caller says
/// how large the file may be: `write` takes any number of bytes, so a limit here would end the run after the one that
/// went over it. A file that is larger than the memory is null too, like any that cannot be read.
pub fn read(io: Io, dir: Io.Dir, path: []const u8, a: std.mem.Allocator, comptime alignment: std.mem.Alignment) Io.Cancelable!?[]align(alignment.toByteUnits()) u8 {
    const file = dir.openFile(io, path, .{}) catch |err| return if (err == error.Canceled) error.Canceled else null;
    defer file.close(io);
    const stat = file.stat(io) catch |err| return if (err == error.Canceled) error.Canceled else null;
    if (stat.kind != .file) return null;
    const bytes = a.alignedAlloc(u8, alignment, std.math.cast(usize, stat.size) orelse return null) catch return null;
    var at: usize = 0;
    while (at < bytes.len) {
        const n = file.readPositionalAll(io, bytes[at..][0..@min(piece, bytes.len - at)], at) catch |err| {
            a.free(bytes);
            return if (err == error.Canceled) error.Canceled else null;
        };
        // Somebody else made it shorter.
        if (n == 0) {
            a.free(bytes);
            return null;
        }
        at += n;
    }
    return bytes;
}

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
    for (parts) |part| {
        var rest = part;
        while (rest.len != 0) {
            const n = @min(piece, rest.len);
            try tmp.file.writeStreamingAll(io, rest[0..n]);
            rest = rest[n..];
        }
    }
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

test "store a kept file has no largest size, and one that cannot be read is none" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const bytes = try t.allocator.alloc(u8, 3 * piece + 7);
    defer t.allocator.free(bytes);
    for (bytes, 0..) |*b, i| b.* = @truncate(i / 3);
    try write(t.io, tmp.dir, "kept", &.{ bytes[0..5], bytes[5..] }, .{});
    const found = (try read(t.io, tmp.dir, "kept", t.allocator, .@"16")).?;
    defer t.allocator.free(found);
    try t.expectEqualSlices(u8, bytes, found);
    try t.expectEqual(null, try read(t.io, tmp.dir, "absent", t.allocator, .@"1"));
    try t.expectEqual(null, try read(t.io, tmp.dir, ".", t.allocator, .@"1"));
    // More than there is memory for.
    const file = try tmp.dir.openFile(t.io, "kept", .{ .mode = .read_write });
    defer file.close(t.io);
    try file.setLength(t.io, 1 << 40);
    var room: [64]u8 = undefined;
    var little: std.heap.FixedBufferAllocator = .init(&room);
    try t.expectEqual(null, try read(t.io, tmp.dir, "kept", little.allocator(), .@"1"));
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
