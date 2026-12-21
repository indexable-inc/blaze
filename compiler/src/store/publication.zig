//! Publish complete files in one directory operation. Immutable objects link
//! once, selectors replace. A caller seeing PathAlreadyExists must validate
//! the winner according to its format before accepting it.
const Io = @import("std").Io;
const windows = @import("builtin").os.tag == .windows;
const Sync = enum { none, file, directory };
const Options = struct {
    mode: enum { replace, immutable } = .replace,
    kind: union(enum) { data, private, executable, preserve: Io.File.Permissions } = .data,
    sync: Sync = .none,
    make_path: bool = false,
};

pub fn write(io: Io, dir: Io.Dir, path: []const u8, parts: []const []const u8, options: Options) !void {
    var tmp = try dir.createFileAtomic(io, path, .{
        .replace = options.mode == .replace,
        .permissions = switch (options.kind) {
            .private => if (windows) .default_file else .fromMode(0o600),
            .preserve => |permissions| permissions,
            .executable, .data => .default_file,
        },
        .make_path = options.make_path,
    });
    defer tmp.deinit(io);
    for (parts) |part| try tmp.file.writeStreamingAll(io, part);
    if (!windows and options.kind == .executable) try tmp.file.setPermissions(io, .fromMode(0o755));
    switch (options.mode) {
        .immutable => {
            if (options.sync != .none) try tmp.file.sync(io);
            try tmp.link(io);
        },
        .replace => try replace(io, &tmp, options.sync != .none),
    }
    // Directory durability is requested only for a leaf in this directory.
    if (!windows and options.sync == .directory) {
        const parent: Io.File = .{ .handle = dir.handle, .flags = .{ .nonblocking = false } };
        try parent.sync(io);
    }
}

pub fn replace(io: Io, tmp: *Io.File.Atomic, sync: bool) !void {
    if (sync) try tmp.file.sync(io);
    try tmp.replace(io);
}
