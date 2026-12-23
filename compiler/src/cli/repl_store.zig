//! One writer from loading declarations through publishing the next cell.
const std = @import("std");
const commands = @import("../project/commands.zig");
const publication = @import("../store/publication.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const windows = @import("builtin").os.tag == .windows;
const limit = 64 << 20;

pub fn open(a: A, io: Io, name: S) !Store {
    const root = try commands.userHome();
    if (!std.fs.path.isAbsolute(root)) return error.InvalidHome;
    const home = try Io.Dir.openDirAbsolute(io, root, .{});
    defer home.close(io);
    return openAt(a, io, home, name);
}

fn openAt(a: A, io: Io, home: Io.Dir, name: S) !Store {
    if (name.len == 0 or name.len > 64) return error.InvalidSessionName;
    for (name) |c| if (!std.ascii.isAlphanumeric(c) and c != '-' and c != '_') return error.InvalidSessionName;

    // Keep names distinct on case-insensitive volumes and avoid Windows device names.
    const path = try std.fmt.allocPrint(a, ".blaze/repl/{x}", .{name});
    defer a.free(path);
    const dir = try home.createDirPathOpen(io, path, .{
        .permissions = if (windows) .default_dir else .fromMode(0o700),
        .open_options = .{ .follow_symlinks = false },
    });
    errdefer dir.close(io);
    // Lock a stable inode. Publication replaces the cells inode.
    const guard = dir.createFile(io, "lock", .{
        .truncate = false,
        .lock = .exclusive,
        .lock_nonblocking = true,
        .permissions = if (windows) .default_file else .fromMode(0o600),
    }) catch |err| return if (err == error.WouldBlock) error.SessionBusy else err;
    return .{ .a = a, .io = io, .dir = dir, .guard = guard };
}

pub const Store = struct {
    a: A,
    io: Io,
    dir: Io.Dir,
    guard: Io.File,

    pub fn close(self: *Store) void {
        self.guard.close(self.io);
        self.dir.close(self.io);
    }

    pub fn load(self: *Store) !S {
        const file = self.dir.openFile(self.io, "cells", .{ .follow_symlinks = false }) catch |err| {
            if (err == error.FileNotFound) return "";
            return err;
        };
        defer file.close(self.io);
        var reader = file.reader(self.io, &.{});
        const bytes = reader.interface.allocRemaining(self.a, .limited(limit + 1)) catch |err| switch (err) {
            error.ReadFailed => return reader.err.?,
            error.StreamTooLong => return error.SessionTooLarge,
            error.OutOfMemory => return err,
        };
        if (bytes.len > limit) {
            self.a.free(bytes);
            return error.SessionTooLarge;
        }
        return bytes;
    }

    pub fn save(self: *Store, data: S) !void {
        if (data.len > limit) return error.SessionTooLarge;
        try publication.write(self.io, self.dir, "cells", &.{data}, .{ .kind = .private, .sync = .file });
    }
};

const t = std.testing;

test "repl session names cannot select arbitrary paths" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const long: [65]u8 = @splat('a');
    for ([_]S{ "", ".", "..", "../x", "a/b", "a\\b", "a:b", "a\x00", &long }) |name|
        try t.expectError(error.InvalidSessionName, openAt(t.allocator, t.io, tmp.dir, name));
}

test "repl session excludes concurrent writers across replacement and isolates names" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    {
        var first = try openAt(a, t.io, tmp.dir, "Agent-1");
        defer first.close();
        try t.expectEqualStrings("", try first.load());
        try first.save("longer");
        try first.save("a\x00b");
        try t.expectError(error.SessionBusy, openAt(a, t.io, tmp.dir, "Agent-1"));
        var other = try openAt(a, t.io, tmp.dir, "agent-1");
        defer other.close();
        try t.expectEqualStrings("", try other.load());
    }
    var again = try openAt(a, t.io, tmp.dir, "Agent-1");
    defer again.close();
    try t.expectEqualStrings("a\x00b", try again.load());
}

test "repl session allocation failures while reopening a saved cell release the lock" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    {
        var store = try openAt(t.allocator, t.io, tmp.dir, "saved");
        defer store.close();
        try store.save("old");
    }
    const Fixture = struct {
        fn run(a: A, dir: Io.Dir) !void {
            var store = try openAt(a, t.io, dir, "saved");
            defer store.close();
            const saved = try store.load();
            defer a.free(saved);
            try t.expectEqualStrings("old", saved);
        }
    };
    try t.checkAllAllocationFailures(t.allocator, Fixture.run, .{tmp.dir});
    try Fixture.run(t.allocator, tmp.dir);
}

test "repl session write failures leave the previous cells intact" {
    const Fixture = struct {
        fn run(io: Io, failure: ?publication.fail_io.Failure) !void {
            var tmp = t.tmpDir(.{});
            defer tmp.cleanup();
            var store = try openAt(t.allocator, t.io, tmp.dir, "saved");
            defer store.close();
            try store.dir.writeFile(t.io, .{ .sub_path = "cells", .data = "old" });
            {
                store.io = io;
                defer store.io = t.io;
                const result = store.save("replacement");
                if (failure) |f| try t.expectError(f.err, result) else try result;
            }
            const saved = try store.load();
            defer t.allocator.free(saved);
            try t.expectEqualStrings(if (failure == null) "replacement" else "old", saved);
        }
    };
    try publication.fail_io.check(Fixture.run);
}
