const support = @import("support.zig");
const std = @import("std");
const os_fast = @import("../../fast/os_fast.zig");
const mem = std.mem;
const testing = std.testing;

test "os_fast clone never replaces an existing destination" {
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const base = ".zig-cache/tmp/" ++ tmp.sub_path;
    try tmp.dir.writeFile(io, .{ .sub_path = "source", .data = "original" });
    try os_fast.cloneOrCopyFile(io, base ++ "/source", base ++ "/copy");
    try tmp.dir.writeFile(io, .{ .sub_path = "source", .data = "changed" });
    try testing.expectError(error.PathAlreadyExists, os_fast.cloneOrCopyFile(io, base ++ "/source", base ++ "/copy"));
    var buf: [16]u8 = undefined;
    try testing.expectEqualStrings("original", try tmp.dir.readFile(io, "copy", &buf));
}

const StdScan = struct {
    const Row = struct {
        path: []const u8,
        size: u64,
        mtime_ns: i128,
        ctime_ns: i128,
        inode: ?std.Io.File.INode,

        fn less(_: void, a: Row, b: Row) bool {
            return mem.lessThan(u8, a.path, b.path);
        }
    };
    alloc: mem.Allocator,
    parent: []const u8 = "",
    dirs: std.ArrayList([]const u8) = .empty,
    files: std.ArrayList(Row) = .empty,
    calls: usize = 0,
    ns: u64 = 0,

    fn visit(self: *StdScan, e: os_fast.Entry) anyerror!void {
        const dir = e.kind == .directory;
        if (!dir and (e.kind != .file or !mem.endsWith(u8, e.name, ".rs"))) return;
        const path = try std.fmt.allocPrint(self.alloc, "{s}/{s}", .{ self.parent, e.name });
        if (dir) return self.dirs.append(self.alloc, path);
        try self.files.append(self.alloc, .{
            .path = path,
            .size = e.size,
            .mtime_ns = e.mtime_ns,
            .ctime_ns = e.ctime_ns,
            .inode = e.inode,
        });
    }

    // Use the same Darwin readdir primitive as std.Io.Dir.Iterator, counting
    // actual buffer refills (including EOF), not iterator.next invocations.
    fn posixScan(self: *StdScan, dir: std.Io.Dir) !void {
        var buf: [65536]u8 align(8) = undefined;
        var base: i64 = 0;
        while (true) {
            const n = std.c.getdirentries(dir.handle, &buf, buf.len, &base);
            self.calls += 1;
            if (n < 0) return std.posix.unexpectedErrno(std.posix.errno(n));
            if (n == 0) return;
            var offset: usize = 0;
            while (offset < n) {
                const e: *align(1) const std.c.dirent = @ptrCast(&buf[offset]);
                offset += e.reclen;
                const name = @as([*]const u8, @ptrCast(&e.name))[0..e.namlen];
                if (e.ino == 0 or mem.eql(u8, name, ".") or mem.eql(u8, name, "..")) continue;
                const stat = try dir.statFile(testing.io, name, .{ .follow_symlinks = false });
                self.calls += 1;
                try self.visit(.{
                    .name = name,
                    .kind = stat.kind,
                    .size = stat.size,
                    .mtime_ns = stat.mtime.nanoseconds,
                    .ctime_ns = stat.ctime.nanoseconds,
                    .inode = @intCast(stat.inode),
                });
            }
        }
    }

    fn run(alloc: mem.Allocator, comptime bulk: bool, roots: []const []const u8) !StdScan {
        const io = testing.io;
        var scan = StdScan{ .alloc = alloc };
        try scan.dirs.appendSlice(alloc, roots);
        const start = support.now();
        var i: usize = 0;
        while (i < scan.dirs.items.len) : (i += 1) {
            scan.parent = scan.dirs.items[i];
            const dir = try std.Io.Dir.cwd().openDir(io, scan.parent, .{ .iterate = true });
            defer dir.close(io);
            if (bulk) {
                const calls = try os_fast.bulkScanDir(io, dir, &scan, visit);
                if (calls == 0) return error.ExpectedGetattrlistbulk;
                scan.calls += calls;
            } else try scan.posixScan(dir);
        }
        scan.ns = support.elapsed(start);
        mem.sort(Row, scan.files.items, {}, Row.less);
        return scan;
    }
};

test "os_fast getattrlistbulk exact path, size and nanosecond mtime parity" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    try compareStd(alloc, &.{"src"});
}

fn compareStd(alloc: mem.Allocator, roots: []const []const u8) !void {
    _ = try StdScan.run(alloc, false, roots); // warm the same directory tree for both timed walks
    const bulk = try StdScan.run(alloc, true, roots);
    const posix = try StdScan.run(alloc, false, roots);
    try testing.expect(posix.files.items.len > 0);
    try testing.expectEqualDeep(posix.files.items, bulk.files.items);
    try testing.expectEqual(posix.dirs.items.len, bulk.dirs.items.len);
    const p: f64 = @floatFromInt(posix.ns);
    const b: f64 = @floatFromInt(bulk.ns);
    std.debug.print(
        "\nsrc {d} .rs, {d} dirs | readdir+stat {d} calls {d:.4} ms | getattrlistbulk {d} calls {d:.4} ms | {d:.2}x fewer enumeration+stat calls, {d:.2}x speedup\n",
        .{
            posix.files.items.len,
            posix.dirs.items.len,
            posix.calls,
            p / 1e6,
            bulk.calls,
            b / 1e6,
            @as(f64, @floatFromInt(posix.calls)) / @as(f64, @floatFromInt(bulk.calls)),
            p / b,
        },
    );
}
