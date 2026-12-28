//! Only the operation under test sees faults. Observe the files with ordinary I/O.
const std = @import("std");
const t = std.testing;
const Io = std.Io;
const check = @import("store/fail_io.zig").check;
const Failure = @import("store/fail_io.zig").Failure;
const graph = @import("rust/package/mod.zig");
const lock = @import("rust/package/project_lock.zig");
const Package = @import("rust/package/model.zig").Package;
const heap = std.heap;

const manifest = "name: \"example\"";
const dep = "dep";
const old = "dep 0.1.0 " ++ @as([64]u8, @splat('0')) ++ "\n";

test "project.bl reads and discovery either finish or report the failure" {
    try check(openProject);
}

// The allocating reader uses stat only to reserve space. A failed size
// hint or an unseekable descriptor must still yield all the bytes.
fn fallsBack(f: Failure) bool {
    return std.mem.eql(u8, f.operation, "fileStat") or f.err == error.Unseekable;
}

fn openProject(io: Io, failure: ?Failure) !void {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "project.bl", .data = manifest });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "main.bl", .data = "" });
    var cache: graph.Cache = .{ .a = a, .io = io, .index_dir = "", .src_dir = "", .until = null };
    const result = graph.Project.open(a, &cache, root);
    if (failure) |f| if (!fallsBack(f)) return t.expectError(f.err, result);
    const project = try result;
    try t.expectEqualStrings("example", project.file.name);
    try t.expect(project.members.len == 1);
    try t.expectEqualStrings("main.bl", project.members[0].main orelse "");
}

test "failed project.bl creation leaves conversion retryable" {
    try check(writeProject);
}

fn writeProject(io: Io, failure: ?Failure) !void {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const at = try std.fs.path.join(a, &.{ root, "project.bl" });
    const result = graph.from_cargo.publishProject(io, at, manifest);
    if (failure) |f| {
        try t.expectError(f.err, result);
        try graph.from_cargo.publishProject(t.io, at, manifest);
    } else try result;
    try t.expectEqualStrings(manifest, try tmp.dir.readFileAlloc(t.io, "project.bl", a, .limited(1024)));
}

test "blaze.lock keeps the old file on failed hashing or publication" {
    try check(writeLock);
}

fn writeLock(io: Io, failure: ?Failure) !void {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDir(t.io, dep, .default_dir);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/lib.rs", .data = "pub fn f() {}" });
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const dir = try tmp.dir.realPathFileAlloc(t.io, dep, a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "blaze.lock", .data = old });
    // A failed second write must not publish a valid-looking subset.
    const deps = [_]Package{
        .{ .dir = dir, .name = dep, .version = "1.0.0" },
        .{ .dir = dir, .name = "other", .version = "2.0.0" },
    };
    var why: []const u8 = "";
    const result = lock.sync(a, io, root, &deps, true, false, &why);
    if (failure) |f| {
        try t.expectError(f.err, result);
        try t.expectEqualStrings(old, try tmp.dir.readFileAlloc(t.io, "blaze.lock", a, .limited(1024)));
    } else {
        try result;
        try lock.sync(a, t.io, root, &deps, false, false, &why);
    }
}

test "blaze.lock preferences distinguish a missing lock from a failed read" {
    try check(readLock);
}

fn readLock(io: Io, failure: ?Failure) !void {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "blaze.lock", .data = old });
    const result = lock.preferences(a, io, root);
    if (failure) |f| {
        if (f.err == error.FileNotFound) return t.expect(!(try result).contains(dep, "0.1.0"));
        if (!fallsBack(f)) return t.expectError(f.err, result);
    }
    try t.expect((try result).contains(dep, "0.1.0"));
}

test "project session stops at a failed reply write" {
    try check(writeReply);
}

fn writeReply(io: Io, failure: ?Failure) !void {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const file = try tmp.dir.createFile(t.io, "reply", .{});
    defer file.close(t.io);
    // Leave each part unbuffered to exercise failures after the prefix,
    // after the header and between the two output streams.
    var out = file.writerStreaming(io, &.{});
    const result = @import("cli/session.zig").answer(t.allocator, &out.interface, 7, 0, "out", "err");
    if (failure) |f| {
        try t.expectError(error.WriteFailed, result);
        try t.expect(out.err.? == f.err);
    } else {
        try result;
        try t.expect(out.err == null);
    }
}
