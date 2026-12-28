//! Bind each reached crate to the files on disk, including vendored
//! changes that an archive checksum in Cargo.lock would miss.
//!
//! `blaze lock` pins the outside crates of every build that a supported machine can ask for, for any target
//! (project_platforms.zig). A build demands a pin for each crate that it uses itself. It accepts other well-formed
//! pins, as they can be of another platform, whose crates need not be here. Only `blaze lock` takes an unused one out.
const std = @import("std");
const m = @import("model.zig");
const hash = @import("../../store/file_hash.zig");
pub const publication = @import("../../store/publication.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = m.S;
const fmt = std.fmt;
const fs = std.fs;

const File = struct {
    path: S,
    digest: [32]u8,

    fn less(_: void, left: File, right: File) bool {
        return std.mem.lessThan(u8, left.path, right.path);
    }
};

fn tree(a: A, io: Io, path: S) ![32]u8 {
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const mem = scratch.allocator();
    var dir = try Io.Dir.cwd().openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var walk = try dir.walk(mem);
    defer walk.deinit();
    var files: std.ArrayList(File) = .empty;
    while (try walk.next(io)) |entry| {
        if (entry.kind == .directory) continue;
        // A link could read bytes outside the locked tree.
        if (entry.kind != .file) return error.UnlistedPackageFile;
        const name = try mem.dupe(u8, entry.path);
        if (fs.path.sep != '/') std.mem.replaceScalar(u8, name, fs.path.sep, '/');
        try files.append(mem, .{ .path = name, .digest = try hash.of(io, dir, entry.path) });
    }
    std.mem.sort(File, files.items, {}, File.less);
    var h = std.crypto.hash.Blake3.init(.{});
    for (files.items) |file| {
        hash.add(&h, file.path);
        hash.add(&h, &file.digest);
    }
    return hash.finish(&h);
}

fn before(_: void, left: S, right: S) bool {
    return std.mem.lessThan(u8, left, right);
}

const limit = 32 << 20;

/// Keep a new index entry from moving a transitive dependency during a build.
/// The complete rows, including the digests, are checked after resolution.
pub fn preferences(a: A, io: Io, root: S) !@import("lock.zig").Lock {
    const path = try fs.path.join(a, &.{ root, "blaze.lock" });
    const bytes = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(limit)) catch |err| {
        if (err == error.FileNotFound) return @import("mod.zig").readLock(a, io, root);
        return err;
    };
    var lock: @import("lock.zig").Lock = .{};
    var lines = std.mem.tokenizeScalar(u8, bytes, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.splitScalar(u8, line, ' ');
        const name = fields.first();
        const version = fields.next() orelse continue;
        if (std.mem.startsWith(u8, version, "github:")) continue;
        if (std.mem.startsWith(u8, version, "git+")) {
            if (@import("package_source.zig").Source.parse(version) catch null) |s| switch (s) {
                .git => |g| {
                    try lock.git.append(a, .{
                        .name = name,
                        .version = "",
                        .source = version[0 .. version.len - g.commit.len - 1],
                        .url = g.url,
                        .commit = g.commit,
                    });
                },
                else => {},
            };
            continue;
        }
        const id = lock.registry.count();
        try lock.registry.put(a, .{ .name = name, .version = version }, id);
    }
    return lock;
}

fn rows(a: A, io: Io, external: []const m.Package) ![]const S {
    var seen: std.StringHashMapUnmanaged([32]u8) = .empty;
    var lines: std.StringArrayHashMapUnmanaged(void) = .empty;
    var size: usize = 0;
    for (external) |pkg| {
        if (pkg.dir.len == 0) return error.MissingRegistrySource;
        if (pkg.name.len == 0 or std.mem.findAny(u8, pkg.name, " \t\r\n") != null) return error.InvalidRegistryName;
        if (pkg.version.len == 0 or std.mem.findAny(u8, pkg.version, " \t\r\n") != null) return error.InvalidVersion;
        // A crate can appear for both the host and the target.
        const result = try seen.getOrPut(a, pkg.dir);
        if (!result.found_existing) result.value_ptr.* = try tree(a, io, pkg.dir);
        const line = try fmt.allocPrint(a, "{s} {s} {s}\n", .{
            pkg.name,
            pkg.version,
            fmt.bytesToHex(result.value_ptr.*, .lower),
        });
        if ((try lines.getOrPut(a, line)).found_existing) continue;
        if (line.len > limit - size) return error.ProjectLockTooLarge;
        size += line.len;
    }
    const sorted = try a.dupe(S, lines.keys());
    std.mem.sort(S, sorted, {}, before);
    return sorted;
}

/// A project lock is a sorted set of pins. No resolution or disk access.
pub fn valid(saved: S) bool {
    return holds(saved, &.{});
}

/// Whether each line of `wanted` is among the pins of `saved`. Both are sorted.
fn holds(saved: S, wanted: []const S) bool {
    var pos: usize = 0;
    var prev: S = "";
    var rest = saved;
    while (rest.len != 0) {
        const end = std.mem.findScalar(u8, rest, '\n') orelse return false;
        const line = rest[0 .. end + 1];
        rest = rest[line.len..];
        if (!before({}, prev, line)) return false;
        prev = line;
        if (pos < wanted.len and std.mem.eql(u8, wanted[pos], line)) {
            pos += 1;
        } else {
            var fields = std.mem.splitScalar(u8, line[0..end], ' ');
            if (fields.first().len == 0 or (fields.next() orelse return false).len == 0) return false;
            const digest = fields.next() orelse return false;
            if (digest.len != 64 or fields.next() != null) return false;
            for (digest) |c| if (!std.ascii.isDigit(c) and (c < 'a' or c > 'f')) return false;
        }
    }
    return pos == wanted.len;
}

pub fn sync(a: A, io: Io, root: S, external: []const m.Package, write: bool, why: *S) !void {
    const want = try rows(a, io, external);
    const path = try fs.path.join(a, &.{ root, "blaze.lock" });
    const cwd = Io.Dir.cwd();
    if (write) return publication.write(io, cwd, path, want, .{ .sync = .file });
    const saved = cwd.readFileAlloc(io, path, a, .limited(limit)) catch |err| {
        if (err != error.FileNotFound) return err;
        if (want.len == 0) return;
        why.* = try fmt.allocPrint(a, "missing blaze.lock, run blaze lock {s}", .{root});
        return error.MissingProjectLock;
    };
    if (!holds(saved, want)) {
        why.* = try fmt.allocPrint(a, "stale blaze.lock, run blaze lock {s}", .{root});
        return error.StaleProjectLock;
    }
}

test "blaze.lock binds sorted reached sources and builds never repair it" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    try tmp.dir.createDirPath(io, "vendor/lib/src");
    const file = "vendor/lib/src/lib.rs";
    try tmp.dir.writeFile(io, .{ .sub_path = file, .data = "pub fn ok() {}" });
    const dir = try tmp.dir.realPathFileAlloc(io, "vendor/lib", a);
    const z: m.Package = .{ .dir = dir, .name = "z", .version = "1.0.0" };
    const b: m.Package = .{ .dir = dir, .name = "b", .version = "1.1.0" };
    var why: S = "";
    try sync(a, io, root, &.{}, false, &why);
    try t.expectError(error.MissingProjectLock, sync(a, io, root, &.{z}, false, &why));
    try t.expect(std.mem.find(u8, why, "blaze lock") != null);
    try sync(a, io, root, &.{ z, b, z }, true, &why);
    const saved = try tmp.dir.readFileAlloc(io, "blaze.lock", a, .limited(limit));
    const pins = try preferences(a, io, root);
    try t.expect(pins.contains("b", "1.1.0"));
    try t.expect(!pins.contains("b", "1.2.0"));
    try t.expect(std.mem.startsWith(u8, saved, "b 1.1.0 "));
    try sync(a, io, root, &.{ b, z }, false, &why);
    // The other pin can be of another platform.
    try sync(a, io, root, &.{z}, false, &why);
    const newer: m.Package = .{ .dir = dir, .name = "z", .version = "1.0.1" };
    try t.expectError(error.StaleProjectLock, sync(a, io, root, &.{newer}, false, &why));
    try tmp.dir.writeFile(io, .{ .sub_path = file, .data = "pub fn changed() {}" });
    try t.expectError(error.StaleProjectLock, sync(a, io, root, &.{ b, z }, false, &why));
    try t.expectEqualStrings(saved, try tmp.dir.readFileAlloc(io, "blaze.lock", a, .limited(limit)));
}
