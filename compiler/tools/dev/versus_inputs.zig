//! Bind each row to the fixtures it actually read, independent of the run's scratch directory.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;
const Io = std.Io;
const Hash = std.crypto.hash.sha2.Sha256;
const Digest = [Hash.digest_length]u8;
const mem = std.mem;
const testing = std.testing;

pub fn scales(scale: u64) [3]u64 {
    return .{ 0, scale, 2 * scale };
}

pub fn directory(d: *Dev, work: S, scale: u64) !S {
    return d.path(&.{ work, try d.fmt("x{d}", .{scale}) });
}

pub const Index = struct {
    // A fixture is built once. Neither sandboxed program can write to it.
    by_path: std.StringHashMapUnmanaged(Digest) = .empty,

    pub fn digest(index: *Index, d: *Dev, work: S, scale: u64, names: []const S) !?S {
        if (names.len == 0) return null;
        var hash: Hash = .init(.{});
        for (scales(scale)) |at| {
            const dir = try directory(d, work, at);
            hash.update(mem.asBytes(&mem.nativeToLittle(u64, at)));
            for (names) |name| {
                const path = try d.path(&.{ dir, name });
                const entry = try index.by_path.getOrPut(d.a, path);
                if (!entry.found_existing) entry.value_ptr.* = try fixture(d.io, path);
                hash.update(name);
                hash.update("\x00");
                hash.update(entry.value_ptr);
            }
        }
        return try d.a.dupe(u8, &std.fmt.bytesToHex(hash.finalResult(), .lower));
    }
};

fn fixture(io: Io, path: S) !Digest {
    const stat = try Io.Dir.cwd().statFile(io, path, .{ .follow_symlinks = false });
    switch (stat.kind) {
        .file => return fileDigest(io, Io.Dir.cwd(), path),
        .directory => {},
        else => return error.UnsupportedInput,
    }
    var dir = try Io.Dir.cwd().openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var arena: std.heap.ArenaAllocator = .init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var walk = try dir.walk(a);
    defer walk.deinit();
    var entries: std.ArrayList(S) = .empty;
    while (try walk.next(io)) |entry| {
        // Framed relative names also preserve empty directories. Never follow links.
        const data = switch (entry.kind) {
            .file => blk: {
                const bytes = try fileDigest(io, entry.dir, entry.basename);
                break :blk try mem.concat(a, u8, &.{ entry.path, "\x00", &bytes });
            },
            .directory => try mem.concat(a, u8, &.{ entry.path, "/\x00" }),
            else => return error.UnsupportedInput,
        };
        try entries.append(a, data);
    }
    var hash: Hash = .init(.{});
    hash.update("directory\x00");
    for (r.sorted(entries.items)) |entry| hash.update(entry);
    return hash.finalResult();
}

fn fileDigest(io: Io, dir: Io.Dir, name: S) !Digest {
    const file = try dir.openFile(io, name, .{ .follow_symlinks = false });
    defer file.close(io);
    var hash: Hash = .init(.{});
    hash.update("file\x00");
    var buffer: [32768]u8 = undefined;
    var offset: u64 = 0;
    while (true) {
        const n = try file.readPositional(io, &.{&buffer}, offset);
        if (n == 0) break;
        hash.update(buffer[0..n]);
        offset = try std.math.add(u64, offset, n);
    }
    return hash.finalResult();
}

test "versus input digests cover only the declared files at the final three scales" {
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var env: std.process.Environ.Map = .init(a);
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var d: Dev = .{ .a = a, .io = io, .env = &env, .root = root, .compiler = "", .home = "" };
    const first = try d.makeDir(try d.path(&.{ root, "first" }));
    const other = try d.makeDir(try d.path(&.{ root, "other" }));
    for ([_]S{ first, other }) |work| {
        for (scales(2)) |scale| {
            const dir = try d.makeDir(try directory(&d, work, scale));
            try d.write(try d.path(&.{ dir, "input" }), "abc");
            const tree = try d.makeDir(try d.path(&.{ dir, "tree" }));
            try d.write(try d.path(&.{ tree, "leaf" }), "def");
        }
    }
    const names: []const S = &.{ "input", "tree" };
    var index: Index = .{};
    const original = (try index.digest(&d, first, 2, names)).?;
    try testing.expectEqual(64, original.len);
    const twice = try directory(&d, other, 4);
    try d.write(try d.path(&.{ twice, "unused" }), "different");
    try testing.expectEqualStrings(original, (try index.digest(&d, other, 2, names)).?);
    try testing.expectEqual(null, try index.digest(&d, first, 2, &.{}));
    try d.write(try d.path(&.{ twice, "tree", "leaf" }), "xyz");
    var changed: Index = .{};
    try testing.expect(!r.eql(original, (try changed.digest(&d, other, 2, names)).?));
    try d.write(try d.path(&.{ twice, "tree", "leaf" }), "def");
    try d.write(try d.path(&.{ try directory(&d, other, 0), "input" }), "xyz");
    var startup: Index = .{};
    try testing.expect(!r.eql(original, (try startup.digest(&d, other, 2, names)).?));
}
