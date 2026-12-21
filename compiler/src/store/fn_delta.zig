//! Patch stream over a particular ordered base. Copy runs amortize metadata
//! for unchanged spans. The receiver supplies the trusted BLAKE3 image root.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Bytes = []const u8;
const Hash = [32]u8;
const Io = std.Io;
pub const FnEntry = struct { fn_valid: Hash, bytes: Bytes };
pub const Stats = struct {
    reused: usize = 0,
    transferred: usize = 0,
    transferred_bytes: usize = 0,
    total_bytes: usize = 0,
};
pub const Delta = struct {
    patch: []u8,
    stats: Stats,

    pub fn deinit(self: Delta, gpa: Allocator) void {
        gpa.free(self.patch);
    }
};

fn digest(data: Bytes) Hash {
    var result: Hash = undefined;
    std.crypto.hash.Blake3.hash(data, &result, .{});
    return result;
}

// copy(start, count), literal(size, bytes), repeat(output_offset, size).
const Op = enum(u8) { copy, literal, repeat };
const Source = union(enum) { base: usize, output: usize };
fn copyRun(w: *Io.Writer, start: usize, count: usize) !void {
    if (count == 0) return;
    try w.writeByte(@backingInt(Op.copy));
    try w.writeLeb128(start);
    try w.writeLeb128(count);
}

pub fn computeDelta(gpa: Allocator, old: []const FnEntry, new: []const FnEntry) !Delta {
    var sources: std.AutoHashMapUnmanaged(Hash, Source) = .empty;
    defer sources.deinit(gpa);
    for (old, 0..) |entry, i| try sources.put(gpa, entry.fn_valid, .{ .base = i });
    var stream: Io.Writer.Allocating = .init(gpa);
    defer stream.deinit();
    const w = &stream.writer;
    var stats: Stats = .{};
    var start: usize = 0;
    var count: usize = 0;
    for (new) |entry| {
        const offset = stats.total_bytes;
        const size = entry.bytes.len;
        stats.total_bytes = try std.math.add(usize, offset, size);
        const slot = try sources.getOrPut(gpa, entry.fn_valid);
        if (slot.found_existing) {
            stats.reused += 1;
            switch (slot.value_ptr.*) {
                .base => |i| {
                    if (i != start + count) {
                        try copyRun(w, start, count);
                        start = i;
                        count = 0;
                    }
                    count += 1;
                },
                .output => |position| {
                    try copyRun(w, start, count);
                    count = 0;
                    try w.writeByte(@backingInt(Op.repeat));
                    try w.writeLeb128(position);
                    try w.writeLeb128(size);
                },
            }
        } else {
            slot.value_ptr.* = .{ .output = offset };
            try copyRun(w, start, count);
            count = 0;
            stats.transferred += 1;
            stats.transferred_bytes += size;
            try w.writeByte(@backingInt(Op.literal));
            try w.writeLeb128(size);
            try w.writeAll(entry.bytes);
        }
    }
    try copyRun(w, start, count);
    return .{ .patch = try stream.toOwnedSlice(), .stats = stats };
}

pub fn applyDelta(gpa: Allocator, old: []const FnEntry, delta: Delta, expected_root_hash: Hash) ![]u8 {
    const image = try gpa.alloc(u8, delta.stats.total_bytes);
    errdefer gpa.free(image);
    var output: Io.Writer = .fixed(image);
    var reader: Io.Reader = .fixed(delta.patch);
    while (reader.bufferedLen() > 0) {
        const op = std.enums.fromInt(Op, try reader.takeByte()) orelse return error.InvalidPatch;
        const first = try reader.takeLeb128(usize);
        switch (op) {
            .literal => {
                if (first > reader.bufferedLen()) return error.InvalidPatch;
                try output.writeAll(try reader.take(first));
            },
            .copy => {
                const count = try reader.takeLeb128(usize);
                if (first > old.len or count > old.len - first) return error.InvalidPatch;
                for (old[first..][0..count]) |entry| try output.writeAll(entry.bytes);
            },
            .repeat => {
                const size = try reader.takeLeb128(usize);
                if (first > output.end or size > output.end - first) return error.InvalidPatch;
                try output.writeAll(image[first..][0..size]);
            },
        }
    }
    if (output.end != image.len or !std.mem.eql(u8, &digest(image), &expected_root_hash)) return error.DigestMismatch;
    return image;
}

const chunk_size = 64 * 1024;
fn chunks(gpa: Allocator, bytes: Bytes) ![]FnEntry {
    const entries = try gpa.alloc(FnEntry, try std.math.divCeil(usize, bytes.len, chunk_size));
    for (entries, 0..) |*entry, i| {
        const rest = bytes[i * chunk_size ..];
        const data = rest[0..@min(rest.len, chunk_size)];
        entry.* = .{ .fn_valid = digest(data), .bytes = data };
    }
    return entries;
}
pub fn computeChunkDelta(gpa: Allocator, old: Bytes, new: Bytes) !Delta {
    const base = try chunks(gpa, old);
    defer gpa.free(base);
    const target = try chunks(gpa, new);
    defer gpa.free(target);
    return computeDelta(gpa, base, target);
}
pub fn applyChunkDelta(gpa: Allocator, old: Bytes, delta: Delta, expected_root_hash: Hash) ![]u8 {
    const base = try chunks(gpa, old);
    defer gpa.free(base);
    return applyDelta(gpa, base, delta, expected_root_hash);
}

// A sibling "<image>.functions" lists contiguous spans in image order:
// one "<64 hex FnValId> <decimal byte count>" per line, including data.
// Missing sidecars select chunks. Malformed or partial ones are errors.
const suffix = ".functions";
fn manifest(io: Io, a: Allocator, dir: Io.Dir, path: Bytes, image: Bytes) !?[]const FnEntry {
    const name = try std.mem.concat(a, u8, &.{ path, suffix });
    const text = dir.readFileAlloc(io, name, a, .limited(64 << 20)) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    var entries: std.ArrayList(FnEntry) = .empty;
    var lines = std.mem.tokenizeAny(u8, text, "\r\n");
    var rest = image;
    while (lines.next()) |line| {
        if (line.len < 66 or line[64] != ' ') return error.InvalidManifest;
        var id: Hash = undefined;
        _ = try std.fmt.hexToBytes(&id, line[0..64]);
        const size = try std.fmt.parseInt(usize, line[65..], 10);
        if (size == 0 or size > rest.len) return error.InvalidManifest;
        try entries.append(a, .{ .fn_valid = id, .bytes = rest[0..size] });
        rest = rest[size..];
    }
    if (rest.len != 0) return error.InvalidManifest;
    return entries.items;
}

pub fn compareDirectories(io: Io, arena: Allocator, old: Bytes, new: Bytes) !Stats {
    const base = try Io.Dir.cwd().openDir(io, old, .{});
    defer base.close(io);
    var target = try Io.Dir.cwd().openDir(io, new, .{ .iterate = true });
    defer target.close(io);
    var walker = try target.walk(arena);
    defer walker.deinit();
    var result: Stats = .{};
    while (try walker.next(io)) |file| {
        if (file.kind == .directory) continue;
        if (file.kind != .file) return error.UnsupportedFileType;
        if (std.mem.endsWith(u8, file.path, suffix)) continue;
        var scratch = std.heap.ArenaAllocator.init(arena);
        defer scratch.deinit();
        const a = scratch.allocator();
        const before = base.readFileAlloc(io, file.path, a, .limited(512 << 20)) catch |err| switch (err) {
            error.FileNotFound => "",
            else => return err,
        };
        const after = try target.readFileAlloc(io, file.path, a, .limited(512 << 20));
        const expected = digest(after);
        const stats = if (try manifest(io, a, target, file.path, after)) |entries| blk: {
            const previous = try manifest(io, a, base, file.path, before) orelse try chunks(a, before);
            const delta = try computeDelta(a, previous, entries);
            _ = try applyDelta(a, previous, delta, expected);
            break :blk delta.stats;
        } else blk: {
            const delta = try computeChunkDelta(a, before, after);
            _ = try applyChunkDelta(a, before, delta, expected);
            break :blk delta.stats;
        };
        result.reused += stats.reused;
        result.transferred += stats.transferred;
        result.total_bytes += stats.total_bytes;
        result.transferred_bytes += stats.transferred_bytes;
    }
    return result;
}

const t = std.testing;
pub fn testFunctions() !void {
    const a = t.allocator;
    var bytes: [1000][128]u8 = @splat(@splat(0));
    var old: [1000]FnEntry = undefined;
    for (&bytes, &old, 0..) |*data, *entry, i| {
        std.mem.writeInt(u32, data[0..4], @intCast(i), .little);
        entry.* = .{ .bytes = data, .fn_valid = digest(data) };
    }
    var updated = bytes;
    var new = old;
    for (0..10) |i| {
        const index = i * 100;
        updated[index][4] = 1;
        new[index] = .{ .bytes = &updated[index], .fn_valid = digest(&updated[index]) };
    }
    const delta = try computeDelta(a, &old, &new);
    defer delta.deinit(a);
    try t.expectEqual(990, delta.stats.reused);
    try t.expectEqual(10, delta.stats.transferred);
    try t.expect(delta.patch.len * 50 < delta.stats.total_bytes);
    const expected = std.mem.asBytes(&updated);
    var root = digest(expected);
    const image = try applyDelta(a, &old, delta, root);
    defer a.free(image);
    try t.expectEqualSlices(u8, expected, image);
    root[0] ^= 1;
    try t.expectError(error.DigestMismatch, applyDelta(a, &old, delta, root));
    var truncated = [_]u8{ @backingInt(Op.literal), 127 };
    try t.expectError(error.InvalidPatch, applyDelta(a, &old, .{ .patch = &truncated, .stats = .{} }, root));
}

pub fn testChunks() !void {
    const a = t.allocator;
    const old: [chunk_size + 1]u8 = @splat(1);
    var new: [chunk_size * 3 + 1]u8 = @splat(2);
    @memcpy(new[chunk_size * 2 ..], &old);
    const delta = try computeChunkDelta(a, &old, &new);
    defer delta.deinit(a);
    try t.expectEqual(1, delta.stats.transferred);
    const image = try applyChunkDelta(a, &old, delta, digest(&new));
    defer a.free(image);
    try t.expectEqualSlices(u8, &new, image);
}
test "function and chunk patch streams" {
    try testFunctions();
    try testChunks();
}

pub fn testDirectories() !void {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDir(t.io, "old", .default_dir);
    try tmp.dir.createDir(t.io, "new", .default_dir);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "old/compiler", .data = "one" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "new/compiler", .data = "onetwo" });
    const one = std.fmt.bytesToHex(digest("one"), .lower);
    const two = std.fmt.bytesToHex(digest("two"), .lower);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "old/compiler.functions", .data = &(one ++ " 3\n".*) });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "new/compiler.functions", .data = &(one ++ " 3\n".* ++ two ++ " 3\n".*) });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "new/foreign", .data = "three" });
    const root = ".zig-cache/tmp/" ++ tmp.sub_path;
    const stats = try compareDirectories(t.io, t.allocator, root ++ "/old", root ++ "/new");
    try t.expectEqual(1, stats.reused);
    try t.expectEqual(2, stats.transferred);
    try t.expectEqual(8, stats.transferred_bytes);
}
