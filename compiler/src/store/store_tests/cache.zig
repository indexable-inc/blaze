const support = @import("support.zig");
const std = @import("std");
const gpa = std.testing.allocator;

const extents = @import("../extents.zig");
const journal = @import("../journal.zig");
const artifact_cache = @import("../artifact_cache.zig");
const mem = std.mem;

const fixtures = blk: {
    @setEvalBranchQuota(500000);
    var entries: [100]struct { item_name: []const u8, value: []const u8 } = undefined;
    for (&entries, 0..) |*e, i| {
        e.* = .{
            .item_name = std.fmt.comptimePrint("item_{d}", .{i}),
            .value = std.fmt.comptimePrint("value_{d}", .{i}),
        };
    }
    break :blk entries;
};

test "store extents sorted ValId directory, mapped code and compressed metadata" {
    try checkExtents(false);
}

pub fn checkExtents(comptime benchmark: bool) !void {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const source = @embedFile("../extents.zig");
    var entries: [101]extents.Entry = undefined;
    var ids: [100][32]u8 = undefined;
    for (fixtures, &ids, 0..) |f, *id, i| {
        entries[i] = .{ .bytes = f.value };
        id.* = extents.hash(f.value);
    }
    entries[100] = .{ .bytes = source, .compress = true };
    try extents.write(gpa, t.io, tmp.dir, "pack", &entries);
    var pack = try extents.open(gpa, t.io, tmp.dir, "pack");
    defer pack.deinit();
    try t.expectEqualStrings(source, pack.lookup(extents.hash(source)) orelse return error.MissingSource);
    try t.expect(pack.lookup(extents.hash("absent")) == null);
    for (fixtures, ids) |f, id| {
        const hit = pack.lookup(id) orelse return error.MissingCode;
        try t.expectEqualStrings(f.value, hit);
        try t.expect(@intFromPtr(hit.ptr) % 4096 == 0);
        try t.expect(@intFromPtr(hit.ptr) >= @intFromPtr(pack.mapping.ptr));
        try t.expect(@intFromPtr(hit.ptr) + hit.len <= @intFromPtr(pack.mapping.ptr) + pack.mapping.len);
    }
    if (!benchmark) return;
    var best: u64 = std.math.maxInt(u64);
    for (0..3) |_| {
        const start = support.now();
        for (0..100) |_| {
            for (&ids) |id| {
                const hit = pack.lookup(id) orelse return error.MissingCode;
                mem.doNotOptimizeAway(hit.ptr);
            }
        }
        best = @min(best, support.elapsed(start));
    }
    std.debug.print("[bench:store] extents warm lookup {d} ns (100 keys)\n", .{best / 10000});
    try t.expect(best < 10000 * 1000);
}

test "store extents block codec ratio, throughput, overlap and invalid offsets" {
    const t = std.testing;
    const line = "%7 = add i32 %6, 23\n%8 = mul i32 %7, %2\nret i32 %8\n";
    var lines: [512][line.len]u8 = @splat(line.*);
    for (&lines, 0..) |*instruction, i| {
        instruction[1] = @intCast(48 + i % 10);
        instruction[14] = @intCast(48 + i / 10 % 10);
        instruction[17] = @intCast(48 + i / 100);
    }
    const ir = mem.asBytes(&lines);
    inline for (.{ @embedFile("../extents.zig"), ir }) |src| {
        var out: [src.len + src.len / 255 + 16]u8 = undefined;
        var restored: [src.len]u8 = undefined;
        const start = support.now();
        var n: usize = 0;
        for (0..32) |_| {
            n = extents.compress(src, &out) orelse return error.NoSpace;
            mem.doNotOptimizeAway(out[0..n]);
        }
        const ns = support.elapsed(start);
        try extents.decompress(out[0..n], &restored);
        try t.expectEqualStrings(src, &restored);
        std.debug.print("[bench:store] {s} {d}->{d} bytes, {d:.2}x, {d} MB/s\n", .{
            if (src.len == ir.len) "IR" else "source",
            src.len,
            n,
            @as(f64, @floatFromInt(src.len)) / @as(f64, @floatFromInt(n)),
            src.len * 32000 / @max(ns, 1),
        });
        if (src.len == ir.len) try t.expect(src.len * 2 > n * 5);
    }
    var buf: [16]u8 = undefined;
    try t.expectError(error.Corrupt, extents.decompress(&.{ 0, 0, 0 }, &buf));
    try t.expectError(error.Corrupt, extents.decompress(&.{ 0, 1, 0 }, &buf));
    try t.expectError(error.Corrupt, extents.decompress(&.{ 0xf0, 255 }, &buf));
}

test "store extents rejects torn tails and flipped header, directory and payload" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const body = "machine code";
    try extents.write(gpa, t.io, tmp.dir, "good", &.{.{ .bytes = body }});
    const data = try tmp.dir.readFileAlloc(t.io, "good", gpa, .limited(1024 * 1024));
    defer gpa.free(data);
    const offset = mem.indexOf(u8, data, body) orelse return error.NoPayload;
    for ([_]usize{ 0, 5, offset, offset + body.len - 1, data.len - 1 }) |end| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "bad", .data = data[0..end] });
        try t.expectError(error.Corrupt, extents.open(gpa, t.io, tmp.dir, "bad"));
    }
    for ([_]usize{ 0, 64, offset }) |pos| {
        data[pos] ^= 1;
        defer data[pos] ^= 1;
        try tmp.dir.writeFile(t.io, .{ .sub_path = "bad", .data = data });
        try t.expectError(error.Corrupt, extents.open(gpa, t.io, tmp.dir, "bad"));
    }
}

test "store journal dirty-only commits, uncommitted tail, corrupt frame and crash recovery" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var rows: [100]journal.Change = undefined;
    for (&rows, fixtures) |*row, f| row.* = .{ .key = extents.hash(f.item_name), .id = extents.hash(f.value) };
    try t.expectEqual(100, try journal.commit(gpa, t.io, tmp.dir, &rows));
    const path = journal.log;
    const before = (try tmp.dir.statFile(t.io, path, .{})).size;
    const old = rows[9];
    rows[9].id = extents.hash("new");
    try t.expectEqual(1, try journal.commit(gpa, t.io, tmp.dir, &rows));
    try t.expectEqual(0, try journal.commit(gpa, t.io, tmp.dir, &rows));
    const bytes = try tmp.dir.readFileAlloc(t.io, path, gpa, .limited(65536));
    defer gpa.free(bytes);
    try t.expectEqual(before + 80 + 64 + 8 + 72 + 9, bytes.len);
    try t.expectEqual(rows[9].id, (try journal.lookup(gpa, t.io, tmp.dir, old.key)).?);
    {
        const file = try tmp.dir.openFile(t.io, path, .{ .mode = .read_write });
        defer file.close(t.io);
        try file.writePositionalAll(t.io, bytes[0..4], bytes.len);
        try t.expectEqual(rows[9].id, (try journal.lookup(gpa, t.io, tmp.dir, old.key)).?);
    }
    bytes[bytes.len - 1] ^= 1;
    try tmp.dir.writeFile(t.io, .{ .sub_path = path, .data = bytes });
    try t.expectError(error.CorruptLog, journal.lookup(gpa, t.io, tmp.dir, old.key));
    for ([_]usize{ 1, 64, 143 }) |cut| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = path, .data = bytes[0 .. bytes.len - cut] });
        try t.expectError(error.CorruptLog, journal.lookup(gpa, t.io, tmp.dir, old.key));
    }
    bytes[bytes.len - 1] ^= 1;
    // The second commit wrote the second slot. Without it the first governs.
    bytes[4096] ^= 1;
    try tmp.dir.writeFile(t.io, .{ .sub_path = path, .data = bytes });
    try t.expectEqual(old.id, (try journal.lookup(gpa, t.io, tmp.dir, old.key)).?);
    try t.expectEqual(1, try journal.commit(gpa, t.io, tmp.dir, &rows));
    try t.expectEqual(rows[9].id, (try journal.lookup(gpa, t.io, tmp.dir, old.key)).?);
}

test "store ArtifactCache immutable shard round trip and independent key invalidation" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try artifact_cache.ArtifactCache.openDir(t.io, tmp.dir);
    defer dir.close(t.io);
    const cache = artifact_cache.ArtifactCache{ .a = gpa, .io = t.io, .dir = dir };
    const key = artifact_cache.Key{
        .crate_name = "ab",
        .ver = "1",
        .content_blake3 = extents.hash("src"),
        .features_hash = extents.hash("std"),
    };
    try t.expect(try cache.get(key) == null);
    const artifact = @embedFile("../extents.zig");
    try cache.put(key, artifact, true);
    try cache.put(key, artifact, true);
    try t.expectError(error.KeyConflict, cache.put(key, "different", false));
    var hit = (try cache.get(key)) orelse return error.NoShard;
    defer hit.deinit();
    try t.expectEqualStrings(artifact, hit.bytes);
    var other = key;
    other.ver = "2";
    try t.expect(try cache.get(other) == null);
    other.crate_name = "a";
    other.ver = "b1";
    try t.expect(try cache.get(other) == null);
    other = key;
    other.content_blake3 = extents.hash("edited");
    try t.expect(try cache.get(other) == null);
    other = key;
    other.features_hash = extents.hash("alloc");
    try t.expect(try cache.get(other) == null);
}

test "store extents block boundaries, wrapped offsets and short output" {
    const t = std.testing;
    var input: [131072]u8 = undefined;
    var out: [input.len + input.len / 255 + 16]u8 = undefined;
    var decoded: [input.len]u8 = undefined;
    var rng = std.Random.DefaultPrng.init(42);
    rng.random().bytes(&input);
    @memset(input[64000..66000], 7);
    @memcpy(input[80000..100000], input[20000..40000]);
    for ([_]usize{ 0, 1, 4, 12, 15, 16, 269, 270, 271, 65535, 65536, input.len }) |n| {
        const written = extents.compress(input[0..n], &out) orelse return error.NoSpace;
        try extents.decompress(out[0..written], decoded[0..n]);
        try t.expectEqualSlices(u8, input[0..n], decoded[0..n]);
        if (n != 0) try t.expectError(error.Corrupt, extents.decompress(out[0..written], decoded[0 .. n - 1]));
        try t.expect(extents.compress(input[0..n], out[0 .. written - 1]) == null);
    }
}
