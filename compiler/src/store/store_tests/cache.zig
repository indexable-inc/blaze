const support = @import("support.zig");
const std = @import("std");
const gpa = std.testing.allocator;

const extents = @import("../extents.zig");
const journal = @import("../journal.zig");
const artifact_cache = @import("../artifact_cache.zig");

test "store extents sorted ValId directory, mapped code and compressed metadata" {
    try checkExtents(false);
}

pub fn checkExtents(comptime benchmark: bool) !void {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const source = @embedFile("../item_slice.zig");
    var entries: [101]extents.Entry = undefined;
    var ids: [100][32]u8 = undefined;
    for (support.fixtures, &ids, 0..) |f, *id, i| {
        entries[i] = .{ .bytes = f.export_slice };
        id.* = extents.hash(f.export_slice);
    }
    entries[100] = .{ .bytes = source, .compress = true };
    try extents.write(gpa, t.io, tmp.dir, "pack", &entries);
    var pack = try extents.open(gpa, t.io, tmp.dir, "pack");
    defer pack.deinit();
    try t.expectEqualStrings(source, pack.lookup(extents.hash(source)) orelse return error.MissingSource);
    try t.expect(pack.lookup(extents.hash("absent")) == null);
    for (support.fixtures, ids) |f, id| {
        const hit = pack.lookup(id) orelse return error.MissingCode;
        try t.expectEqualStrings(f.export_slice, hit);
        try t.expect(@intFromPtr(hit.ptr) % 4096 == 0);
        try t.expect(@intFromPtr(hit.ptr) >= @intFromPtr(pack.mapping.ptr));
        try t.expect(@intFromPtr(hit.ptr) + hit.len <= @intFromPtr(pack.mapping.ptr) + pack.mapping.len);
    }
    if (!benchmark) return;
    var best: u64 = std.math.maxInt(u64);
    for (0..3) |_| {
        const start = support.now();
        for (0..100) |_| for (&ids) |id| {
            const hit = pack.lookup(id) orelse return error.MissingCode;
            std.mem.doNotOptimizeAway(hit.ptr);
        };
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
    const ir = std.mem.asBytes(&lines);
    inline for (.{ @embedFile("../item_slice.zig"), ir }) |src| {
        var out: [src.len + src.len / 255 + 16]u8 = undefined;
        var restored: [src.len]u8 = undefined;
        const start = support.now();
        var n: usize = 0;
        for (0..32) |_| {
            n = extents.compress(src, &out) orelse return error.NoSpace;
            std.mem.doNotOptimizeAway(out[0..n]);
        }
        const ns = support.elapsed(start);
        try extents.decompress(out[0..n], &restored);
        try t.expectEqualStrings(src, &restored);
        std.debug.print("[bench:store] {s} {d}->{d} bytes, {d:.2}x, {d} MB/s\n", .{ if (src.len == ir.len) "IR" else "source", src.len, n, @as(f64, @floatFromInt(src.len)) / @as(f64, @floatFromInt(n)), src.len * 32000 / @max(ns, 1) });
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
    const offset = std.mem.indexOf(u8, data, body) orelse return error.NoPayload;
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
    for (&rows, support.fixtures) |*row, f| row.* = .{ .key = extents.hash(f.item_name), .id = extents.hash(f.export_slice) };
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
    const key = artifact_cache.Key{ .crate_name = "ab", .ver = "1", .content_blake3 = extents.hash("src"), .features_hash = extents.hash("std") };
    try t.expect(try cache.get(key) == null);
    const artifact = @embedFile("../item_slice.zig");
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

test "store live build cache hit, same-mtime edit and corrupt extent repair" {
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try artifact_cache.ArtifactCache.openDir(io, tmp.dir);
    defer dir.close(io);
    const source = try tmp.dir.createFile(io, "main.rs", .{ .read = true });
    defer source.close(io);
    const fixed = std.Io.Timestamp.fromNanoseconds(1_700_000_000_000_000_000);
    try source.writePositionalAll(io, "fn main() -> i32 { util::answer() + 0 }", 0);
    try source.setTimestamps(io, .{ .modify_timestamp = .{ .new = fixed } });
    const original = try source.stat(io);
    try tmp.dir.writeFile(io, .{ .sub_path = "util.rs", .data = "pub fn answer() -> i32 { 7 }" });
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(io, "main.rs", a);
    const util = try tmp.dir.realPathFileAlloc(io, "util.rs", a);
    const out = try std.fs.path.join(a, &.{ std.fs.path.dirname(root).?, "program" });
    const build = @import("../../cli/build_cmd.zig");
    var stats: artifact_cache.Stats = .{};
    const opts: build.BuildOptions = .{ .cache_dir = dir, .cache_stats = &stats, .silent = true, .target = .{ .positional = root }, .out = out, .stats = false, .load = .{ .deps = &.{.{ .name = "util", .path = util }} } };
    var sink = std.Io.Writer.Allocating.init(a);
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expect(stats.hit_ns == null and stats.reused == 0);
    const before = (try dir.statFile(io, journal.log, .{})).size;
    const first = try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024));
    try tmp.dir.deleteFile(io, "program");
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expect(stats.hit_ns != null and stats.preparse_hits == 1);
    try t.expectEqual(before, (try dir.statFile(io, journal.log, .{})).size);
    try t.expectEqualSlices(u8, first, try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024)));
    try t.expectEqual(stats.raw, stats.disk);
    std.debug.print("cache hit {d} ns, {d}/{d} bytes\n", .{ stats.hit_ns.?, stats.disk, stats.raw });
    try source.writePositionalAll(io, "1", "fn main() -> i32 { util::answer() + ".len);
    try source.setTimestamps(io, .{ .modify_timestamp = .{ .new = fixed } });
    const edited = try source.stat(io);
    try t.expectEqual(original.size, edited.size);
    try t.expectEqual(original.mtime, edited.mtime);
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expect(stats.hit_ns == null and stats.preparse_hits == 0 and stats.reused == 1);
    const changed = try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024));
    try t.expect(!std.mem.eql(u8, first, changed));
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expect(stats.hit_ns != null);
    const path = "exec/".* ++ std.fmt.bytesToHex(stats.artifact, .lower);
    try dir.writeFile(io, .{ .sub_path = &path, .data = "corrupt" });
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expect(stats.hit_ns == null and stats.preparse_hits == 0 and stats.reused == 1);
    try t.expectEqualSlices(u8, changed, try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024)));
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expect(stats.hit_ns != null);
    try tmp.dir.writeFile(io, .{ .sub_path = "added.rs", .data = "fn unused() {}" });
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expectEqual(0, stats.preparse_hits);
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expectEqual(1, stats.preparse_hits);
    try tmp.dir.writeFile(io, .{ .sub_path = "second.rs", .data = "fn other() {}" });
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expectEqual(0, stats.preparse_hits);
    try tmp.dir.deleteFile(io, "added.rs");
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expectEqual(0, stats.preparse_hits);
    var release = opts;
    release.release = true;
    inline for (.{ .aarch64_macos, .x86_64_linux, .x86_64_windows }, .{ "\xcf\xfa\xed\xfe", "\x7fELF", "MZ" }) |target, magic| {
        release.build_target = target;
        try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, release));
        try t.expectEqual(0, stats.preparse_hits);
        const cold = try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024));
        try t.expect(std.mem.startsWith(u8, cold, magic));
        try tmp.dir.writeFile(io, .{ .sub_path = "program", .data = "stale" });
        try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, release));
        try t.expectEqual(1, stats.preparse_hits);
        const stored = "exec/".* ++ std.fmt.bytesToHex(stats.artifact, .lower);
        try t.expectEqualSlices(u8, cold, try dir.readFileAlloc(io, &stored, a, .limited(1024 * 1024)));
        try t.expectEqualSlices(u8, cold, try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024)));
        if (@import("builtin").os.tag == .macos) {
            const output_stat = try tmp.dir.statFile(io, "program", .{});
            try t.expect(output_stat.inode != (try dir.statFile(io, &stored, .{})).inode);
            try t.expectEqual(0o755, output_stat.permissions.toMode() & 0o777);
            if (target == .aarch64_macos) {
                const result = try std.process.run(a, io, .{ .argv = &.{ "/usr/bin/codesign", "--verify", "--strict", out } });
                try t.expectEqual(std.process.Child.Term{ .exited = 0 }, result.term);
            }
        }
    }
}

test "store live run restores a JIT image before parsing and executes edited code" {
    const builtin = @import("builtin");
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try artifact_cache.ArtifactCache.openDir(io, tmp.dir);
    defer dir.close(io);
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "fn main() -> i32 { 7 }" });
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const path = try tmp.dir.realPathFileAlloc(io, "main.rs", a);
    var sink = std.Io.Writer.Allocating.init(a);
    const run = @import("../../cli/run_cmd.zig").execute;
    try t.expectEqual(7, try run(gpa, io, .empty, &.{path}, &sink.writer, false, dir));
    try t.expectEqual(7, try run(gpa, io, .empty, &.{ path, "--stats" }, &sink.writer, false, dir));
    try t.expect(std.mem.find(u8, sink.written(), "preparse_hits=1 lex_parse_ms=0.000") != null);
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "fn main() -> i32 { 8 }" });
    try t.expectEqual(8, try run(gpa, io, .empty, &.{path}, &sink.writer, false, dir));
}

test "store live build patches a signed Mach-O after one function edit" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const build = @import("../../cli/build_cmd.zig");
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try artifact_cache.ArtifactCache.openDir(io, tmp.dir);
    defer dir.close(io);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var sink = std.Io.Writer.Allocating.init(a);
    var stats: artifact_cache.Stats = .{};
    const base = try tmp.dir.realPathFileAlloc(io, ".", a);
    const out = try std.fs.path.join(a, &.{ base, "program" });
    const opts: build.BuildOptions = .{
        .cache_dir = dir,
        .cache_stats = &stats,
        .silent = true,
        .target = .{ .positional = try std.fs.path.join(a, &.{ base, "main.rs" }) },
        .out = out,
        .stats = false,
    };
    for ([_]u8{ 41, 42 }) |expected| {
        const program = try std.fmt.allocPrint(a,
            \\#[inline(never)] fn answer() -> i32 {{ {d} }}
            \\fn main() -> i32 {{ answer() }}
        , .{expected});
        try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = program });
        try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
        try t.expectEqual(expected == 42, stats.delta_applied);
        if (expected == 42) try t.expect(stats.dirty_pages > 0 and stats.dirty_pages <= 2);
        const signature = try std.process.run(a, io, .{ .argv = &.{ "/usr/bin/codesign", "--verify", "--strict", out } });
        try t.expectEqual(std.process.Child.Term{ .exited = 0 }, signature.term);
        const run = try std.process.run(a, io, .{ .argv = &.{out} });
        try t.expectEqual(std.process.Child.Term{ .exited = expected }, run.term);
        if (expected == 42) {
            const patched = try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024));
            var clean = opts;
            clean.cache_dir = null;
            try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, clean));
            try t.expectEqualSlices(u8, patched, try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024)));
        }
    }
}

test "store live build reuses one Cargo.lock dependency across a root edit" {
    const build = @import("../../cli/build_cmd.zig");
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try artifact_cache.ArtifactCache.openDir(io, tmp.dir);
    defer dir.close(io);
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.createDirPath(io, ".cargo");
    try tmp.dir.createDirPath(io, "vendor/util-1.0.0/src");
    try tmp.dir.writeFile(io, .{ .sub_path = ".cargo/config.toml", .data =
        \\[source.crates-io]
        \\replace-with = "local"
        \\[source.local]
        \\directory = "vendor"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\version = "1.0.0"
        \\[dependencies]
        \\util = "1"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data =
        \\version = 4
        \\[[package]]
        \\name = "app"
        \\version = "1.0.0"
        \\dependencies = ["util"]
        \\[[package]]
        \\name = "util"
        \\version = "1.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/util-1.0.0/Cargo.toml", .data =
        \\[package]
        \\name = "util"
        \\version = "1.0.0"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/util-1.0.0/src/lib.rs", .data = "pub fn answer() -> i32 { 41 }" });
    const root = "src/main.rs";
    try tmp.dir.writeFile(io, .{ .sub_path = root, .data = "fn main() -> i32 { util::answer() }" });
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var sink = std.Io.Writer.Allocating.init(a);
    var stats: artifact_cache.Stats = .{};
    const opts: build.BuildOptions = .{
        .cache_dir = dir,
        .cache_stats = &stats,
        .silent = true,
        .target = .{ .positional = try tmp.dir.realPathFileAlloc(io, root, a) },
        .out = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(io, ".", a), "program" }),
        .stats = false,
        .load = .{ .resolve_cargo_lock = true },
    };
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expectEqual(0, stats.dep_reused);
    try tmp.dir.writeFile(io, .{ .sub_path = root, .data = "fn main() -> i32 { util::answer() + 1 }" });
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expectEqual(0, stats.preparse_hits);
    try t.expectEqual(1, stats.dep_reused);
}
