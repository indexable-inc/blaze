const std = @import("std");
const os_fast = @import("os_fast.zig");
const item_slice = @import("item_slice.zig");
const item_store = @import("item_store.zig");
const daemon = @import("daemon.zig");
const history = @import("history.zig");
const gpa = std.testing.allocator;
comptime {
    _ = item_slice;
    _ = item_store;
    _ = daemon;
    _ = history;
    if (@import("builtin").os.tag != .windows) _ = @import("history_tests.zig");
}
fn now() std.Io.Clock.Timestamp {
    return std.Io.Clock.Timestamp.now(std.testing.io, .boot);
}
fn elapsed(start: std.Io.Clock.Timestamp) u64 {
    return @intCast(start.durationTo(now()).raw.toNanoseconds());
}

fn sweep(path: []const u8, bytes: []const u8, comptime open: anytype) !void {
    const io = std.testing.io;
    const file = try std.Io.Dir.cwd().openFile(io, path, .{ .mode = .read_write });
    defer file.close(io);
    for (bytes, 0..) |byte, i| {
        for (0..8) |bit| {
            errdefer std.debug.print("byte {d} bit {d}\n", .{ i, bit });
            try file.writePositionalAll(io, &.{byte ^ (@as(u8, 1) << @intCast(bit))}, i);
            if (open(path)) |value| {
                var m = value;
                m.deinit();
                return error.AcceptedCorruption;
            } else |err| switch (err) {
                error.InvalidMagic, error.UnsupportedVersion, error.TruncatedObject, error.CorruptDigest, error.CorruptBounds, error.CorruptHashTable => {},
                else => return err,
            }
        }
        try file.writePositionalAll(io, &.{byte}, i);
    }
    var restored = try open(path);
    restored.deinit();
}

test "item_store: .bzo atomic write, zero-copy mmap read, and fail-closed 1-bit flip sweep" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var store = try item_store.ItemStore.init(gpa, ".zig-cache/tmp/" ++ tmp.sub_path);
    defer store.deinit(gpa);
    const input = item_store.BzoInput{ .code_words = &.{ 42, 123 }, .rodata = "data", .relocs = &.{.{ .offset = 4, .kind = 2, .addend = -7, .target_key = @splat(9) }}, .mode = .release_safe, .compiler_abi = 0xfedcba9876543210 };
    const key = item_store.computeBzoKey(@splat(1), @splat(2), input.mode, input.compiler_abi);
    try store.putBzo(gpa, key, input);
    const m = try store.getBzo(gpa, key);
    try t.expectEqualSlices(u32, input.code_words, m.codeWords());
    try t.expectEqualSlices(item_store.Reloc, input.relocs, m.relocs());
    try t.expectEqualStrings(input.rodata, m.rodata());
    try t.expectEqual(input.mode, m.mode);
    try t.expectEqual(input.compiler_abi, m.compiler_abi);
    const copy = try gpa.dupe(u8, m.mapping);
    defer gpa.free(copy);
    store.evictCache();
    const path = try store.bzoPathAlloc(gpa, key);
    defer gpa.free(path);
    try sweep(path, copy, item_store.openBzoMmapVerified);
}

const fixtures = blk: {
    @setEvalBranchQuota(500000);
    var entries: [100]item_store.ExportEntry = undefined;
    for (&entries, 0..) |*e, i| e.* = .{ .item_name = std.fmt.comptimePrint("item_{d}", .{i}), .sig_hash = @splat(i), .export_slice = std.fmt.comptimePrint("value_{d}", .{i}) };
    break :blk entries;
};

test "item_store: .zbp dep export pack atomic write, zero-copy mmap SoA lookup, and fail-closed 1-bit flip sweep" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const path = ".zig-cache/tmp/" ++ tmp.sub_path ++ "/pack.zbp";
    try item_store.writeZbpAtomic(gpa, path, fixtures[0..64]);
    const copy = blk: {
        var pack = try item_store.openZbpMmapVerified(path);
        defer pack.deinit();
        try t.expectEqual(64, pack.count());
        for (fixtures[0..64]) |e| {
            const hit = pack.lookup(e.item_name) orelse return error.MissingExport;
            try t.expectEqualStrings(e.item_name, hit.item_name);
            try t.expectEqual(e.sig_hash, hit.sig_hash);
            try t.expectEqualStrings(e.export_slice, hit.export_slice);
        }
        try t.expect(pack.lookup("item_64") == null);
        break :blk try gpa.dupe(u8, pack.mapping);
    };
    defer gpa.free(copy);
    try sweep(path, copy, item_store.openZbpMmapVerified);
}

test "item_slice: comments, nested blocks, raw strings, char literals, lifetimes, attributes, all item kinds" {
    const signature = "#[inline]\n#[cfg(test)]\nfn foo<'a: 'b>(x: &'a str) -> &'a str where 'a: 'b";
    const body =
        \\{
        \\    let _ = (r#"fn fake() {}"#, br#"struct Fake;"#, '{', '\'', b'}');
        \\    { if true { return x; } }
        \\    x
        \\}
    ;
    const Case = struct { item_slice.ItemKind, []const u8, []const u8, []const u8 };
    const cases = [_]Case{
        .{ .@"fn", "foo", signature, body },
        .{ .@"struct", "S", "struct S", "{ x: i32 }" },
        .{ .@"enum", "E", "enum E", "{ A, B }" },
        .{ .trait, "T", "trait T", "{ fn f(); }" },
        .{ .impl, "T for S", "impl T for S", "{ fn f() {} }" },
        .{ .@"const", "C", "const C: i32", "= 1;" },
        .{ .static, "V", "static V: i32", "= C;" },
        .{ .type, "Alias", "type Alias", "= S;" },
        .{ .mod, "sub", "mod sub", "{ fn hidden() {} }" },
        .{ .use, "Read", "use std::io::Read;", "" },
        .{ .macro_rules, "m", "macro_rules! m", "{ () => {} }" },
        .{ .macro_call, "m", "m!", "();" },
        .{ .extern_block, "", "extern \"C\"", "{ fn foreign(); }" },
    };
    const src = comptime blk: {
        var s: []const u8 = "#![allow(dead_code)]\n// fn fake() {}\n/* /* fn fake() {} */ */\n";
        for (cases) |c| s = s ++ c[2] ++ " " ++ c[3] ++ "\n";
        break :blk s;
    };
    var sliced = try item_slice.sliceSource(gpa, src);
    defer sliced.deinit(gpa);
    try std.testing.expectEqual(cases.len, sliced.items.items.len);
    for (cases, sliced.items.items) |c, it| {
        try std.testing.expectEqual(c[0], it.kind);
        try std.testing.expectEqualStrings(c[1], it.nameSlice(src));
        try std.testing.expectEqualStrings(c[2], it.sigSlice(src));
        try std.testing.expectEqualStrings(c[3], it.bodySlice(src));
        const full = try std.mem.concat(gpa, u8, &.{ c[2], if (c[3].len == 0) "" else " ", c[3] });
        defer gpa.free(full);
        try std.testing.expectEqualStrings(full, it.fullSlice(src));
    }
    const original = sliced.items.items[0];
    for ([_][]const u8{ signature ++ " { x }", signature ++ ", 'a: 'static " ++ body, "#[cold]\n" ++ signature ++ " " ++ body }, 0..) |edit, i| {
        var changed = try item_slice.sliceSource(gpa, edit);
        defer changed.deinit(gpa);
        const it = changed.items.items[0];
        try std.testing.expectEqual(i == 0, std.mem.eql(u8, &original.sig_hash, &it.sig_hash));
        try std.testing.expectEqual(i != 0, std.mem.eql(u8, &original.body_hash, &it.body_hash));
    }
}

fn sliceMillis(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / 1e6;
}

test "item_slice: live ripgrep 105-file 1-core vs 18-core LPT parallel benchmark and body-edit stability" {
    const root = "/Volumes/Projects/tmp/big-repos/ripgrep";
    const files = try item_slice.discoverRsFiles(gpa, root);
    defer item_slice.freeDiscoveredFiles(gpa, files);
    try std.testing.expectEqual(105, files.len);
    for (files[1..], 0..) |file, i| try std.testing.expect(files[i].size >= file.size);
    const loaded = try item_slice.preloadFiles(gpa, files);
    defer item_slice.freePreloadedFiles(gpa, loaded);
    var pool = try item_slice.WorkerPool.init(gpa, 0);
    defer pool.deinit();
    var start = now();
    var single = try item_slice.slicePreloadedParallel(gpa, loaded, 1);
    const one = sliceMillis(elapsed(start));
    defer single.deinit(gpa);
    var warmup = try pool.slicePreloaded(gpa, loaded);
    warmup.deinit(gpa);
    start = now();
    var parallel = try pool.slicePreloaded(gpa, loaded);
    const multi = sliceMillis(elapsed(start));
    defer parallel.deinit(gpa);
    start = now();
    var disk = try item_slice.sliceDirectoryParallel(gpa, root, 0);
    const cold = sliceMillis(elapsed(start));
    defer disk.deinit(gpa);
    std.debug.print("[bench:ripgrep] files={d} bytes={d} items={d} 1core={d:.3}ms multicore_pool={d:.3}ms multicore_cold_dir={d:.3}ms speedup={d:.2}x\n", .{ files.len, single.total_bytes, single.total_items, one, multi, cold, one / multi });
    try std.testing.expectEqual(files.len, single.files.len);
    for ([_]*const item_slice.DirSliceResult{ &parallel, &disk }) |result| {
        try std.testing.expectEqual(single.total_items, result.total_items);
        try std.testing.expectEqual(single.total_bytes, result.total_bytes);
        try std.testing.expectEqual(single.files.len, result.files.len);
        for (single.files, result.files) |a, b| {
            try std.testing.expectEqualStrings(a.path, b.path);
            try std.testing.expectEqualDeep(a.items.items, b.items.items);
        }
    }
    for (loaded, single.files) |input, file| {
        for (file.items.items, 0..) |it, i| {
            if (it.kind != .@"fn" or std.mem.findScalar(u8, it.bodySlice(input.src), '\n') == null) continue;
            const pos = it.body_start + 1;
            const edited = try std.mem.concat(gpa, u8, &.{ input.src[0..pos], " let _ = 42; ", input.src[pos..] });
            defer gpa.free(edited);
            var after = try item_slice.sliceSource(gpa, edited);
            defer after.deinit(gpa);
            try std.testing.expectEqual(file.items.items.len, after.items.items.len);
            const modified = after.items.items[i];
            try std.testing.expectEqualSlices(u8, &it.sig_hash, &modified.sig_hash);
            try std.testing.expect(!std.mem.eql(u8, &it.body_hash, &modified.body_hash));
            const diff = item_slice.diffSlicedFiles(input.src, file.items.items, edited, after.items.items);
            try std.testing.expectEqual(0, diff.sig_changed);
            try std.testing.expectEqual(1, diff.body_only_changed);
            return;
        }
    }
    return error.NoMultilineFunction;
}

fn countOpenFds() !usize {
    const dir = std.c.opendir("/dev/fd") orelse return error.OpenFdDirectory;
    var count: usize = 0;
    while (std.c.readdir(dir)) |entry| {
        if (std.ascii.isDigit(entry.name[0])) count += 1;
    }
    if (std.c.closedir(dir) != 0) return error.CloseFdDirectory;
    return count;
}

const TimedQuery = struct { response: daemon.Response, rtt_ns: u64 };

fn queryLib(sock: [:0]const u8, wait_for_edit: bool) !TimedQuery {
    const begin = now();
    while (true) {
        const start = now();
        const response = try daemon.Client.queryFile(sock, "lib.rs");
        const rtt_ns = elapsed(start);
        try std.testing.expectEqual(daemon.Status.ok, response.status);
        try std.testing.expectEqual(3, response.total_items);
        if (!wait_for_edit or response.sig_changed_count != 0 or response.body_only_changed_count != 0)
            return .{ .response = response, .rtt_ns = rtt_ns };
        if (elapsed(begin) >= 49 * std.time.ns_per_ms) return error.MissingKqueueEvent;
        try std.Io.sleep(std.testing.io, .fromMilliseconds(1), .boot);
        if (elapsed(begin) >= 50 * std.time.ns_per_ms) return error.MissingKqueueEvent;
    }
}

test "daemon: live kqueue + AF_UNIX warm no-op, 1-fn body edit, 1-fn sig edit, and zero-leak shutdown" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "workspace");
    try tmp.dir.createDirPath(io, "store");
    const workspace = try tmp.dir.realPathFileAlloc(io, "workspace", gpa);
    defer gpa.free(workspace);
    const store_dir = try tmp.dir.realPathFileAlloc(io, "store", gpa);
    defer gpa.free(store_dir);
    var buf: [64]u8 = undefined;
    const sock = try std.fmt.bufPrintSentinel(&buf, "/tmp/extents-d-{s}.sock", .{&tmp.sub_path}, 0);
    defer _ = std.c.unlink(sock.ptr);

    const lib = "workspace/lib.rs";
    const rest = "\nfn second() {}\nfn third() {}\n";
    try tmp.dir.writeFile(io, .{ .sub_path = lib, .data = "fn first(x: i32) -> i64 { x as i64 }" ++ rest });
    try tmp.dir.writeFile(io, .{ .sub_path = "workspace/util.rs", .data = "fn fourth() {}\nfn fifth() {}\n" });

    const before = try countOpenFds();
    {
        const d = try daemon.Daemon.start(gpa, .{ .workspace_dir = workspace, .store_dir = store_dir, .socket_path = sock });
        defer d.stop();
        try std.testing.expectEqual(2, d.watchedFileCount());
        try std.testing.expectEqual(5, d.totalTrackedItems());
        try std.testing.expectEqual(daemon.Status.ok, (try daemon.Client.ping(sock)).status);
        const warm = try queryLib(sock, false);
        try std.testing.expectEqual(0, warm.response.sig_changed_count);
        try std.testing.expectEqual(0, warm.response.body_only_changed_count);

        const changed = ") -> i64 { x as i64 + 1 }" ++ rest;
        try tmp.dir.writeFile(io, .{ .sub_path = lib, .data = "fn first(x: i32" ++ changed });
        const body = try queryLib(sock, true);
        try std.testing.expectEqual(0, body.response.sig_changed_count);
        try std.testing.expectEqual(1, body.response.body_only_changed_count);

        try tmp.dir.writeFile(io, .{ .sub_path = lib, .data = "fn first(x: i16" ++ changed });
        const sig = try queryLib(sock, true);
        try std.testing.expect(sig.response.sig_changed_count >= 1);
        try std.testing.expectEqual(daemon.Status.ok, (try daemon.Client.shutdown(sock)).status);
        std.debug.print("[bench:daemon] warm_noop_rtt={d}us warm_noop_srv={d}us body_edit_rtt={d}us body_edit_srv={d}us\n", .{
            warm.rtt_ns / 1000, warm.response.elapsed_ns / 1000, body.rtt_ns / 1000, body.response.elapsed_ns / 1000,
        });
    }
    try std.testing.expectEqual(before, try countOpenFds());
    try std.testing.expectError(error.FileNotFound, std.Io.Dir.accessAbsolute(io, sock, .{}));
}

test "item_store: live warm lookup latency benchmark (100 .bzo items + 100 .zbp exports)" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = ".zig-cache/tmp/" ++ tmp.sub_path;
    var store = try item_store.ItemStore.init(gpa, root);
    defer store.deinit(gpa);
    var keys: [100]item_store.Hash = undefined;
    var expected: usize = 0;
    for (&keys, fixtures, 0..) |*key, e, i| {
        key.* = item_store.computeBzoKey(e.sig_hash, @splat(1), .jit, 1);
        try store.putBzo(gpa, key.*, .{ .code_words = &.{@intCast(i)}, .rodata = e.item_name, .relocs = &.{} });
        expected += i + e.item_name[e.item_name.len - 1];
    }
    for (keys) |key| _ = try store.getBzo(gpa, key);
    var sum: usize = 0;
    const start = now();
    for (keys) |key| {
        const m = try store.getBzo(gpa, key);
        const data = m.rodata();
        sum += m.codeWords()[0] + data[data.len - 1];
    }
    const bzo = elapsed(start);
    try t.expectEqual(expected, sum);
    const path = root ++ "/warm.zbp";
    try item_store.writeZbpAtomic(gpa, path, &fixtures);
    var pack = try item_store.openZbpMmapVerified(path);
    defer pack.deinit();
    expected = 0;
    for (fixtures) |e| {
        try t.expect(pack.lookup(e.item_name) != null);
        expected += e.sig_hash[0] + e.export_slice.len;
    }
    sum = 0;
    const begin = now();
    for (fixtures) |e| {
        const hit = pack.lookup(e.item_name) orelse return error.MissingExport;
        sum += hit.sig_hash[0] + hit.export_slice.len;
    }
    const zbp = elapsed(begin);
    try t.expectEqual(expected, sum);
    std.debug.print("[bench:store] bzo_100_warm={d}us zbp_100_warm={d}us\n", .{ bzo / 1000, zbp / 1000 });
    if (@import("builtin").mode == .fast) {
        try t.expect(bzo < 50000);
        try t.expect(zbp < 50000);
    }
}

const extents = @import("extents.zig");
const journal = @import("journal.zig");
const artifact_cache = @import("artifact_cache.zig");

test "store extents sorted ValId directory, mapped code and compressed metadata" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const source = @embedFile("item_slice.zig");
    var entries: [101]extents.Entry = undefined;
    var ids: [100][32]u8 = undefined;
    for (fixtures, &ids, 0..) |f, *id, i| {
        entries[i] = .{ .bytes = f.export_slice };
        id.* = extents.hash(f.export_slice);
    }
    entries[100] = .{ .bytes = source, .compress = true };
    try extents.write(gpa, t.io, tmp.dir, "pack", &entries);
    var pack = try extents.open(gpa, t.io, tmp.dir, "pack");
    defer pack.deinit();
    try t.expectEqualStrings(source, pack.lookup(extents.hash(source)) orelse return error.MissingSource);
    try t.expect(pack.lookup(extents.hash("absent")) == null);
    for (fixtures, ids) |f, id| {
        const hit = pack.lookup(id) orelse return error.MissingCode;
        try t.expectEqualStrings(f.export_slice, hit);
        try t.expect(@intFromPtr(hit.ptr) % 4096 == 0);
        try t.expect(@intFromPtr(hit.ptr) >= @intFromPtr(pack.mapping.ptr));
        try t.expect(@intFromPtr(hit.ptr) + hit.len <= @intFromPtr(pack.mapping.ptr) + pack.mapping.len);
    }
    var best: u64 = std.math.maxInt(u64);
    for (0..3) |_| {
        const start = now();
        for (0..100) |_| for (&ids) |id| {
            const hit = pack.lookup(id) orelse return error.MissingCode;
            std.mem.doNotOptimizeAway(hit.ptr);
        };
        best = @min(best, elapsed(start));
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
    inline for (.{ @embedFile("item_slice.zig"), ir }) |src| {
        var out: [src.len + src.len / 255 + 16]u8 = undefined;
        var restored: [src.len]u8 = undefined;
        const start = now();
        var n: usize = 0;
        for (0..32) |_| {
            n = extents.compress(src, &out) orelse return error.NoSpace;
            std.mem.doNotOptimizeAway(out[0..n]);
        }
        const ns = elapsed(start);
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
    for (&rows, fixtures) |*row, f| row.* = .{ .key = extents.hash(f.item_name), .id = extents.hash(f.export_slice) };
    try t.expectEqual(100, try journal.commit(gpa, t.io, tmp.dir, &rows));
    const path = "manifest.journal";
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
        try t.expectEqual(old.id, (try journal.lookup(gpa, t.io, tmp.dir, old.key)).?);
    }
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
    const artifact = @embedFile("item_slice.zig");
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
    const source = try tmp.dir.createFile(io, "main.rs", .{});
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
    const build = @import("../cli/build_cmd.zig");
    var stats: artifact_cache.Stats = .{};
    const opts: build.BuildOptions = .{ .cache_dir = dir, .cache_stats = &stats, .silent = true, .target = .{ .positional = root }, .out = out, .stats = false, .load = .{ .deps = &.{.{ .name = "util", .path = util }} } };
    var sink = std.Io.Writer.Allocating.init(a);
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expect(stats.hit_ns == null and stats.reused == 0);
    const before = (try dir.statFile(io, "manifest.journal", .{})).size;
    const first = try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024));
    try tmp.dir.deleteFile(io, "program");
    try t.expectEqual(0, try build.emitBuild(gpa, io, &sink.writer, opts));
    try t.expect(stats.hit_ns != null and stats.preparse_hits == 1);
    try t.expectEqual(before, (try dir.statFile(io, "manifest.journal", .{})).size);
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
    const run = @import("../cli/run_cmd.zig").execute;
    try t.expectEqual(7, try run(gpa, io, .empty, &.{path}, &sink.writer, false, dir));
    try t.expectEqual(7, try run(gpa, io, .empty, &.{ path, "--stats" }, &sink.writer, false, dir));
    try t.expect(std.mem.find(u8, sink.written(), "preparse_hits=1 lex_parse_ms=0.000") != null);
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "fn main() -> i32 { 8 }" });
    try t.expectEqual(8, try run(gpa, io, .empty, &.{path}, &sink.writer, false, dir));
}

test "store live build patches a signed Mach-O after one function edit" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const build = @import("../cli/build_cmd.zig");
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
    const build = @import("../cli/build_cmd.zig");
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

const splice = @import("ast_splice.zig");

test "ast_splice: 100 functions, canonical identity and single-item edit timings" {
    const t = std.testing;
    var cache = splice.WorkspaceAstCache.init(gpa);
    defer cache.deinit();
    const head = "fn f50(x:i32)->i32 { ";
    const cases = [_]struct { label: []const u8, src: []const u8, expected: @FieldType(splice.EditDelta, "kind") = .unchanged_valid }{
        .{ .label = "seed", .expected = .signature_or_structural, .src = head ++ "let y = x + 1; y }" },
        .{ .label = "comment", .src = head ++ "let y = x + 1; // note\n y }" },
        .{ .label = "original", .src = head ++ "let y = x + 1; y }" },
        .{ .label = "spacing", .src = head ++ "let y=x+1;\ny }" },
        .{ .label = "local", .src = head ++ "let value=x+1;\nvalue }" },
        .{ .label = "param", .src = "fn f50(arg:i32)->i32 { let value=arg+1;\nvalue }" },
        .{ .label = "body", .expected = .body_only_changed, .src = "fn f50(arg:i32)->i32 { let value=arg+2;\nvalue }" },
        .{ .label = "signature", .expected = .signature_or_structural, .src = "fn f50(arg:i64)->i64 { let value=arg+2;\nvalue }" },
        .{ .label = "split", .expected = .signature_or_structural, .src = "fn f50() {} fn added() {}" },
    };
    var canonical: ?splice.FnValId = null;
    for (cases) |case| {
        var buf: [4096]u8 = undefined;
        var w = std.Io.Writer.fixed(&buf);
        for (0..100) |n| {
            if (n == 50) try w.print("{s}\n", .{case.src}) else try w.print("fn f{d}() {{}}\n", .{n});
        }
        const start = now();
        const delta = try cache.applyEdit("example.rs", w.buffered());
        const ns = elapsed(start);
        std.debug.print("[bench:ast_splice] {s} {d}.{d:0>3}us\n", .{ case.label, ns / 1000, ns % 1000 });
        if (case.expected == .signature_or_structural) {
            try t.expectEqual(.signature_or_structural, delta.kind);
        } else {
            try t.expectEqual(1, delta.reparsed_items);
            try t.expectEqual(99, delta.skipped_items);
            const id = delta.fn_id orelse return error.MissingFnValId;
            if (case.expected == .body_only_changed) {
                try t.expectEqual(.body_only_changed, delta.kind);
                try t.expect(!std.meta.eql(canonical.?, id));
            } else {
                try t.expectEqual(.unchanged_valid, delta.kind);
                if (canonical) |expected| try t.expectEqual(expected, id);
                canonical = id;
            }
        }
    }
}

test "ast_splice: alpha-equivalent extent hit, callee, argument and context misses" {
    const t = std.testing;
    var cache = splice.WorkspaceAstCache.init(gpa);
    defer cache.deinit();
    const path = "bindings.rs";
    _ = try cache.applyEdit(path, "fn f(a:i32,b:i32)->i32{left(a,b)}");
    const original = try cache.applyEdit(path, "fn f(a:i32,b:i32)->i32{ left(a,b)}");
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try artifact_cache.ArtifactCache.openDir(t.io, tmp.dir);
    defer dir.close(t.io);
    const blobs = artifact_cache.ArtifactCache{ .a = gpa, .io = t.io, .dir = dir };
    const context = extents.hash("target and dependencies");
    const code = "\x00\x01\x02\xff";
    try blobs.put(splice.blobKey(original.fn_id.?, context), code, false);
    const renamed = try cache.applyEdit(path, "fn f(x:i32,b:i32)->i32{ left(x,b)}");
    const index_key = try cache.persistIndex(path, blobs);
    var index = (try blobs.get(index_key)) orelse return error.MissingIndex;
    defer index.deinit();
    try t.expectEqualSlices(u8, &original.fn_id.?, index.bytes);
    try t.expectEqual(.unchanged_valid, renamed.kind);
    var hit = (try blobs.get(splice.blobKey(renamed.fn_id.?, context))) orelse return error.MissingBlob;
    defer hit.deinit();
    try t.expectEqualStrings(code, hit.bytes);
    try t.expect(try blobs.get(splice.blobKey(renamed.fn_id.?, extents.hash("other target"))) == null);
    const callee = try cache.applyEdit(path, "fn f(x:i32,b:i32)->i32{ right(x,b)}");
    try t.expectEqual(.body_only_changed, callee.kind);
    try t.expect(try blobs.get(splice.blobKey(callee.fn_id.?, context)) == null);
    const order = try cache.applyEdit(path, "fn f(x:i32,b:i32)->i32{ right(b,x)}");
    try t.expectEqual(.body_only_changed, order.kind);
}

const side = @import("../codegen/debug_sidecar.zig");
const debug_files = [_][]const u8{ "main.rs", "lib.rs" };
const debug_rows = [_]side.Row{
    .{ .pc_off = 0, .file_id = 0, .line = 130, .col = 1 },
    .{ .pc_off = 4, .file_id = 1, .line = 2, .col = 130 },
    .{ .pc_off = 132, .file_id = 0, .line = 17, .col = 3 },
};

test "debug sidecar incremental extent, relocatable maps and crash lookup" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const n = 1000;
    const buffers = try gpa.alloc([128]u8, n);
    defer gpa.free(buffers);
    const ranges = try gpa.alloc(side.Range, n);
    defer gpa.free(ranges);
    var records: [n]side.Record = undefined;
    var entries: [n]extents.Entry = undefined;
    for (ranges, 0..) |*range, i| {
        range.* = .{ .base_pc = 0x100004000 + i * 256, .size = 144, .map = .{ .name = if (i % 2 == 0) "even" else "odd", .rows = &debug_rows, .id = extents.hash(std.mem.asBytes(&i)) } };
    }
    var total: usize = 0;
    const start = now();
    for (ranges, buffers, &records, &entries) |range, *buf, *rec, *entry| {
        var w = std.Io.Writer.fixed(buf);
        rec.* = try range.map.encode(&w);
        entry.* = .{ .bytes = w.buffered() };
        total += entry.bytes.len;
    }
    const encode_us = elapsed(start) / 1000;
    try extents.write(gpa, t.io, tmp.dir, "base", &entries);
    var base = try extents.open(gpa, t.io, tmp.dir, "base");
    defer base.deinit();
    var loaded: usize = 0;
    defer for (ranges[0..loaded]) |range| gpa.free(range.map.rows);
    for (ranges, &records) |*range, rec| {
        const decoded = try rec.load(gpa, &base);
        const expected = range.map;
        range.map = decoded;
        loaded += 1;
        try t.expectEqual(expected.id, decoded.id);
        try t.expectEqualStrings(expected.name, decoded.name);
        try t.expectEqualDeep(expected.rows, decoded.rows);
    }
    const index = try side.SidecarIndex.init(&debug_files, ranges);
    try t.expect(index.symbolize(ranges[0].base_pc - 1) == null);
    for (ranges) |range| {
        for (debug_rows, [_]u32{ 3, 131, 143 }) |row, last| {
            for ([_]u32{ row.pc_off, last }) |off| {
                const loc = index.symbolize(range.base_pc + off) orelse return error.NoLocation;
                try t.expectEqualStrings(range.map.name, loc.fn_name);
                try t.expectEqualStrings(debug_files[row.file_id], loc.file);
                try t.expectEqual(row.line, loc.line);
                try t.expectEqual(row.col, loc.col);
            }
        }
        try t.expect(index.symbolize(range.base_pc + range.size) == null);
    }
    const lookup_start = now();
    var sum: u64 = 0;
    for (0..10000) |i| sum += (index.symbolize(ranges[(i * 313) % n].base_pc + 4) orelse return error.NoLocation).line;
    const ns = elapsed(lookup_start) / 10000;
    try t.expectEqual(20000, sum);
    std.debug.print("[debug sidecar] 1000 functions encode_us={d} bytes/fn={d} lookup={d} ns/frame\n", .{ encode_us, total / n, ns });
    // Append a singleton extent. Only the manifest slot for the changed body moves.
    const before = records;
    var edit = ranges[17].map;
    edit.id = extents.hash("changed body");
    edit.rows = debug_rows[0..2];
    var buf: [128]u8 = undefined;
    var writer = std.Io.Writer.fixed(&buf);
    records[17] = try edit.encode(&writer);
    try extents.write(gpa, t.io, tmp.dir, "delta", &.{.{ .bytes = writer.buffered() }});
    var delta = try extents.open(gpa, t.io, tmp.dir, "delta");
    defer delta.deinit();
    const changed = try records[17].load(gpa, &delta);
    defer gpa.free(changed.rows);
    try t.expectEqualDeep(edit.rows, changed.rows);
    for (&records, &before, 0..) |rec, old, i| {
        try t.expectEqual(i != 17, std.mem.eql(u8, &rec.id, &old.id));
        try t.expectEqual(i != 17, std.mem.eql(u8, &rec.digest, &old.digest));
        try t.expect(delta.lookup(old.digest) == null);
    }
}

fn verifyDebugLines(bytes: []const u8, ranges: []const side.Range) !void {
    const t = std.testing;
    var r = std.Io.Reader.fixed(bytes);
    try t.expectEqual(bytes.len - 4, try r.takeInt(u32, .little));
    try t.expectEqualSlices(u8, &.{ 5, 0, 8, 0 }, try r.take(4));
    const header = try r.takeInt(u32, .little);
    const fixed = [_]u8{ 1, 1, 1, 251, 14, 13, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 8, 1, '.', 0, 1, 1, 8, 2 };
    try t.expectEqualSlices(u8, &fixed, try r.take(fixed.len));
    for (debug_files) |file| {
        try t.expectEqualStrings(file, try r.take(file.len));
        try t.expectEqual(0, try r.takeByte());
    }
    try t.expectEqual(header, bytes.len - r.bufferedLen() - 12);
    for (ranges) |range| {
        try t.expectEqualSlices(u8, &.{ 0, 9, 2 }, try r.take(3));
        var pc = try r.takeInt(u64, .little);
        try t.expectEqual(range.base_pc, pc);
        var line: i64 = 1;
        var file: u32 = 1;
        var col: u32 = 0;
        var count: usize = 0;
        while (true) switch (try r.takeByte()) {
            0 => {
                try t.expectEqualSlices(u8, &.{ 1, 1 }, try r.take(2));
                try t.expectEqual(range.base_pc + range.size, pc);
                try t.expectEqual(range.map.rows.len, count);
                break;
            },
            1 => {
                try t.expect(count < range.map.rows.len);
                const expected = range.map.rows[count];
                try t.expectEqual(range.base_pc + expected.pc_off, pc);
                try t.expectEqual(expected.line, line);
                try t.expectEqual(expected.file_id, file);
                try t.expectEqual(expected.col, col);
                count += 1;
            },
            2 => pc = try std.math.add(u64, pc, try r.takeLeb128(u64)),
            3 => line = try std.math.add(i64, line, try r.takeLeb128(i64)),
            4 => file = try r.takeLeb128(u32),
            5 => col = try r.takeLeb128(u32),
            else => return error.InvalidOpcode,
        };
    }
    try t.expectEqual(0, r.bufferedLen());
}

test "debug sidecar DWARF5 and Mach-O dSYM structural verification" {
    const t = std.testing;
    const ranges = [_]side.Range{
        .{ .base_pc = 0x100004000, .size = 144, .map = .{ .id = extents.hash("a"), .name = "alpha", .rows = &debug_rows } },
        .{ .base_pc = 0x100004100, .size = 160, .map = .{ .id = extents.hash("b"), .name = "beta", .rows = &debug_rows } },
    };
    const index = try side.SidecarIndex.init(&debug_files, &ranges);
    const dwarf = try side.emitDwarf5Sidecar(gpa, index);
    defer gpa.free(dwarf.line);
    defer gpa.free(dwarf.info);
    try verifyDebugLines(dwarf.line, &ranges);
    const uuid = "0123456789abcdef".*;
    const macho = try side.emitDsymMacho(gpa, uuid, index);
    defer gpa.free(macho);
    var r = std.Io.Reader.fixed(macho);
    for ([_]u32{ 0xfeedfacf, 0x0100000c, 0, 10, 2, 24 + 72 + 3 * 80 }) |value| try t.expectEqual(value, try r.takeInt(u32, .little));
    _ = try r.take(8);
    for ([_]u32{ 0x1b, 24 }) |value| try t.expectEqual(value, try r.takeInt(u32, .little));
    try t.expectEqualSlices(u8, &uuid, try r.take(16));
    try t.expectEqual(0x19, try r.takeInt(u32, .little));
    try t.expectEqual(72 + 3 * 80, try r.takeInt(u32, .little));
    const segment = "__DWARF\x00\x00\x00\x00\x00\x00\x00\x00\x00";
    try t.expectEqualStrings(segment, try r.take(16));
    _ = try r.take(16);
    const offset = try r.takeInt(u64, .little);
    const size = try r.takeInt(u64, .little);
    try t.expect(offset >= 368 and offset <= macho.len and size <= macho.len - offset);
    _ = try r.take(8);
    try t.expectEqual(3, try r.takeInt(u32, .little));
    _ = try r.take(4);
    var last = offset;
    for ([_][]const u8{ "__debug_line", "__debug_info", "__debug_abbrev" }, [_][]const u8{ dwarf.line, dwarf.info, dwarf.abbrev }) |name, data| {
        try t.expectEqualStrings(name, std.mem.sliceTo(try r.take(16), 0));
        try t.expectEqualStrings(segment, try r.take(16));
        _ = try r.take(8);
        try t.expectEqual(data.len, try r.takeInt(u64, .little));
        const at = try r.takeInt(u32, .little);
        try t.expect(at >= last and at <= offset + size and data.len <= offset + size - at);
        try t.expectEqualSlices(u8, data, macho[at..][0..data.len]);
        last = at + data.len;
        _ = try r.take(28);
    }
}

test "debug sidecar rejects invalid ranges, stale handles and truncated records" {
    const t = std.testing;
    const id = extents.hash("body");
    var range = side.Range{ .base_pc = 128, .size = 144, .map = .{ .id = id, .name = "f", .rows = &debug_rows } };
    try t.expectError(error.Overlap, side.SidecarIndex.init(&debug_files, &.{ range, range }));
    try t.expectError(error.InvalidRow, side.SidecarIndex.init(debug_files[0..1], &.{range}));
    range.base_pc = std.math.maxInt(u64);
    try t.expectError(error.Overflow, side.SidecarIndex.init(&debug_files, &.{range}));
    var buf: [128]u8 = undefined;
    var w = std.Io.Writer.fixed(&buf);
    var rec = try range.map.encode(&w);
    const truncated = w.buffered()[0 .. w.end - 1];
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try extents.write(gpa, t.io, tmp.dir, "partial", &.{.{ .bytes = truncated }});
    var pack = try extents.open(gpa, t.io, tmp.dir, "partial");
    defer pack.deinit();
    try t.expectError(error.MissingRecord, rec.load(gpa, &pack));
    rec.digest = extents.hash(truncated);
    rec.id = extents.hash("other");
    try t.expectError(error.WrongRecord, rec.load(gpa, &pack));
    rec.id = id;
    try t.expectError(error.EndOfStream, rec.load(gpa, &pack));
}

test "registry dep pack survives workspace GC and serves a cold second workspace" {
    const t = std.testing;
    var home = t.tmpDir(.{});
    defer home.cleanup();
    const key = registry.Key{ .crate_name = "serde", .version = "1.0.0", .source_blake3 = extents.hash("source"), .features_hash = extents.hash("std"), .target_triple = "aarch64-apple-darwin" };
    var digest: item_store.Hash = undefined;
    {
        var scope = try registry.Registry.open(gpa, t.io, home.dir);
        defer scope.close();
        try t.expect(try scope.get(key) == null);
        var entries = fixtures;
        entries[0] = .{ .item_name = "@blaze.inputs", .sig_hash = key.valId(), .export_slice = "\x00" };
        var wrong = key;
        wrong.features_hash = extents.hash("alloc");
        try t.expectError(error.DepPackChanged, scope.publish(gpa, wrong, entries[0..64]));
        var pack = try scope.publish(gpa, key, entries[0..64]);
        defer pack.deinit();
        digest = extents.hash(pack.owner.bytes);
        var local = artifact_cache.ArtifactCache{ .a = gpa, .io = t.io, .dir = try artifact_cache.ArtifactCache.openDir(t.io, home.dir) };
        defer local.dir.close(t.io);
        try local.put(.{ .crate_name = key.crate_name, .ver = key.version, .content_blake3 = key.source_blake3, .features_hash = key.features_hash }, pack.owner.bytes, false);
    }
    try home.dir.deleteTree(t.io, ".blaze/store/extents");
    var scope = try registry.Registry.open(gpa, t.io, home.dir);
    defer scope.close();
    const start = now();
    var hit = try scope.get(key) orelse return error.MissingPack;
    defer hit.deinit();
    std.debug.print("[bench:store] cold registry lookup {d} us\n", .{elapsed(start) / 1000});
    try t.expectEqual(digest, extents.hash(hit.owner.bytes));
    var changed = key;
    changed.target_triple = "x86_64-unknown-linux-gnu";
    try t.expect(try scope.get(changed) == null);
}

fn median(samples: []u64) u64 {
    std.mem.sortUnstable(u64, samples, {}, std.sort.asc(u64));
    return samples[samples.len / 2];
}

test "hardware floor signed Mach-O 4.4 MB" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const macho = @import("../codegen/macho.zig");
    const io = std.testing.io;
    var module: @import("../codegen/aarch64.zig").CompiledModule = .{ .code_words = 1_100_000 };
    defer module.deinit(gpa);
    try module.fn_byte_offsets.append(gpa, 0);
    try module.words.resize(gpa, module.code_words);
    for (module.words.items, 0..) |*word, i| word.* = 0x52800000 | (@as(u32, @intCast(i % 65536)) << 5);
    module.words.items[module.code_words - 1] = 0xd65f03c0;
    const a = std.heap.smp_allocator;
    const reference = try macho.emitExecutable(a, &module, 0, "bench");
    defer a.free(reference);
    // Digest of the entire fixture emitted by the original eight-worker signer.
    try std.testing.expectEqualStrings("381ab9098bc2d04348e77df57dfb3b5ba495170e382edcb445a745f4ba857d32", &std.fmt.bytesToHex(@import("extents.zig").hash(reference), .lower));
    var samples: [if (builtin.mode == .fast) 31 else 1]u64 = undefined;
    for (&samples) |*ns| {
        const start = now();
        const image = try macho.emitExecutable(a, &module, 0, "bench");
        ns.* = elapsed(start);
        defer a.free(image);
        try std.testing.expectEqualSlices(u8, reference, image);
    }
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "bench", .data = reference });
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const path = try tmp.dir.realPathFileAlloc(io, "bench", arena.allocator());
    const result = try std.process.run(arena.allocator(), io, .{ .argv = &.{ "/usr/bin/codesign", "--verify", "--strict", path } });
    try std.testing.expectEqual(std.process.Child.Term{ .exited = 0 }, result.term);
    if (builtin.mode == .fast) {
        const ns: f64 = @floatFromInt(median(&samples));
        std.debug.print("Mach-O {d} bytes median {d:.4} ms {d:.3} GB/s\n", .{ reference.len, ns / 1e6, @as(f64, @floatFromInt(reference.len)) / ns });
        try std.testing.expect(ns < 2_500_000);
    }
}

test "hardware floor parallel manifest stats and kqueue invalidation" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const fp = @import("exec.zig").Fingerprints;
    const t = std.testing;
    const io = t.io;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(io, ".", a);
    const sock = try std.fmt.allocPrint(a, ".zig-cache/tmp/{s}/sock", .{tmp.sub_path});
    const names = try a.alloc([]const u8, 1000);
    for (names, 0..) |*name, i| {
        const leaf = try std.fmt.allocPrint(a, "f{d}.rs", .{i});
        try tmp.dir.writeFile(io, .{ .sub_path = leaf, .data = "fn f(){1}" });
        name.* = try std.fs.path.join(a, &.{ dir, leaf });
    }
    const server = try daemon.Daemon.start(std.heap.smp_allocator, .{ .workspace_dir = dir, .store_dir = dir, .socket_path = sock });
    defer server.stop();
    const started = std.Io.Timestamp.now(io, .real).nanoseconds;
    const manifest = try fp.capture(a, io, names, &.{dir}, &.{}, started) orelse return error.UnstableInput;
    // Advance only the age cutoff. All filesystem metadata and syscall
    // timings come from the live fixture, including the same-second miss.
    const mature = started + 2 * std.time.ns_per_s;
    const file = try tmp.dir.openFile(io, "f999.rs", .{ .mode = .read_write });
    defer file.close(io);
    const stamp = (try file.stat(io)).mtime;
    try t.expect(!try fp.valid(a, io, manifest, stamp.nanoseconds));
    try t.expect(!try fp.valid(a, io, manifest[0 .. manifest.len - 1], mature));
    var samples: [if (builtin.mode == .fast) 31 else 1]u64 = undefined;
    for (&samples) |*ns| {
        const start = now();
        const valid = try fp.valid(std.heap.smp_allocator, io, manifest, mature);
        ns.* = elapsed(start);
        try t.expect(valid);
    }
    const stat_ns = median(&samples);
    const roots = try std.fmt.allocPrint(a, "{s}\x00", .{dir});
    const index: [32]u8 = @splat(1);
    const baseline = try daemon.Client.root(sock, index, roots) orelse return error.MissingDigest;
    for (&samples) |*ns| {
        const start = now();
        const digest = try daemon.Client.root(sock, index, roots) orelse return error.MissingDigest;
        ns.* = elapsed(start);
        try t.expectEqual(baseline, digest);
    }
    const socket_ns = median(&samples);
    try file.setTimestamps(io, .{ .modify_timestamp = .{ .new = .{ .nanoseconds = stamp.nanoseconds - std.time.ns_per_s } } });
    try t.expect(!try fp.valid(a, io, manifest, mature));
    try file.writePositionalAll(io, "2", "fn f(){".len);
    try file.setTimestamps(io, .{ .modify_timestamp = .{ .new = stamp } });
    try t.expect(!try fp.valid(a, io, manifest, mature));
    const edited = try daemon.Client.root(sock, index, roots) orelse return error.MissingDigest;
    try t.expect(!std.mem.eql(u8, &baseline, &edited));
    try tmp.dir.writeFile(io, .{ .sub_path = "new.rs", .data = "fn added(){}" });
    const added = try daemon.Client.root(sock, index, roots) orelse return error.MissingDigest;
    try t.expect(!std.mem.eql(u8, &edited, &added));
    if (builtin.mode == .fast) {
        std.debug.print("1000 files median {d} ns, clean root socket median {d} ns\n", .{ stat_ns, socket_ns });
        try t.expect(stat_ns < 1_500_000);
        try t.expect(socket_ns < 250_000);
    }
}

test "hardware floor disconnected CLI and watched inventories agree" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDir(io, "src", .default_dir);
    try tmp.dir.writeFile(io, .{ .sub_path = "src/a.rs", .data = "fn a(){1}" });
    const src = try tmp.dir.realPathFileAlloc(io, "src", a);
    const socket = try std.fmt.allocPrint(a, ".zig-cache/tmp/{s}/daemon.sock", .{tmp.sub_path});
    const roots = try std.fmt.allocPrint(a, "{s}\x00", .{src});
    const index: [32]u8 = @splat(3);
    const base = try daemon.Client.root(socket, index, roots) orelse return error.MissingDigest;
    const file = try tmp.dir.openFile(io, "src/a.rs", .{ .mode = .read_write });
    defer file.close(io);
    const stamp = (try file.stat(io)).mtime;
    try file.writePositionalAll(io, "2", "fn a(){".len);
    try file.setTimestamps(io, .{ .modify_timestamp = .{ .new = stamp } });
    const edit = try daemon.Client.root(socket, index, roots) orelse return error.MissingDigest;
    try t.expect(!std.mem.eql(u8, &base, &edit));
    try tmp.dir.writeFile(io, .{ .sub_path = "src/new.rs", .data = "fn b(){}" });
    const added = try daemon.Client.root(socket, index, roots) orelse return error.MissingDigest;
    try t.expect(!std.mem.eql(u8, &edit, &added));
    const server = try daemon.Daemon.start(gpa, .{ .workspace_dir = src, .store_dir = src, .socket_path = socket });
    defer server.stop();
    try t.expectEqual(added, try daemon.Client.root(socket, index, roots) orelse return error.MissingDigest);
}

const gc = @import("gc.zig");

fn gcEntry(index: u16) gc.Entry {
    var key: [32]u8 = @splat(0);
    std.mem.writeInt(u16, key[0..2], index, .big);
    return .{
        .key = key,
        .size_bytes = 4096,
        .rebuild_cost_us = 1,
        .last_access_sec = 500,
        .created_sec = 100,
        .hits = 1,
        .pinned = false,
        .tier = .probation_1hit,
    };
}

const roomy: gc.Volume = .{ .total = 100_000_000, .free = 90_000_000 };

test "store gc: 500 one-hit scans lose to protected stdlib even with greater rebuild cost" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    var entries: [503]gc.Entry = undefined;
    for (&entries, 0..) |*entry, i| {
        entry.* = gcEntry(@intCast(i));
        if (i < 3) {
            entry.hits = 20;
            entry.tier = .main_protected;
        } else entry.rebuild_cost_us = 3;
    }
    const result = try gc.plan(arena.allocator(), &entries, 1000, roomy, .{ .max_bytes = 4 * 4096, .reserve_free = 0 });
    try t.expectEqual(500, result.victims.len);
    for (result.victims, 3..) |victim, expected| try t.expectEqual(expected, victim);
}

test "store gc: cost per byte and immutable pins survive forced pressure" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    var entries: [6]gc.Entry = undefined;
    for (&entries, 0..) |*entry, i| entry.* = gcEntry(@intCast(i));
    entries[0].size_bytes *= 32;
    entries[1].rebuild_cost_us = 1000;
    const cfg: gc.Config = .{ .half_life_secs = 500 };
    try t.expectEqual(@as(f64, 0.125 * 1000 / 4096.0), entries[1].value(1000, cfg));
    entries[1].size_bytes = 1;
    try t.expectEqual(@as(f64, 0.25 * 1000 / 4096.0), entries[1].value(500, cfg));
    entries[1].size_bytes = 4096;
    entries[2].pinned = true;
    entries[3].tier = .toolchain_pin;
    entries[4].tier = .active_lease;
    entries[5].created_sec = 999;
    entries[5].last_access_sec = 999;
    const weighted = try gc.plan(arena.allocator(), &entries, 1000, roomy, .{ .max_bytes = 8 * 4096, .reserve_free = 0 });
    try t.expectEqualSlices(usize, &.{0}, weighted.victims);
    const forced = try gc.plan(arena.allocator(), &entries, 1000, roomy, .{ .max_bytes = 1, .reserve_free = 0 });
    try t.expectEqualSlices(usize, &.{ 0, 1 }, forced.victims);
    try t.expectEqual(4 * 4096, forced.report.pinned_bytes);
}

test "store gc: high water is inclusive, draining stops at low water, free space contracts budget" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const unit = 1024 * 1024 * 1024;
    var entries: [19]gc.Entry = undefined;
    for (&entries, 0..) |*entry, i| {
        entry.* = gcEntry(@intCast(i));
        entry.size_bytes = unit;
    }
    var cfg: gc.Config = .{ .max_bytes = 20 * unit, .reserve_free = 10 * unit };
    const volume: gc.Volume = .{ .total = 200 * unit, .free = 80 * unit };
    const automatic = gc.pressure(19 * unit, volume, .{});
    try t.expectEqual(30 * unit, automatic.max_bytes);
    try t.expectEqual(10 * unit, automatic.reserve_free);
    for (15..19) |count| {
        const idle = try gc.plan(a, entries[0..count], 1000, volume, cfg);
        try t.expect(!idle.report.triggered);
        try t.expectEqual(0, idle.victims.len);
    }
    const full = try gc.plan(a, &entries, 1000, volume, cfg);
    try t.expect(full.report.triggered);
    try t.expectEqual(4 * unit, full.report.reclaimed_bytes);
    try t.expectEqual(full.report.low_water, full.report.used_store - full.report.reclaimed_bytes);
    const tight: gc.Volume = .{ .total = volume.total, .free = 7 * unit };
    const pressure = try gc.plan(a, &entries, 1000, tight, cfg);
    try t.expectEqual(16 * unit, pressure.report.effective_budget);
    try t.expectEqual(7 * unit, pressure.report.reclaimed_bytes);
    cfg.mode = .off;
    const off = try gc.plan(a, &entries, 1000, tight, cfg);
    try t.expectEqual(0, off.victims.len);
}

test "store gc: lease, dry run, stale PID and live sweep preserve toolchains and unrelated paths" {
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    const cfg: gc.Config = .{ .max_bytes = 1, .reserve_free = 0, .min_age_secs = 0 };
    const targets = [_][]const u8{ "cache", "registry", "items", "certs" };
    inline for (targets ++ [_][]const u8{ "toolchains", "unrelated" }) |tree| {
        try tmp.dir.createDirPath(io, tree ++ "/nested");
        try tmp.dir.writeFile(io, .{ .sub_path = tree ++ "/nested/object", .data = "data" });
    }
    var lease = try gc.Lease.acquire(io, tmp.dir);
    const busy = try gc.run(a, io, root, cfg, .live);
    try t.expectEqual(0, busy.reclaimed_entries);
    try lease.release(io, tmp.dir);
    if (@import("builtin").os.tag != .windows)
        try tmp.dir.writeFile(io, .{ .sub_path = ".gc-leases/2147483647-1", .data = "" });
    const preview = try gc.run(a, io, root, cfg, .dry_run);
    try t.expectEqual(4, preview.reclaimed_entries);
    try t.expectEqual(16, preview.reclaimed_bytes);
    inline for (targets) |tree| try tmp.dir.access(io, tree ++ "/nested/object", .{});
    if (@import("builtin").os.tag != .windows) try tmp.dir.access(io, ".gc-leases/2147483647-1", .{});
    const swept = try gc.run(a, io, root, cfg, .live);
    try t.expectEqual(preview.reclaimed_bytes, swept.reclaimed_bytes);
    try t.expectEqual(preview.reclaimed_entries, swept.reclaimed_entries);
    inline for (targets) |tree| try t.expectError(error.FileNotFound, tmp.dir.access(io, tree ++ "/nested", .{}));
    try tmp.dir.access(io, "toolchains/nested/object", .{});
    try tmp.dir.access(io, "unrelated/nested/object", .{});
    if (@import("builtin").os.tag != .windows) try t.expectError(error.FileNotFound, tmp.dir.access(io, ".gc-leases/2147483647-1", .{}));
    const replay = try gc.run(a, io, root, cfg, .live);
    try t.expectEqual(0, replay.reclaimed_entries);
}

test "store gc: environment and flag units and mode" {
    const cli = @import("../cli/store_cmd.zig");
    try std.testing.expectEqual(32 << 30, try cli.parseBytes("32G"));
    try std.testing.expectEqual(512 << 20, try cli.parseBytes("512M"));
    try std.testing.expectEqual(501, try cli.parseBytes("501"));
    try std.testing.expectEqual(gc.Mode.off, try cli.parseMode("off"));
    try std.testing.expectEqual(gc.Mode.auto, try cli.parseMode("auto"));
    try std.testing.expectError(error.InvalidValue, cli.parseMode("no"));
    try std.testing.expectError(error.InvalidValue, cli.parseBytes("18446744073709551615G"));
    if (@import("builtin").os.tag == .windows) return;
    const env: std.process.Environ = .{ .block = .{ .slice = &.{
        "BLAZE_STORE_MAX_BYTES=32G",   "BLAZE_STORE_RESERVE_FREE_BYTES=10G",
        "BLAZE_STORE_MIN_AGE_SECS=42", "BLAZE_STORE_GC=off",
    } } };
    const status = try cli.StoreOptions.parse(env, &.{ "status", "--json" });
    try std.testing.expect(status.status and status.json);
    try std.testing.expectEqual(gc.Mode.off, status.config.mode);
    try std.testing.expectEqual(32 << 30, status.config.max_bytes.?);
    try std.testing.expectEqual(10 << 30, status.config.reserve_free.?);
    try std.testing.expectEqual(42, status.config.min_age_secs);
    const override = try cli.StoreOptions.parse(env, &.{ "gc", "--dry-run", "--max-bytes=512M", "--reserve-free=0", "--min-age=2" });
    try std.testing.expect(override.dry_run);
    try std.testing.expectEqual(512 << 20, override.config.max_bytes.?);
    try std.testing.expectEqual(0, override.config.reserve_free.?);
    try std.testing.expectEqual(2, override.config.min_age_secs);
}

test "store gc: slices revalidate a late lease, replacement and manifest" {
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.openDir(io, ".", .{ .iterate = true });
    defer root.close(io);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const cfg: gc.Config = .{ .max_bytes = 0, .reserve_free = 0, .min_age_secs = 0 };
    try root.createDirPath(io, "cache");
    try root.writeFile(io, .{ .sub_path = "cache/blob", .data = "old" });
    var collector = try gc.Sweep.prepare(arena.allocator(), io, root, cfg, .live);
    try t.expect(!try collector.step(0));
    const lease = try gc.Lease.acquire(io, root);
    try t.expect(try collector.step(null));
    try t.expectEqual(0, collector.report.reclaimed_entries);
    try lease.release(io, root);
    collector = try gc.Sweep.prepare(arena.allocator(), io, root, cfg, .live);
    try root.writeFile(io, .{ .sub_path = "cache/blob", .data = "replacement" });
    try t.expect(try collector.step(null));
    try t.expectEqual(0, collector.report.reclaimed_entries);
    collector = try gc.Sweep.prepare(arena.allocator(), io, root, cfg, .live);
    try root.writeFile(io, .{ .sub_path = "cache/manifest.head", .data = "protected" });
    try t.expect(try collector.step(null));
    try t.expectEqual(0, collector.report.reclaimed_entries);
    const status = try gc.Sweep.prepare(arena.allocator(), io, root, cfg, .status);
    try t.expectEqual(20, status.report.pinned_bytes);
    try root.access(io, "cache/blob", .{});
}

const toolchain = @import("toolchain.zig");

test "toolchain: compare numeric releases and canaries, ignore build metadata" {
    const newer = toolchain.isNewerVersion;
    try std.testing.expect(newer("0.20261221.3", "0.20261221.1"));
    try std.testing.expect(newer("0.2.0", "0.1.9"));
    try std.testing.expect(newer("0.20261221.10", "0.20261221.2"));
    try std.testing.expect(newer("0.20261222.1", "0.20261221.99"));
    try std.testing.expect(newer("1.0.0", "1.0.0-rc.1"));
    try std.testing.expect(!newer("1.0.0+local", "1.0.0"));
    try std.testing.expect(!newer("0.20261221.2", "0.20261221.10"));
    try std.testing.expect(!newer("0.2.0", "0.2.0"));
    try std.testing.expect(!newer("9.9.bad", "0.2.0"));
}

test "toolchain: update_state exact round trip, torn writes, bit flips and four-hour boundary" {
    const t = std.testing;
    const State = toolchain.UpdateState;
    const latest = "0.20261221.10";
    var state: State = .{
        .checked_epoch_sec = 1_797_900_000,
        .notified_epoch_sec = 1_797_900_123,
        .flags = 1,
        .latest_len = latest.len,
        .etag = "0123456789abcdef".*,
    };
    @memcpy(state.latest_ver[0..latest.len], latest);
    const bytes = state.encode();
    try t.expectEqual(64, bytes.len);
    try t.expectEqualStrings("BZUP", bytes[0..4]);
    try t.expectEqualDeep(state, try State.decode(&bytes));
    for (0..bytes.len) |i| {
        if (State.decode(bytes[0..i])) |_| return error.AcceptedTornWrite else |_| {}
        for (0..8) |bit| {
            var corrupt = bytes;
            corrupt[i] ^= @as(u8, 1) << @intCast(bit);
            if (State.decode(&corrupt)) |_| return error.AcceptedCorruption else |_| {}
        }
    }
    try t.expect(!state.stale(state.checked_epoch_sec + 14400));
    try t.expect(state.stale(state.checked_epoch_sec + 14401));
    state.notified_epoch_sec = std.math.maxInt(u64);
    state.latest_ver = "0.20261221.10+0123456789".*;
    state.latest_len = 24;
    const tag = "\"000102030405060708090a0b0c0d0e0f\"";
    state.setTag(tag);
    const full = try State.decode(&state.encode());
    try t.expectEqualDeep(state, full);
    const restored = try full.getTag(gpa);
    defer gpa.free(restored);
    try t.expectEqualStrings(tag, restored);
}

test "toolchain: suppress update hints independently for CI, JSON and explicit opt-out" {
    const disabled = toolchain.disabled;
    try std.testing.expect(!disabled(null, false, false));
    try std.testing.expect(!disabled("0", false, false));
    try std.testing.expect(disabled("1", false, false));
    try std.testing.expect(disabled(null, true, false));
    try std.testing.expect(disabled(null, false, true));
}

test "toolchain: immutable local installs, activation, rollback, nested pin and GC" {
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const base = try tmp.dir.realPathFileAlloc(io, ".", a);
    var s: toolchain.Store = .{
        .a = a,
        .io = io,
        .root = try std.fs.path.join(a, &.{ base, "store" }),
        .bin = try std.fs.path.join(a, &.{ base, "bin" }),
        .env = .empty,
    };
    const versions = [_][]const u8{ "0.20261221.1", "0.20261221.2" };
    const binaries = [_][]const u8{ "#!/bin/sh\necho one\n", "#!/bin/sh\necho two\n" };
    try t.expectError(error.DigestMismatch, s.install(versions[0], binaries[0], &@as([64]u8, @splat('0'))));
    var names: [2][]const u8 = undefined;
    for ([_]usize{ 1, 0 }) |i| {
        var digest: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(binaries[i], &digest, .{});
        const hex = std.fmt.bytesToHex(digest, .lower);
        const entry = try s.install(versions[i], binaries[i], &hex);
        names[i] = try std.fmt.allocPrint(a, "{s}-{s}", .{ versions[i], hex[0..12] });
        try t.expectEqualStrings(names[i], entry.name);
        try t.expectEqualStrings(&hex, entry.hash);
        const dir = try std.fs.path.join(a, &.{ s.root, "toolchains", entry.name });
        try std.Io.Dir.accessAbsolute(io, try std.fs.path.join(a, &.{ dir, "manifest.json" }), .{});
        const again = try s.install(versions[i], binaries[i], null);
        try t.expectEqualStrings(entry.name, again.name);
    }
    try tmp.dir.createDirPath(io, "project/src/nested");
    const project = try tmp.dir.realPathFileAlloc(io, "project", a);
    const nested = try tmp.dir.realPathFileAlloc(io, "project/src/nested", a);
    for ([_][]const u8{ "workspace", "package" }) |section| {
        const cargo = try std.fmt.allocPrint(a, "[package]\ntoolchain = \"9.9.9\"\n[{s}.metadata.blaze]\ntoolchain = \"{s}\"\n", .{ section, versions[1] });
        try tmp.dir.writeFile(io, .{ .sub_path = "project/Cargo.toml", .data = cargo });
        try t.expectEqualStrings(versions[1], (try s.resolveProjectPin(nested)) orelse return error.MissingCargoPin);
    }
    try tmp.dir.deleteFile(io, "project/Cargo.toml");
    try tmp.dir.writeFile(io, .{ .sub_path = "project/blaze.toml", .data = "toolchain = \"0.20261221.2\"\n" });
    try t.expectEqualStrings(versions[1], (try s.resolveProjectPin(nested)) orelse return error.MissingBlazePin);
    try tmp.dir.deleteFile(io, "project/blaze.toml");
    try s.writePin(project, versions[0]);
    try t.expectEqualStrings(versions[0], (try s.resolveProjectPin(nested)) orelse return error.MissingPin);

    for ([_]usize{ 0, 1, 0 }) |i| {
        try s.use(versions[i], false);
        const entries = try s.list();
        try t.expectEqual(2, entries.len);
        for (entries, 0..) |entry, j| {
            try t.expectEqualStrings(names[j], entry.name);
            try t.expectEqual(j == i, entry.active);
            try t.expectEqual(binaries[j].len, entry.size);
        }
        if (@import("builtin").os.tag != .windows) {
            var buf: [std.Io.Dir.max_path_bytes]u8 = undefined;
            const n = try tmp.dir.readLink(io, "bin/blaze", &buf);
            try t.expectEqualStrings(try std.fs.path.join(a, &.{ s.root, "toolchains", names[i], "blaze" }), buf[0..n]);
            try t.expectEqualStrings(binaries[i], try tmp.dir.readFileAlloc(io, "bin/blaze", a, .limited(128)));
        }
    }
    // Replace a published file with different bytes of the same size. A
    // failed activation must leave the previous symlink intact.
    const bad = try std.fs.path.join(a, &.{ s.root, "toolchains", names[1], "blaze" });
    try std.Io.Dir.cwd().deleteFile(io, bad);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = bad, .data = binaries[0] });
    try t.expectError(error.DigestMismatch, s.use(versions[1], false));
    try t.expectEqual(1, try s.gc());
    const remaining = try s.list();
    try t.expectEqual(1, remaining.len);
    try t.expect(remaining[0].active);
    try t.expectEqualStrings(names[0], remaining[0].name);
}

test "toolchain: warm update hint and rollback cost" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    const store_arg = try std.fmt.allocPrintSentinel(a, "BLAZE_STORE_DIR={s}", .{root}, 0);
    const env: std.process.Environ = .{ .block = .{ .slice = &.{store_arg.ptr} } };
    const state: toolchain.UpdateState = .{
        .checked_epoch_sec = @intCast(std.Io.Timestamp.now(io, .real).toSeconds()),
        .latest_len = 5,
        .latest_ver = "1.2.3".* ++ @as([19]u8, @splat(0)),
    };
    try tmp.dir.writeFile(io, .{ .sub_path = "update_state.bin", .data = &state.encode() });
    var samples: [31]u64 = undefined;
    for (&samples) |*ns| {
        const start = now();
        toolchain.checkUpdateHint(gpa, io, env, "1.2.3", false);
        ns.* = elapsed(start);
    }
    const hint_ns = median(&samples);
    var buf: [65]u8 = undefined;
    try std.testing.expectEqualSlices(u8, &state.encode(), try tmp.dir.readFile(io, "update_state.bin", &buf));
    const s: toolchain.Store = .{ .a = a, .io = io, .env = env, .root = root, .bin = root };
    _ = try s.install("1.2.3", "one", null);
    _ = try s.install("1.2.4", "two", null);
    for (&samples, 0..) |*ns, i| {
        const start = now();
        try s.use(if (i % 2 == 0) "1.2.3" else "1.2.4", false);
        ns.* = elapsed(start);
    }
    std.debug.print("[bench:toolchain] median hint {d} ns, use {d} ns\n", .{ hint_ns, median(&samples) });
}

const env_index = @import("env_index.zig");
const fn_delta = @import("fn_delta.zig");

test "env.index sorted mapped lookup and checksum" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const entries = try a.alloc(env_index.Entry, 4096);
    for (entries, 0..) |*e, i| e.* = .{ .tool_name = try std.fmt.allocPrint(a, "tool-{d}", .{entries.len - i}), .store_path = "/store/bin/tool", .blake3 = @splat(9), .exec_mode = .sfi_hostcall, .cap_flags = 7 };
    const bytes = try env_index.encode(a, entries);
    try env_index.verify(bytes);
    try t.expect(try env_index.lookup(bytes, "missing") == null);
    const start = now();
    var total: usize = 0;
    for (0..16384) |i| {
        const entry = try env_index.lookup(bytes, entries[i % entries.len].tool_name) orelse return error.MissingTool;
        total += entry.cap_flags;
    }
    const ns = elapsed(start) / 16384;
    try t.expectEqual(7 * 16384, total);
    std.debug.print("env.index lookup {d} ns\n", .{ns});
    try t.expect(ns < 5000);
    bytes[bytes.len - 1] ^= 1;
    try t.expectError(error.DigestMismatch, env_index.verify(bytes));
}
test "env.index generations branch rollback and integrity" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const store: env_index.Store = .{ .arena = arena.allocator(), .io = t.io, .root = ".zig-cache/tmp/" ++ tmp.sub_path };
    var tools = [_]env_index.Entry{.{ .tool_name = "demo", .store_path = "/store/bin/demo", .blake3 = @splat(7) }};
    const bytes = try env_index.encode(store.arena, &tools);
    const first = try store.switchGeneration(bytes, "first");
    const empty = try env_index.encode(store.arena, &.{});
    _ = try store.switchGeneration(empty, "second");
    const start = now();
    const back = try store.rollback();
    std.debug.print("env.index rollback {d} ns\n", .{elapsed(start)});
    try t.expectEqual(first.id, back.id);
    try t.expectError(error.NoPreviousGeneration, store.rollback());
    const third = try store.switchGeneration(empty, "third");
    try t.expectEqual(first.id, third.parent);
    try t.expectEqual(3, (try store.generations()).len);
    var times: [21]u64 = undefined;
    for (&times) |_| _ = try store.switchGeneration(bytes, "revision");
    for (&times) |*time| {
        const tick = now();
        _ = try store.rollback();
        time.* = elapsed(tick);
    }
    std.mem.sort(u64, &times, {}, std.sort.asc(u64));
    std.debug.print("env.index warm median rollback {d} ns\n", .{times[times.len / 2]});
    try std.Io.Dir.cwd().writeFile(t.io, .{ .sub_path = try store.indexPath(first), .data = empty });
    try t.expectError(error.DigestMismatch, store.rollback());
    try t.expectEqual(third.id, (try store.current()).?.id);
}
test "env.index shell hooks" {
    try env_index.testHooks();
}
test "env.index FnValId patch and digest" {
    try fn_delta.testFunctions();
}
test "env.index foreign chunks" {
    try fn_delta.testChunks();
}
test "env.index directory deltas" {
    try fn_delta.testDirectories();
}

test "env.index project pin and shell delta" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const store: env_index.Store = .{ .arena = arena.allocator(), .io = t.io, .root = ".zig-cache/tmp/" ++ tmp.sub_path };
    var tools = [_]env_index.Entry{
        .{ .tool_name = "one", .store_path = "/a'b $(false)/one", .blake3 = @splat(1) },
        .{ .tool_name = "two", .store_path = "/a'b $(false)/two", .blake3 = @splat(2) },
    };
    _ = try store.switchGeneration(try env_index.encode(store.arena, &tools), "stable");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "blaze.lock", .data = "[blaze]\ngeneration='stable'\n" });
    for ([_]env_index.Shell{ .zsh, .bash, .fish }) |shell| {
        var buffer: [1024]u8 = undefined;
        var out = std.Io.Writer.fixed(&buffer);
        const start = now();
        try env_index.computeEnvDelta(store.root, store, shell, &out);
        std.debug.print("{s} delta {d} ns\n", .{ @tagName(shell), elapsed(start) });
        const expected = if (shell == .fish) "'/a\\'b $(false)' $PATH\nset -gx BLAZE_ENV_GENERATION 1\n" else "'/a'\\''b $(false)':\"$PATH\"\nexport BLAZE_ENV_GENERATION=1\n";
        try t.expect(std.mem.endsWith(u8, out.buffered(), expected));
        try t.expectEqual(1, std.mem.count(u8, out.buffered(), "$(false)"));
    }
}

const registry = @import("registry_store.zig");
const Workspace = @import("../sema/workspace/mod.zig").Workspace;

test "registry BZDH maps expanded source, token and AST columns across atomic replacement" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const key: [32]u8 = @splat(12);
    var scope = try registry.Registry.open(gpa, t.io, tmp.dir);
    defer scope.close();
    const src =
        \\macro_rules! make { () => { pub fn generated() -> u32 { 42 } } }
        \\make!();
        \\#[repr(C)] #[derive(Clone, Copy)] pub struct Pair { a: u32, b: u32 }
        \\#[cfg(test)] fn only_in_tests() {}
    ;
    var ws = try Workspace.loadFromSource(gpa, "dep", src);
    defer ws.deinit(gpa);
    const fresh = ws.files.get(0);
    try t.expectEqual(0, fresh.ast.summary.error_count);
    try t.expect(std.mem.find(u8, fresh.src, "make!()") == null);
    try t.expect(fresh.ast.derive_flags.count() != 0);
    try scope.writeHeap(a, key, &ws, 0);
    var heap = try scope.openHeap(a, key, 27, .{}, true);
    defer heap.deinit();

    // A reader keeps its original inode even after another writer publishes.
    var next = try Workspace.loadFromSource(gpa, "dep", "fn replacement() {}");
    defer next.deinit(gpa);
    try scope.writeHeap(a, key, &next, 0);
    var replacement = try scope.openHeap(a, key, 1, .{}, false);
    defer replacement.deinit();
    try t.expectEqualStrings(next.files.get(0).src, replacement.files[0].row.src);
    try t.expectEqual(@import("../cas.zig").zero_id, replacement.files[0].row.content_id);
    try t.expectEqual(1, heap.files.len);
    try t.expectEqualStrings(ws.interner.get(fresh.path), heap.files[0].path);
    const got = heap.files[0].row;
    try t.expectEqual(27, got.crate_id);
    try t.expectEqualStrings(fresh.src, got.src);
    try t.expectEqual(fresh.content_id, got.content_id);
    try t.expectEqual(fresh.lexed.invalid_count, got.lexed.invalid_count);
    try t.expectEqual(fresh.lexed.doc_comment_count, got.lexed.doc_comment_count);
    try t.expectEqual(fresh.lexed.tokens.len, got.lexed.tokens.len);
    for (0..fresh.lexed.tokens.len) |i| try t.expectEqualDeep(fresh.lexed.tokens.get(i), got.lexed.tokens.get(i));
    try t.expectEqualDeep(fresh.ast.summary, got.ast.summary);
    try t.expectEqual(fresh.ast.nodes.len, got.ast.nodes.len);
    for (0..fresh.ast.nodes.len) |i| try t.expectEqualDeep(fresh.ast.nodes.get(i), got.ast.nodes.get(i));
    try t.expectEqualSlices(u32, fresh.ast.extra_data.items, got.ast.extra_data.items);
    inline for (.{ "cfg_test_nodes", "reprs", "derive_flags" }) |field| {
        const expected = @field(fresh.ast, field);
        const actual = @field(got.ast, field);
        try t.expectEqual(expected.count(), actual.count());
        var it = expected.iterator();
        while (it.next()) |entry| try t.expectEqualDeep(entry.value_ptr.*, actual.get(entry.key_ptr.*) orelse return error.MissingMetadata);
    }
}

test "registry BZDH rejects wrong identity, damaged magic, changed payload and truncation" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const key: [32]u8 = @splat(5);
    var scope = try registry.Registry.open(gpa, t.io, tmp.dir);
    defer scope.close();
    var ws = try Workspace.loadFromSource(gpa, "dep", "pub struct A;");
    defer ws.deinit(gpa);
    try scope.writeHeap(a, key, &ws, 0);
    const path = registry.heapPath(key);
    const dir = scope.storage.dir;
    const bytes = try dir.readFileAlloc(t.io, &path, a, .limited(1024 * 1024));
    try t.expectEqualStrings("BZDH", bytes[0..4]);
    for ([_]usize{ 0, 40, bytes.len / 2, bytes.len - 1 }) |pos| {
        bytes[pos] ^= 1;
        try dir.writeFile(t.io, .{ .sub_path = &path, .data = bytes });
        try t.expectError(error.Corrupt, scope.openHeap(a, key, 0, .{}, true));
        bytes[pos] ^= 1;
    }
    try dir.writeFile(t.io, .{ .sub_path = &path, .data = bytes[0..4] });
    try t.expectError(error.Corrupt, scope.openHeap(a, key, 0, .{}, true));
}

test "registry parallel loader shares a multi-block module tree and honors opt-out" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest; // HOME injection needs PosixBlock.
    const t = std.testing;
    const loader = @import("../sema/parallel_loader.zig");
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const home_env = try std.fmt.allocPrintSentinel(a, "HOME={s}", .{home}, 0);
    const root = try std.fs.path.join(a, &.{ home, "lib.rs" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = "pub mod child;" });
    const child = try a.alloc(u8, registry.block_size * 2);
    @memset(child, ' ');
    const body = "pub fn answer() -> u32 {42}";
    @memcpy(child[0..body.len], body);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = child });
    const spec = loader.CrateLoadSpec{ .name = "test_dep", .root_path = root, .crate_id = 0, .cfg = .{}, .locked = &.{
        .name = "test-dep",
        .version = "1.0.0",
        .checksum = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        .source = "sparse+https://index.crates.io/",
    } };
    for (0..4) |i| {
        var ws = try Workspace.initEmpty(gpa, false);
        defer ws.deinit(gpa);
        const vars = [_:null]?[*:0]const u8{ home_env.ptr, if (i == 2) "BLAZE_NO_DEP_HEAP=1" else "BLAZE_NO_DEP_HEAP=0" };
        const opts = @import("../sema/workspace/mod.zig").LoadOptions{ .environ = .{ .block = .{ .slice = &vars } }, .jobs = 3 };
        var input = spec;
        if (i == 3) input.cfg.features = &.{"different"};
        if (i >= 2) {
            try t.expectError(error.FileNotFound, loader.loadCratesParallel(gpa, t.io, &ws, opts, &.{input}));
            continue;
        }
        try loader.loadCratesParallel(gpa, t.io, &ws, opts, &.{input});
        try t.expectEqual(i, ws.dep_heaps.items.len);
        try t.expectEqual(i, ws.global_registry_hits);
        try t.expectError(error.FileNotFound, tmp.dir.statFile(t.io, ".blaze/cache/zig-v1/deps", .{}));
        try t.expectError(error.FileNotFound, tmp.dir.statFile(t.io, ".blaze/store/dep-heaps", .{}));
        try t.expectEqual(2, ws.files.len);
        const node = ws.files.get(0).ast.rootItems()[0];
        try t.expectEqual(@as(?u32, 1), ws.lookupModFile(0, node));
        try t.expectEqualStrings(child, ws.files.get(1).src);
        if (i == 0) {
            try tmp.dir.deleteFile(t.io, "lib.rs");
            try tmp.dir.deleteFile(t.io, "child.rs");
        }
    }
}

const dep = @import("dep_fn_cache.zig");
const jit_image = @import("jit_image.zig");
const dep_config: dep.Config = .{ .dep_valid = @splat(1), .target = jit_image.target_tag, .opt_tier = 1 };
const mono_hash: [32]u8 = @splat(0);

/// Compile a chain of distinct functions, with a load from the pack's constant
/// data at the bottom. Keep the backend's unpatched words as an independent oracle.
fn compileChain(a: std.mem.Allocator, count: usize) ![]dep.Record {
    const ssa = @import("../ir/ssa/mod.zig");
    const types = @import("../codegen/aarch64/types.zig");
    const backend = @import("../codegen/aarch64/function.zig");
    var module: ssa.Module = .{};
    try module.rodata.appendSlice(a, "BZFNdata");
    const records = try a.alloc(dep.Record, count);
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    for (records, 0..) |*record, i| {
        _ = scratch.reset(.retain_capacity);
        const path = try std.fmt.allocPrint(a, "dep::chain::f{d}", .{i});
        var b = try ssa.SsaBuilder.init(a, path, &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const value = if (i == 0)
            try b.load64(try b.strPtr(0, 8), 0)
        else
            try b.call(@intCast(i - 1), .u64, &.{});
        try b.ret(try b.add(value, try b.constU64(i + 1)));
        const id = try module.addFunction(a, try b.finish());
        const f = &module.functions.items[id];
        var words: std.ArrayList(u32) = .empty;
        var calls: std.ArrayList(types.CallPatch) = .empty;
        var pointers: std.ArrayList(types.FnAddrPatch) = .empty;
        var constants: std.ArrayList(types.RodataPatch) = .empty;
        var globals: std.ArrayList(types.GlobalPatch) = .empty;
        var externs: std.ArrayList(types.ExternPatch) = .empty;
        const frame = try backend.compileFunction(a, scratch.allocator(), a, f, .native, null, &words, &calls, &pointers, &constants, &globals, &externs);
        record.* = .{
            .path = path,
            .mono = mono_hash,
            .rodata = if (i == 0) module.rodata.items else &.{},
            .entry = .{
                .compiled_key = dep_config.key(path, mono_hash),
                .summary = @import("fn_summary.zig").summarize(&module, f, words.items),
                .frame_size = frame,
                .words = words.items,
                .calls = calls.items,
                .pointers = pointers.items,
                .constants = constants.items,
                .global_patches = globals.items,
                .extern_patches = externs.items,
            },
        };
    }
    return records;
}

test "BZFN mmap and relocate 256 compiled ARM64 bodies" {
    const t = std.testing;
    const enc = @import("../codegen/aarch64/enc.zig");
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const store: dep.Store = .{ .io = t.io, .dir = tmp.dir };
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const records = try compileChain(a, 256);
    try store.save(a, dep_config, records);
    var pack = (try store.load(a, dep_config)) orelse return error.MissingPack;
    defer pack.deinit();
    const image = try pack.splice(a);
    const offsets = image.fn_byte_offsets.items;
    try t.expectEqual(records.len, offsets.len);
    try t.expectEqualStrings("BZFNdata", std.mem.sliceAsBytes(image.words.items[image.code_words..])[0..8]);
    for (records, 0..) |record, i| {
        const hit = pack.lookup(record.path, mono_hash) orelse return error.MissingFunction;
        try t.expectEqual(i, hit.index());
        try t.expectEqualDeep(record.entry, hit.entry());
        // The standalone Tier-1 encoding must occur verbatim in the pack,
        // with instruction storage borrowed directly from that same record.
        const raw = try jit_image.encodeFn(a, record.entry);
        const offset = @intFromPtr(hit.entry().words.ptr) - @intFromPtr(pack.map.memory.ptr) - jit_image.wordOffset(record.entry.target_tag);
        try t.expectEqualSlices(u8, raw, pack.map.memory[offset..][0..raw.len]);
        try t.expectEqual(record.entry.frame_size, image.fn_frame_sizes.items[i]);
        const base = offsets[i] / 4;
        const expected = try a.dupe(u32, record.entry.words);
        if (i == 0) {
            try t.expectEqual(1, record.entry.constants.len);
            const p = record.entry.constants[0];
            const target = image.code_words * 4;
            expected[p.word_idx] = enc.adrp(p.rd, @intCast(target / 4096 - (base + p.word_idx) / 1024));
            expected[p.word_idx + 1] = enc.addImm(p.rd, p.rd, @truncate(target), false);
        } else {
            try t.expectEqual(1, record.entry.calls.len);
            const p = record.entry.calls[0];
            expected[p.word_idx] = enc.bl(@intCast(@as(i64, offsets[i - 1] / 4) - (base + p.word_idx)));
        }
        try t.expectEqualSlices(u32, expected, image.words.items[base..][0..expected.len]);
    }
    try t.expect(pack.lookup(records[0].path, @splat(7)) == null);
}

test "BZFN source, target, tier, path and mono identity and single-bit corruption" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const store: dep.Store = .{ .io = t.io, .dir = tmp.dir };
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const records = try compileChain(a, 2);
    try store.save(a, dep_config, records);
    const path = records[0].path;
    const key = records[0].entry.compiled_key;
    var source = dep_config;
    source.dep_valid[31] ^= 1;
    var target = dep_config;
    target.target = "aarch64-linux-gnu";
    var tier = dep_config;
    tier.opt_tier = 0;
    for ([_]dep.Config{ source, target, tier }) |changed| {
        try t.expect(!std.mem.eql(u8, &key, &changed.key(path, mono_hash)));
        try t.expect(try store.load(a, changed) == null);
    }
    try t.expect(!std.mem.eql(u8, &key, &dep_config.key(records[1].path, mono_hash)));
    try t.expect(!std.mem.eql(u8, &key, &dep_config.key(path, @splat(1))));
    const name = dep.filename(dep_config.dep_valid);
    const bytes = try tmp.dir.readFileAlloc(t.io, &name, a, .limited(1 << 20));
    const code = std.mem.sliceAsBytes(records[1].entry.words);
    const at = std.mem.indexOf(u8, bytes, code) orelse return error.MissingCode;
    for ([_]usize{ 0, at, bytes.len - 1 }) |index| {
        bytes[index] ^= 1;
        try tmp.dir.writeFile(t.io, .{ .sub_path = &name, .data = bytes });
        try t.expectError(error.Corrupt, store.load(a, dep_config));
        bytes[index] ^= 1;
    }
}

test "BZFN warm mmap verification and splice throughput for 1000 ARM64 functions" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const store: dep.Store = .{ .io = std.testing.io, .dir = tmp.dir };
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const records = try compileChain(arena.allocator(), 1000);
    try store.save(arena.allocator(), dep_config, records);
    var warm = std.heap.ArenaAllocator.init(gpa);
    defer warm.deinit();
    var samples: [9]u64 = undefined;
    for (&samples) |*ns| {
        _ = warm.reset(.retain_capacity);
        const start = now();
        var pack = (try store.load(warm.allocator(), dep_config)) orelse return error.MissingPack;
        defer pack.deinit();
        const image = try pack.splice(warm.allocator());
        ns.* = elapsed(start);
        try std.testing.expectEqual(records.len, image.fn_byte_offsets.items.len);
        std.mem.doNotOptimizeAway(image.words.items);
    }
    const ns = median(&samples);
    std.debug.print("BZFN warm mmap + verify + splice 1000 functions median {d:.3} ms ({d} functions/s)\n", .{ sliceMillis(ns), 1_000_000_000_000 / @max(ns, 1) });
}

const EliasFano = @import("elias_fano.zig").EliasFano;

fn checkOffsets(offsets: []const u32) !void {
    var encoded = try EliasFano.encode(gpa, offsets);
    defer encoded.deinit(gpa);
    for (offsets, 0..) |expected, i| try std.testing.expectEqual(expected, encoded.get(i).?);
    try std.testing.expect(encoded.get(offsets.len) == null);
}

test "Elias-Fano round trip handles empty, singleton, duplicates and sparse offsets" {
    const max: u32 = std.math.maxInt(u32);
    try checkOffsets(&.{});
    try checkOffsets(&.{max});
    try checkOffsets(&.{ 0, 0, 2, 2, 2, 3, 7 });
    try checkOffsets(&.{ 0, 1, 0x80000000, max, max });
    try std.testing.expectError(error.NotMonotone, EliasFano.encode(gpa, &.{ 42, 41 }));

    // Exercise every low width, including fields split across two words,
    // a run of empty high words and a duplicate across a block boundary.
    var offsets: [257]u32 = @splat(0);
    try checkOffsets(&offsets);
    for (0..25) |shift| {
        const end = max >> @as(u5, @intCast(shift));
        for (offsets[0..255], 0..) |*v, i| v.* = @intCast(i * end / 1024);
        offsets[255] = end;
        offsets[256] = end;
        try checkOffsets(&offsets);
    }
    offsets[256] -= 1;
    try std.testing.expectError(error.NotMonotone, EliasFano.encode(gpa, &offsets));
}

test "Elias-Fano 50000 line starts compression and random access" {
    const count = 50_000;
    const offsets = try gpa.alloc(u32, count);
    defer gpa.free(offsets);
    const indices = try gpa.alloc(u32, count);
    defer gpa.free(indices);
    var rng = std.Random.DefaultPrng.init(137);
    const random = rng.random();
    var next: u32 = 0;
    for (offsets, indices) |*offset, *index| {
        offset.* = next;
        next += 1 + random.uintLessThan(u32, 30);
        index.* = random.uintLessThan(u32, count);
    }

    var encoded = try EliasFano.encode(gpa, offsets);
    defer encoded.deinit(gpa);
    for (offsets, 0..) |expected, i| try std.testing.expectEqual(expected, encoded.get(i).?);
    var expected_sum: u64 = 0;
    for (indices) |i| expected_sum += offsets[i];
    const start = now();
    var sum: u64 = 0;
    for (indices) |i| sum += encoded.get(i).?;
    const ns = elapsed(start);
    try std.testing.expectEqual(expected_sum, sum);
    const raw = count * @sizeOf(u32);
    const bytes = encoded.sizeBytes();
    const ratio = @as(f64, raw) / @as(f64, @floatFromInt(bytes));
    std.debug.print("Elias-Fano {d} offsets: {d} -> {d} bytes ({d:.2}x), {d:.2} ns/lookup\n", .{
        count, raw, bytes, ratio, @as(f64, @floatFromInt(ns)) / count,
    });
    try std.testing.expect(bytes <= raw / 4);
}

test "os_fast clone never replaces an existing destination" {
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const base = ".zig-cache/tmp/" ++ tmp.sub_path;
    try tmp.dir.writeFile(io, .{ .sub_path = "source", .data = "original" });
    try os_fast.cloneOrCopyFile(io, base ++ "/source", base ++ "/copy");
    try tmp.dir.writeFile(io, .{ .sub_path = "source", .data = "changed" });
    try std.testing.expectError(error.PathAlreadyExists, os_fast.cloneOrCopyFile(io, base ++ "/source", base ++ "/copy"));
    var buf: [16]u8 = undefined;
    try std.testing.expectEqualStrings("original", try tmp.dir.readFile(io, "copy", &buf));
}

const StdScan = struct {
    const Row = struct {
        path: []const u8,
        size: u64,
        mtime_ns: i128,
        ctime_ns: i128,
        inode: ?std.Io.File.INode,

        fn less(_: void, a: Row, b: Row) bool {
            return std.mem.lessThan(u8, a.path, b.path);
        }
    };
    alloc: std.mem.Allocator,
    parent: []const u8 = "",
    dirs: std.ArrayList([]const u8) = .empty,
    files: std.ArrayList(Row) = .empty,
    calls: usize = 0,
    ns: u64 = 0,

    selection: ?*const std.StringHashMapUnmanaged(void) = null,

    fn visit(self: *StdScan, e: os_fast.Entry) anyerror!void {
        const dir = e.kind == .directory;
        if (!dir and (e.kind != .file or !std.mem.endsWith(u8, e.name, ".rs"))) return;
        const path = try std.fmt.allocPrint(self.alloc, "{s}/{s}", .{ self.parent, e.name });
        if (self.selection) |set| {
            if (dir or !set.contains(path)) return;
        }
        if (dir) return self.dirs.append(self.alloc, path);
        try self.files.append(self.alloc, .{ .path = path, .size = e.size, .mtime_ns = e.mtime_ns, .ctime_ns = e.ctime_ns, .inode = e.inode });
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
                if (e.ino == 0 or std.mem.eql(u8, name, ".") or std.mem.eql(u8, name, "..")) continue;
                const stat = try dir.statFile(std.testing.io, name, .{ .follow_symlinks = false });
                self.calls += 1;
                try self.visit(.{ .name = name, .kind = stat.kind, .size = stat.size, .mtime_ns = stat.mtime.nanoseconds, .ctime_ns = stat.ctime.nanoseconds, .inode = @intCast(stat.inode) });
            }
        }
    }

    fn run(alloc: std.mem.Allocator, comptime bulk: bool, roots: []const []const u8, selection: ?*const std.StringHashMapUnmanaged(void)) !StdScan {
        const io = std.testing.io;
        var scan = StdScan{ .alloc = alloc, .selection = selection };
        try scan.dirs.appendSlice(alloc, roots);
        const start = now();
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
        scan.ns = elapsed(start);
        std.mem.sort(Row, scan.files.items, {}, Row.less);
        return scan;
    }
};

test "os_fast getattrlistbulk library/std exact Rust path, size and nanosecond mtime parity" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    try compareStd(alloc, &.{"../library/std"}, null);
}

fn compareStd(alloc: std.mem.Allocator, roots: []const []const u8, selection: ?*const std.StringHashMapUnmanaged(void)) !void {
    _ = try StdScan.run(alloc, false, roots, selection); // warm the same directory tree for both timed walks
    const bulk = try StdScan.run(alloc, true, roots, selection);
    const posix = try StdScan.run(alloc, false, roots, selection);
    try std.testing.expect(posix.files.items.len > 0);
    if (selection) |set| try std.testing.expectEqual(set.count(), posix.files.items.len);
    try std.testing.expectEqualDeep(posix.files.items, bulk.files.items);
    try std.testing.expectEqual(posix.dirs.items.len, bulk.dirs.items.len);
    const p: f64 = @floatFromInt(posix.ns);
    const b: f64 = @floatFromInt(bulk.ns);
    std.debug.print("\nlibrary/std {d} .rs, {d} dirs | readdir+stat {d} calls {d:.4} ms | getattrlistbulk {d} calls {d:.4} ms | {d:.2}x fewer enumeration+stat calls, {d:.2}x speedup\n", .{
        posix.files.items.len, posix.dirs.items.len, posix.calls, p / 1e6, bulk.calls, b / 1e6, @as(f64, @floatFromInt(posix.calls)) / @as(f64, @floatFromInt(bulk.calls)), p / b,
    });
}

// The check workspace includes dependencies outside library/std. Resolve
// the real input set before timing either walk, including those directories.
test "os_fast resolved std workspace parity" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = std.testing.io;
    const root = "../library/std";
    var ws = try @import("../sema/workspace/mod.zig").Workspace.loadFromPathWithOptions(std.heap.smp_allocator, io, root, .{ .compute_content_hashes = false });
    defer ws.deinit(std.heap.smp_allocator);
    var files: std.StringHashMapUnmanaged(void) = .empty;
    var dirs: std.StringHashMapUnmanaged(void) = .empty;
    var roots: std.ArrayList([]const u8) = .empty;
    for (ws.files.items(.path)) |sym| {
        const rel = ws.interner.get(sym);
        if (!std.mem.endsWith(u8, rel, ".rs")) continue;
        const path = try std.fs.path.resolveAlloc(alloc, &.{ root, rel });
        try files.put(alloc, path, {});
        const parent = std.fs.path.dirname(path) orelse return error.MissingParent;
        if (!(try dirs.getOrPut(alloc, parent)).found_existing) try roots.append(alloc, parent);
    }
    try compareStd(alloc, roots.items, &files);
}
