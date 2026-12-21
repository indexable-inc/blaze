const support = @import("support.zig");
const std = @import("std");
const gpa = std.testing.allocator;
const item_slice = @import("../item_slice.zig");
const item_store = @import("../item_store.zig");
const daemon = @import("../daemon.zig");

comptime {
    _ = item_slice;
    _ = item_store;
    _ = daemon;
}

/// Every single-bit change to the file at `path` must be refused by `open`.
/// Threads split the bytes, each writing to its own copy of the file.
fn sweep(path: []const u8, bytes: []const u8, comptime open: anytype) !void {
    const Lane = struct {
        fn run(source: []const u8, original: []const u8, lane: usize, lanes: usize, failure: *?anyerror) void {
            check(source, original, lane, lanes) catch |err| {
                failure.* = err;
            };
        }

        fn check(source: []const u8, original: []const u8, lane: usize, lanes: usize) !void {
            const io = std.testing.io;
            const copy = try std.fmt.allocPrint(gpa, "{s}.flip{d}", .{ source, lane });
            defer gpa.free(copy);
            try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = copy, .data = original });
            const file = try std.Io.Dir.cwd().openFile(io, copy, .{ .mode = .read_write });
            defer file.close(io);
            var i = lane;
            while (i < original.len) : (i += lanes) {
                const byte = original[i];
                for (0..8) |bit| {
                    errdefer std.debug.print("byte {d} bit {d}\n", .{ i, bit });
                    try file.writePositionalAll(io, &.{byte ^ (@as(u8, 1) << @intCast(bit))}, i);
                    if (open(copy)) |value| {
                        var accepted = value;
                        accepted.deinit();
                        return error.AcceptedCorruption;
                    } else |err| switch (err) {
                        error.InvalidMagic, error.UnsupportedVersion, error.TruncatedObject, error.CorruptDigest, error.CorruptBounds, error.CorruptHashTable => {},
                        else => return err,
                    }
                }
                try file.writePositionalAll(io, &.{byte}, i);
            }
            var restored = try open(copy);
            restored.deinit();
        }
    };
    var failures: [6]?anyerror = @splat(null);
    var threads: [failures.len]std.Thread = undefined;
    for (&threads, &failures, 0..) |*thread, *failure, lane|
        thread.* = try std.Thread.spawn(.{}, Lane.run, .{ path, bytes, lane, threads.len, failure });
    for (threads) |thread| thread.join();
    for (failures) |failure| if (failure) |err| return err;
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

test "item_store: .zbp dep export pack atomic write, zero-copy mmap SoA lookup, and fail-closed 1-bit flip sweep" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const path = ".zig-cache/tmp/" ++ tmp.sub_path ++ "/pack.zbp";
    try item_store.writeZbpAtomic(gpa, path, support.fixtures[0..64]);
    const copy = blk: {
        var pack = try item_store.openZbpMmapVerified(path);
        defer pack.deinit();
        try t.expectEqual(64, pack.count());
        for (support.fixtures[0..64]) |e| {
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
    var start = support.now();
    var single = try item_slice.slicePreloadedParallel(gpa, loaded, 1);
    const one = support.sliceMillis(support.elapsed(start));
    defer single.deinit(gpa);
    var warmup = try pool.slicePreloaded(gpa, loaded);
    warmup.deinit(gpa);
    start = support.now();
    var parallel = try pool.slicePreloaded(gpa, loaded);
    const multi = support.sliceMillis(support.elapsed(start));
    defer parallel.deinit(gpa);
    start = support.now();
    var disk = try item_slice.sliceDirectoryParallel(gpa, root, 0);
    const cold = support.sliceMillis(support.elapsed(start));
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
    const begin = support.now();
    while (true) {
        const start = support.now();
        const response = try daemon.Client.queryFile(sock, "lib.rs");
        const rtt_ns = support.elapsed(start);
        try std.testing.expectEqual(daemon.Status.ok, response.status);
        try std.testing.expectEqual(3, response.total_items);
        if (!wait_for_edit or response.sig_changed_count != 0 or response.body_only_changed_count != 0)
            return .{ .response = response, .rtt_ns = rtt_ns };
        if (support.elapsed(begin) >= 49 * std.time.ns_per_ms) return error.MissingKqueueEvent;
        try std.Io.sleep(std.testing.io, .fromMilliseconds(1), .boot);
        if (support.elapsed(begin) >= 50 * std.time.ns_per_ms) return error.MissingKqueueEvent;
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
    for (&keys, support.fixtures, 0..) |*key, e, i| {
        key.* = item_store.computeBzoKey(e.sig_hash, @splat(1), .jit, 1);
        try store.putBzo(gpa, key.*, .{ .code_words = &.{@intCast(i)}, .rodata = e.item_name, .relocs = &.{} });
        expected += i + e.item_name[e.item_name.len - 1];
    }
    for (keys) |key| _ = try store.getBzo(gpa, key);
    var sum: usize = 0;
    const start = support.now();
    for (keys) |key| {
        const m = try store.getBzo(gpa, key);
        const data = m.rodata();
        sum += m.codeWords()[0] + data[data.len - 1];
    }
    const bzo = support.elapsed(start);
    try t.expectEqual(expected, sum);
    const path = root ++ "/warm.zbp";
    try item_store.writeZbpAtomic(gpa, path, &support.fixtures);
    var pack = try item_store.openZbpMmapVerified(path);
    defer pack.deinit();
    expected = 0;
    for (support.fixtures) |e| {
        try t.expect(pack.lookup(e.item_name) != null);
        expected += e.sig_hash[0] + e.export_slice.len;
    }
    sum = 0;
    const begin = support.now();
    for (support.fixtures) |e| {
        const hit = pack.lookup(e.item_name) orelse return error.MissingExport;
        sum += hit.sig_hash[0] + hit.export_slice.len;
    }
    const zbp = support.elapsed(begin);
    try t.expectEqual(expected, sum);
    std.debug.print("[bench:store] bzo_100_warm={d}us zbp_100_warm={d}us\n", .{ bzo / 1000, zbp / 1000 });
    if (@import("builtin").mode == .fast) {
        try t.expect(bzo < 50000);
        try t.expect(zbp < 50000);
    }
}
