const support = @import("support.zig");
const std = @import("std");
const gpa = std.testing.allocator;

const gc = @import("../gc.zig");
const debug = std.debug;
const heap = std.heap;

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
    var arena = heap.ArenaAllocator.init(gpa);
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
    var arena = heap.ArenaAllocator.init(gpa);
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
    const weighted = try gc.plan(arena.allocator(), &entries, 1000, roomy, .{
        .max_bytes = 8 * 4096,
        .reserve_free = 0,
    });
    try t.expectEqualSlices(usize, &.{0}, weighted.victims);
    const forced = try gc.plan(arena.allocator(), &entries, 1000, roomy, .{ .max_bytes = 1, .reserve_free = 0 });
    try t.expectEqualSlices(usize, &.{ 0, 1 }, forced.victims);
    try t.expectEqual(4 * 4096, forced.report.pinned_bytes);
}

test "store gc: high water is inclusive, draining stops at low water, free space contracts budget" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(gpa);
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
    var arena = heap.ArenaAllocator.init(gpa);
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
    if (@import("builtin").os.tag != .windows) {
        try t.expectError(error.FileNotFound, tmp.dir.access(io, ".gc-leases/2147483647-1", .{}));
    }
    const replay = try gc.run(a, io, root, cfg, .live);
    try t.expectEqual(0, replay.reclaimed_entries);
}

test "store gc: slices revalidate a late lease, replacement and manifest" {
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.openDir(io, ".", .{ .iterate = true });
    defer root.close(io);
    var arena = heap.ArenaAllocator.init(gpa);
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
    try root.writeFile(io, .{ .sub_path = "cache/manifest.log", .data = "protected" });
    try t.expect(try collector.step(null));
    try t.expectEqual(0, collector.report.reclaimed_entries);
    const status = try gc.Sweep.prepare(arena.allocator(), io, root, cfg, .status);
    try t.expectEqual(20, status.report.pinned_bytes);
    try root.access(io, "cache/blob", .{});
}

test "store gc: cold program images make room without disturbing a reader or its library" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const dir = try tmp.dir.createDirPathOpen(io, "images-1", .{});
    defer dir.close(io);
    const key = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    const program = key ++ ".program";
    const files = [_][]const u8{ program, program ++ ".used", program ++ ".seal" };
    const other = [_][]const u8{ key ++ ".library", "notes.program", "nested/" ++ program };
    try dir.createDirPath(io, "nested");
    for (files ++ other) |name| try dir.writeFile(io, .{ .sub_path = name, .data = "data" });
    const cfg: gc.Config = .{ .max_bytes = 0, .reserve_free = 0, .min_age_secs = 0 };
    var sweep = try gc.Sweep.prepare(a, io, tmp.dir, cfg, .live);
    {
        const reader = try dir.openFile(io, program, .{ .lock = .shared });
        defer reader.close(io);
        try t.expect(try sweep.step(null));
        try t.expectEqual(0, sweep.report.reclaimed_bytes);
        const held = try gc.Sweep.prepare(a, io, tmp.dir, cfg, .dry_run);
        try t.expectEqual(0, held.report.reclaimed_bytes);
    }
    for (files) |name| try dir.access(io, name, .{});
    sweep = try gc.Sweep.prepare(a, io, tmp.dir, cfg, .live);
    try dir.writeFile(io, .{ .sub_path = program ++ ".used", .data = "again" });
    try t.expect(try sweep.step(null));
    try t.expectEqual(0, sweep.report.reclaimed_bytes);
    const preview = try gc.Sweep.prepare(a, io, tmp.dir, cfg, .dry_run);
    try t.expectEqual(1, preview.report.reclaimed_entries);
    try t.expectEqual(13, preview.report.reclaimed_bytes);
    try t.expectEqual(12, preview.report.pinned_bytes);
    for (files) |name| try dir.access(io, name, .{});
    sweep = try gc.Sweep.prepare(a, io, tmp.dir, cfg, .live);
    try t.expect(try sweep.step(null));
    try t.expectEqual(preview.report.reclaimed_bytes, sweep.report.reclaimed_bytes);
    for (files) |name| try t.expectError(error.FileNotFound, dir.access(io, name, .{}));
    for (other) |name| try dir.access(io, name, .{});
}

const env_index = @import("../env_index.zig");
const fn_delta = @import("../fn_delta.zig");

test "env.index sorted mapped lookup and checksum" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const entries = try a.alloc(env_index.Entry, 4096);
    for (entries, 0..) |*e, i| {
        e.* = .{
            .tool_name = try std.fmt.allocPrint(a, "tool-{d}", .{entries.len - i}),
            .store_path = "/store/bin/tool",
            .blake3 = @splat(9),
            .exec_mode = .sfi_hostcall,
            .cap_flags = 7,
        };
    }
    const bytes = try env_index.encode(a, entries);
    try env_index.verify(bytes);
    try t.expect(try env_index.lookup(bytes, "missing") == null);
    const start = support.now();
    var total: usize = 0;
    for (0..16384) |i| {
        const entry = try env_index.lookup(bytes, entries[i % entries.len].tool_name) orelse return error.MissingTool;
        total += entry.cap_flags;
    }
    const ns = support.elapsed(start) / 16384;
    try t.expectEqual(7 * 16384, total);
    debug.print("env.index lookup {d} ns\n", .{ns});
    bytes[bytes.len - 1] ^= 1;
    try t.expectError(error.DigestMismatch, env_index.verify(bytes));
}

test "env.index generations branch rollback and integrity" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const store: env_index.Store = .{
        .arena = arena.allocator(),
        .io = t.io,
        .root = ".zig-cache/tmp/" ++ tmp.sub_path,
    };
    var tools = [_]env_index.Entry{.{ .tool_name = "demo", .store_path = "/store/bin/demo", .blake3 = @splat(7) }};
    const bytes = try env_index.encode(store.arena, &tools);
    const first = try store.switchGeneration(bytes, "first");
    const empty = try env_index.encode(store.arena, &.{});
    _ = try store.switchGeneration(empty, "second");
    const start = support.now();
    const back = try store.rollback();
    debug.print("env.index rollback {d} ns\n", .{support.elapsed(start)});
    try t.expectEqual(first.id, back.id);
    try t.expectError(error.NoPreviousGeneration, store.rollback());
    const third = try store.switchGeneration(empty, "third");
    try t.expectEqual(first.id, third.parent);
    try t.expectEqual(3, (try store.generations()).len);
    var times: [21]u64 = undefined;
    for (&times) |_| _ = try store.switchGeneration(bytes, "revision");
    for (&times) |*time| {
        const tick = support.now();
        _ = try store.rollback();
        time.* = support.elapsed(tick);
    }
    debug.print("env.index warm median rollback {d} ns\n", .{support.median(&times)});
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
    var arena = heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const store: env_index.Store = .{
        .arena = arena.allocator(),
        .io = t.io,
        .root = ".zig-cache/tmp/" ++ tmp.sub_path,
    };
    var tools = [_]env_index.Entry{
        .{ .tool_name = "one", .store_path = "/a'b $(false)/one", .blake3 = @splat(1) },
        .{ .tool_name = "two", .store_path = "/a'b $(false)/two", .blake3 = @splat(2) },
    };
    _ = try store.switchGeneration(try env_index.encode(store.arena, &tools), "stable");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "blaze.lock", .data = "[blaze]\ngeneration='stable'\n" });
    for ([_]env_index.Shell{ .zsh, .bash, .fish }) |shell| {
        var buffer: [1024]u8 = undefined;
        var out = std.Io.Writer.fixed(&buffer);
        const start = support.now();
        try env_index.computeEnvDelta(store.root, store, shell, &out);
        debug.print("{s} delta {d} ns\n", .{ @tagName(shell), support.elapsed(start) });
        const expected = if (shell == .fish)
            "'/a\\'b $(false)' $PATH\nset -gx BLAZE_ENV_GENERATION 1\n"
        else
            "'/a'\\''b $(false)':\"$PATH\"\nexport BLAZE_ENV_GENERATION=1\n";
        try t.expect(std.mem.endsWith(u8, out.buffered(), expected));
        try t.expectEqual(1, std.mem.count(u8, out.buffered(), "$(false)"));
    }
}
