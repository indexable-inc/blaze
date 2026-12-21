const support = @import("support.zig");
const std = @import("std");
const gpa = std.testing.allocator;

const gc = @import("../gc.zig");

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
    const cli = @import("../../cli/store_cmd.zig");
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

const toolchain = @import("../toolchain.zig");

test "toolchain: compare numeric releases and canaries, ignore build metadata" {
    const Case = struct { candidate: []const u8, current: []const u8, newer: bool };
    for ([_]Case{
        .{ .candidate = "0.20261221.3", .current = "0.20261221.1", .newer = true },
        .{ .candidate = "0.2.0", .current = "0.1.9", .newer = true },
        .{ .candidate = "0.20261221.10", .current = "0.20261221.2", .newer = true },
        .{ .candidate = "0.20261222.1", .current = "0.20261221.99", .newer = true },
        .{ .candidate = "1.0.0", .current = "1.0.0-rc.1", .newer = true },
        .{ .candidate = "1.0.0+local", .current = "1.0.0", .newer = false },
        .{ .candidate = "0.20261221.2", .current = "0.20261221.10", .newer = false },
        .{ .candidate = "0.2.0", .current = "0.2.0", .newer = false },
        .{ .candidate = "9.9.bad", .current = "0.2.0", .newer = false },
    }) |case| {
        errdefer std.debug.print("candidate {s}, current {s}\n", .{ case.candidate, case.current });
        try std.testing.expectEqual(case.newer, toolchain.isNewerVersion(case.candidate, case.current));
    }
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
        const start = support.now();
        toolchain.checkUpdateHint(gpa, io, env, "1.2.3", false);
        ns.* = support.elapsed(start);
    }
    const hint_ns = support.median(&samples);
    var buf: [65]u8 = undefined;
    try std.testing.expectEqualSlices(u8, &state.encode(), try tmp.dir.readFile(io, "update_state.bin", &buf));
    const s: toolchain.Store = .{ .a = a, .io = io, .env = env, .root = root, .bin = root };
    _ = try s.install("1.2.3", "one", null);
    _ = try s.install("1.2.4", "two", null);
    for (&samples, 0..) |*ns, i| {
        const start = support.now();
        try s.use(if (i % 2 == 0) "1.2.3" else "1.2.4", false);
        ns.* = support.elapsed(start);
    }
    std.debug.print("[bench:toolchain] median hint {d} ns, use {d} ns\n", .{ hint_ns, support.median(&samples) });
}

const env_index = @import("../env_index.zig");
const fn_delta = @import("../fn_delta.zig");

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
    const start = support.now();
    var total: usize = 0;
    for (0..16384) |i| {
        const entry = try env_index.lookup(bytes, entries[i % entries.len].tool_name) orelse return error.MissingTool;
        total += entry.cap_flags;
    }
    const ns = support.elapsed(start) / 16384;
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
    const start = support.now();
    const back = try store.rollback();
    std.debug.print("env.index rollback {d} ns\n", .{support.elapsed(start)});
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
    std.debug.print("env.index warm median rollback {d} ns\n", .{support.median(&times)});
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
        const start = support.now();
        try env_index.computeEnvDelta(store.root, store, shell, &out);
        std.debug.print("{s} delta {d} ns\n", .{ @tagName(shell), support.elapsed(start) });
        const expected = if (shell == .fish) "'/a\\'b $(false)' $PATH\nset -gx BLAZE_ENV_GENERATION 1\n" else "'/a'\\''b $(false)':\"$PATH\"\nexport BLAZE_ENV_GENERATION=1\n";
        try t.expect(std.mem.endsWith(u8, out.buffered(), expected));
        try t.expectEqual(1, std.mem.count(u8, out.buffered(), "$(false)"));
    }
}
