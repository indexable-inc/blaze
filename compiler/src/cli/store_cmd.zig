const std = @import("std");
const Io = std.Io;
const workspace = @import("../fast/os_fast.zig");
const diagnose = command.diagnose;
const elapsedMs = command.elapsedMs;
const Bytes = command.Bytes;
const eq = command.eq;
const gc = @import("../store/gc.zig");
const command = @import("../fast/command.zig");
const process = std.process;
const testing = std.testing;

fn decimal(value: Bytes) !u64 {
    if (value.len == 0) return error.InvalidValue;
    for (value) |c| if (!std.ascii.isDigit(c)) return error.InvalidValue;
    return std.fmt.parseInt(u64, value, 10) catch error.InvalidValue;
}

pub fn parseBytes(value: Bytes) !u64 {
    if (value.len == 0) return error.InvalidValue;
    const unit: u64 = switch (std.ascii.toUpper(value[value.len - 1])) {
        'K' => 1 << 10,
        'M' => 1 << 20,
        'G' => 1 << 30,
        'T' => 1 << 40,
        else => return decimal(value),
    };
    return std.math.mul(u64, try decimal(value[0 .. value.len - 1]), unit) catch error.InvalidValue;
}

pub fn parseMode(value: Bytes) !gc.Mode {
    if (eq(value, "auto")) return .auto;
    if (eq(value, "off")) return .off;
    return error.InvalidValue;
}

pub const StoreOptions = struct {
    config: gc.Config = .{},
    status: bool,
    json: bool = false,
    dry_run: bool = false,

    pub fn parse(env: process.Environ, args: []const Bytes) !StoreOptions {
        if (args.len == 0 or !(eq(args[0], "status") or eq(args[0], "gc")))
            return diagnose(
                "expected store status [--json] or store gc [--dry-run] [--max-bytes=N] [--reserve-free=N] [--min-age=SECONDS] [--json]",
                .{},
            );
        var opts: StoreOptions = .{ .status = eq(args[0], "status") };
        var min_age: ?u64 = null;
        if (workspace.lookupEnv(env, "BLAZE_STORE_GC")) |v|
            opts.config.mode = parseMode(v) catch return diagnose("BLAZE_STORE_GC must be auto or off", .{});
        for (args[1..]) |arg| {
            if (eq(arg, "--json")) {
                opts.json = true;
            } else if (opts.status) {
                return diagnose("unexpected store status argument '{s}'", .{arg});
            } else if (eq(arg, "--dry-run")) {
                opts.dry_run = true;
            } else if (std.mem.startsWith(u8, arg, "--max-bytes=")) {
                opts.config.max_bytes = parseBytes(arg["--max-bytes=".len..]) catch
                    return diagnose("invalid byte count in '{s}'", .{arg});
            } else if (std.mem.startsWith(u8, arg, "--reserve-free=")) {
                opts.config.reserve_free = parseBytes(arg["--reserve-free=".len..]) catch
                    return diagnose("invalid byte count in '{s}'", .{arg});
            } else if (std.mem.startsWith(u8, arg, "--min-age=")) {
                min_age = decimal(arg["--min-age=".len..]) catch return diagnose("invalid seconds in '{s}'", .{arg});
            } else return diagnose("unexpected store gc argument '{s}'", .{arg});
        }
        if (opts.config.max_bytes == null) {
            if (workspace.lookupEnv(env, "BLAZE_STORE_MAX_BYTES")) |v|
                opts.config.max_bytes = parseBytes(v) catch
                    return diagnose("invalid BLAZE_STORE_MAX_BYTES '{s}'", .{v});
        }
        if (opts.config.reserve_free == null) {
            if (workspace.lookupEnv(env, "BLAZE_STORE_RESERVE_FREE_BYTES")) |v|
                opts.config.reserve_free = parseBytes(v) catch
                    return diagnose("invalid BLAZE_STORE_RESERVE_FREE_BYTES '{s}'", .{v});
        }
        if (min_age) |seconds| {
            opts.config.min_age_secs = seconds;
        } else if (workspace.lookupEnv(env, "BLAZE_STORE_MIN_AGE_SECS")) |v| {
            opts.config.min_age_secs = decimal(v) catch return diagnose("invalid BLAZE_STORE_MIN_AGE_SECS '{s}'", .{v});
        }
        return opts;
    }
};

pub fn rootOf(init: process.Init) !Bytes {
    const env = init.minimal.environ;
    const root = workspace.lookupEnv(env, "BLAZE_STORE_DIR") orelse try std.fs.path.join(init.arena.allocator(), &.{
        workspace.lookupEnv(env, "HOME") orelse return error.MissingHome, ".blaze", "store",
    });
    if (root.len == 0) return error.EmptyStorePath;
    return root;
}

pub fn cmdStore(init: process.Init, args: []const Bytes, stdout: *Io.Writer) !u8 {
    const opts = try StoreOptions.parse(init.minimal.environ, args);
    return collect(init, args[0], opts, stdout);
}

pub const clean_usage = "blaze clean [--dry-run] [--json]";

fn cleanOptions(args: []const Bytes) !StoreOptions {
    var opts: StoreOptions = .{
        .status = false,
        .config = .{ .max_bytes = 0, .reserve_free = 0, .min_age_secs = 0 },
    };
    for (args) |arg| {
        if (eq(arg, "--dry-run")) {
            opts.dry_run = true;
        } else if (eq(arg, "--json")) {
            opts.json = true;
        } else return diagnose("usage: " ++ clean_usage, .{});
    }
    return opts;
}

pub fn clean(init: process.Init, args: []const Bytes, stdout: *Io.Writer) !u8 {
    return collect(init, "clean", try cleanOptions(args), stdout);
}

fn collect(init: process.Init, name: Bytes, opts: StoreOptions, stdout: *Io.Writer) !u8 {
    const a = init.arena.allocator();
    const root = try rootOf(init);
    const start = Io.Clock.Timestamp.now(init.io, .boot);
    const r = gc.run(
        a,
        init.io,
        root,
        opts.config,
        if (opts.status) .status else if (opts.dry_run) .dry_run else .live,
    ) catch |err|
        return diagnose("store {s} failed for '{s}' ({s})", .{ name, root, @errorName(err) });
    const ms = elapsedMs(start, .now(init.io, .boot));
    if (opts.json) {
        try std.json.Stringify.value(.{
            .mode = @tagName(opts.config.mode),
            .dry_run = opts.dry_run,
            .used_store = r.used_store,
            .entries = r.entries,
            .pinned_bytes = r.pinned_bytes,
            .volume_total = r.volume_total,
            .free_disk = r.free_disk,
            .reserve_free = r.reserve_free,
            .max_bytes = r.max_bytes,
            .effective_budget = r.effective_budget,
            .high_water = r.high_water,
            .low_water = r.low_water,
            .triggered = r.triggered,
            .reclaimed_entries = r.reclaimed_entries,
            .reclaimed_bytes = r.reclaimed_bytes,
            .elapsed_ms = ms,
        }, .{}, stdout);
        try stdout.writeByte('\n');
    } else {
        try stdout.print("Store {d} bytes in {d} entries, {d} pinned bytes\nVolume {d} bytes, {d} free, {d} reserved\nBudget {d} bytes, maximum {d}, high {d}, low {d}\nGC mode {s}, triggered {}\n", .{
            r.used_store,       r.entries,                  r.pinned_bytes,
            r.volume_total,     r.free_disk,                r.reserve_free,
            r.effective_budget, r.max_bytes,                r.high_water,
            r.low_water,        @tagName(opts.config.mode), r.triggered,
        });
        if (!opts.status) try stdout.print("{s} {d} entries ({d} bytes) in {d:.3} ms\n", .{
            if (opts.dry_run) "Would reclaim" else "Reclaimed", r.reclaimed_entries, r.reclaimed_bytes, ms,
        });
    }
    return 0;
}

test "store gc: environment and flag units and mode" {
    try testing.expectEqual(32 << 30, try parseBytes("32G"));
    try testing.expectEqual(512 << 20, try parseBytes("512M"));
    try testing.expectEqual(501, try parseBytes("501"));
    try testing.expectEqual(gc.Mode.off, try parseMode("off"));
    try testing.expectEqual(gc.Mode.auto, try parseMode("auto"));
    try testing.expectError(error.InvalidValue, parseMode("no"));
    try testing.expectError(error.InvalidValue, parseBytes("18446744073709551615G"));
    if (@import("builtin").os.tag == .windows) return;
    const env: process.Environ = .{ .block = .{ .slice = &.{
        "BLAZE_STORE_MAX_BYTES=32G",   "BLAZE_STORE_RESERVE_FREE_BYTES=10G",
        "BLAZE_STORE_MIN_AGE_SECS=42", "BLAZE_STORE_GC=off",
    } } };
    const status = try StoreOptions.parse(env, &.{ "status", "--json" });
    try testing.expect(status.status and status.json);
    try testing.expectEqual(gc.Mode.off, status.config.mode);
    try testing.expectEqual(32 << 30, status.config.max_bytes.?);
    try testing.expectEqual(10 << 30, status.config.reserve_free.?);
    try testing.expectEqual(42, status.config.min_age_secs);
    const override = try StoreOptions.parse(
        env,
        &.{ "gc", "--dry-run", "--max-bytes=512M", "--reserve-free=0", "--min-age=2" },
    );
    try testing.expect(override.dry_run);
    try testing.expectEqual(512 << 20, override.config.max_bytes.?);
    try testing.expectEqual(0, override.config.reserve_free.?);
    try testing.expectEqual(2, override.config.min_age_secs);
}

test "clean previews the same native cache files it removes and stays inside the store" {
    const t = testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(io, "store/bodies-1");
    try tmp.dir.writeFile(io, .{ .sub_path = "store/bodies-1/body", .data = "abc" });
    try tmp.dir.writeFile(io, .{ .sub_path = "store/checked-crates-1", .data = "ok" });
    try tmp.dir.writeFile(io, .{ .sub_path = "outside", .data = "keep" });
    if (@import("builtin").os.tag != .windows)
        try tmp.dir.symLink(io, "..", "store/jit", .{ .is_directory = true });
    const path = try tmp.dir.realPathFileAlloc(io, "store", a);
    const preview = try cleanOptions(&.{ "--dry-run", "--json" });
    try t.expect(preview.dry_run and preview.json);
    const plan = try gc.run(a, io, path, preview.config, .dry_run);
    try t.expectEqual(5, plan.reclaimed_bytes);
    try tmp.dir.access(io, "store/bodies-1/body", .{});
    const live = try cleanOptions(&.{});
    try t.expect(!live.dry_run);
    const result = try gc.run(a, io, path, live.config, .live);
    try t.expectEqual(plan.reclaimed_bytes, result.reclaimed_bytes);
    try t.expectError(error.FileNotFound, tmp.dir.access(io, "store/bodies-1/body", .{}));
    try tmp.dir.access(io, "outside", .{});
}
