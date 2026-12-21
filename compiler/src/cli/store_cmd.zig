const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const valid_store = @import("../valid_store.zig");
const store_daemon = @import("../store/daemon.zig");
const workspace = @import("../sema/workspace/mod.zig");
const diagnose = @import("common.zig").diagnose;
const elapsedMs = @import("common.zig").elapsedMs;
const Bytes = @import("common.zig").Bytes;
const eq = @import("common.zig").eq;
const nextValue = @import("common.zig").nextValue;
const refreshFlag = @import("target.zig").refreshFlag;
const remoteInput = @import("target.zig").remoteInput;
const tryJobs = @import("target.zig").tryJobs;
const parseDepSpec = @import("target.zig").parseDepSpec;
const emitBuild = @import("build_cmd.zig").emitBuild;

pub fn cmdImport(init: std.process.Init, args: []const Bytes, stdout: anytype) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    var refresh = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);
    var jobs: u32 = 0;
    var tests = false;
    var stats = false;
    var source: ?Bytes = null;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (try tryJobs(args, &i, &jobs)) continue;
        if (refreshFlag(arg)) refresh = true else if (eq(arg, "--test")) tests = true else if (eq(arg, "--stats")) stats = true else if (eq(arg, "--dep") or std.mem.startsWith(u8, arg, "--dep=")) {
            const value = if (eq(arg, "--dep")) try nextValue(args, &i) else arg[6..];
            try deps.append(gpa, parseDepSpec(value) orelse return diagnose("expected name=path, got '{s}'", .{value}));
        } else if (source == null and !std.mem.startsWith(u8, arg, "-")) source = arg else return diagnose("unexpected argument '{s}'", .{arg});
    }
    const raw = source orelse return diagnose("import requires a source path", .{});
    const path = if (try remoteInput(init.arena.allocator(), io, init.minimal.environ, raw, refresh)) |remote| remote.path else raw;
    const res = try valid_store.importPath(gpa, io, path, .{ .jobs = jobs, .deps = deps.items, .include_tests = tests });
    defer gpa.free(res.cache_path);
    const id = valid_store.formatValId(res.val_id);
    try stdout.print("{s}\n", .{id});
    if (stats) std.debug.print("blaze import: val_id={s} files={d} items={d} ms={d:.3} path={s}\n", .{ id, res.file_count, res.item_count, res.elapsed_ms, res.cache_path });
    return 0;
}

fn requireId(arg: Bytes) !valid_store.ValId {
    return valid_store.parseValId(arg) orelse return diagnose("invalid ValId '{s}'", .{arg});
}

pub fn cmdPatch(gpa: Allocator, io: Io, args: []const Bytes, stdout: anytype) !u8 {
    if (args.len != 2 and !(args.len == 3 and eq(args[2], "--stats"))) return diagnose("expected patch <b3:val_id> <delta_file> [--stats]", .{});
    const res = try valid_store.patchValId(gpa, io, try requireId(args[0]), args[1]);
    const id = valid_store.formatValId(res.new_val_id);
    try stdout.print("{s}\n", .{id});
    if (args.len == 3) std.debug.print("blaze patch: val_id={s} patched_items={d} patched_files={d} untouched_files={d} ms={d:.3}\n", .{ id, res.patched_items, res.patched_files, res.untouched_files, res.elapsed_ms });
    return 0;
}

pub fn cmdExport(gpa: Allocator, io: Io, args: []const Bytes, stdout: anytype) !u8 {
    if (args.len == 0) return diagnose("export requires a ValId", .{});
    const id = try requireId(args[0]);
    var source_dir: ?Bytes = null;
    var binary: ?Bytes = null;
    var stats = false;
    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (eq(arg, "--stats")) {
            stats = true;
        } else if (eq(arg, "--bl") or eq(arg, "--rs")) {
            if (source_dir != null) return diagnose("specify only one source output directory", .{});
            source_dir = try nextValue(args, &i);
        } else if (eq(arg, "--macho")) {
            binary = try nextValue(args, &i);
        } else return diagnose("unexpected argument '{s}'", .{arg});
    }
    if (source_dir == null and binary == null) return diagnose("export requires --bl, --rs or --macho", .{});
    if (source_dir) |dir| {
        const start = Io.Clock.Timestamp.now(io, .boot);
        const res = try valid_store.exportRs(gpa, io, id, dir);
        try stdout.print("exported {d} files ({d} bytes) to {s}\n", .{ res.file_count, res.total_bytes, dir });
        if (stats) std.debug.print("blaze export: files={d} bytes={d} ms={d:.3}\n", .{ res.file_count, res.total_bytes, elapsedMs(start, .now(io, .boot)) });
    }
    if (binary != null) return emitBuild(gpa, io, stdout, .{ .target = .{ .positional = args[0] }, .out = binary, .stats = stats, .exporting = true });
    return 0;
}

fn awaitDaemon(worker: std.Thread, done: *Io.Event, io: Io) void {
    worker.join();
    done.set(io);
}

fn pingDaemon(sock: Bytes) !?store_daemon.Response {
    const response = store_daemon.Client.ping(sock) catch |err| switch (err) {
        error.ConnectFailed => return null,
        else => return err,
    };
    if (response.status != .ok) return error.DaemonPingFailed;
    return response;
}

pub fn cmdDaemon(init: std.process.Init, args: []const Bytes, stdout: anytype) !u8 {
    if (builtin.os.tag == .windows) return error.UnsupportedPlatform;
    const gpa = init.gpa;
    const io = init.io;
    const tmp = init.arena.allocator();
    const cache = try valid_store.resolveCacheDir(tmp, init.minimal.environ);
    var socket: ?Bytes = null;
    var dir: Bytes = ".";
    var foreground = false;
    var action: ?Bytes = null;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (eq(arg, "--dir")) dir = try nextValue(args, &i) else if (eq(arg, "--socket")) socket = try nextValue(args, &i) else if (eq(arg, "--foreground")) foreground = true else if (action == null and (eq(arg, "start") or eq(arg, "status") or eq(arg, "stop"))) action = arg else return diagnose("unexpected daemon argument '{s}'", .{arg});
    }
    const sock = socket orelse try std.fs.path.join(tmp, &.{ cache, "daemon.sock" });
    const op = action orelse "status";
    if (eq(op, "status")) {
        const start = Io.Clock.Timestamp.now(io, .boot);
        const r = store_daemon.Client.dirtyItems(sock) catch |err| {
            if (err != error.ConnectFailed) return err;
            std.debug.print("blaze daemon: not running ({s})\n", .{sock});
            return 1;
        };
        const us = @divTrunc(start.durationTo(.now(io, .boot)).raw.nanoseconds, std.time.ns_per_us);
        if (r.status != .ok) return error.DaemonStatusFailed;
        try stdout.print("blaze daemon: running socket={s} items={d} sig_changed={d} body_only_changed={d} rtt_us={d}\n", .{ sock, r.total_items, r.sig_changed_count, r.body_only_changed_count, us });
        return 0;
    }
    if (eq(op, "stop")) {
        if ((try store_daemon.Client.shutdown(sock)).status != .ok) return error.DaemonShutdownFailed;
        try stdout.print("blaze daemon: stopped ({s})\n", .{sock});
        return 0;
    }
    if (builtin.os.tag != .macos) return error.UnsupportedPlatform;
    if (try pingDaemon(sock) != null) {
        try stdout.print("blaze daemon: already running ({s})\n", .{sock});
        return 0;
    }
    if (foreground) {
        const store = try std.fs.path.join(tmp, &.{ cache, "items" });
        try Io.Dir.cwd().createDirPath(io, store);
        var done: Io.Event = .unset;
        const daemon = try store_daemon.Daemon.start(gpa, .{ .workspace_dir = dir, .store_dir = store, .socket_path = sock });
        defer daemon.stop();
        // stop wakes and joins its thread. Transfer the worker to a waiter so
        // a remote shutdown can finish first and stop still owns a joinable handle.
        daemon.thread = try std.Thread.spawn(.{}, awaitDaemon, .{ daemon.thread, &done, io });
        done.waitUncancelable(io);
        return 0;
    }
    const exe = try std.process.executablePathAlloc(io, tmp);
    _ = try std.process.spawn(io, .{ .argv = &.{ exe, "daemon", "start", "--foreground", "--dir", dir, "--socket", sock }, .stdin = .ignore, .stdout = .ignore, .stderr = .ignore });
    const start = Io.Clock.Timestamp.now(io, .boot);
    while (elapsedMs(start, .now(io, .boot)) < 2000) {
        try Io.sleep(io, .fromMilliseconds(10), .boot);
        if (try pingDaemon(sock)) |r| {
            try stdout.print("blaze daemon: started ({s}, items={d})\n", .{ sock, r.total_items });
            return 0;
        }
    }
    return diagnose("daemon did not become ready on {s} within 2000 ms", .{sock});
}

const gc = @import("../store/gc.zig");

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

    pub fn parse(env: std.process.Environ, args: []const Bytes) !StoreOptions {
        if (args.len == 0 or !(eq(args[0], "status") or eq(args[0], "gc")))
            return diagnose("expected store status [--json] or store gc [--dry-run] [--max-bytes=N] [--reserve-free=N] [--min-age=SECONDS] [--json]", .{});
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
                opts.config.max_bytes = parseBytes(arg["--max-bytes=".len..]) catch return diagnose("invalid byte count in '{s}'", .{arg});
            } else if (std.mem.startsWith(u8, arg, "--reserve-free=")) {
                opts.config.reserve_free = parseBytes(arg["--reserve-free=".len..]) catch return diagnose("invalid byte count in '{s}'", .{arg});
            } else if (std.mem.startsWith(u8, arg, "--min-age=")) {
                min_age = decimal(arg["--min-age=".len..]) catch return diagnose("invalid seconds in '{s}'", .{arg});
            } else return diagnose("unexpected store gc argument '{s}'", .{arg});
        }
        if (opts.config.max_bytes == null) {
            if (workspace.lookupEnv(env, "BLAZE_STORE_MAX_BYTES")) |v|
                opts.config.max_bytes = parseBytes(v) catch return diagnose("invalid BLAZE_STORE_MAX_BYTES '{s}'", .{v});
        }
        if (opts.config.reserve_free == null) {
            if (workspace.lookupEnv(env, "BLAZE_STORE_RESERVE_FREE_BYTES")) |v|
                opts.config.reserve_free = parseBytes(v) catch return diagnose("invalid BLAZE_STORE_RESERVE_FREE_BYTES '{s}'", .{v});
        }
        if (min_age) |seconds| {
            opts.config.min_age_secs = seconds;
        } else if (workspace.lookupEnv(env, "BLAZE_STORE_MIN_AGE_SECS")) |v| {
            opts.config.min_age_secs = decimal(v) catch return diagnose("invalid BLAZE_STORE_MIN_AGE_SECS '{s}'", .{v});
        }
        return opts;
    }
};

pub fn cmdStore(init: std.process.Init, args: []const Bytes, stdout: *Io.Writer) !u8 {
    const env = init.minimal.environ;
    const opts = try StoreOptions.parse(env, args);
    const a = init.arena.allocator();
    const root = workspace.lookupEnv(env, "BLAZE_STORE_DIR") orelse try std.fs.path.join(a, &.{
        workspace.lookupEnv(env, "HOME") orelse return error.MissingHome, ".blaze", "store",
    });
    if (root.len == 0) return error.EmptyStorePath;
    const start = Io.Clock.Timestamp.now(init.io, .boot);
    const r = gc.run(a, init.io, root, opts.config, if (opts.status) .status else if (opts.dry_run) .dry_run else .live) catch |err|
        return diagnose("store {s} failed for '{s}' ({s})", .{ args[0], root, @errorName(err) });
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
            r.used_store,       r.entries,   r.pinned_bytes, r.volume_total, r.free_disk,                r.reserve_free,
            r.effective_budget, r.max_bytes, r.high_water,   r.low_water,    @tagName(opts.config.mode), r.triggered,
        });
        if (!opts.status) try stdout.print("{s} {d} entries ({d} bytes) in {d:.3} ms\n", .{
            if (opts.dry_run) "Would reclaim" else "Reclaimed", r.reclaimed_entries, r.reclaimed_bytes, ms,
        });
    }
    return 0;
}
