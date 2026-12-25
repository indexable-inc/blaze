const std = @import("std");
const env = @import("../store/env_index.zig");
const common = @import("../fast/command.zig");
const Bytes = common.Bytes;
const Io = std.Io;
const fmt = std.fmt;
const mem = std.mem;
const process = std.process;

pub fn toolchain(args: []const Bytes, out: *Io.Writer) !u8 {
    if (args.len != 0) return common.diagnose("toolchain and warm-toolchain take no arguments", .{});
    try out.print(
        "Standard library {s}\nBlaze fetches missing inputs on first use. Nothing needs fetching now.\n",
        .{@import("../store/pins.zig").library_digest},
    );
    return 0;
}

pub fn hook(init: process.Init, args: []const Bytes, out: *Io.Writer, store: env.Store) !u8 {
    if (args.len == 0) return error.MissingShell;
    const shell = std.meta.stringToEnum(env.Shell, args[0]) orelse return error.UnsupportedShell;
    if (args.len == 1) {
        try env.renderShellHook(shell, try process.executablePathAlloc(init.io, store.arena), out);
    } else if (args.len == 2 and common.eq(args[1], "--refresh")) {
        try env.computeEnvDelta(try process.currentPathAlloc(init.io, store.arena), store, shell, out);
    } else return error.InvalidArguments;
    return 0;
}

const Tool = struct {
    tool_name: Bytes,
    store_path: Bytes,
    blake3: ?Bytes = null,
    blaze_compiled: bool = false,
    exec_mode: ?env.Mode = null,
    cap_flags: u32 = 0,
};
const Manifest = struct { label: Bytes, tools: []const Tool };
const usage =
    \\blaze env hook zsh|bash|fish
    \\blaze env exec <tool> [--dry-run] [--json] [-- args...]
    \\blaze env resolve <tool> [--json]
    \\blaze env switch <manifest> | rollback | generations [--json]
    \\blaze env delta <old_dir> <new_dir> [--json]
    \\Manifest: {"label":"stable","tools":[{"tool_name":"demo","store_path":"/store/bin/demo","blaze_compiled":true,"cap_flags":0}]}
    \\Optional blake3 is a 64-digit hex digest. Foreign tools default to os_sandbox.
    \\For function deltas, <binary>.functions lists one hex FnValId and decimal span length per line.
    \\
;

fn toolHash(store: env.Store, path: Bytes) ![32]u8 {
    const file = Io.Dir.cwd().openFile(store.io, path, .{}) catch |err|
        return common.diagnose("cannot read '{s}' ({t})", .{ path, err });
    defer file.close(store.io);
    const size = try file.length(store.io);
    if (size == 0) return error.EmptyTool;
    var map = try file.createMemoryMap(store.io, .{ .len = size, .protection = .{ .read = true, .write = false } });
    defer map.destroy(store.io);
    return env.digest(map.memory);
}

fn install(store: env.Store, path: Bytes) !env.Generation {
    const a = store.arena;
    const raw = Io.Dir.cwd().readFileAlloc(store.io, path, a, .limited(64 << 20)) catch |err|
        return common.diagnose("cannot read '{s}' ({t})", .{ path, err });
    if (mem.startsWith(u8, raw, "BZEN")) return store.switchGeneration(raw, std.fs.path.basename(path));
    const manifest = try std.json.parseFromSliceLeaky(Manifest, a, raw, .{});
    const entries = try a.alloc(env.Entry, manifest.tools.len);
    for (entries, manifest.tools) |*e, tool| {
        const hash = try toolHash(store, tool.store_path);
        if (tool.blake3) |hex| {
            var wanted: [32]u8 = undefined;
            if (hex.len != 64 or !mem.eql(u8, &hash, try fmt.hexToBytes(&wanted, hex))) return error.DigestMismatch;
        }
        e.* = .{
            .tool_name = tool.tool_name,
            .store_path = tool.store_path,
            .blake3 = hash,
            .exec_mode = tool.exec_mode orelse if (tool.blaze_compiled) .sfi_hostcall else .os_sandbox,
            .cap_flags = tool.cap_flags,
        };
    }
    return store.switchGeneration(try env.encode(a, entries), manifest.label);
}

pub fn command(init: process.Init, args: []const Bytes, out: *Io.Writer) !u8 {
    const eq = common.eq;
    if (args.len == 0 or eq(args[0], "--help")) {
        try out.writeAll(usage);
        return 0;
    }
    const a = init.arena.allocator();
    const root = try @import("store_cmd.zig").rootOf(init);
    const store: env.Store = .{ .io = init.io, .arena = a, .root = root };
    const cmd = args[0];
    if (eq(cmd, "hook")) return hook(init, args[1..], out, store);
    if (eq(cmd, "exec")) return execute(store, try process.currentPathAlloc(init.io, a), args[1..], out);
    const flag = eq(args[args.len - 1], "--json");
    const json = flag;
    const n = args.len - @as(usize, @intFromBool(flag));
    if (eq(cmd, "delta") and n == 3) {
        const stats = try @import("../store/fn_delta.zig").compareDirectories(init.io, init.gpa, args[1], args[2]);
        if (json) {
            try std.json.Stringify.value(stats, .{}, out);
        } else {
            try out.print("{d} reused, {d} transferred ({d}/{d} bytes)", .{
                stats.reused,
                stats.transferred,
                stats.transferred_bytes,
                stats.total_bytes,
            });
        }
    } else if (eq(cmd, "resolve") and n == 2) {
        var map = try selectedIndex(store, try process.currentPathAlloc(init.io, a));
        defer map.deinit();
        const e = try env.lookup(map.bytes, args[1]) orelse return error.UnknownTool;
        if (!mem.eql(u8, &e.blake3, &try toolHash(store, e.store_path))) return error.DigestMismatch;
        if (json) {
            try std.json.Stringify.value(
                .{
                    .tool_name = e.tool_name,
                    .store_path = e.store_path,
                    .blake3 = &fmt.bytesToHex(e.blake3, .lower),
                    .exec_mode = @tagName(e.exec_mode),
                    .cap_flags = e.cap_flags,
                },
                .{},
                out,
            );
        } else {
            try out.writeAll(e.store_path);
        }
    } else if (eq(cmd, "generations") and n == 1) {
        const current = try store.current();
        if (json) try out.writeByte('[');
        for (try store.generations(), 0..) |g, i| {
            const active = current != null and current.?.id == g.id;
            if (i != 0) try out.writeByte(if (json) ',' else '\n');
            if (json) {
                try std.json.Stringify.value(
                    .{ .id = g.id, .parent = g.parent, .label = g.label, .current = active },
                    .{},
                    out,
                );
            } else {
                try out.print("{s} {d} {s}", .{ if (active) "*" else " ", g.id, g.label });
            }
        }
        if (json) try out.writeByte(']');
    } else {
        const g = if (eq(cmd, "switch") and n == 2)
            try install(store, args[1])
        else if (eq(cmd, "rollback") and n == 1)
            try store.rollback()
        else
            return common.diagnose("{s}", .{usage});
        if (json) {
            try std.json.Stringify.value(.{ .id = g.id, .label = g.label }, .{}, out);
        } else {
            try out.print("{d} {s}", .{ g.id, g.label });
        }
    }
    try out.writeByte('\n');
    return 0;
}

fn selectedIndex(store: env.Store, cwd: Bytes) !env.Mapping {
    const pin = try env.projectPin(cwd, store);
    const selected = if (pin) |p|
        try store.pinned(p) orelse return error.UnknownGeneration
    else
        try store.current() orelse return error.NoGeneration;
    return store.open(selected);
}

const Options = struct {
    name: Bytes,
    preview: bool,
    argv: []const Bytes,

    fn parse(args: []const Bytes) !Options {
        if (args.len == 0 or mem.startsWith(u8, args[0], "--")) return error.MissingTool;
        var preview = false;
        var i: usize = 1;
        while (i < args.len) : (i += 1) {
            if (common.eq(args[i], "--")) {
                i += 1;
                break;
            }
            if (common.eq(args[i], "--dry-run") or common.eq(args[i], "--json")) {
                preview = true;
            } else if (mem.startsWith(u8, args[i], "--")) {
                return error.InvalidArguments;
            } else {
                break;
            }
        }
        return .{ .name = args[0], .preview = preview, .argv = args[i..] };
    }
};

fn execute(store: env.Store, cwd: Bytes, args: []const Bytes, out: *Io.Writer) !u8 {
    const opts = try Options.parse(args);
    var map = try selectedIndex(store, cwd);
    defer map.deinit();
    const e = try env.lookup(map.bytes, opts.name) orelse return error.UnknownTool;
    const caps = .{
        .write_stdout = e.cap_flags & 1 != 0,
        .clock_ns = e.cap_flags & 2 != 0,
        .exit_code = e.cap_flags & 4 != 0,
    };
    if (opts.preview) {
        const digest = fmt.bytesToHex(e.blake3, .lower);
        try std.json.Stringify.value(.{
            .tool_name = e.tool_name,
            .store_path = e.store_path,
            .valid = &digest,
            .blake3 = &digest,
            .exec_mode = @tagName(e.exec_mode),
            .cap_flags = e.cap_flags,
            .hostcalls = if (e.exec_mode == .sfi_hostcall) caps else null,
        }, .{}, out);
        try out.writeByte('\n');
        return 0;
    }
    return switch (e.exec_mode) {
        .os_sandbox => runOs(store, e, opts.argv),
        .sfi_hostcall => runGuest(store, e, opts.argv, out),
    };
}

const builtin = @import("builtin");
const sandbox = "/usr/bin/sandbox-exec";
// Pass the canonical executable as data, never as profile source.
const profile =
    \\(version 1)
    \\(deny default)
    \\(allow process-exec (literal (param "TOOL")))
    \\(allow file-read* (literal "/") (literal (param "TOOL"))
    \\    (subpath "/usr/lib") (subpath "/System/Library"))
    \\(allow sysctl-read)
;

fn hasSandbox(io: Io) !bool {
    if (builtin.os.tag != .macos) return false;
    Io.Dir.accessAbsolute(io, sandbox, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

fn runOs(store: env.Store, e: env.Entry, args: []const Bytes) !u8 {
    if (builtin.os.tag == .windows) return error.UnsupportedPlatform;
    const a = store.arena;
    const path = try Io.Dir.realPathFileAbsoluteAlloc(store.io, e.store_path, a);
    var argv: std.ArrayList(Bytes) = .empty;
    if (try hasSandbox(store.io)) {
        try argv.appendSlice(a, &.{ sandbox, "-D", try fmt.allocPrint(a, "TOOL={s}", .{path}), "-p", profile });
    }
    try argv.append(a, path);
    try argv.appendSlice(a, args);
    var clean = process.Environ.Map.init(a);
    defer clean.deinit();
    try clean.put("BLAZE_CAP_FLAGS", try fmt.allocPrint(a, "{d}", .{e.cap_flags}));
    try clean.put("BLAZE_EXEC_MODE", @tagName(e.exec_mode));
    if (!mem.eql(u8, &e.blake3, &try toolHash(store, path))) return error.DigestMismatch;
    var child = try process.spawn(store.io, .{
        .argv = argv.items,
        .environ_map = &clean,
        .cwd = .{ .path = "/" },
        .stdin = .ignore,
    });
    defer child.kill(store.io);
    return switch (try child.wait(store.io)) {
        .exited => |code| code,
        .signal => |sig| std.math.cast(u8, 128 + @as(u32, @intCast(@backingInt(sig)))) orelse error.UnknownSignal,
        .stopped, .unknown => error.AbnormalTermination,
    };
}

const sfi = @import("../codegen/sfi/in_daemon_sfi.zig");
const worker = @import("worker/client.zig");

// The guest ABI receives only a bounded argv and capability environment at
// heap offset zero: argc (u32 LE), NUL-terminated argv, then BLAZE_CAP_FLAGS.
// Authority comes from the hostcall mask, never from mutable guest bytes.
fn runGuest(store: env.Store, e: env.Entry, args: []const Bytes, out: *Io.Writer) !u8 {
    if (comptime !sfi.supported) return error.UnsupportedPlatform;
    const image = Io.Dir.cwd().readFileAlloc(store.io, e.store_path, store.arena, .limited(65536)) catch |err|
        return common.diagnose("cannot read '{s}' ({t})", .{ e.store_path, err });
    if (!mem.eql(u8, &e.blake3, &env.digest(image))) return error.DigestMismatch;
    if (image.len % 4 != 0) return error.InvalidGuest;
    const words = try store.arena.alloc(u32, image.len / 4);
    @memcpy(mem.sliceAsBytes(words), image);
    try sfi.verify(.capabilities, words);
    var input: [65536]u8 = @splat(0);
    var w = Io.Writer.fixed(&input);
    try w.writeInt(u32, std.math.cast(u32, args.len + 1) orelse return error.TooManyArguments, .little);
    try w.print("{s}\x00", .{e.tool_name});
    for (args) |arg| try w.print("{s}\x00", .{arg});
    try w.print("BLAZE_CAP_FLAGS={d}\x00\x00", .{e.cap_flags});

    const result = worker.sandbox(store.arena, .{ .env = .{
        .image = image,
        .input = &input,
        .caps = e.cap_flags,
    } }) catch |err| switch (err) {
        error.Timeout => return error.GuestTimeout,
        error.Disconnected => return error.GuestFailed,
        else => return err,
    };
    const code = std.math.cast(u8, result.value) orelse return error.GuestFailed;
    try out.writeAll(result.stdout);
    return code;
}

test "env exec preserves child flags after separator" {
    const t = std.testing;
    const opts = try Options.parse(&.{ "x", "--", "--json", "--dry-run" });
    try t.expect(!opts.preview);
    try t.expectEqualStrings("--json", opts.argv[0]);
    try t.expectEqualStrings("--dry-run", opts.argv[1]);
    try t.expectError(error.MissingTool, Options.parse(&.{}));
    try t.expectError(error.InvalidArguments, Options.parse(&.{ "x", "--bad" }));
}

test "env exec maps selected generation, previews without spawning and returns OS exit" {
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const store: env.Store = .{ .arena = arena.allocator(), .io = t.io, .root = ".zig-cache/tmp/" ++ tmp.sub_path };
    var tools = [_]env.Entry{
        .{ .tool_name = "foreign", .store_path = "/usr/bin/false", .blake3 = try toolHash(store, "/usr/bin/false") },
        .{
            .tool_name = "guest",
            .store_path = "/missing/guest",
            .blake3 = @splat(7),
            .exec_mode = .sfi_hostcall,
            .cap_flags = 5,
        },
    };
    _ = try store.switchGeneration(try env.encode(store.arena, &tools), "test");
    var buf: [1024]u8 = undefined;
    var out = Io.Writer.fixed(&buf);
    try t.expectEqual(0, try execute(store, store.root, &.{ "guest", "--dry-run", "--json" }, &out));
    const json = try std.json.parseFromSliceLeaky(std.json.Value, store.arena, out.buffered(), .{});
    try t.expectEqualStrings("sfi_hostcall", json.object.get("exec_mode").?.string);
    try t.expectEqualStrings("/missing/guest", json.object.get("store_path").?.string);
    try t.expectEqual(5, json.object.get("cap_flags").?.integer);
    try t.expectError(error.UnknownTool, execute(store, store.root, &.{"unknown"}, &out));
    // A translated parent starts the x86-64 half of a tool, and the profile hides Rosetta's runtime from it.
    var translated: c_int = 0;
    var size: usize = @sizeOf(c_int);
    if (std.c.sysctlbyname("sysctl.proc_translated", &translated, &size, null, 0) == 0 and translated == 1) {
        return error.SkipZigTest;
    }
    try t.expectEqual(1, try execute(store, store.root, &.{"foreign"}, &out));
}

test "env exec invokes verified SFI image with guest argv and rejects changed bytes" {
    if (comptime !sfi.supported) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const store: env.Store = .{ .arena = arena.allocator(), .io = t.io, .root = ".zig-cache/tmp/" ++ tmp.sub_path };
    var words: [8]u32 = undefined;
    var builder = @import("../accel/inproc_sfi_exec.zig").SfiBuilder{ .storage = &words };
    try builder.movz(1, 6);
    try builder.movz(2, 1);
    try builder.cap(.write_stdout);
    try builder.movz(1, 37);
    try builder.cap(.exit_code);
    try builder.exit();
    const image = mem.sliceAsBytes(builder.words());
    try tmp.dir.writeFile(t.io, .{ .sub_path = "guest", .data = image });
    const path = try tmp.dir.realPathFileAlloc(t.io, "guest", store.arena);
    var entries = [_]env.Entry{.{
        .tool_name = "g",
        .store_path = path,
        .blake3 = env.digest(image),
        .exec_mode = .sfi_hostcall,
        .cap_flags = 5,
    }};
    _ = try store.switchGeneration(try env.encode(store.arena, &entries), "guest");
    var buf: [128]u8 = undefined;
    var out = Io.Writer.fixed(&buf);
    try t.expectEqual(37, try execute(store, store.root, &.{ "g", "--", "A" }, &out));
    try t.expectEqualStrings("A", out.buffered());
    entries[0].cap_flags = 4;
    _ = try store.switchGeneration(try env.encode(store.arena, &entries), "no-output");
    try t.expectEqual(37, try execute(store, store.root, &.{ "g", "--", "B" }, &out));
    try t.expectEqualStrings("A", out.buffered());
    try tmp.dir.writeFile(t.io, .{ .sub_path = "guest", .data = "changed" });
    try t.expectError(error.DigestMismatch, execute(store, store.root, &.{"g"}, &out));
}
