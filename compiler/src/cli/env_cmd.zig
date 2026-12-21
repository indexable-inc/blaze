const std = @import("std");
const env = @import("../store/env_index.zig");
const common = @import("common.zig");
const Bytes = common.Bytes;
pub fn hook(init: std.process.Init, args: []const Bytes, out: *std.Io.Writer, store: env.Store) !u8 {
    if (args.len == 0) return error.MissingShell;
    const shell = std.meta.stringToEnum(env.Shell, args[0]) orelse return error.UnsupportedShell;
    if (args.len == 1) {
        try env.renderShellHook(shell, try std.process.executablePathAlloc(init.io, store.arena), out);
    } else if (args.len == 2 and common.eq(args[1], "--refresh")) {
        try env.computeEnvDelta(try std.process.currentPathAlloc(init.io, store.arena), store, shell, out);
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
    \\blaze env resolve <tool> [--json]
    \\blaze env switch <manifest> | rollback | generations [--json]
    \\blaze env delta <old_dir> <new_dir> [--json]
    \\Manifest: {"label":"stable","tools":[{"tool_name":"demo","store_path":"/store/bin/demo","blaze_compiled":true,"cap_flags":0}]}
    \\Optional blake3 is a 64-digit hex digest. Foreign tools default to os_sandbox.
    \\For function deltas, <binary>.functions lists one hex FnValId and decimal span length per line.
    \\
;

fn toolHash(store: env.Store, path: Bytes) ![32]u8 {
    const file = try std.Io.Dir.cwd().openFile(store.io, path, .{});
    defer file.close(store.io);
    const size = try file.length(store.io);
    if (size == 0) return error.EmptyTool;
    var map = try file.createMemoryMap(store.io, .{ .len = size, .protection = .{ .read = true, .write = false } });
    defer map.destroy(store.io);
    return env.digest(map.memory);
}
fn install(store: env.Store, path: Bytes) !env.Generation {
    const a = store.arena;
    const raw = try std.Io.Dir.cwd().readFileAlloc(store.io, path, a, .limited(64 << 20));
    if (std.mem.startsWith(u8, raw, "BZEN")) return store.switchGeneration(raw, std.fs.path.basename(path));
    const manifest = try std.json.parseFromSliceLeaky(Manifest, a, raw, .{});
    const entries = try a.alloc(env.Entry, manifest.tools.len);
    for (entries, manifest.tools) |*e, tool| {
        const hash = try toolHash(store, tool.store_path);
        if (tool.blake3) |hex| {
            var wanted: [32]u8 = undefined;
            if (hex.len != 64 or !std.mem.eql(u8, &hash, try std.fmt.hexToBytes(&wanted, hex))) return error.DigestMismatch;
        }
        e.* = .{ .tool_name = tool.tool_name, .store_path = tool.store_path, .blake3 = hash, .exec_mode = tool.exec_mode orelse if (tool.blaze_compiled) .sfi_hostcall else .os_sandbox, .cap_flags = tool.cap_flags };
    }
    return store.switchGeneration(try env.encode(a, entries), manifest.label);
}
pub fn command(init: std.process.Init, args: []const Bytes, out: *std.Io.Writer) !u8 {
    const eq = common.eq;
    if (args.len == 0 or eq(args[0], "--help")) {
        try out.writeAll(usage);
        return 0;
    }
    const a = init.arena.allocator();
    const root = (try @import("../store/toolchain.zig").Store.init(init)).root;
    const store: env.Store = .{ .io = init.io, .arena = a, .root = root };
    const cmd = args[0];
    if (eq(cmd, "hook")) return hook(init, args[1..], out, store);
    const flag = eq(args[args.len - 1], "--json");
    const json = flag or common.cfg.format == .json;
    const n = args.len - @as(usize, @intFromBool(flag));
    if (eq(cmd, "delta") and n == 3) {
        const stats = try @import("../store/fn_delta.zig").compareDirectories(init.io, init.gpa, args[1], args[2]);
        if (json) try std.json.Stringify.value(stats, .{}, out) else try out.print("{d} reused, {d} transferred ({d}/{d} bytes)", .{ stats.reused, stats.transferred, stats.transferred_bytes, stats.total_bytes });
    } else if (eq(cmd, "resolve") and n == 2) {
        const pin = try env.projectPin(try std.process.currentPathAlloc(init.io, a), store);
        const selected = if (pin) |p| try store.pinned(p) orelse return error.UnknownGeneration else try store.current() orelse return error.NoGeneration;
        var map = try store.open(selected);
        defer map.deinit();
        const e = try env.lookup(map.bytes, args[1]) orelse return error.UnknownTool;
        if (!std.mem.eql(u8, &e.blake3, &try toolHash(store, e.store_path))) return error.DigestMismatch;
        if (json) try std.json.Stringify.value(.{ .tool_name = e.tool_name, .store_path = e.store_path, .blake3 = &std.fmt.bytesToHex(e.blake3, .lower), .exec_mode = @tagName(e.exec_mode), .cap_flags = e.cap_flags }, .{}, out) else try out.writeAll(e.store_path);
    } else if (eq(cmd, "generations") and n == 1) {
        const current = try store.current();
        if (json) try out.writeByte('[');
        for (try store.generations(), 0..) |g, i| {
            const active = current != null and current.?.id == g.id;
            if (i != 0) try out.writeByte(if (json) ',' else '\n');
            if (json) try std.json.Stringify.value(.{ .id = g.id, .parent = g.parent, .label = g.label, .current = active }, .{}, out) else try out.print("{s} {d} {s}", .{ if (active) "*" else " ", g.id, g.label });
        }
        if (json) try out.writeByte(']');
    } else {
        const g = if (eq(cmd, "switch") and n == 2) try install(store, args[1]) else if (eq(cmd, "rollback") and n == 1) try store.rollback() else return common.diagnose("{s}", .{usage});
        if (json) try std.json.Stringify.value(.{ .id = g.id, .label = g.label }, .{}, out) else try out.print("{d} {s}", .{ g.id, g.label });
    }
    try out.writeByte('\n');
    return 0;
}
