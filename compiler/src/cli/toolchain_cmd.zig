//! Thin driver over the store. Local imports never execute the candidate binary.
const std = @import("std");
const t = @import("../store/toolchain.zig");
const common = @import("common.zig");
const Bytes = common.Bytes;
const eq = common.eq;
const diagnose = common.diagnose;
const Writer = std.Io.Writer;
const Init = std.process.Init;

const usage =
    \\blaze toolchain list|current [--json]
    \\blaze toolchain install <version|path> [--from-local=<bin>]
    \\blaze toolchain use <version|entry> [--also-zig]
    \\blaze toolchain pin <version>
    \\blaze toolchain gc
    \\blaze self update [--from-local=<bin>] [--dry-run] [--also-zig]
    \\
;

const Action = enum { list, current, install, use, pin, gc, update };

pub fn command(init: Init, cmd: Bytes, args: []const Bytes, out: *Writer) !u8 {
    if (args.len == 1 and eq(args[0], "--help")) {
        try out.writeAll(usage);
        return 0;
    }
    if (args.len == 0) return diagnose("{s}", .{usage});
    const self = eq(cmd, "self");
    if (!self and eq(args[0], "_refresh-update-state") and args.len == 1) {
        var s = t.Store.init(init) catch return 0;
        s.refresh() catch return 0;
        return 0;
    }
    const action = std.meta.stringToEnum(Action, args[0]) orelse return diagnose("{s}", .{usage});
    if (self != (action == .update)) return diagnose("{s}", .{usage});
    var s = try t.Store.init(init);
    var json = common.cfg.format == .json;
    var local: ?Bytes = null;
    var arg: ?Bytes = null;
    var dry = false;
    var also_zig = false;
    const prefix = "--from-local=";
    for (args[1..]) |value| {
        if ((action == .list or action == .current) and eq(value, "--json")) {
            json = true;
        } else if ((action == .install or self) and local == null and std.mem.startsWith(u8, value, prefix) and value.len > prefix.len) {
            local = value[prefix.len..];
        } else if (self and eq(value, "--dry-run")) {
            dry = true;
        } else if ((action == .use or self) and eq(value, "--also-zig")) {
            also_zig = true;
        } else if ((action == .install or action == .pin or action == .use) and arg == null and value.len > 0 and value[0] != '-') {
            arg = value;
        } else return diagnose("unexpected argument '{s}' for {s} {s}", .{ value, cmd, args[0] });
    }
    switch (action) {
        .list => {
            const entries = try s.list();
            if (json) {
                try out.writeByte('[');
                for (entries, 0..) |e, index| {
                    if (index != 0) try out.writeByte(',');
                    try std.json.Stringify.value(.{
                        .version = e.version,
                        .blake3 = @as(Bytes, e.hash[0..]),
                        .prefix = @as(Bytes, e.hash[0..12]),
                        .name = e.name,
                        .active = e.active,
                        .size = e.size,
                    }, .{}, out);
                }
                try out.writeAll("]\n");
            } else for (entries) |e| {
                try out.print("{s} {s} {s} {d} bytes\n", .{ if (e.active) "*" else " ", e.version, e.hash[0..12], e.size });
            }
        },
        .current => {
            const pin = try s.projectPin();
            var version: Bytes = t.current_version;
            var path: Bytes = s.root;
            for (try s.list()) |e| {
                if (!e.active) continue;
                version = e.version;
                path = try std.fs.path.join(init.arena.allocator(), &.{ s.root, "toolchains", e.name });
                break;
            }
            if (json) {
                try std.json.Stringify.value(.{ .version = version, .pin = pin, .store_path = path }, .{}, out);
                try out.writeByte('\n');
            } else try out.print("active: {s}\npin: {s}\nstore: {s}\n", .{ version, pin orelse "(none)", path });
        },
        .use => {
            const value = arg orelse return diagnose("{s}", .{usage});
            try s.use(value, also_zig);
            try out.print("active: {s}\n", .{value});
        },
        .pin => {
            const value = arg orelse return diagnose("{s}", .{usage});
            try s.pin(value);
            try out.print("pinned {s} in .blaze-toolchain\n", .{value});
        },
        .gc => try out.print("removed {d} toolchains\n", .{try s.gc()}),
        .install, .update => {
            if (!self and arg == null) return diagnose("{s}", .{usage});
            var version = arg;
            if (arg) |value| {
                if (!t.validVersion(value)) {
                    if (local != null) return diagnose("invalid version '{s}'", .{value});
                    local = value;
                    version = null;
                }
            }
            const entry = if (local) |path| blk: {
                const a = init.arena.allocator();
                const bytes = std.Io.Dir.cwd().readFileAlloc(init.io, path, a, .limited(1 << 30)) catch |err|
                    return diagnose("cannot read '{s}' ({s})", .{ path, @errorName(err) });
                if (bytes.len == 0) return diagnose("empty toolchain binary '{s}'", .{path});
                const source = if (version) |v| Local{ .version = v } else try identify(init, path, bytes);
                if (dry) {
                    if (source.blake3) |hash| if (!eq(hash, &t.digest(bytes))) return error.DigestMismatch;
                    try out.print("would install and activate {s} from {s}\n", .{ source.version, path });
                    return 0;
                }
                break :blk try s.install(source.version, bytes, source.blake3);
            } else blk: {
                const release = try s.release(version);
                if (self) {
                    var active: Bytes = t.current_version;
                    for (try s.list()) |e| if (e.active) {
                        active = e.version;
                        break;
                    };
                    if (!t.isNewerVersion(release.version, active)) {
                        try out.print("already up to date ({s})\n", .{active});
                        return 0;
                    }
                    if (dry) {
                        try out.print("would install and activate {s} from {s}\n", .{ release.version, release.url });
                        return 0;
                    }
                }
                break :blk try s.installRelease(release);
            };
            if (self) try s.use(entry.name, also_zig);
            try out.print("{s} {s}\n", .{ if (self) "activated" else "installed", entry.name });
        },
    }
    return 0;
}

const Local = struct { version: Bytes, blake3: ?Bytes = null };

fn identify(init: Init, path: Bytes, bytes: Bytes) !Local {
    const a = init.arena.allocator();
    const name = std.fs.path.basename(path);
    const stem = if (std.mem.endsWith(u8, name, ".exe")) name[0 .. name.len - 4] else name;
    if (eq(stem, "blaze") or eq(stem, "blaze-zig")) {
        const metadata = try std.fs.path.join(a, &.{ std.fs.path.dirname(path) orelse ".", "manifest.json" });
        const raw = std.Io.Dir.cwd().readFileAlloc(init.io, metadata, a, .limited(65536)) catch |err| switch (err) {
            error.FileNotFound => null,
            else => return err,
        };
        if (raw) |data| {
            const m = try std.json.parseFromSliceLeaky(struct { version: Bytes, blake3: Bytes }, a, data, .{ .ignore_unknown_fields = true });
            if (!t.validVersion(m.version)) return error.InvalidVersion;
            return .{ .version = m.version, .blake3 = m.blake3 };
        }
    }
    const suffix = if (std.mem.startsWith(u8, stem, "blaze-zig-")) stem["blaze-zig-".len..] else if (std.mem.startsWith(u8, stem, "blaze-")) stem["blaze-".len..] else stem;
    const v = if (std.mem.startsWith(u8, suffix, "v")) suffix[1..] else suffix;
    if (t.validVersion(v)) return .{ .version = v };
    const hash = t.digest(bytes);
    return .{ .version = try std.fmt.allocPrint(a, "0.0.0+local.{s}", .{hash[0..12]}) };
}
