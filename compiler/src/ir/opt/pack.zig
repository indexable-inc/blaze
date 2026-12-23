//! Per-function packs. Each slot holds a base and the small difference
//! from it. Both are independently usable, so interrupted or competing
//! writers can cost hits only. Check the entire file before decoding a row.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ssa/mod.zig");
const squeeze = @import("../../fast/squeeze.zig");
const add = @import("../ssa/digest.zig").add;
const publication = @import("../../store/publication.zig");

const Hash = std.crypto.hash.sha2.Sha256;
pub const Key = [32]u8;
const A = std.mem.Allocator;
const S = []const u8;
const Io = std.Io;

pub const Goal = enum { build, speed, size };

pub const Options = struct {
    goal: Goal = .build,
    name: S,
    omit_instructions: if (builtin.is_test) bool else void = if (builtin.is_test) false else {},
};

const Row = struct { bytes: S, base: bool };
const limit = 64 << 20;

// Slot names choose local files. Only code and encoding inputs travel.
fn namespace(options: Options, target: S, cpu: @import("../../cpu_features.zig").CpuFeatures, personality: bool, round: ?usize) Key {
    var h = Hash.init(.{});
    h.update("blaze.pack.v2");
    h.update(&@import("sources").native);
    add(&h, @as(S, builtin.zig_version_string));
    add(&h, .{ builtin.cpu.arch, builtin.os.tag, builtin.mode, builtin.is_test, target, cpu.mask(), personality, options.goal, round });
    if (builtin.is_test) add(&h, options.omit_instructions);
    return h.finalResult();
}

test "native pack domain ignores output paths and topology but distinguishes instructions" {
    const a = namespace(.{ .name = "/a/out" }, "aarch64_macos", .{}, false, null);
    const b = namespace(.{ .name = "/b/out" }, "aarch64_macos", .{ .perflevel0_cpus = 4, .l1d_bytes = 65536 }, false, null);
    const c = namespace(.{ .name = "/a/out" }, "aarch64_macos", .{ .crc32 = true }, false, null);
    try std.testing.expectEqualSlices(u8, &a, &b);
    try std.testing.expect(!std.mem.eql(u8, &a, &c));
}

pub const Store = struct {
    a: A,
    io: Io,
    options: Options,
    domain: Key,
    paths: [2]S,
    rows: std.AutoHashMapUnmanaged(Key, Row) = .empty,
    keys: []?Key,
    hits: usize = 0,

    pub fn openPack(a: A, io: Io, home: S, options: Options, target: []const u8, cpu: @import("../../cpu_features.zig").CpuFeatures, m: *const ssa.Module, round: ?usize) !Store {
        const domain = namespace(options, target, cpu, m.personality != null, round);
        const slot: u8 = @truncate(std.hash.Wyhash.hash(0, options.name));
        const path = if (round) |r| try std.fmt.allocPrint(a, "{s}/.blaze/store/opt-1/{x:0>2}.{s}.{d}", .{ home, slot, @tagName(options.goal), r }) else try std.fmt.allocPrint(a, "{s}/.blaze/store/native-1/{x:0>2}", .{ home, slot });
        var s: Store = .{ .a = a, .io = io, .options = options, .domain = domain, .paths = .{ path, try std.mem.concat(a, u8, &.{ path, ".changes" }) }, .keys = try a.alloc(?Key, m.functions.items.len) };
        @memset(s.keys, null);
        for (s.paths, 0..) |file, i| {
            const bytes = Io.Dir.cwd().readFileAlloc(io, file, a, .limited(limit)) catch |err| switch (err) {
                error.FileNotFound, error.StreamTooLong => continue,
                else => return err,
            };
            try s.read(bytes, i == 0);
        }
        return s;
    }

    fn sum(s: *const Store, bytes: S) Key {
        var h = Hash.init(.{});
        h.update(&s.domain);
        h.update(bytes);
        return h.finalResult();
    }

    fn read(s: *Store, bytes: S, base: bool) !void {
        if (bytes.len < 32 or !std.mem.eql(u8, bytes[0..32], &s.sum(bytes[32..]))) return;
        var rest = bytes[32..];
        while (rest.len >= 36) {
            const n = std.mem.readInt(u32, rest[32..36], .little);
            const key = rest[0..32].*;
            rest = rest[36..];
            if (n > rest.len) return;
            const slot = try s.rows.getOrPut(s.a, key);
            if (!slot.found_existing) slot.value_ptr.* = .{ .bytes = rest[0..n], .base = base };
            rest = rest[n..];
        }
    }

    pub fn lookup(s: *Store, i: usize, key: Key) ?squeeze.Reader {
        s.keys[i] = key;
        const old = s.rows.get(key) orelse return null;
        return .{ .by = {}, .bytes = old.bytes };
    }

    pub fn publish(s: *Store, results: anytype, comptime encode: anytype) A.Error!void {
        var outside: usize = 0;
        var made: usize = 0;
        for (s.keys) |maybe| {
            const key = maybe orelse continue;
            if (s.rows.get(key)) |old| {
                s.hits += 1;
                if (old.base) continue;
            } else made += 1;
            outside += 1;
        }
        if (made == 0) return;
        const replace = outside > s.keys.len / 8;
        var w: squeeze.Writer = .{ .by = {}, .a = s.a };
        var seen: std.AutoHashMapUnmanaged(Key, void) = .empty;
        for (s.keys, results) |maybe, *result| {
            const key = maybe orelse continue;
            const old = s.rows.get(key);
            if (!replace and old != null and old.?.base) continue;
            if ((try seen.getOrPut(s.a, key)).found_existing) continue;
            try w.bytes.appendSlice(s.a, &key);
            const pos = w.bytes.items.len;
            try w.bytes.appendNTimes(s.a, 0, 4);
            if (old) |row| {
                try w.bytes.appendSlice(s.a, row.bytes);
            } else if (!try encode(&w, result)) return;
            if (w.bytes.items.len > limit - 32) return;
            std.mem.writeInt(u32, w.bytes.items[pos..][0..4], @intCast(w.bytes.items.len - pos - 4), .little);
        }
        publication.write(s.io, Io.Dir.cwd(), s.paths[@intFromBool(!replace)], &.{ &s.sum(w.bytes.items), w.bytes.items }, .{ .kind = .private, .make_path = true }) catch |err| {
            std.debug.print("could not keep native code for the next build ({t})\n", .{err});
        };
    }
};
