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
    files: if (builtin.is_test) ?*Files else void = if (builtin.is_test) null else {},
    goal: Goal = .build,
    name: S,
    omit_instructions: if (builtin.is_test) bool else void = if (builtin.is_test) false else {},
};

/// Test storage below the wire format. Readers own a snapshot even when
/// another optimization round replaces the same slot.
pub const Files = struct {
    a: A,
    contents: std.StringHashMapUnmanaged(S) = .empty,

    pub fn deinit(files: *Files) void {
        var it = files.contents.iterator();
        while (it.next()) |entry| {
            files.a.free(entry.key_ptr.*);
            files.a.free(entry.value_ptr.*);
        }
        files.contents.deinit(files.a);
    }

    fn write(files: *Files, path: S, sum_bytes: Key, bytes: S) A.Error!void {
        const next = try std.mem.concat(files.a, u8, &.{ &sum_bytes, bytes });
        errdefer files.a.free(next);
        if (files.contents.getPtr(path)) |old| {
            files.a.free(old.*);
            old.* = next;
            return;
        }
        const name = try files.a.dupe(u8, path);
        errdefer files.a.free(name);
        try files.contents.put(files.a, name, next);
    }
};

const Row = struct { bytes: S, base: bool };
const limit = 64 << 20;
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
        var h = Hash.init(.{});
        h.update(&@import("sources").native);
        h.update(builtin.zig_version_string);
        add(&h, .{ builtin.cpu.arch, builtin.os.tag, builtin.mode, builtin.is_test, target, cpu, m.personality != null });
        inline for (comptime std.meta.fieldNames(Options)) |field| {
            if (comptime !std.mem.eql(u8, field, "files")) add(&h, @field(options, field));
        }
        add(&h, round);
        const slot: u8 = @truncate(std.hash.Wyhash.hash(0, options.name));
        const path = if (round) |r| try std.fmt.allocPrint(a, "{s}/.blaze/store/opt-1/{x:0>2}.{s}.{d}", .{ home, slot, @tagName(options.goal), r }) else try std.fmt.allocPrint(a, "{s}/.blaze/store/native-1/{x:0>2}", .{ home, slot });
        var s: Store = .{ .a = a, .io = io, .options = options, .domain = h.finalResult(), .paths = .{ path, try std.mem.concat(a, u8, &.{ path, ".changes" }) }, .keys = try a.alloc(?Key, m.functions.items.len) };
        @memset(s.keys, null);
        for (s.paths, 0..) |file, i| {
            if (builtin.is_test) if (options.files) |files| {
                try s.read(try a.dupe(u8, files.contents.get(file) orelse continue), i == 0);
                continue;
            };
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
        const path = s.paths[@intFromBool(!replace)];
        const checksum = s.sum(w.bytes.items);
        if (builtin.is_test) if (s.options.files) |files| return files.write(path, checksum, w.bytes.items);
        publication.write(s.io, Io.Dir.cwd(), path, &.{ &checksum, w.bytes.items }, .{ .kind = .private, .make_path = true }) catch |err| {
            std.debug.print("could not keep native code for the next build ({t})\n", .{err});
        };
    }
};
