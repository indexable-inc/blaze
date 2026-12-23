//! Code before relocation. Each slot holds a base and the small difference
//! from it. Both are independently usable, so interrupted or competing
//! writers can cost hits only. Check the entire file before decoding a row.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ir/ssa/mod.zig");
const squeeze = @import("../fast/squeeze.zig");
const add = @import("../ir/ssa/digest.zig").add;
const publication = @import("../store/publication.zig");
const tables = @import("unwind_tables.zig");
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

// The rest of Frame.saved is undefined.
pub const Frame = struct {
    base: u8,
    size: u32,
    saved: []const tables.Frame.Saved,

    pub fn of(f: *const ?tables.Frame) ?Frame {
        if (f.*) |*x| {
            return .{ .base = x.base, .size = x.size, .saved = x.saved[0..x.len] };
        }
        return null;
    }

    pub fn unpack(f: Frame) tables.Frame {
        var out: tables.Frame = .{ .base = f.base, .size = f.size };
        for (f.saved) |s| out.keep(s.reg, s.below);
        return out;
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

    pub fn open(a: A, io: Io, home: S, options: Options, target: @import("executable.zig").Target, cpu: @import("../cpu_features.zig").CpuFeatures, m: *const ssa.Module) !Store {
        return openPack(a, io, home, options, target, cpu, m, null);
    }

    pub fn openPack(a: A, io: Io, home: S, options: Options, target: @import("executable.zig").Target, cpu: @import("../cpu_features.zig").CpuFeatures, m: *const ssa.Module, round: ?usize) !Store {
        var h = Hash.init(.{});
        h.update(&@import("sources").native);
        h.update(builtin.zig_version_string);
        add(&h, .{ builtin.cpu.arch, builtin.os.tag, builtin.mode, builtin.is_test, target, cpu, m.personality != null, options, round });
        const slot: u8 = @truncate(std.hash.Wyhash.hash(0, options.name));
        const path = if (round) |r| try std.fmt.allocPrint(a, "{s}/.blaze/store/opt-1/{x:0>2}.{s}.{d}", .{ home, slot, @tagName(options.goal), r }) else try std.fmt.allocPrint(a, "{s}/.blaze/store/native-1/{x:0>2}", .{ home, slot });
        var s: Store = .{ .a = a, .io = io, .options = options, .domain = h.finalResult(), .paths = .{ path, try std.mem.concat(a, u8, &.{ path, ".changes" }) }, .keys = try a.alloc(?Key, m.functions.items.len) };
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

    /// Called by disjoint jobs after inlining, vectorization and publication
    /// of the exact callee masks seen by this allocation. Numbers in the SSA
    /// are relocation targets. The merge resolves their addresses anew.
    pub fn take(s: *Store, a: A, i: usize, f: *const ssa.Function, masks: ?[]const u32, result: anytype) A.Error!bool {
        if (f.machine != null) return false;
        var h = Hash.init(.{});
        var body = f.*;
        body.name = "";
        if (builtin.is_test and s.options.omit_instructions) body.insts = .{};
        add(&h, body);
        if (masks) |table| {
            for (f.insts.items(.op), f.insts.items(.aux)) |op, id| if (op == .call) {
                if (id >= table.len) return false;
                add(&h, table[id]);
            };
        }
        const key = h.finalResult();
        var r = s.lookup(i, key) orelse return false;
        const T = std.meta.Child(@TypeOf(result));
        const x = r.one(a, T.Saved) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.OutOfStep => return false,
        };
        result.restore(x);
        return true;
    }

    pub fn lookup(s: *Store, i: usize, key: Key) ?squeeze.Reader {
        s.keys[i] = key;
        const old = s.rows.get(key) orelse return null;
        return .{ .by = {}, .bytes = old.bytes };
    }

    /// After all checks and before addresses are written into the patches.
    pub fn capture(s: *Store, results: anytype) A.Error!void {
        return s.publish(results, saveCode);
    }

    fn saveCode(w: *squeeze.Writer, result: anytype) A.Error!bool {
        const saved = result.save(result.frame catch return false);
        try w.one(@TypeOf(saved), &saved);
        return true;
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
