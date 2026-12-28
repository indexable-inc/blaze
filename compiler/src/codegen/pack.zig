//! Per-function packs. Each slot holds a base and the small difference
//! from it. Both are independently usable, so interrupted or competing
//! writers can cost hits only. Check the entire file before decoding a row.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ir/ssa/mod.zig");
const squeeze = @import("../fast/squeeze.zig");
const add = ssa.digest.add;
const publication = @import("../store/publication.zig");
const work_pool = @import("../fast/work_pool.zig");

const Hash = std.crypto.hash.Blake3;
const mem = std.mem;
const testing = std.testing;
const cpu_features = @import("../cpu_features.zig");
const heap = std.heap;
pub const Key = [32]u8;
const A = std.mem.Allocator;
const S = []const u8;
const Io = std.Io;
const chunk_bytes: usize = 256 << 10;

pub const Goal = enum { build, speed, size };

/// Which cache file and namespace a pack serves.
pub const Stage = enum {
    native,
    opt,
};

fn finish(h: *Hash) Key {
    var out: Key = undefined;
    h.final(&out);
    return out;
}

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
        const next = try mem.concat(files.a, u8, &.{ &sum_bytes, bytes });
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

// Slot names and test storage choose where bytes live. Only code and encoding inputs travel.
fn namespace(
    options: Options,
    target: S,
    cpu: cpu_features.CpuFeatures,
    personality: bool,
    stage: Stage,
) Key {
    var h = Hash.init(.{});
    h.update("blaze.pack.v4");
    h.update(&@import("sources").native);
    add(&h, @as(S, builtin.zig_version_string));
    add(&h, .{
        builtin.cpu.arch.endian(), @as(u8, @bitSizeOf(usize)),
        builtin.mode,              builtin.is_test,
        target,                    cpu.mask(),
        personality,               options.goal,
        stage,                     @import("../ir/opt.zig").passes.key(),
    });
    if (builtin.is_test) add(&h, options.omit_instructions);
    return finish(&h);
}

test "native pack domain ignores output paths and topology but distinguishes instructions" {
    const a = namespace(.{ .name = "/a/out" }, "aarch64_macos", .{}, false, .native);
    const b = namespace(
        .{ .name = "/b/out" },
        "aarch64_macos",
        .{ .perflevel0_cpus = 4, .l1d_bytes = 65536 },
        false,
        .native,
    );
    const c = namespace(.{ .name = "/a/out" }, "aarch64_macos", .{ .crc32 = true }, false, .native);
    const d = namespace(.{ .name = "/a/out" }, "aarch64_macos", .{}, false, .opt);
    try testing.expectEqualSlices(u8, &a, &b);
    try testing.expect(!mem.eql(u8, &a, &c));
    try testing.expect(!mem.eql(u8, &a, &d));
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

    pub fn openPack(
        a: A,
        io: Io,
        home: S,
        options: Options,
        target: S,
        cpu: cpu_features.CpuFeatures,
        m: *const ssa.Module,
        stage: Stage,
    ) !Store {
        return openPackWithTeam(a, io, home, options, target, cpu, m, stage, null);
    }

    pub fn openPackWithTeam(
        a: A,
        io: Io,
        home: S,
        options: Options,
        target: S,
        cpu: cpu_features.CpuFeatures,
        m: *const ssa.Module,
        stage: Stage,
        team: ?*work_pool.WorkPool,
    ) !Store {
        const domain = namespace(options, target, cpu, m.personality != null, stage);
        const slot: u8 = @truncate(std.hash.Wyhash.hash(0, options.name));
        const path = switch (stage) {
            .opt => try std.fmt.allocPrint(a, "{s}/.blaze/store/opt-1/{x:0>2}.{s}", .{
                home,
                slot,
                @tagName(options.goal),
            }),
            .native => try std.fmt.allocPrint(a, "{s}/.blaze/store/native-1/{x:0>2}.{s}", .{
                home,
                slot,
                @tagName(options.goal),
            }),
        };
        var s: Store = .{
            .a = a,
            .io = io,
            .options = options,
            .domain = domain,
            .paths = .{ path, try mem.concat(a, u8, &.{ path, ".changes" }) },
            .keys = if (stage == .native) try a.alloc(?Key, m.functions.items.len) else &.{},
        };
        @memset(s.keys, null);
        for (s.paths, 0..) |file, i| {
            if (builtin.is_test) {
                if (options.files) |files| {
                    try s.read(try a.dupe(u8, files.contents.get(file) orelse continue), i == 0, team);
                    continue;
                }
            }
            try s.read(try publication.read(io, Io.Dir.cwd(), file, a, .@"1") orelse continue, i == 0, team);
        }
        return s;
    }

    pub fn sum(s: *const Store, bytes: S, team: ?*work_pool.WorkPool) Key {
        var h = Hash.init(.{});
        h.update(&s.domain);
        add(&h, bytes.len);
        if (bytes.len <= chunk_bytes) {
            h.update(bytes);
            return finish(&h);
        }
        const n_chunks = (bytes.len + chunk_bytes - 1) / chunk_bytes;
        const digests = heap.smp_allocator.alloc(Key, n_chunks) catch {
            var off: usize = 0;
            while (off < bytes.len) : (off += chunk_bytes) {
                const end = @min(off + chunk_bytes, bytes.len);
                var ch = Hash.init(.{});
                ch.update(bytes[off..end]);
                var d: Key = undefined;
                ch.final(&d);
                h.update(&d);
            }
            return finish(&h);
        };
        defer heap.smp_allocator.free(digests);
        const Ctx = struct {
            data: S,
            out: []Key,

            fn run(ctx: *const @This(), i: usize, _: *work_pool.WorkerCtx) void {
                const off = i * chunk_bytes;
                const end = @min(off + chunk_bytes, ctx.data.len);
                var ch = Hash.init(.{});
                ch.update(ctx.data[off..end]);
                ch.final(&ctx.out[i]);
            }
        };
        const ctx: Ctx = .{ .data = bytes, .out = digests };
        if (team) |pool| {
            pool.parallelFor(n_chunks, &ctx, Ctx.run);
        } else {
            for (0..n_chunks) |i| ctx.run(i, undefined);
        }
        h.update(mem.sliceAsBytes(digests));
        return finish(&h);
    }

    fn read(s: *Store, bytes: S, base: bool, team: ?*work_pool.WorkPool) !void {
        if (bytes.len < 32 or !mem.eql(u8, bytes[0..32], &s.sum(bytes[32..], team))) return;
        const cap = if (s.keys.len != 0) @min(s.keys.len, bytes.len / 64) else @min(@as(usize, 65536), bytes.len / 512);
        const estimate: u32 = @intCast(cap);
        if (estimate != 0) try s.rows.ensureUnusedCapacity(s.a, estimate);
        var rest = bytes[32..];
        while (rest.len >= 36) {
            const n = mem.readInt(u32, rest[32..36], .little);
            const key = rest[0..32].*;
            rest = rest[36..];
            if (n > rest.len) return;
            const slot = try s.rows.getOrPut(s.a, key);
            if (!slot.found_existing) slot.value_ptr.* = .{ .bytes = rest[0..n], .base = base };
            rest = rest[n..];
        }
    }

    pub fn writePack(s: *const Store, replace: bool, payload: S, team: ?*work_pool.WorkPool) A.Error!void {
        const path = s.paths[@intFromBool(!replace)];
        const checksum = s.sum(payload, team);
        if (builtin.is_test) if (s.options.files) |files| return files.write(path, checksum, payload);
        publication.write(s.io, Io.Dir.cwd(), path, &.{ &checksum, payload }, .{
            .kind = .private,
            .make_path = true,
        }) catch |err| {
            std.debug.print("could not keep native code for the next build ({t})\n", .{err});
        };
    }

    pub fn lookup(s: *Store, i: usize, key: Key) ?squeeze.Reader {
        s.keys[i] = key;
        const old = s.rows.get(key) orelse return null;
        return .{ .by = {}, .bytes = old.bytes };
    }

    pub fn publish(s: *Store, results: anytype, ctx: anytype, comptime encode: anytype) A.Error!void {
        var checked: usize = 0;
        var outside: usize = 0;
        var made: usize = 0;
        for (s.keys) |maybe| {
            const key = maybe orelse continue;
            checked += 1;
            if (s.rows.get(key)) |old| {
                s.hits += 1;
                if (old.base) continue;
            } else made += 1;
            outside += 1;
        }
        if (made == 0) return;
        const replace = outside > checked / 8;
        var w: squeeze.Writer = .{ .by = {}, .a = s.a };
        var seen: std.AutoHashMapUnmanaged(Key, void) = .empty;
        var misses: usize = 0;
        var payload_bytes: usize = 0;
        for (s.keys, results, 0..) |maybe, *result, i| {
            const key = maybe orelse continue;
            const old = s.rows.get(key);
            if (!replace and old != null and old.?.base) continue;
            if (seen.contains(key)) continue;
            const row_start = w.bytes.items.len;
            try w.bytes.appendSlice(s.a, &key);
            const pos = w.bytes.items.len;
            try w.bytes.appendNTimes(s.a, 0, 4);
            if (old) |row| {
                try w.bytes.appendSlice(s.a, row.bytes);
            } else {
                if (!try encode(&w, ctx, i, result)) {
                    w.bytes.items.len = row_start;
                    continue;
                }
                misses += 1;
                payload_bytes += w.bytes.items.len - pos - 4;
            }
            try seen.put(s.a, key, {});
            mem.writeInt(u32, w.bytes.items[pos..][0..4], @intCast(w.bytes.items.len - pos - 4), .little);
        }
        if (misses == 0) return;
        if (@import("../accel/platform.zig").timing()) {
            std.debug.print("pack {s} missing functions {d} distinct {d} key bytes {d} payload bytes {d}\n", .{
                s.paths[0],    made, misses, misses * @sizeOf(Key),
                payload_bytes,
            });
        }
        try s.writePack(replace, w.bytes.items, null);
    }
};

/// Borrowed messages. A transport authenticates each (domain, key, bytes)
/// before delivery. Absence costs a retry or a local compile, never a
/// negative cache entry. A pack has any size, one batch at most `message`.
const message = 64 << 20;
pub const Request = struct { domain: Key, keys: []const Key };
pub const Answer = struct { domain: Key, key: Key, bytes: S };
pub const batch_max = message / 36;

/// Read only from a validated pack in the requested namespace. The caller
/// owns the answer slots and keeps the pack alive through transmission.
pub fn answer(store: *const Store, request: Request, out: []Answer) []Answer {
    if (!mem.eql(u8, &store.domain, &request.domain)) return out[0..0];
    if (request.keys.len > batch_max) return out[0..0];
    var left: usize = message - @sizeOf(Key);
    var count: usize = 0;
    for (request.keys) |key| {
        if (count == out.len) break;
        const row = store.rows.get(key) orelse continue;
        if (left < 36 or row.bytes.len > left - 36) break;
        left -= 36 + row.bytes.len;
        out[count] = .{ .domain = store.domain, .key = key, .bytes = row.bytes };
        count += 1;
    }
    return out[0..count];
}

pub const Batch = struct {
    domain: Key,
    wanted: std.AutoArrayHashMapUnmanaged(Key, ?S) = .empty,
    left: usize = message - @sizeOf(Key),

    /// Add in function order. Equal bodies share both request and result.
    pub fn want(b: *Batch, a: A, key: Key) !void {
        if (b.wanted.contains(key)) return;
        if (b.wanted.count() == batch_max) return error.StreamTooLong;
        try b.wanted.put(a, key, null);
    }

    /// A fresh request after loss contains just the unanswered keys.
    pub fn ask(b: *const Batch, out: []Key) Request {
        var n: usize = 0;
        for (b.wanted.keys(), b.wanted.values()) |key, value| {
            if (n == out.len) break;
            if (value != null) continue;
            out[n] = key;
            n += 1;
        }
        return .{ .domain = b.domain, .keys = out[0..n] };
    }

    /// Borrow authenticated bytes until the batch is consumed.
    pub fn acceptVerified(b: *Batch, row: Answer) bool {
        if (!mem.eql(u8, &b.domain, &row.domain)) return false;
        const slot = b.wanted.getPtr(row.key) orelse return false;
        if (slot.* != null or b.left < 36 or row.bytes.len > b.left - 36) return false;
        b.left -= 36 + row.bytes.len;
        slot.* = row.bytes;
        return true;
    }

    /// Keep reply storage alive for the lifetime of the receiving pack.
    /// No concurrent lookups until the whole merge has finished.
    pub fn install(b: *const Batch, dest: *Store) A.Error!void {
        std.debug.assert(mem.eql(u8, &b.domain, &dest.domain));
        for (b.wanted.keys(), b.wanted.values()) |key, maybe| {
            const bytes = maybe orelse continue;
            const slot = try dest.rows.getOrPut(dest.a, key);
            if (!slot.found_existing) slot.value_ptr.* = .{ .bytes = bytes, .base = false };
        }
    }
};

test "native pack keeps the code of a program whatever its size" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(t.io, ".", a), "pack" });
    const large = struct {
        fn save(w: *squeeze.Writer, _: void, _: usize, result: *const u8) A.Error!bool {
            try w.bytes.appendNTimes(w.a, result.*, 33 << 20);
            return true;
        }
    }.save;
    const results = [_]u8{ 1, 2 };
    for ([_]usize{ 0, results.len }) |hits| {
        var keys: [results.len]?Key = @splat(null);
        var s: Store = .{
            .a = a,
            .io = t.io,
            .options = .{ .name = "large" },
            .domain = @splat(8),
            .paths = .{ path, "" },
            .keys = &keys,
        };
        if (try publication.read(t.io, Io.Dir.cwd(), path, a, .@"1")) |bytes| try s.read(bytes, true, null);
        for (results, 0..) |x, i| if (s.lookup(i, @splat(x))) |r| try t.expectEqual(x, r.bytes[r.bytes.len - 1]);
        try s.publish(&results, {}, large);
        try t.expectEqual(hits, s.hits);
    }
}

test "native pack exchange loses repeats and reorders replies" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const domain = @as(Key, @splat(8));
    var peer: Store = .{
        .a = a,
        .io = t.io,
        .options = .{ .name = "peer" },
        .domain = domain,
        .paths = .{ "", "" },
        .keys = &.{},
    };
    var batch: Batch = .{ .domain = domain };
    const values = [_]S{ "first", "second", "third" };
    for (values, 0..) |bytes, i| {
        const key = @as(Key, @splat(@intCast(i)));
        try peer.rows.put(a, key, .{ .bytes = bytes, .base = true });
        try batch.want(a, key);
        try batch.want(a, key);
    }
    var keys: [4]Key = undefined;
    var rows: [4]Answer = undefined;
    const sent = answer(&peer, batch.ask(&keys), &rows);
    try t.expectEqual(3, sent.len);
    var wrong = sent[1];
    wrong.domain[0] ^= 1;
    try t.expect(!batch.acceptVerified(wrong));
    for ([_]usize{ 2, 2, 0 }) |i| _ = batch.acceptVerified(sent[i]);
    const retry = answer(&peer, batch.ask(&keys), &rows);
    try t.expectEqual(1, retry.len);
    try t.expect(batch.acceptVerified(retry[0]));
    try t.expectEqual(0, batch.ask(&keys).keys.len);
    var local_keys: [values.len]?Key = @splat(null);
    var local: Store = .{
        .a = a,
        .io = t.io,
        .options = .{ .name = "local" },
        .domain = domain,
        .paths = .{ "", "" },
        .keys = &local_keys,
    };
    try batch.install(&local);
    for (values, 0..) |expected, i| {
        const got = local.lookup(i, @splat(@intCast(i))) orelse return error.TestUnexpectedResult;
        try t.expectEqualSlices(u8, expected, got.bytes);
    }
}

test "native pack compacts sparse rounds against checked entries and separates goals" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var files: Files = .{ .a = a };
    defer files.deinit();
    var m: ssa.Module = .{};
    for (0..64) |_| _ = try m.addFunction(a, .{ .name = "" });
    const results: [64]u8 = @splat(9);
    const save = struct {
        fn run(w: *squeeze.Writer, _: void, _: usize, x: *const u8) A.Error!bool {
            try w.one(u8, x);
            return true;
        }
    }.run;

    var speed = try Store.openPack(
        a,
        t.io,
        "home",
        .{ .name = "sparse", .goal = .speed, .files = &files },
        "x86_64_linux",
        .{},
        &m,
        .native,
    );
    // Only 2 of 64 module slots are checked: must promote straight to base rather than rewriting .changes.
    for ([_]usize{ 0, 1 }) |idx| _ = speed.lookup(idx, @splat(@intCast(idx + 1)));
    try speed.publish(&results, {}, save);
    try t.expect(files.contents.contains(speed.paths[0]));
    try t.expect(!files.contents.contains(speed.paths[1]));

    // A build-goal native pack uses a distinct path and must not evict the speed pack.
    var dev = try Store.openPack(
        a,
        t.io,
        "home",
        .{ .name = "sparse", .goal = .build, .files = &files },
        "x86_64_linux",
        .{},
        &m,
        .native,
    );
    try t.expect(!mem.eql(u8, speed.paths[0], dev.paths[0]));
    _ = dev.lookup(0, @splat(99));
    try dev.publish(&results, {}, save);

    var reopened = try Store.openPack(
        a,
        t.io,
        "home",
        .{ .name = "sparse", .goal = .speed, .files = &files },
        "x86_64_linux",
        .{},
        &m,
        .native,
    );
    for ([_]usize{ 0, 1 }) |idx| try t.expect(reopened.lookup(idx, @splat(@intCast(idx + 1))) != null);

    // If every new row fails encoding on a replace batch, keep the existing base pack intact.
    const before = try a.dupe(u8, files.contents.get(speed.paths[0]).?);
    const fail = struct {
        fn run(_: *squeeze.Writer, _: void, _: usize, _: *const u8) A.Error!bool {
            return false;
        }
    }.run;
    var failing = try Store.openPack(
        a,
        t.io,
        "home",
        .{ .name = "sparse", .goal = .speed, .files = &files },
        "x86_64_linux",
        .{},
        &m,
        .native,
    );
    _ = failing.lookup(0, @splat(77));
    try failing.publish(&results, {}, fail);
    try t.expectEqualSlices(u8, before, files.contents.get(speed.paths[0]).?);
    try t.expect(!files.contents.contains(speed.paths[1]));
}
