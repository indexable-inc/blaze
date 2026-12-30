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
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const atomic = std.atomic;
const debug = std.debug;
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
    mu: Io.Mutex = .init,
    fail_next_write: bool = false,
    cancel_next_refresh: bool = false,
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

    fn remove(files: *Files, path: S) void {
        if (files.contents.fetchRemove(path)) |old| {
            files.a.free(old.key);
            files.a.free(old.value);
        }
    }
};

const PublishLock = struct {
    file: ?Io.File = null,
    io: Io = undefined,
    test_mutex: if (builtin.is_test) ?*Io.Mutex else void = if (builtin.is_test) null else {},

    fn unlock(self: *PublishLock) void {
        if (builtin.is_test) {
            if (self.test_mutex) |mu| {
                mu.unlock(self.io);
                self.test_mutex = null;
            }
        }
        if (self.file) |f| {
            f.unlock(self.io);
            f.close(self.io);
            self.file = null;
        }
    }
};

const Row = struct { bytes: S, base: bool };
const min_changes_byte_limit: usize = 16 << 20;
const min_carry_rows: usize = 64;
const min_carry_bytes: usize = 1 << 20;

comptime {
    debug.assert(min_changes_byte_limit >= min_carry_bytes);
    debug.assert(min_carry_rows > 0);
}

// Slot names and test storage choose where bytes live. Only code and encoding inputs travel.
fn namespace(
    options: Options,
    target: S,
    cpu: cpu_features.CpuFeatures,
    personality: bool,
    stage: Stage,
) Key {
    var h = Hash.init(.{});
    h.update("blaze.pack.v5");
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
    rows: std.AutoArrayHashMapUnmanaged(Key, Row) = .empty,
    keys: []?Key,
    hits: usize = 0,
    had_changes: bool = false,
    base_bytes: usize = 0,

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

    pub fn initMeta(
        a: A,
        io: Io,
        home: S,
        options: Options,
        target: S,
        cpu: cpu_features.CpuFeatures,
        m: *const ssa.Module,
        stage: Stage,
    ) A.Error!Store {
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
        const keys: []?Key = if (stage == .native) try a.alloc(?Key, m.functions.items.len) else &.{};
        if (keys.len != 0) @memset(keys, null);
        return .{
            .a = a,
            .io = io,
            .options = options,
            .domain = domain,
            .paths = .{ path, try mem.concat(a, u8, &.{ path, ".changes" }) },
            .keys = keys,
        };
    }

    pub fn loadPack(s: *Store, team: ?*work_pool.WorkPool) !void {
        for (s.paths, 0..) |file, i| {
            const loaded = try s.readPath(file, i == 0, team, false);
            if (i == 1 and loaded) s.had_changes = true;
        }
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
        var s = try initMeta(a, io, home, options, target, cpu, m, stage);
        try s.loadPack(team);
        return s;
    }

    fn sidecarDomain(s: *const Store, suffix: S) Key {
        var h = Hash.init(.{});
        h.update("blaze.sidecar.v1");
        h.update(&s.domain);
        add(&h, suffix);
        return finish(&h);
    }

    /// Reads and checksum-verifies a sidecar snapshot file (`{paths[0]}.{suffix}`).
    /// Returns `null` if the file is absent or corrupt.
    pub fn readSidecar(s: *const Store, a: A, suffix: S, team: ?*work_pool.WorkPool) !?S {
        if (s.paths[0].len == 0) return null;
        const path = try mem.concat(a, u8, &.{ s.paths[0], ".", suffix });
        const raw: S = if (builtin.is_test and s.options.files != null) blk: {
            const files = s.options.files.?;
            try files.mu.lock(s.io);
            defer files.mu.unlock(s.io);
            const data = files.contents.get(path) orelse return null;
            break :blk try a.dupe(u8, data);
        } else try publication.read(s.io, Io.Dir.cwd(), path, a, .@"1") orelse return null;
        if (raw.len < 32) return null;
        const expected = sumWithDomain(s.sidecarDomain(suffix), raw[32..], team);
        if (!mem.eql(u8, raw[0..32], &expected)) return null;
        return raw[32..];
    }

    /// Atomically publishes a checksummed sidecar snapshot (`{paths[0]}.{suffix}`) under the slot lock.
    pub fn writeSidecar(s: *const Store, a: A, suffix: S, payload: S, team: ?*work_pool.WorkPool) A.Error!bool {
        if (s.paths[0].len == 0) return false;
        var guard = try s.lockPublish(a) orelse return false;
        defer guard.unlock();
        const path = try mem.concat(a, u8, &.{ s.paths[0], ".", suffix });
        const checksum = sumWithDomain(s.sidecarDomain(suffix), payload, team);
        if (builtin.is_test) {
            if (s.options.files) |files| {
                if (files.fail_next_write) {
                    files.fail_next_write = false;
                    return false;
                }
                try files.write(path, checksum, payload);
                return true;
            }
        }
        publication.write(s.io, Io.Dir.cwd(), path, &.{ &checksum, payload }, .{
            .kind = .private,
            .make_path = true,
        }) catch |err| {
            debug.print("could not keep optimizer snapshot for the next build ({t})\n", .{err});
            return false;
        };
        return true;
    }

    fn lockPublish(s: *const Store, a: A) A.Error!?PublishLock {
        if (builtin.is_test) {
            if (s.options.files) |files| {
                files.mu.lock(s.io) catch |err| switch (err) {
                    error.Canceled => return null,
                };
                return .{ .io = s.io, .test_mutex = &files.mu };
            }
        }
        if (s.paths[0].len == 0) return .{ .io = s.io };
        const lock_path = try mem.concat(a, u8, &.{ s.paths[0], ".lock" });
        if (std.fs.path.dirname(lock_path)) |parent| {
            Io.Dir.cwd().createDirPath(s.io, parent) catch |err| {
                if (err != error.Canceled) {
                    debug.print("could not create native store directory ({t})\n", .{err});
                }
                return null;
            };
        }
        const file = Io.Dir.cwd().createFile(s.io, lock_path, .{
            .truncate = false,
            .lock = .exclusive,
            .permissions = if (builtin.os.tag == .windows) .default_file else .fromMode(0o600),
        }) catch |err| {
            if (err != error.Canceled) {
                debug.print("could not lock native pack for publishing ({t})\n", .{err});
            }
            return null;
        };
        return .{ .file = file, .io = s.io };
    }

    fn readPath(s: *Store, file: S, base: bool, team: ?*work_pool.WorkPool, locked: bool) !bool {
        if (file.len == 0) return false;
        if (builtin.is_test) {
            if (s.options.files) |files| {
                if (locked and files.cancel_next_refresh) {
                    files.cancel_next_refresh = false;
                    return error.Canceled;
                }
                if (!locked) try files.mu.lock(s.io);
                defer if (!locked) files.mu.unlock(s.io);
                const raw = files.contents.get(file) orelse return false;
                try s.read(try s.a.dupe(u8, raw), base, team);
                return true;
            }
        }
        const raw = try publication.read(s.io, Io.Dir.cwd(), file, s.a, .@"1") orelse return false;
        try s.read(raw, base, team);
        return true;
    }

    /// Re-reads the on-disk pack file into `s.rows` under the publish lock so concurrent writers
    /// targeting the same slot merge rather than evict one another. Returns false if canceled.
    fn refreshPath(s: *Store, base: bool, team: ?*work_pool.WorkPool) A.Error!bool {
        const file = s.paths[@intFromBool(!base)];
        const loaded = s.readPath(file, base, team, true) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Canceled => return false,
        };
        if (!base) s.had_changes = loaded;
        return true;
    }

    fn removeChanges(s: *const Store) void {
        const path = s.paths[1];
        if (path.len == 0) return;
        if (builtin.is_test) {
            if (s.options.files) |files| {
                files.remove(path);
                return;
            }
        }
        Io.Dir.cwd().deleteFile(s.io, path) catch |err| switch (err) {
            error.FileNotFound, error.AccessDenied, error.FileBusy => {},
            else => debug.print("could not remove compacted pack changes ({t})\n", .{err}),
        };
    }

    pub fn sum(s: *const Store, bytes: S, team: ?*work_pool.WorkPool) Key {
        return sumWithDomain(s.domain, bytes, team);
    }

    pub fn sumWithDomain(domain: Key, bytes: S, team: ?*work_pool.WorkPool) Key {
        var h = Hash.init(.{});
        h.update(&domain);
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
            if (!slot.found_existing) {
                slot.value_ptr.* = .{ .bytes = rest[0..n], .base = base };
                if (base) s.base_bytes += n;
            }
            rest = rest[n..];
        }
    }

    pub fn writePack(s: *const Store, replace: bool, payload: S, team: ?*work_pool.WorkPool) A.Error!bool {
        const path = s.paths[@intFromBool(!replace)];
        const checksum = s.sum(payload, team);
        if (builtin.is_test) {
            if (s.options.files) |files| {
                if (files.fail_next_write) {
                    files.fail_next_write = false;
                    return false;
                }
                try files.write(path, checksum, payload);
                return true;
            }
        }
        publication.write(s.io, Io.Dir.cwd(), path, &.{ &checksum, payload }, .{
            .kind = .private,
            .make_path = true,
        }) catch |err| {
            debug.print("could not keep native code for the next build ({t})\n", .{err});
            return false;
        };
        return true;
    }

    pub fn lookup(s: *Store, i: usize, key: Key) ?squeeze.Reader {
        s.keys[i] = key;
        const old = s.rows.get(key) orelse return null;
        return .{ .by = {}, .bytes = old.bytes };
    }

    fn appendRow(w: *squeeze.Writer, a: A, key: Key, bytes: S) A.Error!void {
        try w.bytes.appendSlice(a, &key);
        const pos = w.bytes.items.len;
        try w.bytes.appendNTimes(a, 0, 4);
        try w.bytes.appendSlice(a, bytes);
        mem.writeInt(u32, w.bytes.items[pos..][0..4], @intCast(bytes.len), .little);
    }

    fn appendCarried(
        s: *const Store,
        a: A,
        w: *squeeze.Writer,
        written: *AutoHashMapUnmanaged(Key, void),
        replace: bool,
        current_count: usize,
        current_bytes: usize,
    ) A.Error!void {
        if (!replace) {
            for (s.rows.keys(), s.rows.values()) |key, row| {
                if (row.base or written.contains(key)) continue;
                try appendRow(w, a, key, row.bytes);
                try written.put(a, key, {});
            }
            return;
        }
        const extra_row_cap = @max(current_count / 2, min_carry_rows);
        const extra_byte_cap = @max(current_bytes / 2, min_carry_bytes);
        var extra_rows: usize = 0;
        var extra_bytes: usize = 0;
        inline for (.{ false, true }) |want_base| {
            for (s.rows.keys(), s.rows.values()) |key, row| {
                if (row.base != want_base or written.contains(key)) continue;
                if (extra_rows >= extra_row_cap) break;
                if (extra_bytes + row.bytes.len > extra_byte_cap) continue;
                try appendRow(w, a, key, row.bytes);
                try written.put(a, key, {});
                extra_rows += 1;
                extra_bytes += row.bytes.len;
            }
        }
    }

    /// Merges the current build's rows with retained prior rows from `.changes` (and `base` on compaction)
    /// in deterministic MRU-first order under an exclusive slot lock, respecting bounded row and byte caps.
    pub fn publishPending(
        s: *Store,
        a: A,
        current_keys: []const Key,
        pending: *const AutoHashMapUnmanaged(Key, S),
        checked: usize,
        outside: usize,
        made: usize,
        pending_payload_bytes: usize,
        team: ?*work_pool.WorkPool,
    ) A.Error!void {
        if (pending.count() == 0) return;
        var guard = try s.lockPublish(a) orelse return;
        defer guard.unlock();
        if (!try s.refreshPath(false, team)) return;

        var current_set: AutoHashMapUnmanaged(Key, void) = .empty;
        try current_set.ensureTotalCapacity(a, @intCast(current_keys.len));
        var current_outside_bytes: usize = 0;
        var current_outside_rows: usize = 0;
        for (current_keys) |key| {
            if ((try current_set.getOrPut(a, key)).found_existing) continue;
            if (pending.get(key)) |bytes| {
                current_outside_rows += 1;
                current_outside_bytes += bytes.len;
            } else if (s.rows.get(key)) |old| {
                if (!old.base) {
                    current_outside_rows += 1;
                    current_outside_bytes += old.bytes.len;
                }
            }
        }
        var prior_changes_rows: usize = 0;
        var prior_changes_bytes: usize = 0;
        for (s.rows.keys(), s.rows.values()) |key, row| {
            if (row.base or current_set.contains(key)) continue;
            prior_changes_rows += 1;
            prior_changes_bytes += row.bytes.len;
        }
        const changes_row_limit = checked / 8;
        const changes_byte_limit = @max(s.base_bytes / 2, min_changes_byte_limit);
        const total_changes_rows = @max(outside, current_outside_rows) + prior_changes_rows;
        const total_changes_bytes = current_outside_bytes + prior_changes_bytes;
        const replace = s.paths[1].len == 0 or
            outside > changes_row_limit or
            total_changes_rows > changes_row_limit or
            total_changes_bytes > changes_byte_limit;
        if (replace and !try s.refreshPath(true, team)) return;

        var w: squeeze.Writer = .{ .by = {}, .a = a };
        var written: AutoHashMapUnmanaged(Key, void) = .empty;
        var misses: usize = 0;
        var current_count: usize = 0;
        var current_bytes: usize = 0;
        for (current_keys) |key| {
            if (written.contains(key)) continue;
            const bytes = if (pending.get(key)) |fresh| blk: {
                misses += 1;
                break :blk fresh;
            } else if (s.rows.get(key)) |old| blk: {
                if (!replace and old.base) continue;
                break :blk old.bytes;
            } else continue;
            try appendRow(&w, a, key, bytes);
            try written.put(a, key, {});
            current_count += 1;
            current_bytes += bytes.len;
        }
        if (misses == 0) return;

        try s.appendCarried(a, &w, &written, replace, current_count, current_bytes);

        if (@import("../accel/platform.zig").timing()) {
            debug.print("pack {s} missing functions {d} distinct {d} key bytes {d} payload bytes {d}\n", .{
                s.paths[0],            made, misses, misses * @sizeOf(Key),
                pending_payload_bytes,
            });
        }
        const wrote = try s.writePack(replace, w.bytes.items, team);
        if (wrote and replace and s.had_changes) s.removeChanges();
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

        var current_keys: std.ArrayListUnmanaged(Key) = .empty;
        try current_keys.ensureTotalCapacity(s.a, checked);
        var pending: AutoHashMapUnmanaged(Key, S) = .empty;
        var w: squeeze.Writer = .{ .by = {}, .a = s.a };
        var payload_bytes: usize = 0;
        for (s.keys, results, 0..) |maybe, *result, i| {
            const key = maybe orelse continue;
            current_keys.appendAssumeCapacity(key);
            if (s.rows.contains(key) or pending.contains(key)) continue;
            w.bytes.clearRetainingCapacity();
            if (!try encode(&w, ctx, i, result)) continue;
            const copy = try s.a.dupe(u8, w.bytes.items);
            try pending.put(s.a, key, copy);
            payload_bytes += copy.len;
        }
        if (pending.count() == 0) return;
        const lease = work_pool.acquireSharedPool() catch null;
        defer if (lease) |owned| owned.release();
        const team = if (lease) |owned| owned.pool else null;
        try s.publishPending(s.a, current_keys.items, &pending, checked, outside, made, payload_bytes, team);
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
        debug.assert(mem.eql(u8, &b.domain, &dest.domain));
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

fn makeKey(branch: u8, idx: usize) Key {
    var k: Key = @splat(0);
    k[0] = branch;
    mem.writeInt(u32, k[1..5], @intCast(idx), .little);
    return k;
}

test "native pack merges multi-worktree edits, concurrent writers, and stays bounded and deterministic" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const save = struct {
        fn run(w: *squeeze.Writer, _: void, _: usize, x: *const u32) A.Error!bool {
            try w.one(u32, x);
            return true;
        }
    }.run;

    const n_fns: usize = 64;
    var m: ssa.Module = .{};
    for (0..n_fns) |_| _ = try m.addFunction(a, .{ .name = "" });
    const results: [n_fns]u32 = @splat(1);

    // 1. Alternating two branches sharing a base converges to 0 misses on both without clobbering .changes.
    var files: Files = .{ .a = a };
    defer files.deinit();
    const opts: Options = .{ .name = "multi-wt", .goal = .build, .files = &files };
    const runBranch = struct {
        fn run(
            al: A,
            io: Io,
            mod: *const ssa.Module,
            o: Options,
            res: *const [n_fns]u32,
            branch: u8,
            diff: usize,
        ) !usize {
            var s = try Store.openPack(al, io, "home", o, "x86_64_linux", .{}, mod, .native);
            for (0..n_fns) |idx| {
                const key = if (idx < diff) makeKey(branch, idx) else makeKey(0, idx);
                _ = s.lookup(idx, key);
            }
            try s.publish(res, {}, save);
            return s.hits;
        }
    }.run;

    // Seed shared base (branch 0).
    try t.expectEqual(@as(usize, 0), try runBranch(a, t.io, &m, opts, &results, 0, 0));
    // Branch A modifies 3 functions (<= 64/8 = 8 -> .changes), then Branch B modifies 3 different functions.
    try t.expectEqual(@as(usize, n_fns - 3), try runBranch(a, t.io, &m, opts, &results, 1, 3));
    try t.expectEqual(@as(usize, n_fns - 3), try runBranch(a, t.io, &m, opts, &results, 2, 3));
    // Alternating back to A and B must hit 100% (0 missing functions) on BOTH branches.
    try t.expectEqual(@as(usize, n_fns), try runBranch(a, t.io, &m, opts, &results, 1, 3));
    try t.expectEqual(@as(usize, n_fns), try runBranch(a, t.io, &m, opts, &results, 2, 3));

    // Branch C adds 3 more -> 9 total .changes rows > 64/8 -> compacts into base and removes .changes,
    // while retaining both Branch A and Branch B in the compacted base.
    try t.expectEqual(@as(usize, n_fns - 3), try runBranch(a, t.io, &m, opts, &results, 3, 3));
    const probe = try Store.openPack(a, t.io, "home", opts, "x86_64_linux", .{}, &m, .native);
    try t.expect(!files.contents.contains(probe.paths[1]));
    try t.expectEqual(@as(usize, n_fns), try runBranch(a, t.io, &m, opts, &results, 1, 3));
    try t.expectEqual(@as(usize, n_fns), try runBranch(a, t.io, &m, opts, &results, 2, 3));
    try t.expectEqual(@as(usize, n_fns), try runBranch(a, t.io, &m, opts, &results, 3, 3));

    // 2. Concurrent overlapping writers both open the same snapshot, then publish in sequence;
    // the second writer refreshes .changes before publishing so neither worktree's rows are lost.
    var w1 = try Store.openPack(a, t.io, "home", opts, "x86_64_linux", .{}, &m, .native);
    var w2 = try Store.openPack(a, t.io, "home", opts, "x86_64_linux", .{}, &m, .native);
    for (0..n_fns) |idx| {
        _ = w1.lookup(idx, if (idx < 2) makeKey(10, idx) else makeKey(0, idx));
        _ = w2.lookup(idx, if (idx < 2) makeKey(11, idx) else makeKey(0, idx));
    }
    try w1.publish(&results, {}, save);
    try w2.publish(&results, {}, save);
    try t.expectEqual(@as(usize, n_fns), try runBranch(a, t.io, &m, opts, &results, 10, 2));
    try t.expectEqual(@as(usize, n_fns), try runBranch(a, t.io, &m, opts, &results, 11, 2));

    // 3. Bounded growth and byte-for-byte deterministic replay across many distinct commits.
    var files_a: Files = .{ .a = a };
    defer files_a.deinit();
    var files_b: Files = .{ .a = a };
    defer files_b.deinit();
    const opts_a: Options = .{ .name = "bounded", .goal = .build, .files = &files_a };
    const opts_b: Options = .{ .name = "bounded", .goal = .build, .files = &files_b };
    for (0..25) |commit| {
        _ = try runBranch(a, t.io, &m, opts_a, &results, @intCast(commit + 20), 16);
        _ = try runBranch(a, t.io, &m, opts_b, &results, @intCast(commit + 20), 16);
    }
    const final_a = try Store.openPack(a, t.io, "home", opts_a, "x86_64_linux", .{}, &m, .native);
    const final_b = try Store.openPack(a, t.io, "home", opts_b, "x86_64_linux", .{}, &m, .native);
    try t.expect(final_a.rows.count() <= n_fns + @max(n_fns / 2, min_carry_rows));
    try t.expectEqualSlices(u8, files_a.contents.get(final_a.paths[0]).?, files_b.contents.get(final_b.paths[0]).?);

    // 4. A failed base write during compaction must keep existing .changes intact, and a canceled
    // refresh must abort publication without modifying base or removing .changes.
    var guard_files: Files = .{ .a = a };
    defer guard_files.deinit();
    const guard_opts: Options = .{ .name = "guard-fail", .goal = .build, .files = &guard_files };
    try t.expectEqual(@as(usize, 0), try runBranch(a, t.io, &m, guard_opts, &results, 0, 0));
    try t.expectEqual(@as(usize, n_fns - 3), try runBranch(a, t.io, &m, guard_opts, &results, 1, 3));
    const guard_probe = try Store.openPack(a, t.io, "home", guard_opts, "x86_64_linux", .{}, &m, .native);
    const saved_base = try a.dupe(u8, guard_files.contents.get(guard_probe.paths[0]).?);
    const saved_changes = try a.dupe(u8, guard_files.contents.get(guard_probe.paths[1]).?);

    guard_files.fail_next_write = true;
    _ = try runBranch(a, t.io, &m, guard_opts, &results, 2, 12);
    try t.expectEqualSlices(u8, saved_base, guard_files.contents.get(guard_probe.paths[0]).?);
    try t.expectEqualSlices(u8, saved_changes, guard_files.contents.get(guard_probe.paths[1]).?);
    try t.expectEqual(@as(usize, n_fns), try runBranch(a, t.io, &m, guard_opts, &results, 1, 3));

    guard_files.cancel_next_refresh = true;
    _ = try runBranch(a, t.io, &m, guard_opts, &results, 3, 12);
    try t.expectEqualSlices(u8, saved_base, guard_files.contents.get(guard_probe.paths[0]).?);
    try t.expectEqualSlices(u8, saved_changes, guard_files.contents.get(guard_probe.paths[1]).?);
    try t.expectEqual(@as(usize, n_fns), try runBranch(a, t.io, &m, guard_opts, &results, 1, 3));
}

test "native pack serializes concurrent on-disk writers across changes and compaction without losing rows" {
    if (builtin.single_threaded) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    const n_fns: usize = 64;
    var m: ssa.Module = .{};
    for (0..n_fns) |_| _ = try m.addFunction(a, .{ .name = "" });
    const results: [n_fns]u32 = @splat(7);
    const opts: Options = .{ .name = "disk-concurrent", .goal = .build };
    const save = struct {
        fn run(w: *squeeze.Writer, _: void, _: usize, x: *const u32) A.Error!bool {
            try w.one(u32, x);
            return true;
        }
    }.run;

    // Seed shared base on disk.
    {
        var seed = try Store.openPack(a, t.io, home, opts, "x86_64_linux", .{}, &m, .native);
        for (0..n_fns) |idx| _ = seed.lookup(idx, makeKey(0, idx));
        try seed.publish(&results, {}, save);
    }

    // Spawn 4 concurrent threads (3 changes each = 12 > 64/8 -> exercises both .changes merge and compaction).
    const n_threads = 4;
    var ready: atomic.Value(usize) = .init(0);
    var failed: atomic.Value(bool) = .init(false);
    const Worker = struct {
        io: Io,
        home: S,
        m: *const ssa.Module,
        opts: Options,
        results: *const [n_fns]u32,
        ready: *atomic.Value(usize),
        failed: *atomic.Value(bool),
        branch: u8,

        fn run(ctx: @This()) void {
            var local = heap.ArenaAllocator.init(heap.smp_allocator);
            defer local.deinit();
            const la = local.allocator();
            var s = Store.openPack(la, ctx.io, ctx.home, ctx.opts, "x86_64_linux", .{}, ctx.m, .native) catch {
                ctx.failed.store(true, .release);
                _ = ctx.ready.fetchAdd(1, .acq_rel);
                return;
            };
            for (0..n_fns) |idx| {
                const key = if (idx < 3) makeKey(ctx.branch, idx) else makeKey(0, idx);
                _ = s.lookup(idx, key);
            }
            _ = ctx.ready.fetchAdd(1, .acq_rel);
            // Bounded wait so all workers open the initial snapshot before publishing concurrently.
            var spins: usize = 0;
            while (ctx.ready.load(.acquire) < n_threads and spins < 1_000_000) : (spins += 1) {
                atomic.spinLoopHint();
            }
            s.publish(ctx.results, {}, save) catch {
                ctx.failed.store(true, .release);
            };
        }
    };

    var threads: [n_threads]std.Thread = undefined;
    for (&threads, 0..) |*th, ti| {
        th.* = try std.Thread.spawn(.{}, Worker.run, .{Worker{
            .io = t.io,
            .home = home,
            .m = &m,
            .opts = opts,
            .results = &results,
            .ready = &ready,
            .failed = &failed,
            .branch = @intCast(ti + 1),
        }});
    }
    for (&threads) |*th| th.join();
    try t.expect(!failed.load(.acquire));

    // Every thread's distinct branch rows must be present with zero misses.
    for (0..n_threads) |ti| {
        var check = try Store.openPack(a, t.io, home, opts, "x86_64_linux", .{}, &m, .native);
        for (0..n_fns) |idx| {
            const key = if (idx < 3) makeKey(@intCast(ti + 1), idx) else makeKey(0, idx);
            try t.expect(check.lookup(idx, key) != null);
        }
    }
}

test "pack sidecar roundtrips, isolates domains, and rejects corrupted bytes" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var files: Files = .{ .a = a };
    const m: ssa.Module = .{};
    const opts: Options = .{ .name = "sidecar-test", .goal = .speed, .files = &files };
    const s = try Store.initMeta(a, t.io, "/mem", opts, "x86_64_linux", .{}, &m, .opt);
    try t.expect((try s.readSidecar(a, "xround", null)) == null);

    const payload = "cross-round-snapshot-payload-v1";
    try t.expect(try s.writeSidecar(a, "xround", payload, null));
    const got = (try s.readSidecar(a, "xround", null)) orelse return error.TestUnexpectedResult;
    try t.expectEqualSlices(u8, payload, got);

    // Different CPU/domain must reject the stored checksum.
    const other = try Store.initMeta(a, t.io, "/mem", opts, "x86_64_linux", .{ .avx2 = true }, &m, .opt);
    try t.expect((try other.readSidecar(a, "xround", null)) == null);

    // Bit flip in stored sidecar bytes must be rejected cleanly.
    const path = try mem.concat(a, u8, &.{ s.paths[0], ".xround" });
    const stored = files.contents.getPtr(path).?;
    const flipped = try a.dupe(u8, stored.*);
    flipped[flipped.len - 1] ^= 0xff;
    stored.* = flipped;
    try t.expect((try s.readSidecar(a, "xround", null)) == null);
}
