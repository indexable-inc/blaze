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
const ArrayListUnmanaged = std.ArrayListUnmanaged;
pub const Key = [32]u8;
const A = std.mem.Allocator;
const S = []const u8;
const Io = std.Io;
const chunk_bytes: usize = 256 << 10;

/// Stack-buffered streaming Blake3 wrapper producing the exact same digest as `std.crypto.hash.Blake3`.
/// Coalesces tiny field writes into 8 KiB (8-chunk) blocks so SIMD multi-chunk compression activates.
pub const BufBlake3 = struct {
    const buf_len: usize = 8192;

    comptime {
        debug.assert(buf_len > 0);
        debug.assert((buf_len & (buf_len - 1)) == 0);
    }

    h: Hash = Hash.init(.{}),
    buf: [buf_len]u8 = undefined,
    len: usize = 0,

    pub inline fn update(self: *BufBlake3, bytes: S) void {
        if (bytes.len <= buf_len - self.len) {
            @memcpy(self.buf[self.len..][0..bytes.len], bytes);
            self.len += bytes.len;
            return;
        }
        self.updateSlow(bytes);
    }

    noinline fn updateSlow(self: *BufBlake3, bytes: S) void {
        var rest = bytes;
        if (self.len != 0) {
            const take = buf_len - self.len;
            debug.assert(take < rest.len);
            @memcpy(self.buf[self.len..][0..take], rest[0..take]);
            self.h.update(&self.buf);
            self.len = 0;
            rest = rest[take..];
        }
        if (rest.len >= buf_len) {
            const full = rest.len & ~(buf_len - 1);
            self.h.update(rest[0..full]);
            rest = rest[full..];
        }
        if (rest.len != 0) {
            @memcpy(self.buf[0..rest.len], rest);
            self.len = rest.len;
        }
    }

    pub fn final(self: *BufBlake3, out: *Key) void {
        if (self.len != 0) {
            self.h.update(self.buf[0..self.len]);
            self.len = 0;
        }
        self.h.final(out);
    }
};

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
    /// Per-target slot name. Used directly for standalone files and always for per-target sidecars.
    name: S,
    /// Optional package-level slot name shared by sibling targets in the same package.
    /// When set, pack rows live in `pkg-{slot}.{goal}` while sidecars stay under `name`.
    shared_name: ?S = null,
    /// Optional in-RAM pack cache shared across targets in a multi-target build.
    shelf: ?*Shelf = null,
    omit_instructions: if (builtin.is_test) bool else void = if (builtin.is_test) false else {},
};

/// In-RAM pack cache shared across targets built sequentially in one invocation.
/// Row payload slices live in `a` (an arena freed after the multi-target build) so per-target arenas can be freed
/// between targets without dangling pointers. Mutable hash tables live in `backing` so compactions release old tables.
/// Parallel workers may perform concurrent read-only lookups on an open store, while `loadPack` and `publishPending`
/// run sequentially on the coordinator thread.
pub const Shelf = struct {
    backing: A,
    a: A,
    entries: ArrayListUnmanaged(*Entry) = .empty,

    const Entry = struct {
        path: S,
        domain: Key,
        rows: RowMap = .empty,
        base_rows_count: usize = 0,
        base_bytes_total: usize = 0,
        changes_keys: ArrayListUnmanaged(Key) = .empty,
        mapped: ArrayListUnmanaged(work_pool.MappedFile) = .empty,
        had_changes: bool = false,
    };

    pub fn deinit(shelf: *Shelf) void {
        for (shelf.entries.items) |entry| {
            entry.rows.deinit(shelf.backing);
            entry.changes_keys.deinit(shelf.backing);
            for (entry.mapped.items) |*mf| mf.deinit();
            entry.mapped.deinit(shelf.backing);
        }
        shelf.entries.deinit(shelf.backing);
        shelf.entries = .empty;
    }

    fn find(shelf: *const Shelf, path: S, domain: Key) ?*Entry {
        for (shelf.entries.items) |entry| {
            if (mem.eql(u8, &entry.domain, &domain) and mem.eql(u8, entry.path, path)) return entry;
        }
        return null;
    }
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

const KeyContext = struct {
    pub fn hash(_: @This(), k: Key) u32 {
        const w0 = mem.readInt(u64, k[0..8], .little);
        const w1 = mem.readInt(u64, k[8..16], .little);
        const w2 = mem.readInt(u64, k[16..24], .little);
        const w3 = mem.readInt(u64, k[24..32], .little);
        var x = w0 ^ (w1 *% 0x9e3779b97f4a7c15) +% (w2 *% 0xbf58476d1ce4e5b9) ^ (w3 *% 0x94d049bb133111eb);
        x ^= x >> 30;
        x *%= 0xbf58476d1ce4e5b9;
        return @truncate(x ^ (x >> 32));
    }

    pub fn eql(_: @This(), a: Key, b: Key, _: usize) bool {
        return mem.eql(u8, &a, &b);
    }
};

const Row = struct { bytes: S, base: bool };
const RowMap = std.ArrayHashMapUnmanaged(Key, Row, KeyContext, false);
const WrittenSet = std.ArrayHashMapUnmanaged(Key, void, KeyContext, false);
const min_changes_byte_limit: usize = 16 << 20;
const min_carry_rows: usize = 64;
const min_carry_bytes: usize = 1 << 20;
const max_shared_rows: usize = 256 << 10;
const max_shared_bytes: usize = 256 << 20;

comptime {
    debug.assert(min_changes_byte_limit >= min_carry_bytes);
    debug.assert(min_carry_rows > 0);
    debug.assert(max_shared_rows >= min_carry_rows);
    debug.assert(max_shared_bytes >= min_changes_byte_limit);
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
    sidecar_path: S = "",
    rows: RowMap = .empty,
    base_rows_count: usize = 0,
    base_bytes_total: usize = 0,
    changes_keys: ArrayListUnmanaged(Key) = .empty,
    shelf_entry: ?*Shelf.Entry = null,
    keys: []?Key,
    hits: usize = 0,
    had_changes: bool = false,

    fn rowMap(s: *Store) *RowMap {
        return if (s.shelf_entry) |entry| &entry.rows else &s.rows;
    }

    fn rowMapConst(s: *const Store) *const RowMap {
        return if (s.shelf_entry) |entry| &entry.rows else &s.rows;
    }

    fn changesKeys(s: *Store) *ArrayListUnmanaged(Key) {
        return if (s.shelf_entry) |entry| &entry.changes_keys else &s.changes_keys;
    }

    fn changesKeysConst(s: *const Store) []const Key {
        return if (s.shelf_entry) |entry| entry.changes_keys.items else s.changes_keys.items;
    }

    fn baseRowsCount(s: *const Store) usize {
        return if (s.shelf_entry) |entry| entry.base_rows_count else s.base_rows_count;
    }

    fn baseBytesTotal(s: *const Store) usize {
        return if (s.shelf_entry) |entry| entry.base_bytes_total else s.base_bytes_total;
    }

    fn recordBaseRow(s: *Store, byte_len: usize) void {
        if (s.shelf_entry) |entry| {
            entry.base_rows_count += 1;
            entry.base_bytes_total += byte_len;
        } else {
            s.base_rows_count += 1;
            s.base_bytes_total += byte_len;
        }
    }

    fn rowMapAlloc(s: *const Store) A {
        if (s.shelf_entry != null) {
            debug.assert(s.options.shelf != null);
            return s.options.shelf.?.backing;
        }
        return s.a;
    }

    fn rowBytesAlloc(s: *const Store) A {
        if (s.shelf_entry != null) {
            debug.assert(s.options.shelf != null);
            return s.options.shelf.?.a;
        }
        return s.a;
    }

    pub fn getRow(s: *const Store, key: Key) ?Row {
        return s.rowMapConst().get(key);
    }

    pub fn hasRow(s: *const Store, key: Key) bool {
        return s.rowMapConst().contains(key);
    }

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
        const dir = switch (stage) {
            .opt => "opt-1",
            .native => "native-1",
        };
        const path, const sidecar_path = if (options.shared_name) |shared| blk: {
            debug.assert(shared.len != 0);
            const shared_slot: u8 = @truncate(std.hash.Wyhash.hash(0, shared));
            // Give per-target sidecars a 16-bit slot space under shared packs to avoid birthday collisions across
            // sibling targets while keeping disk slots bounded.
            const sidecar_slot: u16 = @truncate(std.hash.Wyhash.hash(0, options.name));
            break :blk .{
                try std.fmt.allocPrint(a, "{s}/.blaze/store/{s}/pkg-{x:0>2}.{s}", .{
                    home,
                    dir,
                    shared_slot,
                    @tagName(options.goal),
                }),
                try std.fmt.allocPrint(a, "{s}/.blaze/store/{s}/{x:0>4}.{s}", .{
                    home,
                    dir,
                    sidecar_slot,
                    @tagName(options.goal),
                }),
            };
        } else blk: {
            const slot: u8 = @truncate(std.hash.Wyhash.hash(0, options.name));
            const own = try std.fmt.allocPrint(a, "{s}/.blaze/store/{s}/{x:0>2}.{s}", .{
                home,
                dir,
                slot,
                @tagName(options.goal),
            });
            break :blk .{ own, own };
        };
        debug.assert(path.len != 0);
        debug.assert(sidecar_path.len != 0);
        const keys: []?Key = if (stage == .native) try a.alloc(?Key, m.functions.items.len) else &.{};
        if (keys.len != 0) @memset(keys, null);
        return .{
            .a = a,
            .io = io,
            .options = options,
            .domain = domain,
            .paths = .{ path, try mem.concat(a, u8, &.{ path, ".changes" }) },
            .sidecar_path = sidecar_path,
            .keys = keys,
        };
    }

    pub fn loadPack(s: *Store, team: ?*work_pool.WorkPool) !void {
        if (s.options.shelf) |shelf| {
            if (s.paths[0].len != 0) {
                // Shelf hits intentionally skip disk rereads across sibling targets in one invocation; concurrent
                // external writers are merged under the publish lock when any target publishes new rows.
                if (shelf.find(s.paths[0], s.domain)) |entry| {
                    s.shelf_entry = entry;
                    s.had_changes = entry.had_changes;
                    return;
                }
                const entry = try shelf.a.create(Shelf.Entry);
                entry.* = .{
                    .path = try shelf.a.dupe(u8, s.paths[0]),
                    .domain = s.domain,
                };
                s.shelf_entry = entry;
                errdefer {
                    entry.rows.deinit(shelf.backing);
                    entry.changes_keys.deinit(shelf.backing);
                    for (entry.mapped.items) |*mf| mf.deinit();
                    entry.mapped.deinit(shelf.backing);
                    s.shelf_entry = null;
                }
                for (s.paths, 0..) |file, i| {
                    const loaded = try s.readPath(file, i == 0, team, false);
                    if (i == 1 and loaded) s.had_changes = true;
                }
                entry.had_changes = s.had_changes;
                try shelf.entries.append(shelf.backing, entry);
                return;
            }
        }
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

    fn sidecarBase(s: *const Store) S {
        return if (s.sidecar_path.len != 0) s.sidecar_path else s.paths[0];
    }

    fn sidecarDomain(s: *const Store, suffix: S) Key {
        var h = Hash.init(.{});
        h.update("blaze.sidecar.v1");
        h.update(&s.domain);
        add(&h, s.options.name);
        add(&h, suffix);
        return finish(&h);
    }

    /// Reads and checksum-verifies a sidecar snapshot file (`{sidecar_base}.{suffix}`).
    /// Returns `null` if the file is absent or corrupt.
    pub fn readSidecar(s: *const Store, a: A, suffix: S, team: ?*work_pool.WorkPool) !?S {
        const base = s.sidecarBase();
        if (base.len == 0) return null;
        const path = try mem.concat(a, u8, &.{ base, ".", suffix });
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

    /// Atomically publishes a checksummed sidecar snapshot (`{sidecar_base}.{suffix}`) under the sidecar slot lock.
    pub fn writeSidecar(s: *const Store, a: A, suffix: S, payload: S, team: ?*work_pool.WorkPool) A.Error!bool {
        const base = s.sidecarBase();
        if (base.len == 0) return false;
        var guard = try s.lockPath(a, base) orelse return false;
        defer guard.unlock();
        const path = try mem.concat(a, u8, &.{ base, ".", suffix });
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
        return s.lockPath(a, s.paths[0]);
    }

    fn lockPath(s: *const Store, a: A, base_path: S) A.Error!?PublishLock {
        if (builtin.is_test) {
            if (s.options.files) |files| {
                files.mu.lock(s.io) catch |err| switch (err) {
                    error.Canceled => return null,
                };
                return .{ .io = s.io, .test_mutex = &files.mu };
            }
        }
        if (base_path.len == 0) return .{ .io = s.io };
        const lock_path = try mem.concat(a, u8, &.{ base_path, ".lock" });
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
        // On a shelf refresh, read the full file into the per-target arena and only copy newly discovered rows into
        // the shelf arena so repeated refreshes never retain duplicate whole-pack buffers.
        const dupe_new = locked and s.shelf_entry != null;
        const raw_alloc = if (dupe_new) s.a else s.rowBytesAlloc();
        if (builtin.is_test) {
            if (s.options.files) |files| {
                if (locked and files.cancel_next_refresh) {
                    files.cancel_next_refresh = false;
                    return error.Canceled;
                }
                if (!locked) try files.mu.lock(s.io);
                defer if (!locked) files.mu.unlock(s.io);
                const raw = files.contents.get(file) orelse return false;
                _ = try s.readRows(try raw_alloc.dupe(u8, raw), base, team, dupe_new);
                return true;
            }
        }
        // On POSIX shelf initial loads, map the read-only pack directly from page cache to avoid
        // allocating and copying tens of megabytes into the shelf arena; `Shelf.deinit` unmaps it.
        const use_mmap = !dupe_new and
            s.shelf_entry != null and
            (builtin.os.tag == .linux or builtin.os.tag == .macos);
        if (use_mmap) {
            if (work_pool.readFileMmap(file)) |mapped| {
                var mf = mapped;
                var keep_map = false;
                defer if (!keep_map) mf.deinit();
                const entry = s.shelf_entry.?;
                if (mf.data.len != 0) try entry.mapped.ensureUnusedCapacity(s.options.shelf.?.backing, 1);
                const valid = try s.readRows(mf.data, base, team, false);
                if (valid and mf.data.len != 0) {
                    entry.mapped.appendAssumeCapacity(mf);
                    keep_map = true;
                }
                return true;
            } else |err| switch (err) {
                error.FileNotFound => return false,
                else => {},
            }
        }
        const raw = try publication.read(s.io, Io.Dir.cwd(), file, raw_alloc, .@"1") orelse return false;
        _ = try s.readRows(raw, base, team, dupe_new);
        return true;
    }

    /// Re-reads the on-disk pack file into the store's row table under the publish lock so concurrent writers
    /// targeting the same slot merge rather than evict one another. Returns false if canceled.
    fn refreshPath(s: *Store, base: bool, team: ?*work_pool.WorkPool) A.Error!bool {
        const file = s.paths[@intFromBool(!base)];
        const loaded = s.readPath(file, base, team, true) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Canceled => return false,
        };
        if (!base) {
            s.had_changes = loaded;
            if (s.shelf_entry) |entry| entry.had_changes = loaded;
        }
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
        _ = try s.readRows(bytes, base, team, false);
    }

    fn readRows(s: *Store, bytes: S, base: bool, team: ?*work_pool.WorkPool, dupe_new: bool) !bool {
        if (bytes.len < 32 or !mem.eql(u8, bytes[0..32], &s.sum(bytes[32..], team))) return false;
        const map_alloc = s.rowMapAlloc();
        const bytes_alloc = s.rowBytesAlloc();
        const rows = s.rowMap();
        const changes = s.changesKeys();
        const cap = if (s.keys.len != 0) @min(s.keys.len, bytes.len / 64) else @min(@as(usize, 65536), bytes.len / 512);
        const estimate: u32 = @intCast(cap);
        if (estimate != 0) try rows.ensureUnusedCapacity(map_alloc, estimate);
        var rest = bytes[32..];
        while (rest.len >= 36) {
            const n = mem.readInt(u32, rest[32..36], .little);
            const key = rest[0..32].*;
            rest = rest[36..];
            if (n > rest.len) return true;
            if (!base) try changes.ensureUnusedCapacity(map_alloc, 1);
            const payload = if (dupe_new and !rows.contains(key)) try bytes_alloc.dupe(u8, rest[0..n]) else rest[0..n];
            const slot = try rows.getOrPut(map_alloc, key);
            if (!slot.found_existing) {
                slot.value_ptr.* = .{ .bytes = payload, .base = base };
                if (base) {
                    s.recordBaseRow(payload.len);
                } else {
                    changes.appendAssumeCapacity(key);
                }
            }
            rest = rest[n..];
        }
        return true;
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
        const old = s.rowMapConst().get(key) orelse return null;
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
        written: *WrittenSet,
        replace: bool,
        current_count: usize,
        current_bytes: usize,
    ) A.Error!void {
        const rows = s.rowMapConst();
        if (!replace) {
            for (s.changesKeysConst()) |key| {
                if (written.contains(key)) continue;
                const row = rows.get(key) orelse continue;
                debug.assert(!row.base);
                try appendRow(w, a, key, row.bytes);
                try written.put(a, key, {});
            }
            return;
        }
        // A shared package pack keeps prior sibling rows up to the hard shared budget so a smaller sibling
        // never evicts a larger sibling's base rows on compaction while older dead rows still age out MRU.
        const extra_row_cap, const extra_byte_cap = if (s.options.shared_name != null) .{
            max_shared_rows -| current_count,
            max_shared_bytes -| current_bytes,
        } else .{
            @max(current_count / 2, min_carry_rows),
            @max(current_bytes / 2, min_carry_bytes),
        };
        var extra_rows: usize = 0;
        var extra_bytes: usize = 0;
        inline for (.{ false, true }) |want_base| {
            for (rows.keys(), rows.values()) |key, row| {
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

    fn shouldCompact(
        s: *const Store,
        a: A,
        current_keys: []const Key,
        outside_keys: ?[]const Key,
        pending: *const AutoHashMapUnmanaged(Key, S),
        checked: usize,
        outside: usize,
    ) A.Error!bool {
        if (s.paths[1].len == 0) return true;
        const rows = s.rowMapConst();
        // When `outside_keys` is supplied, every non-base key in `current_keys` is guaranteed to appear
        // in `outside_keys` (existing `base` rows are never overwritten with `!base` by `refreshPath`).
        const scan_keys = outside_keys orelse current_keys;
        var seen_set: WrittenSet = .empty;
        try seen_set.ensureTotalCapacity(a, @intCast(scan_keys.len));
        var current_outside_bytes: usize = 0;
        var current_outside_rows: usize = 0;
        for (scan_keys) |key| {
            if ((try seen_set.getOrPut(a, key)).found_existing) continue;
            if (pending.get(key)) |bytes| {
                current_outside_rows += 1;
                current_outside_bytes += bytes.len;
            } else if (rows.get(key)) |old| {
                if (!old.base) {
                    current_outside_rows += 1;
                    current_outside_bytes += old.bytes.len;
                }
            }
        }
        var prior_changes_rows: usize = 0;
        var prior_changes_bytes: usize = 0;
        for (s.changesKeysConst()) |key| {
            if (seen_set.contains(key)) continue;
            const row = rows.get(key) orelse continue;
            debug.assert(!row.base);
            prior_changes_rows += 1;
            prior_changes_bytes += row.bytes.len;
        }
        const base_rows = s.baseRowsCount();
        const base_bytes = s.baseBytesTotal();
        const row_scale = if (s.options.shared_name != null) @max(checked, base_rows) else checked;
        const changes_row_limit = row_scale / 8;
        const changes_byte_limit = @max(base_bytes / 2, min_changes_byte_limit);
        const total_changes_rows = @max(outside, current_outside_rows) + prior_changes_rows;
        const total_changes_bytes = current_outside_bytes + prior_changes_bytes;
        return outside > changes_row_limit or
            total_changes_rows > changes_row_limit or
            total_changes_bytes > changes_byte_limit;
    }

    fn serializePublish(
        s: *const Store,
        a: A,
        w: *squeeze.Writer,
        written: *WrittenSet,
        keys_to_scan: []const Key,
        pending: *const AutoHashMapUnmanaged(Key, S),
        replace: bool,
    ) A.Error!usize {
        const rows = s.rowMapConst();
        var misses: usize = 0;
        var current_count: usize = 0;
        var current_bytes: usize = 0;
        for (keys_to_scan) |key| {
            if (written.contains(key)) continue;
            const bytes = if (pending.get(key)) |fresh| blk: {
                misses += 1;
                break :blk fresh;
            } else if (rows.get(key)) |old| blk: {
                if (!replace and old.base) continue;
                break :blk old.bytes;
            } else continue;
            try appendRow(w, a, key, bytes);
            try written.put(a, key, {});
            current_count += 1;
            current_bytes += bytes.len;
        }
        if (misses == 0) return 0;
        try s.appendCarried(a, w, written, replace, current_count, current_bytes);
        debug.assert(misses <= pending.count());
        return misses;
    }

    fn updateInMemoryRows(
        s: *Store,
        a: A,
        written_keys: []const Key,
        pending: *const AutoHashMapUnmanaged(Key, S),
        replace: bool,
        wrote: bool,
    ) A.Error!void {
        if (!wrote) {
            if (s.shelf_entry) |entry| entry.had_changes = s.had_changes;
            return;
        }
        const rows = s.rowMap();
        const changes = s.changesKeys();
        const map_alloc = s.rowMapAlloc();
        const bytes_alloc = s.rowBytesAlloc();
        if (replace) {
            var next: RowMap = .empty;
            errdefer next.deinit(map_alloc);
            try next.ensureTotalCapacity(map_alloc, written_keys.len);
            var total_bytes: usize = 0;
            for (written_keys) |key| {
                // Match `serializePublish` precedence: pending bytes win over any concurrently refreshed row.
                const bytes = if (pending.get(key)) |fresh|
                    try bytes_alloc.dupe(u8, fresh)
                else
                    rows.get(key).?.bytes;
                next.putAssumeCapacityNoClobber(key, .{ .bytes = bytes, .base = true });
                total_bytes += bytes.len;
            }
            rows.deinit(map_alloc);
            rows.* = next;
            changes.clearRetainingCapacity();
            s.had_changes = false;
            if (s.shelf_entry) |entry| {
                entry.base_rows_count = written_keys.len;
                entry.base_bytes_total = total_bytes;
                entry.had_changes = false;
            } else {
                s.base_rows_count = written_keys.len;
                s.base_bytes_total = total_bytes;
            }
            return;
        }
        // Stage all new payload copies and reserve map capacity before mutating `rows` so OOM leaves
        // the in-memory table uncorrupted. Match `serializePublish` precedence for pending rows.
        const Staged = struct { key: Key, bytes: S, existed: bool };
        var staged: ArrayListUnmanaged(Staged) = .empty;
        var added_count: usize = 0;
        for (written_keys) |key| {
            const fresh = pending.get(key) orelse continue;
            if (rows.get(key)) |existing| {
                // On reload `base` is read before `.changes` and wins; leave existing base rows untouched.
                if (existing.base) continue;
                try staged.append(a, .{ .key = key, .bytes = try bytes_alloc.dupe(u8, fresh), .existed = true });
            } else {
                added_count += 1;
                try staged.append(a, .{ .key = key, .bytes = try bytes_alloc.dupe(u8, fresh), .existed = false });
            }
        }
        try rows.ensureUnusedCapacity(map_alloc, added_count);
        try changes.ensureUnusedCapacity(map_alloc, added_count);
        for (staged.items) |item| {
            if (item.existed) {
                const slot = rows.getPtr(item.key).?;
                debug.assert(!slot.base);
                slot.bytes = item.bytes;
            } else {
                rows.putAssumeCapacityNoClobber(item.key, .{ .bytes = item.bytes, .base = false });
                changes.appendAssumeCapacity(item.key);
            }
        }
        s.had_changes = true;
        if (s.shelf_entry) |entry| entry.had_changes = true;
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
        return s.publishPendingInternal(
            a,
            current_keys,
            null,
            pending,
            checked,
            outside,
            made,
            pending_payload_bytes,
            team,
        );
    }

    fn publishPendingInternal(
        s: *Store,
        a: A,
        current_keys: []const Key,
        outside_keys: ?[]const Key,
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

        const replace = try s.shouldCompact(a, current_keys, outside_keys, pending, checked, outside);
        if (replace and !try s.refreshPath(true, team)) return;

        const scan_keys: []const Key = if (!replace and outside_keys != null)
            outside_keys.?
        else if (current_keys.len != 0)
            current_keys
        else blk: {
            var all_keys: ArrayListUnmanaged(Key) = .empty;
            try all_keys.ensureTotalCapacity(a, checked);
            for (s.keys) |maybe| {
                if (maybe) |key| all_keys.appendAssumeCapacity(key);
            }
            break :blk all_keys.items;
        };

        var w: squeeze.Writer = .{ .by = {}, .a = a };
        var written: WrittenSet = .empty;
        const misses = try s.serializePublish(a, &w, &written, scan_keys, pending, replace);
        if (misses == 0) return;

        if (@import("../accel/platform.zig").timing()) {
            debug.print("pack {s} missing functions {d} distinct {d} key bytes {d} payload bytes {d}\n", .{
                s.paths[0],            made, misses, misses * @sizeOf(Key),
                pending_payload_bytes,
            });
        }
        const wrote = try s.writePack(replace, w.bytes.items, team);
        if (wrote and replace and s.had_changes) s.removeChanges();
        try s.updateInMemoryRows(a, written.keys(), pending, replace, wrote);
    }

    pub fn publish(s: *Store, results: anytype, ctx: anytype, comptime encode: anytype) A.Error!void {
        const rows = s.rowMapConst();
        const lease = if (s.keys.len >= 4096) work_pool.acquireSharedPool() catch null else null;
        defer if (lease) |owned| owned.release();
        const team = if (lease) |owned| owned.pool else null;

        const OutsideHit = struct { idx: usize, miss: bool };
        var checked: usize = 0;
        var outside: usize = 0;
        var made: usize = 0;
        var outside_items: ArrayListUnmanaged(OutsideHit) = .empty;

        if (team) |pool| {
            const lanes = pool.threadCount();
            var lane_checked: [64]usize = @splat(0);
            var lane_hits: [64]usize = @splat(0);
            var lane_outside: [64]usize = @splat(0);
            var lane_made: [64]usize = @splat(0);
            var lane_items: [64]ArrayListUnmanaged(OutsideHit) = @splat(.empty);
            var lane_oom: [64]bool = @splat(false);
            defer for (lane_items[0..lanes]) |*list| list.deinit(heap.smp_allocator);

            const Scan = struct {
                keys: []const ?Key,
                rows: *const RowMap,
                lanes: usize,
                checked: *[64]usize,
                hits: *[64]usize,
                outside: *[64]usize,
                made: *[64]usize,
                items: *[64]ArrayListUnmanaged(OutsideHit),
                oom: *[64]bool,

                fn run(sc: *const @This(), lane: usize, _: *work_pool.WorkerCtx) void {
                    const lo = sc.keys.len * lane / sc.lanes;
                    const hi = sc.keys.len * (lane + 1) / sc.lanes;
                    var c: usize = 0;
                    var h: usize = 0;
                    var o: usize = 0;
                    var m: usize = 0;
                    const list = &sc.items[lane];
                    for (lo..hi) |i| {
                        const key = sc.keys[i] orelse continue;
                        c += 1;
                        if (sc.rows.get(key)) |old| {
                            h += 1;
                            if (old.base) continue;
                            o += 1;
                            list.append(heap.smp_allocator, .{ .idx = i, .miss = false }) catch {
                                sc.oom[lane] = true;
                                return;
                            };
                        } else {
                            m += 1;
                            o += 1;
                            list.append(heap.smp_allocator, .{ .idx = i, .miss = true }) catch {
                                sc.oom[lane] = true;
                                return;
                            };
                        }
                    }
                    sc.checked[lane] = c;
                    sc.hits[lane] = h;
                    sc.outside[lane] = o;
                    sc.made[lane] = m;
                }
            };
            const scan: Scan = .{
                .keys = s.keys,
                .rows = rows,
                .lanes = lanes,
                .checked = &lane_checked,
                .hits = &lane_hits,
                .outside = &lane_outside,
                .made = &lane_made,
                .items = &lane_items,
                .oom = &lane_oom,
            };
            pool.parallelFor(lanes, &scan, Scan.run);
            for (lane_oom[0..lanes]) |failed| if (failed) return error.OutOfMemory;
            for (0..lanes) |lane| {
                checked += lane_checked[lane];
                s.hits += lane_hits[lane];
                outside += lane_outside[lane];
                made += lane_made[lane];
            }
            if (made == 0) return;
            try outside_items.ensureTotalCapacity(s.a, outside);
            for (lane_items[0..lanes]) |list| outside_items.appendSliceAssumeCapacity(list.items);
        } else {
            for (s.keys, 0..) |maybe, i| {
                const key = maybe orelse continue;
                checked += 1;
                if (rows.get(key)) |old| {
                    s.hits += 1;
                    if (old.base) continue;
                    outside += 1;
                    try outside_items.append(s.a, .{ .idx = i, .miss = false });
                } else {
                    made += 1;
                    outside += 1;
                    try outside_items.append(s.a, .{ .idx = i, .miss = true });
                }
            }
            if (made == 0) return;
        }

        var outside_keys: ArrayListUnmanaged(Key) = .empty;
        try outside_keys.ensureTotalCapacity(s.a, outside_items.items.len);
        var pending: AutoHashMapUnmanaged(Key, S) = .empty;
        var w: squeeze.Writer = .{ .by = {}, .a = s.a };
        var payload_bytes: usize = 0;
        for (outside_items.items) |item| {
            const key = s.keys[item.idx].?;
            outside_keys.appendAssumeCapacity(key);
            if (!item.miss or pending.contains(key)) continue;
            w.bytes.clearRetainingCapacity();
            if (!try encode(&w, ctx, item.idx, &results[item.idx])) continue;
            const copy = try s.a.dupe(u8, w.bytes.items);
            try pending.put(s.a, key, copy);
            payload_bytes += copy.len;
        }
        if (pending.count() == 0) return;
        try s.publishPendingInternal(
            s.a,
            &.{},
            outside_keys.items,
            &pending,
            checked,
            outside,
            made,
            payload_bytes,
            team,
        );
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
    const rows = store.rowMapConst();
    for (request.keys) |key| {
        if (count == out.len) break;
        const row = rows.get(key) orelse continue;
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
        const rows = dest.rowMap();
        const changes = dest.changesKeys();
        const map_alloc = dest.rowMapAlloc();
        const bytes_alloc = dest.rowBytesAlloc();
        for (b.wanted.keys(), b.wanted.values()) |key, maybe| {
            const bytes = maybe orelse continue;
            if (rows.contains(key)) continue;
            try changes.ensureUnusedCapacity(map_alloc, 1);
            const stored = if (dest.shelf_entry != null) try bytes_alloc.dupe(u8, bytes) else bytes;
            const slot = try rows.getOrPut(map_alloc, key);
            debug.assert(!slot.found_existing);
            slot.value_ptr.* = .{ .bytes = stored, .base = false };
            changes.appendAssumeCapacity(key);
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

test "shared package pack preserves large sibling rows across small sibling compaction and isolates sidecars" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var files: Files = .{ .a = a };
    defer files.deinit();
    const save = struct {
        fn run(w: *squeeze.Writer, _: void, _: usize, x: *const u32) A.Error!bool {
            try w.one(u32, x);
            return true;
        }
    }.run;

    const large_n: usize = 256;
    const small_n: usize = 24;
    var large_m: ssa.Module = .{};
    for (0..large_n) |_| _ = try large_m.addFunction(a, .{ .name = "" });
    var small_m: ssa.Module = .{};
    for (0..small_n) |_| _ = try small_m.addFunction(a, .{ .name = "" });
    const large_res: [large_n]u32 = @splat(11);
    const small_res: [small_n]u32 = @splat(22);

    const large_opts: Options = .{
        .name = "pkg:crates/a/src/lib.rs:lib",
        .shared_name = "pkg:crates/a",
        .goal = .speed,
        .files = &files,
    };
    const small_opts: Options = .{
        .name = "pkg:crates/a/src/bin/tiny.rs:tiny",
        .shared_name = "pkg:crates/a",
        .goal = .speed,
        .files = &files,
    };
    const solo_opts: Options = .{
        .name = "pkg:crates/a",
        .goal = .speed,
        .files = &files,
    };
    const other_pkg_opts: Options = .{
        .name = "pkg:crates/b/src/lib.rs:lib",
        .shared_name = "pkg:crates/b",
        .goal = .speed,
        .files = &files,
    };

    // Sibling targets share `pkg-XX.speed`, while standalone files use `XX.speed` and distinct packages differ.
    const meta_large = try Store.initMeta(a, t.io, "home", large_opts, "x86_64_linux", .{}, &large_m, .native);
    const meta_small = try Store.initMeta(a, t.io, "home", small_opts, "x86_64_linux", .{}, &small_m, .native);
    const meta_solo = try Store.initMeta(a, t.io, "home", solo_opts, "x86_64_linux", .{}, &small_m, .native);
    const meta_other = try Store.initMeta(a, t.io, "home", other_pkg_opts, "x86_64_linux", .{}, &small_m, .native);
    try t.expectEqualStrings(meta_large.paths[0], meta_small.paths[0]);
    try t.expect(mem.find(u8, meta_large.paths[0], "/pkg-") != null);
    try t.expect(!mem.eql(u8, meta_large.paths[0], meta_solo.paths[0]));
    try t.expect(!mem.eql(u8, meta_large.paths[0], meta_other.paths[0]));
    try t.expect(!mem.eql(u8, meta_large.sidecar_path, meta_small.sidecar_path));

    // Seed large sibling A (256 rows) into the shared base pack.
    {
        var s = try Store.openPack(a, t.io, "home", large_opts, "x86_64_linux", .{}, &large_m, .native);
        for (0..large_n) |i| _ = s.lookup(i, makeKey(1, i));
        try s.publish(&large_res, {}, save);
        try t.expectEqual(@as(usize, 0), s.hits);
    }
    const base_after_large = try a.dupe(u8, files.contents.get(meta_large.paths[0]).?);

    // Small sibling B shares 8 rows with A and adds 16 new rows: stays in `.changes` without rewriting base.
    {
        var s = try Store.openPack(a, t.io, "home", small_opts, "x86_64_linux", .{}, &small_m, .native);
        for (0..small_n) |i| {
            const key = if (i < 8) makeKey(1, i) else makeKey(2, i);
            _ = s.lookup(i, key);
        }
        try s.publish(&small_res, {}, save);
        try t.expectEqual(@as(usize, 8), s.hits);
    }
    try t.expectEqualSlices(u8, base_after_large, files.contents.get(meta_large.paths[0]).?);
    try t.expect(files.contents.contains(meta_large.paths[1]));

    // Second small sibling C adds 24 more new rows (total changes 40 > 256 / 8 = 32), triggering compaction.
    // Compaction must keep ALL 256 rows of large sibling A AND sibling B/C rows without shrinking!
    const small_c_opts: Options = .{
        .name = "pkg:crates/a/src/bin/tiny2.rs:tiny2",
        .shared_name = "pkg:crates/a",
        .goal = .speed,
        .files = &files,
    };
    {
        var s = try Store.openPack(a, t.io, "home", small_c_opts, "x86_64_linux", .{}, &small_m, .native);
        for (0..small_n) |i| _ = s.lookup(i, makeKey(3, i));
        try s.publish(&small_res, {}, save);
    }
    try t.expect(!files.contents.contains(meta_large.paths[1]));

    // Verify large sibling A still hits 256/256 and small siblings B and C hit 100%.
    {
        var s = try Store.openPack(a, t.io, "home", large_opts, "x86_64_linux", .{}, &large_m, .native);
        for (0..large_n) |i| try t.expect(s.lookup(i, makeKey(1, i)) != null);
    }
    {
        var s = try Store.openPack(a, t.io, "home", small_opts, "x86_64_linux", .{}, &small_m, .native);
        for (0..small_n) |i| try t.expect(s.lookup(i, if (i < 8) makeKey(1, i) else makeKey(2, i)) != null);
    }
    {
        var s = try Store.openPack(a, t.io, "home", small_c_opts, "x86_64_linux", .{}, &small_m, .native);
        for (0..small_n) |i| try t.expect(s.lookup(i, makeKey(3, i)) != null);
    }

    // Per-target `.xround` sidecars stay isolated between sibling targets sharing the same `shared_name`.
    const opt_large = try Store.initMeta(a, t.io, "home", large_opts, "x86_64_linux", .{}, &large_m, .opt);
    const opt_small = try Store.initMeta(a, t.io, "home", small_opts, "x86_64_linux", .{}, &small_m, .opt);
    try t.expect(try opt_large.writeSidecar(a, "xround", "snapshot-large-target", null));
    try t.expect(try opt_small.writeSidecar(a, "xround", "snapshot-small-target", null));
    try t.expectEqualStrings(
        "snapshot-large-target",
        (try opt_large.readSidecar(a, "xround", null)) orelse return error.TestUnexpectedResult,
    );
    try t.expectEqualStrings(
        "snapshot-small-target",
        (try opt_small.readSidecar(a, "xround", null)) orelse return error.TestUnexpectedResult,
    );

    // Even under a forced 1-byte sidecar slot collision, `sidecarDomain` rejects another target's snapshot.
    var collided = opt_small;
    collided.sidecar_path = opt_large.sidecar_path;
    try t.expect((try collided.readSidecar(a, "xround", null)) == null);
}

test "pack shelf shares loaded and published rows in RAM across freed target arenas without disk rereads" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var shelf_arena = heap.ArenaAllocator.init(t.allocator);
    defer shelf_arena.deinit();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", shelf_arena.allocator());
    var shelf: Shelf = .{ .backing = t.allocator, .a = shelf_arena.allocator() };
    defer shelf.deinit();

    const save = struct {
        fn run(w: *squeeze.Writer, _: void, _: usize, x: *const u64) A.Error!bool {
            try w.one(u64, x);
            return true;
        }
    }.run;

    const n: usize = 32;
    var base_path: S = "";
    var changes_path: S = "";

    // Target 1 populates base rows inside a per-target arena that is freed immediately afterward.
    {
        var target_arena = heap.ArenaAllocator.init(t.allocator);
        defer target_arena.deinit();
        const ta = target_arena.allocator();
        var m: ssa.Module = .{};
        for (0..n) |_| _ = try m.addFunction(ta, .{ .name = "" });
        var results: [n]u64 = undefined;
        for (&results, 0..) |*r, i| r.* = 1000 + i;
        const opts: Options = .{
            .name = "pkg:src/bin/a.rs:a",
            .shared_name = "pkg:.",
            .goal = .build,
            .shelf = &shelf,
        };
        var s = try Store.openPack(ta, t.io, home, opts, "x86_64_linux", .{}, &m, .native);
        base_path = try shelf_arena.allocator().dupe(u8, s.paths[0]);
        changes_path = try shelf_arena.allocator().dupe(u8, s.paths[1]);
        for (0..n) |i| _ = s.lookup(i, makeKey(1, i));
        try s.publish(&results, {}, save);
        try t.expectEqual(@as(usize, 0), s.hits);
    }

    // Delete the on-disk pack files completely before Target 2 runs.
    try Io.Dir.cwd().deleteFile(t.io, base_path);
    Io.Dir.cwd().deleteFile(t.io, changes_path) catch |err| if (err != error.FileNotFound) return err;

    // Target 2 runs in a brand-new arena: must hit all 32 base rows from RAM and publish 2 `.changes` rows into RAM.
    {
        var target_arena = heap.ArenaAllocator.init(t.allocator);
        defer target_arena.deinit();
        const ta = target_arena.allocator();
        var m: ssa.Module = .{};
        for (0..n + 2) |_| _ = try m.addFunction(ta, .{ .name = "" });
        var results: [n + 2]u64 = undefined;
        for (&results, 0..) |*r, i| r.* = 2000 + i;
        const opts: Options = .{
            .name = "pkg:src/bin/b.rs:b",
            .shared_name = "pkg:.",
            .goal = .build,
            .shelf = &shelf,
        };
        var s = try Store.openPack(ta, t.io, home, opts, "x86_64_linux", .{}, &m, .native);
        for (0..n) |i| {
            var reader = s.lookup(i, makeKey(1, i)) orelse return error.TestUnexpectedResult;
            try t.expectEqual(@as(u64, 1000 + i), try reader.one(ta, u64));
        }
        for (n..n + 2) |i| try t.expect(s.lookup(i, makeKey(2, i)) == null);
        try s.publish(&results, {}, save);
        try t.expectEqual(n, s.hits);
    }

    // Delete the on-disk pack files again before Target 3 runs.
    Io.Dir.cwd().deleteFile(t.io, base_path) catch |err| if (err != error.FileNotFound) return err;
    try Io.Dir.cwd().deleteFile(t.io, changes_path);

    // Target 3 must see both Target 1's base rows and Target 2's `.changes` rows directly from RAM,
    // while a store with a different CPU domain must not reuse the entry.
    {
        var target_arena = heap.ArenaAllocator.init(t.allocator);
        defer target_arena.deinit();
        const ta = target_arena.allocator();
        var m: ssa.Module = .{};
        for (0..n + 2) |_| _ = try m.addFunction(ta, .{ .name = "" });
        const opts: Options = .{
            .name = "pkg:src/bin/c.rs:c",
            .shared_name = "pkg:.",
            .goal = .build,
            .shelf = &shelf,
        };
        var s = try Store.openPack(ta, t.io, home, opts, "x86_64_linux", .{}, &m, .native);
        for (0..n) |i| {
            var reader = s.lookup(i, makeKey(1, i)) orelse return error.TestUnexpectedResult;
            try t.expectEqual(@as(u64, 1000 + i), try reader.one(ta, u64));
        }
        for (n..n + 2) |i| {
            var reader = s.lookup(i, makeKey(2, i)) orelse return error.TestUnexpectedResult;
            try t.expectEqual(@as(u64, 2000 + i), try reader.one(ta, u64));
        }
        var other_domain = try Store.openPack(ta, t.io, home, opts, "x86_64_linux", .{ .avx2 = true }, &m, .native);
        try t.expect(other_domain.lookup(0, makeKey(1, 0)) == null);
    }

    // Trigger repeated compactions on the same shelf entry to verify old hash tables are freed cleanly via `backing`.
    for (0..3) |round| {
        var target_arena = heap.ArenaAllocator.init(t.allocator);
        defer target_arena.deinit();
        const ta = target_arena.allocator();
        var m: ssa.Module = .{};
        for (0..n) |_| _ = try m.addFunction(ta, .{ .name = "" });
        var results: [n]u64 = undefined;
        for (&results, 0..) |*r, i| r.* = 3000 + round * 100 + i;
        const opts: Options = .{
            .name = "pkg:src/bin/compact.rs:compact",
            .shared_name = "pkg:.",
            .goal = .build,
            .shelf = &shelf,
        };
        var s = try Store.openPack(ta, t.io, home, opts, "x86_64_linux", .{}, &m, .native);
        for (0..n) |i| _ = s.lookup(i, makeKey(@intCast(10 + round), i));
        try s.publish(&results, {}, save);
    }
}

test "BufBlake3 matches std Blake3 across chunk and tiny-write boundaries" {
    const t = testing;
    const lengths = [_]usize{ 0, 1, 63, 64, 65, 1023, 1024, 1025, 8191, 8192, 8193, 16384, 25000 };
    var data: [25000]u8 = undefined;
    for (&data, 0..) |*b, i| b.* = @truncate(i *% 37 +% 11);

    for (lengths) |len| {
        const slice = data[0..len];
        var ref = Hash.init(.{});
        ref.update(slice);
        var expected: Key = undefined;
        ref.final(&expected);

        // Single-shot update
        var buf1: BufBlake3 = .{};
        buf1.update(slice);
        var got1: Key = undefined;
        buf1.final(&got1);
        try t.expectEqualSlices(u8, &expected, &got1);

        // Mixed tiny + medium + large streaming writes
        var buf2: BufBlake3 = .{};
        var pos: usize = 0;
        const steps = [_]usize{ 1, 4, 8, 17, 64, 513, 8192, 3, 9000, 7 };
        var step_idx: usize = 0;
        while (pos < len) {
            const take = @min(steps[step_idx % steps.len], len - pos);
            buf2.update(slice[pos .. pos + take]);
            pos += take;
            step_idx += 1;
        }
        var got2: Key = undefined;
        buf2.final(&got2);
        try t.expectEqualSlices(u8, &expected, &got2);
    }
}

test "pack parallel publish and shelf mmap preserve bit-identical delta and compacted files" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    const n: usize = 4200;
    var m: ssa.Module = .{};
    for (0..n) |_| _ = try m.addFunction(a, .{ .name = "" });
    const results = try a.alloc(u32, n);
    for (results, 0..) |*r, i| r.* = @intCast(i + 1);
    const save = struct {
        fn run(w: *squeeze.Writer, _: void, _: usize, x: *const u32) A.Error!bool {
            try w.one(u32, x);
            return true;
        }
    }.run;

    const opts: Options = .{ .name = "par-delta", .goal = .build };
    // Cold seed into base (>= 4096 exercises parallel publish scan).
    {
        var s = try Store.openPack(a, t.io, home, opts, "x86_64_linux", .{}, &m, .native);
        for (0..n) |i| _ = s.lookup(i, makeKey(0, i));
        try s.publish(results, {}, save);
        try t.expectEqual(@as(usize, 0), s.hits);
    }
    // Reopen through a Shelf (exercises POSIX mmap initial load) and apply a 3-miss delta.
    var shelf_arena = heap.ArenaAllocator.init(t.allocator);
    defer shelf_arena.deinit();
    var shelf: Shelf = .{ .backing = t.allocator, .a = shelf_arena.allocator() };
    defer shelf.deinit();
    const shelf_opts: Options = .{ .name = "par-delta", .goal = .build, .shelf = &shelf };
    {
        var s = try Store.openPack(a, t.io, home, shelf_opts, "x86_64_linux", .{}, &m, .native);
        for (0..n) |i| {
            const k = if (i < 3) makeKey(1, i) else makeKey(0, i);
            const found = s.lookup(i, k) != null;
            try t.expectEqual(i >= 3, found);
        }
        try s.publish(results, {}, save);
        try t.expectEqual(n - 3, s.hits);
    }
    // Follow-up open on the same shelf hits 100% including the 3 delta rows, and fresh disk open also hits 100%.
    {
        var s = try Store.openPack(a, t.io, home, shelf_opts, "x86_64_linux", .{}, &m, .native);
        for (0..n) |i| try t.expect(s.lookup(i, if (i < 3) makeKey(1, i) else makeKey(0, i)) != null);
        try s.publish(results, {}, save);
        try t.expectEqual(n, s.hits);
    }
    {
        var s = try Store.openPack(a, t.io, home, opts, "x86_64_linux", .{}, &m, .native);
        for (0..n) |i| try t.expect(s.lookup(i, if (i < 3) makeKey(1, i) else makeKey(0, i)) != null);
        try s.publish(results, {}, save);
        try t.expectEqual(n, s.hits);
    }
    // Reusing a single non-shelf Store across compaction and a subsequent delta keeps counters and `.changes` exact.
    {
        var reuse_files: Files = .{ .a = a };
        defer reuse_files.deinit();
        const n_small: usize = 64;
        var small_m: ssa.Module = .{};
        for (0..n_small) |_| _ = try small_m.addFunction(a, .{ .name = "" });
        const small_res: [n_small]u32 = @splat(5);
        const reuse_opts: Options = .{ .name = "reuse-nonshelf", .goal = .build, .files = &reuse_files };
        var s = try Store.openPack(a, t.io, home, reuse_opts, "x86_64_linux", .{}, &small_m, .native);
        for (0..n_small) |i| _ = s.lookup(i, makeKey(0, i));
        try s.publish(&small_res, {}, save);
        try t.expectEqual(n_small, s.baseRowsCount());
        try t.expectEqual(@as(usize, 0), s.changesKeysConst().len);
        try t.expect(!s.had_changes);

        // Second publish on the same Store with 2 misses writes only those 2 rows to `.changes` (no compaction).
        for (0..n_small) |i| _ = s.lookup(i, if (i < 2) makeKey(1, i) else makeKey(0, i));
        try s.publish(&small_res, {}, save);
        try t.expectEqual(n_small, s.baseRowsCount());
        try t.expectEqual(@as(usize, 2), s.changesKeysConst().len);
        try t.expect(s.had_changes);
        try t.expect(reuse_files.contents.contains(s.paths[1]));

        // Third publish on the same Store with 10 misses compacts into base and resets changes accounting.
        for (0..n_small) |i| _ = s.lookup(i, if (i < 10) makeKey(2, i) else makeKey(0, i));
        try s.publish(&small_res, {}, save);
        try t.expectEqual(@as(usize, 0), s.changesKeysConst().len);
        try t.expect(!s.had_changes);
        try t.expect(!reuse_files.contents.contains(s.paths[1]));
        try t.expectEqual(s.rows.count(), s.baseRowsCount());
        var expected_bytes: usize = 0;
        for (s.rows.values()) |row| {
            try t.expect(row.base);
            expected_bytes += row.bytes.len;
        }
        try t.expectEqual(expected_bytes, s.baseBytesTotal());
        // Fourth publish with 1 miss stays in `.changes` (does not re-compact) and preserves compacted base rows.
        for (0..n_small) |i| _ = s.lookup(i, if (i == 0) makeKey(3, i) else makeKey(0, i));
        try s.publish(&small_res, {}, save);
        try t.expectEqual(@as(usize, 1), s.changesKeysConst().len);
        try t.expect(s.had_changes);
        try t.expect(reuse_files.contents.contains(s.paths[1]));
        try t.expect(s.getRow(makeKey(2, 5)) != null);

        // Concurrent overlapping publish for the same key with different payload lengths must keep
        // in-memory payload and `base_bytes_total` consistent with what was serialized to disk.
        var w1 = try Store.openPack(a, t.io, home, reuse_opts, "x86_64_linux", .{}, &small_m, .native);
        var w2 = try Store.openPack(a, t.io, home, reuse_opts, "x86_64_linux", .{}, &small_m, .native);
        const shared_key = makeKey(4, 0);
        const short_save = struct {
            fn run(w: *squeeze.Writer, _: void, _: usize, _: *const u32) A.Error!bool {
                try w.bytes.appendSlice(w.a, "short");
                return true;
            }
        }.run;
        const long_save = struct {
            fn run(w: *squeeze.Writer, _: void, _: usize, _: *const u32) A.Error!bool {
                try w.bytes.appendSlice(w.a, "much_longer_payload");
                return true;
            }
        }.run;
        for (0..n_small) |i| {
            _ = w1.lookup(i, if (i == 0) shared_key else makeKey(0, i));
            _ = w2.lookup(i, if (i < 10) (if (i == 0) shared_key else makeKey(5, i)) else makeKey(0, i));
        }
        try w1.publish(&small_res, {}, short_save);
        try w2.publish(&small_res, {}, long_save);
        try t.expectEqualStrings("much_longer_payload", w2.getRow(shared_key).?.bytes);
        var disk_check = try Store.openPack(a, t.io, home, reuse_opts, "x86_64_linux", .{}, &small_m, .native);
        try t.expectEqualStrings("much_longer_payload", disk_check.getRow(shared_key).?.bytes);
        try t.expectEqual(disk_check.baseBytesTotal(), w2.baseBytesTotal());
    }
}
