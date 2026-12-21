const os_fast = @import("os_fast.zig");
const pool = @import("../fast/work_pool.zig");
const daemon = @import("daemon.zig");
const images = @import("exec.zig");
// Immutable parsed/lowered dependency bundles. Each committed tuple names
// one content digest. Compression and physical placement never enter the key.
const std = @import("std");
const extents = @import("extents.zig");
const journal = @import("journal.zig");
const ValId = @import("item_store.zig").Hash;

pub const Key = struct {
    crate_name: []const u8,
    ver: []const u8,
    content_blake3: ValId,
    features_hash: ValId,

    pub fn valId(self: Key) ValId {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("blaze.dep-shard.v1");
        for ([_][]const u8{ self.crate_name, self.ver }) |field| {
            var len: [8]u8 = undefined;
            std.mem.writeInt(u64, &len, field.len, .little);
            h.update(&len);
            h.update(field);
        }
        h.update(&self.content_blake3);
        h.update(&self.features_hash);
        var result: ValId = undefined;
        h.final(&result);
        return result;
    }
};

pub const Hit = struct {
    extent: extents.Extent,
    /// Borrowed until deinit. Raw shards point directly into the mapping.
    bytes: []const u8,

    pub fn deinit(self: *Hit) void {
        self.extent.deinit();
        self.* = undefined;
    }
};

/// Borrow the directory so callers can share a store across sessions.
pub const ArtifactCache = struct {
    a: std.mem.Allocator,
    io: std.Io,
    dir: std.Io.Dir,

    /// Pass the user's home directory. Caller closes the returned handle.
    pub fn openDir(io: std.Io, home: std.Io.Dir) !std.Io.Dir {
        return home.createDirPathOpen(io, ".blaze/store/extents", .{});
    }

    fn read(self: ArtifactCache, id: ValId) !Hit {
        const path = std.fmt.bytesToHex(id, .lower);
        var extent = try extents.open(self.a, self.io, self.dir, &path);
        errdefer extent.deinit();
        const bytes = extent.lookup(id) orelse return error.WrongShard;
        return .{ .extent = extent, .bytes = bytes };
    }

    /// Unpublished shards need not exist. A journal reference makes
    /// absence or damage worth reporting before rebuilding. I/O errors
    /// always propagate, since replacing the shard cannot repair them.
    fn reusable(self: ArtifactCache, id: ValId, source: enum { staging, journal }) !?Hit {
        return self.read(id) catch |err| switch (err) {
            error.Corrupt, error.WrongShard, error.FileNotFound => {
                if (source == .journal) std.log.warn("extents/{s}: {s}, rebuilding", .{ std.fmt.bytesToHex(id, .lower), @errorName(err) });
                return null;
            },
            else => return err,
        };
    }

    /// Only an absent manifest entry is a miss. A broken published
    /// reference must surface even if the underlying error is FileNotFound.
    pub fn get(self: ArtifactCache, key: Key) !?Hit {
        const id = try journal.lookup(self.a, self.io, self.dir, key.valId()) orelse return null;
        return try self.read(id);
    }

    /// A crash before manifest publication can leave an unreferenced
    /// extent. Verify and reuse it (also deduplicates across crate keys).
    pub fn put(self: ArtifactCache, key: Key, bytes: []const u8, compress: bool) !void {
        try journal.insert(self.a, self.io, self.dir, .{ .key = key.valId(), .id = try self.stage(bytes, compress) });
    }
    pub fn putExecutable(self: ArtifactCache, key: Key, bytes: Bytes) !void {
        const id = try images.stage(self.io, self.dir, bytes);
        try journal.insert(self.a, self.io, self.dir, .{ .key = key.valId(), .id = id });
    }
    fn stage(self: ArtifactCache, bytes: Bytes, compress: bool) !ValId {
        const shard = (extents.Entry{ .bytes = bytes, .compress = compress }).identify();
        if (try self.reusable(shard.id, .staging)) |existing| {
            var hit = existing;
            hit.deinit();
        } else {
            try shard.publish(self.a, self.io, self.dir);
        }
        return shard.id;
    }
};

const Hash = std.crypto.hash.Blake3;
const Io = std.Io;
const Bytes = []const u8;
const builtin = @import("builtin");

pub const Stats = struct {
    file_count: usize = 0,
    discovery_ns: i96 = 0,
    hash_ns: i96 = 0,
    daemon_ns: i96 = 0,
    daemon_hit: bool = false,
    preparse_hits: usize = 0,
    mapped: usize = 0,
    reused: usize = 0,
    dep_reused: usize = 0,
    delta_applied: bool = false,
    dirty_pages: usize = 0,
    materialize_ns: i96 = 0,
    hit_ns: ?i96 = null,
    raw: usize = 0,
    disk: usize = 0,
    artifact: ValId = undefined,
};

fn addField(h: *Hash, bytes: Bytes) void {
    var size: [8]u8 = undefined;
    std.mem.writeInt(u64, &size, bytes.len, .little);
    h.update(&size);
    h.update(bytes);
}

// Bind to the loaded image even if a concurrent installation replaced its path.
pub fn compilerId(io: Io) !ValId {
    if (builtin.os.tag == .macos) {
        const base = std.c._dyld_get_image_header_containing_address(@ptrCast(&compilerId)) orelse return error.MissingCompilerImage;
        const header: *const std.macho.mach_header_64 = @ptrCast(@alignCast(base));
        const commands: [*]const u8 = @as([*]const u8, @ptrCast(header)) + @sizeOf(std.macho.mach_header_64);
        var it = try std.macho.LoadCommandIterator.init(header, commands[0..header.sizeofcmds]);
        while (try it.next()) |lc| if (lc.hdr.cmd == .UUID) return extents.hash(&(lc.cast(std.macho.uuid_command) orelse return error.InvalidMachO).uuid);
        return error.MissingCompilerId;
    }
    const file = try std.process.openExecutable(io, .{});
    defer file.close(io);
    const store = @import("item_store.zig");
    const mapping = try store.mapReadOnly(file, io, try file.length(io));
    defer store.releaseMapping(mapping);
    return extents.hash(mapping);
}

// One shard per dependency. Files can be interleaved by the parallel
// loader. Keep module order and group once, without scanning per crate.
pub fn cacheExports(cache: ArtifactCache, ws: *const ws_api.Workspace, compiler: ValId, mode: Bytes, stats: *Stats) !void {
    if (ws.crates.len <= 1) return;
    var scratch = std.heap.ArenaAllocator.init(cache.a);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    const groups = try tmp.alloc(std.ArrayList(usize), ws.crates.len);
    @memset(groups, .empty);
    for (ws.files.items(.crate_id), 0..) |id, i| {
        if (id != 0) try groups[id].append(tmp, i);
    }
    const keys = try tmp.alloc(ValId, groups.len);
    const files = try tmp.alloc([]const usize, groups.len);
    var count: usize = 0;
    for (groups, 0..) |group, id| {
        if (group.items.len == 0) continue;
        const crate = ws.crates.get(id);
        var content = Hash.init(.{});
        var features = Hash.init(.{});
        features.update(&compiler);
        addField(&features, mode);
        addField(&features, ws.interner.get(crate.edition));
        features.update(&.{@intFromBool(ws.include_tests)});
        for (group.items) |i| {
            const file = ws.files.get(i);
            addField(&content, ws.interner.get(file.path));
            const digest = if (std.mem.eql(u8, &file.content_id, &@import("../cas.zig").zero_id))
                @import("../cas.zig").hashDomain("blaze.src.v1", file.src)
            else
                file.content_id;
            content.update(&digest);
            const cfg = &file.ast.cfg_env;
            inline for (.{ cfg.target_arch, cfg.target_os, cfg.target_family, cfg.target_env, cfg.target_pointer_width, cfg.target_endian, cfg.target_vendor, cfg.target_abi, cfg.panic_strategy }) |s| addField(&features, s);
            features.update(&.{ @intFromBool(cfg.is_test), @intFromBool(cfg.debug_assertions) });
            // Features and package_version borrow loader scratch. Hash their
            // actual export effects instead: expanded source above and cfg
            // exclusions on the roots that appendDepExports traverses.
            const roots = file.ast.rootItems();
            features.update(std.mem.asBytes(&roots.len));
            if (file.ast.cfg_disabled_nodes.count() != 0 or file.ast.cfg_test_nodes.count() != 0) {
                for (roots, 0..) |node, ordinal| {
                    if (file.ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and file.ast.cfg_test_nodes.contains(node)))
                        features.update(std.mem.asBytes(&ordinal));
                }
            }
            features.update(std.mem.asBytes(&roots.len));
        }
        var key = Key{ .crate_name = ws.interner.get(crate.name), .ver = "crate-exports-v3", .content_blake3 = undefined, .features_hash = undefined };
        content.final(&key.content_blake3);
        features.final(&key.features_hash);
        keys[count] = key.valId();
        files[count] = group.items;
        count += 1;
    }
    const results = try cache.a.alloc(?ValId, count);
    defer cache.a.free(results);
    if (count != 0) try journal.lookupMany(cache.a, cache.io, cache.dir, keys[0..count], results);
    var dirty: std.AutoHashMapUnmanaged(ValId, ValId) = .empty;
    defer dirty.deinit(cache.a);
    var changes: std.ArrayList(journal.Change) = .empty;
    defer changes.deinit(cache.a);
    for (keys[0..count], files[0..count], results) |key, members, result| {
        if (result) |value| {
            if (try cache.reusable(value, .journal)) |existing| {
                var hit = existing;
                defer hit.deinit();
                if (hit.bytes.len != 0 and hit.bytes.ptr == hit.extent.mapping.ptr + hit.extent.rows[0].offset) stats.mapped += 1;
                stats.reused += members.len;
                stats.dep_reused += 1;
                continue;
            }
        }
        const slot = try dirty.getOrPut(cache.a, key);
        if (!slot.found_existing) {
            var arena = std.heap.ArenaAllocator.init(cache.a);
            defer arena.deinit();
            const a = arena.allocator();
            var entries: std.ArrayList(@import("item_store.zig").ExportEntry) = .empty;
            var names: std.StringHashMapUnmanaged(void) = .empty;
            for (members, 0..) |i, ordinal| try ws_api.appendDepExports(a, &entries, &names, ws, i, ordinal);
            var table: std.ArrayList(u8) = .empty;
            for (entries.items) |entry| {
                var name_len: [8]u8 = undefined;
                std.mem.writeInt(u64, &name_len, entry.item_name.len, .little);
                try table.appendSlice(a, &name_len);
                try table.appendSlice(a, entry.item_name);
                try table.appendSlice(a, &entry.sig_hash);
                var len: [8]u8 = undefined;
                std.mem.writeInt(u64, &len, entry.export_slice.len, .little);
                try table.appendSlice(a, &len);
                try table.appendSlice(a, entry.export_slice);
            }
            slot.value_ptr.* = try cache.stage(table.items, table.items.len >= 256);
            try changes.append(cache.a, .{ .key = key, .id = slot.value_ptr.* });
        }
    }
    if (changes.items.len != 0) try journal.insertMany(cache.a, cache.io, cache.dir, changes.items);
}

pub fn restore(cache: ArtifactCache, key: Key, path: Bytes, exec: bool, stats: *Stats) !bool {
    const start = Io.Clock.Timestamp.now(cache.io, .boot);
    const id = try journal.lookup(cache.a, cache.io, cache.dir, key.valId()) orelse return false;
    if (exec) {
        const before = Io.Clock.Timestamp.now(cache.io, .boot);
        // Keep cached images pinned to the verified descriptor through rename.
        const size = images.restore(cache.io, cache.dir, id, path) catch |err| switch (err) {
            error.FileNotFound, error.Corrupt => return false,
            else => return err,
        };
        stats.materialize_ns = before.durationTo(Io.Clock.Timestamp.now(cache.io, .boot)).raw.toNanoseconds();
        stats.raw = size;
        stats.disk = size;
        stats.artifact = id;
        stats.hit_ns = start.durationTo(Io.Clock.Timestamp.now(cache.io, .boot)).raw.toNanoseconds();
        return true;
    }
    var hit = try cache.reusable(id, .journal) orelse return false;
    defer hit.deinit();
    stats.hit_ns = start.durationTo(Io.Clock.Timestamp.now(cache.io, .boot)).raw.toNanoseconds();
    stats.raw = hit.bytes.len;
    stats.disk = hit.extent.mapping.len;
    stats.artifact = id;
    const before = Io.Clock.Timestamp.now(cache.io, .boot);
    try @import("publication.zig").write(cache.io, .cwd(), path, &.{hit.bytes}, .{});
    stats.materialize_ns = before.durationTo(Io.Clock.Timestamp.now(cache.io, .boot)).raw.toNanoseconds();
    return true;
}

const ws_api = @import("../sema/workspace/mod.zig");
const Paths = std.StringHashMapUnmanaged(void);

/// The mutable index only tells us where to scan. Binary keys always
/// require a sorted inventory and every digest, or a still-clean watch.
pub const Probe = struct {
    c: ArtifactCache,
    a: std.mem.Allocator,
    index: Key,
    started: i96,
    socket: ?Bytes = null,
    timings: ?*Stats = null,
    pub fn init(c: ArtifactCache, a: std.mem.Allocator, path: Bytes, name: Bytes, mode: Bytes, o: ws_api.LoadOptions) !Probe {
        var h = Hash.init(.{});
        addField(&h, try Io.Dir.cwd().realPathFileAlloc(c.io, ".", a));
        addField(&h, path);
        addField(&h, Io.Dir.cwd().realPathFileAlloc(c.io, path, a) catch |err| return if (err == error.FileNotFound) o.missing(path) else err);
        addField(&h, mode);
        h.update(&.{ @intFromBool(o.include_tests), @intFromBool(o.resolve_cargo_lock), @intFromBool(o.dep_interface_only), @intFromBool(o.compute_content_hashes) });
        h.update(std.mem.asBytes(&o.jobs));
        inline for (.{ "HOME", "CARGO_HOME", "BLAZE_SYSROOT" }) |env| addField(&h, ws_api.lookupEnv(o.environ, env) orelse "");
        h.update(std.mem.asBytes(&o.features.len));
        for (o.features) |f| addField(&h, f);
        for (o.deps) |d| {
            addField(&h, d.name);
            addField(&h, d.path);
            addField(&h, Io.Dir.cwd().realPathFileAlloc(c.io, d.path, a) catch |err| return if (err == error.FileNotFound) o.missing(d.path) else err);
        }
        var id: ValId = undefined;
        h.final(&id);
        return .{ .c = c, .a = a, .started = Io.Timestamp.now(c.io, .real).nanoseconds, .index = .{ .crate_name = name, .ver = "roots-v1", .features_hash = try compilerId(c.io), .content_blake3 = id } };
    }
    pub fn fetch(self: Probe, key: Key) !?Hit {
        const id = try journal.lookup(self.c.a, self.c.io, self.c.dir, key.valId()) orelse return null;
        return self.c.reusable(id, .journal);
    }
    pub fn lookup(self: Probe) !?Key {
        var hit = try self.fetch(self.index) orelse return null;
        defer hit.deinit();
        if (comptime builtin.os.tag == .macos) if (self.socket) |sock| {
            const query_start = Io.Clock.Timestamp.now(self.c.io, .boot);
            if (try daemon.Client.root(sock, self.index.valId(), hit.bytes)) |id| {
                var key = self.index;
                key.ver = "image-v1";
                key.content_blake3 = id;
                if (self.timings) |t| {
                    t.daemon_hit = true;
                    t.daemon_ns = query_start.durationTo(Io.Clock.Timestamp.now(self.c.io, .boot)).raw.toNanoseconds();
                }
                return key;
            }
        };
        return self.scan(hit.bytes, null);
    }
    pub fn record(self: Probe, ws: *const ws_api.Workspace) !?Key {
        var roots: Paths = .empty;
        var expected: Paths = .empty;
        for (0..ws.files.len) |i| {
            const f = ws.files.get(i);
            const path = ws.interner.get(f.path);
            const full = Io.Dir.cwd().realPathFileAlloc(self.c.io, path, self.a) catch |err| switch (err) {
                error.FileNotFound => return null,
                else => return err,
            };
            const parent = std.fs.path.dirname(full) orelse return null;
            try expected.put(self.a, full, {});
            var dir = parent;
            for (0..5) |_| {
                if (std.mem.eql(u8, std.fs.path.basename(dir), ".zig-cache")) {
                    dir = parent;
                    break;
                }
                if (try ws_api.pathExists(self.c.io, try std.fs.path.join(self.a, &.{ dir, "Cargo.toml" }))) break;
                dir = std.fs.path.dirname(dir) orelse {
                    dir = parent;
                    break;
                };
            } else dir = parent;
            try roots.put(self.a, dir, {});
        }
        var data: std.ArrayList(u8) = .empty;
        var it = roots.keyIterator();
        while (it.next()) |r| {
            try data.appendSlice(self.a, r.*);
            try data.append(self.a, 0);
        }
        if (data.items.len == 0) return null;
        const key = try self.scan(data.items, &expected) orelse return null;
        _ = try journal.commit(self.c.a, self.c.io, self.c.dir, &.{.{ .key = self.index.valId(), .id = try self.c.stage(data.items, true) }});
        return key;
    }
    fn scan(self: Probe, data: Bytes, expected: ?*Paths) !?Key {
        return self.inventory(data, expected, null) catch |err| switch (err) {
            error.FileNotFound, error.NotDir, error.UnstableInput, error.AccessDenied => null,
            else => return err,
        };
    }
    pub fn inventory(self: Probe, data: Bytes, expected: ?*Paths, watcher: ?*daemon.Watcher) !Key {
        const start = Io.Clock.Timestamp.now(self.c.io, .boot);
        const a = self.a;
        const io = self.c.io;
        var paths: Paths = .empty;
        var seen: Paths = .empty;
        var h = Hash.init(.{});
        h.update(&(if (watcher) |w| w.index else self.index.valId()));
        var roots = std.mem.tokenizeScalar(u8, data, 0);
        var jobs: std.ArrayList(Tree) = .empty;
        defer for (jobs.items) |*job| job.arena.deinit();
        while (roots.next()) |root| {
            if (watcher) |w| try w.watch(root);
            try jobs.append(a, .{ .io = io, .root = root });
            var parent: ?Bytes = root;
            while (parent) |p| : (parent = std.fs.path.dirname(p)) {
                if ((try seen.getOrPut(a, p)).found_existing) break;
                if (watcher) |w| {
                    if (!std.mem.eql(u8, p, root)) try w.watchAncestor(p);
                    const config = try std.fs.path.join(a, &.{ p, ".cargo" });
                    if (try ws_api.pathExists(io, config)) try w.watch(config);
                }
                for ([_]Bytes{ "Cargo.toml", "Cargo.lock", ".cargo/config", ".cargo/config.toml" }) |leaf| {
                    const path = try std.fs.path.join(a, &.{ p, leaf });
                    if (try ws_api.pathExists(io, path)) try paths.put(a, path, {});
                }
            }
        }
        if (watcher == null and jobs.items.len >= 4) {
            const lease = try pool.acquireSharedPool();
            defer lease.release();
            lease.pool.parallelForLpt(jobs.items.len, jobs.items, Tree.run);
        } else for (jobs.items) |*job| job.result = job.collect(watcher);
        for (jobs.items) |job| {
            try job.result;
            for (job.links.items) |link| {
                addField(&h, link.path);
                addField(&h, link.resolved);
            }
            for (job.files.items) |file| try paths.put(a, file, {});
        }
        const names = try a.alloc(Bytes, paths.count());
        var it = paths.keyIterator();
        for (names) |*n| n.* = it.next().?.*;
        std.mem.sortUnstable(Bytes, names, {}, less);
        if (watcher) |w| for (names) |name| try w.watch(name);
        const scan_end = Io.Clock.Timestamp.now(io, .boot);
        const sums = try a.alloc(anyerror!ValId, names.len);
        if (names.len < 8) {
            for (names, 0..) |name, i| sums[i] = hashFile(io, name);
        } else {
            const lease = try pool.acquireSharedPool();
            defer lease.release();
            lease.pool.parallelForLpt(names.len, Batch{ .io = io, .names = names, .sums = sums }, Batch.digest);
        }
        if (self.timings) |t| {
            t.file_count = names.len;
            t.discovery_ns = start.durationTo(scan_end).raw.toNanoseconds();
            t.hash_ns = scan_end.durationTo(Io.Clock.Timestamp.now(io, .boot)).raw.toNanoseconds();
        }
        for (names, sums) |path, sum| {
            const id = try sum;
            // The loader can replace f.src with macro-expanded bytes. Bind
            // the image to the original disk bytes and reject concurrent edits.
            if (expected) |map| {
                _ = map.remove(path);
                if ((try Io.Dir.cwd().statFile(io, path, .{})).ctime.nanoseconds >= self.started) return error.UnstableInput;
            }
            addField(&h, path);
            h.update(&id);
        }
        if (expected) |map| if (map.count() != 0) return error.UnstableInput;
        var key = self.index;
        key.ver = "image-v1";
        h.final(&key.content_blake3);
        return key;
    }
    const Tree = struct {
        io: Io,
        root: Bytes,
        arena: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
        files: std.ArrayList(Bytes) = .empty,
        links: std.ArrayList(Link) = .empty,
        result: anyerror!void = undefined,

        const Link = struct {
            path: Bytes,
            resolved: Bytes,
            fn byPath(_: void, x: Link, y: Link) bool {
                return less({}, x.path, y.path);
            }
        };
        fn run(jobs: []Tree, i: usize, _: *pool.WorkerCtx) void {
            jobs[i].result = jobs[i].collect(null);
        }
        fn collect(job: *Tree, watcher: ?*daemon.Watcher) !void {
            const io = job.io;
            const root = job.root;
            const dir = try Io.Dir.openDirAbsolute(io, root, .{ .iterate = true });
            defer dir.close(io);
            var walk = Scan{ .job = job, .watcher = watcher, .dir = dir };
            _ = try os_fast.bulkScanDir(io, dir, &walk, Scan.visit);
            // Drain each directory before opening children so the bulk buffer
            // and descriptor count stay independent of tree depth.
            while (walk.pending.pop()) |path| {
                walk.prefix = path;
                const child = try dir.openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
                defer child.close(io);
                _ = try os_fast.bulkScanDir(io, child, &walk, Scan.visit);
            }
            // Bind links to their targets independently of kernel enumeration order.
            std.mem.sortUnstable(Link, job.links.items, {}, Link.byPath);
        }
        const Scan = struct {
            job: *Tree,
            watcher: ?*daemon.Watcher,
            dir: Io.Dir,
            prefix: Bytes = "",
            pending: std.ArrayList(Bytes) = .empty,

            fn visit(walk: *Scan, e: os_fast.Entry) anyerror!void {
                const job = walk.job;
                const a = job.arena.allocator();
                if (e.kind == .directory) {
                    for ([_]Bytes{ ".git", ".blaze", "target", ".zig-cache" }) |skip| {
                        if (std.mem.eql(u8, e.name, skip)) return;
                    }
                    const path = try std.fs.path.join(a, &.{ walk.prefix, e.name });
                    if (walk.watcher) |w| try w.watch(try std.fs.path.join(a, &.{ job.root, path }));
                    try walk.pending.append(a, path);
                    return;
                }
                const source = ws_api.isSource(e.name);
                if (e.kind == .sym_link) {
                    if (walk.watcher != null and source) return error.UnstableInput;
                    const path = try std.fs.path.join(a, &.{ walk.prefix, e.name });
                    const resolved = try walk.dir.realPathFileAlloc(job.io, path, a);
                    const root = job.root;
                    if (!std.mem.startsWith(u8, resolved, root) or resolved.len <= root.len or resolved[root.len] != std.fs.path.sep) return error.UnstableInput;
                    try job.links.append(a, .{ .path = path, .resolved = resolved });
                    if (!source) return;
                }
                if (!source and !std.mem.eql(u8, e.name, "Cargo.toml") and !std.mem.eql(u8, e.name, "Cargo.lock")) return;
                try job.files.append(a, try std.fs.path.join(a, &.{ job.root, walk.prefix, e.name }));
            }
        };
    };
    fn less(_: void, x: Bytes, y: Bytes) bool {
        return std.mem.lessThan(u8, x, y);
    }
    const Batch = struct {
        io: Io,
        names: []const Bytes,
        sums: []anyerror!ValId,
        fn digest(b: Batch, i: usize, _: *pool.WorkerCtx) void {
            b.sums[i] = hashFile(b.io, b.names[i]);
        }
    };
    fn hashFile(io: Io, path: Bytes) !ValId {
        const file = try Io.Dir.cwd().openFile(io, path, .{});
        defer file.close(io);
        var buf: [64 * 1024]u8 = undefined;
        var h = Hash.init(.{});
        var offset: u64 = 0;
        while (true) {
            const n = try file.readPositional(io, &.{&buf}, offset);
            if (n == 0) break;
            h.update(buf[0..n]);
            offset += n;
        }
        var id: ValId = undefined;
        h.final(&id);
        return id;
    }
};

/// Delta writers own a unique sibling and publish it only after re-signing.
pub const cloneOrCopyFile = os_fast.cloneOrCopyFile;
