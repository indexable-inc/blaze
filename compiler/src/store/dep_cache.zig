//! Immutable parsed/lowered dependency bundles. Each committed tuple names
//! one content digest. Compression and physical placement never enter the key.
const std = @import("std");
const bzex = @import("bzex01.zig");
const blpd = @import("blpd.zig");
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
    extent: bzex.Extent,
    /// Borrowed until deinit. Raw shards point directly into the mapping.
    bytes: []const u8,

    pub fn deinit(self: *Hit) void {
        self.extent.deinit();
        self.* = undefined;
    }
};

/// Borrow the directory so callers can share a store across sessions.
pub const DepCache = struct {
    a: std.mem.Allocator,
    io: std.Io,
    dir: std.Io.Dir,

    /// Pass the user's home directory. Caller closes the returned handle.
    pub fn openDir(io: std.Io, home: std.Io.Dir) !std.Io.Dir {
        return home.createDirPathOpen(io, ".blaze/store/bzex", .{});
    }

    fn read(self: DepCache, id: ValId) !Hit {
        const path = std.fmt.bytesToHex(id, .lower);
        var extent = try bzex.open(self.a, self.io, self.dir, &path);
        errdefer extent.deinit();
        const bytes = extent.lookup(id) orelse return error.WrongShard;
        return .{ .extent = extent, .bytes = bytes };
    }

    /// Only an absent manifest entry is a miss. A broken published
    /// reference must surface even if the underlying error is FileNotFound.
    pub fn get(self: DepCache, key: Key) !?Hit {
        const id = try blpd.lookup(self.a, self.io, self.dir, key.valId()) orelse return null;
        return try self.read(id);
    }

    /// A crash before manifest publication can leave an unreferenced
    /// extent. Verify and reuse it (also deduplicates across crate keys).
    pub fn put(self: DepCache, key: Key, bytes: []const u8, compress: bool) !void {
        try blpd.insert(self.a, self.io, self.dir, .{ .key = key.valId(), .id = try self.stage(bytes, compress) });
    }
    fn stage(self: DepCache, bytes: Bytes, compress: bool) !ValId {
        const id = bzex.hash(bytes);
        if (self.read(id)) |existing| {
            var hit = existing;
            hit.deinit();
        } else |err| switch (err) {
            error.FileNotFound, error.Corrupt, error.WrongShard => {
                const path = std.fmt.bytesToHex(id, .lower);
                try bzex.write(self.a, self.io, self.dir, &path, &.{.{ .bytes = bytes, .compress = compress }});
            },
            else => return err,
        }
        return id;
    }
};

const Hash = std.crypto.hash.Blake3;
const Io = std.Io;
const Bytes = []const u8;
const builtin = @import("builtin");

pub const Stats = struct {
    mapped: usize = 0,
    reused: usize = 0,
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
fn compilerId(io: Io) !ValId {
    if (builtin.os.tag == .macos) {
        const base = std.c._dyld_get_image_header_containing_address(@ptrCast(&compilerId)) orelse return error.MissingCompilerImage;
        const header: *const std.macho.mach_header_64 = @ptrCast(@alignCast(base));
        const commands: [*]const u8 = @as([*]const u8, @ptrCast(header)) + @sizeOf(std.macho.mach_header_64);
        var it = try std.macho.LoadCommandIterator.init(header, commands[0..header.sizeofcmds]);
        while (try it.next()) |lc| if (lc.hdr.cmd == .UUID) return bzex.hash(&(lc.cast(std.macho.uuid_command) orelse return error.InvalidMachO).uuid);
        return error.MissingCompilerId;
    }
    const file = try std.process.openExecutable(io, .{});
    defer file.close(io);
    const store = @import("item_store.zig");
    const mapping = try store.mapReadOnly(file, io, try file.length(io));
    defer store.releaseMapping(mapping);
    return bzex.hash(mapping);
}

fn recover(cache: DepCache, id: ValId) !?Hit {
    return cache.read(id) catch |err| switch (err) {
        error.Corrupt, error.WrongShard, error.FileNotFound => {
            std.log.warn("bzex/{s}: {s}, rebuilding", .{ std.fmt.bytesToHex(id, .lower), @errorName(err) });
            return null;
        },
        else => return err,
    };
}

// The loader has already expanded macros. Cache the ordered export signatures
// and body identities separately so an edit need only reslice changed files.
pub fn buildKey(cache: DepCache, ws: *const @import("../sema/workspace.zig").Workspace, name: Bytes, mode: Bytes, stats: *Stats) !Key {
    const compiler = try compilerId(cache.io);
    var h = Hash.init(.{});
    addField(&h, mode);
    addField(&h, name);
    h.update(&.{@intFromBool(ws.include_tests)});
    const modules_len = ws.mod_files.count();
    inline for (.{ ws.crates.len, ws.crate_dep_edges.items.len, modules_len, ws.files.len }) |len| h.update(std.mem.asBytes(&len));
    for (0..ws.crates.len) |i| {
        const c = ws.crates.get(i);
        addField(&h, ws.interner.get(c.name));
        addField(&h, ws.interner.get(c.edition));
        h.update(&.{@backingInt(c.sysroot_tier)});
        h.update(std.mem.asBytes(&c.root_file));
    }
    for (ws.crate_dep_edges.items) |edge| {
        h.update(std.mem.asBytes(&edge.from));
        h.update(std.mem.asBytes(&edge.to));
        addField(&h, ws.interner.get(edge.alias));
    }
    var modules = ws.mod_files.iterator();
    while (modules.next()) |e| {
        h.update(std.mem.asBytes(e.key_ptr));
        h.update(std.mem.asBytes(e.value_ptr));
    }
    const keys = try cache.a.alloc(ValId, ws.files.len);
    defer cache.a.free(keys);
    const files = try cache.a.alloc(usize, ws.files.len);
    defer cache.a.free(files);
    var count: usize = 0;
    for (0..ws.files.len) |i| {
        const file = ws.files.get(i);
        addField(&h, ws.interner.get(file.path));
        h.update(std.mem.asBytes(&file.crate_id));
        const cfg = &file.ast.cfg_env;
        var features = Hash.init(.{});
        features.update(&compiler);
        inline for (.{ cfg.target_arch, cfg.target_os, cfg.target_family, cfg.target_env, cfg.target_pointer_width, cfg.target_endian, cfg.target_vendor, cfg.target_abi, cfg.panic_strategy, cfg.package_version orelse "" }) |s| addField(&features, s);
        features.update(&.{ @intFromBool(cfg.is_test), @intFromBool(cfg.debug_assertions), @intFromBool(ws.include_tests) });
        for (cfg.features) |s| addField(&features, s);
        var config: ValId = undefined;
        features.final(&config);
        const key = Key{ .crate_name = ws.interner.get(ws.crates.items(.name)[file.crate_id]), .ver = "exports-v2", .content_blake3 = bzex.hash(file.src), .features_hash = config };
        const file_id = key.valId();
        h.update(&file_id);
        if (file.crate_id == 0) continue;
        keys[count] = file_id;
        files[count] = i;
        count += 1;
    }
    const results = try cache.a.alloc(?ValId, count);
    defer cache.a.free(results);
    if (count != 0) try blpd.lookupMany(cache.a, cache.io, cache.dir, keys[0..count], results);
    var dirty: std.AutoHashMapUnmanaged(ValId, ValId) = .empty;
    defer dirty.deinit(cache.a);
    var changes: std.ArrayList(blpd.Change) = .empty;
    defer changes.deinit(cache.a);
    for (keys[0..count], files[0..count], results) |key, i, result| {
        if (result) |value| {
            if (try recover(cache, value)) |existing| {
                var hit = existing;
                defer hit.deinit();
                h.update(&value);
                if (hit.bytes.len != 0 and hit.bytes.ptr == hit.extent.mapping.ptr + hit.extent.rows[0].offset) stats.mapped += 1;
                stats.reused += 1;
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
            try @import("../sema/workspace.zig").appendDepExports(a, &entries, &names, ws, i, 0);
            var table: std.ArrayList(u8) = .empty;
            for (entries.items) |entry| {
                try table.appendSlice(a, &entry.sig_hash);
                var len: [8]u8 = undefined;
                std.mem.writeInt(u64, &len, entry.export_slice.len, .little);
                try table.appendSlice(a, &len);
                try table.appendSlice(a, entry.export_slice);
            }
            slot.value_ptr.* = try cache.stage(table.items, table.items.len >= 256);
            try changes.append(cache.a, .{ .key = key, .id = slot.value_ptr.* });
        }
        h.update(slot.value_ptr);
    }
    if (changes.items.len != 0) try blpd.insertMany(cache.a, cache.io, cache.dir, changes.items);
    var id: ValId = undefined;
    h.final(&id);
    return .{ .crate_name = name, .ver = "binary-v1", .content_blake3 = id, .features_hash = compiler };
}

pub fn restore(cache: DepCache, key: Key, path: Bytes, exec: bool, stats: *Stats) !bool {
    const start = Io.Clock.Timestamp.now(cache.io, .boot);
    const id = try blpd.lookup(cache.a, cache.io, cache.dir, key.valId()) orelse return false;
    var hit = try recover(cache, id) orelse return false;
    defer hit.deinit();
    stats.hit_ns = start.durationTo(Io.Clock.Timestamp.now(cache.io, .boot)).raw.toNanoseconds();
    stats.raw = hit.bytes.len;
    stats.disk = hit.extent.mapping.len;
    stats.artifact = id;
    try emit(cache.io, path, hit.bytes, exec);
    return true;
}

pub fn emit(io: Io, path: Bytes, bytes: Bytes, exec: bool) !void {
    var file = try Io.Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
    defer file.deinit(io);
    try file.file.writeStreamingAll(io, bytes);
    if (builtin.os.tag != .windows and exec) try file.file.setPermissions(io, .fromMode(0o755));
    try file.replace(io);
}
