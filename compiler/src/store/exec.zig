// Executable images are already signed by the Mach-O writer. Never wrap them
// in an extent header, patch them in place or hardlink a writable output.
const std = @import("std");
const os = @import("builtin").os.tag;
const store = @import("item_store.zig");
const hash = @import("extents.zig").hash;
const Io = std.Io;
const Id = store.Hash;

fn publish(io: Io, dir: Io.Dir, path: []const u8, bytes: []const u8, executable: bool) !void {
    var tmp = try dir.createFileAtomic(io, path, .{ .replace = true });
    defer tmp.deinit(io);
    try tmp.file.writeStreamingAll(io, bytes);
    if (os != .windows and executable) try tmp.file.setPermissions(io, .fromMode(0o755));
    try tmp.file.sync(io);
    try tmp.replace(io);
}

// Local immutable APFS store only. The receipt detects accidental changes,
// including replacement and writes with restored mtime. It does not protect
// against a malicious store owner able to forge both files.
fn receipt(id: Id, stat: Io.File.Stat) Id {
    return hash(&(id ++ std.mem.toBytes(stat.inode) ++ std.mem.toBytes(stat.size) ++ std.mem.toBytes(@as(i128, stat.ctime.toNanoseconds())) ++ std.mem.toBytes(@as(i128, stat.mtime.toNanoseconds()))));
}

pub fn stage(io: Io, dir: Io.Dir, bytes: []const u8) !Id {
    if (bytes.len == 0) return error.Corrupt;
    const id = hash(bytes);
    const root = try dir.createDirPathOpen(io, "exec", .{});
    defer root.close(io);
    const name = std.fmt.bytesToHex(id, .lower);
    try publish(io, root, &name, bytes, true);
    if (os == .macos) {
        const file = try root.openFile(io, &name, .{ .follow_symlinks = false });
        defer file.close(io);
        const stat = try file.stat(io);
        if (stat.size != bytes.len) return error.Corrupt;
        const mapping = try store.mapReadOnly(file, io, bytes.len);
        defer store.releaseMapping(mapping);
        if (!std.mem.eql(u8, bytes, mapping)) return error.Corrupt;
        try publish(io, root, name ++ ".seal", &receipt(id, stat), false);
    }
    return id;
}

extern "c" fn fclonefileat(src: c_int, dst_dir: c_int, dst: [*:0]const u8, flags: u32) c_int;

// Pin the verified source via its open descriptor and rename a fresh sibling
// over the destination only once cloning succeeds, including for running apps.
fn clone(io: Io, file: Io.File, path: []const u8) !bool {
    const parent = try Io.Dir.cwd().openDir(io, std.fs.path.dirname(path) orelse ".", .{});
    defer parent.close(io);
    var nonce: [16]u8 = undefined;
    io.random(&nonce);
    const tmp = ".blaze-" ++ std.fmt.bytesToHex(nonce, .lower) ++ "\x00";
    switch (std.posix.errno(fclonefileat(file.handle, parent.handle, tmp[0 .. tmp.len - 1 :0], 0))) {
        .SUCCESS => {},
        .XDEV, .OPNOTSUPP => return false,
        else => |err| return std.posix.unexpectedErrno(err),
    }
    errdefer parent.deleteFile(io, tmp[0 .. tmp.len - 1]) catch |err| std.log.warn("clone cleanup failed: {s}", .{@errorName(err)});
    try parent.rename(tmp[0 .. tmp.len - 1], parent, std.fs.path.basename(path), io);
    return true;
}

pub fn restore(io: Io, dir: Io.Dir, id: Id, path: []const u8) !usize {
    const name = "exec/" ++ std.fmt.bytesToHex(id, .lower);
    const file = try dir.openFile(io, name, .{ .follow_symlinks = false });
    defer file.close(io);
    const stat = try file.stat(io);
    if (stat.kind != .file or stat.size == 0) return error.Corrupt;
    if (os == .macos and stat.permissions.toMode() & 0o7777 == 0o755) {
        var buf: [33]u8 = undefined;
        const seal = dir.readFile(io, (name ++ ".seal"), &buf) catch |err| switch (err) {
            error.FileNotFound => "",
            else => return err,
        };
        if (std.mem.eql(u8, seal, &receipt(id, stat)) and try clone(io, file, path)) return stat.size;
    }
    const mapping = try store.mapReadOnly(file, io, stat.size);
    defer store.releaseMapping(mapping);
    if (!std.mem.eql(u8, &id, &hash(mapping))) return error.Corrupt;
    try publish(io, .cwd(), path, mapping, true);
    return stat.size;
}

const macho = @import("../codegen/macho.zig");
const Module = @import("../codegen/aarch64.zig").CompiledModule;
const A = std.mem.Allocator;
const Bytes = []const u8;

// Local ABI-scoped snapshot. Reconstruct slots from the checked offsets.
const Header = extern struct {
    shape: Id,
    image: Id,
    hash_offset: usize,
    total_size: usize,
    code_end: usize,
    uuid_offset: usize,
    uuid: [16]u8,
};

fn shape(m: *const Module, entry: u32) Id {
    var h = std.crypto.hash.Blake3.init(.{});
    h.update(std.mem.asBytes(&entry));
    h.update(std.mem.asBytes(&m.code_words));
    h.update(std.mem.sliceAsBytes(m.fn_byte_offsets.items));
    h.update(&hash(m.asBytes()[m.code_words * 4 ..]));
    for (m.extern_syms.items) |sym| h.update(&hash(sym));
    inline for (.{ m.global_patches.items, m.extern_patches.items }) |sites| {
        h.update(std.mem.asBytes(&sites.len));
        for (sites) |site| {
            h.update(std.mem.asBytes(&site.word_idx));
            h.update(std.mem.asBytes(&site.rd));
            if (@hasField(@TypeOf(site), "offset")) h.update(std.mem.asBytes(&site.offset)) else h.update(std.mem.asBytes(&site.sym_id));
        }
    }
    var id: Id = undefined;
    h.final(&id);
    return id;
}

fn body(m: *const Module, i: usize) Bytes {
    const offsets = m.fn_byte_offsets.items;
    return m.asBytes()[offsets[i]..if (i + 1 < offsets.len) offsets[i + 1] else m.code_words * 4];
}

// Reproduce emitImage's UUID from the CodeDirectory before publishing.
// Padding is <16 bytes, smaller than one SHA-256 slot.
fn refreshHeader(a: A, io: Io, path: Bytes, ident: Bytes, header: *Header) !void {
    const file = try Io.Dir.cwd().openFile(io, path, .{ .mode = .read_write });
    defer file.close(io);
    var page: [4096]u8 = undefined;
    const n = (header.total_size - header.hash_offset) / 32;
    if (n == 0 or header.uuid_offset > page.len - 16) return error.InvalidLayout;
    const hashes = try a.alloc(u8, (n - 1) * 32);
    if (try file.readPositionalAll(io, hashes, header.hash_offset + 32) != hashes.len or try file.readPositionalAll(io, &page, 0) != page.len) return error.BaseMismatch;
    const Sha = std.crypto.hash.sha2.Sha256;
    var h = Sha.init(.{});
    h.update(ident);
    h.update(hashes);
    header.uuid = h.finalResult()[0..16].*;
    header.uuid[6] = (header.uuid[6] & 15) | 64;
    header.uuid[8] = (header.uuid[8] & 63) | 128;
    @memcpy(page[header.uuid_offset..][0..16], &header.uuid);
    var digest: Id = undefined;
    Sha.hash(&page, &digest, .{});
    try file.writePositionalAll(io, &header.uuid, header.uuid_offset);
    try file.writePositionalAll(io, &digest, header.hash_offset);
}

fn patch(a: A, io: Io, root: Io.Dir, name: Bytes, tmp: Bytes, ident: Bytes, m: *const Module, current: Bytes, header: *Header) !?usize {
    const old = root.readFileAlloc(io, name, a, .limited(current.len + 1)) catch |err| switch (err) {
        error.FileNotFound, error.StreamTooLong => return null,
        else => return err,
    };
    if (old.len != current.len or !std.mem.eql(u8, old[0..32], &hash(old[32..]))) return null;
    const prev = std.mem.bytesToValue(Header, old[32..][0..@sizeOf(Header)]);
    if (!std.mem.eql(u8, &prev.shape, &header.shape)) return null;
    const base_name = std.fmt.bytesToHex(prev.image, .lower);
    const base = root.openFile(io, &base_name, .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    defer base.close(io);
    const stat = try base.stat(io);
    var seal: [33]u8 = undefined;
    const stamp = root.readFile(io, base_name ++ ".seal", &seal) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    if (stat.size != prev.total_size) return null;
    if (!std.mem.eql(u8, stamp, &receipt(prev.image, stat))) {
        const mapped = try store.mapReadOnly(base, io, stat.size);
        defer store.releaseMapping(mapped);
        if (!std.mem.eql(u8, &prev.image, &hash(mapped))) return null;
    }
    const offsets = m.fn_byte_offsets.items;
    const slots = try a.alloc(macho.DeltaLayout.Slot, offsets.len);
    var patches: std.ArrayList(macho.FnPatch) = .empty;
    const start = std.math.sub(usize, prev.code_end, m.code_words * 4) catch return null;
    for (offsets, 0..) |off, i| {
        const code = body(m, i);
        slots[i] = .{ .offset = start + off, .capacity = code.len };
        const p = 32 + @sizeOf(Header) + 32 * i;
        if (!std.mem.eql(u8, old[p..][0..32], current[p..][0..32])) {
            if (patches.items.len >= @max(1, offsets.len / 4)) return null;
            try patches.append(a, .{ .fn_id = @intCast(i), .code = try a.dupe(u8, code) });
        }
    }
    if (patches.items.len == 0) return null;
    // Identical relocation inputs imply identical relocated words.
    inline for (.{ m.global_patches.items, m.extern_patches.items }) |sites| for (sites) |site| {
        const pos = start + site.word_idx * 4;
        for (patches.items) |change| {
            const off = slots[change.fn_id].offset;
            if (pos < off or pos >= off + change.code.len) continue;
            if (pos + 16 > off + change.code.len) return null;
            if (try base.readPositionalAll(io, @constCast(change.code[pos - off ..][0..16]), pos) != 16) return null;
        }
    };
    const layout = macho.DeltaLayout{ .slots = slots, .code_end = prev.code_end, .uuid = prev.uuid, .uuid_offset = prev.uuid_offset, .hash_offset = prev.hash_offset, .total_size = prev.total_size };
    const result = macho.patchDeltaExecutable(a, io, try root.realPathFileAlloc(io, &base_name, a), tmp, layout, patches.items) catch |err| switch (err) {
        error.SlotOverflow, error.BaseMismatch, error.InvalidLayout, error.InvalidEntryFn, error.InvalidCode, error.CloneFailed => return null,
        else => return err,
    };
    header.* = prev;
    try refreshHeader(a, io, tmp, ident, header);
    return result.dirty_pages + 1;
}

const BodyHashes = struct {
    module: *const Module,
    out: []u8,

    fn digest(batch: BodyHashes, i: usize, _: *@import("../fast/work_pool.zig").WorkerCtx) void {
        batch.out[i * 32 ..][0..32].* = hash(body(batch.module, i));
    }
};

/// Build in exec/ so a patched clone stays copy-on-write through publication.
pub fn buildMachO(a: A, io: Io, dir: Io.Dir, project: Id, key: Id, out: Bytes, m: *const Module, entry: u32) !?usize {
    const root = try dir.createDirPathOpen(io, "exec", .{});
    defer root.close(io);
    const name = std.fmt.bytesToHex(hash(&(project ++ hash(out))), .lower) ++ ".delta";
    var nonce: [16]u8 = undefined;
    io.random(&nonce);
    const leaf = std.fmt.bytesToHex(nonce, .lower) ++ ".tmp";
    const tmp = try std.fs.path.join(a, &.{ try root.realPathFileAlloc(io, ".", a), leaf });
    const ident = std.fs.path.basename(out);
    const offsets = m.fn_byte_offsets.items;
    const data = try a.alloc(u8, 32 + @sizeOf(Header) + 32 * offsets.len);
    const batch = BodyHashes{ .module = m, .out = data[32 + @sizeOf(Header) ..] };
    if (offsets.len >= 128) {
        const lease = try @import("../fast/work_pool.zig").acquireSharedPool();
        defer lease.release();
        lease.pool.parallelForSteal(offsets.len, batch, BodyHashes.digest);
    } else {
        for (offsets, 0..) |_, i| batch.out[i * 32 ..][0..32].* = hash(body(m, i));
    }
    var header: Header = undefined;
    header.shape = shape(m, entry);
    defer root.deleteFile(io, leaf) catch |err| if (err != error.FileNotFound) {
        std.log.warn("delta cleanup: {s}", .{@errorName(err)});
    };
    const dirty = try patch(a, io, root, name, tmp, ident, m, data, &header);
    if (dirty == null) {
        const layout = try macho.writeDeltaBase(a, io, tmp, m, entry, ident);
        header.hash_offset = layout.hash_offset;
        header.total_size = layout.total_size;
        header.code_end = layout.code_end;
        header.uuid_offset = layout.uuid_offset;
        header.uuid = layout.uuid;
    }
    const file = try root.openFile(io, leaf, .{});
    defer file.close(io);
    try file.sync(io);
    const mapping = try store.mapReadOnly(file, io, header.total_size);
    defer store.releaseMapping(mapping);
    try std.crypto.hash.Blake3.hashParallel(mapping, &header.image, .{}, a, io);
    const dest = std.fmt.bytesToHex(header.image, .lower);
    try root.rename(leaf, root, &dest, io);
    try publish(io, root, dest ++ ".seal", &receipt(header.image, try file.stat(io)), false);
    try @import("journal.zig").insert(a, io, dir, .{ .key = key, .id = header.image });
    @memcpy(data[32..][0..@sizeOf(Header)], std.mem.asBytes(&header));
    @memcpy(data[0..32], &hash(data[32..]));
    try publish(io, root, name, data, false);
    _ = try restore(io, dir, header.image, out);
    return dirty;
}

/// Local, compiler-versioned hint inside a verified extent. A failed check
/// requires another full inventory, including the content hashes. Directory
/// stamps cover membership changes, absent paths cover ancestor config.
pub const Fingerprints = struct {
    const pool = @import("../fast/work_pool.zig");
    const Kind = enum(u8) { file, directory, absent };
    const Stamp = extern struct {
        inode: u64,
        size: u64,
        modified: i64,
        changed: i64,
        len: u32,
        kind: u8,
        reserved: [3]u8 = @splat(0),
    };
    const Row = struct {
        path: Bytes,
        stamp: Stamp,
        matches: bool = false,
    };
    const Batch = struct {
        io: Io,
        rows: []Row,
        limit: i96,
        recording: bool,

        fn check(b: Batch, i: usize, _: *pool.WorkerCtx) void {
            const row = &b.rows[i];
            const st = Io.Dir.cwd().statFile(b.io, row.path, .{ .follow_symlinks = false }) catch |err| {
                // Only a definite ENOENT can prove an absence. Other errors
                // force the regular scan, which reports their cause.
                row.matches = err == error.FileNotFound and row.stamp.kind == @backingInt(Kind.absent);
                return;
            };
            const kind: Kind = switch (st.kind) {
                .file => .file,
                .directory => .directory,
                else => return,
            };
            if (@backingInt(kind) != row.stamp.kind or st.ctime.nanoseconds >= b.limit) return;
            if (!b.recording and st.mtime.nanoseconds >= b.limit) return;
            const current = Stamp{
                .inode = st.inode,
                .size = st.size,
                .modified = std.math.cast(i64, st.mtime.nanoseconds) orelse return,
                .changed = std.math.cast(i64, st.ctime.nanoseconds) orelse return,
                .len = row.stamp.len,
                .kind = row.stamp.kind,
            };
            if (b.recording) row.stamp = current;
            row.matches = std.meta.eql(current, row.stamp);
        }

        fn run(b: Batch) !bool {
            const lease = try pool.acquireSharedPool();
            defer lease.release();
            // Long registry paths and negative lookups have different costs.
            lease.pool.parallelForSteal(b.rows.len, b, check);
            for (b.rows) |row| if (!row.matches) return false;
            return true;
        }
    };

    /// started_ns must precede discovery and hashing, so an intervening
    /// change cannot pair a new fingerprint with an old content digest.
    pub fn capture(a: A, io: Io, files: []const Bytes, dirs: []const Bytes, missing: []const Bytes, started_ns: i96) !?[]u8 {
        if (files.len == 0) return null;
        const rows = try a.alloc(Row, files.len + dirs.len + missing.len);
        defer a.free(rows);
        var n: usize = 0;
        var size: usize = 8 + rows.len * @sizeOf(Stamp);
        inline for (.{ files, dirs, missing }, .{ Kind.file, Kind.directory, Kind.absent }) |paths, kind| {
            for (paths) |path| {
                rows[n] = .{ .path = path, .stamp = .{
                    .inode = 0,
                    .size = 0,
                    .modified = 0,
                    .changed = 0,
                    .kind = @backingInt(kind),
                    .len = @intCast(path.len),
                } };
                n += 1;
                size += path.len;
            }
        }
        if (!try (Batch{ .io = io, .rows = rows, .limit = started_ns, .recording = true }).run()) return null;
        const bytes = try a.alloc(u8, size);
        std.mem.writeInt(u64, bytes[0..8], rows.len, .little);
        var rest = bytes[8..];
        for (rows) |row| {
            @memcpy(rest[0..@sizeOf(Stamp)], std.mem.asBytes(&row.stamp));
            rest = rest[@sizeOf(Stamp)..];
            @memcpy(rest[0..row.path.len], row.path);
            rest = rest[row.path.len..];
        }
        return bytes;
    }

    pub fn valid(a: A, io: Io, bytes: Bytes, now_ns: i96) !bool {
        if (bytes.len < 8) return false;
        const n = std.mem.readInt(u64, bytes[0..8], .little);
        var rest = bytes[8..];
        if (n == 0 or n > rest.len / @sizeOf(Stamp)) return false;
        const rows = try a.alloc(Row, @intCast(n));
        defer a.free(rows);
        for (rows) |*row| {
            if (rest.len < @sizeOf(Stamp)) return false;
            const stamp = std.mem.bytesToValue(Stamp, rest[0..@sizeOf(Stamp)]);
            rest = rest[@sizeOf(Stamp)..];
            if (stamp.len == 0 or stamp.len > rest.len) return false;
            row.* = .{ .path = rest[0..stamp.len], .stamp = stamp };
            rest = rest[stamp.len..];
        }
        if (rest.len != 0) return false;
        const limit = now_ns - @mod(now_ns, std.time.ns_per_s);
        return (Batch{ .io = io, .rows = rows, .limit = limit, .recording = false }).run();
    }
};

/// Receives the same paths, in the same discovery pass, as a daemon
/// subscription. Probe.inventory releases its tree arenas before returning.
pub const Collector = struct {
    a: A,
    io: Io,
    files: std.ArrayList(Bytes) = .empty,
    dirs: std.ArrayList(Bytes) = .empty,
    missing: std.ArrayList(Bytes) = .empty,

    pub fn register(self: *Collector, path: Bytes, ancestor: bool) !void {
        if (!std.fs.path.isAbsolute(path)) return error.UnstableInput;
        if (ancestor) {
            // A sibling in /tmp is unrelated. Record the absent names instead
            // of stamping every parent through /. Existing config directories
            // and config files receive their own watch from Probe.inventory.
            for ([_]Bytes{ "Cargo.toml", "Cargo.lock", ".cargo" }) |leaf| {
                const name = try std.fs.path.join(self.a, &.{ path, leaf });
                const st = Io.Dir.cwd().statFile(self.io, name, .{ .follow_symlinks = false }) catch |err| switch (err) {
                    error.FileNotFound => {
                        try self.missing.append(self.a, name);
                        continue;
                    },
                    else => return err,
                };
                if (st.kind == .sym_link) return error.UnstableInput;
                if (st.kind == .directory) try self.dirs.append(self.a, name) else try self.files.append(self.a, name);
            }
            return;
        }
        const st = try Io.Dir.cwd().statFile(self.io, path, .{ .follow_symlinks = false });
        const paths = switch (st.kind) {
            .directory => &self.dirs,
            .file => &self.files,
            else => return error.UnstableInput,
        };
        try paths.append(self.a, try self.a.dupe(u8, path));
    }
};

// This checksum is local to the hint. Use the native SHA-256 instructions
// for the serial check before any persisted path can reach statFile.
fn inventoryChecksum(bytes: Bytes) Id {
    var id: Id = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &id, .{});
    return id;
}

/// The macOS CLI always probes daemon.sock before falling back to discovery.
/// A local hint binds the exact root request, inventory digest and stamps in
/// one atomic file. The mutable cache, like the executable seal, is local.
pub fn localRoot(socket_path: Bytes, index: Id, data: Bytes) !?Id {
    if (!std.mem.eql(u8, std.fs.path.basename(socket_path), "daemon.sock")) return null;
    const parent = std.fs.path.dirname(socket_path) orelse return null;
    const cache = @import("artifact_cache.zig");
    const g = std.heap.smp_allocator;
    var arena = std.heap.ArenaAllocator.init(g);
    defer arena.deinit();
    const a = arena.allocator();
    var threaded = Io.Threaded.init(g, .{});
    defer threaded.deinit();
    const io = threaded.io();
    const started = Io.Timestamp.now(io, .real).nanoseconds;
    const dir = try Io.Dir.cwd().createDirPathOpen(io, parent, .{});
    defer dir.close(io);
    var h = std.crypto.hash.Blake3.init(.{});
    h.update("blaze.inventory.v2");
    h.update(&index);
    h.update(data);
    var key: Id = undefined;
    h.final(&key);
    const name = "inventory-" ++ std.fmt.bytesToHex(key, .lower);
    const limit = 16 * 1024 * 1024;
    const old = dir.readFileAlloc(io, name, a, .limited(limit)) catch |err| switch (err) {
        error.FileNotFound, error.StreamTooLong => "",
        else => return err,
    };
    if (old.len > 96 and std.mem.eql(u8, old[32..64], &key) and std.mem.eql(u8, old[0..32], &inventoryChecksum(old[32..])) and
        try Fingerprints.valid(a, io, old[96..], started)) return old[64..96].*;

    const probe = cache.Probe{
        .a = a,
        .c = .{ .a = g, .io = io, .dir = dir },
        .started = started,
        .index = .{ .crate_name = "", .ver = "", .features_hash = @splat(0), .content_blake3 = @splat(0) },
    };
    var collector = Collector{ .a = a, .io = io };
    var watch = @import("daemon.zig").Watcher{ .g = g, .kq = -1, .key = key, .index = index, .collector = &collector };
    const result = probe.inventory(data, null, &watch) catch |err| switch (err) {
        error.UnstableInput, error.FileNotFound, error.NotDir, error.AccessDenied => return null,
        else => return err,
    };
    const stamps = try Fingerprints.capture(a, io, collector.files.items, collector.dirs.items, collector.missing.items, started) orelse return null;
    if (stamps.len <= limit - 96) {
        const record = try a.alloc(u8, 96 + stamps.len);
        record[32..64].* = key;
        record[64..96].* = result.content_blake3;
        @memcpy(record[96..], stamps);
        record[0..32].* = inventoryChecksum(record[32..]);
        try publish(io, dir, name, record, false);
    }
    return result.content_blake3;
}
