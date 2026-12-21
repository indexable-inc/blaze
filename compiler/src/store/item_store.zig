const std = @import("std");
const Allocator = std.mem.Allocator;
const windows = @import("builtin").os.tag == .windows;
const Mapping = []align(std.heap.page_size_min) const u8;

pub const Hash = [32]u8;

pub const StoreError = error{ InvalidMagic, UnsupportedVersion, TruncatedObject, CorruptDigest, CorruptBounds, CorruptHashTable, InvalidKey, NotFound, IoError, OutOfMemory } || std.posix.MMapError;

pub const CompileMode = enum(u32) { debug = 0, release_fast = 1, release_safe = 2, jit = 3 };

pub const Reloc = extern struct { offset: u32, kind: u16, addend: i16, target_key: Hash };
comptime {
    if (@sizeOf(Reloc) != 40 or @alignOf(Reloc) != 4 or @bitSizeOf(usize) < 64 or @import("builtin").cpu.arch.endian() != .little) @compileError("requires 64-bit little-endian mapped layout");
}

fn hash(parts: []const []const u8) Hash {
    var h = std.crypto.hash.Blake3.init(.{});
    for (parts) |p| h.update(p);
    var result: Hash = undefined;
    h.final(&result);
    return result;
}

pub fn computeBzoKey(body_hash: Hash, transitive_sig_hash: Hash, mode: CompileMode, compiler_abi: u64) Hash {
    const tag: u32 = @backingInt(mode);
    return hash(&.{ "blaze.bzo.key.v1:", &body_hash, &transitive_sig_hash, std.mem.asBytes(&tag), std.mem.asBytes(&compiler_abi) });
}

fn narrow(n: usize) StoreError!u32 {
    return std.math.cast(u32, n) orelse error.CorruptBounds;
}

fn word(b: []const u8, i: usize) u32 {
    return std.mem.readInt(u32, b[i * 4 ..][0..4], .little);
}

fn put(b: []u8, i: usize, v: u32) void {
    std.mem.writeInt(u32, b[i * 4 ..][0..4], v, .little);
}

const Format = enum {
    bzo,
    zbp,

    fn magic(f: Format) *const [4]u8 {
        return switch (f) {
            .bzo => "BZO1",
            .zbp => "ZBP2",
        };
    }

    fn digest(f: Format, b: []const u8) Hash {
        const domain: []const u8 = switch (f) {
            .bzo => "blaze.bzo.v1:",
            .zbp => "blaze.zbp.export.v1:",
        };
        return hash(&.{ domain, b[0..32], b[64..] });
    }
};

fn header(b: []const u8, f: Format) StoreError!u64 {
    if (b.len < 64) return error.TruncatedObject;
    if (!std.mem.eql(u8, b[0..4], f.magic())) return error.InvalidMagic;
    if (word(b, 1) != 1) return error.UnsupportedVersion;
    return std.mem.readInt(u64, b[24..32], .little);
}

fn verify(b: []const u8, f: Format, len: usize) StoreError!Hash {
    if (b.len < len) return error.TruncatedObject;
    if (b.len != len) return error.CorruptBounds;
    const digest = f.digest(b);
    if (!std.mem.eql(u8, &digest, b[32..64])) return error.CorruptDigest;
    return digest;
}

fn finish(gpa: Allocator, path: []const u8, b: []u8, f: Format, fields: [4]u32, extra: u64) StoreError!void {
    b[0..4].* = f.magic().*;
    put(b, 1, 1);
    for (fields, 2..) |v, i| put(b, i, v);
    std.mem.writeInt(u64, b[24..32], extra, .little);
    b[32..64].* = f.digest(b);
    try publish(gpa, path, b);
}

pub const BzoInput = struct { code_words: []const u32, rodata: []const u8, relocs: []const Reloc, mode: CompileMode = .jit, compiler_abi: u64 = 1 };

fn codeEnd(n: usize) usize {
    return 64 + 4 * n;
}

fn relocEnd(n: usize, r: usize) usize {
    return codeEnd(n) + @sizeOf(Reloc) * r;
}

pub const MappedBzo = struct {
    mapping: Mapping,
    file_len: usize,
    code_word_count: u32,
    reloc_count: u32,
    rodata_len: u32,
    mode: CompileMode,
    compiler_abi: u64,
    payload_blake3: Hash,

    pub fn codeWords(self: *const MappedBzo) []align(4) const u32 {
        return @alignCast(std.mem.bytesAsSlice(u32, self.mapping[64..codeEnd(self.code_word_count)]));
    }

    pub fn relocs(self: *const MappedBzo) []align(4) const Reloc {
        return @alignCast(std.mem.bytesAsSlice(Reloc, self.mapping[codeEnd(self.code_word_count) .. self.file_len - self.rodata_len]));
    }

    pub fn rodata(self: *const MappedBzo) []const u8 {
        return self.mapping[self.file_len - self.rodata_len ..];
    }

    pub fn deinit(self: *MappedBzo) void {
        releaseMapping(self.mapping);
        self.* = undefined;
    }
};

pub fn verifyBzoBytes(bytes: []const u8) StoreError!struct { code_word_count: u32, reloc_count: u32, rodata_len: u32, mode: CompileMode, compiler_abi: u64, payload_blake3: Hash } {
    const abi = try header(bytes, .bzo);
    const n = word(bytes, 2);
    const r = word(bytes, 3);
    const d = word(bytes, 4);
    const mode = std.enums.fromInt(CompileMode, word(bytes, 5)) orelse return error.CorruptBounds;
    return .{ .code_word_count = n, .reloc_count = r, .rodata_len = d, .mode = mode, .compiler_abi = abi, .payload_blake3 = try verify(bytes, .bzo, relocEnd(n, r) + d) };
}

pub fn writeBzoAtomic(gpa: Allocator, file_path: []const u8, input: BzoInput) StoreError!void {
    const n = try narrow(input.code_words.len);
    const r = try narrow(input.relocs.len);
    const d = try narrow(input.rodata.len);
    const end = relocEnd(n, r);
    const b = try gpa.alloc(u8, end + d);
    defer gpa.free(b);
    @memcpy(b[64..codeEnd(n)], std.mem.sliceAsBytes(input.code_words));
    @memcpy(b[codeEnd(n)..end], std.mem.sliceAsBytes(input.relocs));
    @memcpy(b[end..], input.rodata);
    try finish(gpa, file_path, b, .bzo, .{ n, r, d, @backingInt(input.mode) }, input.compiler_abi);
}

pub fn openBzoMmapVerified(file_path: []const u8) StoreError!MappedBzo {
    const b = try mapFile(file_path);
    errdefer releaseMapping(b);
    const h = try verifyBzoBytes(b);
    return .{ .mapping = b, .file_len = b.len, .code_word_count = h.code_word_count, .reloc_count = h.reloc_count, .rodata_len = h.rodata_len, .mode = h.mode, .compiler_abi = h.compiler_abi, .payload_blake3 = h.payload_blake3 };
}

pub const ItemStore = struct {
    root_dir: []u8,
    cache: std.AutoHashMapUnmanaged(Hash, MappedBzo) = .empty,

    pub fn init(gpa: std.mem.Allocator, root_dir: []const u8) !ItemStore {
        try makeDir(root_dir);
        return .{ .root_dir = try gpa.dupe(u8, root_dir) };
    }

    pub fn deinit(self: *ItemStore, gpa: std.mem.Allocator) void {
        self.evictCache();
        self.cache.deinit(gpa);
        gpa.free(self.root_dir);
        self.* = undefined;
    }

    pub fn bzoPathAlloc(self: *const ItemStore, gpa: std.mem.Allocator, key: Hash) ![]u8 {
        const hex = std.fmt.bytesToHex(key, .lower);
        return std.fmt.allocPrint(gpa, "{s}/{s}/{s}.bzo", .{ self.root_dir, hex[0..2], &hex });
    }

    pub fn putBzo(self: *ItemStore, gpa: std.mem.Allocator, key: Hash, input: BzoInput) StoreError!void {
        const path = try self.bzoPathAlloc(gpa, key);
        defer gpa.free(path);
        try makeDir(path[0 .. self.root_dir.len + 3]);
        try writeBzoAtomic(gpa, path, input);
        if (self.cache.fetchRemove(key)) |old| {
            var stale = old.value;
            stale.deinit();
        }
    }

    /// Borrow until the next cache mutation. Inserting a cold key can move handles.
    pub fn getBzo(self: *ItemStore, gpa: std.mem.Allocator, key: Hash) StoreError!*const MappedBzo {
        if (self.cache.getPtr(key)) |hit| return hit;
        const path = try self.bzoPathAlloc(gpa, key);
        defer gpa.free(path);
        var mapped = try openBzoMmapVerified(path);
        errdefer mapped.deinit();
        const entry = try self.cache.getOrPut(gpa, key);
        entry.value_ptr.* = mapped;
        return entry.value_ptr;
    }

    pub fn evictCache(self: *ItemStore) void {
        var it = self.cache.valueIterator();
        while (it.next()) |mapped| mapped.deinit();
        self.cache.clearRetainingCapacity();
    }
};

fn checkedPath(path: []const u8) StoreError![std.posix.PATH_MAX - 1:0]u8 {
    if (std.mem.findScalar(u8, path, 0) != null) return error.InvalidKey;
    return std.posix.toPosixPath(path) catch error.IoError;
}

fn makeDir(path: []const u8) StoreError!void {
    if (std.mem.findScalar(u8, path, 0) != null) return error.InvalidKey;
    const io = std.Io.Threaded.global_single_threaded.io();
    std.Io.Dir.cwd().createDir(io, path, if (windows) .default_dir else .fromMode(0o755)) catch |err| {
        if (err != error.PathAlreadyExists) return error.IoError;
    };
}

pub fn releaseMapping(mapping: Mapping) void {
    if (windows) std.heap.page_allocator.free(mapping) else std.posix.munmap(mapping);
}

pub fn mapReadOnly(file: std.Io.File, io: std.Io, size: usize) StoreError!Mapping {
    if (!windows) return std.posix.mmap(null, size, .{ .READ = true }, .{ .TYPE = .PRIVATE }, file.handle, 0);
    const data = try std.heap.page_allocator.alignedAlloc(u8, .fromByteUnits(std.heap.page_size_min), size);
    errdefer std.heap.page_allocator.free(data);
    const n = file.readPositionalAll(io, data, 0) catch return error.IoError;
    if (n != size) return error.TruncatedObject;
    return data;
}

fn mapFile(path: []const u8) StoreError!Mapping {
    if (std.mem.findScalar(u8, path, 0) != null) return error.InvalidKey;
    const io = std.Io.Threaded.global_single_threaded.io();
    const file = std.Io.Dir.cwd().openFile(io, path, .{}) catch |err| {
        if (err == error.FileNotFound) return error.NotFound;
        return error.IoError;
    };
    defer file.close(io);
    const size = std.math.cast(usize, file.length(io) catch return error.IoError) orelse return error.CorruptBounds;
    if (size < 64) return error.TruncatedObject;
    return mapReadOnly(file, io, size);
}

extern "c" fn mkstemp(template: [*:0]u8) c_int;

fn publish(gpa: std.mem.Allocator, path: []const u8, bytes: []const u8) StoreError!void {
    if (windows) {
        if (std.mem.findScalar(u8, path, 0) != null) return error.InvalidKey;
        const io = std.Io.Threaded.global_single_threaded.io();
        var tmp = std.Io.Dir.cwd().createFileAtomic(io, path, .{ .replace = true }) catch return error.IoError;
        defer tmp.deinit(io);
        tmp.file.writeStreamingAll(io, bytes) catch return error.IoError;
        return tmp.replace(io) catch error.IoError;
    }
    const z = try checkedPath(path);
    const tmp = try std.fmt.allocPrintSentinel(gpa, "{s}.tmp.XXXXXX", .{path}, 0);
    defer gpa.free(tmp);
    const fd = mkstemp(tmp.ptr);
    if (fd < 0) return error.IoError;
    errdefer _ = std.c.unlink(tmp.ptr);
    {
        errdefer _ = std.c.close(fd);
        var remaining = bytes;
        while (remaining.len != 0) {
            const n = std.c.write(fd, remaining.ptr, @min(remaining.len, 1 << 30));
            if (n < 0 and std.posix.errno(n) == .INTR) continue;
            if (n <= 0) return error.IoError;
            remaining = remaining[@intCast(n)..];
        }
    }
    if (std.c.close(fd) != 0) return error.IoError;
    if (std.c.rename(tmp.ptr, &z) != 0) return error.IoError;
}

pub const ExportEntry = struct { item_name: []const u8, sig_hash: Hash, export_slice: []const u8 };
// Column starts in 32-bit words, including the header.

const Columns = struct {
    name_len: usize,
    sigs: usize,
    exports: usize,
    export_len: usize,
    slots: usize,
    names: usize,

    fn init(n: usize, s: usize) Columns {
        return .{ .name_len = 16 + n, .sigs = 16 + 2 * n, .exports = 16 + 10 * n, .export_len = 16 + 11 * n, .slots = 16 + 12 * n, .names = 64 + 48 * n + 4 * s };
    }

    fn sig(c: Columns, i: usize) usize {
        return c.sigs * 4 + 32 * i;
    }
};

fn home(name: []const u8, slots: usize) usize {
    return std.hash.Wyhash.hash(0, name) & (slots - 1);
}

pub const MappedZbp = struct {
    mapping: Mapping,
    file_len: usize,
    item_count: u32,
    hash_slot_count: u32,
    names_blob_len: u32,
    exports_blob_len: u32,
    pack_blake3: Hash,

    fn columns(self: *const MappedZbp) Columns {
        return Columns.init(self.item_count, self.hash_slot_count);
    }

    pub fn count(self: *const MappedZbp) usize {
        return self.item_count;
    }

    pub fn itemNameAt(self: *const MappedZbp, idx: usize) []const u8 {
        std.debug.assert(idx < self.count());
        const c = self.columns();
        const start = c.names + word(self.mapping, 16 + idx);
        return self.mapping[start..][0..word(self.mapping, c.name_len + idx)];
    }

    pub fn sigHashAt(self: *const MappedZbp, idx: usize) Hash {
        std.debug.assert(idx < self.count());
        return self.mapping[self.columns().sig(idx)..][0..32].*;
    }

    pub fn exportSliceAt(self: *const MappedZbp, idx: usize) []const u8 {
        std.debug.assert(idx < self.count());
        const c = self.columns();
        const start = c.names + self.names_blob_len + word(self.mapping, c.exports + idx);
        return self.mapping[start..][0..word(self.mapping, c.export_len + idx)];
    }

    fn index(self: *const MappedZbp, name: []const u8) ?usize {
        const s = self.hash_slot_count;
        if (s == 0) return null;
        const base = self.columns().slots;
        var p = home(name, s);
        for (0..s) |_| {
            const id = word(self.mapping, base + p);
            if (id == 0) return null;
            if (std.mem.eql(u8, name, self.itemNameAt(id - 1))) return id - 1;
            p = (p + 1) & (s - 1);
        }
        return null;
    }

    pub fn lookup(self: *const MappedZbp, item_name: []const u8) ?ExportEntry {
        const i = self.index(item_name) orelse return null;
        return .{ .item_name = self.itemNameAt(i), .sig_hash = self.sigHashAt(i), .export_slice = self.exportSliceAt(i) };
    }

    pub fn deinit(self: *MappedZbp) void {
        releaseMapping(self.mapping);
        self.* = undefined;
    }
};

pub fn openZbpMmapVerified(file_path: []const u8) StoreError!MappedZbp {
    const b = try mapFile(file_path);
    errdefer releaseMapping(b);
    if (try header(b, .zbp) != 0) return error.CorruptBounds;
    const n = word(b, 2);
    const s = word(b, 3);
    const names = word(b, 4);
    const exports = word(b, 5);
    if ((n == 0 and s != 0) or n > s / 2 or (s != 0 and s & (s - 1) != 0)) return error.CorruptHashTable;
    const c = Columns.init(n, s);
    const digest = try verify(b, .zbp, c.names + names + exports);
    const m = MappedZbp{ .mapping = b, .file_len = b.len, .item_count = n, .hash_slot_count = s, .names_blob_len = names, .exports_blob_len = exports, .pack_blake3 = digest };
    for (0..n) |i| {
        if (@as(usize, word(b, 16 + i)) + word(b, c.name_len + i) > names or @as(usize, word(b, c.exports + i)) + word(b, c.export_len + i) > exports) return error.CorruptBounds;
    }
    var occupied: usize = 0;
    for (0..s) |p| {
        const id = word(b, c.slots + p);
        if (id > n) return error.CorruptHashTable;
        if (id != 0) occupied += 1;
    }
    if (occupied != n) return error.CorruptHashTable;
    for (0..n) |i| if (m.index(m.itemNameAt(i)) != i) return error.CorruptHashTable;
    return m;
}

pub fn writeZbpAtomic(gpa: Allocator, file_path: []const u8, entries: []const ExportEntry) StoreError!void {
    const n = try narrow(entries.len);
    if (n > 1 << 30) return error.CorruptBounds;
    var s: u32 = if (n == 0) 0 else 2;
    while (s < 2 * n) s *= 2;
    var names: u32 = 0;
    var exports: u32 = 0;
    for (entries) |e| {
        names = try narrow(names + @as(usize, try narrow(e.item_name.len)));
        exports = try narrow(exports + @as(usize, try narrow(e.export_slice.len)));
    }
    const c = Columns.init(n, s);
    const b = try gpa.alloc(u8, c.names + names + exports);
    defer gpa.free(b);
    @memset(b[c.slots * 4 .. c.names], 0);
    var no: usize = 0;
    var eo: usize = 0;
    for (entries, 0..) |e, i| {
        put(b, 16 + i, @intCast(no));
        put(b, c.name_len + i, @intCast(e.item_name.len));
        b[c.sig(i)..][0..32].* = e.sig_hash;
        put(b, c.exports + i, @intCast(eo));
        put(b, c.export_len + i, @intCast(e.export_slice.len));
        var p = home(e.item_name, s);
        while (true) {
            const id = word(b, c.slots + p);
            if (id == 0) break;
            if (std.mem.eql(u8, entries[id - 1].item_name, e.item_name)) return error.InvalidKey;
            p = (p + 1) & (s - 1);
        }
        put(b, c.slots + p, @intCast(i + 1));
        @memcpy(b[c.names + no ..][0..e.item_name.len], e.item_name);
        @memcpy(b[c.names + names + eo ..][0..e.export_slice.len], e.export_slice);
        no += e.item_name.len;
        eo += e.export_slice.len;
    }
    try finish(gpa, file_path, b, .zbp, .{ n, s, names, exports }, 0);
}

test "mapped snapshots and single-bit corruption" {
    const t = std.testing;
    const g = t.allocator;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = ".zig-cache/tmp/" ++ tmp.sub_path;
    var store = try ItemStore.init(g, root);
    defer store.deinit(g);
    const zero: Hash = @splat(0);
    const key = computeBzoKey(zero, zero, .jit, 1);
    const input = BzoInput{ .code_words = &.{42}, .relocs = &.{.{ .offset = 0, .kind = 1, .addend = -1, .target_key = key }}, .rodata = "data" };
    try store.putBzo(g, key, input);
    const m = try store.getBzo(g, key);
    try t.expect(m == try store.getBzo(g, key));
    try t.expect(m.codeWords()[0] == 42 and m.relocs()[0].addend == -1);
    try t.expectEqualStrings("data", m.rodata());
    const copy = try g.dupe(u8, m.mapping);
    defer g.free(copy);
    for (copy) |*byte| {
        for (0..8) |bit| {
            const mask = @as(u8, 1) << @intCast(bit);
            byte.* ^= mask;
            if (verifyBzoBytes(copy)) |_| return error.AcceptedCorruption else |_| {}
            byte.* ^= mask;
        }
    }
    try store.putBzo(g, key, .{ .code_words = &.{}, .relocs = &.{}, .rodata = "new" });
    try t.expectEqualStrings("new", (try store.getBzo(g, key)).rodata());
    const path = root ++ "/pack.zbp";
    try writeZbpAtomic(g, path, &.{ .{ .item_name = "foo", .sig_hash = key, .export_slice = "bar" }, .{ .item_name = "baz", .sig_hash = zero, .export_slice = "" } });
    var pack = try openZbpMmapVerified(path);
    defer pack.deinit();
    try writeZbpAtomic(g, path, &.{});
    var empty = try openZbpMmapVerified(path);
    defer empty.deinit();
    try t.expect(empty.lookup("foo") == null and pack.lookup("missing") == null);
    try t.expectEqualStrings("bar", (pack.lookup("foo") orelse return error.Missing).export_slice);
}

test "pack structure is checked even with a matching digest" {
    const t = std.testing;

    const g = t.allocator;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();

    const path = ".zig-cache/tmp/" ++ tmp.sub_path ++ "/test.zbp";

    const entry = ExportEntry{ .item_name = "a", .sig_hash = @splat(1), .export_slice = "x" };
    try t.expectError(error.InvalidKey, writeZbpAtomic(g, path, &.{ entry, entry }));
    try writeZbpAtomic(g, path, &.{entry});
    var pack = try openZbpMmapVerified(path);
    defer pack.deinit();

    const b = try g.dupe(u8, pack.mapping);
    defer g.free(b);

    const c = pack.columns();
    for ([_]usize{ 6, 16, c.export_len, c.slots }, [_]StoreError{ error.CorruptBounds, error.CorruptBounds, error.CorruptBounds, error.CorruptHashTable }) |field, expected| {
        @memcpy(b, pack.mapping);
        put(b, field, 0xffffffff);
        b[32..64].* = Format.zbp.digest(b);
        try publish(g, path, b);
        try t.expectError(expected, openZbpMmapVerified(path));
    }
}
