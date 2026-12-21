const std = @import("std");
const os_fast = @import("os_fast.zig");
const item_store = @import("item_store.zig");
const Allocator = std.mem.Allocator;
pub const StoreError = item_store.StoreError;
pub const ValId = item_store.Hash;
pub const SymbolHash = item_store.Hash;
pub const ZERO_VAL_ID: ValId = @splat(0);
pub const NO_PREV_RECORD: u64 = std.math.maxInt(u64);
pub const Status = enum(u8) { green = 1, broken = 2, rolled_back = 3 };

fn digest(domain: []const u8, b: []const u8) ValId {
    var h = std.crypto.hash.Blake3.init(.{});
    h.update(domain);
    h.update(b);
    var out: ValId = undefined;
    h.final(&out);
    return out;
}
pub fn hashSymbol(name: []const u8) SymbolHash {
    return digest("blaze.sym.v1:", name);
}

pub const HistoryRecord = extern struct {
    symbol_hash: SymbolHash,
    val_id: ValId,
    prev_val_id: ValId,
    timestamp_ns: u64,
    seq: u64,
    prev_record_idx: u64,
    status: u8,
    _pad: [7]u8 = @splat(0),
    record_blake3: ValId,

    fn checksum(r: *const HistoryRecord) ValId {
        return digest("blaze.bzh.rec.v1:", std.mem.asBytes(r)[0..128]);
    }
};
const Header = extern struct {
    magic: [4]u8 = "BZH1".*,
    version: u32 = 1,
    record_count: u64 = 0,
    reserved: [48]u8 = @splat(0),
};
comptime {
    if (@sizeOf(Header) != 64 or @alignOf(Header) != 8 or @sizeOf(HistoryRecord) != 160 or @alignOf(HistoryRecord) != 8 or @offsetOf(HistoryRecord, "record_blake3") != 128 or @import("builtin").cpu.arch.endian() != .little) @compileError("invalid BZH1 layout");
}

pub const SymbolHead = struct {
    head_idx: u64 = NO_PREV_RECORD,
    last_green_idx: ?u64 = null,
    current_val_id: ValId = ZERO_VAL_ID,
};
const Mapping = []align(std.heap.page_size_min) u8;
fn map(fd: c_int, size: usize, grow: bool) StoreError!Mapping {
    if (grow and std.c.ftruncate(fd, std.math.cast(i64, size) orelse return error.CorruptBounds) != 0) return error.IoError;
    return os_fast.mmap(null, size, .{ .READ = true, .WRITE = true }, .{ .TYPE = .SHARED }, fd, 0);
}

/// Serialize callers. The exclusive file lock protects the writer's index.
pub const SymbolHistoryStore = struct {
    fd: c_int,
    mapping: Mapping,
    heads: std.AutoHashMapUnmanaged(SymbolHash, SymbolHead) = .empty,
    // Next green rollback destination from each record, rebuilt during replay.
    targets: std.ArrayList(u64) = .empty,

    fn header(self: *const SymbolHistoryStore) *Header {
        return @ptrCast(self.mapping.ptr);
    }
    fn capacity(self: *const SymbolHistoryStore) usize {
        return (self.mapping.len - 64) / 160;
    }
    fn record(self: *const SymbolHistoryStore, i: u64) *HistoryRecord {
        return @ptrCast(@alignCast(self.mapping[64 + i * 160 ..].ptr));
    }

    pub fn open(gpa: Allocator, root_dir: []const u8) !SymbolHistoryStore {
        if (std.mem.findScalar(u8, root_dir, 0) != null) return error.InvalidKey;
        const path = try std.fmt.allocPrintSentinel(gpa, "{s}/symbol_history.bzh", .{root_dir}, 0);
        defer gpa.free(path);
        var flags = std.c.O{ .ACCMODE = .RDWR, .CREAT = true, .EXCL = true, .NONBLOCK = true, .CLOEXEC = true, .NOFOLLOW = true };
        if (@hasField(std.c.O, "EXLOCK")) flags.EXLOCK = true;
        var fd = std.c.open(path.ptr, flags, @as(c_uint, 0o600));
        const fresh = fd >= 0;
        if (!fresh) {
            if (std.posix.errno(fd) != .EXIST) return error.IoError;
            flags.CREAT = false;
            flags.EXCL = false;
            fd = std.c.open(path.ptr, flags);
            if (fd < 0) return error.IoError;
        }
        errdefer _ = std.c.close(fd);
        if (!@hasField(std.c.O, "EXLOCK") and std.c.flock(fd, std.c.LOCK.EX | std.c.LOCK.NB) != 0) return error.IoError;
        const file: std.Io.File = .{ .handle = fd, .flags = .{ .nonblocking = true } };
        const size = file.length(std.Io.Threaded.global_single_threaded.io()) catch return error.IoError;
        // Another writer can initialize the file between open and flock.
        const init_fresh = size == 0;
        if (!init_fresh and size < 64) return error.CorruptBounds;
        const m = try map(fd, if (init_fresh) 65536 else @intCast(size), init_fresh);
        errdefer os_fast.munmap(m);
        var self = SymbolHistoryStore{ .fd = fd, .mapping = m };
        errdefer self.heads.deinit(gpa);
        errdefer self.targets.deinit(gpa);
        const h = self.header();
        if (init_fresh) h.* = .{};
        if (!std.mem.eql(u8, &h.magic, "BZH1")) return error.InvalidMagic;
        if (h.version != 1) return error.UnsupportedVersion;
        const n = @atomicLoad(u64, &h.record_count, .acquire);
        if (n > self.capacity() or !std.mem.allEqual(u8, &h.reserved, 0)) return error.CorruptBounds;
        try self.targets.ensureTotalCapacity(gpa, self.capacity());
        for (0..n) |i| {
            const r = self.record(i);
            if (!std.mem.eql(u8, &r.record_blake3, &r.checksum())) return error.CorruptDigest;
            const status = std.enums.fromInt(Status, r.status) orelse return error.CorruptBounds;
            const entry = try self.heads.getOrPut(gpa, r.symbol_hash);
            if (!entry.found_existing) entry.value_ptr.* = .{};
            const head = entry.value_ptr;
            if (r.seq != i + 1 or r.prev_record_idx != head.head_idx or !std.mem.eql(u8, &r.prev_val_id, &head.current_val_id) or !std.mem.allEqual(u8, &r._pad, 0)) return error.CorruptBounds;
            const tr = try self.next(head, status, r.val_id);
            self.advance(head, r, tr);
        }
        return self;
    }

    pub fn deinit(self: *SymbolHistoryStore, gpa: Allocator) void {
        self.targets.deinit(gpa);
        self.heads.deinit(gpa);
        os_fast.munmap(self.mapping);
        _ = std.c.close(self.fd);
        self.* = undefined;
    }

    pub fn sync(self: *SymbolHistoryStore) StoreError!void {
        const ms_sync = if (@import("builtin").os.tag == .linux) 0x04 else 0x10;
        if (os_fast.msync(self.mapping.ptr, self.mapping.len, ms_sync) != 0) return error.IoError;
    }

    const Transition = struct { target: u64, last_green: ?u64 };

    fn next(self: *const SymbolHistoryStore, head: *const SymbolHead, status: Status, val: ValId) StoreError!Transition {
        if (status != .rolled_back) {
            return .{
                .target = head.last_green_idx orelse NO_PREV_RECORD,
                .last_green = if (status == .green) self.targets.items.len else head.last_green_idx,
            };
        }
        if (head.head_idx == NO_PREV_RECORD) return error.CorruptBounds;
        const dest = self.targets.items[head.head_idx];
        if (dest == NO_PREV_RECORD or !std.mem.eql(u8, &self.record(dest).val_id, &val)) return error.CorruptBounds;
        return .{ .target = self.targets.items[dest], .last_green = dest };
    }

    fn advance(self: *SymbolHistoryStore, head: *SymbolHead, r: *const HistoryRecord, tr: Transition) void {
        head.head_idx = self.targets.items.len;
        head.last_green_idx = tr.last_green;
        head.current_val_id = r.val_id;
        self.targets.appendAssumeCapacity(tr.target);
    }

    fn reserve(self: *SymbolHistoryStore, gpa: Allocator) !void {
        if (self.targets.items.len < self.capacity()) return;
        const size = self.mapping.len * 2;
        try self.targets.ensureTotalCapacity(gpa, (size - 64) / 160);
        const grown = try map(self.fd, size, true);
        os_fast.munmap(self.mapping);
        self.mapping = grown;
    }

    fn append(self: *SymbolHistoryStore, head: *SymbolHead, symbol: SymbolHash, val: ValId, status: Status, time: u64, tr: Transition) HistoryRecord {
        const i = self.targets.items.len;
        const r = self.record(i);
        r.* = .{
            .symbol_hash = symbol,
            .val_id = val,
            .prev_val_id = head.current_val_id,
            .timestamp_ns = time,
            .seq = i + 1,
            .prev_record_idx = head.head_idx,
            .status = @backingInt(status),
            .record_blake3 = undefined,
        };
        r.record_blake3 = r.checksum();
        self.advance(head, r, tr);
        @atomicStore(u64, &self.header().record_count, i + 1, .release);
        return r.*;
    }

    const Artifact = struct { store: *item_store.ItemStore, input: item_store.BzoInput };
    fn commit(self: *SymbolHistoryStore, gpa: Allocator, s: SymbolHash, v: ValId, status: Status, time: u64, artifact: ?Artifact) !HistoryRecord {
        try self.reserve(gpa);
        const entry = try self.heads.getOrPut(gpa, s);
        if (!entry.found_existing) entry.value_ptr.* = .{};
        errdefer if (!entry.found_existing) self.heads.removeByPtr(entry.key_ptr);
        const tr = try self.next(entry.value_ptr, status, v);
        if (artifact) |a| try a.store.putBzo(gpa, v, a.input);
        return self.append(entry.value_ptr, s, v, status, time, tr);
    }

    pub fn commitSymbol(self: *SymbolHistoryStore, gpa: Allocator, symbol_hash: SymbolHash, val_id: ValId, status: Status, timestamp_ns: u64) !HistoryRecord {
        return self.commit(gpa, symbol_hash, val_id, status, timestamp_ns, null);
    }

    pub fn commitSymbolBzo(self: *SymbolHistoryStore, store: *item_store.ItemStore, gpa: Allocator, symbol_hash: SymbolHash, val_id: ValId, input: item_store.BzoInput, status: Status, timestamp_ns: u64) !HistoryRecord {
        return self.commit(gpa, symbol_hash, val_id, status, timestamp_ns, .{ .store = store, .input = input });
    }

    pub fn rollbackSymbol(self: *SymbolHistoryStore, gpa: Allocator, symbol_hash: SymbolHash, timestamp_ns: u64) !HistoryRecord {
        const head = self.heads.getPtr(symbol_hash) orelse return error.NoRollbackTarget;
        const dest = self.targets.items[head.head_idx];
        if (dest == NO_PREV_RECORD) {
            if (self.record(head.head_idx).status == @backingInt(Status.broken)) return error.NoGreenVersion;
            return error.NoRollbackTarget;
        }
        try self.reserve(gpa);
        return self.append(head, symbol_hash, self.record(dest).val_id, .rolled_back, timestamp_ns, .{ .target = self.targets.items[dest], .last_green = dest });
    }

    pub fn currentValId(self: *const SymbolHistoryStore, symbol_hash: SymbolHash) ?ValId {
        return (self.heads.get(symbol_hash) orelse return null).current_val_id;
    }
    pub fn resolveBzo(self: *const SymbolHistoryStore, store: *item_store.ItemStore, gpa: Allocator, symbol_hash: SymbolHash) !*const item_store.MappedBzo {
        return store.getBzo(gpa, self.currentValId(symbol_hash) orelse return error.NotFound);
    }
    pub fn symbolHistory(self: *const SymbolHistoryStore, gpa: Allocator, symbol_hash: SymbolHash) ![]HistoryRecord {
        var result: std.ArrayList(HistoryRecord) = .empty;
        errdefer result.deinit(gpa);
        if (self.heads.get(symbol_hash)) |head| {
            var idx = head.head_idx;
            while (idx != NO_PREV_RECORD) {
                const r = self.record(idx);
                try result.append(gpa, r.*);
                idx = r.prev_record_idx;
            }
        }
        return result.toOwnedSlice(gpa);
    }
};
