//! Single-writer append log. Views borrow the mapping until put or deinit.
//! Checksums detect damage. The owner must trust the file's producer.
const supported = @import("builtin").os.tag == .macos;
const std = @import("std");
const opt = @import("egraph_superopt.zig");
const Allocator = std.mem.Allocator;
const ValId = opt.ValId;
const Blake3 = std.crypto.hash.Blake3;
const Mapping = []align(std.heap.page_size_min) u8;
const header = "BVSO0001\x01\x00\x00\x00\x00\x00\x00\x00";
pub const header_len = header.len;
pub const record_prefix_len = 120;
const overhead = record_prefix_len + 32;
const clock_gettime_nsec_np = @import("../store/os_fast.zig").clock_gettime_nsec_np;

pub const EntryView = struct {
    pre_ir_hash: ValId,
    post_ir_hash: ValId,
    witness_digest: ValId,
    pre_cycles: u32,
    post_cycles: u32,
    cycle_savings: u32,
    verified_flag: bool,
    arm64_bytes: []const u8,

    fn decode(data: []const u8) EntryView {
        return .{
            .pre_ir_hash = data[8..40].*,
            .post_ir_hash = data[40..72].*,
            .witness_digest = data[72..104].*,
            .pre_cycles = std.mem.readInt(u32, data[104..108], .little),
            .post_cycles = std.mem.readInt(u32, data[108..112], .little),
            .cycle_savings = std.mem.readInt(u32, data[112..116], .little),
            .verified_flag = data[116] == 1,
            .arm64_bytes = data[record_prefix_len..][0..std.mem.readInt(u32, data[4..8], .little)],
        };
    }
};

fn verify(data: []const u8) !EntryView {
    if (data.len < overhead or !std.mem.eql(u8, data[0..4], "VSO1")) return error.CorruptCacheRecord;
    const len: usize = std.mem.readInt(u32, data[4..8], .little);
    if (len == 0 or len % 4 != 0 or len > data.len - overhead or data[116] > 1 or
        !std.mem.eql(u8, data[117..120], "\x00\x00\x00")) return error.CorruptCacheRecord;
    const end = record_prefix_len + len;
    var digest: ValId = undefined;
    Blake3.hash(data[0..end], &digest, .{});
    if (!std.mem.eql(u8, &digest, data[end..][0..32])) return error.CorruptCacheRecord;
    return EntryView.decode(data);
}

fn writeAll(fd: c_int, bytes: []const u8) !void {
    var remaining = bytes;
    while (remaining.len > 0) {
        const n = std.c.write(fd, remaining.ptr, @min(1 << 30, remaining.len));
        if (n <= 0) return error.CacheWriteFailed;
        remaining = remaining[@intCast(n)..];
    }
    if (std.c.fsync(fd) != 0) return error.CacheSyncFailed;
}

fn map(fd: c_int, len: usize) !Mapping {
    return @import("../store/os_fast.zig").mmap(null, len, .{ .READ = true }, .{ .TYPE = .SHARED }, fd, 0);
}

pub const Cache = struct {
    allocator: Allocator,
    fd: c_int,
    mapping: Mapping,
    index: std.AutoHashMapUnmanaged(ValId, u32) = .{},
    state: enum { ready, needs_reopen } = .ready,

    pub fn open(allocator: Allocator, path: [*:0]const u8) !Cache {
        if (!supported) return error.UnsupportedPlatform;
        const fd = std.c.open(path, .{ .ACCMODE = .RDWR, .NOFOLLOW = true, .CLOEXEC = true, .CREAT = true, .APPEND = true, .EXLOCK = true, .NONBLOCK = true }, @as(c_uint, 0o600));
        if (fd < 0) return error.CacheOpenFailed;
        errdefer _ = std.c.close(fd);
        var stat: std.c.Stat = undefined;
        if (std.c.fstat(fd, &stat) != 0) return error.CacheStatFailed;
        if (stat.size > std.math.maxInt(u32)) return error.CacheTooLarge;
        if (stat.size == 0) try writeAll(fd, header) else if (stat.size < header_len) return error.CorruptCacheHeader;
        const mapping = try map(fd, if (stat.size == 0) header_len else @intCast(stat.size));
        errdefer @import("../store/os_fast.zig").munmap(mapping);
        if (!std.mem.eql(u8, mapping[0..header_len], header)) return error.CorruptCacheHeader;
        var cache = Cache{ .allocator = allocator, .fd = fd, .mapping = mapping };
        errdefer cache.index.deinit(allocator);
        var offset: usize = header_len;
        while (offset < mapping.len) {
            const entry = try verify(mapping[offset..]);
            try cache.index.put(allocator, entry.pre_ir_hash, @intCast(offset));
            offset += overhead + entry.arm64_bytes.len;
        }
        return cache;
    }

    pub fn deinit(self: *Cache) void {
        if (!supported) return;
        self.index.deinit(self.allocator);
        @import("../store/os_fast.zig").munmap(self.mapping);
        _ = std.c.close(self.fd);
        self.* = undefined;
    }

    pub fn lookup(self: *const Cache, id: ValId) ?EntryView {
        const offset = self.index.get(id) orelse return null;
        return EntryView.decode(self.mapping[offset..]);
    }

    pub fn lookupVerified(self: *const Cache, id: ValId) !?EntryView {
        const offset = self.index.get(id) orelse return null;
        const entry = try verify(self.mapping[offset..]);
        if (!std.mem.eql(u8, &entry.pre_ir_hash, &id)) return error.CorruptCacheRecord;
        return entry;
    }

    pub fn put(self: *Cache, entry: EntryView) !EntryView {
        if (!supported) return error.UnsupportedPlatform;
        if (self.state != .ready) return error.CacheNeedsReopen;
        const offset = self.mapping.len;
        const len = entry.arm64_bytes.len;
        if (len == 0 or len % 4 != 0) return error.InvalidCodeLength;
        if (len > std.math.maxInt(u32) - offset or offset + len + overhead > std.math.maxInt(u32)) return error.CacheTooLarge;
        try self.index.ensureUnusedCapacity(self.allocator, 1);
        const data = try self.allocator.alloc(u8, len + overhead);
        defer self.allocator.free(data);
        @memcpy(data[0..4], "VSO1");
        std.mem.writeInt(u32, data[4..8], @intCast(len), .little);
        data[8..40].* = entry.pre_ir_hash;
        data[40..72].* = entry.post_ir_hash;
        data[72..104].* = entry.witness_digest;
        std.mem.writeInt(u32, data[104..108], entry.pre_cycles, .little);
        std.mem.writeInt(u32, data[108..112], entry.post_cycles, .little);
        std.mem.writeInt(u32, data[112..116], entry.cycle_savings, .little);
        std.mem.writeInt(u32, data[116..120], @intFromBool(entry.verified_flag), .little);
        const end = record_prefix_len + len;
        @memcpy(data[record_prefix_len..end], entry.arm64_bytes);
        Blake3.hash(data[0..end], data[end..][0..32], .{});
        self.state = .needs_reopen;
        try writeAll(self.fd, data);
        const next = try map(self.fd, offset + data.len);
        errdefer @import("../store/os_fast.zig").munmap(next);
        const stored = try verify(next[offset..]);
        @import("../store/os_fast.zig").munmap(self.mapping);
        self.mapping = next;
        self.index.putAssumeCapacity(stored.pre_ir_hash, @intCast(offset));
        self.state = .ready;
        return stored;
    }
};

pub const Cached = struct {
    entry: EntryView,
    cache_hit: bool,
    elapsed_ns: u64,
    owned: ?opt.SuperoptResult = null,

    pub fn deinit(self: *Cached) void {
        if (self.owned) |*result| result.deinit();
        self.* = undefined;
    }
};

pub fn superoptCached(cache: *Cache, allocator: Allocator, dag: *const opt.ExprDag, budget: opt.Budget) !Cached {
    if (!supported) return error.UnsupportedPlatform;
    const start = clock_gettime_nsec_np(.UPTIME_RAW);
    const id = dag.valId();
    if (cache.lookup(id)) |entry| {
        if (entry.verified_flag) return .{ .entry = entry, .cache_hit = true, .elapsed_ns = clock_gettime_nsec_np(.UPTIME_RAW) - start };
    }
    var result = try opt.superoptimize(allocator, dag, budget);
    errdefer result.deinit();
    const jit = try opt.JitFn.load(result.arm64_bytes);
    defer jit.deinit();
    var random = std.Random.DefaultPrng.init(0x4f4f4434);
    for (0..256) |_| {
        var args: [4]u64 = undefined;
        random.random().bytes(std.mem.asBytes(&args));
        if (jit.call(args[0], args[1], args[2], args[3]) != opt.evalReference(dag, args)) return error.JitMismatch;
    }
    const entry = EntryView{
        .pre_ir_hash = id,
        .post_ir_hash = result.post_ir_hash,
        .witness_digest = result.witness_digest,
        .pre_cycles = result.pre_cycles,
        .post_cycles = result.post_cycles,
        .cycle_savings = result.cycle_savings,
        .verified_flag = true,
        .arm64_bytes = result.arm64_bytes,
    };
    _ = try cache.put(entry);
    return .{ .entry = entry, .cache_hit = false, .elapsed_ns = clock_gettime_nsec_np(.UPTIME_RAW) - start, .owned = result };
}
