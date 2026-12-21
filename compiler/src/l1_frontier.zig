const std = @import("std");
const ssa = @import("ir/ssa/mod.zig");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

/// Budget each worker for the smaller 64 KiB L1D on M5 Max.
pub const L1D_BYTES: usize = 64 * 1024;
pub const CACHE_LINE_BYTES: usize = 64;
pub const SLAB_ALIGN: usize = 16 * 1024;
pub const PREFETCH_DISTANCE: usize = 4;

pub const SlabStats = struct {
    slab_hits: u64 = 0,
    overflow_allocs: u64 = 0,
    functions_reset: u64 = 0,
    peak_slab_bytes: usize = 0,
    total_slab_bytes: u64 = 0,
    total_overflow_bytes: u64 = 0,

    pub fn merge(self: *SlabStats, other: SlabStats) void {
        self.slab_hits += other.slab_hits;
        self.overflow_allocs += other.overflow_allocs;
        self.functions_reset += other.functions_reset;
        self.peak_slab_bytes = @max(self.peak_slab_bytes, other.peak_slab_bytes);
        self.total_slab_bytes += other.total_slab_bytes;
        self.total_overflow_bytes += other.total_overflow_bytes;
    }
};

pub const L1ScratchSlab = struct {
    buf: []align(SLAB_ALIGN) u8,
    owns_buf: bool,
    offset: usize = 0,
    overflow: std.heap.ArenaAllocator,
    overflow_used: bool = false,
    stats: SlabStats = .{},

    pub fn init(backing: Allocator) !L1ScratchSlab {
        var slab = initBorrowed(try backing.alignedAlloc(u8, .fromByteUnits(SLAB_ALIGN), L1D_BYTES), backing);
        slab.owns_buf = true;
        return slab;
    }
    pub fn initBorrowed(buf: []align(SLAB_ALIGN) u8, overflow_backing: Allocator) L1ScratchSlab {
        return .{ .buf = buf, .owns_buf = false, .overflow = .init(overflow_backing) };
    }
    pub fn deinit(self: *L1ScratchSlab, backing: Allocator) void {
        self.overflow.deinit();
        if (self.owns_buf) backing.free(self.buf);
    }
    pub inline fn reset(self: *L1ScratchSlab) void {
        self.stats.peak_slab_bytes = @max(self.stats.peak_slab_bytes, self.offset);
        self.stats.functions_reset += 1;
        self.offset = 0;
        if (self.overflow_used) {
            _ = self.overflow.reset(.free_all);
            self.overflow_used = false;
        }
    }
    pub fn allocator(self: *L1ScratchSlab) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = Allocator.noRemap, .free = free } };
    }
    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        const self: *L1ScratchSlab = @ptrCast(@alignCast(ctx));
        const addr = @intFromPtr(self.buf.ptr);
        const start = std.mem.alignForward(usize, addr + self.offset, alignment.toByteUnits()) - addr;
        if (len <= self.buf.len -| start) {
            self.offset = start + len;
            self.stats.slab_hits += 1;
            self.stats.total_slab_bytes += len;
            self.stats.peak_slab_bytes = @max(self.stats.peak_slab_bytes, self.offset);
            return self.buf.ptr + start;
        }
        self.overflow_used = true;
        self.stats.overflow_allocs += 1;
        self.stats.total_overflow_bytes += len;
        return self.overflow.allocator().rawAlloc(len, alignment, ra);
    }
    fn resize(ctx: *anyopaque, memory: []u8, alignment: Alignment, len: usize, ra: usize) bool {
        const self: *L1ScratchSlab = @ptrCast(@alignCast(ctx));
        const start = @intFromPtr(memory.ptr) -% @intFromPtr(self.buf.ptr);
        if (start >= self.buf.len) return self.overflow.allocator().rawResize(memory, alignment, len, ra);
        if (start + memory.len != self.offset) return len <= memory.len;
        if (len > self.buf.len - start) return false;
        self.offset = start + len;
        self.stats.peak_slab_bytes = @max(self.stats.peak_slab_bytes, self.offset);
        return true;
    }
    fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        const self: *L1ScratchSlab = @ptrCast(@alignCast(ctx));
        const start = @intFromPtr(memory.ptr) -% @intFromPtr(self.buf.ptr);
        if (start >= self.buf.len) return self.overflow.allocator().rawFree(memory, alignment, ra);
        if (start + memory.len == self.offset) self.offset = start;
    }
};

pub const L1SlabPool = struct {
    const WorkerSlab = struct { slab: L1ScratchSlab align(128) };
    backing: Allocator,
    buf: []align(SLAB_ALIGN) u8,
    workers: []WorkerSlab,

    pub fn init(backing: Allocator, overflow_backing: Allocator, num_workers: usize) !L1SlabPool {
        const bytes = std.math.mul(usize, num_workers, L1D_BYTES) catch return error.OutOfMemory;
        const buf = try backing.alignedAlloc(u8, .fromByteUnits(SLAB_ALIGN), bytes);
        errdefer backing.free(buf);
        const workers = try backing.alloc(WorkerSlab, num_workers);
        for (workers, 0..) |*w, i| w.slab = .initBorrowed(@alignCast(buf[i * L1D_BYTES ..][0..L1D_BYTES]), overflow_backing);
        return .{ .backing = backing, .buf = buf, .workers = workers };
    }
    pub fn deinit(self: *L1SlabPool) void {
        for (self.workers) |*w| w.slab.deinit(self.backing);
        self.backing.free(self.workers);
        self.backing.free(self.buf);
    }
    pub inline fn slabFor(self: *L1SlabPool, worker_id: usize) *L1ScratchSlab {
        return &self.workers[worker_id].slab;
    }
    pub fn collectStats(self: *const L1SlabPool) SlabStats {
        var stats: SlabStats = .{};
        for (self.workers) |*w| stats.merge(w.slab.stats);
        return stats;
    }
};

pub const DenseBitset = struct {
    words: []u64,
    bit_len: usize,
    pub fn init(allocator: Allocator, bit_len: usize) !DenseBitset {
        const bits: DenseBitset = .{ .words = try allocator.alloc(u64, bit_len / 64 + @as(usize, @intFromBool(bit_len % 64 != 0))), .bit_len = bit_len };
        bits.clearAll();
        return bits;
    }
    pub inline fn deinit(self: *DenseBitset, allocator: Allocator) void {
        allocator.free(self.words);
    }
    inline fn mask(self: DenseBitset, idx: usize) u64 {
        std.debug.assert(idx < self.bit_len);
        return @as(u64, 1) << @truncate(idx);
    }
    pub inline fn get(self: DenseBitset, idx: usize) bool {
        return self.words[idx / 64] & self.mask(idx) != 0;
    }
    pub inline fn set(self: DenseBitset, idx: usize) void {
        self.words[idx / 64] |= self.mask(idx);
    }
    pub inline fn clear(self: DenseBitset, idx: usize) void {
        self.words[idx / 64] &= ~self.mask(idx);
    }
    pub inline fn testAndSet(self: DenseBitset, idx: usize) bool {
        const old = self.get(idx);
        self.set(idx);
        return old;
    }
    pub inline fn clearAll(self: DenseBitset) void {
        @memset(self.words, 0);
    }
    pub inline fn popCount(self: DenseBitset) usize {
        var n: usize = 0;
        for (self.words) |word| n += @popCount(word);
        return n;
    }
    pub inline fn copyFrom(self: DenseBitset, src: DenseBitset) void {
        std.debug.assert(self.bit_len == src.bit_len);
        @memcpy(self.words, src.words);
    }
};

pub const FrontierPrefetch = struct {
    pub inline fn prefetchL1Stream(ptr: anytype) void {
        @prefetch(ptr, .{ .rw = .read, .locality = 0, .cache = .data });
    }
    pub inline fn prefetchFunction(func: *const ssa.Function) void {
        prefetchRead(func);
        if (func.insts.len > 0) {
            const cols = func.insts.slice();
            inline for (.{ .op, .lhs, .rhs, .aux }) |field| prefetchRead(cols.items(field).ptr);
        }
        if (func.blocks.items.len > 0) prefetchRead(func.blocks.items.ptr);
    }
    pub inline fn prefetchFunctionAhead(functions: []const ssa.Function, order: []const usize, cur_idx: usize) void {
        if (order.len -| cur_idx > PREFETCH_DISTANCE) prefetchFunction(&functions[order[cur_idx + PREFETCH_DISTANCE]]);
    }
    pub inline fn prefetchBfsAhead(functions: []const ssa.Function, queue: []const ssa.FnId, head: usize, len: usize) void {
        if (len -| head > PREFETCH_DISTANCE) prefetchFunction(&functions[queue[head + PREFETCH_DISTANCE]]);
    }
};

pub const HashSlot = struct { key: u64 = 0, val: u64 = 0 };
pub inline fn mixHash64(k: u64) u64 {
    const a = (k ^ (k >> 30)) *% 0xbf58476d1ce4e5b9;
    const b = (a ^ (a >> 27)) *% 0x94d049bb133111eb;
    return b ^ (b >> 31);
}
fn probe(slots: []const HashSlot, mask: usize, key: u64, start: usize) ?u64 {
    var i = start;
    while (true) {
        const slot = slots[i];
        if (slot.key == 0) return null;
        if (slot.key == key) return slot.val;
        i = (i + 1) & mask;
        if (i == start) return null;
    }
}
pub inline fn serialHashProbe(slots: []const HashSlot, mask: usize, key: u64) ?u64 {
    return probe(slots, mask, key, @intCast(mixHash64(key) & mask));
}

pub const BatchLookup8 = struct {
    keys: [8]u64,
    idxs: [8]usize,
    pub inline fn prepare(slots: []const HashSlot, mask: usize, keys: [8]u64) BatchLookup8 {
        var idxs: [8]usize = undefined;
        inline for (keys, 0..) |key, i| idxs[i] = @intCast(mixHash64(key) & mask);
        inline for (idxs) |idx| prefetchRead(&slots[idx]);
        return .{ .keys = keys, .idxs = idxs };
    }
    pub inline fn lookup(self: BatchLookup8, slots: []const HashSlot, mask: usize) [8]?u64 {
        var out: [8]?u64 = undefined;
        inline for (0..8) |i| out[i] = probe(slots, mask, self.keys[i], self.idxs[i]);
        return out;
    }
};
pub fn batchHashProbe8(slots: []const HashSlot, mask: usize, keys: [8]u64) [8]?u64 {
    return BatchLookup8.prepare(slots, mask, keys).lookup(slots, mask);
}
pub fn batchHashProbeSlice(slots: []const HashSlot, mask: usize, keys: []const u64, out: []?u64) void {
    std.debug.assert(out.len == keys.len);
    var i: usize = 0;
    if (keys.len >= 8) {
        var current = BatchLookup8.prepare(slots, mask, keys[0..8].*);
        while (keys.len - i >= 16) : (i += 8) {
            const next = BatchLookup8.prepare(slots, mask, keys[i + 8 ..][0..8].*);
            out[i..][0..8].* = current.lookup(slots, mask);
            current = next;
        }
        out[i..][0..8].* = current.lookup(slots, mask);
        i += 8;
    }
    for (keys[i..], out[i..]) |key, *result| result.* = serialHashProbe(slots, mask, key);
}

const testing = std.testing;
test "slab reset, top resizing, lazy overflow and independent workers" {
    const a = testing.allocator;
    var slab = try L1ScratchSlab.init(a);
    defer slab.deinit(a);
    const scratch = slab.allocator();
    const first = try scratch.alloc(u8, 64);
    const second = try scratch.alloc(u8, 32);
    try testing.expect(!scratch.resize(first, 80));
    try testing.expect(scratch.resize(second, 64));
    scratch.free(second.ptr[0..64]);
    try testing.expectEqual(64, slab.offset);
    slab.reset();
    try testing.expect(!slab.overflow_used and slab.offset == 0);
    try testing.expect((try scratch.alloc(u8, 64)).ptr == first.ptr);
    _ = try scratch.alloc(u8, L1D_BYTES + 1);
    try testing.expect(slab.overflow_used);
    slab.reset();
    try testing.expect(!slab.overflow_used and slab.stats.overflow_allocs == 1);
    var pool = try L1SlabPool.init(a, a, 2);
    defer pool.deinit();
    for (0..2) |i| {
        const w = pool.slabFor(i);
        try testing.expectEqual(0, @intFromPtr(w) % 128);
        _ = try w.allocator().alloc(u8, L1D_BYTES);
        w.reset();
    }
    try testing.expectEqual(2, pool.collectStats().slab_hits);
}
test "dense bitset spans eight cache lines" {
    const a = testing.allocator;
    var bits = try DenseBitset.init(a, 4096);
    defer bits.deinit(a);
    var copy = try DenseBitset.init(a, 4096);
    defer copy.deinit(a);
    try testing.expectEqual(8 * CACHE_LINE_BYTES, bits.words.len * 8);
    for (0..4096) |i| {
        try testing.expect(!bits.testAndSet(i));
        try testing.expect(bits.testAndSet(i));
    }
    copy.copyFrom(bits);
    bits.clearAll();
    copy.clear(63);
    try testing.expect(!copy.get(63) and copy.get(64));
    try testing.expectEqual(4095, copy.popCount());
    try testing.expectEqual(0, bits.popCount());
}

test "collision at last hash slot wraps to zero" {
    var slots: [8]HashSlot = @splat(.{});
    var k: u64 = 1;
    while (mixHash64(k) & 7 != 7) k += 1;
    var j = k + 1;
    while (mixHash64(j) & 7 != 7) j += 1;
    slots[7] = .{ .key = k, .val = 11 };
    slots[0] = .{ .key = j, .val = 12 };
    const keys = [8]u64{ k, j, 0, j + 1, j, k, 0, j + 2 };
    const got = batchHashProbe8(&slots, 7, keys);
    try testing.expectEqual(@as(?u64, 12), got[1]);
    for (keys, got) |key, result| try testing.expectEqual(serialHashProbe(&slots, 7, key), result);
}

test "serial and pipelined hash probe throughput and parity" {
    const fast = @import("builtin").mode == .fast;
    const bytes = if (fast) 32 * 1024 * 1024 else 256 * 1024;
    const count = if (fast) 524291 else 2051;
    const a = testing.allocator;
    const slots = try a.alloc(HashSlot, bytes / @sizeOf(HashSlot));
    defer a.free(slots);
    @memset(slots, .{});
    const mask = slots.len - 1;
    for (1..slots.len / 2) |key| {
        var idx: usize = @intCast(mixHash64(key) & mask);
        while (slots[idx].key != 0) idx = (idx + 1) & mask;
        slots[idx] = .{ .key = key, .val = key * 2 };
    }
    const keys = try a.alloc(u64, count);
    defer a.free(keys);
    for (keys, 0..) |*key, i| key.* = mixHash64(i) & mask;
    const serial = try a.alloc(?u64, count);
    defer a.free(serial);
    const batch = try a.alloc(?u64, count);
    defer a.free(batch);
    const Time = std.Io.Clock.Timestamp;
    const begin = Time.now(testing.io, .boot);
    for (keys, serial) |key, *v| v.* = serialHashProbe(slots, mask, key);
    const middle = Time.now(testing.io, .boot);
    batchHashProbeSlice(slots, mask, keys, batch);
    const end = Time.now(testing.io, .boot);
    try testing.expectEqualSlices(?u64, serial, batch);
    if (fast) {
        const s: f64 = @floatFromInt(begin.durationTo(middle).raw.nanoseconds);
        const b: f64 = @floatFromInt(middle.durationTo(end).raw.nanoseconds);
        std.debug.print("serial {d:.2} ns/op, batch-8 {d:.2} ns/op, speedup {d:.2}x\n", .{ s / count, b / count, s / b });
    }
}

pub const APPLE_CACHE_LINE_BYTES = 128;
pub inline fn prefetchRead(ptr: anytype) void {
    @prefetch(ptr, .{ .rw = .read, .locality = 3, .cache = .data });
}

/// Retain indices across table growth. Push nulls to drain.
pub fn Batch8Prefetch(comptime T: type) type {
    return struct {
        slots: [8]?T = @splat(null),
        head: u3 = 0,

        pub inline fn push(self: *@This(), value: ?T) ?T {
            const ready = self.slots[self.head];
            self.slots[self.head] = value;
            self.head +%= 1;
            return ready;
        }
    };
}

test "Batch8Prefetch delays eight indices and drains partial tails" {
    for (0..26) |len| {
        var ring: Batch8Prefetch(usize) = .{};
        for (0..len + 8) |i| {
            const ready = ring.push(if (i < len) i else null);
            try std.testing.expectEqual(if (i < 8) null else @as(?usize, i - 8), ready);
        }
    }
}
