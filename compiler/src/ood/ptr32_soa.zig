//! Base-relative handles are valid only for their originating live slab.
//! Raw access requires a trusted handle. Arena checks cover byte ranges and
//! alignment, not allocation identity or type. Reset invalidates all handles.
const std = @import("std");
const Allocator = std.mem.Allocator;

pub fn Ptr32(comptime T: type) type {
    return extern struct {
        const Self = @This();
        offset: u32,
        pub const null_ptr: Self = .{ .offset = 0 };

        pub fn isNull(self: Self) bool {
            return self.offset == 0;
        }

        pub fn deref(self: Self, base: [*]const u8) *const T {
            std.debug.assert(!self.isNull());
            return @ptrCast(@alignCast(base + self.offset));
        }

        pub fn derefMut(self: Self, base: [*]u8) *T {
            return @constCast(self.deref(base));
        }
    };
}

pub fn Slice32(comptime T: type) type {
    return extern struct {
        const Self = @This();
        offset: u32,
        len: u32,
        pub const empty: Self = .{ .offset = 0, .len = 0 };

        pub fn slice(self: Self, base: [*]const u8) []const T {
            if (self.len == 0) return &.{};
            const p: [*]const T = @ptrCast(@alignCast(base + self.offset));
            return p[0..self.len];
        }

        pub fn sliceMut(self: Self, base: [*]u8) []T {
            return @constCast(self.slice(base));
        }
    };
}

pub const SfiArena32 = struct {
    slab: []align(64) u8,
    cursor: u32 = 64,

    pub fn init(allocator: Allocator, capacity_bytes: u32) !SfiArena32 {
        if (capacity_bytes < 64) return error.OutOfMemory;
        return .{ .slab = try allocator.alignedAlloc(u8, .@"64", capacity_bytes) };
    }

    pub fn deinit(self: *SfiArena32, allocator: Allocator) void {
        allocator.free(self.slab);
        self.* = undefined;
    }

    pub fn reset(self: *SfiArena32) void {
        self.cursor = 64;
    }

    pub fn usedBytes(self: *const SfiArena32) u32 {
        return self.cursor;
    }

    fn reserve(self: *SfiArena32, comptime T: type, len: u32, comptime alignment: usize) !u32 {
        const base = @intFromPtr(self.slab.ptr);
        const start = std.mem.alignForward(usize, base + self.cursor, alignment) - base;
        const bytes = @as(u128, len) * @sizeOf(T);
        if (start + bytes > self.slab.len) return error.OutOfMemory;
        self.cursor = @intCast(start + bytes);
        return @intCast(start);
    }

    pub fn allocOne(self: *SfiArena32, comptime T: type) !Ptr32(T) {
        return .{ .offset = try self.reserve(T, 1, @alignOf(T)) };
    }

    pub fn allocSlice(self: *SfiArena32, comptime T: type, len: u32) !Slice32(T) {
        if (len == 0) return .empty;
        return .{ .offset = try self.reserve(T, len, @max(64, @alignOf(T))), .len = len };
    }

    fn check(self: *const SfiArena32, comptime T: type, offset: u32, len: u32) !void {
        if (offset < 64 or offset + @as(u128, len) * @sizeOf(T) > self.cursor)
            return error.OutOfBounds;
        if ((@intFromPtr(self.slab.ptr) + offset) % @alignOf(T) != 0)
            return error.Misaligned;
    }

    pub fn get(self: *const SfiArena32, comptime T: type, ptr: Ptr32(T)) !*const T {
        try self.check(T, ptr.offset, 1);
        return ptr.deref(self.slab.ptr);
    }

    pub fn getMut(self: *SfiArena32, comptime T: type, ptr: Ptr32(T)) !*T {
        return @constCast(try self.get(T, ptr));
    }

    pub fn getSlice(self: *const SfiArena32, comptime T: type, s: Slice32(T)) []const T {
        if (s.len != 0) self.check(T, s.offset, s.len) catch @panic("invalid arena slice");
        return s.slice(self.slab.ptr);
    }

    pub fn getSliceMut(self: *SfiArena32, comptime T: type, s: Slice32(T)) []T {
        return @constCast(self.getSlice(T, s));
    }
};

pub const FatRecord = extern struct {
    key: u32,
    val: u32,
    tag: u32,
    flags: u32,
    parent: ?*const FatRecord,
    next: ?*const FatRecord,
    payload: [32]u8,
};

pub const ColdRecord = extern struct {
    tag: u32,
    flags: u32,
    parent: Ptr32(ColdRecord),
    next: Ptr32(ColdRecord),
    payload: [32]u8,
};

comptime {
    std.debug.assert(@sizeOf(Ptr32(ColdRecord)) == 4);
    std.debug.assert(@sizeOf(Slice32(u32)) == 8);
    std.debug.assert(@sizeOf(FatRecord) == 64);
    std.debug.assert(@sizeOf(ColdRecord) == 48);
}

pub const FieldId = enum(u3) { key, val, tag, flags, parent, next, payload };
pub const HotFieldMask = packed struct(u8) {
    key: bool = false,
    val: bool = false,
    tag: bool = false,
    flags: bool = false,
    parent: bool = false,
    next: bool = false,
    payload: bool = false,
    _pad: u1 = 0,
};

pub const TransposedSoa = struct {
    len: u32,
    hot_mask: HotFieldMask,
    hot_keys: Slice32(u32),
    hot_vals: Slice32(u32),
    cold_records: Slice32(ColdRecord),
};

pub const PgoSoaTransposer = struct {
    counts: [7]u64 = @splat(0),

    pub fn recordAccess(self: *PgoSoaTransposer, field: FieldId, delta: u64) void {
        self.counts[@backingInt(field)] +|= delta;
    }

    pub fn classify(self: *const PgoSoaTransposer, hot_share_pct: u32) HotFieldMask {
        var total: u128 = 0;
        for (self.counts) |n| total += n;
        var mask: HotFieldMask = .{};
        if (total != 0) {
            inline for (@typeInfo(FieldId).@"enum".field_names, 0..) |name, i| {
                @field(mask, name) = @as(u128, self.counts[i]) * 100 >= total * hot_share_pct;
            }
        }
        return mask;
    }

    fn link(records: []const FatRecord, cold: Slice32(ColdRecord), target: ?*const FatRecord) !Ptr32(ColdRecord) {
        const addr = @intFromPtr(target orelse return .null_ptr);
        const delta = addr -% @intFromPtr(records.ptr);
        const index = delta / @sizeOf(FatRecord);
        if (index >= records.len or delta % @sizeOf(FatRecord) != 0) return error.InvalidLink;
        return .{ .offset = @intCast(cold.offset + index * @sizeOf(ColdRecord)) };
    }

    /// The mask reports fields with at least 10% share. The physical layout
    /// always keeps both aggregation columns contiguous, even without a profile.
    pub fn transpose(self: *const PgoSoaTransposer, arena: *SfiArena32, records: []const FatRecord) !TransposedSoa {
        const n = std.math.cast(u32, records.len) orelse return error.OutOfMemory;
        const mark = arena.cursor;
        errdefer arena.cursor = mark;
        const soa: TransposedSoa = .{
            .len = n,
            .hot_mask = self.classify(10),
            .hot_keys = try arena.allocSlice(u32, n),
            .hot_vals = try arena.allocSlice(u32, n),
            .cold_records = try arena.allocSlice(ColdRecord, n),
        };
        const keys = arena.getSliceMut(u32, soa.hot_keys);
        const vals = arena.getSliceMut(u32, soa.hot_vals);
        const cold = arena.getSliceMut(ColdRecord, soa.cold_records);
        for (records, 0..) |*r, i| {
            keys[i] = r.key;
            vals[i] = r.val;
            cold[i] = .{
                .tag = r.tag,
                .flags = r.flags,
                .parent = try link(records, soa.cold_records, r.parent),
                .next = try link(records, soa.cold_records, r.next),
                .payload = r.payload,
            };
        }
        return soa;
    }
};

pub const AggResult = struct {
    sum: u64 = 0,
    count: u64 = 0,
    xor_hash: u64 = 0,

    // Half-open key range, branchless so memory bandwidth (not branch misprediction) dominates.
    inline fn add(self: *AggResult, key: u32, val: u32, lo: u32, hi: u32) void {
        const hit: u64 = @intFromBool(key >= lo and key < hi);
        const mask: u64 = 0 -% hit;
        self.sum +%= val & @as(u32, @truncate(mask));
        self.count += hit;
        self.xor_hash ^= (((@as(u64, key) << 32) | val) & mask);
    }
};

pub fn aggregateAos(records: []const FatRecord, key_lo: u32, key_hi: u32) AggResult {
    var result: AggResult = .{};
    for (records) |*r| result.add(r.key, r.val, key_lo, key_hi);
    return result;
}

pub fn aggregateSoa(arena: *const SfiArena32, soa: *const TransposedSoa, key_lo: u32, key_hi: u32) AggResult {
    const keys = arena.getSlice(u32, soa.hot_keys);
    const vals = arena.getSlice(u32, soa.hot_vals);
    const V4 = @Vector(4, u32);
    const V4u64 = @Vector(4, u64);
    const lo_v: V4 = @splat(key_lo);
    const hi_v: V4 = @splat(key_hi);
    const zero: V4u64 = @splat(0);
    const ones: V4u64 = @splat(1);
    const sh32: @Vector(4, u6) = @splat(32);
    var sum0: V4u64 = zero;
    var sum1: V4u64 = zero;
    var cnt0: V4u64 = zero;
    var cnt1: V4u64 = zero;
    var xor0: V4u64 = zero;
    var xor1: V4u64 = zero;
    var i: usize = 0;
    while (i + 8 <= keys.len) : (i += 8) {
        const k0: V4 = keys[i..][0..4].*;
        const v0: V4 = vals[i..][0..4].*;
        const k1: V4 = keys[i + 4 ..][0..4].*;
        const v1: V4 = vals[i + 4 ..][0..4].*;
        const c0 = (k0 >= lo_v) & (k0 < hi_v);
        const c1 = (k1 >= lo_v) & (k1 < hi_v);
        const k0_64: V4u64 = k0;
        const v0_64: V4u64 = v0;
        const k1_64: V4u64 = k1;
        const v1_64: V4u64 = v1;
        sum0 +%= @select(u64, c0, v0_64, zero);
        sum1 +%= @select(u64, c1, v1_64, zero);
        cnt0 += @select(u64, c0, ones, zero);
        cnt1 += @select(u64, c1, ones, zero);
        xor0 ^= @select(u64, c0, (k0_64 << sh32) | v0_64, zero);
        xor1 ^= @select(u64, c1, (k1_64 << sh32) | v1_64, zero);
    }
    var result: AggResult = .{
        .sum = @reduce(.Add, sum0 +% sum1),
        .count = @reduce(.Add, cnt0 + cnt1),
        .xor_hash = @reduce(.Xor, xor0 ^ xor1),
    };
    while (i < keys.len) : (i += 1) result.add(keys[i], vals[i], key_lo, key_hi);
    return result;
}

pub fn chaseNativePtrs(records: []const FatRecord, start_idx: usize, steps: usize) u64 {
    if (start_idx >= records.len) return 0;
    var p = &records[start_idx];
    var sum: u64 = 0;
    for (0..steps) |_| {
        sum +%= p.tag;
        p = p.next orelse break;
    }
    return sum;
}

pub fn chasePtr32(arena: *const SfiArena32, soa: *const TransposedSoa, start_idx: usize, steps: usize) u64 {
    const cold = arena.getSlice(ColdRecord, soa.cold_records);
    if (start_idx >= cold.len) return 0;
    const base = arena.slab.ptr;
    var p = &cold[start_idx];
    var sum: u64 = 0;
    for (0..steps) |_| {
        sum +%= p.tag;
        if (p.next.isNull()) break;
        p = p.next.deref(base);
    }
    return sum;
}

pub const SoaBenchResult = struct {
    count: usize,
    aos_ns: u64,
    soa_ns: u64,
    transpose_ns: u64,
    aos_gb_s: f64,
    soa_gb_s: f64,
    speedup: f64,
    aos_bytes_touched: u64,
    soa_bytes_touched: u64,
    bytes_reduction: f64,
    ptr_chase_aos_ns: u64,
    ptr_chase_ptr32_ns: u64,
    agg_exact_match: bool,
    chase_exact_match: bool,
    hot_mask: HotFieldMask,
};

extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;

fn now() u64 {
    return clock_gettime_nsec_np(.UPTIME_RAW);
}

fn ratio(a: u64, b: u64) f64 {
    return @as(f64, @floatFromInt(a)) / @as(f64, @floatFromInt(b));
}

pub fn benchmarkOneMillionRecords(allocator: Allocator) !SoaBenchResult {
    const n = 1_000_000;
    const records = try allocator.alloc(FatRecord, n);
    defer allocator.free(records);
    var arena = try SfiArena32.init(allocator, 64 + n * (8 + @sizeOf(ColdRecord)));
    defer arena.deinit(allocator);
    var rng = std.Random.DefaultPrng.init(42);
    const random = rng.random();
    for (records, 0..) |*r, i| {
        r.* = .{
            .key = random.int(u32),
            .val = random.int(u32),
            .tag = random.int(u32),
            .flags = random.int(u32),
            .parent = &records[random.uintLessThan(usize, n)],
            // Full-period LCG modulo 10^6 visits every record before repeating.
            .next = &records[(i * 482_721 + 137) % n],
            .payload = @splat(@truncate(i)),
        };
    }
    var profile: PgoSoaTransposer = .{};
    profile.recordAccess(.key, n);
    profile.recordAccess(.val, n / 2);
    profile.recordAccess(.tag, n / 100);
    profile.recordAccess(.next, n / 100);
    profile.recordAccess(.parent, n / 1000);
    const start = now();
    const soa = try profile.transpose(&arena, records);
    const transpose_ns = now() - start;
    var best: [4]u64 = @splat(std.math.maxInt(u64));
    var agg_match = true;
    var chase_match = true;
    const lo = 0x40000000;
    const hi = 0xc0000000;
    for (0..6) |pass| {
        const t0 = now();
        const a = aggregateAos(records, lo, hi);
        std.mem.doNotOptimizeAway(a);
        const t1 = now();
        const b = aggregateSoa(&arena, &soa, lo, hi);
        std.mem.doNotOptimizeAway(b);
        const t2 = now();
        const c = chaseNativePtrs(records, 0, n);
        std.mem.doNotOptimizeAway(c);
        const t3 = now();
        const d = chasePtr32(&arena, &soa, 0, n);
        std.mem.doNotOptimizeAway(d);
        const t4 = now();
        if (!std.meta.eql(a, b)) agg_match = false;
        if (c != d) chase_match = false;
        if (pass != 0) {
            const times = [_]u64{ t1 - t0, t2 - t1, t3 - t2, t4 - t3 };
            for (&best, times) |*min, elapsed| min.* = @min(min.*, elapsed);
        }
    }
    const aos_bytes = n * @sizeOf(FatRecord);
    const soa_bytes = n * 2 * @sizeOf(u32);
    return .{
        .count = n,
        .aos_ns = best[0],
        .soa_ns = best[1],
        .transpose_ns = transpose_ns,
        .aos_gb_s = ratio(aos_bytes, best[0]),
        .soa_gb_s = ratio(soa_bytes, best[1]),
        .speedup = ratio(best[0], best[1]),
        .aos_bytes_touched = aos_bytes,
        .soa_bytes_touched = soa_bytes,
        .bytes_reduction = ratio(aos_bytes, soa_bytes),
        .ptr_chase_aos_ns = best[2],
        .ptr_chase_ptr32_ns = best[3],
        .agg_exact_match = agg_match,
        .chase_exact_match = chase_match,
        .hot_mask = soa.hot_mask,
    };
}

const testing = std.testing;

test "arena sentinel, alignment, exhaustion and reset" {
    var arena = try SfiArena32.init(testing.allocator, 192);
    defer arena.deinit(testing.allocator);
    try testing.expectError(error.OutOfBounds, arena.get(u32, .null_ptr));
    const p = try arena.allocOne(u32);
    (try arena.getMut(u32, p)).* = 42;
    try testing.expectEqual(42, (try arena.get(u32, p)).*);
    const s = try arena.allocSlice(u64, 8);
    try testing.expectEqual(128, s.offset);
    try testing.expectError(error.Misaligned, arena.get(u32, .{ .offset = 65 }));
    try testing.expectError(error.OutOfBounds, arena.get(u64, .{ .offset = 192 }));
    try testing.expectError(error.OutOfMemory, arena.allocSlice(u64, 0xffffffff));
    try testing.expectEqual(192, arena.usedBytes());
    arena.reset();
    try testing.expectError(error.OutOfBounds, arena.get(u32, p));
    try testing.expectEqual(Slice32(u32).empty, try arena.allocSlice(u32, 0));
}

test "profile boundary, link relocation, null termination and rollback" {
    var arena = try SfiArena32.init(testing.allocator, 512);
    defer arena.deinit(testing.allocator);
    var profile: PgoSoaTransposer = .{};
    profile.recordAccess(.key, 9);
    profile.recordAccess(.val, 1);
    try testing.expect(profile.classify(10).val);
    try testing.expect(!profile.classify(11).val);
    var rows: [2]FatRecord = @splat(std.mem.zeroes(FatRecord));
    rows[0].next = &rows[1];
    rows[1].parent = &rows[0];
    rows[0].tag = 3;
    rows[1].tag = 5;
    rows[1].key = 1;
    rows[1].val = 7;
    try testing.expectError(error.InvalidLink, profile.transpose(&arena, rows[0..1]));
    try testing.expectEqual(64, arena.usedBytes());
    const soa = try profile.transpose(&arena, &rows);
    const cold = arena.getSlice(ColdRecord, soa.cold_records);
    try testing.expectEqual(&cold[0], try arena.get(ColdRecord, cold[1].parent));
    try testing.expect(cold[1].next.isNull());
    try testing.expectEqual(8, chasePtr32(&arena, &soa, 0, 10));
    try testing.expectEqual(8, chaseNativePtrs(&rows, 0, 10));
    try testing.expectEqual(AggResult{ .count = 1, .sum = 7, .xor_hash = 0x100000007 }, aggregateSoa(&arena, &soa, 1, 2));
    try testing.expectEqual(1, aggregateAos(&rows, 0, 1).count);
}

test "one million records" {
    const r = try benchmarkOneMillionRecords(testing.allocator);
    try testing.expect(r.agg_exact_match and r.chase_exact_match);
    try testing.expectEqual(HotFieldMask{ .key = true, .val = true }, r.hot_mask);
    try testing.expectEqual(8.0, r.bytes_reduction);
    std.debug.print("AoS {d} ns, SoA {d} ns, transpose {d} ns, chase native {d} ns, compressed {d} ns\n", .{
        r.aos_ns, r.soa_ns, r.transpose_ns, r.ptr_chase_aos_ns, r.ptr_chase_ptr32_ns,
    });
}
