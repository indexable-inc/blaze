//! Ordinary pages require software checks even on MTE4 hardware. Keep tags
//! in integer addresses and derive dereferences from trusted storage.
const std = @import("std");
const builtin = @import("builtin");
const CpuFeatures = @import("../cpu_features.zig").CpuFeatures;
const t = std.testing;

pub const Capabilities = struct {
    mte4: bool,
    mte_store_only: bool,

    pub fn native() Capabilities {
        var store: u32 = 0;
        if (comptime builtin.os.tag == .macos and builtin.cpu.arch == .aarch64) {
            var size: usize = 4;
            if (std.c.sysctlbyname("hw.optional.arm.FEAT_MTE_STORE_ONLY", &store, &size, null, 0) != 0 or size != 4)
                store = 0;
        }
        return .{ .mte4 = CpuFeatures.native().mte4, .mte_store_only = store == 1 };
    }
};

pub fn tagPtr(ptr: usize, tag: u4) usize {
    return untagPtr(ptr) | (@as(usize, tag) << 56);
}
pub fn untagPtr(ptr: usize) usize {
    return ptr & ~(@as(usize, 15) << 56);
}
pub fn extractTag(ptr: usize) u4 {
    return @truncate(ptr >> 56);
}
pub fn verifyAccess(ptr: usize, expected_tag: u4) !void {
    if (expected_tag == 0) return error.HostTag;
    if (extractTag(ptr) != expected_tag) return error.TagMismatch;
}

/// ARMv8.5-A MTE. Offsets count 16-byte granules, without writeback.
pub const enc = struct {
    fn regs(rd: u5, rn: u5) u32 {
        return @as(u32, rn) << 5 | rd;
    }
    pub fn irg(rd: u5, rn: u5, rm: u5) u32 {
        return 0x9ac01000 | @as(u32, rm) << 16 | regs(rd, rn);
    }
    fn offset(delta: i9) u32 {
        return @as(u32, @as(u9, @bitCast(delta))) << 12;
    }
    pub fn stg(rt: u5, rn: u5, delta: i9) u32 {
        return 0xd9200800 | offset(delta) | regs(rt, rn);
    }
    pub fn ldg(rt: u5, rn: u5, delta: i9) u32 {
        return 0xd9600000 | offset(delta) | regs(rt, rn);
    }
    pub fn addg(rd: u5, rn: u5, delta: u6, tag: u4) u32 {
        return 0x91800000 | @as(u32, delta) << 16 | @as(u32, tag) << 10 | regs(rd, rn);
    }
};

pub const Granule = [16]u8;
/// Host supplies the lane independently of the pointer. One writer per lane.
/// Join all users before bump or deinit. Keep handles in trusted metadata.
pub const TaggedArena = struct {
    pub const Mode = union(enum) { lanes, generation: u4 };
    pub const Handle = struct { ptr: usize, epoch: u64 };
    memory: []align(16) Granule,
    mode: Mode,
    epoch: u64 = 0,
    used: [15]usize = @splat(0),

    pub fn init(mode: Mode, capacity: usize) !TaggedArena {
        if (capacity == 0) return error.EmptyArena;
        const count = switch (mode) {
            .lanes => try std.math.mul(usize, capacity, 15),
            .generation => |tag| if (tag == 0) return error.HostTag else capacity,
        };
        if (count >= (1 << 52)) return error.Overflow;
        const memory = try std.heap.page_allocator.alignedAlloc(Granule, .@"16", count);
        errdefer std.heap.page_allocator.free(memory);
        if (extractTag(@intFromPtr(memory.ptr)) != 0 or extractTag(@intFromPtr(&memory[count - 1])) != 0)
            return error.AddressConflict;
        return .{ .memory = memory, .mode = mode };
    }
    pub fn deinit(self: *TaggedArena) void {
        std.heap.page_allocator.free(self.memory);
    }

    const Partition = struct { index: usize, storage: []Granule };
    fn partition(self: *TaggedArena, lane: u4) !Partition {
        if (lane == 0) return error.HostTag;
        switch (self.mode) {
            .lanes => {
                const n = self.memory.len / 15;
                const i: usize = lane - 1;
                return .{ .index = i, .storage = self.memory[i * n ..][0..n] };
            },
            .generation => |tag| {
                if (lane != tag) return error.TagMismatch;
                return .{ .index = 0, .storage = self.memory };
            },
        }
    }

    pub fn alloc(self: *TaggedArena, lane: u4) !Handle {
        const p = try self.partition(lane);
        const cursor = &self.used[p.index];
        if (cursor.* == p.storage.len) return error.LaneFull;
        const item = &p.storage[cursor.*];
        item.* = @splat(0);
        cursor.* += 1;
        return .{ .ptr = tagPtr(@intFromPtr(item), lane), .epoch = self.epoch };
    }

    /// The full epoch prevents stale handles reviving after tag wrap.
    pub fn bump(self: *TaggedArena) !u4 {
        if (self.mode != .generation) return error.WrongMode;
        self.epoch = try std.math.add(u64, self.epoch, 1);
        self.used[0] = 0;
        const tag = &self.mode.generation;
        tag.* = if (tag.* == 15) 1 else tag.* + 1;
        return tag.*;
    }

    fn resolve(self: *TaggedArena, lane: u4, handle: Handle) !*Granule {
        const p = try self.partition(lane);
        try verifyAccess(handle.ptr, lane);
        if (handle.epoch != self.epoch) return error.StaleEpoch;
        const delta = untagPtr(handle.ptr) -% @intFromPtr(p.storage.ptr);
        if (delta % 16 != 0 or delta / 16 >= self.used[p.index]) return error.InvalidGranule;
        return &p.storage[delta / 16];
    }

    pub fn read(self: *TaggedArena, lane: u4, handle: Handle) !Granule {
        return (try self.resolve(lane, handle)).*;
    }
    pub fn write(self: *TaggedArena, lane: u4, handle: Handle, value: Granule) !void {
        (try self.resolve(lane, handle)).* = value;
    }
};

/// Software model. Reads bypass this object entirely. Inspect bits after join.
pub const DirtyBarrierTracker = struct {
    arena: *TaggedArena,
    words: []u64,

    pub fn init(arena: *TaggedArena, words: []u64) !DirtyBarrierTracker {
        const n = (arena.memory.len + 63) / 64;
        if (words.len < n) return error.ShortBitmap;
        @memset(words[0..n], 0);
        return .{ .arena = arena, .words = words[0..n] };
    }

    pub fn write(self: DirtyBarrierTracker, lane: u4, handle: TaggedArena.Handle, value: Granule) !void {
        const item = try self.arena.resolve(lane, handle);
        const index = (@intFromPtr(item) - @intFromPtr(self.arena.memory.ptr)) / 16;
        item.* = value;
        _ = @atomicRmw(u64, &self.words[index / 64], .Or, @as(u64, 1) << @truncate(index), .release);
    }
};

test "tier0.mte4_arena hardware and instruction words" {
    const caps = Capabilities.native();
    std.debug.print("MTE4={} MTE_STORE_ONLY={}\n", .{ caps.mte4, caps.mte_store_only });
    if (comptime builtin.os.tag == .macos and builtin.cpu.arch == .aarch64) {
        var brand: [128]u8 = undefined;
        var len: usize = brand.len;
        try t.expect(std.c.sysctlbyname("machdep.cpu.brand_string", &brand, &len, null, 0) == 0);
        if (std.mem.startsWith(u8, brand[0..len], "Apple M5 Max"))
            try t.expect(caps.mte4 and caps.mte_store_only);
    }
    // Independent Apple clang -cc1as -target-feature +mte -show-encoding vectors.
    try t.expectEqual(0x9ac51083, enc.irg(3, 4, 5));
    try t.expectEqual(0xd93ff907, enc.stg(7, 8, -1));
    try t.expectEqual(0xd96ff149, enc.ldg(9, 10, 255));
    try t.expectEqual(0x91bf3d8b, enc.addg(11, 12, 63, 15));
    const addr = 0xa012_3456_789a_bcde;
    for (1..16) |i| {
        const tag: u4 = @intCast(i);
        const ptr = tagPtr(addr, tag);
        try t.expectEqual(addr, untagPtr(ptr));
        try verifyAccess(ptr, tag);
    }
    try t.expectError(error.HostTag, verifyAccess(addr, 0));
}

test "tier0.mte4_arena retire generation 4 and reject after wrap" {
    var arena = try TaggedArena.init(.{ .generation = 4 }, 1);
    defer arena.deinit();
    const stale = try arena.alloc(4);
    try arena.write(4, stale, @splat(42));
    try t.expectEqual(5, try arena.bump());
    const fresh = try arena.alloc(5);
    try t.expectEqual(untagPtr(stale.ptr), untagPtr(fresh.ptr));
    try t.expectError(error.TagMismatch, arena.read(5, stale));
    try t.expectError(error.TagMismatch, arena.read(4, stale));
    try t.expectEqual(0, (try arena.read(5, fresh))[0]);
    for (0..14) |_| _ = try arena.bump();
    try t.expectEqual(stale.ptr, (try arena.alloc(4)).ptr);
    try t.expectError(error.StaleEpoch, arena.read(4, stale));
}

test "tier0.mte4_arena 15 lanes share one mapping and dirty bitmap" {
    var arena = try TaggedArena.init(.lanes, 8);
    defer arena.deinit();
    var bits: [2]u64 = undefined;
    const tracker = try DirtyBarrierTracker.init(&arena, &bits);
    const Worker = struct {
        fn run(start: *std.atomic.Value(bool), barrier: DirtyBarrierTracker, lane: u4, result: *anyerror!TaggedArena.Handle) void {
            while (!start.load(.acquire)) std.atomic.spinLoopHint();
            result.* = exercise(barrier, lane);
        }
        fn exercise(barrier: DirtyBarrierTracker, lane: u4) !TaggedArena.Handle {
            const a = barrier.arena;
            const first = try a.alloc(lane);
            try barrier.write(lane, first, @splat(lane));
            for (1..8) |_| {
                const other = try a.alloc(lane);
                try t.expectEqual(0, (try a.read(lane, other))[0]);
            }
            try t.expectError(error.LaneFull, a.alloc(lane));
            return first;
        }
    };
    var results: [15]anyerror!TaggedArena.Handle = undefined;
    var threads: [15]std.Thread = undefined;
    {
        var start = std.atomic.Value(bool).init(false);
        var started: usize = 0;
        defer for (threads[0..started]) |thread| thread.join();
        // Release even on a partial spawn failure, before joining workers.
        defer start.store(true, .release);
        for (&threads, 0..) |*thread, i| {
            thread.* = try std.Thread.spawn(.{}, Worker.run, .{ &start, tracker, @as(u4, @intCast(i + 1)), &results[i] });
            started += 1;
        }
    }
    for (results, 0..) |result, i| {
        const lane: u4 = @intCast(i + 1);
        const h = try result;
        try t.expectEqual(@intFromPtr(&arena.memory[i * 8]), untagPtr(h.ptr));
        try t.expectEqual(lane, (try arena.read(lane, h))[0]);
    }
    const seventh = try results[6];
    try t.expectError(error.TagMismatch, arena.read(3, seventh));
    var forged = seventh;
    forged.ptr = tagPtr(forged.ptr, 3);
    try t.expectError(error.InvalidGranule, tracker.write(3, forged, @splat(0)));
    try t.expectEqual(0x0101010101010101, bits[0]);
    try t.expectEqual(0x0001010101010101, bits[1]);
}
