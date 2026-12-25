//! An arena for what lives as long as a crate. Two things differ from the standard one, which asks for half as much
//! again each time and keeps every old copy of a list that grows: chunks stop growing at `chunk_max`, so little is held
//! that nobody uses, and what is at least `large` long has memory of its own, which goes back as soon as it is freed.
//!
//! What is freed or grown here need not come from here: a list in a mapped image (`store/heap_image.zig`) grows with
//! the arena of its new owner. So nothing is read from the memory around an allocation.
//!
//! Threads may allocate and free at the same time if the child allocator allows it. `reset` and `deinit` stand alone.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;
const atomic = std.atomic;
const heap = std.heap;
const Arena = @This();

pub const large = 256 << 10;
/// What scratch memory that one thread empties between pieces of work keeps. With less, each piece that needs more
/// gives pages back and the next one gets new ones, which the system has to clear.
pub const scratch_kept = 8 << 20;
const chunk_min = 4 << 10;
const chunk_max = 1 << 20;

child_allocator: Allocator,
/// Where the next bytes come from. The chunks behind it are full.
current: atomic.Value(?*Chunk) = .init(null),
lock: @import("sync.zig").Lock = .{},
/// Empty chunks that a reset kept.
spare: ?*Chunk = null,
own: std.AutoHashMapUnmanaged([*]u8, Own) = .empty,

/// An image starts without memory: see `store/heap_image.zig`.
pub const unsaved = .{ "current", "lock", "spare", "own" };

const Chunk = struct {
    behind: ?*Chunk,
    /// With the header.
    len: usize,
    end: atomic.Value(usize),

    fn bytes(c: *Chunk) []align(@alignOf(Chunk)) u8 {
        return @as([*]align(@alignOf(Chunk)) u8, @ptrCast(c))[0..c.len];
    }
};

/// A large allocation, by its address.
const Own = struct { len: usize, alignment: Alignment };

pub fn init(child: Allocator) Arena {
    return .{ .child_allocator = child };
}

pub fn deinit(a: *Arena) void {
    a.drop(a.current.raw);
    a.drop(a.spare);
    a.dropOwn();
    a.* = undefined;
}

/// Everything allocated goes. Chunks stay for the next user up to `keep` bytes.
pub fn reset(a: *Arena, keep: usize) void {
    a.dropOwn();
    var left = keep;
    var kept: ?*Chunk = null;
    for ([_]?*Chunk{ a.current.raw, a.spare }) |first| {
        var it = first;
        while (it) |c| {
            it = c.behind;
            if (c.len <= left) {
                left -= c.len;
                c.behind = kept;
                kept = c;
            } else a.child_allocator.rawFree(c.bytes(), .of(Chunk), @returnAddress());
        }
    }
    a.current.raw = null;
    a.spare = kept;
}

/// The bytes taken from the child allocator.
pub fn capacity(a: *const Arena) usize {
    var n: usize = 0;
    for ([_]?*Chunk{ a.current.raw, a.spare }) |first| {
        var it = first;
        while (it) |c| : (it = c.behind) n += c.len;
    }
    var own = a.own.valueIterator();
    while (own.next()) |o| n += o.len;
    return n;
}

pub fn allocator(a: *Arena) Allocator {
    return .{ .ptr = a, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free } };
}

fn drop(a: *Arena, first: ?*Chunk) void {
    var it = first;
    while (it) |c| {
        it = c.behind;
        a.child_allocator.rawFree(c.bytes(), .of(Chunk), @returnAddress());
    }
}

fn dropOwn(a: *Arena) void {
    var it = a.own.iterator();
    while (it.next()) |x| {
        a.child_allocator.rawFree(x.key_ptr.*[0..x.value_ptr.len], x.value_ptr.alignment, @returnAddress());
    }
    a.own.clearAndFree(a.child_allocator);
}

fn take(c: *Chunk, n: usize, alignment: Alignment) ?[*]u8 {
    const base = @intFromPtr(c);
    var end = c.end.load(.monotonic);
    while (true) {
        const at = alignment.forward(base + end) - base;
        if (at > c.len or c.len - at < n) return null;
        end = c.end.cmpxchgWeak(end, at + n, .acquire, .monotonic) orelse return @as([*]u8, @ptrCast(c)) + at;
    }
}

fn alloc(p: *anyopaque, n: usize, alignment: Alignment, ra: usize) ?[*]u8 {
    const a: *Arena = @ptrCast(@alignCast(p));
    if (n >= large) return a.allocOwn(n, alignment, ra);
    if (a.current.load(.acquire)) |c| if (take(c, n, alignment)) |x| return x;
    a.lock.lock();
    defer a.lock.unlock();
    const full = a.current.load(.acquire);
    // Another thread may have been first.
    if (full) |c| if (take(c, n, alignment)) |x| return x;
    const need = std.math.add(usize, @sizeOf(Chunk) + alignment.toByteUnits(), n) catch return null;
    const c = a.reuse(need) orelse c: {
        const len = @max(need, @min(chunk_max, if (full) |c| c.len + c.len / 2 else chunk_min));
        const memory = a.child_allocator.rawAlloc(len, .of(Chunk), ra) orelse return null;
        const c: *Chunk = @ptrCast(@alignCast(memory));
        c.len = len;
        break :c c;
    };
    c.behind = full;
    c.end = .init(@sizeOf(Chunk));
    const x = take(c, n, alignment).?;
    a.current.store(c, .release);
    return x;
}

fn reuse(a: *Arena, need: usize) ?*Chunk {
    var slot = &a.spare;
    while (slot.*) |c| : (slot = &c.behind) {
        if (c.len >= need) {
            slot.* = c.behind;
            return c;
        }
    }
    return null;
}

fn allocOwn(a: *Arena, n: usize, alignment: Alignment, ra: usize) ?[*]u8 {
    const data = a.child_allocator.rawAlloc(n, alignment, ra) orelse return null;
    a.lock.lock();
    defer a.lock.unlock();
    a.own.putNoClobber(a.child_allocator, data, .{ .len = n, .alignment = alignment }) catch {
        a.child_allocator.rawFree(data[0..n], alignment, ra);
        return null;
    };
    return data;
}

fn resize(p: *anyopaque, old: []u8, alignment: Alignment, n: usize, ra: usize) bool {
    const a: *Arena = @ptrCast(@alignCast(p));
    if (old.len >= large) {
        // The length tells later where an allocation lies.
        if (n < large) return false;
        a.lock.lock();
        defer a.lock.unlock();
        const o = a.own.getPtr(old.ptr) orelse return n <= old.len;
        std.debug.assert(o.len == old.len);
        if (!a.child_allocator.rawResize(old, alignment, n, ra)) return false;
        o.len = n;
        return true;
    }
    if (n >= large) return false;
    const c = a.current.load(.acquire) orelse return n <= old.len;
    const at = @intFromPtr(old.ptr) -% @intFromPtr(c);
    if (at >= c.len or n > c.len - at) return n <= old.len;
    return c.end.cmpxchgStrong(at + old.len, at + n, .acq_rel, .monotonic) == null or n <= old.len;
}

fn remap(p: *anyopaque, old: []u8, alignment: Alignment, n: usize, ra: usize) ?[*]u8 {
    const a: *Arena = @ptrCast(@alignCast(p));
    if (old.len < large or n < large) return if (resize(p, old, alignment, n, ra)) old.ptr else null;
    a.lock.lock();
    defer a.lock.unlock();
    const o = a.own.get(old.ptr) orelse return if (n <= old.len) old.ptr else null;
    std.debug.assert(o.len == old.len);
    // The entry of the new address must fit before the old one is given up.
    a.own.ensureUnusedCapacity(a.child_allocator, 1) catch return null;
    const memory = a.child_allocator.rawRemap(old, alignment, n, ra) orelse return null;
    _ = a.own.remove(old.ptr);
    a.own.putAssumeCapacityNoClobber(memory, .{ .len = n, .alignment = alignment });
    return memory;
}

fn free(p: *anyopaque, old: []u8, alignment: Alignment, ra: usize) void {
    const a: *Arena = @ptrCast(@alignCast(p));
    if (old.len < large) {
        _ = resize(p, old, alignment, 0, ra);
        return;
    }
    {
        a.lock.lock();
        defer a.lock.unlock();
        const o = a.own.fetchRemove(old.ptr) orelse return;
        std.debug.assert(o.value.len == old.len);
    }
    a.child_allocator.rawFree(old, alignment, ra);
}

test "fast.arena grows a list that lies in the memory of another" {
    const t = std.testing;
    var arena: Arena = .init(t.allocator);
    defer arena.deinit();
    const n = large / @sizeOf(u64) + 1;
    for ([_]usize{ 10, n }) |len| {
        const whole = try t.allocator.alloc(u64, len + 8);
        defer t.allocator.free(whole);
        for (whole, 0..) |*x, i| x.* = i;
        const theirs = whole[4..][0..len];
        var list: std.ArrayList(u64) = .fromOwnedSlice(theirs);
        try list.append(arena.allocator(), 7);
        try t.expect(list.items.ptr != theirs.ptr);
        for (list.items[0..len], 4..) |x, i| try t.expectEqual(i, x);
        list.deinit(arena.allocator());
        // Freeing fills with a mark in checked builds, so only what lies around it must be as it was.
        for ([_]usize{ 0, 3, len + 4, len + 7 }) |i| try t.expectEqual(i, whole[i]);
    }
}

test "fast.arena keeps values, and a list that grows leaves no copies" {
    const t = std.testing;
    var arena: Arena = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try heap.testAllocator(a);
    try heap.testAllocatorAligned(a);
    try heap.testAllocatorLargeAlignment(a);
    try heap.testAllocatorAlignedShrink(a);
    arena.reset(0);
    try t.expectEqual(0, arena.capacity());
    var list: std.ArrayList(u64) = .empty;
    var small: std.ArrayList(*u64) = .empty;
    for (0..1_000_000) |i| {
        try list.append(a, i);
        if (i % 1000 == 0) {
            const x = try a.create(u64);
            x.* = i;
            try small.append(a, x);
        }
    }
    for (list.items, 0..) |x, i| try t.expectEqual(i, x);
    for (small.items, 0..) |x, i| try t.expectEqual(i * 1000, x.*);
    try t.expect(arena.capacity() < 2 * 8_000_000 + large * 4);
    arena.reset(64 << 10);
    try t.expect(arena.capacity() <= 64 << 10);
    _ = try a.alloc(u8, 5000);
}

test "fast.arena serves many threads" {
    const t = std.testing;
    var arena: Arena = .init(heap.smp_allocator);
    defer arena.deinit();
    const Run = struct {
        fn go(a: Allocator, seed: u64, ok: *atomic.Value(u32)) void {
            var prng = std.Random.DefaultPrng.init(seed);
            var held: [64][]u64 = @splat(&.{});
            for (0..4000) |i| {
                const slot = &held[i % held.len];
                for (slot.*) |x| if (x != seed) return;
                if (i % 3 == 0) a.free(slot.*);
                const n: usize = if (i % 97 == 0)
                    large / 8 + prng.random().uintLessThan(usize, 9000)
                else
                    prng.random().uintLessThan(usize, 300);
                slot.* = a.alloc(u64, n) catch return;
                @memset(slot.*, seed);
            }
            _ = ok.fetchAdd(1, .monotonic);
        }
    };
    var ok: atomic.Value(u32) = .init(0);
    var threads: [6]std.Thread = undefined;
    for (&threads, 1..) |*x, i| x.* = try .spawn(.{}, Run.go, .{ arena.allocator(), i, &ok });
    for (threads) |x| x.join();
    try t.expectEqual(threads.len, ok.load(.monotonic));
}
