//! An arena for what lives as long as a crate. Two things differ from the standard one, which asks for half as much
//! again each time and keeps every old copy of a list that grows: chunks stop growing at `chunk_max`, so little is held
//! that nobody uses, and what is at least `large` long has memory of its own, which goes back as soon as it is freed.
//!
//! Threads may allocate and free at the same time if the child allocator allows it. `reset` and `deinit` stand alone.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;
const Arena = @This();

pub const large = 256 << 10;
/// What scratch memory that one thread empties between pieces of work keeps. With less, each piece that needs more gives
/// pages back and the next one gets new ones, which the system has to clear.
pub const scratch_kept = 8 << 20;
const chunk_min = 4 << 10;
const chunk_max = 1 << 20;

child_allocator: Allocator,
/// Where the next bytes come from. The chunks behind it are full.
current: std.atomic.Value(?*Chunk) = .init(null),
lock: @import("sync.zig").Lock = .{},
/// Empty chunks that a reset kept.
spare: ?*Chunk = null,
own: ?*Own = null,

/// An image starts without memory: see `store/heap_image.zig`.
pub const unsaved = .{ "current", "lock", "spare", "own" };

const Chunk = struct {
    behind: ?*Chunk,
    /// With the header.
    len: usize,
    end: std.atomic.Value(usize),

    fn bytes(c: *Chunk) []align(@alignOf(Chunk)) u8 {
        return @as([*]align(@alignOf(Chunk)) u8, @ptrCast(c))[0..c.len];
    }
};

/// Lies right before the bytes of a large allocation.
const Own = struct {
    before: ?*Own,
    after: ?*Own,
    len: usize,
    alignment: Alignment,

    fn offset(alignment: Alignment) usize {
        return alignment.forward(@sizeOf(Own));
    }
    fn of(data: [*]u8) *Own {
        return @ptrCast(@alignCast(data - @sizeOf(Own)));
    }
    fn outer(alignment: Alignment) Alignment {
        return alignment.max(.of(Own));
    }
    fn whole(o: *Own) []u8 {
        const from = offset(o.alignment);
        return (@as([*]u8, @ptrCast(o)) + @sizeOf(Own) - from)[0 .. from + o.len];
    }
};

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
    var it = a.own;
    while (it) |o| : (it = o.after) n += o.whole().len;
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
    var it = a.own;
    while (it) |o| {
        it = o.after;
        a.child_allocator.rawFree(o.whole(), Own.outer(o.alignment), @returnAddress());
    }
    a.own = null;
}

fn link(a: *Arena, o: *Own) void {
    a.lock.lock();
    defer a.lock.unlock();
    o.before = null;
    o.after = a.own;
    if (a.own) |next| next.before = o;
    a.own = o;
}

fn unlink(a: *Arena, o: *Own) void {
    a.lock.lock();
    defer a.lock.unlock();
    if (o.before) |x| x.after = o.after else a.own = o.after;
    if (o.after) |x| x.before = o.before;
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
    while (slot.*) |c| : (slot = &c.behind) if (c.len >= need) {
        slot.* = c.behind;
        return c;
    };
    return null;
}

fn allocOwn(a: *Arena, n: usize, alignment: Alignment, ra: usize) ?[*]u8 {
    const from = Own.offset(alignment);
    const len = std.math.add(usize, from, n) catch return null;
    const data = (a.child_allocator.rawAlloc(len, Own.outer(alignment), ra) orelse return null) + from;
    const o = Own.of(data);
    o.len = n;
    o.alignment = alignment;
    a.link(o);
    return data;
}

fn resize(p: *anyopaque, old: []u8, alignment: Alignment, n: usize, ra: usize) bool {
    const a: *Arena = @ptrCast(@alignCast(p));
    // Its length tells where an allocation lies.
    if ((old.len >= large) != (n >= large)) return false;
    if (old.len >= large) {
        const o = Own.of(old.ptr);
        std.debug.assert(o.len == old.len);
        const len = std.math.add(usize, Own.offset(alignment), n) catch return false;
        if (!a.child_allocator.rawResize(o.whole(), Own.outer(alignment), len, ra)) return false;
        o.len = n;
        return true;
    }
    const c = a.current.load(.acquire) orelse return n <= old.len;
    const at = @intFromPtr(old.ptr) -% @intFromPtr(c);
    if (at >= c.len or n > c.len - at) return n <= old.len;
    return c.end.cmpxchgStrong(at + old.len, at + n, .acq_rel, .monotonic) == null or n <= old.len;
}

fn remap(p: *anyopaque, old: []u8, alignment: Alignment, n: usize, ra: usize) ?[*]u8 {
    const a: *Arena = @ptrCast(@alignCast(p));
    if (old.len < large or n < large) return if (resize(p, old, alignment, n, ra)) old.ptr else null;
    const from = Own.offset(alignment);
    const len = std.math.add(usize, from, n) catch return null;
    const o = Own.of(old.ptr);
    std.debug.assert(o.len == old.len);
    // Its neighbours point at it while it moves.
    a.unlink(o);
    const memory = a.child_allocator.rawRemap(o.whole(), Own.outer(alignment), len, ra) orelse {
        a.link(o);
        return null;
    };
    const moved = Own.of(memory + from);
    moved.len = n;
    a.link(moved);
    return memory + from;
}

fn free(p: *anyopaque, old: []u8, alignment: Alignment, ra: usize) void {
    const a: *Arena = @ptrCast(@alignCast(p));
    if (old.len < large) {
        _ = resize(p, old, alignment, 0, ra);
        return;
    }
    const o = Own.of(old.ptr);
    std.debug.assert(o.len == old.len);
    a.unlink(o);
    a.child_allocator.rawFree(o.whole(), Own.outer(alignment), ra);
}

test "fast.arena keeps values, and a list that grows leaves no copies" {
    const t = std.testing;
    var arena: Arena = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try std.heap.testAllocator(a);
    try std.heap.testAllocatorAligned(a);
    try std.heap.testAllocatorLargeAlignment(a);
    try std.heap.testAllocatorAlignedShrink(a);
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
    var arena: Arena = .init(std.heap.smp_allocator);
    defer arena.deinit();
    const Run = struct {
        fn go(a: Allocator, seed: u64, ok: *std.atomic.Value(u32)) void {
            var prng = std.Random.DefaultPrng.init(seed);
            var held: [64][]u64 = @splat(&.{});
            for (0..4000) |i| {
                const slot = &held[i % held.len];
                for (slot.*) |x| if (x != seed) return;
                if (i % 3 == 0) a.free(slot.*);
                const n: usize = if (i % 97 == 0) large / 8 + prng.random().uintLessThan(usize, 9000) else prng.random().uintLessThan(usize, 300);
                slot.* = a.alloc(u64, n) catch return;
                @memset(slot.*, seed);
            }
            _ = ok.fetchAdd(1, .monotonic);
        }
    };
    var ok: std.atomic.Value(u32) = .init(0);
    var threads: [6]std.Thread = undefined;
    for (&threads, 1..) |*x, i| x.* = try .spawn(.{}, Run.go, .{ arena.allocator(), i, &ok });
    for (threads) |x| x.join();
    try t.expectEqual(threads.len, ok.load(.monotonic));
}
