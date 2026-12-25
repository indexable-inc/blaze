//! An allocator for small pieces that go again about as they came: bytes that wait for their last reader. A general
//! allocator rounds each to a power of two and keeps it for later pieces of that size. Here pieces lie side by side,
//! and a chunk goes back when its last piece does. Any thread may allocate and free.
//! One piece that stays keeps a whole chunk, so what waits for different events belongs in a `Passing` of its own. The
//! chunk knows which that is, so a piece can be freed through any of them.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;
const Passing = @This();

/// Also the alignment of a chunk, so that a piece finds its own by its address. Windows places memory at multiples of
/// 64 KiB, and Zig's page allocator there refuses a larger alignment.
const size = if (@import("builtin").os.tag == .windows) 64 << 10 else 256 << 10;
/// What is longer has a chunk of its own.
const largest = size / 8;

child: Allocator,
lock: @import("sync.zig").Lock = .{},
/// Where the next piece goes.
open: ?*Chunk = null,
/// All that are here, the open one too.
chunks: ?*Chunk = null,

const Chunk = struct {
    of: *Passing,
    /// With this header.
    len: usize,
    end: usize = @sizeOf(Chunk),
    before: ?*Chunk = null,
    after: ?*Chunk,
    /// The pieces that are still here, and one while the chunk is open.
    live: std.atomic.Value(u32) = .init(1),

    fn give(c: *Chunk, child: Allocator) void {
        child.rawFree(@as([*]u8, @ptrCast(c))[0..c.len], .fromByteUnits(size), @returnAddress());
    }
};

pub fn init(child: Allocator) Passing {
    return .{ .child = child };
}

/// Frees the pieces that nobody came for too.
pub fn deinit(p: *Passing) void {
    while (p.chunks) |c| {
        p.chunks = c.after;
        c.give(p.child);
    }
    p.* = undefined;
}

pub fn allocator(p: *Passing) Allocator {
    return .{ .ptr = p, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free } };
}

/// Under the lock.
fn add(p: *Passing, len: usize, ra: usize) ?*Chunk {
    const c: *Chunk = @ptrCast(@alignCast(p.child.rawAlloc(len, .fromByteUnits(size), ra) orelse return null));
    c.* = .{ .of = p, .len = len, .after = p.chunks };
    if (p.chunks) |first| first.before = c;
    p.chunks = c;
    return c;
}

/// Under the lock.
fn remove(p: *Passing, c: *Chunk) void {
    if (c.before) |x| x.after = c.after else p.chunks = c.after;
    if (c.after) |x| x.before = c.before;
    c.give(p.child);
}

fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
    const p: *Passing = @ptrCast(@alignCast(ctx));
    if (alignment.toByteUnits() > largest) return null;
    p.lock.lock();
    defer p.lock.unlock();
    const c = if (len > largest)
        // The one for an open chunk is this piece's.
        p.add(std.math.add(usize, len, alignment.forward(@sizeOf(Chunk))) catch return null, ra) orelse return null
    else c: {
        if (p.open) |c| {
            if (alignment.forward(c.end) + len <= size) {
                _ = c.live.fetchAdd(1, .monotonic);
                break :c c;
            }
            p.open = null;
            if (c.live.fetchSub(1, .acq_rel) == 1) p.remove(c);
        }
        const c = p.add(size, ra) orelse return null;
        c.live.raw = 2;
        p.open = c;
        break :c c;
    };
    const at = alignment.forward(c.end);
    c.end = at + len;
    return @as([*]u8, @ptrCast(c)) + at;
}

fn free(_: *anyopaque, old: []u8, _: Alignment, _: usize) void {
    const c: *Chunk = @ptrFromInt(@intFromPtr(old.ptr) & ~@as(usize, size - 1));
    if (c.live.fetchSub(1, .acq_rel) != 1) return;
    const p = c.of;
    p.lock.lock();
    defer p.lock.unlock();
    p.remove(c);
}

/// The next piece begins where one ends.
fn resize(_: *anyopaque, old: []u8, _: Alignment, len: usize, _: usize) bool {
    return len <= old.len;
}

fn remap(_: *anyopaque, old: []u8, _: Alignment, len: usize, _: usize) ?[*]u8 {
    return if (len <= old.len) old.ptr else null;
}

test "fast passing gives a chunk back with its last piece, from any thread" {
    const t = std.testing;
    var budget = @import("budget.zig").Budget.init(std.heap.smp_allocator, 64 << 20);
    var passing: Passing = .init(budget.allocator());
    const a = passing.allocator();
    const Lane = struct {
        fn run(on: Allocator, seed: u8, failed: *bool) void {
            work(on, seed) catch {
                failed.* = true;
            };
        }

        fn work(on: Allocator, seed: u8) !void {
            var random = std.Random.DefaultPrng.init(seed);
            var held: [64][]u32 = @splat(&.{});
            for (0..20_000) |_| {
                const slot = &held[random.random().uintLessThan(usize, held.len)];
                if (!std.mem.allEqual(u32, slot.*, seed)) return error.Overlap;
                on.free(slot.*);
                slot.* = &.{};
                const n = random.random().uintLessThan(
                    usize,
                    if (random.random().uintLessThan(u8, 50) == 0) size / 4 else 300,
                );
                slot.* = try on.alloc(u32, n);
                @memset(slot.*, seed);
            }
            for (held) |x| on.free(x);
        }
    };
    var failed: [4]bool = @splat(false);
    var threads: [4]std.Thread = undefined;
    for (&threads, &failed, 1..) |*thread, *bad, seed| {
        thread.* = try std.Thread.spawn(.{}, Lane.run, .{ a, @as(u8, @intCast(seed)), bad });
    }
    for (threads) |thread| thread.join();
    for (failed) |bad| try t.expect(!bad);
    try t.expect(budget.used() <= size);
    _ = try a.alloc(u8, 5);
    _ = try a.alloc(u8, size);
    passing.deinit();
    try t.expectEqual(0, budget.used());
}
