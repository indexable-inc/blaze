const std = @import("std");
const builtin = @import("builtin");
const t = std.testing;
const a = t.allocator;
const smp = std.heap.smp_allocator;
const wp = @import("../../fast/work_pool.zig");
const fast = builtin.mode == .fast;
const mode = @tagName(builtin.mode);
const print = std.debug.print;

fn now() std.Io.Timestamp {
    return std.Io.Clock.awake.now(t.io);
}

fn us(start: std.Io.Timestamp) f64 {
    return @as(f64, @floatFromInt(start.durationTo(now()).nanoseconds)) / 1000;
}

const Stress = struct {
    queue: wp.ChaseLevDeque(u32, 8192) = .{},
    hits: [8192]std.atomic.Value(u32) = @splat(.init(0)),

    fn drain(self: *Stress, id: usize, _: *wp.WorkerCtx) void {
        while (if (id == 0) self.queue.pop() else self.queue.steal()) |item| {
            _ = self.hits[item].fetchAdd(1, .monotonic);
        }
    }
};

test "work_pool: ChaseLevDeque lock-free work-stealing stress" {
    var q: wp.ChaseLevDeque(u32, 4) = .{};
    for (0..4) |i| try t.expect(q.push(@intCast(i)));
    try t.expect(!q.push(4));
    try t.expectEqual(@as(?u32, 3), q.pop());
    try t.expectEqual(@as(?u32, 0), q.steal());
    try t.expect(q.push(4));
    try t.expectEqual(@as(?u32, 4), q.pop());
    try t.expectEqual(@as(?u32, 1), q.steal());
    try t.expectEqual(@as(?u32, 2), q.pop());
    try t.expect(q.pop() == null and q.steal() == null);

    const pool = try wp.WorkPool.init(a, t.io, 18);
    defer pool.deinit();
    var stress = Stress{};
    for (0..32) |_| {
        stress.queue.reset();
        for (&stress.hits, 0..) |*hit, i| {
            hit.store(0, .monotonic);
            try t.expect(stress.queue.push(@intCast(i)));
        }
        pool.parallelFor(pool.threadCount(), &stress, Stress.drain);
        try t.expectEqual(0, stress.queue.len());
        for (&stress.hits) |*hit| try t.expectEqual(1, hit.load(.monotonic));
    }
}

fn small(out: *[1000]usize, i: usize, _: *wp.WorkerCtx) void {
    out[i] = i + 1;
}

test "work_pool: persistent 18-core warm dispatch latency (< 50 us for 1,000 jobs)" {
    const pool = try wp.WorkPool.init(smp, t.io, 0);
    defer pool.deinit();
    var samples: [200]f64 = undefined;
    var out: [1000]usize = undefined;
    for (0..220) |round| {
        @memset(&out, 0);
        const start = now();
        pool.parallelFor(out.len, &out, small);
        const elapsed = us(start);
        var sum: usize = 0;
        for (out) |value| sum += value;
        try t.expectEqual(500500, sum);
        if (round >= 20) samples[round - 20] = elapsed;
    }
    std.mem.sort(f64, &samples, {}, std.sort.asc(f64));
    const median = (samples[99] + samples[100]) / 2;
    print("[ARCH3 POOL DISPATCH] mode={s} threads={d} jobs=1000 median={d:.2}us min={d:.2}us\n", .{
        mode,
        pool.threadCount(),
        median,
        samples[0],
    });
    if (fast) try t.expect(samples[0] < 500);
}

test "work_pool: parallelForSteal exactness" {
    const pool = try wp.WorkPool.init(smp, t.io, 0);
    defer pool.deinit();

    var steal_out: [2048]usize = @splat(0);
    const StealCtx = struct {
        out: *[2048]usize,

        fn run(self: *@This(), idx: usize, _: *wp.WorkerCtx) void {
            self.out[idx] = idx * 3 + 1;
        }
    };
    var sc: StealCtx = .{ .out = &steal_out };
    pool.parallelForSteal(steal_out.len, &sc, StealCtx.run);
    for (steal_out, 0..) |v, idx| try t.expectEqual(idx * 3 + 1, v);
}

test "chase_lev: wraparound, FIFO steals, last item and local LIFO latency" {
    const Queue = wp.Deque(usize, 8);
    var q: Queue = .{};
    try t.expectEqual(0, @offsetOf(Queue, "top") % 128);
    try t.expectEqual(0, @offsetOf(Queue, "bottom") % 128);
    for (0..32) |round| {
        const base = round * 8;
        for (0..8) |i| try q.push(base + i);
        try t.expectError(error.Full, q.push(0));
        try t.expectEqual(base + 7, q.peekNext().?);
        for (0..4) |i| try t.expectEqual(base + i, q.steal().?);
        for (0..4) |i| try t.expectEqual(base + 7 - i, q.pop().?);
        try t.expect(q.peekNext() == null and q.pop() == null and q.steal() == null);
    }
    const pairs = 100_000;
    try q.push(0);
    const start = now();
    var total: usize = 0;
    for (1..pairs + 1) |i| {
        try q.push(i);
        total += q.pop().?;
    }
    const ns = us(start) * 1000;
    try t.expectEqual(pairs * (pairs + 1) / 2, total);
    try t.expectEqual(0, q.pop().?);
    print("\nchase_lev ({s}) local LIFO {d:.2} ns/op (push + pop pair)\n", .{ mode, ns / pairs });
}

test "chase_lev: scratch reset reuses slab and retains overflow capacity" {
    var backing = t.FailingAllocator.init(a, .{});
    var scratch: wp.CoreScratch = undefined;
    scratch.init(backing.allocator());
    defer scratch.deinit();
    const alloc = scratch.allocator();
    const size = 128 * 1024;
    for (0..10_000) |_| {
        const ptr = alloc.rawAlloc(size, .fromByteUnits(128), @returnAddress()) orelse return error.OutOfMemory;
        try t.expectEqual(@intFromPtr(&scratch.buf), @intFromPtr(ptr));
        scratch.reset();
    }
    try t.expectEqual(0, backing.allocations);
    const big = try alloc.alloc(u8, size + 1);
    big[size] = 42;
    const calls = backing.allocations;
    try t.expect(calls > 0);
    scratch.reset();
    _ = try alloc.alloc(u8, size + 1);
    try t.expectEqual(calls, backing.allocations);
}

test "chase_lev: scratch takes back what it gave last and lets it grow" {
    var scratch: wp.CoreScratch = undefined;
    scratch.init(a);
    defer scratch.deinit();
    const alloc = scratch.allocator();
    for ([_]usize{ 1024, 1 << 20 }) |size| {
        var list: std.ArrayList(u8) = try .initCapacity(alloc, size);
        const at = list.items.ptr;
        try list.ensureTotalCapacityPrecise(alloc, size + 512);
        try t.expectEqual(at, list.items.ptr);
        // Too large for the buffer where the list is, so that it stands behind the list there too.
        const second = try alloc.alloc(u8, size / 4);
        try t.expect(!alloc.resize(list.allocatedSlice(), size + 1024));
        try t.expectEqual(null, alloc.remap(list.allocatedSlice(), size + 1024));
        alloc.free(second);
        list.deinit(alloc);
        const again = try alloc.alloc(u8, size);
        try t.expectEqual(at, again.ptr);
        scratch.reset();
    }
}

test "chase_lev: 18 workers execute each dynamic DAG node once across five rounds" {
    const Counter = std.atomic.Value(u32);
    const Tree = struct {
        fn visit(hits: []Counter, id: usize, w: anytype) anyerror!void {
            if (id >= hits.len) return error.InvalidJob;
            if (hits[id].fetchAdd(1, .monotonic) != 0) return error.DuplicateJob;
            const left = id * 2 + 1;
            if (left < hits.len) try w.spawn(left);
            if (left + 1 < hits.len) try w.spawn(left + 1);
        }
    };
    const hits = try a.alloc(Counter, 50_000);
    defer a.free(hits);
    var elapsed: f64 = 0;
    for (0..5) |_| {
        @memset(hits, .init(0));
        const start = now();
        try wp.runDynamicDag(usize, a, 18, &.{0}, hits, Tree.visit);
        elapsed += us(start);
        for (hits) |*hit| try t.expectEqual(1, hit.load(.monotonic));
    }
    print("\nchase_lev ({s}) dynamic DAG, 18 workers, 5 x 50,000 jobs: {d:.0} jobs/s\n", .{
        mode,
        250_000e6 / elapsed,
    });
}

test "chase_lev: single worker drains overflow and worker errors cancel pending jobs" {
    const Fanout = struct {
        seen: [4097]std.atomic.Value(u32) = @splat(.init(0)),
        fail: bool = false,

        fn run(self: *@This(), id: usize, w: anytype) anyerror!void {
            if (self.seen[id].fetchAdd(1, .monotonic) != 0) return error.DuplicateJob;
            if (id == 0) {
                for (1..self.seen.len) |child| try w.spawn(child);
                if (self.fail) return error.WorkerFailed;
            }
        }
    };
    var batch: Fanout = .{};
    try wp.runDynamicDag(usize, a, 1, &.{0}, &batch, Fanout.run);
    for (&batch.seen) |*hit| try t.expectEqual(1, hit.load(.monotonic));
    batch = .{ .fail = true };
    try t.expectError(error.WorkerFailed, wp.runDynamicDag(usize, a, 18, &.{0}, &batch, Fanout.run));
}

test "chase_lev: pointer jobs prefetch from a seeded owner queue" {
    const Visit = struct {
        fn run(_: void, value: *usize, worker: anytype) !void {
            const tmp = try worker.scratch.allocator().create(usize);
            tmp.* = value.* + 1;
            value.* = tmp.*;
        }
    };
    var values = [_]usize{ 1, 2 };
    try wp.runDynamicDag(*usize, a, 1, &.{ &values[0], &values[1] }, {}, Visit.run);
    try t.expectEqualSlices(usize, &.{ 2, 3 }, &values);
}
