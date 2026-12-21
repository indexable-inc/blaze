//! One producer (demand resolution is serialized by the engine), one
//! consumer. The consumer retains its ticket until publication, so even
//! in-flight duplicates cost no additional slot or compiler work.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ir/ssa.zig");
const Engine = @import("demand.zig").LazyJitEngine;
const Atomic = std.atomic.Value;
const FnId = ssa.FnId;
const parking = std.Io.Threaded.global_single_threaded.io();

const Ring = struct {
    const capacity = 64;
    ids: [capacity]FnId = undefined,
    read: Atomic(u32) align(128) = .init(0),
    write: Atomic(u32) align(128) = .init(0),

    fn push(q: *Ring, id: FnId) bool {
        const end = q.write.load(.monotonic);
        var i = q.read.load(.acquire);
        if (end -% i == capacity) return false;
        // Only this producer overwrites cells. A concurrent pop can
        // make this scan conservative, but can never change an ID.
        while (i != end) : (i +%= 1) {
            if (q.ids[i % capacity] == id) return false;
        }
        q.ids[end % capacity] = id;
        q.write.store(end +% 1, .release);
        return true;
    }

    fn peek(q: *Ring) ?FnId {
        const i = q.read.load(.monotonic);
        return if (i == q.write.load(.acquire)) null else q.ids[i % capacity];
    }

    fn finish(q: *Ring) void {
        q.read.store(q.read.load(.monotonic) +% 1, .release);
    }
};

pub const SpeculativeJit = struct {
    queue: Ring = .{},
    stop: Atomic(bool) = .init(false),
    epoch: Atomic(u32) = .init(0),
    thread: ?std.Thread = null,

    // Lifecycle and enqueue are producer-owned. The engine stays pinned
    // until join; no worker allocation borrows foreground scratch space.
    pub fn start(self: *SpeculativeJit, engine: *Engine) !void {
        std.debug.assert(self.thread == null);
        self.stop.store(false, .release);
        self.thread = try std.Thread.spawn(.{}, run, .{ self, engine });
    }

    fn signal(self: *SpeculativeJit) void {
        _ = self.epoch.fetchAdd(1, .release);
        parking.futexWake(u32, &self.epoch.raw, 1);
    }

    pub fn enqueue(self: *SpeculativeJit, id: FnId) void {
        if (self.queue.push(id)) self.signal();
    }

    pub fn deinit(self: *SpeculativeJit) void {
        const thread = self.thread orelse return;
        self.stop.store(true, .release);
        self.signal();
        thread.join();
        self.thread = null;
        self.queue = .{};
    }

    fn run(self: *SpeculativeJit, engine: *Engine) void {
        if (builtin.os.tag == .macos) {
            const result = std.c.pthread_set_qos_class_self_np(.UTILITY, 0);
            if (result != 0) {
                std.log.warn("speculative JIT QoS failed ({d})", .{result});
                return;
            }
        }
        while (true) {
            const seen = self.epoch.load(.acquire);
            if (self.stop.load(.acquire)) return;
            const id = self.queue.peek() orelse {
                parking.futexWaitUncancelable(u32, &self.epoch.raw, seen);
                continue;
            };
            defer self.queue.finish();
            engine.speculate(id) catch |err| {
                std.log.warn("speculative JIT function {d}: {s}", .{ id, @errorName(err) });
            };
        }
    }
};

test "speculative_jit ring coalesces pending and in-flight IDs across wrap and drops overflow" {
    var q: Ring = .{};
    q.read.raw = std.math.maxInt(u32) - 10;
    q.write.raw = q.read.raw;
    for (0..64) |id| {
        try std.testing.expect(q.push(@intCast(id)));
        try std.testing.expect(!q.push(0));
    }
    try std.testing.expect(!q.push(64));
    for (0..64) |id| {
        try std.testing.expectEqual(id, q.peek().?);
        q.finish();
    }
    try std.testing.expect(q.peek() == null);
    try std.testing.expect(q.push(0));
}

test "speculative_jit publishes and persists a direct callee before first ARM64 invocation" {
    if (!@import("../codegen/jit.zig").Lazy.supported_host) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const a = t.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    for (0..2) |id| {
        var b = try ssa.SsaBuilder.init(a, if (id == 0) "caller" else "inc", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const x = try b.param(0);
        try b.ret(if (id == 0) try b.call(1, .u64, &.{x}) else try b.add(x, try b.constU64(1)));
        _ = try module.addFunction(a, try b.finish());
    }
    var engine: Engine = undefined;
    try engine.initCached(a, &module, 0, .{ .dir = dir.dir, .io = t.io });
    defer engine.deinit();
    const stub = engine.table.slots[1];
    engine.beginCall();
    defer engine.endCall();
    _ = try engine.promote(0);
    for (0..2000) |_| {
        if (@atomicLoad(usize, &engine.table.slots[1], .acquire) != stub) break;
        try std.Io.sleep(t.io, .fromMilliseconds(1), .awake);
    } else return error.SpeculationTimedOut;
    {
        while (!engine.lock.tryLock()) std.atomic.spinLoopHint();
        defer engine.lock.unlock();
        try t.expectEqual(3, engine.table.spans[1].version);
        try t.expectEqual(1, engine.promotions);
        var scratch = std.heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        const key = try engine.compiledKey(a, 1);
        const entry = try engine.cache.?.loadFn(scratch.allocator(), key) orelse return error.MissingImage;
        try t.expectEqual(1, entry.opt_tier);
        try t.expectEqual(engine.table.spans[1].byte_len, entry.words.len * 4);
    }
    try t.expectEqual(42, try engine.table.call1(1, 41));
    try t.expectEqual(43, try engine.table.call1(0, 42));
    try t.expectEqual(1, engine.backend.count);
}
