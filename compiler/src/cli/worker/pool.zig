//! A worker retains its globals and OS state between tests. Each lane
//! claims the next unstarted test. The reporter consumes slots in order.
const std = @import("std");
const Test = @import("../../sema/lower.zig").LoweredTest;
const Status = @import("../../report/mod.zig").TestStatus;
const Session = @import("client.zig").Session;
const Completion = @import("../../fast/sync.zig").Completion;
const now = @import("../../accel/platform.zig").now;

pub const Result = struct { status: Status, duration_ms: f64 };
const Slot = struct {
    ready: Completion = .{},
    result: anyerror!Result = undefined,
};
pub const Options = struct {
    io: std.Io,
    jobs: u32,
    timeout_ms: u32,
    argc: u64,
    argv_ptr: u64,
    climb_progress: bool = false,
};
pub const Pool = struct {
    opts: Options,
    tests: []const Test,
    bytes: []const u8,
    slots: []Slot,
    threads: []std.Thread,
    cursor: std.atomic.Value(usize) = .init(0),

    // All storage belongs to the caller's suite arena.
    pub fn start(a: std.mem.Allocator, code: *const @import("../../codegen/aarch64.zig").CompiledModule, tests: []const Test, opts: Options) !*Pool {
        const ids = try a.alloc(u32, tests.len);
        const slots = try a.alloc(Slot, tests.len);
        var count: usize = 0;
        for (tests, ids, slots) |t, *id, *slot| {
            id.* = t.fn_id;
            slot.* = .{};
            if (!t.ignored) {
                count += 1;
                slot.ready.reset(1);
            }
        }
        const limit = if (opts.jobs == 0) @min(try std.Thread.getCpuCount(), 6) else opts.jobs;
        const threads = try a.alloc(std.Thread, @min(count, limit));
        const self = try a.create(Pool);
        self.* = .{ .opts = opts, .tests = tests, .slots = slots, .threads = threads[0..0], .bytes = if (count == 0) "" else try @import("image.zig").encode(a, code, ids, opts.argc, opts.argv_ptr) };
        errdefer self.stop();
        for (threads) |*thread| {
            thread.* = try std.Thread.spawn(.{}, lane, .{self});
            self.threads.len += 1;
        }
        return self;
    }
    pub fn stop(self: *Pool) void {
        self.cursor.store(self.tests.len, .monotonic);
        for (self.threads) |t| t.join();
    }
    pub fn get(self: *Pool, index: usize) !Result {
        const slot = &self.slots[index];
        slot.ready.wait(self.opts.io);
        return slot.result;
    }
    fn lane(self: *Pool) void {
        var session: Session = .{};
        defer session.close();
        while (true) {
            const i = self.cursor.fetchAdd(1, .monotonic);
            if (i >= self.tests.len) return;
            if (self.tests[i].ignored) continue;
            const slot = &self.slots[i];
            slot.result = self.execute(&session, i);
            slot.ready.finish(self.opts.io);
            if (slot.result) |_| {} else |_| session.close();
        }
    }
    fn execute(self: *Pool, session: *Session, i: usize) !Result {
        if (self.opts.climb_progress) try std.Io.File.stderr().writeStreamingAll(self.opts.io, @import("../../climb/mod.zig").test_start);
        const start_ns = now();
        const status = try session.run(self.bytes, @intCast(i), self.tests[i].should_panic, self.opts.timeout_ms);
        return .{ .status = status, .duration_ms = @as(f64, @floatFromInt(now() - start_ns)) / 1e6 };
    }
};
