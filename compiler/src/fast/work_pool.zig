const std = @import("std");
const general = @import("general.zig").general;
const os_fast = @import("os_fast.zig");
const Io = std.Io;
const Thread = std.Thread;
const c = std.c;
const math = std.math;
const testing = std.testing;
const darwin = @import("builtin").os.tag.isDarwin();
const A = std.mem.Allocator;
const Atomic = std.atomic.Value;
/// Source nests deep and each stage recurses over it, see rust/nesting.zig. Only touched pages cost memory.
/// build.zig and compiler/tools/dev/fast.zig give a program's first thread the same.
pub const stack_bytes = 256 * 1024 * 1024;

const sync = @import("sync.zig");
const chase = @import("chase_lev.zig");
pub const ChaseLevDeque = chase.ChaseLevDeque;
pub const Deque = chase.Deque;
pub const CoreScratch = chase.CoreScratch;
pub const WorkStealingScheduler = chase.WorkStealingScheduler;
pub const runDynamicDag = chase.runDynamicDag;

pub const WorkerCtx = struct { worker_id: usize };

// QoS is a scheduling preference. The kernel retains core placement.
fn workerQos(id: usize, fast_count: usize) c.qos_class_t {
    return if (id < fast_count) .USER_INTERACTIVE else .USER_INITIATED;
}

const CallerQos = struct {
    class: if (chase.apple_arm) c.qos_class_t else void,
    priority: c_int,

    fn read() ?CallerQos {
        var old: CallerQos = undefined;
        if (c.pthread_get_qos_class_np(c.pthread_self(), &old.class, &old.priority) != 0) return null;
        return old;
    }

    fn elevate(fast_count: usize) ?CallerQos {
        if (!chase.apple_arm or fast_count == 0) return null;
        const old = read() orelse return null;
        // UNSPECIFIED is not a valid setter argument, so leave opted-out callers alone.
        if (old.class == .UNSPECIFIED or old.class == .USER_INTERACTIVE) return null;
        if (c.pthread_set_qos_class_self_np(workerQos(0, fast_count), 0) != 0) return null;
        return old;
    }

    fn restore(old: CallerQos) void {
        if (chase.apple_arm) _ = c.pthread_set_qos_class_self_np(old.class, old.priority);
    }
};

/// Single synchronous dispatcher. Callbacks must not reenter this pool.
pub const WorkPool = struct {
    allocator: A,
    io: Io,
    /// The caller is one of them.
    workers: usize,
    wait_policy: chase.WaitPolicy,
    fast_count: usize,
    threads: [63]Thread = undefined,
    epoch: Atomic(u32) align(64) = .init(0),
    sleeping_workers: Atomic(u32) align(64) = .init(0),
    completion: sync.Completion align(64) = .{},
    next_idx: Atomic(usize) align(64) = .init(0),
    job: ?Job align(64) = null,
    const Job = struct {
        context: *const anyopaque,
        run: *const fn (*WorkPool, *const anyopaque, *WorkerCtx, usize) void,
        count: usize,
    };

    pub fn init(allocator: A, io: Io, num_threads: usize) !*WorkPool {
        const requested = if (num_threads == 0) Thread.getCpuCount() catch 4 else num_threads;
        const n = math.clamp(requested, 1, 64);
        const self = try allocator.create(WorkPool);
        errdefer allocator.destroy(self);
        self.* = .{
            .allocator = allocator,
            .io = io,
            .workers = n,
            .wait_policy = .detect(),
            .fast_count = @min(n, chase.WaitPolicy.hostValue("hw.perflevel0.physicalcpu")),
        };
        var spawned: usize = 0;
        errdefer self.stop(spawned);
        while (spawned < n - 1) : (spawned += 1) {
            self.threads[spawned] = try Thread.spawn(.{ .stack_size = stack_bytes }, worker, .{ self, spawned + 1 });
        }
        return self;
    }

    fn stop(self: *WorkPool, n: usize) void {
        self.job = null;
        self.publish();
        for (self.threads[0..n]) |thread| thread.join();
    }

    pub fn deinit(self: *WorkPool) void {
        self.stop(self.workers - 1);
        self.allocator.destroy(self);
    }

    pub fn threadCount(self: *const WorkPool) usize {
        return self.workers;
    }

    fn publish(self: *WorkPool) void {
        // Strengthen release/acquire to SC so neither side can miss both announcements.
        _ = self.epoch.fetchAdd(1, .seq_cst);
        if (self.sleeping_workers.load(.seq_cst) > 0) self.io.futexWake(u32, &self.epoch.raw, math.maxInt(u32));
    }

    fn worker(self: *WorkPool, id: usize) void {
        if (chase.apple_arm and self.fast_count > 0) {
            _ = c.pthread_set_qos_class_self_np(workerQos(id, self.fast_count), 0);
        }
        // The first dispatch may precede thread startup.
        var seen: u32 = 0;
        while (true) {
            // Only idle workers use timed waits before parking.
            var spins: usize = 0;
            while (self.wait_policy.loadAcquireWeak(&self.epoch) == seen) : (spins += 1) {
                if (spins == 800) {
                    _ = self.sleeping_workers.fetchAdd(1, .seq_cst);
                    while (self.epoch.load(.seq_cst) == seen) self.io.futexWaitUncancelable(u32, &self.epoch.raw, seen);
                    _ = self.sleeping_workers.fetchSub(1, .seq_cst);
                    break;
                }
                if (spins < 400) std.atomic.spinLoopHint() else self.wait_policy.spinWaitTimed();
            }
            seen = self.epoch.load(.acquire);
            self.execute(self.job orelse return, id);
            self.completion.finish(self.io);
        }
    }

    fn execute(self: *WorkPool, job: Job, id: usize) void {
        var wc = WorkerCtx{ .worker_id = id };
        job.run(self, job.context, &wc, job.count);
    }

    pub fn parallelFor(
        self: *WorkPool,
        count: usize,
        ctx: anytype,
        comptime func: fn (@TypeOf(ctx), usize, *WorkerCtx) void,
    ) void {
        self.dispatch(count, ctx, func, .static);
    }

    pub fn parallelForLpt(
        self: *WorkPool,
        count: usize,
        ctx: anytype,
        comptime func: fn (@TypeOf(ctx), usize, *WorkerCtx) void,
    ) void {
        self.dispatch(count, ctx, func, .lpt);
    }

    pub fn parallelForSteal(
        self: *WorkPool,
        count: usize,
        ctx: anytype,
        comptime func: fn (@TypeOf(ctx), usize, *WorkerCtx) void,
    ) void {
        self.dispatch(count, ctx, func, .steal);
    }

    const Schedule = enum { static, steal, lpt };

    fn dispatch(
        self: *WorkPool,
        count: usize,
        ctx: anytype,
        comptime func: fn (@TypeOf(ctx), usize, *WorkerCtx) void,
        comptime schedule: Schedule,
    ) void {
        if (count == 0) return;
        const n = self.workers;
        if (count == 1 or n == 1) {
            const old = CallerQos.elevate(self.fast_count);
            defer if (old) |q| q.restore();
            var wc = WorkerCtx{ .worker_id = 0 };
            for (0..count) |i| func(ctx, i, &wc);
            return;
        }
        if (schedule != .static) {
            self.next_idx.store(if (schedule == .lpt) @min(count, self.fast_count) else 0, .monotonic);
        }

        const Runner = struct {
            fn run(pool: *WorkPool, raw: *const anyopaque, wc: *WorkerCtx, total: usize) void {
                const arg: *const @TypeOf(ctx) = @ptrCast(@alignCast(raw));
                const workers = pool.workers;
                if (schedule == .static) {
                    const id = wc.worker_id;
                    if (total <= workers) {
                        if (id < total) func(arg.*, id, wc);
                        return;
                    }
                    const base = total / workers;
                    const rem = total % workers;
                    const lo = id * base + @min(id, rem);
                    const hi = lo + base + @as(usize, @intFromBool(id < rem));
                    for (lo..hi) |i| func(arg.*, i, wc);
                    return;
                }
                // Input is longest first. Reserve the head for fast workers
                // before any peer can race for the shared tail.
                if (schedule == .lpt and wc.worker_id < @min(total, pool.fast_count))
                    func(arg.*, wc.worker_id, wc);
                const step: usize = if (schedule == .lpt) 1 else @max(1, total / (workers * 4));
                // Reserve one partial chunk and one failed claim per worker.
                const can_add = step <= (math.maxInt(usize) - total) / (workers + 1);
                while (true) {
                    const start = if (can_add)
                        pool.next_idx.fetchAdd(step, .monotonic)
                    else
                        pool.claimTail(total, step);
                    if (start >= total) return;
                    for (start..@min(total, start +| step)) |i| func(arg.*, i, wc);
                }
            }
        };
        self.runJob(.{ .context = @ptrCast(&ctx), .run = Runner.run, .count = count });
    }

    fn runJob(self: *WorkPool, job: Job) void {
        const old = CallerQos.elevate(self.fast_count);
        defer if (old) |q| q.restore();
        const expected_done = self.workers - 1;
        if (expected_done == 0) return self.execute(job, 0);
        self.job = job;
        self.completion.reset(@intCast(expected_done));
        self.publish();
        self.execute(job, 0);
        self.completion.wait(self.io);
        self.job = null;
    }

    // Avoid wrapping the cursor on the final unsuccessful claims.
    fn claimTail(self: *WorkPool, total: usize, step: usize) usize {
        var i = self.next_idx.load(.monotonic);
        while (i < total) {
            i = self.next_idx.cmpxchgWeak(i, i +| step, .monotonic, .monotonic) orelse return i;
        }
        return total;
    }
};

var shared_pool_mutex: sync.Lock = .{};
var shared_pool_instance: ?*WorkPool = null;
/// The thread that holds the lock. It would wait for itself if it took the lock again.
var shared_pool_holder: Atomic(Thread.Id) = .init(nobody);
const nobody = math.maxInt(Thread.Id);

pub const SharedPoolLease = struct {
    pool: *WorkPool,
    /// `borrowed`: this thread already held the shared pool, and goes on holding it.
    from: enum { own, shared, borrowed },

    pub fn release(self: SharedPoolLease) void {
        switch (self.from) {
            .own => self.pool.deinit(),
            .shared => {
                shared_pool_holder.store(nobody, .monotonic);
                shared_pool_mutex.unlock();
            },
            .borrowed => {},
        }
    }
};

/// Default worker ceiling when `BLAZE_JOBS` is unset, keeping per-lane arena
/// memory and scheduler contention bounded on high-core-count machines.
pub const default_max_jobs: u32 = 16;

pub fn requestedJobs() !?u32 {
    if (@import("builtin").is_test) return 2;
    const value = os_fast.envVar("BLAZE_JOBS") orelse return null;
    const n = std.fmt.parseInt(u32, value, 10) catch return error.InvalidBlazeJobs;
    if (n == 0 or n > 64) return error.InvalidBlazeJobs;
    return n;
}

pub fn boundedDefaultJobs(cpus: usize) u32 {
    return @intCast(math.clamp(cpus, @as(usize, 1), @as(usize, default_max_jobs)));
}

pub fn defaultJobs() !u32 {
    return try requestedJobs() orelse boundedDefaultJobs(try Thread.getCpuCount());
}

/// Acquires the process-wide pool (at most six cores) or a temporary pool
/// when `jobs != 0`. A caller may acquire it again except inside a job.
pub fn acquirePool(io: Io, jobs: u32) !SharedPoolLease {
    if (jobs != 0) {
        return .{
            .pool = try WorkPool.init(general, io, jobs),
            .from = .own,
        };
    }
    const parking = Io.Threaded.global_single_threaded.io();
    const me = Thread.getCurrentId();
    // Only this thread ever stores its own id, so a match cannot be stale.
    if (shared_pool_holder.load(.monotonic) == me) {
        const pool = shared_pool_instance.?;
        return if (pool.job != null) error.SharedPoolBusy else .{ .pool = pool, .from = .borrowed };
    }
    shared_pool_mutex.lock();
    errdefer shared_pool_mutex.unlock();
    if (shared_pool_instance == null) {
        const cpus = try requestedJobs() orelse Thread.getCpuCount() catch 4;
        shared_pool_instance = try WorkPool.init(general, parking, @min(6, cpus));
    }
    shared_pool_holder.store(me, .monotonic);
    return .{ .pool = shared_pool_instance.?, .from = .shared };
}

pub fn acquireSharedPool() !SharedPoolLease {
    return acquirePool(Io.Threaded.global_single_threaded.io(), 0);
}

pub const MappedFile = struct {
    data: []const u8,
    mapping: if (darwin) []align(std.heap.page_size_min) const u8 else Io.File.MemoryMap,

    pub fn deinit(self: *MappedFile) void {
        if (self.data.len != 0) {
            if (darwin) os_fast.munmap(self.mapping) else self.mapping.destroy(Io.Threaded.global_single_threaded.io());
        }
        self.data = "";
    }
};

pub fn readFileMmap(path: []const u8) !MappedFile {
    const io = Io.Threaded.global_single_threaded.io();
    const file = if (darwin)
        try std.posix.openat(std.posix.AT.FDCWD, path, .{ .ACCMODE = .RDONLY, .CLOEXEC = true }, 0)
    else
        try Io.Dir.cwd().openFile(io, path, .{});
    defer if (darwin) {
        _ = c.close(file);
    } else file.close(io);
    const size = if (darwin) blk: {
        var st: c.Stat = undefined;
        while (c.fstat(file, &st) != 0) {
            if (c.errno(-1) != .INTR) return error.StatFailed;
        }
        if (!c.S.ISREG(st.mode)) return error.NotRegularFile;
        break :blk st.size;
    } else blk: {
        const st = try file.stat(io);
        if (st.kind != .file) return error.NotRegularFile;
        break :blk st.size;
    };
    const len = math.cast(usize, size) orelse return error.FileTooBig;
    if (len == 0) return .{ .data = "", .mapping = undefined };
    const map = if (darwin)
        try os_fast.mmap(null, len, .{ .READ = true }, .{ .TYPE = .PRIVATE }, file, 0)
    else
        try file.createMemoryMap(io, .{ .len = len, .protection = .{ .read = true, .write = false } });
    return .{ .data = if (darwin) map else map.memory, .mapping = map };
}

test "LPT reserves longest jobs for perflevel0 workers and applies 6+12 QoS" {
    const Batch = struct {
        owners: [37]usize = @splat(99),
        classes: [18]?CallerQos = @splat(null),

        fn record(batch: *@This(), i: usize, wc: *WorkerCtx) void {
            batch.owners[i] = wc.worker_id;
        }

        fn inspect(batch: *@This(), i: usize, _: *WorkerCtx) void {
            batch.classes[i] = CallerQos.read();
        }
    };
    var batch: Batch = .{};
    const team = try WorkPool.init(testing.allocator, testing.io, 18);
    defer team.deinit();
    if (chase.apple_arm and team.fast_count != 0) {
        const before = CallerQos.read() orelse return error.MissingQos;
        team.parallelFor(18, &batch, Batch.inspect);
        try testing.expectEqual(before, CallerQos.read() orelse return error.MissingQos);
        for (batch.classes, 0..) |value, id| {
            if (id == 0 and before.class == .UNSPECIFIED) continue;
            try testing.expectEqual(workerQos(id, team.fast_count), (value orelse return error.MissingQos).class);
        }
    }
    team.parallelForLpt(batch.owners.len, &batch, Batch.record);
    for (batch.owners, 0..) |id, i| {
        try testing.expect(id < team.threadCount());
        if (i < team.fast_count) try testing.expectEqual(i, id);
    }
}

test "work_pool: the holder of the shared pool borrows it again, but not inside a job" {
    const t = testing;
    const Job = struct {
        fn nested(seen: *Atomic(u32), _: usize, wc: *WorkerCtx) void {
            // Only the caller's thread holds the lease. Another would wait until it is released.
            if (wc.worker_id != 0) return;
            if (acquireSharedPool()) |lease| {
                lease.release();
            } else |err| if (err == error.SharedPoolBusy) {
                _ = seen.fetchAdd(1, .monotonic);
            }
        }
    };
    const outer = try acquireSharedPool();
    for (0..2) |_| {
        const inner = try acquireSharedPool();
        defer inner.release();
        try t.expectEqual(outer.pool, inner.pool);
    }
    var busy: Atomic(u32) = .init(0);
    const n = outer.pool.threadCount();
    outer.pool.parallelFor(n, &busy, Job.nested);
    if (n > 1) try t.expectEqual(1, busy.load(.monotonic));
    outer.release();
    const again = try acquireSharedPool();
    defer again.release();
    try t.expectEqual(.shared, again.from);
}

test "work_pool: boundedDefaultJobs clamps high core counts to default_max_jobs" {
    try testing.expectEqual(@as(u32, 1), boundedDefaultJobs(0));
    try testing.expectEqual(@as(u32, 1), boundedDefaultJobs(1));
    try testing.expectEqual(@as(u32, 8), boundedDefaultJobs(8));
    try testing.expectEqual(default_max_jobs, boundedDefaultJobs(default_max_jobs));
    try testing.expectEqual(default_max_jobs, boundedDefaultJobs(84));
    try testing.expectEqual(default_max_jobs, boundedDefaultJobs(256));
    try testing.expectEqual(@as(u32, 2), try defaultJobs());
}
