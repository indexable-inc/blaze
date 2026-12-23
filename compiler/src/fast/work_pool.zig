const std = @import("std");
const general = @import("general.zig").general;
const darwin = @import("builtin").os.tag.isDarwin();
const A = std.mem.Allocator;
const Atomic = std.atomic.Value;
/// Source nests deep and each stage recurses over it, see rust/nesting.zig. Only touched pages cost memory.
/// build.zig and compiler/tools/dev/fast.zig give a program's first thread the same.
pub const stack_bytes = 256 * 1024 * 1024;
pub const DEFAULT_ARENA_BYTES: usize = 4 * 1024 * 1024;

pub const BumpArena = struct {
    buf: []align(64) u8,
    offset: usize = 0,
    pub fn init(allocator: A, capacity: usize) !BumpArena {
        return .{ .buf = try allocator.alignedAlloc(u8, .fromByteUnits(64), capacity) };
    }
    pub fn deinit(self: *BumpArena, allocator: A) void {
        allocator.free(self.buf);
        self.* = undefined;
    }
    pub inline fn reset(self: *BumpArena) void {
        self.offset = 0;
    }
    pub inline fn alloc(self: *BumpArena, comptime T: type, count: usize) error{OutOfMemory}![]T {
        const len = std.math.mul(usize, count, @sizeOf(T)) catch return error.OutOfMemory;
        const bytes = try self.allocBytes(len, @alignOf(T));
        const ptr: [*]T = @ptrCast(bytes.ptr);
        return ptr[0..count];
    }
    pub inline fn allocBytes(self: *BumpArena, len: usize, comptime alignment: usize) error{OutOfMemory}![]align(alignment) u8 {
        const pad = (0 -% @intFromPtr(self.buf.ptr + self.offset)) & (alignment - 1);
        if (pad > self.remaining() or len > self.remaining() - pad) return error.OutOfMemory;
        const start = self.offset + pad;
        self.offset = start + len;
        return @alignCast(self.buf[start..self.offset]);
    }
    pub inline fn used(self: *const BumpArena) usize {
        return self.offset;
    }
    pub inline fn remaining(self: *const BumpArena) usize {
        return self.buf.len - self.offset;
    }
};

const sync = @import("sync.zig");
const chase = @import("chase_lev.zig");
pub const ChaseLevDeque = chase.ChaseLevDeque;
pub const Deque = chase.Deque;
pub const CoreScratch = chase.CoreScratch;
pub const WorkStealingScheduler = chase.WorkStealingScheduler;
pub const runDynamicDag = chase.runDynamicDag;

pub const WorkerCtx = struct { worker_id: usize, arena: *BumpArena };
const WorkerSlot = struct {
    arena: BumpArena align(64),
};

// QoS is a scheduling preference. The kernel retains core placement.
fn workerQos(id: usize, fast_count: usize) std.c.qos_class_t {
    return if (id < fast_count) .USER_INTERACTIVE else .USER_INITIATED;
}

const CallerQos = struct {
    class: if (chase.apple_arm) std.c.qos_class_t else void,
    priority: c_int,

    fn read() ?CallerQos {
        var old: CallerQos = undefined;
        if (std.c.pthread_get_qos_class_np(std.c.pthread_self(), &old.class, &old.priority) != 0) return null;
        return old;
    }

    fn elevate(fast_count: usize) ?CallerQos {
        if (!chase.apple_arm or fast_count == 0) return null;
        const old = read() orelse return null;
        // UNSPECIFIED is not a valid setter argument, so leave opted-out callers alone.
        if (old.class == .UNSPECIFIED or old.class == .USER_INTERACTIVE) return null;
        if (std.c.pthread_set_qos_class_self_np(workerQos(0, fast_count), 0) != 0) return null;
        return old;
    }

    fn restore(old: CallerQos) void {
        if (chase.apple_arm) _ = std.c.pthread_set_qos_class_self_np(old.class, old.priority);
    }
};

/// Single synchronous dispatcher. Callbacks must not reenter this pool.
pub const WorkPool = struct {
    allocator: A,
    io: std.Io,
    slots: []WorkerSlot,
    wait_policy: chase.WaitPolicy,
    fast_count: usize,
    threads: [63]std.Thread = undefined,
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

    pub fn init(allocator: A, io: std.Io, num_threads: usize) !*WorkPool {
        return initWithArena(allocator, io, num_threads, DEFAULT_ARENA_BYTES);
    }

    /// Set arena_bytes to zero when callbacks provide their own scratch storage.
    pub fn initWithArena(allocator: A, io: std.Io, num_threads: usize, arena_bytes: usize) !*WorkPool {
        const requested = if (num_threads == 0) std.Thread.getCpuCount() catch 4 else num_threads;
        const n = std.math.clamp(requested, 1, 64);
        const self = try allocator.create(WorkPool);
        errdefer allocator.destroy(self);
        const slots = try allocator.alloc(WorkerSlot, n);
        errdefer allocator.free(slots);
        self.* = .{ .allocator = allocator, .io = io, .slots = slots, .wait_policy = .detect(), .fast_count = @min(n, chase.WaitPolicy.hostValue("hw.perflevel0.physicalcpu")) };
        var ready: usize = 0;
        errdefer for (slots[0..ready]) |*s| s.arena.deinit(allocator);
        for (slots) |*s| {
            s.* = .{ .arena = try BumpArena.init(allocator, arena_bytes) };
            ready += 1;
        }
        var spawned: usize = 0;
        errdefer self.stop(spawned);
        while (spawned < n - 1) : (spawned += 1) {
            self.threads[spawned] = try std.Thread.spawn(.{ .stack_size = stack_bytes }, worker, .{ self, spawned + 1 });
        }
        return self;
    }
    fn stop(self: *WorkPool, n: usize) void {
        self.job = null;
        self.publish();
        for (self.threads[0..n]) |thread| thread.join();
    }
    pub fn deinit(self: *WorkPool) void {
        self.stop(self.slots.len - 1);
        const allocator = self.allocator;
        for (self.slots) |*s| s.arena.deinit(allocator);
        allocator.free(self.slots);
        allocator.destroy(self);
    }
    pub fn threadCount(self: *const WorkPool) usize {
        return self.slots.len;
    }
    pub fn resetAllArenas(self: *WorkPool) void {
        for (self.slots) |*s| s.arena.reset();
    }
    fn publish(self: *WorkPool) void {
        // Strengthen release/acquire to SC so neither side can miss both announcements.
        _ = self.epoch.fetchAdd(1, .seq_cst);
        if (self.sleeping_workers.load(.seq_cst) > 0) self.io.futexWake(u32, &self.epoch.raw, std.math.maxInt(u32));
    }
    fn worker(self: *WorkPool, id: usize) void {
        if (chase.apple_arm and self.fast_count > 0) _ = std.c.pthread_set_qos_class_self_np(workerQos(id, self.fast_count), 0);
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
        var wc = WorkerCtx{ .worker_id = id, .arena = &self.slots[id].arena };
        job.run(self, job.context, &wc, job.count);
    }

    pub fn parallelFor(self: *WorkPool, count: usize, ctx: anytype, comptime func: fn (@TypeOf(ctx), usize, *WorkerCtx) void) void {
        self.dispatch(count, ctx, func, .static);
    }
    pub fn parallelForLpt(self: *WorkPool, count: usize, ctx: anytype, comptime func: fn (@TypeOf(ctx), usize, *WorkerCtx) void) void {
        self.dispatch(count, ctx, func, .lpt);
    }
    pub fn parallelForSteal(self: *WorkPool, count: usize, ctx: anytype, comptime func: fn (@TypeOf(ctx), usize, *WorkerCtx) void) void {
        self.dispatch(count, ctx, func, .steal);
    }

    /// A single-thread pool performs both roles in order.
    pub fn dispatchSplit(self: *WorkPool, ctx: anytype, comptime worker0_fn: fn (@TypeOf(ctx), *WorkerCtx) void, comptime peer_fn: fn (@TypeOf(ctx), usize, usize, *WorkerCtx) void) void {
        const Runner = struct {
            fn run(_: *WorkPool, raw: *const anyopaque, wc: *WorkerCtx, peers: usize) void {
                const arg: *const @TypeOf(ctx) = @ptrCast(@alignCast(raw));
                if (wc.worker_id == 0) {
                    worker0_fn(arg.*, wc);
                    if (peers == 0) peer_fn(arg.*, 0, 1, wc);
                } else peer_fn(arg.*, wc.worker_id - 1, peers, wc);
            }
        };
        self.runJob(.{ .context = @ptrCast(&ctx), .run = Runner.run, .count = self.slots.len - 1 });
    }

    const Schedule = enum { static, steal, lpt };

    fn dispatch(self: *WorkPool, count: usize, ctx: anytype, comptime func: fn (@TypeOf(ctx), usize, *WorkerCtx) void, comptime schedule: Schedule) void {
        if (count == 0) return;
        const n = self.slots.len;
        if (count == 1 or n == 1) {
            const old = CallerQos.elevate(self.fast_count);
            defer if (old) |q| q.restore();
            var wc = WorkerCtx{ .worker_id = 0, .arena = &self.slots[0].arena };
            for (0..count) |i| func(ctx, i, &wc);
            return;
        }
        if (schedule != .static) self.next_idx.store(if (schedule == .lpt) @min(count, self.fast_count) else 0, .monotonic);

        const Runner = struct {
            fn run(pool: *WorkPool, raw: *const anyopaque, wc: *WorkerCtx, total: usize) void {
                const arg: *const @TypeOf(ctx) = @ptrCast(@alignCast(raw));
                const workers = pool.slots.len;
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
                const can_add = step <= (std.math.maxInt(usize) - total) / (workers + 1);
                while (true) {
                    const start = if (can_add) pool.next_idx.fetchAdd(step, .monotonic) else pool.claimTail(total, step);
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
        const expected_done = self.slots.len - 1;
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
var shared_pool_holder: Atomic(std.Thread.Id) = .init(nobody);
const nobody = std.math.maxInt(std.Thread.Id);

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

pub fn requestedJobs() !?u32 {
    if (@import("builtin").is_test) return 2;
    const value = @import("os_fast.zig").envVar("BLAZE_JOBS") orelse return null;
    const n = std.fmt.parseInt(u32, value, 10) catch return error.InvalidBlazeJobs;
    if (n == 0 or n > 64) return error.InvalidBlazeJobs;
    return n;
}

/// Acquires the process-wide pool (at most six cores) or a temporary pool
/// when `jobs != 0`. A caller may acquire it again except inside a job.
pub fn acquirePool(io: std.Io, jobs: u32) !SharedPoolLease {
    if (jobs != 0) {
        return .{
            .pool = try WorkPool.initWithArena(general, io, jobs, 0),
            .from = .own,
        };
    }
    const parking = std.Io.Threaded.global_single_threaded.io();
    const me = std.Thread.getCurrentId();
    // Only this thread ever stores its own id, so a match cannot be stale.
    if (shared_pool_holder.load(.monotonic) == me) {
        const pool = shared_pool_instance.?;
        return if (pool.job != null) error.SharedPoolBusy else .{ .pool = pool, .from = .borrowed };
    }
    shared_pool_mutex.lock();
    errdefer shared_pool_mutex.unlock();
    if (shared_pool_instance == null) {
        const cpus = try requestedJobs() orelse std.Thread.getCpuCount() catch 4;
        shared_pool_instance = try WorkPool.initWithArena(general, parking, @min(6, cpus), 0);
    }
    shared_pool_holder.store(me, .monotonic);
    return .{ .pool = shared_pool_instance.?, .from = .shared };
}

pub fn acquireSharedPool() !SharedPoolLease {
    return acquirePool(std.Io.Threaded.global_single_threaded.io(), 0);
}

pub const MappedFile = struct {
    data: []const u8,
    mapping: if (darwin) []align(std.heap.page_size_min) const u8 else std.Io.File.MemoryMap = undefined,
    backing: Backing = .empty,
    pub const Backing = enum { empty, mmap, arena, heap };
    pub fn deinit(self: *MappedFile, allocator: A) void {
        switch (self.backing) {
            .mmap => if (darwin) @import("os_fast.zig").munmap(self.mapping) else self.mapping.destroy(std.Io.Threaded.global_single_threaded.io()),
            .heap => allocator.free(self.data),
            .empty, .arena => {},
        }
        self.* = .{ .data = "" };
    }
};
pub const ReadMode = enum { mmap, pread_arena, auto };

pub fn readFileMmap(path: []const u8) !MappedFile {
    return readFile(path, .mmap, null, null);
}
pub fn readFilePreadArena(path: []const u8, arena: *BumpArena, fallback_alloc: A) !MappedFile {
    return readFile(path, .pread_arena, arena, fallback_alloc);
}

fn readFile(path: []const u8, mode: ReadMode, arena: ?*BumpArena, allocator: ?A) !MappedFile {
    const io = std.Io.Threaded.global_single_threaded.io();
    const file = if (darwin)
        try std.posix.openat(std.posix.AT.FDCWD, path, .{ .ACCMODE = .RDONLY, .CLOEXEC = true }, 0)
    else
        try std.Io.Dir.cwd().openFile(io, path, .{});
    defer if (darwin) {
        _ = std.c.close(file);
    } else file.close(io);
    const size = if (darwin) blk: {
        var st: std.c.Stat = undefined;
        while (std.c.fstat(file, &st) != 0) {
            if (std.c.errno(-1) != .INTR) return error.StatFailed;
        }
        if (!std.c.S.ISREG(st.mode)) return error.NotRegularFile;
        break :blk st.size;
    } else blk: {
        const st = try file.stat(io);
        if (st.kind != .file) return error.NotRegularFile;
        break :blk st.size;
    };
    const len = std.math.cast(usize, size) orelse return error.FileTooBig;
    if (len == 0) return .{ .data = "" };
    // Auto avoids mappings for small files while bounding arena consumption.
    if (mode == .mmap or (mode == .auto and (len >= 64 * 1024 or len > arena.?.remaining()))) {
        const map = if (darwin)
            try @import("os_fast.zig").mmap(null, len, .{ .READ = true }, .{ .TYPE = .PRIVATE }, file, 0)
        else
            try file.createMemoryMap(io, .{ .len = len, .protection = .{ .read = true, .write = false } });
        return .{ .data = if (darwin) map else map.memory, .mapping = map, .backing = .mmap };
    }
    const scratch = arena.?;
    const mark = scratch.used();
    const heap = len > scratch.remaining();
    const buf = if (heap) try allocator.?.alloc(u8, len) else try scratch.allocBytes(len, 1);
    errdefer if (heap) {
        allocator.?.free(buf);
    } else {
        scratch.offset = mark;
    };
    if (darwin) {
        var off: usize = 0;
        while (off < len) {
            const rc = @import("os_fast.zig").pread(file, buf.ptr + off, @min(len - off, 1 << 30), @intCast(off));
            if (rc < 0) {
                if (std.c.errno(rc) == .INTR) continue;
                return error.ReadFailed;
            }
            if (rc == 0) return error.UnexpectedEndOfFile;
            off += @intCast(rc);
        }
    } else if (try file.readPositionalAll(io, buf, 0) != len) return error.UnexpectedEndOfFile;
    return .{ .data = buf, .backing = if (heap) .heap else .arena };
}

/// The fallback allocator must support concurrent allocation. Arena-backed
/// results borrow storage until resetAllArenas or pool teardown.
pub fn readFilesParallel(pool: *WorkPool, allocator: A, paths: []const []const u8, mode: ReadMode) ![]MappedFile {
    const Batch = struct {
        paths: []const []const u8,
        files: []MappedFile,
        allocator: A,
        mode: ReadMode,
        errors: [64]?anyerror = @splat(null),
        fn read(batch: *@This(), i: usize, wc: *WorkerCtx) void {
            if (batch.errors[wc.worker_id] != null) return;
            batch.files[i] = readFile(batch.paths[i], batch.mode, wc.arena, batch.allocator) catch |err| {
                batch.errors[wc.worker_id] = err;
                return;
            };
        }
    };
    const files = try allocator.alloc(MappedFile, paths.len);
    @memset(files, .{ .data = "" });
    var marks: [64]usize = undefined;
    for (pool.slots, 0..) |*s, i| marks[i] = s.arena.used();
    errdefer {
        for (files) |*file| file.deinit(allocator);
        allocator.free(files);
        for (pool.slots, 0..) |*s, i| s.arena.offset = marks[i];
    }
    var batch = Batch{ .paths = paths, .files = files, .allocator = allocator, .mode = mode };
    pool.parallelFor(paths.len, &batch, Batch.read);
    for (batch.errors) |failure| if (failure) |err| return err;
    return files;
}

/// Every file below `root_dir` whose name ends with one of `endings`, by name.
pub fn collectSources(allocator: A, io: std.Io, root_dir: []const u8, endings: []const []const u8) ![][]u8 {
    var dir = if (std.fs.path.isAbsolute(root_dir)) try std.Io.Dir.openDirAbsolute(io, root_dir, .{ .iterate = true }) else try std.Io.Dir.cwd().openDir(io, root_dir, .{ .iterate = true });
    defer dir.close(io);
    var walker = try dir.walk(allocator);
    defer walker.deinit();
    var paths: std.ArrayList([]u8) = .empty;
    errdefer {
        for (paths.items) |path| allocator.free(path);
        paths.deinit(allocator);
    }
    while (try walker.next(io)) |entry| {
        if (entry.kind != .file) continue;
        for (endings) |ending| {
            if (std.mem.endsWith(u8, entry.basename, ending)) break;
        } else continue;
        const path = try std.fs.path.join(allocator, &.{ root_dir, entry.path });
        errdefer allocator.free(path);
        try paths.append(allocator, path);
    }
    const Order = struct {
        fn less(_: void, a: []u8, b: []u8) bool {
            return std.mem.lessThan(u8, a, b);
        }
    };
    std.mem.sort([]u8, paths.items, {}, Order.less);
    return paths.toOwnedSlice(allocator);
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
    const team = try WorkPool.initWithArena(std.testing.allocator, std.testing.io, 18, 0);
    defer team.deinit();
    if (chase.apple_arm and team.fast_count != 0) {
        const before = CallerQos.read() orelse return error.MissingQos;
        team.parallelFor(18, &batch, Batch.inspect);
        try std.testing.expectEqual(before, CallerQos.read() orelse return error.MissingQos);
        for (batch.classes, 0..) |value, id| {
            if (id == 0 and before.class == .UNSPECIFIED) continue;
            try std.testing.expectEqual(workerQos(id, team.fast_count), (value orelse return error.MissingQos).class);
        }
    }
    team.parallelForLpt(batch.owners.len, &batch, Batch.record);
    for (batch.owners, 0..) |id, i| {
        try std.testing.expect(id < team.threadCount());
        if (i < team.fast_count) try std.testing.expectEqual(i, id);
    }
}

test "work_pool: the holder of the shared pool borrows it again, but not inside a job" {
    const t = std.testing;
    const Job = struct {
        fn nested(seen: *Atomic(u32), _: usize, wc: *WorkerCtx) void {
            // Only the caller's thread holds the lease. Another would wait until it is released.
            if (wc.worker_id != 0) return;
            if (acquireSharedPool()) |lease| lease.release() else |err| {
                if (err == error.SharedPoolBusy) _ = seen.fetchAdd(1, .monotonic);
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
