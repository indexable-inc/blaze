const std = @import("std");
const A = std.mem.Allocator;
const Atomic = std.atomic.Value;
const builtin = @import("builtin");
pub const apple_arm = builtin.cpu.arch == .aarch64 and builtin.os.tag == .macos;

pub const WaitPolicy = struct {
    rcpc: bool = false,
    wfxt: bool = false,

    pub fn detect() WaitPolicy {
        return .{
            .rcpc = hostValue("hw.optional.arm.FEAT_LRCPC2") == 1,
            .wfxt = hostValue("hw.optional.arm.FEAT_WFxT") == 1,
        };
    }

    pub fn hostValue(comptime key: [:0]const u8) u32 {
        if (!apple_arm) return 0;
        var value: u32 = 0;
        var size: usize = @sizeOf(u32);
        return if (std.c.sysctlbyname(key, &value, &size, null, 0) == 0 and size == @sizeOf(u32)) value else 0;
    }

    /// Only for polling release-published flags. Never replace the SC
    /// store/load pairs in the deque or the futex sleep handshake.
    pub inline fn loadAcquireWeak(self: WaitPolicy, flag: *const Atomic(u32)) u32 {
        if (apple_arm and self.rcpc) {
            // LDAPR W0, [X0]. Use the word so baseline targets assemble too.
            return asm volatile (".long 0xb8bfc000"
                : [out] "={x0}" (-> u32),
                : [addr] "{x0}" (&flag.raw),
                : .{ .memory = true });
        }
        return flag.load(.acquire);
    }

    pub inline fn spinWaitTimed(self: WaitPolicy) void {
        if (apple_arm and self.wfxt) {
            // WFET X0 takes an absolute virtual counter deadline. Bound
            // the nap even if no peer issues SEV (6 ticks at 24 MHz).
            const ticks = asm volatile ("mrs %[v], cntvct_el0"
                : [v] "=r" (-> u64),
            );
            asm volatile (".long 0xd5031000"
                :
                : [deadline] "{x0}" (ticks +% 6),
                : .{ .memory = true });
        } else std.atomic.spinLoopHint();
    }
};

test "LDAPR and WFET host and portable polling" {
    var flag: Atomic(u32) = .init(0);
    for ([_]WaitPolicy{ .{}, .detect() }) |wait| {
        flag.store(0x8000_002a, .release);
        try std.testing.expectEqual(@as(u32, 0x8000_002a), wait.loadAcquireWeak(&flag));
        wait.spinWaitTimed();
    }
}

/// One owner, multiple thieves. Atomic slots protect delayed readers on ring reuse.
pub fn ChaseLevDeque(comptime T: type, comptime cap_pow2: usize) type {
    return Ring(T, cap_pow2, true);
}

pub fn Deque(comptime T: type, comptime cap_pow2: usize) type {
    return Ring(T, cap_pow2, false);
}

fn Ring(comptime T: type, comptime cap_pow2: usize, comptime legacy: bool) type {
    comptime std.debug.assert(cap_pow2 > 0 and (cap_pow2 & (cap_pow2 - 1)) == 0);
    return struct {
        const Self = @This();
        top: Atomic(isize) align(128) = .init(0),
        bottom: Atomic(isize) align(128) = .init(0),
        buf: [cap_pow2]T align(128) = undefined,

        fn slot(self: *Self, i: isize) *T {
            return &self.buf[@intCast(i & (cap_pow2 - 1))];
        }

        /// Requires all thieves to be quiescent.
        pub fn reset(self: *Self) void {
            self.top.store(0, .monotonic);
            self.bottom.store(0, .monotonic);
        }

        pub fn push(self: *Self, item: T) if (legacy) bool else error{Full}!void {
            const b = self.bottom.load(.monotonic);
            if (b - self.top.load(.acquire) >= cap_pow2) return if (legacy) false else error.Full;
            @atomicStore(T, self.slot(b), item, .monotonic);
            self.bottom.store(b + 1, .release);
            if (legacy) return true;
        }

        pub fn pop(self: *Self) ?T {
            const b = self.bottom.load(.monotonic) - 1;
            // SC store/load supplies the store-load barrier against steal.
            self.bottom.store(b, .seq_cst);
            const t = self.top.load(.seq_cst);
            if (t >= b) {
                defer self.bottom.store(b + 1, .release);
                if (t > b) return null;
                const item = @atomicLoad(T, self.slot(b), .monotonic);
                if (self.top.cmpxchgStrong(t, t + 1, .seq_cst, .monotonic) != null) return null;
                return item;
            }
            return @atomicLoad(T, self.slot(b), .monotonic);
        }

        pub fn steal(self: *Self) ?T {
            while (true) {
                const t = self.top.load(.seq_cst);
                if (t >= self.bottom.load(.seq_cst)) return null;
                const item = @atomicLoad(T, self.slot(t), .monotonic);
                if (self.top.cmpxchgStrong(t, t + 1, .seq_cst, .monotonic) == null) return item;
            }
        }

        pub fn peekNext(self: *Self) ?T {
            const b = self.bottom.load(.monotonic);
            if (b <= self.top.load(.acquire)) return null;
            return @atomicLoad(T, self.slot(b - 1), .monotonic);
        }

        pub fn len(self: *const Self) usize {
            const t = self.top.load(.acquire);
            return @intCast(std.math.clamp(self.bottom.load(.acquire) - t, 0, cap_pow2));
        }
    };
}

const pool = @import("work_pool.zig");

/// Initialize in place. All allocations expire together at the job boundary.
pub const CoreScratch = struct {
    buf: [128 * 1024]u8 align(128),
    fixed: std.heap.FixedBufferAllocator,
    arena: std.heap.ArenaAllocator,
    spilled: bool,

    pub fn init(self: *CoreScratch, backing: A) void {
        self.fixed = .init(&self.buf);
        self.arena = .init(backing);
        self.spilled = false;
    }

    pub fn deinit(self: *CoreScratch) void {
        self.arena.deinit();
    }

    pub inline fn reset(self: *CoreScratch) void {
        self.fixed.end_index = 0;
        if (self.spilled) {
            @branchHint(.unlikely);
            // Failed consolidation still resets the arena.
            _ = self.arena.reset(.retain_capacity);
            self.spilled = false;
        }
    }

    pub fn allocator(self: *CoreScratch) A {
        return .{ .ptr = self, .vtable = &.{
            .alloc = allocate,
            .resize = A.noResize,
            .remap = A.noRemap,
            .free = A.noFree,
        } };
    }

    fn allocate(ptr: *anyopaque, len: usize, alignment: std.mem.Alignment, ra: usize) ?[*]u8 {
        const self: *CoreScratch = @ptrCast(@alignCast(ptr));
        if (self.fixed.allocator().rawAlloc(len, alignment, ra)) |p| return p;
        self.spilled = true;
        return self.arena.allocator().rawAlloc(len, alignment, ra);
    }
};

/// Spawn only ready nodes. Payloads must outlive dispatch, including on cancellation.
pub fn WorkStealingScheduler(comptime Job: type) type {
    return struct {
        const Self = @This();
        wait: WaitPolicy,
        active: Atomic(usize) align(128) = .init(0),
        failure: Atomic(u32) align(128) = .init(0),
        workers: []Worker align(128),
        allocator: A,

        pub const Worker = struct {
            queue: Deque(Job, 1024),
            scratch: CoreScratch,
            overflow: std.ArrayList(Job),
            scheduler: *Self,
            worker_id: usize,
            random: u64,

            fn init(self: *Worker, scheduler: *Self, id: usize) void {
                self.scheduler = scheduler;
                self.worker_id = id;
                self.random = (id + 1) *% 0x9e3779b97f4a7c15;
                self.queue.reset();
                self.scratch.init(scheduler.allocator);
                self.overflow = .empty;
            }

            fn deinit(self: *Worker) void {
                self.overflow.deinit(self.scheduler.allocator);
                self.scratch.deinit();
            }

            /// Count before publication. The running parent keeps the count
            /// positive until all child reservations finish.
            pub fn spawn(self: *Worker, job: Job) !void {
                const s = self.scheduler;
                if (s.wait.loadAcquireWeak(&s.failure) != 0) return error.Cancelled;
                _ = s.active.fetchAdd(1, .monotonic);
                errdefer _ = s.active.fetchSub(1, .release);
                self.queue.push(job) catch {
                    @branchHint(.unlikely);
                    try self.overflow.append(s.allocator, job);
                };
            }

            fn victim(self: *Worker) usize {
                var x = self.random;
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                self.random = x;
                const index = x % (self.scheduler.workers.len - 1);
                return index + @as(usize, @intFromBool(index >= self.worker_id));
            }

            fn next(self: *Worker) ?Job {
                if (self.overflow.pop()) |job| return job;
                if (self.queue.pop()) |job| return job;
                if (self.scheduler.workers.len == 1) return null;
                return self.scheduler.workers[self.victim()].queue.steal();
            }

            fn execute(self: *Worker, ctx: anytype, comptime worker_fn: anytype) void {
                const s = self.scheduler;
                while (s.wait.loadAcquireWeak(&s.failure) == 0) {
                    const job = self.next() orelse {
                        if (s.active.load(.acquire) == 0) return;
                        // A miss probes only one victim. Parking on completion
                        // here could strand work on a different deque because
                        // child publication does not signal the pool epoch.
                        s.wait.spinWaitTimed();
                        continue;
                    };
                    if (@typeInfo(Job) == .pointer) {
                        if (self.queue.peekNext()) |address| @prefetch(address, .{ .locality = 3 });
                    }
                    self.scratch.reset();
                    worker_fn(ctx, job, self) catch |err| {
                        _ = s.failure.cmpxchgStrong(0, @intFromError(err), .release, .monotonic);
                        return;
                    };
                    if (s.active.fetchSub(1, .acq_rel) == 1) return;
                }
            }
        };

        /// One static dispatch per team. Each lane exclusively owns its
        /// bottom and spill list after initial round-robin seeding.
        pub fn run(
            team: *pool.WorkPool,
            allocator: A,
            initial_jobs: []const Job,
            ctx: anytype,
            comptime worker_fn: anytype,
        ) !void {
            const workers = try allocator.alloc(Worker, team.threadCount());
            defer allocator.free(workers);
            var scheduler = Self{ .wait = team.wait_policy, .allocator = allocator, .workers = workers };
            for (workers, 0..) |*w, i| w.init(&scheduler, i);
            defer for (workers) |*w| w.deinit();
            for (initial_jobs, 0..) |job, i| try workers[i % workers.len].spawn(job);

            const batch = .{ .lanes = workers, .context = ctx };
            team.parallelFor(workers.len, &batch, struct {
                fn drive(b: @TypeOf(&batch), i: usize, _: *pool.WorkerCtx) void {
                    b.lanes[i].execute(b.context, worker_fn);
                }
            }.drive);
            const failure = scheduler.failure.load(.acquire);
            if (failure != 0) return @errorFromInt(@as(u16, @intCast(failure)));
        }
    };
}

/// Includes the caller in the pool's 1..64 workers (zero selects CPU count).
/// Use a thread-safe allocator. worker_fn(ctx, job, worker) returns !void.
/// Only use worker.spawn and worker.scratch during the callback.
pub fn runDynamicDag(
    comptime Job: type,
    allocator: A,
    num_workers: usize,
    initial_jobs: []const Job,
    ctx: anytype,
    comptime worker_fn: anytype,
) !void {
    if (initial_jobs.len == 0) return;
    const team = try pool.WorkPool.init(allocator, std.Io.Threaded.global_single_threaded.io(), num_workers);
    defer team.deinit();
    try WorkStealingScheduler(Job).run(team, allocator, initial_jobs, ctx, worker_fn);
}
