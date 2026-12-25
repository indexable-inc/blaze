//! Runs a job for each of some functions of a module, on a team of workers if it is worth one.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("mod.zig");
const chase = @import("../../fast/chase_lev.zig");
const work_pool = @import("../../fast/work_pool.zig");

/// Memory of one worker, emptied after each job.
pub const Scratch = chase.CoreScratch;
pub const Team = work_pool.WorkPool;
const Io = std.Io;
const heap = std.heap;

/// Fewer jobs than this are done before a team has woken.
pub const team_min = 16;

/// Makes the workers' results outlive them in an allocator that may serve one thread at a time.
pub const Output = struct {
    child: Allocator,
    mutex: Io.Mutex = .init,

    fn alloc(ctx: *anyopaque, len: usize, alignment: std.mem.Alignment, ra: usize) ?[*]u8 {
        const self: *@This() = @ptrCast(@alignCast(ctx));
        const io = Io.Threaded.global_single_threaded.io();
        self.mutex.lockUncancelable(io);
        defer self.mutex.unlock(io);
        return self.child.rawAlloc(len, alignment, ra);
    }

    fn free(ctx: *anyopaque, bytes: []u8, alignment: std.mem.Alignment, ra: usize) void {
        const self: *@This() = @ptrCast(@alignCast(ctx));
        const io = Io.Threaded.global_single_threaded.io();
        self.mutex.lockUncancelable(io);
        defer self.mutex.unlock(io);
        self.child.rawFree(bytes, alignment, ra);
    }

    pub fn allocator(self: *@This()) Allocator {
        // These two lock inside, and one mutex around them would make the workers wait for each other.
        if (@import("builtin").link_libc and self.child.vtable == heap.c_allocator.vtable) return self.child;
        if (self.child.vtable == heap.smp_allocator.vtable) return self.child;
        return .{
            .ptr = self,
            .vtable = &.{ .alloc = alloc, .resize = Allocator.noResize, .remap = Allocator.noRemap, .free = free },
        };
    }
};

fn prefetch(f: *const ssa.Function) void {
    if (f.insts.len != 0) @prefetch(f.insts.items(.op).ptr, .{ .locality = 3, .rw = .read });
}

/// `run(ctx, function, worker, scratch)` for each function that `order` lists. Without a team, in that order.
pub fn each(
    maybe_team: ?*Team,
    module: *const ssa.Module,
    order: []const usize,
    ctx: anytype,
    comptime run: anytype,
) Allocator.Error!void {
    if (maybe_team) |team| return share(team, module, order, ctx, run);
    var scratch: Scratch = undefined;
    scratch.init(heap.smp_allocator);
    defer scratch.deinit();
    for (order, 0..) |i, k| {
        if (k + 1 < order.len) prefetch(&module.functions.items[order[k + 1]]);
        run(ctx, i, 0, &scratch);
        scratch.reset();
    }
}

// Large functions go first and one at a time, small ones in groups. Counting the sizes sorts all but the few outliers
// in one linear pass. Each claimed range belongs to one worker, the next function that it prefetches included.
fn share(
    team: *Team,
    module: *const ssa.Module,
    order: []const usize,
    ctx: anytype,
    comptime run: anytype,
) Allocator.Error!void {
    const Batch = struct {
        cursor: std.atomic.Value(usize) align(128) = .init(0),
        jobs: []const usize,
        small: usize,
        module: *const ssa.Module,
        context: @TypeOf(ctx),

        fn larger(m: *const ssa.Module, x: usize, y: usize) bool {
            return m.functions.items[x].insts.len > m.functions.items[y].insts.len;
        }

        fn drive(self: *@This(), id: usize, _: *work_pool.WorkerCtx) void {
            var scratch: Scratch = undefined;
            scratch.init(heap.smp_allocator);
            defer scratch.deinit();
            var width: usize = 1;
            while (true) {
                const start = self.cursor.fetchAdd(width, .monotonic);
                if (start >= self.jobs.len) break;
                const stop = @min(start + width, self.jobs.len);
                for (start..stop) |k| {
                    if (k + 1 < stop) prefetch(&self.module.functions.items[self.jobs[k + 1]]);
                    run(self.context, self.jobs[k], id, &scratch);
                    scratch.reset();
                }
                if (stop >= self.small) width = 8;
            }
        }
    };
    const limit = 2048;
    var ends: [limit + 1]usize = @splat(0);
    for (order) |i| ends[@min(limit, module.functions.items[i].insts.len)] += 1;
    const large = ends[limit];
    var k: usize = limit;
    while (k > 0) {
        k -= 1;
        ends[k] += ends[k + 1];
    }
    const a = heap.smp_allocator;
    const sorted = try a.alloc(usize, order.len);
    defer a.free(sorted);
    var batch: Batch = .{ .jobs = sorted, .module = module, .context = ctx, .small = ends[256] };
    for (order) |i| {
        const end = &ends[@min(limit, module.functions.items[i].insts.len)];
        end.* -= 1;
        sorted[end.*] = i;
    }
    std.mem.sortUnstable(usize, sorted[0..large], module, Batch.larger);
    team.parallelFor(team.threadCount(), &batch, Batch.drive);
}

/// A team for this many jobs, and none if they are few. `count` 0 takes the shared one.
pub fn lease(jobs: usize, count: u32) !?work_pool.SharedPoolLease {
    if (jobs < team_min) return null;
    return try work_pool.acquirePool(Io.Threaded.global_single_threaded.io(), count);
}

pub fn lanes(team: ?*const Team) usize {
    return if (team) |t| t.threadCount() else 1;
}

/// The error of the first function in the module that has one, however the workers were timed.
pub fn First(comptime E: type) type {
    return struct {
        const Self = @This();
        id: std.atomic.Value(usize) = .init(std.math.maxInt(usize)),
        slots: []?Slot,

        const Slot = struct { id: usize, err: E };

        pub fn init(a: Allocator, team: ?*const Team) Allocator.Error!Self {
            const self: Self = .{ .slots = try a.alloc(?Slot, lanes(team)) };
            @memset(self.slots, null);
            return self;
        }

        pub fn deinit(self: Self, a: Allocator) void {
            a.free(self.slots);
        }

        /// A later function cannot change the answer.
        pub fn skips(self: *const Self, id: usize) bool {
            return id > self.id.load(.monotonic);
        }

        pub fn put(self: *Self, lane: usize, id: usize, err: E) void {
            _ = self.id.fetchMin(id, .monotonic);
            if (self.slots[lane]) |old| if (old.id < id) return;
            self.slots[lane] = .{ .id = id, .err = err };
        }

        pub fn check(self: *const Self) E!void {
            const first = self.id.load(.monotonic);
            for (self.slots) |maybe| if (maybe) |x| if (x.id == first) return x.err;
        }
    };
}

test "the first failing function names the error, whatever the order of the jobs" {
    const t = std.testing;
    const Fails = First(error{ Early, Late });
    var fails: Fails = try .init(t.allocator, null);
    defer fails.deinit(t.allocator);
    try fails.check();
    fails.put(0, 7, error.Late);
    try t.expect(fails.skips(8) and !fails.skips(6));
    fails.put(0, 3, error.Early);
    fails.put(0, 5, error.Late);
    try t.expectError(error.Early, fails.check());
}
