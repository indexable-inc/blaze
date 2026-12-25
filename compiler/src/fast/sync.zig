//! Short waits stay in userspace. For longer waits the futex compares
//! the observed word again as part of enqueueing, closing the wake-before-
//! sleep race. All waits tolerate spurious returns.
const std = @import("std");
const Io = std.Io;
const atomic = std.atomic;
const testing = std.testing;
const parking = Io.Threaded.global_single_threaded.io();
const spins = 400;

/// unlocked -> locked_once on the fast path. After bounded read-only
/// polling, Io.Mutex marks contention before sleeping. A contended unlock
/// wakes one successor, which preserves contention for any queued peers.
pub const Lock = struct {
    mutex: Io.Mutex = .init,

    pub fn lock(self: *Lock) void {
        if (self.mutex.tryLock()) {
            @branchHint(.likely);
            return;
        }
        for (0..spins) |_| {
            atomic.spinLoopHint();
            if (self.mutex.state.load(.monotonic) == .unlocked and self.mutex.tryLock()) return;
        }
        self.mutex.lockUncancelable(parking);
    }

    pub fn unlock(self: *Lock) void {
        self.mutex.unlock(parking);
    }
};

/// Empty -> initializing (lock held) -> published. On error the cell
/// returns to empty. Readers acquiring the publication never take the lock.
pub fn Once(comptime T: type) type {
    return struct {
        mutex: Lock = .{},
        ready: atomic.Value(bool) = .init(false),
        value: T = undefined,

        pub fn get(self: *@This(), comptime init: anytype) !*const T {
            if (!self.ready.load(.acquire)) {
                @branchHint(.unlikely);
                self.mutex.lock();
                defer self.mutex.unlock();
                if (!self.ready.load(.monotonic)) {
                    self.value = try init();
                    self.ready.store(true, .release);
                }
            }
            return &self.value;
        }
    };
}

/// One dispatcher resets before publishing a job and waits exactly once.
/// Each worker releases one count. The acquire that observes zero sees
/// every worker's writes through the release sequence of atomic RMWs.
///
/// (remaining, waiting) starts at (N, false). After spinning, the dispatcher
/// atomically sets waiting and samples remaining. Either it sees zero or
/// the final decrement sees waiting and wakes it. The word stays allocated
/// until workers join. A late wake after reset is merely spurious.
pub const Completion = struct {
    const waiting: u32 = 1 << 31;
    const count_mask = waiting - 1;
    word: atomic.Value(u32) = .init(0),

    pub fn reset(self: *Completion, workers: u32) void {
        std.debug.assert(workers <= count_mask);
        self.word.store(workers, .monotonic);
    }

    fn arrive(self: *Completion) bool {
        const old = self.word.fetchSub(1, .release);
        std.debug.assert(old & count_mask != 0);
        return old == waiting + 1;
    }

    pub fn finish(self: *Completion, io: Io) void {
        if (self.arrive()) io.futexWake(u32, &self.word.raw, 1);
    }

    fn register(self: *Completion) u32 {
        return self.word.fetchOr(waiting, .acquire) | waiting;
    }

    pub fn wait(self: *Completion, io: Io) void {
        for (0..spins) |_| {
            if (self.word.load(.acquire) == 0) return;
            atomic.spinLoopHint();
        }
        var observed = self.register();
        while (observed != waiting) {
            io.futexWaitUncancelable(u32, &self.word.raw, observed);
            observed = self.word.load(.acquire);
        }
    }
};

// Insert the last arrival at every boundary of the dispatcher's slow
// path. Model futex compare-and-enqueue without ever blocking the test.
fn lostWakeups(comptime omit_wake: bool) usize {
    var lost: usize = 0;
    for (0..3) |at| {
        var latch: Completion = .{};
        latch.reset(2);
        std.debug.assert(!latch.arrive());
        if (at == 0) _ = latch.arrive();
        const expected = latch.register();
        if (at == 1) _ = latch.arrive();
        const asleep = expected != Completion.waiting and latch.word.load(.acquire) == expected;
        const wake = at == 2 and latch.arrive() and !omit_wake;
        if (asleep and !wake) lost += 1;
    }
    return lost;
}

test "completion closes wake-before-park and detects a missing final wake" {
    try testing.expectEqual(0, lostWakeups(false));
    try testing.expectEqual(1, lostWakeups(true));
}

test "once retries failed initialization and publishes only once" {
    const Init = struct {
        fn fail() error{Unavailable}!u32 {
            return error.Unavailable;
        }

        fn succeed() error{}!u32 {
            return 42;
        }
    };
    var cell: Once(u32) = .{};
    try testing.expectError(error.Unavailable, cell.get(Init.fail));
    const value = try cell.get(Init.succeed);
    try testing.expectEqual(42, value.*);
    try testing.expect(value == try cell.get(Init.fail));
}
