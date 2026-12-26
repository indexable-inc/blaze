//! The processes of one run on Linux. The supervisor is the reaper of all that its guest starts, so none can leave.
const std = @import("std");
const linux = std.os.linux;
const S = []const u8;
const Pid = linux.pid_t;
const fmt = std.fmt;
const mem = std.mem;
const assert = std.debug.assert;

/// How many processes a run may have by default.
pub const most = 16;
/// Highest process limit accepted by the worker.
pub const max = 1024;
/// Highest number of task entries inspected when a thread-group leader has exited.
const max_tasks: u32 = 65536;
/// Maximum milliseconds spent waiting for thread-group teardown across one `look()` scan.
const leaderless_wait_ms_max: u32 = 50;
/// Maximum `EINTR` retries for a single `/proc` read or sleep.
const max_eintr_retries: u32 = 4;
comptime {
    assert(most > 0);
    assert(most <= max);
    assert(max_tasks > 0);
    assert(leaderless_wait_ms_max > 0);
    assert(max_eintr_retries > 0);
}

/// Of the living ones.
pub const Sum = struct { count: usize = 0, bytes: u64 = 0, ticks: u64 = 0 };

const Facts = struct {
    pid: Pid,
    parent: Pid,
    ticks: u64,
    pages: u64,
    ended: bool,
    threads: u64,
    start_ticks: u64 = 0,
};

const StatRead = union(enum) { found: Facts, missing, failed };

pub const Tree = struct {
    self: Pid,
    a: mem.Allocator,
    all: std.AutoHashMapUnmanaged(Pid, Facts) = .empty,
    last: Sum = .{ .count = 1 },
    /// Forks that the guest asked for since `last`.
    forks: usize = 0,
    most: usize = most,

    pub fn of(a: mem.Allocator, limit: usize) Tree {
        assert(limit > 0);
        assert(limit <= max);
        return .{ .self = linux.getpid(), .a = a, .most = limit };
    }

    const Leaderless = union(enum) { ended, alive: u64 };
    const TaskScan = union(enum) { alive: u64, alive_zero, live_zero_uncertain, uncertain };
    const StepDecision = union(enum) {
        ended,
        alive: u64,
        retry,
        retry_live_zero,
        fail: error{NoProcessTable},
    };

    /// Populates `t.all` with every readable process in `/proc`.
    fn scan(t: *Tree) !void {
        t.all.clearRetainingCapacity();
        t.forks = 0;
        const opened = linux.open("/proc", .{ .DIRECTORY = true, .CLOEXEC = true }, 0);
        if (linux.errno(opened) != .SUCCESS) return error.NoProcessTable;
        defer _ = linux.close(@intCast(opened));
        var buffer: [16384]u8 align(8) = undefined;
        // Ends when `getdents64` reaches EOF (`n == 0`).
        while (true) {
            const n = linux.getdents64(@intCast(opened), &buffer, buffer.len);
            if (linux.errno(n) != .SUCCESS) return error.NoProcessTable;
            if (n == 0) break;
            var at: usize = 0;
            while (at < n) {
                const size = mem.readInt(u16, buffer[at + 16 ..][0..2], .native);
                const name = mem.sliceTo(buffer[at + 19 .. at + size], 0);
                at += size;
                const pid = fmt.parseInt(Pid, name, 10) catch continue;
                const facts = ask(pid) orelse continue;
                try t.all.put(t.a, pid, facts);
            }
        }
    }

    /// Looks at every process of the machine, a few milliseconds of work.
    pub fn look(t: *Tree) !Sum {
        try t.scan();
        t.last = .{};
        var sleep_budget_ms: u32 = leaderless_wait_ms_max;
        var it = t.all.valueIterator();
        while (it.next()) |f| {
            if (t.has(f.pid)) {
                t.last.ticks += f.ticks;
                if (f.ended) {
                    if (f.threads <= 1) continue;
                    switch (try t.leaderless(f.*, &sleep_budget_ms)) {
                        .ended => continue,
                        .alive => |pages| {
                            t.last.count += 1;
                            t.last.bytes += pages * std.heap.pageSize();
                            continue;
                        },
                    }
                }
                t.last.count += 1;
                t.last.bytes += f.pages * std.heap.pageSize();
            }
        }
        return t.last;
    }

    /// Whether `parent` still belongs to the same process tree as `expected`, allowing reparenting to this subreaper
    /// or another ancestor in the run.
    fn sameTree(t: *const Tree, expected: Pid, parent: Pid) bool {
        if (parent <= 0) return false;
        return parent == expected or parent == t.self or t.has(parent);
    }

    /// Pure decision validating a `scanTasks` observation against a leader `/proc/<pid>/stat` recheck.
    fn decideLeaderless(leader: Facts, tasks: TaskScan, recheck: StatRead, same_tree: bool) StepDecision {
        assert(leader.ended);
        assert(leader.threads > 1);
        return switch (recheck) {
            .missing => .ended,
            .failed => .{ .fail = error.NoProcessTable },
            .found => |again| blk: {
                if (again.start_ticks != leader.start_ticks) break :blk .ended;
                if (again.parent == 0) break :blk .retry;
                if (!same_tree) break :blk .ended;
                if (!again.ended) break :blk .{ .alive = again.pages };
                if (again.threads <= 1) break :blk .ended;
                break :blk switch (tasks) {
                    .alive => |pages| .{ .alive = pages },
                    .alive_zero => .{ .alive = 0 },
                    .live_zero_uncertain => .retry_live_zero,
                    .uncertain => .retry,
                };
            },
        };
    }

    /// Resolves a thread group whose leader is already `Z`/`X` while `threads > 1`.
    /// A sibling thread may still be alive (carrying the shared `mm` RSS), or the group may be finishing
    /// `exit_group`/`SIGKILL` teardown before `nr_threads` drops to 1.
    fn leaderless(t: *const Tree, f: Facts, sleep_budget_ms: *u32) !Leaderless {
        assert(f.ended);
        assert(f.threads > 1);
        var saw_live_zero = false;
        for (0..leaderless_wait_ms_max + 1) |attempt| {
            if (attempt != 0) {
                if (sleep_budget_ms.* == 0) break;
                sleep_budget_ms.* -= 1;
                sleepMs(1);
            }
            const scanned = try t.scanTasks(f);
            const recheck = askState(f.pid);
            const same_tree = switch (recheck) {
                .found => |again| again.parent != 0 and t.sameTree(f.parent, again.parent),
                .missing, .failed => false,
            };
            switch (decideLeaderless(f, scanned, recheck, same_tree)) {
                .ended => return .ended,
                .alive => |pages| return .{ .alive = pages },
                .retry => continue,
                .retry_live_zero => {
                    saw_live_zero = true;
                    continue;
                },
                .fail => |err| return err,
            }
        }
        if (saw_live_zero) return .{ .alive = 0 };
        return error.ProcessWithoutFirstThread;
    }

    fn scanTasks(t: *const Tree, f: Facts) !TaskScan {
        assert(f.pid > 0);
        assert(f.ended);
        var dir_path: [48]u8 = undefined;
        const opened = linux.open(
            fmt.bufPrintSentinel(&dir_path, "/proc/{d}/task", .{f.pid}, 0) catch unreachable,
            .{ .DIRECTORY = true, .CLOEXEC = true },
            0,
        );
        switch (linux.errno(opened)) {
            .SUCCESS => {},
            .NOENT, .SRCH, .NOTDIR, .ACCES, .PERM => return .uncertain,
            else => return error.NoProcessTable,
        }
        defer _ = linux.close(@intCast(opened));
        var buffer: [4096]u8 align(8) = undefined;
        var seen: u32 = 0;
        var saw_live_zero = false;
        var saw_inconclusive = false;
        // Ends when `getdents64` reaches EOF (`n == 0`) or `seen` exceeds `max_tasks`.
        while (true) {
            const n = linux.getdents64(@intCast(opened), &buffer, buffer.len);
            switch (linux.errno(n)) {
                .SUCCESS => {},
                .NOENT, .SRCH => return .uncertain,
                else => return error.NoProcessTable,
            }
            if (n == 0) break;
            var at: usize = 0;
            while (at < n) {
                const size = mem.readInt(u16, buffer[at + 16 ..][0..2], .native);
                const name = mem.sliceTo(buffer[at + 19 .. at + size], 0);
                at += size;
                const tid = fmt.parseInt(Pid, name, 10) catch continue;
                seen += 1;
                if (seen > max_tasks) return error.TooManyProcessTasks;
                if (tid == f.pid) continue;
                const tf = switch (askTaskState(f.pid, tid)) {
                    .found => |found| found,
                    .missing, .failed => {
                        saw_inconclusive = true;
                        continue;
                    },
                };
                if (!t.sameTree(f.parent, tf.parent)) {
                    saw_inconclusive = true;
                    continue;
                }
                if (!tf.ended) {
                    if (tf.pages != 0) return .{ .alive = tf.pages };
                    saw_live_zero = true;
                }
            }
        }
        if (saw_live_zero) return if (saw_inconclusive) .live_zero_uncertain else .alive_zero;
        return .uncertain;
    }

    /// By the last look.
    fn has(t: *const Tree, process: Pid) bool {
        var pid = process;
        // Two looks at a table that changes could make a ring.
        for (0..t.all.count()) |_| {
            const f = t.all.get(pid) orelse return false;
            if (f.parent == t.self) return true;
            pid = f.parent;
        }
        return false;
    }

    /// Whether one more process is within the limit.
    pub fn room(t: *Tree) !bool {
        assert(t.most > 0);
        assert(t.most <= max);
        if (t.last.count + t.forks >= t.most) _ = try t.look();
        t.forks += 1;
        return t.last.count + t.forks <= t.most;
    }

    /// Whether `process` is one of the run now.
    pub fn contains(t: *const Tree, process: Pid) bool {
        var pid = process;
        for (0..4096) |_| {
            if (pid <= 1) return false;
            const f = ask(pid) orelse return false;
            if (f.parent == t.self) return true;
            pid = f.parent;
        }
        return false;
    }

    /// Ends all of them. One that forks meanwhile is seen in the next round.
    pub fn clear(t: *Tree) !void {
        for (0..2000) |_| {
            try t.scan();
            var it = t.all.valueIterator();
            // A child of the run stays one until this process has waited for it, so its number is still its own.
            while (it.next()) |f| {
                if (t.has(f.pid)) {
                    _ = linux.kill(f.pid, .KILL);
                }
            }
            var status: i32 = 0;
            // Ends when all exited children are reaped (`ECHILD` or `0`).
            while (true) {
                const pid = linux.waitpid(-1, &status, linux.W.NOHANG);
                if (linux.errno(pid) == .CHILD) return;
                if (linux.errno(pid) != .SUCCESS or pid == 0) break;
            }
            const pause = linux.timespec{ .sec = 0, .nsec = std.time.ns_per_ms };
            _ = linux.nanosleep(&pause, null);
        }
        return error.ProcessesLeft;
    }
};

fn sleepMs(ms: u32) void {
    assert(ms > 0);
    var req = linux.timespec{ .sec = 0, .nsec = @as(isize, ms) * std.time.ns_per_ms };
    var rem: linux.timespec = undefined;
    for (0..max_eintr_retries) |_| {
        if (linux.errno(linux.nanosleep(&req, &rem)) != .INTR) return;
        req = rem;
    }
}

fn readStat(pid: Pid, path: [*:0]const u8, to: []u8) StatRead {
    const opened = linux.open(path, .{ .CLOEXEC = true }, 0);
    switch (linux.errno(opened)) {
        .SUCCESS => {},
        .NOENT, .SRCH => return .missing,
        else => return .failed,
    }
    defer _ = linux.close(@intCast(opened));
    for (0..max_eintr_retries) |_| {
        const n = linux.read(@intCast(opened), to.ptr, to.len);
        switch (linux.errno(n)) {
            .SUCCESS => return if (parse(pid, to[0..n])) |f| .{ .found = f } else .failed,
            .INTR => continue,
            .NOENT, .SRCH => return .missing,
            else => return .failed,
        }
    }
    return .failed;
}

fn askState(pid: Pid) StatRead {
    assert(pid > 0);
    var path: [32]u8 = undefined;
    var text: [1024]u8 = undefined;
    return readStat(pid, fmt.bufPrintSentinel(&path, "/proc/{d}/stat", .{pid}, 0) catch unreachable, &text);
}

fn ask(pid: Pid) ?Facts {
    return switch (askState(pid)) {
        .found => |f| f,
        .missing, .failed => null,
    };
}

fn askTaskState(pid: Pid, tid: Pid) StatRead {
    assert(pid > 0);
    assert(tid > 0);
    var path: [64]u8 = undefined;
    var text: [1024]u8 = undefined;
    return readStat(
        tid,
        fmt.bufPrintSentinel(&path, "/proc/{d}/task/{d}/stat", .{ pid, tid }, 0) catch unreachable,
        &text,
    );
}

fn parse(pid: Pid, text: S) ?Facts {
    // Its name can hold anything, also a parenthesis.
    const start = mem.findScalarLast(u8, text, ')') orelse return null;
    var words = mem.tokenizeScalar(u8, text[start + 1 ..], ' ');
    var f: Facts = .{ .pid = pid, .parent = 0, .ticks = 0, .pages = 0, .ended = false, .threads = 0, .start_ticks = 0 };
    // Numbered as in proc_pid_stat(5).
    var i: usize = 3;
    while (words.next()) |word| : (i += 1) switch (i) {
        3 => f.ended = word[0] == 'Z' or word[0] == 'X',
        4 => f.parent = fmt.parseInt(Pid, word, 10) catch return null,
        // Its own time, and that of the children which it waited for.
        14, 15, 16, 17 => f.ticks += fmt.parseInt(u64, word, 10) catch return null,
        20 => f.threads = fmt.parseInt(u64, word, 10) catch return null,
        22 => f.start_ticks = fmt.parseInt(u64, word, 10) catch return null,
        24 => {
            f.pages = fmt.parseInt(u64, word, 10) catch return null;
            return f;
        },
        else => {},
    };
    return null;
}

/// What a small file of the system says.
pub fn read(path: [*:0]const u8, to: []u8) ?S {
    const opened = linux.open(path, .{ .CLOEXEC = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return null;
    defer _ = linux.close(@intCast(opened));
    for (0..max_eintr_retries) |_| {
        const n = linux.read(@intCast(opened), to.ptr, to.len);
        switch (linux.errno(n)) {
            .SUCCESS => return to[0..n],
            .INTR => continue,
            else => return null,
        }
    }
    return null;
}

test "rust.host a process with any name has its numbers read" {
    const f = parse(
        7,
        "7 (a ) R 9) S 5 7 7 0 -1 4194304 1 2 3 4 10 20 30 40 20 0 1 0 99 1000 55 18446744073709551615 1",
    ).?;
    try std.testing.expectEqualDeep(
        Facts{ .pid = 7, .parent = 5, .ticks = 100, .pages = 55, .ended = false, .threads = 1, .start_ticks = 99 },
        f,
    );
    try std.testing.expectEqual(null, parse(7, "7 (cut) S 5"));
}

test "rust.host leaderless decision handles teardown, PID reuse, and observation errors" {
    const t = std.testing;
    const leader: Facts = .{
        .pid = 100,
        .parent = 10,
        .ticks = 5,
        .pages = 0,
        .ended = true,
        .threads = 4,
        .start_ticks = 500,
    };
    try t.expectEqual(Tree.StepDecision.ended, Tree.decideLeaderless(leader, .uncertain, .missing, false));
    try t.expectEqual(Tree.StepDecision.ended, Tree.decideLeaderless(leader, .{ .alive = 99 }, .missing, false));
    try t.expectEqual(
        Tree.StepDecision{ .fail = error.NoProcessTable },
        Tree.decideLeaderless(leader, .uncertain, .failed, false),
    );
    // PID recycled to a newer process (different start_ticks): reject even an `.alive` task observation.
    var reused = leader;
    reused.start_ticks = 501;
    try t.expectEqual(
        Tree.StepDecision.ended,
        Tree.decideLeaderless(leader, .{ .alive = 99 }, .{ .found = reused }, true),
    );
    // Partial teardown record with ppid == 0 triggers a plain `.retry` even on `.live_zero_uncertain`, so unvalidated
    // leader checks never arm the `.alive = 0` fallback.
    var partial = leader;
    partial.parent = 0;
    try t.expectEqual(
        Tree.StepDecision.retry,
        Tree.decideLeaderless(leader, .live_zero_uncertain, .{ .found = partial }, false),
    );
    // Unrelated parent (not in tree) after same start_ticks -> `.ended`.
    try t.expectEqual(
        Tree.StepDecision.ended,
        Tree.decideLeaderless(leader, .{ .alive = 99 }, .{ .found = leader }, false),
    );
    // Revived / non-ended leader reports its pages.
    var live = leader;
    live.ended = false;
    live.pages = 42;
    try t.expectEqual(
        Tree.StepDecision{ .alive = 42 },
        Tree.decideLeaderless(leader, .uncertain, .{ .found = live }, true),
    );
    // Teardown finished (nr_threads dropped to 1) -> `.ended`.
    var reaped = leader;
    reaped.threads = 1;
    try t.expectEqual(
        Tree.StepDecision.ended,
        Tree.decideLeaderless(leader, .{ .alive = 99 }, .{ .found = reaped }, true),
    );
    // Confirmed leaderless with threads > 1 accepts verified sibling RSS or zero RSS, and retries uncertain scans.
    try t.expectEqual(
        Tree.StepDecision{ .alive = 99 },
        Tree.decideLeaderless(leader, .{ .alive = 99 }, .{ .found = leader }, true),
    );
    try t.expectEqual(
        Tree.StepDecision{ .alive = 0 },
        Tree.decideLeaderless(leader, .alive_zero, .{ .found = leader }, true),
    );
    try t.expectEqual(
        Tree.StepDecision.retry_live_zero,
        Tree.decideLeaderless(leader, .live_zero_uncertain, .{ .found = leader }, true),
    );
    try t.expectEqual(
        Tree.StepDecision.retry,
        Tree.decideLeaderless(leader, .uncertain, .{ .found = leader }, true),
    );
}

test "rust.host process tree enforces its configured limit" {
    if (@import("builtin").os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    var tree: Tree = .of(t.allocator, 24);
    defer tree.all.deinit(t.allocator);
    // Starts assuming the single root guest process is alive; 23 forks fit without scanning /proc.
    for (0..23) |_| try t.expect(try tree.room());
    try t.expectEqual(@as(usize, 23), tree.forks);
    // The 24th fork triggers a /proc scan (which sees 0 real children of this test process) and resets forks.
    try t.expect(try tree.room());
    try t.expectEqual(@as(usize, 1), tree.forks);

    // With one live child and a limit of 1, room() scans /proc and refuses a second process until the child is reaped.
    const child = linux.fork();
    if (child == 0) {
        while (true) _ = linux.nanosleep(&.{ .sec = 60, .nsec = 0 }, null);
    }
    try t.expectEqual(linux.E.SUCCESS, linux.errno(child));
    const pid: Pid = @intCast(child);
    var reaped = false;
    defer if (!reaped) {
        var status: i32 = 0;
        _ = linux.kill(pid, .KILL);
        _ = linux.waitpid(pid, &status, 0);
    };
    var capped: Tree = .of(t.allocator, 1);
    defer capped.all.deinit(t.allocator);
    try t.expect(!(try capped.room()));
    var status: i32 = 0;
    _ = linux.kill(pid, .KILL);
    try t.expectEqual(linux.E.SUCCESS, linux.errno(linux.waitpid(pid, &status, 0)));
    reaped = true;
    try t.expect(try capped.room());
}

test "rust.host process tree accounts for leaderless thread groups and exiting multithreaded children" {
    if (@import("builtin").os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    const thread_flags: u32 = linux.CLONE.VM | linux.CLONE.FS | linux.CLONE.FILES |
        linux.CLONE.SIGHAND | linux.CLONE.THREAD;
    const stack_size_bytes: usize = 64 * 1024;
    // 1. Leader thread exits via SYS_exit while a sibling thread holds 32 MiB resident memory:
    //    `look()` must count the process exactly once and measure the sibling's RSS via `/proc/<pid>/task`.
    var ready: [2]linux.fd_t = undefined;
    try t.expectEqual(linux.E.SUCCESS, linux.errno(linux.pipe2(&ready, .{ .CLOEXEC = true })));
    defer _ = linux.close(ready[0]);
    var write_open = true;
    defer if (write_open) {
        _ = linux.close(ready[1]);
    };
    const child = linux.fork();
    if (child == 0) {
        _ = linux.close(ready[0]);
        const Worker = struct {
            var stack: [stack_size_bytes]u8 align(16) = undefined;

            fn run(raw: usize) callconv(.c) u8 {
                const write_fd: linux.fd_t = @intCast(raw);
                const size_bytes: usize = 32 << 20;
                const mapped = linux.mmap(
                    null,
                    size_bytes,
                    .{ .READ = true, .WRITE = true },
                    .{ .TYPE = .PRIVATE, .ANONYMOUS = true },
                    -1,
                    0,
                );
                if (linux.errno(mapped) != .SUCCESS) linux.exit_group(1);
                const ptr: [*]volatile u8 = @ptrFromInt(mapped);
                const step = std.heap.pageSize();
                var off: usize = 0;
                while (off < size_bytes) : (off += step) ptr[off] = 1;
                const wrote = linux.write(write_fd, "r", 1);
                if (linux.errno(wrote) != .SUCCESS or wrote != 1) linux.exit_group(3);
                while (true) _ = linux.nanosleep(&.{ .sec = 60, .nsec = 0 }, null);
            }
        };
        const tid = linux.clone(
            Worker.run,
            @intFromPtr(&Worker.stack) + Worker.stack.len,
            thread_flags,
            @intCast(ready[1]),
            null,
            0,
            null,
        );
        if (linux.errno(tid) != .SUCCESS) linux.exit_group(2);
        linux.exit(0);
    }
    _ = linux.close(ready[1]);
    write_open = false;
    try t.expectEqual(linux.E.SUCCESS, linux.errno(child));
    const pid: Pid = @intCast(child);
    var reaped = false;
    defer if (!reaped) {
        var status: i32 = 0;
        _ = linux.kill(pid, .KILL);
        _ = linux.waitpid(pid, &status, 0);
    };
    var pfd = [_]linux.pollfd{.{ .fd = ready[0], .events = linux.POLL.IN, .revents = 0 }};
    const polled = linux.poll(&pfd, 1, 5000);
    try t.expectEqual(linux.E.SUCCESS, linux.errno(polled));
    try t.expectEqual(@as(usize, 1), polled);
    var byte: [1]u8 = undefined;
    try t.expectEqual(@as(usize, 1), linux.read(ready[0], &byte, 1));
    var saw_leaderless = false;
    for (0..2000) |_| {
        if (ask(pid)) |f| {
            if (f.ended and f.threads > 1) {
                saw_leaderless = true;
                break;
            }
        }
        sleepMs(1);
    }
    try t.expect(saw_leaderless);

    var tree: Tree = .of(t.allocator, most);
    defer tree.all.deinit(t.allocator);
    const sum = try tree.look();
    try t.expectEqual(@as(usize, 1), sum.count);
    try t.expect(sum.bytes >= 24 << 20);
    try tree.clear();
    reaped = true;

    // 2. Concurrent `exit_group()` teardown across multiple sibling threads must never fail `look()`.
    const Teardown = struct {
        var stacks: [4][stack_size_bytes]u8 align(16) = undefined;

        fn idle(_: usize) callconv(.c) u8 {
            while (true) _ = linux.nanosleep(&.{ .sec = 1, .nsec = 0 }, null);
        }
    };
    for (0..16) |_| {
        const exiting = linux.fork();
        if (exiting == 0) {
            for (&Teardown.stacks) |*stack| {
                const tid = linux.clone(
                    Teardown.idle,
                    @intFromPtr(stack) + stack.len,
                    thread_flags,
                    0,
                    null,
                    0,
                    null,
                );
                if (linux.errno(tid) != .SUCCESS) linux.exit_group(1);
            }
            linux.exit_group(0);
        }
        try t.expectEqual(linux.E.SUCCESS, linux.errno(exiting));
        const exit_pid: Pid = @intCast(exiting);
        var exit_reaped = false;
        defer if (!exit_reaped) {
            var st: i32 = 0;
            _ = linux.kill(exit_pid, .KILL);
            _ = linux.waitpid(exit_pid, &st, 0);
        };
        var exit_status: i32 = -1;
        for (0..200) |_| {
            _ = try tree.look();
            const w = linux.waitpid(exit_pid, &exit_status, linux.W.NOHANG);
            if (linux.errno(w) == .SUCCESS and w == exiting) {
                exit_reaped = true;
                break;
            }
            sleepMs(1);
        }
        if (!exit_reaped) {
            try t.expectEqual(linux.E.SUCCESS, linux.errno(linux.waitpid(exit_pid, &exit_status, 0)));
            exit_reaped = true;
        }
        try t.expectEqual(@as(i32, 0), exit_status);
    }
}
