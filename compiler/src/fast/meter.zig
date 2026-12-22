//! Instructions retired: unlike time, the same on an idle and on a loaded machine.
const std = @import("std");
const os = @import("builtin").os.tag;
const counters = @import("../store/os_fast.zig").counters;

/// The process counts every thread, so it is right only while nothing else runs.
pub const Scope = enum { thread, process };

/// Null where the system has no counter. A virtual Mac answers the calls, with zero.
fn read(scope: Scope) ?u64 {
    if (os != .macos) return null;
    const n = switch (scope) {
        .thread => blk: {
            var out: [2]u64 = undefined;
            break :blk if (counters.thread_selfcounts(counters.cpi, &out, @sizeOf(@TypeOf(out))) == 0) out[0] else 0;
        },
        .process => blk: {
            var out: counters.Usage = undefined;
            break :blk if (counters.proc_pid_rusage(std.c.getpid(), 4, &out) == 0) out.instructions else 0;
        },
    };
    return if (n == 0) null else n;
}

pub const Meter = struct {
    scope: Scope,
    from: ?u64,

    pub fn start(scope: Scope) Meter {
        return .{ .scope = scope, .from = read(scope) };
    }

    /// 0 where the system has no counter.
    pub fn spent(m: Meter) u64 {
        return (read(m.scope) orelse return 0) -| (m.from orelse return 0);
    }
};

test "rust.session a meter counts the instructions of its scope" {
    if (os != .macos) return error.SkipZigTest;
    for ([_]Scope{ .thread, .process }) |scope| {
        const m = Meter.start(scope);
        if (m.from == null) return error.SkipZigTest;
        var x: u64 = 1;
        for (0..1_000_000) |i| {
            x = x *% 31 +% i;
            std.mem.doNotOptimizeAway(x);
        }
        try std.testing.expect(m.spent() > 1_000_000);
    }
}
