//! Instructions retired: unlike time, the same on an idle and on a loaded machine.
const std = @import("std");
const os = @import("builtin").os.tag;

/// The process counts every thread, so it is right only while nothing else runs.
pub const Scope = enum { thread, process };

const mac = struct {
    const cpi = 1;
    extern "c" fn thread_selfcounts(kind: c_int, out: *[2]u64, size: usize) c_int;
    /// rusage_info_v4; v4 is the first with instructions.
    const Usage = extern struct { uuid: [16]u8, before: [29]u64, instructions: u64, cycles: u64, after: [4]u64 };
    extern "c" fn proc_pid_rusage(pid: c_int, flavor: c_int, out: *Usage) c_int;
};

/// Null where the system has no counter.
fn read(scope: Scope) ?u64 {
    if (os != .macos) return null;
    switch (scope) {
        .thread => {
            var out: [2]u64 = undefined;
            return if (mac.thread_selfcounts(mac.cpi, &out, @sizeOf(@TypeOf(out))) == 0) out[0] else null;
        },
        .process => {
            var out: mac.Usage = undefined;
            return if (mac.proc_pid_rusage(std.c.getpid(), 4, &out) == 0) out.instructions else null;
        },
    }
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
        var x: u64 = 1;
        for (0..1_000_000) |i| {
            x = x *% 31 +% i;
            std.mem.doNotOptimizeAway(x);
        }
        try std.testing.expect(m.spent() > 1_000_000);
    }
}
