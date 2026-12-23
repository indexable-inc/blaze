//! Each trial starts in a fresh child. A failed setup or teardown discards the child.
const std = @import("std");
const mac = @import("builtin").os.tag == .macos;
const c = std.c;
const p = std.posix;
const linux = std.os.linux;
const counters = @import("../fast/os_fast.zig").counters;

// PROC_PIDTASKINFO in sys/proc_info.h.
const Task = extern struct {
    virtual: u64,
    resident: u64,
    times: [4]u64,
    counts: [9]i32,
    threads: i32,
    running: i32,
    priority: i32,
};

fn task(pid: c_int) !?Task {
    var info: Task = undefined;
    const n = counters.proc_pidinfo(pid, 4, 0, &info, @sizeOf(Task));
    if (n == @sizeOf(Task)) return info;
    // libproc returns zero on a syscall failure and leaves errno set.
    if (n <= 0 and c.errno(-1) == .SRCH) return null;
    return error.CellTaskInfo;
}

/// On Linux the host filter denies thread creation before exec.
pub fn single() !void {
    if (mac) {
        const info = try task(c.getpid()) orelse return error.CellTaskInfo;
        if (info.threads != 1) return error.CellThreads;
    }
}

/// Darwin has no enforced RLIMIT_AS. The waiting parent samples its child.
pub fn over(pid: c_int, memory: u64) !bool {
    if (!mac) return false;
    const info = try task(pid) orelse return false;
    return info.resident > memory;
}

/// High-water resident bytes, including a spike between the parent's samples.
pub fn memoryUsed() !u64 {
    var usage: c.rusage = undefined;
    if (c.getrusage(c.rusage.SELF, &usage) != 0 or usage.maxrss < 0) return error.CellUsage;
    const rss: u64 = @intCast(usage.maxrss);
    if (mac) return rss;
    if (rss > 0x003f_ffff_ffff_ffff) return error.CellUsage;
    return rss * 1024;
}

// ITIMER_PROF counts user and kernel time. ITIMER_REAL also catches blocked
// calls. Both timers belong to the trial process alone.
const Timer = enum(c_int) { real = 0, prof = 2 };
fn arm(which: Timer, ms: u32) !void {
    const timer: @import("../fast/os_fast.zig").CellTimer = .{
        .interval = .{ .sec = 0, .usec = 0 },
        .value = .{ .sec = @intCast(ms / 1000), .usec = @intCast(ms % 1000 * 1000) },
    };
    if (@import("../fast/os_fast.zig").setitimer(@backingInt(which), &timer, null) != 0) return error.CellTimer;
}

var budget: u64 = 0;
var previous_as: linux.rlimit = undefined;

pub fn begin(cpu_ms: u32, wall_ms: u32, memory: u64) !void {
    if (cpu_ms == 0 or try memoryUsed() > memory) return error.CellLimit;
    budget = memory;
    if (!mac) {
        if (linux.errno(linux.prlimit(0, .AS, null, &previous_as)) != .SUCCESS) return error.CellAddressSpace;
        var cap = previous_as;
        cap.cur = @min(cap.cur, memory);
        if (linux.errno(linux.prlimit(0, .AS, &cap, null)) != .SUCCESS) return error.CellAddressSpace;
    }
    var mask = p.sigemptyset();
    p.sigaction(.PROF, &.{ .handler = .{ .handler = null }, .mask = mask, .flags = 0 }, null);
    p.sigaction(.ALRM, &.{ .handler = .{ .handler = null }, .mask = mask, .flags = 0 }, null);
    p.sigaddset(&mask, .PROF);
    p.sigaddset(&mask, .ALRM);
    p.sigprocmask(p.SIG.UNBLOCK, &mask, null);
    try arm(.prof, cpu_ms);
    try arm(.real, wall_ms);
}

pub fn end() !void {
    try single();
    try arm(.real, 0);
    try arm(.prof, 0);
    if (try memoryUsed() > budget) return error.CellLimit;
    if (!mac and linux.errno(linux.prlimit(0, .AS, &previous_as, null)) != .SUCCESS) return error.CellAddressSpace;
}
