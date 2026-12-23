//! A cell must return without other threads and leave host descriptors, signals and timers alone.
//! The next fork preserves only the calling thread.
//! One reader of the command stream. During a trial the old reader drains
//! output. Only after its acknowledgement may the trial read the next frame.
const std = @import("std");
const c = std.c;
const os = @import("../fast/os_fast.zig");
const wire = @import("live_wire.zig");
const limits = @import("cell_limits.zig");
const Status = wire.Status;
const history = 8;
const undo_code = 42;
const Report = extern struct { ptr: [*]u8, capacity: usize, len: usize };
const Cell = *const fn ([*]const [*]u8, *Report) callconv(.c) u32;
const Shared = struct {
    floor: u64,
    output: [wire.max_output]u8,
    count: usize,
    result: u8,
};
var shared: *Shared = undefined;
var frame: wire.Frame = undefined;
var shown: [wire.max_output]u8 = undefined;
var descriptors: [wire.max_slots]wire.Slot = undefined;
var slots: [wire.max_slots][*]u8 = undefined;
var used: usize = 0;
var reserved: u64 = 0;
var generation: u64 = 0;
var ancestors: [history]c_int = undefined;
var first: u64 = 0;
var in_cell = false;
var fork_attempt = false;

fn beforeFork() callconv(.c) void {
    if (in_cell) fork_attempt = true;
}
fn afterFork() callconv(.c) void {
    if (in_cell) c._exit(1);
}

fn pipe() ![2]c_int {
    var pair: [2]c_int = undefined;
    if (c.pipe(&pair) != 0) return error.HostPipe;
    return pair;
}
fn close(fd: c_int) void {
    _ = c.close(fd);
}
fn byte(fd: c_int, b: u8) !void {
    while (true) {
        const n = c.write(fd, &.{b}, 1);
        if (n == 1) return;
        if (n >= 0 or c.errno(n) != .INTR) return error.HostPipe;
    }
}
fn wait(pid: c_int) !u32 {
    var code: c_int = undefined;
    while (true) {
        const n = c.waitpid(pid, &code, 0);
        if (n == pid) return @bitCast(code);
        if (c.errno(n) != .INTR) return error.HostPipe;
    }
}

// When a snapshot leaves, its child becomes the new oldest snapshot.
// Reap it here even when the container's init does not collect orphans.
fn supervise(pid: c_int, lifetime: c_int) !void {
    if (@import("builtin").os.tag == .linux) {
        var status: c_int = undefined;
        while (true) {
            const n = c.waitpid(-1, &status, 0);
            if (n > 0 or c.errno(n) == .INTR) continue;
            if (c.errno(n) == .CHILD) break;
            return error.HostPipe;
        }
    } else {
        _ = try wait(pid);
    }
    var b: [1]u8 = undefined;
    if (try wire.read(lifetime, &b)) return error.HostPipe;
    c._exit(shared.result);
}

pub fn start() !void {
    if (@import("builtin").os.tag != .linux and @import("builtin").os.tag != .macos) return error.GapLiveHost;
    try @import("confined.zig").verifyHost();
    try limits.single();
    const linux = std.os.linux;
    if (@import("builtin").os.tag == .linux and linux.errno(linux.prctl(@backingInt(linux.PR.SET_CHILD_SUBREAPER), 1, 0, 0, 0)) != .SUCCESS) return error.HostPipe;
    std.posix.sigaction(.PIPE, &.{ .handler = .{ .handler = c.SIG.IGN }, .mask = std.posix.sigemptyset(), .flags = 0 }, null);
    std.posix.sigaction(.CHLD, &.{ .handler = .{ .handler = null }, .mask = std.posix.sigemptyset(), .flags = 0 }, null);
    if (c.pthread_atfork(beforeFork, null, afterFork) != 0) return error.HostPipe;
    const pages = try os.mmap(null, @sizeOf(Shared), .{ .READ = true, .WRITE = true }, .{ .TYPE = .SHARED, .ANONYMOUS = true }, -1, 0);
    shared = @ptrCast(pages.ptr);
    shared.result = 1;
    // The launcher's child stays waitable even after the oldest snapshot leaves.
    const lifetime = try pipe();
    const pid = c.fork();
    if (pid < 0) return error.HostPipe;
    if (pid != 0) {
        close(lifetime[1]);
        close(0);
        close(1);
        return supervise(pid, lifetime[0]);
    }
    close(lifetime[0]);
    serve() catch |err| {
        if (err == error.HostFrame) {
            frame.reply(.{ .status = .broken_frame }) catch c._exit(1);
        }
        std.debug.print("blaze live host: {t}\n", .{err});
        c._exit(1);
    };
    shared.result = 0;
    c._exit(0);
}

fn reply(status: Status, value: []const u8, output: []const u8) !void {
    try frame.reply(.{ .status = status, .shown = value, .output = output, .depth = @intCast(generation - shared.floor), .memory = try limits.memoryUsed(), .slots = descriptors[0..used] });
}

fn serve() !void {
    while (try frame.receive(0)) {
        const op = try frame.tag(wire.Op);
        if (op != .run and op != .trial) try frame.finish();
        switch (op) {
            .state => try reply(.ok, "", ""),
            .quit => return reply(.ok, "", ""),
            .undo => {
                if (generation > shared.floor) c._exit(undo_code);
                try reply(.empty, "", "");
            },
            // A cancellation may cross a failed trial's final reply.
            .cancel => continue,
            .commit => return error.HostFrame,
            .run, .trial => {
                const path = try frame.string();
                var new: [wire.max_slots]wire.Slot = undefined;
                const added = try frame.slots(&new);
                const cap: wire.Limits = .{ .cpu_ms = try frame.get(u32), .wall_ms = try frame.get(u32), .memory = try frame.get(u64), .output = try frame.get(u32) };
                try frame.finish();
                if (path.len == 0 or path.len >= 4096 or path[0] != '/' or std.mem.findScalar(u8, path, 0) != null or cap.output > wire.max_output or cap.cpu_ms == 0 or cap.memory == 0) return error.HostFrame;
                var name: [4096]u8 = undefined;
                @memcpy(name[0..path.len], path);
                name[path.len] = 0;
                try trial(name[0..path.len :0], added, cap, op == .trial);
            },
        }
    }
}

// A new name alone can alias a loaded file. Reject a repeated loader handle.
const Image = struct { handle: *anyopaque, previous: ?*Image };
var images: ?*Image = null;
fn open(path: [:0]const u8) ?Cell {
    const handle = c.dlopen(path.ptr, if (@import("builtin").os.tag == .macos) .{ .NOW = true, .LOCAL = true } else .{ .NOW = true }) orelse return null;
    var it = images;
    while (it) |image| : (it = image.previous) if (image.handle == handle) return null;
    const image = std.heap.page_allocator.create(Image) catch return null;
    image.* = .{ .handle = handle, .previous = images };
    images = image;
    const entry: Cell = @ptrCast(@alignCast(c.dlsym(handle, "cell") orelse return null));
    return entry;
}

fn execute(path: [:0]const u8, added: []const wire.Slot, cap: wire.Limits, report: *Report) Status {
    limits.begin(cap.cpu_ms, cap.wall_ms, cap.memory) catch |err| return if (err == error.CellLimit) .memory else .system;
    if (added.len > slots.len - used) return .slots;
    for (added) |s| {
        const a = s.alignment;
        if (s.id != used or a == 0 or a & (a - 1) != 0) return .slots;
        const size = @max(1, s.size);
        if (size > cap.memory -| reserved or a - 1 > cap.memory - reserved - size) return .memory;
        const len = size + (a - 1);
        if (len > std.math.maxInt(isize)) return .memory;
        const bytes = os.mmap(null, len, .{ .READ = true, .WRITE = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0) catch return .memory;
        slots[used] = @ptrFromInt(std.mem.alignForward(usize, @intFromPtr(bytes.ptr), a));
        descriptors[used] = s;
        used += 1;
        reserved += len;
    }
    const pid = c.getpid();
    in_cell = true;
    const entry = open(path) orelse return .module;
    const rc = entry(&slots, report);
    if (c.getpid() != pid) c._exit(1);
    // A surviving thread may own a stdio lock.
    limits.single() catch return .threads;
    if (os.fflush(null) != 0) return .system;
    limits.end() catch |err| return if (err == error.CellThreads) .threads else if (err == error.CellLimit) .memory else .system;
    in_cell = false;
    if (fork_attempt) return .threads;
    if (report.len > cap.output) return .output_limit;
    return if (rc == 0) .ok else .panic_cell;
}

fn redirect(from: c_int, to: c_int) !void {
    if (c.dup2(from, to) < 0) return error.HostPipe;
}
fn prune() void {
    while (first < shared.floor) : (first += 1) close(ancestors[first % history]);
}

fn child(path: [:0]const u8, added: []const wire.Slot, cap: wire.Limits, out: c_int, control: c_int, ack: c_int) !void {
    var saved: [3]c_int = undefined;
    for (&saved, 0..) |*fd, i| {
        fd.* = c.dup(@intCast(i));
        if (fd.* < 0) return error.HostPipe;
    }
    // A cell sees EOF on stdin. Its stdout and stderr share one bounded pipe.
    const empty = try pipe();
    close(empty[1]);
    try redirect(empty[0], 0);
    close(empty[0]);
    try redirect(out, 1);
    try redirect(out, 2);
    close(out);
    var report: Report = .{ .ptr = &shown, .capacity = cap.output, .len = 0 };
    const status = execute(path, added, cap, &report);
    if (status != .ok) c._exit(64 + @as(c_int, @backingInt(status)));
    for (saved, 0..) |fd, i| {
        try redirect(fd, @intCast(i));
        close(fd);
    }
    try byte(control, 1);
    var b: [1]u8 = undefined;
    if (!try wire.read(ack, &b)) c._exit(1);
    close(ack);
    if (shared.count > cap.output - report.len) c._exit(64 + @as(c_int, @backingInt(Status.output_limit)));
    if (generation - shared.floor == history) {
        try byte(ancestors[first % history], 2);
        shared.floor += 1;
        prune();
    }
    ancestors[generation % history] = control;
    generation += 1;
    try reply(.ok, shown[0..report.len], shared.output[0..shared.count]);
}

fn decision() !wire.Op {
    if (!try frame.receive(0)) return error.HostPipe;
    const op = try frame.tag(wire.Op);
    try frame.finish();
    return op;
}

fn capture(pid: c_int, fd: c_int, cap: wire.Limits, guarded: bool) !?Status {
    shared.count = 0;
    var buf: [8192]u8 = undefined;
    while (true) {
        var fds = [_]c.pollfd{ .{ .fd = fd, .events = c.POLL.IN, .revents = 0 }, .{ .fd = 0, .events = c.POLL.IN, .revents = 0 } };
        const n = c.poll(&fds, 2, if (@import("builtin").os.tag == .macos) 10 else -1);
        if (n < 0) {
            if (c.errno(n) == .INTR) continue;
            return error.HostPipe;
        }
        if (fds[1].revents != 0) {
            if (guarded and try decision() == .cancel) return .cancelled;
            return error.HostPipe;
        }
        if (fds[0].revents == 0) {
            if (try limits.over(pid, cap.memory)) return .memory;
            continue;
        }
        const got = c.read(fd, &buf, buf.len);
        if (got < 0) {
            if (c.errno(got) == .INTR) continue;
            return error.HostPipe;
        }
        if (got == 0) return null;
        const len: usize = @intCast(got);
        const take = @min(len, cap.output - shared.count);
        @memcpy(shared.output[shared.count..][0..take], buf[0..take]);
        shared.count += take;
        if (take < len) return .output_limit;
        if (try limits.over(pid, cap.memory)) return .memory;
    }
}

fn failure(code: u32) Status {
    if (c.W.IFEXITED(code)) {
        const n = c.W.EXITSTATUS(code);
        if (n > 64 and n <= 64 + @as(u8, @backingInt(Status.system))) return @fromBackingInt(n - 64);
    } else if (c.W.TERMSIG(code) == .PROF or c.W.TERMSIG(code) == .ALRM) return .cpu;
    return .crash;
}
fn stop(pid: c_int) !void {
    if (c.kill(pid, .KILL) != 0 and c.errno(-1) != .SRCH) return error.HostPipe;
    _ = try wait(pid);
}

fn trial(path: [:0]const u8, added: []const wire.Slot, cap: wire.Limits, guarded: bool) !void {
    try limits.single();
    if (os.fflush(null) != 0) return error.HostPipe;
    const out = try pipe();
    const control = try pipe();
    const ack = try pipe();
    const pid = c.fork();
    if (pid < 0) return error.HostPipe;
    if (pid == 0) {
        close(out[0]);
        close(control[0]);
        close(ack[1]);
        child(path, added, cap, out[1], control[1], ack[0]) catch c._exit(1);
        return;
    }
    close(out[1]);
    close(control[1]);
    close(ack[0]);
    defer close(control[0]);
    const forced = capture(pid, out[0], cap, guarded) catch |err| {
        try stop(pid);
        return err;
    };
    close(out[0]);
    if (forced) |status| {
        close(ack[1]);
        try stop(pid);
        return reply(status, "", shared.output[0..shared.count]);
    }
    var b: [1]u8 = undefined;
    if (!try wire.read(control[0], &b)) {
        close(ack[1]);
        const code = try wait(pid);
        const status = failure(code);
        if (status == .crash and c.W.IFEXITED(code)) {
            var message: [32]u8 = undefined;
            const text = try std.fmt.bufPrint(&message, "exit status {d}\n", .{c.W.EXITSTATUS(code)});
            if (text.len <= cap.output - shared.count) return reply(status, text, shared.output[0..shared.count]);
        }
        return reply(status, "", shared.output[0..shared.count]);
    }
    if (guarded) {
        // No mutation becomes visible until the requester is still there
        // after the last byte of the trial's output.
        errdefer {
            close(ack[1]);
            _ = wait(pid) catch 0;
        }
        try reply(.prepared, "", "");
        const op = try decision();
        if (op == .cancel) {
            try stop(pid);
            close(ack[1]);
            return reply(.cancelled, "", "");
        }
        if (op != .commit) return error.HostFrame;
    }
    byte(ack[1], 1) catch {
        close(ack[1]);
        return reply(failure(try wait(pid)), "", shared.output[0..shared.count]);
    };
    close(ack[1]);
    // An eviction arrives on this pipe. Otherwise EOF means the entire
    // descendant branch is gone and the direct child can be reaped.
    if (try wire.read(control[0], &b)) c._exit(0);
    const code = try wait(pid);
    if (!c.W.IFEXITED(code)) c._exit(1);
    const exit = c.W.EXITSTATUS(code);
    if (exit == 64 + @as(u8, @backingInt(Status.output_limit))) return reply(.output_limit, "", shared.output[0..shared.count]);
    if (exit != undo_code) c._exit(exit);
    prune();
    try reply(.ok, "", "");
}
