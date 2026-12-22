const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
pub const SubprocessResult = struct {
    stdout: []u8,
    stderr: []u8,
    exit_code: ?u8,
    signal: ?u8,
    timed_out: bool,
    elapsed_ms: u64,
    child_pid: std.posix.pid_t,

    pub fn deinit(self: SubprocessResult, gpa: Allocator) void {
        gpa.free(self.stdout);
        gpa.free(self.stderr);
    }
};

pub fn watchElapsed(io: Io, start: Io.Clock.Timestamp) u64 {
    const ms = start.durationTo(Io.Clock.Timestamp.now(io, .boot)).raw.toMilliseconds();
    return if (ms <= 0) 0 else @intCast(ms);
}

fn watchWait(pid: std.posix.pid_t, status: *c_int, flags: c_int) !bool {
    while (true) {
        const rc = std.c.waitpid(pid, status, flags);
        if (rc >= 0) return rc == pid;
        switch (std.c.errno(rc)) {
            .INTR => continue,
            .CHILD => return error.ChildAlreadyReaped,
            else => return error.WaitFailed,
        }
    }
}

// Only the test driver emits this record, immediately before arming its
// own hard per-test timer. Ordinary output must never renew a watchdog.
pub const test_start = "{\"blaze_test_start\":true}\n";

pub fn runSubprocessWithWatchdog(gpa: Allocator, io: Io, argv: []const []const u8, timeout_ms: u64) !SubprocessResult {
    return watchProcess(gpa, io, argv, timeout_ms, .fixed);
}

pub const Deadline = enum { fixed, per_test };
/// A started test gets its own full time, however long compiling took, plus
/// time for its parent to stop it and report its name.
fn renewed(now: u64, timeout_ms: u64) u64 {
    return now +| timeout_ms +| 500;
}
pub fn watchProcess(gpa: Allocator, io: Io, argv: []const []const u8, timeout_ms: u64, progress: Deadline) !SubprocessResult {
    if (builtin.os.tag == .windows) return watchWindows(gpa, io, argv, timeout_ms, progress);
    var deadline = timeout_ms;
    const start = Io.Clock.Timestamp.now(io, .boot);
    var child = try std.process.spawn(io, .{ .argv = argv, .stdin = .ignore, .stdout = .pipe, .stderr = .pipe });
    const pid = child.id.?;
    defer {
        if (child.id != null) {
            child.kill(io);
        } else {
            child.stdout.?.close(io);
            child.stderr.?.close(io);
        }
    }
    var fds = [_]std.c.pollfd{
        .{ .fd = child.stdout.?.handle, .events = std.c.POLL.IN, .revents = 0 },
        .{ .fd = child.stderr.?.handle, .events = std.c.POLL.IN, .revents = 0 },
    };
    var streams: [2]std.ArrayListUnmanaged(u8) = .{ .empty, .empty };
    defer for (&streams) |*stream| stream.deinit(gpa);
    var status: c_int = 0;
    var timed_out = false;

    var buf: [16384]u8 = undefined;
    while (true) {
        const elapsed = watchElapsed(io, start);
        if (child.id != null) {
            const done = watchWait(pid, &status, std.posix.W.NOHANG) catch |err| {
                if (err == error.ChildAlreadyReaped) child.id = null;
                return err;
            };
            if (done) {
                child.id = null;
            } else if (elapsed >= deadline) {
                std.posix.kill(pid, .KILL) catch |err| switch (err) {
                    error.ProcessNotFound => {},
                    else => return err,
                };
                _ = watchWait(pid, &status, 0) catch |err| {
                    if (err == error.ChildAlreadyReaped) child.id = null;
                    return err;
                };
                child.id = null;
                timed_out = true;
                break;
            }
        }
        // Descendants can retain a pipe after the direct child exits.
        const delay: c_int = if (child.id == null) 0 else @intCast(@min(10, deadline - elapsed));
        const ready = std.c.poll(&fds, fds.len, delay);
        if (ready < 0) {
            if (std.c.errno(ready) == .INTR) continue;
            return error.PollFailed;
        }
        if (ready == 0 and child.id == null) break;
        for (&fds, &streams) |*fd, *stream| {
            if (fd.revents == 0) continue;
            if (fd.revents & std.c.POLL.NVAL != 0) return error.InvalidPipe;
            // Continue consuming beyond the capture limit to avoid backpressure.
            const n = try std.posix.read(fd.fd, &buf);
            if (try capture(gpa, stream, buf[0..n], progress == .per_test and stream == &streams[1]))
                deadline = renewed(watchElapsed(io, start), timeout_ms);
            if (n == 0 or (child.id == null and stream.items.len == limit)) fd.fd = -1;
        }
    }
    const out = try streams[0].toOwnedSlice(gpa);
    errdefer gpa.free(out);
    const sig: u8 = @intCast(status & 0x7f);
    return .{
        .stdout = out,
        .stderr = try streams[1].toOwnedSlice(gpa),
        .child_pid = pid,
        .timed_out = timed_out,
        .elapsed_ms = watchElapsed(io, start),
        .exit_code = if (sig == 0) @intCast((status >> 8) & 0xff) else null,
        .signal = if (sig == 0) null else sig,
    };
}

const limit = 2 * 1024 * 1024;
fn capture(gpa: Allocator, stream: *std.ArrayListUnmanaged(u8), buf: []const u8, monitor: bool) !bool {
    const before = stream.items.len;
    try stream.appendSlice(gpa, buf[0..@min(buf.len, limit - before)]);
    if (monitor and stream.items.len > before) {
        // Include partial records split across reads. Give the parent
        // time to reap a timed-out child and publish its diagnostic.
        const offset = before -| (test_start.len - 1);
        const tail = stream.items[offset..];
        if (std.mem.find(u8, tail, test_start) != null) {
            // Control records must not crowd out captured diagnostics.
            var records = std.mem.splitSequence(u8, tail, test_start);
            var kept: usize = 0;
            while (records.next()) |part| {
                std.mem.copyForwards(u8, tail[kept..][0..part.len], part);
                kept += part.len;
            }
            stream.items.len = offset + kept;
            return true;
        }
    }

    return false;
}

// A pending pipe read on Windows may only complete when the writer exits.
// Wait on the process independently, killing it before joining the reader.
const WindowsOutput = struct {
    gpa: Allocator,
    io: Io,
    pipes: [2]Io.File,
    streams: [2]std.ArrayListUnmanaged(u8) = .{ .empty, .empty },
    deadline: std.atomic.Value(u64),
    start: Io.Clock.Timestamp,
    timeout_ms: u64,
    progress: Deadline,
    failure: ?anyerror = null,

    fn drain(self: *WindowsOutput) void {
        self.readPipes() catch |err| {
            self.failure = err;
        };
    }
    fn readPipes(self: *WindowsOutput) !void {
        var buffer: Io.File.MultiReader.Buffer(2) = undefined;
        var multi: Io.File.MultiReader = undefined;
        multi.init(self.gpa, self.io, buffer.toStreams(), &self.pipes);
        defer multi.deinit();
        while (true) {
            multi.fill(16384, .none) catch |err| switch (err) {
                error.EndOfStream => break,
                else => return err,
            };
            for (&self.streams, 0..) |*stream, i| {
                const reader = multi.reader(i);
                if (try capture(self.gpa, stream, reader.buffered(), self.progress == .per_test and i == 1))
                    self.deadline.store(renewed(watchElapsed(self.io, self.start), self.timeout_ms), .release);
                reader.tossBuffered();
            }
        }
        try multi.checkAnyError();
    }
};

fn watchWindows(gpa: Allocator, io: Io, argv: []const []const u8, timeout_ms: u64, progress: Deadline) !SubprocessResult {
    const start = Io.Clock.Timestamp.now(io, .boot);
    var child = try std.process.spawn(io, .{ .argv = argv, .stdin = .ignore, .stdout = .pipe, .stderr = .pipe });
    const handle = child.id.?;
    var output = WindowsOutput{
        .gpa = gpa,
        .io = io,
        .pipes = .{ child.stdout.?, child.stderr.? },
        .start = start,
        .timeout_ms = timeout_ms,
        .deadline = .init(timeout_ms),
        .progress = progress,
    };
    child.stdout = null;
    child.stderr = null;
    defer for (output.pipes) |pipe| pipe.close(io);
    defer for (&output.streams) |*stream| stream.deinit(gpa);
    var code: ?u8 = null;
    var timed_out = false;
    {
        var reader: ?std.Thread = null;
        defer if (reader) |thread| thread.join();
        defer child.kill(io);
        reader = try std.Thread.spawn(.{}, WindowsOutput.drain, .{&output});
        while (true) {
            const end = output.deadline.load(.acquire);
            if (try @import("../store/os_fast.zig").waitWindowsProcess(handle, end -| watchElapsed(io, start))) {
                const term = try child.wait(io);
                if (term == .exited) code = term.exited;
                break;
            }
            if (end == output.deadline.load(.acquire)) {
                timed_out = true;
                break;
            }
        }
    }
    if (output.failure) |err| return err;
    const out = try output.streams[0].toOwnedSlice(gpa);
    errdefer gpa.free(out);
    return .{
        .stdout = out,
        .stderr = try output.streams[1].toOwnedSlice(gpa),
        .child_pid = handle,
        .timed_out = timed_out,
        .elapsed_ms = watchElapsed(io, start),
        .exit_code = code,
        .signal = null,
    };
}

test "climb watchdog renews once per start record, wherever reads split it" {
    const gpa = std.testing.allocator;
    const text = "a" ++ test_start ++ "b";
    for (0..text.len + 1) |cut| {
        var stream: std.ArrayListUnmanaged(u8) = .empty;
        defer stream.deinit(gpa);
        const first = try capture(gpa, &stream, text[0..cut], true);
        const second = try capture(gpa, &stream, text[cut..], true);
        try std.testing.expect(first != second);
        try std.testing.expectEqualStrings("ab", stream.items);
    }
    try std.testing.expectEqual(1_400, renewed(700, 200));
}
