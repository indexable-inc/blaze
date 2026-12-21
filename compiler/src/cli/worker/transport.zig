//! Duplex control channel. Guest stdout and stderr stay on their normal descriptors.
const std = @import("std");
const c = std.c;
const builtin = @import("builtin");
const darwin = builtin.os.tag == .macos;
const supported = builtin.cpu.arch == .aarch64 and (darwin or builtin.os.tag == .linux);
const now = @import("../../accel/platform.zig").now;
const os = @import("../../store/os_fast.zig");
const control = 3;
const marker = "__BLAZE_JIT_WORKER_FD";
extern "c" fn unsetenv(name: [*:0]const u8) c_int;

// Before CLI parsing, including in the Zig test runner. No process.Init yet.
fn startup() callconv(.c) void {
    const value = c.getenv(marker) orelse return;
    if (!std.mem.eql(u8, std.mem.span(value), "3")) return;
    var kind: c_int = undefined;
    var len: c.socklen_t = @sizeOf(c_int);
    if (c.getsockopt(control, c.SOL.SOCKET, c.SO.TYPE, &kind, &len) != 0 or kind != c.SOCK.STREAM) return;
    if (unsetenv(marker) != 0 or !closeOnExec(control)) c._exit(126);
    @import("server.zig").serve() catch c._exit(125);
    c._exit(0);
}

const constructor: *const fn () callconv(.c) void = &startup;
comptime {
    if (supported) @export(&constructor, .{
        .name = "blaze_worker_init",
        .section = if (darwin) "__DATA,__mod_init_func" else ".init_array",
    });
}

fn closeOnExec(fd: c_int) bool {
    return c.fcntl(fd, c.F.SETFD, @as(c_int, c.FD_CLOEXEC)) == 0;
}

const Actions = if (darwin) c.posix_spawn_file_actions_t else extern struct {
    allocated: c_int,
    used: c_int,
    actions: ?*anyopaque,
    padding: [16]c_int,
};
extern "c" fn posix_spawn_file_actions_init(actions: *Actions) c_int;
extern "c" fn posix_spawn_file_actions_destroy(actions: *Actions) c_int;
extern "c" fn posix_spawn_file_actions_adddup2(actions: *Actions, fd: c_int, new_fd: c_int) c_int;

pub const Process = struct {
    fd: c_int,
    pid: c_int,

    pub fn start() !Process {
        if (comptime !supported) return error.UnsupportedPlatform;
        var path_buf: [std.posix.PATH_MAX]u8 = undefined;
        const path: [*:0]const u8 = if (darwin) blk: {
            var len: u32 = path_buf.len;
            if (c._NSGetExecutablePath(&path_buf, &len) != 0) return error.ExecutablePathTooLong;
            break :blk @ptrCast(&path_buf);
        } else "/proc/self/exe";
        const argv = [_]?[*:0]const u8{ path, null };
        const parent = std.mem.span(c.environ);
        const a = std.heap.page_allocator;
        const env = try a.alloc(?[*:0]const u8, parent.len + 2);
        defer a.free(env);
        env[0] = marker ++ "=3";
        @memcpy(env[1..][0..parent.len], parent);
        env[parent.len + 1] = null;

        var pair: [2]c_int = undefined;
        const flags = if (darwin) 0 else c.SOCK.CLOEXEC;
        if (c.socketpair(c.AF.UNIX, c.SOCK.STREAM | flags, 0, &pair) != 0) return error.WorkerSocketFailed;
        if (pair[1] == control) std.mem.swap(c_int, &pair[0], &pair[1]);
        errdefer _ = c.close(pair[0]);
        defer _ = c.close(pair[1]);
        if (darwin and (!closeOnExec(pair[0]) or !closeOnExec(pair[1]))) return error.WorkerSocketFailed;
        var actions: Actions = undefined;
        if (posix_spawn_file_actions_init(&actions) != 0) return error.WorkerActionsFailed;
        defer _ = posix_spawn_file_actions_destroy(&actions);
        if (posix_spawn_file_actions_adddup2(&actions, pair[1], control) != 0) return error.WorkerActionsFailed;
        var pid: c_int = undefined;
        if (darwin) {
            // Exclude unrelated descriptors, including other workers' sockets
            // created concurrently before their F_SETFD.
            var attr: c.posix_spawnattr_t = undefined;
            if (c.posix_spawnattr_init(&attr) != 0) return error.WorkerActionsFailed;
            defer _ = c.posix_spawnattr_destroy(&attr);
            if (c.posix_spawnattr_setflags(&attr, .{ .CLOEXEC_DEFAULT = true }) != 0) return error.WorkerActionsFailed;
            for ([_]c_int{ 0, 1, 2 }) |fd| {
                if (fd == pair[0] or fd == pair[1] or c.fcntl(fd, c.F.GETFD) < 0) continue;
                if (c.posix_spawn_file_actions_addinherit_np(&actions, fd) != 0) return error.WorkerActionsFailed;
            }
            if (os.posix_spawn(&pid, path, @ptrCast(&actions), @ptrCast(&attr), &argv, env.ptr) != 0) return error.WorkerSpawnFailed;
        } else if (os.posix_spawn(&pid, path, &actions, null, &argv, env.ptr) != 0) return error.WorkerSpawnFailed;
        return .{ .pid = pid, .fd = pair[0] };
    }

    pub fn deinit(self: *Process) void {
        if (comptime !supported) return;
        _ = c.close(self.fd);
        _ = c.kill(self.pid, .KILL);
        var status: c_int = undefined;
        while (c.waitpid(self.pid, &status, 0) < 0) {
            if (c.errno(-1) != .INTR) break;
        }
    }

    pub fn send(self: *Process, bytes: []const u8) !void {
        if (comptime !supported) return error.UnsupportedPlatform;
        try writeAll(self.fd, bytes);
    }

    pub fn receive(self: *Process, bytes: []u8, timeout_ms: u32) !void {
        if (comptime !supported) return error.UnsupportedPlatform;
        try readAll(self.fd, bytes, if (timeout_ms == 0) null else now() +| @as(u64, timeout_ms) * std.time.ns_per_ms);
    }
};

pub fn read(bytes: []u8) !void {
    try readAll(control, bytes, null);
}

pub fn write(bytes: []const u8) !void {
    try writeAll(control, bytes);
}

fn readAll(fd: c_int, bytes: []u8, deadline: ?u64) !void {
    var rest = bytes;
    while (rest.len != 0) {
        if (deadline) |end| {
            const left = end -| now();
            if (left == 0) return error.Timeout;
            var fds = [_]c.pollfd{.{ .fd = fd, .events = c.POLL.IN, .revents = 0 }};
            const ms = std.math.divCeil(u64, left, std.time.ns_per_ms) catch return error.Timeout;
            const n = c.poll(&fds, 1, @intCast(@min(ms, std.math.maxInt(c_int))));
            if (n == 0) return error.Timeout;
            if (n < 0) {
                if (c.errno(n) == .INTR) continue;
                return error.WorkerPollFailed;
            }
        }
        const n = c.read(fd, rest.ptr, rest.len);
        if (n < 0 and c.errno(n) == .INTR) continue;
        if (n <= 0) return error.Disconnected;
        rest = rest[@intCast(n)..];
    }
}

fn writeAll(fd: c_int, bytes: []const u8) !void {
    var rest = bytes;
    while (rest.len != 0) {
        const n = c.send(fd, rest.ptr, rest.len, c.MSG.NOSIGNAL);
        if (n < 0 and c.errno(n) == .INTR) continue;
        if (n <= 0) return error.Disconnected;
        rest = rest[@intCast(n)..];
    }
}
