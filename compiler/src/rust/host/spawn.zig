//! Linux std.process.spawn can fork the multithreaded driver. Use libc's
//! posix_spawn and hand only the two output pipes to the trusted supervisor.
const std = @import("std");
const c = struct {
    const close = std.c.close;
    const pid_t = c_int;
    // Linux libc spawn.h uses the same storage on musl and glibc.
    const posix_spawn_file_actions_t = extern struct { size: [2]c_int, actions: ?*anyopaque, padding: [16]c_int };
    extern "c" fn posix_spawn_file_actions_init(*posix_spawn_file_actions_t) c_int;
    extern "c" fn posix_spawn_file_actions_destroy(*posix_spawn_file_actions_t) c_int;
    extern "c" fn posix_spawn_file_actions_adddup2(*posix_spawn_file_actions_t, c_int, c_int) c_int;
    extern "c" fn posix_spawn(*pid_t, [*:0]const u8, *posix_spawn_file_actions_t, ?*anyopaque, [*]const ?[*:0]const u8, [*]const ?[*:0]const u8) c_int;
};
const Io = std.Io;
fn pipe() ![2]c_int {
    var pair: [2]c_int = undefined;
    if (std.os.linux.pipe2(&pair, .{ .CLOEXEC = true }) != 0) return error.HostPipeFailed;
    if (pair[0] < 3) {
        _ = c.close(pair[0]);
        _ = c.close(pair[1]);
        return error.MissingStandardDescriptors;
    }
    return pair;
}

fn start(a: std.mem.Allocator, args: []const []const u8) !std.process.Child {
    const argv = try a.allocSentinel(?[*:0]const u8, args.len, null);
    for (args, argv) |arg, *dest| dest.* = (try a.dupeSentinel(u8, arg, 0)).ptr;
    const out = try pipe();
    defer _ = c.close(out[1]);
    errdefer _ = c.close(out[0]);
    const err = try pipe();
    defer _ = c.close(err[1]);
    errdefer _ = c.close(err[0]);
    var actions: c.posix_spawn_file_actions_t = undefined;
    if (c.posix_spawn_file_actions_init(&actions) != 0) return error.HostSpawnActions;
    defer _ = c.posix_spawn_file_actions_destroy(&actions);
    if (c.posix_spawn_file_actions_adddup2(&actions, out[1], 1) != 0 or c.posix_spawn_file_actions_adddup2(&actions, err[1], 2) != 0) return error.HostSpawnActions;
    var pid: c.pid_t = undefined;
    const env = [_]?[*:0]const u8{null};
    if (c.posix_spawn(&pid, argv[0].?, &actions, null, @ptrCast(argv.ptr), @ptrCast(&env)) != 0) return error.HostSpawnFailed;
    return .{ .id = pid, .thread_handle = {}, .stdin = null, .stdout = .{ .handle = out[0], .flags = .{ .nonblocking = false } }, .stderr = .{ .handle = err[0], .flags = .{ .nonblocking = false } }, .request_resource_usage_statistics = false };
}

pub fn run(a: std.mem.Allocator, io: Io, opts: std.process.RunOptions) !std.process.RunResult {
    var child = try start(a, opts.argv);
    defer child.kill(io);
    var buf: Io.File.MultiReader.Buffer(2) = undefined;
    var mr: Io.File.MultiReader = undefined;
    mr.init(a, io, buf.toStreams(), &.{ child.stdout.?, child.stderr.? });
    defer mr.deinit();
    const out = mr.reader(0);
    const err = mr.reader(1);
    while (mr.fill(4096, opts.timeout)) |_| {
        if (out.buffered().len > opts.stdout_limit.toInt().? or err.buffered().len > opts.stderr_limit.toInt().?) return error.StreamTooLong;
    } else |e| switch (e) {
        error.EndOfStream => {},
        else => return e,
    }
    try mr.checkAnyError();
    return .{ .term = try child.wait(io), .stdout = try mr.toOwnedSlice(0), .stderr = try mr.toOwnedSlice(1) };
}

test "rust.host spawn type check" {
    if (@import("builtin").os.tag == .linux) _ = &run;
}
