//! CreateProcess supplies synchronous child handles and an overlapped reply pipe.
const std = @import("std");
const Io = std.Io;
const windows = std.os.windows;
const allocator = std.heap.page_allocator;

pub const marker = "--internal-jit-worker";
extern "kernel32" fn GetFileType(handle: windows.HANDLE) callconv(.winapi) u32;

pub fn entry(io: Io) !u8 {
    const file_type_pipe = 3;
    if (GetFileType(Io.File.stdin().handle) != file_type_pipe or
        GetFileType(Io.File.stdout().handle) != file_type_pipe) return 126;
    child_io = io;
    try @import("server.zig").serve();
    return 0;
}

threadlocal var child_io: Io = undefined;

pub fn read(bytes: []u8) !void {
    var rest = bytes;
    while (rest.len != 0) {
        const n = try Io.File.stdin().readStreaming(child_io, &.{rest});
        if (n == 0) return error.Disconnected;
        rest = rest[n..];
    }
}

pub fn write(bytes: []const u8) !void {
    try Io.File.stdout().writeStreamingAll(child_io, bytes);
}

// Keep inheritable ends private to this launch until CreateProcess closes them.
var spawn_lock: @import("../../fast/sync.zig").Lock = .{};

pub const Process = struct {
    backend: *Io.Threaded,
    child: std.process.Child,

    pub fn start() !Process {
        const backend = try allocator.create(Io.Threaded);
        errdefer allocator.destroy(backend);
        backend.* = .init(allocator, .{ .environ = .{ .block = .global } });
        errdefer backend.deinit();
        const io = backend.io();
        const path = try std.process.executablePathAlloc(io, allocator);
        defer allocator.free(path);
        spawn_lock.lock();
        defer spawn_lock.unlock();
        const child = try std.process.spawn(io, .{
            .exe = .{ .path = .cwd() },
            .argv = &.{ path, "run", marker },
            .stdin = .pipe,
            .stdout = .pipe,
        });
        return .{ .backend = backend, .child = child };
    }

    pub fn deinit(self: *Process) void {
        self.child.kill(self.backend.io());
        self.backend.deinit();
        allocator.destroy(self.backend);
    }

    pub fn send(self: *Process, bytes: []const u8) !void {
        self.child.stdin.?.writeStreamingAll(self.backend.io(), bytes) catch |err| switch (err) {
            error.BrokenPipe => return error.Disconnected,
            else => return err,
        };
    }

    pub fn receive(self: *Process, bytes: []u8, timeout_ms: u32) !void {
        const io = self.backend.io();
        const deadline: Io.Timeout = if (timeout_ms == 0) .none else .{ .deadline = .fromNow(io, .{
            .clock = .awake,
            .raw = .fromMilliseconds(timeout_ms),
        }) };
        var storage: [1]Io.Operation.Storage = undefined;
        var batch = Io.Batch.init(&storage);
        defer batch.cancel(io);
        var rest = bytes;
        while (rest.len != 0) {
            const data = [_][]u8{rest};
            _ = batch.add(.{ .file_read_streaming = .{ .file = self.child.stdout.?, .data = &data } });
            try batch.awaitConcurrent(io, deadline);
            const done = batch.next() orelse return error.MissingReadCompletion;
            const n = done.result.file_read_streaming catch |err| switch (err) {
                error.EndOfStream => return error.Disconnected,
                else => return err,
            };
            if (n == 0) return error.Disconnected;
            rest = rest[n..];
        }
    }
};
