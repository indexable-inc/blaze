//! A sandboxed worker accepts one request only. Its deny-default policy
//! remains in force until exit, including while sending the reply.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Bytes = []const u8;
const images = @import("../../codegen/jit_image.zig");
const jit = @import("../../codegen/jit.zig");
const sfi = @import("../../codegen/sfi/in_daemon_sfi.zig");
const sandbox_init = @import("../../fast/os_fast.zig").sandbox_init;

pub const Request = union(enum) {
    repl: images.Image,
    env: struct { image: Bytes, input: *const [65536]u8, caps: u32 },
};

pub const Result = struct { value: u64, stdout: Bytes };
pub const repl_limit = 1 << 20;
pub const env_limit = 4096;

pub fn encode(a: Allocator, request: Request) !Bytes {
    var buf = std.Io.Writer.Allocating.init(a);
    errdefer buf.deinit();
    const w = &buf.writer;
    switch (request) {
        .repl => |image| {
            try w.writeByte(0);
            const bytes = try images.encode(a, image);
            defer a.free(bytes);
            try w.writeAll(bytes);
        },
        .env => |env| {
            try w.writeByte(1);
            try w.writeInt(u32, env.caps, .little);
            try w.writeAll(env.input);
            try w.writeAll(env.image);
        },
    }
    return buf.toOwnedSlice();
}

pub fn execute(a: Allocator, bytes: Bytes) !Result {
    if (comptime !sfi.supported) return error.UnsupportedPlatform;
    if (bytes.len < 1) return error.Corrupt;
    _ = std.c.alarm(5);
    return switch (bytes[0]) {
        0 => repl(a, try images.decode(a, bytes[1..])),
        1 => envGuest(a, bytes[1..]),
        else => error.Corrupt,
    };
}

fn restrict() !void {
    if (sandbox_init("(version 1)(deny default)", 0, null) != 0) return error.SandboxFailed;
}

fn envGuest(a: Allocator, bytes: Bytes) !Result {
    const start = 4 + 65536;
    if (bytes.len <= start or bytes.len > start + 65536 or bytes.len % 4 != 0) return error.Corrupt;
    const caps = std.mem.readInt(u32, bytes[0..4], .little);
    const words = try a.alloc(u32, (bytes.len - start) / 4);
    @memcpy(std.mem.sliceAsBytes(words), bytes[start..]);
    var guest = sfi.loadGuest(words) catch return error.GuestFailed;
    defer guest.deinit();
    const output = try a.alloc(u8, env_limit);
    try restrict();
    @memcpy(guest.heap(), bytes[4..start]);
    const result = sfi.invoke(&guest, caps, 0) catch return error.GuestFailed;
    if (result.stdout.len > output.len) return error.GuestFailed;
    @memcpy(output[0..result.stdout.len], result.stdout);
    return .{ .value = @as(u8, @truncate(result.value)), .stdout = output[0..result.stdout.len] };
}

// Drain concurrently even after overflow, so a large print cannot block
// the guest on a full pipe and turn an output error into a timeout.
const Capture = struct {
    fd: c_int,
    buffer: []u8,
    len: usize = 0,
    failed: bool = false,

    fn drain(self: *Capture) void {
        defer _ = std.c.close(self.fd);
        var buf: [8192]u8 = undefined;
        while (true) {
            const n = std.c.read(self.fd, &buf, buf.len);
            if (n == 0) return;
            if (n < 0) {
                if (std.c.errno(n) == .INTR) continue;
                self.failed = true;
                return;
            }
            const count: usize = @intCast(n);
            if (count > self.buffer.len - self.len) self.failed = true;
            if (!self.failed) {
                @memcpy(self.buffer[self.len..][0..count], buf[0..count]);
                self.len += count;
            }
        }
    }
};

fn repl(a: Allocator, image: images.Image) !Result {
    if (image.kind != .scalar and image.kind != .void_ret) return error.Corrupt;
    const loaded = jit.JitArena.loadNamed(a, &image.compiled, null) catch return error.JitLoadFailed;
    const output = try a.alloc(u8, repl_limit);
    var fds: [2]c_int = undefined;
    if (std.c.pipe(&fds) != 0) return error.OutputCaptureFailed;
    // The CLI itself can start with stdin or stdout already closed.
    if (fds[0] < 2) {
        const reader = std.c.fcntl(fds[0], std.c.F.DUPFD, @as(c_int, 4));
        if (reader < 0) return error.OutputCaptureFailed;
        _ = std.c.close(fds[0]);
        fds[0] = reader;
    }
    if (fds[1] != 1) {
        if (std.c.dup2(fds[1], 1) < 0) return error.OutputCaptureFailed;
        _ = std.c.close(fds[1]);
    }
    _ = std.c.close(0);
    var capture = Capture{ .fd = fds[0], .buffer = output };
    const thread = std.Thread.spawn(.{}, Capture.drain, .{&capture}) catch return error.OutputCaptureFailed;
    const value = blk: {
        defer thread.join();
        defer _ = std.c.close(1);
        try restrict();
        break :blk loaded.call0(image.main) catch return error.JitExecutionFailed;
    };
    if (capture.failed) return error.OutputCaptureFailed;
    return .{ .value = value, .stdout = output[0..capture.len] };
}
