const std = @import("std");
const os = @import("builtin").os.tag;
const c = std.c;
const limit = 65536;
pub const Op = enum(u8) { ping = 1, query_file = 2, dirty_items = 3, shutdown = 4 };
pub const Status = enum(u8) { ok = 0, not_found = 1, bad_request = 2, internal_error = 3 };
pub const Response = struct { status: Status, sig_changed_count: u32, body_only_changed_count: u32, total_items: u32, elapsed_ns: u64 };
fn address(path: []const u8) !c.sockaddr.un {
    var addr: c.sockaddr.un = .{ .path = @splat(0) };
    if (path.len >= addr.path.len) return error.NameTooLong;
    if (path.len == 0 or std.mem.indexOfScalar(u8, path, 0) != null) return error.InvalidPath;
    @memcpy(addr.path[0..path.len], path);
    return addr;
}
fn socket() !i32 {
    const fd = c.socket(c.AF.UNIX, c.SOCK.STREAM, 0);
    if (fd < 0) return error.SocketFailed;
    return fd;
}
fn protect(fd: i32) !void {
    if (os == .linux) return;
    const one: i32 = 1;
    if (c.setsockopt(fd, c.SOL.SOCKET, c.SO.NOSIGPIPE, &one, 4) != 0) return error.SocketOptionFailed;
}
fn send(fd: i32, bytes: []const u8) !void {
    var rest = bytes;
    while (rest.len != 0) {
        const n = if (os == .linux) c.send(fd, rest.ptr, rest.len, std.os.linux.MSG.NOSIGNAL) else c.write(fd, rest.ptr, rest.len);
        if (n < 0 and std.posix.errno(n) == .INTR) continue;
        if (n <= 0) return error.WriteFailed;
        rest = rest[@intCast(n)..];
    }
}
fn read(fd: i32, bytes: []u8, wake: ?i32) !void {
    var rest = bytes;
    while (rest.len != 0) {
        if (wake) |w| {
            var p = [_]c.pollfd{ .{ .fd = w, .events = c.POLL.IN, .revents = 0 }, .{ .fd = fd, .events = c.POLL.IN, .revents = 0 } };
            const result = c.poll(&p, 2, 5000);
            if (result < 0 and std.posix.errno(result) == .INTR) continue;
            if (result <= 0) return error.Interrupted;
            if (p[0].revents != 0) return error.Stopping;
        }
        const n = c.read(fd, rest.ptr, rest.len);
        if (n < 0 and std.posix.errno(n) == .INTR) continue;
        if (n <= 0) return error.ReadFailed;
        rest = rest[@intCast(n)..];
    }
}
pub fn reply(fd: i32, r: Response) !void {
    var b: [25]u8 = undefined;
    std.mem.writeInt(u32, b[0..4], 21, .little);
    b[4] = @backingInt(r.status);
    std.mem.writeInt(u32, b[5..9], r.sig_changed_count, .little);
    std.mem.writeInt(u32, b[9..13], r.body_only_changed_count, .little);
    std.mem.writeInt(u32, b[13..17], r.total_items, .little);
    std.mem.writeInt(u64, b[17..25], r.elapsed_ns, .little);
    try send(fd, &b);
}
pub const Client = struct {
    pub fn request(socket_path: []const u8, op: Op, payload: []const u8) !Response {
        if (os != .macos and os != .linux) return error.UnsupportedPlatform;
        if (payload.len >= limit) return error.RequestTooLarge;
        const addr = try address(socket_path);
        const fd = try socket();
        defer _ = c.close(fd);
        try protect(fd);
        if (c.connect(fd, @ptrCast(&addr), if (os == .linux) @sizeOf(c.sockaddr.un) else addr.len) != 0) return error.ConnectFailed;
        var b: [25]u8 = undefined;
        std.mem.writeInt(u32, b[0..4], @intCast(1 + payload.len), .little);
        b[4] = @backingInt(op);
        try send(fd, b[0..5]);
        try send(fd, payload);
        try read(fd, &b, null);
        if (std.mem.readInt(u32, b[0..4], .little) != 21 or b[4] > @backingInt(Status.internal_error)) return error.InvalidResponse;
        return .{
            .status = @fromBackingInt(@intCast(b[4])),
            .sig_changed_count = std.mem.readInt(u32, b[5..9], .little),
            .body_only_changed_count = std.mem.readInt(u32, b[9..13], .little),
            .total_items = std.mem.readInt(u32, b[13..17], .little),
            .elapsed_ns = std.mem.readInt(u64, b[17..25], .little),
        };
    }
    pub fn ping(socket_path: []const u8) !Response {
        return request(socket_path, .ping, "");
    }
    pub fn queryFile(socket_path: []const u8, path: []const u8) !Response {
        return request(socket_path, .query_file, path);
    }
    pub fn dirtyItems(socket_path: []const u8) !Response {
        return request(socket_path, .dirty_items, "");
    }
    pub fn shutdown(socket_path: []const u8) !Response {
        return request(socket_path, .shutdown, "");
    }
};

test "store.daemon a request and its response survive the wire" {
    if (os != .macos and os != .linux) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var buf: [std.posix.PATH_MAX]u8 = undefined;
    const dir = buf[0..try tmp.dir.realPath(t.io, &buf)];
    const path = try std.fmt.allocPrint(t.allocator, "{s}/s", .{dir});
    defer t.allocator.free(path);
    // The kernel's limit on socket paths, not ours: a deep checkout exceeds it.
    if (path.len >= @typeInfo(@FieldType(c.sockaddr.un, "path")).array.len) return error.SkipZigTest;
    const addr = try address(path);
    const listener = try socket();
    defer _ = c.close(listener);
    try t.expectEqual(0, c.bind(listener, @ptrCast(&addr), if (os == .linux) @sizeOf(c.sockaddr.un) else addr.len));
    try t.expectEqual(0, c.listen(listener, 1));
    const answer: Response = .{ .status = .not_found, .sig_changed_count = 1, .body_only_changed_count = 2, .total_items = 3, .elapsed_ns = 1 << 40 };
    const Server = struct {
        fn run(fd: i32, r: Response, got: *anyerror![8]u8) void {
            got.* = serve(fd, r);
        }
        fn serve(fd: i32, r: Response) anyerror![8]u8 {
            const peer = c.accept(fd, null, null);
            if (peer < 0) return error.AcceptFailed;
            defer _ = c.close(peer);
            var frame: [8]u8 = undefined;
            try read(peer, &frame, null);
            try reply(peer, r);
            return frame;
        }
    };
    var got: anyerror![8]u8 = error.NotServed;
    const thread = try std.Thread.spawn(.{}, Server.run, .{ listener, answer, &got });
    const response = Client.queryFile(path, "abc");
    thread.join();
    try t.expectEqualDeep(answer, try response);
    try t.expectEqualSlices(u8, "\x04\x00\x00\x00\x02abc", &try got);
}
