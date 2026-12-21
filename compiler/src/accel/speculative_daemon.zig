//! Apple Silicon macOS, link with -lc. Only the worker invokes published
//! code, so reuse of an inactive slot never races an outstanding call.
const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
const std = @import("std");
const builtin = @import("builtin");
const c = std.c;
const Atomic = std.atomic.Value;
const Allocator = std.mem.Allocator;
extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(addr: *anyopaque, len: usize) void;

// Native little endian. Stats returns valid request count including itself.
// Op 3 returns Output followed by out_len bytes. Ops 1 and 2 always return RpcResponse.
const Request = extern struct { magic: [4]u8 = "BLZR".*, op: u32 };
pub const RpcResponse = extern struct { status: u32, speculative_hits: u32, result: u64 };
const Output = extern struct { status: u32, out_len: u32, exit_code: u64 };

const Program = struct {
    words: [10]u32 = undefined,
    count: usize = 0,
    output: []const u8 = "",
    rest: []const u8,

    fn emit(p: *Program, w: u32) void {
        p.words[p.count] = w;
        p.count += 1;
    }
    fn take(p: *Program, t: []const u8) bool {
        p.rest = std.mem.trimStart(u8, p.rest, " \t\r\n");
        if (!std.mem.startsWith(u8, p.rest, t)) return false;
        p.rest = p.rest[t.len..];
        return true;
    }
    fn need(p: *Program, t: []const u8) !void {
        if (!p.take(t)) return error.InvalidSource;
    }
    fn literal(p: *Program, reg: u32) !u64 {
        _ = p.take("");
        var n: usize = 0;
        while (n < p.rest.len and (std.ascii.isAlphanumeric(p.rest[n]) or p.rest[n] == '_')) n += 1;
        var digits = p.rest[0..n];
        p.rest = p.rest[n..];
        if (std.mem.endsWith(u8, digits, "u64")) digits = digits[0 .. digits.len - 3];
        const value = try std.fmt.parseInt(u64, digits, 0);
        inline for (0..4) |i| {
            const part: u32 = @truncate((value >> (16 * i)) & 0xffff);
            if (i == 0 or part != 0) {
                const opcode: u32 = if (i == 0) 0xd2800000 else 0xf2800000;
                p.emit(opcode | (@as(u32, i) << 21) | (part << 5) | reg);
            }
        }
        return value;
    }
    fn compile(src: []const u8) !Program {
        var p = Program{ .rest = src };
        for ([_][]const u8{ "fn", "main", "(", ")", "->", "u64", "{" }) |t| try p.need(t);
        const print = p.take("print!");
        if (print) try p.need("(");
        if (p.take("\"")) {
            const end = std.mem.findScalar(u8, p.rest, '"') orelse return error.InvalidSource;
            p.output = p.rest[0..end];
            if (std.mem.findScalar(u8, p.output, '\\') != null) return error.UnsupportedEscape;
            p.rest = p.rest[end + 1 ..];
            if (print) try p.need(")");
            try p.need(";");
        } else if (print) return error.InvalidSource;
        try p.need("return");
        const a = try p.literal(0);
        const add = p.take("+");
        if (add or p.take("*")) {
            const b = try p.literal(1);
            if ((if (add) @addWithOverflow(a, b) else @mulWithOverflow(a, b))[1] != 0) return error.Overflow;
            p.emit(if (add) 0x8b010000 else 0x9b017c00);
        }
        try p.need(";");
        try p.need("}");
        _ = p.take("");
        if (p.rest.len != 0) return error.InvalidSource;
        p.emit(0xd65f03c0);
        return p;
    }
};

fn close(fd: c_int) void {
    _ = c.close(fd);
}
fn address(path: []const u8) !c.sockaddr.un {
    var addr = std.mem.zeroes(c.sockaddr.un);
    if (path.len == 0 or path.len >= addr.path.len or std.mem.findScalar(u8, path, 0) != null) return error.InvalidPath;
    addr.family = c.AF.UNIX;
    addr.len = @sizeOf(c.sockaddr.un);
    @memcpy(addr.path[0..path.len], path);
    return addr;
}
fn socket() !c_int {
    const fd = c.socket(c.AF.UNIX, c.SOCK.STREAM, 0);
    if (fd < 0) return error.Socket;
    errdefer close(fd);
    const yes: c_int = 1;
    if (c.setsockopt(fd, c.SOL.SOCKET, c.SO.NOSIGPIPE, &yes, 4) != 0) return error.SocketOption;
    return fd;
}
fn nonblocking(fd: c_int) !void {
    if (c.fcntl(fd, c.F.SETFL, @as(c_int, @bitCast(c.O{ .NONBLOCK = true }))) < 0) return error.Nonblocking;
}
fn send(fd: c_int, bytes: []const u8) !void {
    var pos: usize = 0;
    while (pos < bytes.len) {
        const n = c.write(fd, bytes[pos..].ptr, bytes.len - pos);
        if (n < 0 and c.errno(n) == .INTR) continue;
        if (n <= 0) return error.Write;
        pos += @intCast(n);
    }
}
fn register(kq: c_int, fd: c_int, notes: u32, tag: usize) !void {
    const ev = c.Kevent{ .ident = @intCast(fd), .filter = if (notes == 0) c.EVFILT.READ else c.EVFILT.VNODE, .flags = if (notes == 0) c.EV.ADD else c.EV.ADD | c.EV.CLEAR, .fflags = notes, .data = 0, .udata = tag };
    if (c.kevent(kq, &.{ev}, 1, &.{}, 0, null) < 0) return error.Register;
}
const Client = struct { fd: c_int = -1, req: Request = undefined, used: usize = 0 };
const notes_file = c.NOTE.WRITE | c.NOTE.EXTEND | c.NOTE.ATTRIB | c.NOTE.RENAME | c.NOTE.DELETE;

pub const SpeculativeDaemon = struct {
    allocator: Allocator,
    watch_path: [:0]u8,
    sock_path: [:0]u8,
    watch_fd: c_int = -1,
    parent_fd: c_int,
    listen_fd: c_int,
    shutdown_pipe: [2]c_int,
    kq: c_int,
    thread: std.Thread = undefined,
    ready: Atomic(bool) = .init(false),
    slab: []align(std.heap.page_size_min) u8,
    active_fn: Atomic(usize) = .init(0),
    speculative_hits: Atomic(u32) = .init(0),
    rpc_count: Atomic(u32) = .init(0),
    clients: [32]Client = @splat(.{}),
    sources: [2][65537]u8 = undefined,
    current: usize = 0,
    size: usize = 0,
    output: []const u8 = "",

    pub fn start(allocator: Allocator, watch_path: []const u8, sock_path: []const u8) !*SpeculativeDaemon {
        if (!supported) return error.UnsupportedPlatform;
        const addr = try address(sock_path);
        if (std.mem.findScalar(u8, watch_path, 0) != null or std.mem.eql(u8, watch_path, sock_path)) return error.InvalidPath;
        const self = try allocator.create(SpeculativeDaemon);
        errdefer allocator.destroy(self);
        const path = try allocator.dupeSentinel(u8, watch_path, 0);
        errdefer allocator.free(path);
        const sock = try allocator.dupeSentinel(u8, sock_path, 0);
        errdefer allocator.free(sock);
        const parent = try allocator.dupeSentinel(u8, std.fs.path.dirname(path) orelse ".", 0);
        defer allocator.free(parent);
        const dir = c.open(parent.ptr, .{ .ACCMODE = .RDONLY, .DIRECTORY = true });
        if (dir < 0) return error.OpenDirectory;
        errdefer close(dir);
        const slab = try std.posix.mmap(null, 65536, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        errdefer std.posix.munmap(slab);
        const kq = c.kqueue();
        if (kq < 0) return error.Kqueue;
        errdefer close(kq);
        var pipe: [2]c_int = undefined;
        if (c.pipe(&pipe) != 0) return error.Pipe;
        errdefer {
            close(pipe[0]);
            close(pipe[1]);
        }
        const fd = try socket();
        errdefer close(fd);
        try nonblocking(fd);
        self.* = .{ .allocator = allocator, .watch_path = path, .sock_path = sock, .parent_fd = dir, .listen_fd = fd, .shutdown_pipe = pipe, .kq = kq, .slab = slab };
        try register(kq, pipe[0], 0, 0);
        try register(kq, dir, c.NOTE.WRITE, 0);
        errdefer if (self.watch_fd >= 0) close(self.watch_fd);
        try self.reopen();
        try self.refresh();
        if (c.bind(fd, @ptrCast(&addr), addr.len) != 0) {
            if (c.errno(-1) != .ADDRINUSE) return error.Bind;
            var st: c.Stat = undefined;
            if (c.fstatat(c.AT.FDCWD, sock.ptr, &st, c.AT.SYMLINK_NOFOLLOW) != 0 or !c.S.ISSOCK(st.mode)) return error.PathInUse;
            const probe = try socket();
            defer close(probe);
            try nonblocking(probe);
            if (c.connect(probe, @ptrCast(&addr), addr.len) == 0 or c.errno(-1) != .CONNREFUSED) return error.PathInUse;
            if (c.unlink(sock.ptr) != 0) return error.Unlink;
            if (c.bind(fd, @ptrCast(&addr), addr.len) != 0) return error.Bind;
        }
        errdefer _ = c.unlink(sock.ptr);
        if (c.listen(fd, 32) != 0) return error.Listen;
        try register(kq, fd, 0, 0);
        self.thread = try std.Thread.spawn(.{}, loop, .{self});
        self.ready.store(true, .release);
        return self;
    }

    pub fn stop(self: *SpeculativeDaemon) void {
        if (!supported) return;
        send(self.shutdown_pipe[1], "x") catch |err| std.log.err("shutdown: {s}", .{@errorName(err)});
        close(self.shutdown_pipe[1]);
        self.thread.join();
        for (&self.clients) |*client| if (client.fd >= 0) close(client.fd);
        if (self.watch_fd >= 0) close(self.watch_fd);
        close(self.parent_fd);
        close(self.listen_fd);
        close(self.shutdown_pipe[0]);
        close(self.kq);
        if (c.unlink(self.sock_path.ptr) != 0) std.log.err("unlink {s}: {s}", .{ self.sock_path, @tagName(c.errno(-1)) });
        std.posix.munmap(self.slab);
        const allocator = self.allocator;
        allocator.free(self.watch_path);
        allocator.free(self.sock_path);
        allocator.destroy(self);
    }
    pub fn speculativeHits(self: *const SpeculativeDaemon) u32 {
        return self.speculative_hits.load(.acquire);
    }
    fn reopen(self: *SpeculativeDaemon) !void {
        if (self.watch_fd >= 0) close(self.watch_fd);
        self.watch_fd = -1;
        const fd = c.open(self.watch_path.ptr, .{ .ACCMODE = .RDONLY, .NONBLOCK = true });
        if (fd < 0) return error.OpenSource;
        errdefer close(fd);
        try register(self.kq, fd, notes_file, 0);
        self.watch_fd = fd;
    }
    fn refresh(self: *SpeculativeDaemon) !void {
        const next = self.current ^ 1;
        const buf = &self.sources[next];
        var n: usize = 0;
        while (n < buf.len) {
            const got = c.pread(self.watch_fd, buf[n..].ptr, buf.len - n, @intCast(n));
            if (got < 0 and c.errno(got) == .INTR) continue;
            if (got < 0) return error.ReadSource;
            if (got == 0) break;
            n += @intCast(got);
        }
        if (n == buf.len) return error.SourceTooLarge;
        const initial = self.active_fn.load(.monotonic) == 0;
        if (!initial and std.mem.eql(u8, self.sources[self.current][0..self.size], buf[0..n])) return;
        const p = try Program.compile(buf[0..n]);
        const bytes = std.mem.sliceAsBytes(p.words[0..p.count]);
        const dst = self.slab.ptr + next * 32768;
        pthread_jit_write_protect_np(0);
        @memcpy(dst[0..bytes.len], bytes);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(dst, bytes.len);
        self.output = p.output;
        self.current = next;
        self.size = n;
        self.active_fn.store(@intFromPtr(dst), .release);
        if (!initial) _ = self.speculative_hits.fetchAdd(1, .release);
    }
    fn respond(self: *SpeculativeDaemon, client: *Client) !void {
        const req = client.req;
        var resp = RpcResponse{ .status = 1, .speculative_hits = self.speculativeHits(), .result = 0 };
        if (std.mem.eql(u8, &req.magic, "BLZR") and req.op >= 1 and req.op <= 3) {
            const count = self.rpc_count.fetchAdd(1, .monotonic) +% 1;
            resp.status = 0;
            if (req.op == 2) {
                resp.result = count;
            } else {
                const fn_ptr = self.active_fn.load(.acquire);
                const f: *const fn () callconv(.c) u64 = @ptrFromInt(fn_ptr);
                resp.result = f();
                if (req.op == 3) {
                    const header = Output{ .status = 0, .out_len = @intCast(self.output.len), .exit_code = resp.result };
                    try send(client.fd, std.mem.asBytes(&header));
                    return send(client.fd, self.output);
                }
            }
        }
        try send(client.fd, std.mem.asBytes(&resp));
    }

    fn service(self: *SpeculativeDaemon, index: usize, fresh: bool) void {
        const client = &self.clients[index];
        var pending = false;
        defer if (!pending) {
            close(client.fd);
            client.* = .{};
        };
        const bytes = std.mem.asBytes(&client.req);
        while (client.used < bytes.len) {
            const n = c.read(client.fd, bytes[client.used..].ptr, bytes.len - client.used);
            if (n < 0) {
                switch (c.errno(n)) {
                    .INTR => continue,
                    .AGAIN => {
                        if (fresh) register(self.kq, client.fd, 0, index + 1) catch return;
                        pending = true;
                        return;
                    },
                    else => return,
                }
            }
            if (n == 0) return;
            client.used += @intCast(n);
        }
        self.respond(client) catch |err| std.log.warn("RPC: {s}", .{@errorName(err)});
    }

    fn accept(self: *SpeculativeDaemon) void {
        const fd = c.accept(self.listen_fd, null, null);
        if (fd < 0) return;
        nonblocking(fd) catch return close(fd);
        for (&self.clients, 0..) |*client, i| {
            if (client.fd >= 0) continue;
            client.fd = fd;
            return self.service(i, true);
        }
        close(fd);
    }

    fn loop(self: *SpeculativeDaemon) void {
        var events: [35]c.Kevent = undefined;
        while (true) {
            const n = c.kevent(self.kq, &.{}, 0, &events, events.len, null);
            if (n < 0) {
                if (c.errno(n) == .INTR) continue;
                std.log.err("kevent: {s}", .{@tagName(c.errno(n))});
                return;
            }
            const batch = events[0..@intCast(n)];
            var changed = false;
            var replace = false;
            for (batch) |ev| {
                const fd: c_int = @intCast(ev.ident);
                if (fd == self.shutdown_pipe[0]) return;
                if (ev.filter == c.EVFILT.VNODE) {
                    if (fd == self.parent_fd) {
                        // A rename or deletion may precede recreation by an arbitrary interval.
                        if (self.watch_fd < 0) replace = true;
                    } else {
                        changed = true;
                        if (ev.fflags & (c.NOTE.RENAME | c.NOTE.DELETE) != 0) replace = true;
                    }
                }
            }
            if (replace) self.reopen() catch |err| std.log.warn("reopen {s}: {s}", .{ self.watch_path, @errorName(err) });
            if ((replace or changed) and self.watch_fd >= 0) self.refresh() catch |err| std.log.warn("keeping previous code for {s}: {s}", .{ self.watch_path, @errorName(err) });
            for (batch) |ev| {
                if (ev.filter != c.EVFILT.READ) continue;
                if (ev.udata == 0) self.accept() else self.service(ev.udata - 1, false);
            }
        }
    }

    pub fn rpcRun(sock_path: []const u8) !RpcResponse {
        if (!supported) return error.UnsupportedPlatform;
        const addr = try address(sock_path);
        const fd = try socket();
        defer close(fd);
        if (c.connect(fd, @ptrCast(&addr), addr.len) != 0) return error.Connect;
        const req = Request{ .op = 1 };
        try send(fd, std.mem.asBytes(&req));
        var resp: RpcResponse = undefined;
        const bytes = std.mem.asBytes(&resp);
        var pos: usize = 0;
        while (pos < bytes.len) {
            const n = c.read(fd, bytes[pos..].ptr, bytes.len - pos);
            if (n < 0 and c.errno(n) == .INTR) continue;
            if (n <= 0) return error.ReadResponse;
            pos += @intCast(n);
        }
        return resp;
    }
};
pub const rpcRun = SpeculativeDaemon.rpcRun;

fn writeVersion(path: [:0]const u8, src: []const u8, create: bool) !void {
    const fd = c.open(path.ptr, .{ .ACCMODE = .WRONLY, .TRUNC = true, .CREAT = create, .EXCL = create, .NOFOLLOW = true }, @as(c_int, 0o600));
    if (fd < 0) return error.OpenTestFile;
    defer close(fd);
    try send(fd, src);
}

test "vnode update publishes before the next Run" {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const path = "/tmp/blaze_accel_spec_main.rs";
    const sock = "/tmp/blaze_accel_spec.sock";
    try writeVersion(path, "fn main() -> u64 { return 1; }\n", true);
    defer _ = c.unlink(path);
    const daemon = try SpeculativeDaemon.start(std.testing.allocator, path, sock);
    defer daemon.stop();
    const initial = try rpcRun(sock);
    try std.testing.expect(initial.status == 0 and initial.result == 1 and initial.speculative_hits == 0);
    try std.testing.expectEqual(0, daemon.speculativeHits());
    try writeVersion(path, "fn main() -> u64 { return 99; }\n", false);
    const Timestamp = std.Io.Clock.Timestamp;
    const io = std.testing.io;
    const start = Timestamp.now(io, .boot);
    while (daemon.speculativeHits() == 0 and start.durationTo(Timestamp.now(io, .boot)).raw.toNanoseconds() < 500_000_000) {
        _ = c.nanosleep(&.{ .sec = 0, .nsec = 200_000 }, null);
    }
    try std.testing.expectEqual(1, daemon.speculativeHits());
    const t0 = Timestamp.now(io, .boot);
    const resp = try rpcRun(sock);
    const t1 = Timestamp.now(io, .boot);
    const ns = t0.durationTo(t1).raw.toNanoseconds();
    std.debug.print("RPC-to-output: {d:.3} µs\n", .{@as(f64, @floatFromInt(ns)) / 1000});
    try std.testing.expect(resp.status == 0 and resp.result == 99 and resp.speculative_hits == 1);
    try std.testing.expectEqual(1, daemon.speculativeHits());
    if (builtin.mode == .fast) try std.testing.expect(ns < 100_000);
}
