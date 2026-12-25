//! The session lock serializes clients. Its private directory holds a listener
//! whose lifetime spans invocations. Only the client binds or removes the name.
const std = @import("std");
const builtin = @import("builtin");
const c = std.c;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const engine = @import("cell.zig");
const wire = @import("../project/live_wire.zig");
const hash = @import("../store/file_hash.zig");
const heap = std.heap;
const mem = std.mem;
const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;

const events = @import("../project/events.zig");
const Batch = @import("cell_events.zig").Batch;
// Use the same event lines across the persistent daemon boundary. In
// particular, stdout may not be UTF-8, even when the next chunk completes it.
const Answer = struct {
    /// Null while the cell runs. Such a part has the events up to an output, so that they stay when the cell is
    /// stopped.
    status: ?u8,
    snapshot: ?S,
    did: []const @import("behavior.zig").Did,
    say: bool,
    output: S,
    diagnostics_text: S,

    fn encode(a: A, r: engine.Result, last: bool) !S {
        var out: Io.Writer.Allocating = .init(a);
        const meta: Answer = .{
            .status = if (last) r.status else null,
            .snapshot = r.snapshot,
            .did = r.did,
            .say = r.say,
            .output = r.output,
            .diagnostics_text = r.diagnostics_text,
        };
        try std.json.Stringify.value(meta, .{}, &out.writer);
        try out.writer.writeByte('\n');
        for (r.events) |event| {
            const line = try events.line(heap.page_allocator, event);
            defer heap.page_allocator.free(line);
            try out.writer.writeAll(line);
        }
        return out.written();
    }

    const Part = struct { last: bool, result: engine.Result };

    fn decode(a: A, data: S) !Part {
        if (!mem.endsWith(u8, data, "\n")) return error.HostFrame;
        var lines = mem.splitScalar(u8, data[0 .. data.len - 1], '\n');
        const meta = try std.json.parseFromSliceLeaky(Answer, a, lines.next() orelse return error.HostFrame, .{});
        var items: std.ArrayList(events.Event) = .empty;
        while (lines.next()) |line| try items.append(a, try events.event(a, line));
        return .{
            .last = meta.status != null,
            .result = .{
                .status = meta.status orelse 0,
                .snapshot = meta.snapshot,
                .did = meta.did,
                .say = meta.say,
                .output = meta.output,
                .diagnostics_text = meta.diagnostics_text,
                .events = items.items,
            },
        };
    }

    /// The requester has the connection in `context`.
    fn publish(context: *anyopaque, batch: *const Batch, event: events.Event) !void {
        const fd: *const c_int = @ptrCast(@alignCast(context));
        var arena = heap.ArenaAllocator.init(heap.page_allocator);
        defer arena.deinit();
        try send(
            fd.*,
            try encode(
                arena.allocator(),
                .{ .status = 0, .diagnostics_text = "", .did = batch.did, .say = batch.say, .events = &.{event} },
                false,
            ),
        );
    }
};

const Grants = struct {
    net: bool,
    audio: bool,
    read: []const S,
    write: []const S,
    env: []const S,

    // Don't send environment values or accept a different directory behind
    // the same relative path. A process keeps its original sandbox for life.
    fn identity(g: Grants, a: A, io: Io, exe: S) !hash.Digest {
        var h = std.crypto.hash.Blake3.init(.{});
        const cwd = Io.Dir.cwd();
        hash.add(&h, try cwd.realPathFileAlloc(io, ".", a));
        hash.add(&h, exe);
        const stat = try cwd.statFile(io, exe, .{});
        hash.add(&h, mem.asBytes(&stat.inode));
        const changed: i128 = stat.ctime.nanoseconds;
        hash.add(&h, mem.asBytes(&changed));
        hash.add(&h, try std.json.Stringify.valueAlloc(a, g, .{}));
        for ([_][]const S{ g.read, g.write }) |paths| {
            for (paths) |path| hash.add(&h, try cwd.realPathFileAlloc(io, path, a));
        }
        const env = try @import("../fast/os_fast.zig").environment(a);
        for (g.env) |key| {
            const value = env.get(key);
            h.update(&.{@intFromBool(value != null)});
            if (value) |bytes| hash.add(&h, bytes);
        }
        return hash.finish(&h);
    }
};

const Request = struct {
    scope: hash.Digest,
    grants: Grants,
    seconds: u32,
    text: S,
    behaviors: []const S,
    snapshot: S,
    json: bool,
    interactive: bool,

    fn run(
        req: Request,
        a: A,
        io: Io,
        runtime: *engine.Runtime,
        scope: *?hash.Digest,
        requester: *c_int,
    ) !engine.Result {
        const key = try req.grants.identity(a, io, try std.process.executablePathAlloc(io, a));
        if (!mem.eql(u8, &key, &req.scope) or (scope.* != null and !mem.eql(u8, &key, &scope.*.?))) return .{
            .status = 2,
            .snapshot = try engine.forget(a, req.snapshot),
            .diagnostics_text = "This session needs the original compiler, directory, grants and granted environment. Use another session name to change them.\n",
        };
        scope.* = key;
        return engine.evaluate(a, io, .{
            .runtime = runtime,
            .publisher = .{ .context = requester, .send = Answer.publish },
            .options = .{
                .build = .{},
                .restricted = true,
                .net = req.grants.net,
                .audio = req.grants.audio,
                .read = req.grants.read,
                .write = req.grants.write,
                .env = req.grants.env,
            },
            .seconds = req.seconds,
            .text = req.text,
            .behaviors = req.behaviors,
            .snapshot = req.snapshot,
            .json = req.json,
            .interactive = req.interactive,
        });
    }
};

const endpoint = "live.sock";
const pthread_fchdir_np = @import("../fast/os_fast.zig").pthread_fchdir_np;

fn socket() !c_int {
    const fd = c.socket(c.AF.UNIX, c.SOCK.STREAM, 0);
    if (fd < 0) return error.LiveUnavailable;
    errdefer _ = c.close(fd);
    if (c.fcntl(fd, c.F.SETFD, @as(c_int, c.FD_CLOEXEC)) != 0) return error.LiveUnavailable;
    return fd;
}

// sun_path is only 104 bytes. Resolve against the locked directory on this
// thread alone, restoring the process cwd before starting the server.
fn address(dir: Io.Dir, fd: c_int, comptime bind: bool) !c.E {
    var addr: c.sockaddr.un = .{ .path = @splat(0) };
    @memcpy(addr.path[0..endpoint.len], endpoint);
    if (pthread_fchdir_np(dir.handle) != 0) return error.SessionDirectory;
    const rc = if (bind) c.bind(fd, @ptrCast(&addr), addr.len) else c.connect(fd, @ptrCast(&addr), addr.len);
    const status = c.errno(rc);
    if (pthread_fchdir_np(-1) != 0) return error.SessionDirectory;
    return status;
}

fn connect(dir: Io.Dir, io: Io) !?c_int {
    const fd = try socket();
    errdefer _ = c.close(fd);
    const status = try address(dir, fd, false);
    if (status == .SUCCESS) return fd;
    if (status == .ACCES or status == .PERM) return error.LiveUnavailable;
    if (status == .CONNREFUSED) {
        try dir.deleteFile(io, endpoint);
    } else if (status != .NOENT) return error.SessionConnect;
    _ = c.close(fd);
    return null;
}

fn start(dir: Io.Dir, io: Io, exe: S) !c_int {
    const listener = try socket();
    defer _ = c.close(listener);
    if (try address(dir, listener, true) != .SUCCESS or c.listen(listener, 1) != 0) return error.LiveUnavailable;
    const file: Io.File = .{ .handle = listener, .flags = .{ .nonblocking = false } };
    _ = std.process.spawn(io, .{
        .argv = &.{ exe, "__live_server" },
        .stdin = .{ .file = file },
        .stdout = .ignore,
        .stderr = .ignore,
        .pgid = 0,
    }) catch return error.LiveUnavailable;
    return try connect(dir, io) orelse error.LiveUnavailable;
}

// Includes the encoded session record and cell, or record and captured output.
const max_frame = 512 << 20;

fn send(fd: c_int, data: S) !void {
    if (data.len > max_frame) return error.SessionTooLarge;
    var size: [4]u8 = undefined;
    mem.writeInt(u32, &size, @intCast(data.len), .little);
    try wire.write(fd, &size);
    try wire.write(fd, data);
}

fn receive(a: A, fd: c_int) !S {
    var size: [4]u8 = undefined;
    if (!try wire.read(fd, &size)) return error.HostPipe;
    const n = mem.readInt(u32, &size, .little);
    if (n > max_frame) return error.SessionTooLarge;
    const data = try a.alloc(u8, n);
    if (!try wire.read(fd, data)) return error.HostPipe;
    return data;
}

pub fn submit(a: A, io: Io, dir: Io.Dir, cell: engine.Cell) !engine.Result {
    if (!supported) return error.LiveUnavailable;
    try @import("live_runtime.zig").needLibrary(io);
    const exe = try std.process.executablePathAlloc(io, a);
    const opts = cell.options;
    const grants: Grants = .{
        .net = opts.net,
        .audio = opts.audio,
        .read = opts.read,
        .write = opts.write,
        .env = opts.env,
    };
    const req: Request = .{
        .scope = try grants.identity(a, io, exe),
        .grants = grants,
        .seconds = cell.seconds,
        .text = cell.text,
        .behaviors = cell.behaviors,
        .snapshot = cell.snapshot orelse "",
        .json = cell.json,
        .interactive = cell.interactive,
    };
    const data = try std.json.Stringify.valueAlloc(a, req, .{});
    const fd = try connect(dir, io) orelse try start(dir, io, exe);
    defer _ = c.close(fd);
    // No retry after this point. Even a lost reply can mean a committed cell.
    try send(fd, data);
    var earlier: std.ArrayList(events.Event) = .empty;
    // The host bounds what a cell prints, so the parts end. A lost connection is an error.
    while (true) {
        var part = try Answer.decode(a, try receive(a, fd));
        if (cell.stream_view) |view| {
            if (part.last) return part.result;
            const out = cell.stream_writer.?;
            try view.show(part.result, out);
            try out.flush();
            continue;
        }
        try earlier.appendSlice(a, part.result.events);
        if (!part.last) continue;
        part.result.events = earlier.items;
        return part.result;
    }
}

pub fn stop(a: A, io: Io, dir: Io.Dir) !void {
    if (!supported) return;
    const fd = try connect(dir, io) orelse return;
    defer _ = c.close(fd);
    try send(fd, "");
    if ((try receive(a, fd)).len != 0) return error.HostFrame;
    try dir.deleteFile(io, endpoint);
}

fn accept() !?c_int {
    var poll = [_]c.pollfd{.{ .fd = 0, .events = c.POLL.IN, .revents = 0 }};
    while (true) {
        const ready = c.poll(&poll, 1, 30 * 60 * 1000);
        if (ready == 0) return null;
        if (ready < 0) {
            if (c.errno(ready) == .INTR) continue;
            return error.SessionConnect;
        }
        const fd = c.accept(0, null, null);
        if (fd >= 0) return fd;
        if (c.errno(fd) != .INTR) return error.SessionConnect;
    }
}

pub fn serve(_: A, io: Io, args: []const S) !u8 {
    if (!supported or args.len != 0) return error.LiveUnavailable;
    var runtime: engine.Runtime = .{};
    var scope: ?hash.Digest = null;
    var stopping: ?c_int = null;
    defer if (stopping) |fd| {
        _ = c.close(fd);
    };
    {
        defer runtime.deinit();
        while (try accept()) |fd| {
            defer if (stopping == null) {
                _ = c.close(fd);
            };
            if (c.fcntl(fd, c.F.SETFD, @as(c_int, c.FD_CLOEXEC)) != 0) return error.SessionConnect;
            var arena = heap.ArenaAllocator.init(heap.page_allocator);
            defer arena.deinit();
            const a = arena.allocator();
            // An interrupted front end can vanish mid-frame. The next
            // connection starts a new frame against the same live values.
            const data = receive(a, fd) catch |err| {
                if (err == error.HostPipe or err == error.HostFrame) continue;
                return err;
            };
            if (data.len == 0) {
                stopping = fd;
                break;
            }
            const req = try std.json.parseFromSliceLeaky(Request, a, data, .{});
            runtime.requester = fd;
            var requester = fd;
            const result = req.run(a, io, &runtime, &scope, &requester) catch |err| blk: {
                var log = Io.Writer.Allocating.init(a);
                try engine.refuse(&log.writer, err);
                break :blk engine.Result{
                    .status = 2,
                    .diagnostics_text = log.written(),
                    .snapshot = try engine.forget(a, req.snapshot),
                };
            };
            send(fd, try Answer.encode(a, result, true)) catch |err| {
                if (err != error.HostPipe) return err;
            };
        }
    }
    if (stopping) |fd| try send(fd, "");
    return 0;
}
