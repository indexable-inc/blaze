//! Only the worker advances the session. Input stays readable during a trial,
//! so Stop can close its commit channel without waiting for the cell.
const std = @import("std");
const c = std.c;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const engine = @import("cell.zig");
const events = @import("../project/events.zig");
const common = @import("../fast/command.zig");
const heap = std.heap.page_allocator;

pub const help =
    \\blaze session [--session NAME] [--grant GRANT] [--behavior NAME=VALUE] [--limit SECONDS]
    \\  Send one JSON request per line, e.g. {"Cell":{"by":"alice","source":"1+1"}}.
    \\  Read one JSON event per line. Close stdin to finish pending requests.
    \\blaze session --session NAME --attach   read all events from the start
    \\
;

pub fn run(a: A, io: Io, args: []const S) !u8 {
    if (!@import("live_runtime.zig").supported) return error.LiveUnavailable;
    const attach = args.len > 0 and common.eq(args[args.len - 1], "--attach");
    const given = try @import("eval_cmd.zig").parseFlags(a, args[0 .. args.len - @intFromBool(attach)]) orelse
        return common.diagnose("{s}", .{help});
    const flags = given.flags;
    if (flags.json or (attach and (args.len != 3 or flags.session == null))) return common.diagnose("{s}", .{help});
    var server: Server = .{ .io = io, .base = .{
        .text = "",
        .options = given.options,
        .interactive = true,
        .seconds = flags.seconds orelse 60,
        .behaviors = flags.behaviors,
    } };
    defer server.pipe.deinit();
    server.pipe.publisher = .{ .context = &server, .send = Server.sendEvent };
    if (flags.session) |name| {
        if (name.len == 0 or name.len > 64) return error.InvalidSessionName;
        const root = try @import("../project/commands.zig").userHome();
        if (!std.fs.path.isAbsolute(root)) return error.InvalidHome;
        const home = try Io.Dir.openDirAbsolute(io, root, .{});
        defer home.close(io);
        const path = try std.fmt.allocPrint(a, ".blaze/session/{x}", .{name});
        const dir = try home.createDirPathOpen(io, path, .{
            .permissions = .fromMode(0o700),
            .open_options = .{ .follow_symlinks = false },
        });
        defer dir.close(io);
        if (attach) return follow(io, dir);
        const guard = dir.createFile(io, "lock", .{
            .truncate = false,
            .lock = .exclusive,
            .lock_nonblocking = true,
            .permissions = .fromMode(0o600),
        }) catch |err| return if (err == error.WouldBlock) error.SessionBusy else err;
        defer guard.close(io);
        // A reader follows an inode, never a name that can change sessions.
        var id: [16]u8 = undefined;
        try io.randomSecure(&id);
        const temp = std.fmt.bytesToHex(id, .lower);
        const file = try dir.createFile(io, &temp, .{
            .exclusive = true,
            .lock = .exclusive,
            .permissions = .fromMode(0o600),
        });
        defer file.close(io);
        var journal_path: S = &temp;
        defer dir.deleteFile(io, journal_path) catch |err| std.debug.print("session cleanup failed ({t})\n", .{err});
        try dir.rename(&temp, dir, "events", io);
        journal_path = "events";
        server.journal = file;
        try server.serve();
    } else try server.serve();
    return 0;
}

fn follow(io: Io, dir: Io.Dir) !u8 {
    const file = try dir.openFile(io, "events", .{ .follow_symlinks = false });
    defer file.close(io);
    var offset: u64 = 0;
    var buffer: [64 << 10]u8 = undefined;
    var done = false;
    while (true) {
        const n = try file.readPositional(io, &.{&buffer}, offset);
        if (n != 0) {
            try Io.File.stdout().writeStreamingAll(io, buffer[0..n]);
            offset = try std.math.add(u64, offset, n);
        } else if (done) return 0 else if (try file.tryLock(io, .shared)) {
            // Check EOF again after the writer releases the lock.
            done = true;
        } else try io.sleep(.fromMilliseconds(20), .awake);
    }
}

const Job = struct {
    memory: std.heap.ArenaAllocator,
    request: events.Request,
    bytes: usize,
};

const Server = struct {
    io: Io,
    base: engine.Cell,
    journal: ?Io.File = null,
    pipe: engine.Pipe = .{},
    current: u32 = 0,
    worker: ?std.Thread = null,
    control: c_int = -1,
    failure: ?anyerror = null,

    fn sendEvent(raw: *anyopaque, _: *const @import("cell_events.zig").Batch, event: events.Event) !void {
        const s: *Server = @ptrCast(@alignCast(raw));
        try s.send(event);
    }

    fn send(s: *Server, event: events.Event) !void {
        var arena = std.heap.ArenaAllocator.init(heap);
        defer arena.deinit();
        const line = try events.line(arena.allocator(), event);
        if (s.journal) |file| try file.writeStreamingAll(s.io, line);
        try Io.File.stdout().writeStreamingAll(s.io, line);
    }

    fn execute(s: *Server, next: Job, fd: c_int) void {
        defer _ = c.close(fd);
        var job = next;
        defer job.memory.deinit();
        s.pipe.runtime.requester = fd;
        defer s.pipe.runtime.requester = null;
        const answer = s.pipe.submit(job.memory.allocator(), s.io, s.base, job.request) catch |err| {
            s.failure = err;
            return;
        };
        if (job.request == .Cell) s.base.behaviors = &.{};
        for (answer) |event| s.send(event) catch |err| {
            s.failure = err;
            return;
        };
    }

    fn start(s: *Server, job: Job) !void {
        var pair: [2]c_int = undefined;
        if (c.socketpair(c.AF.UNIX, c.SOCK.STREAM, 0, &pair) != 0) return error.HostPipe;
        errdefer for (pair) |fd| {
            _ = c.close(fd);
        };
        for (pair) |fd| if (c.fcntl(fd, c.F.SETFD, @as(c_int, c.FD_CLOEXEC)) != 0) return error.HostPipe;
        s.current = if (job.request == .Cell) s.pipe.nextCell() else 0;
        s.control = pair[1];
        s.worker = try std.Thread.spawn(.{}, execute, .{ s, job, pair[0] });
    }

    fn join(s: *Server) void {
        const worker = s.worker orelse return;
        worker.join();
        _ = c.close(s.control);
        s.control = -1;
        s.worker = null;
        s.current = 0;
    }

    fn serve(s: *Server) !void {
        defer s.join();
        var queued: std.ArrayList(Job) = .empty;
        defer {
            for (queued.items) |*job| job.memory.deinit();
            queued.deinit(heap);
        }
        var waiting: usize = 0;
        var partial: std.ArrayList(u8) = .empty;
        defer partial.deinit(heap);
        var buffer: [64 << 10]u8 = undefined;
        var eof = false;
        while (true) {
            if (s.worker == null) {
                if (s.failure) |err| return err;
                if (queued.items.len > 0) {
                    try s.start(queued.items[0]);
                    waiting -= queued.orderedRemove(0).bytes;
                } else if (eof) {
                    if (partial.items.len != 0) return error.TruncatedRequest;
                    return;
                }
            }
            if (eof) {
                s.join();
                continue;
            }
            var poll = [_]c.pollfd{
                .{ .fd = 0, .events = c.POLL.IN, .revents = 0 },
                .{ .fd = s.control, .events = c.POLL.IN, .revents = 0 },
            };
            const n = c.poll(&poll, 2, -1);
            if (n < 0) {
                if (c.errno(n) == .INTR) continue;
                return error.HostPipe;
            }
            if (poll[1].revents != 0) {
                s.join();
                continue;
            }
            const count = Io.File.stdin().readStreaming(s.io, &.{&buffer}) catch |err| {
                if (err != error.EndOfStream) return err;
                eof = true;
                continue;
            };
            var rest: S = buffer[0..count];
            while (rest.len != 0) {
                const end = std.mem.indexOfScalar(u8, rest, '\n') orelse rest.len;
                if (end > (64 << 20) - partial.items.len) return error.RequestTooLarge;
                try partial.appendSlice(heap, rest[0..end]);
                if (end == rest.len) break;
                rest = rest[end + 1 ..];
                defer partial.clearRetainingCapacity();
                var memory = std.heap.ArenaAllocator.init(heap);
                errdefer memory.deinit();
                const a = memory.allocator();
                const req = try events.request(a, partial.items);
                if (req == .Stop) {
                    if (s.current != 0 and
                        req.Stop.cell == s.current and
                        c.shutdown(s.control, c.SHUT.WR) != 0 and
                        c.errno(-1) != .NOTCONN)
                    {
                        return error.HostPipe;
                    }
                    memory.deinit();
                    continue;
                }
                const job: Job = .{ .memory = memory, .request = req, .bytes = partial.items.len };
                if (s.worker == null) {
                    try s.start(job);
                } else {
                    if (queued.items.len >= 1024 or job.bytes > (64 << 20) - waiting) return error.SessionTooLarge;
                    try queued.append(heap, job);
                    waiting += job.bytes;
                }
            }
        }
    }
};
