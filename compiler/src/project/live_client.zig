//! Replies borrow the client's buffers until the next request.
const std = @import("std");
const c = std.c;
const os = @import("builtin").os.tag;
const confined = @import("confined.zig");
const wire = @import("live_wire.zig");
pub const Slot = wire.Slot;
pub const Limits = wire.Limits;
pub const Reply = wire.Reply;

fn pair() ![2]c_int {
    var fds: [2]c_int = undefined;
    if (c.socketpair(c.AF.UNIX, c.SOCK.STREAM | (if (os == .macos) 0 else c.SOCK.CLOEXEC), 0, &fds) != 0) {
        return error.HostPipe;
    }
    errdefer for (fds) |fd| {
        _ = c.close(fd);
    };
    for (fds) |fd| {
        if (fd <= 2) return error.ClosedStandardStream;
        if (os == .macos and c.fcntl(fd, c.F.SETFD, @as(c_int, c.FD_CLOEXEC)) != 0) return error.HostPipe;
    }
    return fds;
}

fn file(fd: c_int) std.Io.File {
    return .{ .handle = fd, .flags = .{ .nonblocking = false } };
}

pub const Client = struct {
    host: confined.Host,
    io: std.Io,
    input: c_int,
    output: c_int,
    frame: *wire.Frame,
    slots: []Slot,
    requester: ?c_int = null,
    observer: ?struct {
        context: *anyopaque,
        output: *const fn (*anyopaque, @import("events.zig").Stream, []const u8) anyerror!void,
    } = null,

    /// Keep the arena alive through close. Include the module directory in may.read.
    pub fn start(a: std.mem.Allocator, io: std.Io, may: confined.May, blaze: []const u8) !Client {
        if (os != .macos and os != .linux) return error.GapLiveHost;
        const f = try a.create(wire.Frame);
        f.pos = 0;
        f.len = 0;
        const slots = try a.alloc(Slot, wire.max_slots);
        const in = try pair();
        defer _ = c.close(in[0]);
        errdefer _ = c.close(in[1]);
        const out = try pair();
        defer _ = c.close(out[1]);
        errdefer _ = c.close(out[0]);
        return .{
            .host = try confined.startHost(a, io, may, blaze, file(in[0]), file(out[1])),
            .io = io,
            .input = in[1],
            .output = out[0],
            .frame = f,
            .slots = slots,
        };
    }

    pub fn close(self: *Client) !u8 {
        _ = c.close(self.input);
        _ = c.close(self.output);
        return self.host.wait(self.io);
    }

    fn request(self: *Client, op: wire.Op) !void {
        self.frame.len = 0;
        try self.frame.put(u8, @backingInt(op));
    }

    fn exchange(self: *Client) !Reply {
        try self.frame.send(self.input);
        return self.receive();
    }

    fn receive(self: *Client) !Reply {
        const f = self.frame;
        if (!try f.receive(self.output)) return error.HostPipe;
        var r: Reply = .{
            .status = try f.tag(wire.Status),
            .depth = try f.get(u32),
            .memory = try f.get(u64),
            .slots = try f.slots(self.slots),
            .code = try f.get(u32),
        };
        const signal = try f.get(u32);
        if (signal != 0) r.signal = signal;
        const exit = try f.get(u16);
        if (exit != 256) r.exit_status = std.math.cast(u8, exit) orelse return error.HostFrame;
        r.samples = try f.string();
        if (r.samples.len > wire.max_samples * 4 or r.samples.len % 4 != 0) return error.HostFrame;
        r.shown = try f.string();
        r.output = try f.string();
        r.stderr = try f.string();
        try f.finish();
        return r;
    }

    pub fn run(self: *Client, path: []const u8, slots: []const Slot, limits: Limits) !Reply {
        if (self.requester) |fd| if (try disconnected(fd, -1, 0)) return error.CellCancelled;
        try self.request(if (self.requester == null) .run else if (self.observer != null) .watch else .trial);
        const f = self.frame;
        try f.putString(path);
        try f.putSlots(slots);
        try f.put(u32, limits.cpu_ms);
        try f.put(u32, limits.wall_ms);
        try f.put(u64, limits.memory);
        try f.put(u32, limits.output);
        const fd = self.requester orelse return self.exchange();
        try f.send(self.input);
        return self.guarded(fd);
    }

    fn guarded(self: *Client, fd: c_int) !Reply {
        const f = self.frame;
        var lost = false;
        var failure: ?anyerror = null;
        const first = while (true) {
            if (!lost and (failure != null or try disconnected(fd, self.output, -1))) {
                lost = true;
                try self.request(.cancel);
                try f.send(self.input);
            }
            const r = try self.receive();
            if (r.status != .piece) break r;
            const observer = self.observer orelse return error.HostFrame;
            if (failure == null) {
                const err = r.stderr.len != 0;
                observer.output(
                    observer.context,
                    if (err) .Err else .Out,
                    if (err) r.stderr else r.output,
                ) catch |why| {
                    failure = why;
                };
            }
        };
        if (failure) |why| {
            if (first.status == .prepared) _ = try self.receive();
            return why;
        }
        if (first.status != .prepared) return first;
        if (lost) return self.receive();
        try self.request(if (try disconnected(fd, -1, 0)) .cancel else .commit);
        return self.exchange();
    }

    fn disconnected(fd: c_int, response: c_int, timeout: c_int) !bool {
        var poll = [_]c.pollfd{
            .{ .fd = fd, .events = c.POLL.IN, .revents = 0 },
            .{ .fd = response, .events = c.POLL.IN, .revents = 0 },
        };
        while (true) {
            const n = c.poll(&poll, if (response < 0) 1 else 2, timeout);
            if (n >= 0) return poll[0].revents != 0;
            if (c.errno(n) != .INTR) return error.HostPipe;
        }
    }

    pub fn state(self: *Client) !Reply {
        try self.request(.state);
        return self.exchange();
    }

    pub fn undo(self: *Client) !Reply {
        try self.request(.undo);
        return self.exchange();
    }

    pub fn quit(self: *Client) !Reply {
        try self.request(.quit);
        return self.exchange();
    }
};
