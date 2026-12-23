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
    if (c.socketpair(c.AF.UNIX, c.SOCK.STREAM | (if (os == .macos) 0 else c.SOCK.CLOEXEC), 0, &fds) != 0) return error.HostPipe;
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
        return .{ .host = try confined.startHost(a, io, may, blaze, file(in[0]), file(out[1])), .io = io, .input = in[1], .output = out[0], .frame = f, .slots = slots };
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
        const f = self.frame;
        try f.send(self.input);
        if (!try f.receive(self.output)) return error.HostPipe;
        const r: Reply = .{ .status = try f.tag(wire.Status), .depth = try f.get(u32), .memory = try f.get(u64), .slots = try f.slots(self.slots), .shown = try f.string(), .output = try f.string() };
        try f.finish();
        return r;
    }
    pub fn run(self: *Client, path: []const u8, slots: []const Slot, limits: Limits) !Reply {
        try self.request(.run);
        const f = self.frame;
        try f.putString(path);
        try f.putSlots(slots);
        try f.put(u32, limits.cpu_ms);
        try f.put(u32, limits.wall_ms);
        try f.put(u64, limits.memory);
        try f.put(u32, limits.output);
        return self.exchange();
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
