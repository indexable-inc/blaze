const std = @import("std");
const wire = @import("protocol.zig");
const box = @import("sandbox.zig");
pub const channel = if (@import("builtin").os.tag == .windows) @import("windows.zig") else @import("transport.zig");
const Process = channel.Process;
const Status = @import("../../report/mod.zig").TestStatus;

fn start(kind: wire.Kind, bytes: []const u8) !Process {
    const header = try wire.Header.init(kind, bytes);
    var p = try Process.start();
    errdefer p.deinit();
    try p.send(std.mem.asBytes(&header));
    try p.send(bytes);
    return p;
}

pub fn sandbox(a: std.mem.Allocator, request: box.Request) !box.Result {
    const bytes = try box.encode(a, request);
    defer a.free(bytes);
    var p = try start(.sandbox, bytes);
    defer p.deinit();
    var r: wire.Reply = undefined;
    try p.receive(std.mem.asBytes(&r), 5000);
    if (try r.status() != .result or r.index != 0 or (request == .env and (r.len > box.env_limit or r.value > 255))) return error.InvalidWorkerReply;
    const out = try a.alloc(u8, @intCast(r.len));
    errdefer a.free(out);
    try p.receive(out, 5000);
    return .{ .value = r.value, .stdout = out };
}

pub const Session = struct {
    process: ?Process = null,

    pub fn close(self: *Session) void {
        if (self.process) |*p| p.deinit();
        self.process = null;
    }

    pub fn run(self: *Session, bytes: []const u8, index: u32, panic_expected: bool, timeout: u32) !Status {
        var reply: wire.Reply = undefined;
        if (self.process == null) {
            self.process = try start(.tests, bytes);
            try self.process.?.receive(std.mem.asBytes(&reply), 30000);
            if (try reply.status() != .ready or reply.index != 0) return error.InvalidWorkerReply;
        }
        const p = &self.process.?;
        try p.send(std.mem.asBytes(&index));
        p.receive(std.mem.asBytes(&reply), timeout) catch |err| {
            self.close();
            return switch (@as(anyerror, err)) {
                error.Timeout => .timeout,
                error.Disconnected => .fail,
                else => err,
            };
        };
        if (reply.index != index) return error.InvalidWorkerReply;
        return switch (try reply.status()) {
            .passed => if (panic_expected) .fail else .pass,
            .panicked => if (panic_expected) .pass else .fail,
            else => error.InvalidWorkerReply,
        };
    }
};
