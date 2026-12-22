const std = @import("std");
const wire = @import("protocol.zig");
const box = @import("sandbox.zig");
pub const channel = if (@import("builtin").os.tag == .windows) @import("windows.zig") else @import("transport.zig");
const Process = channel.Process;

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
