//! Says that a script asked for what the base set does not do. A probe would take a failed status for an answer, so the
//! driver hears of it as of any tool (src/rust/host/tool_broker.zig) and fails the script with these words.
const std = @import("std");
const tool = @import("tool.zig");
const c = std.c;
const fmt = std.fmt;

pub fn now(why: tool.S) noreturn {
    // A fork can come here when the shell's own memory is spent.
    var room: [1 << 16]u8 = undefined;
    var fixed: std.heap.FixedBufferAllocator = .init(&room);
    tell(fixed.allocator(), why[0..@min(why.len, 2048)]) catch {};
    // Nobody heard it, so no status may reach the script either. Its supervisor ends this.
    while (true) _ = c.poll(&.{}, 0, -1);
}

fn tell(a: tool.A, why: tool.S) !void {
    try tool.put(2, try fmt.allocPrint(a, "blaze: the base programs cannot do this: {s}\n", .{why}));
    const root = std.mem.span(c.getenv("BLAZE_TOOLS") orelse return);
    var at: c.timespec = undefined;
    if (c.clock_gettime(.MONOTONIC, &at) != 0) return;
    const name = try fmt.allocPrint(a, "{d}-{d}-{d}", .{ c.getpid(), at.sec, at.nsec });
    const part = tool.z(a, try fmt.allocPrint(a, "{s}/ask/{s}.part", .{ root, name }));
    const fd = tool.open(a, part, .{ .ACCMODE = .WRONLY, .CREAT = true, .EXCL = true }) orelse return;
    const words = [_]tool.S{why};
    try tool.put(
        fd,
        try fmt.allocPrint(a, "{f}", .{std.json.fmt(
            .{ .program = @as(tool.S, "+unsupported"), .cwd = @as(tool.S, "/"), .args = @as([]const tool.S, &words) },
            .{},
        )}),
    );
    _ = c.close(fd);
    if (c.rename(part, tool.z(a, try fmt.allocPrint(a, "{s}/ask/{s}.json", .{ root, name }))) != 0) return;
    const status = tool.z(a, try fmt.allocPrint(a, "{s}/answer/{s}.status", .{ root, name }));
    while (c.access(status, 0) != 0) _ = c.poll(&.{}, 0, 1);
    c._exit(125);
}
