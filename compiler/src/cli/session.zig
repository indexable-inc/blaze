//! Serve framed package requests over one persistent project state.
const std = @import("std");
const Io = std.Io;
const S = []const u8;
const commands = @import("../project/commands.zig");
const testing = std.testing;
const Request = struct { id: u64, question: S, args: []const S = &.{} };

pub const help =
    \\blaze session --project   stdin and stdout, one request at a time until EOF
    \\  Prefix each JSON request and reply header with its u32 little-endian byte length.
    \\  Send {"id":1,"question":"world","args":[".","--both"]} (max 1 MiB).
    \\  Use world, check or test with native command arguments. Test stdin gets EOF.
    \\  Read {"id":1,"status":0,"parts":[{"kind":"stdout","length":0},{"kind":"stderr","length":0}]}
    \\  then each part's raw bytes. A missing or short reply means the session failed.
    \\
;

pub fn run(io: Io, ci: bool, out: *Io.Writer, execute: anytype) !u8 {
    var buffer: [8192]u8 = undefined;
    var input = Io.File.stdin().readerStreaming(io, &buffer);
    var state = try commands.Persistent.init(io);
    defer state.deinit();
    const r = &input.interface;
    while (true) {
        var prefix: [4]u8 = undefined;
        switch (try r.readSliceShort(&prefix)) {
            0 => return 0,
            4 => {},
            else => return error.TruncatedRequestLength,
        }
        const len = std.mem.readInt(u32, &prefix, .little);
        if (len > 1 << 20) return error.RequestTooLarge;
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const bytes = try a.alloc(u8, len);
        if (try r.readSliceShort(bytes) != len) return error.TruncatedRequest;
        const req = std.json.parseFromSliceLeaky(Request, a, bytes, .{}) catch |err| {
            if (err == error.OutOfMemory) return err;
            try answer(a, out, null, 1, "", try std.fmt.allocPrint(a, "invalid request: {t}\n", .{err}));
            continue;
        };
        var stdout: Io.Writer.Allocating = .init(a);
        var stderr: Io.Writer.Allocating = .init(a);
        const status = execute(
            a,
            io,
            ci,
            req.question,
            req.args,
            &stdout.writer,
            &stderr.writer,
            &state,
        ) catch |err| blk: {
            // Do not reuse a project interrupted while building its answer.
            if (err == error.OutOfMemory) return err;
            if (err != error.Diagnosed) try stderr.writer.print("blaze: {t}\n", .{err});
            break :blk @as(u8, 1);
        };
        try answer(a, out, req.id, status, stdout.written(), stderr.written());
    }
}

pub fn answer(a: std.mem.Allocator, out: *Io.Writer, id: ?u64, status: u8, stdout: S, stderr: S) !void {
    const header = try std.json.Stringify.valueAlloc(
        a,
        .{
            .id = id,
            .status = status,
            .parts = .{ .{ .kind = "stdout", .length = stdout.len }, .{ .kind = "stderr", .length = stderr.len } },
        },
        .{},
    );
    defer a.free(header);
    try out.writeInt(u32, @intCast(header.len), .little);
    try out.writeAll(header);
    try out.writeAll(stdout);
    try out.writeAll(stderr);
    try out.flush();
}

test "session emits no frame before the header is complete" {
    const Fixture = struct {
        fn run(a: std.mem.Allocator) !void {
            var buffer: [256]u8 = undefined;
            var writer = Io.Writer.fixed(&buffer);
            answer(a, &writer, 1, 0, "out", "err") catch |err| {
                try testing.expectEqual(0, writer.end);
                return err;
            };
            try testing.expect(std.mem.endsWith(u8, writer.buffered(), "outerr"));
        }
    };
    try testing.checkAllAllocationFailures(testing.allocator, Fixture.run, .{});
}

test "session header counts arbitrary bytes and leaves the next frame intact" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: Io.Writer.Allocating = .init(a);
    try answer(a, &out.writer, 7, 2, "\x00\xff", "no");
    try answer(a, &out.writer, null, 1, "", "bad");
    var r = Io.Reader.fixed(out.written());
    for ([_]?u64{ 7, null }, [_]u8{ 2, 1 }, [_]S{ "\x00\xff", "" }, [_]S{ "no", "bad" }) |id, status, stdout, stderr| {
        const size = std.mem.readInt(u32, try r.takeArray(4), .little);
        const Header = struct { id: ?u64, status: u8, parts: [2]struct { kind: S, length: usize } };
        const h = try std.json.parseFromSliceLeaky(Header, a, try r.take(size), .{});
        try t.expectEqual(id, h.id);
        try t.expectEqual(status, h.status);
        for (h.parts, [_]S{ "stdout", "stderr" }, [_]S{ stdout, stderr }) |part, kind, data| {
            try t.expectEqualStrings(kind, part.kind);
            try t.expectEqualSlices(u8, data, try r.take(part.length));
        }
    }
    try t.expectError(error.EndOfStream, r.takeByte());
}
