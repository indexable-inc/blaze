//! Wire protocol, framing, and bounded stream capture for the local build broker (`blaze daemon`).
//! Little-endian u32 length-prefixed JSON envelopes with raw trailing stdout/stderr byte streams.
const std = @import("std");
const assert = std.debug.assert;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const json = std.json;
const mem = std.mem;
const testing = std.testing;

pub const protocol_version: u32 = 1;
pub const max_request_bytes: u32 = 1 << 20;
pub const max_reply_header_bytes: u32 = 64 << 10;
pub const max_stream_bytes: u32 = 64 << 20;
pub const max_args_count: u32 = 4096;
pub const default_idle_seconds: u32 = 600;
pub const max_idle_seconds: u32 = 86_400;

comptime {
    assert(protocol_version >= 1);
    assert(max_request_bytes >= 4096);
    assert(max_reply_header_bytes >= 1024);
    assert(max_reply_header_bytes <= max_request_bytes);
    assert(max_stream_bytes >= max_request_bytes);
    assert(default_idle_seconds <= max_idle_seconds);
}

pub const Op = enum {
    run,
    status,
    stop,
};

pub const Request = struct {
    version: u32,
    op: Op,
    cmd: S = "",
    cwd: S = "",
    args: []const S = &.{},
    ci: bool = false,
    compiler_id: S = "",
    env_digest: S = "",
};

pub const ReplyHeader = struct {
    version: u32,
    status: u8,
    stdout_len: u32,
    stderr_len: u32,
    error_code: ?S = null,
};

pub const Reply = struct {
    header: ReplyHeader,
    stdout: S,
    stderr: S,
};

pub const StatusInfo = struct {
    version: u32,
    pid: u32,
    socket: S,
    compiler_id: S,
    uptime_secs: u64,
    idle_timeout_secs: u32,
    requests_served: u64,
    library_loaded: bool,
};

/// An `Io.Writer` backed by a growable byte list that refuses writes once `max_bytes` would be exceeded.
pub const BoundedWriter = struct {
    allocator: A,
    max_bytes: u32,
    list: std.ArrayList(u8) = .empty,
    overflow: bool = false,
    oom: bool = false,
    buffer: [4096]u8 = undefined,
    writer: Io.Writer = undefined,

    pub fn init(self: *BoundedWriter, a: A, max_bytes: u32) void {
        assert(max_bytes <= max_stream_bytes);
        self.* = .{
            .allocator = a,
            .max_bytes = max_bytes,
            .list = .empty,
            .overflow = false,
            .oom = false,
            .buffer = undefined,
            .writer = undefined,
        };
        self.writer = .{
            .vtable = &.{ .drain = drain },
            .buffer = &self.buffer,
        };
    }

    pub fn written(self: *BoundedWriter) S {
        if (!self.overflow and !self.oom and self.writer.end != 0) {
            self.appendBytes(self.writer.buffered()) catch |err| switch (err) {
                error.WriteFailed => assert(self.overflow or self.oom),
            };
            self.writer.end = 0;
        }
        return self.list.items;
    }

    fn appendBytes(self: *BoundedWriter, bytes: S) Io.Writer.Error!void {
        if (bytes.len == 0) return;
        const limit: usize = self.max_bytes;
        if (bytes.len > limit - self.list.items.len) {
            self.overflow = true;
            return error.WriteFailed;
        }
        self.list.appendSlice(self.allocator, bytes) catch {
            self.oom = true;
            return error.WriteFailed;
        };
    }

    fn drain(w: *Io.Writer, data: []const []const u8, splat: usize) Io.Writer.Error!usize {
        const self: *BoundedWriter = @fieldParentPtr("writer", w);
        try self.appendBytes(w.buffered());
        w.end = 0;
        var consumed: usize = 0;
        for (data[0 .. data.len - 1]) |slice| {
            try self.appendBytes(slice);
            consumed += slice.len;
        }
        const pattern = data[data.len - 1];
        for (0..splat) |_| {
            try self.appendBytes(pattern);
            consumed += pattern.len;
        }
        return consumed;
    }
};

pub fn supportedCommand(cmd: S) bool {
    return mem.eql(u8, cmd, "check") or
        mem.eql(u8, cmd, "test") or
        mem.eql(u8, cmd, "build") or
        mem.eql(u8, cmd, "world");
}

pub fn parseIdleSeconds(value: S) error{InvalidIdleSeconds}!u32 {
    if (value.len == 0) return error.InvalidIdleSeconds;
    for (value) |ch| if (!std.ascii.isDigit(ch)) return error.InvalidIdleSeconds;
    const seconds = std.fmt.parseInt(u32, value, 10) catch return error.InvalidIdleSeconds;
    if (seconds > max_idle_seconds) return error.InvalidIdleSeconds;
    return seconds;
}

fn containsNul(bytes: S) bool {
    return mem.findScalar(u8, bytes, 0) != null;
}

pub fn validateRequestFrameLen(len: u32) error{ EmptyRequest, RequestTooLarge }!void {
    if (len == 0) return error.EmptyRequest;
    if (len > max_request_bytes) return error.RequestTooLarge;
}

pub fn validateRequest(req: Request) error{ TooManyArgs, InvalidArgument, UnsupportedCommand }!void {
    if (req.args.len > max_args_count) return error.TooManyArgs;
    if (containsNul(req.cmd) or containsNul(req.cwd)) return error.InvalidArgument;
    if (containsNul(req.compiler_id) or containsNul(req.env_digest)) return error.InvalidArgument;
    for (req.args) |arg| if (containsNul(arg)) return error.InvalidArgument;
    if (req.op == .run) {
        if (!supportedCommand(req.cmd)) return error.UnsupportedCommand;
        if (req.compiler_id.len == 0 or req.env_digest.len == 0) return error.InvalidArgument;
    }
}

pub fn encodeRequestFrame(a: A, req: Request) ![]u8 {
    assert(req.version == protocol_version);
    try validateRequest(req);
    const payload = try json.Stringify.valueAlloc(a, req, .{});
    defer a.free(payload);
    if (payload.len == 0 or payload.len > max_request_bytes) return error.RequestTooLarge;
    const frame = try a.alloc(u8, 4 + payload.len);
    mem.writeInt(u32, frame[0..4], @intCast(payload.len), .little);
    @memcpy(frame[4..], payload);
    assert(frame.len == 4 + payload.len);
    return frame;
}

pub fn decodeRequestPayload(a: A, payload: S) !Request {
    if (payload.len == 0) return error.EmptyRequest;
    if (payload.len > max_request_bytes) return error.RequestTooLarge;
    const req = json.parseFromSliceLeaky(Request, a, payload, .{ .ignore_unknown_fields = true }) catch |err| {
        if (err == error.OutOfMemory) return err;
        return error.InvalidRequest;
    };
    if (req.version != protocol_version) return error.VersionMismatch;
    try validateRequest(req);
    return req;
}

pub fn encodeReplyHeaderFrame(
    a: A,
    status: u8,
    stdout_len: usize,
    stderr_len: usize,
    error_code: ?S,
) ![]u8 {
    if (stdout_len > max_stream_bytes or stderr_len > max_stream_bytes) return error.ReplyTooLarge;
    const header: ReplyHeader = .{
        .version = protocol_version,
        .status = status,
        .stdout_len = @intCast(stdout_len),
        .stderr_len = @intCast(stderr_len),
        .error_code = error_code,
    };
    const encoded = try json.Stringify.valueAlloc(a, header, .{});
    defer a.free(encoded);
    if (encoded.len == 0 or encoded.len > max_reply_header_bytes) return error.ReplyTooLarge;
    const frame = try a.alloc(u8, 4 + encoded.len);
    mem.writeInt(u32, frame[0..4], @intCast(encoded.len), .little);
    @memcpy(frame[4..], encoded);
    assert(frame.len == 4 + encoded.len);
    return frame;
}

pub fn validateReplyHeaderLen(len: u32) error{InvalidReplyHeader}!void {
    if (len == 0 or len > max_reply_header_bytes) return error.InvalidReplyHeader;
}

pub fn decodeReplyHeaderPayload(a: A, header_bytes: S) !ReplyHeader {
    if (header_bytes.len == 0 or header_bytes.len > max_reply_header_bytes) return error.InvalidReplyHeader;
    const header = json.parseFromSliceLeaky(
        ReplyHeader,
        a,
        header_bytes,
        .{ .ignore_unknown_fields = true },
    ) catch |err| {
        if (err == error.OutOfMemory) return err;
        return error.InvalidReplyHeader;
    };
    if (header.version != protocol_version) return error.VersionMismatch;
    if (header.stdout_len > max_stream_bytes or header.stderr_len > max_stream_bytes) return error.ReplyTooLarge;
    return header;
}

test "daemon wire round-trips requests and replies with arbitrary binary streams" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const frame = try encodeRequestFrame(a, .{
        .version = protocol_version,
        .op = .run,
        .cmd = "test",
        .cwd = "/tmp/wt-1",
        .args = &.{ "--list", ".", "--", "--exact" },
        .ci = true,
        .compiler_id = "abc123",
        .env_digest = "def456",
    });
    const req_len = mem.readInt(u32, frame[0..4], .little);
    try validateRequestFrameLen(req_len);
    const decoded = try decodeRequestPayload(a, frame[4..]);
    try t.expectEqual(protocol_version, decoded.version);
    try t.expectEqual(Op.run, decoded.op);
    try t.expectEqualStrings("test", decoded.cmd);
    try t.expectEqualStrings("/tmp/wt-1", decoded.cwd);
    try t.expectEqual(4, decoded.args.len);
    try t.expectEqualStrings("--exact", decoded.args[3]);
    try t.expect(decoded.ci);
    try t.expectEqualStrings("abc123", decoded.compiler_id);
    try t.expectEqualStrings("def456", decoded.env_digest);

    const stdout_bytes = "\x00\xffhello\n";
    const stderr_bytes = "warn\x01";
    const header_frame = try encodeReplyHeaderFrame(a, 2, stdout_bytes.len, stderr_bytes.len, null);
    const header_len = mem.readInt(u32, header_frame[0..4], .little);
    try validateReplyHeaderLen(header_len);
    const header = try decodeReplyHeaderPayload(a, header_frame[4..]);
    try t.expectEqual(protocol_version, header.version);
    try t.expectEqual(@as(u8, 2), header.status);
    try t.expectEqual(@as(?S, null), header.error_code);
    try t.expectEqual(@as(u32, stdout_bytes.len), header.stdout_len);
    try t.expectEqual(@as(u32, stderr_bytes.len), header.stderr_len);
}

test "daemon wire rejects missing required fields, version mismatch, oversized frames and NUL bytes" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Missing required `version` or `op` must fail decoding rather than silently defaulting.
    try t.expectError(error.InvalidRequest, decodeRequestPayload(a, "{\"op\":\"status\"}"));
    try t.expectError(error.InvalidRequest, decodeRequestPayload(a, "{\"version\":1}"));
    try t.expectError(
        error.InvalidReplyHeader,
        decodeReplyHeaderPayload(a, "{\"status\":0,\"stdout_len\":0,\"stderr_len\":0}"),
    );

    try t.expectError(error.VersionMismatch, decodeRequestPayload(a, "{\"version\":999,\"op\":\"status\"}"));
    try t.expectError(error.UnsupportedCommand, validateRequest(.{
        .version = protocol_version,
        .op = .run,
        .cmd = "rm",
        .cwd = "/",
        .compiler_id = "a",
        .env_digest = "b",
    }));
    try t.expectError(error.InvalidArgument, validateRequest(.{
        .version = protocol_version,
        .op = .run,
        .cmd = "check",
        .cwd = "/tmp\x00bad",
        .compiler_id = "a",
        .env_digest = "b",
    }));
    try t.expectError(error.InvalidArgument, validateRequest(.{
        .version = protocol_version,
        .op = .run,
        .cmd = "check",
        .cwd = "/tmp",
        .compiler_id = "",
        .env_digest = "b",
    }));
    try t.expectError(error.EmptyRequest, validateRequestFrameLen(0));
    try t.expectError(error.RequestTooLarge, validateRequestFrameLen(max_request_bytes + 1));
    try t.expectError(error.InvalidReplyHeader, validateReplyHeaderLen(0));
    try t.expectError(error.InvalidReplyHeader, validateReplyHeaderLen(max_reply_header_bytes + 1));
}

test "daemon wire bounded writer caps capture without exceeding limit" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var bw: BoundedWriter = undefined;
    bw.init(a, 10);
    try bw.writer.writeAll("hello");
    try bw.writer.writeAll("12345");
    try bw.writer.flush();
    try t.expect(!bw.overflow);
    try t.expectEqualStrings("hello12345", bw.written());
    try bw.writer.writeAll("x");
    try t.expectError(error.WriteFailed, bw.writer.flush());
    try t.expect(bw.overflow);
    try t.expectEqual(@as(usize, 10), bw.written().len);
}

test "daemon wire parses bounded idle seconds" {
    const t = testing;
    try t.expectEqual(@as(u32, 0), try parseIdleSeconds("0"));
    try t.expectEqual(@as(u32, 600), try parseIdleSeconds("600"));
    try t.expectEqual(max_idle_seconds, try parseIdleSeconds("86400"));
    try t.expectError(error.InvalidIdleSeconds, parseIdleSeconds(""));
    try t.expectError(error.InvalidIdleSeconds, parseIdleSeconds("-1"));
    try t.expectError(error.InvalidIdleSeconds, parseIdleSeconds("86401"));
    try t.expectError(error.InvalidIdleSeconds, parseIdleSeconds("10s"));
}
