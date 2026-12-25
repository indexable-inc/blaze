//! Client ABI lives entirely inside the confined process. Only byte
//! records may leave it. See bridge/{buffer,closure,client,mod}.rs.
const std = @import("std");
const b = @import("bridge.zig");
const server_mod = @import("server.zig");
const Server = server_mod.Server;
const Buffer = extern struct {
    data: [*]u8,
    len: usize,
    capacity: usize,
    reserve: *const fn (Buffer, usize) callconv(.c) Buffer,
    drop: *const fn (Buffer) callconv(.c) void,
};
const Closure = extern struct { call: *const fn (*State, Buffer) callconv(.c) Buffer, env: *State };
const Config = extern struct { input: Buffer, dispatch: Closure, force_show_panics: bool };
pub const Client = extern struct { run: *const fn (Config) callconv(.c) Buffer };
const State = struct { server: *Server, scratch: []u8, failed: ?anyerror = null };
/// The failure of one expansion says nothing about the next one in its batch.
pub const Result = union(enum) { stream: ?b.Stream, panicked: S, failed: anyerror };
const S = []const u8;

fn fail(err: anyerror) noreturn {
    std.debug.print("bridge {s}\n", .{@errorName(err)});
    std.process.exit(75);
}

fn reserve(buf: Buffer, n: usize) callconv(.c) Buffer {
    var next = buf;
    const size = std.math.add(usize, buf.len, n) catch fail(error.BridgeOverflow);
    if (size > b.most_message) fail(error.BridgeMessageTooLarge);
    if (size > buf.capacity) {
        next.data = @ptrCast(std.c.realloc(buf.data, size) orelse fail(error.OutOfMemory));
        next.capacity = size;
    }
    return next;
}

fn drop(buf: Buffer) callconv(.c) void {
    std.c.free(buf.data);
}

fn buffer(bytes: S) Buffer {
    const data: [*]u8 = @ptrCast(std.c.malloc(bytes.len) orelse fail(error.OutOfMemory));
    @memcpy(data[0..bytes.len], bytes);
    return .{ .data = data, .len = bytes.len, .capacity = bytes.len, .reserve = reserve, .drop = drop };
}

fn dispatch(state: *State, request: Buffer) callconv(.c) Buffer {
    defer request.drop(request);
    const bytes = request.data[0..request.len];
    if (state.failed == null) {
        if (state.server.dispatch(bytes, state.scratch)) |answer| return buffer(answer) else |err| state.failed = err;
    }
    // The guest panics on Err(PanicMessage::Unknown) and unwinds. It drops its
    // streams on the way, where a second panic would abort the whole batch.
    const drops = bytes.len != 0 and bytes[0] == @backingInt(server_mod.Op.ts_drop);
    return buffer(if (drops) "\x00" else "\x01\x01");
}

pub fn expand(server: *Server, client: Client, scratch: []u8, globals: [3]b.Span, inputs: []const b.Stream) !Result {
    if (inputs.len != 1 and inputs.len != 2) return error.InvalidMacroArity;
    server.call_site = globals[1];
    var state = State{ .server = server, .scratch = scratch };
    var w = b.Writer{ .rest = scratch };
    for (globals) |span| try w.handle(span);
    for (inputs) |id| try w.handle(id);
    const result = client.run(.{
        .input = buffer(scratch[0 .. scratch.len - w.rest.len]),
        .dispatch = .{ .call = dispatch, .env = &state },
        .force_show_panics = true,
    });
    defer result.drop(result);
    var r = b.Reader{ .rest = result.data[0..result.len] };
    if (state.failed) |err| return .{ .failed = err };
    if (try r.flag()) return .{ .panicked = if (try r.flag()) "" else try server.a.dupe(u8, try r.text()) };
    const output = if (try r.flag()) null else try r.handle(b.Stream);
    if (r.rest.len != 0) return error.TrailingBridgeData;
    return .{ .stream = output };
}
