//! Client ABI lives entirely inside the confined process. Only byte
//! records may leave it. See bridge/{buffer,closure,client,mod}.rs.
const std = @import("std");
const b = @import("bridge.zig");
const Server = @import("server.zig").Server;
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
const State = struct { server: *Server, scratch: []u8 };

fn fail(err: anyerror) noreturn {
    std.debug.print("bridge {s}\n", .{@errorName(err)});
    std.process.exit(75);
}

fn reserve(buf: Buffer, n: usize) callconv(.c) Buffer {
    var next = buf;
    const size = std.math.add(usize, buf.len, n) catch fail(error.BridgeOverflow);
    if (size > 32 << 20) fail(error.BridgeMessageTooLarge);
    if (size > buf.capacity) {
        next.data = @ptrCast(std.c.realloc(buf.data, size) orelse fail(error.OutOfMemory));
        next.capacity = size;
    }
    return next;
}
fn drop(buf: Buffer) callconv(.c) void {
    std.c.free(buf.data);
}
fn buffer(bytes: []const u8) Buffer {
    const data: [*]u8 = @ptrCast(std.c.malloc(bytes.len) orelse fail(error.OutOfMemory));
    @memcpy(data[0..bytes.len], bytes);
    return .{ .data = data, .len = bytes.len, .capacity = bytes.len, .reserve = reserve, .drop = drop };
}
fn dispatch(state: *State, request: Buffer) callconv(.c) Buffer {
    defer request.drop(request);
    const bytes = state.server.dispatch(request.data[0..request.len], state.scratch) catch |err| {
        std.debug.print("refused {s}\n", .{state.server.refused});
        fail(err);
    };
    return buffer(bytes);
}

pub fn expand(server: *Server, client: Client, scratch: []u8, globals: [3]b.Span, inputs: []const b.Stream) !?b.Stream {
    if (inputs.len != 1 and inputs.len != 2) return error.InvalidMacroArity;
    server.call_site = globals[1];
    var state = State{ .server = server, .scratch = scratch };
    var w = b.Writer{ .rest = scratch };
    for (globals) |span| try w.handle(span);
    for (inputs) |id| try w.handle(id);
    const result = client.run(.{ .input = buffer(scratch[0 .. scratch.len - w.rest.len]), .dispatch = .{ .call = dispatch, .env = &state }, .force_show_panics = true });
    defer result.drop(result);
    var r = b.Reader{ .rest = result.data[0..result.len] };
    if (try r.flag()) return error.MacroPanicked;
    const output = if (try r.flag()) null else try r.handle(b.Stream);
    if (r.rest.len != 0) return error.TrailingBridgeData;
    return output;
}
