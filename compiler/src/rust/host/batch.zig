//! One file of requests, one bounded stdout response. The client registration
//! index is local to the library. The compiler never receives a function pointer.
const std = @import("std");
const b = @import("bridge.zig");
const client = @import("client.zig");
const api = @import("server.zig");
const S = []const u8;
const A = std.mem.Allocator;
pub const Response = struct { frames: []const S, diagnostics: []const []const api.Diagnostic };
pub const Request = struct {
    index: u32,
    globals: [3]b.Span,
    spans: []const api.Location,
    input: S,
    attribute: ?S = null,
};

fn blob(out: *std.ArrayList(u8), a: A, bytes: S) !void {
    var len: [8]u8 = undefined;
    std.mem.writeInt(u64, &len, bytes.len, .little);
    try out.appendSlice(a, &len);
    try out.appendSlice(a, bytes);
}
fn field(out: *std.ArrayList(u8), a: A, comptime T: type, v: T) !void {
    var buf: [@sizeOf(T)]u8 = undefined;
    std.mem.writeInt(T, &buf, v, .little);
    try out.appendSlice(a, &buf);
}
fn optional(out: *std.ArrayList(u8), a: A, v: ?S) !void {
    try out.append(a, @intFromBool(v == null));
    if (v) |bytes| try blob(out, a, bytes);
}
pub fn encode(a: A, requests: []const Request, source: S, out_dir: S, reads: []const S, env: anytype) !S {
    if (requests.len == 0 or requests.len > 4096) return error.InvalidMacroBatch;
    var out: std.ArrayList(u8) = .empty;
    try field(&out, a, u32, @intCast(requests.len));
    if (reads.len > 128 or env.len > 65536) return error.TooManyMacroGrants;
    try field(&out, a, u32, @intCast(reads.len + 1));
    try blob(&out, a, source);
    for (reads) |root| try blob(&out, a, root);
    try field(&out, a, u32, @intCast(env.len + 2));
    for (env) |v| {
        try blob(&out, a, v.name);
        try blob(&out, a, v.value);
    }
    try blob(&out, a, "CARGO_MANIFEST_DIR");
    try blob(&out, a, source);
    try blob(&out, a, "OUT_DIR");
    try blob(&out, a, out_dir);
    for (requests) |request| {
        try field(&out, a, u32, request.index);
        for (request.globals) |span| {
            if (@backingInt(span) == 0 or @backingInt(span) > request.spans.len) return error.UnknownBridgeSpan;
            try field(&out, a, u32, @backingInt(span));
        }
        try field(&out, a, u32, std.math.cast(u32, request.spans.len) orelse return error.TooManyMacroSpans);
        for (request.spans) |loc| {
            try blob(&out, a, loc.file);
            try optional(&out, a, loc.local);
            try optional(&out, a, loc.text);
            try field(&out, a, u32, if (loc.parent) |id| @backingInt(id) else 0);
            try field(&out, a, u32, @backingInt(loc.source));
            for ([_]u64{ loc.start, loc.end, loc.line, loc.column }) |v| try field(&out, a, u64, v);
        }
        try optional(&out, a, request.attribute);
        try blob(&out, a, request.input);
        if (out.items.len > 32 << 20) return error.MacroBatchTooLarge;
    }
    return out.items;
}

const groups = @import("groups.zig");
pub const Registration = struct { entry: client.Client, attribute: bool };
pub fn serve(a: A, registry: []const Registration, packet: S) !S {
    var r = b.Reader{ .rest = packet };
    const count = try r.number(u32);
    if (count == 0 or count > 4096) return error.InvalidMacroBatch;
    var out: std.ArrayList(u8) = .empty;
    var base = api.Server{ .a = a, .spans = &.{} };
    const roots = try r.number(u32);
    if (roots == 0 or roots > 129) return error.InvalidMacroRoots;
    const dirs = try a.alloc(S, roots);
    for (dirs) |*dir| dir.* = try r.text();
    base.roots = dirs;
    const vars = try r.number(u32);
    if (vars > 65538) return error.TooManyMacroGrants;
    for (0..vars) |_| {
        const name = try r.text();
        try base.env.put(a, name, try r.text());
    }
    const scratch = try a.alloc(u8, 4 << 20);
    for (0..count) |_| {
        var tmp = std.heap.ArenaAllocator.init(a);
        defer tmp.deinit();
        const mem = tmp.allocator();
        const idx = try r.number(u32);
        if (idx >= registry.len) return error.UnknownMacroIndex;
        const reg = registry[idx];
        var globals: [3]b.Span = undefined;
        for (&globals) |*span| span.* = try r.handle(b.Span);
        const n = try r.number(u32);
        if (n > r.rest.len / 50) return error.TruncatedBridgeFrame;
        const spans = try mem.alloc(api.Location, n);
        for (spans) |*loc| {
            loc.file = try r.text();
            loc.local = if (try r.flag()) null else try r.text();
            loc.text = if (try r.flag()) null else try r.text();
            const parent = try r.number(u32);
            loc.parent = if (parent == 0) null else @fromBackingInt(parent);
            loc.source = try r.handle(b.Span);
            if (parent > n or @backingInt(loc.source) > n) return error.UnknownBridgeSpan;
            loc.start = try r.number(u64);
            loc.end = try r.number(u64);
            loc.line = try r.number(u64);
            loc.column = try r.number(u64);
        }
        var s = api.Server{ .a = mem, .spans = spans, .roots = base.roots, .env = base.env };
        const attr = !try r.flag();
        if (attr != reg.attribute) return error.InvalidMacroArity;
        var ids: [2]b.Stream = undefined;
        const args = ids[if (attr) @as(usize, 0) else 1..];
        for (args) |*id| id.* = try groups.input(&s, try r.take(try r.number(u64)));
        const result = try client.expand(&s, reg.entry, scratch, globals, args);
        const diagnostics = try @import("diagnostics.zig").encode(mem, s.diagnostics.items);
        const trees = if (result) |id| try s.finish(id) else &.{};
        const response = try groups.encode(&s, scratch, trees);
        if (response.len + diagnostics.len + 16 + out.items.len > 4 << 20) return error.MacroBatchTooLarge;
        try blob(&out, a, response);
        try blob(&out, a, diagnostics);
    }
    if (r.rest.len != 0) return error.TrailingBridgeData;
    return out.items;
}
