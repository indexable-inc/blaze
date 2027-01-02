//! One file of requests, one bounded stdout response. The client registration
//! index is local to the library. The compiler never receives a function pointer.
const std = @import("std");
const builtin = @import("builtin");
const b = @import("bridge.zig");
const client = @import("client.zig");
const api = @import("server.zig");
const S = []const u8;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const heap = std.heap;
/// Avoids committing 1 GiB upfront under Windows VirtualAlloc(MEM_COMMIT) against the 512 MiB macro job limit.
const windows_scratch = 64 << 20;
pub const Expansion = struct { frame: S, derived: []const api.Derived, diagnostics: []const api.Diagnostic };
/// `positions`: the macro asks where its input stands, and the request did not say.
pub const Answer = union(enum(u8)) { expanded: Expansion, panicked: S, refused: S, positions };
const Status = std.meta.Tag(Answer);
pub const Request = struct {
    index: u32,
    globals: [3]b.Span,
    spans: []const api.Location,
    /// How many spans there are when `spans` leaves out their places.
    unplaced: u32 = 0,
    /// The text of all `spans`.
    regions: []const api.Region = &.{},
    input: S,
    attribute: ?S = null,

    pub fn sent(r: Request) usize {
        return if (r.spans.len != 0) r.spans.len else r.unplaced;
    }
};

fn blob(out: *ArrayList(u8), a: A, bytes: S) !void {
    var len: [8]u8 = undefined;
    std.mem.writeInt(u64, &len, bytes.len, .little);
    try out.appendSlice(a, &len);
    try out.appendSlice(a, bytes);
}

fn field(out: *ArrayList(u8), a: A, comptime T: type, v: T) !void {
    var buf: [@sizeOf(T)]u8 = undefined;
    std.mem.writeInt(T, &buf, v, .little);
    try out.appendSlice(a, &buf);
}

fn optional(out: *ArrayList(u8), a: A, v: ?S) !void {
    try out.append(a, @intFromBool(v == null));
    if (v) |bytes| try blob(out, a, bytes);
}

pub fn encode(a: A, requests: []const Request, source: S, out_dir: ?S, reads: []const S, env: anytype) !S {
    if (requests.len == 0 or requests.len > 4096) return error.InvalidMacroBatch;
    var out: ArrayList(u8) = .empty;
    try field(&out, a, u32, @intCast(requests.len));
    if (reads.len > 128 or env.len > 65536) return error.TooManyMacroGrants;
    try field(&out, a, u32, @intCast(reads.len + 1));
    try blob(&out, a, source);
    for (reads) |root| try blob(&out, a, root);
    try field(&out, a, u32, @intCast(env.len + 1 + @intFromBool(out_dir != null)));
    for (env) |v| {
        try blob(&out, a, v.name);
        try blob(&out, a, v.value);
    }
    try blob(&out, a, "CARGO_MANIFEST_DIR");
    try blob(&out, a, source);
    if (out_dir) |dir| {
        try blob(&out, a, "OUT_DIR");
        try blob(&out, a, dir);
    }
    for (requests) |request| {
        try field(&out, a, u32, request.index);
        for (request.globals) |span| {
            if (@backingInt(span) == 0 or @backingInt(span) > request.sent()) return error.UnknownBridgeSpan;
            try field(&out, a, u32, @backingInt(span));
        }
        try field(&out, a, u32, std.math.cast(u32, request.sent()) orelse return error.TooManyMacroSpans);
        try out.append(a, @intFromBool(request.spans.len != 0));
        try field(&out, a, u32, std.math.cast(u32, request.regions.len) orelse return error.TooManyMacroSpans);
        for (request.regions) |region| {
            try blob(&out, a, region.file);
            try field(&out, a, u64, region.start);
            try blob(&out, a, region.text);
        }
        for (request.spans) |loc| {
            try blob(&out, a, loc.file);
            try optional(&out, a, loc.local);
            try field(&out, a, u32, if (loc.parent) |id| @backingInt(id) else 0);
            try field(&out, a, u32, @backingInt(loc.source));
            for ([_]u64{ loc.start, loc.end, loc.line, loc.column }) |v| try field(&out, a, u64, v);
            try field(&out, a, u32, loc.context);
            try field(&out, a, u64, loc.call);
            if (loc.variable > request.sent()) return error.UnknownBridgeSpan;
            try field(&out, a, u32, loc.variable);
        }
        try optional(&out, a, request.attribute);
        try blob(&out, a, request.input);
        if (out.items.len > 32 << 20) return error.MacroBatchTooLarge;
    }
    return out.items;
}

const groups = @import("groups.zig");
const Statics = @import("statics.zig").Statics;
pub const Registration = struct { entry: client.Client, attribute: bool };
/// Says which path the sandbox refused last, since a macro's own message often does not.
pub const Refused = *const fn (to: [*]u8, size: usize) callconv(.c) usize;

/// Runs every macro of a batch on no tokens, whatever it says to that.
const Probe = struct {
    a: A,
    registry: []const Registration,
    used: []const bool,
    lists: A,
    base: *const api.Server,
    scratch: []u8,

    pub fn run(p: *const Probe) !void {
        const one: b.Span = @fromBackingInt(1);
        for (p.registry, p.used) |reg, used| {
            if (used) {
                var tmp = heap.ArenaAllocator.init(p.a);
                defer tmp.deinit();
                var s = api.Server{
                    .a = tmp.allocator(),
                    .lists = p.lists,
                    .spans = &.{},
                    .unplaced = 1,
                    .roots = p.base.roots,
                    .env = p.base.env,
                };
                defer s.deinit();
                var ids: [2]b.Stream = undefined;
                const args = ids[if (reg.attribute) @as(usize, 0) else 1..];
                const nothing: [8]u8 = @splat(0);
                for (args) |*id| id.* = try groups.input(&s, &nothing);
                _ = try client.expand(&s, reg.entry, p.scratch, @splat(one), args);
            }
        }
    }
};

/// `quiet` silences the process, once all that the calls themselves had to say is said.
/// `lists` has to free what is given back, unlike `a`.
pub fn serve(
    a: A,
    lists: A,
    registry: []const Registration,
    packet: S,
    refused: ?Refused,
    statics: *Statics,
    quiet: *const fn () void,
) !S {
    var r = b.Reader{ .rest = packet };
    const count = try r.number(u32);
    if (count == 0 or count > 4096) return error.InvalidMacroBatch;
    var none: [1]u8 = undefined;
    var out: ArrayList(u8) = .empty;
    var base = api.Server{ .a = a, .lists = lists, .spans = &.{} };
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
    // Not `alloc`, which writes to every page in a safe build.
    const scratch_len = if (builtin.os.tag == .windows) windows_scratch else b.most_message;
    const scratch = (heap.page_allocator.rawAlloc(
        scratch_len,
        .fromByteUnits(heap.page_size_min),
        @returnAddress(),
    ) orelse return error.OutOfMemory)[0..scratch_len];
    defer heap.page_allocator.rawFree(scratch, .fromByteUnits(heap.page_size_min), @returnAddress());
    const used = try a.alloc(bool, registry.len);
    @memset(used, false);
    const flags = try a.alloc(usize, count);
    for (flags, 0..) |*flag, number| {
        var tmp = heap.ArenaAllocator.init(a);
        defer tmp.deinit();
        const mem = tmp.allocator();
        const idx = try r.number(u32);
        if (idx >= registry.len) return error.UnknownMacroIndex;
        const reg = registry[idx];
        used[idx] = true;
        var globals: [3]b.Span = undefined;
        for (&globals) |*span| span.* = try r.handle(b.Span);
        const n = try r.number(u32);
        const placed = try r.flag();
        if (placed and n > r.rest.len / 65) return error.TruncatedBridgeFrame;
        const pieces = try r.number(u32);
        if (pieces > r.rest.len / 24) return error.TruncatedBridgeFrame;
        const regions = try mem.alloc(api.Region, pieces);
        for (regions) |*region| region.* = .{ .file = try r.text(), .start = try r.number(u64), .text = try r.text() };
        const spans = try mem.alloc(api.Location, if (placed) n else 0);
        for (spans) |*loc| {
            loc.file = try r.text();
            loc.local = if (try r.flag()) null else try r.text();
            const parent = try r.number(u32);
            loc.parent = if (parent == 0) null else @fromBackingInt(parent);
            loc.source = try r.handle(b.Span);
            if (parent > n or @backingInt(loc.source) > n) return error.UnknownBridgeSpan;
            loc.start = try r.number(u64);
            loc.end = try r.number(u64);
            loc.line = try r.number(u64);
            loc.column = try r.number(u64);
            loc.context = try r.number(u32);
            loc.call = try r.number(u64);
            loc.variable = try r.number(u32);
            if (loc.variable > n) return error.UnknownBridgeSpan;
        }
        var s = api.Server{
            .a = mem,
            .lists = lists,
            .spans = spans,
            .regions = regions,
            .unplaced = n,
            .roots = base.roots,
            .env = base.env,
        };
        defer s.deinit();
        const attr = !try r.flag();
        if (attr != reg.attribute) return error.InvalidMacroArity;
        var ids: [2]b.Stream = undefined;
        const args = ids[if (attr) @as(usize, 0) else 1..];
        for (args) |*id| id.* = try groups.input(&s, try r.take(try r.number(u64)));
        // What an earlier call was refused says nothing about this one.
        if (refused) |last| _ = last(&none, 0);
        flag.* = out.items.len;
        try out.append(a, 0);
        switch (try client.expand(&s, reg.entry, scratch, globals, args)) {
            .stream => |id| if (response(&s, scratch, id)) |frame| {
                const diagnostics = try @import("diagnostics.zig").encode(mem, s.diagnostics.items);
                try out.append(a, @backingInt(Status.expanded));
                try blob(&out, a, frame);
                try field(&out, a, u32, @intCast(s.derived.items.len));
                for (s.derived.items) |d| {
                    try field(&out, a, u32, @backingInt(d.place));
                    try field(&out, a, u32, @backingInt(d.end));
                    try field(&out, a, u32, @backingInt(d.context));
                    try field(&out, a, u32, d.skip);
                    try field(&out, a, u32, d.cut);
                }
                try blob(&out, a, diagnostics);
            } else |err| try refuse(&out, a, "", err),
            .panicked => |message| {
                try out.append(a, @backingInt(Status.panicked));
                const said = message[0..@min(message.len, 4096)];
                var buffer: [1024]u8 = undefined;
                const path = buffer[0..if (refused) |last| last(&buffer, buffer.len) else 0];
                const named = path.len == 0 or std.mem.find(u8, said, path) != null;
                try blob(
                    &out,
                    a,
                    if (named) said else try std.mem.concat(mem, u8, &.{ said, " (the sandbox refused ", path, ")" }),
                );
            },
            .failed => |err| if (err == error.MacroNeedsPositions)
                try out.append(a, @backingInt(Status.positions))
            else
                try refuse(&out, a, s.refused, err),
        }
        if (out.items.len > b.most_output) return error.MacroBatchTooLarge;
        try statics.after(@intCast(number));
    }
    if (r.rest.len != 0) return error.TrailingBridgeData;
    const changed = try a.alloc(bool, count);
    if (builtin.os.tag == .windows) {
        statics.markAllChanged(changed);
    } else {
        quiet();
        try statics.judge(
            &Probe{ .a = a, .lists = lists, .registry = registry, .used = used, .base = &base, .scratch = scratch },
            changed,
        );
    }
    for (flags, changed) |at, yes| out.items[at] = @intFromBool(yes);
    return out.items;
}

fn response(s: *api.Server, scratch: []u8, id: ?b.Stream) !S {
    return groups.encode(s, scratch, if (id) |stream| try s.finish(stream) else &.{});
}

fn refuse(out: *ArrayList(u8), a: A, what: S, err: anyerror) !void {
    if (err == error.OutOfMemory) return error.OutOfMemory;
    try out.append(a, @backingInt(Status.refused));
    try blob(
        out,
        a,
        try std.mem.concat(a, u8, &.{ @errorName(err), if (what.len == 0) "" else " ", what[0..@min(what.len, 1024)] }),
    );
}

/// Reads what `serve` wrote, one answer for each request, in their order.
pub const Reading = struct {
    bytes: b.Reader,

    /// `bytes` alone read again as the same answer.
    pub const One = struct {
        answer: Answer,
        bytes: S,
        /// The macro may remember this call. See statics.zig.
        changed: bool,
    };

    pub fn next(self: *Reading, a: A, request: Request) !One {
        const r = &self.bytes;
        const start = r.rest;
        const changed = try r.flag();
        const status = try r.number(u8);
        if (status >= std.meta.fieldNames(Status).len) return error.InvalidBridgeTag;
        const answer: Answer = switch (@as(Status, @fromBackingInt(status))) {
            .expanded => blk: {
                const frame = try r.take(try r.number(u64));
                const sent = request.sent();
                const count = try r.number(u32);
                if (count > r.rest.len / 20) return error.TruncatedBridgeFrame;
                const derived = try a.alloc(api.Derived, count);
                for (derived) |*d| {
                    d.* = .{
                        .place = try r.handle(b.Span),
                        .end = try r.handle(b.Span),
                        .context = try r.handle(b.Span),
                        .skip = try r.number(u32),
                        .cut = try r.number(u32),
                    };
                    if (@backingInt(d.place) > sent or @backingInt(d.end) > sent or @backingInt(d.context) > sent) {
                        return error.UnknownBridgeSpan;
                    }
                }
                try groups.validate(frame, sent + count);
                break :blk .{ .expanded = .{
                    .frame = frame,
                    .derived = derived,
                    .diagnostics = try @import("diagnostics.zig").decode(
                        a,
                        try r.take(try r.number(u64)),
                        sent + count,
                    ),
                } };
            },
            .panicked => .{ .panicked = try r.text() },
            .refused => .{ .refused = try r.text() },
            .positions => if (request.spans.len != 0) return error.InvalidBridgeTag else .positions,
        };
        return .{ .answer = answer, .bytes = start[0 .. start.len - r.rest.len], .changed = changed };
    }

    pub fn end(self: *const Reading) !void {
        if (self.bytes.rest.len != 0) return error.TrailingBridgeData;
    }
};

pub fn answers(a: A, bytes: S, requests: []const Request) ![]const Answer {
    var reading: Reading = .{ .bytes = .{ .rest = bytes } };
    const out = try a.alloc(Answer, requests.len);
    for (out, requests) |*answer, request| answer.* = (try reading.next(a, request)).answer;
    try reading.end();
    return out;
}

test "rust.host answers of one batch stay apart, and a torn one is refused" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: ArrayList(u8) = .empty;
    const one: b.Span = @fromBackingInt(1);
    const two: b.Span = @fromBackingInt(2);
    var bytes: [128]u8 = undefined;
    // Handle 3 exists only through the derived span.
    const frame = try b.encode(
        &bytes,
        &.{.{ .ident = .{ .symbol = "a", .prefix = .normal, .span = @fromBackingInt(3) } }},
    );
    try out.appendSlice(a, &.{ 0, @backingInt(Status.panicked) });
    try blob(&out, a, "no");
    try out.appendSlice(a, &.{ 1, @backingInt(Status.expanded) });
    try blob(&out, a, frame);
    try field(&out, a, u32, 1);
    try field(&out, a, u32, 2);
    try field(&out, a, u32, 2);
    try field(&out, a, u32, 1);
    try field(&out, a, u32, 0);
    try field(&out, a, u32, 7);
    try blob(&out, a, try @import("diagnostics.zig").encode(a, &.{}));
    try out.append(a, 0);
    try refuse(&out, a, "span_join", error.UnsupportedBridgeMethod);
    try out.appendSlice(a, &.{ 0, @backingInt(Status.positions) });
    const request = Request{ .index = 0, .globals = .{ one, two, one }, .spans = &.{}, .unplaced = 2, .input = "" };
    const requests: [4]Request = @splat(request);
    const got = try answers(a, out.items, &requests);
    try t.expectEqualStrings("no", got[0].panicked);
    try t.expectEqualDeep(
        api.Derived{ .place = two, .end = two, .context = one, .cut = 7 },
        got[1].expanded.derived[0],
    );
    try t.expectEqualStrings("UnsupportedBridgeMethod span_join", got[2].refused);
    try t.expect(got[3] == .positions);
    for (0..out.items.len) |n| {
        if (answers(a, out.items[0..n], &requests)) |_| return error.AcceptedTornAnswer else |_| {}
    }
}
