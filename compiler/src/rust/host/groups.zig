//! Worker transport only. A nonempty group's stream field is the number of
//! following preorder records it owns. Handles never cross the process boundary.
const std = @import("std");
const b = @import("bridge.zig");
const Server = @import("server.zig").Server;
const S = []const u8;
const Group = @FieldType(b.Tree, "group");
const limit = @import("../nesting.zig").limit;

pub const Stack = struct {
    const End = struct { end: usize, delimiter: b.Delimiter, close: b.Span };
    entries: [limit]End = undefined,
    depth: usize = 0,

    pub fn push(s: *Stack, g: Group, next: usize, total: usize) !void {
        if (s.depth == limit) return error.MacroGroupDepth;
        const bound = if (s.depth == 0) total else s.entries[s.depth - 1].end;
        const len = if (g.stream) |id| @backingInt(id) else 0;
        if (next > bound or len > bound - next) return error.InvalidGroupExtent;
        s.entries[s.depth] = .{ .end = next + len, .delimiter = g.delimiter, .close = g.close };
        s.depth += 1;
    }

    pub fn pop(s: *Stack, position: usize) !?End {
        if (s.depth == 0) return null;
        const entry = s.entries[s.depth - 1];
        if (position < entry.end) return null;
        if (position > entry.end) return error.InvalidGroupExtent;
        s.depth -= 1;
        return entry;
    }
};

pub fn validate(frame: S, span_count: usize) !void {
    var r = b.Reader{ .rest = frame };
    const n = try r.number(u64);
    if (n > r.rest.len / 7 or n > 2_000_000) return error.InvalidMacroFrameSize;
    const count: usize = @intCast(n);
    var stack: Stack = .{};
    for (0..count) |i| {
        const tree = try r.tree();
        switch (tree) {
            .group => |g| {
                for ([_]b.Span{ g.open, g.close, g.entire }) |span| {
                    if (@backingInt(span) > span_count) return error.UnknownBridgeSpan;
                }
                try stack.push(g, i + 1, count);
            },
            inline else => |v| if (@backingInt(v.span) > span_count) return error.UnknownBridgeSpan,
        }
        while (try stack.pop(i + 1)) |_| {}
    }
    if (r.rest.len != 0) return error.TrailingBridgeData;
}

pub fn input(s: *Server, frame: S) !b.Stream {
    try validate(frame, s.sent());
    var r = b.Reader{ .rest = frame };
    const n: usize = @intCast(try r.number(u64));
    const trees = try s.a.alloc(b.Tree, n);
    var starts: [limit]usize = undefined;
    var stack: Stack = .{};
    var len: usize = 0;
    for (0..n) |i| {
        const value = try r.tree();
        if (value == .group) {
            try stack.push(value.group, i + 1, n);
            starts[stack.depth - 1] = len;
        }
        trees[len] = value;
        len += 1;
        while (try stack.pop(i + 1)) |_| {
            const start = starts[stack.depth];
            if (len > start + 1) trees[start].group.stream = try s.input(trees[start + 1 .. len]);
            len = start + 1;
        }
    }
    return s.input(trees[0..len]);
}

pub fn encode(s: *Server, scratch: []u8, trees: []const b.Tree) !S {
    var w = b.Writer{ .rest = scratch };
    try w.number(u64, 0);
    const Level = struct { rest: []const b.Tree, field: *[4]u8, first: u32 };
    var stack: [limit]Level = undefined;
    var depth: usize = 0;
    var rest = trees;
    var count: u32 = 0;
    while (true) {
        if (rest.len == 0) {
            if (depth == 0) break;
            depth -= 1;
            const level = stack[depth];
            std.mem.writeInt(u32, level.field, count - level.first, .little);
            rest = level.rest;
            continue;
        }
        if (count >= 2_000_000) return error.MacroTokenBudgetExceeded;
        count += 1;
        var tree = rest[0];
        rest = rest[1..];
        if (tree == .group) {
            if (depth == limit) return error.MacroGroupDepth;
            if (tree.group.stream) |index| {
                const nested = s.streams.items[@backingInt(index)].items;
                if (nested.len != 0) {
                    const before = w.rest;
                    tree.group.stream = @fromBackingInt(1);
                    try w.tree(tree);
                    // tag, delimiter, Option::Some, then little-endian handle.
                    stack[depth] = .{ .rest = rest, .field = before[3..7], .first = count };
                    depth += 1;
                    rest = nested;
                    continue;
                }
                tree.group.stream = null;
            }
        }
        try w.tree(tree);
    }
    std.mem.writeInt(u64, scratch[0..8], count, .little);
    return scratch[0 .. scratch.len - w.rest.len];
}

test "rust.host macro output nests as deep as source" {
    const t = std.testing;
    const span: b.Span = @fromBackingInt(1);
    var trees: [@import("../nesting.zig").limit]b.Tree = undefined;
    for (&trees, 0..) |*tree, i| tree.* = .{ .group = .{
        .delimiter = .paren,
        .open = span,
        .close = span,
        .entire = span,
        .stream = if (i + 1 == trees.len) null else @fromBackingInt(@intCast(trees.len - i - 1)),
    } };
    const storage = try t.allocator.alloc(u8, 32 * trees.len);
    defer t.allocator.free(storage);
    try validate(try b.encode(storage, &trees), 1);
}

test "rust.host nested transport round trips group extents and rejects crossing boundaries" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const span: b.Span = @fromBackingInt(1);
    var s = Server{
        .a = arena.allocator(),
        .lists = arena.allocator(),
        .spans = &.{.{
            .start = 0,
            .end = 1,
            .file = "f",
            .local = null,
            .parent = null,
            .source = span,
            .line = 1,
            .column = 1,
            .context = 0,
        }},
    };
    const inner = b.Tree{ .group = .{
        .delimiter = .brace,
        .open = span,
        .close = span,
        .entire = span,
        .stream = @fromBackingInt(1),
    } };
    var outer = inner;
    outer.group.delimiter = .none;
    outer.group.stream = @fromBackingInt(2);
    const item = b.Tree{ .punct = .{ .ch = '+', .joint = false, .span = span } };
    var src: [256]u8 = undefined;
    var dst: [256]u8 = undefined;
    const frame = try b.encode(&src, &.{ outer, inner, item });
    const id = try input(&s, frame);
    try t.expectEqualSlices(u8, frame, try encode(&s, &dst, try s.finish(id)));
    try t.expectError(error.InvalidGroupExtent, validate(try b.encode(&src, &.{ inner, inner, item }), 1));
    try t.expectError(error.InvalidGroupExtent, validate(try b.encode(&src, &.{inner}), 1));
}
