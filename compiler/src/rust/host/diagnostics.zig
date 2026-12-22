//! Flat preorder on the worker pipe. Zero parent means root, otherwise
//! the parent is a one-based row on the active ancestor chain.
const std = @import("std");
const b = @import("bridge.zig");
const Diagnostic = @import("server.zig").Diagnostic;
const Level = @FieldType(Diagnostic, "level");
const A = std.mem.Allocator;
const max_bytes = 4 << 20;
const max_rows = 65536;
const row_header = 1 + 4 + 8 + 4;

const Chain = struct {
    stack: [65]usize = undefined,
    len: usize = 0,

    fn push(self: *Chain, index: usize, parent: ?usize) !void {
        if (parent) |id| {
            while (self.len > 0 and self.stack[self.len - 1] != id) self.len -= 1;
            if (self.len == 0) return error.InvalidDiagnosticParent;
        } else self.len = 0;
        if (self.len == self.stack.len) return error.MacroDiagnosticLimit;
        self.stack[self.len] = index;
        self.len += 1;
    }
};

pub fn encode(a: A, diagnostics: []const Diagnostic) ![]const u8 {
    if (diagnostics.len > max_rows) return error.MacroDiagnosticLimit;
    var size: usize = 4 + diagnostics.len * row_header;
    var chain: Chain = .{};
    for (diagnostics, 0..) |entry, index| {
        try chain.push(index, entry.parent);
        if (entry.message.len > max_bytes - size) return error.MacroDiagnosticLimit;
        size += entry.message.len;
        if (entry.spans.len > (max_bytes - size) / 4) return error.MacroDiagnosticLimit;
        size += 4 * entry.spans.len;
    }
    const bytes = try a.alloc(u8, size);
    errdefer a.free(bytes);
    var w = b.Writer{ .rest = bytes };
    try w.number(u32, @intCast(diagnostics.len));
    for (diagnostics) |entry| {
        try w.number(u8, @backingInt(entry.level));
        try w.number(u32, if (entry.parent) |id| @intCast(id + 1) else 0);
        try w.text(entry.message);
        try w.number(u32, @intCast(entry.spans.len));
        for (entry.spans) |id| try w.handle(id);
    }
    return bytes;
}

/// Arena owns the two columns. Messages borrow the response bytes.
pub fn decode(a: A, bytes: []const u8, span_count: usize) ![]const Diagnostic {
    if (bytes.len > max_bytes) return error.MacroDiagnosticLimit;
    var r = b.Reader{ .rest = bytes };
    const count = try r.number(u32);
    if (count > max_rows) return error.MacroDiagnosticLimit;
    if (count > r.rest.len / row_header) return error.TruncatedBridgeFrame;
    const rows = try a.alloc(Diagnostic, count);
    errdefer a.free(rows);
    const spans = try a.alloc(b.Span, (r.rest.len - row_header * count) / 4);
    errdefer a.free(spans);
    var used: usize = 0;
    var chain: Chain = .{};
    for (rows, 0..) |*row, i| {
        const level = try r.number(u8);
        if (level >= std.meta.fieldNames(Level).len) return error.InvalidDiagnosticLevel;
        const parent = try r.number(u32);
        row.parent = if (parent == 0) null else parent - 1;
        try chain.push(i, row.parent);
        row.level = @fromBackingInt(level);
        row.message = try r.text();
        const n = try r.number(u32);
        if (n > r.rest.len / 4 or n > spans.len - used) return error.TruncatedBridgeFrame;
        const ids = spans[used..][0..n];
        for (ids) |*id| {
            id.* = try r.handle(b.Span);
            if (@backingInt(id.*) > span_count) return error.UnknownBridgeSpan;
        }
        row.spans = ids;
        used += n;
    }
    if (r.rest.len != 0) return error.TrailingBridgeData;
    return rows;
}

test "rust.host diagnostic preorder, utf8 and expansion-local span bounds" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rows = [_]Diagnostic{
        .{ .level = .warning, .message = "λ", .spans = &.{@fromBackingInt(1)}, .parent = null },
        .{ .level = .note, .message = "first", .spans = &.{}, .parent = 0 },
        .{ .level = .help, .message = "second", .spans = &.{}, .parent = 0 },
        .{ .level = .err, .message = "last", .spans = &.{@fromBackingInt(2)}, .parent = null },
    };
    const bytes = try encode(a, &rows);
    try t.expectEqualDeep(@as([]const Diagnostic, &rows), try decode(a, bytes, 2));
    for (0..bytes.len) |i| try t.expectError(error.TruncatedBridgeFrame, decode(a, bytes[0..i], 2));
    try t.expectError(error.UnknownBridgeSpan, decode(a, bytes, 1));
    const broken = try a.dupe(u8, bytes);
    for ([_]struct { usize, u8, anyerror }{
        .{ 4, 4, error.InvalidDiagnosticLevel },
        .{ 5, 1, error.InvalidDiagnosticParent },
        .{ 17, 255, error.InvalidBridgeText },
        .{ 19, 255, error.TruncatedBridgeFrame },
        .{ 23, 0, error.NullBridgeHandle },
        .{ 0, 0, error.TrailingBridgeData },
    }) |case| {
        @memcpy(broken, bytes);
        broken[case[0]] = case[1];
        try t.expectError(case[2], decode(a, broken, 2));
    }
}
