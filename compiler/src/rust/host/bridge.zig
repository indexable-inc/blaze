//! Pinned bridge/mod.rs and rpc.rs. The worker owns the frame until the
//! consumer has interned its strings. The expansion owns handle liveness.
const std = @import("std");
const meta = std.meta;

/// What the macro library reads and writes is said in these. The library holds the text, so a compiler with another one
/// never takes it.
pub const text = @embedFile("bridge.zig") ++ @embedFile("batch.zig") ++ @embedFile("server.zig");

pub const Stream = enum(u32) { _ };
pub const Span = enum(u32) { _ };
pub const Delimiter = enum(u8) {
    paren,
    brace,
    bracket,
    /// A program made it, or took it from its stream and gave it back. rustc parses through it.
    none,
    /// Ours, never sent to a program, which gets `none`: a group of `macro_rules!` in a stream that the
    /// program passed on whole. rustc still parses it as a group.
    fragment,
};
pub const Prefix = enum(u8) { normal, raw, forced_keyword };
pub const Kind = union(enum(u8)) {
    byte,
    char,
    integer,
    float,
    str,
    str_raw: u8,
    byte_str,
    byte_str_raw: u8,
    c_str,
    c_str_raw: u8,
    err_with_guarantee,
};

pub const Tree = union(enum(u8)) {
    group: struct {
        delimiter: Delimiter,
        stream: ?Stream,
        open: Span,
        close: Span,
        entire: Span,
    },
    punct: struct {
        ch: u8,
        joint: bool,
        span: Span,
    },
    ident: struct {
        symbol: []const u8,
        prefix: Prefix,
        span: Span,
    },
    literal: struct {
        kind: Kind,
        symbol: []const u8,
        suffix: ?[]const u8,
        span: Span,
    },
};

pub const Error = error{
    TruncatedBridgeFrame,
    TrailingBridgeData,
    InvalidBridgeTag,
    InvalidBridgeText,
    InvalidBridgePunctuation,
    NullBridgeHandle,
    BridgeStorageFull,
};

/// One message. It is address space: only what a message fills becomes memory, which the worker limits.
pub const most_message = 1 << 30;
/// What one run of a program may print.
pub const most_output = 256 << 20;

fn punctuation(ch: u8) Error!u8 {
    return switch (ch) {
        '=',
        '<',
        '>',
        '!',
        '~',
        '+',
        '-',
        '*',
        '/',
        '%',
        '^',
        '&',
        '|',
        '@',
        '.',
        ',',
        ';',
        ':',
        '#',
        '$',
        '?',
        '\'',
        => ch,
        else => error.InvalidBridgePunctuation,
    };
}

pub const Reader = struct {
    rest: []const u8,

    pub fn take(r: *Reader, count: u64) Error![]const u8 {
        if (count > r.rest.len) return error.TruncatedBridgeFrame;
        const n: usize = @intCast(count);
        const bytes = r.rest[0..n];
        r.rest = r.rest[n..];
        return bytes;
    }

    pub fn number(r: *Reader, comptime T: type) Error!T {
        const n = @sizeOf(T);
        return std.mem.readInt(T, (try r.take(n))[0..n], .little);
    }

    pub fn handle(r: *Reader, comptime T: type) Error!T {
        const id = try r.number(u32);
        if (id == 0) return error.NullBridgeHandle;
        return @fromBackingInt(id);
    }

    pub fn flag(r: *Reader) Error!bool {
        return switch (try r.number(u8)) {
            0 => false,
            1 => true,
            else => error.InvalidBridgeTag,
        };
    }

    pub fn text(r: *Reader) Error![]const u8 {
        const bytes = try r.take(try r.number(u64));
        if (!std.unicode.utf8ValidateSlice(bytes)) return error.InvalidBridgeText;
        return bytes;
    }

    fn tag(r: *Reader, comptime T: type) Error!T {
        const id = try r.number(u8);
        if (id >= (comptime meta.fieldNames(T)).len) return error.InvalidBridgeTag;
        return @fromBackingInt(id);
    }

    fn kind(r: *Reader) Error!Kind {
        return switch (try r.tag(meta.Tag(Kind))) {
            inline .str_raw, .byte_str_raw, .c_str_raw => |t| @unionInit(Kind, @tagName(t), try r.number(u8)),
            inline else => |t| @unionInit(Kind, @tagName(t), {}),
        };
    }

    pub fn tree(r: *Reader) Error!Tree {
        return switch (try r.tag(meta.Tag(Tree))) {
            .group => .{
                .group = .{
                    .delimiter = try r.tag(Delimiter),
                    // Option is Some = 0, None = 1, unlike bool.
                    .stream = if (try r.flag()) null else try r.handle(Stream),
                    .open = try r.handle(Span),
                    .close = try r.handle(Span),
                    .entire = try r.handle(Span),
                },
            },
            .punct => .{ .punct = .{
                .ch = try punctuation(try r.number(u8)),
                .joint = try r.flag(),
                .span = try r.handle(Span),
            } },
            .ident => .{ .ident = .{
                .symbol = try r.text(),
                .prefix = try r.tag(Prefix),
                .span = try r.handle(Span),
            } },
            .literal => .{ .literal = .{
                .kind = try r.kind(),
                .symbol = try r.text(),
                .suffix = if (try r.flag()) null else try r.text(),
                .span = try r.handle(Span),
            } },
        };
    }

    pub fn trees(r: *Reader, storage: []Tree) Error![]Tree {
        const count = try r.number(u64);
        // The shortest possible record is a single punctuation mark.
        if (count > r.rest.len / 7) return error.TruncatedBridgeFrame;
        if (count > storage.len) return error.BridgeStorageFull;
        const result = storage[0..@intCast(count)];
        for (result) |*slot| slot.* = try r.tree();
        return result;
    }
};

pub fn decode(frame: []const u8, storage: []Tree) Error![]Tree {
    var r: Reader = .{ .rest = frame };
    const result = try r.trees(storage);
    if (r.rest.len != 0) return error.TrailingBridgeData;
    return result;
}

pub const Writer = struct {
    rest: []u8,

    fn reserve(w: *Writer, n: usize) Error![]u8 {
        if (n > w.rest.len) return error.BridgeStorageFull;
        const bytes = w.rest[0..n];
        w.rest = w.rest[n..];
        return bytes;
    }

    pub fn number(w: *Writer, comptime T: type, value: T) Error!void {
        const n = @sizeOf(T);
        std.mem.writeInt(T, (try w.reserve(n))[0..n], value, .little);
    }

    pub fn handle(w: *Writer, value: anytype) Error!void {
        const id = @backingInt(value);
        if (id == 0) return error.NullBridgeHandle;
        try w.number(u32, id);
    }

    pub fn flag(w: *Writer, value: bool) Error!void {
        try w.number(u8, @intFromBool(value));
    }

    pub fn text(w: *Writer, bytes: []const u8) Error!void {
        if (!std.unicode.utf8ValidateSlice(bytes)) return error.InvalidBridgeText;
        try w.number(u64, bytes.len);
        @memcpy(try w.reserve(bytes.len), bytes);
    }

    pub fn tree(w: *Writer, value: Tree) Error!void {
        try w.number(u8, @backingInt(@as(meta.Tag(Tree), value)));
        switch (value) {
            .group => |g| {
                try w.number(u8, @backingInt(g.delimiter));
                try w.flag(g.stream == null);
                if (g.stream) |id| try w.handle(id);
                try w.handle(g.open);
                try w.handle(g.close);
                try w.handle(g.entire);
            },
            .punct => |p| {
                try w.number(u8, try punctuation(p.ch));
                try w.flag(p.joint);
                try w.handle(p.span);
            },
            .ident => |i| {
                try w.text(i.symbol);
                try w.number(u8, @backingInt(i.prefix));
                try w.handle(i.span);
            },
            .literal => |l| {
                try w.number(u8, @backingInt(@as(meta.Tag(Kind), l.kind)));
                switch (l.kind) {
                    .str_raw, .byte_str_raw, .c_str_raw => |n| try w.number(u8, n),
                    .byte, .char, .integer, .float, .str, .byte_str, .c_str, .err_with_guarantee => {},
                }
                try w.text(l.symbol);
                try w.flag(l.suffix == null);
                if (l.suffix) |suffix| try w.text(suffix);
                try w.handle(l.span);
            },
        }
    }
};

pub fn encode(output: []u8, trees: []const Tree) Error![]const u8 {
    var w: Writer = .{ .rest = output };
    try w.number(u64, trees.len);
    for (trees) |value| try w.tree(value);
    return output[0 .. output.len - w.rest.len];
}

test "rust.host pinned bridge records preserve tags, spans and option order" {
    const t = std.testing;
    const one = "\x01\x00\x00\x00";
    const two = "\x02\x00\x00\x00";
    const count = "\x06\x00\x00\x00\x00\x00\x00\x00";
    const str = two ++ "\x00\x00\x00\x00" ++ "λ";
    const frame = count ++
        "\x00\x02\x00" ++ two ++ one ++ two ++ one ++
        "\x00\x03\x01" ++ one ++ one ++ one ++
        "\x01+\x01" ++ two ++
        "\x02" ++ str ++ "\x02" ++ one ++
        "\x03\x09\xff" ++ str ++ "\x01" ++ one ++
        "\x03\x02" ++ one ++ "\x00\x00\x00\x007\x00" ++ str ++ two;
    var result: [6]Tree = undefined;
    var output: [frame.len]u8 = undefined;
    const items = try decode(frame, &result);
    try t.expectEqual(@as(Stream, @fromBackingInt(2)), items[0].group.stream.?);
    try t.expect(items[1].group.stream == null);
    try t.expect(items[2].punct.joint);
    try t.expectEqual(Prefix.forced_keyword, items[3].ident.prefix);
    try t.expectEqual(255, items[4].literal.kind.c_str_raw);
    try t.expectEqualStrings("λ", items[5].literal.suffix.?);
    try t.expectEqualSlices(u8, frame, try encode(&output, items));
    try t.expectError(error.BridgeStorageFull, encode(output[0 .. output.len - 1], items));
    try t.expectError(error.BridgeStorageFull, decode(frame, result[0..5]));
    try t.expectError(error.TrailingBridgeData, decode(frame ++ "!", &result));
    for (0..frame.len) |end| try t.expectError(error.TruncatedBridgeFrame, decode(frame[0..end], &result));
}

test "rust.host malformed bridge fields fail before unchecked conversion" {
    var storage: [1]Tree = undefined;
    const count = "\x01\x00\x00\x00\x00\x00\x00\x00";
    const huge = "\xff\xff\xff\xff\xff\xff\xff\xff";
    const cases = [_]struct { []const u8, Error }{
        .{ huge, error.TruncatedBridgeFrame },
        .{ count ++ huge, error.InvalidBridgeTag },
        .{ count ++ "\x01a" ++ huge, error.InvalidBridgePunctuation },
        .{ count ++ "\x01-" ++ huge, error.InvalidBridgeTag },
        .{ count ++ "\x01-\x00\x00\x00\x00\x00", error.NullBridgeHandle },
        .{ count ++ "\x02" ++ huge, error.TruncatedBridgeFrame },
        .{ count ++ "\x02" ++ count ++ huge, error.InvalidBridgeText },
        .{ count ++ "\x03" ++ huge, error.InvalidBridgeTag },
        .{ count ++ "\x00\x00" ++ huge, error.InvalidBridgeTag },
    };
    for (cases) |case| try std.testing.expectError(case[1], decode(case[0], &storage));
}

test "rust.host every literal tag consumes only its own payload" {
    const t = std.testing;
    const kinds = [_]Kind{
        .byte,     .char,                  .integer, .float,                .str,                .{ .str_raw = 0 },
        .byte_str, .{ .byte_str_raw = 6 }, .c_str,   .{ .c_str_raw = 250 }, .err_with_guarantee,
    };
    const count = "\x01\x00\x00\x00\x00\x00\x00\x00";
    const tail = count ++ "x\x01\x04\x03\x02\x01";
    var storage: [1]Tree = undefined;
    var output: [32]u8 = undefined;
    for (kinds, 0..) |k, i| {
        const frame = try encode(&output, &.{.{ .literal = .{
            .kind = k,
            .symbol = "x",
            .suffix = null,
            .span = @fromBackingInt(0x01020304),
        } }});
        try t.expectEqual(i, frame[9]);
        const extra: usize = @intFromBool(i == 5 or i == 7 or i == 9);
        try t.expectEqualSlices(u8, tail, frame[10 + extra ..]);
        const trees = try decode(frame, &storage);
        try t.expectEqualDeep(k, trees[0].literal.kind);
    }
}
