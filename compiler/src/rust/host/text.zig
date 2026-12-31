//! Text operations use the compiler's token classifier. Request text dies
//! at dispatch return, so a parsed stream retains one copy of its source.
const std = @import("std");
const scan = @import("../syntax/lex_scan.zig");
const tt = @import("../names/tt.zig");
const ArrayList = std.ArrayList;
const mem = std.mem;
const Index = scan.Scanner(.index);
const b = @import("bridge.zig");
const Server = @import("server.zig").Server;
const S = []const u8;
const Literal = @FieldType(b.Tree, "literal");
const max_depth = @import("../nesting.zig").limit;

pub fn literal(src: S, span: b.Span) !Literal {
    if (src.len == 0) return error.InvalidMacroText;
    const negative = src[0] == '-';
    const token = src[@intFromBool(negative)..];
    if (token.len == 0 or (negative and !std.ascii.isDigit(token[0]))) return error.InvalidMacroText;
    const t = Index.nextToken(false, token);
    if (t.end != token.len) return error.InvalidMacroText;
    var start: usize = 0;
    var end = src.len;
    var tail = src.len;
    var kind: b.Kind = undefined;
    switch (t.tag) {
        .int_lit, .float_lit => {
            kind = if (t.tag == .int_lit) .integer else .float;
            end = @import("../syntax/scale.zig").numericEnd(token) + @as(usize, @intFromBool(negative));
            tail = end;
        },
        .char_lit, .byte_lit, .str_lit, .c_str_lit, .byte_str_lit, .raw_str_lit, .raw_c_str_lit, .raw_byte_str_lit => {
            const quote: u8 = if (t.tag == .char_lit or t.tag == .byte_lit) '\'' else '"';
            start = (mem.findScalar(u8, src, quote) orelse return error.InvalidMacroText) + 1;
            end = mem.findScalarLast(u8, src, quote) orelse return error.InvalidMacroText;
            if (end < start) return error.InvalidMacroText;
            const hashes = std.math.cast(u8, mem.countScalar(u8, src[0..start], '#')) orelse
                return error.InvalidMacroText;
            tail = end + 1 + hashes;
            if (tail > src.len) return error.InvalidMacroText;
            kind = switch (t.tag) {
                .char_lit => .char,
                .byte_lit => .byte,
                .str_lit => .str,
                .c_str_lit => .c_str,
                .byte_str_lit => .byte_str,
                .raw_str_lit => .{ .str_raw = hashes },
                .raw_c_str_lit => .{ .c_str_raw = hashes },
                .raw_byte_str_lit => .{ .byte_str_raw = hashes },
                else => unreachable,
            };
        },
        else => return error.InvalidMacroText,
    }
    return .{
        .kind = kind,
        .symbol = src[start..end],
        .suffix = if (tail == src.len) null else src[tail..],
        .span = span,
    };
}

pub fn parseLiteral(w: *b.Writer, src: S, span: b.Span) !void {
    const l = literal(src, span) catch |err| switch (err) {
        error.InvalidMacroText => return rejected(w),
    };
    // Result::Ok and Tree::Literal each have one tag byte.
    const slot = w.rest;
    try w.tree(.{ .literal = l });
    slot[0] = 0;
}

fn rejected(w: *b.Writer) !void {
    try w.flag(true);
    try w.text("invalid token stream");
}

fn punct(s: S) bool {
    return s.len != 0 and
        mem.findScalar(u8, "=<>!~+-*/%^&|@.,;:#$?", s[0]) != null and
        !mem.startsWith(u8, s, "//") and
        !mem.startsWith(u8, s, "/*");
}

const Parser = struct {
    s: *Server,
    rest: S,
    span: b.Span,

    /// Stops at a doc comment.
    fn trivia(p: *Parser) !void {
        while (p.rest.len != 0) {
            const src = p.rest;
            if (std.ascii.isWhitespace(src[0])) {
                p.rest = src[1..];
                continue;
            }
            if (scan.isUnicodeWhitespace(src, 0)) |n| {
                p.rest = src[n..];
                continue;
            }
            if (mem.startsWith(u8, src, "//")) {
                if (mem.startsWith(u8, src, "//!") or
                    (mem.startsWith(u8, src, "///") and !mem.startsWith(u8, src, "////")))
                {
                    return;
                }
                p.rest = src[mem.findScalar(u8, src, '\n') orelse src.len ..];
            } else if (mem.startsWith(u8, src, "/*")) {
                if (mem.startsWith(u8, src, "/*!") or
                    (mem.startsWith(u8, src, "/**") and
                        !mem.startsWith(u8, src, "/***") and
                        !mem.startsWith(u8, src, "/**/")))
                {
                    return;
                }
                p.rest = src[scan.blockEnd(false, src, 2) orelse return error.InvalidMacroText ..];
            } else break;
        }
    }

    /// A doc comment is an attribute to a macro.
    fn doc(p: *Parser, list: *ArrayList(b.Tree)) !void {
        const src = p.rest;
        const line = src[1] == '/';
        const end = if (line)
            mem.findScalar(u8, src, '\n') orelse src.len
        else
            scan.blockEnd(false, src, 2) orelse return error.InvalidMacroText;
        p.rest = src[end..];
        const s = p.s;
        try s.charge(6);
        const lit = try tt.docLiteral(s.a, src[0..if (line and src[end - 1] == '\r') end - 1 else end], .str);
        const inside = try s.lists.dupe(b.Tree, &.{
            .{ .ident = .{ .symbol = "doc", .prefix = .normal, .span = p.span } },
            .{ .punct = .{ .ch = '=', .joint = false, .span = p.span } },
            .{ .literal = try literal(lit, p.span) },
        });
        const index = try s.resolve(try s.store(.fromOwnedSlice(inside)), true);
        try list.append(s.lists, .{ .punct = .{ .ch = '#', .joint = false, .span = p.span } });
        if (src[2] == '!') try list.append(s.lists, .{ .punct = .{ .ch = '!', .joint = false, .span = p.span } });
        try list.append(s.lists, .{ .group = .{
            .delimiter = .bracket,
            .stream = @fromBackingInt(index),
            .open = p.span,
            .close = p.span,
            .entire = p.span,
        } });
    }

    fn sequence(p: *Parser, close: u8, depth: usize) anyerror!b.Stream {
        if (depth > max_depth) return error.MacroGroupDepth;
        var list: ArrayList(b.Tree) = .empty;
        const s = p.s;
        while (true) {
            try p.trivia();
            const src = p.rest;
            if (src.len == 0) {
                if (close != 0) return error.InvalidMacroText;
                break;
            }
            if (mem.startsWith(u8, src, "//") or mem.startsWith(u8, src, "/*")) {
                try p.doc(&list);
                continue;
            }
            const ch = src[0];
            p.rest = src[1..];
            if (ch == close and close != 0) break;
            try s.charge(1);
            if (mem.findScalar(u8, "({[", ch)) |i| {
                const inner = try p.sequence(")}]"[i], depth + 1);
                const index = try s.resolve(inner, true);
                const empty = s.streams.items[index].items.len == 0;
                if (empty) try s.release(index);
                try list.append(s.lists, .{ .group = .{
                    .delimiter = @fromBackingInt(@as(u8, @intCast(i))),
                    .stream = if (empty) null else @fromBackingInt(index),
                    .open = p.span,
                    .close = p.span,
                    .entire = p.span,
                } });
                continue;
            }
            if (punct(src)) {
                try list.append(s.lists, .{ .punct = .{ .ch = ch, .joint = punct(p.rest), .span = p.span } });
                continue;
            }
            const t = Index.nextToken(false, src);
            if (t.tag == .invalid or t.end == 0) return error.InvalidMacroText;
            p.rest = src[t.end..];
            var word = src[0..t.end];
            if (t.tag == .lifetime or t.tag.isAnyKeywordOrIdent()) {
                if (t.tag == .lifetime) {
                    try s.charge(1);
                    try list.append(s.lists, .{ .punct = .{ .ch = '\'', .joint = true, .span = p.span } });
                    word = word[1..];
                }
                const raw = mem.startsWith(u8, word, "r#");
                if (raw) word = word[2..];
                if (!try @import("../syntax/nfc.zig").plain(word)) return error.UnsupportedMacroIdentifierNormalization;
                if (raw) {
                    for ([_]S{ "_", "self", "Self", "super", "crate" }) |bad| {
                        if (mem.eql(u8, word, bad)) return error.InvalidMacroText;
                    }
                }
                try list.append(s.lists, .{ .ident = .{
                    .symbol = word,
                    .prefix = if (raw) .raw else .normal,
                    .span = p.span,
                } });
            } else {
                try list.append(s.lists, .{ .literal = try literal(word, p.span) });
            }
        }
        return s.store(list);
    }
};

pub fn parse(s: *Server, w: *b.Writer, src: S, span: b.Span) !void {
    var p = Parser{ .s = s, .rest = try s.a.dupe(u8, src), .span = span };
    const handle = p.sequence(0, 0) catch |err| switch (err) {
        error.InvalidMacroText => return rejected(w),
        else => return err,
    };
    try w.flag(false);
    try w.handle(handle);
}

const Printer = struct {
    s: *Server,
    out: ArrayList(u8) = .empty,
    scratch: ArrayList(u8) = .empty,
    left: usize = 2_000_000,
    limit: usize,

    fn push(p: *Printer, bytes: S) !void {
        if (bytes.len > p.limit - p.out.items.len) return error.BridgeStorageFull;
        try p.out.appendSlice(p.s.a, bytes);
    }

    fn sequence(p: *Printer, index: u32, depth: usize) anyerror!void {
        if (depth > max_depth) return error.MacroGroupDepth;
        const trees = p.s.streams.items[index].items;
        if (trees.len > p.left) return error.MacroTokenBudgetExceeded;
        p.left -= trees.len;
        var space = false;
        for (trees) |tree| {
            if (space) try p.push(" ");
            space = true;
            switch (tree) {
                .ident => |v| {
                    switch (v.prefix) {
                        .raw => try p.push("r#"),
                        .normal => {},
                        .forced_keyword => return error.UnsupportedForcedKeyword,
                    }
                    try p.push(v.symbol);
                },
                .punct => |v| {
                    try p.push(&.{v.ch});
                    space = !v.joint;
                },
                .literal => |v| {
                    p.scratch.clearRetainingCapacity();
                    _ = try @import("expansion.zig").literal(p.s.a, &p.scratch, v);
                    try p.push(p.scratch.items);
                },
                .group => |g| {
                    const left, const right = switch (g.delimiter) {
                        .brace => .{
                            @as(S, if (g.stream == null) "{" else "{ "),
                            @as(S, if (g.stream == null) "}" else " }"),
                        },
                        .paren => .{ @as(S, "("), @as(S, ")") },
                        .bracket => .{ @as(S, "["), @as(S, "]") },
                        .none, .fragment => .{ @as(S, ""), @as(S, "") },
                    };
                    try p.push(left);
                    if (g.stream) |inner| try p.sequence(@backingInt(inner), depth + 1);
                    try p.push(right);
                },
            }
        }
    }
};

pub fn print(s: *Server, w: *b.Writer, index: u32) !void {
    var p = Printer{ .s = s, .limit = w.rest.len -| 8 };
    try p.sequence(index, 0);
    try w.text(p.out.items);
}

test "rust.host parsed streams own text and preserve groups, joint punctuation and suffixes" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const site: b.Span = @fromBackingInt(1);
    var s = Server{
        .a = a,
        .lists = a,
        .spans = &.{.{
            .start = 0,
            .end = 1,
            .file = "test",
            .local = null,
            .parent = null,
            .source = site,
            .line = 1,
            .column = 1,
            .context = 0,
        }},
        .call_site = site,
    };
    const cases = [_]struct { S, ?S }{
        .{ "", "" },
        .{ "(r#match::item('a, [1.0e-3f64,0x1_au32]))", "(r#match :: item ('a , [1.0e-3f64 , 0x1_au32]))" },
        .{ "a/*n/*s*/t*/=>{b'c' // line\n}", "a => { b'c' }" },
        .{ "br##\"x\"## cr\"hi\"", "br##\"x\"## cr\"hi\"" },
        .{ "/// a \"q\"\r\nx /*! b */ //// no\n/**/", "# [doc = \" a \\\"q\\\"\"] x # ! [doc = \" b \"]" },
        .{ "\u{d9e}", "\u{d9e}" },
        .{ "[)", null },
        .{ "(", null },
        .{ "r#self", null },
        .{ "/*", null },
        .{ "\x00", null },
    };
    var buf: [1024]u8 = undefined;
    var reply: [1024]u8 = undefined;
    for (cases) |case| {
        var request = b.Writer{ .rest = &buf };
        try request.number(u8, 8);
        try request.text(case[0]);
        var answer = b.Reader{ .rest = try s.dispatch(buf[0 .. buf.len - request.rest.len], &reply) };
        try t.expect(!try answer.flag());
        try t.expectEqual(case[1] == null, try answer.flag());
        if (case[1]) |expected| {
            const stream = try answer.handle(b.Stream);
            @memset(&buf, 0);
            request = .{ .rest = &buf };
            try request.number(u8, 9);
            try request.handle(stream);
            var text = b.Reader{ .rest = try s.dispatch(buf[0..5], &reply) };
            try t.expect(!try text.flag());
            try t.expectEqualStrings(expected, try text.text());
            for (try s.finish(stream)) |tree| switch (tree) {
                .group => |g| try t.expectEqual(site, g.entire),
                inline else => |v| try t.expectEqual(site, v.span),
            };
        } else try t.expect((try answer.text()).len > 0);
    }
}
