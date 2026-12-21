//! One delimiter index per buffer. An unmatched opener holds the previous
//! stack head in its own slot until its closer overwrites it.
const std = @import("std");
const lexer = @import("../../front/lexer.zig");
const ids = @import("../ids.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const Tag = @import("../syntax/tokens.zig").Tag;
const A = std.mem.Allocator;

pub const Symbols = @import("../intern.zig").Interner(u8, &.{""});

pub const View = struct {
    tokens: Tokens,
    symbols: *Symbols,
    buffer: ids.Buffer,
    mate: []const u32,
    doc_comments: u32 = 0,

    pub fn word(self: View, i: u32) []const u8 {
        const text = self.tokens.text[i];
        if (text != .empty) return self.symbols.get(@backingInt(text));
        return spelling(self.tokens.tags[i]);
    }

    pub fn origin(self: View, i: u32) Tokens.Origin {
        if (self.tokens.origin) |o| return o[i];
        return .{
            .context = .root,
            .span = .{ .buffer = self.buffer, .token = i },
            .edition = self.tokens.edition,
            .joint = self.joint(i),
        };
    }

    fn joint(self: View, i: u32) bool {
        const starts = self.tokens.starts orelse return false;
        const tags = self.tokens.tags;
        if (i + 1 >= tags.len or !punctuation(tags[i + 1])) return false;
        const size = self.word(i).len + @as(usize, if (tags[i] == .raw_ident) 2 else 0);
        return starts[i + 1] - starts[i] == size;
    }
};

pub fn lex(a: A, symbols: *Symbols, src: []const u8, edition: ids.Edition) !View {
    if (src.len >= std.math.maxInt(u32)) return error.SourceTooLarge;
    const raw = try lexer.lex(a, src);
    const tags = raw.tokens.items(.tag);
    const text = try a.alloc(ids.Symbol, tags.len);
    for (tags, text, 0..) |tag, *sym, i| {
        if (tag == .invalid) return error.InvalidToken;
        if (tag == .eof or @backingInt(tag) >= @backingInt(Tag.l_paren)) {
            sym.* = .empty;
            continue;
        }
        const s = raw.slice(src, i);
        sym.* = @fromBackingInt(try symbols.intern(if (tag == .raw_ident) s[2..] else s));
    }
    var v = try index(a, symbols, .{
        .tags = tags,
        .text = text,
        .starts = raw.tokens.items(.start),
        .edition = edition,
    }, @fromBackingInt(0));
    v.doc_comments = raw.doc_comment_count;
    return v;
}

pub fn index(a: A, symbols: *Symbols, tokens: Tokens, buffer: ids.Buffer) !View {
    const n = tokens.tags.len;
    if (n == 0 or tokens.tags[n - 1] != .eof or n > std.math.maxInt(u32) or tokens.text.len != n)
        return error.InvalidTokenBuffer;
    if (tokens.origin) |o| if (o.len != n) return error.InvalidTokenBuffer;
    if (tokens.starts) |s| if (s.len != n) return error.InvalidTokenBuffer;

    const mate = try a.alloc(u32, n);
    const empty = std.math.maxInt(u32);
    var top: u32 = empty;
    for (tokens.tags, 0..) |tag, pos| {
        const i: u32 = @intCast(pos);
        if (tag == .invalid or (tag == .eof and i + 1 != n)) return error.InvalidToken;
        if (closer(tag) != null) {
            mate[i] = top;
            top = i;
        } else if (isClose(tag)) {
            if (top == empty or closer(tokens.tags[top]) != tag) return error.MismatchedDelimiter;
            mate[i] = top;
            top = mate[top];
            mate[mate[i]] = i;
        } else {
            mate[i] = i;
        }
    }
    if (top != empty) return error.UnclosedDelimiter;
    return .{ .tokens = tokens, .symbols = symbols, .buffer = buffer, .mate = mate };
}

fn closer(tag: Tag) ?Tag {
    if (@hasField(Tag, "open_none") and tag == .open_none) return .close_none;
    return switch (tag) {
        .l_paren => .r_paren,
        .l_brace => .r_brace,
        .l_bracket => .r_bracket,
        else => null,
    };
}

fn isClose(tag: Tag) bool {
    if (@hasField(Tag, "close_none") and tag == .close_none) return true;
    return tag == .r_paren or tag == .r_brace or tag == .r_bracket;
}

fn punctuation(tag: Tag) bool {
    return @backingInt(tag) >= @backingInt(Tag.comma) and @backingInt(tag) <= @backingInt(Tag.caret_eq);
}

fn spelling(tag: Tag) []const u8 {
    if (tag.isAnyKeywordOrIdent() and tag != .ident and tag != .raw_ident) return @tagName(tag)[3..];
    return switch (tag) {
        .l_paren => "(",
        .r_paren => ")",
        .l_bracket => "[",
        .r_bracket => "]",
        .l_brace => "{",
        .r_brace => "}",
        .comma => ",",
        .semi => ";",
        .colon => ":",
        .colon_colon => "::",
        .dot => ".",
        .dot_dot => "..",
        .dot_dot_eq => "..=",
        .dot_dot_dot => "...",
        .arrow => "->",
        .fat_arrow => "=>",
        .pound => "#",
        .dollar => "$",
        .question => "?",
        .at => "@",
        .tilde => "~",
        .eq => "=",
        .eq_eq => "==",
        .bang => "!",
        .bang_eq => "!=",
        .lt => "<",
        .lt_eq => "<=",
        .shl => "<<",
        .shl_eq => "<<=",
        .gt => ">",
        .gt_eq => ">=",
        .shr => ">>",
        .shr_eq => ">>=",
        .plus => "+",
        .plus_eq => "+=",
        .minus => "-",
        .minus_eq => "-=",
        .star => "*",
        .star_eq => "*=",
        .slash => "/",
        .slash_eq => "/=",
        .percent => "%",
        .percent_eq => "%=",
        .amp => "&",
        .amp_amp => "&&",
        .amp_eq => "&=",
        .pipe => "|",
        .pipe_pipe => "||",
        .pipe_eq => "|=",
        .caret => "^",
        .caret_eq => "^=",
        else => "",
    };
}

test "rust.names token tree indexes both directions and keeps token provenance" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(Symbols);
    try syms.init(a);
    defer syms.deinit();
    var v = try lex(a, syms, "fn r#fn([a::b], {})", .rust2021);
    v.buffer = @fromBackingInt(42);
    try t.expectEqualSlices(u32, &.{ 0, 1, 11, 7, 4, 5, 6, 3, 8, 10, 9, 2, 12 }, v.mate);
    try t.expectEqualStrings("fn", v.word(1));
    try t.expectEqualStrings("::", v.word(5));
    try t.expectEqual(v.tokens.text[0], v.tokens.text[1]);
    try t.expect(v.origin(4).joint);
    try t.expectEqual(v.buffer, v.origin(4).span.buffer);
    try t.expectError(error.MismatchedDelimiter, lex(a, syms, "([)]", .rust2021));
    try t.expectError(error.UnclosedDelimiter, lex(a, syms, "{[]", .rust2021));
}
