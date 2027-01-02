//! One delimiter index per buffer.
const std = @import("std");
const lexer = @import("../syntax/lexer.zig");
const ids = @import("../ids.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const Tag = @import("../syntax/tokens.zig").Tag;
const Room = @import("../syntax/tokens.zig").Room;
const Sparse = @import("../../store/sparse.zig").Sparse;
const A = std.mem.Allocator;

pub const Symbols = @import("../symbols.zig").Symbols;
const math = std.math;

pub const View = struct {
    tokens: Tokens,
    symbols: *Symbols,
    buffer: ids.Buffer,
    /// Where the other end of each delimiter is.
    mates: Mates,

    pub const Mates = struct {
        /// How far, forward from an opening delimiter and back from a closing one. Zero where that is in `far`.
        near: Sparse(u16) = .{},
        /// In the order of `at`.
        far: *const []const Far = &&.{},

        pub fn copy(m: Mates, a: A) !Mates {
            var out: Mates = .{ .near = try m.near.copy(a) };
            if (m.far.len != 0) {
                const list = try a.create([]const Far);
                list.* = try a.dupe(Far, m.far.*);
                out.far = list;
            }
            return out;
        }

        const Far = struct { at: u32, mate: u32 };

        fn order(i: u32, x: Far) math.Order {
            return math.order(i, x.at);
        }

        /// `pairs` holds each delimiter with its mate, in the order of the file.
        pub fn of(a: A, near: *Sparse(u16).Builder, pairs: []const [2]u32) !Mates {
            var far: std.ArrayList(Far) = .empty;
            for (pairs) |x| {
                const distance = if (x[1] > x[0]) x[1] - x[0] else x[0] - x[1];
                near.put(x[0], math.cast(u16, distance) orelse 0);
                if (distance > math.maxInt(u16)) try far.append(a, .{ .at = x[0], .mate = x[1] });
            }
            var out: Mates = .{ .near = near.finish() };
            if (far.items.len != 0) {
                const list = try a.create([]const Far);
                list.* = try far.toOwnedSlice(a);
                out.far = list;
            }
            return out;
        }
    };

    /// The other end of a delimiter; any other token itself.
    pub inline fn mate(self: View, i: u32) u32 {
        const distance = self.mates.near.get(i) orelse return if (self.mates.near.groups == 0) self.walk(i) else i;
        if (distance == 0) {
            return self.mates.far.*[std.sort.binarySearch(Mates.Far, self.mates.far.*, i, Mates.order).?].mate;
        }
        return if (isClose(self.tokens.tags[i])) i - distance else i + distance;
    }

    /// Without the index, which a finished crate has only for its macros.
    noinline fn walk(self: View, i: u32) u32 {
        const tags = self.tokens.tags;
        const back = isClose(tags[i]);
        if (!back and closer(tags[i]) == null) return i;
        var depth: usize = 0;
        var at: usize = i;
        while (at < tags.len) : (at = if (back) at -% 1 else at + 1) {
            if (isClose(tags[at]) == back and (back or closer(tags[at]) != null)) {
                depth += 1;
            } else if (if (back) closer(tags[at]) != null else isClose(tags[at])) {
                depth -= 1;
                if (depth == 0) return @intCast(at);
            }
        }
        // A file without a tree.
        return i;
    }

    pub fn word(self: View, i: u32) []const u8 {
        const text = self.tokens.text.at(i);
        if (text != .empty) return self.symbols.get(text);
        return spelling(self.tokens.tags[i]);
    }

    pub fn origin(self: View, i: u32) Tokens.Origin {
        if (self.tokens.origin != .file) return self.tokens.origin.at(i);
        return .{
            .context = .root,
            .span = .{ .buffer = self.buffer, .token = i },
            .edition = self.tokens.edition,
            .joint = self.joint(i),
            .spacing = if (self.adjacent(i)) .joined else .alone,
        };
    }

    fn joint(self: View, i: u32) bool {
        const tags = self.tokens.tags;
        return i + 1 < tags.len and punctuation(tags[i + 1]) and self.adjacent(i);
    }

    pub fn adjacent(self: View, i: u32) bool {
        return self.room(i) == .touches;
    }

    /// Between this token and the next one.
    pub fn room(self: View, i: u32) Room {
        const starts = self.tokens.starts orelse return .other;
        const tags = self.tokens.tags;
        if (i + 1 >= tags.len) return .other;
        const raw = tags[i] == .raw_ident;
        const text = self.word(i);
        const size = @as(u32, @intCast(text.len)) + @as(u32, if (raw) 2 else 0);
        // `r#fail` is a name, and never the word that `Room` asks for.
        // A replaced body stands behind the end of its file, whose tokens then do not rise.
        return .of(if (raw) "" else text, starts.at(i + 1) -% starts.at(i) -% size, tags[i + 1]);
    }
};

pub fn lex(a: A, symbols: *Symbols, src: []const u8, edition: ids.Edition) !View {
    return lexInto(a, a, symbols, src, edition, .spelled);
}

/// For a source file: what stays lives in `keep`, the rest in `scratch`.
pub fn lexInto(
    keep: A,
    scratch: A,
    symbols: *Symbols,
    src: []const u8,
    edition: ids.Edition,
    docs: @import("../syntax/source.zig").Docs,
) !View {
    return index(
        keep,
        symbols,
        try @import("../syntax/source.zig").lexInto(keep, scratch, symbols, src, edition, docs),
        @fromBackingInt(0),
    );
}

pub fn ident(tag: Tag) bool {
    return @backingInt(tag) <= @backingInt(Tag.kw_gen) and
        @as(lexer.TokenTag, @fromBackingInt(@backingInt(tag))).isAnyKeywordOrIdent();
}

pub fn index(a: A, symbols: *Symbols, tokens: Tokens, buffer: ids.Buffer) !View {
    const n = tokens.tags.len;
    if (n == 0 or tokens.tags[n - 1] != .eof or n > math.maxInt(u32) or tokens.text.len() != n)
        return error.InvalidTokenBuffer;
    if (tokens.origin.len()) |o| if (o != n) return error.InvalidTokenBuffer;
    if (tokens.starts) |s| if (s.len() != n) return error.InvalidTokenBuffer;

    var count: usize = 0;
    for (tokens.tags) |tag| count += @intFromBool(closer(tag) != null or isClose(tag));
    var mates: Sparse(u16).Builder = try .init(a, n, count);
    // Last, so that an arena takes it back.
    const at = try a.alloc([2]u32, count);
    defer a.free(at);
    const empty = math.maxInt(u32);
    // The number of the innermost open delimiter among the delimiters. Its second place holds that of the one around
    // it.
    var top: u32 = empty;
    var next: u32 = 0;
    for (tokens.tags, 0..) |tag, pos| {
        const i: u32 = @intCast(pos);
        if (tag == .invalid or (tag == .eof and i + 1 != n)) return error.InvalidToken;
        if (closer(tag) != null) {
            at[next] = .{ i, top };
            top = next;
        } else if (isClose(tag)) {
            if (top == empty or closer(tokens.tags[at[top][0]]) != tag) return error.MismatchedDelimiter;
            at[next] = .{ i, at[top][0] };
            const around = at[top][1];
            at[top][1] = i;
            top = around;
        } else continue;
        next += 1;
    }
    if (top != empty) return error.UnclosedDelimiter;
    var indexed = tokens;
    indexed.symbols = symbols;
    return .{ .tokens = indexed, .symbols = symbols, .buffer = buffer, .mates = try .of(a, &mates, at) };
}

/// What rustc says of a file without a tree, at the bracket that has no partner. Null when nothing here is wrong.
pub fn broken(tokens: *const Tokens, symbols: *const Symbols) ?@import("../syntax/tree.zig").Error {
    var open: [256]u32 = undefined;
    var n: usize = 0;
    const tags = tokens.tags;
    for (tags, 0..) |tag, pos| {
        const i: u32 = @intCast(pos);
        const text = if (tokens.text.at(i) == .empty) "" else symbols.get(tokens.text.at(i));
        if (tag == .invalid) {
            return .{
                .token = @fromBackingInt(i),
                .message = if (std.mem.startsWith(u8, text, "/*"))
                    "this comment has no end"
                else
                    "no token starts with this",
            };
        }
        // It reaches to the end of the file, so any bracket behind it is in it.
        if (i + 2 == tags.len and
            text.len != 0 and
            (text[0] == '"' or tag == .str_lit or tag == .byte_str_lit) and
            (text.len < 2 or text[text.len - 1] != '"'))
            return .{ .token = @fromBackingInt(i), .message = "this string has no end" };
    }
    for (tags, 0..) |tag, pos| {
        const i: u32 = @intCast(pos);
        if (closer(tag) != null) {
            if (n == open.len) return null;
            open[n] = i;
            n += 1;
        } else if (isClose(tag)) {
            if (n != 0 and closer(tags[open[n - 1]]) == tag) {
                n -= 1;
                continue;
            }
            // Where a bracket further out waits for this one, the last one that was opened has no partner.
            for (open[0..n]) |at| {
                if (closer(tags[at]) == tag) {
                    return .{ .token = @fromBackingInt(open[n - 1]), .message = "this bracket is never closed" };
                }
            }
            return .{ .token = @fromBackingInt(i), .message = "this bracket closes nothing" };
        }
    }
    return if (n == 0) null else .{ .token = @fromBackingInt(open[n - 1]), .message = "this bracket is never closed" };
}

fn closer(tag: Tag) ?Tag {
    if (tag == .open_none) return .close_none;
    return switch (tag) {
        .l_paren => .r_paren,
        .l_brace => .r_brace,
        .l_bracket => .r_bracket,
        else => null,
    };
}

fn isClose(tag: Tag) bool {
    if (tag == .close_none) return true;
    return tag == .r_paren or tag == .r_brace or tag == .r_bracket;
}

pub fn punctuation(tag: Tag) bool {
    return @backingInt(tag) >= @backingInt(Tag.comma) and @backingInt(tag) <= @backingInt(Tag.caret_eq);
}

fn spelling(tag: Tag) []const u8 {
    if (ident(tag) and tag != .ident and tag != .raw_ident) return @tagName(tag)[3..];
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
        .l_arrow => "<-",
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

test "rust.names the room after a token is that after its spelling" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(Symbols);
    try syms.init(a);
    defer syms.deinit();
    for ([_]struct { []const u8, Room }{
        .{ "fail .a", .fail_dot },
        .{ "fail\n.a", .fail_dot },
        .{ "fail  .a", .other },
        .{ "fail.a", .touches },
        .{ "fail a", .other },
        .{ "r#fail .a", .other },
        .{ "r#fail.a", .touches },
        .{ "abc .a", .other },
        .{ "?.a", .touches },
        .{ "? .a", .other },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], (try lex(a, syms, case[0], .blaze2027)).room(0));
    }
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
    for ([_]u32{ 0, 1, 11, 7, 4, 5, 6, 3, 8, 10, 9, 2, 12 }, 0..) |mate, i| {
        try t.expectEqual(mate, v.mate(@intCast(i)));
    }
    var bare = v;
    bare.mates = .{};
    for (0..v.tokens.tags.len) |i| try t.expectEqual(v.mate(@intCast(i)), bare.mate(@intCast(i)));
    try t.expectEqualStrings("fn", v.word(1));
    try t.expectEqualStrings("::", v.word(5));
    try t.expectEqual(v.tokens.text.at(0), v.tokens.text.at(1));
    try t.expect(v.origin(4).joint);
    try t.expectEqual(v.buffer, v.origin(4).span.buffer);
    for ([_]u32{ 65533, 65534, 65535 }) |commas| {
        const text = try a.alloc(u8, commas + 4);
        @memset(text, ',');
        text[0..2].* = "[(".*;
        text[commas + 2 ..][0..2].* = ")]".*;
        const far = try lex(a, syms, text, .rust2021);
        for ([_][2]u32{ .{ 0, commas + 3 }, .{ 1, commas + 2 }, .{ 2, 2 } }) |x| {
            for (0..2) |i| try t.expectEqual(x[1 - i], far.mate(x[i]));
        }
    }
    try t.expectError(error.MismatchedDelimiter, lex(a, syms, "([)]", .rust2021));
    try t.expectError(error.UnclosedDelimiter, lex(a, syms, "{[]", .rust2021));
}

const Input = struct { view: View, start: u32, end: u32 };

/// The longest run of `"#..#` in the text, the quote included.
fn rawHashes(text: []const u8) usize {
    var most: usize = 0;
    var run: usize = 0;
    for (text) |b| {
        run = if (b == '"') 1 else if (b == '#' and run != 0) run + 1 else 0;
        most = @max(most, run);
    }
    return most;
}

/// How a doc comment's text is spelled where it becomes an attribute. `stringify!` shows it.
pub const Doc = enum {
    /// `"text"`, for a procedural macro.
    str,
    /// `r"text"` with as many `#` as the text needs, for a declarative one.
    raw,
};

/// The literal in the attribute that a whole doc comment stands for.
pub fn docLiteral(a: A, comment: []const u8, as: Doc) ![]u8 {
    if (comment.len < 3) return error.InvalidDocComment;
    const end = if (comment[1] == '*') comment.len -| 2 else comment.len;
    if (end < 3) return error.InvalidDocComment;
    const body = comment[3..end];
    var string: std.ArrayList(u8) = .empty;
    errdefer string.deinit(a);
    const hashes = if (as == .raw) rawHashes(body) else 0;
    if (as == .raw) try string.append(a, 'r');
    try string.appendNTimes(a, '#', hashes);
    try string.append(a, '"');
    for (body, 0..) |b, j| {
        if (b == '\r' and j + 1 < body.len and body[j + 1] == '\n') continue;
        if (as == .str and (b == '\\' or b == '"')) try string.append(a, '\\');
        try string.append(a, b);
    }
    try string.append(a, '"');
    try string.appendNTimes(a, '#', hashes);
    return string.toOwnedSlice(a);
}

/// Doc comments are attributes by the time a macro sees them.
pub fn macroInput(a: A, v: View, first: u32, last: u32, as: Doc) !Input {
    const tags = v.tokens.tags[first..last];
    const outer = std.mem.countScalar(Tag, tags, .doc_outer);
    const inner = std.mem.countScalar(Tag, tags, .doc_inner);
    if (outer + inner == 0) return .{ .view = v, .start = first, .end = last };
    const count = @as(u64, tags.len) + 5 * @as(u64, outer) + 6 * @as(u64, inner);
    if (count >= math.maxInt(u32)) return error.InvalidTokenBuffer;
    var rows: std.MultiArrayList(struct { tag: Tag, text: ids.Symbol, origin: Tokens.Origin }) = .empty;
    try rows.ensureTotalCapacity(a, @intCast(count + 1));
    const doc = try v.symbols.intern("doc");
    var i = first;
    while (i < last) : (i += 1) {
        const tag = v.tokens.tags[i];
        var origin = v.origin(i);
        if (tag != .doc_outer and tag != .doc_inner) {
            rows.appendAssumeCapacity(.{ .tag = tag, .text = v.tokens.text.at(i), .origin = origin });
            continue;
        }
        const string = try docLiteral(a, v.word(i), as);
        defer a.free(string);
        const literal = try v.symbols.intern(string);
        const lit: Tag = if (as == .raw) .raw_str_lit else .str_lit;
        for ([_]Tag{ .pound, .bang, .l_bracket, .ident, .eq, lit, .r_bracket }) |k| {
            if (k == .bang and tag == .doc_outer) continue;
            origin.joint = k == .pound or k == .bang;
            rows.appendAssumeCapacity(.{ .tag = k, .text = switch (k) {
                .ident => doc,
                .str_lit, .raw_str_lit => literal,
                else => .empty,
            }, .origin = origin });
        }
    }
    rows.appendAssumeCapacity(.{ .tag = .eof, .text = .empty, .origin = v.origin(last) });
    const result = try index(
        a,
        v.symbols,
        .{
            .tags = rows.items(.tag),
            .text = .{ .all = rows.items(.text) },
            .origin = .{ .loose = rows.items(.origin) },
            .edition = v.tokens.edition,
        },
        v.buffer,
    );
    return .{ .view = result, .start = 0, .end = @intCast(count) };
}
