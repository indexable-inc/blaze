//! L1-Resident Flat-SoA Rust Lexer (`std.MultiArrayList(Token)`).
//!
//! Memory layout:
//! - `tag: TokenTag (1B)`, `start: u32 (4B)`, `len: u32 (4B)` -> **9 bytes/token**
//!   in separate contiguous SoA columns (`[]TokenTag`, `[]u32`, `[]u32`).
//! - Zero per-token heap allocations, zero string copies.
//! - Covers full Rust 2024 lexical grammar: all keywords, raw idents `r#...`,
//!   nested block comments `/* /* */ */`, doc comments, raw/byte/C strings
//!   (`r#"..."#`, `br#"..."#`, `cr#"..."#`, `b"..."`, `c"..."`), byte/char/int/float
//!   literals with type suffixes, lifetimes `'a`/`'static`/`'_`, attributes, and
//!   all multi-character punctuation.

const std = @import("std");
const Allocator = std.mem.Allocator;
const runs = @import("lex_runs.zig");
const rules = @import("lex_scan.zig");
const fmt = std.fmt;
const mem = std.mem;
const testing = std.testing;
const unicode = std.unicode;
const ParserScanner = rules.Scanner(.parser);

pub const TokenTag = enum(u8) {
    eof = 0,
    invalid,

    // Identifiers & lifetimes
    ident,
    raw_ident,
    lifetime,

    // Literals
    int_lit,
    float_lit,
    char_lit,
    byte_lit,
    str_lit,
    raw_str_lit,
    byte_str_lit,
    raw_byte_str_lit,
    c_str_lit,
    raw_c_str_lit,

    // Keywords (Rust 2024 + contextual)
    kw_as,
    kw_async,
    kw_await,
    kw_break,
    kw_const,
    kw_continue,
    kw_crate,
    kw_dyn,
    kw_else,
    kw_enum,
    kw_extern,
    kw_false,
    kw_fn,
    kw_for,
    kw_if,
    kw_impl,
    kw_in,
    kw_let,
    kw_loop,
    kw_macro_rules,
    kw_match,
    kw_mod,
    kw_move,
    kw_mut,
    kw_pub,
    kw_ref,
    kw_return,
    kw_self,
    kw_Self,
    kw_static,
    kw_struct,
    kw_super,
    kw_trait,
    kw_true,
    kw_type,
    kw_unsafe,
    kw_use,
    kw_where,
    kw_while,
    // Weak / contextual keywords (still valid as idents in non-keyword slots)
    kw_union,
    kw_default,
    kw_auto,
    kw_raw,
    kw_try,
    kw_gen,

    // Delimiters
    l_paren, // (
    r_paren, // )
    l_bracket, // [
    r_bracket, // ]
    l_brace, // {
    r_brace, // }

    // Punctuation (single & multi-char)
    comma, // ,
    semi, // ;
    colon, // :
    colon_colon, // ::
    dot, // .
    dot_dot, // ..
    dot_dot_eq, // ..=
    dot_dot_dot, // ...
    arrow, // ->
    fat_arrow, // =>
    pound, // #
    dollar, // $
    question, // ?
    at, // @
    tilde, // ~

    // Operators
    eq, // =
    eq_eq, // ==
    bang, // !
    bang_eq, // !=
    lt, // <
    lt_eq, // <=
    l_arrow, // <-, one token to a macro and no operator
    shl, // <<
    shl_eq, // <<=
    gt, // >
    gt_eq, // >=
    shr, // >>
    shr_eq, // >>=
    plus, // +
    plus_eq, // +=
    minus, // -
    minus_eq, // -=
    star, // *
    star_eq, // *=
    slash, // /
    slash_eq, // /=
    percent, // %
    percent_eq, // %=
    amp, // &
    amp_amp, // &&
    amp_eq, // &=
    pipe, // |
    pipe_pipe, // ||
    pipe_eq, // |=
    caret, // ^
    caret_eq, // ^=

    pub fn isWeakKeyword(self: TokenTag) bool {
        return self == .kw_macro_rules or
            (@backingInt(self) >= @backingInt(TokenTag.kw_union) and @backingInt(self) <= @backingInt(TokenTag.kw_gen));
    }

    pub fn isIdentLike(self: TokenTag) bool {
        return self == .ident or self == .raw_ident or self.isWeakKeyword();
    }

    pub fn isAnyKeywordOrIdent(self: TokenTag) bool {
        return self == .ident or self == .raw_ident or
            (@backingInt(self) >= @backingInt(TokenTag.kw_as) and
                @backingInt(self) <= @backingInt(TokenTag.kw_gen));
    }
};

comptime {
    if (@sizeOf(TokenTag) != 1) @compileError("TokenTag must be 1 byte");
}

pub const Token = struct {
    tag: TokenTag,
    start: u32,
    len: u32,
};

/// Exact SoA byte footprint per token across the 3 parallel arrays (1 + 4 + 4 = 9 bytes).
pub const bytes_per_token: usize = @sizeOf(TokenTag) + @sizeOf(u32) + @sizeOf(u32);

comptime {
    if (bytes_per_token != 9) @compileError("SoA Token must be 9 bytes/token");
}

pub const TokenList = std.MultiArrayList(Token);

pub const LexResult = struct {
    tokens: TokenList,
    invalid_count: u32,
    doc_comment_count: u32,

    pub fn deinit(self: *LexResult, gpa: Allocator) void {
        self.tokens.deinit(gpa);
        self.* = .{ .tokens = .{}, .invalid_count = 0, .doc_comment_count = 0 };
    }

    pub inline fn slice(self: *const LexResult, src: []const u8, tok_idx: usize) []const u8 {
        const starts = self.tokens.items(.start);
        const lens = self.tokens.items(.len);
        const s = starts[tok_idx];
        return src[s .. s + lens[tok_idx]];
    }
};

/// Lexes Rust source bytes into a flat L1-resident `std.MultiArrayList(Token)`.
/// Always appends a terminating `.eof` token at `src.len`.
pub fn lex(gpa: Allocator, src: []const u8) Allocator.Error!LexResult {
    return lexImpl(true, gpa, src);
}

fn lexImpl(comptime fast: bool, gpa: Allocator, src: []const u8) Allocator.Error!LexResult {
    var tokens: TokenList = .{};
    errdefer tokens.deinit(gpa);

    // Reserve three tokens per eight bytes, including dense numeric tables.
    try tokens.setCapacity(gpa, src.len / 8 * 3 + 48);
    var cap = tokens.capacity;
    var tags_ptr = tokens.items(.tag).ptr;
    var starts_ptr = tokens.items(.start).ptr;
    var lens_ptr = tokens.items(.len).ptr;
    var count: usize = 0;

    var i: usize = 0;
    const n = src.len;
    var invalid_count: u32 = 0;
    var doc_comment_count: u32 = 0;

    // Strip optional UTF-8 BOM.
    if (n >= 3 and src[0] == 0xEF and src[1] == 0xBB and src[2] == 0xBF) {
        i = 3;
    }

    // Strip optional Unix shebang `#!...` when not an inner attribute `#![...]`.
    if (i + 1 < n and src[i] == '#' and src[i + 1] == '!') {
        var k = i + 2;
        while (k < n and (src[k] == ' ' or src[k] == '\t' or src[k] == '\r')) : (k += 1) {}
        if (k >= n or src[k] != '[') {
            i = runs.scan(fast, .line, src, i);
        }
    }

    while (true) {
        const start = i;
        const token_tag: TokenTag = token: {
            if (i == n) break :token .eof;
            const c = src[i];
            if (runs.accepts(.space, c)) {
                i = runs.scan(fast, .separator, src, i + 1);
                continue;
            }
            if (c == '/' and i + 1 < n) {
                const next = src[i + 1];
                if (next == '/' or next == '*') {
                    if (i + 2 < n and (src[i + 2] == next or src[i + 2] == '!')) doc_comment_count += 1;
                    i += 2;
                    if (next == '/') {
                        i = runs.scan(fast, .line, src, i);
                        if (i < n) i += 1;
                    } else i = rules.blockEnd(fast, src, i) orelse n;
                    continue;
                }
            }
            if (c >= 128) {
                if (rules.isUnicodeWhitespace(src, i)) |width| {
                    i += width;
                    continue;
                }
            }
            const t = ParserScanner.nextToken(fast, src[i..]);
            i += t.end;
            // The parser counts unknown bytes separately from malformed ticks.
            if (t.tag == .invalid and c != '\'') invalid_count += 1;
            break :token t.tag;
        };
        if (count == cap) {
            // MultiArrayList copies only the published prefix when growing.
            tokens.len = count;
            try tokens.ensureTotalCapacity(gpa, count + 1);
            cap = tokens.capacity;
            tags_ptr = tokens.items(.tag).ptr;
            starts_ptr = tokens.items(.start).ptr;
            lens_ptr = tokens.items(.len).ptr;
        }
        tags_ptr[count] = token_tag;
        starts_ptr[count] = @intCast(start);
        lens_ptr[count] = @intCast(i - start);
        count += 1;
        if (token_tag == .eof) break;

        // Consume the separator of a literal list without another dispatch.
        if (fast and token_tag == .int_lit and i < n and src[i] == ',' and count < cap) {
            tags_ptr[count] = .comma;
            starts_ptr[count] = @intCast(i);
            lens_ptr[count] = 1;
            count += 1;
            i += 1;
            // A single space is the common separator in generated tables.
            if (i < n and src[i] == ' ') {
                i += 1;
                if (i < n and src[i] <= ' ') i = runs.scan(fast, .separator, src, i + 1);
            }
        }
    }
    tokens.len = count;
    return .{
        .tokens = tokens,
        .invalid_count = invalid_count,
        .doc_comment_count = doc_comment_count,
    };
}

test "SIMD runs stop at the same byte as scalar scanning in every lane" {
    inline for (comptime std.meta.tags(runs.Mode)) |run| {
        const fill: u8 = if (run == .space or run == .separator) ' ' else '0';
        var src: [16]u8 = @splat(fill);
        for (0..16) |lane| {
            for (0..256) |byte| {
                src[lane] = @intCast(byte);
                const expected: usize = if (runs.scan(false, run, src[lane .. lane + 1], 0) == 1) 16 else lane;
                try testing.expectEqual(expected, runs.prefixLength(run, src));
            }
            src[lane] = fill;
        }
    }
}

test "lexer preserves counts and spans across vector boundaries" {
    const src = "///0123456789abcdef\n" ++ "                " ++ "abc_0123456789abcdefπ\u{a0}1234567890_1234567;\x01";
    var result = try lex(testing.allocator, src);
    defer result.deinit(testing.allocator);
    try testing.expectEqual(1, result.doc_comment_count);
    try testing.expectEqual(1, result.invalid_count);
    try testing.expectEqualStrings("abc_0123456789abcdefπ", result.slice(src, 0));
    try testing.expectEqualStrings("1234567890_1234567", result.slice(src, 1));
    try testing.expectEqualSlices(TokenTag, &.{ .ident, .int_lit, .semi, .invalid, .eof }, result.tokens.items(.tag));
}

test "string blocks preserve escape parity across boundaries and short tails" {
    const scanner = rules.Scanner(.parser);
    for (0..64) |offset| {
        for (0..130) |slashes| {
            var src: [17 + 63 + 129 + 65]u8 = @splat('a');
            src[0] = '"';
            const start = 17 + offset;
            const end = start + slashes;
            @memset(src[start..end], '\\');
            src[end] = '"';
            src[end + 64] = '"';
            for ([_]usize{ end, end + 1, end + 65 }) |len| {
                const s = src[0..len];
                try testing.expectEqual(scanner.nextToken(false, s), scanner.nextToken(true, s));
            }
        }
    }
}

test "all token columns and counts match scalar scans through four vectors" {
    const gpa = testing.allocator;
    const spaces = @as([64]u8, @splat(' '));
    const digits = @as([64]u8, @splat('9'));
    const hex = @as([64]u8, @splat('F'));
    for (0..65) |n| {
        var buf: [2048]u8 = undefined;
        const src = try fmt.bufPrint(
            &buf,
            "\xef\xbb\xbf#!{0s}\n#![attr]\n///{0s}\n//! doc\n/**{0s}/*nested*/ */ /*!doc*/" ++
                " {1s}abc{0s}π\u{a0}0x{2s}_1u32 0o75 0b11 0x0b, 0xff,  0x20, 0x10u8, 1{0s}.5e-2f32 4f64 " ++
                "\"{0s}\\\"\" r##\"{0s}\"#\"## b\"a\" c\"a\" br#\"b\"# cr#\"c\"# " ++
                "r#type 'x' 'static b'x' \x01" ++ "{3s}",
            .{
                digits[0..n],               spaces[0..n], hex[0..n],
                &@as([512]u8, @splat(';')),
            },
        );
        var expected = try lexImpl(false, gpa, src);
        defer expected.deinit(gpa);
        var actual = try lex(gpa, src);
        defer actual.deinit(gpa);
        try testing.expectEqual(expected.invalid_count, actual.invalid_count);
        try testing.expectEqual(expected.doc_comment_count, actual.doc_comment_count);
        inline for (.{ .tag, .start, .len }) |field| {
            const column = expected.tokens.items(field);
            try testing.expectEqualSlices(@TypeOf(column[0]), column, actual.tokens.items(field));
        }
    }
}

/// The value of a byte or character literal, quotes included. Null when it is malformed.
pub fn charValue(raw: []const u8) ?u32 {
    const byte = raw.len != 0 and raw[0] == 'b';
    const s = if (byte) raw[1..] else raw;
    if (s.len < 3 or s[0] != '\'' or s[s.len - 1] != '\'') return null;
    const body = s[1 .. s.len - 1];
    if (body[0] != '\\') {
        if (byte and !std.ascii.isAscii(body[0])) return null;
        return if (unicode.utf8ValidateSlice(body) and
            (unicode.utf8ByteSequenceLength(body[0]) catch return null) == body.len)
            unicode.utf8Decode(body) catch null
        else
            null;
    }
    if (body.len == 2) return switch (body[1]) {
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        '0' => 0,
        '\\', '\'', '"' => |c| c,
        else => null,
    };
    if (body.len == 4 and body[1] == 'x') return fmt.parseInt(u8, body[2..], 16) catch null;
    if (byte or body.len < 5 or !mem.startsWith(u8, body, "\\u{") or body[body.len - 1] != '}') return null;
    const cp = fmt.parseInt(u21, body[3 .. body.len - 1], 16) catch return null;
    return if (unicode.utf8ValidCodepoint(cp)) cp else null;
}

test "charValue decodes every escape and refuses malformed literals" {
    const cases = [_]struct { []const u8, ?u32 }{
        .{ "'a'", 'a' },         .{ "b'('", '(' },             .{ "'\\''", '\'' }, .{ "b'\\\\'", '\\' },
        .{ "b'\\xff'", 0xff },   .{ "'\\u{1F600}'", 0x1f600 },
        .{ "'é'", 0xe9 },
        .{ "b'é'", null },
        .{ "b'\\u{ff}'", null }, .{ "b'\\u{100}'", null },     .{ "'\\0'", 0 },    .{ "'\\u{D800}'", null },
        .{ "'ab'", null },       .{ "'\\q'", null },           .{ "''", null },
    };
    for (cases) |c| try testing.expectEqual(c[1], charValue(c[0]));
}

pub fn unescapeStringLit(gpa: Allocator, raw: []const u8, ttag: TokenTag) ![]u8 {
    const c_string = ttag == .c_str_lit or ttag == .raw_c_str_lit;
    const first_q = mem.indexOfScalar(u8, raw, '"') orelse return error.InvalidLiteral;
    const last_q = mem.lastIndexOfScalar(u8, raw, '"') orelse return error.InvalidLiteral;
    if (last_q <= first_q) return error.InvalidLiteral;
    // Only the hashes of a raw literal can follow. A suffix is for macros, and no literal with one has a value.
    if (raw.len - last_q - 1 != mem.countScalar(u8, raw[0..first_q], '#')) return error.InvalidLiteral;
    const inner = raw[first_q + 1 .. last_q];
    if (ttag == .raw_str_lit or ttag == .raw_byte_str_lit) return gpa.dupe(u8, inner);
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    errdefer buf.deinit(gpa);
    try buf.ensureTotalCapacity(gpa, inner.len + @as(usize, @intFromBool(c_string)));
    var i: usize = 0;
    if (ttag == .raw_c_str_lit) {
        try buf.appendSlice(gpa, inner);
    } else while (i < inner.len) : (i += 1) {
        if (c_string and inner[i] == '\\' and i + 1 == inner.len) return error.InvalidLiteral;
        if (inner[i] == '\\' and i + 1 < inner.len) {
            i += 1;
            switch (inner[i]) {
                '\n', '\r' => {
                    if (inner[i] == '\r') {
                        if (i + 1 >= inner.len or inner[i + 1] != '\n') return error.InvalidLiteral;
                        i += 1;
                    }
                    while (i + 1 < inner.len and mem.findScalar(u8, " \t\r\n", inner[i + 1]) != null) i += 1;
                },
                'n' => try buf.append(gpa, '\n'),
                'r' => try buf.append(gpa, '\r'),
                't' => try buf.append(gpa, '\t'),
                '0' => try buf.append(gpa, 0),
                '\\' => try buf.append(gpa, '\\'),
                '"' => try buf.append(gpa, '"'),
                '\'' => try buf.append(gpa, '\''),
                'u' => {
                    if (i + 1 >= inner.len or inner[i + 1] != '{') return error.InvalidLiteral;
                    const end = mem.indexOfScalarPos(u8, inner, i + 2, '}') orelse return error.InvalidLiteral;
                    const cp = fmt.parseInt(u21, inner[i + 2 .. end], 16) catch return error.InvalidLiteral;
                    var bytes: [4]u8 = undefined;
                    const len = unicode.utf8Encode(cp, &bytes) catch return error.InvalidLiteral;
                    try buf.appendSlice(gpa, bytes[0..len]);
                    i = end;
                },
                'x' => {
                    if (i + 2 >= inner.len) return error.InvalidLiteral;
                    const byte = fmt.parseInt(u8, inner[i + 1 .. i + 3], 16) catch return error.InvalidLiteral;
                    try buf.append(gpa, byte);
                    i += 2;
                },
                else => if (c_string) return error.InvalidLiteral else try buf.append(gpa, inner[i]),
            }
        } else {
            try buf.append(gpa, inner[i]);
        }
    }
    if (c_string) {
        if (mem.indexOfScalar(u8, buf.items, 0) != null) return error.InvalidLiteral;
        try buf.append(gpa, 0);
    }
    return buf.toOwnedSlice(gpa);
}

test "a suffix belongs to its literal, and no literal with one has a value" {
    const gpa = testing.allocator;
    const src =
        \\"a"i b"a"i r#"a"#i br"a"i c"a"i 'a'i b'a'i '\n'i "a" 'a
    ;
    var result = try lex(gpa, src);
    defer result.deinit(gpa);
    const tags = result.tokens.items(.tag);
    try testing.expectEqualSlices(
        TokenTag,
        &.{
            .str_lit,  .byte_str_lit, .raw_str_lit, .raw_byte_str_lit, .c_str_lit,
            .char_lit, .byte_lit,     .char_lit,    .str_lit,          .lifetime,
            .eof,
        },
        tags,
    );
    for (0..5) |i| {
        try testing.expectError(error.InvalidLiteral, unescapeStringLit(gpa, result.slice(src, @intCast(i)), tags[i]));
    }
    for (5..8) |i| try testing.expectEqual(null, charValue(result.slice(src, @intCast(i))));
}

test "C strings preserve raw bytes, decode escapes and forbid embedded NUL" {
    const gpa = testing.allocator;
    const src =
        \\c"a\xFF" cr"\0" cr#"a"b"# c"\0" c"\x00" c"\u{0}"
    ;
    var result = try lex(gpa, src);
    defer result.deinit(gpa);
    const tags = result.tokens.items(.tag);
    try testing.expectEqualSlices(
        TokenTag,
        &.{ .c_str_lit, .raw_c_str_lit, .raw_c_str_lit, .c_str_lit, .c_str_lit, .c_str_lit, .eof },
        tags,
    );
    for ([_][]const u8{ "a\xff\x00", "\\0\x00", "a\"b\x00" }, 0..) |expected, i| {
        const bytes = try unescapeStringLit(gpa, result.slice(src, @intCast(i)), tags[i]);
        defer gpa.free(bytes);
        try testing.expectEqualStrings(expected, bytes);
    }
    for (3..6) |i| {
        try testing.expectError(error.InvalidLiteral, unescapeStringLit(gpa, result.slice(src, @intCast(i)), tags[i]));
    }
}
