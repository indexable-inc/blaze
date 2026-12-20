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
        return switch (self) {
            .kw_macro_rules, .kw_union, .kw_default, .kw_auto, .kw_raw, .kw_try, .kw_gen => true,
            else => false,
        };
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
    var tokens: TokenList = .{};
    errdefer tokens.deinit(gpa);

    // Rust code averages ~5.5 bytes per token; pre-allocating src.len/4 + 16 avoids reallocs.
    try tokens.ensureTotalCapacity(gpa, src.len / 4 + 16);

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
            while (i < n and src[i] != '\n') : (i += 1) {}
        }
    }

    while (i < n) {
        const c = src[i];

        // Fast-path whitespace skipping.
        if (c <= ' ') {
            if (c == ' ' or c == '\n' or c == '\r' or c == '\t' or c == 0x0B or c == 0x0C) {
                i += 1;
                if (i < n and src[i] <= ' ') i = scanRun(.space, src, i + 1);
                continue;
            }
        }

        const start = i;

        // Comments (`//`, `/* ... */` with nesting) vs `/` and `/=`.
        if (c == '/') {
            if (i + 1 < n) {
                const next = src[i + 1];
                if (next == '/') {
                    if (i + 2 < n and (src[i + 2] == '/' or src[i + 2] == '!')) {
                        doc_comment_count += 1;
                    }
                    i += 2;
                    i = scanRun(.comment, src, i);
                    if (i < n) i += 1;
                    continue;
                } else if (next == '*') {
                    if (i + 2 < n and (src[i + 2] == '*' or src[i + 2] == '!')) {
                        doc_comment_count += 1;
                    }
                    i += 2;
                    var depth: u32 = 1;
                    while (i < n and depth > 0) {
                        if (i + 1 < n and src[i] == '/' and src[i + 1] == '*') {
                            depth += 1;
                            i += 2;
                        } else if (i + 1 < n and src[i] == '*' and src[i + 1] == '/') {
                            depth -= 1;
                            i += 2;
                        } else {
                            i += 1;
                        }
                    }
                    continue;
                } else if (next == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .slash_eq, .start = @intCast(start), .len = 2 });
                    continue;
                }
            }
            i += 1;
            try tokens.append(gpa, .{ .tag = .slash, .start = @intCast(start), .len = 1 });
            continue;
        }

        // Identifiers, keywords, raw idents (`r#ident`), raw/byte/C strings (`r#"..."#`, `b"..."`, `br#"..."#`, `c"..."`, `cr#"..."#`, `b'a'`).
        if (isIdentStartAscii(c)) {
            // Check raw/byte/C literal prefixes before falling back to identifier.
            if (c == 'r') {
                if (i + 1 < n and src[i + 1] == '"') {
                    i = scanRawString(src, i + 1, 0);
                    try tokens.append(gpa, .{ .tag = .raw_str_lit, .start = @intCast(start), .len = @intCast(i - start) });
                    continue;
                } else if (i + 1 < n and src[i + 1] == '#') {
                    // Could be raw string `r#"..."#` OR raw identifier `r#ident`.
                    var hashes: usize = 0;
                    var k = i + 1;
                    while (k < n and src[k] == '#') : (k += 1) hashes += 1;
                    if (k < n and src[k] == '"') {
                        i = scanRawString(src, k, hashes);
                        try tokens.append(gpa, .{ .tag = .raw_str_lit, .start = @intCast(start), .len = @intCast(i - start) });
                        continue;
                    } else if (hashes == 1 and k < n and isIdentStartByte(src[k])) {
                        i = scanIdentTail(src, k);
                        try tokens.append(gpa, .{ .tag = .raw_ident, .start = @intCast(start), .len = @intCast(i - start) });
                        continue;
                    }
                }
            } else if (c == 'b') {
                if (i + 1 < n) {
                    const next = src[i + 1];
                    if (next == '"') {
                        i = scanQuotedString(src, i + 2);
                        try tokens.append(gpa, .{ .tag = .byte_str_lit, .start = @intCast(start), .len = @intCast(i - start) });
                        continue;
                    } else if (next == '\'') {
                        i = scanCharLit(src, i + 2);
                        try tokens.append(gpa, .{ .tag = .byte_lit, .start = @intCast(start), .len = @intCast(i - start) });
                        continue;
                    } else if (next == 'r') {
                        var hashes: usize = 0;
                        var k = i + 2;
                        while (k < n and src[k] == '#') : (k += 1) hashes += 1;
                        if (k < n and src[k] == '"') {
                            i = scanRawString(src, k, hashes);
                            try tokens.append(gpa, .{ .tag = .raw_byte_str_lit, .start = @intCast(start), .len = @intCast(i - start) });
                            continue;
                        }
                    }
                }
            } else if (c == 'c') {
                if (i + 1 < n) {
                    const next = src[i + 1];
                    if (next == '"') {
                        i = scanQuotedString(src, i + 2);
                        try tokens.append(gpa, .{ .tag = .c_str_lit, .start = @intCast(start), .len = @intCast(i - start) });
                        continue;
                    } else if (next == 'r') {
                        var hashes: usize = 0;
                        var k = i + 2;
                        while (k < n and src[k] == '#') : (k += 1) hashes += 1;
                        if (k < n and src[k] == '"') {
                            i = scanRawString(src, k, hashes);
                            try tokens.append(gpa, .{ .tag = .raw_c_str_lit, .start = @intCast(start), .len = @intCast(i - start) });
                            continue;
                        }
                    }
                }
            }

            i = scanIdentTail(src, i + 1);
            const word = src[start..i];
            const tag = classifyKeyword(word);
            try tokens.append(gpa, .{ .tag = tag, .start = @intCast(start), .len = @intCast(i - start) });
            continue;
        }

        // Numeric literals (decimal, 0x, 0o, 0b, float, exponent, suffixes).
        if (c >= '0' and c <= '9') {
            const res = scanNumber(src, i);
            i = res.end;
            try tokens.append(gpa, .{ .tag = res.tag, .start = @intCast(start), .len = @intCast(i - start) });
            continue;
        }

        // Quoted string literal `"..."`.
        if (c == '"') {
            i = scanQuotedString(src, i + 1);
            try tokens.append(gpa, .{ .tag = .str_lit, .start = @intCast(start), .len = @intCast(i - start) });
            continue;
        }

        // Char literal `'a'`, `'\n'`, `'\u{...}'` vs Lifetime `'a`, `'static`, `'_`.
        if (c == '\'') {
            const res = scanTick(src, i);
            i = res.end;
            try tokens.append(gpa, .{ .tag = res.tag, .start = @intCast(start), .len = @intCast(i - start) });
            continue;
        }

        // Punctuation & operators.
        switch (c) {
            '(' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .l_paren, .start = @intCast(start), .len = 1 });
            },
            ')' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .r_paren, .start = @intCast(start), .len = 1 });
            },
            '[' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .l_bracket, .start = @intCast(start), .len = 1 });
            },
            ']' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .r_bracket, .start = @intCast(start), .len = 1 });
            },
            '{' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .l_brace, .start = @intCast(start), .len = 1 });
            },
            '}' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .r_brace, .start = @intCast(start), .len = 1 });
            },
            ',' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .comma, .start = @intCast(start), .len = 1 });
            },
            ';' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .semi, .start = @intCast(start), .len = 1 });
            },
            '#' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .pound, .start = @intCast(start), .len = 1 });
            },
            '$' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .dollar, .start = @intCast(start), .len = 1 });
            },
            '?' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .question, .start = @intCast(start), .len = 1 });
            },
            '@' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .at, .start = @intCast(start), .len = 1 });
            },
            '~' => {
                i += 1;
                try tokens.append(gpa, .{ .tag = .tilde, .start = @intCast(start), .len = 1 });
            },
            ':' => {
                if (i + 1 < n and src[i + 1] == ':') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .colon_colon, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .colon, .start = @intCast(start), .len = 1 });
                }
            },
            '.' => {
                if (i + 1 < n and src[i + 1] == '.') {
                    if (i + 2 < n and src[i + 2] == '=') {
                        i += 3;
                        try tokens.append(gpa, .{ .tag = .dot_dot_eq, .start = @intCast(start), .len = 3 });
                    } else if (i + 2 < n and src[i + 2] == '.') {
                        i += 3;
                        try tokens.append(gpa, .{ .tag = .dot_dot_dot, .start = @intCast(start), .len = 3 });
                    } else {
                        i += 2;
                        try tokens.append(gpa, .{ .tag = .dot_dot, .start = @intCast(start), .len = 2 });
                    }
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .dot, .start = @intCast(start), .len = 1 });
                }
            },
            '=' => {
                if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .eq_eq, .start = @intCast(start), .len = 2 });
                } else if (i + 1 < n and src[i + 1] == '>') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .fat_arrow, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .eq, .start = @intCast(start), .len = 1 });
                }
            },
            '!' => {
                if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .bang_eq, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .bang, .start = @intCast(start), .len = 1 });
                }
            },
            '<' => {
                if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .lt_eq, .start = @intCast(start), .len = 2 });
                } else if (i + 1 < n and src[i + 1] == '<') {
                    if (i + 2 < n and src[i + 2] == '=') {
                        i += 3;
                        try tokens.append(gpa, .{ .tag = .shl_eq, .start = @intCast(start), .len = 3 });
                    } else {
                        i += 2;
                        try tokens.append(gpa, .{ .tag = .shl, .start = @intCast(start), .len = 2 });
                    }
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .lt, .start = @intCast(start), .len = 1 });
                }
            },
            '>' => {
                if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .gt_eq, .start = @intCast(start), .len = 2 });
                } else if (i + 1 < n and src[i + 1] == '>') {
                    if (i + 2 < n and src[i + 2] == '=') {
                        i += 3;
                        try tokens.append(gpa, .{ .tag = .shr_eq, .start = @intCast(start), .len = 3 });
                    } else {
                        i += 2;
                        try tokens.append(gpa, .{ .tag = .shr, .start = @intCast(start), .len = 2 });
                    }
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .gt, .start = @intCast(start), .len = 1 });
                }
            },
            '+' => {
                if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .plus_eq, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .plus, .start = @intCast(start), .len = 1 });
                }
            },
            '-' => {
                if (i + 1 < n and src[i + 1] == '>') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .arrow, .start = @intCast(start), .len = 2 });
                } else if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .minus_eq, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .minus, .start = @intCast(start), .len = 1 });
                }
            },
            '*' => {
                if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .star_eq, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .star, .start = @intCast(start), .len = 1 });
                }
            },
            '%' => {
                if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .percent_eq, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .percent, .start = @intCast(start), .len = 1 });
                }
            },
            '&' => {
                if (i + 1 < n and src[i + 1] == '&') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .amp_amp, .start = @intCast(start), .len = 2 });
                } else if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .amp_eq, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .amp, .start = @intCast(start), .len = 1 });
                }
            },
            '|' => {
                if (i + 1 < n and src[i + 1] == '|') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .pipe_pipe, .start = @intCast(start), .len = 2 });
                } else if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .pipe_eq, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .pipe, .start = @intCast(start), .len = 1 });
                }
            },
            '^' => {
                if (i + 1 < n and src[i + 1] == '=') {
                    i += 2;
                    try tokens.append(gpa, .{ .tag = .caret_eq, .start = @intCast(start), .len = 2 });
                } else {
                    i += 1;
                    try tokens.append(gpa, .{ .tag = .caret, .start = @intCast(start), .len = 1 });
                }
            },
            else => {
                // Non-ASCII UTF-8 identifier (or Unicode whitespace / symbol).
                if (c >= 0x80) {
                    const cp_len = utf8SeqLen(c);
                    if (isUnicodeWhitespace(src, i)) |ws_len| {
                        i += ws_len;
                        continue;
                    }
                    i = scanIdentTail(src, @min(n, i + cp_len));
                    try tokens.append(gpa, .{ .tag = .ident, .start = @intCast(start), .len = @intCast(i - start) });
                } else {
                    i += 1;
                    invalid_count += 1;
                    try tokens.append(gpa, .{ .tag = .invalid, .start = @intCast(start), .len = 1 });
                }
            },
        }
    }

    try tokens.append(gpa, .{ .tag = .eof, .start = @intCast(n), .len = 0 });
    return .{
        .tokens = tokens,
        .invalid_count = invalid_count,
        .doc_comment_count = doc_comment_count,
    };
}

inline fn isIdentStartAscii(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_';
}

inline fn isIdentStartByte(c: u8) bool {
    return isIdentStartAscii(c) or c >= 0x80;
}

inline fn isIdentContAscii(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or (c >= '0' and c <= '9') or c == '_';
}

inline fn utf8SeqLen(lead: u8) usize {
    if (lead < 0x80) return 1;
    if ((lead & 0xE0) == 0xC0) return 2;
    if ((lead & 0xF0) == 0xE0) return 3;
    if ((lead & 0xF8) == 0xF0) return 4;
    return 1;
}

fn isUnicodeWhitespace(src: []const u8, idx: usize) ?usize {
    const n = src.len;
    const b0 = src[idx];
    // NBSP U+00A0: C2 A0, NEL U+0085: C2 85
    if (b0 == 0xC2 and idx + 1 < n and (src[idx + 1] == 0xA0 or src[idx + 1] == 0x85)) return 2;
    // U+2000..U+200A, U+2028, U+2029, U+202F: E2 80 ...
    if (b0 == 0xE2 and idx + 2 < n and src[idx + 1] == 0x80) {
        const b2 = src[idx + 2];
        if ((b2 >= 0x80 and b2 <= 0x8A) or b2 == 0xA8 or b2 == 0xA9 or b2 == 0xAF) return 3;
    }
    // Ideographic space U+3000: E3 80 80
    if (b0 == 0xE3 and idx + 2 < n and src[idx + 1] == 0x80 and src[idx + 2] == 0x80) return 3;
    return null;
}

const Run = enum { space, comment, decimal, ident };
const Bytes = @Vector(16, u8);

/// Select the earliest terminating lane with NEON UMINV, avoiding a movemask.
inline fn prefixLength(comptime run: Run, bytes: Bytes) usize {
    const lanes: Bytes = .{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
    const full: Bytes = @splat(16);
    const keep = switch (run) {
        .space => bytes <= @as(Bytes, @splat(' ')),
        .comment => bytes != @as(Bytes, @splat('\n')),
        .decimal, .ident => blk: {
            const digits = bytes -% @as(Bytes, @splat('0'));
            const numeric = @select(u8, bytes == @as(Bytes, @splat('_')), @as(Bytes, @splat(0)), digits);
            if (run == .decimal) break :blk numeric < @as(Bytes, @splat(10));
            const letters = (bytes | @as(Bytes, @splat(32))) -% @as(Bytes, @splat('a'));
            break :blk @select(u8, letters < @as(Bytes, @splat(26)), @as(Bytes, @splat(0)), numeric) < @as(Bytes, @splat(10));
        },
    };
    return @reduce(.Min, @select(u8, keep, full, lanes));
}

inline fn scanRun(comptime run: Run, src: []const u8, start: usize) usize {
    var i = start;
    while (src.len - i >= 16) : (i += 16) {
        const count = prefixLength(run, src[i..][0..16].*);
        if (count != 16) return i + count;
    }
    while (i < src.len) : (i += 1) {
        const c = src[i];
        const keep = switch (run) {
            .space => c <= ' ',
            .comment => c != '\n',
            .decimal => std.ascii.isDigit(c) or c == '_',
            .ident => isIdentContAscii(c),
        };
        if (!keep) break;
    }
    return i;
}

fn scanIdentTail(src: []const u8, start: usize) usize {
    var i = start;
    while (i < src.len) {
        if (isIdentContAscii(src[i])) i = scanRun(.ident, src, i + 1);
        if (i == src.len or src[i] < 0x80 or isUnicodeWhitespace(src, i) != null) break;
        i = @min(src.len, i + utf8SeqLen(src[i]));
    }
    return i;
}

fn scanQuotedString(src: []const u8, start: usize) usize {
    var i = start;
    const n = src.len;
    while (i < n) {
        const c = src[i];
        if (c == '"') return i + 1;
        if (c == '\\') {
            i = @min(n, i + 2);
            continue;
        }
        i += 1;
    }
    return n;
}

/// `quote_pos` points to the opening `"` of a raw string with `hashes` `#` chars.
fn scanRawString(src: []const u8, quote_pos: usize, hashes: usize) usize {
    var i = quote_pos + 1;
    const n = src.len;
    while (i < n) {
        const next_quote = std.mem.indexOfScalarPos(u8, src, i, '"') orelse return n;
        var k = next_quote + 1;
        var matched: usize = 0;
        while (matched < hashes and k < n and src[k] == '#') {
            k += 1;
            matched += 1;
        }
        if (matched == hashes) return k;
        i = next_quote + 1;
    }
    return n;
}

fn scanCharLit(src: []const u8, start: usize) usize {
    var i = start;
    const n = src.len;
    if (i < n and src[i] == '\\') {
        i = @min(n, i + 2);
        while (i < n and src[i] != '\'' and src[i] != '\n') : (i += 1) {}
        if (i < n and src[i] == '\'') return i + 1;
        return i;
    }
    if (i < n) {
        i = @min(n, i + utf8SeqLen(src[i]));
        if (i < n and src[i] == '\'') return i + 1;
    }
    return i;
}

const ScanOutcome = struct { tag: TokenTag, end: usize };

/// Disambiguates char literals (`'a'`, `'\''`, `'\u{1F600}'`, `'🦀'`) from lifetimes (`'a`, `'static`, `'_`).
fn scanTick(src: []const u8, tick_pos: usize) ScanOutcome {
    const n = src.len;
    const i = tick_pos + 1;
    if (i >= n) return .{ .tag = .invalid, .end = n };

    const c = src[i];
    // Escaped char literal: `'\n'`, `'\''`, `'\x7f'`, `'\u{...}'`.
    if (c == '\\') {
        return .{ .tag = .char_lit, .end = scanCharLit(src, i) };
    }

    // Raw lifetime `'r#ident` (Rust 2021+).
    if (c == 'r' and i + 2 < n and src[i + 1] == '#' and isIdentStartByte(src[i + 2])) {
        return .{ .tag = .lifetime, .end = scanIdentTail(src, i + 2) };
    }

    // Check if a single UTF-8 scalar is immediately followed by closing `'`.
    const cp_len = utf8SeqLen(c);
    const after_cp = @min(n, i + cp_len);
    if (c != '\'' and c != '\n' and c != '\r' and after_cp < n and src[after_cp] == '\'') {
        return .{ .tag = .char_lit, .end = after_cp + 1 };
    }

    // Lifetime `'ident` or `'_`.
    if (isIdentStartByte(c)) {
        return .{ .tag = .lifetime, .end = scanIdentTail(src, after_cp) };
    }

    return .{ .tag = .invalid, .end = i };
}

fn scanNumber(src: []const u8, start: usize) ScanOutcome {
    const n = src.len;
    var i = start;
    var is_float = false;

    if (src[i] == '0' and i + 1 < n) {
        const prefix = src[i + 1];
        if (prefix == 'x' or prefix == 'X') {
            i += 2;
            while (i < n and (isHexDigit(src[i]) or src[i] == '_')) : (i += 1) {}
            i = scanLiteralSuffix(src, i);
            return .{ .tag = .int_lit, .end = i };
        } else if (prefix == 'o' or prefix == 'O') {
            i += 2;
            while (i < n and ((src[i] >= '0' and src[i] <= '7') or src[i] == '_')) : (i += 1) {}
            i = scanLiteralSuffix(src, i);
            return .{ .tag = .int_lit, .end = i };
        } else if (prefix == 'b' or prefix == 'B') {
            i += 2;
            while (i < n and (src[i] == '0' or src[i] == '1' or src[i] == '_')) : (i += 1) {}
            i = scanLiteralSuffix(src, i);
            return .{ .tag = .int_lit, .end = i };
        }
    }

    i = scanRun(.decimal, src, i);

    // Fractional part: `.` followed by neither `.` nor ident-start (keeps `0..10` and `0.abs()` as int!).
    if (i < n and src[i] == '.') {
        const next_is_dot = (i + 1 < n and src[i + 1] == '.');
        const next_is_ident = (i + 1 < n and isIdentStartByte(src[i + 1]));
        if (!next_is_dot and !next_is_ident) {
            is_float = true;
            i += 1;
            i = scanRun(.decimal, src, i);
        }
    }

    // Scientific exponent: `e`/`E` followed by optional `+`/`-` and digits.
    if (i < n and (src[i] == 'e' or src[i] == 'E')) {
        var k = i + 1;
        if (k < n and (src[k] == '+' or src[k] == '-')) k += 1;
        if (k < n and ((src[k] >= '0' and src[k] <= '9') or src[k] == '_')) {
            is_float = true;
            i = k;
            i = scanRun(.decimal, src, i);
        }
    }

    // Optional numeric type suffix (e.g. `u64`, `usize`, `i32`, `f64`).
    const suffix_start = i;
    i = scanLiteralSuffix(src, i);
    if (!is_float and i > suffix_start) {
        const suf = src[suffix_start..i];
        if (std.mem.eql(u8, suf, "f32") or std.mem.eql(u8, suf, "f64") or std.mem.eql(u8, suf, "f16") or std.mem.eql(u8, suf, "f128")) {
            is_float = true;
        }
    }

    return .{ .tag = if (is_float) .float_lit else .int_lit, .end = i };
}

inline fn isHexDigit(c: u8) bool {
    return (c >= '0' and c <= '9') or (c >= 'a' and c <= 'f') or (c >= 'A' and c <= 'F');
}

fn scanLiteralSuffix(src: []const u8, start: usize) usize {
    if (start < src.len and isIdentStartAscii(src[start])) {
        return scanIdentTail(src, start + 1);
    }
    return start;
}

/// Branch-predicted length + first-byte Rust keyword classifier (~1-2 ns/ident).
inline fn classifyKeyword(word: []const u8) TokenTag {
    return switch (word.len) {
        2 => switch (word[0]) {
            'a' => if (word[1] == 's') .kw_as else .ident,
            'f' => if (word[1] == 'n') .kw_fn else .ident,
            'i' => switch (word[1]) {
                'f' => .kw_if,
                'n' => .kw_in,
                else => .ident,
            },
            else => .ident,
        },
        3 => switch (word[0]) {
            'd' => if (std.mem.eql(u8, word, "dyn")) .kw_dyn else .ident,
            'f' => if (std.mem.eql(u8, word, "for")) .kw_for else .ident,
            'g' => if (std.mem.eql(u8, word, "gen")) .kw_gen else .ident,
            'l' => if (std.mem.eql(u8, word, "let")) .kw_let else .ident,
            'm' => switch (word[1]) {
                'o' => if (word[2] == 'd') .kw_mod else .ident,
                'u' => if (word[2] == 't') .kw_mut else .ident,
                else => .ident,
            },
            'p' => if (std.mem.eql(u8, word, "pub")) .kw_pub else .ident,
            'r' => switch (word[1]) {
                'a' => if (word[2] == 'w') .kw_raw else .ident,
                'e' => if (word[2] == 'f') .kw_ref else .ident,
                else => .ident,
            },
            't' => if (std.mem.eql(u8, word, "try")) .kw_try else .ident,
            'u' => if (std.mem.eql(u8, word, "use")) .kw_use else .ident,
            else => .ident,
        },
        4 => switch (word[0]) {
            'a' => if (std.mem.eql(u8, word, "auto")) .kw_auto else .ident,
            'e' => switch (word[1]) {
                'l' => if (std.mem.eql(u8, word, "else")) .kw_else else .ident,
                'n' => if (std.mem.eql(u8, word, "enum")) .kw_enum else .ident,
                else => .ident,
            },
            'i' => if (std.mem.eql(u8, word, "impl")) .kw_impl else .ident,
            'l' => if (std.mem.eql(u8, word, "loop")) .kw_loop else .ident,
            'm' => if (std.mem.eql(u8, word, "move")) .kw_move else .ident,
            's' => if (std.mem.eql(u8, word, "self")) .kw_self else .ident,
            'S' => if (std.mem.eql(u8, word, "Self")) .kw_Self else .ident,
            't' => switch (word[1]) {
                'r' => if (std.mem.eql(u8, word, "true")) .kw_true else .ident,
                'y' => if (std.mem.eql(u8, word, "type")) .kw_type else .ident,
                else => .ident,
            },
            else => .ident,
        },
        5 => switch (word[0]) {
            'a' => switch (word[1]) {
                's' => if (std.mem.eql(u8, word, "async")) .kw_async else .ident,
                'w' => if (std.mem.eql(u8, word, "await")) .kw_await else .ident,
                else => .ident,
            },
            'b' => if (std.mem.eql(u8, word, "break")) .kw_break else .ident,
            'c' => switch (word[1]) {
                'o' => if (std.mem.eql(u8, word, "const")) .kw_const else .ident,
                'r' => if (std.mem.eql(u8, word, "crate")) .kw_crate else .ident,
                else => .ident,
            },
            'f' => if (std.mem.eql(u8, word, "false")) .kw_false else .ident,
            'm' => if (std.mem.eql(u8, word, "match")) .kw_match else .ident,
            's' => if (std.mem.eql(u8, word, "super")) .kw_super else .ident,
            't' => if (std.mem.eql(u8, word, "trait")) .kw_trait else .ident,
            'u' => if (std.mem.eql(u8, word, "union")) .kw_union else .ident,
            'w' => switch (word[2]) {
                'e' => if (std.mem.eql(u8, word, "where")) .kw_where else .ident,
                'i' => if (std.mem.eql(u8, word, "while")) .kw_while else .ident,
                else => .ident,
            },
            else => .ident,
        },
        6 => switch (word[0]) {
            'e' => if (std.mem.eql(u8, word, "extern")) .kw_extern else .ident,
            'r' => if (std.mem.eql(u8, word, "return")) .kw_return else .ident,
            's' => switch (word[2]) {
                'a' => if (std.mem.eql(u8, word, "static")) .kw_static else .ident,
                'r' => if (std.mem.eql(u8, word, "struct")) .kw_struct else .ident,
                else => .ident,
            },
            'u' => if (std.mem.eql(u8, word, "unsafe")) .kw_unsafe else .ident,
            else => .ident,
        },
        7 => if (std.mem.eql(u8, word, "default")) .kw_default else .ident,
        8 => if (std.mem.eql(u8, word, "continue")) .kw_continue else .ident,
        11 => if (std.mem.eql(u8, word, "macro_rules")) .kw_macro_rules else .ident,
        else => .ident,
    };
}

test "SIMD runs stop at the same byte as scalar scanning in every lane" {
    inline for (comptime std.meta.tags(Run)) |run| {
        const fill: u8 = if (run == .space) ' ' else '0';
        var src: [16]u8 = @splat(fill);
        for (0..16) |lane| {
            for (0..256) |byte| {
                src[lane] = @intCast(byte);
                const expected: usize = if (scanRun(run, src[lane .. lane + 1], 0) == 1) 16 else lane;
                try std.testing.expectEqual(expected, prefixLength(run, src));
            }
            src[lane] = fill;
        }
    }
}

test "lexer preserves counts and spans across vector boundaries" {
    const src = "///0123456789abcdef\n" ++ "                " ++ "abc_0123456789abcdefπ\u{a0}1234567890_1234567;\x01";
    var result = try lex(std.testing.allocator, src);
    defer result.deinit(std.testing.allocator);
    try std.testing.expectEqual(1, result.doc_comment_count);
    try std.testing.expectEqual(1, result.invalid_count);
    try std.testing.expectEqualStrings("abc_0123456789abcdefπ", result.slice(src, 0));
    try std.testing.expectEqualStrings("1234567890_1234567", result.slice(src, 1));
    try std.testing.expectEqualSlices(TokenTag, &.{ .ident, .int_lit, .semi, .invalid, .eof }, result.tokens.items(.tag));
}
