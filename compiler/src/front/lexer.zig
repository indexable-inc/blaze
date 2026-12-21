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
            i = scanRun(fast, .comment, src, i);
        }
    }

    while (true) {
        const start = i;
        const token_tag: TokenTag = token: {
            if (i == n) break :token .eof;
            const c = src[i];

            switch (c) {
                ' ', 0x09...0x0d => {
                    i += 1;
                    if (i < n and src[i] <= ' ') i = scanRun(fast, .space, src, i + 1);
                    continue;
                },

                // Comments (`//`, `/* ... */` with nesting) vs `/` and `/=`.
                '/' => {
                    if (i + 1 < n) {
                        const next = src[i + 1];
                        if (next == '/') {
                            if (i + 2 < n and (src[i + 2] == '/' or src[i + 2] == '!')) {
                                doc_comment_count += 1;
                            }
                            i += 2;
                            i = scanRun(fast, .comment, src, i);
                            if (i < n) i += 1;
                            continue;
                        } else if (next == '*') {
                            if (i + 2 < n and (src[i + 2] == '*' or src[i + 2] == '!')) {
                                doc_comment_count += 1;
                            }
                            i += 2;
                            var depth: u32 = 1;
                            while (i < n and depth > 0) {
                                i = scanRun(fast, .block, src, i);
                                if (i == n) break;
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
                            break :token .slash_eq;
                        }
                    }
                    i += 1;
                    break :token .slash;
                },

                // Identifiers, keywords, raw idents (`r#ident`), raw/byte/C strings (`r#"..."#`, `b"..."`, `br#"..."#`, `c"..."`, `cr#"..."#`, `b'a'`).
                'a'...'z', 'A'...'Z', '_' => {
                    // Check raw/byte/C literal prefixes before falling back to identifier.
                    if (c == 'r') {
                        if (i + 1 < n and src[i + 1] == '"') {
                            i = scanRawString(fast, src, i + 1, 0);
                            break :token .raw_str_lit;
                        } else if (i + 1 < n and src[i + 1] == '#') {
                            // Could be raw string `r#"..."#` OR raw identifier `r#ident`.
                            var hashes: usize = 0;
                            var k = i + 1;
                            while (k < n and src[k] == '#') : (k += 1) hashes += 1;
                            if (k < n and src[k] == '"') {
                                i = scanRawString(fast, src, k, hashes);
                                break :token .raw_str_lit;
                            } else if (hashes == 1 and k < n and isIdentStartByte(src[k])) {
                                i = scanIdentTail(fast, src, k);
                                break :token .raw_ident;
                            }
                        }
                    } else if (c == 'b') {
                        if (i + 1 < n) {
                            const next = src[i + 1];
                            if (next == '"') {
                                i = scanQuotedString(fast, src, i + 2);
                                break :token .byte_str_lit;
                            } else if (next == '\'') {
                                i = scanCharLit(src, i + 2);
                                break :token .byte_lit;
                            } else if (next == 'r') {
                                var hashes: usize = 0;
                                var k = i + 2;
                                while (k < n and src[k] == '#') : (k += 1) hashes += 1;
                                if (k < n and src[k] == '"') {
                                    i = scanRawString(fast, src, k, hashes);
                                    break :token .raw_byte_str_lit;
                                }
                            }
                        }
                    } else if (c == 'c') {
                        if (i + 1 < n) {
                            const next = src[i + 1];
                            if (next == '"') {
                                i = scanQuotedString(fast, src, i + 2);
                                break :token .c_str_lit;
                            } else if (next == 'r') {
                                var hashes: usize = 0;
                                var k = i + 2;
                                while (k < n and src[k] == '#') : (k += 1) hashes += 1;
                                if (k < n and src[k] == '"') {
                                    i = scanRawString(fast, src, k, hashes);
                                    break :token .raw_c_str_lit;
                                }
                            }
                        }
                    }

                    i = scanIdentTail(fast, src, i + 1);
                    const word = src[start..i];
                    const tag = classifyKeyword(word);
                    break :token tag;
                },

                // Numeric literals (decimal, 0x, 0o, 0b, float, exponent, suffixes).
                '0'...'9' => {
                    const res = scanNumber(fast, src, i);
                    i = res.end;
                    break :token res.tag;
                },

                // Quoted string literal `"..."`.
                '"' => {
                    i = scanQuotedString(fast, src, i + 1);
                    break :token .str_lit;
                },

                // Char literal `'a'`, `'\n'`, `'\u{...}'` vs Lifetime `'a`, `'static`, `'_`.
                '\'' => {
                    const res = scanTick(fast, src, i);
                    i = res.end;
                    break :token res.tag;
                },

                // Punctuation & operators.
                '(' => {
                    i += 1;
                    break :token .l_paren;
                },
                ')' => {
                    i += 1;
                    break :token .r_paren;
                },
                '[' => {
                    i += 1;
                    break :token .l_bracket;
                },
                ']' => {
                    i += 1;
                    break :token .r_bracket;
                },
                '{' => {
                    i += 1;
                    break :token .l_brace;
                },
                '}' => {
                    i += 1;
                    break :token .r_brace;
                },
                ',' => {
                    i += 1;
                    break :token .comma;
                },
                ';' => {
                    i += 1;
                    break :token .semi;
                },
                '#' => {
                    i += 1;
                    break :token .pound;
                },
                '$' => {
                    i += 1;
                    break :token .dollar;
                },
                '?' => {
                    i += 1;
                    break :token .question;
                },
                '@' => {
                    i += 1;
                    break :token .at;
                },
                '~' => {
                    i += 1;
                    break :token .tilde;
                },
                ':' => {
                    if (i + 1 < n and src[i + 1] == ':') {
                        i += 2;
                        break :token .colon_colon;
                    } else {
                        i += 1;
                        break :token .colon;
                    }
                },
                '.' => {
                    if (i + 1 < n and src[i + 1] == '.') {
                        if (i + 2 < n and src[i + 2] == '=') {
                            i += 3;
                            break :token .dot_dot_eq;
                        } else if (i + 2 < n and src[i + 2] == '.') {
                            i += 3;
                            break :token .dot_dot_dot;
                        } else {
                            i += 2;
                            break :token .dot_dot;
                        }
                    } else {
                        i += 1;
                        break :token .dot;
                    }
                },
                '=' => {
                    if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .eq_eq;
                    } else if (i + 1 < n and src[i + 1] == '>') {
                        i += 2;
                        break :token .fat_arrow;
                    } else {
                        i += 1;
                        break :token .eq;
                    }
                },
                '!' => {
                    if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .bang_eq;
                    } else {
                        i += 1;
                        break :token .bang;
                    }
                },
                '<' => {
                    if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .lt_eq;
                    } else if (i + 1 < n and src[i + 1] == '<') {
                        if (i + 2 < n and src[i + 2] == '=') {
                            i += 3;
                            break :token .shl_eq;
                        } else {
                            i += 2;
                            break :token .shl;
                        }
                    } else {
                        i += 1;
                        break :token .lt;
                    }
                },
                '>' => {
                    if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .gt_eq;
                    } else if (i + 1 < n and src[i + 1] == '>') {
                        if (i + 2 < n and src[i + 2] == '=') {
                            i += 3;
                            break :token .shr_eq;
                        } else {
                            i += 2;
                            break :token .shr;
                        }
                    } else {
                        i += 1;
                        break :token .gt;
                    }
                },
                '+' => {
                    if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .plus_eq;
                    } else {
                        i += 1;
                        break :token .plus;
                    }
                },
                '-' => {
                    if (i + 1 < n and src[i + 1] == '>') {
                        i += 2;
                        break :token .arrow;
                    } else if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .minus_eq;
                    } else {
                        i += 1;
                        break :token .minus;
                    }
                },
                '*' => {
                    if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .star_eq;
                    } else {
                        i += 1;
                        break :token .star;
                    }
                },
                '%' => {
                    if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .percent_eq;
                    } else {
                        i += 1;
                        break :token .percent;
                    }
                },
                '&' => {
                    if (i + 1 < n and src[i + 1] == '&') {
                        i += 2;
                        break :token .amp_amp;
                    } else if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .amp_eq;
                    } else {
                        i += 1;
                        break :token .amp;
                    }
                },
                '|' => {
                    if (i + 1 < n and src[i + 1] == '|') {
                        i += 2;
                        break :token .pipe_pipe;
                    } else if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .pipe_eq;
                    } else {
                        i += 1;
                        break :token .pipe;
                    }
                },
                '^' => {
                    if (i + 1 < n and src[i + 1] == '=') {
                        i += 2;
                        break :token .caret_eq;
                    } else {
                        i += 1;
                        break :token .caret;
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
                        i = scanIdentTail(fast, src, @min(n, i + cp_len));
                        break :token .ident;
                    } else {
                        i += 1;
                        invalid_count += 1;
                        break :token .invalid;
                    }
                },
            }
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
                if (i < n and src[i] <= ' ') i = scanRun(fast, .space, src, i + 1);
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

const Run = enum { space, comment, decimal, ident, hex, string, raw, block };
const V = @Vector(16, u8);
inline fn v(x: u8) V {
    return @splat(x);
}
const Lanes = @Vector(16, bool);
const little = @import("builtin").cpu.arch.endian() == .little;
const Mask = if (little) u64 else u16;

inline fn either(a: Lanes, b: Lanes) Lanes {
    return @select(bool, a, @as(Lanes, @splat(true)), b);
}

// On little-endian NEON, SHRN packs two adjacent lane flags into each byte.
inline fn vecMoveMask4(cond: Lanes) u64 {
    const bytes = @select(u8, cond, v(0xff), v(0));
    const words: @Vector(8, u16) = @bitCast(bytes);
    const nibbles: @Vector(8, u8) = @truncate(words >> @as(@Vector(8, u4), @splat(4)));
    return @bitCast(nibbles);
}

inline fn stops(comptime m: Run, b: V) Mask {
    const digits = either((b -% v('0')) <= v(9), b == v('_'));
    const letters = (b | v(32)) -% v('a');
    const cond = switch (m) {
        .space => b <= v(' '),
        .ident => either(digits, letters <= v(25)),
        .decimal => digits,
        .hex => either(digits, letters <= v(5)),
        .string => either(b == v('"'), b == v('\\')),
        .raw => b == v('"'),
        .comment => b == v('\n'),
        .block => either(b == v('/'), b == v('*')),
    };
    const bits: Mask = if (comptime little) vecMoveMask4(cond) else @bitCast(cond);
    return switch (m) {
        .space, .ident, .decimal, .hex => ~bits,
        .string, .raw, .comment, .block => bits,
    };
}
inline fn prefixLength(comptime run: Run, bytes: V) usize {
    return @ctz(stops(run, bytes)) >> (if (little) 2 else 0);
}

inline fn scanRun(comptime fast: bool, comptime run: Run, src: []const u8, start: usize) usize {
    var i = start;
    while (fast and src.len - i >= 16) : (i += 16) {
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
            .hex => isHexDigit(c) or c == '_',
            .string => c != '"' and c != '\\',
            .raw => c != '"',
            .block => c != '/' and c != '*',
        };
        if (!keep) break;
    }
    return i;
}

fn scanIdentTail(comptime fast: bool, src: []const u8, start: usize) usize {
    var i = start;
    while (i < src.len) {
        i = scanRun(fast, .ident, src, i);
        if (i == src.len or src[i] < 0x80 or isUnicodeWhitespace(src, i) != null) break;
        i = @min(src.len, i + utf8SeqLen(src[i]));
    }
    return i;
}

fn scanQuotedString(comptime fast: bool, src: []const u8, start: usize) usize {
    var i = start;
    const n = src.len;
    while (i < n) {
        i = scanRun(fast, .string, src, i);
        if (i == n) break;
        if (src[i] == '"') return i + 1;
        i = @min(n, i + 2);
    }
    return n;
}

/// `quote_pos` points to the opening `"` of a raw string with `hashes` `#` chars.
fn scanRawString(comptime fast: bool, src: []const u8, quote_pos: usize, hashes: usize) usize {
    var i = quote_pos + 1;
    const n = src.len;
    while (i < n) {
        const next_quote = scanRun(fast, .raw, src, i);
        if (next_quote == n) return n;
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
fn scanTick(comptime fast: bool, src: []const u8, tick_pos: usize) ScanOutcome {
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
        return .{ .tag = .lifetime, .end = scanIdentTail(fast, src, i + 2) };
    }

    // Check if a single UTF-8 scalar is immediately followed by closing `'`.
    const cp_len = utf8SeqLen(c);
    const after_cp = @min(n, i + cp_len);
    if (c != '\'' and c != '\n' and c != '\r' and after_cp < n and src[after_cp] == '\'') {
        return .{ .tag = .char_lit, .end = after_cp + 1 };
    }

    // Lifetime `'ident` or `'_`.
    if (isIdentStartByte(c)) {
        return .{ .tag = .lifetime, .end = scanIdentTail(fast, src, after_cp) };
    }

    return .{ .tag = .invalid, .end = i };
}

fn scanNumber(comptime fast: bool, src: []const u8, start: usize) ScanOutcome {
    const n = src.len;
    var i = start;
    var is_float = false;

    if (src[i] == '0' and i + 1 < n) {
        const prefix = src[i + 1];
        if (prefix == 'x' or prefix == 'X') {
            i += 2;
            i = scanRun(fast, .hex, src, i);
            i = scanLiteralSuffix(fast, src, i);
            return .{ .tag = .int_lit, .end = i };
        } else if (prefix == 'o' or prefix == 'O') {
            i += 2;
            while (i < n and ((src[i] >= '0' and src[i] <= '7') or src[i] == '_')) : (i += 1) {}
            i = scanLiteralSuffix(fast, src, i);
            return .{ .tag = .int_lit, .end = i };
        } else if (prefix == 'b' or prefix == 'B') {
            i += 2;
            while (i < n and (src[i] == '0' or src[i] == '1' or src[i] == '_')) : (i += 1) {}
            i = scanLiteralSuffix(fast, src, i);
            return .{ .tag = .int_lit, .end = i };
        }
    }

    i = scanRun(fast, .decimal, src, i);

    // Fractional part: `.` followed by neither `.` nor ident-start (keeps `0..10` and `0.abs()` as int!).
    if (i < n and src[i] == '.') {
        const next_is_dot = (i + 1 < n and src[i + 1] == '.');
        const next_is_ident = (i + 1 < n and isIdentStartByte(src[i + 1]));
        if (!next_is_dot and !next_is_ident) {
            is_float = true;
            i += 1;
            i = scanRun(fast, .decimal, src, i);
        }
    }

    // Scientific exponent: `e`/`E` followed by optional `+`/`-` and digits.
    if (i < n and (src[i] == 'e' or src[i] == 'E')) {
        var k = i + 1;
        if (k < n and (src[k] == '+' or src[k] == '-')) k += 1;
        if (k < n and ((src[k] >= '0' and src[k] <= '9') or src[k] == '_')) {
            is_float = true;
            i = k;
            i = scanRun(fast, .decimal, src, i);
        }
    }

    // Optional numeric type suffix (e.g. `u64`, `usize`, `i32`, `f64`).
    const suffix_start = i;
    i = scanLiteralSuffix(fast, src, i);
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

fn scanLiteralSuffix(comptime fast: bool, src: []const u8, start: usize) usize {
    if (start < src.len and isIdentStartAscii(src[start])) {
        return scanIdentTail(fast, src, start + 1);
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
                const expected: usize = if (scanRun(false, run, src[lane .. lane + 1], 0) == 1) 16 else lane;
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

test "all token columns and counts match scalar scans through four vectors" {
    const gpa = std.testing.allocator;
    const spaces = @as([64]u8, @splat(' '));
    const digits = @as([64]u8, @splat('9'));
    const hex = @as([64]u8, @splat('F'));
    for (0..65) |n| {
        var buf: [2048]u8 = undefined;
        const src = try std.fmt.bufPrint(&buf, "\xef\xbb\xbf#!{0s}\n#![attr]\n///{0s}\n//! doc\n/**{0s}/*nested*/ */ /*!doc*/" ++
            " {1s}abc{0s}π\u{a0}0x{2s}_1u32 0o75 0b11 0x0b, 0xff,  0x20, 0x10u8, 1{0s}.5e-2f32 4f64 " ++
            "\"{0s}\\\"\" r##\"{0s}\"#\"## b\"a\" c\"a\" br#\"b\"# cr#\"c\"# " ++
            "r#type 'x' 'static b'x' \x01" ++ "{3s}", .{ digits[0..n], spaces[0..n], hex[0..n], &@as([512]u8, @splat(';')) });
        var expected = try lexImpl(false, gpa, src);
        defer expected.deinit(gpa);
        var actual = try lex(gpa, src);
        defer actual.deinit(gpa);
        try std.testing.expectEqual(expected.invalid_count, actual.invalid_count);
        try std.testing.expectEqual(expected.doc_comment_count, actual.doc_comment_count);
        inline for (.{ .tag, .start, .len }) |field| {
            const column = expected.tokens.items(field);
            try std.testing.expectEqualSlices(@TypeOf(column[0]), column, actual.tokens.items(field));
        }
    }
}

/// The value of a byte or character literal, quotes included. Null when it is malformed.
pub fn charValue(raw: []const u8) ?u32 {
    const s = if (raw.len != 0 and raw[0] == 'b') raw[1..] else raw;
    if (s.len < 3 or s[0] != '\'' or s[s.len - 1] != '\'') return null;
    const body = s[1 .. s.len - 1];
    if (body[0] != '\\') return if (std.unicode.utf8ValidateSlice(body) and (std.unicode.utf8ByteSequenceLength(body[0]) catch return null) == body.len) std.unicode.utf8Decode(body) catch null else null;
    if (body.len == 2) return switch (body[1]) {
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        '0' => 0,
        '\\', '\'', '"' => |c| c,
        else => null,
    };
    if (body.len == 4 and body[1] == 'x') return std.fmt.parseInt(u8, body[2..], 16) catch null;
    if (body.len < 5 or !std.mem.startsWith(u8, body, "\\u{") or body[body.len - 1] != '}') return null;
    const cp = std.fmt.parseInt(u21, body[3 .. body.len - 1], 16) catch return null;
    return if (std.unicode.utf8ValidCodepoint(cp)) cp else null;
}

test "charValue decodes every escape and refuses malformed literals" {
    const cases = [_]struct { []const u8, ?u32 }{
        .{ "'a'", 'a' },       .{ "b'('", '(' },             .{ "'\\''", '\'' }, .{ "b'\\\\'", '\\' },
        .{ "b'\\xff'", 0xff }, .{ "'\\u{1F600}'", 0x1f600 },
        .{ "'é'", 0xe9 },
        .{ "'\\0'", 0 },       .{ "'\\u{D800}'", null },     .{ "'ab'", null },  .{ "'\\q'", null },
        .{ "''", null },
    };
    for (cases) |c| try std.testing.expectEqual(c[1], charValue(c[0]));
}

pub fn unescapeStringLit(gpa: Allocator, raw: []const u8, ttag: TokenTag) ![]u8 {
    const c_string = ttag == .c_str_lit or ttag == .raw_c_str_lit;
    const first_q = std.mem.indexOfScalar(u8, raw, '"') orelse return error.InvalidLiteral;
    const last_q = std.mem.lastIndexOfScalar(u8, raw, '"') orelse return error.InvalidLiteral;
    if (last_q <= first_q) return error.InvalidLiteral;
    const inner = raw[first_q + 1 .. last_q];
    if (ttag == .raw_str_lit or ttag == .raw_byte_str_lit) return gpa.dupe(u8, inner);
    if (ttag == .raw_c_str_lit and (first_q < 2 or raw.len - last_q - 1 != first_q - 2)) return error.InvalidLiteral;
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
                    while (i + 1 < inner.len and std.mem.findScalar(u8, " \t\r\n", inner[i + 1]) != null) i += 1;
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
                    const end = std.mem.indexOfScalarPos(u8, inner, i + 2, '}') orelse return error.InvalidLiteral;
                    const cp = std.fmt.parseInt(u21, inner[i + 2 .. end], 16) catch return error.InvalidLiteral;
                    var bytes: [4]u8 = undefined;
                    const len = std.unicode.utf8Encode(cp, &bytes) catch return error.InvalidLiteral;
                    try buf.appendSlice(gpa, bytes[0..len]);
                    i = end;
                },
                'x' => {
                    if (i + 2 >= inner.len) return error.InvalidLiteral;
                    const byte = std.fmt.parseInt(u8, inner[i + 1 .. i + 3], 16) catch return error.InvalidLiteral;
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
        if (std.mem.indexOfScalar(u8, buf.items, 0) != null) return error.InvalidLiteral;
        try buf.append(gpa, 0);
    }
    return buf.toOwnedSlice(gpa);
}

test "C strings preserve raw bytes, decode escapes and forbid embedded NUL" {
    const gpa = std.testing.allocator;
    const src =
        \\c"a\xFF" cr"\0" cr#"a"b"# c"\0" c"\x00" c"\u{0}"
    ;
    var result = try lex(gpa, src);
    defer result.deinit(gpa);
    const tags = result.tokens.items(.tag);
    try std.testing.expectEqualSlices(TokenTag, &.{ .c_str_lit, .raw_c_str_lit, .raw_c_str_lit, .c_str_lit, .c_str_lit, .c_str_lit, .eof }, tags);
    for ([_][]const u8{ "a\xff\x00", "\\0\x00", "a\"b\x00" }, 0..) |expected, i| {
        const bytes = try unescapeStringLit(gpa, result.slice(src, @intCast(i)), tags[i]);
        defer gpa.free(bytes);
        try std.testing.expectEqualStrings(expected, bytes);
    }
    for (3..6) |i| try std.testing.expectError(error.InvalidLiteral, unescapeStringLit(gpa, result.slice(src, @intCast(i)), tags[i]));
}
