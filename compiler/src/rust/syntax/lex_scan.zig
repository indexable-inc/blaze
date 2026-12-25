//! One classifier for both streams. Parser recovery historically allows
//! non-XID bytes. The index validates boundaries. A suffix belongs to its
//! literal in both: a macro sees one token, and whoever reads the value refuses it.
const std = @import("std");
const Tag = @import("lexer.zig").TokenTag;
const runs = @import("lex_runs.zig");
const at = runs.at;
const scan = runs.scan;
const rune = runs.rune;
const ascii = std.ascii;
const mem = std.mem;

pub inline fn keyword(s: []const u8) Tag {
    return switch (s.len) {
        2 => switch (s[0]) {
            'a' => if (mem.eql(u8, s[1..], "s")) .kw_as else .ident,
            'f' => if (mem.eql(u8, s[1..], "n")) .kw_fn else .ident,
            'i' => if (mem.eql(u8, s[1..], "f")) .kw_if else if (mem.eql(u8, s[1..], "n")) .kw_in else .ident,
            else => .ident,
        },
        5 => switch (s[0]) {
            'a' => if (mem.eql(u8, s[1..], "sync"))
                .kw_async
            else if (mem.eql(u8, s[1..], "wait"))
                .kw_await
            else
                .ident,
            'b' => if (mem.eql(u8, s[1..], "reak")) .kw_break else .ident,
            'c' => if (mem.eql(u8, s[1..], "onst"))
                .kw_const
            else if (mem.eql(u8, s[1..], "rate"))
                .kw_crate
            else
                .ident,
            'f' => if (mem.eql(u8, s[1..], "alse")) .kw_false else .ident,
            'm' => if (mem.eql(u8, s[1..], "atch")) .kw_match else .ident,
            's' => if (mem.eql(u8, s[1..], "uper")) .kw_super else .ident,
            't' => if (mem.eql(u8, s[1..], "rait")) .kw_trait else .ident,
            'w' => if (mem.eql(u8, s[1..], "here"))
                .kw_where
            else if (mem.eql(u8, s[1..], "hile"))
                .kw_while
            else
                .ident,
            'u' => if (mem.eql(u8, s[1..], "nion")) .kw_union else .ident,
            else => .ident,
        },
        8 => switch (s[0]) {
            'c' => if (mem.eql(u8, s[1..], "ontinue")) .kw_continue else .ident,
            else => .ident,
        },
        3 => switch (s[0]) {
            'd' => if (mem.eql(u8, s[1..], "yn")) .kw_dyn else .ident,
            'f' => if (mem.eql(u8, s[1..], "or")) .kw_for else .ident,
            'l' => if (mem.eql(u8, s[1..], "et")) .kw_let else .ident,
            'm' => if (mem.eql(u8, s[1..], "od")) .kw_mod else if (mem.eql(u8, s[1..], "ut")) .kw_mut else .ident,
            'p' => if (mem.eql(u8, s[1..], "ub")) .kw_pub else .ident,
            'r' => if (mem.eql(u8, s[1..], "ef")) .kw_ref else if (mem.eql(u8, s[1..], "aw")) .kw_raw else .ident,
            'u' => if (mem.eql(u8, s[1..], "se")) .kw_use else .ident,
            't' => if (mem.eql(u8, s[1..], "ry")) .kw_try else .ident,
            'g' => if (mem.eql(u8, s[1..], "en")) .kw_gen else .ident,
            else => .ident,
        },
        4 => switch (s[0]) {
            'e' => if (mem.eql(u8, s[1..], "lse")) .kw_else else if (mem.eql(u8, s[1..], "num")) .kw_enum else .ident,
            'i' => if (mem.eql(u8, s[1..], "mpl")) .kw_impl else .ident,
            'l' => if (mem.eql(u8, s[1..], "oop")) .kw_loop else .ident,
            'm' => if (mem.eql(u8, s[1..], "ove")) .kw_move else .ident,
            's' => if (mem.eql(u8, s[1..], "elf")) .kw_self else .ident,
            'S' => if (mem.eql(u8, s[1..], "elf")) .kw_Self else .ident,
            't' => if (mem.eql(u8, s[1..], "rue")) .kw_true else if (mem.eql(u8, s[1..], "ype")) .kw_type else .ident,
            'a' => if (mem.eql(u8, s[1..], "uto")) .kw_auto else .ident,
            else => .ident,
        },
        6 => switch (s[0]) {
            'e' => if (mem.eql(u8, s[1..], "xtern")) .kw_extern else .ident,
            'r' => if (mem.eql(u8, s[1..], "eturn")) .kw_return else .ident,
            's' => if (mem.eql(u8, s[1..], "tatic"))
                .kw_static
            else if (mem.eql(u8, s[1..], "truct"))
                .kw_struct
            else
                .ident,
            'u' => if (mem.eql(u8, s[1..], "nsafe")) .kw_unsafe else .ident,
            else => .ident,
        },
        11 => switch (s[0]) {
            'm' => if (mem.eql(u8, s[1..], "acro_rules")) .kw_macro_rules else .ident,
            else => .ident,
        },
        7 => switch (s[0]) {
            'd' => if (mem.eql(u8, s[1..], "efault")) .kw_default else .ident,
            else => .ident,
        },
        else => .ident,
    };
}

pub const Token = struct { tag: Tag, end: usize };

inline fn tok(tag: Tag, end: usize) Token {
    return .{ .tag = tag, .end = end };
}

fn punctuation(s: []const u8) Token {
    return switch (s[0]) {
        '(' => tok(.l_paren, 1),
        ')' => tok(.r_paren, 1),
        '[' => tok(.l_bracket, 1),
        ']' => tok(.r_bracket, 1),
        '{' => tok(.l_brace, 1),
        '}' => tok(.r_brace, 1),
        ',' => tok(.comma, 1),
        ';' => tok(.semi, 1),
        ':' => if (mem.startsWith(u8, s, "::")) tok(.colon_colon, 2) else tok(.colon, 1),
        '.' => if (mem.startsWith(u8, s, "..."))
            tok(.dot_dot_dot, 3)
        else if (mem.startsWith(u8, s, "..="))
            tok(.dot_dot_eq, 3)
        else if (mem.startsWith(u8, s, ".."))
            tok(.dot_dot, 2)
        else
            tok(.dot, 1),
        '-' => if (mem.startsWith(u8, s, "-="))
            tok(.minus_eq, 2)
        else if (mem.startsWith(u8, s, "->"))
            tok(.arrow, 2)
        else
            tok(.minus, 1),
        '=' => if (mem.startsWith(u8, s, "=="))
            tok(.eq_eq, 2)
        else if (mem.startsWith(u8, s, "=>"))
            tok(.fat_arrow, 2)
        else
            tok(.eq, 1),
        '#' => tok(.pound, 1),
        '$' => tok(.dollar, 1),
        '?' => tok(.question, 1),
        '@' => tok(.at, 1),
        '~' => tok(.tilde, 1),
        '!' => if (mem.startsWith(u8, s, "!=")) tok(.bang_eq, 2) else tok(.bang, 1),
        '<' => if (mem.startsWith(u8, s, "<<="))
            tok(.shl_eq, 3)
        else if (mem.startsWith(u8, s, "<<"))
            tok(.shl, 2)
        else if (mem.startsWith(u8, s, "<="))
            tok(.lt_eq, 2)
        else if (mem.startsWith(u8, s, "<-"))
            tok(.l_arrow, 2)
        else
            tok(.lt, 1),
        '>' => if (mem.startsWith(u8, s, ">>="))
            tok(.shr_eq, 3)
        else if (mem.startsWith(u8, s, ">>"))
            tok(.shr, 2)
        else if (mem.startsWith(u8, s, ">="))
            tok(.gt_eq, 2)
        else
            tok(.gt, 1),
        '+' => if (mem.startsWith(u8, s, "+=")) tok(.plus_eq, 2) else tok(.plus, 1),
        '*' => if (mem.startsWith(u8, s, "*=")) tok(.star_eq, 2) else tok(.star, 1),
        '/' => if (mem.startsWith(u8, s, "/=")) tok(.slash_eq, 2) else tok(.slash, 1),
        '%' => if (mem.startsWith(u8, s, "%=")) tok(.percent_eq, 2) else tok(.percent, 1),
        '&' => if (mem.startsWith(u8, s, "&="))
            tok(.amp_eq, 2)
        else if (mem.startsWith(u8, s, "&&"))
            tok(.amp_amp, 2)
        else
            tok(.amp, 1),
        '|' => if (mem.startsWith(u8, s, "|="))
            tok(.pipe_eq, 2)
        else if (mem.startsWith(u8, s, "||"))
            tok(.pipe_pipe, 2)
        else
            tok(.pipe, 1),
        '^' => if (mem.startsWith(u8, s, "^=")) tok(.caret_eq, 2) else tok(.caret, 1),
        else => tok(.invalid, 1),
    };
}

inline fn utf8SeqLen(lead: u8) usize {
    if (lead < 0x80) return 1;
    if ((lead & 0xE0) == 0xC0) return 2;
    if ((lead & 0xF0) == 0xE0) return 3;
    if ((lead & 0xF8) == 0xF0) return 4;
    return 1;
}

pub fn isUnicodeWhitespace(src: []const u8, idx: usize) ?usize {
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

pub inline fn blockEnd(comptime f: bool, s: []const u8, start: usize) ?usize {
    var i = start;
    var depth: usize = 1;
    while (depth != 0) {
        i = scan(f, .block, s, i);
        if (i == s.len) return null;
        const a = s[i];
        i += 1;
        if (a == '/' and at(s, i) == '*') {
            depth += 1;
            i += 1;
        } else if (a == '*' and at(s, i) == '/') {
            depth -= 1;
            i += 1;
        }
    }
    return i;
}

pub fn Scanner(comptime policy: enum { parser, index }) type {
    const parser = policy == .parser;
    return struct {
        inline fn first(s: []const u8, i: usize) bool {
            const c = at(s, i);
            return if (c < 128) ascii.isAlphabetic(c) or c == '_' else parser or rune(s[i..]).kind == .start;
        }

        inline fn idEnd(comptime f: bool, s: []const u8, start: usize) usize {
            var i = start;
            while (true) {
                i = scan(f, .id, s, i);
                if (at(s, i) < 128) return i;
                if (parser) {
                    if (isUnicodeWhitespace(s, i) != null) return i;
                    i = @min(s.len, i + utf8SeqLen(s[i]));
                    continue;
                }
                const r = rune(s[i..]);
                switch (r.kind) {
                    .other, .space => return i,
                    .continuation, .start => i += r.len,
                }
            }
        }

        fn suffix(comptime f: bool, s: []const u8, i: usize) usize {
            if (parser and at(s, i) >= 128) return i;
            return if (first(s, i)) idEnd(f, s, i) else i;
        }

        inline fn number(comptime f: bool, s: []const u8) Token {
            var i: usize = 1;
            if (s[0] == '0') {
                const base = if (parser) ascii.toLower(at(s, 1)) else at(s, 1);
                switch (base) {
                    'x', 'o', 'b' => {
                        i = 2;
                        if (base == 'x') {
                            i = scan(f, .hex, s, i);
                        } else if (parser) {
                            const max_digit: u8 = if (base == 'o') '7' else '1';
                            while (i < s.len and (s[i] == '_' or (s[i] >= '0' and s[i] <= max_digit))) i += 1;
                        } else i = scan(f, .decimal, s, i);
                        if (!parser and mem.trimStart(u8, s[2..i], "_").len == 0) return tok(.invalid, i);
                        return tok(.int_lit, suffix(f, s, i));
                    },
                    else => {},
                }
            }
            i = scan(f, .decimal, s, i);
            var tag: Tag = .int_lit;
            if (at(s, i) == '.' and at(s, i + 1) != '.' and !first(s, i + 1)) {
                tag = .float_lit;
                i += 1;
                if (!parser and !ascii.isDigit(at(s, i))) return tok(tag, i);
                i = scan(f, .decimal, s, i);
            }
            if (at(s, i) == 'e' or at(s, i) == 'E') {
                var exp = i + 1;
                if (at(s, exp) == '+' or at(s, exp) == '-') exp += 1;
                const end = scan(f, .decimal, s, exp);
                if (!parser or end != exp) {
                    tag = if (!parser and mem.trimStart(u8, s[exp..end], "_").len == 0) .invalid else .float_lit;
                    i = end;
                }
            }
            const end = suffix(f, s, i);
            if (parser and tag == .int_lit and end > i) {
                const suf = s[i..end];
                if (mem.eql(u8, suf, "f32") or
                    mem.eql(u8, suf, "f64") or
                    mem.eql(u8, suf, "f16") or
                    mem.eql(u8, suf, "f128"))
                {
                    tag = .float_lit;
                }
            }
            return tok(tag, end);
        }

        const StringKind = enum { text, byte, c };

        // A raw literal can have zero hashes. Escaped literals carry no hash count.
        inline fn quoted(
            comptime f: bool,
            s: []const u8,
            kind: StringKind,
            comptime raw: bool,
            hashes: if (raw) usize else void,
        ) Token {
            const tag: Tag = switch (kind) {
                .text => if (raw) .raw_str_lit else .str_lit,
                .byte => if (raw) .raw_byte_str_lit else .byte_str_lit,
                .c => if (raw) .raw_c_str_lit else .c_str_lit,
            };
            const prefix: usize = @intFromBool(kind != .text);
            var i = prefix + 1 + (if (raw) hashes + 1 else 0);
            while (i < s.len) {
                i = scan(f, if (raw) .raw else .string, s, i);
                if (i == s.len) break;
                const c = s[i];
                i += 1;
                if (!raw and c == '\\') {
                    if (i < s.len) i += 1;
                    continue;
                }
                if (raw) {
                    var n: usize = 0;
                    while (n < hashes and at(s, i) == '#') : (n += 1) i += 1;
                    if (n != hashes) continue;
                }
                return tok(if (!parser and raw and hashes > 255) .invalid else tag, suffix(f, s, i));
            }
            return tok(if (parser) tag else .invalid, s.len);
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

        /// Disambiguates char literals (`'a'`, `'\''`, `'\u{1F600}'`, `'🦀'`) from lifetimes (`'a`, `'static`, `'_`).
        fn scanTick(comptime fast: bool, src: []const u8) Token {
            const n = src.len;
            const i: usize = 1;
            if (i >= n) return .{ .tag = .invalid, .end = n };

            const c = src[i];
            // Escaped char literal: `'\n'`, `'\''`, `'\x7f'`, `'\u{...}'`.
            if (c == '\\') {
                return .{ .tag = .char_lit, .end = scanCharLit(src, i) };
            }

            // Raw lifetime `'r#ident` (Rust 2021+).
            if (c == 'r' and i + 2 < n and src[i + 1] == '#' and first(src, i + 2)) {
                return .{ .tag = .lifetime, .end = idEnd(fast, src, i + 2) };
            }

            // Check if a single UTF-8 scalar is immediately followed by closing `'`.
            const cp_len = utf8SeqLen(c);
            const after_cp = @min(n, i + cp_len);
            if (c != '\'' and c != '\n' and c != '\r' and after_cp < n and src[after_cp] == '\'') {
                return .{ .tag = .char_lit, .end = after_cp + 1 };
            }

            // Lifetime `'ident` or `'_`.
            if (first(src, i)) {
                return .{ .tag = .lifetime, .end = idEnd(fast, src, after_cp) };
            }

            return .{ .tag = .invalid, .end = i };
        }

        fn single(comptime f: bool, s: []const u8, comptime byte: bool) Token {
            if (parser) {
                const t = if (byte) tok(.byte_lit, scanCharLit(s, 2)) else scanTick(f, s);
                return if (t.tag != .lifetime and t.end > 1 and s[t.end - 1] == '\'')
                    tok(t.tag, suffix(f, s, t.end))
                else
                    t;
            }
            var i: usize = if (byte) 2 else 1;
            if (!byte and (first(s, i) or ascii.isDigit(at(s, i)))) {
                if (at(s, 1) == 'r' and at(s, 2) == '#' and first(s, 3)) return tok(.lifetime, idEnd(f, s, 3));
                i = idEnd(f, s, i);
                if (at(s, i) != '\'') return tok(if (ascii.isDigit(s[1])) .invalid else .lifetime, i);
                return tok(.char_lit, suffix(f, s, i + 1));
            }
            const begin = i;
            while (i < s.len) {
                const c = s[i];
                if (c == '\'') {
                    return tok(if (i == begin) .invalid else if (byte) .byte_lit else .char_lit, suffix(f, s, i + 1));
                }
                if (c == '\n' or (c == '/' and at(s, i + 1) != '\'')) break;
                i += 1;
                if (c == '\\' and i < s.len) i += 1;
            }
            return tok(.invalid, i);
        }

        fn word(comptime f: bool, s: []const u8) Token {
            const c = s[0];
            const kind: StringKind = switch (c) {
                'b' => .byte,
                'c' => .c,
                else => .text,
            };
            const prefix: usize = @intFromBool(kind != .text);
            if (prefix == 1) {
                if (at(s, 1) == '"') return quoted(f, s, kind, false, {});
                if (c == 'b' and at(s, 1) == '\'') return single(f, s, true);
            }
            if (at(s, prefix) == 'r') {
                var q = prefix + 1;
                while (at(s, q) == '#') q += 1;
                if (at(s, q) == '"') return quoted(f, s, kind, true, q - prefix - 1);
                if (prefix == 0 and q == 2 and first(s, q)) return tok(.raw_ident, idEnd(f, s, q));
            }
            const end = idEnd(f, s, 1);
            return tok(keyword(s[0..end]), end);
        }

        pub inline fn nextToken(comptime f: bool, s: []const u8) Token {
            return switch (s[0]) {
                'a'...'z', 'A'...'Z', '_' => word(f, s),
                '0'...'9' => number(f, s),
                '"' => quoted(f, s, .text, false, {}),
                '\'' => single(f, s, false),
                128...255 => blk: {
                    if (parser) break :blk tok(.ident, idEnd(f, s, @min(s.len, utf8SeqLen(s[0]))));
                    const r = rune(s);
                    break :blk if (r.kind == .start) tok(.ident, idEnd(f, s, r.len)) else tok(.invalid, r.len);
                },
                else => punctuation(s),
            };
        }
    };
}
