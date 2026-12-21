//! Rust token boundaries in original UTF-8 byte offsets.
const std = @import("std");
const m5_alien = @import("../accel/m5_alien.zig");
const pmull_lexer = @import("../accel/pmull_lexer.zig");
const A = std.mem.Allocator;
pub const Tag = enum(u8) {
    eof = 0,
    invalid,
    ident,
    raw_ident,
    lifetime,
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
    kw_union,
    kw_default,
    kw_auto,
    kw_raw,
    kw_try,
    kw_gen,
    l_paren,
    r_paren,
    l_bracket,
    r_bracket,
    l_brace,
    r_brace,
    comma,
    semi,
    colon,
    colon_colon,
    dot,
    dot_dot,
    dot_dot_eq,
    dot_dot_dot,
    arrow,
    fat_arrow,
    pound,
    dollar,
    question,
    at,
    tilde,
    eq,
    eq_eq,
    bang,
    bang_eq,
    lt,
    lt_eq,
    shl,
    shl_eq,
    gt,
    gt_eq,
    shr,
    shr_eq,
    plus,
    plus_eq,
    minus,
    minus_eq,
    star,
    star_eq,
    slash,
    slash_eq,
    percent,
    percent_eq,
    amp,
    amp_amp,
    amp_eq,
    pipe,
    pipe_pipe,
    pipe_eq,
    caret,
    caret_eq,
};
pub const bytes_per_token: usize = @sizeOf(u8) + @sizeOf(u32);
comptime {
    std.debug.assert(bytes_per_token == 5);
}
pub const TokenStream = struct {
    tags: []u8,
    starts: []u32,
    len: usize,
    invalid_count: u32 = 0,
    owned: bool = true,
    cap: usize = 0,
    pub inline fn tagAt(self: *const TokenStream, i: usize) Tag {
        return @fromBackingInt(@intCast(self.tags[i]));
    }
    pub inline fn startAt(self: *const TokenStream, i: usize) u32 {
        return self.starts[i];
    }

    pub fn deinit(self: *TokenStream, allocator: A) void {
        if (self.owned) {
            allocator.free(self.tags.ptr[0..self.cap]);
            allocator.free(self.starts.ptr[0..self.cap]);
        }
        self.* = undefined;
    }
};

pub fn lex(allocator: A, src: []const u8) A.Error!TokenStream {
    return allocate(true, allocator, src);
}

pub fn lexScalar(allocator: A, src: []const u8) A.Error!TokenStream {
    return allocate(false, allocator, src);
}

fn allocate(comptime simd: bool, a: A, s: []const u8) A.Error!TokenStream {
    if (s.len > std.math.maxInt(u32) or s.len == std.math.maxInt(usize)) return error.OutOfMemory;
    const tags = try a.alloc(u8, s.len + 1);
    errdefer a.free(tags);
    const starts = try a.alloc(u32, s.len + 1);
    var out = run(simd, s, tags, starts, null);
    out.owned = true;
    out.cap = tags.len;
    return out;
}
/// Buffers and source must be disjoint. Source length must fit u32.
pub fn lexIntoBuffers(src: []const u8, tags_buf: []u8, starts_buf: []u32) TokenStream {
    return run(true, src, tags_buf, starts_buf, null);
}

inline fn keyword(s: []const u8) Tag {
    return switch (s.len) {
        2 => switch (s[0]) {
            'a' => if (std.mem.eql(u8, s[1..], "s")) .kw_as else .ident,
            'f' => if (std.mem.eql(u8, s[1..], "n")) .kw_fn else .ident,
            'i' => if (std.mem.eql(u8, s[1..], "f")) .kw_if else if (std.mem.eql(u8, s[1..], "n")) .kw_in else .ident,
            else => .ident,
        },
        5 => switch (s[0]) {
            'a' => if (std.mem.eql(u8, s[1..], "sync")) .kw_async else if (std.mem.eql(u8, s[1..], "wait")) .kw_await else .ident,
            'b' => if (std.mem.eql(u8, s[1..], "reak")) .kw_break else .ident,
            'c' => if (std.mem.eql(u8, s[1..], "onst")) .kw_const else if (std.mem.eql(u8, s[1..], "rate")) .kw_crate else .ident,
            'f' => if (std.mem.eql(u8, s[1..], "alse")) .kw_false else .ident,
            'm' => if (std.mem.eql(u8, s[1..], "atch")) .kw_match else .ident,
            's' => if (std.mem.eql(u8, s[1..], "uper")) .kw_super else .ident,
            't' => if (std.mem.eql(u8, s[1..], "rait")) .kw_trait else .ident,
            'w' => if (std.mem.eql(u8, s[1..], "here")) .kw_where else if (std.mem.eql(u8, s[1..], "hile")) .kw_while else .ident,
            'u' => if (std.mem.eql(u8, s[1..], "nion")) .kw_union else .ident,
            else => .ident,
        },
        8 => switch (s[0]) {
            'c' => if (std.mem.eql(u8, s[1..], "ontinue")) .kw_continue else .ident,
            else => .ident,
        },
        3 => switch (s[0]) {
            'd' => if (std.mem.eql(u8, s[1..], "yn")) .kw_dyn else .ident,
            'f' => if (std.mem.eql(u8, s[1..], "or")) .kw_for else .ident,
            'l' => if (std.mem.eql(u8, s[1..], "et")) .kw_let else .ident,
            'm' => if (std.mem.eql(u8, s[1..], "od")) .kw_mod else if (std.mem.eql(u8, s[1..], "ut")) .kw_mut else .ident,
            'p' => if (std.mem.eql(u8, s[1..], "ub")) .kw_pub else .ident,
            'r' => if (std.mem.eql(u8, s[1..], "ef")) .kw_ref else if (std.mem.eql(u8, s[1..], "aw")) .kw_raw else .ident,
            'u' => if (std.mem.eql(u8, s[1..], "se")) .kw_use else .ident,
            't' => if (std.mem.eql(u8, s[1..], "ry")) .kw_try else .ident,
            'g' => if (std.mem.eql(u8, s[1..], "en")) .kw_gen else .ident,
            else => .ident,
        },
        4 => switch (s[0]) {
            'e' => if (std.mem.eql(u8, s[1..], "lse")) .kw_else else if (std.mem.eql(u8, s[1..], "num")) .kw_enum else .ident,
            'i' => if (std.mem.eql(u8, s[1..], "mpl")) .kw_impl else .ident,
            'l' => if (std.mem.eql(u8, s[1..], "oop")) .kw_loop else .ident,
            'm' => if (std.mem.eql(u8, s[1..], "ove")) .kw_move else .ident,
            's' => if (std.mem.eql(u8, s[1..], "elf")) .kw_self else .ident,
            'S' => if (std.mem.eql(u8, s[1..], "elf")) .kw_Self else .ident,
            't' => if (std.mem.eql(u8, s[1..], "rue")) .kw_true else if (std.mem.eql(u8, s[1..], "ype")) .kw_type else .ident,
            'a' => if (std.mem.eql(u8, s[1..], "uto")) .kw_auto else .ident,
            else => .ident,
        },
        6 => switch (s[0]) {
            'e' => if (std.mem.eql(u8, s[1..], "xtern")) .kw_extern else .ident,
            'r' => if (std.mem.eql(u8, s[1..], "eturn")) .kw_return else .ident,
            's' => if (std.mem.eql(u8, s[1..], "tatic")) .kw_static else if (std.mem.eql(u8, s[1..], "truct")) .kw_struct else .ident,
            'u' => if (std.mem.eql(u8, s[1..], "nsafe")) .kw_unsafe else .ident,
            else => .ident,
        },
        11 => switch (s[0]) {
            'm' => if (std.mem.eql(u8, s[1..], "acro_rules")) .kw_macro_rules else .ident,
            else => .ident,
        },
        7 => switch (s[0]) {
            'd' => if (std.mem.eql(u8, s[1..], "efault")) .kw_default else .ident,
            else => .ident,
        },
        else => .ident,
    };
}

const Token = struct { tag: Tag, end: usize };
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
        ':' => if (std.mem.startsWith(u8, s, "::")) tok(.colon_colon, 2) else tok(.colon, 1),
        '.' => if (std.mem.startsWith(u8, s, "...")) tok(.dot_dot_dot, 3) else if (std.mem.startsWith(u8, s, "..=")) tok(.dot_dot_eq, 3) else if (std.mem.startsWith(u8, s, "..")) tok(.dot_dot, 2) else tok(.dot, 1),
        '-' => if (std.mem.startsWith(u8, s, "-=")) tok(.minus_eq, 2) else if (std.mem.startsWith(u8, s, "->")) tok(.arrow, 2) else tok(.minus, 1),
        '=' => if (std.mem.startsWith(u8, s, "==")) tok(.eq_eq, 2) else if (std.mem.startsWith(u8, s, "=>")) tok(.fat_arrow, 2) else tok(.eq, 1),
        '#' => tok(.pound, 1),
        '$' => tok(.dollar, 1),
        '?' => tok(.question, 1),
        '@' => tok(.at, 1),
        '~' => tok(.tilde, 1),
        '!' => if (std.mem.startsWith(u8, s, "!=")) tok(.bang_eq, 2) else tok(.bang, 1),
        '<' => if (std.mem.startsWith(u8, s, "<<=")) tok(.shl_eq, 3) else if (std.mem.startsWith(u8, s, "<<")) tok(.shl, 2) else if (std.mem.startsWith(u8, s, "<=")) tok(.lt_eq, 2) else tok(.lt, 1),
        '>' => if (std.mem.startsWith(u8, s, ">>=")) tok(.shr_eq, 3) else if (std.mem.startsWith(u8, s, ">>")) tok(.shr, 2) else if (std.mem.startsWith(u8, s, ">=")) tok(.gt_eq, 2) else tok(.gt, 1),
        '+' => if (std.mem.startsWith(u8, s, "+=")) tok(.plus_eq, 2) else tok(.plus, 1),
        '*' => if (std.mem.startsWith(u8, s, "*=")) tok(.star_eq, 2) else tok(.star, 1),
        '/' => if (std.mem.startsWith(u8, s, "/=")) tok(.slash_eq, 2) else tok(.slash, 1),
        '%' => if (std.mem.startsWith(u8, s, "%=")) tok(.percent_eq, 2) else tok(.percent, 1),
        '&' => if (std.mem.startsWith(u8, s, "&=")) tok(.amp_eq, 2) else if (std.mem.startsWith(u8, s, "&&")) tok(.amp_amp, 2) else tok(.amp, 1),
        '|' => if (std.mem.startsWith(u8, s, "|=")) tok(.pipe_eq, 2) else if (std.mem.startsWith(u8, s, "||")) tok(.pipe_pipe, 2) else tok(.pipe, 1),
        '^' => if (std.mem.startsWith(u8, s, "^=")) tok(.caret_eq, 2) else tok(.caret, 1),
        else => tok(.invalid, 1),
    };
}

const Mode = enum { space, id, decimal, hex, string, raw, line, block };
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

inline fn stops(comptime m: Mode, b: V) Mask {
    const digits = either((b -% v('0')) <= v(9), b == v('_'));
    const letters = (b | v(32)) -% v('a');
    const cond = switch (m) {
        .space => either(b == v(' '), (b -% v(9)) <= v(4)),
        .id => either(digits, letters <= v(25)),
        .decimal => digits,
        .hex => either(digits, letters <= v(5)),
        .string => either(b == v('"'), b == v('\\')),
        .raw => b == v('"'),
        .line => b == v('\n'),
        .block => either(b == v('/'), b == v('*')),
    };
    const bits: Mask = if (comptime little) vecMoveMask4(cond) else @bitCast(cond);
    return switch (m) {
        .space, .id, .decimal, .hex => ~bits,
        .string, .raw, .line, .block => bits,
    };
}
inline fn accepts(comptime m: Mode, c: u8) bool {
    return switch (m) {
        .space => c == ' ' or c -% 9 <= 4,
        .id => std.ascii.isAlphanumeric(c) or c == '_',
        .decimal => std.ascii.isDigit(c) or c == '_',
        .hex => std.ascii.isHex(c) or c == '_',
        .string => c != '"' and c != '\\',
        .raw => c != '"',
        .line => c != '\n',
        .block => c != '/' and c != '*',
    };
}

inline fn scanSimd(comptime m: Mode, s: []const u8, start: usize) usize {
    const p = s.ptr;
    const n = s.len;
    var i = start;
    while (n - i >= 16) : (i += 16) {
        const b: V = p[i..][0..16].*;
        const stop_m = stops(m, b);
        if (stop_m != 0) return i + (if (comptime little) @ctz(stop_m) >> 2 else @ctz(stop_m));
        // Keep the cheap first vector for short literals.
        if (comptime m == .string and little) {
            if (n - i >= 80) return scanStringBlocks(s, i + 16);
        }
    }
    return scan(false, m, s, i);
}

fn scanStringBlocks(s: []const u8, start: usize) usize {
    var i = start;
    while (s.len - i >= 64) {
        const bytes: @Vector(64, u8) = s[i..][0..64].*;
        const quotes: u64 = @bitCast(bytes == @as(@TypeOf(bytes), @splat('"')));
        const slashes: u64 = @bitCast(bytes == @as(@TypeOf(bytes), @splat('\\')));
        var carry = false;
        const quote_mask = quotes & ~pmull_lexer.escaped(slashes, &carry);
        // Enter the block inside a literal. The first outside bit closes it.
        const outside = m5_alien.pmullPrefixXor64(quote_mask);
        if (outside != 0) return i + @ctz(outside);
        i += 64;
        // Position 64 is even, so only an odd-start carry escapes it.
        if (i < s.len) i += @intFromBool(carry);
    }
    return scan(false, .string, s, i);
}

test "simd_lex: odd and even escape runs straddling quote blocks" {
    for (0..68) |slashes| {
        for (79..83) |position| {
            var src: [155]u8 = @splat('a');
            src[0] = '"';
            @memset(src[position - slashes .. position], '\\');
            src[position] = '"';
            src[150] = '"';
            var expected: usize = undefined;
            var actual: usize = undefined;
            const tag = quoted(false, &src, 0, false, 0, .str_lit, &expected);
            try std.testing.expectEqual(tag, quoted(true, &src, 0, false, 0, .str_lit, &actual));
            try std.testing.expectEqual(expected, actual);
        }
    }
}

inline fn scan(comptime fast: bool, comptime m: Mode, s: []const u8, start: usize) usize {
    if (fast) return scanSimd(m, s, start);
    var i = start;
    while (i < s.len and accepts(m, s[i])) i += 1;
    return i;
}
inline fn at(s: []const u8, i: usize) u8 {
    return if (i < s.len) s[i] else 0;
}

const Rune = struct { len: usize = 1, flags: u2 = 0, space: bool = false };

fn rune(s: []const u8) Rune {
    const n = std.unicode.utf8ByteSequenceLength(s[0]) catch return .{};
    if (n > s.len) return .{};
    const cp = std.unicode.utf8Decode(s[0..n]) catch return .{};
    var lo: usize = 0;
    var hi: usize = xid.len;
    while (lo < hi) {
        const mid = (lo + hi) / 2;
        if (xid[mid] >> 2 <= cp) lo = mid + 1 else hi = mid;
    }
    return .{ .len = n, .flags = if (lo == 0) 0 else @truncate(xid[lo - 1]), .space = switch (cp) {
        0x85, 0x200e, 0x200f, 0x2028, 0x2029 => true,
        else => false,
    } };
}
inline fn first(s: []const u8, i: usize) bool {
    const c = at(s, i);
    return if (c < 128) std.ascii.isAlphabetic(c) or c == '_' else rune(s[i..]).flags == 3;
}

inline fn idEnd(comptime f: bool, s: []const u8, start: usize) usize {
    var i = start;
    while (true) {
        i = scan(f, .id, s, i);
        if (at(s, i) < 128) return i;
        const r = rune(s[i..]);
        if (r.flags == 0) return i;
        i += r.len;
    }
}

fn suffix(comptime f: bool, s: []const u8, i: usize) usize {
    return if (first(s, i)) idEnd(f, s, i) else i;
}

inline fn finish(cursor: *usize, tag: Tag, end: usize) Tag {
    cursor.* = end;
    return tag;
}

inline fn number(comptime f: bool, s: []const u8, start: usize, cursor: *usize) Tag {
    var i = start + 1;
    if (s[start] == '0') switch (at(s, i)) {
        'x', 'o', 'b' => {
            const digits = i + 1;
            i = if (s[i] == 'x') scan(f, .hex, s, digits) else scan(f, .decimal, s, digits);
            if (std.mem.trimStart(u8, s[digits..i], "_").len == 0) return finish(cursor, .invalid, i);
            return finish(cursor, .int_lit, suffix(f, s, i));
        },
        else => {},
    };
    i = scan(f, .decimal, s, i);
    var tag: Tag = .int_lit;
    if (at(s, i) == '.' and at(s, i + 1) != '.' and !first(s, i + 1)) {
        tag = .float_lit;
        i += 1;
        if (!std.ascii.isDigit(at(s, i))) return finish(cursor, tag, i);
        i = scan(f, .decimal, s, i);
    }
    if (at(s, i) == 'e' or at(s, i) == 'E') {
        tag = .float_lit;
        i += 1;
        if (at(s, i) == '+' or at(s, i) == '-') i += 1;
        const exp = i;
        i = scan(f, .decimal, s, i);
        if (std.mem.trimStart(u8, s[exp..i], "_").len == 0) tag = .invalid;
    }
    return finish(cursor, tag, suffix(f, s, i));
}

// Escape values and suffix semantics are checked by literal consumers.

inline fn quoted(comptime f: bool, s: []const u8, q: usize, comptime raw: bool, hashes: usize, tag: Tag, cursor: *usize) Tag {
    var i = q + 1;
    while (i < s.len) {
        i = scan(f, if (raw) .raw else .string, s, i);
        if (i == s.len) break;
        const c = s[i];
        i += 1;
        if (!raw and c == '\\') {
            if (i < s.len) i += 1;
            continue;
        }
        var n: usize = 0;
        while (n < hashes and at(s, i) == '#') : (n += 1) i += 1;
        if (n == hashes) return finish(cursor, if (hashes > 255) .invalid else tag, suffix(f, s, i));
    }
    return finish(cursor, .invalid, s.len);
}

fn single(comptime f: bool, s: []const u8, comptime byte: bool) Token {
    var i: usize = if (byte) 2 else 1;
    if (!byte and (first(s, i) or std.ascii.isDigit(at(s, i)))) {
        if (at(s, 1) == 'r' and at(s, 2) == '#' and first(s, 3)) return tok(.lifetime, idEnd(f, s, 3));
        i = idEnd(f, s, i);
        if (at(s, i) != '\'') return tok(if (std.ascii.isDigit(s[1])) .invalid else .lifetime, i);
        return tok(.char_lit, suffix(f, s, i + 1));
    }
    const begin = i;
    while (i < s.len) {
        const c = s[i];
        if (c == '\'') return tok(if (i == begin) .invalid else if (byte) .byte_lit else .char_lit, suffix(f, s, i + 1));
        if (c == '\n' or (c == '/' and at(s, i + 1) != '\'')) break;
        i += 1;
        if (c == '\\' and i < s.len) i += 1;
    }
    return tok(.invalid, i);
}

fn word(comptime f: bool, s: []const u8) Token {
    const c = s[0];
    const prefix: usize = @intFromBool(c == 'b' or c == 'c');
    if (prefix == 1) {
        if (at(s, 1) == '"') {
            var stop: usize = undefined;
            const tag = quoted(f, s, 1, false, 0, if (c == 'b') .byte_str_lit else .c_str_lit, &stop);
            return tok(tag, stop);
        }
        if (c == 'b' and at(s, 1) == '\'') return single(f, s, true);
    }
    if (at(s, prefix) == 'r') {
        var q = prefix + 1;
        while (at(s, q) == '#') q += 1;
        if (at(s, q) == '"') {
            var stop: usize = undefined;
            const tag = quoted(f, s, q, true, q - prefix - 1, switch (c) {
                'b' => .raw_byte_str_lit,
                'c' => .raw_c_str_lit,
                else => .raw_str_lit,
            }, &stop);
            return tok(tag, stop);
        }
        if (prefix == 0 and q == 2 and first(s, q)) return tok(.raw_ident, idEnd(f, s, q));
    }
    const end = idEnd(f, s, 1);
    return tok(keyword(s[0..end]), end);
}

inline fn blockEnd(comptime f: bool, s: []const u8, start: usize, masks: ?[]const Masks) ?usize {
    var i = start;
    var depth: usize = 1;
    while (depth != 0) {
        i = if (masks) |ms| nextMarked(ms, "comment", i, s.len) else scan(f, .block, s, i);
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

// Stop at the opening slash of an unterminated comment.

fn trivia(comptime f: bool, s: []const u8, start: usize, comptime preserve_docs: bool) usize {
    var i = start;
    while (i < s.len) {
        const c = s[i];
        if (accepts(.space, c)) {
            i = scan(f, .space, s, i + 1);
            continue;
        }
        if (c >= 128) {
            const r = rune(s[i..]);
            if (!r.space) break;
            i += r.len;
            continue;
        }
        if (c != '/') break;
        const next = at(s, i + 1);
        if (next != '/' and next != '*') break;
        if (preserve_docs and (at(s, i + 2) == '!' or (at(s, i + 2) == next and at(s, i + 3) != next and !(next == '*' and at(s, i + 3) == '/')))) break;
        const opening = i;
        i += 2;
        if (next == '/') {
            i = scan(f, .line, s, i);
            continue;
        }
        i = blockEnd(f, s, i, null) orelse return opening;
    }
    return i;
}

fn initial(comptime f: bool, s: []const u8) usize {
    const i: usize = if (std.mem.startsWith(u8, s, "\xef\xbb\xbf")) 3 else 0;
    if (std.mem.startsWith(u8, s[i..], "#!")) {
        const j = trivia(f, s, i + 2, true);
        if (at(s, j) != '[') return scan(f, .line, s, i + 2);
    }
    return i;
}

fn nextToken(comptime f: bool, s: []const u8) Token {
    return switch (s[0]) {
        'a'...'z', 'A'...'Z', '_' => word(f, s),
        '0'...'9', '"' => blk: {
            var end: usize = undefined;
            const tag = if (s[0] == '"') quoted(f, s, 0, false, 0, .str_lit, &end) else number(f, s, 0, &end);
            break :blk tok(tag, end);
        },
        '\'' => single(f, s, false),
        128...255 => blk: {
            const r = rune(s);
            break :blk if (r.flags == 3) tok(.ident, idEnd(f, s, r.len)) else tok(.invalid, r.len);
        },
        else => punctuation(s),
    };
}

fn run(comptime f: bool, s: []const u8, tags: []u8, starts: []u32, masks: ?[]const Masks) TokenStream {
    std.debug.assert(s.len <= std.math.maxInt(u32));
    std.debug.assert(tags.len >= s.len + 1 and starts.len >= s.len + 1);
    const tags_ptr = tags.ptr;
    const starts_ptr = starts.ptr;
    var count: usize = 0;
    var invalid: u32 = 0;
    var i = initial(f, s);
    // Every non-EOF token consumes at least one byte, so count <= i.
    if (f) {
        const p = s.ptr;
        const n = s.len;
        while (i < n) {
            if (p[i] == ' ' and i + 1 < n and p[i + 1] > ' ') {
                i += 1;
            } else if (accepts(.space, p[i])) {
                i = scanSimd(.space, s, i);
                if (i == n) break;
            }

            const start = i;
            const c = p[i];
            i += 1;
            const tag: Tag = switch (c) {
                '(' => .l_paren,
                ')' => .r_paren,
                '[' => .l_bracket,
                ']' => .r_bracket,
                '{' => .l_brace,
                '}' => .r_brace,
                ',' => .comma,
                ';' => .semi,
                ':' => blk: {
                    const next = at(s, i);
                    if (next == ':') {
                        i += 1;
                        break :blk .colon_colon;
                    }
                    break :blk .colon;
                },
                '.' => blk: {
                    const next = at(s, i);
                    if (next == '.') {
                        i += 1;
                        if (at(s, i) == '.') {
                            i += 1;
                            break :blk .dot_dot_dot;
                        }
                        if (at(s, i) == '=') {
                            i += 1;
                            break :blk .dot_dot_eq;
                        }
                        break :blk .dot_dot;
                    }
                    break :blk .dot;
                },
                '-' => blk: {
                    const next = at(s, i);
                    if (next == '=') {
                        i += 1;
                        break :blk .minus_eq;
                    }
                    if (next == '>') {
                        i += 1;
                        break :blk .arrow;
                    }
                    break :blk .minus;
                },
                '=' => blk: {
                    const next = at(s, i);
                    if (next == '=') {
                        i += 1;
                        break :blk .eq_eq;
                    }
                    if (next == '>') {
                        i += 1;
                        break :blk .fat_arrow;
                    }
                    break :blk .eq;
                },
                '#' => .pound,
                '$' => .dollar,
                '?' => .question,
                '@' => .at,
                '~' => .tilde,
                '!' => blk: {
                    const next = at(s, i);
                    if (next == '=') {
                        i += 1;
                        break :blk .bang_eq;
                    }
                    break :blk .bang;
                },
                '<' => blk: {
                    const next = at(s, i);
                    if (next == '<') {
                        i += 1;
                        if (at(s, i) == '=') {
                            i += 1;
                            break :blk .shl_eq;
                        }
                        break :blk .shl;
                    }
                    if (next == '=') {
                        i += 1;
                        break :blk .lt_eq;
                    }
                    break :blk .lt;
                },
                '>' => blk: {
                    const next = at(s, i);
                    if (next == '>') {
                        i += 1;
                        if (at(s, i) == '=') {
                            i += 1;
                            break :blk .shr_eq;
                        }
                        break :blk .shr;
                    }
                    if (next == '=') {
                        i += 1;
                        break :blk .gt_eq;
                    }
                    break :blk .gt;
                },
                '+' => blk: {
                    const next = at(s, i);
                    if (next == '=') {
                        i += 1;
                        break :blk .plus_eq;
                    }
                    break :blk .plus;
                },
                '*' => blk: {
                    const next = at(s, i);
                    if (next == '=') {
                        i += 1;
                        break :blk .star_eq;
                    }
                    break :blk .star;
                },
                '/' => blk: {
                    const next = at(s, i);
                    if (next == '/') {
                        i = if (masks) |ms| nextMarked(ms, "newline", i + 1, n) else scanSimd(.line, s, i + 1);
                        continue;
                    }
                    if (next == '*') {
                        if (blockEnd(true, s, i + 1, masks)) |end| {
                            i = end;
                            continue;
                        }
                        i = n;
                        break :blk .invalid;
                    }
                    if (next == '=') {
                        i += 1;
                        break :blk .slash_eq;
                    }
                    break :blk .slash;
                },
                '%' => blk: {
                    const next = at(s, i);
                    if (next == '=') {
                        i += 1;
                        break :blk .percent_eq;
                    }
                    break :blk .percent;
                },
                '&' => blk: {
                    const next = at(s, i);
                    if (next == '=') {
                        i += 1;
                        break :blk .amp_eq;
                    }
                    if (next == '&') {
                        i += 1;
                        break :blk .amp_amp;
                    }
                    break :blk .amp;
                },
                '|' => blk: {
                    const next = at(s, i);
                    if (next == '=') {
                        i += 1;
                        break :blk .pipe_eq;
                    }
                    if (next == '|') {
                        i += 1;
                        break :blk .pipe_pipe;
                    }
                    break :blk .pipe;
                },
                '^' => blk: {
                    const next = at(s, i);
                    if (next == '=') {
                        i += 1;
                        break :blk .caret_eq;
                    }
                    break :blk .caret;
                },
                'a'...'z', 'A'...'Z', '_' => blk: {
                    const prefixed = switch (c) {
                        'r' => at(s, i) == '#' or at(s, i) == '"',
                        'b', 'c' => at(s, i) == '"' or at(s, i) == 'r' or (c == 'b' and at(s, i) == '\''),
                        else => false,
                    };
                    if (prefixed) {
                        const t = word(true, s[start..]);
                        i = start + t.end;
                        break :blk t.tag;
                    }
                    i = idEnd(true, s, i);
                    break :blk keyword(s[start..i]);
                },
                '"' => quoted(true, s, start, false, 0, .str_lit, &i),
                '0'...'9' => number(true, s, start, &i),
                '\'' => blk: {
                    const t = single(true, s[start..], false);
                    i = start + t.end;
                    break :blk t.tag;
                },
                128...255 => blk: {
                    const r = rune(s[start..]);
                    i = start + r.len;
                    if (r.space) continue;
                    if (r.flags != 3) break :blk .invalid;
                    i = idEnd(true, s, i);
                    break :blk .ident;
                },
                else => .invalid,
            };
            tags_ptr[count] = @backingInt(tag);
            starts_ptr[count] = @intCast(start);
            count += 1;
            invalid += @intFromBool(tag == .invalid);
        }
    } else {
        while (i < s.len) {
            const start = trivia(f, s, i, false);
            if (start == s.len) break;
            const t = if (s[start] == '/' and at(s, start + 1) == '*') tok(.invalid, s.len - start) else nextToken(f, s[start..]);
            tags_ptr[count] = @backingInt(t.tag);
            starts_ptr[count] = @intCast(start);
            count += 1;
            invalid += @intFromBool(t.tag == .invalid);
            i = start + t.end;
        }
    }
    tags_ptr[count] = @backingInt(Tag.eof);
    starts_ptr[count] = @intCast(s.len);
    count += 1;
    return .{ .tags = tags[0..count], .starts = starts[0..count], .len = count, .invalid_count = invalid, .owned = false };
}

// Unicode 17.0 transitions (Node Unicode property escapes), starting at U+0080.
// Encode (codepoint << 2) | XID_Continue | (XID_Start << 1), excluding ZWNJ/ZWJ.
const xid = [_]u32{
    0x2ab,   0x2ac,   0x2d7,   0x2d8,   0x2dd,   0x2e0,   0x2eb,    0x2ec,    0x303,   0x35c,
    0x363,   0x3dc,   0x3e3,   0xb08,   0xb1b,   0xb48,   0xb83,    0xb94,    0xbb3,   0xbb4,
    0xbbb,   0xbbc,   0xc01,   0xdc3,   0xdd4,   0xddb,   0xde0,    0xdef,    0xdf8,   0xdff,
    0xe00,   0xe1b,   0xe1d,   0xe23,   0xe2c,   0xe33,   0xe34,    0xe3b,    0xe88,   0xe8f,
    0xfd8,   0xfdf,   0x1208,  0x120d,  0x1220,  0x122b,  0x14c0,   0x14c7,   0x155c,  0x1567,
    0x1568,  0x1583,  0x1624,  0x1645,  0x16f8,  0x16fd,  0x1700,   0x1705,   0x170c,  0x1711,
    0x1718,  0x171d,  0x1720,  0x1743,  0x17ac,  0x17bf,  0x17cc,   0x1841,   0x186c,  0x1883,
    0x192d,  0x19a8,  0x19bb,  0x19c1,  0x19c7,  0x1b50,  0x1b57,   0x1b59,   0x1b74,  0x1b7d,
    0x1b97,  0x1b9d,  0x1ba4,  0x1ba9,  0x1bbb,  0x1bc1,  0x1beb,   0x1bf4,   0x1bff,  0x1c00,
    0x1c43,  0x1c45,  0x1c4b,  0x1cc1,  0x1d2c,  0x1d37,  0x1e99,   0x1ec7,   0x1ec8,  0x1f01,
    0x1f2b,  0x1fad,  0x1fd3,  0x1fd8,  0x1feb,  0x1fec,  0x1ff5,   0x1ff8,   0x2003,  0x2059,
    0x206b,  0x206d,  0x2093,  0x2095,  0x20a3,  0x20a5,  0x20b8,   0x2103,   0x2165,  0x2170,
    0x2183,  0x21ac,  0x21c3,  0x2220,  0x2227,  0x2240,  0x225d,   0x2283,   0x2329,  0x2388,
    0x238d,  0x2413,  0x24e9,  0x24f7,  0x24f9,  0x2543,  0x2545,   0x2563,   0x2589,  0x2590,
    0x2599,  0x25c0,  0x25c7,  0x2605,  0x2610,  0x2617,  0x2634,   0x263f,   0x2644,  0x264f,
    0x26a4,  0x26ab,  0x26c4,  0x26cb,  0x26cc,  0x26db,  0x26e8,   0x26f1,   0x26f7,  0x26f9,
    0x2714,  0x271d,  0x2724,  0x272d,  0x273b,  0x273c,  0x275d,   0x2760,   0x2773,  0x2778,
    0x277f,  0x2789,  0x2790,  0x2799,  0x27c3,  0x27c8,  0x27f3,   0x27f4,   0x27f9,  0x27fc,
    0x2805,  0x2810,  0x2817,  0x282c,  0x283f,  0x2844,  0x284f,   0x28a4,   0x28ab,  0x28c4,
    0x28cb,  0x28d0,  0x28d7,  0x28dc,  0x28e3,  0x28e8,  0x28f1,   0x28f4,   0x28f9,  0x290c,
    0x291d,  0x2924,  0x292d,  0x2938,  0x2945,  0x2948,  0x2967,   0x2974,   0x297b,  0x297c,
    0x2999,  0x29cb,  0x29d5,  0x29d8,  0x2a05,  0x2a10,  0x2a17,   0x2a38,   0x2a3f,  0x2a48,
    0x2a4f,  0x2aa4,  0x2aab,  0x2ac4,  0x2acb,  0x2ad0,  0x2ad7,   0x2ae8,   0x2af1,  0x2af7,
    0x2af9,  0x2b18,  0x2b1d,  0x2b28,  0x2b2d,  0x2b38,  0x2b43,   0x2b44,   0x2b83,  0x2b89,
    0x2b90,  0x2b99,  0x2bc0,  0x2be7,  0x2be9,  0x2c00,  0x2c05,   0x2c10,   0x2c17,  0x2c34,
    0x2c3f,  0x2c44,  0x2c4f,  0x2ca4,  0x2cab,  0x2cc4,  0x2ccb,   0x2cd0,   0x2cd7,  0x2ce8,
    0x2cf1,  0x2cf7,  0x2cf9,  0x2d14,  0x2d1d,  0x2d24,  0x2d2d,   0x2d38,   0x2d55,  0x2d60,
    0x2d73,  0x2d78,  0x2d7f,  0x2d89,  0x2d90,  0x2d99,  0x2dc0,   0x2dc7,   0x2dc8,  0x2e09,
    0x2e0f,  0x2e10,  0x2e17,  0x2e2c,  0x2e3b,  0x2e44,  0x2e4b,   0x2e58,   0x2e67,  0x2e6c,
    0x2e73,  0x2e74,  0x2e7b,  0x2e80,  0x2e8f,  0x2e94,  0x2ea3,   0x2eac,   0x2ebb,  0x2ee8,
    0x2ef9,  0x2f0c,  0x2f19,  0x2f24,  0x2f29,  0x2f38,  0x2f43,   0x2f44,   0x2f5d,  0x2f60,
    0x2f99,  0x2fc0,  0x3001,  0x3017,  0x3034,  0x303b,  0x3044,   0x304b,   0x30a4,  0x30ab,
    0x30e8,  0x30f1,  0x30f7,  0x30f9,  0x3114,  0x3119,  0x3124,   0x3129,   0x3138,  0x3155,
    0x315c,  0x3163,  0x316c,  0x3173,  0x3178,  0x3183,  0x3189,   0x3190,   0x3199,  0x31c0,
    0x3203,  0x3205,  0x3210,  0x3217,  0x3234,  0x323b,  0x3244,   0x324b,   0x32a4,  0x32ab,
    0x32d0,  0x32d7,  0x32e8,  0x32f1,  0x32f7,  0x32f9,  0x3314,   0x3319,   0x3324,  0x3329,
    0x3338,  0x3355,  0x335c,  0x3373,  0x337c,  0x3383,  0x3389,   0x3390,   0x3399,  0x33c0,
    0x33c7,  0x33cd,  0x33d0,  0x3401,  0x3413,  0x3434,  0x343b,   0x3444,   0x344b,  0x34ed,
    0x34f7,  0x34f9,  0x3514,  0x3519,  0x3524,  0x3529,  0x353b,   0x353c,   0x3553,  0x355d,
    0x3560,  0x357f,  0x3589,  0x3590,  0x3599,  0x35c0,  0x35eb,   0x3600,   0x3605,  0x3610,
    0x3617,  0x365c,  0x366b,  0x36c8,  0x36cf,  0x36f0,  0x36f7,   0x36f8,   0x3703,  0x371c,
    0x3729,  0x372c,  0x373d,  0x3754,  0x3759,  0x375c,  0x3761,   0x3780,   0x3799,  0x37c0,
    0x37c9,  0x37d0,  0x3807,  0x38c5,  0x38cb,  0x38cd,  0x38ec,   0x3903,   0x391d,  0x393c,
    0x3941,  0x3968,  0x3a07,  0x3a0c,  0x3a13,  0x3a14,  0x3a1b,   0x3a2c,   0x3a33,  0x3a90,
    0x3a97,  0x3a98,  0x3a9f,  0x3ac5,  0x3acb,  0x3acd,  0x3af7,   0x3af8,   0x3b03,  0x3b14,
    0x3b1b,  0x3b1c,  0x3b21,  0x3b3c,  0x3b41,  0x3b68,  0x3b73,   0x3b80,   0x3c03,  0x3c04,
    0x3c61,  0x3c68,  0x3c81,  0x3ca8,  0x3cd5,  0x3cd8,  0x3cdd,   0x3ce0,   0x3ce5,  0x3ce8,
    0x3cf9,  0x3d03,  0x3d20,  0x3d27,  0x3db4,  0x3dc5,  0x3e14,   0x3e19,   0x3e23,  0x3e35,
    0x3e60,  0x3e65,  0x3ef4,  0x3f19,  0x3f1c,  0x4003,  0x40ad,   0x40ff,   0x4101,  0x4128,
    0x4143,  0x4159,  0x416b,  0x4179,  0x4187,  0x4189,  0x4197,   0x419d,   0x41bb,  0x41c5,
    0x41d7,  0x4209,  0x423b,  0x423d,  0x4278,  0x4283,  0x4318,   0x431f,   0x4320,  0x4337,
    0x4338,  0x4343,  0x43ec,  0x43f3,  0x4924,  0x492b,  0x4938,   0x4943,   0x495c,  0x4963,
    0x4964,  0x496b,  0x4978,  0x4983,  0x4a24,  0x4a2b,  0x4a38,   0x4a43,   0x4ac4,  0x4acb,
    0x4ad8,  0x4ae3,  0x4afc,  0x4b03,  0x4b04,  0x4b0b,  0x4b18,   0x4b23,   0x4b5c,  0x4b63,
    0x4c44,  0x4c4b,  0x4c58,  0x4c63,  0x4d6c,  0x4d75,  0x4d80,   0x4da5,   0x4dc8,  0x4e03,
    0x4e40,  0x4e83,  0x4fd8,  0x4fe3,  0x4ff8,  0x5007,  0x59b4,   0x59bf,   0x5a00,  0x5a07,
    0x5a6c,  0x5a83,  0x5bac,  0x5bbb,  0x5be4,  0x5c03,  0x5c49,   0x5c58,   0x5c7f,  0x5cc9,
    0x5cd4,  0x5d03,  0x5d49,  0x5d50,  0x5d83,  0x5db4,  0x5dbb,   0x5dc4,   0x5dc9,  0x5dd0,
    0x5e03,  0x5ed1,  0x5f50,  0x5f5f,  0x5f60,  0x5f73,  0x5f75,   0x5f78,   0x5f81,  0x5fa8,
    0x602d,  0x6038,  0x603d,  0x6068,  0x6083,  0x61e4,  0x6203,   0x62a5,   0x62ab,  0x62ac,
    0x62c3,  0x63d8,  0x6403,  0x647c,  0x6481,  0x64b0,  0x64c1,   0x64f0,   0x6519,  0x6543,
    0x65b8,  0x65c3,  0x65d4,  0x6603,  0x66b0,  0x66c3,  0x6728,   0x6741,   0x676c,  0x6803,
    0x685d,  0x6870,  0x6883,  0x6955,  0x697c,  0x6981,  0x69f4,   0x69fd,   0x6a28,  0x6a41,
    0x6a68,  0x6a9f,  0x6aa0,  0x6ac1,  0x6af8,  0x6afd,  0x6b78,   0x6b81,   0x6bb0,  0x6c01,
    0x6c17,  0x6cd1,  0x6d17,  0x6d34,  0x6d41,  0x6d68,  0x6dad,   0x6dd0,   0x6e01,  0x6e0f,
    0x6e85,  0x6ebb,  0x6ec1,  0x6eeb,  0x6f99,  0x6fd0,  0x7003,   0x7091,   0x70e0,  0x7101,
    0x7128,  0x7137,  0x7141,  0x716b,  0x71f8,  0x7203,  0x722c,   0x7243,   0x72ec,  0x72f7,
    0x7300,  0x7341,  0x734c,  0x7351,  0x73a7,  0x73b5,  0x73bb,   0x73d1,   0x73d7,  0x73dd,
    0x73eb,  0x73ec,  0x7403,  0x7701,  0x7803,  0x7c58,  0x7c63,   0x7c78,   0x7c83,  0x7d18,
    0x7d23,  0x7d38,  0x7d43,  0x7d60,  0x7d67,  0x7d68,  0x7d6f,   0x7d70,   0x7d77,  0x7d78,
    0x7d7f,  0x7df8,  0x7e03,  0x7ed4,  0x7edb,  0x7ef4,  0x7efb,   0x7efc,   0x7f0b,  0x7f14,
    0x7f1b,  0x7f34,  0x7f43,  0x7f50,  0x7f5b,  0x7f70,  0x7f83,   0x7fb4,   0x7fcb,  0x7fd4,
    0x7fdb,  0x7ff4,  0x80fd,  0x8104,  0x8151,  0x8154,  0x81c7,   0x81c8,   0x81ff,  0x8200,
    0x8243,  0x8274,  0x8341,  0x8374,  0x8385,  0x8388,  0x8395,   0x83c4,   0x840b,  0x840c,
    0x841f,  0x8420,  0x842b,  0x8450,  0x8457,  0x8458,  0x8463,   0x8478,   0x8493,  0x8494,
    0x849b,  0x849c,  0x84a3,  0x84a4,  0x84ab,  0x84e8,  0x84f3,   0x8500,   0x8517,  0x8528,
    0x853b,  0x853c,  0x8583,  0x8624,  0xb003,  0xb394,  0xb3af,   0xb3bd,   0xb3cb,  0xb3d0,
    0xb403,  0xb498,  0xb49f,  0xb4a0,  0xb4b7,  0xb4b8,  0xb4c3,   0xb5a0,   0xb5bf,  0xb5c0,
    0xb5fd,  0xb603,  0xb65c,  0xb683,  0xb69c,  0xb6a3,  0xb6bc,   0xb6c3,   0xb6dc,  0xb6e3,
    0xb6fc,  0xb703,  0xb71c,  0xb723,  0xb73c,  0xb743,  0xb75c,   0xb763,   0xb77c,  0xb781,
    0xb800,  0xc017,  0xc020,  0xc087,  0xc0a9,  0xc0c0,  0xc0c7,   0xc0d8,   0xc0e3,  0xc0f4,
    0xc107,  0xc25c,  0xc265,  0xc26c,  0xc277,  0xc280,  0xc287,   0xc3ed,   0xc3f3,  0xc400,
    0xc417,  0xc4c0,  0xc4c7,  0xc63c,  0xc683,  0xc700,  0xc7c3,   0xc800,   0xd003,  0x13700,
    0x13803, 0x29234, 0x29343, 0x293f8, 0x29403, 0x29834, 0x29843,  0x29881,  0x298ab, 0x298b0,
    0x29903, 0x299bd, 0x299c0, 0x299d1, 0x299f8, 0x299ff, 0x29a79,  0x29a83,  0x29bc1, 0x29bc8,
    0x29c5f, 0x29c80, 0x29c8b, 0x29e24, 0x29e2f, 0x29f74, 0x29fc7,  0x2a009,  0x2a00f, 0x2a019,
    0x2a01f, 0x2a02d, 0x2a033, 0x2a08d, 0x2a0a0, 0x2a0b1, 0x2a0b4,  0x2a103,  0x2a1d0, 0x2a201,
    0x2a20b, 0x2a2d1, 0x2a318, 0x2a341, 0x2a368, 0x2a381, 0x2a3cb,  0x2a3e0,  0x2a3ef, 0x2a3f0,
    0x2a3f7, 0x2a3fd, 0x2a42b, 0x2a499, 0x2a4b8, 0x2a4c3, 0x2a51d,  0x2a550,  0x2a583, 0x2a5f4,
    0x2a601, 0x2a613, 0x2a6cd, 0x2a704, 0x2a73f, 0x2a741, 0x2a768,  0x2a783,  0x2a795, 0x2a79b,
    0x2a7c1, 0x2a7eb, 0x2a7fc, 0x2a803, 0x2a8a5, 0x2a8dc, 0x2a903,  0x2a90d,  0x2a913, 0x2a931,
    0x2a938, 0x2a941, 0x2a968, 0x2a983, 0x2a9dc, 0x2a9eb, 0x2a9ed,  0x2a9fb,  0x2aac1, 0x2aac7,
    0x2aac9, 0x2aad7, 0x2aadd, 0x2aae7, 0x2aaf9, 0x2ab03, 0x2ab05,  0x2ab0b,  0x2ab0c, 0x2ab6f,
    0x2ab78, 0x2ab83, 0x2abad, 0x2abc0, 0x2abcb, 0x2abd5, 0x2abdc,  0x2ac07,  0x2ac1c, 0x2ac27,
    0x2ac3c, 0x2ac47, 0x2ac5c, 0x2ac83, 0x2ac9c, 0x2aca3, 0x2acbc,  0x2acc3,  0x2ad6c, 0x2ad73,
    0x2ada8, 0x2adc3, 0x2af8d, 0x2afac, 0x2afb1, 0x2afb8, 0x2afc1,  0x2afe8,  0x2b003, 0x35e90,
    0x35ec3, 0x35f1c, 0x35f2f, 0x35ff0, 0x3e403, 0x3e9b8, 0x3e9c3,  0x3eb68,  0x3ec03, 0x3ec1c,
    0x3ec4f, 0x3ec60, 0x3ec77, 0x3ec79, 0x3ec7f, 0x3eca4, 0x3ecab,  0x3ecdc,  0x3ece3, 0x3ecf4,
    0x3ecfb, 0x3ecfc, 0x3ed03, 0x3ed08, 0x3ed0f, 0x3ed14, 0x3ed1b,  0x3eec8,  0x3ef4f, 0x3f178,
    0x3f193, 0x3f4f8, 0x3f543, 0x3f640, 0x3f64b, 0x3f720, 0x3f7c3,  0x3f7e8,  0x3f801, 0x3f840,
    0x3f881, 0x3f8c0, 0x3f8cd, 0x3f8d4, 0x3f935, 0x3f940, 0x3f9c7,  0x3f9c8,  0x3f9cf, 0x3f9d0,
    0x3f9df, 0x3f9e0, 0x3f9e7, 0x3f9e8, 0x3f9ef, 0x3f9f0, 0x3f9f7,  0x3f9f8,  0x3f9ff, 0x3fbf4,
    0x3fc41, 0x3fc68, 0x3fc87, 0x3fcec, 0x3fcfd, 0x3fd00, 0x3fd07,  0x3fd6c,  0x3fd95, 0x3fd9b,
    0x3fe79, 0x3fe83, 0x3fefc, 0x3ff0b, 0x3ff20, 0x3ff2b, 0x3ff40,  0x3ff4b,  0x3ff60, 0x3ff6b,
    0x3ff74, 0x40003, 0x40030, 0x40037, 0x4009c, 0x400a3, 0x400ec,  0x400f3,  0x400f8, 0x400ff,
    0x40138, 0x40143, 0x40178, 0x40203, 0x403ec, 0x40503, 0x405d4,  0x407f5,  0x407f8, 0x40a03,
    0x40a74, 0x40a83, 0x40b44, 0x40b81, 0x40b84, 0x40c03, 0x40c80,  0x40cb7,  0x40d2c, 0x40d43,
    0x40dd9, 0x40dec, 0x40e03, 0x40e78, 0x40e83, 0x40f10, 0x40f23,  0x40f40,  0x40f47, 0x40f58,
    0x41003, 0x41278, 0x41281, 0x412a8, 0x412c3, 0x41350, 0x41363,  0x413f0,  0x41403, 0x414a0,
    0x414c3, 0x41590, 0x415c3, 0x415ec, 0x415f3, 0x4162c, 0x41633,  0x4164c,  0x41653, 0x41658,
    0x4165f, 0x41688, 0x4168f, 0x416c8, 0x416cf, 0x416e8, 0x416ef,  0x416f4,  0x41703, 0x417d0,
    0x41803, 0x41cdc, 0x41d03, 0x41d58, 0x41d83, 0x41da0, 0x41e03,  0x41e18,  0x41e1f, 0x41ec4,
    0x41ecb, 0x41eec, 0x42003, 0x42018, 0x42023, 0x42024, 0x4202b,  0x420d8,  0x420df, 0x420e4,
    0x420f3, 0x420f4, 0x420ff, 0x42158, 0x42183, 0x421dc, 0x42203,  0x4227c,  0x42383, 0x423cc,
    0x423d3, 0x423d8, 0x42403, 0x42458, 0x42483, 0x424e8, 0x42503,  0x42568,  0x42603, 0x426e0,
    0x426fb, 0x42700, 0x42803, 0x42805, 0x42810, 0x42815, 0x4281c,  0x42831,  0x42843, 0x42850,
    0x42857, 0x42860, 0x42867, 0x428d8, 0x428e1, 0x428ec, 0x428fd,  0x42900,  0x42983, 0x429f4,
    0x42a03, 0x42a74, 0x42b03, 0x42b20, 0x42b27, 0x42b95, 0x42b9c,  0x42c03,  0x42cd8, 0x42d03,
    0x42d58, 0x42d83, 0x42dcc, 0x42e03, 0x42e48, 0x43003, 0x43124,  0x43203,  0x432cc, 0x43303,
    0x433cc, 0x43403, 0x43491, 0x434a0, 0x434c1, 0x434e8, 0x43501,  0x4352b,  0x43598, 0x435a5,
    0x435b8, 0x435bf, 0x43618, 0x43a03, 0x43aa8, 0x43aad, 0x43ab4,  0x43ac3,  0x43ac8, 0x43b0b,
    0x43b20, 0x43be9, 0x43c03, 0x43c74, 0x43c9f, 0x43ca0, 0x43cc3,  0x43d19,  0x43d44, 0x43dc3,
    0x43e09, 0x43e18, 0x43ec3, 0x43f14, 0x43f83, 0x43fdc, 0x44001,  0x4400f,  0x440e1, 0x4411c,
    0x44199, 0x441c7, 0x441cd, 0x441d7, 0x441d8, 0x441fd, 0x4420f,  0x442c1,  0x442ec, 0x44309,
    0x4430c, 0x44343, 0x443a4, 0x443c1, 0x443e8, 0x44401, 0x4440f,  0x4449d,  0x444d4, 0x444d9,
    0x44500, 0x44513, 0x44515, 0x4451f, 0x44520, 0x44543, 0x445cd,  0x445d0,  0x445db, 0x445dc,
    0x44601, 0x4460f, 0x446cd, 0x44707, 0x44714, 0x44725, 0x44734,  0x44739,  0x4476b, 0x4476c,
    0x44773, 0x44774, 0x44803, 0x44848, 0x4484f, 0x448b1, 0x448e0,  0x448f9,  0x448ff, 0x44905,
    0x44908, 0x44a03, 0x44a1c, 0x44a23, 0x44a24, 0x44a2b, 0x44a38,  0x44a3f,  0x44a78, 0x44a7f,
    0x44aa4, 0x44ac3, 0x44b7d, 0x44bac, 0x44bc1, 0x44be8, 0x44c01,  0x44c10,  0x44c17, 0x44c34,
    0x44c3f, 0x44c44, 0x44c4f, 0x44ca4, 0x44cab, 0x44cc4, 0x44ccb,  0x44cd0,  0x44cd7, 0x44ce8,
    0x44ced, 0x44cf7, 0x44cf9, 0x44d14, 0x44d1d, 0x44d24, 0x44d2d,  0x44d38,  0x44d43, 0x44d44,
    0x44d5d, 0x44d60, 0x44d77, 0x44d89, 0x44d90, 0x44d99, 0x44db4,  0x44dc1,  0x44dd4, 0x44e03,
    0x44e28, 0x44e2f, 0x44e30, 0x44e3b, 0x44e3c, 0x44e43, 0x44ed8,  0x44edf,  0x44ee1, 0x44f04,
    0x44f09, 0x44f0c, 0x44f15, 0x44f18, 0x44f1d, 0x44f2c, 0x44f31,  0x44f47,  0x44f49, 0x44f4f,
    0x44f50, 0x44f85, 0x44f8c, 0x45003, 0x450d5, 0x4511f, 0x4512c,  0x45141,  0x45168, 0x45179,
    0x4517f, 0x45188, 0x45203, 0x452c1, 0x45313, 0x45318, 0x4531f,  0x45320,  0x45341, 0x45368,
    0x45603, 0x456bd, 0x456d8, 0x456e1, 0x45704, 0x45763, 0x45771,  0x45778,  0x45803, 0x458c1,
    0x45904, 0x45913, 0x45914, 0x45941, 0x45968, 0x45a03, 0x45aad,  0x45ae3,  0x45ae4, 0x45b01,
    0x45b28, 0x45b41, 0x45b90, 0x45c03, 0x45c6c, 0x45c75, 0x45cb0,  0x45cc1,  0x45ce8, 0x45d03,
    0x45d1c, 0x46003, 0x460b1, 0x460ec, 0x46283, 0x46381, 0x463a8,  0x463ff,  0x4641c, 0x46427,
    0x46428, 0x46433, 0x46450, 0x46457, 0x4645c, 0x46463, 0x464c1,  0x464d8,  0x464dd, 0x464e4,
    0x464ed, 0x464ff, 0x46501, 0x46507, 0x46509, 0x46510, 0x46541,  0x46568,  0x46683, 0x466a0,
    0x466ab, 0x46745, 0x46760, 0x46769, 0x46787, 0x46788, 0x4678f,  0x46791,  0x46794, 0x46803,
    0x46805, 0x4682f, 0x468cd, 0x468eb, 0x468ed, 0x468fc, 0x4691d,  0x46920,  0x46943, 0x46945,
    0x46973, 0x46a29, 0x46a68, 0x46a77, 0x46a78, 0x46ac3, 0x46be4,  0x46d81,  0x46da0, 0x46f03,
    0x46f84, 0x46fc1, 0x46fe8, 0x47003, 0x47024, 0x4702b, 0x470bd,  0x470dc,  0x470e1, 0x47103,
    0x47104, 0x47141, 0x47168, 0x471cb, 0x47240, 0x47249, 0x472a0,  0x472a5,  0x472dc, 0x47403,
    0x4741c, 0x47423, 0x47428, 0x4742f, 0x474c5, 0x474dc, 0x474e9,  0x474ec,  0x474f1, 0x474f8,
    0x474fd, 0x4751b, 0x4751d, 0x47520, 0x47541, 0x47568, 0x47583,  0x47598,  0x4759f, 0x475a4,
    0x475ab, 0x47629, 0x4763c, 0x47641, 0x47648, 0x4764d, 0x47663,  0x47664,  0x47681, 0x476a8,
    0x476c3, 0x47770, 0x47781, 0x477a8, 0x47b83, 0x47bcd, 0x47bdc,  0x47c01,  0x47c0b, 0x47c0d,
    0x47c13, 0x47c44, 0x47c4b, 0x47cd1, 0x47cec, 0x47cf9, 0x47d0c,  0x47d41,  0x47d6c, 0x47ec3,
    0x47ec4, 0x48003, 0x48e68, 0x49003, 0x491bc, 0x49203, 0x49510,  0x4be43,  0x4bfc4, 0x4c003,
    0x4d0c0, 0x4d101, 0x4d107, 0x4d11d, 0x4d158, 0x4d183, 0x50fec,  0x51003,  0x5191c, 0x58403,
    0x58479, 0x584e8, 0x5a003, 0x5a8e4, 0x5a903, 0x5a97c, 0x5a981,  0x5a9a8,  0x5a9c3, 0x5aafc,
    0x5ab01, 0x5ab28, 0x5ab43, 0x5abb8, 0x5abc1, 0x5abd4, 0x5ac03,  0x5acc1,  0x5acdc, 0x5ad03,
    0x5ad10, 0x5ad41, 0x5ad68, 0x5ad8f, 0x5ade0, 0x5adf7, 0x5ae40,  0x5b503,  0x5b5b4, 0x5b5c1,
    0x5b5e8, 0x5b903, 0x5ba00, 0x5ba83, 0x5bae4, 0x5baef, 0x5bb50,  0x5bc03,  0x5bd2c, 0x5bd3d,
    0x5bd43, 0x5bd45, 0x5be20, 0x5be3d, 0x5be4f, 0x5be80, 0x5bf83,  0x5bf88,  0x5bf8f, 0x5bf91,
    0x5bf94, 0x5bfc1, 0x5bfcb, 0x5bfdc, 0x5c003, 0x63358, 0x633ff,  0x6347c,  0x63603, 0x637cc,
    0x6bfc3, 0x6bfd0, 0x6bfd7, 0x6bff0, 0x6bff7, 0x6bffc, 0x6c003,  0x6c48c,  0x6c4cb, 0x6c4cc,
    0x6c543, 0x6c54c, 0x6c557, 0x6c558, 0x6c593, 0x6c5a0, 0x6c5c3,  0x6cbf0,  0x6f003, 0x6f1ac,
    0x6f1c3, 0x6f1f4, 0x6f203, 0x6f224, 0x6f243, 0x6f268, 0x6f275,  0x6f27c,  0x733c1, 0x733e8,
    0x73c01, 0x73cb8, 0x73cc1, 0x73d1c, 0x74595, 0x745a8, 0x745b5,  0x745cc,  0x745ed, 0x7460c,
    0x74615, 0x74630, 0x746a9, 0x746b8, 0x74909, 0x74914, 0x75003,  0x75154,  0x7515b, 0x75274,
    0x7527b, 0x75280, 0x7528b, 0x7528c, 0x75297, 0x7529c, 0x752a7,  0x752b4,  0x752bb, 0x752e8,
    0x752ef, 0x752f0, 0x752f7, 0x75310, 0x75317, 0x75418, 0x7541f,  0x7542c,  0x75437, 0x75454,
    0x7545b, 0x75474, 0x7547b, 0x754e8, 0x754ef, 0x754fc, 0x75503,  0x75514,  0x7551b, 0x7551c,
    0x7552b, 0x75544, 0x7554b, 0x75a98, 0x75aa3, 0x75b04, 0x75b0b,  0x75b6c,  0x75b73, 0x75bec,
    0x75bf3, 0x75c54, 0x75c5b, 0x75cd4, 0x75cdb, 0x75d3c, 0x75d43,  0x75dbc,  0x75dc3, 0x75e24,
    0x75e2b, 0x75ea4, 0x75eab, 0x75f0c, 0x75f13, 0x75f30, 0x75f39,  0x76000,  0x76801, 0x768dc,
    0x768ed, 0x769b4, 0x769d5, 0x769d8, 0x76a11, 0x76a14, 0x76a6d,  0x76a80,  0x76a85, 0x76ac0,
    0x77c03, 0x77c7c, 0x77c97, 0x77cac, 0x78001, 0x7801c, 0x78021,  0x78064,  0x7806d, 0x78088,
    0x7808d, 0x78094, 0x78099, 0x780ac, 0x780c3, 0x781b8, 0x7823d,  0x78240,  0x78403, 0x784b4,
    0x784c1, 0x784df, 0x784f8, 0x78501, 0x78528, 0x7853b, 0x7853c,  0x78a43,  0x78ab9, 0x78abc,
    0x78b03, 0x78bb1, 0x78be8, 0x79343, 0x793b1, 0x793e8, 0x79743,  0x797b9,  0x797c3, 0x797c5,
    0x797ec, 0x79b03, 0x79b7c, 0x79b83, 0x79b8d, 0x79b93, 0x79b99,  0x79b9f,  0x79bb9, 0x79bc3,
    0x79bd5, 0x79bd8, 0x79bfb, 0x79c00, 0x79f83, 0x79f9c, 0x79fa3,  0x79fb0,  0x79fb7, 0x79fbc,
    0x79fc3, 0x79ffc, 0x7a003, 0x7a314, 0x7a341, 0x7a35c, 0x7a403,  0x7a511,  0x7a52f, 0x7a530,
    0x7a541, 0x7a568, 0x7b803, 0x7b810, 0x7b817, 0x7b880, 0x7b887,  0x7b88c,  0x7b893, 0x7b894,
    0x7b89f, 0x7b8a0, 0x7b8a7, 0x7b8cc, 0x7b8d3, 0x7b8e0, 0x7b8e7,  0x7b8e8,  0x7b8ef, 0x7b8f0,
    0x7b90b, 0x7b90c, 0x7b91f, 0x7b920, 0x7b927, 0x7b928, 0x7b92f,  0x7b930,  0x7b937, 0x7b940,
    0x7b947, 0x7b94c, 0x7b953, 0x7b954, 0x7b95f, 0x7b960, 0x7b967,  0x7b968,  0x7b96f, 0x7b970,
    0x7b977, 0x7b978, 0x7b97f, 0x7b980, 0x7b987, 0x7b98c, 0x7b993,  0x7b994,  0x7b99f, 0x7b9ac,
    0x7b9b3, 0x7b9cc, 0x7b9d3, 0x7b9e0, 0x7b9e7, 0x7b9f4, 0x7b9fb,  0x7b9fc,  0x7ba03, 0x7ba28,
    0x7ba2f, 0x7ba70, 0x7ba87, 0x7ba90, 0x7ba97, 0x7baa8, 0x7baaf,  0x7baf0,  0x7efc1, 0x7efe8,
    0x80003, 0xa9b80, 0xa9c03, 0xae078, 0xae083, 0xb3ab8, 0xb3ac3,  0xbaf84,  0xbafc3, 0xbb978,
    0xbe003, 0xbe878, 0xc0003, 0xc4d2c, 0xc4d43, 0xcd1e8, 0x380401, 0x3807c0,
};

const sme = @import("../accel/sme2_512bit.zig");
const Metal = @import("../accel/metal_zerocopy.zig").MetalContext;
const apple = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;
pub const Masks = sme.Masks;
pub fn maskCount(n: usize) usize {
    return n / 64 + @as(usize, @intFromBool(n % 64 != 0));
}

fn pageAligned(ptr: anytype) bool {
    return @intFromPtr(ptr) % std.heap.pageSize() == 0;
}

/// Reuse compiled kernels across a workspace. Only lend complete pages
/// to Metal, never round past the source. One context per worker.
pub const Bulk = struct {
    gpu: ?Metal = null,
    stream: ?sme.Structural = null,
    // M5 Max predicate stores trail NEON. Opt in on machines where streaming wins.
    prefer_streaming: bool = false,
    const threshold = 16 * 1024 * 1024;

    pub fn deinit(self: *Bulk) void {
        if (self.gpu) |gpu| gpu.deinit();
        if (self.stream) |stream| stream.deinit();
        self.* = .{};
    }

    fn device(self: *Bulk) !*Metal {
        if (self.gpu == null) self.gpu = try Metal.init();
        return &self.gpu.?;
    }

    /// Candidate bytes include those inside literals and comments.
    pub fn scanSource(self: *Bulk, src: []const u8, out: []Masks) !void {
        if (out.len != maskCount(src.len)) return error.InvalidMaskCount;
        if (!apple) return sme.scalarScan(src, out);
        if (src.len >= threshold and pageAligned(src.ptr) and pageAligned(out.ptr)) {
            const n = src.len - src.len % (2 * std.heap.pageSize());
            try (try self.device()).scan(src[0..n], out[0 .. n / 64]);
            return sme.neonScan(src[n..], out[n / 64 ..]);
        }
        if (self.prefer_streaming and src.len >= 4096) {
            if (self.stream == null) {
                self.stream = sme.Structural.init() catch |err| switch (err) {
                    error.UnsupportedSvl => null,
                    else => return err,
                };
                self.prefer_streaming = self.stream != null;
            }
            if (self.stream) |stream| return stream.scan(src, out);
        }
        sme.neonScan(src, out);
    }

    pub fn hash(self: *Bulk, src: []const u8) ![32]u8 {
        if (apple and src.len >= threshold and pageAligned(src.ptr) and src.len % (32 * std.heap.pageSize()) == 0)
            return (try self.device()).blake3(src);
        var digest: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(src, &digest, .{});
        return digest;
    }

    /// Retain masks for line indexing alongside tokens. Buffers must be disjoint.
    pub fn tokenize(self: *Bulk, src: []const u8, masks: []Masks, tags: []u8, starts: []u32) !TokenStream {
        if (src.len > std.math.maxInt(u32) or tags.len <= src.len or starts.len <= src.len) return error.InvalidTokenCapacity;
        try self.scanSource(src, masks);
        return run(true, src, tags, starts, masks);
    }
};

fn nextMarked(masks: []const Masks, comptime field: []const u8, start: usize, end: usize) usize {
    if (start >= end) return end;
    var i = start / 64;
    var bits = @field(masks[i], field) & (@as(u64, std.math.maxInt(u64)) << @as(u6, @truncate(start)));
    while (bits == 0) {
        i += 1;
        if (i == masks.len) return end;
        bits = @field(masks[i], field);
    }
    return i * 64 + @ctz(bits);
}

pub const metal_supported = apple;
pub const scanBlocks = sme.neonScan;

/// The caller owns whole, zero-padded pages. Only complete logical
/// chunks can contribute GPU chaining values to the BLAKE3 tree.
pub fn scanAndHashMetal(bulk: *Bulk, slab: []const u8, len: usize, masks: []Masks) ![32]u8 {
    if (!apple) return error.UnsupportedPlatform;
    const gpu = try bulk.device();
    try gpu.scan(slab, masks);
    if (len == slab.len) return gpu.blake3(slab);
    const pages = std.heap.page_allocator;
    const cvs = try pages.alloc([8]u32, slab.len / 1024);
    defer pages.free(cvs);
    try gpu.chunks(slab, cvs);
    const Blake3 = std.crypto.hash.Blake3;
    var state = Blake3.init(.{});
    const empty = state.chunk;
    // Leave the final chunk (including an exact 1024-byte tail) to
    // std so it can apply ROOT correctly even for a single chunk.
    const prefix = (len -| 1) / 1024;
    for (cvs[0..prefix], 0..) |cv, i| {
        state.cv_stack[state.cv_stack_len] = cv;
        state.cv_stack_len += 1;
        state.chunk.chunk_counter = i + 1;
        // Zig 0.17 merges pending sibling CVs on the first byte of
        // the next chunk. Discard that partial chunk when the GPU
        // has already computed its complete CV.
        if (i + 1 < prefix and i % 2 == 1) {
            state.update(slab[(i + 1) * 1024 ..][0..1]);
            state.chunk = empty;
        }
    }
    state.update(slab[prefix * 1024 .. len]);
    var digest: [32]u8 = undefined;
    state.final(&digest);
    return digest;
}
