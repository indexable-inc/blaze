const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../lexer.zig");
pub const TokenTag = lexer.TokenTag;
/// Strips outer string-literal delimiters without processing escape sequences.
/// Retained for raw/unescaped slice callers (e.g. parser `#[path]`); macro
/// expansion must use `decodeStringToken` so `.str_lit` escapes are decoded.
pub fn unquoteStr(s: []const u8) []const u8 {
    if (s.len >= 2 and s[0] == '"' and s[s.len - 1] == '"') return s[1 .. s.len - 1];
    if (s.len >= 3 and s[0] == 'r') {
        var i: usize = 1;
        while (i < s.len and s[i] == '#') : (i += 1) {}
        if (i < s.len and s[i] == '"') {
            const hashes = i - 1;
            const end = s.len - hashes - 1;
            if (end >= i + 1) return s[i + 1 .. end];
        }
    }
    return s;
}

/// Decodes a `.str_lit` or `.raw_str_lit` token into its logical UTF-8 bytes
/// via `lexer.unescapeStringLit`, preventing escape-sequence corruption when
/// macro outputs are re-quoted as Rust string literals.
pub fn decodeStringToken(a: Allocator, tok: MToken) error{ OutOfMemory, InvalidLiteral }![]u8 {
    std.debug.assert(tok.tag == .str_lit or tok.tag == .raw_str_lit);
    return lexer.unescapeStringLit(a, tok.text, tok.tag);
}

// ============================================================================
// Hygienic Token Model & Transitive TextualEffect Classifier
// ============================================================================

const edition = @import("../edition.zig");
pub const Context = struct {
    edition: edition.Edition = .rust2024,
    hygiene: HygieneId = 0,
    origins: edition.Origins = .{},
};

pub const HygieneId = u32;

pub const MToken = struct {
    tag: TokenTag,
    edition: edition.Edition = .rust2024,
    text: []const u8,
    hygiene: HygieneId = 0,
    location: u32 = 1,
};

pub fn skipFollowingItem(toks: []const MToken, start: usize) usize {
    var i = start;
    // Skip any chained outer attributes `#[...]`.
    while (i + 1 < toks.len and toks[i].tag == .pound and toks[i + 1].tag == .l_bracket) {
        i = (findMatchingDelim(toks, i + 1) orelse return toks.len) + 1;
    }
    // Only type contexts and turbofish introduce angle groups. A plain
    // comparison in a gated expression must not hide the next argument.
    // A gated struct field can contain a closure with comma-separated parameters.
    if (i + 2 < toks.len and toks[i].tag.isIdentLike() and toks[i + 1].tag == .colon and toks[i + 2].tag == .pipe) {
        i += 3;
        while (i < toks.len and toks[i].tag != .pipe) : (i += 1) {
            if (isCloseDelim(toks[i].tag)) return i;
            if (isOpenDelim(toks[i].tag)) i = findMatchingDelim(toks, i) orelse return toks.len;
        }
    }
    const conditional = i < toks.len and toks[i].tag == .kw_if;
    var signature = false;
    var in_where = false;
    var angles: usize = 0;
    while (i < toks.len) : (i += 1) {
        const tag = toks[i].tag;
        if (isCloseDelim(tag)) return i;
        if (tag == .semi) return i + 1;
        if (isOpenDelim(tag)) {
            const close = findMatchingDelim(toks, i) orelse return toks.len;
            if (tag == .l_brace and angles == 0) {
                if (!conditional or close + 1 >= toks.len or toks[close + 1].tag != .kw_else) return close + 1;
            }
            i = close;
            continue;
        }
        switch (tag) {
            .kw_fn, .kw_struct, .kw_enum, .kw_union, .kw_impl, .kw_trait, .kw_type => signature = true,
            .kw_where => in_where = true,
            .lt, .shl => {
                if (signature or in_where or angles != 0 or (i > start and toks[i - 1].tag == .colon_colon))
                    angles += if (tag == .shl) @as(usize, 2) else 1;
            },
            .gt => angles -|= 1,
            .shr => angles -|= 2,
            .comma => if (angles == 0 and !in_where) return i + 1,
            else => {},
        }
    }
    return toks.len;
}
pub fn lexToMTokens(a: Allocator, src: []const u8, context: Context) Allocator.Error![]const MToken {
    var lexed = try lexer.lex(a, src);
    defer lexed.deinit(a);
    return toMTokens(a, src, &lexed.tokens, context);
}

pub fn toMTokens(a: Allocator, src: []const u8, tokens: *const lexer.TokenList, context: Context) Allocator.Error![]const MToken {
    const n = if (tokens.len > 0) tokens.len - 1 else 0; // exclude .eof
    return tokenRange(a, src, tokens, context, 0, n);
}

pub fn tokenRange(a: Allocator, src: []const u8, tokens: *const lexer.TokenList, context: Context, start: usize, end: usize) Allocator.Error![]const MToken {
    const out = try a.alloc(MToken, end - start);
    const tags = tokens.items(.tag);
    const starts = tokens.items(.start);
    const lens = tokens.items(.len);
    var scanned: usize = 0;
    var line: u32 = 1;
    var column: u32 = 1;
    for (start..end) |i| {
        const word = src[starts[i] .. starts[i] + lens[i]];
        const is_line = std.mem.eql(u8, word, "line");
        if (is_line or std.mem.eql(u8, word, "column")) {
            // Count Unicode scalars in the original source, including trivia.
            const gap = src[scanned..starts[i]];
            const tail = if (std.mem.findScalarLast(u8, gap, '\n')) |last| blk: {
                line += @intCast(std.mem.countScalar(u8, gap, '\n'));
                column = 1;
                break :blk gap[last + 1 ..];
            } else gap;
            for (tail) |byte| column += @intFromBool(byte & 0xc0 != 0x80);
            scanned = starts[i];
        }
        out[i - start] = .{
            .tag = tags[i],
            .text = word,
            .location = if (is_line) line else column,
            .hygiene = context.hygiene,
            .edition = context.origins.at(starts[i], context.edition),
        };
    }
    return out;
}

pub fn renderTokens(gpa: Allocator, toks: []const MToken) Allocator.Error![]u8 {
    var track = Tracker{ .current = .rust2024, .origins = null };
    return renderRuns(gpa, &.{toks}, &track);
}

/// Track transitions in output byte coordinates. Re-lexing can join tokens,
/// so a token index in the macro stream would be unstable.
pub const Tracker = struct {
    current: edition.Edition,
    origins: ?*edition.Origins,

    pub fn mark(self: *Tracker, gpa: Allocator, offset: usize, next: edition.Edition) Allocator.Error!void {
        const origins = self.origins orelse return;
        if (next == self.current) return;
        try origins.record(gpa, offset, next);
        self.current = next;
    }
};

pub fn renderRuns(gpa: Allocator, runs: []const []const MToken, track: *Tracker) Allocator.Error![]u8 {
    var bytes: std.ArrayList(u8) = .empty;
    errdefer bytes.deinit(gpa);
    try appendRuns(gpa, &bytes, runs, track);
    return bytes.toOwnedSlice(gpa);
}

pub fn appendRuns(gpa: Allocator, bytes: *std.ArrayList(u8), runs: []const []const MToken, track: *Tracker) Allocator.Error!void {
    var prev: ?TokenTag = null;
    var total: usize = 0;
    for (runs) |run| for (run) |tok| {
        total += tok.text.len + @intFromBool(prev != null and needsSpaceBetween(prev.?, tok.tag));
        prev = tok.tag;
    };
    if (bytes.capacity == 0) try bytes.ensureTotalCapacityPrecise(gpa, total) else try bytes.ensureUnusedCapacity(gpa, total);
    prev = null;
    for (runs) |run| for (run) |tok| {
        if (prev != null and needsSpaceBetween(prev.?, tok.tag)) bytes.appendAssumeCapacity(' ');
        try track.mark(gpa, bytes.items.len, tok.edition);
        bytes.appendSliceAssumeCapacity(tok.text);
        prev = tok.tag;
    };
}

pub fn needsSpaceBetween(prev: TokenTag, next: TokenTag) bool {
    if ((prev == .bang and next == .eq) or (prev == .colon and next == .colon_colon)) return true;
    if (next == .comma or next == .semi or next == .r_paren or next == .r_bracket or next == .colon_colon or next == .dot or next == .question) return false;
    if (prev == .l_paren or prev == .l_bracket or prev == .colon_colon or prev == .dot or prev == .pound or prev == .bang) return false;
    if (next == .l_paren and (prev.isIdentLike() or prev == .kw_pub)) return false;
    return true;
}

pub inline fn isOpenDelim(tag: TokenTag) bool {
    return tag == .l_paren or tag == .l_bracket or tag == .l_brace;
}

pub inline fn isCloseDelim(tag: TokenTag) bool {
    return tag == .r_paren or tag == .r_bracket or tag == .r_brace;
}

pub inline fn matchingClose(open: TokenTag) TokenTag {
    return switch (open) {
        .l_paren => .r_paren,
        .l_bracket => .r_bracket,
        .l_brace => .r_brace,
        else => .eof,
    };
}

pub fn findMatchingDelim(toks: []const MToken, open_idx: usize) ?usize {
    if (open_idx >= toks.len or !isOpenDelim(toks[open_idx].tag)) return null;
    const open = toks[open_idx].tag;
    const close = matchingClose(open);
    var depth: u32 = 1;
    var i = open_idx + 1;
    while (i < toks.len and depth > 0) : (i += 1) {
        if (toks[i].tag == .eof) return null;
        if (toks[i].tag == open) {
            depth += 1;
        } else if (toks[i].tag == close) {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

pub inline fn tokEql(a: MToken, b: MToken) bool {
    return a.tag == b.tag and std.mem.eql(u8, a.text, b.text);
}
