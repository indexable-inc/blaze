//! Adapt the common lexer. Its trivia gaps are the only places to look for
//! documentation: a comment in a literal or another comment is never an attr.
const std = @import("std");
const lexer = @import("lexer.zig");
const scan = @import("lex_scan.zig");
const ids = @import("../ids.zig");
const symbols = @import("../symbols.zig");
const tokens = @import("tokens.zig");
const Tag = tokens.Tag;
const A = std.mem.Allocator;

const Columns = struct {
    tags: []Tag,
    text: []ids.Symbol,
    starts: []u32,
    n: usize = 0,

    fn put(c: *Columns, offset: usize, tag: Tag, symbol: ids.Symbol) void {
        c.tags[c.n] = tag;
        c.text[c.n] = symbol;
        c.starts[c.n] = @intCast(offset);
        c.n += 1;
    }

    fn comments(c: *Columns, syms: *symbols.Symbols, bytes: []const u8, offset: usize, docs: Docs) A.Error!void {
        var i: usize = 0;
        while (std.mem.findScalar(u8, bytes[i..], '/')) |delta| {
            i += delta;
            const start = i;
            const tail = bytes[start..];
            if (tail.len < 2) return;
            const line = tail[1] == '/';
            i = if (line)
                start + (std.mem.findScalar(u8, tail, '\n') orelse tail.len)
            else
                scan.blockEnd(true, bytes, i + 2) orelse {
                    c.put(offset + start, .invalid, try syms.intern(tail));
                    return;
                };
            if (tail.len < 3) continue;
            const inner = tail[2] == '!';
            if (!inner and (tail[2] != tail[1] or (tail.len > 3 and tail[3] == tail[1]) or (!line and i == start + 4))) continue;
            const text: ids.Symbol = if (docs == .spelled) try syms.intern(comment(bytes, start)) else .empty;
            c.put(offset + start, if (inner) .doc_inner else .doc_outer, text);
        }
    }
};

/// Whether the tokens of doc comments get their text. A file has as much text in them as in all else, and hardly anyone
/// reads it.
pub const Docs = enum { spelled, unspelled };

/// The doc comment that starts at `start`, without its line end.
pub fn comment(bytes: []const u8, start: usize) []const u8 {
    const tail = bytes[start..];
    if (tail[1] != '/') return bytes[start .. scan.blockEnd(true, bytes, start + 2) orelse bytes.len];
    const end = std.mem.findScalar(u8, tail, '\n') orelse return tail;
    return tail[0 .. end - @intFromBool(tail[end - 1] == '\r')];
}

// Repeated identifiers within one buffer need no shard lock. Store offsets
// into this buffer only, and verify every candidate against the full spelling.
const Recent = struct {
    const Entry = struct { start: u32, len: u32, symbol: ids.Symbol };
    entries: [512]Entry = undefined,
    occupied: std.StaticBitSet(512) = .empty,

    fn intern(self: *Recent, syms: *symbols.Symbols, bytes: []const u8, start: u32, len: u32) A.Error!ids.Symbol {
        const spelling = bytes[start..][0..len];
        if (len == 0 or len > 64) return syms.intern(spelling);
        const slot = (len * 31 + @as(u32, spelling[0]) * 17 + spelling[len - 1]) & 511;
        const entry = &self.entries[slot];
        if (self.occupied.isSet(slot) and entry.len == len and std.mem.eql(u8, spelling, bytes[entry.start..][0..len])) return entry.symbol;
        const symbol = try syms.intern(spelling);
        entry.* = .{ .start = start, .len = len, .symbol = symbol };
        self.occupied.set(slot);
        return symbol;
    }
};

pub fn lex(a: A, syms: *symbols.Symbols, bytes: []const u8, edition: ids.Edition) (A.Error || error{SourceTooLarge})!tokens.Tokens {
    return lexInto(a, a, syms, bytes, edition, .spelled);
}

/// The columns live in `keep`, written once. `scratch` holds the raw tokens.
pub fn lexInto(keep: A, scratch: A, syms: *symbols.Symbols, bytes: []const u8, edition: ids.Edition, docs: Docs) (A.Error || error{SourceTooLarge})!tokens.Tokens {
    if (bytes.len >= std.math.maxInt(u32)) return error.SourceTooLarge;
    var result = try lexer.lex(scratch, bytes);
    defer result.deinit(scratch);
    const tags = result.tokens.items(.tag);
    const starts = result.tokens.items(.start);
    const lens = result.tokens.items(.len);
    // At most one split per float and one unterminated block comment.
    const cap = tags.len + result.doc_comment_count + std.mem.countScalar(lexer.TokenTag, tags, .float_lit) + 1;
    var c: Columns = .{
        .tags = try scratch.alloc(Tag, cap),
        .text = try scratch.alloc(ids.Symbol, cap),
        .starts = try scratch.alloc(u32, cap),
    };
    defer scratch.free(c.starts);
    var end: usize = if (std.mem.startsWith(u8, bytes, "\xef\xbb\xbf")) 3 else 0;
    if (std.mem.startsWith(u8, bytes[end..starts[0]], "#!")) {
        end += std.mem.findScalar(u8, bytes[end..], '\n') orelse bytes.len - end;
    }

    var recent: Recent = .{};
    for (tags, starts, lens) |tag, start, len| {
        if (start > end + 1) try c.comments(syms, bytes[end..start], end, docs);
        end = start + len;
        const raw = bytes[start..end];
        // A tuple field followed by a spaced method call lexes as ". 0.".
        if (tag == .float_lit and raw[len - 1] == '.' and c.n > 0 and c.tags[c.n - 1] == .dot) {
            c.put(start, .int_lit, try syms.intern(raw[0 .. len - 1]));
            c.put(end - 1, .dot, .empty);
            continue;
        }
        const text: ids.Symbol = if (@backingInt(tag) >= @backingInt(lexer.TokenTag.kw_as) and @backingInt(tag) <= @backingInt(lexer.TokenTag.kw_gen))
            symbols.keyword(tag)
        else if (tag == .raw_ident)
            try syms.intern(raw[2..])
        else if (tag != .eof and @backingInt(tag) < @backingInt(lexer.TokenTag.kw_as))
            try recent.intern(syms, bytes, start, len)
        else
            .empty;
        c.put(start, @fromBackingInt(@backingInt(tag)), text);
    }
    return .{ .tags = c.tags[0..c.n], .text = .{ .all = c.text[0..c.n] }, .starts = try .of(keep, c.starts[0..c.n]), .edition = edition };
}

test "rust.syntax source recovers docs and preserves spelling" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const s = try a.create(symbols.Symbols);
    try s.init(a);
    defer s.deinit();
    const src = "\xef\xbb\xbf#!/usr/bin/env x\n//! inner\r\n//// not doc\n/**/ /*** */ /* /// */ /** a /* b */ */ r#fn 'a fn \"///\" .0.1 .0. x /*";
    const ts = try lex(a, s, src, .rust2021);
    try t.expectEqualSlices(Tag, &.{ .doc_inner, .doc_outer, .raw_ident, .lifetime, .kw_fn, .str_lit, .dot, .float_lit, .dot, .int_lit, .dot, .ident, .invalid, .eof }, ts.tags);
    try t.expectEqualStrings("//! inner", s.get(ts.text.at(0)));
    try t.expectEqualStrings("/** a /* b */ */", s.get(ts.text.at(1)));
    try t.expectEqual(ts.text.at(2), ts.text.at(4));
    try t.expectEqualStrings("'a", s.get(ts.text.at(3)));
    try t.expectEqual(src.len, ts.starts.?.at(ts.tags.len - 1));
}
