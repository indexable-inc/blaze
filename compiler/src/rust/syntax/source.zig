//! Adapt the common lexer. Its trivia gaps are the only places to look for
//! documentation: a comment in a literal or another comment is never an attr.
const std = @import("std");
const lexer = @import("lexer.zig");
const scan = @import("lex_scan.zig");
const ids = @import("../ids.zig");
const symbols = @import("../symbols.zig");
const tokens = @import("tokens.zig");
const paths = @import("../paths.zig");
const Tag = tokens.Tag;
const A = std.mem.Allocator;
const mem = std.mem;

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

    fn comments(
        c: *Columns,
        scratch: A,
        syms: *symbols.Symbols,
        bytes: []const u8,
        offset: usize,
        docs: Docs,
    ) A.Error!void {
        var it: Comments = .{ .bytes = bytes };
        while (it.next()) |x| switch (x.kind) {
            .plain => {},
            .open => c.put(offset + x.start, .invalid, try syms.intern(bytes[x.start..])),
            .outer, .inner => {
                const text: ids.Symbol = if (docs == .spelled)
                    try intern(scratch, syms, comment(bytes, x.start))
                else
                    .empty;
                c.put(offset + x.start, if (x.kind == .inner) .doc_inner else .doc_outer, text);
            },
        };
    }
};

/// The comments between two tokens.
const Comments = struct {
    bytes: []const u8,
    at: usize = 0,

    /// Nothing ends an open one.
    const Kind = enum { plain, outer, inner, open };

    fn next(c: *Comments) ?struct { start: usize, kind: Kind } {
        const start = c.at + (mem.findScalar(u8, c.bytes[c.at..], '/') orelse return null);
        const tail = c.bytes[start..];
        if (tail.len < 2) return null;
        const line = tail[1] == '/';
        c.at = if (line)
            start + (mem.findScalar(u8, tail, '\n') orelse tail.len)
        else
            scan.blockEnd(true, c.bytes, start + 2) orelse {
                c.at = c.bytes.len;
                return .{ .start = start, .kind = .open };
            };
        const inner = tail.len > 2 and tail[2] == '!';
        const plain = tail.len < 3 or
            (!inner and (tail[2] != tail[1] or (tail.len > 3 and tail[3] == tail[1]) or (!line and c.at == start + 4)));
        return .{ .start = start, .kind = if (plain) .plain else if (inner) .inner else .outer };
    }
};

/// Whether the tokens of doc comments get their text. A file has as much text in them as in all else, and hardly anyone
/// reads it.
pub const Docs = enum { spelled, unspelled };

/// The doc comment that starts at `start`, without its line end.
pub fn comment(bytes: []const u8, start: usize) []const u8 {
    const tail = bytes[start..];
    if (tail[1] != '/') return bytes[start .. scan.blockEnd(true, bytes, start + 2) orelse bytes.len];
    const end = mem.findScalar(u8, tail, '\n') orelse return tail;
    return tail[0 .. end - @intFromBool(tail[end - 1] == '\r')];
}

/// The symbol of a token's text. Rust reads `\r\n` in a file as `\n`; places keep counting the bytes of the file.
pub fn intern(scratch: A, syms: *symbols.Symbols, text: []const u8) A.Error!ids.Symbol {
    if (mem.find(u8, text, "\r\n") == null) return syms.intern(text);
    const own = try mem.replaceOwned(u8, scratch, text, "\r\n", "\n");
    defer scratch.free(own);
    return syms.intern(own);
}

// Repeated identifiers within one buffer need no shard lock. Store offsets
// into this buffer only, and verify every candidate against the full spelling.
const Recent = struct {
    const Entry = struct { start: u32, len: u32, symbol: ids.Symbol };
    entries: [512]Entry = undefined,
    occupied: std.StaticBitSet(512) = .empty,

    fn intern(
        self: *Recent,
        scratch: A,
        syms: *symbols.Symbols,
        bytes: []const u8,
        start: u32,
        len: u32,
    ) A.Error!ids.Symbol {
        const spelling = bytes[start..][0..len];
        if (len == 0 or len > 64) return @import("source.zig").intern(scratch, syms, spelling);
        const slot = (len * 31 + @as(u32, spelling[0]) * 17 + spelling[len - 1]) & 511;
        const entry = &self.entries[slot];
        if (self.occupied.isSet(slot) and entry.len == len and mem.eql(u8, spelling, bytes[entry.start..][0..len])) {
            return entry.symbol;
        }
        const symbol = try @import("source.zig").intern(scratch, syms, spelling);
        entry.* = .{ .start = start, .len = len, .symbol = symbol };
        self.occupied.set(slot);
        return symbol;
    }
};

pub fn lex(
    a: A,
    syms: *symbols.Symbols,
    bytes: []const u8,
    edition: ids.Edition,
) (A.Error || error{SourceTooLarge})!tokens.Tokens {
    return lexBuffer(a, a, syms, bytes, edition, .spelled, false);
}

pub const File = struct {
    path: []const u8,
    bytes: []const u8,
    edition: ids.Edition,
    docs: Docs = .spelled,
};

/// The columns live in `keep`, written once. `scratch` holds the raw tokens.
pub fn lexInto(
    keep: A,
    scratch: A,
    syms: *symbols.Symbols,
    file: File,
) (A.Error || error{SourceTooLarge})!tokens.Tokens {
    return lexBuffer(keep, scratch, syms, file.bytes, file.edition, file.docs, paths.isBlazeFile(file.path));
}

fn lexBuffer(
    keep: A,
    scratch: A,
    syms: *symbols.Symbols,
    bytes: []const u8,
    edition: ids.Edition,
    docs: Docs,
    blaze_file: bool,
) (A.Error || error{SourceTooLarge})!tokens.Tokens {
    if (bytes.len >= std.math.maxInt(u32)) return error.SourceTooLarge;
    var result = try lexer.lex(scratch, bytes);
    defer result.deinit(scratch);
    const tags = result.tokens.items(.tag);
    const starts = result.tokens.items(.start);
    const lens = result.tokens.items(.len);
    // At most one split per float and one unterminated block comment.
    const cap = tags.len + result.doc_comment_count + mem.countScalar(lexer.TokenTag, tags, .float_lit) + 1;
    var c: Columns = .{
        .tags = try scratch.alloc(Tag, cap),
        .text = try scratch.alloc(ids.Symbol, cap),
        .starts = try scratch.alloc(u32, cap),
    };
    defer scratch.free(c.starts);
    var end: usize = if (mem.startsWith(u8, bytes, "\xef\xbb\xbf")) 3 else 0;
    if (mem.startsWith(u8, bytes[end..starts[0]], "#!")) {
        end += mem.findScalar(u8, bytes[end..], '\n') orelse bytes.len - end;
    }

    var recent: Recent = .{};
    for (tags, starts, lens) |tag, start, len| {
        if (start > end + 1) try c.comments(scratch, syms, bytes[end..start], end, docs);
        end = start + len;
        const raw = bytes[start..end];
        // A tuple field followed by a spaced method call lexes as ". 0.".
        if (tag == .float_lit and raw[len - 1] == '.' and c.n > 0 and c.tags[c.n - 1] == .dot) {
            c.put(start, .int_lit, try syms.intern(raw[0 .. len - 1]));
            c.put(end - 1, .dot, .empty);
            continue;
        }
        const text: ids.Symbol = if (@backingInt(tag) >= @backingInt(lexer.TokenTag.kw_as) and
            @backingInt(tag) <= @backingInt(lexer.TokenTag.kw_gen))
            symbols.keyword(tag)
        else if (tag == .raw_ident)
            try syms.intern(raw[2..])
        else if (tag != .eof and @backingInt(tag) < @backingInt(lexer.TokenTag.kw_as))
            try recent.intern(scratch, syms, bytes, start, len)
        else
            .empty;
        c.put(start, @fromBackingInt(@backingInt(tag)), text);
    }
    const near = try keep.create(@import("../../store/near.zig").Near);
    near.* = try .of(keep, c.starts[0..c.n]);
    const out: tokens.Tokens = .{
        .symbols = syms,
        .tags = c.tags[0..c.n],
        .text = .{ .all = c.text[0..c.n] },
        .starts = near,
        .edition = edition,
        .origin = .{ .file = .{ .blaze_file = blaze_file } },
    };
    return out;
}

/// Two files with one digest give the same tokens, which touch each other in the same places. Only where the tokens
/// stand can differ. Null for a file that no crate can have.
pub fn digest(scratch: A, bytes: []const u8) A.Error!?[32]u8 {
    if (bytes.len >= std.math.maxInt(u32)) return null;
    var result = try lexer.lex(scratch, bytes);
    defer result.deinit(scratch);
    var h = std.crypto.hash.Blake3.init(.{});
    var end: usize = 0;
    for (result.tokens.items(.tag), result.tokens.items(.start), result.tokens.items(.len), 0..) |tag, start, len, i| {
        // As `lexInto`, which looks at the first gap after the mark and the `#!` line.
        if (i == 0) {
            if (mem.startsWith(u8, bytes, "\xef\xbb\xbf")) end = 3;
            if (mem.startsWith(u8, bytes[end..start], "#!")) {
                end += mem.findScalar(u8, bytes[end..], '\n') orelse bytes.len - end;
            }
        }
        var it: Comments = .{ .bytes = bytes[end..start] };
        while (it.next()) |x| switch (x.kind) {
            .plain => {},
            .open => return null,
            .outer, .inner => {
                const text = comment(it.bytes, x.start);
                h.update(&.{ 1, @backingInt(x.kind) });
                h.update(mem.asBytes(&@as(u32, @intCast(text.len))));
                h.update(text);
            },
        };
        const Row = extern struct { len: u32, tag: u16, touches: u16 };
        h.update(&.{0});
        h.update(mem.asBytes(&Row{
            .len = len,
            .tag = @backingInt(tag),
            .touches = @intFromBool(i != 0 and start == end),
        }));
        h.update(bytes[start..][0..len]);
        end = start + len;
    }
    var out: [32]u8 = undefined;
    h.final(&out);
    return out;
}

test "rust.syntax the digest of a file tells its tokens and nothing else" {
    const t = std.testing;
    const same = [_][]const []const u8{
        &.{
            "fn f() { a += 1. }\n",
            "// one\nfn  f() {\n/* /** x */ */ a += 1. }\n// end",
            "\xef\xbb\xbffn f() { a //// four\n += 1. /**/ } ",
            "#!/bin/x\nfn f() { a /*** three */ += 1. }\r\n",
        },
        &.{ "/// doc\nfn f() {}", "\n\n/// doc\n// plain\nfn f() {}", "/// doc\r\nfn f() {}" },
    };
    for (same) |list| {
        for (list) |x| try t.expectEqual((try digest(t.allocator, list[0])).?, (try digest(t.allocator, x)).?);
    }
    const all = [_][]const u8{
        "a",              "b",        "a a",      "aa",              "a + = b",       "a += b", "a +/**/= b",
        "/// a\na",       "/// b\na", "//! a\na", "/** a */a",       "a /// a",       "r#a",    "\"a\"",
        "b\"a\"",         "'a",       "'a'",      "/// a\n/// a\na", "/// a/// a\na", "// a\n", "#![a]",
        "#!/a\n#![a]\na", "x.0.1",    "x.0. 1",
    };
    // `+ =` and `+/**/=` are the same two tokens.
    for (all, 0..) |x, i| {
        for (all[0..i]) |y| {
            const equal = mem.eql(u8, x, "a +/**/= b") and mem.eql(u8, y, "a + = b");
            try t.expectEqual(equal, mem.eql(u8, &(try digest(t.allocator, x)).?, &(try digest(t.allocator, y)).?));
        }
    }
    try t.expectEqual(null, try digest(t.allocator, "a /* b"));
    try t.expectEqual(null, try digest(t.allocator, "a /* /* b */"));
}

test "rust.syntax source recovers docs and preserves spelling" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const s = try a.create(symbols.Symbols);
    try s.init(a);
    defer s.deinit();
    const src =
        "\xef\xbb\xbf#!/usr/bin/env x\n//! inner\r\n//// not doc\n/**/ /*** */ /* /// */ /** a /* b */ */ r#fn 'a fn \"///\" .0.1 .0. x /*";
    const ts = try lex(a, s, src, .rust2021);
    try t.expectEqualSlices(
        Tag,
        &.{
            .doc_inner, .doc_outer, .raw_ident, .lifetime, .kw_fn, .str_lit, .dot, .float_lit, .dot,
            .int_lit,   .dot,       .ident,     .invalid,  .eof,
        },
        ts.tags,
    );
    try t.expectEqualStrings("//! inner", s.get(ts.text.at(0)));
    try t.expectEqualStrings("/** a /* b */ */", s.get(ts.text.at(1)));
    try t.expectEqual(ts.text.at(2), ts.text.at(4));
    try t.expectEqualStrings("'a", s.get(ts.text.at(3)));
    try t.expectEqual(src.len, ts.starts.?.at(ts.tags.len - 1));

    const long = &@as([70]u8, @splat('x'));
    const windows = "/** a\r\n b */\"a\r\nb\\r\" r#\"" ++ long ++ "\r\n\"# b";
    const read = try lex(a, s, windows, .rust2021);
    for ([_][]const u8{ "/** a\n b */", "\"a\nb\\r\"", "r#\"" ++ long ++ "\n\"#", "b" }, 0..) |want, i| {
        try t.expectEqualStrings(want, s.get(read.text.at(i)));
    }
    try t.expectEqual(windows.len - 1, read.starts.?.at(3));
}
