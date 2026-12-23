//! One named Blaze data literal. Schemas choose the permitted values at each field.
const std = @import("std");
const lexer = @import("../syntax/lexer.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Reader = @This();

a: A,
bytes: S,
lexed: lexer.LexResult,
i: usize = 2,

pub fn start(a: A, bytes: S, kind: S, comptime wrong: anytype) !Reader {
    const lexed = try lexer.lex(a, bytes);
    const tags = lexed.tokens.items(.tag);
    if (lexed.invalid_count != 0 or lexed.doc_comment_count != 0 or tags[0] != .ident or !std.mem.eql(u8, lexed.slice(bytes, 0), kind) or tags[1] != .l_brace) return wrong;
    return .{ .a = a, .bytes = bytes, .lexed = lexed };
}

pub fn tag(r: *const Reader) lexer.TokenTag {
    return r.lexed.tokens.items(.tag)[r.i];
}

pub fn take(r: *Reader, t: lexer.TokenTag) bool {
    if (r.tag() != t) return false;
    if (t != .eof) r.i += 1;
    return true;
}

/// Also a word that only some places of the language reserve, as `default`.
pub fn name(r: *Reader) ?S {
    if (!r.tag().isIdentLike()) return null;
    r.i += 1;
    return r.lexed.slice(r.bytes, r.i - 1);
}

pub fn field(r: *Reader, comptime F: type, seen: *std.EnumArray(F, bool), why: ?*S) !?F {
    const word = r.name() orelse return null;
    const f = std.meta.stringToEnum(F, word) orelse {
        if (why) |out| {
            var names: std.ArrayList(u8) = .empty;
            try names.print(r.a, "unknown field '{s}', expected ", .{word});
            inline for (comptime std.meta.fieldNames(F), 0..) |item, i| {
                if (i != 0) try names.appendSlice(r.a, ", ");
                try names.appendSlice(r.a, item);
            }
            out.* = names.items;
        }
        return error.UnknownField;
    };
    if (seen.get(f)) return error.DuplicateField;
    seen.set(f, true);
    if (!r.take(.colon)) return error.ExpectedString;
    return f;
}

pub fn string(r: *Reader) !S {
    if (!r.take(.str_lit)) return error.ExpectedString;
    return lexer.unescapeStringLit(r.a, r.lexed.slice(r.bytes, r.i - 1), .str_lit);
}

/// A name before a colon, in quotes where it is no identifier.
pub fn key(r: *Reader) !S {
    const text = r.name() orelse try r.string();
    if (text.len == 0) return error.InvalidPackageName;
    for (text) |c| if (!std.ascii.isAlphanumeric(c) and c != '_' and c != '-') return error.InvalidPackageName;
    if (!r.take(.colon)) return error.ExpectedColon;
    return text;
}

pub fn strings(r: *Reader) ![]const S {
    if (!r.take(.l_bracket)) return error.ExpectedFeatureList;
    var list: std.ArrayList(S) = .empty;
    while (!r.take(.r_bracket)) {
        try list.append(r.a, try r.string());
        if (r.tag() != .r_bracket and !r.take(.comma)) return error.ExpectedComma;
    }
    return list.items;
}

pub fn comma(r: *Reader) !void {
    if (r.tag() != .r_brace and !r.take(.comma)) return error.ExpectedComma;
}

pub fn finish(r: *Reader, defaults: bool, comptime wrong: anytype) !void {
    if (!r.take(.dot_dot) and defaults) return error.ExpectedDefaults;
    if (!r.take(.r_brace) or !r.take(.eof)) return wrong;
}
