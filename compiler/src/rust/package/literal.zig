//! The fields of one Blaze record that is read as data, as in a call: `name: "blaze", uses: ( png: "0.18.2" )`.
//! The name of the file gives the type, so nothing stands around them. Schemas choose the permitted values at each
//! field. An omitted field has its default.
const std = @import("std");
const lexer = @import("../syntax/lexer.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Reader = @This();

a: A,
bytes: S,
lexed: lexer.LexResult,
i: usize = 0,
/// Where the reason goes that an error name alone does not say.
why: ?*S,

pub fn start(a: A, bytes: S, why: ?*S) !Reader {
    const lexed = try lexer.lex(a, bytes);
    const tags = lexed.tokens.items(.tag);
    if (lexed.invalid_count != 0 or lexed.doc_comment_count != 0) return error.ExpectedRecord;
    // The first word is a field, or there is none.
    if (tags[0] != .eof and tags[1] != .colon) {
        if (why) |out| {
            out.* = "write only the fields, as in a call: name: \"value\", with no type and no bracket around them";
        }
        return error.ExpectedRecord;
    }
    return .{ .a = a, .bytes = bytes, .lexed = lexed, .why = why };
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

pub fn field(r: *Reader, comptime F: type, seen: *std.EnumArray(F, bool)) !?F {
    const word = r.name() orelse return null;
    const f = std.meta.stringToEnum(F, word) orelse {
        if (r.why) |out| {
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
    if (r.tag() != .r_paren and r.tag() != .eof and !r.take(.comma)) return error.ExpectedComma;
}

/// The start of a record inside of another.
pub fn open(r: *Reader) !void {
    if (r.take(.l_paren)) return;
    if (r.tag() == .l_brace) {
        if (r.why) |out| {
            out.* = "write a record in ( ): { } holds code";
        }
    }
    return error.ExpectedRecord;
}

/// After the last field of a record.
pub fn close(r: *Reader) !void {
    if (!r.take(.r_paren)) return r.ended(error.ExpectedEndOfRecord);
}

/// After the last field of the file.
pub fn finish(r: *Reader) !void {
    if (!r.take(.eof)) return r.ended(error.ExpectedEndOfFile);
}

fn ended(r: *Reader, comptime wrong: anytype) @TypeOf(wrong) {
    if (r.tag() == .dot_dot) {
        if (r.why) |out| {
            out.* = "remove `..`: an omitted field has its default";
        }
    }
    return wrong;
}
