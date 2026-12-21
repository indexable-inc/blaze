//! Expand paste groups in an invocation body. All scratch belongs to the transform arena.
const std = @import("std");
const lang = @import("../mod.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Buffer = std.ArrayList(u8);
const Modifier = enum { lower, upper, snake, camel };

fn convert(a: A, part: S, modifier: Modifier) !S {
    var result: Buffer = .empty;
    var previous: u8 = '_';
    for (part) |c| {
        switch (modifier) {
            .lower => try result.append(a, std.ascii.toLower(c)),
            .upper => try result.append(a, std.ascii.toUpper(c)),
            .snake => {
                if (previous != '_' and std.ascii.isUpper(c)) try result.append(a, '_');
                try result.append(a, std.ascii.toLower(c));
            },
            .camel => if (c != '_') {
                try result.append(a, if (previous == '_') std.ascii.toUpper(c) else if (std.ascii.isUpper(previous)) std.ascii.toLower(c) else c);
            },
        }
        previous = c;
    }
    return result.items;
}

fn segment(a: A, text: S) !?S {
    if (std.mem.findScalar(u8, text, '"')) |open| {
        if (open != 0 and text[0] != 'r') return null;
        const hashes = if (open == 0) 0 else open - 1;
        if (text.len < open + 2 + hashes) return null;
        const close = text.len - hashes - 1;
        if (text[close] != '"') return null;
        const result = try a.dupe(u8, text[open + 1 .. close]);
        for (result) |*c| {
            if (c.* == '-') c.* = '_';
            if (!std.ascii.isAlphanumeric(c.*) and c.* != '_') return null;
        }
        return result;
    }
    const numeric = std.ascii.isDigit(text[0]);
    for (text) |c| {
        if (c != '_' and !(if (numeric) std.ascii.isDigit(c) else std.ascii.isAlphanumeric(c))) return null;
    }
    return text;
}

fn appendWord(a: A, output: *Buffer, tokens: []const lang.Token, remaining: *usize) !bool {
    const start = output.items.len;
    var i: usize = 0;
    while (i < tokens.len) {
        if (i + 2 < tokens.len and tokens[i].is("r") and tokens[i + 1].is("#") and tokens[i].end == tokens[i + 1].start and tokens[i + 1].end == tokens[i + 2].start and lang.isIdentStart(tokens[i + 2].text[0])) i += 2;
        var part = try segment(a, tokens[i].text) orelse return false;
        i += 1;
        while (i + 1 < tokens.len and tokens[i].is(":")) : (i += 2) {
            // Bound all intermediate copies even for long modifier chains.
            if (remaining.* < part.len) return false;
            remaining.* -= part.len;
            part = try convert(a, part, std.meta.stringToEnum(Modifier, tokens[i + 1].text) orelse return false);
        }
        try output.appendSlice(a, part);
    }
    return output.items.len > start and lang.isIdentStart(output.items[start]);
}

pub fn expand(a: A, body: S) error{OutOfMemory}!?S {
    const tokens = lang.tokenize(a, body) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    };
    var output: Buffer = .empty;
    var copied: usize = 0;
    var i: usize = 0;
    var remaining = body.len *| 16;
    while (i < tokens.len) : (i += 1) {
        const token = tokens[i];
        if (token.is("$") or (token.is("crate") and i + 1 < tokens.len and tokens[i + 1].is("::"))) return null;
        if (!token.is("[")) continue;
        // Attribute strings have their own concatenation rules.
        if (i > 0 and tokens[i - 1].is("#")) return null;
        if (i + 1 >= tokens.len or !tokens[i + 1].is("<")) continue;
        var j = i + 2;
        while (j < tokens.len and !tokens[j].is("]")) j += 1;
        if (j == tokens.len or !tokens[j - 1].is(">")) return null;
        try output.appendSlice(a, body[copied..token.start]);
        if (token.start > 0 and lang.isIdentCont(body[token.start - 1])) try output.append(a, ' ');
        if (!try appendWord(a, &output, tokens[i + 2 .. j - 1], &remaining)) return null;
        copied = tokens[j].end;
        if (copied < body.len and (lang.isIdentCont(body[copied]) or body[copied] == '[')) try output.append(a, ' ');
        i = j;
    }
    if (copied == 0) return body;
    try output.appendSlice(a, body[copied..]);
    return output.items;
}

test "paste chains modifiers and preserves literals and comments" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const actual = try expand(arena.allocator(), "fn [<get_ FooBar:snake>]() { /* [<a>] */ [<FOO:lower _ hi:upper _ foo_bar:camel 42>](\"[<literal>]\"); }");
    try std.testing.expectEqualStrings("fn get_foo_bar() { /* [<a>] */ foo_HI_FooBar42(\"[<literal>]\"); }", actual orelse return error.TestUnexpectedResult);
    try std.testing.expectEqualStrings("FOO_BAR", (try expand(arena.allocator(), "[<FooBar:snake:upper>]")) orelse return error.TestUnexpectedResult);
}

test "paste declines entire body on malformed or hygiene-sensitive group" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    for ([_]S{ "[<x>] [<a:b>]", "[<123 foo>]", "[<>]", "[<foo {a}>]", "$crate::[<a>]", "crate::[<a>]", "#[doc = \"foo\"]" }) |body| {
        try std.testing.expect(try expand(arena.allocator(), body) == null);
    }
}
