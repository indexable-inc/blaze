//! Zig names to Blaze names: types and variants in `PascalCase`, functions, locals and
//! fields in `snake_case`, constants in `UPPER_CASE`.
const std = @import("std");
const A = std.mem.Allocator;
const ascii = std.ascii;
const mem = std.mem;

fn bare(name: []const u8) []const u8 {
    return if (mem.startsWith(u8, name, "@\"")) name[2 .. name.len - 1] else name;
}

pub fn pascal(a: A, raw: []const u8) A.Error![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    var up = true;
    for (bare(raw)) |c| {
        if (!ascii.isAlphanumeric(c)) {
            // `a_1` and `a1` must stay apart, so must `x1_2` and `x12`.
            up = true;
            continue;
        }
        if (up and ascii.isDigit(c) and out.items.len != 0 and ascii.isDigit(out.items[out.items.len - 1])) {
            try out.append(a, '_');
        }
        try out.append(a, if (up) ascii.toUpper(c) else c);
        up = false;
    }
    if (out.items.len == 0 or ascii.isDigit(out.items[0])) try out.insert(a, 0, 'V');
    if (mem.eql(u8, out.items, "Self")) try out.append(a, '_');
    return out.items;
}

pub fn snake(a: A, raw: []const u8) A.Error![]const u8 {
    const name = bare(raw);
    var out: std.ArrayList(u8) = .empty;
    for (name, 0..) |c, i| {
        if (ascii.isUpper(c)) {
            const after_lower = i > 0 and (ascii.isLower(name[i - 1]) or ascii.isDigit(name[i - 1]));
            const starts_word = i > 0 and
                ascii.isUpper(name[i - 1]) and
                i + 1 < name.len and
                ascii.isLower(name[i + 1]);
            if (after_lower or starts_word) try out.append(a, '_');
            try out.append(a, ascii.toLower(c));
        } else try out.append(a, if (ascii.isAlphanumeric(c)) c else '_');
    }
    if (out.items.len == 0 or ascii.isDigit(out.items[0])) try out.insert(a, 0, '_');
    return keyword(a, out.items);
}

pub fn upper(a: A, raw: []const u8) A.Error![]const u8 {
    const low = try snake(a, raw);
    const start = if (mem.startsWith(u8, low, "r#")) low[2..] else low;
    const out = try a.dupe(u8, start);
    for (out) |*c| c.* = ascii.toUpper(c.*);
    return out;
}

const keywords = std.StaticStringMap(void).initComptime(.{
    .{"abstract"}, .{"as"},       .{"async"},    .{"await"},   .{"become"},   .{"box"},    .{"break"},
    .{"const"},    .{"continue"}, .{"do"},       .{"dyn"},     .{"else"},     .{"enum"},   .{"extern"},
    .{"false"},    .{"final"},    .{"fn"},       .{"for"},     .{"gen"},      .{"if"},     .{"impl"},
    .{"in"},       .{"let"},      .{"loop"},     .{"macro"},   .{"match"},    .{"mod"},    .{"move"},
    .{"mut"},      .{"override"}, .{"priv"},     .{"pub"},     .{"ref"},      .{"return"}, .{"static"},
    .{"struct"},   .{"trait"},    .{"true"},     .{"try"},     .{"type"},     .{"typeof"}, .{"unsafe"},
    .{"unsized"},  .{"use"},      .{"using"},    .{"virtual"}, .{"where"},    .{"while"},  .{"with"},
    .{"yield"},    .{"uniq"},     .{"comptime"}, .{"defer"},   .{"errdefer"}, .{"region"}, .{"is"},
    .{"requires"}, .{"ensures"},
});

fn keyword(a: A, name: []const u8) A.Error![]const u8 {
    // No raw form exists for these four.
    for ([_][]const u8{ "self", "super", "crate", "Self" }) |word| {
        if (mem.eql(u8, name, word)) return std.fmt.allocPrint(a, "{s}_", .{name});
    }
    return if (keywords.has(name)) std.fmt.allocPrint(a, "r#{s}", .{name}) else name;
}

test "to_blaze names" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const eq = std.testing.expectEqualStrings;
    for ([_][4][]const u8{
        .{ "l_paren", "LParen", "l_paren", "L_PAREN" },
        .{ "readLEB", "ReadLEB", "read_leb", "READ_LEB" },
        .{ "@\"type\"", "Type", "r#type", "TYPE" },
        .{ "HTTPServer", "HTTPServer", "http_server", "HTTP_SERVER" },
        .{ "x1_2", "X1_2", "x1_2", "X1_2" },
        .{ "@\"0\"", "V0", "_0", "_0" },
        .{ "self", "Self_", "self_", "SELF_" },
    }) |row| {
        try eq(row[1], try pascal(a, row[0]));
        try eq(row[2], try snake(a, row[0]));
        try eq(row[3], try upper(a, row[0]));
    }
}
