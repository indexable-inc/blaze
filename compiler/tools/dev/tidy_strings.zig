//! A string that a file says again and again is one thing, and has one name. Which name takes a reader: `strings` finds
//! them and `name` puts the given one in place of each.
const std = @import("std");
const edits = @import("tidy_edits.zig");
const names = @import("tidy_names.zig");
const Allocator = std.mem.Allocator;
const Edits = edits.Edits;
const File = edits.File;
const Node = edits.Node;
const Token = edits.Token;
const S = []const u8;

/// So often outside of tests, a string should have a name.
pub const uses_min = 4;
/// Shorter ones, with their quotes, say more than a name would.
const length_min = 5;

/// Builtins that want a literal, or whose string is the name of a field or a declaration.
const literal_only = std.StaticStringMap(void).initComptime(.{
    .{"@import"},   .{"@embedFile"}, .{"@field"},    .{"@fieldParentPtr"}, .{"@FieldType"},
    .{"@hasField"}, .{"@hasDecl"},   .{"@offsetOf"}, .{"@bitOffsetOf"},    .{"@extern"},
});

/// The strings that could be names: not where Zig wants the literal itself, nor a declaration that names one.
fn places(a: Allocator, f: File) ![]const Token {
    var fixed: std.DynamicBitSetUnmanaged = try .initEmpty(a, f.tree.tokens.len);
    for (0..f.count()) |i| {
        const node = File.at(i);
        const literal = switch (f.tree.nodeTag(node)) {
            .test_decl, .asm_simple, .@"asm", .asm_output, .asm_input => true,
            .builtin_call, .builtin_call_two, .builtin_call_two_comma, .builtin_call_comma => literal: {
                break :literal literal_only.has(f.slice(f.tree.nodeMainToken(node)));
            },
            else => false,
        };
        if (literal) fixed.setRangeValue(.{ .start = f.firstOf(node), .end = f.lastOf(node) + 1 }, true);
    }
    for (try names.known(a, f)) |k| {
        const value = f.lastOf(k.node);
        if (f.tagOf(value) == .string_literal and f.tagOf(value - 1) == .equal) fixed.set(value);
    }
    var out: std.ArrayList(Token) = .empty;
    for (1..f.tree.tokens.len) |i| {
        const token: Token = @intCast(i);
        if (f.tagOf(token) != .string_literal or fixed.isSet(i) or f.tagOf(token - 1) == .keyword_extern) continue;
        try out.append(a, token);
    }
    return out.items;
}

pub const Repeated = struct { text: S, count: usize };

/// Whether the string has a meaning of its own. A format such as `"{s}: {d}"` has none beside its arguments.
fn isWord(text: S) bool {
    var letters: usize = 0;
    var held = false;
    for (text, 0..) |c, i| switch (c) {
        '{' => held = true,
        '}' => held = false,
        else => letters += @intFromBool(!held and std.ascii.isAlphabetic(c) and text[i - 1] != '\\'),
    };
    return letters >= 3;
}

pub fn repeated(a: Allocator, f: File) ![]const Repeated {
    var counts: std.array_hash_map.String(usize) = .empty;
    for (try places(a, f)) |token| {
        const text = f.slice(token);
        if (text.len < length_min or !isWord(text)) continue;
        const slot = try counts.getOrPutValue(a, text, 0);
        slot.value_ptr.* += 1;
    }
    var out: std.ArrayList(Repeated) = .empty;
    for (counts.keys(), counts.values()) |text, count| {
        if (count >= uses_min) try out.append(a, .{ .text = text, .count = count });
    }
    return out.items;
}

/// Gives the string a name at the top of the file, or uses the one that stands there, and puts it in place of each.
pub fn name(e: *Edits, f: File, literal: S, word: S) !usize {
    const all = try names.known(e.a, f);
    const old = for (all) |k| {
        if (std.mem.eql(u8, k.name, word)) break k;
    } else null;
    if (old) |k| {
        if (!std.mem.eql(u8, k.value, literal)) return error.NameTaken;
    } else {
        if (!std.zig.isValidId(word) or names.taken(f, word)) return error.NameTaken;
        const top = names.header(f, true) orelse return error.NoHeader;
        // They are a group of their own.
        const lines = if (top.strings) "\n" else "\n\n";
        try e.insert(top.end, try std.fmt.allocPrint(e.a, "{s}const {s} = {s};", .{ lines, word, literal }));
    }
    var count: usize = 0;
    for (try places(e.a, f)) |token| {
        if (!std.mem.eql(u8, f.slice(token), literal)) continue;
        try e.replace(f.startOf(token), f.endOf(token), word);
        count += 1;
    }
    return count;
}
