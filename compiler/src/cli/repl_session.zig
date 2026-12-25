//! Replay only whole items and literal bindings.
const std = @import("std");
const Symbols = @import("../rust/symbols.zig").Symbols;
const A = std.mem.Allocator;
const S = []const u8;
const Tag = @import("../rust/syntax/tokens.zig").Tag;
const mem = std.mem;

fn oneOf(tag: Tag, list: []const Tag) bool {
    return mem.indexOfScalar(Tag, list, tag) != null;
}

/// Null for an expression. `BrokenReplItem` is one that the parser refuses, so a check of it says where and why.
pub fn declaration(a: A, text: S) !?S {
    // Shebangs disappear only at file scope.
    if (mem.startsWith(u8, text, "#!") or mem.startsWith(u8, text, "\xef\xbb\xbf")) return error.UnsupportedCellHeader;
    var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch.deinit();
    const temp = scratch.allocator();
    const symbols = try temp.create(Symbols);
    try symbols.init(temp);
    defer symbols.deinit();
    const tokens = try @import("../rust/syntax/source.zig").lex(
        temp,
        symbols,
        text,
        @import("../rust/live_source.zig").edition,
    );
    const tags = tokens.tags[0 .. tokens.tags.len - 1];
    if (tags.len == 0) return null;
    if (tags.len >= 2 and tags[1] == .l_brace and oneOf(tags[0], &.{ .kw_async, .kw_const, .kw_unsafe })) return null;
    if (tags[0] == .kw_let) {
        // A binding followed by another statement belongs to this run only.
        var depth: usize = 0;
        for (tags[0 .. tags.len - 1]) |tag| {
            if (tag == .semi and depth == 0) return null;
            if (oneOf(tag, &.{ .l_brace, .l_bracket, .l_paren })) depth += 1;
            if (oneOf(tag, &.{ .r_brace, .r_bracket, .r_paren })) depth -|= 1;
        }
        if (tags.len < 4 or tags[1] != .ident or tags[2] != .eq) return error.UnsupportedReplBinding;
        const semi = tags[tags.len - 1] == .semi;
        for (tags[3 .. tags.len - @intFromBool(semi)]) |tag| {
            if (!oneOf(
                tag,
                &.{
                    .int_lit,     .float_lit, .kw_true, .kw_false, .char_lit, .byte_lit, .str_lit,
                    .raw_str_lit, .plus,      .minus,   .star,     .slash,    .percent,  .l_paren,
                    .r_paren,     .comma,
                },
            )) {
                return error.CannotReplayLet;
            }
        }
        return if (semi) text else try mem.concat(a, u8, &.{ text, "\n;" });
    }
    // Statements may start like these two, and then the cell is an expression.
    const maybe = tags[0] == .kw_use or tags[0] == .pound;
    if (!maybe and
        !oneOf(
            tags[0],
            &.{
                .kw_fn,    .kw_struct, .kw_enum, .kw_impl, .kw_trait, .kw_type, .kw_const, .kw_pub,
                .kw_async, .kw_unsafe,
            },
        ))
    {
        return null;
    }
    const item = try @import("../rust/syntax/parse.zig").parse(temp, &tokens, .item, 0);
    if (item.node != .none and item.tree.faults().len == 0 and item.end < tags.len and item.remainder == null) {
        return null;
    }
    const whole = item.node != .none and
        item.tree.faults().len == 0 and
        item.end == tags.len and
        item.remainder == null;
    if (maybe and !whole) return null;
    if (item.node == .none or item.tree.faults().len != 0) return error.BrokenReplItem;
    if (!whole) return error.ExpectedOneReplItem;
    const kind = item.tree.tag(item.node);
    if (kind == .item_use) return text;
    if (kind != .item_fn and
        kind != .item_struct and
        kind != .item_enum and
        kind != .item_impl and
        kind != .item_trait and
        kind != .item_type and
        kind != .item_const)
    {
        return error.UnsupportedReplItem;
    }
    return text;
}

// Frame each declaration so a restored snapshot goes through the same gate.
pub fn append(a: A, snapshot: S, text: S) !S {
    if (text.len > 64 << 20 or snapshot.len > (64 << 20) - text.len) return error.SessionTooLarge;
    const next = try std.fmt.allocPrint(a, "{s}{d}\n{s}", .{ snapshot, text.len, text });
    if (next.len > 64 << 20) return error.SessionTooLarge;
    return next;
}

pub fn restore(a: A, snapshot: S) !S {
    var rest = snapshot;
    var out: std.ArrayList(u8) = .empty;
    while (rest.len != 0) {
        const split = mem.indexOfScalar(u8, rest, '\n') orelse return error.InvalidSession;
        const len = try std.fmt.parseInt(usize, rest[0..split], 10);
        rest = rest[split + 1 ..];
        if (len == 0 or len > rest.len) return error.InvalidSession;
        const text = try declaration(a, rest[0..len]) orelse return error.InvalidSession;
        try out.appendSlice(a, text);
        try out.append(a, '\n');
        rest = rest[len..];
    }
    return out.items;
}

/// What a person or a model can do about a refusal that no diagnostic of the compiler explains.
pub fn advice(err: anyerror) ?S {
    return switch (err) {
        error.CannotReplayLet => "`let` keeps only literals and arithmetic on them, because each cell compiles the session again. Put it in a block with what uses it: { let v = f(); v.len() }",
        error.UnsupportedReplBinding => "write `let name = value`, without `mut`, a type or a pattern. Any other binding goes in a block: { let mut n = 1; ...; n }",
        error.ExpectedOneReplItem => "a cell holds one declaration. Give each its own cell",
        error.BrokenReplItem => "this is not one whole declaration",
        error.UnsupportedReplItem => "the session keeps fn, struct, enum, trait, impl, type, const and use",
        error.UnsupportedCellHeader => "a cell has no #! line and no byte order mark",
        error.InvalidProjectCall,
        error.UnsupportedProjectCall,
        => "the calls are project.check(), project.build(\"BINARY\"), project.test(\"FILTER\") and project.sig(\"PATH\"), alone in their cell",
        error.InvalidProjectArgument => "a call of project takes at most one string literal, which does not start with -",
        error.ExpectedSignaturePath => "write project.sig(\"PATH\")",
        error.ExpectedProjectQuery,
        error.UnsupportedProjectQuery,
        => "use .where(...), .sort(...) or .take(...) after a project call, optionally ending in .count() or .explain()",
        error.SessionTooLarge, error.CellTooLarge => "the session and the cell may have 64 MiB together",
        error.CellOutputTooLarge => "the cell printed more than 64 MiB",
        else => null,
    };
}

test "repl snapshots exclude effects and mixed cells" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const item = "fn twice(x: i32) -> i32 { x + x }";
    const first = try append(a, "", (try declaration(a, item)).?);
    const next = try append(a, first, (try declaration(a, "let x = 20 + 1")).?);
    try t.expectEqualStrings(item ++ "\nlet x = 20 + 1\n;\n", try restore(a, next));
    try t.expect(try declaration(a, "twice(x)") == null);
    try t.expect(try declaration(a, "const { 1 }") == null);
    try t.expectError(error.CannotReplayLet, declaration(a, "let x = print!();"));
    try t.expect(try declaration(a, "let r = f(); r.is_err()") == null);
    try t.expect(try declaration(a, "fn f() {} f();") == null);
    try t.expectError(error.InvalidSession, restore(a, try append(a, "", "let x = 1; run();")));
    try t.expectError(error.CannotReplayLet, declaration(a, "let r = { run(); 1 };"));
    for ([_]S{
        "use std::fmt;",
        "#[derive(Clone)]\ntype P(x: i32)",
        "impl P { fn x(self) -> i32 { self.x } }",
    }) |kept| {
        try t.expectEqualStrings(kept, (try declaration(a, kept)).?);
    }
    for ([_]S{ "use std::fmt; f()", "#[allow(unused)] { 1 }", "#[derive(Clone)] type P() f()" }) |ran| {
        try t.expectEqual(null, try declaration(a, ran));
    }
    try t.expectError(error.BrokenReplItem, declaration(a, "impl P { fn x(&self) -> i32 { self.x } }"));
    try t.expectError(error.BrokenReplItem, declaration(a, "fn f( {}"));
    try t.expectError(error.InvalidSession, restore(a, "4\nf();"));
    try t.expectError(error.InvalidSession, restore(a, "500\nx"));
}
