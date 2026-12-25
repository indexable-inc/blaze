//! Recover the whole expression or the receiver before editing its written bytes.
const std = @import("std");
const check = @import("../rust/check.zig");
const syntax = @import("../rust/syntax/tree.zig");
const parse = @import("../rust/syntax/parse.zig").parse;
const tt = @import("../rust/names/tt.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Wrapper = @import("../rust/body/stored.zig").Wrapper;
const fmt = std.fmt;

pub fn propose(a: A, f: check.Fault, bytes: S) ![]const check.Fix {
    if (f.cause != .typed or f.cause.typed != .mismatched_types) return &.{};
    return proposal(a, f, bytes, false);
}

pub fn cell(a: A, f: check.Fault, bytes: S) ![]const check.Fix {
    if (f.wrapper == .file_only or f.cause != .typed) return &.{};
    return proposal(a, f, bytes, true);
}

fn proposal(a: A, f: check.Fault, bytes: S, in_cell: bool) ![]const check.Fix {
    if (f.wrapper == .none) return &.{};
    const at = f.at orelse return &.{};
    if (!at.crate.texts.contains(at.place.buffer)) return &.{};
    const view = at.crate.view(at.place.buffer);
    if (view.tokens.origin != .file or at.place.node == .none) return &.{};
    const spot = try at.crate.find(at.place, at.token) orelse return &.{};
    const tree = at.crate.ast(at.place.buffer);
    const wrapper = if (f.wrapper == .file_only or f.wrapper == .receiver or (!in_cell and f.wrapper == .cell_option))
        Wrapper.propagate
    else
        f.wrapper;
    if (f.cause.typed != .mismatched_types) return receiver(a, wrapper, tree, at.place.node, view, spot.file, bytes);
    return edit(a, wrapper, tree, at.place.node, view, spot.file, bytes, in_cell);
}

fn receiver(
    a: A,
    wrapper: Wrapper,
    tree: *const syntax.Tree,
    node: syntax.Index,
    view: tt.View,
    file: S,
    bytes: S,
) ![]const check.Fix {
    const tag = tree.tag(node);
    if (tag == .expr_unary) {
        const x = tree.as(.expr_unary, node);
        if (x.op != .deref) return &.{};
        return edit(a, wrapper, tree, x.value, view, file, bytes, true);
    }
    // Re-parsing the receiver would consume the rest of the method chain.
    const name = if (tag == .expr_method)
        tree.as(.expr_method, node).name
    else if (tag == .expr_field and tree.as(.expr_field, node).part != .second)
        tree.as(.expr_field, node).name
    else
        return &.{};
    const index = @backingInt(name);
    if (index < 2 or view.tokens.tags[index - 1] != .dot) return &.{};
    const starts = view.tokens.starts orelse return &.{};
    const pos: usize = starts.at(index - 1);
    const first: usize = starts.at(@backingInt(tree.token(node)));
    if (first >= pos or pos > bytes.len) return &.{};
    return single(
        a,
        wrapper,
        .{ .file = file, .start = pos, .end = pos, .text = if (wrapper == .cell_option) option_suffix else "?" },
        bytes[first..pos],
    );
}

const option_suffix = ".ok_or_else(|| ::std::io::Error::other(\"None\"))?";

fn tail(tree: *const syntax.Tree, block: syntax.Index) ?syntax.Index {
    const stmts = tree.list(tree.as(.block, block).stmts);
    if (stmts.len == 0) return null;
    const last = stmts[stmts.len - 1];
    if (tree.tag(last) != .stmt_expr) return null;
    const stmt = tree.as(.stmt_expr, last);
    return if (stmt.semi == .no and stmt.attrs.len == 0) stmt.value else null;
}

fn isTail(tree: *const syntax.Tree, node: syntax.Index) bool {
    for (1..tree.len()) |i| {
        const block: syntax.Index = @fromBackingInt(@as(u32, @intCast(i)));
        if (tree.tag(block) == .block and tail(tree, block) == node) return true;
    }
    return false;
}

fn edit(
    a: A,
    wrapper: Wrapper,
    tree: *const syntax.Tree,
    node: syntax.Index,
    view: tt.View,
    file: S,
    bytes: S,
    in_cell: bool,
) ![]const check.Fix {
    const expr = if (tree.tag(node) == .block) tail(tree, node) orelse return &.{} else node;
    if ((wrapper == .ok or wrapper == .some) and !isTail(tree, expr)) return &.{};
    const starts = view.tokens.starts orelse return &.{};
    const first = @backingInt(tree.token(expr));
    var parsed = try parse(a, &view.tokens, .expr, first);
    defer parsed.tree.deinit(a);
    const tag = tree.tag(expr);
    if (parsed.node == .none or
        parsed.tree.tag(parsed.node) != tag or
        parsed.remainder != null or
        parsed.end <= first)
    {
        return &.{};
    }
    const last = parsed.end - 1;
    const start: usize = starts.at(first);
    const end: usize = @as(usize, starts.at(last)) + view.word(last).len + @as(
        usize,
        if (view.tokens.tags[last] == .raw_ident) 2 else 0,
    );
    if (start >= end or end > bytes.len) return &.{};
    const value = bytes[start..end];
    const simple = tag == .expr_path or
        tag == .expr_call or
        tag == .expr_method or
        tag == .expr_paren or
        tag == .expr_field or
        tag == .expr_index or
        tag == .expr_await;
    const replacement = switch (wrapper) {
        .none, .file_only, .receiver => return &.{},
        .ok => try fmt.allocPrint(a, "Ok({s})", .{value}),
        .some => try fmt.allocPrint(a, "Some({s})", .{value}),
        .propagate, .cell_option => try fmt.allocPrint(a, "{s}{s}{s}{s}", .{
            if (simple) "" else "(",
            value,
            if (simple) "" else ")",
            if (wrapper == .cell_option) option_suffix else "?",
        }),
    };
    return single(
        a,
        wrapper,
        .{ .file = file, .start = start, .end = end, .text = replacement },
        if (in_cell) value else null,
    );
}

fn single(a: A, wrapper: Wrapper, change: check.Edit, value: ?S) ![]const check.Fix {
    const edits = try a.alloc(check.Edit, 1);
    edits[0] = change;
    const fixes = try a.alloc(check.Fix, 1);
    fixes[0] = .{
        .name = switch (wrapper) {
            .none, .file_only, .receiver => return &.{},
            .ok => "Ok(..)",
            .some => "Some(..)",
            .propagate, .cell_option => if (value) |expr|
                try fmt.allocPrint(a, "added `{s}` after {s}", .{
                    if (wrapper == .cell_option) option_suffix else "?",
                    expr,
                })
            else
                "propagate with ?",
        },
        // Propagation can return early.
        .producer = if (wrapper == .ok or wrapper == .some) .wrap else .question,
        .kind = if (wrapper == .ok or wrapper == .some) .sure else .choice,
        .edits = edits,
    };
    return fixes;
}

test "rust E0308 wraps the last expression and offers early return as a choice" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const bytes = "{ let n = read(x); n + 1 /* end */ }";
    const view = try tt.lex(a, syms, bytes, .rust2021);
    const parsed = try parse(a, &view.tokens, .block, 0);
    const tree = &parsed.tree;
    const last = tail(tree, parsed.node).?;
    const stmts = tree.list(tree.as(.block, parsed.node).stmts);
    const read = tree.as(.stmt_let, stmts[0]).init;
    const ok = (try edit(a, .ok, tree, last, view, "a.rs", bytes, false))[0];
    try t.expect(ok.kind == .sure);
    try t.expectEqualStrings("n + 1", bytes[ok.edits[0].start..ok.edits[0].end]);
    try t.expectEqualStrings("Ok(n + 1)", ok.edits[0].text);
    const some = (try edit(a, .some, tree, parsed.node, view, "a.rs", bytes, false))[0];
    try t.expectEqualStrings("Some(n + 1)", some.edits[0].text);
    try t.expectEqual(0, (try edit(a, .some, tree, read, view, "a.rs", bytes, false)).len);
    const propagate = (try edit(a, .propagate, tree, read, view, "a.rs", bytes, false))[0];
    try t.expect(propagate.kind == .choice);
    try t.expectEqualStrings("read(x)?", propagate.edits[0].text);
}

test "cell propagates at the receiver before the requested operation" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    for ([_]struct { source: S, at: usize, text: S, wrapper: Wrapper }{
        .{ .source = "a.b().c()", .at = 5, .text = "?", .wrapper = .propagate },
        .{ .source = "a.b", .at = 1, .text = option_suffix, .wrapper = .cell_option },
        .{ .source = "*read(x)", .at = 1, .text = "read(x)?", .wrapper = .propagate },
    }) |case| {
        const view = try tt.lex(a, syms, case.source, .rust2021);
        const parsed = try parse(a, &view.tokens, .expr, 0);
        const fixes = try receiver(a, case.wrapper, &parsed.tree, parsed.node, view, "cell.rs", case.source);
        try t.expectEqual(1, fixes.len);
        try t.expect(fixes[0].producer == .question);
        const change = fixes[0].edits[0];
        try t.expectEqual(case.at, change.start);
        try t.expectEqualStrings(case.text, change.text);
        try t.expect(std.mem.indexOf(u8, change.text, "unwrap") == null);
    }
}
