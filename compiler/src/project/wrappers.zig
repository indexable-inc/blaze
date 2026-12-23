//! E0308. Recover the whole expression before editing its written bytes.
const std = @import("std");
const check = @import("../rust/check.zig");
const syntax = @import("../rust/syntax/tree.zig");
const parse = @import("../rust/syntax/parse.zig").parse;
const tt = @import("../rust/names/tt.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Wrapper = @import("../rust/body/stored.zig").Wrapper;

pub fn propose(a: A, f: check.Fault, bytes: S) ![]const check.Fix {
    if (f.wrapper == .none) return &.{};
    const at = f.at orelse return &.{};
    const view = at.crate.view(at.place.buffer);
    if (view.tokens.origin != .file or at.place.node == .none) return &.{};
    const spot = try at.crate.find(at.place, at.token) orelse return &.{};
    const tree = at.crate.ast(at.place.buffer);
    return edit(a, f.wrapper, tree, at.place.node, view, spot.file, bytes);
}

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

fn edit(a: A, wrapper: Wrapper, tree: *const syntax.Tree, node: syntax.Index, view: tt.View, file: S, bytes: S) ![]const check.Fix {
    const expr = if (tree.tag(node) == .block) tail(tree, node) orelse return &.{} else node;
    if (wrapper != .propagate and !isTail(tree, expr)) return &.{};
    const starts = view.tokens.starts orelse return &.{};
    const first = @backingInt(tree.token(expr));
    var parsed = try parse(a, &view.tokens, .expr, first);
    defer parsed.tree.deinit(a);
    const tag = tree.tag(expr);
    if (parsed.node == .none or parsed.tree.tag(parsed.node) != tag or parsed.remainder != null or parsed.end <= first) return &.{};
    const last = parsed.end - 1;
    const start: usize = starts.at(first);
    const end: usize = @as(usize, starts.at(last)) + view.word(last).len + @as(usize, if (view.tokens.tags[last] == .raw_ident) 2 else 0);
    if (start >= end or end > bytes.len) return &.{};
    const value = bytes[start..end];
    const simple = tag == .expr_path or tag == .expr_call or tag == .expr_method or tag == .expr_paren or tag == .expr_field or tag == .expr_index or tag == .expr_await;
    const replacement = switch (wrapper) {
        .none => return &.{},
        .ok => try std.fmt.allocPrint(a, "Ok({s})", .{value}),
        .some => try std.fmt.allocPrint(a, "Some({s})", .{value}),
        .propagate => if (simple) try std.fmt.allocPrint(a, "{s}?", .{value}) else try std.fmt.allocPrint(a, "({s})?", .{value}),
    };
    return single(a, wrapper, .{ .file = file, .start = start, .end = end, .text = replacement });
}

fn single(a: A, wrapper: Wrapper, change: check.Edit) ![]const check.Fix {
    const edits = try a.alloc(check.Edit, 1);
    edits[0] = change;
    const fixes = try a.alloc(check.Fix, 1);
    fixes[0] = .{
        .name = switch (wrapper) {
            .none => return &.{},
            .ok => "Ok(..)",
            .some => "Some(..)",
            .propagate => "propagate with ?",
        },
        // Propagation can return early.
        .kind = if (wrapper == .propagate) .choice else .sure,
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
    const ok = (try edit(a, .ok, tree, last, view, "a.rs", bytes))[0];
    try t.expect(ok.kind == .sure);
    try t.expectEqualStrings("n + 1", bytes[ok.edits[0].start..ok.edits[0].end]);
    try t.expectEqualStrings("Ok(n + 1)", ok.edits[0].text);
    const some = (try edit(a, .some, tree, parsed.node, view, "a.rs", bytes))[0];
    try t.expectEqualStrings("Some(n + 1)", some.edits[0].text);
    try t.expectEqual(0, (try edit(a, .some, tree, read, view, "a.rs", bytes)).len);
    const propagate = (try edit(a, .propagate, tree, read, view, "a.rs", bytes))[0];
    try t.expect(propagate.kind == .choice);
    try t.expectEqualStrings("read(x)?", propagate.edits[0].text);
}
