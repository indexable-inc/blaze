//! Try both other argument modes. Even an unmarked keep can admit two
//! answers when the parameter is generic. The caller must prove uniqueness.
const std = @import("std");
const check = @import("../rust/check.zig");
const syntax = @import("../rust/syntax/tree.zig");
const tt = @import("../rust/names/tt.zig");
const A = std.mem.Allocator;
const S = []const u8;

pub fn propose(a: A, f: check.Fault, bytes: S) ![]const check.Fix {
    if (f.cause != .typed) return &.{};
    const code = f.cause.typed;
    if (code != .unmarked_change and
        code != .unmarked_keep and
        code != .needless_change and
        code != .mismatched_types)
    {
        return &.{};
    }
    const at = f.at orelse return &.{};
    const view = at.crate.view(at.place.buffer);
    if (view.tokens.origin != .file or at.place.node == .none) return &.{};
    const spot = try at.crate.find(at.place, at.token) orelse return &.{};
    const tree = at.crate.ast(at.place.buffer);
    return alternatives(a, tree, view, at.place.node, code == .mismatched_types, spot.file, bytes);
}

fn alternatives(
    a: A,
    tree: *const syntax.Tree,
    view: tt.View,
    node: syntax.Index,
    explicit_only: bool,
    file: S,
    bytes: S,
) ![]const check.Fix {
    const starts = view.tokens.starts orelse return &.{};
    for (1..tree.len()) |i| {
        const call: syntax.Index = @fromBackingInt(@as(u32, @intCast(i)));
        const args = if (tree.tag(call) == .expr_call)
            tree.as(.expr_call, call).args
        else if (tree.tag(call) == .expr_method)
            tree.as(.expr_method, call).args
        else
            continue;
        for (tree.list(args)) |arg| {
            var value = arg;
            var mode: syntax.Mode = .look;
            if (tree.tag(arg) == .expr_mode) {
                const mark = tree.as(.expr_mode, arg);
                mode = mark.mode;
                value = mark.value;
            } else if (explicit_only) continue;
            while (tree.tag(value) == .expr_paren) value = tree.as(.expr_paren, value).value;
            if (value != node) continue;

            const token = @backingInt(tree.token(arg));
            const start: usize = starts.at(token);
            if (start >= bytes.len) return &.{};
            var end = start;
            if (mode != .look) {
                const word = view.word(token);
                if (!std.mem.startsWith(u8, bytes[start..], word)) return &.{};
                end += word.len;
                if (end < bytes.len and bytes[end] == ' ') end += 1;
            }
            const operand = view.word(@backingInt(tree.token(value)));
            const changes = try a.alloc(check.Edit, 2);
            const fixes = try a.alloc(check.Fix, 2);
            var n: usize = 0;
            for ([_]syntax.Mode{
                .look,
                .change,
                .keep,
            }, [_]S{ "", "mut ", "move " }, [_]S{ "look", "mut", "move" }) |next, text, name| {
                if (next == mode) continue;
                changes[n] = .{ .file = file, .start = start, .end = end, .text = text };
                fixes[n] = .{
                    .name = try std.fmt.allocPrint(a, "pass {s} as {s}", .{ operand, name }),
                    .kind = .sure,
                    .edits = changes[n..][0..1],
                };
                n += 1;
            }
            return fixes;
        }
    }
    return &.{};
}

test "cell borrow trials change only the mark of a whole argument" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const bytes = "h.f(x, mut /* keep */ y.z, move (w))";
    const view = try tt.lex(a, syms, bytes, .blaze2027);
    const parsed = try @import("../rust/syntax/parse.zig").parse(a, &view.tokens, .expr, 0);
    const tree = &parsed.tree;
    const args = tree.list(tree.as(.expr_method, parsed.node).args);
    const field = tree.as(.expr_mode, args[1]).value;
    const w = tree.as(.expr_paren, tree.as(.expr_mode, args[2]).value).value;
    for ([_]syntax.Index{ args[0], field, w }, [_]S{ "", "mut ", "move " }, [_][2]S{
        .{ "mut ", "move " },
        .{ "", "move " },
        .{ "", "mut " },
    }) |node, old, pair| {
        const fixes = try alternatives(a, tree, view, node, false, "cell", bytes);
        try t.expectEqual(2, fixes.len);
        for (fixes, pair) |fix, expected| {
            const edit = fix.edits[0];
            try t.expectEqualStrings(old, bytes[edit.start..edit.end]);
            try t.expectEqualStrings(expected, edit.text);
        }
    }
    try t.expectEqual(0, (try alternatives(a, tree, view, args[0], true, "cell", bytes)).len);
    try t.expectEqual(
        0,
        (try alternatives(a, tree, view, tree.as(.expr_field, field).value, false, "cell", bytes)).len,
    );
}
