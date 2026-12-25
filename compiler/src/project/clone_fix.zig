//! Cell-only. File fixes never copy a value. Flow has already proved Clone
//! and measured the inline value before its type arena went away.
const std = @import("std");
const check = @import("../rust/check.zig");
const syntax = @import("../rust/syntax/tree.zig");
const tt = @import("../rust/names/tt.zig");
const A = std.mem.Allocator;
const S = []const u8;

pub fn propose(a: A, f: check.Fault, bytes: S) ![]const check.Fix {
    const copy = f.copy orelse return &.{};
    const at = f.at orelse return &.{};
    const place = copy.origin.place;
    if (at.place.buffer != place.buffer or place.node == .none) return &.{};
    const view = at.crate.view(place.buffer);
    if (view.tokens.origin != .file) return &.{};
    const spot = try at.crate.find(place, @backingInt(copy.origin.token)) orelse return &.{};
    const tree = at.crate.ast(place.buffer);
    const node = moveSite(tree, view, place.node, copy.name) orelse return &.{};
    return edit(a, tree, view, node, spot.file, bytes, copy.size);
}

fn unmarked(tree: *const syntax.Tree, node: syntax.Index) syntax.Index {
    if (node != .none and tree.tag(node) == .expr_mode) return tree.as(.expr_mode, node).value;
    return node;
}

// A terminator carries the call's origin for all its operands. Only use
// that origin when the moved local identifies one written argument.
fn moveSite(
    tree: *const syntax.Tree,
    view: tt.View,
    node: syntax.Index,
    name: @import("../rust/ids.zig").Symbol,
) ?syntax.Index {
    const tag = tree.tag(node);
    if (tag == .expr_assign) return tree.as(.expr_assign, node).rhs;
    if (tag == .stmt_let) return tree.as(.stmt_let, node).pat;
    if (tag != .expr_method and tag != .expr_call) return node;
    if (name == .empty) return null;
    const args = tree.list(if (tag == .expr_call) tree.as(.expr_call, node).args else tree.as(.expr_method, node).args);
    var found: ?syntax.Index = null;
    const receiver = tag == .expr_method;
    for (0..args.len + @as(usize, @intFromBool(receiver))) |i| {
        const arg = if (receiver and i == 0)
            tree.as(.expr_method, node).receiver
        else
            args[i - @as(usize, @intFromBool(receiver))];
        const value = unmarked(tree, arg);
        if (view.tokens.text.at(@backingInt(tree.token(value))) != name) continue;
        if (found != null) return null;
        found = value;
    }
    return found;
}

fn edit(
    a: A,
    tree: *const syntax.Tree,
    view: tt.View,
    node: syntax.Index,
    file: S,
    bytes: S,
    size: u64,
) ![]const check.Fix {
    var value = unmarked(tree, node);
    var changes = false;
    // Binding initialization can be attributed to either side of the let.
    for (1..tree.len()) |i| {
        const parent: syntax.Index = @fromBackingInt(@as(u32, @intCast(i)));
        if (tree.tag(parent) == .stmt_let) {
            const binding = tree.as(.stmt_let, parent);
            if (binding.init == .none or tree.tag(binding.pat) != .pat_bind) continue;
            const init = unmarked(tree, binding.init);
            if (binding.pat != node and init != value) continue;
            value = init;
            changes = tree.as(.pat_bind, binding.pat).flags.is_mut;
            break;
        }
        if (tree.tag(parent) == .expr_assign and unmarked(tree, tree.as(.expr_assign, parent).rhs) == value) {
            changes = true;
        }
        if (tree.tag(parent) == .expr_mode) {
            const mode = tree.as(.expr_mode, parent);
            if (mode.mode == .change and mode.value == value) changes = true;
        }
    }
    if (tree.tag(value) == .expr_closure) {
        const closure = tree.as(.expr_closure, value);
        if (!closure.flags.row) return &.{};
        value = closure.body;
    }
    const tag = tree.tag(value);
    const deref = tag == .expr_unary and tree.as(.expr_unary, value).op == .deref;
    if (!deref and tag != .expr_path and tag != .expr_field and tag != .expr_paren and tag != .expr_index) return &.{};
    const starts = view.tokens.starts orelse return &.{};
    const first = @backingInt(tree.token(value));
    if (tag == .expr_path) {
        const path = tree.as(.path, tree.as(.expr_path, value).path);
        if (path.global != .no or path.qself != .none or path.segments.len != 1) return &.{};
    }
    // Parsing a receiver on its own would swallow a following method.
    // Fields have an explicit last token even in a row closure like .name.
    const last = if (tag == .expr_field)
        @backingInt(tree.as(.expr_field, value).name)
    else if (tag == .expr_path)
        first
    else blk: {
        var parsed = try @import("../rust/syntax/parse.zig").parse(a, &view.tokens, .expr, first);
        defer parsed.tree.deinit(a);
        if (parsed.node == .none or
            parsed.tree.tag(parsed.node) != tag or
            parsed.remainder != null or
            parsed.end <= first)
        {
            return &.{};
        }
        break :blk parsed.end - 1;
    };
    const start: usize = starts.at(first);
    const end = @as(usize, starts.at(last)) + view.word(last).len + @as(
        usize,
        if (view.tokens.tags[last] == .raw_ident) 2 else 0,
    );
    if (start >= end or end > bytes.len) return &.{};
    const before = bytes[start..end];
    const text = if (deref)
        try std.fmt.allocPrint(a, "({s}).clone()", .{before})
    else
        try std.fmt.allocPrint(a, "{s}.clone()", .{before});
    const edits = try a.alloc(check.Edit, 1);
    edits[0] = .{ .file = file, .start = start, .end = end, .text = text };
    const fixes = try a.alloc(check.Fix, 1);
    fixes[0] = .{
        .name = try std.fmt.allocPrint(a, "clone {s} ({d} bytes inline){s}", .{
            before,
            size,
            if (changes) ", changes affect only the copy" else "",
        }),
        .kind = if (changes) .choice else .sure,
        .edits = edits,
    };
    return fixes;
}

test "cell clone edits a binding initializer or a row key and asks before changes" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const bytes = "{ let mut y = move x; y.push(1); rows.sort(.name); take(1, move x) }";
    const view = try tt.lex(a, symbols, bytes, .blaze2027);
    const parsed = try @import("../rust/syntax/parse.zig").parse(a, &view.tokens, .block, 0);
    const tree = &parsed.tree;
    const stmts = tree.list(tree.as(.block, parsed.node).stmts);
    const binding = tree.as(.stmt_let, stmts[0]);
    const changed = (try edit(a, tree, view, binding.pat, "cell.rs", bytes, 24))[0];
    try t.expect(changed.kind == .choice);
    try t.expectEqualStrings("x.clone()", changed.edits[0].text);
    try t.expect(std.mem.indexOf(u8, changed.name, "24 bytes") != null);
    const call = tree.as(.expr_method, tree.as(.stmt_expr, stmts[2]).value);
    const key = (try edit(a, tree, view, tree.list(call.args)[0], "cell.rs", bytes, 24))[0];
    try t.expect(key.kind == .sure);
    try t.expectEqualStrings(".name.clone()", key.edits[0].text);
    const take = tree.as(.stmt_expr, stmts[3]).value;
    const name = view.tokens.text.at(@backingInt(tree.token(unmarked(tree, binding.init))));
    const moved = moveSite(tree, view, take, name).?;
    const arg = (try edit(a, tree, view, moved, "cell.rs", bytes, 24))[0];
    try t.expectEqualStrings("x.clone()", arg.edits[0].text);
    try t.expectEqualStrings("x) }", bytes[arg.edits[0].start..]);
}

test "cell clone requires proof and edits the move instead of the later use" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const src = "fn f(move x: u8) { let y = move x; x }";
    const c = try @import("../rust/names/crate.zig").build(a, .{
        .id = @fromBackingInt(0),
        .name = "cell",
        .file = "src/main.rs",
        .source = src,
        .edition = .blaze2027,
        .symbols = symbols,
        .read = struct {
            fn read(_: A, _: S) anyerror!S {
                return error.FileNotFound;
            }
        }.read,
    });
    const tree = c.ast(@fromBackingInt(0));
    for (1..tree.len()) |i| {
        const node: syntax.Index = @fromBackingInt(@as(u32, @intCast(i)));
        if (tree.tag(node) != .block) continue;
        const stmts = tree.list(tree.as(.block, node).stmts);
        const init = unmarked(tree, tree.as(.stmt_let, stmts[0]).init);
        const later = tree.as(.stmt_expr, stmts[1]).value;
        const site: check.Site = .{ .crate = &c, .place = .{ .buffer = @fromBackingInt(0), .node = later } };
        var f: check.Fault = .{ .at = site, .state = .wrong, .reason = "moved", .cause = .{ .flow = .moved } };
        try t.expectEqual(0, (try propose(a, f, src)).len);
        f.copy = .{
            .origin = .{ .place = .{ .buffer = site.place.buffer, .node = init }, .token = tree.token(init) },
            .size = 1,
        };
        f.certain = true;
        var rows: @import("rows.zig").Rows = .{ .a = a };
        var out = std.Io.Writer.Allocating.init(a);
        try @import("report.zig").diagnose(a, &out.writer, ".", "cell", .{ .faults = &.{f} }, &rows, null);
        try t.expectEqual(0, rows.tried);
        try t.expectEqual(0, rows.items.items[0].fixes.len);
        const fix = (try propose(a, f, src))[0];
        try t.expect(fix.kind == .sure);
        try t.expectEqualStrings("x.clone()", fix.edits[0].text);
        try t.expectEqualStrings("x; x }", src[fix.edits[0].start..]);
        return;
    }
    return error.TestUnexpectedResult;
}
