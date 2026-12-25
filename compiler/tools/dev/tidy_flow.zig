//! Control flow with one way to write it: no `else` after a body that leaves, no `if` alone in an `if` or an `else`, no
//! name for a value that the next line returns, and no counter where `for` counts.
const std = @import("std");
const mem = std.mem;
const fmt = std.fmt;
const edits = @import("tidy_edits.zig");
const Edits = edits.Edits;
const File = edits.File;
const Node = edits.Node;
const Token = edits.Token;
const S = []const u8;

pub fn flow(e: *Edits, f: File) !void {
    for (0..f.count()) |i| {
        const node = File.at(i);
        var buffer: [2]Node = undefined;
        if (f.tree.blockStatements(&buffer, node)) |statements| {
            try returned(e, f, statements);
            try counted(e, f, statements);
            if (statements.len != 0) try leaves(e, f, statements[statements.len - 1]);
        }
        if (!f.statements.isSet(@backingInt(node))) continue;
        try chain(e, f, node);
        try nested(e, f, node);
    }
    try parentheses(e, f);
}

/// No comment from one token to another, so that the lines between them may go.
fn quiet(f: File, from: Token, to: Token) bool {
    for (from..to) |token| if (!f.bare(@intCast(token))) return false;
    return true;
}

fn only(f: File, block: Node, buffer: *[2]Node) ?Node {
    const statements = f.plainBlock(block, buffer) orelse return null;
    return if (statements.len == 1) statements[0] else null;
}

/// `else { if (b) .. }` is `else if (b) ..`.
fn chain(e: *Edits, f: File, node: Node) !void {
    if (f.tree.fullIf(node) == null) return;
    const other = f.branches(node).?.other orelse return;
    var buffer: [2]Node = undefined;
    const inner = only(f, other, &buffer) orelse return;
    if (f.tree.fullIf(inner) == null) return;
    const open = f.firstOf(other);
    const close = f.lastOf(other);
    if (!f.bare(open) or !f.bare(close - 1)) return;
    try e.replace(f.startOf(open), f.endOf(open), "");
    try e.replace(f.startOf(close), f.endOf(close), "");
}

/// `if (a) { if (b) .. }` is `if (a and b) ..`.
fn nested(e: *Edits, f: File, node: Node) !void {
    const outer = f.tree.fullIf(node) orelse return;
    const branch = f.branches(node).?;
    if (branch.captures or branch.other != null) return;
    var buffer: [2]Node = undefined;
    const inner_node = only(f, branch.then, &buffer) orelse return;
    const inner = f.tree.fullIf(inner_node) orelse return;
    const within = f.branches(inner_node).?;
    if (within.captures or within.other != null or !f.isBlock(within.then)) return;
    const open = f.firstOf(branch.then);
    const close = f.lastOf(branch.then);
    if (!quiet(f, f.lastOf(outer.ast.cond_expr), f.firstOf(within.then)) or !f.bare(close - 1)) return;
    const left = f.textOf(outer.ast.cond_expr);
    const right = f.textOf(inner.ast.cond_expr);
    // `comptime a and b` is `comptime (a and b)`, and what a build leaves out stands apart from what it decides.
    for (f.firstOf(node)..f.firstOf(within.then)) |token| if (f.tagOf(@intCast(token)) == .keyword_comptime) return;
    // Two long conditions are easier to read apart.
    if (left.len + right.len > 80 or mem.findScalar(u8, left, '\n') != null) return;
    if (mem.findScalar(u8, right, '\n') != null) return;
    const text = try fmt.allocPrint(e.a, "{s} and {s}", .{
        try operand(e, f, outer.ast.cond_expr), try operand(e, f, inner.ast.cond_expr),
    });
    try e.replace(f.startOf(f.firstOf(outer.ast.cond_expr)), f.startOf(f.firstOf(within.then)), text);
    try e.insert(f.startOf(f.firstOf(within.then)), ") ");
    try e.replace(f.startOf(close), f.endOf(close), "");
    _ = open;
}

/// The text of an operand of `and`, in parentheses where it binds less.
fn operand(e: *Edits, f: File, node: Node) !S {
    const text = f.textOf(node);
    return switch (f.tree.nodeTag(node)) {
        .bool_or, .@"catch", .@"orelse", .if_simple, .@"if", .for_simple, .@"for", .while_simple, .@"while" => //
        try fmt.allocPrint(e.a, "({s})", .{text}),
        else => text,
    };
}

fn leaving(f: File, block: Node) bool {
    var buffer: [2]Node = undefined;
    const statements = f.plainBlock(block, &buffer) orelse return false;
    if (statements.len == 0) return false;
    return switch (f.tree.nodeTag(statements[statements.len - 1])) {
        .@"return", .@"break", .@"continue", .unreachable_literal => true,
        else => false,
    };
}

/// The last statement of a block: after a body that leaves, what stands in `else` is simply what comes next.
fn leaves(e: *Edits, f: File, node: Node) !void {
    const full = f.tree.fullIf(node) orelse return;
    const other = full.ast.else_expr.unwrap() orelse return;
    var buffer: [2]Node = undefined;
    if (full.error_token != null or f.plainBlock(other, &buffer) == null or !leaving(f, full.ast.then_expr)) return;
    const open = f.firstOf(other);
    const close = f.lastOf(other);
    if (open != full.else_token + 1 or close == open + 1) return;
    try e.replace(f.startOf(full.else_token), f.endOf(open), "\n");
    try e.replace(f.startOf(close), f.endOf(close), "");
}

/// `const x = y; return x;` is `return y;`.
fn returned(e: *Edits, f: File, statements: []const Node) !void {
    if (statements.len < 2) return;
    const last = statements[statements.len - 1];
    const before = statements[statements.len - 2];
    if (f.tree.nodeTag(last) != .@"return") return;
    const value = f.tree.nodeData(last).opt_node.unwrap() orelse return;
    const decl = f.tree.fullVarDecl(before) orelse return;
    const init = decl.ast.init_node.unwrap() orelse return;
    if (f.tree.nodeTag(value) != .identifier or decl.ast.type_node != .none or decl.comptime_token != null) return;
    if (f.tagOf(decl.ast.mut_token) != .keyword_const or f.firstOf(before) != decl.ast.mut_token) return;
    if (!mem.eql(u8, f.textOf(value), f.slice(decl.ast.mut_token + 1))) return;
    if (!quiet(f, f.lastOf(init), f.lastOf(last))) return;
    try e.replace(f.startOf(decl.ast.mut_token), f.startOf(f.firstOf(init)), "return ");
    try e.replace(f.startOf(f.firstOf(last)), f.endOf(f.lastOf(last) + 1), "");
}

/// `var i: usize = 0; while (i < n) : (i += 1) {..}` is `for (0..n) |i| {..}` where `n` is a number or a constant and
/// only the loop counts.
fn counted(e: *Edits, f: File, statements: []const Node) !void {
    const tree = f.tree;
    for (statements[0..statements.len -| 1], 0..) |before, i| {
        const decl = tree.fullVarDecl(before) orelse continue;
        const loop = tree.fullWhile(statements[i + 1]) orelse continue;
        const from = decl.ast.init_node.unwrap() orelse continue;
        const step = loop.ast.cont_expr.unwrap() orelse continue;
        const kind = decl.ast.type_node.unwrap() orelse continue;
        if (f.tagOf(decl.ast.mut_token) != .keyword_var or decl.comptime_token != null) continue;
        if (!mem.eql(u8, f.textOf(kind), "usize") or tree.nodeTag(from) != .number_literal) continue;
        if (loop.ast.else_expr != .none or loop.payload_token != null or loop.label_token != null) continue;
        if (loop.inline_token != null or !f.isBlock(loop.ast.then_expr)) continue;
        const name = f.slice(decl.ast.mut_token + 1);
        if (tree.nodeTag(loop.ast.cond_expr) != .less_than) continue;
        const left, const right = tree.nodeData(loop.ast.cond_expr).node_and_node;
        if (!mem.eql(u8, f.textOf(left), name)) continue;
        if (!mem.eql(u8, f.textOf(step), try fmt.allocPrint(e.a, "{s} += 1", .{name}))) continue;
        if (tree.nodeTag(right) != .number_literal and !constant(f, right, before)) continue;
        const body = loop.ast.then_expr;
        const uses = named(f, f.firstOf(body), f.lastOf(body), name);
        // Not after the loop either.
        const close = f.lastOf(statements[statements.len - 1]);
        if (uses.changed or named(f, f.lastOf(body), close, name).count != 0) continue;
        if (!quiet(f, f.lastOf(before), f.firstOf(body))) continue;
        const text = try fmt.allocPrint(e.a, "for ({s}..{s}) |{s}| ", .{
            f.textOf(from), f.textOf(right), if (uses.count == 0) "_" else name,
        });
        try e.replace(f.startOf(f.firstOf(before)), f.startOf(f.firstOf(body)), text);
    }
}

const Uses = struct { count: usize, changed: bool };

fn named(f: File, from: Token, to: Token, name: S) Uses {
    var out: Uses = .{ .count = 0, .changed = false };
    for (from..to + 1) |at| {
        const token: Token = @intCast(at);
        if (f.tagOf(token) != .identifier or !mem.eql(u8, f.slice(token), name)) continue;
        if (f.tagOf(token - 1) == .period) continue;
        out.count += 1;
        if (f.tagOf(token - 1) == .ampersand) out.changed = true;
        const next = @tagName(f.tagOf(token + 1));
        if (mem.endsWith(u8, next, "equal") and !mem.startsWith(u8, next, "angle") and
            f.tagOf(token + 1) != .equal_equal and f.tagOf(token + 1) != .bang_equal) out.changed = true;
    }
    return out;
}

/// Whether a word is a `const` that stands in the same function above, by its text.
fn constant(f: File, node: Node, before: Node) bool {
    if (f.tree.nodeTag(node) != .identifier) return false;
    const name = f.textOf(node);
    var token = f.firstOf(before);
    while (token > 1) : (token -= 1) {
        if (f.tagOf(token) == .keyword_fn) return false;
        if (f.tagOf(token) != .identifier or !mem.eql(u8, f.slice(token), name)) continue;
        switch (f.tagOf(token - 1)) {
            .keyword_const => return true,
            .keyword_var => return false,
            else => {},
        }
    }
    return false;
}

/// Parentheses around all of a value.
fn parentheses(e: *Edits, f: File) !void {
    for (0..f.count()) |i| {
        const node = File.at(i);
        if (f.tree.nodeTag(node) != .grouped_expression) continue;
        const open = f.firstOf(node);
        const close = f.lastOf(node);
        const starts = switch (f.tagOf(open - 1)) {
            .equal, .keyword_return, .equal_angle_bracket_right => true,
            .l_paren => f.tagOf(close + 1) == .r_paren,
            else => false,
        };
        const ends = switch (f.tagOf(close + 1)) {
            .semicolon, .r_paren, .comma => true,
            else => false,
        };
        if (!starts or !ends or !f.bare(open) or !f.bare(close - 1)) continue;
        if (mem.findScalar(u8, f.textOf(node), '\n') != null) continue;
        try e.replace(f.startOf(open), f.endOf(open), "");
        try e.replace(f.startOf(close), f.endOf(close), "");
    }
}

/// An empty line around a function or a test that takes more than one line, and before what documents it.
pub fn spaces(e: *Edits, f: File) !void {
    for (0..f.count()) |i| {
        const node = File.at(i);
        var buffer: [2]Node = undefined;
        const decl = if (node == .root)
            f.tree.containerDeclRoot()
        else
            f.tree.fullContainerDecl(&buffer, node) orelse continue;
        const members = decl.ast.members;
        for (members[0..members.len -| 1], 1..) |left, n| {
            const right = members[n];
            if (!isLong(f, left) and !isLong(f, right)) continue;
            var last = f.lastOf(left);
            if (f.tagOf(last + 1) == .semicolon or f.tagOf(last + 1) == .comma) last += 1;
            const line = mem.findScalarPos(u8, f.source, f.endOf(last), '\n') orelse continue;
            if (line > f.startOf(f.firstOf(right))) continue;
            if (line + 1 < f.source.len and f.source[line + 1] != '\n') try e.insert(line, "\n");
        }
    }
}

fn isLong(f: File, node: Node) bool {
    return switch (f.tree.nodeTag(node)) {
        .fn_decl, .test_decl => mem.findScalar(u8, f.textOf(node), '\n') != null,
        else => false,
    };
}
