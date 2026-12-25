//! What the passes of `dev tidy` share: a parsed file, facts about its nodes, and edits to its text.
const std = @import("std");
const Ast = std.zig.Ast;
const Allocator = std.mem.Allocator;
const Tag = std.zig.Token.Tag;
const S = []const u8;

pub const Node = Ast.Node.Index;
pub const Token = Ast.TokenIndex;

/// Edits against one text. An edit that meets an earlier one is left for the next round.
pub const Edits = struct {
    a: Allocator,
    list: std.ArrayList(Edit) = .empty,

    const Edit = struct {
        start: usize,
        end: usize,
        text: S,

        fn before(_: void, x: Edit, y: Edit) bool {
            return x.start < y.start;
        }
    };

    pub fn replace(e: *Edits, start: usize, end: usize, text: S) !void {
        std.debug.assert(start <= end);
        try e.list.append(e.a, .{ .start = start, .end = end, .text = text });
    }

    pub fn insert(e: *Edits, at: usize, text: S) !void {
        try e.replace(at, at, text);
    }

    pub fn apply(e: *Edits, source: S) ![:0]u8 {
        std.mem.sort(Edit, e.list.items, {}, Edit.before);
        var out: std.ArrayList(u8) = .empty;
        var at: usize = 0;
        for (e.list.items) |edit| {
            if (edit.start < at) continue;
            try out.appendSlice(e.a, source[at..edit.start]);
            try out.appendSlice(e.a, edit.text);
            at = edit.end;
        }
        try out.appendSlice(e.a, source[at..]);
        return out.toOwnedSliceSentinel(e.a, 0);
    }
};

/// A file that parses.
pub const File = struct {
    a: Allocator,
    tree: Ast,
    source: [:0]const u8,
    /// Nodes that stand as a statement: in a block, or as the body of an `if` or a loop that does.
    statements: std.DynamicBitSetUnmanaged,
    /// Of a body of such a statement: the statement.
    owners: std.AutoHashMapUnmanaged(Node, Node) = .empty,

    pub fn parse(a: Allocator, source: [:0]const u8) !File {
        const tree = try Ast.parse(a, source, .{ .recover = false });
        if (tree.errors.len != 0) return error.InvalidZig;
        var f: File = .{ .a = a, .tree = tree, .source = source, .statements = try .initEmpty(a, tree.nodes.len) };
        var todo: std.ArrayList(Node) = .empty;
        for (0..tree.nodes.len) |i| {
            var buffer: [2]Node = undefined;
            try todo.appendSlice(a, tree.blockStatements(&buffer, at(i)) orelse continue);
        }
        while (todo.pop()) |node| {
            f.statements.set(@backingInt(node));
            const branch = f.branches(node) orelse continue;
            for ([_]?Node{ branch.then, branch.other }) |maybe| {
                const body = maybe orelse continue;
                try todo.append(a, body);
                try f.owners.put(a, body, node);
            }
        }
        return f;
    }

    pub fn count(f: File) usize {
        return f.tree.nodes.len;
    }

    pub fn at(i: usize) Node {
        return @fromBackingInt(@intCast(i));
    }

    pub const Branch = struct { then: Node, other: ?Node, captures: bool };

    /// The bodies of an `if` or a loop.
    pub fn branches(f: File, node: Node) ?Branch {
        if (f.tree.fullIf(node)) |full| return .{
            .then = full.ast.then_expr,
            .other = full.ast.else_expr.unwrap(),
            .captures = full.payload_token != null or full.error_token != null,
        };
        if (f.tree.fullWhile(node)) |full| return .{
            .then = full.ast.then_expr,
            .other = full.ast.else_expr.unwrap(),
            .captures = full.payload_token != null or full.error_token != null,
        };
        if (f.tree.fullFor(node)) |full| return .{
            .then = full.ast.then_expr,
            .other = full.ast.else_expr.unwrap(),
            .captures = true,
        };
        return null;
    }

    pub fn isBlock(f: File, node: Node) bool {
        return switch (f.tree.nodeTag(node)) {
            .block, .block_semicolon, .block_two, .block_two_semicolon => true,
            else => false,
        };
    }

    /// The statements of a block without a label.
    pub fn plainBlock(f: File, node: Node, buffer: *[2]Node) ?[]const Node {
        if (f.tree.tokenTag(f.firstOf(node)) != .l_brace) return null;
        return f.tree.blockStatements(buffer, node);
    }

    pub fn firstOf(f: File, node: Node) Token {
        return f.tree.firstToken(node);
    }

    pub fn lastOf(f: File, node: Node) Token {
        return f.tree.lastToken(node);
    }

    pub fn tagOf(f: File, token: Token) Tag {
        return f.tree.tokenTag(token);
    }

    pub fn slice(f: File, token: Token) S {
        return f.tree.tokenSlice(token);
    }

    pub fn startOf(f: File, token: Token) usize {
        return f.tree.tokenStart(token);
    }

    pub fn endOf(f: File, token: Token) usize {
        return f.startOf(token) + f.slice(token).len;
    }

    pub fn textOf(f: File, node: Node) S {
        return f.source[f.startOf(f.firstOf(node))..f.endOf(f.lastOf(node))];
    }

    /// Whether only spaces stand between two neighbours.
    pub fn bare(f: File, left: Token) bool {
        return std.mem.findNone(u8, f.source[f.endOf(left)..f.startOf(left + 1)], " \n") == null;
    }

    /// The decls and fields of the file itself.
    pub fn members(f: File) []const Node {
        return f.tree.containerDeclRoot().ast.members;
    }
};

pub fn render(a: Allocator, source: [:0]const u8) ![:0]u8 {
    const tree = try Ast.parse(a, source, .{ .recover = false });
    if (tree.errors.len != 0) return error.InvalidZig;
    return a.dupeSentinel(u8, try tree.renderAlloc(a), 0);
}
