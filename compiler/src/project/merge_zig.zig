//! Use the AST for identity and boundaries. Keep trivia from the original buffer.
const std = @import("std");
const Piece = @import("../merge/mod.zig").Piece;
const A = std.mem.Allocator;
const Text = []const u8;
const Ast = std.zig.Ast;
const Node = Ast.Node.Index;
const Token = Ast.TokenIndex;
const mem = std.mem;
const testing = std.testing;
const Mode = enum { members, cases, elements };
const Error = A.Error || error{InvalidTree};

pub fn read(a: A, _: Text, text: Text) !?Piece {
    if (text.len >= std.math.maxInt(u32) or mem.findScalar(u8, text, 0) != null) return null;
    const tree = try Ast.parse(a, try a.dupeSentinel(u8, text, 0), .{});
    if (tree.errors.len != 0) return null;
    // Index body nodes by token so switches and literals are also found inside
    // functions, tests, and arbitrary expressions, without a second parser.
    const at = try a.alloc(Node, tree.tokens.len);
    @memset(at, .root);
    for (1..tree.nodes.len) |i| {
        const node: Node = @fromBackingInt(@intCast(i));
        var buf: [2]Node = undefined;
        if (tree.fullContainerDecl(&buf, node) != null or tree.fullSwitch(node) != null or
            tree.fullArrayInit(&buf, node) != null or emptyLiteral(tree, node))
            at[tree.nodeMainToken(node)] = node;
    }
    const reader = Reader{ .a = a, .tree = tree, .text = text, .at = at };
    var file = Piece{ .kind = "file", .text = text, .ordered = false };
    reader.children(&file, 0, reader.beginAt(0), tree.rootDecls(), .members, 0) catch |err| switch (err) {
        error.InvalidTree => return null,
        error.OutOfMemory => return err,
    };
    return file;
}

fn emptyLiteral(tree: Ast, node: Node) bool {
    // Zig parses .{} as an empty struct initializer, even for arrays.
    var buf: [2]Node = undefined;
    const init = tree.fullStructInit(&buf, node) orelse return false;
    return init.ast.fields.len == 0;
}

const Reader = struct {
    a: A,
    tree: Ast,
    text: Text,
    at: []const Node,

    fn after(self: Reader, token: Token) usize {
        return @as(usize, self.tree.tokenStart(token)) + self.tree.tokenSlice(token).len;
    }

    // Container docs belong to the enclosing declaration, even when its
    // first member is removed. Keep the newline after an opening brace.
    fn beginAt(self: Reader, first: Token) usize {
        var i = first;
        while (self.tree.tokenTag(i) == .container_doc_comment) i += 1;
        if (i == 0) return 0;
        const start = self.after(i - 1);
        const gap = self.text[start..self.tree.tokenStart(i)];
        if (mem.findScalar(u8, gap, '\n')) |nl| {
            if (mem.findScalar(u8, gap[0..nl], '/') == null) return start + nl + 1;
        }
        return start;
    }

    fn name(self: Reader, piece: *Piece, token: Token, kind: Text) void {
        piece.kind = kind;
        piece.name = self.text[self.tree.tokenStart(token)..self.after(token)];
        piece.key = piece.name;
    }

    fn identify(self: Reader, p: *Piece, node: Node, mode: Mode, first: Token, last: Token) void {
        const tree = self.tree;
        const start = tree.tokenStart(first);
        p.key = self.text[start..self.after(last)];
        switch (mode) {
            .elements => p.kind = "element",
            .cases => {
                const case = tree.fullSwitchCase(node).?;
                p.kind = "case";
                p.key = self.text[start..self.after(case.ast.arrow_token - 1)];
            },
            .members => {
                var buf: [1]Node = undefined;
                if (tree.fullVarDecl(node)) |v| {
                    self.name(p, v.ast.mut_token + 1, "binding");
                    if (v.ast.init_node.unwrap()) |init|
                        p.signature = self.text[start..tree.tokenStart(tree.firstToken(init))];
                } else if (tree.fullFnProto(&buf, node)) |f| {
                    if (f.name_token) |token| self.name(p, token, "fn");
                    p.signature = self.text[start..self.after(tree.lastToken(f.ast.proto_node))];
                } else if (tree.fullContainerField(node)) |f| {
                    self.name(p, f.ast.main_token, "field");
                } else if (tree.nodeTag(node) == .test_decl) {
                    p.kind = "test";
                    if (tree.nodeData(node).opt_token_and_node[0].unwrap()) |token| self.name(p, token, "test");
                }
            },
        }
    }

    fn children(
        self: Reader,
        parent: *Piece,
        offset: usize,
        begin: usize,
        nodes: []const Node,
        mode: Mode,
        depth: usize,
    ) Error!void {
        if (depth > 128) return error.InvalidTree;
        const tree = self.tree;
        const parts = try self.a.alloc(Piece, nodes.len);
        var pos = begin;
        for (nodes, parts) |node, *part| {
            const first = tree.firstToken(node);
            const last = tree.lastToken(node);
            const start = tree.tokenStart(first);
            if (start < pos or last < first or last + 1 >= tree.tokens.len) return error.InvalidTree;
            const next = tree.tokenTag(last + 1);
            const comma = mode != .members or tree.fullContainerField(node) != null;
            const missing = comma and next != .comma;
            const finish = if (next == .comma or next == .semicolon) last + 1 else last;
            var end = self.after(finish);
            if (end > offset + parent.text.len) return error.InvalidTree;
            // A same-line comment belongs to its left neighbor. With no
            // delimiter the next insertion needs a comma before the comment.
            const gap = self.text[end..tree.tokenStart(finish + 1)];
            var terminator: Text = if (missing) "," else "";
            if (mem.findScalar(u8, gap, '\n')) |nl| {
                if (!missing) {
                    end += nl + 1;
                } else if (mem.findScalar(u8, gap[0..nl], '/') != null) {
                    return error.InvalidTree;
                }
            } else if (tree.tokenTag(finish + 1) == .eof and mem.findScalar(u8, gap, '/') != null) {
                if (missing) return error.InvalidTree;
                end += gap.len;
                terminator = "\n";
            }
            if (end > offset + parent.text.len) return error.InvalidTree;
            part.* = .{
                .text = self.text[pos..end],
                .docs = self.text[pos..start],
                .terminator = terminator,
            };
            self.identify(part, node, mode, first, last);
            try self.bodies(part, pos, first, last, depth + 1);
            if (part.children.len == 0 and part.end == null) try self.statements(part, pos, node);
            pos = end;
        }
        parent.children = parts;
        parent.begin = begin - offset;
        parent.end = pos - offset;
    }

    fn statements(self: Reader, p: *Piece, offset: usize, node: Node) Error!void {
        const tree = self.tree;
        const block = if (tree.nodeTag(node) == .fn_decl)
            tree.nodeData(node).node_and_node[1]
        else if (tree.nodeTag(node) == .test_decl)
            tree.nodeData(node).opt_token_and_node[1]
        else
            return;
        var buf: [2]Node = undefined;
        const stmts = tree.blockStatements(&buf, block) orelse return;
        const cuts = try self.a.alloc(usize, stmts.len + 3);
        cuts[0] = 0;
        for (stmts, 1..) |stmt, i| cuts[i] = tree.tokenStart(tree.firstToken(stmt)) - offset;
        cuts[stmts.len + 1] = tree.tokenStart(tree.lastToken(block)) - offset;
        cuts[stmts.len + 2] = p.text.len;
        p.statements = cuts;
    }

    fn bodies(self: Reader, p: *Piece, offset: usize, first: Token, last: Token, depth: usize) Error!void {
        const tree = self.tree;
        var i = first;
        var start = offset;
        var parts: std.ArrayList(Piece) = .empty;
        while (i <= last) : (i += 1) {
            const node = self.at[i];
            if (node == .root) continue;
            const close = tree.lastToken(node);
            if (close > last or tree.tokenTag(close) != .r_brace) return error.InvalidTree;
            var buf: [2]Node = undefined;
            var ordered = false;
            var mode: Mode = .elements;
            var nodes: []const Node = &.{};
            if (tree.fullContainerDecl(&buf, node)) |container| {
                mode = .members;
                nodes = container.ast.members;
                ordered = container.layout_token != null;
                for (nodes) |member| {
                    const f = tree.fullContainerField(member) orelse continue;
                    if (tree.tokenTag(i) == .keyword_enum and f.ast.value_expr == .none) ordered = true;
                    if (tree.tokenTag(i) == .keyword_struct and f.ast.tuple_like) ordered = true;
                }
            } else if (tree.fullSwitch(node)) |sw| {
                mode = .cases;
                nodes = sw.ast.cases;
                for (nodes) |branch| {
                    const values = tree.fullSwitchCase(branch).?.ast.values;
                    if (values.len == 0) continue;
                    if (values.len > 1) {
                        ordered = true;
                        continue;
                    }
                    // Named constants can alias each other. Only distinct
                    // tags or canonical decimal literals establish disjointness.
                    const value = values[0];
                    const tag = tree.nodeTag(value);
                    if (tag == .enum_literal) continue;
                    const literal = tree.tokenSlice(tree.nodeMainToken(value));
                    if (tag != .number_literal or mem.findNone(u8, literal, "0123456789") != null or
                        (literal.len > 1 and literal[0] == '0')) ordered = true;
                }
            } else if (tree.fullArrayInit(&buf, node)) |arr| {
                nodes = arr.ast.elements;
            }
            var open = (if (nodes.len == 0) close else tree.firstToken(nodes[0])) -| 1;
            while (open > i and tree.tokenTag(open) != .l_brace) open -= 1;
            if (tree.tokenTag(open) != .l_brace) return error.InvalidTree;
            var body = Piece{
                .kind = "body",
                .key = self.text[tree.tokenStart(i)..self.after(open)],
                .text = self.text[start..self.after(close)],
                .ordered = ordered,
            };
            try self.children(&body, start, self.beginAt(open + 1), nodes, mode, depth);
            try parts.append(self.a, body);
            start = self.after(close);
            i = close;
        }
        if (parts.items.len == 1) {
            const body = parts.items[0];
            p.begin = body.begin;
            p.end = body.end;
            p.children = body.children;
            p.ordered = body.ordered;
        } else if (parts.items.len > 1) {
            p.children = parts.items;
            p.end = start - offset;
        }
    }
};

fn check(base: Text, ours: Text, theirs: Text, expected: ?Text) !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const result = try @import("merge.zig").merge(a, "file.zig", base, ours, theirs);
    if (expected) |text| {
        try testing.expect(result.conflicts.len == 0);
        try testing.expectEqualStrings(text, result.text);
        try testing.expect(try read(a, "file.zig", result.text) != null);
    } else {
        try testing.expect(result.conflicts.len == 1);
        try testing.expect(mem.findScalar(u8, result.text, '|') != null);
    }
}

test "merge Zig preserves one side and identical additions byte for byte" {
    const base = "//! Lib\r\nconst x = 0;\r\n";
    const added = base ++ "// words\r\ntest \"bytes\" {} // note";
    try check(base, base, added, added);
    try check(base, added, base, added);
    try check(base, added, added, added);
    try check(added, added, added, added);
    const documented = base ++ "/// words\r\nconst y = 1; // note";
    try check(base, documented, documented, documented);
    try check(base, added, "//! Lib\r\nconst x = 1;\r\ntest \"bytes\" {}\r\n", null);
}

test "merge Zig appends both list entries and supplies the interior comma" {
    const prefix = "const files = &.{ \"a\", \"b\"";
    try check(prefix ++ " };", prefix ++ ", \"c\" };", prefix ++ ", \"d\" };", prefix ++ ", \"c\", \"d\" };");
}

test "merge Zig fields, tests and comments follow their names" {
    const start = "const S = struct {\n    a: u32, // a\n";
    const end = "};\n";
    const b = "    /// b\n    b: u32,\n";
    const c = "    // c\n    c: u32,\n";
    try check(start ++ end, start ++ b ++ end, start ++ c ++ end, start ++ b ++ c ++ end);
    try check("", "test \"a\" {}\n", "test \"b\" {}\n", "test \"a\" {}\ntest \"b\" {}\n");
    try check("", "const a = 1; // a", "const b = 2;", "const a = 1; // a\nconst b = 2;");
}

test "merge Zig recurses through switch cases in a function" {
    const start = "fn f(x: u8) u8 { return switch (x) { 0 => 0,";
    const end = " else => 3, }; }";
    try check(start ++ end, start ++ " 1 => 1," ++ end, start ++ " 2 => 2," ++ end, start ++ " 1 => 1, 2 => 2," ++ end);
    try check(start ++ end, start ++ " 1...4 => 1," ++ end, start ++ " 3 => 2," ++ end, null);
    try check(start ++ end, start ++ " 0x1 => 1," ++ end, start ++ " 1 => 2," ++ end, null);
}

test "merge Zig rejects concurrent additions with implied layout or order" {
    try check(
        "const S = extern struct {};",
        "const S = extern struct { a: u8, };",
        "const S = extern struct { b: u8, };",
        null,
    );
    try check("const E = enum { a };", "const E = enum { a, b };", "const E = enum { a, c };", null);
    try check("fn f() void {\n}\n", "fn f() void {\n a();\n}\n", "fn f() void {\n b();\n}\n", null);
}

test "merge Zig carries edits across a rename but conflicts on deletion" {
    const base = "const before = 0;\n";
    const changed = "const before = 1;\n";
    try check(base, "const after = 0;\n", changed, "const after = 1;\n");
    try check(base, "", changed, null);
}

test "merge Zig keeps independent edits outside the conflicting item" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const result = try @import("merge.zig").merge(
        arena.allocator(),
        "x.zig",
        "const a = 0;\nconst b = 0;\n",
        "const a = 1;\nconst b = 0;\n",
        "const a = 2;\nconst b = 3;\n",
    );
    try testing.expect(result.conflicts.len == 1);
    try testing.expect(mem.endsWith(u8, result.text, "const b = 3;\n"));
}
