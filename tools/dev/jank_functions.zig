const std = @import("std");
const Ast = std.zig.Ast;
const S = []const u8;

pub const Function = struct {
    path: S,
    name: S,
    line: usize,
    end: usize,
    tokens: []const u64,
    lines: []const u32 = &.{},
    branches: usize,
    depth: usize,
};

const Mark = struct {
    line: u32 = 1,
    field: bool = false,
    open: u32 = 0,
    close: u32 = 0,
};

/// Borrows path and source. Each body owns tokens and lines. Skip nested declarations
/// in their parents so each body token contributes to only one score.
pub fn extract(a: std.mem.Allocator, path: S, source: [:0]const u8, out: *std.ArrayList(Function)) !void {
    // The caller keeps a repository-wide arena. Discard parse data per file.
    var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    var tree = try Ast.parse(tmp, source, .{ .recover = false });
    defer tree.deinit(tmp);
    if (tree.errors.len != 0) return error.InvalidZig;

    const marks = try tmp.alloc(Mark, tree.tokens.len);
    var offset: usize = 0;
    var line: usize = 1;
    for (marks, 0..) |*mark, i| {
        const start = tree.tokenStart(@intCast(i));
        line += std.mem.countScalar(u8, source[offset..start], '\n');
        mark.* = .{ .line = @intCast(line) };
        offset = start;
    }
    for (0..tree.nodes.len) |i| {
        const node: Ast.Node.Index = @fromBackingInt(@intCast(i));
        const mark = &marks[tree.nodeMainToken(node)];
        switch (tree.nodeTag(node)) {
            .fn_decl => mark.open = tree.nodeMainToken(tree.nodeData(node).node_and_node[1]),
            .test_decl => {},
            .container_field_init, .container_field_align, .container_field => {
                mark.field = true;
                continue;
            },
            else => continue,
        }
        mark.close = tree.lastToken(node);
    }
    var hashes: std.ArrayList(u64) = .empty;
    var lines: std.ArrayList(u32) = .empty;
    var index: u32 = 0;
    while (index < marks.len) : (index += 1) {
        const mark = marks[index];
        if (mark.close == 0) continue;
        if (mark.open == 0) {
            index = mark.close;
            continue;
        }
        var f = Function{
            .path = path,
            .name = tree.tokenSlice(index + 1),
            .line = mark.line,
            .end = marks[mark.close].line,
            .tokens = &.{},
            .branches = 0,
            .depth = 0,
        };
        hashes.clearRetainingCapacity();
        lines.clearRetainingCapacity();
        var ids: std.StringHashMapUnmanaged(u64) = .empty;
        var previous: std.zig.Token.Tag = .l_brace;
        var depth: usize = 0;
        var t = mark.open + 1;
        while (t < mark.close) : (t += 1) {
            if (marks[t].close != 0) {
                t = marks[t].close;
                continue;
            }
            const tag = tree.tokenTag(t);
            switch (tag) {
                .doc_comment, .container_doc_comment => continue,
                .keyword_if, .keyword_for, .keyword_while, .keyword_catch, .keyword_orelse, .keyword_and, .keyword_or, .keyword_switch => f.branches += 1,
                .l_brace => {
                    depth += 1;
                    f.depth = @max(depth, f.depth);
                },
                .r_brace => depth -= 1,
                else => {},
            }
            const text = tree.tokenSlice(t);
            if (tag == .identifier and previous != .period and !marks[t].field and !literal(text)) {
                const id = try ids.getOrPut(tmp, text);
                if (!id.found_existing) id.value_ptr.* = ids.count();
                try hashes.append(tmp, id.value_ptr.*);
            } else {
                // Disjoint from first-use IDs, which fit in a token index.
                try hashes.append(tmp, std.hash.Wyhash.hash(0, text) | (1 << 63));
            }
            try lines.append(tmp, marks[t].line);
            previous = tag;
        }
        f.tokens = try a.dupe(u64, hashes.items);
        errdefer a.free(f.tokens);
        f.lines = try a.dupe(u32, lines.items);
        errdefer a.free(f.lines);
        try out.append(a, f);
    }
}

fn literal(text: S) bool {
    for ([_]S{ "true", "false", "null", "undefined", "_" }) |word| if (std.mem.eql(u8, text, word)) return true;
    return false;
}

test "jank recognizes alpha-equivalent bodies and preserves references, fields, operators and literals" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var list: std.ArrayList(Function) = .empty;
    try extract(arena.allocator(), "x.zig",
        \\extern fn prototype() void;
        \\test "ignore" { const X = struct { fn helper() void {} }; }
        \\fn one(x: X) u32 { return x.size + x.size + 2; }
        \\pub fn two(y: Y) u32 {
        \\    // trivia
        \\    return y.size + y.size + 2;
        \\}
        \\fn three() u32 { return x.size + y.size + 2; }
        \\fn four() u32 { return x.size + x.size + 3; }
        \\fn five() u32 { return x.size + x.len + 2; }
        \\fn six() u32 { return x.size - x.size + 2; }
    , &list);
    const f = list.items;
    try std.testing.expectEqual(6, f.len);
    try std.testing.expectEqualStrings("two", f[1].name);
    try std.testing.expectEqual(4, f[1].line);
    try std.testing.expectEqual(7, f[1].end);
    try std.testing.expectEqualSlices(u64, f[0].tokens, f[1].tokens);
    for (f) |body| try std.testing.expectEqual(body.tokens.len, body.lines.len);
    for (f[1].lines) |line_number| try std.testing.expectEqual(6, line_number);
    for (f[2..]) |other| try std.testing.expect(!std.mem.eql(u64, f[0].tokens, other.tokens));
}

test "jank counts a method inside a returned struct separately" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var list: std.ArrayList(Function) = .empty;
    try extract(arena.allocator(), "factory.zig",
        \\fn factory() type {
        \\    return struct {
        \\        fn check() void { while (running) { if (done) { break; } } }
        \\    };
        \\}
    , &list);
    try std.testing.expectEqual(2, list.items.len);
    try std.testing.expectEqualSlices(u32, &.{ 2, 2, 2, 4, 4 }, list.items[0].lines);
    try std.testing.expectEqual(0, list.items[0].branches);
    try std.testing.expectEqual(1, list.items[0].depth);
    try std.testing.expectEqual(2, list.items[1].branches);
    try std.testing.expectEqual(2, list.items[1].depth);
}

test "jank keeps declared fields and boolean values distinct" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var list: std.ArrayList(Function) = .empty;
    try extract(arena.allocator(), "fields.zig",
        \\fn a() type { return struct { x: bool = true }; }
        \\fn b() type { return struct { y: bool = true }; }
        \\fn c() type { return struct { x: bool = false }; }
    , &list);
    try std.testing.expectEqual(3, list.items.len);
    for (list.items[1..]) |other| try std.testing.expect(!std.mem.eql(u64, list.items[0].tokens, other.tokens));
}

test "one switch decision, independent of dispatch table width" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var list: std.ArrayList(Function) = .empty;
    try extract(arena.allocator(), "table.zig", "fn f(n:u8) u8 {return switch(n){ 0 => 1, 1 => 2, else => 3 };}", &list);
    try std.testing.expectEqual(1, list.items[0].branches);
}
