const std = @import("std");
const Ast = std.zig.Ast;
const S = []const u8;
const ArrayList = std.ArrayList;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

pub const Function = struct {
    path: S,
    name: S,
    line: usize,
    end: usize,
    tokens: []const u64,
    lines: []const u32 = &.{},
    complexity: usize = 0,
    peak_line: usize = 0,
    branches: usize,
    depth: usize,
};

/// Distinguish flat guards from decisions buried in blocks. An else-if chain
/// remains flat. Data braces alone never contribute to the score.
pub const Score = struct {
    depth: usize = 0,
    total: usize = 0,
    branches: usize = 0,
    max_depth: usize = 0,
    peak: usize = 0,
    line: usize = 0,

    pub fn step(self: *Score, tag: enum { decision, alternative, chain, open, close, other }, line: u32) void {
        const cost: usize = switch (tag) {
            .decision => self.depth + 1,
            .alternative, .chain => 1,
            .open => {
                self.depth += 1;
                self.max_depth = @max(self.max_depth, self.depth);
                return;
            },
            .close => {
                self.depth -= 1;
                return;
            },
            .other => return,
        };
        self.branches += 1;
        self.total += cost;
        if (cost > self.peak) {
            self.peak = cost;
            self.line = line;
        }
    }

    pub fn finish(self: Score, f: *Function) void {
        f.depth = self.max_depth;
        f.branches = self.branches;
        f.complexity = self.total;
        f.peak_line = self.line;
    }
};

pub fn fixed(text: S) u64 {
    return std.hash.Wyhash.hash(0, text) | (1 << 63);
}

pub const Builder = struct {
    hashes: ArrayList(u64) = .empty,
    lines: ArrayList(u32) = .empty,
    ids: std.StringHashMapUnmanaged(u64) = .empty,

    pub fn clear(b: *Builder) void {
        b.hashes.clearRetainingCapacity();
        b.lines.clearRetainingCapacity();
        b.ids.clearRetainingCapacity();
    }

    pub fn add(b: *Builder, tmp: mem.Allocator, text: S, normalize: bool, line: u32) !void {
        const hash = if (normalize) id: {
            const id = try b.ids.getOrPut(tmp, text);
            if (!id.found_existing) id.value_ptr.* = b.ids.count();
            break :id id.value_ptr.*;
        } else fixed(text);
        try b.hashes.append(tmp, hash);
        try b.lines.append(tmp, line);
    }

    pub fn finish(b: Builder, a: mem.Allocator, f: *Function) !void {
        f.tokens = try a.dupe(u64, b.hashes.items);
        errdefer a.free(f.tokens);
        f.lines = try a.dupe(u32, b.lines.items);
    }
};

const Mark = struct {
    line: u32 = 1,
    field: bool = false,
    open: u32 = 0,
    close: u32 = 0,
};

/// Borrows path and source. Each body owns tokens and lines. Skip nested declarations
/// in their parents so each body token contributes to only one score.
pub fn extract(a: mem.Allocator, path: S, source: [:0]const u8, out: *ArrayList(Function)) !void {
    // The caller keeps a repository-wide arena. Discard parse data per file.
    var scratch = heap.ArenaAllocator.init(heap.page_allocator);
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
        line += mem.countScalar(u8, source[offset..start], '\n');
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
    var builder: Builder = .{};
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
        builder.clear();
        var score: Score = .{};
        var previous: std.zig.Token.Tag = .l_brace;
        var t = mark.open + 1;
        while (t < mark.close) : (t += 1) {
            if (marks[t].close != 0) {
                t = marks[t].close;
                continue;
            }
            const tag = tree.tokenTag(t);
            score.step(switch (tag) {
                .doc_comment, .container_doc_comment => continue,
                .keyword_if => if (previous == .keyword_else) .alternative else .decision,
                .keyword_for, .keyword_while, .keyword_switch => .decision,
                .keyword_catch, .keyword_orelse, .keyword_and, .keyword_or => .chain,
                .l_brace => .open,
                .r_brace => .close,
                else => .other,
            }, marks[t].line);
            const text = tree.tokenSlice(t);
            try builder.add(
                tmp,
                text,
                tag == .identifier and previous != .period and !marks[t].field and !literal(text),
                marks[t].line,
            );
            previous = tag;
        }
        score.finish(&f);
        try builder.finish(a, &f);
        errdefer a.free(f.tokens);
        errdefer a.free(f.lines);
        try out.append(a, f);
    }
}

fn literal(text: S) bool {
    for ([_]S{ "true", "false", "null", "undefined", "_" }) |word| if (mem.eql(u8, text, word)) return true;
    return false;
}

test "jank recognizes alpha-equivalent bodies and preserves references, fields, operators and literals" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var list: ArrayList(Function) = .empty;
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
    try testing.expectEqual(6, f.len);
    try testing.expectEqualStrings("two", f[1].name);
    try testing.expectEqual(4, f[1].line);
    try testing.expectEqual(7, f[1].end);
    try testing.expectEqualSlices(u64, f[0].tokens, f[1].tokens);
    for (f) |body| try testing.expectEqual(body.tokens.len, body.lines.len);
    for (f[1].lines) |line_number| try testing.expectEqual(6, line_number);
    for (f[2..]) |other| try testing.expect(!mem.eql(u64, f[0].tokens, other.tokens));
}

test "jank counts a method inside a returned struct separately" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var list: ArrayList(Function) = .empty;
    try extract(arena.allocator(), "factory.zig",
        \\fn factory() type {
        \\    return struct {
        \\        fn check() void { while (running) { if (done) { break; } } }
        \\    };
        \\}
    , &list);
    try testing.expectEqual(2, list.items.len);
    try testing.expectEqualSlices(u32, &.{ 2, 2, 2, 4, 4 }, list.items[0].lines);
    try testing.expectEqual(0, list.items[0].branches);
    try testing.expectEqual(1, list.items[0].depth);
    try testing.expectEqual(2, list.items[1].branches);
    try testing.expectEqual(2, list.items[1].depth);
    try testing.expectEqual(3, list.items[1].complexity);
}

test "jank keeps declared fields and boolean values distinct" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var list: ArrayList(Function) = .empty;
    try extract(arena.allocator(), "fields.zig",
        \\fn a() type { return struct { x: bool = true }; }
        \\fn b() type { return struct { y: bool = true }; }
        \\fn c() type { return struct { x: bool = false }; }
    , &list);
    try testing.expectEqual(3, list.items.len);
    for (list.items[1..]) |other| try testing.expect(!mem.eql(u64, list.items[0].tokens, other.tokens));
}

test "one switch decision, independent of dispatch table width" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var list: ArrayList(Function) = .empty;
    try extract(
        arena.allocator(),
        "table.zig",
        "fn f(n:u8) u8 {return switch(n){ 0 => 1, 1 => 2, else => 3 };}",
        &list,
    );
    try testing.expectEqual(1, list.items[0].branches);
}

test "jank shows the first deepest decision and distinguishes flat guards" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var list: ArrayList(Function) = .empty;
    try extract(arena.allocator(), "example.zig",
        \\fn a() void {
        \\    if (x) {
        \\        if (y) return;
        \\    }
        \\}
        \\fn b() void { if (x) return; if (y) return; }
    , &list);
    try testing.expectEqual(3, list.items[0].peak_line);
    try testing.expectEqual(3, list.items[0].complexity);
    try testing.expectEqual(2, list.items[1].complexity);
}
