//! Review source impls before changing the owning package. Expansion, trait
//! resolution and the declaration order of fields still need a package check.
const std = @import("std");
const syntax = @import("rust_lexer");
const r = @import("run.zig");
const S = []const u8;
const Index = syntax.tree.Index;
const Token = syntax.tree.Token;
const testing = std.testing;

pub const usage =
    \\dev end-impl FILE...          list DropWith impls and field-only candidates
    \\dev end-impl --omit FILE      print the source without those candidates for review
    \\  Counts source impls, excluding examples and unexpanded macro bodies.
    \\  Review the fields, order, bounds and explicit callers before applying.
    \\
;

const Row = struct { start: usize, end: usize, fields: bool };

const File = struct {
    tree: syntax.tree.Tree,
    tokens: syntax.Tokens,

    fn named(f: File, token: Token, spelling: S) bool {
        return r.eql(f.tokens.symbols.?.get(f.tokens.text.at(@backingInt(token))), spelling);
    }

    fn forwards(f: File, a: std.mem.Allocator, body: Index, param: Index) !bool {
        if (f.tree.tag(body) != .lazy_body or f.tree.tag(param) != .param) return false;
        const pat = f.tree.as(.param, param).pat;
        if (f.tree.tag(pat) != .pat_bind) return false;
        const cx = f.tokens.text.at(@backingInt(f.tree.as(.pat_bind, pat).name));
        const span = f.tree.as(.lazy_body, body).body;
        const parsed = try syntax.parse(a, &f.tokens, .block, @backingInt(span.start));
        const tree = &parsed.tree;
        if (tree.faults().len != 0 or parsed.end != @backingInt(span.end)) return false;
        const statements = tree.list(tree.as(.block, parsed.node).stmts);
        if (statements.len == 0) return false;
        for (statements) |stmt| {
            if (tree.tag(stmt) != .stmt_expr) return false;
            const expr = tree.as(.stmt_expr, stmt);
            if (expr.attrs.len != 0 or tree.tag(expr.value) != .expr_method) return false;
            const call = tree.as(.expr_method, expr.value);
            if (!f.named(call.name, "drop_with") or call.args.len != 1 or tree.tag(call.receiver) != .expr_field) {
                return false;
            }
            const base = tree.as(.expr_field, call.receiver).value;
            if (tree.tag(base) != .expr_path or f.tokens.tags[@backingInt(tree.token(base))] != .kw_self) return false;
            const arg = tree.list(call.args)[0];
            if (tree.tag(arg) != .expr_path) return false;
            const path = tree.as(.path, tree.as(.expr_path, arg).path);
            if (path.segments.len != 1 or f.tokens.text.at(@backingInt(tree.token(arg))) != cx) return false;
        }
        return true;
    }

    fn rows(a: std.mem.Allocator, source: S) ![]const Row {
        return readEdition(a, source, .blaze) catch |err| {
            if (err != error.Syntax) return err;
            return readEdition(a, source, .blaze2027);
        };
    }

    fn readEdition(a: std.mem.Allocator, source: S, comptime edition: anytype) ![]const Row {
        var symbols: syntax.Symbols = undefined;
        try symbols.init(a);
        const tokens = try syntax.lex(a, &symbols, source, edition);
        const tree = (try syntax.parse(a, &tokens, .file, 0)).tree;
        if (tree.faults().len != 0) return error.Syntax;
        const f: File = .{ .tree = tree, .tokens = tokens };
        var out: std.ArrayList(Row) = .empty;
        for (1..tree.len()) |i| {
            const id: Index = @fromBackingInt(@as(u32, @intCast(i)));
            if (tree.tag(id) != .item_impl) continue;
            const impl = tree.as(.item_impl, id);
            if (impl.trait == .none) continue;
            const segments = tree.list(tree.as(.path, impl.trait).segments);
            if (segments.len == 0 or !f.named(tree.token(segments[segments.len - 1]), "DropWith")) continue;
            const start = @backingInt(tree.token(id));
            const offset = tokens.starts.?.at(start);
            var row: Row = .{ .start = offset, .end = offset, .fields = false };
            if (impl.items.len == 1 and impl.attrs.len == 0 and tokens.tags[start] == .kw_impl) {
                const member = tree.list(impl.items)[0];
                if (tree.tag(member) == .item_fn) {
                    const method = tree.as(.item_fn, member);
                    if (method.params.len == 2 and
                        f.named(method.name, "drop_with") and
                        try f.forwards(a, method.body, tree.list(method.params)[1]))
                    {
                        const at = @backingInt(tree.as(.lazy_body, method.body).body.end);
                        if (at < tokens.tags.len and tokens.tags[at] == .r_brace) {
                            row.end = tokens.starts.?.at(at) + 1;
                            const text = source[offset..row.end];
                            row.fields = std.mem.find(u8, text, "//") == null and std.mem.find(u8, text, "/*") == null;
                        }
                    }
                }
            }
            try out.append(a, row);
        }
        return out.items;
    }
};

pub fn run(d: *r.Dev, args: []const S) !r.Exit {
    if (args.len == 0) return error.Usage;
    const omit = r.eql(args[0], "--omit");
    if (omit and args.len != 2) return error.Usage;
    var count: usize = 0;
    var candidates: usize = 0;
    for (args[@intFromBool(omit)..]) |path| {
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const source = try d.read(path);
        const rows = File.rows(arena.allocator(), source) catch |err| {
            try d.note("while reading {s}\n", .{path});
            return err;
        };
        var last: usize = 0;
        for (rows) |row| {
            count += 1;
            candidates += @intFromBool(row.fields);
            if (!omit) {
                try d.say("{s}:{d} {s}\n", .{
                    path,
                    std.mem.count(u8, source[0..row.start], "\n") + 1,
                    if (row.fields) "fields" else "review",
                });
            } else if (row.fields) {
                try d.say("{s}", .{source[last..row.start]});
                last = row.end;
            }
        }
        if (omit) try d.say("{s}", .{source[last..]});
    }
    if (!omit) try d.say("{d} impls, {d} field-only candidates\n", .{ count, candidates });
    return .ok;
}

test "end-impl only omits direct field calls forwarding the same binding" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const source =
        \\// impl DropWith<A> for Example {}
        \\impl DropWith<A> for X { fn drop_with(self, a:A){self.x.drop_with(a);self.y.drop_with(a);} }
        \\impl DropWith<A> for Y { fn drop_with(self, a:A){self.x.drop_with(other);} }
        \\impl DropWith<A> for Z { fn drop_with(self, a:A){self.release(a);} }
    ;
    const rows = try File.rows(arena.allocator(), source);
    try testing.expectEqual(3, rows.len);
    try testing.expect(rows[0].fields and !rows[1].fields and !rows[2].fields);
    try testing.expectEqualStrings("}\nimpl", source[rows[0].end - 1 ..][0..6]);
    const current = try File.rows(arena.allocator(),
        \\type Wrapper(x: X)
        \\impl DropWith<A> for Wrapper { fn drop_with(move self, move a:A){self.x.drop_with(a);} }
    );
    try testing.expectEqual(1, current.len);
    try testing.expect(current[0].fields);
}
