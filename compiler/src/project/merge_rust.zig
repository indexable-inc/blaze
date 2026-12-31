//! Keys come from the full parser. Keep offsets in the original buffer, including
//! trivia that does not survive interning or macro expansion.
const std = @import("std");
const t = @import("../rust/syntax/tree.zig");
const Tokens = @import("../rust/syntax/tokens.zig").Tokens;
const Piece = @import("../merge/mod.zig").Piece;
const A = std.mem.Allocator;
const S = []const u8;
const mem = std.mem;
const testing = std.testing;
const paths = @import("../rust/paths.zig");

pub fn read(a: A, path: S, text: S) !?Piece {
    const symbols = try a.create(@import("../rust/symbols.zig").Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const edition: @import("../rust/edition.zig").Edition = if (paths.isBlazeFile(path)) .blaze2027 else .rust2024;
    var tokens = @import("../rust/syntax/source.zig").lexInto(
        a,
        a,
        symbols,
        text,
        edition,
        .spelled,
        path,
    ) catch |err| switch (err) {
        error.SourceTooLarge => return null,
        error.OutOfMemory => return err,
    };
    // The two sides and their base can be from before and after `type` took the place of `struct` and `enum`.
    const parsed = try @import("../rust/syntax/parse.zig").parseOlder(a, &tokens);
    const tree = &parsed.tree;
    if (tree.faults().len != 0 or tree.tag(.none) != .root) return null;
    var r: Reader = .{ .a = a, .text = text, .tokens = &tokens, .tree = tree };
    for (1..tree.len()) |i| {
        const n: t.Index = @fromBackingInt(@as(u32, @intCast(i)));
        if (tree.tag(n) == .expr_match) try r.matches.put(a, r.token(n), n);
    }
    var root: Piece = .{ .text = text, .kind = "file" };
    const items = tree.list(tree.as(.root, .none).items);
    try r.fill(&root, 0, items, tokens.tags.len - 1, false, null);
    return root;
}

/// What stands between two members of a list.
const Between = enum {
    comma,
    pipe,

    fn tag(b: Between) @import("../rust/syntax/tokens.zig").Tag {
        return switch (b) {
            .comma => .comma,
            .pipe => .pipe,
        };
    }

    fn text(b: Between) S {
        return switch (b) {
            .comma => ",",
            .pipe => "|",
        };
    }
};

const Reader = struct {
    a: A,
    text: S,
    tokens: *const Tokens,
    tree: *const t.Tree,
    matches: std.AutoHashMapUnmanaged(usize, t.Index) = .empty,

    fn token(r: Reader, n: t.Index) usize {
        return @backingInt(r.tree.token(n));
    }

    fn start(r: Reader, i: usize) usize {
        return r.tokens.starts.?.at(i);
    }

    fn word(r: Reader, i: usize) S {
        const len = r.tokens.symbols.?.get(r.tokens.text.at(i)).len;
        const raw: usize = if (r.tokens.tags[i] == .raw_ident) 2 else 0;
        return r.text[r.start(i)..][0 .. raw + len];
    }

    // A declaration's token skips its outer attributes. Inner attributes
    // belong to the enclosing item and come after its token.
    fn first(r: Reader, n: t.Index) usize {
        const at = r.token(n);
        inline for (comptime std.meta.fieldNames(t.Node)) |tag| {
            if (comptime @hasField(@FieldType(t.Node, tag), "attrs")) {
                const kind = @field(t.Tag, tag);
                if (r.tree.tag(n) == kind) {
                    const attrs = r.tree.list(r.tree.as(kind, n).attrs);
                    if (attrs.len != 0) return @min(at, r.token(attrs[0]));
                }
            }
        }
        return at;
    }

    // Split after a trailing line comment, before any leading comment.
    fn boundary(r: Reader, i: usize) usize {
        if (i == 0) {
            const mark: usize = if (mem.startsWith(u8, r.text, "\xef\xbb\xbf")) 3 else 0;
            const prefix = r.text[mark..r.start(i)];
            if (mem.startsWith(u8, prefix, "#!")) {
                return mark + (if (mem.findScalar(u8, prefix, '\n')) |nl| nl + 1 else prefix.len);
            }
            return mark;
        }
        // A string or doc token can itself contain comment delimiters.
        const token_start = r.start(i - 1);
        const tag = r.tokens.tags[i - 1];
        var prev = token_start;
        if (tag == .doc_inner or tag == .doc_outer) {
            prev += @import("../rust/syntax/source.zig").comment(r.text, prev).len;
        } else {
            for (0..r.word(i - 1).len) |_| {
                if (mem.startsWith(u8, r.text[prev..], "\r\n")) prev += 1;
                prev += 1;
            }
        }
        const gap = r.text[prev..r.start(i)];
        if (mem.findScalar(u8, gap, '\n')) |nl| {
            if (mem.findScalar(u8, gap[0..nl], '/')) |slash| {
                if (gap[slash + 1] == '*') return prev + slash;
            }
            return prev + nl + 1;
        }
        if (mem.find(u8, gap, "/*")) |block| return prev + block;
        return r.start(i);
    }

    fn fill(
        r: Reader,
        p: *Piece,
        offset: usize,
        list: []const t.Index,
        stop: usize,
        ordered: bool,
        between: ?Between,
    ) A.Error!void {
        const children = try r.a.alloc(Piece, list.len);
        var lo = r.boundary(if (list.len == 0) stop else r.first(list[0]));
        p.begin = lo - offset;
        p.ordered = ordered;
        for (list, 0..) |n, i| {
            const next = if (i + 1 < list.len) r.first(list[i + 1]) else stop;
            const hi = r.boundary(next);
            const separated = if (between) |b| r.tokens.tags[next - 1] == b.tag() else false;
            const end = next - @intFromBool(separated);
            children[i] = try r.child(n, lo, hi, end);
            // A trailing comment hides an existing separator from a byte suffix
            // check. Only the final child can need one on a later append.
            if (between) |b| {
                if (next == stop and !separated) {
                    children[i].terminator = b.text();
                }
            }
            if (r.tokens.tags[next] == .eof and mem.find(u8, r.text[r.start(next - 1)..hi], "//") != null) {
                children[i].terminator = "\n";
            }
            lo = hi;
        }
        p.end = lo - offset;
        p.children = children;
    }

    fn child(r: Reader, n: t.Index, lo: usize, hi: usize, end: usize) A.Error!Piece {
        const tag = r.tree.tag(n);
        const at = r.token(n);
        const from = r.start(at);
        var p: Piece = .{ .text = r.text[lo..hi], .kind = @tagName(tag), .docs = r.text[lo..from] };
        inline for (comptime std.meta.fieldNames(t.Node)) |label| {
            const T = @FieldType(t.Node, label);
            if (comptime @hasField(T, "name") and @FieldType(T, "name") == t.Token) {
                const kind = @field(t.Tag, label);
                if (tag == kind) p.name = r.word(@backingInt(r.tree.as(kind, n).name));
            }
        }
        if (tag == .field) {
            if (r.tree.as(.field, n).name.unwrap()) |name| p.name = r.word(@backingInt(name));
        }
        p.key = if (p.name.len != 0) p.name else mem.trimEnd(u8, r.text[from..r.start(end)], " \r\t\n");
        if (tag == .item_struct or tag == .item_union or tag == .variant) {
            const data = if (tag == .item_struct)
                r.tree.as(.item_struct, n).data
            else if (tag == .item_union)
                r.tree.as(.item_union, n).data
            else
                r.tree.as(.variant, n).data;
            if (r.tree.tag(data) == .data_record) {
                const open = r.token(data);
                const close = r.closing(open, end);
                if (close < end) {
                    try r.fill(
                        &p,
                        lo,
                        r.tree.list(r.tree.as(.data_record, data).fields),
                        close,
                        r.layout(r.first(n), at),
                        .comma,
                    );
                }
            }
        } else if (tag == .item_enum) {
            const variants = r.tree.list(r.tree.as(.item_enum, n).variants);
            var ordered = false;
            for (variants) |v| {
                if (r.tree.as(.variant, v).discriminant == .none) {
                    ordered = true;
                    break;
                }
            }
            // `enum E { A, B }`, or `type E { A | B }`.
            const older = r.tokens.tags[@backingInt(r.tree.as(.item_enum, n).name) - 1] == .kw_enum;
            try r.fill(&p, lo, variants, end - 1, ordered, if (older) .comma else .pipe);
        } else if (tag == .item_impl or
            tag == .item_trait or
            tag == .item_foreign_mod or
            (tag == .item_mod and r.tree.as(.item_mod, n).inline_ == .inline_))
        {
            const members = if (tag == .item_trait)
                r.tree.as(.item_trait, n).items
            else if (tag == .item_mod)
                r.tree.as(.item_mod, n).items
            else if (tag == .item_impl)
                r.tree.as(.item_impl, n).items
            else
                r.tree.as(.item_foreign_mod, n).items;
            const open = r.opening(at, end - 1);
            p.signature = r.text[from..r.start(open)];
            if (tag == .item_impl) {
                const impl = r.tree.as(.item_impl, n);
                const target = if (impl.trait != .none) impl.trait else impl.self;
                var limit = r.token(impl.self);
                while (limit < open and r.tokens.tags[limit] != .kw_where) limit += 1;
                p.key = mem.trimEnd(u8, r.text[r.start(r.token(target))..r.start(limit)], " \t\r\n");
            } else if (tag == .item_foreign_mod) p.key = p.signature;
            try r.fill(&p, lo, r.tree.list(members), end - 1, false, null);
        } else if (tag == .item_use or tag == .use_tree) {
            const use = if (tag == .item_use) r.tree.as(.item_use, n).tree else n;
            const use_end = if (tag == .item_use) end - 1 else end;
            const u = r.tree.as(.use_tree, use);
            const limit = if (u.kind == .nested) r.opening(r.token(use), use_end - 1) else use_end;
            p.key = mem.trimEnd(u8, r.text[r.start(r.token(use))..r.start(limit)], " \t\r\n");
            if (u.kind == .nested) try r.fill(&p, lo, r.tree.list(u.children), use_end - 1, false, .comma);
        } else if (tag == .item_fn) {
            const body = r.tree.as(.item_fn, n).body;
            const limit = if (body == .none) end - 1 else r.token(body);
            p.signature = r.text[from..r.start(limit)];
            try r.matchGroups(&p, lo, limit, end);
            if (body != .none and r.tree.tag(body) == .block and p.children.len == 0) {
                const stmts = r.tree.list(r.tree.as(.block, body).stmts);
                const cuts = try r.a.alloc(usize, stmts.len + 3);
                cuts[0] = 0;
                for (stmts, 1..) |stmt, i| cuts[i] = r.boundary(r.first(stmt)) - lo;
                cuts[stmts.len + 1] = r.boundary(end - 1) - lo;
                cuts[stmts.len + 2] = hi - lo;
                p.statements = cuts;
            }
        } else if (tag == .arm) {
            const arm = r.tree.as(.arm, n);
            var arrow = r.token(arm.pat);
            while (arrow < end and r.tokens.tags[arrow] != .fat_arrow) arrow += 1;
            p.key = mem.trimEnd(u8, r.text[r.start(r.token(arm.pat))..r.start(arrow)], " \t\r\n");
            try r.matchGroups(&p, lo, arrow, end);
        }
        return p;
    }

    fn layout(r: Reader, first_token: usize, stop: usize) bool {
        for (first_token..stop) |i| {
            if (r.tokens.tags[i] == .ident and mem.eql(u8, r.word(i), "repr")) return true;
        }
        return false;
    }

    fn opening(r: Reader, limit: usize, close: usize) usize {
        var i = close;
        var depth: usize = 1;
        while (i > limit) {
            i -= 1;
            if (r.tokens.tags[i] == .r_brace) depth += 1;
            if (r.tokens.tags[i] == .l_brace) depth -= 1;
            if (depth == 0) break;
        }
        return i;
    }

    /// The end of the group that `open` starts, a brace or the parenthesis of `type S(x: T)`.
    fn closing(r: Reader, open: usize, limit: usize) usize {
        std.debug.assert(r.tokens.tags[open] == .l_brace or r.tokens.tags[open] == .l_paren);
        var depth: usize = 0;
        for (open..limit) |i| {
            switch (r.tokens.tags[i]) {
                .l_brace, .l_paren, .l_bracket => depth += 1,
                .r_brace, .r_paren, .r_bracket => depth -= 1,
                else => {},
            }
            if (depth == 0) return i;
        }
        return limit;
    }

    fn matchGroups(r: Reader, p: *Piece, lo: usize, from: usize, end: usize) A.Error!void {
        var i = from;
        var groups: std.ArrayList(Piece) = .empty;
        while (i < end) : (i += 1) {
            if (r.tokens.tags[i] != .kw_match) continue;
            const n = r.matches.get(i) orelse continue;
            const arms = r.tree.list(r.tree.as(.expr_match, n).arms);
            var open = if (arms.len == 0) i + 1 else r.first(arms[0]);
            if (arms.len == 0) {
                while (open < end and r.tokens.tags[open] != .l_brace) open += 1;
                if (open == end or open + 1 >= end or r.tokens.tags[open + 1] != .r_brace) continue;
            } else {
                while (open > i and r.tokens.tags[open] != .l_brace) open -= 1;
            }
            if (open == i) continue;
            const close = r.closing(open, end);
            if (close >= end) continue;
            const begin = if (groups.items.len == 0) r.start(i) else lo + p.end.?;
            const finish = r.start(close) + 1;
            if (groups.items.len == 0) p.begin = begin - lo;
            var group: Piece = .{
                .kind = "match",
                .key = r.text[r.start(i)..r.start(open)],
                .text = r.text[begin..finish],
            };
            // Only distinct canonical integer patterns are visibly disjoint.
            var ordered = false;
            for (arms) |arm| {
                const pat = r.token(r.tree.as(.arm, arm).pat);
                const word_text = r.word(pat);
                if (r.tokens.tags[pat] != .int_lit or
                    r.tokens.tags[pat + 1] != .fat_arrow or
                    word_text.len == 0 or
                    (word_text.len > 1 and word_text[0] == '0') or
                    mem.findNone(u8, word_text, "0123456789") != null)
                {
                    ordered = true;
                }
            }
            try r.fill(&group, begin, arms, close, ordered, .comma);
            try groups.append(r.a, group);
            p.end = finish - lo;
            i = close;
        }
        p.children = groups.items;
    }
};

fn check(path: S, base: S, ours: S, theirs: S, expected: ?S) !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const result = try @import("merge.zig").merge(a, path, base, ours, theirs);
    if (expected) |clean| {
        try testing.expectEqualStrings(clean, result.text);
        try testing.expect(result.conflicts.len == 0);
    } else {
        try testing.expect(result.conflicts.len != 0);
    }
}

test "merge Rust and Blaze pieces with comments, attributes and imports" {
    for ([_]S{ "m.rs", "m.bl" }) |path| {
        const a = "/// a\r\n#[inline]\r\nfn a() {} // stays\r\n";
        const b = "fn b() {}";
        const c = "fn b() { f(); }";
        const d = "fn b() { g(); }";
        try check(path, a ++ b, a ++ b, a ++ b, a ++ b);
        try check(path, a ++ b, a ++ b, a ++ c, a ++ c);
        try check(path, a ++ b, a ++ c, a ++ b, a ++ c);
        try check(path, b, a ++ b, c, a ++ c);
        try check(path, b, "use a::x;\n" ++ b, "use b::y;\n" ++ b, "use a::x;\nuse b::y;\n" ++ b);
        try check(path, "", "use a; // a", "use b;", "use a; // a\nuse b;");
        try check(path, b, a ++ b, a ++ "use z;\n" ++ b, a ++ "use z;\n" ++ b);
        try check(path, "use a::{x,};", "use a::{x,y,};", "use a::{x,z,};", "use a::{x,y,z,};");
        try check(path, b, "fn renamed() {}", c, "fn renamed() { f(); }");
        try check(path, b, "", c, null);
        try check(path, b, a ++ c, d, null);
        try check(path, "fn f(){\n}\n", "fn f(){\nx();\n}\n", "fn f(){\ny();\n}\n", null);
        try check(
            path,
            "fn f(){\na();\nb();\nc();\n}\n",
            "fn f(){\nx();\nb();\nc();\n}\n",
            "fn f(){\na();\nb();\ny();\n}\n",
            "fn f(){\nx();\nb();\ny();\n}\n",
        );
    }
}

test "merge Rust and Blaze fields, variants, methods and arms according to order" {
    for ([_]S{ "m.rs", "m.bl" }) |path| {
        const base = "struct S{x:u8,}";
        const ours = "struct S{x:u8,y:u8,}";
        const theirs = "struct S{x:u8,z:u8,}";
        try check(path, base, ours, theirs, "struct S{x:u8,y:u8,z:u8,}");
        const fields = "struct S{\nx:u8, // x\n";
        try check(path, fields ++ "}", fields ++ "y:u8,\n}", fields ++ "z:u8,\n}", fields ++ "y:u8,\nz:u8,\n}");
        const repr = "#[repr(C)]\n";
        try check(path, repr ++ base, repr ++ ours, repr ++ theirs, null);
        try check(path, "enum E{A,}", "enum E{A,B,}", "enum E{A,C,}", null);
        try check(path, "enum E{A=0,}", "enum E{A=0,B=1,}", "enum E{A=0,C=2,}", "enum E{A=0,B=1,C=2,}");
        try check(
            path,
            "impl T for X{}",
            "impl T for X{fn f(){}}",
            "impl T for X{fn g(){}}",
            "impl T for X{fn f(){}fn g(){}}",
        );
        const m = "fn f(){match x {0=>0,";
        try check(
            path,
            "fn f(){match x {}}",
            "fn f(){match x {1=>1,}}",
            "fn f(){match x {2=>2,}}",
            "fn f(){match x {1=>1,2=>2,}}",
        );
        try check(path, m ++ "}}", m ++ "1=>1,}}", m ++ "2=>2,}}", m ++ "1=>1,2=>2,}}");
        try check(path, m ++ "}}", m ++ "_=>1,}}", m ++ "2=>2,}}", null);
    }
    const base = "type S(x:u8,)";
    try check("m.bl", base, "type S(x:u8,y:u8,)", "type S(x:u8,z:u8,)", "type S(x:u8,y:u8,z:u8,)");
    try check(
        "m.bl",
        "type S(x:(u8,[u8;2]))",
        "type S(x:(u8,[u8;2]),y:u8)",
        "type S(x:(u8,[u8;2]),z:u8)",
        "type S(x:(u8,[u8;2]),y:u8,z:u8)",
    );
    try check("m.bl", "type E{A(u8)}", "type E{A(u8)|B}", "type E{A(u8)|C}", null);
    try check("m.bl", "type E{A=0}", "type E{A=0|B=1}", "type E{A=0|C=2}", "type E{A=0|B=1|C=2}");
    try check(
        "m.bl",
        "type E{A(x:u8)|B}",
        "type E{A(x:u8,y:u8)|B}",
        "type E{A(x:u8)|B(u8)}",
        "type E{A(x:u8,y:u8)|B(u8)}",
    );
    // One side has moved to `type`, the other still has an older declaration beside its new function.
    try check(
        "m.bl",
        "struct S{x:u8}\nfn f(){}\n",
        "type S(x:u8)\nfn f(){}\n",
        "struct S{x:u8}\nfn f(){}\nfn g(){}\n",
        "type S(x:u8)\nfn f(){}\nfn g(){}\n",
    );
}

test "Rust and Blaze keep a conflict local and decline invalid syntax" {
    for ([_]S{ "m.rs", "m.bl" }) |path| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        try testing.expect(try read(a, path, "fn f(") == null);
        const result = try @import("merge.zig").merge(
            a,
            path,
            "fn f() {}\n",
            "fn f() { a(); }\nfn g() {}\n",
            "fn f() { b(); }\nfn h() {}\n",
        );
        try testing.expect(result.conflicts.len == 1);
        try testing.expectStringEndsWith(result.text, "fn g() {}\nfn h() {}\n");
    }
}

test "Rust comparison distinguishes signature, docs and a rename from a body edit" {
    const core = @import("../merge/mod.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const before = (try read(a, "m.rs", "fn f() {}\n")) orelse return error.InvalidSource;
    for ([_]S{
        "fn f(a:u8) {}\n",
        "/// Doc\nfn f() {}\n",
        "fn renamed() {}\n",
        "fn f() { a(); }\n",
    }, [_]core.Change{ .signature, .docs, .renamed, .body }) |text, change| {
        const after = (try read(a, "m.rs", text)) orelse return error.InvalidSource;
        const rows = try core.diff(a, before, after);
        try testing.expect(rows.len == 1 and rows[0].change == change);
    }
}
