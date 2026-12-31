const std = @import("std");
const nesting = @import("../nesting.zig");
const toks = @import("tokens.zig");
const Tag = toks.Tag;
const t = @import("tree.zig");
const symbols = @import("../symbols.zig");
const en = @import("entry.zig");
const attrs = @import("attrs.zig");
const items = @import("items.zig");
const stmts = @import("stmts.zig");
const expr = @import("expr.zig");
const A = std.mem.Allocator;
const patterns = @import("patterns.zig");
const heap = std.heap;
const math = std.math;
pub const Error = A.Error || error{Syntax};

pub fn parse(a: A, tokens: *const toks.Tokens, entry: en.Entry, start: u32) A.Error!en.Parsed {
    return run(a, tokens, entry, start, false, null, null);
}

pub fn parseFull(a: A, tokens: *const toks.Tokens) A.Error!en.Parsed {
    return run(a, tokens, .file, 0, true, null, null);
}

/// Read a file that may still declare data as Blaze did before 2027. For a tool that must take every version of a file.
pub fn parseOlder(a: A, tokens: *const toks.Tokens) A.Error!en.Parsed {
    var changes: RecordChanges = .{ .typed = false };
    defer changes.edits.deinit(a);
    return run(a, tokens, .file, 0, true, &changes, null);
}

pub const RecordChanges = struct {
    typed: bool,
    edits: std.ArrayList(struct { token: u32, original: []const u8, text: []const u8 }) = .empty,

    pub fn collect(changes: *RecordChanges, a: A, tokens: *const toks.Tokens) A.Error!void {
        var result = try run(a, tokens, .file, 0, true, changes, null);
        defer result.tree.deinit(a);
        if (result.tree.faults().len != 0) changes.edits.clearRetainingCapacity();
    }
};

// Count token inspections even when a stalled parser allocates nothing.
pub fn bounded(a: A, tokens: *const toks.Tokens, fuel: *u32) A.Error!en.Parsed {
    return run(a, tokens, .file, 0, false, null, fuel);
}

fn run(
    a: A,
    tokens: *const toks.Tokens,
    entry: en.Entry,
    start: u32,
    full: bool,
    changes: ?*RecordChanges,
    fuel: ?*u32,
) A.Error!en.Parsed {
    var p: Parser = .{
        .a = a,
        .tokens = tokens,
        .pos = start,
        .full = full,
        .changes = changes,
        .fuel = if (@import("builtin").is_test) fuel else {},
    };
    defer p.scratch.deinit(a);
    errdefer p.tree.deinit(a);
    if (full) {
        // The tree and payload columns grow independently. Reserve once for
        // ordinary files, cap speculative space for opaque macro inputs.
        const size: usize = @min(tokens.tags.len, 1 << 20);
        const g = try p.tree.more(a);
        try g.rows.ensureTotalCapacity(a, size);
        try g.payloads.ensureTotalCapacity(a, size);
        try p.tree.lists.ensureTotalCapacity(a, size);
    }
    _ = try p.tree.add(a, p.at(), .{ .invalid = .{} });
    const node = p.read(entry) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Syntax => blk: {
            try (try p.tree.more(a)).errors.append(a, .{ .token = p.at(), .message = p.message });
            break :blk t.Index.none;
        },
    };
    const split = node != .none and p.pos < tokens.tags.len and p.current != p.classify(p.pos);
    return .{
        .tree = p.tree,
        .node = node,
        .end = p.pos,
        .split = if (split) .{ .taken = Parser.taken(tokens.tags[p.pos], p.current), .left = p.current } else null,
    };
}

pub const Parser = struct {
    fuel: if (@import("builtin").is_test) ?*u32 else void = if (@import("builtin").is_test) null else {},
    a: A,
    tokens: *const toks.Tokens,
    pos: u32,
    full: bool,
    changes: ?*RecordChanges = null,
    tree: t.Tree = .{},
    scratch: std.ArrayList(t.Index) = .empty,
    message: []const u8 = undefined,
    current: Tag = .eof,
    depth: u32 = 0,
    /// Whether the next `|` may belong to what is around the type, as the closing bar of a closure's parameters does.
    bar: bool = false,
    /// Whether `before(..)` can stand here: in an `ensures`, and not in another `before(..)`.
    /// The next type is that of a parameter or an answer, where a range is a condition.
    bound: bool = false,
    entry: enum { no, yes, inside } = .no,
    // null outside an argument, true once its own row has been read.
    row: ?bool = null,

    pub fn setRow(p: *Parser, value: ?bool) ?bool {
        const saved = p.row;
        p.row = value;
        return saved;
    }

    fn read(p: *Parser, entry: en.Entry) Error!t.Index {
        if (p.pos >= p.tokens.tags.len or
            p.tokens.tags.len > math.maxInt(u32) or
            p.tokens.tags[p.tokens.tags.len - 1] != .eof or
            p.tokens.tags.len != p.tokens.text.len())
        {
            return p.fail("invalid token range");
        }
        p.current = p.classify(p.pos);
        const n = switch (entry) {
            .file, .items, .trait_items, .impl_items, .foreign_items => blk: {
                const start = p.at();
                const inner = if (entry == .file) try attrs.attrs(p, true) else t.List{};
                const list = try items.items(p, switch (entry) {
                    .trait_items, .impl_items => .associated,
                    .foreign_items => .foreign,
                    else => .module,
                });
                const root = try p.add(start, .{ .root = .{ .attrs = inner, .items = list } });
                const rows = &p.tree.grown.?.rows;
                rows.set(0, rows.get(@backingInt(root)));
                rows.len -= 1;
                break :blk t.Index.none;
            },
            .item => return items.item(p, try attrs.attrs(p, false)),
            .stmts => try stmts.stmts(p),
            .stmt => return stmts.stmt(p),
            .block => return stmts.block(p, .plain, .none),
            .whole_expr => try expr.expr(p),
            .called_expr => blk: {
                const value = try expr.expr(p);
                _ = p.eat(.semi);
                break :blk value;
            },
            .expr, .expr_2021 => {
                if (entry == .expr_2021 and (p.word("_") or p.tag() == .kw_const)) {
                    return p.fail("expected 2021 expression");
                }
                return expr.expr(p);
            },
            .arm_expr => {
                const value = try expr.stmtExpr(p);
                if (p.tag() != .comma and p.tag() != .eof and p.tag() != .r_brace and !expr.withBlock(p, value)) {
                    return p.fail("expected a comma after an arm");
                }
                return value;
            },
            .ty => return @import("types.zig").ty(p),
            .whole_ty => try @import("types.zig").ty(p),
            .pat => return patterns.pat(p),
            .pat_no_top_alt => return patterns.single(p),
            .whole_pat => try patterns.pat(p),
            .path => return @import("paths.zig").path(p, .ty),
            .meta => return attrs.meta(p),
            .vis => return attrs.vis(p),
            .literal => return expr.literal(p),
        };
        if (p.tag() != .eof) return p.fail("unexpected trailing token");
        return n;
    }

    pub fn enter(p: *Parser) Error!void {
        if (p.depth >= nesting.limit) return p.fail("syntax nesting limit");
        p.depth += 1;
    }

    pub fn leave(p: *Parser) void {
        p.depth -= 1;
    }

    pub fn rustWaiting(p: *Parser, comptime message: []const u8) Error!void {
        if (p.tokens.editionAt(p.pos) == .blaze2027) return p.fail(message);
    }

    pub fn fail(p: *Parser, comptime msg: []const u8) Error {
        p.message = msg;
        return error.Syntax;
    }

    pub fn at(p: *const Parser) t.Token {
        return @fromBackingInt(p.pos);
    }

    pub fn opt(_: *const Parser, tok: t.Token) t.OptToken {
        return @fromBackingInt(@backingInt(tok));
    }

    inline fn charge(p: *const Parser) void {
        if (@import("builtin").is_test) {
            if (p.fuel) |remaining| {
                if (remaining.* == 0) @panic("syntax token inspection budget exhausted");
                remaining.* -= 1;
            }
        }
    }

    pub fn tag(p: *const Parser) Tag {
        p.charge();
        return p.current;
    }

    pub fn peek(p: *const Parser, offset: u32) Tag {
        p.charge();
        if (offset == 0) return p.current;
        const i = p.pos +| offset;
        if (i >= p.tokens.tags.len) return .eof;
        return p.classify(i);
    }

    pub fn classify(p: *const Parser, i: u32) Tag {
        const k = p.tokens.tags[i];
        return switch (k) {
            .kw_async, .kw_await, .kw_try, .kw_dyn => if (p.tokens.editionAt(i) == .rust2015) .ident else k,
            .kw_gen => if (!@import("../edition.zig").enabled(.gen_keyword, p.tokens.editionAt(i))) .ident else k,
            else => k,
        };
    }

    pub fn bump(p: *Parser) t.Token {
        p.charge();
        const tok = p.at();
        if (p.current != .eof) {
            p.pos += 1;
            p.current = p.classify(p.pos);
        }
        return tok;
    }

    pub inline fn eat(p: *Parser, k: Tag) bool {
        const got = p.tag();
        if (got == k) {
            _ = p.bump();
            return true;
        }
        p.current = remainderAfterSplit(got, k) orelse return false;
        return true;
    }

    inline fn remainderAfterSplit(got: Tag, k: Tag) ?Tag {
        return switch (k) {
            .lt => switch (got) {
                .shl => .lt,
                .lt_eq => .eq,
                .l_arrow => .minus,
                .shl_eq => .lt_eq,
                else => null,
            },
            .gt => switch (got) {
                .shr => .gt,
                .gt_eq => .eq,
                .shr_eq => .gt_eq,
                else => null,
            },
            .amp => switch (got) {
                .amp_amp => .amp,
                .amp_eq => .eq,
                else => null,
            },
            .pipe => switch (got) {
                .pipe_pipe => .pipe,
                .pipe_eq => .eq,
                else => null,
            },
            .eq => switch (got) {
                .eq_eq => .eq,
                .fat_arrow => .gt,
                else => null,
            },
            .plus => if (got == .plus_eq) .eq else null,
            else => null,
        };
    }

    /// What was eaten of `got` where `left` remains of it.
    fn taken(got: Tag, left: Tag) Tag {
        for ([_]Tag{ .lt, .gt, .amp, .pipe, .eq, .plus }) |k| if (remainderAfterSplit(got, k) == left) return k;
        // Eaten in two steps.
        std.debug.assert(left == .eq);
        return switch (got) {
            .shl_eq => .shl,
            .shr_eq => .shr,
            else => unreachable,
        };
    }

    /// Whether `eat` takes `k` here.
    pub inline fn begins(p: *const Parser, k: Tag) bool {
        return p.beginsAt(0, k);
    }

    pub inline fn beginsAt(p: *const Parser, offset: u32, k: Tag) bool {
        const got = p.peek(offset);
        return got == k or remainderAfterSplit(got, k) != null;
    }

    pub fn expect(p: *Parser, k: Tag) Error!t.Token {
        const tok = p.at();
        if (!p.eat(k)) return switch (k) {
            inline else => |expected| p.fail("expected " ++ @tagName(expected)),
        };
        return tok;
    }

    pub fn word(p: *const Parser, comptime s: []const u8) bool {
        return p.wordAt(0, s);
    }

    pub fn wordAt(p: *const Parser, offset: u32, comptime s: []const u8) bool {
        const i = p.pos +| offset;
        return i < p.tokens.tags.len and
            p.tokens.tags[i] != .raw_ident and
            p.tokens.text.at(i) == comptime symbols.known(s);
    }

    pub fn changeRecord(p: *Parser, typed: bool, text: []const u8) Error!void {
        const changes = p.changes orelse return;
        if (typed and !changes.typed) return;
        if (text.len != 0 and text[0] == ')' and changes.edits.items.len != 0) {
            const last = &changes.edits.items[changes.edits.items.len - 1];
            if (last.token == p.pos and last.text.len == 1 and last.text[0] == ':') {
                last.text = ":)";
                last.original = "}";
                return;
            }
        }
        const original: []const u8 = if (text.len == 0)
            ".."
        else if (text[0] == ':')
            ""
        else if (text[0] == '(')
            "{"
        else
            "}";
        try p.replaceToken(original, text);
    }

    pub fn replaceToken(p: *Parser, original: []const u8, text: []const u8) Error!void {
        const changes = p.changes orelse return;
        try changes.edits.append(p.a, .{ .token = p.pos, .original = original, .text = text });
    }

    pub fn namedElement(p: *const Parser, offset: u1) bool {
        return p.peek(@as(u32, offset) + 1) == .colon and p.identAt(offset) and p.tokens.editionAt(p.pos).isBlaze();
    }

    pub fn ident(p: *const Parser) bool {
        return p.identAt(0);
    }

    pub fn identAt(p: *const Parser, offset: u32) bool {
        const k = p.peek(offset);
        return k != .kw_try and k != .kw_gen and toks.isIdentLike(k);
    }

    pub fn name(p: *Parser) Error!t.Token {
        if (!p.ident()) return p.fail("expected identifier");
        return p.bump();
    }

    pub fn literal(p: *const Parser) bool {
        return isLiteral(p.tag());
    }

    pub fn isLiteral(k: Tag) bool {
        return k == .kw_true or
            k == .kw_false or
            (@backingInt(k) >= @backingInt(Tag.int_lit) and @backingInt(k) <= @backingInt(Tag.raw_c_str_lit));
    }

    pub fn add(p: *Parser, start: t.Token, node: t.Node) Error!t.Index {
        const g = try p.tree.more(p.a);
        if (p.tree.len() >= math.maxInt(u32) or
            p.tree.kept.payloads.len() + g.payloads.items.len > math.maxInt(u32) - 32)
        {
            return p.fail("syntax tree too large");
        }
        return p.tree.add(p.a, start, node);
    }

    pub fn mark(p: *const Parser) usize {
        return p.scratch.items.len;
    }

    pub fn push(p: *Parser, n: t.Index) Error!void {
        try p.scratch.append(p.a, n);
    }

    pub fn finish(p: *Parser, m: usize) Error!t.List {
        defer p.scratch.shrinkRetainingCapacity(m);
        if (m == p.mark()) return .{};
        if (p.tree.lists.items.len + p.mark() - m > math.maxInt(u32)) return p.fail("syntax list too large");
        return p.tree.addList(p.a, p.scratch.items[m..]);
    }

    pub fn group(p: *Parser) Error!t.Range {
        var stack: [4096]Tag = undefined;
        var len: usize = 0;
        const start = p.pos + 1;
        while (true) {
            const k = p.current;
            switch (k) {
                .l_brace, .l_paren, .l_bracket, .open_none => {
                    if (len == stack.len) return p.fail("delimiter nesting limit");
                    stack[len] = @fromBackingInt(@backingInt(k) + 1);
                    len += 1;
                },
                .r_brace, .r_paren, .r_bracket, .close_none => {
                    if (len == 0 or stack[len - 1] != k) return p.fail("mismatched delimiter");
                    len -= 1;
                    if (len == 0) return .{ .start = @fromBackingInt(start), .end = p.bump() };
                },
                .invalid => return p.fail("invalid token"),
                .eof => return p.fail("unclosed delimiter"),
                else => if (len == 0) return p.fail("expected delimited group"),
            }
            _ = p.bump();
        }
    }
};

test {
    _ = @import("printer.zig");
    _ = @import("types.zig");
}

test "rust.syntax lazy ranges reparse independently and enforce statement boundaries" {
    var arena = heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const s = try a.create(symbols.Symbols);
    try s.init(a);
    defer s.deinit();
    const lex = @import("source.zig").lex;
    const input = try lex(a, s, "fn f(){match x {}.m(); if a {} else {}?; {x} - 1;} fn g(){let =;}", .rust2024);
    const outline = try parse(a, &input, .file, 0);
    const tree = &outline.tree;
    const expect = std.testing.expectEqual;
    try expect(0, tree.faults().len);
    const list = tree.list(tree.as(.root, .none).items);
    try expect(2, list.len);
    const range = tree.as(.lazy_body, tree.as(.item_fn, list[0]).body).body;
    const body = try parse(a, &input, .block, @backingInt(range.start));
    try expect(0, body.tree.faults().len);
    try expect(@backingInt(range.end), body.end);
    const statements = body.tree.list(body.tree.as(.block, body.node).stmts);
    try expect(4, statements.len);
    for (statements, [_]t.Tag{ .expr_method, .expr_try, .block, .expr_unary }) |statement, kind| {
        try expect(kind, body.tree.tag(body.tree.as(.stmt_expr, statement).value));
    }
    try expect(1, (try parseFull(a, &input)).tree.faults().len);
    for ([_][]const u8{ "fn f(){ [ }", "fn f(){ (" }) |src| {
        const broken = try lex(a, s, src, .rust2021);
        try expect(1, (try parse(a, &broken, .file, 0)).tree.faults().len);
    }
}

test "rust.syntax editions and unstable item and expression forms" {
    var arena = heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const s = try a.create(symbols.Symbols);
    try s.init(a);
    defer s.deinit();
    const samples = [_]struct { @import("../ids.zig").Edition, []const u8 }{
        .{ .rust2015, "fn async(dyn: T) { try!(dyn); } fn await() {} impl A for dyn (::b::C) {}" },
        .{ .rust2021, "fn gen(){ let _ = async move { f().await }; }" },
        .{ .rust2024, "unsafe auto trait T {} impl !T for Q {} trait A = T + Z; extern \"C\" { type X; }" },
        .{ .rust2024, "const trait A {} impl const A for T {} struct S { a: T = f() }" },
        .{ .rust2024, "type X = unsafe<'a> &'a T; type R = i32 is 0..; macro m($x:expr) { $x }" },
        .{
            .rust2024,
            "fn f(){ super let x = const {1}; let f = const move |x| x; let _ = gen { yield x; }; do yeet x; }",
        },
        .{ .rust2021, "fn f(){ 'a: inline for g in all() { x.[g] = y.z.[{ g }].0; } inline for _ in b {} }" },
        .{ .rust2024, "fn f(){ if let A(x) | B(x) = y && let C(z) = x { g(z) } 'a: loop { break 'a; } }" },
        .{
            .rust2024,
            "fn f(x: A) -> B using mut log: &L, n: N; fn g<T>() where T: X using a: A {} fn f(){ let y = with log = L(1), mut n = 2 { f(x) }; with(y); with[1]; }",
        },
        .{ .blaze, "fn eat() using log:Log{} fn f()->i32{with log=l,{read(0)}} fn g(using:u8)->u8{ using+with}" },
        .{
            .rust2024,
            "struct S<T: A += u8>(T); type X<T: 'static + ?B += Y<u8>> = T; trait C { type D: A += u8; } fn f(x: u8){ x += 1; }",
        },
        .{ .rust2024, "fn f(){ let x: X<Y<T>>=z; let _ = &&x; let _ = |x||y| x+y; let _ = builtin # a(x); }" },
    };
    for (samples) |sample| {
        const tokens = try @import("source.zig").lex(a, s, sample[1], sample[0]);
        const result = try parseFull(a, &tokens);
        if (result.tree.faults().len != 0) {
            std.debug.print("{s} at {d} in {s}\n", .{ result.tree.faults()[0].message, result.end, sample[1] });
            return error.UnexpectedFault;
        }
        errdefer std.debug.print("printing {s}\n", .{sample[1]});
        _ = try @import("printer.zig").print(a, &result.tree, &tokens);
    }
}

test "rust.syntax a trait, an impl and an extern block refuse items of other kinds at the item" {
    var arena = heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const s = try a.create(symbols.Symbols);
    try s.init(a);
    defer s.deinit();
    // The bar is where the fault is.
    for ([_]struct { []const u8, en.Entry }{
        .{
            "impl T { fn f(); const C: u8; type A; m!(); m! {} pub(crate) fn g() {} } trait T { fn f(); const C: u8; type A; m!(); }",
            .file,
        },
        .{ "extern { fn f(); static S: u8; type A; m!(); } mod m { struct S; }", .file },
        // Its own `Self` was the parent of `S`, and the borrow checker never came to an end.
        .{ "impl<T> S<T> { fn f() {} #[a] |pub struct S<T>(T); }", .file },
        .{ "trait T { |struct S; }", .file },
        .{ "impl T { |static S: u8 = 1; }", .file },
        .{ "impl T { #[cfg(no)] |mod m {} }", .file },
        .{ "impl T { |use a::b; }", .file },
        .{ "impl T { |macro_rules! m { () => {} } }", .file },
        .{ "extern { |const C: u8 = 1; }", .file },
        .{ "extern { |struct S; }", .file },
        .{ "fn f() {} |enum E {}", .impl_items },
        .{ "fn f(); |impl T {}", .trait_items },
        .{ "fn f(); |trait T {}", .foreign_items },
        .{ "struct S; trait T {}", .items },
    }) |sample| {
        errdefer std.debug.print("{s}\n", .{sample[0]});
        const bar = std.mem.findScalar(u8, sample[0], '|');
        const text = if (bar) |i| try std.mem.concat(a, u8, &.{ sample[0][0..i], sample[0][i + 1 ..] }) else sample[0];
        const tokens = try @import("source.zig").lex(a, s, text, .rust2021);
        const found = (try parse(a, &tokens, sample[1], 0)).tree.faults();
        try std.testing.expectEqual(@as(usize, if (bar == null) 0 else 1), found.len);
        if (bar) |i| try std.testing.expectEqual(i, tokens.starts.?.at(@backingInt(found[0].token)));
    }
}

fn parseUnderPressure(a: A, input: *const toks.Tokens, expected_faults: usize) !void {
    var result = try parseFull(a, input);
    defer result.tree.deinit(a);
    try std.testing.expectEqual(expected_faults, result.tree.faults().len);
}

test "rust.syntax allocation failure during parsing and error recovery" {
    const testing = std.testing;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const s = try a.create(symbols.Symbols);
    try s.init(a);
    defer s.deinit();
    for ([_][]const u8{ "fn id<T>(x: T) -> T { x }", "fn f() { let = 1; }" }, 0..) |src, faults| {
        const input = try @import("source.zig").lex(a, s, src, .rust2024);
        try testing.checkAllAllocationFailures(testing.allocator, parseUnderPressure, .{ &input, faults });
    }
}
