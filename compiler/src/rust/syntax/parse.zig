const std = @import("std");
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
pub const Error = A.Error || error{Syntax};

pub fn parse(a: A, tokens: *const toks.Tokens, entry: en.Entry, start: u32) A.Error!en.Parsed {
    return run(a, tokens, entry, start, false);
}
pub fn parseFull(a: A, tokens: *const toks.Tokens) A.Error!en.Parsed {
    return run(a, tokens, .file, 0, true);
}
fn run(a: A, tokens: *const toks.Tokens, entry: en.Entry, start: u32, full: bool) A.Error!en.Parsed {
    var p: Parser = .{ .a = a, .tokens = tokens, .pos = start, .full = full };
    defer p.scratch.deinit(a);
    errdefer p.tree.deinit(a);
    _ = try p.tree.add(a, p.at(), .{ .invalid = .{} });
    const node = p.read(entry) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.Syntax => blk: {
            try p.tree.errors.append(a, .{ .token = p.at(), .message = p.message });
            break :blk t.Index.none;
        },
    };
    return .{ .tree = p.tree, .node = node, .end = p.pos };
}

pub const Parser = struct {
    a: A,
    tokens: *const toks.Tokens,
    pos: u32,
    full: bool,
    tree: t.Tree = .{},
    scratch: std.ArrayList(t.Index) = .empty,
    message: []const u8 = undefined,
    rest: ?Tag = null,
    depth: u32 = 0,

    fn read(p: *Parser, entry: en.Entry) Error!t.Index {
        if (p.pos >= p.tokens.tags.len or p.tokens.tags.len > std.math.maxInt(u32)) return p.fail("invalid token range");
        const n = switch (entry) {
            .file, .items, .trait_items, .impl_items, .foreign_items => blk: {
                const start = p.at();
                const inner = if (entry == .file) try attrs.attrs(p, true) else t.List{};
                const list = try items.items(p);
                const root = try p.add(start, .{ .root = .{ .attrs = inner, .items = list } });
                p.tree.rows.set(0, p.tree.rows.get(@backingInt(root)));
                p.tree.rows.len -= 1;
                break :blk t.Index.none;
            },
            .item => return items.item(p, try attrs.attrs(p, false)),
            .stmts => try stmts.stmts(p),
            .stmt => return stmts.stmt(p),
            .block => return stmts.block(p, .plain, .none),
            .whole_expr => try expr.expr(p),
            .expr, .expr_2021 => {
                if (entry == .expr_2021 and (p.word("_") or p.tag() == .kw_const)) return p.fail("expected 2021 expression");
                return expr.expr(p);
            },
            .ty => return @import("types.zig").ty(p),
            .whole_ty => try @import("types.zig").ty(p),
            .pat => return @import("patterns.zig").pat(p),
            .pat_no_top_alt => return @import("patterns.zig").single(p),
            .whole_pat => try @import("patterns.zig").pat(p),
            .path => return @import("paths.zig").path(p, .ty),
            .meta => return attrs.meta(p),
            .vis => return attrs.vis(p),
            .literal => return expr.literal(p),
        };
        if (p.tag() != .eof) return p.fail("unexpected trailing token");
        return n;
    }
    pub fn enter(p: *Parser) Error!void {
        if (p.depth >= 512) return p.fail("syntax nesting limit");
        p.depth += 1;
    }
    pub fn leave(p: *Parser) void {
        p.depth -= 1;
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
    pub fn tag(p: *const Parser) Tag {
        return p.peek(0);
    }
    pub fn peek(p: *const Parser, offset: u32) Tag {
        if (offset == 0) if (p.rest) |r| return r;
        const i = p.pos +| offset;
        if (i >= p.tokens.tags.len) return .eof;
        const k = p.tokens.tags[i];
        return switch (k) {
            .kw_async, .kw_await, .kw_try, .kw_dyn => if (p.tokens.editionAt(i) == .rust2015) .ident else k,
            .kw_gen => if (p.tokens.editionAt(i) != .rust2024) .ident else k,
            else => k,
        };
    }
    pub fn bump(p: *Parser) t.Token {
        const tok = p.at();
        if (p.tokens.tags[p.pos] != .eof) p.pos += 1;
        p.rest = null;
        return tok;
    }
    pub fn eat(p: *Parser, k: Tag) bool {
        const got = p.tag();
        if (got == k) {
            _ = p.bump();
            return true;
        }
        p.rest = switch (k) {
            .lt => switch (got) {
                .shl => .lt,
                .lt_eq => .eq,
                .shl_eq => .lt_eq,
                else => return false,
            },
            .gt => switch (got) {
                .shr => .gt,
                .gt_eq => .eq,
                .shr_eq => .gt_eq,
                else => return false,
            },
            .amp => switch (got) {
                .amp_amp => .amp,
                .amp_eq => .eq,
                else => return false,
            },
            .pipe => switch (got) {
                .pipe_pipe => .pipe,
                .pipe_eq => .eq,
                else => return false,
            },
            .eq => switch (got) {
                .eq_eq => .eq,
                .fat_arrow => .gt,
                else => return false,
            },
            else => return false,
        };
        return true;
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
        return i < p.tokens.text.len and p.tokens.tags[i] != .raw_ident and p.tokens.text[i] == comptime symbols.known(s);
    }
    pub fn ident(p: *const Parser) bool {
        return p.tag() != .kw_try and p.tag() != .kw_gen and toks.isIdentLike(p.tag());
    }
    pub fn name(p: *Parser) Error!t.Token {
        if (!p.ident()) return p.fail("expected identifier");
        return p.bump();
    }
    pub fn literal(p: *const Parser) bool {
        const k = p.tag();
        return k == .kw_true or k == .kw_false or (@backingInt(k) >= @backingInt(Tag.int_lit) and @backingInt(k) <= @backingInt(Tag.raw_c_str_lit));
    }
    pub fn add(p: *Parser, start: t.Token, node: t.Node) Error!t.Index {
        if (p.tree.rows.len >= std.math.maxInt(u32) or p.tree.extra.items.len > std.math.maxInt(u32) - 32) return p.fail("syntax tree too large");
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
        if (p.tree.extra.items.len + p.mark() - m > std.math.maxInt(u32)) return p.fail("syntax list too large");
        return p.tree.addList(p.a, p.scratch.items[m..]);
    }
    pub fn group(p: *Parser) Error!t.Range {
        var stack: [4096]Tag = undefined;
        var len: usize = 0;
        const start = p.pos + 1;
        while (true) {
            const k = p.tokens.tags[p.pos];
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
}
