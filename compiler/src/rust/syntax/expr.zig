const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;
const t = @import("tree.zig");
const Tag = @import("tokens.zig").Tag;
const paths = @import("paths.zig");
const control = @import("control.zig");
const attrs = @import("attrs.zig").attrs;
const I = t.Index;

pub fn expr(p: *P) E!I {
    return rhs(p, false, 0);
}
pub fn condition(p: *P) E!I {
    return rhs(p, true, 0);
}
pub fn stmtExpr(p: *P) E!I {
    return parse(p, false, 0, true);
}
pub fn rhs(p: *P, r: bool, m: u8) E!I {
    return parse(p, r, m, false);
}
pub fn withBlock(p: *P, n: I) bool {
    return switch (p.tree.tag(n)) {
        .block, .expr_if, .expr_match, .expr_for, .expr_while, .expr_loop, .expr_with => true,
        .expr_macro => p.tokens.tags[@backingInt(p.tree.as(.expr_macro, n).open)] == .l_brace,
        .expr_attrs => withBlock(p, p.tree.as(.expr_attrs, n).value),
        // A block that a macro was given as `$e:expr` ends a statement like one written there. A
        // macro call with braces does not.
        .expr_paren => blk: {
            const value = p.tree.as(.expr_paren, n).value;
            break :blk p.tokens.tags[@backingInt(p.tree.token(n))] == .open_none and p.tree.tag(value) != .expr_macro and withBlock(p, value);
        },
        else => false,
    };
}
const Op = struct { prec: u8 = 0, op: ?t.Binary = null };
const ops = blk: {
    var a: [256]Op = @splat(.{});
    for ([_]Tag{ .eq, .plus_eq, .minus_eq, .star_eq, .slash_eq, .percent_eq, .amp_eq, .pipe_eq, .caret_eq, .shl_eq, .shr_eq }, [_]?t.Binary{ null, .add, .sub, .mul, .div, .rem, .bit_and, .bit_or, .bit_xor, .shl, .shr }) |tag, op|
        a[@backingInt(tag)] = .{ .prec = 1, .op = op };
    for ([_]Tag{ .dot_dot, .dot_dot_eq }) |tag| a[@backingInt(tag)] = .{ .prec = 2 };
    for ([_]Tag{ .pipe_pipe, .amp_amp, .eq_eq, .bang_eq, .lt, .lt_eq, .gt, .gt_eq, .pipe, .caret, .amp, .shl, .shr, .plus, .minus, .star, .slash, .percent }, [_]t.Binary{ .or_, .and_, .eq, .ne, .lt, .le, .gt, .ge, .bit_or, .bit_xor, .bit_and, .shl, .shr, .add, .sub, .mul, .div, .rem }, [_]u8{ 3, 4, 5, 5, 5, 5, 5, 5, 6, 7, 8, 9, 9, 10, 10, 11, 11, 11 }) |tag, op, prec|
        a[@backingInt(tag)] = .{ .prec = prec, .op = op };
    a[@backingInt(Tag.kw_as)] = .{ .prec = 12 };
    break :blk a;
};
fn parse(p: *P, r: bool, m: u8, stmt: bool) E!I {
    try p.enter();
    defer p.leave();
    const at = p.at();
    const outer = try attrs(p, false);
    const start = p.at();
    var lhs = try prefix(p, r);
    // Parentheses, indexing and prefix operators start the next statement.
    if (stmt and withBlock(p, lhs) and p.tag() != .dot and p.tag() != .question) return wrap(p, at, outer, lhs);
    lhs = try wrap(p, at, outer, try postfix(p, start, lhs));
    var last: u8 = 0;
    while (true) {
        const o = ops[@backingInt(p.tag())];
        if (o.prec == 0 or o.prec < m) return lhs;
        if (last == 5 and o.prec == 5) return p.fail("chained comparison");
        last = o.prec;
        const tok = p.bump();
        switch (o.prec) {
            1 => {
                const value = try rhs(p, r, 1);
                lhs = if (o.op) |op| try p.add(at, .{ .expr_assign_op = .{ .op = op, .op_token = tok, .lhs = lhs, .rhs = value } }) else try p.add(at, .{ .expr_assign = .{ .lhs = lhs, .rhs = value } });
            },
            2 => return range(p, at, lhs, tok, r),
            12 => lhs = try p.add(at, .{ .expr_cast = .{ .value = lhs, .ty = try @import("types.zig").cast(p) } }),
            else => lhs = try p.add(at, .{ .expr_binary = .{ .op = o.op.?, .op_token = tok, .lhs = lhs, .rhs = try rhs(p, r, o.prec + 1) } }),
        }
    }
}
// `.` is absent: after `return` and `break` it is a postfix, except in the blaze edition.
pub fn starts(p: *P, r: bool) bool {
    return switch (p.tag()) {
        .l_brace => !r,
        .l_paren, .l_bracket, .open_none, .pound, .bang, .minus, .star, .amp, .amp_amp, .pipe, .pipe_pipe, .dot_dot, .dot_dot_eq, .lt, .shl, .colon_colon, .kw_self, .kw_Self, .kw_crate, .kw_super, .kw_if, .kw_let, .kw_match, .kw_for, .kw_loop, .kw_while, .kw_unsafe, .kw_async, .kw_try, .kw_const, .kw_static, .kw_move, .kw_gen, .kw_return, .kw_continue, .kw_break => true,
        .lifetime => p.peek(1) == .colon,
        else => p.ident() or p.literal(),
    };
}
fn range(p: *P, at: t.Token, start: I, tok: t.Token, r: bool) E!I {
    const closed = p.tokens.tags[@backingInt(tok)] == .dot_dot_eq;
    const end = if (starts(p, r)) try rhs(p, r, 3) else I.none;
    if (closed and end == .none) return p.fail("missing inclusive range end");
    return p.add(at, .{ .expr_range = .{ .start = start, .end = end, .kind = if (closed) .closed else .half_open } });
}
pub fn literal(p: *P) E!I {
    const at = p.at();
    const negative = p.eat(.minus);
    if (!p.literal()) return p.fail("expected literal");
    const value = try p.add(p.bump(), .{ .lit = .{} });
    if (!negative) return value;
    return p.add(at, .{ .expr_unary = .{ .op = .neg, .value = value } });
}
fn prefix(p: *P, r: bool) E!I {
    const at = p.at();
    switch (p.tag()) {
        .amp, .amp_amp => {
            _ = try p.expect(.amp);
            const raw = p.tag() == .kw_raw and (p.peek(1) == .kw_const or p.peek(1) == .kw_mut);
            if (raw) _ = p.bump();
            const mutable = p.eat(.kw_mut);
            if (raw and !mutable) _ = try p.expect(.kw_const);
            return p.add(at, .{ .expr_borrow = .{ .raw = if (!raw) .not else if (mutable) .raw_mut else .raw_const, .mutability = if (mutable) .mut else .not, .value = try rhs(p, r, 13) } });
        },
        .minus, .bang, .star => {
            const op: t.Unary = if (p.tag() == .minus) .neg else if (p.tag() == .star) .deref else .not;
            _ = p.bump();
            return p.add(at, .{ .expr_unary = .{ .op = op, .value = try rhs(p, r, 13) } });
        },
        .dot_dot, .dot_dot_eq => return range(p, at, .none, p.bump(), r),
        .l_paren, .l_bracket => return sequence(p),
        .open_none => {
            _ = p.bump();
            const value = try expr(p);
            _ = try p.expect(.close_none);
            return p.add(at, .{ .expr_paren = .{ .value = value } });
        },
        .l_brace => return @import("stmts.zig").block(p, .plain, .none),
        .kw_if, .kw_let, .kw_match, .kw_while, .kw_for, .kw_loop, .lifetime, .kw_break, .kw_continue, .kw_return, .kw_move, .kw_static, .kw_async, .kw_gen, .kw_try, .kw_unsafe, .kw_const, .pipe, .pipe_pipe => return control.atom(p, r),
        else => {},
    }
    if (p.literal()) return literal(p);
    if (p.word("_")) {
        _ = p.bump();
        return p.add(at, .{ .expr_infer = .{} });
    }
    if (p.word("inline") and p.peek(1) == .kw_for) return control.loop(p);
    if (p.word("yield") or p.word("become") or p.word("do") or control.atWith(p)) return control.atom(p, r);
    if (p.word("builtin") and p.peek(1) == .pound) {
        _ = p.bump();
        _ = p.bump();
        const name = try p.name();
        return p.add(at, .{ .expr_builtin = .{ .name = name, .args = try p.group() } });
    }
    const omitted = p.tag() == .dot;
    const path = if (omitted) try paths.omitted(p) else try paths.path(p, .expr);
    if (p.tag() == .bang and !omitted) {
        _ = p.bump();
        const open = p.at();
        return p.add(at, .{ .expr_macro = .{ .path = path, .open = open, .args = try p.group() } });
    }
    if (p.tag() == .l_brace and (!r or (omitted and p.tree.as(.path, path).segments.len == 0))) return record(p, at, path);
    return p.add(at, .{ .expr_path = .{ .path = path } });
}
fn postfix(p: *P, at: t.Token, base: I) E!I {
    var lhs = base;
    while (true) {
        switch (p.tag()) {
            .question => {
                _ = p.bump();
                lhs = try p.add(at, .{ .expr_try = .{ .value = lhs } });
            },
            .l_paren => lhs = try p.add(at, .{ .expr_call = .{ .callee = lhs, .args = try arguments(p) } }),
            .l_bracket => {
                _ = p.bump();
                const index = try expr(p);
                _ = try p.expect(.r_bracket);
                lhs = try p.add(at, .{ .expr_index = .{ .value = lhs, .index = index } });
            },
            .dot => {
                _ = p.bump();
                if (p.eat(.kw_await)) {
                    lhs = try p.add(at, .{ .expr_await = .{ .value = lhs } });
                    continue;
                }
                if (p.eat(.l_bracket)) {
                    const member = try expr(p);
                    _ = try p.expect(.r_bracket);
                    lhs = try p.add(at, .{ .expr_member = .{ .value = lhs, .member = member } });
                    continue;
                }
                if (p.tag() == .float_lit) {
                    const name = p.bump();
                    lhs = try p.add(at, .{ .expr_field = .{ .value = lhs, .name = name, .part = .first } });
                    lhs = try p.add(at, .{ .expr_field = .{ .value = lhs, .name = name, .part = .second } });
                    continue;
                }
                const integer = p.tag() == .int_lit;
                const name = if (integer) p.bump() else try p.name();
                const args = if (!integer and p.eat(.colon_colon)) try paths.angles(p) else I.none;
                if (!integer and (args != .none or p.tag() == .l_paren)) {
                    lhs = try p.add(at, .{ .expr_method = .{ .receiver = lhs, .name = name, .generics = args, .args = try arguments(p) } });
                } else lhs = try p.add(at, .{ .expr_field = .{ .value = lhs, .name = name, .part = .whole } });
            },
            else => return lhs,
        }
    }
}
fn arguments(p: *P) E!t.List {
    _ = try p.expect(.l_paren);
    const mark = p.mark();
    while (p.tag() != .r_paren) {
        try p.push(try expr(p));
        if (!p.eat(.comma)) break;
    }
    _ = try p.expect(.r_paren);
    return p.finish(mark);
}
fn wrap(p: *P, at: t.Token, list: t.List, n: I) E!I {
    if (list.len == 0) return n;
    return p.add(at, .{ .expr_attrs = .{ .attrs = list, .value = n } });
}
fn sequence(p: *P) E!I {
    const array = p.tag() == .l_bracket;
    const close: Tag = if (array) .r_bracket else .r_paren;
    const at = p.bump();
    const inner = try attrs(p, true);
    const mark = p.mark();
    if (p.tag() != close) {
        const first = try expr(p);
        if (array and p.eat(.semi)) {
            const len = try expr(p);
            _ = try p.expect(.r_bracket);
            return wrap(p, at, inner, try p.add(at, .{ .expr_repeat = .{ .value = first, .len = len } }));
        }
        if (!array and p.eat(.r_paren)) return wrap(p, at, inner, try p.add(at, .{ .expr_paren = .{ .value = first } }));
        try p.push(first);
        while (p.eat(.comma) and p.tag() != close) try p.push(try expr(p));
    }
    if (array) _ = try p.expect(.r_bracket) else _ = try p.expect(.r_paren);
    const list = try p.finish(mark);
    const value = if (array) try p.add(at, .{ .expr_array = .{ .elems = list } }) else try p.add(at, .{ .expr_tuple = .{ .elems = list } });
    return wrap(p, at, inner, value);
}
fn record(p: *P, at: t.Token, path: I) E!I {
    _ = p.bump();
    const inner = try attrs(p, true);
    const mark = p.mark();
    var rest = false;
    var base: I = .none;
    while (p.tag() != .r_brace) {
        if (p.eat(.dot_dot)) {
            if (p.tag() == .r_brace) rest = true else base = try expr(p);
            break;
        }
        const start = p.at();
        const outer = try attrs(p, false);
        const name = p.at();
        const shorthand = p.peek(1) != .colon;
        const value = if (shorthand) blk: {
            if (!p.ident() and p.tag() != .kw_self) return p.fail("expected field");
            const field_path = try paths.path(p, .simple);
            break :blk try p.add(name, .{ .expr_path = .{ .path = field_path } });
        } else blk: {
            if (p.tag() == .int_lit) _ = p.bump() else _ = try p.name();
            _ = try p.expect(.colon);
            break :blk try expr(p);
        };
        try p.push(try p.add(start, .{ .expr_struct_field = .{ .attrs = outer, .name = name, .value = value, .shorthand = if (shorthand) .yes else .no } }));
        if (!p.eat(.comma)) break;
    }
    _ = try p.expect(.r_brace);
    return wrap(p, at, inner, try p.add(at, .{ .expr_struct = .{ .path = path, .fields = try p.finish(mark), .base = base, .rest = if (rest) .yes else .no } }));
}

test "rust.syntax operator grouping and block continuations" {
    const std = @import("std");
    const expect = std.testing.expectEqual;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(@import("../symbols.zig").Symbols);
    try syms.init(a);
    defer syms.deinit();
    const Case = struct { source: []const u8, root: t.Tag, left: t.Tag, right: t.Tag };
    for ([_]Case{
        .{ .source = "a = b = c", .root = .expr_assign, .left = .expr_path, .right = .expr_assign },
        .{ .source = "a - b - c", .root = .expr_binary, .left = .expr_binary, .right = .expr_path },
        .{ .source = "a as T + b * c", .root = .expr_binary, .left = .expr_cast, .right = .expr_binary },
        .{ .source = "a + b .. c || d", .root = .expr_range, .left = .expr_binary, .right = .expr_binary },
        .{ .source = "&raw mut x.0.1 + y[0]", .root = .expr_binary, .left = .expr_borrow, .right = .expr_index },
        .{ .source = "match x {}.m() + if a {} else {}?", .root = .expr_binary, .left = .expr_method, .right = .expr_try },
    }) |case| {
        const ts = try @import("source.zig").lex(a, syms, case.source, .rust2024);
        const parsed = try @import("parse.zig").parse(a, &ts, .whole_expr, 0);
        const tree = &parsed.tree;
        try expect(0, tree.errors.items.len);
        try expect(case.root, tree.tag(parsed.node));
        const children: [2]I = switch (tree.get(parsed.node)) {
            .expr_binary => |b| .{ b.lhs, b.rhs },
            .expr_assign => |b| .{ b.lhs, b.rhs },
            .expr_range => |b| .{ b.start, b.end },
            else => return error.UnexpectedExpression,
        };
        try expect(case.left, tree.tag(children[0]));
        try expect(case.right, tree.tag(children[1]));
    }
}
