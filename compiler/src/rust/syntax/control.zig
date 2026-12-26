//! Control flow, prefixed blocks and closures share prefixes through the first delimiter.
const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;
const t = @import("tree.zig");
const attrs = @import("attrs.zig");
const expr = @import("expr.zig");
const paths = @import("paths.zig");
const patterns = @import("patterns.zig");
const stmts = @import("stmts.zig");
const types = @import("types.zig");
const hazard = @import("hazard.zig");

pub fn atom(p: *P, restricted: bool) E!t.Index {
    const at = p.at();
    switch (p.tag()) {
        .kw_if => return ifExpr(p),
        .kw_match => return matchExpr(p),
        .kw_for => {
            if (p.peek(1) == .lt and (p.peek(2) == .lifetime or p.peek(2) == .gt or p.peek(2) == .pound))
                return closureOrBlock(p, restricted);
            return loop(p);
        },
        .kw_while, .kw_loop, .lifetime => return loop(p),
        .kw_let => {
            _ = p.bump();
            const pat = try patterns.pat(p);
            _ = try p.expect(.eq);
            // A logical operator introduces the next condition in a chain.
            const value = try expr.marked(p, restricted, expr.comparison_prec);
            return p.add(at, .{ .expr_let = .{ .pat = pat, .value = value } });
        },
        .kw_return => {
            _ = p.bump();
            return p.add(at, .{ .expr_return = .{ .value = try optionalValue(p, restricted) } });
        },
        .kw_break => {
            _ = p.bump();
            const label = optionalLabel(p);
            return p.add(at, .{ .expr_break = .{ .label = label, .value = try optionalValue(p, restricted) } });
        },
        .kw_continue => {
            _ = p.bump();
            return p.add(at, .{ .expr_continue = .{ .label = optionalLabel(p) } });
        },
        .kw_try => {
            _ = p.bump();
            return stmts.block(p, .try_, .none);
        },
        .kw_unsafe => {
            _ = p.bump();
            return stmts.granted(p, try hazard.grant(p) orelse .all);
        },
        .kw_const, .kw_async, .kw_gen, .kw_move, .kw_static, .pipe, .pipe_pipe => return closureOrBlock(p, restricted),
        else => {
            if (p.word("yield")) {
                _ = p.bump();
                return p.add(at, .{ .expr_yield = .{ .value = try optionalValue(p, restricted) } });
            }
            if (p.word("become")) {
                _ = p.bump();
                return p.add(at, .{ .expr_become = .{ .value = try expr.rhs(p, restricted, 0) } });
            }
            if (atWith(p)) return withExpr(p);
            if (atFail(p)) {
                _ = p.bump();
                return p.add(at, .{ .expr_fail = .{ .value = try expr.rhs(p, restricted, 0) } });
            }
            if (p.word("do") and p.wordAt(1, "yeet")) {
                _ = p.bump();
                _ = p.bump();
                return p.add(at, .{ .expr_yeet = .{ .value = try optionalValue(p, restricted) } });
            }
            return p.fail("expected control flow expression");
        },
    }
}

/// Rust never puts a name straight after another, so `with` stays one.
pub fn atWith(p: *P) bool {
    return p.tokens.extensions and p.word("with") and switch (p.peek(1)) {
        .kw_mut, .kw_crate, .kw_super, .kw_self, .kw_Self => true,
        else => |next| next != .kw_try and next != .kw_gen and @import("tokens.zig").isIdentLike(next),
    };
}

/// `fail e`. `fail` stays a name wherever one can stand: before a call, a field, an operator or an end.
pub fn atFail(p: *const P) bool {
    if (!p.word("fail") or !@import("../edition.zig").enabled(.signature, p.tokens.editionAt(p.pos))) return false;
    return switch (p.peek(1)) {
        .kw_Self, .kw_self, .kw_crate, .kw_super, .kw_match, .kw_if, .kw_unsafe => true,
        // `fail .Missing` names a variant, and `fail.x` or a chain on the next line a field.
        .dot => p.identAt(2) and p.tokens.blankAfter(p.pos),
        else => |next| P.isLiteral(next) or (p.identAt(1) and !p.wordAt(1, "is")),
    };
}

fn withExpr(p: *P) E!t.Index {
    const at = p.bump();
    const mark = p.mark();
    while (true) {
        const start = p.at();
        const mutable = p.eat(.kw_mut);
        if (!mutable and p.peek(1) != .eq) return p.fail("use a wrapper type to choose an impl");
        const name = try p.name();
        const pat = try p.add(name, .{ .pat_bind = .{ .name = name, .flags = .{ .is_mut = mutable }, .sub = .none } });
        _ = try p.expect(.eq);
        const value = try expr.condition(p);
        try p.push(try p.add(start, .{ .stmt_let = .{
            .attrs = .{},
            .pat = pat,
            .ty = .none,
            .init = value,
            .else_ = .none,
        } }));
        if (!p.eat(.comma) or p.tag() == .l_brace) break;
    }
    const entries = try p.finish(mark);
    return p.add(at, .{ .expr_with = .{ .entries = entries, .body = try stmts.block(p, .plain, .none) } });
}

fn optionalLabel(p: *P) t.OptToken {
    return if (p.tag() == .lifetime) p.opt(p.bump()) else .none;
}

fn optionalValue(p: *P, restricted: bool) E!t.Index {
    const omitted = p.tag() == .dot and p.tokens.editionAt(p.pos).isBlaze();
    return if (omitted or expr.starts(p, restricted)) expr.rhs(p, restricted, 0) else .none;
}

fn ifExpr(p: *P) E!t.Index {
    try p.enter();
    defer p.leave();
    const at = try p.expect(.kw_if);
    const cond = try expr.condition(p);
    const then = try stmts.block(p, .plain, .none);
    const other: t.Index = if (!p.eat(.kw_else)) .none else if (p.tag() == .kw_if)
        try ifExpr(p)
    else
        try stmts.block(p, .plain, .none);
    return p.add(at, .{ .expr_if = .{ .cond = cond, .then = then, .else_ = other } });
}

/// The arms up to the brace that ends them.
fn armList(p: *P) E!t.List {
    const mark = p.mark();
    while (p.tag() != .r_brace) {
        const start = p.at();
        const outer = try attrs.attrs(p, false);
        const pat = try patterns.pat(p);
        const guard: t.Index = if (p.eat(.kw_if)) try expr.expr(p) else .none;
        _ = try p.expect(.fat_arrow);
        _, const body = try expr.stmtExpr(p, .{});
        try p.push(try p.add(start, .{ .arm = .{ .attrs = outer, .pat = pat, .guard = guard, .body = body } }));
        if (!p.eat(.comma) and p.tag() != .r_brace and !expr.withBlock(p, body))
            return p.fail("expected comma after match arm");
    }
    _ = p.bump();
    return p.finish(mark);
}

/// Whether an `else` after an expression handles its errors. `let` has a block there, whose statements have no `=>`.
pub fn handles(p: *const P) bool {
    if (p.peek(1) != .l_brace or !@import("../edition.zig").enabled(.signature, p.tokens.editionAt(p.pos))) {
        return false;
    }
    var depth: u32 = 0;
    var i: u32 = 2;
    while (true) : (i += 1) switch (p.peek(i)) {
        .l_brace, .l_paren, .l_bracket, .open_none => depth += 1,
        .r_brace, .r_paren, .r_bracket, .close_none => {
            if (depth == 0) return false;
            depth -= 1;
        },
        .fat_arrow => if (depth == 0) return true,
        .semi => if (depth == 0) return false,
        .eof => return false,
        else => {},
    };
}

/// `value else { Missing => 0 }?` from its `else` on.
pub fn handle(p: *P, at: t.Token, value: t.Index) E!t.Index {
    _ = try p.expect(.kw_else);
    _ = try p.expect(.l_brace);
    const arms = try armList(p);
    return p.add(at, .{ .expr_handle = .{
        .value = value,
        .arms = arms,
        .rest = if (p.eat(.question)) .yes else .no,
    } });
}

fn matchExpr(p: *P) E!t.Index {
    const at = try p.expect(.kw_match);
    const value = try expr.marked(p, true, 0);
    _ = try p.expect(.l_brace);
    const inner = try attrs.attrs(p, true);
    const arms = try armList(p);
    const node = try p.add(at, .{ .expr_match = .{ .value = value, .arms = arms } });
    if (inner.len == 0) return node;
    return p.add(at, .{ .expr_attrs = .{ .attrs = inner, .value = node } });
}

pub fn loop(p: *P) E!t.Index {
    const at = p.at();
    const label = optionalLabel(p);
    if (label != .none) {
        _ = try p.expect(.colon);
        if (p.tag() == .l_brace) return stmts.block(p, .plain, label);
    }
    if (p.eat(.kw_loop)) {
        const body = try stmts.block(p, .plain, .none);
        return p.add(at, .{ .expr_loop = .{ .label = label, .body = body } });
    }
    if (p.eat(.kw_while)) {
        const cond = try expr.condition(p);
        const body = try stmts.block(p, .plain, .none);
        return p.add(at, .{ .expr_while = .{ .label = label, .cond = cond, .body = body } });
    }
    const unrolled = p.word("inline");
    if (unrolled) _ = p.bump();
    _ = try p.expect(.kw_for);
    if (p.tag() == .kw_await) try p.rustWaiting("use for with an iterator whose next call waits");
    const is_await = !unrolled and p.eat(.kw_await);
    const pat = try patterns.pat(p);
    _ = try p.expect(.kw_in);
    const iter = try expr.marked(p, true, 0);
    const body = try stmts.block(p, .plain, .none);
    return p.add(at, .{ .expr_for = .{
        .label = label,
        .pat = pat,
        .iter = iter,
        .body = body,
        .kind = if (unrolled) .@"inline" else if (is_await) .await else .plain,
    } });
}

fn closureOrBlock(p: *P, restricted: bool) E!t.Index {
    const at = p.at();
    const saved = p.setRow(null);
    defer p.row = saved;
    const bound = p.tag() == .kw_for;
    const binder = try paths.binder(p);
    var flags: t.ClosureFlags = .{};
    flags.is_const = p.eat(.kw_const);
    if (!bound and flags.is_const and p.tag() == .l_brace) return stmts.block(p, .const_, .none);
    flags.is_static = p.eat(.kw_static);
    const move_async = p.tag() == .kw_move and
        p.peek(1) == .kw_async and
        @import("../edition.zig").enabled(.modes, p.tokens.editionAt(p.pos));
    if (move_async) _ = p.bump();
    if (p.tag() == .kw_async) try p.rustWaiting("use an ordinary closure for work that may wait");
    flags.is_async = p.eat(.kw_async);
    flags.is_gen = p.eat(.kw_gen);
    flags.is_move = move_async or p.eat(.kw_move);
    if (!bound and !flags.is_const and !flags.is_static and (flags.is_async or flags.is_gen) and p.tag() == .l_brace) {
        const kind: t.BlockKind = if (flags.is_async and flags.is_gen)
            (if (flags.is_move) .async_gen_move else .async_gen)
        else if (flags.is_async)
            (if (flags.is_move) .async_move else .async_)
        else
            (if (flags.is_move) .gen_move else .gen);
        return stmts.block(p, kind, .none);
    }

    _ = try p.expect(.pipe);
    const mark = p.mark();
    while (p.tag() != .pipe and p.tag() != .pipe_pipe) {
        const start = p.at();
        const outer = try attrs.attrs(p, false);
        const pat = try patterns.single(p);
        const ty: t.Index = if (p.eat(.colon)) try types.closureParam(p) else .none;
        try p.push(try p.add(start, .{ .param = .{ .attrs = outer, .pat = pat, .ty = ty } }));
        if (!p.eat(.comma)) break;
    }
    _ = try p.expect(.pipe);
    const params = try p.finish(mark);
    const ret: t.Index = if (p.eat(.arrow)) try types.ty(p) else .none;
    const body = if (ret == .none) try expr.rhs(p, restricted, 0) else try stmts.block(p, .plain, .none);
    return p.add(at, .{ .expr_closure = .{
        .binder = binder,
        .flags = flags,
        .params = params,
        .ret = ret,
        .body = body,
    } });
}
