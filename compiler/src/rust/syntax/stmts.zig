const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;
const t = @import("tree.zig");
const attrs = @import("attrs.zig").attrs;
const items = @import("items.zig");
const expr = @import("expr.zig");
const types = @import("types.zig");
const patterns = @import("patterns.zig");
const I = t.Index;
const Hazards = @import("hazard.zig").Set;

pub fn block(p: *P, kind: t.BlockKind, label: t.OptToken) E!I {
    const at = try p.expect(.l_brace);
    return contents(p, at, kind, label, true, .{});
}

/// The rest of an `unsafe` block after its hazards.
pub fn granted(p: *P, grant: Hazards) E!I {
    const at = try p.expect(.l_brace);
    return contents(p, at, .unsafe_, .none, true, grant);
}

pub fn stmts(p: *P) E!I {
    return contents(p, p.at(), .plain, .none, false, .{});
}

fn contents(p: *P, at: t.Token, kind: t.BlockKind, label: t.OptToken, braces: bool, grant: Hazards) E!I {
    try p.enter();
    defer p.leave();
    const inner = try attrs(p, true);
    const m = p.mark();
    while (p.tag() != .eof and p.tag() != .r_brace) try p.push(try statement(p, .listed));
    if (braces) _ = try p.expect(.r_brace);
    return p.add(at, .{ .block = .{ .kind = kind, .label = label, .grant = grant, .attrs = inner, .stmts = try p.finish(m) } });
}

pub fn stmt(p: *P) E!I {
    return statement(p, .fragment);
}

const Place = enum {
    /// In a block, where a `;` ends it.
    listed,
    fragment,
    /// A fragment in the block that it was given to. It needs no `;`: one after it is a statement of its own.
    captured,
};

fn statement(p: *P, place: Place) E!I {
    const at = p.at();
    const fragment = place != .listed;
<<<<<<< HEAD
    if (p.tag() == .open_none and p.tokens.origin != .file and p.tokens.origin.at(p.pos).forward_only) {
||||||| 7547f3fb3b
    if (p.tag() == .open_none and p.tokens.origin != null and p.tokens.origin.?[p.pos].forward_only) {
=======
    if (p.tag() == .open_none and p.tokens.origin != null and p.tokens.origin.?[p.pos].wrap != .syntax) {
>>>>>>> rust/body-1221
        _ = p.bump();
        const inner = try statement(p, .captured);
        _ = try p.expect(.close_none);
        return inner;
    }
    if (p.eat(.semi)) return p.add(at, .{ .stmt_empty = .{} });
    const outer = try attrs(p, false);
    const extended = p.tag() == .kw_super and p.peek(1) == .kw_let;
    if (extended) _ = p.bump();
    if (p.eat(.kw_let)) {
        const pat = try patterns.single(p);
        const ty = if (p.eat(.colon)) try types.ty(p) else I.none;
        const init = if (p.eat(.eq)) try expr.expr(p) else I.none;
        const other = if (init != .none and p.eat(.kw_else)) try block(p, .plain, .none) else I.none;
        if (!fragment) _ = try p.expect(.semi);
        return p.add(at, .{ .stmt_let = .{
            .is_super = if (extended) .yes else .no,
            .attrs = outer,
            .pat = pat,
            .ty = ty,
            .init = init,
            .else_ = other,
        } });
    }
    if (items.starts(p)) return items.item(p, outer);
    const value = try expr.stmtExpr(p);
    const semi = !fragment and p.eat(.semi);
    if (!semi and !fragment and p.tag() != .r_brace and p.tag() != .eof and !expr.withBlock(p, value)) return p.fail("expected semicolon after expression");
    // `$e;` with a call captured as `$e:expr` is a statement call. A call without braces before the
    // end of a block gives an expression, `m!() }`, and not statements.
    var called = value;
    if (semi) while (p.tree.tag(called) == .expr_paren and p.tokens.tags[@backingInt(p.tree.token(called))] == .open_none) {
        called = p.tree.as(.expr_paren, called).value;
    };
    if (p.tree.tag(called) == .expr_macro and (place == .fragment or semi or (place == .listed and p.tag() != .r_brace) or expr.withBlock(p, called))) {
        const call = p.tree.as(.expr_macro, called);
        return p.add(at, .{ .stmt_macro = .{
            .attrs = outer,
            .path = call.path,
            .open = call.open,
            .args = call.args,
            .semi = if (semi) .yes else .no,
        } });
    }
    return p.add(at, .{ .stmt_expr = .{ .attrs = outer, .value = value, .semi = if (semi) .yes else .no } });
}
