const ty = @import("../ty.zig");

/// Preserve the identity of generic constants until substitution. Only
/// literal definitions can be folded here without asking CTFE for a body.
pub fn literal(q: anytype, value: ty.Term, ts: ty.Types) !?ty.Term {
    if (comptime !@hasDecl(@TypeOf(q.*), "expectConst")) return null;
    var def = ts.get(value).ct_unevaluated.def;
    if (q.kind(def) == .anon_const) {
        const place = q.row(def).place;
        if (q.src(def, place) != q.source(def)) return null;
        const tag = q.source(def).tree.tag(place.node);
        if (tag != .block and tag != .arg_const and tag != .expr_binary and tag != .expr_paren) return null;
        if (try q.typeOf(def) != ty.Term.prim(.usize)) return null;
        return sizeTerm(q, ts, def, place.node);
    }
    if (ts.items(ts.get(value).ct_unevaluated.args).len != 0) return null;
    // Alias chains share a single frame. Brent's cycle check keeps a
    // malformed definition from driving an unbounded worklist.
    var anchor = def;
    var period: usize = 1;
    var distance: usize = 0;
    while (true) {
        if (q.kind(def) != .const_) return null;
        const node = q.node(def);
        if (node != .item_const or node.item_const.value == .none) return null;
        const src = q.src(def, q.row(def).place);
        if (src != q.source(def)) return null;
        var n = node.item_const.value;
        while (src.tree.tag(n) == .expr_paren) n = src.tree.as(.expr_paren, n).value;
        if (src.tree.tag(n) == .expr_path) {
            const path = src.tree.as(.expr_path, n).path;
            const p = q.path(def, path) orelse return null;
            if (p.unresolved != 0 or p.res != .def or q.kind(p.res.def) != .const_) return null;
            if ((try q.generics(p.res.def)).count() != 0) return null;
            if (try q.typeOf(def) != try q.typeOf(p.res.def)) return error.ConstantAliasType;
            def = p.res.def;
            if (def == anchor) return error.ConstantAliasCycle;
            distance += 1;
            if (distance == period) {
                anchor = def;
                period *|= 2;
                distance = 0;
            }
            continue;
        }
        if (src.tree.tag(n) != .lit) {
            if (try q.typeOf(def) != ty.Term.prim(.usize)) return null;
            return sizeTerm(q, ts, def, n);
        }
        var ctx: @import("../../items/context.zig").Context = .{};
        return try @import("../../items/lower.zig").constant(q, def, &ctx, n, try q.typeOf(def));
    }
}

const tree = @import("../../syntax/tree.zig");
const Def = @import("../../ids.zig").Def;

fn sizeTerm(q: anytype, ts: ty.Types, def: Def, n: tree.Index) !?ty.Term {
    const v = try size(q, def, n, 0) orelse return null;
    return try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = v, .w1 = 0, .w2 = 0, .w3 = 0 } });
}

// The solver has no target layout. Fold only operations that fit on
// every supported pointer width, leaving larger expressions for CTFE.
fn size(q: anytype, def: Def, n: tree.Index, depth: usize) anyerror!?u16 {
    if (depth >= 128) return error.ConstantDepth;
    const tr = &q.source(def).tree;
    switch (tr.get(n)) {
        .arg_const => |x| return size(q, def, x.value, depth + 1),
        .expr_paren => |x| return size(q, def, x.value, depth + 1),
        .block => |x| {
            if (x.kind != .plain or x.stmts.len != 1 or x.attrs.len != 0) return null;
            const stmt = tr.get(tr.list(x.stmts)[0]);
            if (stmt != .stmt_expr or stmt.stmt_expr.semi != .no or stmt.stmt_expr.attrs.len != 0) return null;
            return size(q, def, stmt.stmt_expr.value, depth + 1);
        },
        .lit => {
            var ctx: @import("../../items/context.zig").Context = .{};
            const t = try @import("../../items/lower.zig").constant(q, def, &ctx, n, .usize);
            const v = q.types.get(t).ct_int;
            if (v.w1 | v.w2 | v.w3 != 0 or v.w0 > 65535) return null;
            return @intCast(v.w0);
        },
        .expr_binary => |x| {
            const a = try size(q, def, x.lhs, depth + 1) orelse return null;
            const b = try size(q, def, x.rhs, depth + 1) orelse return null;
            const result = switch (x.op) {
                .add => @addWithOverflow(a, b),
                .sub => @subWithOverflow(a, b),
                .mul => @mulWithOverflow(a, b),
                .div => return if (b == 0) null else a / b,
                .rem => return if (b == 0) null else a % b,
                .bit_and => return a & b,
                .bit_or => return a | b,
                .bit_xor => return a ^ b,
                .shl, .shr, .eq, .ne, .lt, .le, .gt, .ge, .and_, .or_ => return null,
            };
            return if (result[1] == 0) result[0] else null;
        },
        else => return null,
    }
}
