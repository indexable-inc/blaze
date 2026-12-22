const ty = @import("../ty.zig");

/// Preserve the identity of generic constants until substitution. Only
/// literal definitions can be folded here without asking CTFE for a body.
pub fn literal(q: anytype, value: ty.Term, ts: ty.Types) !?ty.Term {
    if (comptime !@hasDecl(@TypeOf(q.*), "expectConst")) return null;
    var def = ts.get(value).ct_unevaluated.def;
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
        if (src.tree.tag(n) != .lit) return null;
        var ctx: @import("../../items/context.zig").Context = .{};
        return try @import("../../items/lower.zig").constant(q, def, &ctx, n, try q.typeOf(def));
    }
}
