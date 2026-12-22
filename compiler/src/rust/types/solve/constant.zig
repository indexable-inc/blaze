const ty = @import("../ty.zig");

/// Preserve the identity of generic constants until substitution. Only
/// literal definitions can be folded here without asking CTFE for a body.
pub fn literal(q: anytype, value: ty.Term, ts: ty.Types) !?ty.Term {
    if (comptime !@hasDecl(@TypeOf(q.*), "expectConst")) return null;
    const v = ts.get(value).ct_unevaluated;
    if (ts.items(v.args).len != 0 or q.kind(v.def) != .const_) return null;
    const node = q.node(v.def);
    if (node != .item_const or node.item_const.value == .none) return null;
    const src = q.src(v.def, q.row(v.def).place);
    if (src != q.source(v.def)) return null;
    var n = node.item_const.value;
    while (src.tree.tag(n) == .expr_paren) n = src.tree.as(.expr_paren, n).value;
    if (src.tree.tag(n) != .lit) return null;
    var ctx: @import("../../items/context.zig").Context = .{};
    return try @import("../../items/lower.zig").constant(q, v.def, &ctx, n, try q.typeOf(v.def));
}
