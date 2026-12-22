const ty = @import("../../types/ty.zig");
const hir = @import("../hir.zig");

// An unsuffixed literal may acquire its width only after its last use.
pub fn checkLiteral(c: anytype, e: hir.Expr, t: ty.Term) !void {
    const node = c.b.exprs[@backingInt(e)];
    if (node != .lit or node.lit != .int) return;
    const x = node.lit.int;
    const w = c.ts.get(t).arbitrary_int.value;
    const limit = @as(u128, 1) << (w.bits - @as(u7, @intFromBool(w.signed)));
    if (x.negated and !w.signed) return c.fault(e, .invalid_operand, t, .err);
    if (x.value >= limit and !(x.negated and x.value == limit))
        return c.fault(e, .integer_out_of_range, t, .err);
}
