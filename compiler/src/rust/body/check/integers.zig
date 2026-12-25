const ty = @import("../../types/ty.zig");
const hir = @import("../hir.zig");
const numbers = @import("../../types/numbers.zig");

// An unsuffixed literal may acquire its width only after its last use.
pub fn checkLiteral(c: anytype, e: hir.Expr, t: ty.Term) !void {
    const node = c.b.exprs[@backingInt(e)];
    if (node != .lit or node.lit != .int) return;
    const x = node.lit.int;
    const kind = numbers.integer(c.ts, t) orelse return;
    if (kind.fits(x.value, x.negated)) return;
    if (x.negated and !kind.signed) return c.fault(e, .unary_operand, t, .err);
    // The widths that only our language has never wrap, in any edition.
    if (c.ts.tag(t) == .arbitrary_int or
        !@import("../overflowing.zig").wraps(c.q, c.b.owner, c.b.expr_origins[@backingInt(e)], x.wraps))
        return c.fault(e, .integer_out_of_range, t, .err);
}
