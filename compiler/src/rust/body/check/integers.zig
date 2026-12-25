const ty = @import("../../types/ty.zig");
const hir = @import("../hir.zig");
const numbers = @import("../../types/numbers.zig");

/// The ends of a range in a pattern. They never wrap, as in rustc.
pub fn checkRanges(c: anytype) !void {
    for (c.b.pats) |p| {
        if (p == .range) {
            for ([_]hir.Opt(hir.Expr){ p.range.start, p.range.end }) |end| {
                var e = end.unwrap() orelse continue;
                const outer = c.b.exprs[@backingInt(e)];
                if (outer == .unary and outer.unary.op == .neg) e = outer.unary.value;
                const node = c.b.exprs[@backingInt(e)];
                if (node != .lit or node.lit != .int) continue;
                const t = c.expr_ty[@backingInt(e)];
                const kind = numbers.integer(c.ts, t) orelse continue;
                if (!kind.fits(node.lit.int.value, node.lit.int.negated)) {
                    return c.fault(e, .integer_out_of_range, t, .err);
                }
            }
        }
    }
}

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
        !@import("../../names/lints.zig").wraps(c.q, c.b.owner, c.b.expr_origins[@backingInt(e)].place))
        return c.fault(e, .integer_out_of_range, t, .err);
}
