//! The same associated error for signature inference and for the generated call.
const ty = @import("ty.zig");
const fold = @import("fold.zig");

/// The type of a field of a value with these arguments, as concrete as the bounds make it.
pub fn held(solver: anytype, field: @import("../ids.zig").Def, args: anytype) !ty.Ty {
    const ts = solver.ts;
    const written = try fold.erase(ts, try fold.subst(ts, try solver.q.typeOf(field), args));
    if (!ts.flags(written).has_alias) return written;
    var concrete = written;
    return if ((try solver.normalize(&concrete)).status == .yes) fold.erase(ts, concrete) else written;
}

pub fn lookup(solver: anytype, t: ty.Ty) !?ty.Ty {
    const ts = solver.ts;
    if (ts.tag(t) != .adt or ts.flags(t).has_infer) return null;
    const tr = solver.q.lang(.end) orelse return null;
    // The blanket implementation exposes explicit calls. Implicit cleanup
    // keeps the original Drop glue, including field drops and unwind edges.
    if (solver.q.lang(.drop)) |drop| {
        var destructors = solver.q.implsOf(solver.table.home, drop, .of(ts, t));
        if (destructors.next() != null) return null;
    }
    const args = try ts.list(&.{.of(.ty, t)});
    if (try solver.selectImpl(tr, args) == null) return null;
    const item = solver.q.lang(.end_error) orelse return error.MissingLangItem;
    var err = try ts.make(.{ .alias = .{ .kind = .projection, .def = item, .args = args } });
    if ((try solver.normalize(&err)).status != .yes) return error.UnwrittenBodyType;
    const result = try solver.table.resolve(err);
    if (ts.tag(result) == .alias or result.isLocal()) return error.UnwrittenBodyType;
    return result;
}
