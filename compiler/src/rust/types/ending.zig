//! The same associated error for signature inference and for the generated call.
const ty = @import("ty.zig");

pub fn lookup(solver: anytype, t: ty.Ty) !?ty.Ty {
    const ts = solver.ts;
    if (ts.tag(t) != .adt or ts.flags(t).has_infer) return null;
    const tr = solver.q.lang(.end) orelse return null;
    const args = try ts.list(&.{.of(.ty, t)});
    if (try solver.selectImpl(tr, args) == null) return null;
    const item = solver.q.lang(.end_error) orelse return error.MissingLangItem;
    var err = try ts.make(.{ .alias = .{ .kind = .projection, .def = item, .args = args } });
    if ((try solver.normalize(&err)).status != .yes) return error.UnwrittenBodyType;
    const result = try solver.table.resolve(err);
    if (ts.tag(result) == .alias or result.isLocal()) return error.UnwrittenBodyType;
    return result;
}
