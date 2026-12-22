//! Resolve each concrete nominal type once, before emitting storage edges.
const std = @import("std");
const types = @import("../../types/mod.zig");
const ty = @import("../../types/ty.zig");
const typed = @import("../../body/typed.zig");
const ids = @import("../../ids.zig");
pub const Behavior = enum { copy, move, drop };
pub const Facts = struct {
    behavior: std.AutoHashMapUnmanaged(ty.Ty, Behavior) = .empty,
    constants: std.AutoHashMapUnmanaged(ids.Def, void) = .empty,
};
pub fn collect(a: std.mem.Allocator, ts: ty.Types, q: anytype, t: *const typed.Typed, output: ty.Ty) !Facts {
    var facts: Facts = .{};
    var table = types.infer.Table.init(a, ts);
    var cache: types.solve.Cache = .{};
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &cache, .no_args);
    for ([_][]const ty.Ty{ &.{output}, t.local_ty, t.expr_ty }) |col| for (col) |v| {
        if (ts.tag(v) != .adt or facts.behavior.contains(v)) continue;
        if (!q.db.indexed) return error.GapDropImplIndex;
        const f = ts.flags(v);
        if (f.has_param or f.has_alias or f.has_infer) return error.GapGenericDrop;
        const copy = q.lang(.copy) orelse return error.GapCopyLangItem;
        if (q.lang(.drop) == null) return error.GapDropLangItem;
        const args = try ts.list(&.{.of(.ty, v)});
        const mode: Behavior = if (try solver.selectImpl(copy, args) != null) .copy else if (try types.select.needsDrop(&solver, v)) .drop else .move;
        try facts.behavior.put(a, v, mode);
    };
    for (t.resolution) |r| if (r == .item) switch (q.kind(r.item.def)) {
        .const_, .assoc_const => try facts.constants.put(a, r.item.def, {}),
        else => {},
    };
    return facts;
}
