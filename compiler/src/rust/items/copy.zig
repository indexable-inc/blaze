//! A value is copied bit by bit, so every field of a `Copy` type is `Copy` (E0204) and the type has no destructor (E0184).
const std = @import("std");
const query = @import("../types/query.zig");
const types = @import("../types/mod.zig");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const propagate = @import("coherence.zig").propagate;

pub fn check(q: anytype, d: Def, i: *const query.Impl) query.Error!void {
    const at = field(q, d, i) catch |err| return propagate(q, d, err);
    if (at) |f| return q.fail(f, if (f == d) "E0184" else "E0204");
}

/// The field that is not `Copy`, or `d` where a destructor is what stands against it.
fn field(q: anytype, d: Def, i: *const query.Impl) anyerror!?Def {
    if (q.types.tag(i.self) != .adt) return null;
    const self = q.types.get(i.self).adt;
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    var local: ty.Types.Local = undefined;
    try local.init(a);
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    var table: types.infer.Table = .init(a, ts, d.owner());
    table.erased = true;
    var memo: types.solve.Cache = .{};
    const facts = try q.predicates(d);
    const env = try a.alloc(ty.Arg, facts.len);
    for (env, facts) |*arg, fact| arg.* = .of(.ty, try types.fold.eraseFree(ts, fact));
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &memo, try ts.list(env));
    for ((try q.adt(self.def)).variants) |variant| for (variant.fields) |f| {
        const t = try types.fold.substEraseFree(ts, try q.typeOf(f), self.args);
        switch ((try solver.require(i.trait.?.def, t)).status) {
            .yes => {},
            .no => return f,
            .ambiguous, .overflow => return error.GapCopyField,
        }
    };
    const drop = q.lang(.drop) orelse return null;
    const self_ = try types.fold.eraseFree(ts, i.self);
    return if (try solver.selectImpl(drop, try ts.list(&.{.of(.ty, self_)})) != null) d else null;
}
