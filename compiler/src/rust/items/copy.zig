//! E0204: a value is copied bit by bit, so every field of a `Copy` type is `Copy`.
const std = @import("std");
const query = @import("../types/query.zig");
const types = @import("../types/mod.zig");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const propagate = @import("coherence.zig").propagate;

pub fn check(q: anytype, d: Def, i: *const query.Impl) query.Error!void {
    const at = field(q, d, i) catch |err| return propagate(q, d, err);
    if (at) |f| return q.fail(f, "E0204");
}

fn field(q: anytype, d: Def, i: *const query.Impl) anyerror!?Def {
    if (q.types.tag(i.self) != .adt) return null;
    const self = q.types.get(i.self).adt;
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    var local: ty.Types.Local = undefined;
    try local.init(a);
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    var table: types.infer.Table = .init(a, ts);
    table.erased = true;
    var memo: types.solve.Cache = .{};
    const facts = try q.predicates(d);
    const env = try a.alloc(ty.Arg, facts.len);
    for (env, facts) |*arg, fact| arg.* = .of(.ty, try types.fold.eraseFree(ts, fact));
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &memo, try ts.list(env));
    for ((try q.adt(self.def)).variants) |variant| for (variant.fields) |f| {
        const t = try types.fold.eraseFree(ts, try types.fold.subst(ts, try q.typeOf(f), self.args));
        switch ((try solver.require(i.trait.?.def, t)).status) {
            .yes => {},
            .no => return f,
            .ambiguous, .overflow => return error.GapCopyField,
        }
    };
    return null;
}
