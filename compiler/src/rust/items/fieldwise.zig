//! Impls that promise something of every field. E0204: a value is copied bit by bit, so each is `Copy`, and the type has no
//! destructor (E0184); one that is a constant parameter is compared field by field, so each can be one.
//! E0367: a destructor that runs while compiling ends the fields there too, so each is `[const] Destruct`.
const std = @import("std");
const query = @import("../types/query.zig");
const types = @import("../types/mod.zig");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const propagate = @import("coherence.zig").propagate;

pub fn check(q: anytype, d: Def, i: *const query.Impl, comptime item: enum { copy, drop, const_param_ty }) query.Error!void {
    const need: Def = switch (item) {
        .copy, .const_param_ty => i.trait.?.def,
        .drop => if (i.trait.?.constness == .not) return else q.lang(.destruct) orelse return,
    };
    const at = field(q, d, i, need, if (item == .drop) .maybe else .not) catch |err| return propagate(q, d, err);
    if (at) |f| return q.fail(f, if (item == .drop) "E0367" else if (f == d) "E0184" else "E0204");
}

/// The field that lacks `need`, or `d` where a destructor stands against a copy.
fn field(q: anytype, d: Def, i: *const query.Impl, need: Def, constness: ty.Constness) anyerror!?Def {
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
    // The library's own impls need the feature too.
    const whole = q.langOf(need) == .const_param_ty and !@import("data.zig").hasFeature(q, .{ .crate = d.crate, .index = 0 }, "unsized_const_params");
    for ((try q.adt(self.def)).variants) |variant| for (variant.fields) |f| {
        const t = try types.fold.substEraseFree(ts, try q.typeOf(f), self.args);
        if (whole and @import("wf.zig").unsizes(ts, t)) return f;
        const goal = try ts.make(.{ .is_trait = .{ .regions = 0, .trait = need, .args = try ts.list(&.{.of(.ty, t)}), .polarity = .positive, .constness = constness } });
        switch ((try solver.prove(goal)).status) {
            .yes => {},
            .no => return f,
            .ambiguous, .overflow => return error.GapFieldwiseImpl,
        }
    };
    if (q.langOf(need) != .copy) return null;
    const drop = q.lang(.drop) orelse return null;
    const self_ = try types.fold.eraseFree(ts, i.self);
    return if (try solver.selectImpl(drop, try ts.list(&.{.of(.ty, self_)})) != null) d else null;
}
