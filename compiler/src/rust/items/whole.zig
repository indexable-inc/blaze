//! Impls that a type has for all its values or for none: its destructor, and the refusal of an auto trait. No use of
//! the type asks for their conditions, so the type itself has to grant them.
//! E0120: only a type of this crate has a destructor. E0366: the impl is for some arguments of the type only.
//! E0367: it asks more of them than the type does.
const std = @import("std");
const query = @import("../types/query.zig");
const types = @import("../types/mod.zig");
const ty = @import("../types/ty.zig");
const outlives = @import("../types/outlives.zig");
const Reason = @import("../state.zig").Reason;
const Def = @import("../ids.zig").Def;

pub fn check(q: anytype, d: Def, i: *const query.Impl) query.Error!void {
    const adt = switch (q.types.get(i.self)) {
        .adt => |x| x,
        .alias => return if (i.trait.?.polarity == .positive) q.gap(d, "destructor of a projection"),
        else => return if (i.trait.?.polarity == .positive) q.fail(d, "E0120"),
    };
    if (i.trait.?.polarity == .positive and adt.def.crate != d.crate) return q.fail(d, "E0120");
    if (q.types.items(adt.args).len == 0 and (try q.predicates(d)).len == 0) return;
    const r = judge(q, d, adt.def, q.types.items(adt.args)) catch |err| return @import("coherence.zig").propagate(q, d, err);
    if (r) |x| return q.report(d, x.state, x.text);
}

fn judge(q: anytype, d: Def, adt: Def, args: []const ty.Arg) anyerror!?Reason {
    const wrong: Reason = .{ .state = .wrong, .text = "E0367" };
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    var local: ty.Types.Local = undefined;
    try local.init(a);
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };

    // The impl's parameters in the terms of the type. No argument of the type tells a lifetime that stays erased.
    const own = q.types.items(try q.identity(d));
    const theirs = q.types.items(try q.identity(adt));
    const names = try a.alloc(ty.Arg, own.len);
    const met = try a.alloc(bool, own.len);
    @memset(met, false);
    for (names, own) |*to, from| to.* = if (from.sort == .region) .of(.region, .re_erased) else from;
    for (args, theirs) |arg, name| {
        const at = for (own, 0..) |x, at| {
            if (x == arg) break at;
        } else return .{ .state = .wrong, .text = "E0366" };
        if (met[at]) return .{ .state = .wrong, .text = "E0366" };
        met[at] = true;
        names[at] = name;
    }
    const renamed = try ts.list(names);

    const given = try q.predicates(adt);
    var lifetimes: std.ArrayList(ty.Pred) = .empty;
    var goals: std.ArrayList(ty.Pred) = .empty;
    // Some lifetime fits a bound from one side; from both, it carries the bound on.
    var below = false;
    var above = false;
    for (try q.predicates(d)) |written| {
        const pred = try types.fold.subst(ts, written, renamed);
        if (std.mem.indexOfScalar(ty.Pred, given, pred) != null) continue;
        switch (ts.get(pred)) {
            .outlives_ty => |x| if (x.region == ty.Term.re_erased) {
                below = true;
            } else try lifetimes.append(a, pred),
            .outlives_region => |x| if (x.b == ty.Term.re_erased) {
                below = below or x.a != x.b;
            } else if (x.a == ty.Term.re_erased) {
                above = true;
            } else try lifetimes.append(a, pred),
            .const_has_type => {},
            .is_trait => |x| {
                var goal = x;
                // `[const]` is asked of a caller. The type has to say only that the trait holds.
                if (goal.constness == .maybe) goal.constness = .not;
                try goals.append(a, try types.fold.eraseFree(ts, try ts.make(.{ .is_trait = goal })));
            },
            else => try goals.append(a, try types.fold.eraseFree(ts, pred)),
        }
    }
    if (below and above) return .{ .state = .gap, .text = "bound through a lifetime that no argument tells" };
    if (try @import("outlives.zig").owes(q, ts, adt, lifetimes.items)) |r| return if (r.state == .wrong) wrong else r;
    if (goals.items.len == 0) return null;

    var table: types.infer.Table = .init(a, ts, d.owner());
    table.erased = true;
    var memo: types.solve.Cache = .{};
    const env = try a.alloc(ty.Arg, given.len);
    for (env, given) |*arg, fact| arg.* = .of(.ty, try types.fold.eraseFree(ts, fact));
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &memo, try ts.list(env));
    for (goals.items) |goal| switch ((try solver.prove(goal)).status) {
        .yes => {},
        .no => return wrong,
        .ambiguous, .overflow => return error.GapWholeImpl,
    };
    return null;
}
