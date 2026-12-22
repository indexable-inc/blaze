//! Which of two impls that both apply is the more special one.
const std = @import("std");
const ty = @import("../ty.zig");
const infer = @import("../infer.zig");
const fold = @import("../fold.zig");
const relate = @import("../relate.zig");
const root = @import("root.zig");
const Def = @import("../../ids.zig").Def;

/// The questions being answered. A pair whose conditions ask about itself has no order.
pub const Pair = struct { child: Def, parent: Def, above: ?*const Pair };

/// Child parameters stay rigid: that both sides meet when both are fresh
/// only shows that the intersection is not empty.
pub fn specializes(q: anytype, a: std.mem.Allocator, global: *ty.Global, cache: *root.Cache, child: Def, parent: Def, above: ?*const Pair) anyerror!bool {
    var up = above;
    while (up) |p| : (up = p.above) if (p.child == child and p.parent == parent) return false;
    const pair: Pair = .{ .child = child, .parent = parent, .above = above };
    const concrete = (try q.impl(child)).trait.?;
    const general = (try q.impl(parent)).trait.?;
    if (concrete.polarity != .positive or general.polarity != .positive) return false;
    var local: ty.Types.Local = undefined;
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = &local };
    if (!ts.flags(general.args).has_param) return false;
    if (ts.flags(general.args).has_alias or ts.flags(concrete.args).has_alias) return false;
    return try implies(q, a, ts, cache, child, parent, &pair) == .yes and try implies(q, a, ts, cache, parent, child, &pair) == .no;
}

/// The impl's parameters as variables.
pub fn instantiate(q: anytype, d: Def, table: *infer.Table) !ty.Term {
    const g = try q.generics(d);
    const args = try table.a.alloc(ty.Arg, g.count());
    defer table.a.free(args);
    for (args, 0..) |*arg, n| {
        const sort = g.at(@intCast(n)).sort;
        arg.* = .of(sort, try table.fresh(sort, .general));
    }
    return table.ts.list(args);
}

const Implication = enum { yes, no, unknown };

fn implies(q: anytype, a: std.mem.Allocator, ts: ty.Types, cache: *root.Cache, child: Def, parent: Def, pair: *const Pair) anyerror!Implication {
    const concrete = (try q.impl(child)).trait.?;
    const general = (try q.impl(parent)).trait.?;
    var table: infer.Table = .init(a, ts);
    defer table.deinit();
    const vars = try instantiate(q, parent, &table);
    const pattern = try fold.subst(ts, general.args, vars);
    if (!try relate.eq(&table, pattern, concrete.args)) {
        if (ts.flags(pattern).has_region or ts.flags(concrete.args).has_region) {
            if (try relate.eq(&table, try fold.eraseFree(ts, pattern), try fold.eraseFree(ts, concrete.args))) return .unknown;
        }
        return .no;
    }
    const args = try table.resolve(vars);
    if (ts.flags(args).has_infer) return .unknown;
    const facts = try q.predicates(child);
    const env = try a.alloc(ty.Arg, facts.len);
    defer a.free(env);
    for (env, facts) |*arg, p| arg.* = .of(.ty, p);
    var solver = root.Solver(@TypeOf(q)).init(q, &table, cache, try ts.list(env));
    solver.ranking = pair;
    for (try q.predicates(parent)) |bound| {
        const goal = try fold.subst(ts, bound, args);
        switch (ts.tag(goal)) {
            .outlives_region, .outlives_ty => if (std.mem.indexOfScalar(ty.Term, facts, goal) == null) return .unknown,
            else => switch ((try solver.prove(goal)).status) {
                .yes => {},
                .no => return .no,
                .ambiguous, .overflow => return .unknown,
            },
        }
    }
    return .yes;
}
