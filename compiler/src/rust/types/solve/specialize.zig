//! Which of two impls of one trait is the more special one.
const std = @import("std");
const Def = @import("../../ids.zig").Def;
const fold = @import("../fold.zig");
const infer = @import("../infer.zig");
const relate = @import("../relate.zig");
const root = @import("root.zig");
const ty = @import("../ty.zig");

pub const Answer = enum { yes, no, unknown };

/// A comparison in progress, under the ones whose conditions asked for it.
pub const Pair = struct {
    child: Def,
    parent: Def,
    above: ?*Pair = null,
    /// The answer rests on a comparison further up that is not finished, so nothing may remember it.
    cut: bool = false,

    /// Whether this comparison is already in progress. Then the two have no order.
    pub fn asked(p: *const Pair) bool {
        var up = p.above;
        while (up) |x| : (up = x.above) if (x.child == p.child and x.parent == p.parent) {
            var between = p.above.?;
            while (between != x) : (between = between.above.?) between.cut = true;
            return true;
        };
        return false;
    }
};

/// Whether everything that `child` covers is covered by `parent`, and not the
/// other way round. The impls decide it, and the goal that asks takes no part.
pub fn order(a: std.mem.Allocator, global: *ty.Global, q: anytype, pair: *Pair) anyerror!Answer {
    const child = pair.child;
    const parent = pair.parent;
    const types: ty.Types = .{ .global = global };
    const concrete = (try q.impl(child)).trait.?;
    const general = (try q.impl(parent)).trait.?;
    if (concrete.polarity != .positive or general.polarity != .positive) return .no;
    if (!types.flags(general.args).has_param) return .no;
    if (types.flags(general.args).has_alias or types.flags(concrete.args).has_alias) return .unknown;
    const down = try implies(a, global, q, child, parent, pair);
    if (down != .yes) return down;
    return switch (try implies(a, global, q, parent, child, pair)) {
        .yes => .no,
        .no => .yes,
        .unknown => .unknown,
    };
}

/// Fresh variables for the parameters of `d`.
pub fn fresh(q: anytype, d: Def, table: *infer.Table) !ty.Term {
    const g = try q.generics(d);
    const args = try table.a.alloc(ty.Arg, g.count());
    defer table.a.free(args);
    for (args, 0..) |*arg, n| {
        const sort = g.at(@intCast(n)).sort;
        arg.* = .of(sort, try table.fresh(sort, .general));
    }
    return table.ts.list(args);
}

// Keep the child parameters rigid. Proving overlap with both sides fresh
// only shows that the intersection is nonempty.
fn implies(a: std.mem.Allocator, global: *ty.Global, q: anytype, child: Def, parent: Def, pair: *Pair) anyerror!Answer {
    const concrete = (try q.impl(child)).trait.?;
    const general = (try q.impl(parent)).trait.?;
    var local: ty.Types.Local = undefined;
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = &local };
    var table: infer.Table = .init(a, ts);
    defer table.deinit();
    const vars = try fresh(q, parent, &table);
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
    // Never the cache of the goal that asks: this table keeps lifetimes that a body's table erases, its
    // variables are its own, and a cut comparison answers for this chain only. Too large for a deep stack.
    const cache = try a.create(root.Cache);
    defer a.destroy(cache);
    cache.* = .{};
    var solver = root.Solver(@TypeOf(q)).init(q, &table, cache, try ts.list(env));
    solver.ordering = pair;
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
