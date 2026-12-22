//! Which of two impls of one trait is the more special one.
const std = @import("std");
const Def = @import("../../ids.zig").Def;
const fold = @import("../fold.zig");
const infer = @import("../infer.zig");
const relate = @import("../relate.zig");
const root = @import("root.zig");
const ty = @import("../ty.zig");

pub const Answer = enum { yes, no, unknown };

/// Whether everything that `child` covers is covered by `parent`, and not the
/// other way round. The impls decide it, and no goal takes part.
pub fn order(a: std.mem.Allocator, global: *ty.Global, q: anytype, child: Def, parent: Def) anyerror!Answer {
    const types: ty.Types = .{ .global = global };
    const concrete = (try q.impl(child)).trait.?;
    const general = (try q.impl(parent)).trait.?;
    if (concrete.polarity != .positive or general.polarity != .positive) return .no;
    if (!types.flags(general.args).has_param) return .no;
    if (types.flags(general.args).has_alias or types.flags(concrete.args).has_alias) return .unknown;
    const down = try implies(a, global, q, child, parent);
    if (down != .yes) return down;
    return switch (try implies(a, global, q, parent, child)) {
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
fn implies(a: std.mem.Allocator, global: *ty.Global, q: anytype, child: Def, parent: Def) anyerror!Answer {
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
    // Terms of this table must not reach the cache of the goal that asks. It is too large for a deep stack.
    const cache = try a.create(root.Cache);
    defer a.destroy(cache);
    cache.* = .{};
    var solver = root.Solver(@TypeOf(q)).init(q, &table, cache, try ts.list(env));
    solver.ordering = true;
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
