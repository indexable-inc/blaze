//! Evidence provided by the caller, associated items and existential types.
const std = @import("std");
const ty = @import("../ty.zig");
const fold = @import("../fold.zig");
const relate = @import("../relate.zig");
const root = @import("root.zig");
const Term = ty.Term;
const Result = root.Result;
const Set = std.array_hash_map.Auto(Term, void);

fn existential(s: anytype, t: Term, p: Term) anyerror!Term {
    const first = [_]ty.Arg{.of(.ty, t)};
    return switch (s.ts.get(p)) {
        .exists_trait => |x| s.traitGoal(x.trait, try root.concat(s.ts, &first, s.ts.items(x.args))),
        .exists_auto => |x| s.traitGoal(x.trait, try s.ts.list(&first)),
        .exists_projection => |x| s.ts.make(.{ .is_projection = .{ .regions = 0, .def = x.def, .args = try root.concat(s.ts, &first, s.ts.items(x.args)), .term = x.term } }),
        else => error.InvalidExistential,
    };
}

fn addObject(s: anytype, set: *Set, t: Term) anyerror!void {
    const d = s.ts.get(t).dynamic;
    if (d.regions != 0) return error.HigherRankedObject;
    for (s.ts.items(d.preds)) |p| try set.put(s.table.a, try existential(s, t, p.term()), {});
}

pub fn search(s: anytype, g: Term, t: Term) anyerror!?Result {
    if (s.env == Term.no_args and s.ts.tag(t) != .alias and s.ts.tag(t) != .dynamic) return null;
    var set: Set = .empty;
    defer set.deinit(s.table.a);
    for (s.ts.items(s.env)) |p| try set.put(s.table.a, p.term(), {});
    switch (s.ts.get(t)) {
        .alias => |alias| {
            for (try s.q.itemBounds(alias.def)) |p| try set.put(s.table.a, try fold.subst(s.ts, p, alias.args), {});
        },
        .dynamic => try addObject(s, &set, t),
        else => {},
    }
    return elaborate(s, &set, g);
}

fn matches(s: anytype, g: Term, candidate: Term) anyerror!bool {
    if (g == candidate) return true;
    const c = s.ts.get(candidate);
    switch (s.ts.get(g)) {
        .is_trait => |p| {
            if (c != .is_trait or c.is_trait.trait != p.trait or c.is_trait.polarity != p.polarity) return false;
            if (p.constness != .not and c.is_trait.constness != .const_ and p.constness != c.is_trait.constness) return false;
            return relate.eq(s.table, p.args, c.is_trait.args);
        },
        .is_projection => |p| {
            if (c != .is_projection or c.is_projection.def != p.def) return false;
            return relate.eq(s.table, g, candidate);
        },
        else => return error.InvalidBoundGoal,
    }
}

fn elaborate(s: anytype, set: *Set, g: Term) anyerror!?Result {
    const start = s.table.snapshot();
    var commit = false;
    defer if (commit) s.table.commit(start) else s.table.rollback(start);
    var choice: ?Term = null;
    var answer: ?Term = null;
    var i: usize = 0;
    while (i < set.count()) : (i += 1) {
        if (i == 1024) return root.overflow(g);
        const p = set.keys()[i];
        const candidate = switch (s.ts.tag(p)) {
            .is_trait, .is_projection => try root.instantiate(s, p, false),
            else => continue,
        };
        {
            const probe = s.table.snapshot();
            defer s.table.rollback(probe);
            if (try matches(s, g, candidate)) {
                const resolved = try s.table.resolve(g);
                if (answer != null and answer.? != resolved) return root.ambiguous;
                answer = resolved;
                choice = candidate;
                if (!s.ts.flags(g).has_infer) break;
            }
        }
        const bound = s.ts.get(candidate);
        if (bound != .is_trait or bound.is_trait.polarity != .positive) continue;
        const tr = bound.is_trait;
        for (try s.q.superPredicates(tr.trait)) |sup| {
            try set.put(s.table.a, try fold.subst(s.ts, sup, tr.args), {});
        }
    }
    const selected = choice orelse return null;
    if (!try matches(s, g, selected)) return error.InconsistentBound;
    commit = true;
    return root.yes;
}

pub fn object(s: anytype, t: Term, target: Term) anyerror!Result {
    const dst = s.ts.get(target).dynamic;
    if (dst.regions != 0) return error.HigherRankedObject;
    const src = s.ts.get(t);
    var set: Set = .empty;
    defer set.deinit(s.table.a);
    if (src == .dynamic) {
        try addObject(s, &set, t);
        if (dst.region != Term.re_erased and src.dynamic.region != Term.re_static and dst.region != src.dynamic.region) return error.ObjectOutlives;
    } else {
        const sized = s.q.lang(.sized) orelse return error.MissingSized;
        const r = try s.require(sized, t);
        if (r.status != .yes) return r;
        if (dst.region != Term.re_erased) return error.ObjectOutlives;
    }
    for (s.ts.items(dst.preds)) |p| {
        const goal = try existential(s, t, p.term());
        // Upcasting requires evidence on the object itself. Blanket impls
        // cannot supply a missing vtable segment.
        const result = if (src == .dynamic) (try elaborate(s, &set, goal)) orelse return root.no(goal) else try s.prove(goal);
        if (result.status != .yes) return result;
    }
    return root.yes;
}
