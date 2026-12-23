//! Passes over frozen item answers. Overlap needs a complete impl index.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const query = @import("../types/query.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const Def = ids.Def;
const witness = @import("../types/witness.zig");
const specialize = @import("../types/solve/specialize.zig");
const Error = query.Error;

const hasAttribute = @import("data.zig").hasAttribute;

const Coverage = enum { local, uncovered, foreign };

/// `t` is resolved. An inference variable stands for any type a downstream
/// crate could write, like a parameter of the impl. A projection without a value counts as `alias`.
fn coverage(q: anytype, ts: ty.Types, d: Def, t: ty.Term, alias: Coverage, depth: u32) Error!Coverage {
    if (depth == ty.nesting_limit) return q.gap(d, "orphan type depth");
    return switch (ts.get(t)) {
        .param => .uncovered,
        .infer => |v| if (v.kind == .general) .uncovered else .foreign,
        .ref => |r| coverage(q, ts, d, r.ty, alias, depth + 1),
        .adt => |a| {
            if (a.def.crate == d.crate) return .local;
            if ((try q.adt(a.def)).flags.fundamental) {
                for (ts.items(a.args)) |arg| {
                    if (arg.sort != .ty) continue;
                    const found = try coverage(q, ts, d, arg.term(), alias, depth + 1);
                    if (found != .foreign) return found;
                }
            }
            return .foreign;
        },
        .foreign => |f| if (f.def.crate == d.crate) .local else .foreign,
        .dynamic => if (query.SelfKey.of(ts, t).dynamic) |tr|
            (if (tr.crate == d.crate) Coverage.local else Coverage.foreign)
        else
            .foreign,
        .alias => alias,
        inline .pattern, .via => |p| coverage(q, ts, d, p.ty, alias, depth + 1),
        else => .foreign,
    };
}

/// Whether `member` of the inherent impl `d` may belong to `t`, when the type that `d` names is not known.
pub fn mayOwn(q: anytype, ts: ty.Types, d: Def, member: Def, t: ty.Term) bool {
    const nominal: ?Def = switch (ts.get(t)) {
        inline .adt, .foreign => |a| a.def,
        .dynamic => query.SelfKey.of(ts, t).dynamic orelse return true,
        else => null,
    };
    if (nominal) |owner| if (owner.crate == d.crate) return true;
    if (hasAttribute(q, member, .rustc_allow_incoherent_impl)) return true;
    return nominal == null and hasAttribute(q, rootOf(q, d), .rustc_coherence_is_core);
}

fn rootOf(q: anytype, d: Def) Def {
    var root = d;
    while (q.parent(root)) |p| root = p;
    return root;
}

fn inherentOwner(q: anytype, d: Def, i: *const query.Impl) Error!void {
    const nominal: ?Def = switch (q.types.get(i.self)) {
        inline .adt, .foreign => |a| a.def,
        .dynamic => query.SelfKey.of(q.types, i.self).dynamic orelse return q.fail(d, "E0785"),
        .param, .alias => return q.fail(d, "E0118"),
        else => null,
    };
    const code = if (nominal) |owner| blk: {
        if (owner.crate == d.crate) return;
        if (!hasAttribute(q, owner, .rustc_has_incoherent_inherent_impls)) return q.fail(d, "E0116");
        break :blk "E0116";
    } else blk: {
        const root = rootOf(q, d);
        if (hasAttribute(q, root, .rustc_coherence_is_core)) return;
        // In compiler-internal crates permission is checked on each member.
        if (i.items.len == 0 and try q.enables(root, "rustc_attrs")) return;
        break :blk "E0390";
    };
    if (i.items.len == 0) return q.fail(d, code);
    for (i.items) |member| {
        if (!hasAttribute(q, member, .rustc_allow_incoherent_impl)) return q.fail(member, code);
    }
}

pub fn orphan(q: anytype, d: Def) Error!void {
    if (q.kind(d) != .impl or witness.named(q, d)) return;
    const i = try q.impl(d);
    const tr = i.trait orelse return inherentOwner(q, d, i);
    if (tr.def.crate == d.crate) return;
    if (!q.types.flags(tr.args).has_alias) return covered(q, q.types, d, i, tr.args);
    valued(q, d, i) catch |e| return propagate(q, d, e);
}

/// Reads the header of `i` once its projections have their values. The impl's own conditions are
/// not used: `where L: Tr` hides the value that the impl of `Tr` for L gives. A projection keeps its
/// value to itself where another crate may add the impl that gives it, as for `Box<T>` and `&T`.
fn valued(q: anytype, d: Def, i: *const query.Impl) anyerror!void {
    const a = q.query_scratch orelse q.types.allocator();
    var local: ty.Types.Local = undefined;
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    var table: types.infer.Table = .init(a, ts, d.owner());
    table.intercrate = true;
    defer table.deinit();
    var cache: types.solve.Cache = .{};
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &cache, .no_args);
    var aliases: std.ArrayList(types.relate.Deferred) = .empty;
    defer aliases.deinit(a);
    const open = try types.fold.eraseFree(ts, try types.fold.subst(ts, i.trait.?.args, try specialize.fresh(q, d, &table)));
    const head = try types.relate.generalize(&table, open, &aliases, .refuse);
    // The first pass also takes projections apart that are asked of projections. Each later one needs a new value.
    var pass: u32 = 0;
    while (true) : (pass += 1) {
        const left = aliases.items.len;
        if (!try settle(q, &solver, d, &aliases, .fixed)) return error.HeaderWithoutValue;
        if (aliases.items.len == 0 or pass != 0 and aliases.items.len >= left) break;
    }
    return covered(q, ts, d, i, try table.resolve(head));
}

/// `args` are those of the trait in the header of `i`, with what is known of their projections.
fn covered(q: anytype, ts: ty.Types, d: Def, i: *const query.Impl, args: ty.List) Error!void {
    const tr = i.trait.?;
    var uncovered = false;
    for (q.types.items(tr.args), ts.items(args)) |written, arg| {
        if (arg.sort != .ty) continue;
        switch (try coverage(q, ts, d, arg.term(), .foreign, 0)) {
            // A parameter that only the value of a projection shows is no reason to refuse: rustc warns.
            .uncovered => uncovered = uncovered or try coverage(q, q.types, d, written.term(), .foreign, 0) == .uncovered,
            .foreign => {},
            .local => {
                if (uncovered) return q.fail(d, "E0210");
                if ((try q.trait(tr.def)).flags.auto) {
                    switch (q.types.get(i.self)) {
                        inline .adt, .foreign => |a| if (a.def.crate != d.crate) return q.fail(d, "E0321"),
                        else => return q.fail(d, "E0321"),
                    }
                }
                return;
            },
        }
    }
    return q.fail(d, if (uncovered) "E0210" else "E0117");
}

pub fn propagate(q: anytype, d: Def, err: anyerror) Error {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.Reported => error.Reported,
        error.Cycle => error.Cycle,
        else => q.failed(d, err),
    };
}

/// Whether an impl that is missing now stays missing: neither an upstream nor
/// a downstream crate may add it. `args` are resolved.
fn knowable(q: anytype, ts: ty.Types, d: Def, tr: Def, args: ty.List) Error!bool {
    const flags = (try q.trait(tr)).flags;
    if (flags.deny_explicit_impl) return true;
    var local = tr.crate == d.crate or flags.fundamental;
    for (ts.items(args)) |arg| {
        if (arg.sort != .ty) continue;
        switch (try coverage(q, ts, d, arg.term(), .uncovered, 0)) {
            .local => local = true,
            .uncovered => return false,
            .foreign => {},
        }
    }
    return local;
}

/// Compares each alias that has a value by now with what stands in its place.
/// The rest stay in `aliases`. False when a value differs. `fixed`: only a value that no other
/// crate can change counts.
fn settle(q: anytype, solver: anytype, d: Def, aliases: *std.ArrayList(types.relate.Deferred), which: enum { any, fixed }) !bool {
    const table = solver.table;
    const ts = table.ts;
    var goals: std.ArrayList(ty.Term) = .empty;
    defer goals.deinit(table.a);
    var left: usize = 0;
    var i: usize = 0;
    // A value can bring more aliases, which are read in the same pass. `wave`: where those begin that the values
    // of the wave before brought. Each wave can make a type one level deeper, and a table reads 192 levels.
    var wave = aliases.items.len;
    var waves: u32 = 0;
    while (i < aliases.items.len) : (i += 1) {
        if (i == wave) {
            wave = aliases.items.len;
            waves += 1;
            if (waves == 64) return error.OverlapOverflow;
        }
        const alias = aliases.items[i];
        var value = try table.resolve(alias.alias);
        if (value == try table.resolve(alias.target)) continue;
        if (which == .fixed and ts.tag(value) == .alias) {
            var p = ts.get(value).alias;
            p.args = try types.relate.generalize(table, p.args, aliases, .refuse);
            value = try ts.make(.{ .alias = p });
        }
        const open = which == .fixed and !try fixed(q, ts, d, value);
        const known = (if (open) null else switch ((try solver.normalize(&value)).status) {
            .yes => value,
            .no, .ambiguous => try onlyValue(q, solver, d, alias, &goals),
            .overflow => return error.OverlapOverflow,
        }) orelse {
            aliases.items[left] = .{ .alias = if (open) value else alias.alias, .target = alias.target };
            left += 1;
            continue;
        };
        const shape = try types.relate.generalize(table, try types.fold.eraseFree(ts, known), aliases, .refuse);
        if (!try types.relate.eq(table, shape, alias.target)) return false;
        if (aliases.items.len > 256) return error.OverlapOverflow;
    }
    aliases.shrinkRetainingCapacity(left);
    return true;
}

/// `settle`, which leaves the table as it was and drops the aliases when their values have no end.
fn settleSome(q: anytype, solver: anytype, d: Def, aliases: *std.ArrayList(types.relate.Deferred), endless: *bool) !bool {
    const before = solver.table.snapshot();
    const apart = !(settle(q, solver, d, aliases, .any) catch |err| {
        solver.table.rollback(before);
        if (err != error.OverlapOverflow) return err;
        endless.* = true;
        aliases.clearRetainingCapacity();
        return true;
    });
    solver.table.commit(before);
    return !apart;
}

/// Whether no other crate may add the impl that gives the alias `t` its value.
fn fixed(q: anytype, ts: ty.Types, d: Def, t: ty.Term) !bool {
    if (ts.tag(t) != .alias) return true;
    const p = ts.get(t).alias;
    if (p.kind != .projection) return true;
    const tr = q.parent(p.def) orelse return error.MissingProjectionParent;
    return knowable(q, ts, d, tr, try ts.list(ts.items(p.args)[0..(try q.generics(tr)).count()]));
}

/// The value of an alias whose arguments are still open, when one impl gives
/// it for all of them and no other crate may add an impl.
fn onlyValue(q: anytype, solver: anytype, d: Def, alias: types.relate.Deferred, goals: *std.ArrayList(ty.Term)) !?ty.Term {
    const ts = solver.ts;
    const term = try solver.table.resolve(alias.alias);
    if (ts.tag(term) != .alias or ts.get(term).alias.kind != .projection or !try fixed(q, ts, d, term)) return null;
    const p = ts.get(term).alias;
    // That the impl's conditions hold is not asked: a header with this alias needs them anyway.
    goals.clearRetainingCapacity();
    const goal = try ts.make(.{ .is_projection = .{ .regions = 0, .def = p.def, .args = p.args, .term = .of(.ty, alias.target) } });
    const found = try solver.expand(goal, goals) orelse return null;
    return found.value;
}

fn overlaps(q: anytype, first: Def, second: Def) anyerror!bool {
    var local: ty.Types.Local = undefined;
    const a = q.query_scratch orelse q.types.allocator();
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    var table: types.infer.Table = .init(a, ts, first.owner());
    table.intercrate = true;
    defer table.deinit();
    var cache: types.solve.Cache = .{};
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &cache, .no_args);
    const defs = [_]Def{ first, second };
    var substitutions: [2]ty.List = undefined;
    var heads: [2]ty.Term = undefined;
    for (defs, 0..) |d, n| {
        const i = try q.impl(d);
        substitutions[n] = try specialize.fresh(q, d, &table);
        const head = if (i.trait) |tr| tr.args else i.self;
        heads[n] = try types.fold.subst(ts, head, substitutions[n]);
    }
    // An alias is unknown until the heads around it have matched: `impl<I> P<I, <I as S>::X> for &str`
    // and `impl<F, I, O> P<I, O> for F` meet for every O, and only the bound on F keeps them apart.
    var aliases: std.ArrayList(types.relate.Deferred) = .empty;
    defer aliases.deinit(a);
    // Different named regions cannot prove disjointness.
    for (&heads) |*head| head.* = try types.relate.generalize(&table, try types.fold.eraseFree(ts, head.*), &aliases, .refuse);
    if (!try types.relate.eq(&table, heads[0], heads[1])) return false;
    // `?T = Matrix<<?T as S>::X>` has values without end where `Matrix<_>` has an X. A condition can still keep
    // the impls apart, so the search goes on without them; unanswered, it ends as an overflow.
    var overflowed = false;
    if (!try settleSome(q, &solver, first, &aliases, &overflowed)) return false;
    var goals: std.ArrayList(ty.Term) = .empty;
    defer goals.deinit(a);
    for (defs, substitutions) |d, args| for (try q.predicates(d)) |bound| {
        const goal = try types.fold.subst(ts, bound, args);
        switch (ts.tag(goal)) {
            .outlives_region, .outlives_ty, .const_has_type => {},
            .is_trait => {
                // Overlap at runtime suffices even if only one impl can run in const contexts.
                var pred = ts.get(goal).is_trait;
                if (pred.constness == .maybe) pred.constness = .not;
                try goals.append(a, try ts.make(.{ .is_trait = pred }));
            },
            else => try goals.append(a, goal),
        }
    };
    // `R: Ranged<O = Def>` says no for `G<?T>` as soon as its only impl says `O = NoDef`, whatever T is. The goal
    // alone stays open until T is known.
    for (goals.items) |goal| switch (ts.get(goal)) {
        .is_projection => |p| if (p.regions == 0 and p.term.sort == .ty) {
            const target = try types.relate.generalize(&table, try types.fold.eraseFree(ts, p.term.term()), &aliases, .refuse);
            const alias = try types.fold.eraseFree(ts, try ts.make(.{ .alias = .{ .kind = .projection, .def = p.def, .args = p.args } }));
            try aliases.append(a, .{ .alias = alias, .target = target });
        },
        else => {},
    };
    const given = try a.dupe(ty.Term, goals.items);
    defer a.free(given);
    var unknowable = false;
    var passes: u32 = 0;
    // One condition can ask for ever longer types while another tells the impls apart at once. So all get a short
    // search first, and a long one only when that left no answer. One cut short refutes nothing.
    const whole = .{ .limit = solver.limit, .goal_limit = solver.goal_limit };
    var brief = true;
    // `F: Fun` can say what I is, and that can refute `I: Tr`, whichever impl comes first.
    while (true) : (passes += 1) {
        if (passes == 64) return error.OverlapOverflow;
        var left: usize = 0;
        for (goals.items) |goal| switch (status: {
            if (brief) {
                solver.limit = @min(whole.limit, 16);
                solver.goal_limit = @min(whole.goal_limit, 256);
            }
            defer {
                solver.limit = whole.limit;
                solver.goal_limit = whole.goal_limit;
            }
            break :status (try solver.prove(goal)).status;
        }) {
            .yes => {},
            .no => {
                if (try denied(q, &solver, first, goal, given)) return false;
                const missing = switch (ts.get(try table.resolve(goal))) {
                    .is_trait => |x| x,
                    .is_projection => |x| blk: {
                        // An impl that exists fixes its associated types.
                        const tr = q.parent(x.def) orelse return error.IntercrateOverlap;
                        const own = try ts.list(ts.items(x.args)[0..(try q.generics(tr)).count()]);
                        const holds = try ts.make(.{ .is_trait = .{ .regions = x.regions, .trait = tr, .args = own, .polarity = .positive, .constness = .not } });
                        if ((try solver.prove(holds)).status == .yes) return false;
                        break :blk ts.get(holds).is_trait;
                    },
                    else => return error.IntercrateOverlap,
                };
                if (try knowable(q, ts, first, missing.trait, missing.args)) return false;
                // A later bound may still separate the impls.
                unknowable = true;
            },
            // Division of `UInt<?A, ?B>` by a variable asks for ever longer numbers. Another
            // condition can still keep the impls apart.
            .overflow => if (brief) {
                solver.cut = true;
                const resolved = try table.resolve(goal);
                goals.items[left] = resolved;
                left += 1;
            } else {
                overflowed = true;
            },
            .ambiguous => {
                if (try solver.disjoint(goal, first) or try denied(q, &solver, first, goal, given)) return false;
                const resolved = try table.resolve(goal);
                goals.items[left] = resolved;
                left += 1;
            },
        };
        goals.shrinkRetainingCapacity(left);
        if (!try settleSome(q, &solver, first, &aliases, &overflowed)) return false;
        for (goals.items) |goal| {
            if (try table.resolve(goal) != goal) break;
        } else {
            if (!brief or !solver.cut) break;
            brief = false;
            // What it kept can rest on a goal that was cut short.
            cache = .{};
        }
    }
    if (unknowable) return error.IntercrateOverlap;
    if (overflowed and !try contradictory(q, &solver, first, goals.items)) return error.OverlapOverflow;
    // Two impls are apart only when a condition fails. One that stays open can hold.
    return !try contradictory(q, &solver, first, goals.items);
}

/// Whether a negative impl refuses `goal` for every type its variables can be. The feature makes that a
/// promise, so another crate cannot add the impl either. `given` is what the two impls ask of a type that
/// both apply to: `impl<T> !Iterator for [T]` asks for a sized T, and so does an impl for `Box<[T]>`.
fn denied(q: anytype, solver: anytype, d: Def, goal: ty.Term, given: []const ty.Term) anyerror!bool {
    const table = solver.table;
    const asked = try table.resolve(goal);
    const g = solver.ts.get(asked);
    if (g != .is_trait or g.is_trait.regions != 0 or g.is_trait.polarity != .positive) return false;
    if (!try q.enables(d, "with_negative_coherence")) return false;
    var it = q.implsOf(d.owner(), g.is_trait.trait, query.SelfKey.of(solver.ts, solver.ts.items(g.is_trait.args)[0].term()));
    each: while (it.next()) |id| {
        const header = (try q.impl(id)).trait orelse return error.InherentInTraitIndex;
        if (header.polarity != .negative) continue;
        const probe = table.snapshot();
        defer table.rollback(probe);
        const owed = table.owed.items.len;
        const vars = try specialize.fresh(q, id, table);
        var aliases: std.ArrayList(types.relate.Deferred) = .empty;
        defer aliases.deinit(table.a);
        // Its lifetimes stay: `&'static T` says nothing about `&T`.
        const head = try types.relate.generalize(table, try types.fold.subst(solver.ts, header.args, vars), &aliases, .refuse);
        if (aliases.items.len != 0 or !try types.relate.eq(table, head, g.is_trait.args)) continue;
        bounds: for (try q.predicates(id)) |bound| {
            const one = try table.resolve(try types.fold.subst(solver.ts, bound, vars));
            // The headers matched, so a constant argument has its parameter's type.
            if (solver.ts.tag(one) == .const_has_type) continue;
            for (given) |x| if (try table.resolve(x) == one) continue :bounds;
            if ((try solver.prove(one)).status != .yes) continue :each;
        }
        // A proof that chose a type or needs a lifetime does not cover all of them.
        if (try table.resolve(goal) == asked and table.owed.items.len == owed) return true;
    }
    return false;
}

/// Whether some two of the goals cannot hold together. Only the traits that the language answers
/// from the kind of a type exclude one another.
fn contradictory(q: anytype, solver: anytype, d: Def, goals: []const ty.Term) anyerror!bool {
    for (goals, 0..) |x, i| for (goals[i + 1 ..]) |y| {
        if (try exclusive(solver, x, y) or try exclusive(solver, y, x)) return true;
    };
    for (goals, 0..) |fact, i| {
        const lang = sealed(solver, fact) orelse continue;
        if (lang != .int_from and lang != .int_try_from) continue;
        for (goals, 0..) |goal, j| if (i != j and !try reachable(q, solver, d, fact, goal, 0)) return true;
    }
    return false;
}

fn sealed(solver: anytype, goal: ty.Term) ?query.LangItem {
    const g = solver.ts.get(goal);
    if (g != .is_trait or g.is_trait.polarity != .positive) return null;
    const lang = solver.q.langOf(g.is_trait.trait) orelse return null;
    return switch (lang) {
        .fn_ptr_trait, .arbitrary_int, .arbitrary_signed, .int_from, .int_try_from => lang,
        else => null,
    };
}

fn exclusive(solver: anytype, x: ty.Term, y: ty.Term) !bool {
    const ts = solver.ts;
    const a = sealed(solver, x) orelse return false;
    const b = sealed(solver, y) orelse return false;
    const left = try solver.table.resolve(ts.field(x, .is_trait, .args));
    const right = try solver.table.resolve(ts.field(y, .is_trait, .args));
    if (a == .int_from) return b == .int_try_from and left == right;
    // A pointer to a function is no integer.
    if (a != .fn_ptr_trait or b == .fn_ptr_trait) return false;
    for (ts.items(right)) |arg| if (arg == ts.items(left)[0]) return true;
    return false;
}

/// Whether an impl can prove `goal` while `fact` makes integers of its types. No other crate may add
/// an impl for those to a trait of this crate, so the impls that exist are all.
fn reachable(q: anytype, solver: anytype, d: Def, fact: ty.Term, input: ty.Term, depth: u32) anyerror!bool {
    const ts = solver.ts;
    const table = solver.table;
    const goal = ts.get(try table.resolve(input));
    if (depth == 4 or goal != .is_trait or goal.is_trait.regions != 0 or goal.is_trait.polarity != .positive) return true;
    const p = goal.is_trait;
    if (p.trait.crate != d.crate or q.kind(p.trait) != .trait or q.langOf(p.trait) != null or (try q.trait(p.trait)).flags.auto) return true;
    const integers = ts.items(try table.resolve(ts.field(fact, .is_trait, .args)));
    for (ts.items(p.args)) |arg| if (std.mem.indexOfScalar(ty.Arg, integers, arg) == null) return true;
    var it = q.implsOf(d.owner(), p.trait, query.SelfKey.of(ts, ts.items(p.args)[0].term()));
    each: while (it.next()) |id| {
        const header = (try q.impl(id)).trait orelse return error.InherentInTraitIndex;
        if (header.polarity != .positive) continue;
        const probe = table.snapshot();
        defer table.rollback(probe);
        const vars = try specialize.fresh(q, id, table);
        var aliases: std.ArrayList(types.relate.Deferred) = .empty;
        defer aliases.deinit(table.a);
        const head = try types.relate.generalize(table, try types.fold.substEraseFree(ts, header.args, vars), &aliases, .refuse);
        if (!try types.relate.eq(table, head, p.args)) continue;
        if ((try solver.prove(fact)).status == .no) continue;
        for (try q.predicates(id)) |bound| {
            var next = ts.get(try types.fold.subst(ts, bound, vars));
            if (next != .is_trait) continue;
            if (next.is_trait.constness == .maybe) next.is_trait.constness = .not;
            const term = try ts.make(next);
            if (try exclusive(solver, fact, term) or try exclusive(solver, term, fact)) continue :each;
            if ((try solver.prove(term)).status == .ambiguous and !try reachable(q, solver, d, fact, term, depth + 1)) continue :each;
        }
        return true;
    }
    return false;
}

pub const Member = struct {
    name: ids.Symbol,
    is_type: bool,

    pub fn key(q: anytype, d: Def) Member {
        return .{ .name = q.name(d), .is_type = q.kind(d) == .assoc_type };
    }
};
pub const Members = IdMap(Member, Def);

/// Of a pair, the later one of a crate answers, or the one in the later crate, which sees both and knows of its own
/// types what no crate below it can.
pub fn coherence(q: anytype, d: Def) Error!void {
    if (q.kind(d) != .impl) return;
    const i = try q.impl(d);
    const key = query.SelfKey.of(q.types, i.self);
    if (witness.named(q, d)) {
        for (witness.group(q, d)) |other| {
            if (other == d or !q.db.crates[d.crate].follows(d, other)) continue;
            const j = try q.impl(other);
            if (!std.meta.eql(key, query.SelfKey.of(q.types, j.self))) return q.fail(d, "impls of one witness are for different types");
            if (i.trait.?.def != j.trait.?.def) continue;
            if (overlaps(q, d, other) catch |err| return propagate(q, d, err)) return q.fail(d, "duplicate named impl");
        }
        return;
    }
    if (i.trait) |tr| {
        const flags = (try q.trait(tr.def)).flags;
        var candidates = q.implsOf(d.owner(), tr.def, key);
        while (candidates.next()) |other| {
            if (d == other or d.crate < other.crate) continue;
            const j = try q.impl(other);
            // Most pairs end here, without a word about their order.
            if (types.match.apart(q.types, tr.args, j.trait.?.args)) continue;
            if (!q.implFollows(tr.def, d, other)) continue;
            const opposite = j.trait.?.polarity != tr.polarity;
            if (!opposite and flags.marker) continue;
            var undecided = false;
            if (!opposite and (i.has_defaults or j.has_defaults)) {
                if (j.has_defaults) switch (specializes(q, d, other) catch |err| return propagate(q, d, err)) {
                    .yes => {
                        try overrides(q, i, other, j);
                        continue;
                    },
                    .no => {},
                    .unknown => undecided = true,
                };
                if (i.has_defaults) switch (specializes(q, other, d) catch |err| return propagate(q, d, err)) {
                    .yes => {
                        try overrides(q, j, d, i);
                        continue;
                    },
                    .no => {},
                    .unknown => undecided = true,
                };
            }
            if (!(overlaps(q, d, other) catch |err| return propagate(q, d, err))) continue;
            if (opposite) return q.fail(d, "E0751");
            if (undecided) return q.gap(d, "impl specialization");
            return q.fail(d, "E0119");
        }
    } else {
        var names: Members = .empty;
        const a = q.types.allocator();
        defer names.deinit(a);
        for (i.items) |item| try names.put(a, Member.key(q, item), item);
        for (q.inherentImpls(key)) |other| {
            // Both are in the bucket, which has its order.
            if (d == other or if (d.crate == other.crate) !q.db.crates[d.crate].follows(d, other) else d.crate < other.crate) continue;
            const j = try q.impl(other);
            if (types.match.apart(q.types, i.self, j.self)) continue;
            for (j.items) |item| {
                const duplicate = names.get(Member.key(q, item)) orelse continue;
                if (overlaps(q, d, other) catch |err| return propagate(q, d, err)) return q.fail(duplicate, "E0592");
                break;
            }
        }
    }
}

fn specializes(q: anytype, child: Def, parent: Def) !specialize.Answer {
    var pair: specialize.Pair = .{ .child = child, .parent = parent };
    return specialize.order(q.query_scratch orelse q.types.allocator(), q.types.global, q, &pair);
}

fn overrides(q: anytype, child: *const query.Impl, parent: Def, general: *const query.Impl) Error!void {
    if (q.node(parent).item_impl.flags.is_default) return;
    const a = q.types.allocator();
    var final: Members = .empty;
    defer final.deinit(a);
    for (general.items) |item| {
        switch (q.node(item)) {
            inline .item_fn, .item_type, .item_const => |node| if (node.flags.is_default) continue,
            else => return q.gap(item, "specialization member kind"),
        }
        try final.put(a, Member.key(q, item), item);
    }
    for (child.items) |item| {
        if (final.contains(Member.key(q, item))) return q.fail(item, "E0520");
    }
}

pub fn inheritedMembers(q: anytype, d: Def, i: *const query.Impl, out: *Members) Error!void {
    const tr = i.trait.?;
    var candidates = q.implsOf(d.owner(), tr.def, query.SelfKey.of(q.types, i.self));
    while (candidates.next()) |parent| {
        if (parent == d) continue;
        const general = try q.impl(parent);
        if (!general.has_defaults) continue;
        if ((specializes(q, d, parent) catch |err| return propagate(q, d, err)) != .yes) continue;
        for (general.items) |item| try out.put(q.types.allocator(), Member.key(q, item), item);
    }
}
