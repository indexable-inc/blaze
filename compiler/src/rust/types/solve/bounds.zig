//! Evidence provided by the caller, associated items and existential types.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ty = @import("../ty.zig");
const fold = @import("../fold.zig");
const relate = @import("../relate.zig");
const root = @import("root.zig");
const reads = @import("../reads.zig");
const Term = ty.Term;
const Result = root.Result;
const Set = std.array_hash_map.Auto(Term, void);

/// What `t` has to satisfy to be the object that lists `p`. The object's `for<..>` becomes the goal's own.
pub fn existential(s: anytype, t: Term, p: Term, regions: u32) anyerror!Term {
    const first = [_]ty.Arg{.of(.ty, try fold.shift(s.ts, t, 1))};
    return switch (s.ts.get(p)) {
        .exists_trait => |x| s.ts.make(.{ .is_trait = .{
            .regions = regions,
            .trait = x.trait,
            .args = try root.concat(s.ts, &first, s.ts.items(x.args)),
            .constness = .not,
            .polarity = .positive,
        } }),
        .exists_auto => |x| s.ts.traitGoal(x.trait, try s.ts.list(&first)),
        .exists_projection => |x| s.ts.make(.{ .is_projection = .{
            .regions = regions,
            .def = x.def,
            .args = try root.concat(s.ts, &first, s.ts.items(x.args)),
            .term = x.term,
        } }),
        else => error.InvalidExistential,
    };
}

/// An object type without its auto traits, which add nothing to its table, or `no_args` when it has no others.
pub fn table(a: A, ts: ty.Types, v: @FieldType(ty.Kind, "dynamic")) !Term {
    var list: std.ArrayList(ty.Arg) = .empty;
    defer list.deinit(a);
    for (ts.items(v.preds)) |p| if (ts.tag(p.term()) != .exists_auto) try list.append(a, p);
    if (list.items.len == 0) return .no_args;
    return ts.make(.{ .dynamic = .{ .regions = v.regions, .preds = try ts.list(list.items), .region = v.region } });
}

fn addObject(s: anytype, set: *Set, t: Term) anyerror!void {
    const d = s.ts.get(t).dynamic;
    for (s.ts.items(d.preds)) |p| try set.put(s.table.a, try existential(s, t, p.term(), d.regions), {});
}

const outlives = @import("../outlives.zig");
const query = @import("../query.zig");
const Def = @import("../../ids.zig").Def;
const A = std.mem.Allocator;
/// A list of bounds with all that their supertraits imply ends, unless a trait is its own supertrait.
/// The list says nothing until it is this long, and then `endless` has to. Each bound of a list without end
/// can name a longer type than the one before, so the cost is the square of this.
pub const long = 64;

pub fn endless(a: A, ts: ty.Types, q: anytype, preds: anytype) !bool {
    var seen: IdMap(Def, bool) = .empty;
    defer seen.deinit(a);
    for (preds) |x| {
        const p = if (@TypeOf(x) == ty.Arg) x.term() else x;
        if (ts.tag(p) == .is_trait and try cyclic(a, ts, q, ts.field(p, .is_trait, .trait), &seen)) return true;
    }
    return false;
}

/// Whether `tr` or a supertrait of it is above itself. `seen` holds whether a trait is still open.
pub fn cyclic(a: A, ts: ty.Types, q: anytype, tr: Def, seen: *IdMap(Def, bool)) !bool {
    const known = try seen.getOrPut(a, tr);
    if (known.found_existing) return known.value_ptr.*;
    known.value_ptr.* = true;
    for (try q.superPredicates(tr)) |sup| {
        if (ts.tag(sup) == .is_trait and try cyclic(a, ts, q, ts.field(sup, .is_trait, .trait), seen)) return true;
    }
    seen.getPtr(tr).?.* = false;
    return false;
}

pub const Cache = struct {
    entries: IdMap(Term, Index) = .empty,
    builds: if (@import("builtin").is_test) usize else void = if (@import("builtin").is_test) 0 else {},

    pub fn deinit(c: *Cache, a: A) void {
        var it = c.entries.valueIterator();
        while (it.next()) |idx| idx.deinit(a);
        c.entries.deinit(a);
    }
};

fn key(k: ty.Kind) ?Def {
    return switch (k) {
        .is_trait => |p| p.trait,
        .is_projection => |p| p.def,
        else => null,
    };
}

// Environment lists, aliases and objects have distinct interned ids.
const Index = struct {
    const Row = struct {
        pred: Term,
        next: ?u32,
        form: Form = .written,
    };
    /// `written`: comparing it takes the values of its aliases. `values`: it has them. `named`: another row
    /// has them, and this one answers only for the goal that is spelled as it is.
    const Form = enum { written, values, named };
    heads: IdMap(Def, u32) = .empty,
    rows: std.ArrayList(Row) = .empty,
    /// What it was made from: who finds it in the cache has read that.
    from: reads.Ref = .none,

    fn deinit(idx: *Index, a: A) void {
        idx.heads.deinit(a);
        idx.rows.deinit(a);
    }

    fn build(idx: *Index, s: anytype, source: Term) anyerror!bool {
        const a = s.table.a;
        var set: Set = .empty;
        defer set.deinit(a);
        switch (s.ts.get(source)) {
            .list => for (s.ts.items(source)) |p| try set.put(a, p.term(), {}),
            .alias => |alias| for (try s.q.itemBounds(alias.def)) |p|
                try set.put(a, try fold.subst(s.ts, p, alias.args), {}),
            .dynamic => try addObject(s, &set, source),
            else => return error.InvalidBoundSource,
        }
        var i: usize = 0;
        const stable = !source.isLocal();
        const env: ?Term = if (source == s.env and stable) try settledBounds(s) else null;
        while (i < set.count()) : (i += 1) {
            if (i == long and try endless(a, s.ts, s.q, set.keys())) return error.BoundOverflow;
            const p = try s.asCompared(set.keys()[i]);
            const k = s.ts.get(p);
            const def = key(k) orelse continue;
            const head = try idx.heads.getOrPut(a, def);
            var form: Index.Form = .written;
            if (env) |values| {
                if (values == s.env) {
                    // One of the rounds that find the values: a bound is what the round before made of it.
                    if (binderless(k)) form = .values;
                } else if (try normal(s, values, p)) |own| {
                    form = if (own == p) .values else .named;
                    if (own != p) try set.put(a, own, {});
                }
            }
            try idx.rows.append(a, .{
                .pred = p,
                .next = if (head.found_existing) head.value_ptr.* else null,
                .form = form,
            });
            head.value_ptr.* = @intCast(idx.rows.items.len - 1);
            if (k != .is_trait or k.is_trait.polarity != .positive) continue;
            const supers = try s.q.superPredicates(def);
            if (supers.len == 0) continue;
            for (supers) |sup| {
                if (key(s.ts.get(sup)) == null) continue;
                try set.put(a, try implied(s.ts, k.is_trait, sup), {});
            }
        }
        return stable;
    }
};

/// The bounds in scope with the values of their aliases, as a list that ends in `()`: no bound is that, so what is
/// proved from this list has a cache of its own. Found in rounds, each of which compares the bounds that the round
/// before gave as they are. To take the values where a proof compares them with each `u8: Tr` that it asks for would
/// find `<T as X>::Y` in the middle of that proof, and could need what is being proved.
pub fn settledBounds(s: anytype) anyerror!Term {
    const env = s.ts.items(s.env);
    if (env.len == 0 or env[env.len - 1].term() == Term.unit) return s.env;
    const list = try s.table.a.alloc(ty.Arg, env.len + 1);
    defer s.table.a.free(list);
    @memcpy(list[0..env.len], env);
    list[env.len] = .of(.ty, .unit);
    var found = try s.ts.list(list);
    // A bound's value can give another one its value. Each round that changes something settles at least one.
    for (0..env.len) |_| {
        for (list[0..env.len]) |*p| {
            if (key(s.ts.get(p.term())) != null) {
                if (try normal(s, found, p.term())) |own| p.* = .of(p.sort, own);
            }
        }
        const next = try s.ts.list(list);
        if (next == found) break;
        found = next;
    }
    return found;
}

fn binderless(k: ty.Kind) bool {
    return switch (k) {
        inline .is_trait, .is_projection => |x| x.regions == 0,
        else => false,
    };
}

/// The bound `p` with the values that its aliases have in `env`. Null where that is not known.
fn normal(s: anytype, env: Term, p: Term) anyerror!?Term {
    var k = s.ts.get(p);
    // A value could name a lifetime of the bound's own binder.
    if (!binderless(k)) return null;
    if (!s.ts.flags(p).has_alias) return p;
    const snap = s.table.snapshot();
    defer s.table.rollback(snap);
    var solver = @TypeOf(s.*).init(s.q, s.table, s.cache, env);
    switch (k) {
        inline .is_trait, .is_projection => |*x| {
            if (!try valued(&solver, &x.args)) return null;
            if (comptime @hasField(@TypeOf(x.*), "term")) {
                var term = x.term.term();
                if (!try valued(&solver, &term)) return null;
                x.term = .of(x.term.sort, term);
            }
        },
        else => return error.InvalidBoundGoal,
    }
    const own = try s.asCompared(try s.ts.make(k));
    return if (own.isLocal()) null else own;
}

fn valued(solver: anytype, t: *Term) anyerror!bool {
    const r = solver.normalize(t) catch |err| switch (err) {
        error.UnevaluatedConstant => return false,
        else => return err,
    };
    // Without variables, what has no answer has no value either.
    return r.status == .yes or r.status == .ambiguous;
}

pub const max_binder_regions = 256;

// Keep both binders closed until a matching goal is probed. Parent
// regions follow the supertrait's own regions in the combined binder.
pub fn implied(ts: ty.Types, parent: @FieldType(ty.Kind, "is_trait"), sup: Term) !Term {
    var k = ts.get(sup);
    // A `[const]` supertrait is as const as the bound that implies it.
    if (k == .is_trait and k.is_trait.constness == .maybe) k.is_trait.constness = parent.constness;
    if (parent.regions == 0) return fold.subst(ts, try ts.make(k), parent.args);
    switch (k) {
        inline .is_trait, .is_projection => |*p| {
            var buf: [max_binder_regions]ty.Arg = undefined;
            if (parent.regions > buf.len or p.regions > buf.len - parent.regions) return error.BinderOverflow;
            var args = parent.args;
            if (p.regions != 0) {
                for (buf[0..parent.regions], 0..) |*arg, i| {
                    arg.* = .of(
                        .region,
                        try ts.make(.{ .re_bound = .{ .depth = 0, .index = p.regions + @as(u32, @intCast(i)) } }),
                    );
                }
                args = try fold.open(ts, args, try ts.list(buf[0..parent.regions]));
            }
            p.regions += parent.regions;
            p.args = try fold.subst(ts, p.args, args);
            if (comptime @hasField(@TypeOf(p.*), "term")) {
                p.term = .of(p.term.sort, try fold.subst(ts, p.term.term(), args));
            }
        },
        else => return error.InvalidBoundGoal,
    }
    return ts.make(k);
}

const Search = struct {
    choice: ?Term = null,
    form: Index.Form = .written,
    answer: ?Term = null,
    /// The alias or object that declares the bounds.
    own: ?Term = null,
    /// A projection whose declared value still waits for a variable, and how many there are.
    open: ?Term = null,
    opens: usize = 0,
    /// Only asks whether a bound is written about exactly the goal's arguments, and compares nothing.
    spelled: bool = false,

    /// Every declaration that can answer `g`, about `t`: the bounds in scope, then t's own.
    fn gather(m: *Search, s: anytype, g: Term, t: Term, env: Term) anyerror!?Result {
        if (env != Term.no_args) if (try m.visit(s, env, g)) |r| return r;
        if (s.ts.tag(t) != .alias and s.ts.tag(t) != .dynamic) return null;
        // A bound in scope comes before those that the alias declares, also where the goal has variables:
        // `where <X as Try>::Residual: Residual<B>` over `type Residual: Residual<Self::Output>`.
        if (m.choice != null and (s.ts.tag(t) == .alias or !g.isLocal())) return null;
        if (s.ts.tag(t) == .alias and try defined(s, t)) return null;
        // `type A: Id<This: Copy>` declares the bound of `<A as Id>::This` on A.
        var of = t;
        while (true) {
            m.own = of;
            if (try m.visit(s, of, g)) |r| return r;
            if (m.choice != null or s.ts.tag(of) != .alias or s.ts.field(of, .alias, .kind) != .projection) break;
            of = s.table.shallow(s.ts.items(s.ts.field(of, .alias, .args))[0].term());
            if (s.ts.tag(of) != .alias) break;
        }
        return null;
    }

    fn visit(m: *Search, s: anytype, source: Term, g: Term) anyerror!?Result {
        const cache = &s.table.bounds;
        // A copy: a probe may ask for other bounds, and a new entry moves the table.
        const record = reads.from(s.q);
        if (cache.entries.get(source)) |idx| {
            if (record) |r| r.touch(idx.from);
            return m.probe(s, &idx, g);
        }
        var idx: Index = .{};
        var keep = false;
        defer if (!keep) idx.deinit(s.table.a);
        if (record) |r| r.open();
        const built = idx.build(s, source);
        if (record) |r| {
            idx.from = r.close();
            r.touch(idx.from);
        }
        const stable = built catch |err| switch (err) {
            error.BoundOverflow => return root.overflow(g),
            else => return err,
        };
        if (stable) {
            try cache.entries.put(s.table.a, source, idx);
            keep = true;
            if (@import("builtin").is_test) cache.builds += 1;
        }
        return m.probe(s, &idx, g);
    }

    /// `type A: Id<This: Copy>` says that `<A as Id>::This` is Copy. A bound in scope that makes it `A` does not
    /// turn that into a fact about `A`. For another `<A as Tr>::X` it does: with `Tr: Id<This = Self::X>`, X is Copy.
    /// rustc asks the same ones (item_self_bounds of the subject, item_non_self_bounds of what it is made from).
    fn declares(m: *Search, s: anytype, g: Term, pred: Term, candidate: Term) anyerror!bool {
        const of = m.own orelse return true;
        const t = s.table.shallow(try subject(s, g));
        if (of != t) return try subject(s, pred) != of;
        const snap = s.table.snapshot();
        defer s.table.rollback(snap);
        return relate.eq(s.table, t, try subject(s, candidate));
    }

    fn probe(m: *Search, s: anytype, idx: *const Index, g: Term) anyerror!?Result {
        var cursor = idx.heads.get(key(s.ts.get(g)) orelse return error.InvalidBoundGoal);
        const self = settled(s, s.table.shallow(try subject(s, g)));
        while (cursor) |i| {
            const row = idx.rows.items[i];
            cursor = row.next;
            if (m.spelled) {
                const said = s.ts.get(row.pred).is_projection;
                if (said.regions != 0 or said.args != s.ts.field(g, .is_projection, .args)) continue;
                m.choice = row.pred;
                return null;
            }
            if (row.form == .named and row.pred != g) continue;
            // Most bounds of a trait are about another type.
            if (self) |x| {
                const of = try subject(s, row.pred);
                if (settled(s, of)) |y| if (x != y) continue;
                // An alias that has no value is none of the types.
                if (row.form == .values and s.ts.tag(of) == .alias and s.ts.tag(x) != .alias) continue;
            }
            var candidate = try root.instantiate(s, row.pred, false);
            var snap = s.table.snapshot();
            defer s.table.rollback(snap);
            const regional = s.regional;
            const related = try m.declares(s, g, row.pred, candidate);
            var match: Match = if (related) try matches(s, g, candidate, row.form) else .no;
            if (match == .no and related) {
                if (try underBinder(s, g, row.pred, candidate)) |known| {
                    // The choice outlives the trial, and so do its variables.
                    s.table.rollback(snap);
                    candidate = try root.instantiate(s, known, false);
                    snap = s.table.snapshot();
                    match = try matches(s, g, candidate, row.form);
                }
            }
            switch (match) {
                .yes => {},
                .no => {
                    // It fails whatever the lifetimes are.
                    s.regional = regional;
                    continue;
                },
                .open => {
                    m.open = candidate;
                    m.opens += 1;
                    continue;
                },
            }
            // An object states `Output` itself and through its supertrait, each with lifetimes of its own.
            const resolved = if (s.table.erased)
                try fold.erase(s.ts, try s.table.resolve(g))
            else
                try s.table.resolve(g);
            if (m.answer != null and m.answer.? != resolved) return root.ambiguous;
            m.answer = resolved;
            m.choice = candidate;
            m.form = row.form;
            if (!g.isLocal()) break;
        }
        return null;
    }
};

/// Whether a bound in scope gives the associated type that `g` asks for a value, as `u8: Tr<X = i32>` does.
/// It hides the impl's value, also where the two differ.
pub fn stated(s: anytype, g: Term) anyerror!bool {
    if (s.ts.tag(g) != .is_projection or s.env == Term.no_args) return false;
    var m: Search = .{ .spelled = true };
    return try m.visit(s, s.env, g) != null or m.choice != null;
}

pub fn search(s: anytype, g: Term, t: Term) anyerror!?Result {
    const found = try lookup(s, g, t, s.env) orelse return null;
    const k = s.ts.get(g);
    if (found.status != .yes or k != .is_trait or k.is_trait.polarity != .positive or s.ts.tag(t) != .dynamic) {
        return found;
    }
    // A bound in scope answers for what it says.
    if (s.env != Term.no_args) {
        const snap = s.table.snapshot();
        defer s.table.rollback(snap);
        var m: Search = .{};
        if (try m.visit(s, s.env, g) != null or m.choice != null) return found;
    }
    return try listed(s, g, k.is_trait.trait, t);
}

/// Whether what an object lists for the items of `tr` and its supertraits meets the bounds declared there:
/// `dyn X<Y = str>` is no `X` where that has `type Y: Clone`.
fn listed(s: anytype, g: Term, tr: Def, t: Term) anyerror!Result {
    const object_ = s.ts.get(t).dynamic;
    for (s.ts.items(object_.preds)) |p| {
        if (s.ts.tag(p.term()) != .exists_projection) continue;
        const def = s.ts.field(p.term(), .exists_projection, .def);
        if (!try above(s, tr, s.q.parent(def) orelse return error.MissingProjectionParent)) continue;
        const own = s.ts.get(try root.instantiate(
            s,
            try existential(s, t, p.term(), object_.regions),
            true,
        )).is_projection;
        for (try s.q.itemBounds(def)) |bound| {
            var k = s.ts.get(try root.instantiate(s, try fold.subst(s.ts, bound, own.args), true));
            switch (k) {
                inline .is_trait, .is_projection => |*b| {
                    // Under its own name the item meets its bounds by declaration.
                    const before = b.args;
                    if ((try s.normalize(&b.args)).status != .yes or b.args == before) continue;
                    if (comptime @hasField(@TypeOf(b.*), "term")) {
                        var term = b.term.term();
                        if ((try s.normalize(&term)).status != .yes) continue;
                        b.term = .of(b.term.sort, term);
                    }
                },
                .outlives_ty => |b| {
                    var held = b.ty;
                    if ((try s.normalize(&held)).status != .yes) continue;
                    if (try outlives.judge(s.ts, s.q, s.env, {}, held, b.region) == .proved) continue;
                    if (!s.table.erased) return error.RegionObligation;
                    try s.ignored(g);
                    continue;
                },
                else => continue,
            }
            const r = try s.prove(try s.ts.make(k));
            // A type still to be inferred must not keep the trait from choosing it.
            if (r.status != .yes and r.status != .ambiguous) return r;
        }
    }
    return try agrees(s, tr, s.ts.field(g, .is_trait, .args), t, 0) orelse root.yes;
}

/// `trait T: X<Y = <Self as X>::Z>` has no object `dyn T<Y = u8, Z = u16>`, though each is listed. Null: no fault.
fn agrees(s: anytype, tr: Def, args: Term, t: Term, depth: u32) anyerror!?Result {
    if (depth == 128) return error.BoundOverflow;
    const object_ = s.ts.get(t).dynamic;
    for (s.ts.items(object_.preds)) |p| {
        if (s.ts.tag(p.term()) == .exists_projection) break;
    } else return null;
    for (try s.q.superPredicates(tr)) |pred| switch (s.ts.get(pred)) {
        .is_trait => |x| if (x.regions == 0 and x.polarity == .positive and x.trait != tr) {
            if (try agrees(s, x.trait, try fold.subst(s.ts, x.args, args), t, depth + 1)) |r| return r;
        },
        .is_projection => |x| if (x.regions == 0) for (s.ts.items(object_.preds)) |p| {
            if (s.ts.tag(p.term()) != .exists_projection or s.ts.field(p.term(), .exists_projection, .def) != x.def) {
                continue;
            }
            const own = s.ts.get(try root.instantiate(
                s,
                try existential(s, t, p.term(), object_.regions),
                true,
            )).is_projection;
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            if (!try relate.eq(s.table, own.args, try s.asCompared(try fold.subst(s.ts, x.args, args)))) continue;
            var term = try s.asCompared(try fold.subst(s.ts, x.term.term(), args));
            if ((try s.normalize(&term)).status == .yes and !try relate.eq(s.table, own.term.term(), term)) {
                return root.no(try fold.subst(s.ts, pred, args));
            }
        },
        else => {},
    };
    return null;
}

fn above(s: anytype, tr: Def, super: Def) anyerror!bool {
    if (tr == super) return true;
    for (try s.q.superPredicates(tr)) |pred| {
        const p = s.ts.get(pred);
        if (p == .is_trait and
            p.is_trait.polarity == .positive and
            p.is_trait.trait != tr and
            try above(s, p.is_trait.trait, super))
        {
            return true;
        }
    }
    return false;
}

fn lookup(s: anytype, g: Term, t: Term, env: Term) anyerror!?Result {
    const extra = s.ts.tag(t) == .alias or s.ts.tag(t) == .dynamic;
    if (env == Term.no_args and !extra) return null;
    const start = s.table.snapshot();
    var commit = false;
    defer if (commit) s.table.commit(start) else s.table.rollback(start);
    var m: Search = .{};
    if (try m.gather(s, g, t, env)) |r| return r;
    if (m.opens != 0 and (m.choice == null or g.isLocal())) return root.ambiguous;
    const selected = m.choice orelse return null;
    // `A: Alloc<N, Buf = B> + Alloc<M>`: the one bound that says a value is not the only one that `Alloc<?X>` can be.
    const k = s.ts.get(g);
    if (k == .is_projection and k.is_projection.args.isLocal()) {
        const tr = s.q.parent(k.is_projection.def) orelse return error.MissingProjectionParent;
        const probe = s.table.snapshot();
        defer s.table.rollback(probe);
        const holds = try lookup(s, try s.traitGoal(tr, try query.front(s.q, s.ts, tr, k.is_projection.args)), t, env);
        if (holds != null and holds.?.status == .ambiguous) return holds;
    }
    if (try matches(s, g, selected, m.form) != .yes) return error.InconsistentBound;
    commit = true;
    return root.yes;
}

/// What the only matching bound says of a goal, and what the goal says there, where the bound
/// names a projection that waits for a variable: `F: Parser<?I, <?I as Stream>::Token>`.
pub fn pending(s: anytype, g: Term, t: Term) anyerror!?root.Expansion {
    var m: Search = .{};
    if (try m.gather(s, g, t, s.env) != null or m.choice != null or m.opens != 1) return null;
    const goal = try told(s, g);
    const bound = try told(s, m.open.?);
    if (!try relate.eq(s.table, goal[0].term(), (try written(s, bound[0].term())).value)) {
        return error.InconsistentBound;
    }
    return .{ .value = try s.ts.list(bound[1..]), .expected = try s.ts.list(goal[1..]) };
}

/// The arguments of a trait or projection goal, then the value.
fn told(s: anytype, p: Term) ![]const ty.Arg {
    return switch (s.ts.get(p)) {
        .is_trait => |x| s.ts.items(x.args),
        .is_projection => |x| s.ts.items(try root.concat(s.ts, s.ts.items(x.args), &.{x.term})),
        else => error.InvalidBoundGoal,
    };
}

pub fn subject(s: anytype, p: Term) error{InvalidBoundGoal}!Term {
    return switch (s.ts.get(p)) {
        inline .is_trait, .is_projection => |x| s.ts.items(x.args)[0].term(),
        else => error.InvalidBoundGoal,
    };
}

/// `t`, where nothing but `t` itself can equal it.
fn settled(s: anytype, t: Term) ?Term {
    const f = s.ts.flags(t);
    return if (f.has_infer or f.has_alias or f.has_unevaluated or f.has_err or f.has_region or f.outer != 0)
        null
    else
        t;
}

/// Whether the two are about one type as they are written.
fn about(s: anytype, g: Term, candidate: Term) anyerror!bool {
    const snap = s.table.snapshot();
    defer s.table.rollback(snap);
    return relate.eq(s.table, try subject(s, g), try subject(s, candidate));
}

/// Whether an impl gives the projection's value. That value answers then, not what the trait declares: over
/// `type C: Add<Self, Output = Self::U>; type U = <Self::C as Add<T>>::Output` the declaration leads back to U.
fn defined(s: anytype, t: Term) anyerror!bool {
    if (s.ts.field(t, .alias, .kind) != .projection) return false;
    const snap = s.table.snapshot();
    defer s.table.rollback(snap);
    const regional = s.regional;
    defer s.regional = regional;
    return try s.table.resolve((try written(s, t)).value) != try s.table.resolve(t);
}

/// A bound can name an alias that another bound defines:
/// `T: IntoIterator<Item = u8>` makes `T::IntoIter::Item` a u8.
fn written(s: anytype, t: Term) anyerror!Written {
    if (!s.ts.flags(t).has_alias) return .{ .value = t };
    var value = t;
    const r = s.normalize(&value) catch |err| switch (err) {
        error.UnevaluatedConstant => return .{ .value = t },
        else => return err,
    };
    // Not another bound for each that has no end: the goal that asked gives up. The last goal that the limit allows
    // needs no value of a bound.
    if (r.status == .overflow and s.depth - s.rewritten < s.limit) return error.InferenceOverflow;
    return if (r.status == .yes)
        .{ .value = value }
    else
        .{ .value = t, .open = r.status == .ambiguous and t.isLocal() };
}

/// `F: for<'a> FnOnce(&'a mut Self::W<'a>)` with the alias's value put in while `'a` is still the binder's own.
/// A variable for `'a` would not come back out of an impl, whose answers forget lifetimes.
fn underBinder(s: anytype, g: Term, pred: Term, candidate: Term) anyerror!?Term {
    var k = s.ts.get(pred);
    switch (k) {
        inline .is_trait, .is_projection => |*p| {
            if (p.regions == 0 or !s.ts.flags(p.args).has_alias or !try sameItem(s, g, candidate)) return null;
            const value = try written(s, p.args);
            if (value.open or value.value == p.args or value.value.isLocal()) return null;
            p.args = value.value;
        },
        else => return null,
    }
    return try s.ts.make(k);
}

/// Whether the two name one trait or item and one subject.
fn sameItem(s: anytype, g: Term, candidate: Term) anyerror!bool {
    const a = s.ts.get(g);
    const b = s.ts.get(candidate);
    if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
    const same = switch (a) {
        .is_trait => |p| p.trait == b.is_trait.trait,
        .is_projection => |p| p.def == b.is_projection.def,
        else => false,
    };
    return same and try about(s, g, candidate);
}

const Written = struct { value: Term, open: bool = false };

const Match = enum { no, open, yes };

fn arguments(s: anytype, goal: Term, candidate: Term, form: Index.Form) anyerror!Match {
    if (goal == candidate) return .yes;
    if (form == .values) {
        if (try relate.eq(s.table, goal, candidate)) return .yes;
        if (!s.ts.flags(goal).has_alias) return .no;
        return if (try relate.eq(s.table, (try written(s, goal)).value, candidate)) .yes else .no;
    }
    if (!s.ts.flags(candidate).has_alias) return if (try relate.eq(s.table, goal, candidate)) .yes else .no;
    const all = s.ts.items(candidate);
    const own = all[0].term();
    if (!s.ts.flags(own).has_alias) {
        const snap = s.table.snapshot();
        defer s.table.rollback(snap);
        if (!try relate.eq(s.table, s.ts.items(goal)[0].term(), own)) return .no;
    }
    if (!goal.isLocal() and try relate.eq(s.table, goal, candidate)) return .yes;
    const rest = try s.ts.list(all[1..]);
    if ((try written(s, rest)).open and try s.table.resolve(goal) != try s.table.resolve(candidate)) {
        if (!try relate.eq(s.table, s.ts.items(goal)[0].term(), (try written(s, own)).value)) return .no;
        if (try fits(s, try s.ts.list(s.ts.items(goal)[1..]), rest)) |fit| return if (fit) .open else .no;
    }
    return if (try relate.eq(s.table, goal, (try written(s, candidate)).value)) .yes else .no;
}

/// Whether `goal` can be `declared` for some value of each projection there. Null when no variable can stand for one.
fn fits(s: anytype, goal: Term, declared: Term) anyerror!?bool {
    const aliases = &s.table.obligations;
    const mark = aliases.items.len;
    defer aliases.shrinkRetainingCapacity(mark);
    const open = relate.generalizeValues(s.table, declared, aliases, .refuse) catch |err|
        return if (err == error.EscapingAliasBinder) null else err;
    return try relate.eq(s.table, goal, open);
}

fn matches(s: anytype, g: Term, candidate: Term, form: Index.Form) anyerror!Match {
    if (g == candidate) return .yes;
    const c = s.ts.get(candidate);
    switch (s.ts.get(g)) {
        .is_trait => |p| {
            if (c != .is_trait or c.is_trait.trait != p.trait or c.is_trait.polarity != p.polarity) return .no;
            if (p.constness != .not and c.is_trait.constness != .const_ and p.constness != c.is_trait.constness) {
                return .no;
            }
            return arguments(s, p.args, c.is_trait.args, form);
        },
        .is_projection => |p| {
            if (c != .is_projection or c.is_projection.def != p.def) return .no;
            const x = c.is_projection;
            if (p.regions != x.regions or p.term.sort != x.term.sort) return .no;
            const args = try arguments(s, p.args, x.args, form);
            if (args != .yes) return args;
            const wanted = try s.table.resolve(p.term.term());
            if (wanted == x.term.term()) return .yes;
            const value: Written = if (form == .values) .{ .value = x.term.term() } else try written(s, x.term.term());
            // No variable may stand for an alias that can still get a value.
            if (value.open) return .open;
            if (try relate.eq(s.table, wanted, value.value)) return .yes;
            // `G::E == F::E` holds where both are bound to one type.
            if (!s.ts.flags(wanted).has_alias) return .no;
            const own = try written(s, wanted);
            if (own.open) return .open;
            return if (try relate.eq(s.table, own.value, value.value)) .yes else .no;
        },
        else => return error.InvalidBoundGoal,
    }
}

pub fn object(s: anytype, t: Term, target: Term) anyerror!Result {
    const dst = s.ts.get(target).dynamic;
    const src = s.ts.get(t);
    if (src == .dynamic) {
        if (dst.region != Term.re_erased and
            src.dynamic.region != Term.re_static and
            dst.region != src.dynamic.region)
        {
            return error.ObjectOutlives;
        }
    } else {
        const sized = s.q.lang(.sized) orelse return error.MissingSized;
        const r = try s.require(sized, t);
        if (r.status != .yes) return r;
        if (dst.region != Term.re_erased) return error.ObjectOutlives;
    }
    for (s.ts.items(dst.preds)) |p| {
        const goal = try existential(s, t, p.term(), dst.regions);
        // Upcasting requires evidence on the object itself. Blanket impls
        // cannot supply a missing vtable segment.
        const result = if (src == .dynamic)
            (try lookup(s, try root.instantiate(s, goal, true), t, .no_args)) orelse return root.no(goal)
        else
            try s.prove(goal);
        if (result.status != .yes) return result;
    }
    return root.yes;
}

/// TypeId forgets free regions. Every link of the proof must be an explicit
/// impl whose applicability is independent of them. Layout bounds are already
/// checked by selection and do not depend on lifetimes.
pub fn reflectable(s: anytype, source: Term, target: Term) anyerror!bool {
    const dst = s.ts.get(target).dynamic;
    if (dst.regions != 0) return false;
    var goals: Set = .empty;
    defer goals.deinit(s.table.a);
    for (s.ts.items(dst.preds)) |pred| {
        const k = s.ts.get(pred.term());
        if (k == .exists_trait) {
            if (!try s.q.objectSafe(k.exists_trait.trait)) return false;
        } else if (k != .exists_auto) return false;
        try goals.put(s.table.a, try existential(s, source, pred.term(), 0), {});
    }
    var i: usize = 0;
    while (i < goals.count()) : (i += 1) {
        if (i >= s.goal_limit) return error.SolverOverflow;
        const goal = s.ts.get(goals.keys()[i]);
        if (goal == .const_has_type) continue;
        if (goal != .is_trait) return false;
        const p = goal.is_trait;
        if (p.regions != 0 or p.polarity != .positive) return false;
        const lang = s.q.langOf(p.trait);
        if (lang == .sized or lang == .meta_sized or lang == .pointee_sized) continue;
        const selected = try s.selectImpl(p.trait, p.args) orelse return false;
        const imp = try s.q.impl(selected.def);
        if (!imp.trait.?.any_lifetimes or s.regional or s.table.owed.items.len != 0) return false;
        for (try s.q.predicates(selected.def)) |bound| {
            const next = try fold.substEraseFree(s.ts, bound, selected.args);
            try goals.put(s.table.a, next, {});
        }
    }
    return true;
}
