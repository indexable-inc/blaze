//! Outlives predicates of items. No body needs these, and an item keeps its
//! regions, so each is decided here from the item's own clauses and from the
//! types that a user of the item must already have proved well-formed.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const outlives = @import("../types/outlives.zig");
const concat = @import("../types/solve/root.zig").concat;
const bounds = @import("../types/solve/bounds.zig");
const Reason = @import("../state.zig").Reason;
const query = @import("../types/query.zig");
const Def = @import("../ids.zig").Def;
const Term = ty.Term;

pub fn inferred(q: anytype, d: Def) query.Error![]const ty.Pred {
    return outlives.inferred(q, d) catch |err| return @import("coherence.zig").propagate(q, d, err);
}

pub fn result(q: anytype, d: Def) query.Error![]const outlives.Bound {
    return outlives.formed(q.types, q, d, true) catch |err| return @import("coherence.zig").propagate(q, d, err);
}

/// Null when everything holds; otherwise rustc's code, or what blaze cannot decide.
pub fn check(q: anytype, d: Def) !?Reason {
    var c: Checker(@TypeOf(q)) = .{ .q = q, .ts = q.types, .owner = d };
    defer c.facts.deinit(q.types.allocator());
    switch (q.kind(d)) {
        .impl => {
            const imp = try q.impl(d);
            const tr = imp.trait orelse return null;
            if (tr.polarity == .negative) return null;
            for ([_][]const ty.Pred{ try q.predicates(tr.def), try q.superPredicates(tr.def) }) |list|
                for (list) |p| if (try c.declared(p, tr.args)) |code| return code;
            for ((try q.trait(tr.def)).items) |decl| {
                if (q.kind(decl) != .assoc_type) continue;
                const item = imp.provides(q, decl) orelse continue;
                const count = (try q.generics(decl)).own.len;
                if (count != (try q.generics(item)).own.len) continue;
                // The type's own parameters stand for the trait's, and its `where` counts only here.
                var own: Checker(@TypeOf(q)) = .{ .q = q, .ts = c.ts, .owner = item };
                defer own.facts.deinit(c.ts.allocator());
                const at = if (count == 0) &c else &own;
                const args = if (count == 0) tr.args else blk: {
                    const identity = c.ts.items(try q.identity(item));
                    break :blk try concat(c.ts, c.ts.items(tr.args), identity[identity.len - count ..]);
                };
                for (try q.itemBounds(decl)) |p| {
                    if (!outlives.is(c.ts, p)) continue;
                    const x = try outlives.instance(c.ts, p, args);
                    if (x.binder) return .{ .state = .gap, .text = "quantified outlives bound" };
                    const itself = c.ts.tag(x.subject) == .alias and c.ts.field(x.subject, .alias, .def) == decl;
                    if (try at.holds(if (itself) try q.typeOf(item) else x.subject, x.bound)) |code| return code;
                }
            }
            return null;
        },
        // Bounds between a type's own parameters are inferred from its fields.
        .struct_, .enum_, .union_ => {
            for ((try q.adt(d)).variants) |variant| for (variant.fields) |f|
                if (try c.field(try q.typeOf(f))) |code| return code;
            return null;
        },
        // A function may assume its own signature, result included: its callers prove that.
        else => return null,
    }
}

/// The first of `preds`, which speak of the parameters of type `d`, that `d` does not grant.
pub fn owes(q: anytype, ts: ty.Types, d: Def, preds: []const ty.Pred) !?Reason {
    var c: Checker(@TypeOf(q)) = .{ .q = q, .ts = ts, .owner = d };
    defer c.facts.deinit(ts.allocator());
    for (preds) |p| {
        const x = try outlives.read(ts, p);
        if (x.binder) return .{ .state = .gap, .text = "quantified outlives bound" };
        if (try c.holds(x.subject, x.bound)) |r| return r;
    }
    return null;
}

fn Checker(comptime Q: type) type {
    return struct {
        const Self = @This();
        q: Q,
        ts: ty.Types,
        owner: Def,
        built: bool = false,
        facts: std.array_hash_map.Auto(Term, void) = .empty,
        /// How many of them `close` is through with.
        closed: usize = 0,

        fn declared(c: *Self, p: Term, args: Term) anyerror!?Reason {
            if (!outlives.is(c.ts, p)) return null;
            const x = try outlives.instance(c.ts, p, args);
            if (x.binder) return .{ .state = .gap, .text = "quantified outlives bound" };
            return c.holds(x.subject, x.bound);
        }

        /// `'static` bounds inside a field are the ones that nothing infers.
        fn field(c: *Self, t: Term) anyerror!?Reason {
            var walk: Needs = .{ .c = c };
            defer walk.seen.deinit(c.ts.allocator());
            _ = try walk.visit(t);
            return walk.code;
        }
        const Needs = struct {
            c: *Self,
            code: ?Reason = null,
            depth: u32 = 0,
            seen: IdMap(Term, void) = .empty,

            pub fn visit(w: *Needs, t: Term) anyerror!Term {
                const c = w.c;
                const flags = c.ts.flags(t);
                if (w.code != null or !(flags.has_param or flags.has_region)) return t;
                if ((try w.seen.getOrPut(c.ts.allocator(), t)).found_existing) return t;
                if (w.depth == 128) return error.FoldOverflow;
                w.depth += 1;
                defer w.depth -= 1;
                switch (c.ts.get(t)) {
                    .ref => |r| if (r.region == Term.re_static) {
                        w.code = try c.holds(r.ty, r.region);
                    },
                    .adt => |x| for ([_][]const ty.Pred{ try c.q.predicates(x.def), try c.q.inferredOutlives(x.def) }) |list| for (list) |p| {
                        if (w.code != null or !outlives.is(c.ts, p)) continue;
                        const need = try outlives.instance(c.ts, p, x.args);
                        if (need.bound != Term.re_static) continue;
                        w.code = if (need.binder) .{ .state = .gap, .text = "quantified outlives bound" } else try c.holds(need.subject, need.bound);
                    },
                    // Regions bound here belong to whoever uses the value.
                    .fn_ptr, .dynamic, .alias => return t,
                    else => {},
                }
                return fold.mapChildren(c.ts, t, w);
            }
        };

        /// Null when every component of `t` outlives `bound`.
        fn holds(c: *Self, t: Term, bound: Term) anyerror!?Reason {
            var walk: Components = .{ .c = c, .bound = bound };
            defer walk.seen.deinit(c.ts.allocator());
            _ = try walk.visit(t);
            return walk.code;
        }
        const Components = struct {
            c: *Self,
            bound: Term,
            code: ?Reason = null,
            /// Inside a binder of its own; those regions constrain nothing.
            bound_here: bool = false,
            depth: u32 = 0,
            seen: IdMap(Term, void) = .empty,

            pub fn visit(w: *Components, t: Term) anyerror!Term {
                const c = w.c;
                if (w.code != null or t == w.bound) return t;
                const k = c.ts.get(t);
                switch (k) {
                    // A constant may name the parameters around it, but its value holds no loan.
                    .prim, .re_static, .ct_unevaluated => return t,
                    .re_bound => if (w.bound_here) return t,
                    else => {},
                }
                if ((try w.seen.getOrPut(c.ts.allocator(), t)).found_existing) return t;
                switch (k) {
                    .param, .re_param, .re_bound => {
                        w.code = try c.atom(t, w.bound);
                        return t;
                    },
                    .alias => {
                        if (try c.atom(t, w.bound) == null) return t;
                        if (k.alias.args == Term.no_args) {
                            w.code = .{ .state = .gap, .text = "outlives bound on a projection" };
                            return t;
                        }
                    },
                    .closure, .coroutine, .coroutine_closure, .infer, .placeholder, .re_infer, .re_placeholder, .re_erased => return error.UnexpectedItemType,
                    else => {},
                }
                if (w.depth == 128) return error.FoldOverflow;
                w.depth += 1;
                defer w.depth -= 1;
                const saved = w.bound_here;
                defer w.bound_here = saved;
                if (k == .fn_ptr or k == .dynamic) w.bound_here = true;
                return fold.mapChildren(c.ts, t, w);
            }
        };

        /// A parameter, projection or region that has to outlive `bound`.
        fn atom(c: *Self, t: Term, bound: Term) anyerror!?Reason {
            const a = c.ts.allocator();
            if (!c.built) try c.build();
            // Follow `t: 'x`, `'x: 'y` until the bound appears.
            var reach: std.array_hash_map.Auto(Term, void) = .empty;
            defer reach.deinit(a);
            try reach.put(a, t, {});
            var i: usize = 0;
            while (i < reach.count()) : (i += 1) {
                const from = reach.keys()[i];
                if (from == bound or from == Term.re_static) return null;
                if (c.ts.tag(from) == .alias) {
                    // What is declared of it holds with all that its traits ask.
                    const alias = c.ts.get(from).alias;
                    for (try c.q.itemBounds(alias.def)) |p| try c.learn(try fold.subst(c.ts, p, alias.args));
                    try c.close();
                }
                for (c.facts.keys()) |fact| switch (c.ts.get(fact)) {
                    .outlives_ty => |p| if (try outlives.component(c.ts, p.ty, from, 0)) try reach.put(a, p.region, {}),
                    .outlives_region => |p| if (p.a == from) try reach.put(a, p.b, {}),
                    else => {},
                };
            }
            var hidden = false;
            for (reach.keys()) |from| {
                const pred = try c.ts.make(if (c.region(from)) .{ .outlives_region = .{ .regions = 0, .a = from, .b = bound } } else .{ .outlives_ty = .{ .regions = 0, .ty = from, .region = bound } });
                var seen: outlives.Evidence(Q, true) = .{ .ts = c.ts, .q = c.q, .pred = pred };
                defer seen.seen.deinit(a);
                try c.evidence(&seen);
                if (seen.found) return null;
                hidden = hidden or seen.hidden;
            }
            if (hidden) return .{ .state = .gap, .text = "outlives evidence behind a projection" };
            if (c.region(t)) return .{ .state = .wrong, .text = "E0478" };
            return .{ .state = .wrong, .text = if (bound == Term.re_static) "E0310" else "E0309" };
        }
        fn region(c: *Self, t: Term) bool {
            return switch (c.ts.tag(t)) {
                .re_param, .re_bound, .re_static => true,
                else => false,
            };
        }

        fn evidence(c: *Self, walk: anytype) anyerror!void {
            var d = c.owner;
            for (0..64) |_| {
                switch (c.q.kind(d)) {
                    .fn_, .assoc_fn => {
                        const tys = c.ts.items(c.ts.field((try c.q.signature(d)).sig, .sig, .tys));
                        for (tys) |t| _ = try walk.visit(t.term());
                    },
                    .impl => {
                        const imp = try c.q.impl(d);
                        _ = try walk.visit(imp.self);
                        if (imp.trait) |tr| _ = try walk.visit(tr.args);
                    },
                    else => {},
                }
                d = c.q.parent(d) orelse return;
            }
            return error.PredicateParentDepth;
        }

        /// A bound for every region says what does not name one of them, and what outlives them all is `'static`.
        fn learn(c: *Self, p: Term) anyerror!void {
            var fact = p;
            switch (c.ts.get(p)) {
                .outlives_ty => |x| if (c.ts.tag(x.region) == .re_bound and c.ts.flags(x.ty).outer == 0) {
                    fact = try c.ts.make(.{ .outlives_ty = .{ .regions = 0, .ty = x.ty, .region = .re_static } });
                },
                else => {},
            }
            if (c.ts.flags(fact).outer == 0) try c.facts.put(c.ts.allocator(), fact, {});
        }

        fn build(c: *Self) anyerror!void {
            c.built = true;
            var d = c.owner;
            for (0..64) |_| {
                switch (c.q.kind(d)) {
                    .impl, .trait, .fn_, .assoc_fn, .assoc_type, .struct_, .enum_, .union_ => {},
                    else => break,
                }
                for (try c.q.predicates(d)) |p| try c.learn(p);
                switch (c.q.kind(d)) {
                    .struct_, .enum_, .union_ => for (try c.q.inferredOutlives(d)) |p| try c.learn(p),
                    else => {},
                }
                if (c.q.kind(d) == .trait) for (try c.q.superPredicates(d)) |p| try c.learn(p);
                d = c.q.parent(d) orelse break;
            } else return error.PredicateParentDepth;
            try c.close();
        }

        /// Adds what the traits among the facts ask of their implementors.
        fn close(c: *Self) anyerror!void {
            while (c.closed < c.facts.count()) : (c.closed += 1) {
                const i = c.closed;
                if (i == bounds.long and try bounds.endless(c.ts.allocator(), c.ts, c.q, c.facts.keys())) return error.BoundOverflow;
                const k = c.ts.get(c.facts.keys()[i]);
                if (k != .is_trait or k.is_trait.polarity != .positive) continue;
                for (try c.q.superPredicates(k.is_trait.trait)) |p| {
                    try c.learn(try fold.subst(c.ts, p, k.is_trait.args));
                }
            }
        }
    };
}
