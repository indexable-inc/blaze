//! Outlives predicates of items. No body needs these, and an item keeps its
//! regions, so each is decided here from the item's own clauses and from the
//! types that a user of the item must already have proved well-formed.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const outlives = @import("../types/outlives.zig");
const solve = @import("../types/solve/root.zig");
const infer = @import("../types/infer.zig");
const concat = solve.concat;
const bounds = @import("../types/solve/bounds.zig");
const Reason = @import("../state.zig").Reason;
const query = @import("../types/query.zig");
const generics = @import("generics.zig");
const Def = @import("../ids.zig").Def;
const Term = ty.Term;
const coherence = @import("coherence.zig");
const ArrayList = std.ArrayList;

const bound_too_long = "E0478";
const type_too_short = "E0477";
const quantified = "quantified outlives bound";

pub fn inferred(q: anytype, d: Def) query.Error![]const ty.Pred {
    return outlives.inferred(q, d) catch |err| return coherence.propagate(q, d, err);
}

pub fn result(q: anytype, d: Def) query.Error![]const outlives.Bound {
    return outlives.formed(q.types, q, d, true) catch |err| return coherence.propagate(q, d, err);
}

pub fn above(q: anytype, d: Def) query.Error![]const ty.Pred {
    return implementor(q, d) catch |err| return coherence.propagate(q, d, err);
}

fn implementor(q: anytype, d: Def) anyerror![]const ty.Pred {
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    var facts: Facts = .empty;
    var closed: usize = 0;
    for (try q.superPredicates(d)) |p| try note(q.types, a, &facts, p);
    try supers(q, q.types, a, &facts, &closed);
    var out: ArrayList(ty.Pred) = .empty;
    for (facts.keys()) |p| if (outlives.is(q.types, p)) try out.append(a, p);
    return q.types.allocator().dupe(ty.Pred, out.items);
}

/// Every type that an item writes has the lifetimes its parts ask for: `&'a T` needs `T: 'a`. A function's callers
/// prove what its signature needs, but not what a projection in it needs and its value does not show.
pub fn check(q: anytype, d: Def) !void {
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    var local: ty.Types.Local = undefined;
    try local.init(a);
    var c: Checker(@TypeOf(q)) = .{
        .q = q,
        .a = a,
        .ts = .{ .global = q.types.global, .local = &local },
        .owner = d,
        .at = d,
    };
    switch (q.kind(d)) {
        .impl => {
            const imp = try q.impl(d);
            if (imp.trait) |tr| if (tr.polarity == .negative) return;
            try c.clauses(try q.predicates(d));
            const tr = imp.trait orelse return finish(c);
            for (try q.predicates(tr.def)) |p| try c.declared(p, tr.args, bound_too_long);
            // An impl of a trait above can hold only because of this one, so nothing else asks for what that trait
            // says.
            for (try q.superOutlives(tr.def)) |p| try c.declared(p, tr.args, bound_too_long);
            for ((try q.trait(tr.def)).items) |decl| {
                if (q.kind(decl) != .assoc_type) continue;
                const item = imp.provides(q, decl) orelse continue;
                const count = (try q.generics(decl)).own.len;
                if (count != (try q.generics(item)).own.len) continue;
                // The type's own parameters stand for the trait's, and its `where` counts only here.
                var own: Checker(@TypeOf(q)) = .{ .q = q, .a = a, .ts = c.ts, .owner = item, .at = item };
                const identity = c.ts.items(try q.identity(item));
                try own.associated(
                    decl,
                    try concat(c.ts, c.ts.items(tr.args), identity[identity.len - count ..]),
                    try q.typeOf(item),
                );
                c.refused = c.refused or own.refused;
            }
        },
        .trait => {
            try c.clauses(try q.predicates(d));
            try c.clauses(try q.superPredicates(d));
            for ((try q.trait(d)).items) |decl| {
                if (q.kind(decl) != .assoc_type) continue;
                var own: Checker(@TypeOf(q)) = .{ .q = q, .a = a, .ts = c.ts, .owner = decl, .at = decl };
                try own.clauses(try q.itemBounds(decl));
                if (q.node(decl).item_type.ty != .none) {
                    try own.associated(decl, try q.identity(decl), try q.typeOf(decl));
                }
                c.refused = c.refused or own.refused;
            }
        },
        // Bounds between a type's own parameters are inferred from its fields.
        .struct_, .enum_, .union_ => {
            try c.clauses(try q.predicates(d));
            for ((try q.adt(d)).variants) |variant| {
                for (variant.fields) |f| {
                    c.at = f;
                    try c.written(try q.typeOf(f));
                }
            }
        },
        .const_, .assoc_const, .static => try c.written(try q.typeOf(d)),
        .fn_, .assoc_fn => {
            try c.clauses(try q.predicates(d));
            try c.signature(d);
        },
        else => return,
    }
    return finish(c);
}

fn finish(c: anytype) error{Reported}!void {
    if (c.refused) return error.Reported;
}

/// The first of `preds`, which speak of the parameters of type `d`, that `d` does not grant.
pub fn owes(q: anytype, ts: ty.Types, d: Def, preds: []const ty.Pred) !?Reason {
    var c: Checker(@TypeOf(q)) = .{ .q = q, .a = ts.allocator(), .ts = ts, .owner = d, .at = d };
    defer c.facts.deinit(ts.allocator());
    for (preds) |p| {
        const x = try outlives.read(ts, p);
        if (x.binder) return .{ .state = .gap, .text = quantified };
        if (try c.holds(x.subject, x.bound, "E0367")) |r| return r;
    }
    return null;
}

fn Checker(comptime Q: type) type {
    return struct {
        const Self = @This();
        q: Q,
        a: std.mem.Allocator,
        ts: ty.Types,
        owner: Def,
        /// The definition that a fault names.
        at: Def,
        refused: bool = false,
        built: bool = false,
        /// A projection under a binder in a header or a signature could stand for a type that says more.
        hidden: bool = false,
        /// The clauses in scope, with their lifetimes.
        env: ?Term = null,
        values: IdMap(Term, Term) = .empty,
        facts: Facts = .empty,
        /// How many of them `close` is through with.
        closed: usize = 0,

        fn say(c: *Self, reason: ?Reason) !void {
            const r = reason orelse return;
            c.refused = true;
            const err = c.q.report(c.at, r.state, r.text);
            if (err != error.Reported) return err;
        }

        /// The language asks this of the values of the projections in `t`, and of the impls that give them.
        fn written(c: *Self, t: Term) anyerror!void {
            var walk: Needs = .{ .c = c };
            const flags = c.ts.flags(t);
            if (!(flags.has_param or flags.has_region)) return;
            var value = t;
            if (flags.has_alias) {
                var table: infer.Table = .init(c.a, c.ts, c.owner.owner());
                var cache: solve.Cache = .{};
                var solver = solve.Solver(Q).init(c.q, &table, &cache, c.env orelse try c.scope());
                if ((try solver.normalize(&value)).status != .yes) return error.GapUnnormalizedAlias;
                value = try table.resolve(value);
                for (table.owed.items) |debt| switch (debt.need) {
                    .predicate => |i| try walk.declared(
                        (try outlives.declared(c.q, debt.def))[i],
                        try table.resolve(debt.args),
                    ),
                    .header => try walk.need(try table.resolve(debt.subject), .re_static, type_too_short),
                    // Only a table that erases lifetimes owes these.
                    .goal, .result => return error.UnexpectedDebt,
                };
            }
            _ = try walk.visit(value);
            try c.say(walk.code);
        }

        /// A clause is assumed, but the types it names are not. As in rustc, a whole argument that names a
        /// lifetime of the clause's binder is passed over: `F: Fn(&u8, Of<T>)` asks nothing of `T`.
        fn clauses(c: *Self, list: []const ty.Pred) anyerror!void {
            for (list) |p| {
                var walk: Needs = .{ .c = c };
                switch (c.ts.get(p)) {
                    .is_trait => |x| {
                        for (try c.q.predicates(x.trait)) |need| try walk.declared(need, x.args);
                        try walk.each(x.args);
                    },
                    .is_projection => |x| {
                        const tr = c.q.parent(x.def) orelse return error.MissingProjectionParent;
                        const args = try query.front(c.q, c.ts, tr, x.args);
                        for (try c.q.predicates(tr)) |need| try walk.declared(need, args);
                        try walk.each(x.args);
                        _ = try walk.visit(x.term.term());
                    },
                    .outlives_ty => |x| _ = try walk.visit(x.ty),
                    else => {},
                }
                try c.say(walk.code);
            }
        }

        /// `value` stands for `decl<args>`, so it needs what the trait promises about it.
        fn associated(c: *Self, decl: Def, args: Term, value: Term) anyerror!void {
            try c.written(value);
            // The trait's `where` is not granted: whoever writes the impl repeats what does not hold without it.
            for (try c.q.predicates(decl)) |p| {
                if (!outlives.is(c.ts, p)) continue;
                const x = try outlives.instance(c.ts, p, args);
                if (x.binder) return c.say(.{ .state = .gap, .text = quantified });
                try c.say(try c.holds(x.subject, x.bound, if (c.region(x.subject)) bound_too_long else type_too_short));
            }
            for (try c.q.itemBounds(decl)) |p| {
                if (!outlives.is(c.ts, p)) continue;
                const x = try outlives.instance(c.ts, p, args);
                if (x.binder) return c.say(.{ .state = .gap, .text = quantified });
                const itself = c.ts.tag(x.subject) == .alias and c.ts.field(x.subject, .alias, .def) == decl;
                try c.say(try c.holds(if (itself) value else x.subject, x.bound, type_too_short));
            }
        }

        fn declared(c: *Self, p: Term, args: Term, code: []const u8) anyerror!void {
            if (!outlives.is(c.ts, p)) return;
            return c.owed(try outlives.instance(c.ts, p, args), code);
        }

        fn owed(c: *Self, x: outlives.Said, code: []const u8) anyerror!void {
            if (x.binder) return c.say(.{ .state = .gap, .text = quantified });
            try c.say(try c.holds(x.subject, x.bound, code));
        }

        /// Asks for each bound that a type needs to be well formed, or learns it from a type that is.
        const Needs = struct {
            c: *Self,
            learn: bool = false,
            code: ?Reason = null,
            depth: u32 = 0,
            seen: IdMap(Term, void) = .empty,

            pub fn visit(w: *Needs, t: Term) anyerror!Term {
                const c = w.c;
                const flags = c.ts.flags(t);
                if (w.code != null or !(flags.has_param or flags.has_region)) return t;
                if ((try w.seen.getOrPut(c.a, t)).found_existing) return t;
                if (w.depth == ty.nesting_limit) return error.FoldOverflow;
                w.depth += 1;
                defer w.depth -= 1;
                switch (c.ts.get(t)) {
                    .ref => |r| try w.need(r.ty, r.region, "E0491"),
                    .adt => |x| for ([_][]const ty.Pred{
                        try c.q.predicates(x.def),
                        try c.q.inferredOutlives(x.def),
                    }) |list|
                        for (list) |p| try w.declared(p, x.args),
                    .alias => |x| {
                        if (w.learn and flags.outer != 0) c.hidden = true;
                        for (try c.q.predicates(x.def)) |p| try w.declared(p, x.args);
                        if (x.kind == .projection) {
                            const tr = c.q.parent(x.def) orelse return error.MissingProjectionParent;
                            const args = try query.front(c.q, c.ts, tr, x.args);
                            for (try c.q.predicates(tr)) |p| try w.declared(p, args);
                        }
                    },
                    .dynamic => |x| for (c.ts.items(x.preds)) |p| switch (c.ts.get(p.term())) {
                        .exists_trait => |e| try w.object(
                            e.trait,
                            try concat(c.ts, &.{.of(.ty, .err)}, c.ts.items(e.args)),
                            x.region,
                        ),
                        else => {},
                    },
                    // A constant's own expression is checked as a body.
                    .ct_unevaluated => return t,
                    else => {},
                }
                return fold.mapChildren(c.ts, t, w);
            }

            fn each(w: *Needs, args: ty.List) anyerror!void {
                for (w.c.ts.items(args)) |arg| {
                    if (w.c.ts.flags(arg.term()).outer == 0) {
                        _ = try w.visit(arg.term());
                    }
                }
            }

            /// `dyn Tr + 'r` is no more than `'r` if `Tr` or a trait above it asks its implementors, here `err`, for
            /// more.
            fn object(w: *Needs, tr: Def, args: Term, r: Term) anyerror!void {
                const ts = w.c.ts;
                if (w.depth == ty.nesting_limit) return error.FoldOverflow;
                w.depth += 1;
                defer w.depth -= 1;
                for (try w.c.q.superPredicates(tr)) |p| {
                    const said = try fold.subst(ts, p, args);
                    switch (ts.get(said)) {
                        .is_trait => |x| if (x.regions == 0 and ts.items(x.args)[0].term() == Term.err)
                            try w.object(x.trait, x.args, r),
                        .outlives_ty => |x| if (x.regions == 0 and x.ty == Term.err) {
                            // The object's own binder is around `said`.
                            const bound = (try outlives.read(ts, said)).bound;
                            if (ts.flags(bound).outer == 0) try w.need(r, bound, bound_too_long);
                        },
                        else => {},
                    }
                }
            }

            fn declared(w: *Needs, p: Term, args: Term) anyerror!void {
                if (w.code != null or !outlives.is(w.c.ts, p)) return;
                const x = try outlives.instance(w.c.ts, p, args);
                if (!x.binder) {
                    return w.need(x.subject, x.bound, if (w.c.region(x.subject)) bound_too_long else type_too_short);
                }
                if (!w.learn) w.code = .{ .state = .gap, .text = quantified };
            }

            fn need(w: *Needs, subject: Term, bound: Term, code: []const u8) anyerror!void {
                const c = w.c;
                // Regions bound here belong to whoever uses the value.
                if (w.code != null or c.ts.flags(subject).outer != 0 or c.ts.flags(bound).outer != 0) return;
                if (w.learn) {
                    try c.learn(try outlives.predicate(c.ts, subject, bound));
                } else {
                    w.code = try c.holds(subject, bound, code);
                }
            }
        };

        /// Null when every component of `t` outlives `bound`; `code` is for a region that does not.
        fn holds(c: *Self, t: Term, bound: Term, code: []const u8) anyerror!?Reason {
            var walk: Components = .{ .c = c, .bound = bound, .wrong = code };
            _ = try walk.visit(t);
            return walk.code;
        }

        const Components = struct {
            c: *Self,
            bound: Term,
            wrong: []const u8,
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
                if ((try w.seen.getOrPut(c.a, t)).found_existing) return t;
                if (k == .alias) {
                    const value = try c.standing(t);
                    if (value != t) return w.visit(value);
                }
                switch (k) {
                    .param, .re_param, .re_bound => {
                        w.code = try c.atom(t, w.bound, w.wrong);
                        return t;
                    },
                    .alias => {
                        // Without arguments it can hold no loan.
                        if (k.alias.args == Term.no_args) return t;
                        const unmet = try c.atom(t, w.bound, w.wrong) orelse return t;
                        if (w.depth == ty.nesting_limit) return error.FoldOverflow;
                        w.depth += 1;
                        defer w.depth -= 1;
                        _ = try fold.mapChildren(c.ts, t, w);
                        // Its arguments say no, but the type that it stands for may not hold them.
                        if (w.code != null and w.code.?.state == .wrong) {
                            w.code = try c.revealed(t, w.bound, w.wrong, unmet);
                        }
                        return t;
                    },
                    .re_erased => {
                        w.code = .{ .state = .gap, .text = "outlives bound on a normalized type" };
                        return t;
                    },
                    .closure,
                    .coroutine,
                    .coroutine_closure,
                    .infer,
                    .placeholder,
                    .re_infer,
                    .re_placeholder,
                    => return error.UnexpectedItemType,
                    else => {},
                }
                if (w.depth == ty.nesting_limit) return error.FoldOverflow;
                w.depth += 1;
                defer w.depth -= 1;
                const saved = w.bound_here;
                defer w.bound_here = saved;
                if (k == .fn_ptr or k == .dynamic) w.bound_here = true;
                return fold.mapChildren(c.ts, t, w);
            }
        };

        /// `unmet` unless the projection `t` stands for a type that outlives `bound`.
        fn revealed(c: *Self, t: Term, bound: Term, wrong: []const u8, unmet: Reason) anyerror!?Reason {
            if (c.ts.flags(t).outer != 0) return unmet;
            const of = try @import("wf.zig").standsFor(c.q, c.a, c.ts, c.owner, t);
            return if (c.ts.tag(of) == .alias) unmet else c.holds(of, bound, wrong);
        }

        /// A parameter, projection or region that has to outlive `bound`.
        fn atom(c: *Self, t: Term, bound: Term, wrong: []const u8) anyerror!?Reason {
            if (!c.built) try c.build();
            // What is written answers most, and what the traits among it ask for costs more to know.
            while (!try c.reaches(t, bound)) {
                if (c.closed == c.facts.count()) break;
                try c.close();
            } else return null;
            if (c.hidden) return .{ .state = .gap, .text = "outlives evidence behind a projection" };
            if (c.region(t)) return .{ .state = .wrong, .text = wrong };
            if (c.ts.tag(bound) == .re_param and c.ts.field(bound, .re_param, .name) == .empty) {
                return .{ .state = .wrong, .text = "E0311" };
            }
            return .{ .state = .wrong, .text = if (bound == Term.re_static) "E0310" else "E0309" };
        }

        /// `t` with the value of each projection that has one under the clauses in scope. Lifetimes stay.
        fn standing(c: *Self, t: Term) anyerror!Term {
            const flags = c.ts.flags(t);
            if (!flags.has_alias or flags.outer != 0) return t;
            if (c.values.get(t)) |known| return known;
            // A value that asks for itself is not known yet.
            try c.values.put(c.a, t, t);
            const out = try c.reduced(t, null);
            try c.values.put(c.a, t, out);
            return out;
        }

        /// `standing`, and what the impls that give the values ask for.
        fn reduced(c: *Self, t: Term, debts: ?*ArrayList(outlives.Owed)) anyerror!Term {
            var table: infer.Table = .init(c.a, c.ts, c.owner.owner());
            var solver = solve.Solver(Q).init(c.q, &table, try c.q.memory(), c.env orelse try c.scope());
            var out = t;
            if ((try solver.normalize(&out)).status != .yes) return error.GapUnnormalizedAlias;
            if (debts) |list| {
                for (table.owed.items) |debt| {
                    var one = debt;
                    one.args = try table.resolve(debt.args);
                    one.subject = try table.resolve(debt.subject);
                    try list.append(c.a, one);
                }
            }
            // A lifetime that nothing fixes is any.
            return if (c.ts.flags(out).has_infer) t else out;
        }

        /// Whoever calls function `d` proves what the types in its signature need. That is read from the values of
        /// its projections, so what the impls behind them ask is proved here.
        fn signature(c: *Self, d: Def) anyerror!void {
            const tys = try c.signed(d);
            if (!c.ts.flags(tys).has_alias) return;
            var debts: ArrayList(outlives.Owed) = .empty;
            _ = try c.reduced(tys, &debts);
            var walk: Replaced = .{ .c = c };
            _ = try walk.visit(tys);
            try c.say(walk.code);
            for (debts.items) |debt| {
                const said: outlives.Said = switch (debt.need) {
                    .predicate => |i| try outlives.instance(c.ts, (try outlives.declared(c.q, debt.def))[i], debt.args),
                    .header => .{ .subject = debt.subject, .bound = .re_static, .binder = false },
                    // Only a table that erases lifetimes owes these.
                    .goal, .result => return error.SignatureOutlives,
                };
                if (said.binder) return c.say(.{ .state = .gap, .text = quantified });
                // A lifetime that a function pointer in the signature binds.
                const open = c.ts.flags(try c.ts.list(&.{ .of(.ty, said.subject), .of(.region, said.bound) }));
                if (open.has_placeholder or open.has_infer or open.outer != 0) continue;
                try c.say(try c.holds(said.subject, said.bound, if (debt.need == .header) bound_too_long else "E0623"));
            }
        }

        /// Asks for the clauses on the own parameters of each projection that has a value: its impl does not owe those.
        const Replaced = struct {
            c: *Self,
            code: ?Reason = null,
            depth: u32 = 0,
            seen: IdMap(Term, void) = .empty,

            pub fn visit(w: *Replaced, t: Term) anyerror!Term {
                const c = w.c;
                if (w.code != null or !c.ts.flags(t).has_alias) return t;
                if ((try w.seen.getOrPut(c.a, t)).found_existing) return t;
                if (w.depth == ty.nesting_limit) return error.FoldOverflow;
                w.depth += 1;
                defer w.depth -= 1;
                if (c.ts.tag(t) == .alias) {
                    const x = c.ts.get(t).alias;
                    if (x.kind == .projection and try c.standing(t) != t) {
                        for (try c.q.predicates(x.def)) |p| {
                            if (!outlives.is(c.ts, p)) continue;
                            const said = try outlives.instance(c.ts, p, x.args);
                            w.code = if (said.binder)
                                .{ .state = .gap, .text = quantified }
                            else
                                try c.holds(said.subject, said.bound, "E0623");
                            if (w.code != null) return t;
                        }
                    }
                }
                return fold.mapChildren(c.ts, t, w);
            }
        };

        /// The types in the signature of function `d`. The lifetimes that its binder names are parameters after
        /// all others, and one that nobody named has no name.
        fn signed(c: *Self, d: Def) !Term {
            const sig = try c.q.signature(d);
            const tys = c.ts.field(sig.sig, .sig, .tys);
            if (sig.regions == 0) return tys;
            const late = try c.a.alloc(ty.Arg, sig.regions);
            const start = (try c.q.generics(d)).count();
            for (late, 0..) |*arg, i| {
                arg.* = .of(.region, try c.ts.make(.{ .re_param = .{ .index = @intCast(start + i), .name = .empty } }));
            }
            for (c.q.children(d)) |child| {
                if (c.q.kind(child) != .param_lifetime) continue;
                const i = try generics.lateIndex(c.q, d, c.q.name(child)) orelse continue;
                late[i] = .of(
                    .region,
                    try c.ts.make(.{ .re_param = .{ .index = @intCast(start + i), .name = c.q.name(child) } }),
                );
            }
            return fold.open(c.ts, tys, try c.ts.list(late));
        }

        fn scope(c: *Self) !Term {
            var list: ArrayList(ty.Arg) = .empty;
            var d = c.owner;
            for (0..64) |_| {
                for (try c.q.predicates(d)) |p| if (!outlives.is(c.ts, p)) try list.append(c.a, .of(.ty, p));
                if (c.q.kind(d) == .trait) try list.append(c.a, .of(.ty, try c.ts.traitGoal(d, try c.q.identity(d))));
                d = c.q.parent(d) orelse break;
            } else return error.PredicateParentDepth;
            c.env = try c.ts.list(list.items);
            return c.env.?;
        }

        /// Follows `t: 'x`, `'x: 'y` until the bound appears.
        fn reaches(c: *Self, t: Term, bound: Term) anyerror!bool {
            const a = c.a;
            var reach: std.array_hash_map.Auto(Term, void) = .empty;
            try reach.put(a, t, {});
            var i: usize = 0;
            while (i < reach.count()) : (i += 1) {
                const from = reach.keys()[i];
                if (from == bound or from == Term.re_static) return true;
                if (c.ts.tag(from) == .alias) {
                    // What is declared of it holds with all that its traits ask.
                    const alias = c.ts.get(from).alias;
                    for (try c.q.itemBounds(alias.def)) |p| try c.learn(try fold.subst(c.ts, p, alias.args));
                }
                for (c.facts.keys()) |fact| switch (c.ts.get(fact)) {
                    .outlives_ty => |p| if (try outlives.component(c.ts, p.ty, from, 0)) try reach.put(a, p.region, {}),
                    .outlives_region => |p| if (p.a == from) try reach.put(a, p.b, {}),
                    else => {},
                };
            }
            return false;
        }

        fn region(c: *Self, t: Term) bool {
            return switch (c.ts.tag(t)) {
                .re_param, .re_bound, .re_static => true,
                else => false,
            };
        }

        fn learn(c: *Self, p: Term) anyerror!void {
            return note(c.ts, c.a, &c.facts, p);
        }

        fn build(c: *Self) anyerror!void {
            c.built = true;
            var d = c.owner;
            // Whoever names a header or a signature has proved what its types need.
            var given: Needs = .{ .c = c, .learn = true };
            for (0..64) |_| {
                switch (c.q.kind(d)) {
                    .impl => {
                        const imp = try c.q.impl(d);
                        _ = try given.visit(try c.standing(imp.self));
                        if (imp.trait) |tr| _ = try given.visit(try c.standing(tr.args));
                    },
                    .fn_, .assoc_fn => _ = try given.visit(try c.standing(try c.signed(d))),
                    .struct_, .enum_, .union_ => for (try c.q.inferredOutlives(d)) |p| try c.learn(p),
                    .trait, .assoc_type, .assoc_const => {},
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
            for (0..c.facts.count()) |i| switch (c.ts.get(c.facts.keys()[i])) {
                .outlives_ty => |x| {
                    if (c.ts.tag(x.ty) != .alias) continue;
                    const of = try c.standing(x.ty);
                    if (of != x.ty) try c.learn(try outlives.predicate(c.ts, of, x.region));
                },
                else => {},
            };
        }

        fn close(c: *Self) anyerror!void {
            return supers(c.q, c.ts, c.a, &c.facts, &c.closed);
        }
    };
}

pub const Facts = std.array_hash_map.Auto(Term, void);

/// A bound for every region says what does not name one of them, and what outlives them all is `'static`.
pub fn note(ts: ty.Types, a: std.mem.Allocator, facts: *Facts, p: Term) !void {
    var fact = p;
    switch (ts.get(p)) {
        .outlives_ty => |x| if (ts.tag(x.region) == .re_bound and ts.flags(x.ty).outer == 0) {
            fact = try ts.make(.{ .outlives_ty = .{ .regions = 0, .ty = x.ty, .region = .re_static } });
        },
        else => {},
    }
    if (ts.flags(fact).outer == 0) try facts.put(a, fact, {});
}

/// Adds what the traits among the facts from `closed` on ask of their implementors.
pub fn supers(q: anytype, ts: ty.Types, a: std.mem.Allocator, facts: *Facts, closed: *usize) anyerror!void {
    while (closed.* < facts.count()) : (closed.* += 1) {
        const i = closed.*;
        if (i == bounds.long and try bounds.endless(a, ts, q, facts.keys())) return error.BoundOverflow;
        const k = ts.get(facts.keys()[i]);
        if (k != .is_trait or k.is_trait.polarity != .positive) continue;
        for (try q.superPredicates(k.is_trait.trait)) |p| {
            try note(ts, a, facts, try fold.subst(ts, p, k.is_trait.args));
        }
    }
}
