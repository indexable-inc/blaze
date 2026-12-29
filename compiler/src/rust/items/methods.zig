//! An item of an impl against the one that its trait declares.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const Def = @import("../ids.zig").Def;
const query = @import("../types/query.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const outlives = @import("../types/outlives.zig");
const evidence = @import("outlives.zig");
const overlap = @import("coherence.zig");
const subtype = @import("subtype.zig");
const Error = query.Error;
const Member = overlap.Member;
const Members = overlap.Members;
const ArrayList = std.ArrayList;

const method_mismatch = "E0053";

pub fn hasDefaults(q: anytype, member: Def) bool {
    const node = q.node(member);
    if (node != .item_fn) return false;
    const tr = &q.source(member).tree;
    for (tr.list(node.item_fn.params)) |param| {
        if (tr.tag(param) != .param) continue;
        if (tr.as(.param, param).default != .none) return true;
        const input = tr.as(.param, param).ty;
        if (input == .none or tr.tag(input) != .ty_record) continue;
        for (tr.list(tr.as(.ty_record, input).elems)) |field|
            if (tr.as(.field, field).default != .none) return true;
    }
    return false;
}

pub fn check(q: anytype, member: Def, decl: Def, args: ty.List, projections: anytype) Error!void {
    if (hasDefaults(q, member)) return q.fail(member, "put defaults on the trait declaration");
    const sig = try q.signature(member);
    const expected = try q.signature(decl);
    if (sig.has_self != expected.has_self) return q.fail(member, if (sig.has_self) "E0185" else "E0186");
    const x = q.types.get(sig.sig).sig;
    const y = q.types.get(expected.sig).sig;
    if (q.types.items(x.tys).len != q.types.items(y.tys).len) return q.fail(member, "E0050");
    if (sig.implicit != expected.implicit) {
        return q.fail(member, "the trait and the impl hide different parameters behind `using`");
    }
    if (x.flags.is_unsafe != y.flags.is_unsafe or x.abi != y.abi or x.flags.variadic != y.flags.variadic) {
        return q.fail(member, method_mismatch);
    }
    // The caller proves the hazards the trait names, and no others.
    const named = q.node(decl).item_fn;
    if (named.flags.names_hazard) {
        const own = q.node(member).item_fn;
        if (!own.flags.names_hazard or !own.hazards.within(named.hazards)) return q.fail(member, method_mismatch);
    }
    try parameters(q, member, decl);
    var c: Compare(@TypeOf(q)) = .{
        .q = q,
        .member = member,
        .decl = decl,
        .trait_args = args,
        .projections = projections,
    };
    const asked = c.demands(.{ sig.sig, expected.sig }) catch |err| return overlap.propagate(q, member, err);
    if (asked) |code| return q.fail(member, code);
    const fault = c.run(.{ x.tys, y.tys }, .{ sig.regions, expected.regions }) catch |err|
        return overlap.propagate(q, member, err);
    if (fault) |code| return q.fail(member, code);
}

/// An associated type of an impl against the one that its trait declares. `wf.zig` proves the bounds of its value.
pub fn checkType(q: anytype, member: Def, decl: Def, args: ty.List, projections: anytype) Error!void {
    try parameters(q, member, decl);
    var c: Compare(@TypeOf(q)) = .{
        .q = q,
        .member = member,
        .decl = decl,
        .trait_args = args,
        .projections = projections,
    };
    const asked = c.demands(null) catch |err| return overlap.propagate(q, member, err);
    if (asked) |code| return q.fail(member, code);
}

/// An associated constant of an impl against the one that its trait declares: a function without inputs, as types go.
pub fn checkConst(q: anytype, member: Def, decl: Def, args: ty.List, projections: anytype) Error!void {
    try parameters(q, member, decl);
    var c: Compare(@TypeOf(q)) = .{
        .q = q,
        .member = member,
        .decl = decl,
        .trait_args = args,
        .projections = projections,
        .mismatch = "E0326",
    };
    const asked = c.demands(null) catch |err| return overlap.propagate(q, member, err);
    if (asked) |code| return q.fail(member, code);
    const tys = .{
        try q.types.list(&.{.of(.ty, try q.typeOf(member))}),
        try q.types.list(&.{.of(.ty, try q.typeOf(decl))}),
    };
    const fault = c.run(tys, .{ 0, 0 }) catch |err| return overlap.propagate(q, member, err);
    if (fault) |code| return q.fail(member, code);
}

/// Null when `preds`, about the impl `owner` or its `item`, hold for the lifetimes that they name. `wf.zig` knows that
/// some lifetimes do.
pub fn lasting(q: anytype, owner: Def, item: Def, preds: []const ty.Pred) !?[]const u8 {
    return Compare(@TypeOf(q)).lasting(q, owner, item, preds);
}

fn parameters(q: anytype, member: Def, decl: Def) Error!void {
    const g = try q.generics(member);
    const required_g = try q.generics(decl);
    const lifetimes = regions(g);
    if (lifetimes != regions(required_g)) {
        return q.fail(
            member,
            if (g.own.len - lifetimes != required_g.own.len - regions(required_g)) "E0049" else "E0195",
        );
    }
    if (g.own.len != required_g.own.len) return q.fail(member, "E0049");
    for (g.own, required_g.own) |actual, formal| {
        if (actual.sort != formal.sort) return q.fail(member, method_mismatch);
        if (actual.synthetic != formal.synthetic) return q.fail(member, "E0643");
        // No parameter can stand in the type of a constant, so nothing is substituted.
        if (actual.sort == .const_ and try actual.constType(q) != try formal.constType(q)) {
            return q.fail(member, method_mismatch);
        }
    }
}

/// The lifetimes that the caller chooses; one that the inputs decide is in the signature's binder instead.
fn regions(g: anytype) usize {
    var n: usize = 0;
    for (g.own) |p| n += @intFromBool(p.sort == .region);
    return n;
}

fn Compare(comptime Q: type) type {
    return struct {
        const S = @This();
        q: Q,
        member: Def,
        decl: Def,
        trait_args: ty.List,
        projections: *MethodTypes(Q),
        /// The code for types that differ in more than lifetimes.
        mismatch: []const u8 = method_mismatch,

        /// Null when the item can stand in for the trait's; otherwise rustc's code. `tys` are the types of the inputs
        /// and the result, the item's own and the trait's, and `bound` how many lifetimes each binds.
        fn run(c: *S, tys: [2]ty.List, bound: [2]u32) !?[]const u8 {
            const q = c.q;
            const g = try q.generics(c.member);
            const own = q.types.items(try q.identity(c.member))[g.start..];
            const subst = try types.solve.concat(q.types, q.types.items(c.trait_args), own);
            const given = tys[0];
            var wanted = try types.fold.subst(q.types, tys[1], subst);
            if (given == wanted) return null;
            wanted = try c.projections.visit(wanted);
            if (given == wanted) return null;

            var local: ty.Types.Local = undefined;
            const a = q.query_scratch orelse q.types.allocator();
            try local.init(a);
            defer local.deinit();
            var table: types.infer.Table = .init(a, .{ .global = q.types.global, .local = &local }, c.member.owner());
            defer table.deinit();
            var cache: types.solve.Cache = .{};
            const env = try c.assumed(a, table.ts, subst);
            defer a.free(env);
            var solver = types.solve.Solver(Q).init(q, &table, &cache, try table.ts.list(env));
            var values: Values = .{ .q = q, .table = &table, .decl = c.decl };
            defer values.deinit();
            var y = try values.visit(try subtype.open(&table, wanted, bound[1], true));
            var x = try subtype.open(&table, given, bound[0], false);
            var formed: ArrayList(ty.Term) = .empty;
            defer formed.deinit(a);
            try formed.append(a, y);
            const aliased = table.ts.flags(x).has_alias or table.ts.flags(y).has_alias;
            if (!aliased or values.found.items.len == 0) {
                const first = try c.attempt(&solver, x, y, formed.items, &values);
                if (first == null or !aliased) return first;
            }

            var supers: SuperTypes(Q) = .{ .solver = &solver, .self = (try q.impl(c.projections.owner)).self };
            defer supers.seen.deinit(a);
            x = try supers.visit(x);
            y = try supers.visit(y);
            for ([_]*ty.Term{ &x, &y }) |t| {
                const done = try solver.normalize(t);
                if (done.status == .yes) continue;
                return if (try @import("wf.zig").unexpanded(q, table.ts, done.failed orelse t.*))
                    error.GapUnexpandedMacro
                else
                    error.MethodNormalization;
            }
            try formed.append(a, y);
            return c.attempt(&solver, x, y, formed.items, &values);
        }

        /// The clauses of the impl, and those of the trait's member: whoever names it proves no others.
        fn assumed(c: *S, a: std.mem.Allocator, ts: ty.Types, subst: ty.List) ![]ty.Arg {
            const own = try c.q.predicates(c.projections.owner);
            const member = try c.q.predicates(c.decl);
            const out = try a.alloc(ty.Arg, own.len + member.len);
            for (out[0..own.len], own) |*slot, p| slot.* = .of(.ty, p);
            for (out[own.len..], member) |*slot, p| {
                slot.* = .of(.ty, try c.projections.visit(try types.fold.subst(ts, p, subst)));
            }
            return out;
        }

        /// Null when the member asks for nothing that the trait's does not. `signatures` are the member's and the
        /// trait's.
        fn demands(c: *S, signatures: ?[2]ty.Term) !?[]const u8 {
            const q = c.q;
            const own = try q.predicates(c.member);
            if (own.len == 0) return null;
            const a = q.query_scratch orelse q.types.allocator();
            const g = try q.generics(c.member);
            const subst = try types.solve.concat(
                q.types,
                q.types.items(c.trait_args),
                q.types.items(try q.identity(c.member))[g.start..],
            );
            const env = try c.assumed(a, q.types, subst);
            defer a.free(env);
            var left: ArrayList(ty.Term) = .empty;
            defer left.deinit(a);
            for (own) |p| {
                const pred = try c.projections.visit(p);
                for (env) |known| {
                    if (known.term() == pred or known.term() == p) break;
                } else try left.append(a, pred);
            }
            if (left.items.len == 0) return null;

            var local: ty.Types.Local = undefined;
            try local.init(a);
            defer local.deinit();
            var table: types.infer.Table = .init(a, .{ .global = q.types.global, .local = &local }, c.member.owner());
            defer table.deinit();
            var cache: types.solve.Cache = .{};
            var solver = types.solve.Solver(Q).init(q, &table, &cache, try table.ts.list(env));
            var relation: subtype.Relation(Q) = .{ .table = &table, .q = q, .cache = &cache };
            defer relation.deinit();
            // What the caller names is well formed, so its parts live as long as that needs.
            // `Self::Item<'b>` needs `Self: 'b` as it is written, whatever it stands for.
            var formed: [4]ty.Term = undefined;
            const named: []const ty.Term = if (signatures) |two| blk: {
                formed[0] = q.types.field(two[0], .sig, .tys);
                formed[1] = try types.fold.subst(q.types, q.types.field(two[1], .sig, .tys), subst);
                for (0..2) |i| formed[2 + i] = try c.projections.visit(formed[i]);
                break :blk &formed;
            } else &.{};
            const granted = try wellFormed(q, c.projections.owner, &table, solver.env, named);
            for (left.items) |pred| {
                if (outlives.is(table.ts, pred)) {
                    const said = try outlives.read(table.ts, pred);
                    if (said.binder) return error.GapQuantifiedOutlives;
                    try Parts.outlive(&solver, &relation, granted, said, .outside);
                    continue;
                }
                switch ((try solver.prove(pred)).status) {
                    .yes => {},
                    // Its trait is a clause of its own, which comes first.
                    .no => return if (table.ts.tag(pred) == .is_projection) "E0271" else stricter,
                    .ambiguous, .overflow => return error.GapTraitOpaque,
                }
            }
            for (0..table.owed.items.len) |i| try pays(q, &solver, &relation, granted, table.owed.items[i], .outside);
            return if (try refused(&table, &relation, solver.env, granted) != null) stricter else null;
        }

        const stricter = "E0276";

        /// Null when `preds`, which hold for some lifetimes, hold for the ones that they name.
        fn lasting(q: Q, owner: Def, item: Def, preds: []const ty.Pred) !?[]const u8 {
            const a = q.query_scratch orelse q.types.allocator();
            var local: ty.Types.Local = undefined;
            try local.init(a);
            defer local.deinit();
            var table: types.infer.Table = .init(a, .{ .global = q.types.global, .local = &local }, owner.owner());
            defer table.deinit();
            var cache: types.solve.Cache = .{};
            var env: ArrayList(ty.Arg) = .empty;
            defer env.deinit(a);
            for (try q.predicates(owner)) |p| try env.append(a, .of(.ty, p));
            if (item != owner) for (try q.predicates(item)) |p| try env.append(a, .of(.ty, p));
            const written = try table.ts.list(env.items);
            const granted = try a.dupe(outlives.Bound, try wellFormed(q, owner, &table, written, &.{}));
            defer a.free(granted);
            // The solver compares lifetimes by name, so those that are known to be equal get one.
            var one: One = .{ .ts = table.ts };
            defer one.names.deinit(a);
            try one.find(a, try knownEdges(&table, written, granted));
            for (granted) |*b| b.* = .{ .subject = try one.visit(b.subject), .bound = try one.visit(b.bound) };
            var solver = types.solve.Solver(Q).init(q, &table, &cache, try one.visit(written));
            for (preds) |pred| switch ((try solver.prove(try one.visit(pred))).status) {
                .yes => {},
                .no => return if (table.ts.tag(pred) == .is_projection) "E0271" else "E0308",
                .ambiguous, .overflow => return error.GapTraitOpaque,
            };
            // All that a type names can prove, as in rustc, but not refuse: which lifetimes those types say outlive
            // others is not in `granted`. Where one is too deep, or a bound holds for lifetimes of its own, nothing is
            // proved.
            const proved = if (settled(q, &solver, granted, .whole)) |missing| missing == null else |e| switch (e) {
                error.FoldOverflow, error.GapQuantifiedOutlives => false,
                else => return e,
            };
            if (proved) return null;
            const code = try settled(q, &solver, granted, .outside) orelse return null;
            // Of a type parameter it says which bound is missing.
            return if (std.mem.eql(u8, code, "E0309") or std.mem.eql(u8, code, "E0310")) code else "E0308";
        }

        /// Null when `granted` and the clauses say all that the debts of `solver` ask, read as far as `reach`.
        fn settled(q: Q, solver: *types.solve.Solver(Q), granted: []const outlives.Bound, reach: Reach) !?[]const u8 {
            var relation: subtype.Relation(Q) = .{ .table = solver.table, .q = q, .cache = solver.cache };
            defer relation.deinit();
            for (0..solver.table.owed.items.len) |i| {
                try pays(q, solver, &relation, granted, solver.table.owed.items[i], reach);
            }
            return refused(solver.table, &relation, solver.env, granted);
        }

        /// Gives each lifetime the name of the first one, or `'static`, that it outlives and that outlives it.
        const One = struct {
            ts: ty.Types,
            names: IdMap(ty.Term, ty.Term) = .empty,

            fn find(o: *One, a: std.mem.Allocator, edges: []subtype.Edge) !void {
                defer a.free(edges);
                var reached: std.array_hash_map.Auto(ty.Term, void) = .empty;
                defer reached.deinit(a);
                for (edges) |start| {
                    const from = start.long;
                    if (from == ty.Term.re_static or o.names.contains(from)) continue;
                    reached.clearRetainingCapacity();
                    try reached.put(a, from, {});
                    var i: usize = 0;
                    while (i < reached.count()) : (i += 1) {
                        for (edges) |e| {
                            if (e.long == reached.keys()[i]) try reached.put(a, e.short, {});
                        }
                    }
                    // What `from` outlives and what is one with it: it leads back.
                    var name = from;
                    if (reached.contains(.re_static)) name = .re_static else for (reached.keys()[1..]) |k| {
                        const known = o.names.get(k) orelse continue;
                        if (reached.contains(known) and try leads(a, edges, known, from)) name = known;
                    }
                    try o.names.put(a, from, name);
                }
            }

            fn leads(a: std.mem.Allocator, edges: []const subtype.Edge, from: ty.Term, to: ty.Term) !bool {
                var reached: std.array_hash_map.Auto(ty.Term, void) = .empty;
                defer reached.deinit(a);
                try reached.put(a, from, {});
                var i: usize = 0;
                while (i < reached.count()) : (i += 1) {
                    if (reached.keys()[i] == to) return true;
                    for (edges) |e| if (e.long == reached.keys()[i]) try reached.put(a, e.short, {});
                }
                return false;
            }

            pub fn visit(o: *One, t: ty.Term) types.fold.Error!ty.Term {
                if (o.names.count() == 0 or !o.ts.flags(t).has_region) return t;
                if (ty.isRegion(o.ts.tag(t))) return o.names.get(t) orelse t;
                return types.fold.mapChildren(o.ts, t, o);
            }
        };

        /// Null when what is known says of each lifetime that has to outlive another that it does.
        fn refused(
            table: *types.infer.Table,
            relation: *subtype.Relation(Q),
            env: ty.Term,
            granted: []const outlives.Bound,
        ) !?[]const u8 {
            const a = table.a;
            const known = try knownEdges(table, env, granted);
            defer a.free(known);
            return relation.refusal(known);
        }

        /// Which lifetimes the clauses and the types in scope say outlive which.
        fn knownEdges(table: *types.infer.Table, env: ty.Term, granted: []const outlives.Bound) ![]subtype.Edge {
            const a = table.a;
            var known: ArrayList(subtype.Edge) = .empty;
            errdefer known.deinit(a);
            for (table.ts.items(env)) |p| switch (table.ts.get(p.term())) {
                .outlives_region => {
                    const said = try outlives.read(table.ts, p.term());
                    if (!said.binder) try known.append(a, .{ .long = said.subject, .short = said.bound });
                },
                else => {},
            };
            for (granted) |b| if (ty.isRegion(table.ts.tag(b.subject)) or table.ts.tag(b.subject) == .param)
                try known.append(a, .{ .long = b.subject, .short = b.bound });
            return known.toOwnedSlice(a);
        }

        fn attempt(
            c: *S,
            solver: *types.solve.Solver(Q),
            x: ty.List,
            y: ty.List,
            formed: []const ty.Term,
            values: *Values,
        ) !?[]const u8 {
            const table = solver.table;
            const debts = table.owed.items.len;
            const snap = table.snapshot();
            defer table.rollback(snap);
            var relation: subtype.Relation(Q) = .{ .table = table, .q = c.q, .cache = solver.cache };
            defer relation.deinit();
            if (!try relation.function(x, y, 0)) return c.mismatch;
            const granted: []const outlives.Bound = if (values.found.items.len == 0 and debts == 0)
                &.{}
            else
                try wellFormed(c.q, c.projections.owner, table, solver.env, formed);
            for (0..debts) |i| try pays(c.q, solver, &relation, granted, table.owed.items[i], .outside);
            if (try values.bounds(solver, &relation, granted)) |code| return code;
            if (relation.edges.count() == 0 or try relation.refusal(&.{}) == null) return null;
            return refused(
                table,
                &relation,
                solver.env,
                try wellFormed(c.q, c.projections.owner, table, solver.env, formed),
            );
        }

        /// Normalizing the signatures used an impl that asks for this. What it takes goes to `relation`.
        fn pays(
            q: Q,
            solver: *types.solve.Solver(Q),
            relation: *subtype.Relation(Q),
            granted: []const outlives.Bound,
            debt: outlives.Owed,
            reach: Reach,
        ) !void {
            const ts = solver.ts;
            const said: outlives.Said = switch (debt.need) {
                .predicate => |i| try outlives.instance(ts, (try outlives.declared(q, debt.def))[i], debt.args),
                .header => .{ .subject = debt.subject, .bound = .re_static, .binder = false },
                // Only a table that erases lifetimes owes these.
                .goal, .result => return error.MethodOutlives,
            };
            if (said.binder) return error.GapQuantifiedOutlives;
            return Parts.outlive(solver, relation, granted, said, reach);
        }

        /// What the caller proved to name the trait's signature and the header of the impl, and what `env` says of the
        /// parts of a type.
        fn wellFormed(
            q: Q,
            owner: Def,
            table: *types.infer.Table,
            env: ty.Term,
            formed: []const ty.Term,
        ) ![]const outlives.Bound {
            var terms: ArrayList(ty.Term) = .empty;
            defer terms.deinit(table.a);
            try terms.appendSlice(table.a, formed);
            const imp = try q.impl(owner);
            try terms.append(table.a, imp.self);
            if (imp.trait) |tr| try terms.append(table.a, tr.args);
            var facts: evidence.Facts = .empty;
            defer facts.deinit(table.a);
            for (table.ts.items(env)) |p| try facts.put(table.a, p.term(), {});
            return outlives.granted(table.ts, q, try asked(q, table, &facts), terms.items);
        }

        /// `facts` and all that the traits among them ask of their implementors.
        fn asked(q: Q, table: *types.infer.Table, facts: *evidence.Facts) !ty.Term {
            var closed: usize = 0;
            try evidence.supers(q, table.ts, table.a, facts, &closed);
            const all = try table.a.alloc(ty.Arg, facts.count());
            defer table.a.free(all);
            for (all, facts.keys()) |*to, p| to.* = .of(.ty, p);
            return table.ts.list(all);
        }

        /// Each `impl Trait` that the trait's method returns has the value that this method returns.
        const Values = struct {
            const Found = struct { def: Def, args: ty.List, value: ty.Term };
            q: Q,
            table: *types.infer.Table,
            decl: Def,
            found: ArrayList(Found) = .empty,
            seen: IdMap(ty.Term, ty.Term) = .empty,

            fn deinit(v: *Values) void {
                v.seen.deinit(v.table.a);
                v.found.deinit(v.table.a);
            }

            pub fn visit(v: *Values, t: ty.Term) anyerror!ty.Term {
                const ts = v.table.ts;
                if (!ts.flags(t).has_alias) return t;
                if (v.seen.get(t)) |known| return known;
                const k = ts.get(t);
                if (k == .alias and k.alias.kind == .opaque_ and query.definer(v.q, k.alias.def) == v.decl) {
                    const value = try v.table.fresh(.ty, .general);
                    try v.seen.put(v.table.a, t, value);
                    try v.found.append(v.table.a, .{ .def = k.alias.def, .args = k.alias.args, .value = value });
                    return value;
                }
                const out = try types.fold.mapChildren(ts, t, v);
                try v.seen.put(v.table.a, t, out);
                return out;
            }

            /// Null when each value meets the bounds that the trait gives it.
            fn bounds(
                v: *Values,
                solver: *types.solve.Solver(Q),
                relation: *subtype.Relation(Q),
                granted: []const outlives.Bound,
            ) !?[]const u8 {
                const ts = v.table.ts;
                const mark = v.found.items.len;
                const debts = v.table.owed.items.len;
                // What a bound named goes with the attempt that made it.
                defer {
                    v.found.shrinkRetainingCapacity(mark);
                    v.seen.clearRetainingCapacity();
                }
                var i: usize = 0;
                while (i < v.found.items.len) : (i += 1) {
                    const x = v.found.items[i];
                    for (try v.q.itemBounds(x.def)) |bound| {
                        const pred = try v.visit(try types.fold.subst(ts, bound, x.args));
                        if (outlives.is(ts, pred)) {
                            const said = try outlives.read(ts, pred);
                            if (said.binder) return error.GapQuantifiedOutlives;
                            try Parts.outlive(solver, relation, granted, said, .outside);
                            continue;
                        }
                        var goal = ts.get(pred);
                        var term: ?ty.Arg = null;
                        if (goal == .is_projection and goal.is_projection.regions == 0) {
                            term = goal.is_projection.term;
                            goal.is_projection.term = .of(term.?.sort, try v.table.fresh(term.?.sort, .general));
                        }
                        const answer = try solver.prove(try ts.make(goal));
                        switch (answer.status) {
                            .yes => {},
                            .no => return if (try @import("wf.zig").unexpanded(v.q, ts, answer.failed orelse pred))
                                error.GapUnexpandedMacro
                            else
                                "E0277",
                            // `impl It<Item = u8, Item = u16>` gives two answers, and each clause has its own.
                            .ambiguous => if (term == null or
                                ts.flags(pred).has_region or
                                (try solver.prove(pred)).status != .yes) return error.GapTraitOpaque else continue,
                            .overflow => return error.GapTraitOpaque,
                        }
                        const wanted = term orelse continue;
                        var t = wanted.term();
                        if ((try solver.normalize(&t)).status != .yes) return error.GapTraitOpaque;
                        if (!try relation.same(goal.is_projection.term.term(), t)) return "E0271";
                    }
                }
                return if (v.table.owed.items.len != debts) error.GapTraitOpaque else null;
            }
        };

        const Reach = enum {
            /// Reads what function pointers and objects name too.
            whole,
            /// A function pointer is a gap: an open lifetime of a method in one would be chosen to fit. An object
            /// counts by its own lifetime alone.
            outside,
        };

        /// Each part of a type that can hold a loan outlives `bound`.
        const Parts = struct {
            solver: *types.solve.Solver(Q),
            relation: *subtype.Relation(Q),
            granted: []const outlives.Bound,
            bound: ty.Term,
            reach: Reach,
            /// Has a limit for `.whole` alone, which may give up: `.outside` is asked then.
            depth: u32 = 0,
            seen: IdMap(ty.Term, void) = .empty,

            /// Tells `relation` what `said` asks of lifetimes and type parameters.
            fn outlive(
                solver: *types.solve.Solver(Q),
                relation: *subtype.Relation(Q),
                granted: []const outlives.Bound,
                said: outlives.Said,
                reach: Reach,
            ) !void {
                const bound = try solver.table.resolve(said.bound);
                var parts: Parts = .{
                    .solver = solver,
                    .relation = relation,
                    .granted = granted,
                    .bound = bound,
                    .reach = reach,
                };
                defer parts.seen.deinit(solver.table.a);
                _ = try parts.visit(try solver.table.resolve(said.subject));
            }

            fn better(p: *Parts, best: *?ty.Term, t: ty.Term, said: outlives.Said) void {
                if (said.binder or said.subject != t) return;
                if (best.* == null or
                    said.bound == ty.Term.re_static or
                    said.bound == p.bound and best.*.? != ty.Term.re_static)
                {
                    best.* = said.bound;
                }
            }

            /// The value of projection `t` that a clause gives. One of an impl would owe what that impl asks.
            fn valued(p: *Parts, t: ty.Term) anyerror!?ty.Term {
                const table = p.solver.table;
                if (p.solver.ts.flags(t).outer != 0) return null;
                const snap = table.snapshot();
                const owed = table.owed.items.len;
                var value = t;
                if ((try p.solver.normalize(&value)).status == .yes and value != t and table.owed.items.len == owed) {
                    table.commit(snap);
                    return value;
                }
                table.rollback(snap);
                return null;
            }

            pub fn visit(p: *Parts, t: ty.Term) anyerror!ty.Term {
                const ts = p.solver.ts;
                const f = ts.flags(t);
                // `.outside` has to find each function pointer, also one that names nothing.
                if (p.reach == .whole and !(f.has_region or f.has_param or f.has_alias or f.has_hidden)) return t;
                // Lifetimes that a pointer or an object binds itself constrain nothing.
                if (ts.tag(t) == .re_bound) return t;
                if ((try p.seen.getOrPut(p.solver.table.a, t)).found_existing) return t;
                if (p.reach == .whole and p.depth == ty.nesting_limit) return error.FoldOverflow;
                p.depth += 1;
                defer p.depth -= 1;
                // A parameter that nothing is known of outlives an open lifetime that nothing else holds.
                if (ty.isRegion(ts.tag(t)) or ts.tag(t) == .param) {
                    try p.relation.longer(t, p.bound);
                    return t;
                }
                switch (ts.tag(t)) {
                    .alias => {
                        // The longest that is said to be shorter than `t`.
                        var best: ?ty.Term = null;
                        const alias = ts.get(t).alias;
                        var facts: evidence.Facts = .empty;
                        defer facts.deinit(p.solver.table.a);
                        for (try p.solver.q.itemBounds(alias.def)) |b| {
                            try evidence.note(ts, p.solver.table.a, &facts, try types.fold.subst(ts, b, alias.args));
                        }
                        for (ts.items(try asked(p.solver.q, p.solver.table, &facts))) |b| {
                            if (outlives.is(ts, b.term())) p.better(&best, t, try outlives.read(ts, b.term()));
                        }
                        for (p.granted) |b| {
                            p.better(&best, t, .{ .subject = b.subject, .bound = b.bound, .binder = false });
                        }
                        if (best) |r| {
                            try p.relation.longer(r, p.bound);
                            return t;
                        }
                        if (try p.valued(t)) |value| return p.visit(value);
                    },
                    .fn_ptr => if (p.reach == .outside) return error.GapTraitOpaque,
                    .dynamic => if (p.reach == .outside) return p.visit(ts.field(t, .dynamic, .region)),
                    else => {},
                }
                return types.fold.mapChildren(ts, t, p);
            }
        };
    };
}

// Reveal the selected supertrait's final definition once. Its result may
// itself be an abstract projection that both signatures use identically.
fn SuperTypes(comptime Q: type) type {
    return struct {
        solver: *types.solve.Solver(Q),
        self: ty.Ty,
        seen: IdMap(ty.Term, ty.Term) = .empty,
        depth: usize = 0,

        pub fn visit(v: *@This(), t: ty.Term) anyerror!ty.Term {
            const s = v.solver;
            const ts = s.ts;
            if (!ts.flags(t).has_alias) return t;
            if (v.seen.get(t)) |prior| return prior;
            if (v.depth >= ty.nesting_limit) return error.FoldOverflow;
            v.depth += 1;
            defer v.depth -= 1;
            const result = if (ts.tag(t) == .alias) try v.reveal(t) else try types.fold.mapChildren(ts, t, v);
            try v.seen.put(s.table.a, t, result);
            return result;
        }

        fn reveal(v: *@This(), t: ty.Term) anyerror!ty.Term {
            const s = v.solver;
            const ts = s.ts;
            const p = ts.get(t).alias;
            if (p.kind != .projection or ts.flags(p.args).outer != 0) return t;
            const args = ts.items(p.args);
            if (args.len == 0 or args[0].term() != v.self) return t;
            const tr = s.q.parent(p.def) orelse return t;
            if (args.len != (try s.q.generics(tr)).count()) return t;
            const inst = s.selectImpl(tr, p.args) catch |err| switch (err) {
                error.AmbiguousImpl => return t,
                else => return err,
            } orelse return t;
            if (inst.args.isLocal()) return t;
            const imp = try s.q.impl(inst.def);
            const member = imp.provides(s.q, p.def) orelse return t;
            if (s.q.node(member).item_type.flags.is_default or s.q.node(inst.def).item_impl.flags.is_default) return t;
            return types.fold.subst(ts, try s.q.typeOf(member), inst.args);
        }
    };
}

// An impl can name its own final associated type even when the global
// solver cannot select a unique candidate under generic arguments.
pub fn MethodTypes(comptime Q: type) type {
    return struct {
        q: Q,
        owner: Def,
        members: *const Members,
        trait: Def,
        args: ty.List,
        seen: IdMap(ty.Term, ty.Term) = .empty,
        depth: usize = 0,

        pub fn visit(v: *@This(), t: ty.Term) Error!ty.Term {
            const q = v.q;
            if (!q.types.flags(t).has_alias) return t;
            if (v.seen.get(t)) |result| return result;
            if (v.depth == ty.nesting_limit) return q.fail(v.trait, "method projection depth");
            v.depth += 1;
            defer v.depth -= 1;
            if (q.types.tag(t) == .alias) {
                const p = q.types.get(t).alias;
                if (p.kind == .projection and p.args == v.args and q.parent(p.def) == v.trait) {
                    if (v.members.get(Member.key(q, p.def))) |def| {
                        if (!q.node(def).item_type.flags.is_default and (try q.generics(def)).own.len == 0) {
                            return q.typeOf(def);
                        }
                    }
                }
            }
            const result = try types.fold.mapChildren(q.types, t, v);
            try v.seen.put(q.types.allocator(), t, result);
            return result;
        }
    };
}
