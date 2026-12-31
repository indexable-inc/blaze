//! Every type that an item names must be well formed under the item's own
//! clauses: `S<T>` meets the bounds of `S`, an element is `Sized`, an impl has
//! the supertraits, and an associated type has the bounds its trait declares.
//! Lifetimes are erased here; `outlives.zig` decides those.
const std = @import("std");
const query = @import("../types/query.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const infer = @import("../types/infer.zig");
const solve = @import("../types/solve/root.zig");
const outlives = @import("../types/outlives.zig");
const bounds = @import("../types/solve/bounds.zig");
const ids = @import("../ids.zig");
const Def = ids.Def;
const propagate = @import("coherence.zig").propagate;
const hasAttribute = @import("data.zig").hasAttribute;
const Term = ty.Term;

const overflows = "E0275";

pub fn check(q: anytype, d: Def) query.Error!void {
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    var c: Checker(@TypeOf(q), void) = .{ .q = q, .a = arena.allocator(), .owner = d, .at = d, .body = {} };
    c.item() catch |err| return propagate(q, c.at, err);
    if (c.refused) return error.Reported;
}

/// Whether the crate of `d` has a macro that did not run.
pub fn waits(q: anytype, d: Def) bool {
    const all = q.db.crates.inReuseKey();
    if (comptime !@hasDecl(std.meta.Child(std.meta.Elem(@TypeOf(all))), "faults")) return false;
    return for (all[d.crate].faults()) |f| {
        if (f.code == .gap) break true;
    } else false;
}

/// Judges the types that a body writes, each once.
pub fn writtenIn(c: anytype, env: Term) !void {
    var w: Checker(@TypeOf(c.q), @TypeOf(c)) = .{
        .q = c.q,
        .a = c.a,
        .owner = c.b.owner,
        .at = c.b.owner,
        .ts = c.ts,
        .env = env,
        .body = c,
    };
    // These types have no lifetimes left: flow has them in `annotations`.
    const owed = c.table.owed.items.len;
    defer c.table.owed.shrinkRetainingCapacity(owed);
    // rustc judges what a closure returns by its uses alone. Results come in the order of their nodes.
    const results = c.closure_results.items;
    std.mem.sort(@TypeOf(c.closure_results.items[0]), c.closure_results.items, {}, struct {
        fn less(_: void, a: @TypeOf(c.closure_results.items[0]), b: @TypeOf(c.closure_results.items[0])) bool {
            return @backingInt(a) < @backingInt(b);
        }
    }.less);
    var skipped: usize = 0;
    for (c.ty_nodes, 0..) |t, i| {
        if (skipped < results.len and @backingInt(results[skipped]) == i) {
            skipped += 1;
            continue;
        }
        w.node = i;
        try w.type_(t);
    }
    for (c.aliased.items) |x| {
        if (std.mem.indexOfScalar(@TypeOf(x.node), results, x.node) == null) {
            w.node = @backingInt(x.node);
            try w.type_(x.ty);
        }
    }
}

/// Judges the value `t` that a body gives to an alias's opaque type, and `promised`, under the alias's
/// clauses `env`: who names the alias knows no others.
pub fn given(c: anytype, env: Term, t: Term, promised: []const Term) !void {
    var w: Checker(@TypeOf(c.q), @TypeOf(c)) = .{
        .q = c.q,
        .a = c.a,
        .owner = c.b.owner,
        .at = c.b.owner,
        .ts = c.ts,
        .env = env,
        .body = c,
        .value = true,
    };
    // The body's own goals owe the lifetimes.
    const owed = c.table.owed.items.len;
    defer c.table.owed.shrinkRetainingCapacity(owed);
    for (promised) |p| try w.prove(p);
    try w.type_(t);
}

/// An impl is in its trait's crate or in one whose type it names. While a
/// macro there has not run, that no impl exists is not known.
pub fn unexpanded(q: anytype, ts: ty.Types, goal: Term) !bool {
    var walk: struct {
        q: @TypeOf(q),
        ts: ty.Types,
        found: bool = false,

        fn crate(w: *@This(), d: Def) void {
            w.found = w.found or waits(w.q, d);
        }

        pub fn visit(w: *@This(), t: Term) anyerror!Term {
            switch (w.ts.get(t)) {
                inline .adt, .alias, .foreign => |x| w.crate(x.def),
                inline .each_field, .is_trait, .exists_trait => |x| w.crate(x.trait),
                else => {},
            }
            return fold.mapChildren(w.ts, t, w);
        }
    } = .{ .q = q, .ts = ts };
    _ = try walk.visit(goal);
    return walk.found;
}

/// Whether a value of `t` holds a reference, a string or a slice by its own shape. The library lets those be constant
/// parameters only under `unsized_const_params`. An impl promises it for a named type.
pub fn unsizes(ts: ty.Types, t: Term) bool {
    return switch (ts.get(t)) {
        .ref, .slice => true,
        .prim => |x| x == .str,
        .array => |x| unsizes(ts, x.elem),
        .tuple => |x| for (ts.items(x.elems)) |e| {
            if (unsizes(ts, e.term())) break true;
        } else false,
        else => false,
    };
}

/// Whether `t`, which has no lifetimes, implements the trait `tr` without parameters under the clauses `env`, as `crate`
/// sees the impls.
pub fn implemented(
    q: anytype,
    a: std.mem.Allocator,
    ts: ty.Types,
    crate: ids.Crate,
    env: Term,
    tr: Def,
    t: Term,
) !bool {
    var table: infer.Table = .init(a, ts, crate);
    table.erased = true;
    var solver = solve.Solver(@TypeOf(q)).init(q, &table, try q.memory(), env);
    return switch ((try solver.prove(try ts.traitGoal(tr, try ts.list(&.{.of(.ty, t)})))).status) {
        .yes => true,
        .no => if (try unexpanded(q, ts, t)) error.GapUnexpandedMacro else false,
        .ambiguous, .overflow => error.GapUndecidedTrait,
    };
}

/// What the projection `t` stands for under the clauses of item `d`, without lifetimes.
pub fn standsFor(q: anytype, a: std.mem.Allocator, ts: ty.Types, d: Def, t: Term) !Term {
    var c: Checker(@TypeOf(q), void) = .{ .q = q, .a = a, .owner = d, .at = d, .body = {}, .ts = ts };
    try c.enter(d);
    var table: infer.Table = .init(c.a, c.ts, d.owner());
    table.erased = true;
    var solver = solve.Solver(@TypeOf(q)).init(q, &table, try q.memory(), c.env);
    var out = try fold.eraseFree(c.ts, t);
    if ((try solver.normalize(&out)).status != .yes) return error.GapUnnormalizedAlias;
    return out;
}

/// The code of the rule that a receiver of the type `from` breaks in the method `d`, whose signature is being made.
pub fn receiver(q: anytype, d: Def, from: Term) anyerror!?[]const u8 {
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    var c: Checker(@TypeOf(q), void) = .{
        .q = q,
        .a = arena.allocator(),
        .owner = d,
        .at = d,
        .body = {},
        .signature_pending = true,
    };
    var local: ty.Types.Local = undefined;
    try local.init(c.a);
    c.ts = .{ .global = q.types.global, .local = &local };
    try c.enter(d);
    return @import("receiver.zig").refused(q, c.a, c.ts, c.env, try c.clauses(d), d, from);
}

/// `Body` is void for an item, or the check of a body, whose table knows its closures.
fn Checker(comptime Q: type, comptime Body: type) type {
    return struct {
        const Self = @This();
        q: Q,
        a: std.mem.Allocator,
        owner: Def,
        /// The definition that a fault names.
        at: Def,
        body: Body,
        /// The body's node that a fault names.
        node: usize = 0,
        /// The type is the body's value, not one that it writes.
        value: bool = false,
        ts: ty.Types = undefined,
        env: Term = .no_args,
        refused: bool = false,
        /// What a trait goal that fails is called.
        code: []const u8 = "E0277",
        /// The impl that holds the item. It exists, whatever a more special one would say.
        header: Term = .err,
        within: Def = .none,
        /// Whether the clauses of an impl are read, which decide whether it gives its items at all.
        giving: bool = false,
        /// Whether the signature of the owner is still being made: what it implies cannot be read yet.
        signature_pending: bool = false,
        /// Whether a proof holds only for some lifetimes.
        owes: bool = false,
        /// Whether a `[const]` bound asks for a const impl: only a const impl owes those.
        conditional: bool = false,
        seen: std.AutoHashMapUnmanaged(Term, void) = .empty,
        /// What the bounds in scope imply. Each goal of an item has a table of its own, and all have these bounds.
        bounds: @FieldType(infer.Table, "bounds") = .{},

        fn item(c: *Self) !void {
            const q = c.q;
            const d = c.owner;
            switch (q.kind(d)) {
                .struct_,
                .union_,
                .enum_,
                .impl,
                .trait,
                .fn_,
                .assoc_fn,
                .const_,
                .assoc_const,
                .static,
                .opaque_type,
                .trait_alias,
                => {},
                .type_alias, .assoc_type => if (for ((try q.generics(d)).own) |p| {
                    if (p.sort == .const_) break false;
                } else true) return,
                else => return,
            }
            var local: ty.Types.Local = undefined;
            try local.init(c.a);
            c.ts = .{ .global = q.types.global, .local = &local };
            if (q.kind(d) == .impl) {
                if ((try q.impl(d)).trait) |tr| {
                    // Nobody relies on what a negative impl names.
                    if (tr.polarity == .negative) return;
                }
            }
            try c.enter(d);
            for ((try q.generics(d)).own) |p| if (p.sort == .const_) try c.parameter(p);
            // What an alias names is judged where it is used.
            if (q.kind(d) == .type_alias or q.kind(d) == .assoc_type) return;
            c.giving = q.kind(d) == .impl;
            for (try q.predicates(d)) |p| try c.clause(p);
            c.giving = false;
            var bare: std.ArrayList(Term) = .empty;
            try @import("bounds.zig").unbounded(q, d, &bare, c.a);
            for (bare.items) |t| try c.type_(try fold.eraseFree(c.ts, t));
            switch (q.kind(d)) {
                .struct_, .union_, .enum_ => try c.fields(),
                .impl => try c.implementation(),
                .trait => try c.defaults(),
                .trait_alias => {},
                .fn_, .assoc_fn => try c.function(),
                .opaque_type => for (try q.itemBounds(d)) |p| try c.predicate(p),
                .const_, .assoc_const, .static => {
                    const t = try fold.eraseFree(c.ts, try q.typeOf(d));
                    try c.type_(t);
                    // A trait may leave the value, and with it the size, to its impls.
                    // Another language declares and shares a foreign static, and its type may be foreign as well.
                    const foreign = if (q.parent(d)) |owner| q.kind(owner) == .foreign_mod else false;
                    if (foreign and c.ts.tag(t) == .foreign) return;
                    if (q.kind(d) != .assoc_const or q.node(d).item_const.value != .none) try c.require(.sized, t);
                    if (!foreign and q.node(d) == .item_static) {
                        if (!q.node(d).item_static.flags.is_mut and !hasAttribute(q, d, .thread_local)) {
                            try c.require(.sync, t);
                        }
                    }
                },
                else => unreachable,
            }
        }

        /// The type of a constant parameter: which types can have one depends on the features of the crate.
        fn parameter(c: *Self, p: query.Generics.Param) !void {
            const q = c.q;
            const at = c.at;
            defer c.at = at;
            c.at = p.def;
            const t = try fold.eraseFree(c.ts, try p.constType(q));
            const flags = c.ts.flags(t);
            // `Self` is the one name in it that can hide a parameter.
            if (flags.has_param and !try q.enables(c.owner, "generic_const_parameter_types")) return c.refuse("E0770");
            const some = (try q.enables(c.owner, "adt_const_params")) or try q.enables(c.owner, "min_adt_const_params");
            if (!some) return switch (c.ts.get(t)) {
                .prim => |x| switch (x) {
                    .str, .never, .f16, .f32, .f64, .f128 => c.refuse("a constant parameter of this type"),
                    .bool, .char, .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => {},
                },
                .arbitrary_int, .err => {},
                else => c.refuse("a constant parameter of this type"),
            };
            const tr = q.lang(.const_param_ty) orelse return;
            if (!try q.enables(c.owner, "unsized_const_params") and unsizes(c.ts, t)) return c.refuse("E0658");
            c.code = "E0741";
            defer c.code = "E0277";
            try c.prove(try c.ts.traitGoal(tr, try c.ts.list(&.{.of(.ty, t)})));
        }

        fn refuse(c: *Self, text: []const u8) !void {
            c.refused = true;
            const err = c.q.report(c.at, .wrong, text);
            if (err != error.Reported) return err;
        }

        fn clauses(c: *Self, d: Def) ![]const ty.Pred {
            if (c.signature_pending and d == c.owner) return @import("bounds.zig").declared(c.q, d);
            return c.q.predicates(d);
        }

        /// What `d` may assume: its clauses, its parents' and, in a trait, `Self: Trait`.
        fn enter(c: *Self, d: Def) !void {
            var list: std.ArrayList(ty.Arg) = .empty;
            var from = d;
            for (0..64) |_| {
                for (try c.clauses(from)) |p| {
                    if (!outlives.is(c.ts, p)) try list.append(c.a, .of(.ty, try fold.eraseFree(c.ts, p)));
                }
                if (c.q.kind(from) == .trait) try list.append(c.a, .of(.ty, try c.ts.make(.{ .is_trait = .{
                    .regions = 0,
                    .trait = from,
                    .args = try fold.erase(c.ts, try c.q.identity(from)),
                    .polarity = .positive,
                    .constness = if ((try c.q.trait(from)).flags.const_) .maybe else .not,
                } })));
                from = c.q.parent(from) orelse break;
                switch (c.q.kind(from)) {
                    .trait, .fn_, .assoc_fn, .opaque_type => {},
                    .impl => if ((try c.q.impl(from)).trait) |tr| {
                        c.within = from;
                        c.header = try c.ts.traitGoal(tr.def, try fold.eraseFree(c.ts, tr.args));
                    },
                    else => break,
                }
            } else return error.PredicateParentDepth;
            c.env = try c.ts.list(list.items);
            c.seen.clearRetainingCapacity();
        }

        fn fields(c: *Self) !void {
            const adt = try c.q.adt(c.owner);
            if (adt.kind == .enum_ and adt.repr.int == null) {
                // Declared values are read from a tag, and without a named type for it there may be none.
                var valued = false;
                var plain = true;
                for (adt.variants) |variant| {
                    valued = valued or variant.discriminant == .explicit;
                    plain = plain and variant.shape == .unit;
                }
                if (valued and !plain) return c.q.fail(c.owner, "E0732");
            }
            for (adt.variants) |variant| {
                for (variant.fields, 0..) |f, i| {
                    c.at = f;
                    const t = try fold.eraseFree(c.ts, try c.q.typeOf(f));
                    try c.type_(t);
                    const last = adt.kind == .struct_ and i + 1 == variant.fields.len;
                    // Dropping a packed field moves it out first.
                    if (!last or (adt.repr.pack != null and try c.mayDrop(t))) try c.require(.sized, t);
                }
            }
        }

        fn mayDrop(c: *Self, t: Term) !bool {
            var table: infer.Table = .init(c.a, c.ts, c.owner.owner());
            table.erased = true;
            var solver = solve.Solver(Q).init(c.q, &table, try c.q.memory(), c.env);
            return @import("../types/select.zig").needsDrop(&solver, t) catch |err| switch (err) {
                error.NonConcreteDropType, error.UnnormalizedDropType => true,
                else => err,
            };
        }

        fn function(c: *Self) !void {
            const s = try c.q.signature(c.owner);
            const regions = try c.a.alloc(ty.Arg, s.regions);
            @memset(regions, .of(.region, .re_erased));
            const sig = c.ts.get(try fold.eraseFree(c.ts, try fold.open(c.ts, s.sig, try c.ts.list(regions)))).sig;
            const tys = c.ts.items(sig.tys);
            for (tys) |t| try c.type_(t.term());
            if (s.has_self) {
                const from = c.q.types.items(c.q.types.field(s.sig, .sig, .tys))[0].term();
                const own_clauses = try c.clauses(c.owner);
                if (try @import("receiver.zig").refused(
                    c.q,
                    c.a,
                    c.ts,
                    c.env,
                    own_clauses,
                    c.owner,
                    from,
                )) |code| {
                    c.refused = true;
                    const err = c.q.report(c.at, .wrong, code);
                    if (err != error.Reported) return err;
                }
            }
            const foreign = if (c.q.parent(c.owner)) |p| c.q.kind(p) == .foreign_mod else false;
            const body = c.q.node(c.owner).item_fn.body != .none;
            // Without a body nothing passes the values yet.
            if (body and !try c.q.enables(c.owner, "unsized_fn_params")) {
                for (tys[0 .. tys.len - 1]) |t| try c.require(.sized, t.term());
            }
            const output = tys[tys.len - 1].term();
            if (body and c.ts.tag(output) == .dynamic) {
                c.refused = true;
                const err = c.q.report(c.at, .wrong, "E0746");
                if (err != error.Reported) return err;
            } else if (body or foreign) try c.require(.sized, output);
        }

        fn implementation(c: *Self) !void {
            const q = c.q;
            const imp = try q.impl(c.owner);
            try c.type_(try fold.eraseFree(c.ts, imp.self));
            const tr = imp.trait orelse return;
            const args = try fold.eraseFree(c.ts, tr.args);
            for (c.ts.items(args)) |x| try c.type_(x.term());
            c.conditional = tr.constness != .not;
            c.owes = false;
            const written = try q.predicates(tr.def);
            var goals: Goals = .empty;
            // `predicates` leaves out the implicit size bound, and `superPredicates` has it.
            for ([_][]const ty.Pred{ written, try q.superPredicates(tr.def) }) |preds| {
                for (preds) |p| try c.addGoal(&goals, try fold.substEraseFree(c.ts, p, args));
            }
            try c.proveWithSupertraits(&goals);
            if (c.owes) try c.lasting(c.owner, written, tr.args, null);
            c.conditional = false;
            for ((try q.trait(tr.def)).items) |decl| {
                if (q.kind(decl) != .assoc_type) continue;
                const own = imp.provides(q, decl) orelse continue;
                const count = (try q.generics(decl)).own.len;
                if (count != (try q.generics(own)).own.len) continue;
                try c.enter(own);
                c.at = own;
                const identity = c.ts.items(try fold.eraseFree(c.ts, try q.identity(own)));
                const all = try solve.concat(c.ts, c.ts.items(args), identity[identity.len - count ..]);
                for (try q.predicates(own)) |p| try c.grounded(p, 0);
                // Whoever names the item owes these to the trait, so the impl has to offer it under no fewer.
                for (try q.predicates(decl)) |p| try c.declared(p, all);
                const value = try fold.eraseFree(c.ts, try q.typeOf(own));
                c.owes = false;
                if (try c.ends(value)) try c.associated(decl, all, value);
                if (!c.owes) continue;
                const named = c.ts.items(try q.identity(own));
                const full = try solve.concat(c.ts, c.ts.items(tr.args), named[named.len - count ..]);
                try c.lasting(own, try q.itemBounds(decl), full, .{ .decl = decl, .value = try q.typeOf(own) });
            }
        }

        /// Proves the traits among `preds` once more, for the lifetimes that the impl names.
        fn lasting(
            c: *Self,
            at: Def,
            preds: []const ty.Pred,
            args: Term,
            of: ?struct { decl: Def, value: Term },
        ) !void {
            var list: std.ArrayList(Term) = .empty;
            var swap: ?Value = if (of) |x|
                .{
                    .ts = c.ts,
                    .from = try c.ts.make(.{ .alias = .{ .kind = .projection, .def = x.decl, .args = args } }),
                    .to = x.value,
                }
            else
                null;
            for (preds) |p| {
                if (outlives.is(c.ts, p) or c.ts.tag(p) == .const_has_type) continue;
                const need = try c.unconditional(try fold.subst(c.ts, p, args));
                try list.append(c.a, if (swap) |*w| try w.visit(need) else need);
            }
            const code = try @import("methods.zig").lasting(
                c.q,
                if (c.q.kind(at) == .impl) at else c.q.parent(at).?,
                at,
                list.items,
            ) orelse return;
            c.refused = true;
            const err = c.q.report(c.at, .wrong, code);
            if (err != error.Reported) return err;
        }

        fn defaults(c: *Self) !void {
            for (try c.q.superPredicates(c.owner)) |p| try c.predicate(p);
            for ((try c.q.trait(c.owner)).items) |decl| {
                if (c.q.kind(decl) != .assoc_type) continue;
                try c.enter(decl);
                c.at = decl;
                // What the clauses on its own parameters name is asked of whoever gives those.
                for (try c.q.predicates(decl)) |p| try c.grounded(p, 0);
                for (try c.q.itemBounds(decl)) |p| try c.predicate(p);
                if (c.q.node(decl).item_type.ty == .none) continue;
                try c.associated(
                    decl,
                    try fold.erase(c.ts, try c.q.identity(decl)),
                    try fold.eraseFree(c.ts, try c.q.typeOf(decl)),
                );
            }
        }

        /// Whether the owner is the impl that says what `decl<args>` is. A clause that says `Self: Trait` answers
        /// first.
        fn gives(c: *Self, decl: Def, args: Term) !bool {
            const tr = (try c.q.impl(c.owner)).trait orelse return false;
            // A more special impl can give it instead.
            if (c.q.parent(decl) != tr.def or (try c.q.trait(tr.def)).flags.specialization) return false;
            const front = try query.front(c.q, c.ts, tr.def, args);
            var table: infer.Table = .init(c.a, c.ts, c.owner.owner());
            table.erased = true;
            const own = try fold.eraseFree(
                c.ts,
                try fold.subst(c.ts, tr.args, try @import("../types/solve/specialize.zig").fresh(c.q, c.owner, &table)),
            );
            if (!try @import("../types/relate.zig").eq(&table, own, front)) return false;
            var facts: @import("outlives.zig").Facts = .empty;
            for (c.ts.items(c.env)) |p| try facts.put(c.a, p.term(), {});
            var closed: usize = 0;
            try @import("outlives.zig").supers(c.q, c.ts, c.a, &facts, &closed);
            for (facts.keys()) |p| {
                const k = c.ts.get(p);
                if (k == .is_trait and
                    k.is_trait.polarity == .positive and
                    k.is_trait.trait == tr.def and
                    k.is_trait.args == front)
                {
                    return false;
                }
            }
            return true;
        }

        /// Whether the value of an associated type is a type: one that leads back to itself is none.
        fn ends(c: *Self, value: Term) !bool {
            if (!c.ts.flags(value).has_alias or c.ts.flags(value).has_err) return true;
            var table: infer.Table = .init(c.a, c.ts, c.owner.owner());
            table.erased = true;
            var solver = solve.Solver(Q).init(c.q, &table, try c.q.memory(), c.env);
            var t = value;
            switch ((try solver.normalize(&t)).status) {
                // For a `no` the value names something that breaks a bound, and `associated` says which.
                .yes, .no => return true,
                .overflow => {},
                .ambiguous => if (solver.cycles == 0) return error.GapWellFormedAmbiguous,
            }
            try c.refuse(overflows);
            return false;
        }

        /// `value` stands for `decl<args>`, so it needs what the trait promises about it.
        fn associated(c: *Self, decl: Def, args: Term, value: Term) !void {
            try c.type_(value);
            var swap: Value = .{
                .ts = c.ts,
                .from = try c.ts.make(.{ .alias = .{ .kind = .projection, .def = decl, .args = args } }),
                .to = value,
            };
            var goals: Goals = .empty;
            for (try c.q.itemBounds(decl)) |p| {
                if (outlives.is(c.ts, p)) continue;
                const need = try fold.substEraseFree(c.ts, p, args);
                try c.addGoal(&goals, try swap.visit(need));
            }
            try c.proveWithSupertraits(&goals);
        }

        const Value = struct {
            ts: ty.Types,
            from: Term,
            to: Term,
            depth: u32 = 0,

            pub fn visit(w: *Value, t: Term) fold.Error!Term {
                if (t == w.from) return w.to;
                if (!w.ts.flags(t).has_alias) return t;
                if (w.depth == ty.nesting_limit) return error.FoldOverflow;
                w.depth += 1;
                defer w.depth -= 1;
                return fold.mapChildren(w.ts, t, w);
            }
        };

        /// Inside an impl its own associated types are the ones it writes, however
        /// many more special impls could replace them elsewhere.
        const Own = struct {
            c: *Self,
            solver: *solve.Solver(Q),
            depth: u32 = 0,

            pub fn visit(w: *Own, t: Term) anyerror!Term {
                const c = w.c;
                if (!c.ts.flags(t).has_alias) return t;
                if (w.depth == ty.nesting_limit) return error.FoldOverflow;
                w.depth += 1;
                defer w.depth -= 1;
                const k = c.ts.get(t);
                const header = c.ts.get(c.header).is_trait;
                if (k == .alias and
                    k.alias.kind == .projection and
                    k.alias.args == header.args and
                    c.q.parent(k.alias.def) == header.trait)
                {
                    const own = (try c.q.impl(c.within)).provides(c.q, k.alias.def);
                    if (own) |d| {
                        if (!c.q.node(d).item_type.flags.is_default) return fold.eraseFree(c.ts, try c.q.typeOf(d));
                    } else if (w.solver.inherited(header.trait, header.args, c.within, k.alias.def) catch |err|
                        if (err == error.AmbiguousImpl) null else return err) |from|
                    {
                        if (!c.q.node(from.def).item_type.flags.is_default) {
                            return fold.substEraseFree(c.ts, try c.q.typeOf(from.def), from.args);
                        }
                    }
                }
                return fold.mapChildren(c.ts, t, w);
            }
        };

        /// A clause is assumed, but the types it names are not.
        fn clause(c: *Self, p: Term) !void {
            try c.predicate(p);
            try c.grounded(p, 0);
        }

        /// A clause that names no parameter and binds no lifetime is true or false here and now, whatever the item
        /// assumes. An alias of traits can say such a thing for a clause that does name one.
        fn grounded(c: *Self, p: Term, depth: u32) anyerror!void {
            // Even a closed false condition excludes instances without invalidating the declaration.
            if (c.ts.tag(p) == .const_holds) return;
            if (outlives.is(c.ts, p) or c.ts.tag(p) == .const_has_type) return;
            if (c.ts.tag(p) == .is_trait) {
                const x = c.ts.get(p).is_trait;
                if (c.q.kind(x.trait) == .trait_alias and c.ts.flags(p).outer == 0 and x.regions == 0) {
                    if (depth == 64) return error.PredicateParentDepth;
                    for (try c.q.predicates(x.trait)) |said| {
                        if (!outlives.is(c.ts, said) and c.ts.tag(said) != .const_has_type)
                            try c.grounded(try fold.substEraseFree(c.ts, said, x.args), depth + 1);
                    }
                }
            }
            if (c.ts.flags(p).has_param) return;
            // rustc takes `for<'a> [()]: P` as it is, though nothing in it names `'a`.
            switch (c.ts.get(p)) {
                inline .is_trait, .is_projection => |x| if (x.regions != 0) return,
                else => {},
            }
            var walk: Binds = .{ .ts = c.ts };
            _ = try walk.visit(p);
            if (walk.found or try c.q.enables(c.owner, "trivial_bounds")) return;
            const env, const header = .{ c.env, c.header };
            defer {
                c.env = env;
                c.header = header;
            }
            c.env = .no_args;
            c.header = .err;
            try c.prove(try fold.eraseFree(c.ts, p));
        }

        const Binds = struct {
            ts: ty.Types,
            found: bool = false,

            pub fn visit(w: *Binds, t: Term) anyerror!Term {
                if (w.found or !w.ts.flags(t).has_region) return t;
                if (w.ts.tag(t) == .re_bound) w.found = true;
                return fold.mapChildren(w.ts, t, w);
            }
        };

        fn predicate(c: *Self, p: Term) !void {
            const erased = try fold.eraseFree(c.ts, p);
            switch (c.ts.get(erased)) {
                inline .is_trait, .is_projection => |x, tag| {
                    const items = c.ts.items(x.args);
                    // rustc takes `fn f() -> impl P<N<u8>>` where `N<u8>` breaks a bound of `N`.
                    if (c.q.kind(c.owner) != .opaque_type) for (items) |arg| try c.type_(arg.term());
                    const tr = if (tag == .is_trait)
                        x.trait
                    else
                        c.q.parent(x.def) orelse return error.MissingProjectionParent;
                    const args = try query.front(c.q, c.ts, tr, x.args);
                    for (try c.q.predicates(tr)) |need| try c.declared(need, args);
                    if (tag == .is_projection) {
                        // `T: N<X = <T as N>::X>` says nothing of `X`, and only ever leads back to itself.
                        if (x.term.term() == try c.ts.make(.{ .alias = .{
                            .kind = .projection,
                            .def = x.def,
                            .args = x.args,
                        } })) {
                            return c.refuse(overflows);
                        }
                        try c.type_(x.term.term());
                    }
                },
                .each_field => |x| for (c.ts.items(x.args)) |arg| try c.type_(arg.term()),
                .outlives_ty => |x| try c.type_(x.ty),
                else => {},
            }
        }

        fn type_(c: *Self, t: Term) anyerror!void {
            _ = try c.visit(t);
        }

        pub fn visit(c: *Self, t: Term) anyerror!Term {
            const k = c.ts.get(t);
            switch (k) {
                .prim, .param => return t,
                else => {},
            }
            if ((try c.seen.getOrPut(c.a, t)).found_existing) return t;
            switch (k) {
                .adt => |x| for (try c.q.predicates(x.def)) |p| try c.declared(p, x.args),
                // `check/mod.zig` asks this of a body's types.
                .dynamic => if (Body == void) if (try @import("object.zig").unusable(c.q, c.ts, t)) |trait_def| {
                    c.refused = true;
                    const why: []const u8 = reason: {
                        for ((try c.q.trait(trait_def)).items) |method| {
                            if (c.q.kind(method) != .assoc_fn) continue;
                            for (c.q.children(method)) |child| {
                                if (c.q.kind(child) == .param_impl and c.q.node(child).ty_impl.callback != .none) {
                                    break :reason "E0038 callback";
                                }
                            }
                        }
                        break :reason "E0038";
                    };
                    const err = c.q.report(c.at, .wrong, why);
                    return if (err == error.Reported) t else err;
                },
                inline .slice, .array => |x| try c.require(.sized, x.elem),
                .tuple => |x| {
                    const items = c.ts.items(x.elems);
                    if (items.len > 1) for (items[0 .. items.len - 1]) |e| try c.require(.sized, e.term());
                },
                .alias => |x| {
                    if (Body == void and c.ts.flags(t).outer == 0) {
                        if (c.giving and x.kind == .projection and try c.gives(x.def, x.args)) {
                            try c.refuse(overflows);
                            return t;
                        }
                        if (!try c.ends(t)) return t;
                    }

                    for (try c.q.predicates(x.def)) |p| try c.declared(p, x.args);
                    if (x.kind == .opaque_) if (query.definer(c.q, x.def)) |of| if (c.q.kind(of) == .type_alias)
                        for (try c.q.predicates(of)) |p| try c.declared(p, x.args);
                    // The new goal has a binder of its own, which would catch the lifetime.
                    if (x.kind == .projection and c.ts.flags(x.args).outer == 0) {
                        const tr = c.q.parent(x.def) orelse return error.MissingProjectionParent;
                        const args = try query.front(c.q, c.ts, tr, x.args);
                        try c.prove(try c.ts.traitGoal(tr, args));
                    }
                },
                // It runs under the clauses that hold where it is written.
                inline .fn_def, .closure, .coroutine, .coroutine_closure => |x| if (Body != void) if (c.value)
                    for (c.ts.items(try c.body.clauses(x.def))) |p| try c.declared(p.term(), x.args),
                // A constant's own expression is checked as a body.
                .ct_unevaluated => return t,
                else => {},
            }
            return fold.mapChildren(c.ts, t, c);
        }

        const Goals = std.array_hash_map.Auto(Term, void);

        fn addGoal(c: *Self, goals: *Goals, goal: Term) !void {
            var k = c.ts.get(goal);
            // A supertrait can inherit a binder without using any of its lifetimes.
            switch (k) {
                inline .is_trait, .is_projection => |*p| {
                    if (p.regions != 0 and c.ts.flags(p.args).outer == 0 and
                        (!@hasField(@TypeOf(p.*), "term") or c.ts.flags(p.term.term()).outer == 0))
                    {
                        p.regions = 0;
                        return goals.put(c.a, try c.ts.make(k), {});
                    }
                },
                else => {},
            }
            try goals.put(c.a, goal, {});
        }

        /// Each supertrait has a proof of its own. An impl for whatever implements this very trait would prove the
        /// trait alone, and each would rest on the other for them.
        fn proveWithSupertraits(c: *Self, all: *Goals) !void {
            var i: usize = 0;
            while (i < all.count()) : (i += 1) {
                if (i == bounds.long and try bounds.endless(c.a, c.ts, c.q, all.keys())) return error.BoundOverflow;
                const p = all.keys()[i];
                if (outlives.is(c.ts, p) or c.ts.tag(p) == .const_has_type) continue;
                try c.prove(p);
                const k = c.ts.get(p);
                if (k != .is_trait or k.is_trait.polarity != .positive or c.ts.flags(p).outer != 0) continue;
                for (try c.q.superPredicates(k.is_trait.trait)) |super| if (!outlives.is(c.ts, super))
                    try c.addGoal(all, try fold.eraseFree(c.ts, try bounds.implied(c.ts, k.is_trait, super)));
            }
        }

        fn declared(c: *Self, p: Term, args: Term) !void {
            if (outlives.is(c.ts, p) or c.ts.tag(p) == .const_has_type) return;
            try c.prove(try fold.substEraseFree(c.ts, p, args));
        }

        fn require(c: *Self, comptime lang: query.LangItem, t: Term) !void {
            if (c.ts.flags(t).outer != 0) return;
            const tr = c.q.lang(lang) orelse return;
            try c.prove(try c.ts.traitGoal(tr, try c.ts.list(&.{.of(.ty, t)})));
        }

        fn unconditional(c: *Self, goal: Term) !Term {
            var k = c.ts.get(goal);
            if (c.conditional or k != .is_trait or k.is_trait.constness != .maybe) return goal;
            k.is_trait.constness = .not;
            return c.ts.make(k);
        }

        fn prove(c: *Self, input: Term) !void {
            var goal = try c.unconditional(input);
            const flags = c.ts.flags(goal);
            // A lifetime bound further out is chosen by whoever uses the type.
            if (flags.outer != 0 or flags.has_err) return;
            if (goal == c.header) return;
            // The commonest question: an array has a size whatever its length is.
            if (c.ts.get(goal) == .is_trait and c.ts.field(goal, .is_trait, .trait) == c.q.lang(.sized)) {
                switch (c.ts.get(c.ts.items(c.ts.field(goal, .is_trait, .args))[0].term())) {
                    .prim => |p| if (p != .str) return,
                    .ref, .ptr, .array, .fn_ptr, .arbitrary_int => return,
                    else => {},
                }
            }
            for (c.ts.items(c.env)) |fact| if (fact.term() == goal) return;
            var fresh: infer.Table = undefined;
            if (Body == void) {
                fresh = .init(c.a, c.ts, c.owner.owner());
                fresh.erased = true;
                fresh.bounds = c.bounds;
            }
            defer if (Body == void) {
                c.bounds = fresh.bounds;
            };
            const table = if (Body == void) &fresh else &c.body.table;
            var solver = solve.Solver(Q).init(c.q, table, if (Body == void) try c.q.memory() else c.body.cache, c.env);
            // A bound compares its value as written, and an impl can write it another way.
            var k = c.ts.get(goal);
            if (k == .is_projection and k.is_projection.regions == 0) {
                var value = k.is_projection.term.term();
                if ((try solver.normalize(&value)).status == .yes) {
                    k.is_projection.term = .of(k.is_projection.term.sort, value);
                    goal = try c.ts.make(k);
                }
            }
            var answer = try solver.prove(goal);
            if (answer.status == .ambiguous and c.within != Def.none) {
                var own: Own = .{ .c = c, .solver = &solver };
                const settled = try own.visit(goal);
                if (settled != goal) answer = try solver.prove(settled);
            }
            if (Body == void and answer.status == .yes) c.owes = c.owes or for (table.owed.items) |o| {
                if (!o.open) break true;
            } else false;
            if (answer.status == .no and try unexpanded(c.q, c.ts, answer.failed orelse goal)) {
                return error.GapUnexpandedMacro;
            }
            if (Body != void) switch (answer.status) {
                .yes => return,
                .no => {
                    const failed: Term = answer.failed orelse .err;
                    if (failed != Term.err and c.ts.tag(failed) == .is_projection) {
                        if (c.value) return c.body.fault(c.body.b.value, .projection_mismatch, failed, .err);
                        return c.body.report(c.body.b.ty_nodes[c.node], .projection_mismatch, failed, .err);
                    }
                    if (c.value) return c.body.fault(c.body.b.value, .unsatisfied_bound, goal, failed);
                    return c.body.report(c.body.b.ty_nodes[c.node], .unsatisfied_bound, goal, failed);
                },
                .ambiguous => return error.GapWellFormedAmbiguous,
                .overflow => return error.ObligationOverflow,
            };
            const text = switch (answer.status) {
                .yes => return,
                .no => switch (c.ts.tag(answer.failed orelse goal)) {
                    .is_projection => "E0271",
                    else => c.code,
                },
                // Nothing here is unknown, so only a goal that rests on itself is left without an answer.
                .ambiguous => if (solver.cycles != 0) overflows else return error.GapWellFormedAmbiguous,
                .overflow => overflows,
            };
            try c.refuse(text);
        }
    };
}
