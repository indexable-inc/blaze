//! Whether `dyn Trait` can exist: a caller that knows only the vtable must be able to use all of the
//! trait, but for the items that `where Self: Sized` keeps from it.
const std = @import("std");
const query = @import("../types/query.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const infer = @import("../types/infer.zig");
const solve = @import("../types/solve/root.zig");
const outlives = @import("../types/outlives.zig");
const Def = @import("../ids.zig").Def;
const Error = query.Error;
const Term = ty.Term;

pub fn compatible(q: anytype, d: Def) Error!bool {
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    var local: ty.Types.Local = undefined;
    try local.init(arena.allocator());
    var c: Judge(@TypeOf(q)) = .{
        .q = q,
        .a = arena.allocator(),
        .ts = .{ .global = q.types.global, .local = &local },
        .trait = d,
    };
    return !(c.violates() catch |err| return @import("coherence.zig").propagate(q, d, err));
}

/// The associated types whose values `dyn d` has to say, as projections in d's own parameters: those of d and of what
/// it extends, but for `where Self: Sized` and for those that a supertrait bound gives a value which does not depend on
/// Self.
pub fn valueless(q: anytype, d: Def) Error![]const Term {
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    var c: Judge(@TypeOf(q)) = .{ .q = q, .a = arena.allocator(), .ts = q.types, .trait = d };
    return q.a.dupe(Term, c.asked() catch |err| return @import("coherence.zig").propagate(q, d, err));
}

/// The first trait in the object types of `t` that has none. `seen` holds what is known to be fine.
pub fn refused(
    q: anytype,
    a: std.mem.Allocator,
    ts: ty.Types,
    t: Term,
    seen: *std.AutoHashMapUnmanaged(Term, void),
) anyerror!?Def {
    var w: struct {
        q: @TypeOf(q),
        a: std.mem.Allocator,
        ts: ty.Types,
        seen: *std.AutoHashMapUnmanaged(Term, void),
        found: ?Def = null,

        pub fn visit(w: *@This(), x: Term) anyerror!Term {
            const k = w.ts.get(x);
            if (w.found != null or k == .prim or k == .param or (try w.seen.getOrPut(w.a, x)).found_existing) return x;
            if (k == .dynamic) {
                if (try unusable(w.q, w.ts, x)) |d| {
                    w.found = d;
                    return x;
                }
            }
            return fold.mapChildren(w.ts, x, w);
        }
    } = .{ .q = q, .a = a, .ts = ts, .seen = seen };
    _ = try w.visit(t);
    return w.found;
}

/// The trait of the object type `t` that rules it out.
pub fn unusable(q: anytype, ts: ty.Types, t: Term) Error!?Def {
    for (ts.items(ts.field(t, .dynamic, .preds))) |p| switch (ts.get(p.term())) {
        .exists_trait => |x| if (!try q.objectSafe(x.trait)) return x.trait,
        else => {},
    };
    return null;
}

fn Judge(comptime Q: type) type {
    return struct {
        const C = @This();
        const Ref = struct { def: Def, args: Term };
        q: Q,
        a: std.mem.Allocator,
        ts: ty.Types,
        trait: Def,
        /// The trait and what it extends, in its own parameters.
        above: std.ArrayList(Ref) = .empty,

        fn violates(c: *C) anyerror!bool {
            const q = c.q;
            const d = c.trait;
            const flags = (try q.trait(d)).flags;
            if (flags.no_object) return true;
            if (flags.auto) return false;
            try c.extended();
            for (c.above.items[1..]) |x| {
                if (x.def == q.lang(.sized) or q.kind(x.def) == .trait and !try q.objectSafe(x.def)) return true;
            }
            for ([_][]const ty.Pred{ try q.predicates(d), try q.superPredicates(d) }) |list| {
                for (list) |p| {
                    // An object calls through a vtable, which is never const.
                    if (c.ts.tag(p) == .is_trait) {
                        const x = c.ts.get(p).is_trait;
                        if (x.constness == .const_ and c.ts.items(x.args)[0].term() == try c.self(d)) return true;
                    }
                    // Its own value would then be part of what names the trait.
                    if (try c.arguments(p, false)) return true;
                }
            }
            for ((try q.trait(d)).items) |item| {
                if (try c.sized(item, d)) continue;
                if (switch (q.kind(item)) {
                    .assoc_const => true,
                    .assoc_type => (try q.generics(item)).own.len != 0 or for (try q.itemBounds(item)) |p| {
                        if (try c.arguments(p, true)) break true;
                    } else false,
                    .assoc_fn => try c.method(item),
                    else => return error.GapTraitItem,
                }) return true;
            }
            return false;
        }

        fn extended(c: *C) anyerror!void {
            const q = c.q;
            try c.above.append(c.a, .{ .def = c.trait, .args = try fold.erase(c.ts, try q.identity(c.trait)) });
            var i: usize = 0;
            while (i < c.above.items.len) : (i += 1) {
                if (i == 256) return error.GapSupertraitCount;
                const from = c.above.items[i];
                for (try q.superPredicates(from.def)) |p| {
                    const x = c.ts.get(p);
                    if (x != .is_trait or
                        x.is_trait.polarity == .negative or
                        c.ts.items(x.is_trait.args)[0].term() != try c.self(from.def))
                    {
                        continue;
                    }
                    const next: Ref = .{
                        .def = x.is_trait.trait,
                        .args = try fold.substErase(c.ts, x.is_trait.args, from.args),
                    };
                    for (c.above.items) |known| {
                        if (known.def == next.def and known.args == next.args) break;
                    } else try c.above.append(c.a, next);
                }
            }
        }

        fn asked(c: *C) anyerror![]const Term {
            const q = c.q;
            try c.extended();
            var out: std.array_hash_map.Auto(Term, void) = .empty;
            for (c.above.items) |x| {
                if (q.kind(x.def) == .trait) {
                    for ((try q.trait(x.def)).items) |item| {
                        if (q.kind(item) != .assoc_type or
                            (try q.generics(item)).own.len != 0 or
                            try c.sized(item, x.def))
                        {
                            continue;
                        }
                        try out.put(c.a, try c.value(item, x.args), {});
                    }
                }
            }
            if (out.count() != 0) {
                for (c.above.items) |x| {
                    for (try q.superPredicates(x.def)) |p| switch (c.ts.get(p)) {
                        .is_projection => |v| {
                            if (c.ts.items(v.args)[0].term() != try c.self(x.def)) continue;
                            if (try c.names(try fold.substErase(c.ts, v.term.term(), x.args), false)) continue;
                            _ = out.orderedRemove(try c.value(v.def, try fold.substErase(c.ts, v.args, x.args)));
                        },
                        else => {},
                    };
                }
            }
            return out.keys();
        }

        fn value(c: *C, item: Def, args: Term) !Term {
            return c.ts.make(.{ .alias = .{ .kind = .projection, .def = item, .args = args } });
        }

        fn self(c: *C, d: Def) !Term {
            return c.ts.items(try c.q.identity(d))[0].term();
        }

        /// Whether the clauses of `item`, a member of `of`, say `Self: Sized`, themselves or through a trait that
        /// extends it.
        fn sized(c: *C, item: Def, of: Def) anyerror!bool {
            const lang = c.q.lang(.sized) orelse return false;
            var open: std.ArrayList(Def) = .empty;
            const me = try c.self(of);
            for (try c.q.predicates(item)) |p| switch (c.ts.get(p)) {
                .is_trait => |x| if (x.polarity == .positive and c.ts.items(x.args)[0].term() == me)
                    try open.append(c.a, x.trait),
                else => {},
            };
            var i: usize = 0;
            while (i < open.items.len) : (i += 1) {
                const from = open.items[i];
                if (from == lang) return true;
                if (i == 256) return error.GapSupertraitCount;
                for (try c.q.superPredicates(from)) |p| switch (c.ts.get(p)) {
                    .is_trait => |x| if (x.polarity == .positive and
                        c.ts.items(x.args)[0].term() == try c.self(from) and
                        std.mem.indexOfScalar(Def, open.items, x.trait) == null) try open.append(c.a, x.trait),
                    else => {},
                };
            }
            return false;
        }

        /// Whether a clause names `Self` other than as its subject.
        fn arguments(c: *C, p: Term, projections: bool) anyerror!bool {
            const args = switch (c.ts.get(p)) {
                inline .is_trait, .is_projection => |x| c.ts.items(x.args),
                else => return false,
            };
            if (args.len != 0) for (args[1..]) |arg| if (try c.names(arg.term(), projections)) return true;
            return false;
        }

        fn method(c: *C, item: Def) anyerror!bool {
            const q = c.q;
            const sig = try q.signature(item);
            if (!sig.has_self or sig.suspends()) return true;
            for ((try q.generics(item)).own) |p| if (p.sort != .region) return true;
            const tys = c.ts.items(c.ts.field(sig.sig, .sig, .tys));
            for (tys[1..]) |t| if (try c.names(t.term(), true)) return true;
            const me = try c.self(c.trait);
            for (try q.predicates(item)) |p| {
                if (outlives.is(c.ts, p)) continue;
                const k = c.ts.get(p);
                // The object type itself says which auto traits it has.
                if (k == .is_trait and
                    c.ts.items(k.is_trait.args)[0].term() == me and
                    q.kind(k.is_trait.trait) == .trait and
                    (try q.trait(k.is_trait.trait)).flags.auto)
                {
                    continue;
                }
                if (try c.names(p, true)) return true;
            }
            return !try c.dispatches(item, try fold.eraseFree(c.ts, try fold.erase(c.ts, tys[0].term())), me);
        }

        /// Whether a receiver of an object type can become one of the type behind it.
        fn dispatches(c: *C, item: Def, receiver: Term, me: Term) anyerror!bool {
            if (receiver == me) return true;
            const k = c.ts.get(receiver);
            if (k == .ref) return k.ref.ty == me;
            const unsize = c.q.lang(.unsize) orelse return false;
            const dispatch = c.q.lang(.dispatch_from_dyn) orelse return false;
            const other = try c.ts.make(.{ .param = .{
                .index = @intCast((try c.q.generics(item)).count()),
                .name = .empty,
            } });
            var env: std.ArrayList(ty.Arg) = .empty;
            try env.append(c.a, .of(.ty, try c.trait_(unsize, &.{ .of(.ty, me), .of(.ty, other) })));
            const own = c.ts.items(c.above.items[0].args);
            for ([_]Term{ me, other }) |t| {
                const args = try c.a.dupe(ty.Arg, own);
                args[0] = .of(.ty, t);
                try env.append(c.a, .of(.ty, try c.trait_(c.trait, args)));
            }
            var swap: struct {
                ts: ty.Types,
                from: Term,
                to: Term,

                pub fn visit(w: *@This(), t: Term) anyerror!Term {
                    if (t == w.from) return w.to;
                    if (!w.ts.flags(t).has_param) return t;
                    return fold.mapChildren(w.ts, t, w);
                }
            } = .{ .ts = c.ts, .from = me, .to = other };
            const goal = try c.trait_(dispatch, &.{ .of(.ty, receiver), .of(.ty, try swap.visit(receiver)) });
            var table: infer.Table = .init(c.a, c.ts, c.trait.owner());
            table.erased = true;
            var solver = solve.Solver(Q).init(c.q, &table, try c.q.memory(), try c.ts.list(env.items));
            return switch ((try solver.prove(goal)).status) {
                .yes => true,
                .no => false,
                .ambiguous, .overflow => error.GapReceiverDispatch,
            };
        }

        fn trait_(c: *C, tr: Def, args: []const ty.Arg) !Term {
            return c.ts.traitGoal(tr, try c.ts.list(args));
        }

        /// Whether `t` depends on what `Self` is. With `projections`, an associated type of the trait or of
        /// one that it extends does not: the object type gives its value.
        fn names(c: *C, t: Term, projections: bool) anyerror!bool {
            var w: struct {
                c: *C,
                projections: bool,
                me: Term,
                found: bool = false,

                pub fn visit(w: *@This(), x: Term) anyerror!Term {
                    const ts = w.c.ts;
                    if (w.found) return x;
                    switch (ts.get(x)) {
                        .param => w.found = x == w.me,
                        // Its value is not a part of the type.
                        .ct_unevaluated => return x,
                        .alias => |v| switch (v.kind) {
                            // Every impl has one of its own.
                            .opaque_ => w.found = true,
                            .projection => if (w.projections) {
                                const tr = w.c.q.parent(v.def) orelse return error.MissingProjectionParent;
                                const args = try fold.erase(ts, try query.front(w.c.q, ts, tr, v.args));
                                for (w.c.above.items) |known| if (known.def == tr and known.args == args) return x;
                            },
                            .free, .inherent => {},
                        },
                        else => {},
                    }
                    return if (w.found) x else fold.mapChildren(ts, x, w);
                }
            } = .{ .c = c, .projections = projections, .me = try c.self(c.trait) };
            _ = try w.visit(t);
            return w.found;
        }
    };
}
