//! Auto traits whose proof may not look at lifetimes: a body erased them, so what the solver
//! found has to hold for any. An impl for some lifetimes only does not count.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const Def = @import("../../ids.zig").Def;
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const outlives = @import("../../types/outlives.zig");
const query = @import("../../types/query.zig");
const solve = @import("../../types/solve/root.zig");
const bounds = @import("../../types/solve/bounds.zig");
const infer = @import("../../types/infer.zig");
const T = ty.Term;
const max_depth = ty.nesting_limit;
const assert = std.debug.assert;

pub fn Auto(comptime Q: type) type {
    return struct {
        const S = @This();
        a: std.mem.Allocator,
        ts: ty.Types,
        q: Q,
        table: *infer.Table,
        cache: *solve.Cache,
        /// The bounds in scope, erased.
        env: T,
        /// Without and with `formed`.
        known: *[2]IdMap(T, bool),
        /// Goals left. Bounds the walk through types that grow.
        budget: *u32,
        /// Below an opaque type. The body that made it proved its type well formed for the lifetimes
        /// that the type has, which are erased here, so a projection in it has a value.
        formed: bool = false,
        active: ?*const Active = null,
        /// Shallowest active ancestor depth relied on by a provisional `true` in the current proof subtree.
        cycle_depth: ?*usize = null,

        const Active = struct { goal: T, formed: bool, depth: usize, up: ?*const Active };

        fn spend(s: S) !void {
            if (s.budget.* == 0) return error.GapRegionGoals;
            s.budget.* -= 1;
        }

        /// Whether `t`, an erased type, has the trait whatever its lifetimes are. The solver proved it for some.
        pub fn holds(s: S, tr: Def, t: T, depth: usize) anyerror!bool {
            return s.anyway(tr, try s.ts.list(&.{.of(.ty, t)}), depth);
        }

        /// The same for any trait and its arguments. One that is not auto needs an impl or a bound.
        fn anyway(s: S, tr: Def, list: T, depth: usize) anyerror!bool {
            if (depth >= max_depth) return false;
            const goal = try s.ts.traitGoal(tr, list);
            if (s.known[@intFromBool(s.formed)].get(goal)) |cached| return cached;
            var cur = s.active;
            while (cur) |node| : (cur = node.up) {
                if (node.goal == goal and node.formed == s.formed) {
                    // A cycle holds provisionally until its enclosing ancestor finishes.
                    if (s.cycle_depth) |hit| hit.* = @min(hit.*, node.depth);
                    return true;
                }
            }
            try s.spend();
            var child_cycle: usize = std.math.maxInt(usize);
            const frame: Active = .{ .goal = goal, .formed = s.formed, .depth = depth, .up = s.active };
            var next = s;
            next.active = &frame;
            next.cycle_depth = &child_cycle;
            const answer = try next.regardless(tr, goal, list, depth + 1);
            if (!answer) {
                try s.known[@intFromBool(s.formed)].put(s.a, goal, false);
                return false;
            }
            if (child_cycle < depth) {
                if (s.cycle_depth) |hit| hit.* = @min(hit.*, child_cycle);
                return true;
            }
            try s.known[@intFromBool(s.formed)].put(s.a, goal, true);
            return true;
        }

        fn regardless(s: S, tr: Def, written: T, given: T, depth: usize) !bool {
            const auto = (try s.q.trait(tr)).flags.auto;
            const flags = s.ts.flags(given);
            var vague: Vague = .{ .ts = s.ts };
            _ = try vague.visit(given);
            // Every lifetime is `'static` or one that a type binds: nothing could change.
            if (!vague.found and !flags.has_param and !flags.has_alias) return true;
            const kept = try fold.eraseVague(s.ts, given);
            const raw = s.ts.items(kept)[0].term();
            const list = try fold.erase(s.ts, given);
            const goal = try fold.erase(s.ts, written);
            const t = s.ts.items(list)[0].term();
            switch (try s.envCheck(tr, kept, list, goal, auto)) {
                .holds => return true,
                .shadowed => if (auto) return false,
                .none => {},
            }
            if (!auto) {
                const known = try s.settled(given, depth) orelse return false;
                if (known != given) return s.anyway(tr, known, depth);
                const free = for (s.ts.items(list)[1..]) |arg| {
                    if (outlives.mentions(s.ts, arg.term())) break false;
                } else true;
                if (free and s.ts.tag(t) == .dynamic) for (try s.object(t)) |p| if (try s.says(p, goal, 0)) return true;
            }
            if (auto) switch (s.ts.get(t)) {
                .prim, .arbitrary_int, .fn_def, .fn_ptr, .param, .dynamic, .foreign, .err => return true,
                .alias => |v| return s.alias(tr, t, v, s.ts.get(raw).alias.args, depth),
                else => {},
            };
            // An impl is written for what an item stands for: `impl Send for P<&'static u8>` and `P<X::T>`.
            var plain: Plain = .{ .s = s, .depth = depth };
            const plain_list = if (auto) try plain.visit(list) else list;
            if (plain.lost) return false;
            switch (try s.chosen(tr, plain_list, depth, false)) {
                .impl => return true,
                .refused => return false,
                .none => {},
            }
            if (!auto) {
                return s.ts.tag(t) == .alias and try s.declares(s.ts.get(t).alias, goal) or
                    try s.language(tr, list, depth);
            }
            switch (s.ts.get(raw)) {
                .adt => |v| {
                    const info = try s.q.adt(v.def);
                    if (info.flags.phantom_data) return s.each(tr, v.args, depth);
                    for (info.variants) |variant| {
                        for (variant.fields) |f| {
                            if (!try s.holds(
                                tr,
                                try fold.eraseVague(s.ts, try fold.subst(s.ts, try s.q.typeOf(f), v.args)),
                                depth,
                            )) {
                                return false;
                            }
                        }
                    }
                    return true;
                },
                .tuple => |v| return s.each(tr, v.elems, depth),
                inline .closure, .coroutine_closure => |v| return s.each(
                    tr,
                    try fold.subst(s.ts, (try s.q.callable(v.def)).captures, v.args),
                    depth,
                ),
                .coroutine => |v| {
                    // Nobody outside knows the lifetimes of what it keeps.
                    var inside = s;
                    inside.formed = false;
                    return inside.each(tr, try fold.subst(s.ts, try s.q.held(v.def), v.args), depth);
                },
                inline .slice, .array => |v| return s.holds(tr, v.elem, depth),
                inline .ref, .ptr, .pattern => |v| return s.holds(tr, v.ty, depth),
                else => return false,
            }
        }

        /// Whether a term has a lifetime that nobody knows.
        const Vague = struct {
            ts: ty.Types,
            found: bool = false,

            pub fn visit(w: *Vague, t: T) anyerror!T {
                const flags = w.ts.flags(t);
                if (w.found or !flags.has_region and !flags.has_hidden) return t;
                switch (w.ts.tag(t)) {
                    .re_static, .re_bound => return t,
                    .re_erased, .re_param, .re_infer, .re_placeholder => w.found = true,
                    else => w.found = flags.has_hidden,
                }
                return if (w.found) t else fold.mapChildren(w.ts, t, w);
            }
        };

        /// The traits that the language itself gives a type.
        fn language(s: S, tr: Def, list: T, depth: usize) !bool {
            const items = s.ts.items(list);
            const k = s.ts.get(items[0].term());
            switch (s.q.langOf(tr) orelse return false) {
                .fn_once, .fn_mut, .@"fn", .async_fn_once, .async_fn_mut, .async_fn => {
                    const inputs = switch (k) {
                        .fn_ptr => |v| s.ts.items(s.ts.get(v.sig).sig.tys),
                        .fn_def => |v| known: {
                            for (try s.q.predicates(v.def)) |p| if (outlives.is(s.ts, p)) return false;
                            break :known s.ts.items(s.ts.get(try fold.subst(
                                s.ts,
                                (try s.q.signature(v.def)).sig,
                                v.args,
                            )).sig.tys);
                        },
                        inline .closure, .coroutine_closure => |v| known: {
                            const sig = (try s.q.callable(v.def)).signature;
                            break :known s.ts.items(try fold.subst(
                                s.ts,
                                if (sig.regions == 0) s.ts.get(sig.sig).sig.tys else sig.bound,
                                v.args,
                            ));
                        },
                        else => return false,
                    };
                    if (!outlives.mentions(s.ts, items[1].term())) return true;
                    // Arguments with any lifetimes need a parameter for each.
                    var binders: Each = .{ .ts = s.ts };
                    for (inputs[0 .. inputs.len - 1]) |x| _ = try binders.visit(x.term());
                    return !binders.fixed;
                },
                .copy, .clone => switch (k) {
                    .fn_def, .fn_ptr => return true,
                    inline .closure, .coroutine_closure => |v| return s.every(
                        tr,
                        try fold.subst(s.ts, (try s.q.callable(v.def)).captures, v.args),
                        depth,
                    ),
                    .tuple => |v| return s.every(tr, v.elems, depth),
                    else => return false,
                },
                .future_trait, .iterator, .async_iterator => return k == .coroutine,
                else => return false,
            }
        }

        fn every(s: S, tr: Def, list: T, depth: usize) !bool {
            for (s.ts.items(list)) |arg| {
                if (!try s.anyway(tr, try s.ts.list(&.{.of(.ty, try fold.erase(s.ts, arg.term()))}), depth)) {
                    return false;
                }
            }
            return true;
        }

        /// Whether some lifetime in the parameters is not a binder's own, or stands in two places.
        const Each = struct {
            ts: ty.Types,
            seen: std.AutoHashMapUnmanaged(T, void) = .empty,
            fixed: bool = false,

            pub fn visit(w: *Each, t: T) anyerror!T {
                switch (w.ts.tag(t)) {
                    .re_erased, .re_static, .re_param, .re_infer, .re_placeholder => w.fixed = true,
                    .re_bound => if ((try w.seen.getOrPut(w.ts.allocator(), t)).found_existing) {
                        w.fixed = true;
                    },
                    else => return fold.mapChildren(w.ts, t, w),
                }
                return t;
            }
        };

        const Chosen = union(enum) { none, refused, impl: struct { def: Def, args: T } };

        /// The impl for a goal, if it is the same one whatever the lifetimes are.
        fn chosen(s: S, tr: Def, list: T, depth: usize, proven: bool) !Chosen {
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = solve.Solver(Q).init(s.q, s.table, s.cache, s.env);
            solver.ts = s.ts;
            const inst = solver.selectImpl(tr, list) catch |err| return if (err == error.OutOfMemory) err else .refused;
            const found = inst orelse return .none;
            const args = try s.table.resolve(found.args);
            if (s.ts.flags(args).has_infer) return .refused;
            if (proven) return .{ .impl = .{ .def = found.def, .args = args } };
            const imp = try s.q.impl(found.def);
            var seen: outlives.Repeats = .{ .ts = s.ts, .args = s.ts.items(args) };
            _ = try seen.visit(imp.trait.?.args);
            if (seen.sensitive and outlives.mentions(s.ts, list)) return .refused;
            for (try s.q.predicates(found.def)) |p| switch (s.ts.get(p)) {
                .is_trait => |v| {
                    if (outlives.indifferent(s.q.langOf(v.trait))) continue;
                    // What holds whatever the lifetimes are holds for each that a binder names.
                    const inner = try fold.eraseVague(
                        s.ts,
                        try s.unbound(try fold.subst(s.ts, v.args, args), v.regions),
                    );
                    if (!try s.anyway(v.trait, inner, depth)) return .refused;
                },
                // A parameter that only the value fixes takes whatever lifetimes the value has.
                .is_projection => |v| {
                    _ = try seen.visit(v.term.term());
                    // One value for each lifetime of a binder can name none.
                    if (v.regions == 0 and
                        (!seen.sensitive or !outlives.mentions(s.ts, try fold.subst(s.ts, p, args))))
                    {
                        continue;
                    }
                    // The solver found it equal up to lifetimes, so one side without any is enough.
                    var worth: Plain = .{ .s = s, .depth = depth };
                    const term = try worth.visit(try fold.erase(
                        s.ts,
                        try s.unbound(try fold.subst(s.ts, v.term.term(), args), v.regions),
                    ));
                    if (worth.lost or outlives.mentions(s.ts, term)) return .refused;
                },
                .const_has_type, .const_holds => {},
                // A type without lifetimes outlives all of them.
                .outlives_ty => |v| {
                    const x = try fold.subst(s.ts, v.ty, args);
                    const flags = s.ts.flags(x);
                    if (v.regions != 0 or outlives.mentions(s.ts, x)) return .refused;
                    if ((flags.has_param or flags.has_alias) and
                        try outlives.judge(s.ts, s.q, s.env, {}, x, .re_static) != .proved)
                    {
                        return .refused;
                    }
                },
                else => return .refused,
            };
            return .{ .impl = .{ .def = found.def, .args = args } };
        }

        fn unbound(s: S, t: T, regions: u32) !T {
            if (regions == 0) return t;
            const binder = try s.a.alloc(ty.Arg, regions);
            @memset(binder, .of(.region, .re_erased));
            return fold.open(s.ts, t, try s.ts.list(binder));
        }

        fn each(s: S, tr: Def, list: T, depth: usize) !bool {
            for (s.ts.items(list)) |arg| {
                if (arg.sort == .ty and !try s.holds(tr, try fold.eraseVague(s.ts, arg.term()), depth)) return false;
            }
            return true;
        }

        fn declares(s: S, v: @FieldType(ty.Kind, "alias"), goal: T) !bool {
            for (try s.declared(v)) |p| if (try s.says(p, goal, 0)) return true;
            return false;
        }

        /// The bounds that an opaque type or an item declares, erased.
        fn declared(s: S, v: @FieldType(ty.Kind, "alias")) ![]const T {
            if (v.kind != .projection and v.kind != .opaque_) return &.{};
            const args = try query.front(s.q, s.ts, v.def, v.args);
            const list = try s.q.itemBounds(v.def);
            const out = try s.a.alloc(T, list.len);
            for (out, list) |*p, bound| p.* = try fold.erase(s.ts, try fold.subst(s.ts, bound, args));
            return out;
        }

        /// A bound that the item declares holds for all of its arguments. One in scope can be about
        /// some lifetimes, unless the type has none.
        fn alias(s: S, tr: Def, t: T, v: @FieldType(ty.Kind, "alias"), kept_args: ty.List, depth: usize) !bool {
            if (v.kind != .opaque_ and !outlives.mentions(s.ts, t)) return true;
            const goal = try s.ts.traitGoal(tr, try s.ts.list(&.{.of(.ty, t)}));
            if (try s.declares(v, goal)) return true;
            if (v.kind == .projection) return s.holds(tr, try s.value(v, kept_args, depth) orelse return false, depth);
            if (v.kind != .opaque_) return false;
            var inside = s;
            inside.formed = true;
            const owner = query.definer(s.q, v.def) orelse return false;
            const kept = try query.front(s.q, s.ts, v.def, kept_args);
            if (s.q.parent(owner)) |p| {
                if (s.q.kind(p) == .trait) {
                    const args = try query.front(s.q, s.ts, v.def, v.args);
                    const own = try query.front(s.q, s.ts, owner, args);
                    const snap = s.table.snapshot();
                    defer s.table.rollback(snap);
                    var solver = solve.Solver(Q).init(s.q, s.table, s.cache, s.env);
                    solver.ts = s.ts;
                    const from = solver.provider(owner, own) catch |err|
                        return if (err == error.OutOfMemory) err else false;
                    const prov = from orelse return false;
                    const target = if (prov.def == owner)
                        try fold.subst(s.ts, try s.q.revealed(v.def), kept)
                    else blk: {
                        const found = @import("../../types/hidden.zig").find(&solver, owner, v.def, args) catch |err|
                            return if (err == error.OutOfMemory) err else false;
                        const hidden = try s.table.resolve(found orelse return false);
                        if (s.ts.flags(hidden).has_infer) return false;
                        break :blk hidden;
                    };
                    return inside.holds(tr, try fold.eraseVague(s.ts, target), depth);
                }
            }
            return inside.holds(
                tr,
                try fold.eraseVague(s.ts, try fold.subst(s.ts, try s.q.revealed(v.def), kept)),
                depth,
            );
        }

        /// Whether a bound in scope for any lifetimes gives an item without its value: `for<'a> &'a mut T: Tr<'a>`.
        /// Such a bound hides every impl, so the item stands for itself.
        fn rigid(s: S, v: @FieldType(ty.Kind, "alias")) !bool {
            const parent = s.q.parent(v.def) orelse return error.MissingProjectionParent;
            const goal = try s.ts.traitGoal(parent, try fold.erase(s.ts, try query.front(s.q, s.ts, parent, v.args)));
            var found = false;
            for (s.ts.items(s.env)) |p| switch (s.ts.get(p.term())) {
                .is_trait => |x| if (!found and x.regions != 0 and x.polarity == .positive) {
                    found = try s.says(
                        try s.ts.traitGoal(x.trait, try fold.erase(s.ts, try s.unbound(x.args, x.regions))),
                        goal,
                        0,
                    );
                },
                .is_projection => |x| if (x.def == v.def) return false,
                else => {},
            };
            return found;
        }

        /// What a projection stands for whatever the lifetimes are, erased.
        fn value(s: S, v: @FieldType(ty.Kind, "alias"), kept_args: ty.List, depth: usize) anyerror!?T {
            const parent = s.q.parent(v.def) orelse return error.MissingProjectionParent;
            const front = try query.front(s.q, s.ts, parent, v.args);
            const own = s.ts.items(v.args)[s.ts.items(front).len..];
            const header = try s.settled(front, depth) orelse return null;
            const self = s.ts.items(header)[0].term();
            // An object, an opaque type or an item states it itself, for all of its lifetimes.
            const stated: []const T = switch (s.ts.get(self)) {
                .dynamic => try s.object(self),
                .alias => |of| try s.declared(of),
                else => &.{},
            };
            const args = try solve.concat(s.ts, s.ts.items(header), own);
            for (stated) |p| {
                if (s.ts.tag(p) == .is_projection) {
                    const x = s.ts.get(p).is_projection;
                    if (x.def == v.def and x.args == args) return x.term.term();
                }
            }
            const self_proj = try s.ts.make(.{ .alias = .{ .kind = v.kind, .def = v.def, .args = args } });
            switch (try s.envProjection(v.def, args, kept_args, self_proj)) {
                .found => |val| return val,
                .shadowed => return null,
                .none => {},
            }
            const inst = switch (try s.chosen(parent, header, depth, s.formed)) {
                .impl => |x| x,
                .refused => return null,
                .none => {
                    // Without a lifetime a bound in scope can be about no others.
                    if (!s.formed and outlives.mentions(s.ts, header) and !try s.language(parent, header, depth)) {
                        return null;
                    }
                    var out = try s.ts.make(.{ .alias = .{ .kind = v.kind, .def = v.def, .args = args } });
                    const before = out;
                    const snap = s.table.snapshot();
                    defer s.table.rollback(snap);
                    var solver = solve.Solver(Q).init(s.q, s.table, s.cache, s.env);
                    solver.ts = s.ts;
                    const r = solver.normalize(&out) catch |err| return if (err == error.OutOfMemory) err else null;
                    out = try s.table.resolve(out);
                    return if (r.status != .yes or out == before or s.ts.flags(out).has_infer)
                        null
                    else
                        try fold.erase(s.ts, out);
                },
            };
            const item = (try s.q.impl(inst.def)).provides(s.q, v.def) orelse return null;
            return try fold.erase(
                s.ts,
                try fold.subst(s.ts, try s.q.typeOf(item), try solve.concat(s.ts, s.ts.items(inst.args), own)),
            );
        }

        /// The arguments of a trait with what each projection stands for: no impl is chosen for the
        /// projection. Null if that depends on lifetimes.
        fn settled(s: S, list: T, depth: usize) anyerror!?T {
            if (!s.ts.flags(list).has_alias) return list;
            // An impl can be for one length: `impl Array for [T; 8]`.
            var valued: Valued = .{ .q = s.q, .ts = s.ts };
            const args = try s.a.dupe(
                ty.Arg,
                s.ts.items(if (s.ts.flags(list).has_unevaluated) try valued.visit(list) else list),
            );
            for (args, 0..) |*arg, i| {
                const k = s.ts.get(try fold.erase(s.ts, arg.term()));
                if (k != .alias or k.alias.kind != .projection) continue;
                if (depth >= max_depth) return null;
                // A bound in scope can be about the projection itself.
                var x = try s.value(k.alias, k.alias.args, depth + 1) orelse if (i == 0) return null else continue;
                // The item can stand for one of another type.
                for (depth + 1..max_depth) |below| {
                    try s.spend();
                    const next = s.ts.get(x);
                    if (next != .alias or next.alias.kind != .projection) break;
                    const y = try s.value(next.alias, next.alias.args, below) orelse break;
                    if (y == x) break;
                    x = y;
                }
                arg.* = .of(.ty, x);
            }
            return try s.ts.list(args);
        }

        const Plain = struct {
            s: S,
            depth: usize,
            /// What some projection stands for depends on lifetimes.
            lost: bool = false,
            seen: IdMap(T, T) = .empty,

            pub fn visit(w: *Plain, t: T) anyerror!T {
                const ts = w.s.ts;
                if (w.lost or !ts.flags(t).has_alias) return t;
                if (w.seen.get(t)) |known| return known;
                try w.s.spend();
                const k = ts.get(t);
                if (k != .alias or k.alias.kind != .projection) {
                    const out = try fold.mapChildren(ts, t, w);
                    if (!w.lost) try w.seen.put(w.s.a, t, out);
                    return out;
                }
                if (w.depth < max_depth) {
                    if (try w.s.value(k.alias, k.alias.args, w.depth + 1)) |x| {
                        if (x != t) {
                            // The item can stand for one of another type.
                            w.depth += 1;
                            defer w.depth -= 1;
                            const out = try w.visit(x);
                            if (!w.lost) try w.seen.put(w.s.a, t, out);
                            return out;
                        }
                    }
                }
                // The item of a generic type stands for itself.
                var item = k.alias;
                var self = ts.items(item.args)[0].term();
                while (ts.tag(self) == .alias and ts.get(self).alias.kind == .projection) {
                    item = ts.get(self).alias;
                    self = ts.items(item.args)[0].term();
                }
                w.lost = ts.tag(self) != .param and outlives.mentions(ts, t) and !try w.s.rigid(item);
                if (!w.lost) try w.seen.put(w.s.a, t, t);
                return t;
            }
        };
        const Valued = struct {
            q: Q,
            ts: ty.Types,

            pub fn visit(w: *Valued, t: T) anyerror!T {
                if (!w.ts.flags(t).has_unevaluated) return t;
                if (w.ts.tag(t) != .ct_unevaluated) return fold.mapChildren(w.ts, t, w);
                return try @import("../../types/solve/constant.zig").value(w.q, t, w.ts) orelse t;
            }
        };

        /// What an object type says of itself, erased.
        fn object(s: S, t: T) ![]const T {
            const v = s.ts.get(t).dynamic;
            const preds = s.ts.items(try s.unbound(v.preds, v.regions));
            const out = try s.a.alloc(T, preds.len);
            for (out, preds) |*p, pred| p.* = try fold.erase(s.ts, try bounds.existential(s, t, pred.term(), 0));
            return out;
        }

        const Binding = enum(u2) { none, static, erased };

        /// Matches an env predicate's arguments (under `regions` universally quantified lifetimes)
        /// against target `eraseVague` arguments. Fixed free lifetimes in `pat` (`.re_erased`) never
        /// match; each bound lifetime matches `.re_static` (repeatable) or `.re_erased` (at most once).
        const Cover = struct {
            ts: ty.Types,
            bindings: []Binding,

            fn bindRegion(slot: *Binding, tag: ty.Tag) bool {
                return switch (tag) {
                    .re_static => if (slot.* == .erased) false else blk: {
                        slot.* = .static;
                        break :blk true;
                    },
                    .re_erased => if (slot.* != .none) false else blk: {
                        slot.* = .erased;
                        break :blk true;
                    },
                    else => false,
                };
            }

            fn match(w: *Cover, pat: T, val: T, binder_depth: u32, nest: usize) bool {
                assert(w.bindings.len <= bounds.max_binder_regions);
                if (nest >= ty.nesting_limit) return false;
                const pf = w.ts.flags(pat);
                if (pat == val and !pf.has_hidden and pf.outer <= binder_depth) return true;
                switch (w.ts.get(pat)) {
                    .re_bound => |b| {
                        if (b.depth < binder_depth) return pat == val;
                        if (b.depth != binder_depth or b.index >= w.bindings.len) return false;
                        return bindRegion(&w.bindings[b.index], w.ts.tag(val));
                    },
                    .re_static => return val == T.re_static,
                    .re_erased, .re_param, .re_infer, .re_placeholder => return false,
                    else => {},
                }
                const pw = w.ts.words(pat);
                const vw = w.ts.words(val);
                if (!ty.alike(pw, vw)) return false;
                const next_depth = binder_depth + @intFromBool(ty.Types.binds(ty.tagOf(pw[0])));
                var places = ty.Places.of(pw);
                while (places.next()) |at| {
                    if (!w.match(ty.named(pw[at]), ty.named(vw[at]), next_depth, nest + 1)) return false;
                }
                return true;
            }
        };

        fn coversArgs(s: S, regions: u32, pat: T, val: T) bool {
            assert(s.ts.tag(pat) == .list);
            assert(s.ts.tag(val) == .list);
            if (regions > bounds.max_binder_regions) return false;
            var buf: [bounds.max_binder_regions]Binding = undefined;
            const bindings = buf[0..regions];
            @memset(bindings, .none);
            var cover: Cover = .{ .ts = s.ts, .bindings = bindings };
            return cover.match(pat, val, 0, 0);
        }

        const EnvMatch = enum { none, shadowed, holds };

        /// Deduplicated supertrait closure of `s.env`. Null if binder or bound limits were hit.
        fn envClosure(s: S, want_proj: bool) !?[]const T {
            var set: std.array_hash_map.Auto(T, void) = .empty;
            const initial = s.ts.items(s.env);
            for (initial) |p| try set.put(s.a, p.term(), {});
            var i: usize = 0;
            while (i < set.count()) : (i += 1) {
                if (i == bounds.long and try bounds.endless(s.a, s.ts, s.q, initial)) return null;
                const pred = set.keys()[i];
                const k = s.ts.get(pred);
                if (k != .is_trait or k.is_trait.polarity != .positive) continue;
                const p = k.is_trait;
                for (try s.q.superPredicates(p.trait)) |sup| {
                    const sk = s.ts.get(sup);
                    if (sk == .is_trait) {
                        if (outlives.indifferent(s.q.langOf(sk.is_trait.trait))) continue;
                    } else if (!want_proj or sk != .is_projection) {
                        continue;
                    }
                    if (s.budget.* == 0) return error.GapRegionGoals;
                    s.budget.* -= 1;
                    const next = bounds.implied(s.ts, p, sup) catch |err| switch (err) {
                        error.BinderOverflow => return null,
                        else => return err,
                    };
                    try set.put(s.a, next, {});
                }
            }
            return set.keys();
        }

        /// Whether the erased solver can prove `goal` from `s.env` alone (ignoring item/object bounds).
        pub fn envShadows(s: S, goal: T) !bool {
            if (s.env == T.no_args) return false;
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = solve.Solver(Q).init(s.q, s.table, s.cache, s.env);
            solver.ts = s.ts;
            const found = bounds.search(&solver, goal, .unit) catch |err| switch (err) {
                error.OutOfMemory => return err,
                else => return true,
            };
            return found != null;
        }

        fn envCheck(s: S, tr: Def, kept: T, list: T, goal: T, auto: bool) !EnvMatch {
            assert(s.ts.tag(kept) == .list);
            assert(s.ts.tag(list) == .list);
            if (s.env == T.no_args) return .none;
            // Fast path: direct bound in scope avoids allocating the supertrait closure.
            for (s.ts.items(s.env)) |item| {
                const k = s.ts.get(item.term());
                if (k == .is_trait and
                    k.is_trait.polarity == .positive and
                    k.is_trait.trait == tr and
                    s.coversArgs(k.is_trait.regions, k.is_trait.args, kept))
                {
                    return .holds;
                }
            }
            const preds = try s.envClosure(false) orelse return if (auto) .shadowed else .none;
            var direct_shadow = false;
            for (preds) |pred| {
                const k = s.ts.get(pred);
                if (k != .is_trait or k.is_trait.polarity != .positive or k.is_trait.trait != tr) continue;
                if (s.coversArgs(k.is_trait.regions, k.is_trait.args, kept)) return .holds;
                if (auto and try fold.erase(s.ts, try s.unbound(k.is_trait.args, k.is_trait.regions)) == list) {
                    direct_shadow = true;
                }
            }
            if (direct_shadow) return .shadowed;
            // For non-alias types, check solver env matching so a lifetime-specific bound written
            // through an associated type cannot be bypassed by structural decomposition. Aliases
            // normalize through `alias` -> `value` -> `envProjection` instead.
            const self = s.ts.items(list)[0].term();
            if (auto and s.ts.tag(self) != .alias and outlives.mentions(s.ts, list) and try s.envShadows(goal)) {
                return .shadowed;
            }
            return .none;
        }

        const EnvProj = union(enum) { none, shadowed, found: T };

        fn envProjection(s: S, def: Def, args: T, kept_args: T, self_proj: T) !EnvProj {
            assert(s.ts.tag(args) == .list);
            assert(s.ts.tag(kept_args) == .list);
            if (s.env == T.no_args) return .none;
            const preds = try s.envClosure(true) orelse return if (outlives.mentions(s.ts, args)) .shadowed else .none;
            for (preds) |pred| {
                if (s.ts.tag(pred) != .is_projection) continue;
                const p = s.ts.get(pred).is_projection;
                if (p.def != def or p.term.sort != .ty) continue;
                const covered = s.coversArgs(p.regions, p.args, args) or
                    (kept_args != args and s.coversArgs(p.regions, p.args, kept_args));
                if (!covered) continue;
                const val = try fold.erase(s.ts, try s.unbound(p.term.term(), p.regions));
                if (val != self_proj) return .{ .found = val };
            }
            if (outlives.mentions(s.ts, args)) {
                const snap = s.table.snapshot();
                defer s.table.rollback(snap);
                const probe = try s.ts.make(.{ .is_projection = .{
                    .regions = 0,
                    .def = def,
                    .args = args,
                    .term = .of(.ty, try s.table.fresh(.ty, .general)),
                } });
                var solver = solve.Solver(Q).init(s.q, s.table, s.cache, s.env);
                solver.ts = s.ts;
                const found = bounds.search(&solver, probe, .unit) catch |err| switch (err) {
                    error.OutOfMemory => return err,
                    else => return .shadowed,
                };
                if (found != null) return .shadowed;
            }
            return .none;
        }

        /// Whether a declared bound is the goal, itself or through its supertraits.
        fn says(s: S, bound: T, goal: T, depth: usize) !bool {
            if (bound == goal) return true;
            const k = s.ts.get(bound);
            if (depth == 16 or k != .is_trait or k.is_trait.polarity != .positive or k.is_trait.regions != 0) {
                return false;
            }
            if (s.ts.items(k.is_trait.args)[0].term() != s.ts.items(s.ts.get(goal).is_trait.args)[0].term()) {
                return false;
            }
            for (try s.q.superPredicates(k.is_trait.trait)) |sup| {
                if (s.ts.tag(sup) == .is_trait) {
                    if (try s.says(try fold.erase(s.ts, try fold.subst(s.ts, sup, k.is_trait.args)), goal, depth + 1)) {
                        return true;
                    }
                }
            }
            return false;
        }
    };
}
