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
        known: *IdMap(T, bool),
        /// Goals left. Bounds the walk through types that grow.
        budget: *u32,

        /// Whether `t`, an erased type, has the trait whatever its lifetimes are. The solver proved it for some.
        pub fn holds(s: S, tr: Def, t: T, depth: usize) anyerror!bool {
            return s.anyway(tr, try s.ts.list(&.{.of(.ty, t)}), depth);
        }
        /// The same for any trait and its arguments. One that is not auto needs an impl or a bound.
        fn anyway(s: S, tr: Def, list: T, depth: usize) anyerror!bool {
            if (depth == 64) return false;
            const goal = try s.traitGoal(tr, list);
            const slot = try s.known.getOrPut(s.a, goal);
            // A cycle holds when the rest does.
            if (slot.found_existing) return slot.value_ptr.*;
            slot.value_ptr.* = true;
            if (s.budget.* == 0) return error.GapRegionGoals;
            s.budget.* -= 1;
            const answer = try s.regardless(tr, goal, list, depth + 1);
            try s.known.put(s.a, goal, answer);
            return answer;
        }

        pub fn traitGoal(s: S, tr: Def, list: T) !T {
            return s.ts.make(.{ .is_trait = .{ .trait = tr, .args = list, .regions = 0, .constness = .not, .polarity = .positive } });
        }

        fn regardless(s: S, tr: Def, goal: T, list: T, depth: usize) !bool {
            const t = s.ts.items(list)[0].term();
            const auto = (try s.q.trait(tr)).flags.auto;
            if (!outlives.mentions(s.ts, list)) {
                // Every lifetime below is `'static` or one that a type binds: nothing could change.
                const flags = s.ts.flags(list);
                if (!flags.has_param and !flags.has_alias) return true;
                if (!auto) for (s.ts.items(s.env)) |p| if (try s.says(p.term(), goal, 0)) return true;
            }
            if (!auto) switch (s.ts.get(t)) {
                // No impl is chosen for a projection, only for what it stands for.
                .alias => |v| if (v.kind == .projection) {
                    const known = try s.a.dupe(ty.Arg, s.ts.items(list));
                    known[0] = .of(.ty, try s.value(v, depth) orelse return false);
                    return s.anyway(tr, try s.ts.list(known), depth);
                },
                .dynamic => if (for (s.ts.items(list)[1..]) |arg| {
                    if (outlives.mentions(s.ts, arg.term())) break false;
                } else true) for (try s.object(t)) |p| if (try s.says(p, goal, 0)) return true,
                else => {},
            };
            if (auto) switch (s.ts.get(t)) {
                .prim, .arbitrary_int, .fn_def, .fn_ptr, .param, .dynamic, .foreign, .err => return true,
                .alias => |v| return s.alias(tr, t, v, depth),
                else => {},
            };
            switch (try s.chosen(tr, list, depth)) {
                .impl => return true,
                .refused => return false,
                .none => {},
            }
            if (!auto) return false;
            switch (s.ts.get(t)) {
                .adt => |v| {
                    const info = try s.q.adt(v.def);
                    if (info.flags.phantom_data) return s.each(tr, v.args, depth);
                    for (info.variants) |variant| for (variant.fields) |f| {
                        if (!try s.holds(tr, try fold.erase(s.ts, try fold.subst(s.ts, try s.q.typeOf(f), v.args)), depth)) return false;
                    };
                    return true;
                },
                .tuple => |v| return s.each(tr, v.elems, depth),
                .closure => |v| return s.each(tr, try fold.subst(s.ts, (try s.q.callable(v.def)).captures, v.args), depth),
                .coroutine => |v| return s.each(tr, try fold.subst(s.ts, try s.q.held(v.def), v.args), depth),
                inline .slice, .array => |v| return s.holds(tr, v.elem, depth),
                inline .ref, .ptr, .pattern, .via => |v| return s.holds(tr, v.ty, depth),
                else => return false,
            }
        }

        const Chosen = union(enum) { none, refused, impl: struct { def: Def, args: T } };
        /// The impl for a goal, if it is the same one whatever the lifetimes are.
        fn chosen(s: S, tr: Def, list: T, depth: usize) !Chosen {
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = solve.Solver(Q).init(s.q, s.table, s.cache, s.env);
            solver.ts = s.ts;
            const inst = solver.selectImpl(tr, list) catch |err| return if (err == error.OutOfMemory) err else .refused;
            const found = inst orelse return .none;
            const args = try s.table.resolve(found.args);
            if (s.ts.flags(args).has_infer) return .refused;
            const imp = try s.q.impl(found.def);
            var seen: outlives.Repeats = .{ .ts = s.ts };
            _ = try seen.visit(imp.trait.?.args);
            if (seen.sensitive and outlives.mentions(s.ts, list)) return .refused;
            for (try s.q.predicates(found.def)) |p| switch (s.ts.get(p)) {
                .is_trait => |v| {
                    if (outlives.indifferent(s.q.langOf(v.trait))) continue;
                    const inner = try fold.erase(s.ts, try fold.subst(s.ts, v.args, args));
                    if (v.regions != 0 or !try s.anyway(v.trait, inner, depth)) return .refused;
                },
                // A parameter that only the value fixes takes whatever lifetimes the value has.
                .is_projection => |v| {
                    _ = try seen.visit(v.term.term());
                    if (v.regions != 0 or seen.sensitive and outlives.mentions(s.ts, try fold.subst(s.ts, p, args))) return .refused;
                },
                .const_has_type => {},
                else => return .refused,
            };
            return .{ .impl = .{ .def = found.def, .args = args } };
        }

        fn each(s: S, tr: Def, list: T, depth: usize) !bool {
            for (s.ts.items(list)) |arg| if (arg.sort == .ty and !try s.holds(tr, try fold.erase(s.ts, arg.term()), depth)) return false;
            return true;
        }

        /// A bound that the item declares holds for all of its arguments. One in scope can be about
        /// some lifetimes, unless the type has none.
        fn alias(s: S, tr: Def, t: T, v: @FieldType(ty.Kind, "alias"), depth: usize) !bool {
            if (!outlives.mentions(s.ts, t)) return true;
            const goal = try s.traitGoal(tr, try s.ts.list(&.{.of(.ty, t)}));
            if (v.kind == .projection or v.kind == .opaque_) {
                const args = try query.front(s.q, s.ts, v.def, v.args);
                for (try s.q.itemBounds(v.def)) |p| if (try s.says(try fold.erase(s.ts, try fold.subst(s.ts, p, args)), goal, 0)) return true;
            }
            for (s.ts.items(s.env)) |p| if (p.term() == goal) return false;
            if (v.kind == .projection) return s.holds(tr, try s.value(v, depth) orelse return false, depth);
            if (v.kind != .opaque_) return false;
            const owner = query.definer(s.q, v.def) orelse return false;
            if (s.q.parent(owner)) |p| if (s.q.kind(p) == .trait) return false;
            const args = try query.front(s.q, s.ts, v.def, v.args);
            return s.holds(tr, try fold.erase(s.ts, try fold.subst(s.ts, try s.q.revealed(v.def), args)), depth);
        }

        /// What a projection stands for whatever the lifetimes are, erased.
        fn value(s: S, v: @FieldType(ty.Kind, "alias"), depth: usize) !?T {
            const parent = s.q.parent(v.def) orelse return error.MissingProjectionParent;
            var header = try query.front(s.q, s.ts, parent, v.args);
            const own = s.ts.items(v.args)[s.ts.items(header).len..];
            var self = s.ts.items(header)[0].term();
            if (s.ts.get(self) == .alias) {
                if (depth == 64 or s.ts.get(self).alias.kind != .projection) return null;
                self = try s.value(s.ts.get(self).alias, depth + 1) orelse return null;
                const list = try s.a.dupe(ty.Arg, s.ts.items(header));
                list[0] = .of(.ty, self);
                header = try s.ts.list(list);
            }
            if (s.ts.tag(self) == .dynamic) {
                const args = try solve.concat(s.ts, s.ts.items(header), own);
                for (try s.object(self)) |p| if (s.ts.tag(p) == .is_projection) {
                    const x = s.ts.get(p).is_projection;
                    if (x.def == v.def and x.args == args) return x.term.term();
                };
            }
            const inst = switch (try s.chosen(parent, header, depth)) {
                .impl => |x| x,
                .none, .refused => return null,
            };
            const item = (try s.q.impl(inst.def)).provides(s.q, v.def) orelse return null;
            return try fold.erase(s.ts, try fold.subst(s.ts, try s.q.typeOf(item), try solve.concat(s.ts, s.ts.items(inst.args), own)));
        }
        /// What an object type says of itself, erased.
        fn object(s: S, t: T) ![]const T {
            const v = s.ts.get(t).dynamic;
            const binder = try s.a.alloc(ty.Arg, v.regions);
            @memset(binder, .of(.region, .re_erased));
            const preds = s.ts.items(try fold.open(s.ts, v.preds, try s.ts.list(binder)));
            const out = try s.a.alloc(T, preds.len);
            for (out, preds) |*p, pred| p.* = try fold.erase(s.ts, try bounds.existential(s, t, pred.term(), 0));
            return out;
        }
        /// Whether a declared bound is the goal, itself or through its supertraits.
        fn says(s: S, bound: T, goal: T, depth: usize) !bool {
            if (bound == goal) return true;
            const k = s.ts.get(bound);
            if (depth == 16 or k != .is_trait or k.is_trait.polarity != .positive or k.is_trait.regions != 0) return false;
            if (s.ts.items(k.is_trait.args)[0].term() != s.ts.items(s.ts.get(goal).is_trait.args)[0].term()) return false;
            for (try s.q.superPredicates(k.is_trait.trait)) |sup| if (s.ts.tag(sup) == .is_trait) {
                if (try s.says(try fold.erase(s.ts, try fold.subst(s.ts, sup, k.is_trait.args)), goal, depth + 1)) return true;
            };
            return false;
        }
    };
}
