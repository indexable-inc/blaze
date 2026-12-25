//! Explicit impls, including negative ones, take precedence.
const ty = @import("../ty.zig");
const fold = @import("../fold.zig");
const relate = @import("../relate.zig");
const query = @import("../query.zig");
const Def = @import("../../ids.zig").Def;
const Term = ty.Term;
const Result = @import("root.zig").Result;
const overflow = @import("root.zig").overflow;
const nesting = @import("../../nesting.zig");
const yes: Result = .{ .status = .yes };
const maybe: Result = .{ .status = .ambiguous };

fn check(ok: bool, goal: Term) Result {
    return if (ok) yes else .{ .status = .no, .failed = goal };
}

pub fn evaluate(solver: anytype, goal: Term) anyerror!?Result {
    const predicate = solver.ts.get(goal);
    const trait_def = switch (predicate) {
        .is_trait => |x| if (x.polarity == .positive) x.trait else return null,
        .is_projection => |x| solver.q.parent(x.def) orelse return null,
        else => return null,
    };
    const proj = predicate == .is_projection;
    const args = solver.ts.items(if (proj) predicate.is_projection.args else predicate.is_trait.args);
    if (args.len == 0 or args[0].sort != .ty) return error.InvalidTraitArguments;
    const self_type = solver.table.shallow(args[0].term());
    const self_kind = solver.ts.get(self_type);
    const lang = solver.q.langOf(trait_def);
    if (self_kind == .infer and
        self_kind.infer.kind == .general and
        lang != .pointee_sized and
        lang != .destruct and
        lang != .pointee_trait and
        lang != .discriminant_kind)
    {
        return maybe;
    }
    if (!proj and predicate.is_trait.constness != .not) {
        if (lang == .destruct) {
            return constDestruct(solver, trait_def, self_type, self_kind, predicate.is_trait.constness);
        }
        // Non-const impls cannot supply a const candidate. Only compiler
        // generated impls remain after the explicit impl search.
        if (lang == .clone) switch (self_kind) {
            .tuple, .closure, .coroutine_closure, .fn_ptr, .fn_def, .pattern => return error.ConstBuiltinClone,
            .infer => return maybe,
            else => return null,
        };
        if (lang != .@"fn" and lang != .fn_once and lang != .fn_mut) return null;
        switch (self_kind) {
            .fn_def => {},
            .closure => |c| if ((try solver.closure(c.def)).signature.constness != .const_) return null,
            // A pointer forgets what it points to.
            else => return null,
        }
        // The signature comes first: it can say what the item's own arguments are, which its bounds need.
        const call = try callable(solver, lang.?, self_kind, goal, args) orelse return null;
        if (call.status != .yes) return call;
        return switch (self_kind) {
            .fn_def => |f| try constItem(solver, f.def, f.args, predicate.is_trait.constness, goal),
            .closure => |c| try constClosure(solver, c.def, c.args, predicate.is_trait.constness),
            else => unreachable,
        };
    }
    if (lang) |item| switch (item) {
        .blaze_described => {
            if (comptime !@hasField(@TypeOf(solver.q.*), "db") or !@hasDecl(@TypeOf(solver.q.*), "typeOf")) return null;
            if (args.len != 2 or
                args[1].sort != .const_ or
                self_kind != .adt or
                self_kind.adt.def != solver.q.lang(.blaze_type_desc))
            {
                return check(false, goal);
            }
            if (!proj) return yes;
            const desc = solver.ts.get(args[1].term());
            if (desc != .ct_unevaluated) return maybe;
            const call = desc.ct_unevaluated;
            const flags = solver.ts.flags(call.args);
            if (flags.has_param or flags.has_placeholder or flags.has_infer) return try solver.itself(goal);
            const above = solver.q.db.above orelse return maybe;
            const value = try above.described(solver.q, call.def, try fold.erase(solver.ts, call.args));
            return check(
                try relate.eq(solver.table, predicate.is_projection.term.term(), try solver.asCompared(value)),
                goal,
            );
        },
        .pointee_trait, .discriminant_kind => {
            if (!proj) return yes;
            const out = if (item == .pointee_trait)
                try metadata(solver, self_type, 0)
            else
                try discriminant(solver, self_kind);
            if (out == null and !self_type.isLocal()) switch (self_kind) {
                .param, .alias, .placeholder => return try solver.itself(goal),
                else => {},
            };
            return check(
                try relate.eq(solver.table, predicate.is_projection.term.term(), out orelse return maybe),
                goal,
            );
        },
        .pointee_sized, .destruct => return yes,
        .blaze_struct => return check(
            try @import("../members.zig").reflectable(solver.ts, solver.q, self_type, null) orelse
                return if (self_kind == .infer) maybe else null,
            goal,
        ),
        .blaze_enum => return check(
            try @import("../members.zig").enumerable(solver.ts, solver.q, self_type) orelse
                return if (self_kind == .infer) maybe else null,
            goal,
        ),
        .blaze_unit_enum => {
            const enumeration = try @import("../members.zig").enumerable(solver.ts, solver.q, self_type) orelse
                return if (self_kind == .infer) maybe else null;
            if (!enumeration) return check(false, goal);
            for ((try solver.q.adt(self_kind.adt.def)).variants) |v| if (v.shape != .unit) return check(false, goal);
            return yes;
        },
        .blaze_variant => {
            if (args.len != 2 or args[1].sort != .ty) return error.InvalidTraitArguments;
            const view: ?Term = if (proj) predicate.is_projection.term.term() else null;
            return check(
                try @import("../members.zig").implements(solver, self_type, args[1].term(), view) orelse
                    return if (self_kind == .infer) maybe else null,
                goal,
            );
        },
        .sized, .meta_sized => {
            const meta = item == .meta_sized;
            switch (self_kind) {
                .prim => |v| return check(meta or v != .str, goal),
                .dynamic, .slice => return check(meta, goal),
                .foreign => return check(false, goal),
                .param, .placeholder, .alias => return null,
                .infer => |v| return if (v.kind == .general) maybe else yes,
                else => {},
            }
            // rustc walks to the last field of the last field without a limit, so no step is a goal of its own.
            var at = self_kind;
            for (0..nesting.limit) |_| {
                const last = solver.table.shallow(try tail(solver, at) orelse return yes);
                at = solver.ts.get(last);
                // A struct that holds itself has no size.
                if (last == self_type or at != .adt and at != .tuple) return try solver.require(trait_def, last);
            }
            return overflow(goal);
        },
        .tuple_trait => return check(self_kind == .tuple, goal),
        .plain_data, .zeroable => return bytes(solver, trait_def, item == .plain_data, self_kind, goal),
        .fn_ptr_trait => return check(self_kind == .fn_ptr, goal),
        .copy, .clone => switch (self_kind) {
            .prim => |v| return check(v != .str, goal),
            .arbitrary_int, .fn_ptr, .fn_def, .ptr => return yes,
            .ref => |r| return check(r.mutability == .not, goal),
            .tuple, .array, .closure, .coroutine_closure, .pattern => return structural(
                solver,
                .{ .tr = trait_def },
                self_kind,
            ),
            .infer => |v| return if (v.kind == .general) maybe else yes,
            else => return null,
        },
        .try_as_dyn => {
            if (proj or args.len != 2 or args[1].sort != .region) return error.InvalidTraitArguments;
            if (self_kind != .dynamic) return null;
            for (solver.ts.items(self_kind.dynamic.preds)) |pred| {
                const bound = solver.ts.get(pred.term());
                if (bound == .exists_auto) continue;
                if (bound != .exists_trait) return check(false, goal);
                if (!@hasDecl(@TypeOf(solver.q.*), "objectSafe")) return error.MissingObjectSafetyQuery;
                if (!try solver.q.objectSafe(bound.exists_trait.trait)) return check(false, goal);
            }
            // Flow relates the two regions invariantly when body checking erased them.
            return check(
                solver.table.erased or try relate.eq(solver.table, self_kind.dynamic.region, args[1].term()),
                goal,
            );
        },
        .unsize => {
            if (args.len != 2) return error.InvalidTraitArguments;
            const to = solver.table.shallow(args[1].term());
            const dst = solver.ts.get(to);
            if (self_kind == .infer or dst == .infer) return maybe;
            if (dst == .dynamic) return try solver.object(self_type, to);
            if (self_kind == .array and dst == .slice) {
                return check(try relate.eq(solver.table, self_kind.array.elem, dst.slice.elem), goal);
            }
            if (self_kind == .adt and dst == .adt and self_kind.adt.def == dst.adt.def) {
                return if (try unsizeStruct(solver, trait_def, self_kind.adt, dst.adt)) |last|
                    try solver.prove(last)
                else
                    check(false, goal);
            }
            return check(false, goal);
        },
        .@"fn", .fn_mut, .fn_once, .async_fn, .async_fn_mut, .async_fn_once => return callable(
            solver,
            item,
            self_kind,
            goal,
            args,
        ),
        .coroutine, .future_trait, .iterator, .async_iterator => {
            if (self_kind != .coroutine) return null;
            const c = self_kind.coroutine;
            const info = try solver.coroutine(c.def);
            const expected: query.LangItem = switch (info.kind) {
                .plain => .coroutine,
                .future => .future_trait,
                .gen => .iterator,
                .async_gen => .async_iterator,
            };
            if (item != expected) return null;
            if (item == .coroutine) {
                if (args.len != 2) return error.InvalidTraitArguments;
                if (!try relate.eq(solver.table, args[1].term(), try fold.subst(solver.ts, info.resume_ty, c.args))) {
                    return check(false, goal);
                }
            }
            if (!proj) return yes;
            const value = switch (item) {
                .iterator, .async_iterator => info.yield_ty,
                .future_trait => info.output,
                .coroutine => switch (solver.q.langOf(predicate.is_projection.def) orelse
                    return error.UnknownCoroutineItem) {
                    .coroutine_yield => info.yield_ty,
                    .coroutine_return => info.output,
                    else => return error.UnknownCoroutineItem,
                },
                else => unreachable,
            };
            return try solver.says(
                goal,
                try solver.asCompared(try fold.subst(solver.ts, value, c.args)),
                predicate.is_projection.term.term(),
            );
        },
        else => {},
    };
    if (proj) return null;
    const flags = (try solver.q.trait(trait_def)).flags;
    if (!flags.auto) return null;
    // An impl for `F<u32>` says that the fields of an `F<_>` do not decide, whatever stands there.
    const key: query.SelfKey = .of(solver.ts, self_type);
    var impls = solver.q.implsOf(solver.table.home, trait_def, key);
    if (key != .any and impls.next() != null) return check(false, goal);
    // What a field without a promise of its own is for is not known here.
    if (flags.unsafe_ and self_kind == .adt and (try solver.q.adt(self_kind.adt.def)).flags.unsafe_fields) {
        return check(false, goal);
    }
    if (lang == .freeze) switch (self_kind) {
        .adt => |a| if ((try solver.q.adt(a.def)).flags.unsafe_cell) return check(false, goal),
        .ptr, .ref => return yes,
        else => {},
    };
    // Only what never borrows from itself across a suspension can move after it started.
    if (lang == .unpin and self_kind == .coroutine) {
        return check((try solver.coroutine(self_kind.coroutine.def)).kind == .gen, goal);
    }
    return structural(solver, .{ .tr = trait_def }, self_kind);
}

fn tail(s: anytype, k: ty.Kind) anyerror!?Term {
    switch (k) {
        .tuple => |x| {
            const fields = s.ts.items(x.elems);
            return if (fields.len == 0) null else fields[fields.len - 1].term();
        },
        .adt => |a| {
            const adt = try s.q.adt(a.def);
            if (adt.kind != .struct_) return null;
            const fields = adt.variants[0].fields;
            if (fields.len == 0) return null;
            return try s.asCompared(try fold.subst(s.ts, try s.q.typeOf(fields[fields.len - 1]), a.args));
        },
        .pattern => |p| return p.ty,
        else => return null,
    }
}

fn metadata(s: anytype, t: Term, depth: usize) anyerror!?Term {
    if (depth >= 128) return error.MetadataOverflow;
    const k = s.ts.get(t);
    switch (k) {
        .prim => |p| return if (p == .str) .usize else .unit,
        .slice => return .usize,
        .dynamic => return try s.ts.make(.{ .adt = .{
            .def = s.q.lang(.dyn_metadata) orelse return error.MissingMetadataItem,
            .args = try s.ts.list(&.{.of(.ty, t)}),
        } }),
        .param, .alias, .placeholder, .infer => {
            const tr = s.q.lang(.sized) orelse return error.MissingSizedItem;
            const r = try s.require(tr, t);
            if (r.status == .overflow) return error.MetadataOverflow;
            return if (r.status == .yes) .unit else null;
        },
        else => {},
    }
    if (try tail(s, k)) |last| return metadata(s, last, depth + 1);
    return .unit;
}

fn discriminant(s: anytype, k: ty.Kind) anyerror!?Term {
    switch (k) {
        .adt => |a| {
            const adt = try s.q.adt(a.def);
            if (adt.kind != .enum_) return .prim(.u8);
            return .prim(adt.repr.int orelse .isize);
        },
        .coroutine => return error.UnknownCoroutineDiscriminant,
        .infer, .param, .alias, .placeholder => return null,
        else => return .prim(.u8),
    }
}

const Requirement = struct {
    tr: Def,
    constness: ty.Constness = .not,

    fn prove(r: Requirement, s: anytype, t: Term) anyerror!Result {
        if (r.constness == .not) return s.require(r.tr, t);
        const args = try s.ts.list(&.{.of(.ty, t)});
        return s.prove(try s.ts.make(.{ .is_trait = .{
            .regions = 0,
            .args = args,
            .trait = r.tr,
            .constness = r.constness,
            .polarity = .positive,
        } }));
    }
};

fn constDestruct(s: anytype, tr: Def, t: Term, k: ty.Kind, condition: ty.Constness) anyerror!?Result {
    const req: Requirement = .{ .tr = tr, .constness = condition };
    switch (k) {
        .ptr, .ref, .prim, .arbitrary_int, .fn_ptr, .fn_def => return yes,
        .infer => |i| return if (i.kind == .general) maybe else yes,
        .adt => |a| {
            const adt = try s.q.adt(a.def);
            if (adt.flags.manually_drop or adt.flags.phantom_data) return yes;
            const drop = s.q.lang(.drop) orelse return error.MissingDropLangItem;
            const args = try s.ts.list(&.{.of(.ty, t)});
            const custom = s.selectImpl(drop, args) catch |err|
                return if (err == error.AmbiguousImpl and t.isLocal()) maybe else err;
            if (custom != null) {
                const destructor: Requirement = .{ .tr = drop, .constness = condition };
                const answer = try destructor.prove(s, t);
                if (answer.status != .yes) return answer;
            }
            if (adt.kind == .union_) return yes;
            // The compiler drops what a box owns, and no field has that type.
            if (adt.flags.owned_box) {
                const answer = try req.prove(s, s.ts.items(a.args)[0].term());
                if (answer.status != .yes) return answer;
            }
        },
        .coroutine => return error.ConstCoroutineDrop,
        else => {},
    }
    return structural(s, req, k);
}

fn all(s: anytype, req: Requirement, args: Term) anyerror!Result {
    var result = yes;
    for (s.ts.items(args)) |arg| {
        if (arg.sort != .ty) continue;
        const nested = try req.prove(s, arg.term());
        switch (nested.status) {
            .yes => {},
            .no, .overflow => return nested,
            .ambiguous => result = nested,
        }
    }
    return result;
}

/// `plain_data`: every byte pattern is a value and no byte is padding.
/// `zeroable`: zero bytes are a value. A struct, enum or union has to ask with
/// an impl, since its fields may keep a promise that raw bytes would break;
/// `items/bytes.zig` proves that impl from the layout.
fn bytes(s: anytype, tr: Def, plain: bool, k: ty.Kind, goal: Term) anyerror!?Result {
    return switch (k) {
        .prim => |p| check(switch (p) {
            .str, .never => false,
            .bool, .char => !plain,
            else => true,
        }, goal),
        .infer => |v| if (v.kind == .general) maybe else yes,
        .array => |a| try s.require(tr, a.elem),
        .tuple => |x| if (x.elems == Term.no_args)
            yes
        else if (plain)
            check(false, goal)
        else
            try structural(s, .{ .tr = tr }, k),
        .fn_def => yes,
        .arbitrary_int => check(!plain, goal),
        .ptr => |p| if (plain)
            check(false, goal)
        else
            try s.require(s.q.lang(.sized) orelse return error.MissingSized, p.ty),
        .adt => |a| if ((try s.q.adt(a.def)).flags.phantom_data) yes else null,
        .alias, .param, .placeholder, .err => null,
        // A pattern type leaves out some values, and a capture list has no fixed layout.
        else => check(false, goal),
    };
}

fn structural(s: anytype, req: Requirement, k: ty.Kind) anyerror!?Result {
    switch (k) {
        .adt => |a| {
            const adt = try s.q.adt(a.def);
            if (adt.flags.phantom_data) return try all(s, req, a.args);
            var result = yes;
            for (adt.variants) |v| {
                for (v.fields) |field| {
                    const value = try s.asCompared(try fold.subst(s.ts, try s.q.typeOf(field), a.args));
                    const nested = try req.prove(s, value);
                    switch (nested.status) {
                        .yes => {},
                        .no, .overflow => return nested,
                        .ambiguous => result = nested,
                    }
                }
            }
            return result;
        },
        .tuple => |x| return try all(s, req, x.elems),
        inline .closure, .coroutine_closure => |c| {
            const own = try s.closure(c.def);
            if (own.known != .all) return @import("root.zig").ambiguous;
            return try all(s, req, try s.asCompared(try fold.subst(s.ts, own.captures, c.args)));
        },
        .coroutine => |c| {
            if (s.table.coroutines.contains(c.def)) {
                // Its body is not checked to the end, so nobody knows yet what it holds. The proof comes with the
                // graph.
                try s.askedAbout(.unknown);
                try s.table.owed.append(s.table.a, .{
                    .def = .none,
                    .need = .{ .goal = try s.traitGoal(req.tr, try s.ts.list(&.{.of(.ty, try s.ts.make(k))})) },
                    .args = .no_args,
                });
                return yes;
            }
            const fields = try s.q.held(c.def);
            return try all(s, req, try s.asCompared(try fold.subst(s.ts, fields, c.args)));
        },
        inline .ptr, .ref, .pattern => |p| return try req.prove(s, p.ty),
        inline .array, .slice => |a| return try req.prove(s, a.elem),
        .prim => |p| return if (p == .str)
            try req.prove(s, try s.ts.make(.{ .slice = .{ .elem = .prim(.u8) } }))
        else
            yes,
        .arbitrary_int, .fn_ptr, .fn_def, .err => return yes,
        .infer => return maybe,
        // Whether the type behind an `impl Trait` is `Send` is no secret.
        .alias => |a| {
            if (a.kind != .opaque_) return null;
            const args = try query.front(s.q, s.ts, a.def, a.args);
            const owner = query.definer(s.q, a.def) orelse return error.MissingOpaqueParent;
            if (s.q.parent(owner)) |p| {
                if (s.q.kind(p) == .trait) {
                    const value = @import("../hidden.zig").find(s, owner, a.def, args) catch |err|
                        return if (err == error.AmbiguousImpl) maybe else err;
                    return try req.prove(s, try s.asCompared(value orelse return null));
                }
            }
            return try req.prove(s, try s.asCompared(try fold.subst(s.ts, try s.q.revealed(a.def), args)));
        },
        .dynamic, .foreign, .param, .placeholder => return null,
        else => return error.InvalidAutoSelf,
    }
}

/// A `const` closure relies on the `[const]` bounds of the item it is written
/// in, whose parameters are the closure's own.
fn constClosure(s: anytype, closure: Def, args: Term, condition: ty.Constness) anyerror!Result {
    var item = s.q.parent(closure) orelse return error.MissingClosureOwner;
    while (s.q.kind(item) == .closure) item = s.q.parent(item) orelse return error.MissingClosureOwner;
    const answer = try constBounds(s, item, args, condition);
    if (answer.status != .yes) return answer;
    switch (s.q.kind(item)) {
        .assoc_fn, .assoc_const => {},
        else => return yes,
    }
    const parent = s.q.parent(item) orelse return error.MissingMethodOwner;
    if (s.q.kind(parent) != .trait) return constBounds(s, parent, args, condition);
    if (!(try s.q.trait(parent)).flags.const_) return yes;
    return s.prove(try s.ts.make(.{ .is_trait = .{
        .trait = parent,
        .args = try query.front(s.q, s.ts, parent, args),
        .regions = 0,
        .polarity = .positive,
        .constness = condition,
    } }));
}

/// The `[const]` bounds of an item, each as strong as the caller needs.
fn constBounds(s: anytype, d: Def, args: Term, condition: ty.Constness) anyerror!Result {
    for (try s.q.predicates(d)) |bound| {
        var p = s.ts.get(bound);
        if (p != .is_trait or p.is_trait.constness != .maybe) continue;
        p.is_trait.constness = condition;
        const answer = try s.prove(try fold.subst(s.ts, try s.ts.make(p), args));
        if (answer.status != .yes) return answer;
    }
    return yes;
}

/// Whether constant evaluation may run this body, under its `[const]` bounds. The signature does not
/// say so for a method of a const trait or impl: its callers ask for the impl.
pub fn constBody(q: anytype, d: Def) !bool {
    if ((try query.outline(q, d)).constness == .const_) return true;
    if (q.kind(d) != .assoc_fn) return false;
    const parent = q.parent(d) orelse return error.MissingMethodOwner;
    return switch (q.kind(parent)) {
        .impl => if ((try q.impl(parent)).trait) |tr| tr.constness == .const_ else false,
        .trait => (try q.trait(parent)).flags.const_ and !excluded(q, d),
        else => false,
    };
}

fn excluded(q: anytype, d: Def) bool {
    return if (comptime @hasDecl(@import("std").meta.Child(@TypeOf(q)), "keptFromConstants"))
        q.keptFromConstants(d)
    else
        false;
}

/// Whether constant evaluation may call this item. A `[const]` bound of the
/// item must hold as strongly as the caller needs.
pub fn constItem(s: anytype, d: Def, args: Term, condition: ty.Constness, goal: Term) anyerror!Result {
    if (s.q.kind(d) == .constructor) return yes;
    if ((try s.q.signature(d)).constness == .const_) {
        const answer = try constBounds(s, d, args, condition);
        if (answer.status != .yes or s.q.kind(d) != .assoc_fn) return answer;
        return constBounds(s, s.q.parent(d) orelse return error.MissingMethodOwner, args, condition);
    }
    if (s.q.kind(d) != .assoc_fn) return check(false, goal);
    const parent = s.q.parent(d) orelse return error.MissingMethodOwner;
    var tr = parent;
    var trait_args = try query.front(s.q, s.ts, parent, args);
    if (s.q.kind(parent) == .impl) {
        const header = (try s.q.impl(parent)).trait orelse return check(false, goal);
        if (header.constness != .const_) return check(false, goal);
        tr = header.def;
        trait_args = try fold.subst(s.ts, header.args, trait_args);
    }
    if (s.q.kind(tr) != .trait) return check(false, goal);
    const facts = try s.q.trait(tr);
    if (!facts.flags.const_) return check(false, goal);
    for (facts.items) |item| {
        if (s.q.kind(item) == .assoc_fn and s.q.name(item) == s.q.name(d) and excluded(s.q, item)) {
            return check(false, goal);
        }
    }
    return s.prove(try s.ts.make(.{ .is_trait = .{
        .trait = tr,
        .args = trait_args,
        .regions = 0,
        .polarity = .positive,
        .constness = condition,
    } }));
}

fn callable(s: anytype, item: query.LangItem, k: ty.Kind, goal: Term, args: []const ty.Arg) anyerror!?Result {
    if (args.len < 2) return error.InvalidTraitArguments;
    const async_call = item == .async_fn or item == .async_fn_mut or item == .async_fn_once;
    const requested: ty.ClosureKind = switch (item) {
        .@"fn", .async_fn => .fn_,
        .fn_mut, .async_fn_mut => .fn_mut,
        .fn_once, .async_fn_once => .fn_once,
        else => unreachable,
    };
    var params: Term = .no_args;
    var guess = false;
    // The future of `call_once`, where it is not the one that every other call returns.
    var moved: ?Def = null;
    var unsure = false;
    const sig: query.Signature = switch (k) {
        .fn_ptr => |ptr| .{ .regions = ptr.regions, .sig = ptr.sig, .constness = .not, .has_self = false },
        .fn_def => |f| blk: {
            params = f.args;
            break :blk try s.q.signature(f.def);
        },
        inline .closure, .coroutine_closure => |c| blk: {
            const info = try s.closure(c.def);
            if (@backingInt(info.kind) > @backingInt(requested)) return check(false, goal);
            params = c.args;
            guess = info.known == .signature;
            // Only an `AsyncFn*` lets what a call returns borrow from the closure.
            if (k == .coroutine_closure and !async_call and requested != .fn_once) {
                if (info.moved != null) return check(false, goal);
                guess = info.known != .all;
            }
            if (k == .coroutine_closure and requested == .fn_once) {
                moved = info.moved;
                unsure = info.known != .all;
            }
            break :blk info.signature;
        },
        else => return null,
    };
    var term = if (k == .fn_ptr) sig.sig else try s.asCompared(try fold.subst(s.ts, sig.sig, params));
    if (sig.regions != 0) {
        var short: [8]ty.Arg = undefined;
        const vars = if (sig.regions <= short.len) short[0..sig.regions] else try s.table.a.alloc(ty.Arg, sig.regions);
        defer if (sig.regions > short.len) s.table.a.free(vars);
        for (vars) |*v| v.* = .of(.region, try s.table.fresh(.region, .general));
        term = try fold.open(s.ts, term, try s.ts.list(vars));
    }
    const raw = s.ts.get(term).sig;
    if (raw.flags.is_unsafe or raw.flags.variadic) return check(false, goal);
    const values = s.ts.items(raw.tys);
    if (values.len == 0) return error.InvalidSignature;
    var input = try s.ts.make(.{ .tuple = .{ .elems = try s.ts.list(values[0 .. values.len - 1]) } });
    const written = try s.normalize(&input);
    if (written.status != .yes) return written;
    // A closure's signature has no regions left. Its binder says whether
    // it is general; flow checks the regions themselves.
    const closure = k == .closure or k == .coroutine_closure;
    // Code generation erases a pointer's bound regions too, so a goal's region has no name to meet there.
    // It alone reveals opaque types. A check of a body still has to tell `fn(&'x u8)` from `for<'a> fn(&'a u8)`.
    const erased = closure or (k == .fn_ptr and s.cache.reveal != null);
    const wanted = if (erased) try fold.erase(s.ts, args[1].term()) else args[1].term();
    if (!try relate.eq(s.table, wanted, input)) return check(false, goal);
    // Without a binder a closure takes one lifetime there, not each: `|a: &'x u8|` is no `for<'a> Fn(&'a u8)`.
    // An input still to be inferred can become a type without lifetimes only where the goal has none.
    if (closure and sig.regions == 0 and s.ts.flags(args[1].term()).has_placeholder) return check(false, goal);
    if (guess and requested != .fn_once) return @import("root.zig").ambiguous;
    const out = if (moved) |def|
        try s.ts.make(.{ .coroutine = .{ .def = def, .args = params } })
    else
        values[values.len - 1].term();
    const p = s.ts.get(goal);
    // The caller has to hold what it gets back. A closure's body has shown that already.
    if (!closure and p == .is_trait) {
        if (s.q.lang(.sized)) |sized| {
            const held = try s.require(sized, out);
            if (held.status == .no) return held;
        }
    }
    if (async_call) {
        const future = s.q.lang(.future_trait) orelse return error.MissingFutureTrait;
        const proof = try s.require(future, out);
        if (proof.status != .yes) return proof;
        if (p == .is_projection) switch (s.q.langOf(p.is_projection.def) orelse return error.UnknownAsyncItem) {
            .async_fn_once_output => return try s.prove(try s.ts.make(.{ .is_projection = .{
                .regions = 0,
                .def = s.q.lang(.future_output) orelse return error.MissingFutureOutput,
                .args = try s.ts.list(&.{.of(.ty, out)}),
                .term = p.is_projection.term,
            } })),
            .call_ref_future, .call_once_future => {},
            else => return error.UnknownAsyncItem,
        };
    }
    if (p == .is_projection) {
        if (unsure) return @import("root.zig").ambiguous;
        // A function's written output can name an associated type.
        const target = p.is_projection.term.term();
        return try s.says(goal, out, if (erased) try fold.erase(s.ts, target) else target);
    }
    return yes;
}

// A parameter may change only if the last field uses it and no other field does.
const TailParams = struct {
    ts: ty.Types,
    allowed: []bool,
    last: bool = true,
    depth: usize = 0,

    pub fn visit(self: *TailParams, t: Term) anyerror!Term {
        if (!self.ts.flags(t).has_param) return t;
        if (self.depth >= 128) return error.UnsizeOverflow;
        self.depth += 1;
        defer self.depth -= 1;
        switch (self.ts.get(t)) {
            .param => |x| {
                if (x.index >= self.allowed.len) return error.InvalidTraitArguments;
                self.allowed[x.index] = self.last;
                return t;
            },
            else => return fold.mapChildren(self.ts, t, self),
        }
    }
};

/// The goal for the last fields, once the arguments that may not change agree. Null when they cannot.
pub fn unsizeStruct(
    s: anytype,
    tr: Def,
    src: @FieldType(ty.Kind, "adt"),
    dst: @FieldType(ty.Kind, "adt"),
) anyerror!?Term {
    const adt = try s.q.adt(src.def);
    if (adt.kind != .struct_) return null;
    const fields = adt.variants[0].fields;
    if (fields.len == 0) return null;
    const from = s.ts.items(src.args);
    const to = s.ts.items(dst.args);
    if (from.len != to.len) return error.InvalidTraitArguments;
    var buf: [32]bool = undefined;
    const allowed = if (from.len <= buf.len) buf[0..from.len] else try s.table.a.alloc(bool, from.len);
    defer if (from.len > buf.len) s.table.a.free(allowed);
    @memset(allowed, false);
    var scan = TailParams{ .ts = s.ts, .allowed = allowed };
    const last = try scan.visit(try s.q.typeOf(fields[fields.len - 1]));
    scan.last = false;
    for (fields[0 .. fields.len - 1]) |field| _ = try scan.visit(try s.q.typeOf(field));
    for (from, to, allowed) |a, b, change| {
        if (!change and !try relate.eq(s.table, a.term(), b.term())) return null;
    }
    const a = try fold.subst(s.ts, last, src.args);
    const b = try fold.subst(s.ts, last, dst.args);
    return try s.ts.traitGoal(tr, try s.ts.list(&.{ .of(.ty, a), .of(.ty, b) }));
}
