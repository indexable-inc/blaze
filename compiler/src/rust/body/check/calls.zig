//! Calls and deferred obligations for the current body.
const std = @import("std");
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const query = @import("../../items/query.zig");
const fold = @import("../../types/fold.zig");
const eq = @import("../../types/relate.zig").eq;
const solver = @import("../../types/solve/root.zig");
const outlives = @import("../../types/outlives.zig");
const T = ty.Term;
const Def = ids.Def;
const Expr = hir.Expr;

pub const Goal = struct { at: Expr, pred: T };

pub fn environment(c: anytype) !T {
    if (comptime @hasField(@TypeOf(c.*), "env")) if (c.env) |saved| return saved;
    var list: std.ArrayList(ty.Arg) = .empty;
    defer list.deinit(c.a);
    var d = c.b.owner;
    for (0..64) |_| {
        for (try c.q.predicates(d)) |pred| {
            if (outlives.is(c.ts, pred)) {
                // Erasure leaves other bounds nothing to say.
                const k = c.ts.get(pred);
                if (k == .outlives_ty and k.outlives_ty.regions == 0 and k.outlives_ty.region == T.re_static)
                    try list.append(c.a, .of(.ty, try c.ts.make(.{ .outlives_ty = .{ .regions = 0, .ty = try fold.eraseFree(c.ts, k.outlives_ty.ty), .region = .re_static } })));
                continue;
            }
            try list.append(c.a, .of(.ty, try fold.eraseFree(c.ts, pred)));
        }
        const parent = c.q.parent(d) orelse break;
        switch (c.q.kind(parent)) {
            .trait => {
                if (comptime !@hasDecl(@TypeOf(c.q.*), "identity")) return error.TraitIdentityFacts;
                // The bound on Self in a default body is implicit.
                const pred = try c.ts.make(.{ .is_trait = .{
                    .regions = 0,
                    .trait = parent,
                    .args = try fold.erase(c.ts, try c.q.identity(parent)),
                    .polarity = .positive,
                    .constness = .not,
                } });
                try list.append(c.a, .of(.ty, pred));
                d = parent;
            },
            .impl, .fn_, .assoc_fn => d = parent,
            else => break,
        }
    } else return error.PredicateParentDepth;
    try staticSupers(c, &list);
    const result = try c.ts.list(list.items);
    if (comptime @hasField(@TypeOf(c.*), "env")) {
        c.env = result;
    }
    return result;
}

/// `T: Tr` also says `T: 'static` when `Tr` or a supertrait does.
fn staticSupers(c: anytype, list: *std.ArrayList(ty.Arg)) !void {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "superPredicates")) return;
    const direct = list.items.len;
    var seen: std.AutoHashMapUnmanaged(T, void) = .empty;
    defer seen.deinit(c.a);
    var work: std.ArrayList(T) = .empty;
    defer work.deinit(c.a);
    for (list.items[0..direct]) |fact| try work.append(c.a, fact.term());
    while (work.pop()) |fact| {
        const k = c.ts.get(fact);
        if (k != .is_trait or k.is_trait.regions != 0 or k.is_trait.polarity != .positive) continue;
        if ((try seen.getOrPut(c.a, fact)).found_existing) continue;
        if (seen.count() > 1024) return error.BoundOverflow;
        for (try c.q.superPredicates(k.is_trait.trait)) |sup| switch (c.ts.get(sup)) {
            .outlives_ty => |p| if (p.regions == 0 and p.region == T.re_static)
                try list.append(c.a, .of(.ty, try c.ts.make(.{ .outlives_ty = .{ .regions = 0, .ty = try fold.eraseFree(c.ts, try fold.subst(c.ts, p.ty, k.is_trait.args)), .region = .re_static } }))),
            .is_trait => try work.append(c.a, try fold.eraseFree(c.ts, try fold.subst(c.ts, sup, k.is_trait.args))),
            else => {},
        };
    }
}

/// Everything the body owes once its types are known, each debt once.
pub fn owed(c: anytype) ![]const typed.Outlives {
    const list = c.table.owed.items;
    if (list.len == 0) return &.{};
    var out: std.array_hash_map.Auto(typed.Outlives, void) = .empty;
    const env = try environment(c);
    for (list) |o| {
        // A region that is still free may be any region, so erasing it is exact.
        const args = try fold.erase(c.ts, try c.table.resolve(o.args));
        if (args.isLocal()) return error.OutlivesUndecided;
        const index = o.predicate orelse {
            const subject = try fold.erase(c.ts, try c.table.resolve(o.subject));
            if (subject.isLocal()) return error.OutlivesUndecided;
            if (try outlives.judge(c.ts, c.q, env, &c.table.closures, subject, .re_static) == .proved) continue;
            try out.put(c.a, .{ .at = o.at orelse return error.OutlivesUnplaced, .def = o.def, .predicate = null, .args = args, .subject = subject, .bound = .re_static }, {});
            continue;
        };
        const pred = (try outlives.declared(c.q, o.def))[index];
        const x = try outlives.instance(c.ts, pred, args);
        var subject = try fold.erase(c.ts, x.subject);
        if (c.ts.tag(subject) == .alias and c.ts.get(subject).alias.kind == .opaque_) {
            const def = c.ts.get(subject).alias.def;
            for (c.hidden.items) |h| if (h.def == def) {
                subject = try fold.erase(c.ts, try c.table.resolve(h.ty));
            };
        }
        if (!x.binder) {
            if (try outlives.judge(c.ts, c.q, env, &c.table.closures, subject, x.bound) == .proved) continue;
            if (try outlives.implied(c.ts, c.q, o.def, pred, comptime @hasDecl(@TypeOf(c.q.*), "adt"))) continue;
        }
        try out.put(c.a, .{
            .at = o.at orelse return error.OutlivesUnplaced,
            .def = o.def,
            .predicate = o.predicate,
            .args = args,
            .subject = subject,
            .bound = if (x.bound == T.re_static) .re_static else .re_erased,
        }, {});
    }
    const result = out.keys();
    if (result.len != 0) for (c.b.exprs, 0..) |node, i| {
        // The call that uses a function's path is where its arguments are known.
        if (node == .call) for (result) |*o| if (o.at == node.call.callee) {
            o.at = @fromBackingInt(@intCast(i));
        };
    };
    return result;
}

pub fn solve(c: anytype, final: bool) anyerror!void {
    if (c.pending.items.len == 0) return;
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    if (comptime !@hasDecl(@TypeOf(c.q.*), "implsOf")) return error.PredicateFacts;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
    var rounds: usize = 0;
    while (c.pending.items.len != 0) : (rounds += 1) {
        if (rounds == 96) return error.ObligationDepth;
        const before = c.pending.items.len;
        var left: usize = 0;
        for (c.pending.items) |g| {
            const mark = c.table.owed.items.len;
            defer place(c, mark, g.at);
            const result = try @import("closure.zig").prove(c, &s, g.pred) orelse try proveGoal(c, &s, g.pred);
            switch (result.status) {
                .yes => {},
                .no => return c.fault(g.at, if (c.ts.tag(g.pred) == .is_projection) .projection_mismatch else .unsatisfied_bound, g.pred, if (result.failed != null and result.failed.? != g.pred) result.failed.? else .err),
                .overflow => return error.ObligationOverflow,
                .ambiguous => {
                    c.pending.items[left] = g;
                    left += 1;
                },
            }
        }
        c.pending.shrinkRetainingCapacity(left);
        if (left == before) {
            if (try expand(c, &s)) continue;
            if (final) return c.fault(c.pending.items[0].at, .type_annotations_needed, c.pending.items[0].pred, .err);
            return;
        }
    }
}

fn place(c: anytype, mark: usize, at: Expr) void {
    for (c.table.owed.items[mark..]) |*o| if (o.at == null) {
        o.at = at;
    };
}

// Nothing moves until a goal's only impl fixes the variables in its header.
fn expand(c: anytype, s: anytype) !bool {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return false;
    const stalled = try c.a.dupe(Goal, c.pending.items);
    c.pending.clearRetainingCapacity();
    var moved = false;
    var goals: std.ArrayList(T) = .empty;
    for (stalled) |g| {
        goals.clearRetainingCapacity();
        const mark = c.table.owed.items.len;
        defer place(c, mark, g.at);
        const found = try s.expand(g.pred, &goals) orelse {
            try c.pending.append(c.a, g);
            continue;
        };
        moved = true;
        for (goals.items) |pred| try c.pending.append(c.a, .{ .at = g.at, .pred = try fold.eraseFree(c.ts, pred) });
        const value = found.value orelse continue;
        const actual = try deferProjections(c, g.at, try fold.eraseFree(c.ts, value));
        const wanted = try deferProjections(c, g.at, found.expected);
        if (!try eq(&c.table, actual, wanted)) return c.fault(g.at, .projection_mismatch, g.pred, .err);
    }
    return moved;
}

// The result variable of one projection can be constrained by another
// projection from the return type. Compare their values in the same environment.
fn proveGoal(c: anytype, s: anytype, pred: T) anyerror!solver.Result {
    const first = try s.prove(pred);
    if (first.status == .yes or first.status == .overflow or c.ts.tag(pred) != .is_projection) return first;
    var goal = c.ts.get(pred).is_projection;
    if (goal.regions != 0 or goal.term.sort != .ty) return first;
    var rhs = try c.table.resolve(goal.term.term());
    const args = try c.table.resolve(goal.args);
    // A parameter bound can prove the trait without fixing its associated
    // type. Preserve that projection when there is no concrete normal form.
    if (!args.isLocal() and c.ts.items(args).len != 0 and c.ts.tag(c.ts.items(args)[0].term()) == .param) {
        const tr = c.q.parent(goal.def) orelse return error.MissingProjectionParent;
        if ((try c.q.generics(tr)).count() == c.ts.items(args).len) {
            const alias = try c.ts.make(.{ .alias = .{ .kind = .projection, .def = goal.def, .args = args } });
            if (rhs == alias or c.ts.tag(rhs) == .infer) {
                const bound = try s.prove(try s.traitGoal(tr, args));
                if (bound.status != .yes) return bound;
                return if (try eq(&c.table, rhs, alias)) solver.yes else solver.no(pred);
            }
        }
    }
    if (first.status != .no or !c.ts.flags(rhs).has_alias) return first;
    const normalized = try s.normalize(&rhs);
    if (normalized.status == .ambiguous and !rhs.isLocal() and !args.isLocal()) return first;
    if (normalized.status != .yes) return normalized;
    goal.term = .of(.ty, rhs);
    return s.prove(try c.ts.make(.{ .is_projection = goal }));
}

pub fn freshArgs(c: anytype, def: Def) !T {
    const g = try c.q.generics(def);
    if (g.count() == 0) return .no_args;
    var small: [16]ty.Arg = undefined;
    const args = if (g.count() <= small.len) small[0..g.count()] else try c.a.alloc(ty.Arg, g.count());
    defer if (args.len > small.len) c.a.free(args);
    for (args, 0..) |*a, i| {
        const p = g.at(@intCast(i));
        a.* = .of(p.sort, if (p.sort == .region) .re_erased else try c.table.fresh(p.sort, .general));
    }
    return c.ts.list(args);
}

pub fn bounds(c: anytype, at: Expr, def: Def, args: T) !void {
    for (try c.q.predicates(def), 0..) |pred, i| {
        if (outlives.is(c.ts, pred)) {
            try c.table.owed.append(c.table.a, .{ .at = at, .def = def, .predicate = @intCast(i), .args = args });
            continue;
        }
        var goal = try fold.eraseFree(c.ts, try fold.subst(c.ts, pred, args));
        if (comptime @hasField(@TypeOf(c.*), "const_context")) {
            var k = c.ts.get(goal);
            if (k == .is_trait and k.is_trait.constness == .maybe) {
                k.is_trait.constness = if (c.const_context) .const_ else .not;
                goal = try c.ts.make(k);
            }
        }
        try c.pending.append(c.a, .{ .at = at, .pred = goal });
    }
}

const assoc = @import("associated.zig");
pub const path = assoc.path;

pub fn signature(c: anytype, def: Def, args: T) !T {
    const s = try c.q.signature(def);
    return fold.erase(c.ts, try fold.subst(c.ts, s.sig, args));
}

pub fn deferProjections(c: anytype, at: Expr, term: T) !T {
    if (!c.ts.flags(term).has_alias) return term;
    const relate = @import("../../types/relate.zig");
    var obligations: std.ArrayList(relate.Deferred) = .empty;
    defer obligations.deinit(c.a);
    const result = try relate.generalize(&c.table, term, &obligations);
    for (obligations.items) |o| {
        const alias = switch (c.ts.get(o.alias)) {
            .alias => |a| a,
            .ct_unevaluated => {
                const literal = try @import("../../types/solve/constant.zig").literal(c.q, o.alias, c.ts);
                try c.table.bind(o.target, literal orelse o.alias);
                continue;
            },
            else => return error.UnevaluatedArgument,
        };
        if (alias.kind == .opaque_) {
            try c.table.bind(o.target, o.alias);
            continue;
        }
        if (alias.kind != .projection) return error.UnnormalizedSignature;
        const pred = try c.ts.make(.{ .is_projection = .{ .regions = 0, .def = alias.def, .args = alias.args, .term = .of(.ty, o.target) } });
        try c.pending.append(c.a, .{ .at = at, .pred = pred });
    }
    return result;
}

fn arguments(c: anytype, e: Expr, args: hir.Range(Expr), sig: T, receiver: bool, expected: ?T) anyerror!T {
    const s = c.ts.get(try deferProjections(c, e, sig)).sig;
    if (s.flags.variadic) return error.VariadicArguments;
    const all = c.ts.items(s.tys);
    if (all.len == 0) return error.EmptySignature;
    const out = all[all.len - 1].term();
    if (all.len - 1 != @as(usize, args.len) + @as(usize, @intFromBool(receiver)))
        return c.fault(e, .argument_count, .err, .err);
    const inputs = all[@intFromBool(receiver) .. all.len - 1];
    // The expected result only suggests argument types: the result itself
    // can still coerce, as `Box::new(f)` does for `Box<dyn Fn()>`.
    const hints = try c.a.alloc(T, inputs.len);
    for (hints, inputs) |*hint, param| hint.* = param.term();
    if (expected) |t| if (out.isLocal()) {
        const snap = c.table.snapshot();
        defer c.table.rollback(snap);
        if (try eq(&c.table, out, t)) for (hints) |*hint| {
            hint.* = try c.table.resolve(hint.*);
        };
    };
    const values = c.b.list(args);
    var has_closures = false;
    for (values, inputs, hints) |a, param, hint| {
        if (comptime @hasField(@TypeOf(c.b.*), "exprs")) {
            if (c.b.exprs[@backingInt(a)] == .closure) {
                has_closures = true;
                continue;
            }
        }
        try argument(c, a, param.term(), hint);
    }
    if (has_closures) {
        // Later arguments can determine the types of earlier closure parameters.
        for (values, inputs, hints) |a, param, hint| if (c.b.exprs[@backingInt(a)] == .closure) {
            try argument(c, a, param.term(), hint);
        };
    }
    return out;
}

fn argument(c: anytype, a: Expr, param: T, hint: T) !void {
    if (comptime @hasDecl(@TypeOf(c.*), "hinted")) {
        const formal = try c.table.resolve(param);
        if (try c.table.resolve(hint) != formal) {
            // No argument has an unsized type, so such a hint is not a target.
            if (try unsized(c, hint)) {
                _ = try @import("ops.zig").coerce(c, a, try c.hinted(a, c.table.shallow(hint)), formal);
                return;
            }
            const value = try c.expr(a, c.table.shallow(hint));
            if (!try eq(&c.table, formal, value)) return c.fault(a, .mismatched_types, value, formal);
            return;
        }
    }
    _ = try c.expr(a, c.table.shallow(param));
}

fn unsized(c: anytype, t: T) !bool {
    var v = c.table.shallow(t);
    for (0..64) |_| switch (c.ts.get(v)) {
        .prim => |p| return p == .str,
        .slice, .dynamic => return true,
        .tuple => |x| {
            const elems = c.ts.items(x.elems);
            if (elems.len == 0) return false;
            v = c.table.shallow(elems[elems.len - 1].term());
        },
        .adt => |x| {
            const adt = try c.q.adt(x.def);
            if (adt.kind != .struct_ or adt.variants[0].fields.len == 0) return false;
            const fields = adt.variants[0].fields;
            v = c.table.shallow(try fold.subst(c.ts, try c.q.typeOf(fields[fields.len - 1]), x.args));
        },
        else => return false,
    };
    return error.UnsizedTailDepth;
}

pub fn call(c: anytype, e: Expr, x: @FieldType(hir.Node, "call"), expected: ?T) anyerror!T {
    var callee = c.table.shallow(try c.expr(x.callee, null));
    for (0..64) |_| switch (c.ts.get(callee)) {
        .ref => |r| {
            callee = c.table.shallow(r.ty);
            try c.adjust(x.callee, .{ .deref = null }, callee);
        },
        .fn_def => |f| {
            c.resolution[@backingInt(e)] = .{ .item = .{ .def = f.def, .args = f.args } };
            return arguments(c, e, x.args, try signature(c, f.def, f.args), false, expected);
        },
        inline .closure, .coroutine_closure => |cl| {
            const found = try c.lambda.get(cl.def);
            const m: ty.Mutability = if (found.kind == .fn_mut) .mut else .not;
            if (found.kind != .fn_once) try c.adjust(x.callee, .{ .borrow = .{ .mutability = m, .two_phase = m == .mut } }, try reference(c.ts, callee, m));
            c.resolution[@backingInt(e)] = .{ .item = .{ .def = cl.def, .args = cl.args } };
            return arguments(c, e, x.args, found.signature.sig, false, expected);
        },
        .fn_ptr => |p| {
            c.resolution[@backingInt(e)] = .builtin;
            return arguments(c, e, x.args, try fold.erase(c.ts, p.sig), false, expected);
        },
        .prim, .tuple, .array, .slice, .ptr => return c.fault(e, .not_callable, callee, .err),
        .param, .adt, .alias, .dynamic => {
            if (try callable(c, e, x, callee, expected)) |out| return out;
            if (comptime !@hasField(@TypeOf(c.q.*), "db")) return error.CallableTrait;
            var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
            callee = c.table.shallow(try @import("operator.zig").deref(c, &s, callee) orelse return c.fault(e, .not_callable, callee, .err));
            try c.adjust(x.callee, .{ .deref = .not }, callee);
        },
        else => return error.CallableTrait,
    };
    return error.CallDerefDepth;
}

fn callable(c: anytype, e: Expr, x: @FieldType(hir.Node, "call"), callee: T, expected: ?T) anyerror!?T {
    const env = c.ts.items(try environment(c));
    const closure = @import("closure.zig");
    var best: ?ty.ClosureKind = null;
    var inputs: ?T = null;
    var output: ?T = null;
    var parent: Def = Def.none;
    for (env) |entry| {
        const bound = try closure.useBound(c, entry.term()) orelse continue;
        if (bound.self != callee or c.ts.tag(bound.input) != .tuple) continue;
        if (inputs != null and inputs.? != bound.input) return error.AmbiguousCallBound;
        inputs = bound.input;
        if (bound.output) |o| {
            if (output != null and output.? != o) return error.AmbiguousCallOutput;
            output = o;
        } else if (best == null or @backingInt(bound.kind) < @backingInt(best.?)) {
            best = bound.kind;
            parent = c.ts.get(entry.term()).is_trait.trait;
        }
    }
    if (best == null and inputs == null) if (try implemented(c, x.args.len, callee)) |found| {
        best = found.kind;
        inputs = found.inputs;
        parent = found.parent;
    };
    const kind = best orelse return null;
    var method_id: Def = Def.none;
    for ((try c.q.trait(parent)).items) |member| {
        if (c.q.kind(member) != .assoc_fn) continue;
        if (method_id != Def.none) return error.CallTraitMethods;
        method_id = member;
    }
    if (method_id == Def.none) return error.MissingCallMethod;
    const args = try c.ts.list(&.{ .of(.ty, callee), .of(.ty, inputs.?) });
    if (kind != .fn_once) {
        const m: ty.Mutability = if (kind == .fn_mut) .mut else .not;
        try c.adjust(x.callee, .{ .borrow = .{ .mutability = m, .two_phase = m == .mut } }, try reference(c.ts, callee, m));
    }
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = method_id, .args = args } };
    try bounds(c, e, method_id, args);
    const elems = c.ts.items(c.ts.get(inputs.?).tuple.elems);
    const out = output orelse blk: {
        const target = try c.fresh(.general);
        const item = c.q.lang(.fn_once_output) orelse return error.MissingCallOutput;
        const pred = try c.ts.make(.{ .is_projection = .{ .def = item, .regions = 0, .args = args, .term = .of(.ty, target) } });
        try c.pending.append(c.a, .{ .pred = pred, .at = e });
        break :blk target;
    };
    // An impl or a trait object can fix the inputs before any argument.
    for (elems) |v| if (v.term().isLocal()) {
        try solve(c, false);
        break;
    };
    const all = try solver.concat(c.ts, elems, &.{.of(.ty, out)});
    const sig = try c.ts.make(.{ .sig = .{ .tys = all, .flags = .{}, .abi = .empty } });
    return try arguments(c, e, x.args, sig, false, expected);
}

const Overloaded = struct { kind: ty.ClosureKind, inputs: T, parent: Def };

// Trait objects and impls, such as the ones for `Box<F>`.
fn implemented(c: anytype, count: usize, callee: T) !?Overloaded {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return null;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
    const elems = try c.a.alloc(ty.Arg, count);
    for (elems) |*v| v.* = .of(.ty, try c.table.fresh(.ty, .general));
    const inputs = try c.ts.make(.{ .tuple = .{ .elems = try c.ts.list(elems) } });
    const args = try c.ts.list(&.{ .of(.ty, callee), .of(.ty, inputs) });
    var seen: std.AutoHashMapUnmanaged(T, bool) = .empty;
    inline for (.{ .@"fn", .fn_mut, .fn_once }, .{ ty.ClosureKind.fn_, .fn_mut, .fn_once }) |item, kind| {
        if (c.q.lang(item)) |tr|
            if (try s.mayApply(try s.traitGoal(tr, args), &seen)) return .{ .kind = kind, .inputs = inputs, .parent = tr };
    }
    return null;
}

const Method = @FieldType(hir.Node, "method");

const reference = @import("ops.zig").reference;

pub fn method(c: anytype, e: Expr, x: Method, expected: ?T) anyerror!T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "inherentImpls")) return error.MethodFacts;
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    var initial = c.table.shallow(try c.expr(x.receiver, null));
    if (c.ts.tag(initial) == .infer and c.pending.items.len != 0) {
        try solve(c, false);
        initial = c.table.shallow(initial);
    }
    const sig = try select(c, e, x, initial);
    return arguments(c, e, x.args, sig, true, expected);
}

// Keep the solver and its cache off recursive expression frames.
fn select(c: anytype, e: Expr, x: Method, initial: T) !T {
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
    var hidden = false;
    var overloaded = false;
    const start = if (comptime @hasField(@TypeOf(c.*), "changes")) c.changes.items.len else 0;
    var base = initial;
    var array: ?T = null;
    for (0..64) |_| {
        // A reference can expose a projection that was never a call result.
        // Bound-only projections still participate through their item bounds.
        if (c.ts.tag(base) == .alias and c.ts.get(base).alias.kind == .projection) {
            switch ((try s.normalize(&base)).status) {
                .yes => base = c.table.shallow(base),
                .no, .ambiguous => {},
                .overflow => return error.MethodPredicateOverflow,
            }
        }
        const kind = c.ts.get(base);
        if (kind == .infer and kind.infer.kind == .general) return error.InferredMethodReceiver;
        const Step = enum { value, shared, mutable, const_ptr };
        for ([_]Step{ .value, .shared, .mutable, .const_ptr }) |step| {
            const target = switch (step) {
                .value => if (array == null) base else continue,
                .shared => try reference(c.ts, base, .not),
                .mutable => try reference(c.ts, base, .mut),
                .const_ptr => if (kind == .ptr and kind.ptr.mutability == .mut)
                    try c.ts.make(.{ .ptr = .{ .ty = kind.ptr.ty, .mutability = .not } })
                else
                    continue,
            };
            const cand = try assoc.probe(c, &s, e, x.name, if (step == .const_ptr) target else base, target, &hidden) orelse continue;
            if (overloaded and (step == .mutable or (step == .value and kind == .ref and kind.ref.mutability == .mut))) try @import("operator.zig").makeMutable(c, x.receiver, initial, start);
            const m = try assoc.attempt(c, &s, e, target, cand, true, true) orelse return error.MethodProbeChanged;
            if (x.args_generic) |syntax| try assoc.explicit(c, e, cand.item, m.args, syntax);
            switch (step) {
                .value => if (kind == .ref) {
                    try c.adjust(x.receiver, .{ .deref = null }, kind.ref.ty);
                    try c.adjust(x.receiver, .{ .borrow = .{ .mutability = kind.ref.mutability, .two_phase = kind.ref.mutability == .mut } }, target);
                },
                .shared, .mutable => {
                    const mut: ty.Mutability = if (step == .shared) .not else .mut;
                    try c.adjust(x.receiver, .{ .borrow = .{ .mutability = mut, .two_phase = mut == .mut } }, if (array) |a| try reference(c.ts, a, mut) else target);
                    if (array != null) try c.adjust(x.receiver, .unsize, target);
                },
                .const_ptr => try c.adjust(x.receiver, .mut_to_const_ptr, target),
            }
            c.resolution[@backingInt(e)] = .{ .item = .{ .def = cand.item, .args = m.args } };
            return m.sig;
        }
        switch (kind) {
            .ref => |r| {
                base = c.table.shallow(r.ty);
                try c.adjust(x.receiver, .{ .deref = null }, base);
            },
            .array => |a| {
                array = base;
                base = try c.ts.make(.{ .slice = .{ .elem = a.elem } });
            },
            .adt, .param, .dynamic => {
                base = try @import("operator.zig").deref(c, &s, base) orelse break;
                try c.adjust(x.receiver, .{ .deref = .not }, base);
                overloaded = true;
            },
            .alias => return error.UnnormalizedReceiver,
            else => break,
        }
    } else return error.MethodDerefDepth;
    if (hidden) return error.PrivateMethod;
    return c.fault(e, .no_method, initial, .err);
}

test "rust.body method dereferences, probes, borrows and discharges bounds" {
    const defs = @import("../../names/defs.zig");
    const Q = struct {
        const Self = @This();
        const owner = Def.fromRaw(0);
        const parent_def = Def.fromRaw(1);
        const func = Def.fromRaw(2);
        const tr = Def.fromRaw(3);
        const rule = Def.fromRaw(4);
        const incomplete = Def.fromRaw(5);
        const other = Def.fromRaw(6);
        inherent: query.Impl,
        impl_rule: query.Impl,
        sig: T,
        goals: [1]T,
        pub fn inherentImpls(_: *Self, key: query.SelfKey) []const Def {
            return if (key == .prim and key.prim == .i32) &.{ incomplete, parent_def } else &.{};
        }
        pub fn children(_: *Self, d: Def) []const Def {
            return if (d == parent_def) &.{func} else &.{other};
        }
        pub fn traitsInScope(_: *Self, _: defs.Place) []const Def {
            return &.{};
        }
        pub fn kind(_: *Self, d: Def) defs.Kind {
            return if (d == func or d == other) .assoc_fn else .impl;
        }
        pub fn name(_: *Self, d: Def) ids.Symbol {
            return if (d == other) @fromBackingInt(1) else .empty;
        }
        pub fn visible(_: *Self, _: Def, _: Def) bool {
            return true;
        }
        pub fn impl(q: *Self, d: Def) query.Error!*const query.Impl {
            if (d == incomplete) return error.Reported;
            return if (d == parent_def) &q.inherent else &q.impl_rule;
        }
        pub fn signature(q: *Self, _: Def) query.Error!query.Signature {
            return .{ .sig = q.sig, .regions = 0, .constness = .not, .has_self = true };
        }
        pub fn predicates(q: *Self, d: Def) query.Error![]const T {
            return if (d == func) &q.goals else &.{};
        }
        pub const itemBounds = predicates;
        pub const superPredicates = predicates;
        pub fn parent(_: *Self, _: Def) ?Def {
            return null;
        }
        pub fn lang(_: *Self, comptime _: query.LangItem) ?Def {
            return null;
        }
        pub fn langOf(_: *Self, _: Def) ?query.LangItem {
            return null;
        }
        pub fn generics(_: *Self, _: Def) query.Error!*const query.Generics {
            return &.{ .parent = null, .start = 0, .own = &.{}, .late_regions = 0, .has_self = false };
        }
        pub fn trait(_: *Self, _: Def) query.Error!*const query.Trait {
            return &.{ .items = &.{}, .flags = .{} };
        }
        pub fn adt(_: *Self, _: Def) query.Error!*const query.Adt {
            return error.Reported;
        }
        pub fn typeOf(_: *Self, _: Def) query.Error!T {
            return error.Reported;
        }
        pub fn callable(_: *Self, _: Def) query.Error!query.Callable {
            return error.Reported;
        }
        pub fn coroutine(_: *Self, _: Def) query.Error!query.Coroutine {
            return error.Reported;
        }
        const Iter = struct {
            want: @import("../../types/match.zig").Shape = .{},
            remaining: ?Def,
            pub fn learn(_: *Iter, _: @import("../../types/match.zig").Shape) void {}
            pub fn next(it: *@This()) ?Def {
                defer it.remaining = null;
                return it.remaining;
            }
        };
        pub fn implsOf(_: *Self, d: Def, _: query.SelfKey) Iter {
            return .{ .remaining = if (d == tr) rule else null };
        }
    };
    const Context = struct {
        a: std.mem.Allocator,
        ts: ty.Types,
        table: @import("../../types/infer.zig").Table,
        cache: *solver.Cache,
        q: *Q,
        b: *const hir.Body,
        pending: std.ArrayList(Goal) = .empty,
        resolution: [1]typed.Resolution = .{.builtin},
        edition: ids.Edition = .rust2024,
        adjusted: [2]typed.Kind = undefined,
        n: usize = 0,
        input: T,
        pub fn written(_: *@This(), _: hir.TyNode, _: @FieldType(typed.Typed.Annotation, "on")) !T {
            return error.UnexpectedAnnotation;
        }
        pub fn expr(c: *@This(), _: Expr, _: ?T) anyerror!T {
            return c.input;
        }
        pub fn adjust(c: *@This(), _: Expr, k: typed.Kind, _: T) !void {
            c.adjusted[c.n] = k;
            c.n += 1;
        }
        pub fn fault(_: *@This(), _: Expr, _: typed.Code, _: T, _: T) error{Reported} {
            return error.Reported;
        }
    };
    const a = std.testing.allocator;
    const global = try a.create(ty.Global);
    defer a.destroy(global);
    try global.init(a);
    defer global.deinit();
    const local = try a.create(ty.Types.Local);
    defer a.destroy(local);
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = local };
    const receiver = try reference(ts, .i32, .mut);
    const args = try ts.list(&.{.of(.ty, .i32)});
    const tys = try ts.list(&.{ .of(.ty, receiver), .of(.ty, .bool) });
    var q: Q = .{
        .inherent = .{ .trait = null, .self = .i32, .items = &.{Q.func}, .has_defaults = false },
        .impl_rule = .{ .trait = .{ .def = Q.tr, .args = args, .polarity = .positive, .constness = .not }, .self = .i32, .items = &.{}, .has_defaults = false },
        .sig = try ts.make(.{ .sig = .{ .tys = tys, .flags = .{}, .abi = .empty } }),
        .goals = .{try ts.make(.{ .is_trait = .{ .trait = Q.tr, .args = args, .regions = 0, .polarity = .positive, .constness = .not } })},
    };
    const e: Expr = @fromBackingInt(0);
    var b: hir.Body = undefined;
    b.owner = Q.owner;
    b.extra = &.{};
    b.expr_origins = &.{.{ .place = .{ .node = .none, .buffer = @fromBackingInt(0) }, .token = @fromBackingInt(0) }};
    var cache: solver.Cache = .{};
    var c: Context = .{ .cache = &cache, .a = a, .ts = ts, .q = &q, .b = &b, .table = .init(a, ts), .input = receiver };
    defer c.table.deinit();
    defer c.pending.deinit(a);
    const out = try method(&c, e, .{ .receiver = @fromBackingInt(1), .args = .{}, .name = .empty, .args_generic = null }, null);
    try solve(&c, true);
    try std.testing.expectEqual(T.bool, out);
    try std.testing.expectEqual(Q.func, c.resolution[0].item.def);
    try std.testing.expect(c.n == 2 and c.adjusted[0] == .deref and c.adjusted[1].borrow.two_phase);
    try std.testing.expectEqual(0, c.pending.items.len);
    const p: hir.Path = .{ .base = .{ .res = .{ .prim = .i32 } }, .args = &.{}, .rest = &.{.empty} };
    const item = try path(&c, e, &p);
    try solve(&c, true);
    try std.testing.expectEqual(Q.func, ts.get(item).fn_def.def);

    var probes: std.AutoHashMapUnmanaged(T, bool) = .empty;
    defer probes.deinit(a);
    var s = solver.Solver(*Q).init(&q, &c.table, &cache, .no_args);
    const before = cache.evaluations.load(.monotonic);
    for (0..2) |_| {
        const unknown = try c.table.fresh(.ty, .general);
        const goal = try s.traitGoal(Q.tr, try ts.list(&.{.of(.ty, unknown)}));
        try std.testing.expect(try s.mayApply(goal, &probes));
        try std.testing.expectEqual(unknown, c.table.shallow(unknown));
    }
    try std.testing.expectEqual(before + 1, cache.evaluations.load(.monotonic));
    const wrong = try s.traitGoal(Q.tr, try ts.list(&.{.of(.ty, .bool)}));
    try std.testing.expect(!try s.mayApply(wrong, &probes));
}
