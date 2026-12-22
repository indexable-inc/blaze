//! Probe with snapshots. Only definition ids survive a failed probe.
const std = @import("std");
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const query = @import("../../items/query.zig");
const fold = @import("../../types/fold.zig");
const eq = @import("../../types/relate.zig").eq;
const solver = @import("../../types/solve/root.zig");
const T = ty.Term;
const Def = ids.Def;
const Expr = hir.Expr;

pub const Goal = struct { at: Expr, pred: T };

fn environment(c: anytype) !T {
    var list: std.ArrayList(ty.Arg) = .empty;
    defer list.deinit(c.a);
    var d = c.b.owner;
    for (0..64) |_| {
        for (try c.q.predicates(d)) |pred| try list.append(c.a, .of(.ty, try fold.eraseFree(c.ts, pred)));
        const parent = c.q.parent(d) orelse break;
        switch (c.q.kind(parent)) {
            .impl, .trait, .fn_, .assoc_fn => d = parent,
            else => break,
        }
    } else return error.PredicateParentDepth;
    return c.ts.list(list.items);
}

pub fn solve(c: anytype, final: bool) anyerror!void {
    if (c.pending.items.len == 0) return;
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    if (comptime !@hasDecl(@TypeOf(c.q.*), "implsOf")) return error.PredicateFacts;
    var cache: solver.Cache = .{};
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, &cache, try environment(c));
    var rounds: usize = 0;
    while (c.pending.items.len != 0) : (rounds += 1) {
        if (rounds == 96) return error.ObligationDepth;
        const before = c.pending.items.len;
        var left: usize = 0;
        for (c.pending.items) |g| {
            const result = try s.prove(g.pred);
            switch (result.status) {
                .yes => {},
                .no => return c.fault(g.at, if (c.ts.tag(g.pred) == .is_projection) .projection_mismatch else .unsatisfied_bound, g.pred, .err),
                .overflow => return error.ObligationOverflow,
                .ambiguous => {
                    c.pending.items[left] = g;
                    left += 1;
                },
            }
        }
        c.pending.shrinkRetainingCapacity(left);
        if (left == before) {
            if (final) return c.fault(c.pending.items[0].at, .type_annotations_needed, c.pending.items[0].pred, .err);
            return;
        }
    }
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
    for (try c.q.predicates(def)) |pred| {
        const goal = try fold.eraseFree(c.ts, try fold.subst(c.ts, pred, args));
        try c.pending.append(c.a, .{ .at = at, .pred = goal });
    }
}

pub fn path(c: anytype, e: Expr, p: *const hir.Path) anyerror!T {
    if (p.rest.len != 0) return error.AssociatedPath;
    if (p.args.len != 0) return error.ExplicitPathArguments;
    const def = switch (p.base) {
        .res => |r| switch (r) {
            .def => |d| d,
            else => return error.ValueResolution,
        },
        .lang => |item| if (comptime @hasDecl(@TypeOf(c.q.*), "lang")) switch (item) {
            inline else => |l| c.q.lang(l) orelse return error.MissingLangItem,
        } else return error.LanguageItemFacts,
        else => return error.QualifiedPath,
    };
    const args = try freshArgs(c, def);
    try bounds(c, e, def, args);
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = def, .args = args } };
    return switch (c.q.kind(def)) {
        .fn_ => c.ts.make(.{ .fn_def = .{ .def = def, .args = args } }),
        .constructor, .const_, .static => fold.erase(c.ts, try fold.subst(c.ts, try c.q.typeOf(def), args)),
        else => error.ValueItemKind,
    };
}

fn signature(c: anytype, def: Def, args: T) !T {
    const s = try c.q.signature(def);
    if (s.is_async) return error.AsyncCall;
    return fold.erase(c.ts, try fold.subst(c.ts, s.sig, args));
}

fn deferProjections(c: anytype, at: Expr, term: T) !T {
    if (!c.ts.flags(term).has_alias) return term;
    const relate = @import("../../types/relate.zig");
    var obligations: std.ArrayList(relate.Deferred) = .empty;
    defer obligations.deinit(c.a);
    const result = try relate.generalize(&c.table, term, &obligations);
    for (obligations.items) |o| {
        const alias = switch (c.ts.get(o.alias)) {
            .alias => |a| a,
            else => return error.UnevaluatedArgument,
        };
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
    // Seed argument expectations from the output, but leave an outer
    // coercion site free to accept a non-identical result.
    if (expected) |t| if (out.isLocal()) {
        _ = try eq(&c.table, out, t);
    };
    const inputs = all[@intFromBool(receiver) .. all.len - 1];
    for (c.b.list(args), inputs) |a, param| _ = try c.expr(a, c.table.shallow(param.term()));
    return out;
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
        .closure => |cl| {
            const found = try c.lambda.get(cl.def);
            const m: ty.Mutability = if (found.kind == .fn_mut) .mut else .not;
            try c.adjust(x.callee, .{ .borrow = .{ .mutability = m, .two_phase = m == .mut } }, try reference(c.ts, callee, m));
            c.resolution[@backingInt(e)] = .{ .item = .{ .def = cl.def, .args = cl.args } };
            return arguments(c, e, x.args, found.signature.sig, false, expected);
        },
        .fn_ptr => |p| {
            c.resolution[@backingInt(e)] = .builtin;
            return arguments(c, e, x.args, try fold.erase(c.ts, p.sig), false, expected);
        },
        .prim, .tuple, .array, .slice, .ptr => return c.fault(e, .not_callable, callee, .err),
        else => return error.CallableTrait,
    };
    return error.CallDerefDepth;
}

const Candidate = struct { parent: Def, item: Def, is_trait: bool };
const Match = struct { args: T, sig: T };
const Method = @FieldType(hir.Node, "method");

fn attempt(c: anytype, s: anytype, at: Expr, target: T, cand: Candidate, commit: bool) anyerror!?Match {
    if (!(try c.q.signature(cand.item)).has_self) return null;
    const snap = c.table.snapshot();
    const n = c.pending.items.len;
    var accept = false;
    defer {
        if (accept) c.table.commit(snap) else {
            c.table.rollback(snap);
            c.pending.shrinkRetainingCapacity(n);
        }
    }
    const args = try freshArgs(c, cand.item);
    const sig = try signature(c, cand.item, args);
    const tys = c.ts.items(c.ts.get(sig).sig.tys);
    if (tys.len < 2) return error.MissingReceiver;
    if (c.ts.flags(tys[0].term()).has_alias) return error.ReceiverAlias;
    if (!try eq(&c.table, target, tys[0].term())) return null;
    if (cand.is_trait) {
        const count = (try c.q.generics(cand.parent)).count();
        const all = c.ts.items(args);
        if (count == 0 or count > all.len) return error.TraitMethodArguments;
        const goal = try s.traitGoal(cand.parent, try c.ts.list(all[0..count]));
        try c.pending.append(c.a, .{ .at = at, .pred = goal });
    }
    try bounds(c, at, cand.parent, args);
    try bounds(c, at, cand.item, args);
    for (c.pending.items[n..]) |g| switch ((try s.prove(g.pred)).status) {
        .no => return null,
        .yes, .ambiguous => {},
        .overflow => return error.MethodPredicateOverflow,
    };
    accept = commit;
    return if (commit) .{ .args = args, .sig = sig } else .{ .args = .no_args, .sig = .err };
}

fn probe(c: anytype, s: anytype, at: Expr, x: Method, base: T, target: T, hidden: *bool) !?Candidate {
    const kind = c.ts.get(base);
    const origin = c.b.expr_origins[@backingInt(at)];
    for ([_]bool{ false, true }) |is_trait| {
        var chosen: ?Candidate = null;
        const parents = if (is_trait) c.q.traitsInScope(origin.place) else c.q.inherentImpls(.of(c.ts, base));
        for (parents) |parent| {
            const items = if (is_trait) blk: {
                const tr = try c.q.trait(parent);
                if (tr.flags.skip_array_method and kind == .array and (c.edition == .rust2015 or c.edition == .rust2018)) continue;
                if (tr.flags.skip_boxed_slice_method and kind == .adt and c.edition != .rust2024 and c.edition != .blaze and c.q.lang(.owned_box) == kind.adt.def) {
                    const args = c.ts.items(kind.adt.args);
                    if (args.len != 0 and c.ts.tag(args[0].term()) == .slice) continue;
                }
                break :blk tr.items;
            } else (try c.q.impl(parent)).items;
            for (items) |item| {
                if (c.q.kind(item) != .assoc_fn or c.q.name(item) != x.name) continue;
                const candidate: Candidate = .{ .item = item, .parent = parent, .is_trait = is_trait };
                if (try attempt(c, s, at, target, candidate, false) == null) continue;
                if (!is_trait) {
                    if (!try @import("../visibility.zig").visible(c.q, item, c.b.owner)) {
                        hidden.* = true;
                        continue;
                    }
                }
                if (chosen) |other| if (other.item != item) return c.fault(at, .ambiguous_method, target, .err);
                chosen = candidate;
            }
        }
        if (chosen != null) return chosen;
    }
    return null;
}

const reference = @import("ops.zig").reference;

pub fn method(c: anytype, e: Expr, x: Method, expected: ?T) anyerror!T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "inherentImpls")) return error.MethodFacts;
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    if (x.args_generic != null) return error.ExplicitMethodArguments;
    const initial = c.table.shallow(try c.expr(x.receiver, null));
    const sig = try select(c, e, x, initial);
    return arguments(c, e, x.args, sig, true, expected);
}

// Keep the solver and its cache off recursive expression frames.
fn select(c: anytype, e: Expr, x: Method, initial: T) !T {
    var cache: solver.Cache = .{};
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, &cache, try environment(c));
    var hidden = false;
    var overloaded = false;
    var base = initial;
    var array: ?T = null;
    for (0..64) |_| {
        const kind = c.ts.get(base);
        if (kind == .infer) return error.InferredMethodReceiver;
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
            const cand = try probe(c, &s, e, x, if (step == .const_ptr) target else base, target, &hidden) orelse continue;
            if (overloaded and (step == .mutable or (step == .value and kind == .ref and kind.ref.mutability == .mut))) return error.MutableTraitAutoderef;
            const m = try attempt(c, &s, e, target, cand, true) orelse return error.MethodProbeChanged;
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
                const target = c.q.lang(.deref_target) orelse return error.MissingDerefTarget;
                const next = try c.table.fresh(.ty, .general);
                const args = try c.ts.list(&.{.of(.ty, base)});
                const pred = try c.ts.make(.{ .is_projection = .{ .regions = 0, .def = target, .args = args, .term = .of(.ty, next) } });
                switch ((try s.prove(pred)).status) {
                    .yes => {
                        base = c.table.shallow(next);
                        try c.adjust(x.receiver, .{ .deref = .not }, base);
                        overloaded = true;
                    },
                    .no => break,
                    .ambiguous => return error.AmbiguousDerefTarget,
                    .overflow => return error.MethodDerefDepth,
                }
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
        inherent: query.Impl,
        impl_rule: query.Impl,
        sig: T,
        goals: [1]T,
        pub fn inherentImpls(_: *Self, key: query.SelfKey) []const Def {
            return if (key == .prim and key.prim == .i32) &.{parent_def} else &.{};
        }
        pub fn traitsInScope(_: *Self, _: defs.Place) []const Def {
            return &.{};
        }
        pub fn kind(_: *Self, d: Def) defs.Kind {
            return if (d == func) .assoc_fn else .impl;
        }
        pub fn name(_: *Self, _: Def) ids.Symbol {
            return .empty;
        }
        pub fn visible(_: *Self, _: Def, _: Def) bool {
            return true;
        }
        pub fn impl(q: *Self, d: Def) query.Error!*const query.Impl {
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
            remaining: ?Def,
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
        q: *Q,
        b: *const hir.Body,
        pending: std.ArrayList(Goal) = .empty,
        resolution: [1]typed.Resolution = .{.builtin},
        edition: ids.Edition = .rust2024,
        adjusted: [2]typed.Kind = undefined,
        n: usize = 0,
        input: T,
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
    var c: Context = .{ .a = a, .ts = ts, .q = &q, .b = &b, .table = .init(a, ts), .input = receiver };
    defer c.table.deinit();
    defer c.pending.deinit(a);
    const out = try method(&c, e, .{ .receiver = @fromBackingInt(1), .args = .{}, .name = .empty, .args_generic = null }, null);
    try solve(&c, true);
    try std.testing.expectEqual(T.bool, out);
    try std.testing.expectEqual(Q.func, c.resolution[0].item.def);
    try std.testing.expect(c.n == 2 and c.adjusted[0] == .deref and c.adjusted[1].borrow.two_phase);
    try std.testing.expectEqual(0, c.pending.items.len);
}
