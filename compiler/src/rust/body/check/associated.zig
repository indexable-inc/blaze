//! Probe with snapshots. Only definition ids survive a failed probe.
const hir = @import("../hir.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const eq = @import("../../types/relate.zig").eq;
const solver = @import("../../types/solve/root.zig");
const T = ty.Term;
const Def = ids.Def;
const Expr = hir.Expr;

const calls = @import("calls.zig");
const Candidate = struct { parent: Def, item: Def, is_trait: bool };
const Match = struct { args: T, sig: T };

pub fn attempt(c: anytype, s: anytype, at: Expr, target: T, cand: Candidate, dot: bool, commit: bool) anyerror!?Match {
    if (dot and !(try c.q.signature(cand.item)).has_self) return null;
    const snap = c.table.snapshot();
    const n = c.pending.items.len;
    var accept = false;
    defer {
        if (accept) c.table.commit(snap) else {
            c.table.rollback(snap);
            c.pending.shrinkRetainingCapacity(n);
        }
    }
    const args = try calls.freshArgs(c, cand.item);
    if (cand.is_trait) try traitBound(c, at, cand.parent, args);
    var sig: T = .err;
    const required = if (dot) blk: {
        sig = try calls.signature(c, cand.item, args);
        const tys = c.ts.items(c.ts.get(sig).sig.tys);
        if (tys.len < 2) return error.MissingReceiver;
        break :blk tys[0].term();
    } else if (cand.is_trait) c.ts.items(args)[0].term() else try fold.erase(c.ts, try fold.subst(c.ts, (try c.q.impl(cand.parent)).self, args));
    if (c.ts.flags(required).has_alias) return error.ReceiverAlias;
    if (!try eq(&c.table, target, required)) return null;
    try calls.bounds(c, at, cand.parent, args);
    try calls.bounds(c, at, cand.item, args);
    for (c.pending.items[n..]) |g| switch ((try s.prove(g.pred)).status) {
        .no => return null,
        .yes, .ambiguous => {},
        .overflow => return error.MethodPredicateOverflow,
    };
    accept = commit;
    return if (commit) .{ .args = args, .sig = sig } else .{ .args = .no_args, .sig = .err };
}

pub fn probe(c: anytype, s: anytype, at: Expr, name: ids.Symbol, base: T, receiver: ?T, hidden: *bool) !?Candidate {
    const target = receiver orelse base;
    const kind = c.ts.get(base);
    if (comptime @hasField(@TypeOf(c.q.*), "db")) {
        if (c.q.db.index.failedInherent(name).len != 0) return error.IncompleteInherentImpl;
    }
    const origin = c.b.expr_origins[@backingInt(at)];
    for ([_]bool{ false, true }) |is_trait| {
        var chosen: ?Candidate = null;
        const parents = if (is_trait) c.q.traitsInScope(origin.place) else c.q.inherentImpls(.of(c.ts, base));
        for (parents) |parent| {
            const items = if (comptime @hasDecl(@TypeOf(c.q.*), "children")) c.q.children(parent) else if (is_trait) (try c.q.trait(parent)).items else (try c.q.impl(parent)).items;
            for (items) |item| {
                if (c.q.name(item) != name or !isValue(c.q, item)) continue;
                if (receiver != null and c.q.kind(item) != .assoc_fn) continue;
                if (is_trait and receiver != null) {
                    const tr = try c.q.trait(parent);
                    if (tr.flags.skip_array_method and kind == .array and (c.edition == .rust2015 or c.edition == .rust2018)) continue;
                    if (tr.flags.skip_boxed_slice_method and kind == .adt and c.edition != .rust2024 and c.edition != .blaze and c.q.lang(.owned_box) == kind.adt.def) {
                        const args = c.ts.items(kind.adt.args);
                        if (args.len != 0 and c.ts.tag(args[0].term()) == .slice) continue;
                    }
                } else if (!is_trait) _ = try c.q.impl(parent);
                const candidate: Candidate = .{ .item = item, .parent = parent, .is_trait = is_trait };
                if (try attempt(c, s, at, target, candidate, receiver != null, false) == null) continue;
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

pub fn path(c: anytype, e: Expr, p: *const hir.Path) anyerror!T {
    if (p.rest.len > 1) return error.AssociatedTypeChain;
    if (p.rest.len == 1 and p.args.len == 0) return lookup(c, e, p, p.rest[0]);
    if (p.args.len > 1 or (p.args.len == 1 and (p.rest.len > 0 or p.args[0].segment != 0))) return error.ExplicitPathArguments;
    const def = switch (p.base) {
        .res => |r| switch (r) {
            .def => |d| d,
            .self_constructor => |owner| {
                if (p.args.len != 0) return error.ExplicitSelfArguments;
                const t = c.ts.get(try selfType(c, owner));
                if (t != .adt) return error.SelfConstructorType;
                return try constructor(c, e, t.adt.def, t.adt.args, null) orelse error.SelfConstructor;
            },
            else => return error.ValueResolution,
        },
        .lang => |item| if (comptime @hasDecl(@TypeOf(c.q.*), "lang")) switch (item) {
            inline else => |l| c.q.lang(l) orelse return error.MissingLangItem,
        } else return error.LanguageItemFacts,
        else => return error.QualifiedPath,
    };
    if (p.args.len != 0) {
        if (c.q.kind(def) != .fn_ and c.q.kind(def) != .constructor) return error.ExplicitPathArguments;
        const args = try calls.freshArgs(c, def);
        const owner = if (c.q.kind(def) == .constructor) blk: {
            const variant = c.q.parent(def) orelse return error.ConstructorParent;
            break :blk if (c.q.kind(variant) == .variant) c.q.parent(variant) orelse return error.VariantParent else variant;
        } else def;
        try explicit(c, e, owner, args, &p.args[0]);
        try calls.bounds(c, e, owner, args);
        return resolved(c, e, def, args);
    }
    return direct(c, e, def, null);
}
fn instantiate(c: anytype, def: Def, args: T) !T {
    return fold.erase(c.ts, try fold.subst(c.ts, try c.q.typeOf(def), args));
}

fn resolved(c: anytype, e: Expr, def: Def, args: T) !T {
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = def, .args = args } };
    return switch (c.q.kind(def)) {
        .fn_, .assoc_fn => c.ts.make(.{ .fn_def = .{ .def = def, .args = args } }),
        .constructor, .static, .const_, .assoc_const => instantiate(c, def, args),
        else => error.ValueItemKind,
    };
}

fn constructor(c: anytype, e: Expr, owner: Def, args: T, name: ?ids.Symbol) !?T {
    const adt = try c.q.adt(owner);
    if ((name != null) != (adt.kind == .enum_)) return null;
    for (adt.variants) |v| {
        if (name) |n| if (c.q.name(v.def) != n) continue;
        const def = v.constructor orelse return error.RecordAsConstructor;
        try calls.bounds(c, e, owner, args);
        return try resolved(c, e, def, args);
    }
    return null;
}

fn selfType(c: anytype, owner: Def) !T {
    if (c.q.kind(owner) == .trait) {
        if (comptime @hasDecl(@TypeOf(c.q.*), "param")) return c.q.param(owner);
        return error.TraitSelfFacts;
    }
    return fold.erase(c.ts, try c.q.typeOf(owner));
}

fn typeBase(c: anytype, e: Expr, p: *const hir.Path) !T {
    return switch (p.base) {
        .ty => |node| c.written(node, .{ .expr = e }),
        .res => |r| switch (r) {
            .prim => |prim| T.prim(prim),
            .self_type, .self_constructor => |d| selfType(c, d),
            .def => |d| switch (c.q.kind(d)) {
                .param_type, .param_impl => c.q.typeOf(d),
                .struct_, .union_, .enum_, .type_alias, .foreign_type => blk: {
                    const args = try calls.freshArgs(c, d);
                    try calls.bounds(c, e, d, args);
                    break :blk instantiate(c, d, args);
                },
                else => error.PathBaseKind,
            },
            else => error.PathBaseResolution,
        },
        .lang, .qualified => error.PathBaseKind,
    };
}

fn traitBound(c: anytype, at: Expr, parent: Def, args: T) !void {
    const count = (try c.q.generics(parent)).count();
    const all = c.ts.items(args);
    if (count == 0 or count > all.len) return error.TraitMethodArguments;
    const goal = try c.ts.make(.{ .is_trait = .{
        .trait = parent,
        .args = try c.ts.list(all[0..count]),
        .regions = 0,
        .polarity = .positive,
        .constness = .not,
    } });
    try c.pending.append(c.a, .{ .at = at, .pred = goal });
}

fn direct(c: anytype, e: Expr, def: Def, subject: ?T) !T {
    const args = try calls.freshArgs(c, def);
    switch (c.q.kind(def)) {
        .assoc_fn, .assoc_const => {
            const parent = c.q.parent(def) orelse return error.AssociatedParent;
            if (c.q.kind(parent) != .trait) return error.UnqualifiedImplMember;
            try traitBound(c, e, parent, args);
            if (subject) |t| if (!try eq(&c.table, c.ts.items(args)[0].term(), t)) return error.TraitSubject;
            try calls.bounds(c, e, parent, args);
        },
        .constructor => {
            const variant = c.q.parent(def) orelse return error.ConstructorParent;
            const owner = if (c.q.kind(variant) == .variant) c.q.parent(variant) orelse return error.VariantParent else variant;
            try calls.bounds(c, e, owner, args);
        },
        .variant => {
            const owner = c.q.parent(def) orelse return error.VariantParent;
            return try constructor(c, e, owner, args, c.q.name(def)) orelse error.VariantConstructor;
        },
        .param_const => {
            if (comptime !@hasDecl(@TypeOf(c.q.*), "param")) return error.ConstParameterFacts;
            c.resolution[@backingInt(e)] = .{ .const_param = try c.q.param(def) };
            return fold.erase(c.ts, try c.q.typeOf(def));
        },
        else => {},
    }
    try calls.bounds(c, e, def, args);
    return resolved(c, e, def, args);
}

fn traitPath(c: anytype, e: Expr, tr: Def, name: ids.Symbol, subject: ?T) !T {
    for ((try c.q.trait(tr)).items) |d| {
        if (c.q.name(d) == name and isValue(c.q, d)) return direct(c, e, d, subject);
    }
    return error.TraitValueMember;
}

fn lookup(c: anytype, e: Expr, p: *const hir.Path, name: ids.Symbol) anyerror!T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "inherentImpls")) return error.AssociatedFacts;
    switch (p.base) {
        .qualified => |q| return traitPath(c, e, q.trait, name, try c.written(q.self, .{ .expr = e })),
        .res => |r| if (r == .def and c.q.kind(r.def) == .trait) return traitPath(c, e, r.def, name, null),
        else => {},
    }
    const base = c.table.shallow(try typeBase(c, e, p));
    switch (c.ts.get(base)) {
        .adt => |a| if (c.q.kind(a.def) == .enum_) {
            if (try constructor(c, e, a.def, a.args, name)) |t| return t;
        },
        .alias => return error.UnnormalizedPathBase,
        .infer => return error.InferredPathBase,
        else => {},
    }
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    var cache: solver.Cache = .{};
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, &cache, try calls.environment(c));
    var hidden = false;
    const candidate = try probe(c, &s, e, name, base, null, &hidden) orelse {
        if (hidden) return error.PrivateAssociatedValue;
        return c.fault(e, .no_method, base, .err);
    };
    const m = try attempt(c, &s, e, base, candidate, false, true) orelse return error.AssociatedProbeChanged;
    return resolved(c, e, candidate.item, m.args);
}

fn isValue(q: anytype, d: Def) bool {
    return q.kind(d) == .assoc_fn or q.kind(d) == .assoc_const;
}

pub fn explicit(c: anytype, e: Expr, def: Def, args: T, syntax: *const hir.Path.Args) anyerror!void {
    const g = try c.q.generics(def);
    const all = c.ts.items(args);
    var i: usize = 0;
    for (g.own, g.start..) |param, position| {
        if (param.synthetic) continue;
        if (param.sort == .region and syntax.inferred_lifetimes) continue;
        const variable = all[position].term();
        const value = if (i == syntax.explicit.len) blk: {
            const default = param.default orelse return c.fault(e, .wrong_generic_count, .err, .err);
            break :blk try fold.erase(c.ts, try fold.subst(c.ts, default.term(), args));
        } else blk: {
            const arg = syntax.explicit[i];
            i += 1;
            switch (arg) {
                .ty => |node| {
                    if (param.sort != .ty) return error.GenericArgumentSort;
                    break :blk try c.written(node, .{ .expr = e });
                },
                .infer => if (param.sort != .region) continue else return error.GenericArgumentSort,
                .lifetime => if (param.sort == .region) continue else return error.GenericArgumentSort,
                .const_ => return error.ExplicitConstArgument,
            }
        };
        if (!try eq(&c.table, variable, value)) return c.fault(e, .mismatched_types, variable, value);
    }
    if (i != syntax.explicit.len) return c.fault(e, .wrong_generic_count, .err, .err);
}
