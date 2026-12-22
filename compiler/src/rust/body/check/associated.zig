//! Probe with snapshots. Only definition ids survive a failed probe.
const hir = @import("../hir.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const eq = @import("../../types/relate.zig").eq;
const solver = @import("../../types/solve/root.zig");
const scope = @import("scope.zig");
const T = ty.Term;
const Def = ids.Def;
const Expr = hir.Expr;

const calls = @import("calls.zig");
/// `self` is the parameter or object whose bound names the trait: only that type has the method, not a `Box` of it.
pub const Candidate = struct { parent: Def, item: Def, is_trait: bool, self: ?T = null };
const Match = struct { args: T, sig: T, receiver: ?T = null };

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
    var args = try calls.freshArgs(c, cand.item);

    var sig: T = .err;
    const required = if (dot) blk: {
        sig = try calls.signature(c, cand.item, args);
        const tys = c.ts.items(c.ts.get(sig).sig.tys);
        if (tys.len < 2) return error.MissingReceiver;
        break :blk tys[0].term();
    } else if (cand.is_trait) c.ts.items(args)[0].term() else try fold.erase(c.ts, try fold.subst(c.ts, (try c.q.impl(cand.parent)).self, args));
    if (c.ts.flags(required).has_alias) return error.ReceiverAlias;
    if (cand.self) |self| if (!try eq(&c.table, c.ts.items(args)[0].term(), self)) return null;
    if (!try eq(&c.table, target, required)) return null;
    var receiver: ?T = null;
    if (commit) {
        const wrapped = try scope.arguments(c, at, if (cand.is_trait) cand.parent else null, cand.parent, cand.item, args);
        if (c.ts.flags(wrapped).has_via and wrapped != try c.table.resolve(args)) {
            args = wrapped;
            if (dot) {
                sig = try calls.signature(c, cand.item, args);
                receiver = c.ts.items(c.ts.get(sig).sig.tys)[0].term();
            }
        }
    }
    if (cand.is_trait) {
        const scoped = if (commit) null else try scope.mayApply(c, try traitGoal(c, cand.parent, args));
        if (scoped) |holds| return if (holds) .{ .args = .no_args, .sig = .err } else null;
        if (!commit and !try possibleHead(c, s.env, cand.parent, c.table.shallow(c.ts.items(args)[0].term()))) return null;
        try traitBound(c, at, cand.parent, args);
    }
    if (commit and !cand.is_trait) {
        const mark = c.table.owed.items.len;
        try s.oweHeader(cand.parent, (try c.q.impl(cand.parent)).self, args);
        for (c.table.owed.items[mark..]) |*o| o.at = at;
    }
    if (commit or !cand.is_trait) try calls.bounds(c, at, cand.parent, args);
    if (commit) {
        try calls.bounds(c, at, cand.item, args);
    } else if (cand.is_trait and comptime @hasField(@TypeOf(c.*), "method_goals")) {
        const self = c.table.shallow(c.ts.items(args)[0].term());
        const pred = c.pending.items[n].pred;
        if (c.ts.tag(self) == .infer and c.ts.get(self).infer.kind != .general) {
            if (!try numericCandidate(c, s, cand.parent, self, pred)) return null;
        } else if (!try s.mayApply(pred, &c.method_goals)) return null;
    } else for (c.pending.items[n..]) |g| switch ((try s.prove(g.pred)).status) {
        .no => return null,
        .yes, .ambiguous => {},
        .overflow => return error.MethodPredicateOverflow,
    };
    accept = commit;
    return if (commit) .{ .args = args, .sig = sig, .receiver = receiver } else .{ .args = .no_args, .sig = .err };
}

// Probe only the finite numeric family. Arguments and fallback still
// determine the actual width after method selection.
fn numericCandidate(c: anytype, s: anytype, tr: Def, self: T, pred: T) !bool {
    for (@import("std").enums.values(ty.Prim)) |prim| {
        const snap = c.table.snapshot();
        defer c.table.rollback(snap);
        const t = T.prim(prim);
        if (!try eq(&c.table, self, t)) continue;
        if (!try possibleHead(c, s.env, tr, t)) continue;
        if (try s.mayApply(pred, &c.method_goals)) return true;
    }
    return false;
}

fn possibleHead(c: anytype, env: T, tr: Def, self: T) !bool {
    const Key = @import("../../types/query.zig").SelfKey;
    if (c.ts.tag(self) == .via) return true;
    const key = Key.of(c.ts, self);
    if (key == .dynamic or c.q.langOf(tr) != null or (try c.q.trait(tr)).flags.auto) return true;
    if (key == .any) {
        if (comptime @hasField(@TypeOf(c.q.*), "db")) {
            if (c.ts.tag(self) == .param) {
                if (try c.table.loops.inside(c.ts, self)) return true;
                var blanket = c.q.db.index.blanketImpls(tr);
                if (blanket.next() != null) return true;
                var buf: [2048]u8 = undefined;
                for (try boundTraits(c, env, self, &buf)) |bound| if (bound == tr) return true;
                return false;
            }
        }
        return true;
    }
    return headed(c, env, tr, self);
}

/// Whether an impl or a where clause names a type with this constructor.
/// Reads the index only, so a "no" costs no proof.
pub fn headed(c: anytype, env: T, tr: Def, self: T) !bool {
    const Key = @import("../../types/query.zig").SelfKey;
    const key = Key.of(c.ts, self);
    var it = c.q.implsOf(tr, key);
    if (it.next() != null) return true;
    // A where clause on a concrete constructor can imply a supertrait.
    for (c.ts.items(env)) |entry| {
        const p = c.ts.get(entry.term());
        if (p != .is_trait or p.is_trait.polarity != .positive) continue;
        const args = c.ts.items(p.is_trait.args);
        if (args.len == 0) continue;
        const t = args[0].term();
        if (t == self or c.ts.tag(t) == .infer or c.ts.tag(t) == .alias) return true;
        if (t.isLocal() or self.isLocal() or c.ts.flags(t).has_param)
            if (@import("std").meta.eql(Key.of(c.ts, t), key)) return true;
    }
    return false;
}

fn inScope(c: anytype, at: Expr, name: ids.Symbol) ![]const Def {
    // Only a block with its own items answers here.
    const block = c.q.traitsInScope(c.b.expr_origins[@backingInt(at)].place);
    const cached = try c.method_names.getOrPut(c.a, .{ .scope = if (block.len == 0) null else block.ptr, .name = name });
    if (cached.found_existing) return cached.value_ptr.*;
    cached.value_ptr.* = &.{};
    const parents = c.q.traitsWithMember(name);
    if (parents.len == 0) return parents;
    const traits = if (block.len != 0) block else c.q.traitsInScope(c.q.row(c.b.owner).place);
    const entry = try c.scope.getOrPut(c.a, traits.ptr);
    const set = entry.value_ptr;
    if (!entry.found_existing) {
        set.* = .empty;
        try set.ensureTotalCapacity(c.a, @intCast(traits.len));
        for (traits) |tr| set.putAssumeCapacity(tr, {});
        // An impl brings its trait into method scope even when
        // the header names it through a qualified path.
        if (c.q.parent(c.b.owner)) |owner| {
            if (c.q.kind(owner) == .impl) {
                if ((try c.q.impl(owner)).trait) |tr| try set.put(c.a, tr.def, {});
            }
        }
    }
    var count: usize = 0;
    for (parents) |parent| count += @intFromBool(set.contains(parent));
    const result = if (count == parents.len) parents else blk: {
        const buf = try c.a.alloc(Def, count);
        var i: usize = 0;
        for (parents) |parent| if (set.contains(parent)) {
            buf[i] = parent;
            i += 1;
        };
        break :blk buf;
    };
    cached.value_ptr.* = result;
    return result;
}

// Lookup needs only trait identities. The solver checks the instantiated
// arguments, including multiple paths through the same supertrait.
fn boundTraits(c: anytype, env: T, base: T, buf: []u8) ![]const Def {
    const std = @import("std");
    var fixed = std.heap.FixedBufferAllocator.init(buf);
    const a = fixed.allocator();
    var set: std.AutoArrayHashMapUnmanaged(Def, void) = .empty;
    const kind = c.ts.get(base);
    if (kind == .dynamic) {
        for (c.ts.items(kind.dynamic.preds)) |entry| {
            const pred = c.ts.get(entry.term());
            if (pred == .exists_trait) set.put(a, pred.exists_trait.trait, {}) catch return error.MethodBoundLimit;
        }
    } else {
        for (c.ts.items(env)) |entry| {
            const pred = c.ts.get(entry.term());
            if (pred != .is_trait or pred.is_trait.polarity != .positive) continue;
            const args = c.ts.items(pred.is_trait.args);
            if (args.len == 0 or args[0].term() != base) continue;
            set.put(a, pred.is_trait.trait, {}) catch return error.MethodBoundLimit;
        }
    }
    if (comptime @hasDecl(@TypeOf(c.q.*), "superPredicates")) {
        var i: usize = 0;
        while (i < set.count()) : (i += 1) {
            for (try c.q.superPredicates(set.keys()[i])) |p| {
                const pred = c.ts.get(p);
                if (pred != .is_trait or pred.is_trait.polarity != .positive) continue;
                set.put(a, pred.is_trait.trait, {}) catch return error.MethodBoundLimit;
            }
        }
    }
    return set.keys();
}

/// What a search passed over.
pub const Miss = struct {
    private: bool = false,
    gated: bool = false,
    /// Accept a gated item: a search that found nothing else runs again so.
    open: bool = false,

    pub fn retry(m: *Miss) bool {
        defer m.open = true;
        return m.gated and !m.open;
    }
};

pub fn probe(c: anytype, s: anytype, at: Expr, name: ids.Symbol, base: T, receiver: ?T, from: enum { all, own }, miss: *Miss) !?Candidate {
    const target = receiver orelse base;
    const kind = c.ts.get(base);
    if (comptime @hasField(@TypeOf(c.q.*), "db")) {
        if (kind != .param and kind != .alias and kind != .infer) for (c.q.db.index.failedInherent(name)) |parent| {
            for (c.q.children(parent)) |item| {
                if (c.q.name(item) != name or !isValue(c.q, item)) continue;
                if (receiver == null or c.q.kind(item) == .assoc_fn) return error.IncompleteInherentImpl;
            }
        };
    }
    // Method nodes have no path resolution entry. The enclosing item
    // carries the module scope shared by its expression buffers.
    const indexed = comptime @hasField(@TypeOf(c.*), "scope") and @hasDecl(@TypeOf(c.q.*), "traitsWithMember");
    const Source = enum { inherent, bound, scope };
    for ([_]Source{ .inherent, .bound, .scope }) |source| {
        if (source == .inherent and (kind == .param or kind == .alias or kind == .infer)) continue;
        // A bound on an associated type does not bring its trait into scope.
        if (source == .bound and kind != .param and kind != .dynamic) continue;
        if (source == .scope and from == .own) continue;
        var buf: [2048]u8 = undefined;
        var chosen: ?Candidate = null;
        const is_trait = source != .inherent;
        const parents: []const Def = switch (source) {
            .inherent => c.q.inherentImpls(.of(c.ts, base)),
            .scope => if (indexed) try inScope(c, at, name) else c.q.traitsInScope(c.b.expr_origins[@backingInt(at)].place),
            .bound => try boundTraits(c, s.env, base, &buf),
        };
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
                const candidate: Candidate = .{ .item = item, .parent = parent, .is_trait = is_trait, .self = if (source == .bound) base else null };
                if (try attempt(c, s, at, target, candidate, receiver != null, false) == null) continue;
                if (!is_trait) {
                    if (!try @import("../visibility.zig").visible(c.q, item, c.b.owner)) {
                        miss.private = true;
                        continue;
                    }
                }
                // Std may add a method that a crate's own trait already has.
                if (comptime @hasDecl(@TypeOf(c.q.*), "gated")) if (!miss.open and c.q.gated(c.b.owner, item)) {
                    miss.gated = true;
                    continue;
                };
                if (chosen) |other| if (other.item != item) return c.fault(at, .ambiguous_method, target, .err);
                chosen = candidate;
            }
        }
        if (chosen != null) return chosen;
    }
    return null;
}

pub fn path(c: anytype, e: Expr, p: *const hir.Path) anyerror!T {
    if (p.args.len > 2) return error.ExplicitPathArguments;
    const result = try value(c, e, p);
    for (p.args) |*syntax| {
        if (syntax.on_owner and p.rest.len != 0) continue;
        const resolution = c.resolution[@backingInt(e)];
        if (resolution != .item) return error.ExplicitPathArguments;
        const def = resolution.item.def;
        const owner = switch (c.q.kind(def)) {
            .fn_, .assoc_fn => def,
            .constructor => try constructorOwner(c.q, def),
            else => return error.ExplicitPathArguments,
        };
        if (syntax.on_owner and c.q.kind(def) != .constructor) {
            const parent = c.q.parent(def) orelse return error.AssociatedParent;
            if (c.q.kind(parent) != .trait) return error.ExplicitPathOwner;
            try c.annotate(try explicit(c, e, parent, resolution.item.args, syntax), .{ .args = e });
            continue;
        }
        if (c.q.kind(def) == .constructor and p.args.len > 1) return error.DuplicateConstructorArguments;
        try c.annotate(try explicit(c, e, owner, resolution.item.args, syntax), .{ .args = e });
    }
    return result;
}

fn constructorOwner(q: anytype, def: Def) !Def {
    const variant = q.parent(def) orelse return error.ConstructorParent;
    return if (q.kind(variant) == .variant) q.parent(variant) orelse return error.VariantParent else variant;
}

fn value(c: anytype, e: Expr, p: *const hir.Path) anyerror!T {
    if (p.rest.len != 0) return lookup(c, e, p, p.rest[p.rest.len - 1]);
    const def = switch (p.base) {
        .res => |r| switch (r) {
            .def => |d| d,
            .self_constructor => |owner| {
                if (p.args.len != 0) return error.ExplicitSelfArguments;
                const t = c.ts.get(try selfType(c, owner));
                if (t != .adt) return error.SelfConstructorType;
                try given(c, e, try c.q.typeOf(owner));
                return try constructor(c, e, t.adt.def, t.adt.args, null) orelse error.SelfConstructor;
            },
            else => return error.ValueResolution,
        },
        .lang => |item| if (comptime @hasDecl(@TypeOf(c.q.*), "lang")) switch (item) {
            inline else => |l| c.q.lang(l) orelse return error.MissingLangItem,
        } else return error.LanguageItemFacts,
        else => return error.QualifiedPath,
    };
    return direct(c, e, def, null);
}

fn instantiate(c: anytype, def: Def, args: T) !T {
    return fold.erase(c.ts, try fold.subst(c.ts, try c.q.typeOf(def), args));
}

pub fn resolved(c: anytype, e: Expr, def: Def, args: T) !T {
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = def, .args = args } };
    return switch (c.q.kind(def)) {
        .fn_, .assoc_fn => c.ts.make(.{ .fn_def = .{ .def = def, .args = args } }),
        .constructor, .static, .const_, .assoc_const => instantiate(c, def, args),
        else => error.ValueItemKind,
    };
}

pub fn constructor(c: anytype, e: Expr, owner: Def, args: T, name: ?ids.Symbol) !?T {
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

/// The type whose constructor `e` names, with the lifetimes that the source gives.
pub fn given(c: anytype, e: Expr, raw: T) !void {
    const k = c.ts.get(raw);
    try if (k == .adt) c.annotate(k.adt.args, .{ .args = e }) else c.annotate(raw, .{ .expr = e });
}

fn selfType(c: anytype, owner: Def) !T {
    if (c.q.kind(owner) == .trait) {
        if (comptime @hasDecl(@TypeOf(c.q.*), "param")) return c.q.param(owner);
        return error.TraitSelfFacts;
    }
    return fold.erase(c.ts, try c.q.typeOf(owner));
}

/// The same type twice: in `raw` it has the lifetimes that the source gives.
const Base = struct {
    ty: T,
    raw: T,
    fn both(t: T) Base {
        return .{ .ty = t, .raw = t };
    }
};

fn typeBase(c: anytype, e: Expr, p: *const hir.Path) !Base {
    return switch (p.base) {
        .ty => |node| .{ .raw = try c.lowered(node), .ty = c.ty_nodes[@backingInt(node)] },
        .res => |r| switch (r) {
            .prim => |prim| .both(T.prim(prim)),
            .self_type, .self_constructor => |d| .{ .ty = try selfType(c, d), .raw = if (c.q.kind(d) == .trait) try selfType(c, d) else try c.q.typeOf(d) },
            .def => |d| switch (c.q.kind(d)) {
                .param_type, .param_impl => .both(try c.q.typeOf(d)),
                .struct_, .union_, .enum_, .type_alias, .foreign_type => blk: {
                    const args = try calls.freshArgs(c, d);
                    const raw = if (ownerArgs(p)) |syntax| try explicit(c, e, d, args, syntax) else args;
                    try calls.bounds(c, e, d, args);
                    break :blk .{ .ty = try instantiate(c, d, args), .raw = try fold.subst(c.ts, try c.q.typeOf(d), raw) };
                },
                else => error.PathBaseKind,
            },
            else => error.PathBaseResolution,
        },
        .lang, .qualified, .expected => error.PathBaseKind,
    };
}

pub fn traitBound(c: anytype, at: Expr, parent: Def, args: T) !void {
    try c.pending.append(c.a, .{ .at = at, .pred = try traitGoal(c, parent, args) });
}

fn traitGoal(c: anytype, parent: Def, args: T) !T {
    const count = (try c.q.generics(parent)).count();
    const all = c.ts.items(args);
    if (count == 0 or count > all.len) return error.TraitMethodArguments;
    return c.ts.make(.{ .is_trait = .{
        .trait = parent,
        .args = try c.ts.list(all[0..count]),
        .regions = 0,
        .polarity = .positive,
        .constness = .not,
    } });
}

fn direct(c: anytype, e: Expr, def: Def, subject: ?T) !T {
    const args = try calls.freshArgs(c, def);
    switch (c.q.kind(def)) {
        .assoc_fn, .assoc_const => {
            const parent = c.q.parent(def) orelse return error.AssociatedParent;
            switch (c.q.kind(parent)) {
                .trait => {
                    try traitBound(c, e, parent, args);
                    if (subject) |t| if (!try eq(&c.table, c.ts.items(args)[0].term(), t)) return error.TraitSubject;
                },
                .impl => impl: {
                    // A lang item already identifies the exact inherent member.
                    if (c.q.langOf(def) != null) break :impl;
                    if (comptime !@hasDecl(@TypeOf(c.q.*), "identity")) return error.ImplIdentity;
                    if (c.q.parent(c.b.owner) != parent) {
                        // A derive can supply a resolved inherent helper directly.
                        // Its impl parameters are inferred from this call, not Self.
                        if ((try c.q.impl(parent)).trait != null) return error.UnqualifiedTraitImplMember;
                        break :impl;
                    }
                    const fixed = c.ts.items(try fold.erase(c.ts, try c.q.identity(parent)));
                    if (fixed.len > c.ts.items(args).len) return error.ImplArgumentCount;
                    for (fixed, c.ts.items(args)[0..fixed.len]) |a, b| if (!try eq(&c.table, a.term(), b.term())) return error.ImplArguments;
                },
                else => return error.AssociatedParent,
            }
            try calls.bounds(c, e, parent, args);
        },
        .constructor => {
            const owner = try constructorOwner(c.q, def);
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

fn ownerArgs(p: *const hir.Path) ?*const hir.Path.Args {
    return if (p.args.len != 0 and p.args[0].on_owner) &p.args[0] else null;
}

fn traitPath(c: anytype, e: Expr, tr: Def, name: ids.Symbol, subject: ?T, p: *const hir.Path) !T {
    for ((try c.q.trait(tr)).items) |d| {
        if (c.q.name(d) != name or !isValue(c.q, d)) continue;
        const result = try direct(c, e, d, subject);
        const args = c.resolution[@backingInt(e)].item.args;
        // `<T as Tr>` gives omitted arguments their defaults; `Tr::f` infers them.
        const none: hir.Path.Args = .{ .segment = 0, .on_owner = true, .explicit = &.{}, .inferred_lifetimes = true };
        const syntax = ownerArgs(p) orelse if (p.base == .qualified) &none else return result;
        try c.annotate(try explicit(c, e, tr, args, syntax), .{ .args = e });
        return result;
    }
    return error.TraitValueMember;
}

/// The type named by all segments of a value path but the last.
fn chain(c: anytype, e: Expr, p: *const hir.Path) !T {
    if (comptime !@hasField(@TypeOf(c.q.*), "projection")) return error.ProjectionFacts;
    const paths = @import("../../items/paths.zig");
    const names = p.rest[0 .. p.rest.len - 1];
    var trait: ?paths.TraitRef = null;
    var self_owner: ?Def = null;
    var subject: T = switch (p.base) {
        .qualified => |q| blk: {
            const self = try c.written(q.self, .{ .expr = e });
            const args = try calls.freshArgs(c, q.trait);
            if (!try eq(&c.table, c.ts.items(args)[0].term(), self)) return error.TraitSubject;
            trait = .{ .def = q.trait, .args = args };
            break :blk self;
        },
        else => blk: {
            const base = try typeBase(c, e, p);
            try c.annotate(base.raw, .{ .expr = e });
            break :blk base.ty;
        },
    };
    if (p.base == .res and p.base.res == .self_type) self_owner = p.base.res.self_type;
    for (names, 0..) |name, i| {
        const m = if (trait) |r| try paths.member(c.q, c.b.owner, r, name) else try paths.inferred(c.q, c.b.owner, try c.table.resolve(subject), name, self_owner);
        trait = null;
        self_owner = null;
        const args = try calls.freshArgs(c, m.def);
        const prefix = c.ts.items(try fold.erase(c.ts, m.args));
        for (prefix, c.ts.items(args)[0..prefix.len]) |a, b| if (!try eq(&c.table, a.term(), b.term())) return error.TraitSubject;
        if (i + 1 == names.len) if (ownerArgs(p)) |syntax| try c.annotate(try explicit(c, e, m.def, args, syntax), .{ .expr = e });
        subject = try c.ts.make(.{ .alias = .{ .kind = .projection, .def = m.def, .args = try c.table.resolve(args) } });
    }
    return subject;
}

fn lookup(c: anytype, e: Expr, p: *const hir.Path, name: ids.Symbol) anyerror!T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "inherentImpls")) return error.AssociatedFacts;
    if (p.rest.len == 1) switch (p.base) {
        .qualified => |q| {
            const raw = try c.lowered(q.self);
            try c.annotate(try c.ts.list(&.{.of(.ty, raw)}), .{ .args = e });
            return traitPath(c, e, q.trait, name, c.ty_nodes[@backingInt(q.self)], p);
        },
        .res => |r| if (r == .def and c.q.kind(r.def) == .trait) return traitPath(c, e, r.def, name, null, p),
        else => {},
    };
    if (p.rest.len == 1 and ownerArgs(p) != null) {
        if (p.base != .res or p.base.res != .def) return error.ExplicitPathOwner;
        switch (c.q.kind(p.base.res.def)) {
            .struct_, .union_, .enum_, .type_alias, .foreign_type => {},
            else => return error.ExplicitPathOwner,
        }
    }
    const written: Base = if (p.rest.len == 1) try typeBase(c, e, p) else .both(try chain(c, e, p));
    const base = try calls.known(c, try calls.deferProjections(c, e, written.ty));
    switch (c.ts.get(base)) {
        .adt => |a| if (c.q.kind(a.def) == .enum_) {
            if (try constructor(c, e, a.def, a.args, name)) |t| {
                try given(c, e, written.raw);
                return t;
            }
        },
        .infer => |x| if (x.kind == .general) return error.InferredPathBase,
        else => {},
    }
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    var miss: Miss = .{};
    const candidate = while (true) {
        if (try probe(c, &s, e, name, base, null, .all, &miss)) |found| break found;
        if (miss.retry()) continue;
        if (miss.private) return error.PrivateAssociatedValue;
        return c.fault(e, .no_method, base, .err);
    };
    const m = try attempt(c, &s, e, base, candidate, false, true) orelse return error.AssociatedProbeChanged;
    try if (candidate.is_trait) c.annotate(try c.ts.list(&.{.of(.ty, written.raw)}), .{ .args = e }) else c.annotate(written.raw, .{ .owner = e });
    return resolved(c, e, candidate.item, m.args);
}

pub fn isValue(q: anytype, d: Def) bool {
    return q.kind(d) == .assoc_fn or q.kind(d) == .assoc_const;
}

/// Returns the arguments with the lifetimes that the source gives.
pub fn explicit(c: anytype, e: Expr, def: Def, args: T, syntax: *const hir.Path.Args) anyerror!T {
    const g = try c.q.generics(def);
    const all = c.ts.items(args);
    const raw = try c.a.dupe(ty.Arg, all);
    var i: usize = 0;
    // `Iter::<'a> { .. }` leaves the types to inference.
    const open = for (syntax.explicit) |arg| {
        if (arg != .lifetime) break false;
    } else syntax.explicit.len != 0;
    for (g.own, g.start..) |param, position| {
        if (param.synthetic or (g.has_self and param.def == def)) continue;
        if (open and param.sort != .region) continue;
        if (param.sort == .region and syntax.inferred_lifetimes) continue;
        const variable = all[position].term();
        const supplied = if (i == syntax.explicit.len) blk: {
            const default = param.default orelse return c.fault(e, .wrong_generic_count, .err, .err);
            break :blk try fold.erase(c.ts, try fold.subst(c.ts, default.term(), args));
        } else blk: {
            const arg = syntax.explicit[i];
            i += 1;
            switch (arg) {
                .ty => |node| {
                    if (param.sort != .ty) return error.GenericArgumentSort;
                    raw[position] = .of(.ty, try c.lowered(node));
                    break :blk c.ty_nodes[@backingInt(node)];
                },
                .infer => if (param.sort != .region) continue else return error.GenericArgumentSort,
                .lifetime => |place| {
                    if (param.sort != .region) return error.GenericArgumentSort;
                    raw[position] = .of(.region, try c.lifetime(place));
                    continue;
                },
                .const_ => |d| {
                    if (param.sort != .const_) return error.GenericArgumentSort;
                    const expected = try c.table.resolve(try instantiate(c, param.def, args));
                    if (expected.isLocal()) return error.InferredConstArgumentType;
                    const v = try constant(c, d, expected);
                    if (c.ts.tag(v) != .ct_unevaluated) break :blk v;
                    break :blk try @import("../../types/solve/constant.zig").value(c.q, v, c.ts) orelse v;
                },
            }
        };
        if (!try eq(&c.table, variable, supplied)) return c.fault(e, .mismatched_types, variable, supplied);
    }
    if (i != syntax.explicit.len) return c.fault(e, .wrong_generic_count, .err, .err);
    return c.ts.list(raw);
}

fn constant(c: anytype, def: Def, expected: T) !T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "expectConst")) return error.ConstArgumentFacts;
    switch (c.q.kind(def)) {
        .param_const => return c.q.param(def),
        .const_ => {
            if ((try c.q.generics(def)).count() != 0) return error.GenericConstArgument;
            return c.ts.make(.{ .ct_unevaluated = .{ .def = def, .args = .no_args } });
        },
        .anon_const => {
            const place = c.q.row(def).place;
            const owner = c.q.parent(def) orelse return error.ConstArgumentParent;
            if (place.buffer != c.q.row(owner).place.buffer) return error.ExpandedConstArgument;
            var context: @import("../../items/context.zig").Context = .{};
            return @import("../../items/lower.zig").constant(c.q, owner, &context, place.node, expected);
        },
        else => return error.ExplicitConstArgument,
    }
}

test "rust.body method forwarding through fields" {
    const std = @import("std");
    const rust = @import("../../mod.zig");
    const t = std.testing;
    const lang = "#[lang=\"sized\"] trait S {} #[lang=\"deref\"] trait D {#[lang=\"deref_target\"] type T;}";
    const qualified = "mod m {pub trait A {fn f(&self)->u8;}} struct P; struct Q(P); impl m::A for P{fn f(&self)->u8{0}} ";
    const pin = "struct M; struct P<X>(X); impl<X:?S> D for P<&X>{type T=X;} impl<X:?S> D for P<&mut X>{type T=X;} ";
    const glob = "struct M; mod m{pub trait B{fn b(&self){}} pub trait C{fn c(&self){}} impl B for super::M{} impl C for super::M{} pub mod p{pub use super::B as _; pub use super::C as _;}} ";
    const rhs = "struct M; trait E<R:?S=Self>{fn e(&self,r:&R);} impl E for M{fn e(&self,r:&M){}} impl E<u8> for M{fn e(&self,r:&u8){}} trait R<X>{fn r(&self)->&X;} impl R<M> for M{fn r(&self)->&M{self}} impl R<u8> for M{fn r(&self)->&u8{loop{}}} ";
    const kind = "#[lang=\"discriminant_kind\"] trait K{type Q;} fn a<X>(x:&X)-><X as K>::Q{loop{}} ";
    const fixed = "const trait A{fn a(&self);} const trait B:[const] A{fn b(&self);} const fn always<T:const A>(_:&T){} ";
    const cow = "struct M; trait O{} impl O for str{} struct Cow<B:?S>(*const B); impl<B:?S+O> D for Cow<B>{type T=B;} trait F<X>{} impl F<&M> for Cow<str>{} impl F<&M> for Cow<u8>{} fn from<'a,B:?S>(m:&'a M)->Cow<B> where Cow<B>:F<&'a M>{loop{}} fn text(_:&str){} fn loose(_:&u8){} ";
    const object = "struct W<X:?S>(*const X); impl<X:?S> D for W<X>{type T=X;} trait Shown{fn fmt(&self)->u8;} mod m{pub trait Debug{fn fmt(&self)->u16;}} trait Er:Shown+m::Debug{} impl<X:?S+Shown> Shown for W<X>{fn fmt(&self)->u8{0}} ";
    const copied = "trait I{type X;} struct It<'a>(&'a u8); impl<'a> I for It<'a>{type X=&'a u8;} struct C<J>(J); trait P{} impl P for u8{} trait Q{} impl<'a,J,T:'a> I for C<J> where J:I<X=&'a T>,T:P {type X=T;} fn need<J:I>(_:J) where J::X:P{} fn other<J:I>(_:J) where J::X:Q{} ";
    const special = "trait A{type X;fn n(&self)->Self::X;} impl<T> A for T{type X=u16; default fn n(&self)->u16{0}} impl A for u8{fn n(&self)->u16{1}} ";
    const both = "struct M; impl M{fn s(&self)->u8{0} fn m(&mut self)->u8{0}} impl<X> [X]{fn s(&self)->u8{0}} impl<X,const N:usize> [X;N]{fn a(&self)->u8{0}} impl u8{fn v(self)->u8{0}} " ++
        "trait T{fn s(&self)->u16{1} fn m(&self)->u16{1} fn a(&self)->u16{1} fn v(&self)->u16{1}} impl T for M{} impl T for [u8]{} impl T for [u8;3]{} impl T for u8{} ";
    var noise: std.ArrayList(u8) = .empty;
    defer noise.deinit(t.allocator);
    for (0..99) |i| try noise.print(t.allocator, "trait N{d}{{fn hit(&self);}} impl N{d} for Y{{fn hit(&self){{}}}} ", .{ i, i });
    const single = "struct X; struct Y; trait A{fn hit(&self);} impl A for X{fn hit(&self){}} fn g(x:X){x.hit();x.hit();}";
    try noise.appendSlice(t.allocator, single);
    const cases = [_]struct { []const u8, ?@import("../typed.zig").Code }{
        .{ single, null },
        .{ noise.items, null },
        .{ copied ++ "fn g(x:C<It<'_>>){need(x)}", null },
        .{ cow ++ "fn g(m:&M){text(&from(m))}", null },
        .{ cow ++ "fn g(m:&M){loose(&from(m))}", .unsatisfied_bound },
        .{ object ++ "fn g(b:&W<dyn Er>)->u8{b.fmt()}", null },
        .{ object ++ "fn g(b:&dyn Er)->u8{b.fmt()}", .ambiguous_method },
        .{ fixed ++ "const fn g<T:[const] B>(x:&T){x.a();x.b();A::a(x)}", null },
        .{ fixed ++ "const fn g<T:B>(x:&T){x.a()}", .not_const },
        .{ fixed ++ "const fn g<T:[const] B>(x:&T){always(x)}", .unsatisfied_bound },
        .{ fixed ++ "fn g<T:const B>(x:&T){always(x)}", null },
        .{ fixed ++ "fn g<T:B>(x:&T){x.a()}", null },
        .{ copied ++ "fn g(x:C<It<'_>>){other(x)}", .unsatisfied_bound },
        .{ special ++ "fn g(x:&u8)->u16{x.n()}", null },
        .{ special ++ "fn g(x:&u8)->u8{x.n()}", .mismatched_types },
        .{ special ++ "fn g(x:&u8,y:<u8 as A>::X)->u16{y}", null },
        .{ special ++ "fn g<T>(x:T)->u16{x.n()}", null },
        .{ special ++ "impl A for u32{type X=u8; fn n(&self)->u8{0}} fn g(x:u32)->u16{x.n()}", .mismatched_types },
        .{ both ++ "fn g(x:&M)->u8{x.s()}", null },
        .{ both ++ "fn g(x:&&M)->u8{x.s()}", null },
        .{ both ++ "fn g(x:&mut M)->u8{x.m()}", null },
        .{ both ++ "fn g(x:&[u8])->u8{x.s()}", null },
        .{ both ++ "fn g(x:&[u8;3])->u8{x.m()}", .mismatched_types },
        .{ both ++ "fn g(x:&[u8;3])->u8{x.a()}", null },
        .{ both ++ "fn g(x:&u8)->u16{x.v()}", null },
        .{ "trait A{fn pick(self);} impl<T> A for T{fn pick(self){}} fn g<T>(x:T){x.pick()}", null },
        .{ "trait A{fn pick(self);} impl A for u8{fn pick(self){}} fn g<T>(x:T){x.pick()}", .no_method },
        .{ "struct P;impl P{fn read(&self)->u8{0}} trait A{type X;} fn g<T:A<X=P>>(x:&T::X)->u8{x.read()}", null },
        .{ "struct P;impl P{fn read(&self)->u8{0}} struct Q;trait A{type X;} fn g<T:A<X=Q>>(x:&T::X)->u8{x.read()}", .no_method },
        .{ "struct P;impl P{fn read(&self)->u8{0}} struct W;impl D for W{type T=P;} fn g(x:W)->u8{x.read()}", null },
        .{ "struct P;impl P{fn read(&self)->u8{0}} struct W;fn g(x:W)->u8{x.read()}", .no_method },
        .{ "trait A<V>{type E;fn make(x:V)->Self::E;} fn g<V,U:A<V>>(x:V)->U::E{U::make(x)}", null },
        .{ "trait A<V>{type E;fn make(x:V)->Self::E;} fn g<V,U:A<V>>(x:V)->u8{U::make(x)}", .mismatched_types },
        .{ "trait A{fn pick(self,v:Self)->Self;} impl A for u8{fn pick(self,v:u8)->u8{v}} impl A for u32{fn pick(self,v:u32)->u32{v}} fn g(v:u8)->u8{let x=1;x.pick(v)}", null },
        .{ "trait A{fn pick(self,v:Self)->Self;} impl A for f32{fn pick(self,v:f32)->f32{v}} fn g(v:f32){let x=1.0;let _=x.pick(v);}", null },
        .{ "trait A{fn pick(self,v:Self)->Self;} impl A for f32{fn pick(self,v:f32)->f32{v}} fn g(v:u8)->u8{let x=1;x.pick(v)}", .no_method },
        .{ "trait A{const V:Self;} fn g<T:A>()->T{T::V}", null },
        .{ "trait A{const V:Self;} fn g<T>()->T{T::V}", .no_method },
        .{ "struct X; trait A{fn hit(&self);} trait B{fn hit(&self);} impl A for X{fn hit(&self){}} impl B for X{fn hit(&self){}} fn g(x:X){x.hit()}", .ambiguous_method },
        .{ "trait A{fn f(self)->usize where Self:S;} struct W<I>{it:I} impl<I:A> A for W<I>{fn f(self)->usize{self.it.f()}}", null },
        .{ "trait A{type X;fn f(self)->Self::X;} fn g<T:A>(x:T)->T::X{x.f()}", null },
        .{ "trait A{type X;fn f(self)->Self::X;} fn g<T:A>(x:T)->u8{x.f()}", .mismatched_types },
        .{ "trait A{type X;fn f(self)->Self::X;} fn g<T:A,U:A>(x:T)->U::X{x.f()}", .mismatched_types },
        .{ "trait A{type X;fn f(self)->Self::X;} fn g<T:A<X=u8>>(x:T)->u8{x.f()}", null },
        .{ "trait A{type X;fn f(self)->Self::X;} fn g<T:A>(x:T){let _=x.f();}", null },
        .{ "mod m{pub trait B{fn b(self);} pub trait A:B{}} fn g<T:m::A>(x:T){x.b()}", null },
        .{ "mod m{pub trait B{fn b(self);} pub trait A{}} fn g<T:m::A,U:m::B>(x:T){x.b()}", .no_method },
        .{ "mod m{pub trait B{fn b(&self);}} fn g(x:&dyn m::B){x.b()}", null },
        .{ "trait B{fn b(self);} trait A{type X:B;fn f(self)->Self::X;} fn g<T:A>(x:T){x.f().b()}", null },
        .{ "mod m{pub trait B{fn b(&self);}} fn g(x:&dyn m::B){x.other()}", .no_method },
        .{ "mod m{pub trait B{fn b(&self);}} trait A{type X:m::B;} fn g<T:A>(x:&T::X){x.b()}", .no_method },
        .{ "mod m{pub trait B{fn b(&self);}} trait A{type X;} fn g<T:A>(x:&T::X){x.b()}", .no_method },
        .{ "trait B{const N:u8;fn b(&self)->u8;} trait A{type X:B;} fn g<T:A>(x:&T::X)->u8{T::X::b(x);T::X::N}", null },
        .{ "trait B{const N:u8;} trait A{type X:B;} fn g<T:A>()->bool{T::X::N}", .mismatched_types },
        .{ "mod m{pub trait B{const N:u8;}} trait A{type X:m::B;} fn g<T:A>()->u8{T::X::N}", .no_method },
        .{ "trait B{fn b(&self);} mod m{pub trait O{fn b(&self);}} trait A{type X:B+m::O;} fn g<T:A>(x:&T::X){x.b()}", null },
        .{ pin ++ "impl M{fn r(self:P<&Self>){} fn w(self:P<&mut Self>){} fn f(self:P<&Self>){self.r()} fn h(self:P<&mut Self>){self.w()}}", null },
        .{ pin ++ "impl M{fn w(self:P<&mut Self>){} fn f(self:P<&Self>){self.w()}}", .no_method },
        .{ pin ++ "impl M{fn r(self:P<&Self>){}} fn f(x:M){x.r()}", .no_method },
        .{ pin ++ "impl M{fn r(self:&P<&Self>)->u8{0}} fn f(x:P<&M>)->u8{x.r()}", null },
        .{ pin ++ "impl M{fn r(self:P<&Self>)->u8{0}} trait V{fn r(self)->bool;} impl V for P<&M>{fn r(self)->bool{true}} fn f(x:P<&M>)->u8{x.r()}", null },
        .{ pin ++ "mod m{pub trait Q{fn q(self:super::P<&mut Self>);}} fn f<X:m::Q>(x:P<&mut X>){x.q()}", null },
        .{ "trait B{const N:u8;} trait A{type X;} fn g<T:A>()->u8{T::X::N}", .no_method },
        .{ "trait B{const N:u8;} trait C{type Y:B;} trait A{type X:C;} fn g<T:A>()->u8{T::X::Y::N}", null },
        .{ "trait A{type X;fn a()->u8;} struct W;impl W{const N:u8=0;} impl A for W{type X=W;fn a()->u8{Self::X::N}}", null },
        .{ "trait A{type X;} struct W;impl W{const N:u8=0;} impl A for W{type X=W;} fn g()->u8{<W as A>::X::N}", null },
        .{ "trait A{type X;} struct W;impl W{const N:u8=0;} impl A for W{type X=u8;} fn g()->u8{<W as A>::X::N}", .no_method },
        .{ "trait A{type X;} struct W;impl W{const N:u8=0;} impl A for u8{type X=W;} fn g()->u8{<<u8 as A>::X>::N}", null },
        .{ "trait A<V>{fn a(&self,v:V);} impl A<u8> for u32{fn a(&self,v:u8){}} impl A<bool> for u32{fn a(&self,v:bool){}} fn g(x:&u32){A::<u8>::a(x,1)}", null },
        .{ "trait A<V>{fn a(&self,v:V);} impl A<u8> for u32{fn a(&self,v:u8){}} impl A<bool> for u32{fn a(&self,v:bool){}} fn g(x:&u32,y:u8){A::<bool>::a(x,y)}", .mismatched_types },
        .{ "trait A{type X;const V:Self::X;} impl A for u8{type X=u8;const V:Self::X=1;} fn g()->u8{u8::V&1}", null },
        .{ "trait A{type X;const V:Self::X;} impl A for u8{type X=bool;const V:Self::X=true;} fn g()->u8{u8::V&1}", .mismatched_types },
        .{ "trait A{type X;fn n(&self)->Self::X;} impl<Y> A for &Y{type X=(Y,u8);fn n(&self)->(Y,u8){loop{}}} fn g(x:&u8)->u8{let (a,b)=A::n(&x);a&b}", null },
        .{ "trait A{type X;fn n(&self)->Self::X;} impl A for u8{type X=&'static (u8,bool);fn n(&self)->Self::X{loop{}}} fn g(x:u8)->bool{let (_,b)=A::n(&x);*b}", null },
        .{ "trait A{type X;fn n(&self)->Self::X;} impl A for u8{type X=(u8,);fn n(&self)->Self::X{loop{}}} fn g(x:u8){let (_,_)=A::n(&x);}", .mismatched_types },
        .{ "struct M; trait A{fn a(&self);} impl A for M{fn a(&self){}} fn g(x:&M){trait B{fn b(&self);} impl B for M{fn b(&self){}} x.b();M::b(x);x.a()}", null },
        .{ "struct M; mod m{pub trait B{fn b(&self);} impl B for super::M{fn b(&self){}}} fn g(x:&M){{use m::B;x.b();} x.b()}", .no_method },
        .{ "struct M; mod m{pub trait B{fn b(&self);} impl B for super::M{fn b(&self){}}} fn g(x:&M){{use m::B;{x.b()}} {use m::B as _;x.b()}}", null },
        .{ glob ++ "use m::p::*; fn g(x:&M){x.b();x.c()}", null },
        .{ glob ++ "use m::B as _; fn g(x:&M){x.b();x.c()}", .no_method },
        .{ "struct M; fn g(x:&M){struct G{a:u8} impl G{fn n(&self)->u8{self.a}} let g=G{a:1};g.n();}", null },
        .{ "struct M; fn g(x:&M){mod q{pub struct G{a:u8}} let g=q::G{a:1};}", .private },
        .{ rhs ++ "fn g(x:&M,y:&M){<M as E>::e(x,y.r())}", null },
        .{ rhs ++ "fn g(x:&M,y:&u8){<M as E>::e(x,y)}", .mismatched_types },
        .{ rhs ++ "fn g(x:&M,y:&u8){E::e(x,y)}", null },
        .{ kind ++ "fn g<X>(x:&X)-><X as K>::Q{a(x)}", null },
        .{ kind ++ "fn g<X,Y>(x:&X)-><Y as K>::Q{a(x)}", .mismatched_types },
        .{ qualified ++ "impl m::A for Q {fn f(&self)->u8{self.0.f()}}", null },
        .{ qualified ++ "fn g(x:Q)->u8{x.0.f()}", .no_method },
        .{ "struct P; struct Q(P); trait A{fn f(&self);} impl A for Q{fn f(&self){self.0.f()}}", .no_method },
    };
    var failed = false;
    for (cases, 0..) |case, index| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(@import("../../symbols.zig").Symbols);
        try symbols.init(a);
        const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
        try ts.global.init(a);
        try ts.local.?.init(a);
        const fixture = struct {
            threadlocal var source: []const u8 = "";
            fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
                return source;
            }
        };
        fixture.source = try std.mem.concat(a, u8, &.{ lang, case[0] });
        const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = fixture.read, .edition = .rust2024 });
        try t.expectEqual(0, names.faults().len);
        var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
        var q = db.worker(a, 0);
        try q.buildIndex();
        const roots = names.children(names.table.root);
        var d: Def = .none;
        for (roots) |root| {
            if (q.kind(root) == .fn_) d = root;
            if (q.kind(root) == .impl) for (q.children(root)) |child| {
                if (q.kind(child) == .assoc_fn) d = child;
            };
        }
        try t.expect(d != Def.none);
        const b = try rust.body.lower(a, &names, d, symbols);
        var cache: solver.Cache = .{};
        const result = rust.body.checkCached(a, ts, &q, &b, .rust2024, &cache) catch |err| {
            std.debug.print("{s} {t}\n", .{ case[0], err });
            failed = true;
            continue;
        };
        if (index < 2) try t.expectEqual(1, cache.evaluations.load(.monotonic));
        if (result.faults.len != @intFromBool(case[1] != null) or (case[1] != null and result.faults[0].code != case[1].?)) {
            std.debug.print("{s} {any}\n", .{ case[0], result.faults });
            failed = true;
        }
    }
    try t.expect(!failed);
}

test "rust.body method search leaves a gated item for last" {
    const std = @import("std");
    const across = @import("../../tests/solve.zig").across;
    const dep = "#[lang=\"sized\"] pub trait Z{} #[stable(feature=\"s\",since=\"1\")] pub struct M; #[unstable(feature=\"gate\",issue=\"none\")] impl M{pub fn a(&self)->u8{0} pub fn u(&self)->u8{0} #[stable(feature=\"s\",since=\"1\")] pub fn s(&self)->u8{0}} " ++
        "pub trait S{#[unstable(feature=\"gate\",issue=\"none\")] fn b(&self)->u8{2}} impl S for M{}";
    const mine = " use dep::{M,S}; trait T{fn a(&self)->u16;fn b(&self)->u16;fn s(&self)->u16;} impl T for M{fn a(&self)->u16{1} fn b(&self)->u16{1} fn s(&self)->u16{1}} trait W{fn u(self)->u16;} impl W for &&M{fn u(self)->u16{1}}";
    const cases = [_]struct { []const u8, ?@import("../typed.zig").Code }{
        .{ "fn g(x:&M)->u16{x.a()}", null },
        .{ "fn g(x:&M)->u16{x.b()}", null },
        .{ "fn g(x:&M)->u16{x.u()}", null },
        .{ "fn g(x:&M)->u16{M::a(x)}", null },
        .{ "fn g(x:&M)->u8{x.s()}", null },
        .{ "fn g(x:&M)->u8{x.a()}", .mismatched_types },
        .{ "fn g(x:&M)->u8{M::u(x)}", null },
        .{ "#![feature(other, gate)] fn g(x:&M)->u8{x.a()}", null },
        .{ "#![feature(gate)] fn g(x:&M){x.b();}", .ambiguous_method },
    };
    for (cases) |case| {
        const source = try std.mem.concat(std.testing.allocator, u8, &.{ case[0], mine });
        defer std.testing.allocator.free(source);
        errdefer std.debug.print("{s}\n", .{case[0]});
        try std.testing.expectEqual(case[1], try across(dep, source));
    }
}
