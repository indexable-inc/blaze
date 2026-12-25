//! Probe with snapshots. Only definition ids survive a failed probe.
const hir = @import("../hir.zig");
const ids = @import("../../ids.zig");
const query = @import("../../types/query.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const eq = @import("../../types/relate.zig").eq;
const solver = @import("../../types/solve/root.zig");
const match = @import("../../types/match.zig");
const T = ty.Term;
const Def = ids.Def;
const Expr = hir.Expr;

const calls = @import("calls.zig");
/// `self` is the parameter or object whose bound names the trait: only that type has the method, not a `Box` of it.
pub const Candidate = struct { parent: Def, item: Def, is_trait: bool, self: ?T = null };
const Match = struct { args: T, sig: T };

pub fn attempt(c: anytype, s: anytype, at: Expr, target: T, cand: Candidate, dot: bool, commit: bool) anyerror!?Match {
    var met: Met = .{};
    var output: ?T = null;
    if (dot) {
        const declared = try c.q.signature(cand.item);
        if (!declared.has_self) return null;
        // Most candidates take another form of receiver than the one that is tried, and are refused by what is written.
        if (!commit and !try met.receiver(c, declared.sig, cand.item, target)) return null;
        const tys = c.ts.items(c.ts.field(declared.sig, .sig, .tys));
        output = tys[tys.len - 1].term();
    }
    const snap = c.table.snapshot();
    const n = c.pending.items.len;
    var accept = false;
    defer {
        if (accept) c.table.commit(snap) else {
            c.table.rollback(snap);
            c.pending.shrinkRetainingCapacity(n);
        }
    }
    const args = try calls.openArgs(c, cand.item, met.found());

    var sig: T = .err;
    const written = if (met.whole) target else if (dot and !commit)
        try fold.substErase(c.ts, met.pattern, args)
    else if (dot) blk: {
        sig = try calls.signature(c, cand.item, args);
        const tys = c.ts.items(c.ts.field(sig, .sig, .tys));
        if (tys.len < 2) return error.MissingReceiver;
        break :blk tys[0].term();
    } else if (cand.is_trait)
        c.ts.items(args)[0].term()
    else
        try fold.substErase(c.ts, (try c.q.impl(cand.parent)).self, args);
    // `impl<R: Try> ControlFlow<R, R::Output>`: a goal of its own compares the associated type.
    const required = try calls.deferProjections(c, at, written);
    const goal = c.pending.items.len;
    if (cand.self) |self| if (!try eq(&c.table, c.ts.items(args)[0].term(), self)) return null;
    if (!met.whole and !try eq(&c.table, target, required)) return null;
    if (cand.is_trait) {
        if (!commit and !try possibleHead(c, s.env, cand.parent, c.table.shallow(c.ts.items(args)[0].term()))) {
            return null;
        }
        try traitBound(c, at, cand.parent, args);
    }
    if (commit and !cand.is_trait) {
        const mark = c.table.owed.items.len;
        try s.oweHeader(cand.parent, (try c.q.impl(cand.parent)).self, args);
        for (c.table.owed.items[mark..]) |*o| o.at = at;
    }
    // `T::cmp` alone calls nothing.
    const called = dot or c.q.kind(cand.item) != .assoc_fn;
    if (commit or !cand.is_trait) try calls.demands(c, at, cand.parent, args, called);
    // `Either::iter(&self) -> <&L as IntoIterator>::IntoIter`: rustc passes over a method of the type's own whose
    // result cannot be, and tries what the type dereferences to. The method's other bounds are errors at the call.
    if (!commit and !cand.is_trait) {
        if (output) |out| {
            if (c.ts.flags(out).has_alias) {
                _ = try calls.deferProjections(c, at, try fold.substErase(c.ts, out, args));
            }
        }
    }
    if (commit) {
        try calls.demands(c, at, cand.item, args, called);
    } else if (cand.is_trait and comptime @hasField(@TypeOf(c.*), "method_goals")) {
        const self = c.table.shallow(c.ts.items(args)[0].term());
        const pred = c.pending.items[goal].pred;
        if (c.ts.tag(self) == .infer and c.ts.field(self, .infer, .kind) != .general) {
            if (!try numericCandidate(c, s, cand.parent, self, pred)) return null;
        } else if (!calls.payloadGoal(c, c.pending.items[goal]) and !try s.mayApply(pred, &c.method_goals)) return null;
    } else for (c.pending.items[n..]) |g| {
        // A `[const]` bound does not choose the impl: the call reports it once the impl is chosen.
        var k = c.ts.get(g.pred);
        if (k == .is_trait and k.is_trait.constness == .maybe) k.is_trait.constness = .not;
        switch ((try s.prove(try c.ts.make(k))).status) {
            .no => return null,
            .yes, .ambiguous => {},
            .overflow => return c.endless(.endless_goal, g.pred),
        }
    }
    accept = commit;
    return if (commit) .{ .args = args, .sig = sig } else .{ .args = .no_args, .sig = .err };
}

/// A method's declared receiver against the one that is tried, without making a term or a variable.
const Met = struct {
    /// The receiver as it is declared.
    pattern: T = .err,
    /// It matches for exactly the arguments in `found`, so nothing is left to unify.
    whole: bool = false,
    bound: [16]?ty.Arg = undefined,
    len: usize = 0,

    fn found(m: *const Met) []const ?ty.Arg {
        return if (m.whole) m.bound[0..m.len] else &.{};
    }

    /// False if no arguments make the two equal.
    fn receiver(m: *Met, c: anytype, sig: T, item: Def, target: T) !bool {
        const tys = c.ts.items(c.ts.field(sig, .sig, .tys));
        if (tys.len < 2) return error.MissingReceiver;
        m.pattern = tys[0].term();
        const n = (try c.q.generics(item)).count();
        if (n > m.bound.len) return true;
        m.len = n;
        const bound = m.bound[0..n];
        @memset(bound, null);
        m.pattern = try fold.erase(c.ts, m.pattern);
        const answer = match.header(&c.table, m.pattern, target, bound);
        m.whole = answer == .yes;
        return answer != .no;
    }
};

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
    const key = Key.of(c.ts, self);
    if (key == .dynamic or c.q.langOf(tr) != null or (try c.q.trait(tr)).flags.auto) return true;
    if (key == .any) {
        if (comptime @hasField(@TypeOf(c.q.*), "db")) {
            if (c.ts.tag(self) == .param) {
                if (try c.table.loops.inside(c.ts, self)) return true;
                var blanket = c.q.blanketImpls(c.table.home, tr);
                if (blanket.next() != null) return true;
                for (try boundTraits(c, env, self)) |bound| if (bound == tr) return true;
                return false;
            }
        }
        return true;
    }
    return headed(c, env, tr, self);
}

/// Whether a written impl, field recipe or where clause could apply to this constructor.
/// Reads the index only, so a "no" costs no proof.
pub fn headed(c: anytype, env: T, tr: Def, self: T) !bool {
    const Key = @import("../../types/query.zig").SelfKey;
    const key = Key.of(c.ts, self);
    var it = c.q.implsOf(c.table.home, tr, key);
    if (it.next() != null) return true;
    if (comptime @hasDecl(@TypeOf(c.q.*), "recipe")) {
        if (c.ts.tag(self) == .adt and c.q.recipe(tr, key.def) != null) return true;
    }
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

pub fn inScope(c: anytype, at: Expr, name: ids.Symbol) ![]const Def {
    // Only a block with its own items answers here.
    const block = c.q.traitsInScope(c.b.expr_origins[@backingInt(at)].place);
    const cached = try c.method_names.getOrPut(c.a, .{
        .scope = if (block.len == 0) null else block.ptr,
        .name = name,
    });
    if (cached.found_existing) return cached.value_ptr.*;
    cached.value_ptr.* = &.{};
    const parents = c.q.traitsWithMember(name);
    if (parents.len == 0) return parents;
    const traits = if (block.len != 0) block else c.q.traitsInScope(c.q.column(c.b.owner, .place));
    const entry = try c.scope.getOrPut(c.a, traits.ptr);
    const set = entry.value_ptr;
    if (!entry.found_existing) {
        set.* = .empty;
        try set.ensureTotalCapacity(c.a, @intCast(traits.len));
        for (traits) |tr| set.putAssumeCapacity(tr, {});
        // An impl brings its trait into method scope even when the header names it through a
        // qualified path, for the items inside its functions too, up to a nearer impl.
        var outer = c.q.parent(c.b.owner);
        while (outer) |owner| : (outer = c.q.parent(owner)) {
            if (c.q.kind(owner) != .impl) continue;
            if ((try c.q.impl(owner)).trait) |tr| try set.put(c.a, tr.def, {});
            break;
        }
    }
    var count: usize = 0;
    for (parents) |parent| count += @intFromBool(set.contains(parent));
    const result = if (count == parents.len) parents else blk: {
        const buf = try c.a.alloc(Def, count);
        var i: usize = 0;
        for (parents) |parent| {
            if (set.contains(parent)) {
                buf[i] = parent;
                i += 1;
            }
        }
        break :blk buf;
    };
    cached.value_ptr.* = result;
    return result;
}

// Lookup needs only trait identities. The solver checks the instantiated
// arguments, including multiple paths through the same supertrait.
fn boundTraits(c: anytype, env: T, base: T) ![]const Def {
    const known = try c.bound_traits.getOrPut(c.a, .{ .env = env, .base = base });
    if (known.found_existing) return known.value_ptr.*;
    known.value_ptr.* = &.{};
    const a = c.a;
    var set: @import("std").array_hash_map.Auto(Def, void) = .empty;
    const kind = c.ts.get(base);
    if (kind == .dynamic) {
        for (c.ts.items(kind.dynamic.preds)) |entry| {
            const pred = c.ts.get(entry.term());
            if (pred == .exists_trait) try set.put(a, pred.exists_trait.trait, {});
        }
    } else {
        // With `T: Own<Owned = U>`, a bound on `T::Owned` is one on `U`.
        const aliased = for (c.ts.items(env)) |entry| {
            const pred = c.ts.get(entry.term());
            if (pred != .is_trait or pred.is_trait.polarity != .positive) continue;
            const args = c.ts.items(pred.is_trait.args);
            if (args.len != 0 and c.ts.tag(args[0].term()) == .alias) break true;
        } else false;
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, env);
        for ([_]T{
            env,
            if (aliased) try @import("../../types/solve/bounds.zig").settledBounds(&s) else .no_args,
        }) |list| {
            for (c.ts.items(list)) |entry| {
                const pred = c.ts.get(entry.term());
                if (pred != .is_trait or pred.is_trait.polarity != .positive) continue;
                const args = c.ts.items(pred.is_trait.args);
                if (args.len == 0) continue;
                const subject = args[0].term();
                // `T: Own<Owned = U>, T::Owned: Tr` bounds `U`.
                if (subject != base and (c.ts.tag(subject) != .alias or try calls.normalized(c, subject) != base)) {
                    continue;
                }
                try set.put(a, pred.is_trait.trait, {});
            }
        }
    }
    if (comptime @hasDecl(@TypeOf(c.q.*), "superPredicates")) {
        var i: usize = 0;
        while (i < set.count()) : (i += 1) {
            for (try c.q.superPredicates(set.keys()[i])) |p| {
                const pred = c.ts.get(p);
                if (pred != .is_trait or pred.is_trait.polarity != .positive) continue;
                try set.put(a, pred.is_trait.trait, {});
            }
        }
    }
    // The queries above can check bodies, but not with this checker.
    known.value_ptr.* = set.keys();
    return set.keys();
}

/// What a search passed over.
pub const Miss = struct {
    private: bool = false,
    gated: bool = false,
    newer: ?@import("../../names/stability.zig").Newer = null,
    /// Accept a gated item: a search that found nothing else runs again so.
    open: bool = false,

    pub fn retry(m: *Miss) bool {
        defer m.open = true;
        return m.gated and !m.open;
    }
};

pub fn probe(
    c: anytype,
    s: anytype,
    at: Expr,
    name: ids.Symbol,
    base: T,
    receiver: ?T,
    from: enum { all, own, scope },
    miss: *Miss,
) !?Candidate {
    const target = receiver orelse base;
    const kind = c.ts.get(base);
    if (comptime @hasField(@TypeOf(c.q.*), "db")) {
        if (kind != .param and kind != .alias and kind != .infer) {
            for (c.q.failedInherent(name)) |parent| {
                for (c.q.children(parent)) |item| {
                    if (c.q.name(item) != name or !isValue(c.q, item)) continue;
                    if (receiver != null and c.q.kind(item) != .assoc_fn) continue;
                    if (!@import("../../items/coherence.zig").mayOwn(c.q, c.ts, parent, item, base)) continue;
                    // Its own refusal is the reason for this one.
                    _ = try c.q.impl(parent);
                    return error.Reported;
                }
            }
        }
    }
    // Method nodes have no path resolution entry. The enclosing item
    // carries the module scope shared by its expression buffers.
    const indexed = comptime @hasField(@TypeOf(c.*), "scope") and @hasDecl(@TypeOf(c.q.*), "traitsWithMember");
    const Source = enum { inherent, bound, scope };
    var chosen: ?Candidate = null;
    for ([_]Source{ .inherent, .bound, .scope }) |source| {
        if (source == .inherent and (kind == .param or kind == .alias or kind == .infer)) continue;
        // A bound on an associated type does not bring its trait into scope.
        if (source == .bound and kind != .param and kind != .dynamic) continue;
        if (from != .all and (source == .scope) != (from == .scope)) continue;
        const is_trait = source != .inherent;
        const parents: []const Def = switch (source) {
            // The index has these by name.
            .inherent => &.{Def.none},
            .scope => if (indexed)
                try inScope(c, at, name)
            else
                c.q.traitsInScope(c.b.expr_origins[@backingInt(at)].place),
            .bound => try boundTraits(c, s.env, base),
        };
        for (parents) |group| {
            const items = if (!is_trait)
                c.q.inherentItems(.of(c.ts, base), name)
            else if (comptime @hasDecl(@TypeOf(c.q.*), "children"))
                c.q.children(group)
            else
                (try c.q.trait(group)).items;
            for (items) |item| {
                if (is_trait and c.q.name(item) != name or !isValue(c.q, item)) continue;
                if (receiver != null and c.q.kind(item) != .assoc_fn) continue;
                const parent = if (is_trait) group else c.q.parent(item) orelse return error.AssociatedParent;
                if (is_trait and receiver != null) {
                    const tr = try c.q.trait(parent);
                    const edition = c.b.editionAt(c.b.expr_origins[@backingInt(at)]);
                    if (tr.flags.skip_array_method and
                        kind == .array and
                        (edition == .rust2015 or edition == .rust2018))
                    {
                        continue;
                    }
                    if (tr.flags.skip_boxed_slice_method and
                        kind == .adt and
                        edition != .rust2024 and
                        !edition.isBlaze() and
                        c.q.lang(.owned_box) == kind.adt.def)
                    {
                        const args = c.ts.items(kind.adt.args);
                        if (args.len != 0 and c.ts.tag(args[0].term()) == .slice) continue;
                    }
                } else if (!is_trait) {
                    if (comptime @hasDecl(@TypeOf(c.q.*), "links")) if (!c.q.links(c.b.owner, item)) continue;
                    _ = try c.q.impl(parent);
                }
                const candidate: Candidate = .{
                    .item = item,
                    .parent = parent,
                    .is_trait = is_trait,
                    .self = if (source == .bound) base else null,
                };
                if (try attempt(c, s, at, target, candidate, receiver != null, false) == null) continue;
                if (!is_trait and !try @import("../visibility.zig").visible(c.q, item, c.b.owner)) {
                    miss.private = true;
                    continue;
                }

                // Std may add a method that a crate's own trait already has.
                if (comptime @hasDecl(@TypeOf(c.q.*), "newerAssociated")) {
                    if (try c.q.newerAssociated(c.b.owner, item, c.b.expr_origins[@backingInt(at)].place)) |newer| {
                        if (miss.newer == null) miss.newer = newer;
                        continue;
                    }
                }
                if (comptime @hasDecl(@TypeOf(c.q.*), "gated")) {
                    if (!miss.open and c.q.gated(c.b.owner, item)) {
                        miss.gated = true;
                        continue;
                    }
                }
                if (chosen) |other| if (other.item != item) return c.fault(at, .ambiguous_method, target, .err);
                chosen = candidate;
            }
        }
        // The methods of `impl dyn Tr` and those of `Tr` both belong to the object.
        if (chosen != null and (source != .inherent or kind != .dynamic)) return chosen;
    }
    return chosen;
}

pub fn newerItem(c: anytype, n: @import("../../names/stability.zig").Newer, name: ids.Symbol) !T {
    const message = try n.message(c.a, c.q.text(name));
    return c.add(.{ .origin = n.origin, .code = .newer_method, .name = try c.q.symbol(message) });
}

pub fn path(c: anytype, e: Expr, p: *const hir.Path) anyerror!T {
    if (p.args.len > 2) return error.ExplicitPathArguments;
    const result = try value(c, e, p);
    if (comptime @hasDecl(@TypeOf(c.q.*), "newerAssociated")) {
        if (p.rest.len != 0) {
            const resolution = c.resolution[@backingInt(e)];
            if (resolution == .item) {
                const item = resolution.item.def;
                if (try c.q.newerAssociated(c.b.owner, item, c.b.expr_origins[@backingInt(e)].place)) |n|
                    return newerItem(c, n, c.q.name(item));
            }
        }
    }
    for (p.args) |*syntax| {
        if (syntax.on_owner and p.rest.len != 0) continue;
        const resolution = c.resolution[@backingInt(e)];
        if (resolution != .item) return error.ExplicitPathArguments;
        const def = resolution.item.def;
        const owner = switch (c.q.kind(def)) {
            .fn_, .assoc_fn, .assoc_const => def,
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

pub fn constructorOwner(q: anytype, def: Def) !Def {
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
        .lang => |item| if (comptime @hasDecl(@TypeOf(c.q.*), "lang"))
            try query.named(c.q, item)
        else
            return error.LanguageItemFacts,
        else => return error.QualifiedPath,
    };
    return direct(c, e, def, null);
}

fn instantiate(c: anytype, def: Def, args: T) !T {
    return fold.substErase(c.ts, try c.q.typeOf(def), args);
}

/// `Drop::drop` runs where a value ends, and only there. The defaults of the trait hand over to each other.
pub fn destructor(c: anytype, e: Expr, owner: Def) !void {
    if (c.q.langOf(owner) == .drop and c.q.parent(c.b.owner) != owner) return c.fault(e, .named_destructor, .err, .err);
}

pub fn resolved(c: anytype, e: Expr, def: Def, args: T) !T {
    if (c.q.kind(def) == .assoc_fn) if (c.q.parent(def)) |owner| try destructor(c, e, owner);
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = def, .args = args } };
    return switch (c.q.kind(def)) {
        .fn_, .assoc_fn => c.ts.make(.{ .fn_def = .{ .def = def, .args = args } }),
        .constructor => instantiate(c, def, args),
        // The written type can name a constant or a projection in any part: `[u8; N]`.
        .static, .anon_const, .const_, .assoc_const => calls.deferProjections(c, e, try instantiate(c, def, args)),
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
    try if (k == .adt) c.annotate(k.adt.args, .{ .args = e }) else c.annotate(raw, .{ .owner = e });
}

/// What `Self` stands for: for `impl Tr for <u8 as Of>::It`, the type that this names.
pub fn selfType(c: anytype, owner: Def) !T {
    if (c.q.kind(owner) == .trait) {
        if (comptime @hasDecl(@TypeOf(c.q.*), "param")) return c.q.param(owner);
        return error.TraitSelfFacts;
    }
    return calls.normalized(c, try fold.erase(c.ts, try c.q.typeOf(owner)));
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
        .ty => |node| .{ .raw = try c.lowered(node, null), .ty = c.ty_nodes[@backingInt(node)] },
        .res => |r| switch (r) {
            .prim => |prim| .both(T.prim(prim)),
            .self_type, .self_constructor => |d| .{
                .ty = try selfType(c, d),
                .raw = if (c.q.kind(d) == .trait) try selfType(c, d) else try c.q.typeOf(d),
            },
            .def => |d| switch (c.q.kind(d)) {
                .param_type, .param_impl => .both(try c.q.typeOf(d)),
                .struct_, .union_, .enum_, .type_alias, .foreign_type => blk: {
                    const args = try calls.freshArgs(c, d);
                    const raw = if (ownerArgs(p)) |syntax| try explicit(c, e, d, args, syntax) else args;
                    // `type G<'a, T> = Guard<'a, T>` accepts what Guard does: nothing checks an alias's own bounds.
                    if (c.q.kind(d) != .type_alias) try calls.bounds(c, e, d, args);
                    const t = try instantiate(c, d, args);
                    if (c.q.kind(d) == .type_alias and c.ts.tag(t) == .adt) {
                        try calls.bounds(c, e, c.ts.field(t, .adt, .def), c.ts.field(t, .adt, .args));
                    }
                    // `Flags::<T>::f`: a parameter's default, such as `T::Bits`, is behind its variable.
                    break :blk .{ .ty = try c.table.resolve(t), .raw = try fold.subst(c.ts, try c.q.typeOf(d), raw) };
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
    const own = try query.front(c.q, c.ts, parent, args);
    if (own == T.no_args) return error.TraitMethodArguments;
    return c.ts.traitGoal(parent, own);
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
                    for (fixed, c.ts.items(args)[0..fixed.len]) |a, b| {
                        if (!try eq(&c.table, a.term(), b.term())) return error.ImplArguments;
                    }
                },
                else => return error.AssociatedParent,
            }
            try calls.demands(c, e, parent, args, c.q.kind(def) != .assoc_fn);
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
    try calls.demands(c, e, def, args, c.q.kind(def) != .fn_ and c.q.kind(def) != .assoc_fn);
    return resolved(c, e, def, args);
}

fn ownerArgs(p: *const hir.Path) ?*const hir.Path.Args {
    return if (p.args.len != 0 and p.args[0].on_owner) &p.args[0] else null;
}

/// `<T as Tr>` gives omitted arguments their defaults; `Tr::f` infers them.
const none: hir.Path.Args = .{
    .segment = 0,
    .on_owner = true,
    .explicit = &.{},
    .inferred_lifetimes = true,
    .infers = false,
};

fn traitPath(c: anytype, e: Expr, tr: Def, name: ids.Symbol, subject: ?T, p: *const hir.Path) !T {
    for ((try c.q.trait(tr)).items) |d| {
        if (c.q.name(d) != name or !isValue(c.q, d)) continue;
        const result = try direct(c, e, d, subject);
        const args = c.resolution[@backingInt(e)].item.args;

        const raw = if (p.base == .qualified)
            try supplied(c, e, tr, args, p.base.qualified.args orelse &none, .defaults)
        else
            try explicit(c, e, tr, args, ownerArgs(p) orelse return result);
        try c.annotate(raw, .{ .args = e });
        return result;
    }
    return error.TraitValueMember;
}

/// The type that `p` names through associated types, as in `Self::Reader { .. }`. Null when its last segment is a
/// variant.
pub fn record(c: anytype, e: Expr, p: *const hir.Path) !?Base {
    if (p.rest.len == 0) return null;
    switch (p.base) {
        .qualified, .ty => {},
        .res => |r| switch (r) {
            .self_type => |d| if (c.q.kind(d) == .impl) {
                const own = c.ts.get(try selfType(c, d));
                if (own == .adt) {
                    for ((try c.q.adt(own.adt.def)).variants) |v| {
                        if (c.q.kind(v.def) == .variant and c.q.name(v.def) == p.rest[0]) return null;
                    }
                }
            },
            .def => |d| if (c.q.kind(d) != .param_type) return null,
            else => return null,
        },
        .lang, .expected => return null,
    }
    const found = try chain(c, e, p, p.rest);
    const known = try calls.known(c, try calls.deferProjections(c, e, found.ty));
    if (c.ts.tag(known) != .adt) return error.RecordAssociated;
    return .{ .ty = known, .raw = found.raw };
}

/// The type before the last name of a path that starts at a trait, such as `<T as Tr>::Kind::A`.
pub fn before(c: anytype, e: Expr, p: *const hir.Path) !Base {
    const found = try chain(c, e, p, p.rest[0 .. p.rest.len - 1]);
    return .{ .raw = found.raw, .ty = try calls.known(c, try calls.deferProjections(c, e, found.ty)) };
}

/// The type that `names` lead to from the base of `p`. For a value they are all segments but the last.
fn chain(c: anytype, e: Expr, p: *const hir.Path, names: []const ids.Symbol) !Base {
    if (comptime !@hasField(@TypeOf(c.q.*), "projection")) return error.ProjectionFacts;
    const paths = @import("../../items/paths.zig");
    var trait: ?paths.TraitRef = null;
    var self_owner: ?Def = null;
    var named: ?paths.TraitRef = null;
    var subject: Base = switch (p.base) {
        .qualified => |q| blk: {
            const self: Base = .{ .raw = try c.lowered(q.self, null), .ty = c.ty_nodes[@backingInt(q.self)] };
            const args = try calls.freshArgs(c, q.trait);
            if (!try eq(&c.table, c.ts.items(args)[0].term(), self.ty)) return error.TraitSubject;
            trait = .{ .def = q.trait, .args = args };
            // The path ends at an item of another type, whose own arguments these are not.
            named = .{
                .def = q.trait,
                .args = try replaced(
                    c,
                    try supplied(c, e, q.trait, args, q.args orelse &none, .defaults),
                    &.{.of(.ty, self.raw)},
                ),
            };
            break :blk self;
        },
        else => blk: {
            break :blk try typeBase(c, e, p);
        },
    };
    if (p.base == .res and p.base.res == .self_type) self_owner = p.base.res.self_type;
    for (names, 0..) |name, i| {
        const ty_ = try c.table.resolve(subject.ty);
        const raw = try c.table.resolve(subject.raw);
        // The bounds in scope name the members of parameters, not of other types.
        if (trait == null and self_owner == null) switch (c.ts.tag(ty_)) {
            .param => {},
            else => return c.fault(e, .ambiguous_member_type, ty_, .err),
        };
        const m = if (trait) |r|
            try paths.member(c.q, c.b.owner, r, name)
        else
            try paths.inferred(c.q, c.b.owner, ty_, name, self_owner);
        const from = if (named) |r|
            try paths.member(c.q, c.b.owner, r, name)
        else if (raw == ty_)
            m
        else
            try paths.inferred(c.q, c.b.owner, raw, name, self_owner);
        if (from.def != m.def) return error.TraitSubject;
        trait = null;
        named = null;
        self_owner = null;
        const args = try calls.freshArgs(c, m.def);
        const prefix = c.ts.items(try fold.erase(c.ts, m.args));
        for (prefix, c.ts.items(args)[0..prefix.len]) |a, b| {
            if (!try eq(&c.table, a.term(), b.term())) return error.TraitSubject;
        }
        const own = if (i + 1 == names.len)
            if (ownerArgs(p)) |syntax| try explicit(c, e, m.def, args, syntax) else args
        else
            args;
        subject = .{
            .ty = try c.ts.make(.{ .alias = .{
                .kind = .projection,
                .def = m.def,
                .args = try c.table.resolve(args),
            } }),
            .raw = try c.ts.make(.{ .alias = .{
                .kind = .projection,
                .def = m.def,
                .args = try c.table.resolve(try replaced(c, own, c.ts.items(from.args))),
            } }),
        };
    }
    return subject;
}

/// `args` with its first ones replaced.
fn replaced(c: anytype, args: T, first: []const ty.Arg) !T {
    const out = try c.a.dupe(ty.Arg, c.ts.items(args));
    @memcpy(out[0..first.len], first);
    return c.ts.list(out);
}

fn lookup(c: anytype, e: Expr, p: *const hir.Path, name: ids.Symbol) anyerror!T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "inherentItems")) return error.AssociatedFacts;
    if (p.rest.len == 1) switch (p.base) {
        .qualified => |q| {
            const raw = try c.lowered(q.self, null);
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
    const written: Base = if (p.rest.len == 1)
        try typeBase(c, e, p)
    else
        try chain(c, e, p, p.rest[0 .. p.rest.len - 1]);
    var base = try calls.known(c, try calls.deferProjections(c, e, written.ty));
    // `Matrix::<T, <N as Add<U1>>::Output, <A as Alloc<..>>::Buf<T>>::new`: the values choose among the impls.
    if (c.ts.flags(written.ty).has_alias and base.isLocal()) {
        try calls.solve(c, false);
        base = try c.table.resolve(base);
    }
    switch (c.ts.get(base)) {
        .adt => |a| if (c.q.kind(a.def) == .enum_) {
            if (try constructor(c, e, a.def, a.args, name)) |t| {
                try given(c, e, written.raw);
                return t;
            }
        },
        else => {},
    }
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    var miss: Miss = .{};
    const candidate = while (true) {
        if (try probe(c, &s, e, name, base, null, .all, &miss)) |found| break found;
        if (miss.retry()) continue;
        if (miss.private) return c.fault(e, .private_item, base, .err);
        if (comptime @hasDecl(@TypeOf(c.q.*), "newerAssociated")) if (miss.newer) |n| return newerItem(c, n, name);
        return c.fault(e, .no_method, base, .err);
    };
    const m = try attempt(c, &s, e, base, candidate, false, true) orelse return error.AssociatedProbeChanged;
    try if (candidate.is_trait)
        c.annotate(try c.ts.list(&.{.of(.ty, written.raw)}), .{ .args = e })
    else
        c.annotate(written.raw, .{ .owner = e });
    return resolved(c, e, candidate.item, m.args);
}

pub fn isValue(q: anytype, d: Def) bool {
    return q.kind(d) == .assoc_fn or q.kind(d) == .assoc_const;
}

fn refuse(c: anytype, at: anytype, code: @import("../typed.zig").Code, found: T, expected: T) anyerror {
    return if (@TypeOf(at) == hir.Pat)
        c.report(c.b.pat_origins[@backingInt(at)], code, found, expected)
    else
        c.fault(at, code, found, expected);
}

/// Returns the arguments with the lifetimes that the source gives. `at` is the expression or the pattern that has them.
pub fn explicit(c: anytype, at: anytype, def: Def, args: T, syntax: *const hir.Path.Args) anyerror!T {
    return supplied(c, at, def, args, syntax, .inferred);
}

/// `omitted`: what the types get where the source gives none.
fn supplied(
    c: anytype,
    at: anytype,
    def: Def,
    args: T,
    syntax: *const hir.Path.Args,
    omitted: enum { inferred, defaults },
) anyerror!T {
    const g = try c.q.generics(def);
    const all = c.ts.items(args);
    const raw = try c.a.dupe(ty.Arg, all);
    var i: usize = 0;
    // `Iter::<'a> { .. }`, `Iter::<>::new` and `id::<>(x)` leave the types to inference.
    const open = omitted == .inferred and for (syntax.explicit) |arg| {
        if (arg != .lifetime) break false;
    } else syntax.infers;
    for (g.own, g.start..) |param, position| {
        if (g.has_self and param.def == def) continue;
        if (param.synthetic) {
            // A holder's hidden lifetime accepts an explicit argument.
            const kind = c.q.kind(def);
            if (kind != .struct_ and kind != .enum_ and kind != .union_) continue;
        }
        if (open and param.sort != .region) continue;
        if (param.sort == .region and syntax.inferred_lifetimes) continue;
        const variable = all[position].term();
        const said = if (i == syntax.explicit.len) blk: {
            const default = param.default orelse return refuse(c, at, .wrong_generic_count, .err, .err);
            break :blk try fold.substErase(c.ts, default.term(), args);
        } else blk: {
            const arg = syntax.explicit[i];
            i += 1;
            switch (arg) {
                .ty => |node| {
                    if (param.sort != .ty) return error.GenericArgumentSort;
                    raw[position] = .of(.ty, try c.lowered(node, null));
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
        if (!try eq(&c.table, variable, said)) return refuse(c, at, .mismatched_types, variable, said);
    }
    if (i != syntax.explicit.len) return refuse(c, at, .wrong_generic_count, .err, .err);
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
            // Its owner can be written in another buffer than an argument that a macro expanded to.
            var context: @import("../../items/context.zig").Context = .{};
            return @import("../../items/lower.zig").constant(
                c.q,
                def,
                &context,
                c.q.column(def, .place).node,
                expected,
            );
        },
        else => return error.ExplicitConstArgument,
    }
}
