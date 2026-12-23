//! `T via W` has the layout of T and takes the traits of the named impl W from W.
//! It is a type of its own, so `Set<T>` and `Set<T via W>` never meet. Every
//! rule here answers "no" or refuses when T's impl and W's could disagree.
const std = @import("std");
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const ids = @import("../ids.zig");
const query = @import("query.zig");
const Error = query.Error;
const Def = ids.Def;
const Term = ty.Term;
const Arg = ty.Arg;

/// Test fixtures without an impl index have no named impls either.
pub fn known(comptime Q: type) bool {
    return @hasField(@typeInfo(Q).pointer.child, "db");
}

pub fn named(q: anytype, d: Def) bool {
    return q.kind(d) == .impl and q.name(d) != .empty;
}

/// All impls written under the name of `w`, in its scope.
pub fn group(q: anytype, w: Def) []const Def {
    return q.witnesses(q.parent(w) orelse .none, q.name(w));
}

const Traits = std.AutoArrayHashMapUnmanaged(Def, void);

/// `tr` and every trait above it.
pub fn above(q: anytype, a: std.mem.Allocator, tr: Def) Error!Traits {
    var set: Traits = .empty;
    errdefer set.deinit(a);
    try set.put(a, tr, {});
    var i: usize = 0;
    while (i < set.count()) : (i += 1) {
        for (try q.superPredicates(set.keys()[i])) |pred| {
            const p = q.types.get(pred);
            // An alias of traits speaks of other types too.
            if (p == .is_trait and p.is_trait.polarity == .positive and q.types.items(p.is_trait.args)[0].term() == q.types.items(try q.identity(set.keys()[i]))[0].term()) try set.put(a, p.is_trait.trait, {});
        }
    }
    return set;
}

/// Impls of these state facts about the type itself, which no scope can change.
pub fn fixed(q: anytype, tr: Def) Error!bool {
    const flags = (try q.trait(tr)).flags;
    if (flags.auto or flags.unsafe_) return true;
    return switch (q.langOf(tr) orelse return false) {
        .sized, .meta_sized, .pointee_sized, .copy, .drop, .destruct, .freeze, .sync, .unpin, .tuple_trait, .fn_ptr_trait, .discriminant_kind, .pointee_trait, .transmute_trait, .arbitrary_int => true,
        else => false,
    };
}

pub const Source = enum { witness, receiver, fixed, refused };

/// Where `T via w` takes its impl of `tr` from.
pub fn source(q: anytype, a: std.mem.Allocator, tr: Def, w: Def) Error!Source {
    const impls = group(q, w);
    for (impls) |d| if ((try q.impl(d)).trait.?.def == tr) return .witness;
    const constant = try fixed(q, tr);
    var over = try above(q, a, tr);
    defer over.deinit(a);
    for (impls) |d| {
        const own = (try q.impl(d)).trait.?.def;
        // T's impl of a trait below W's was written against T's impl of W's trait.
        if (over.contains(own)) return .refused;
        if (constant) continue;
        var wide = try above(q, a, own);
        defer wide.deinit(a);
        if (wide.contains(tr)) return .refused;
    }
    return if (constant) .fixed else .receiver;
}

/// Whether the header of `id` speaks of T, and not of `T via W` as any other type.
pub fn direct(q: anytype, id: Def, imp: *const query.Impl) bool {
    return named(q, id) or query.SelfKey.of(q.types, imp.self) != .any;
}

pub fn replace(ts: ty.Types, args: Term, from: Term, to: Term) !Term {
    const old = ts.items(args);
    var small: [16]Arg = undefined;
    const new = if (old.len <= small.len) small[0..old.len] else try ts.allocator().alloc(Arg, old.len);
    defer if (old.len > small.len) ts.allocator().free(new);
    for (old, new) |arg, *out| out.* = if (arg.sort == .ty and arg.term() == from) .of(.ty, to) else arg;
    return ts.list(new);
}

/// Trait arguments written for T, as `T via w` sees them.
pub fn wrap(ts: ty.Types, args: Term, self: Term, w: Def) !Term {
    return replace(ts, args, self, try ts.make(.{ .via = .{ .ty = self, .witness = w } }));
}

pub fn strip(ts: ty.Types, args: Term, via: Term) !Term {
    return replace(ts, args, via, ts.field(via, .via, .ty));
}

const Free = struct {
    ts: ty.Types,

    pub fn visit(f: Free, t: Term) ty.Error!Term {
        if (!f.ts.flags(t).has_via) return t;
        return switch (f.ts.get(t)) {
            .via => |v| f.visit(v.ty),
            .ref, .ptr, .slice, .array, .tuple, .list => fold.mapChildren(f.ts, t, f),
            else => t,
        };
    }
};

/// Two types with the same free form convert to each other at no cost.
pub fn free(ts: ty.Types, t: Term) !Term {
    return Free.visit(.{ .ts = ts }, t);
}

/// A value's type in code. Types whose layout can depend on a witness's
/// associated types keep it, as do closures, whose bodies select impls.
pub fn represent(ts: ty.Types, t: Term) ty.Error!Term {
    const Walk = struct {
        ts: ty.Types,

        pub fn visit(w: @This(), x: Term) ty.Error!Term {
            if (!w.ts.flags(x).has_via) return x;
            return switch (w.ts.get(x)) {
                .via => |v| w.visit(v.ty),
                .adt, .closure, .fn_def, .dynamic => x,
                else => fold.mapChildren(w.ts, x, w),
            };
        }
    };
    return Walk.visit(.{ .ts = ts }, t);
}

/// The impl supplies its own associated types, so they mean the same on both sides.
fn Settled(comptime Q: type) type {
    return struct {
        ts: ty.Types,
        q: Q,
        tr: Def,
        args: Term,
        depth: u32 = 0,

        pub fn visit(v: *@This(), t: Term) anyerror!Term {
            if (!v.ts.flags(t).has_via) return t;
            if (v.depth == ty.nesting_limit) return error.WitnessDepth;
            v.depth += 1;
            defer v.depth -= 1;
            const k = v.ts.get(t);
            if (k == .alias and k.alias.kind == .projection and v.q.parent(k.alias.def) == v.tr) {
                const own = v.ts.items(v.args);
                const all = v.ts.items(k.alias.args);
                if (all.len >= own.len and std.mem.eql(Arg, all[0..own.len], own)) return .unit;
            }
            return fold.mapChildren(v.ts, t, v);
        }
    };
}

fn predicatesAgree(v: anytype, preds: []const Term, args: Term) anyerror!bool {
    for (preds) |pred| {
        const goal = try v.visit(try fold.subst(v.ts, pred, args));
        if (!v.ts.flags(goal).has_via) continue;
        const k = v.ts.get(goal);
        if (k != .is_trait or !try fixed(v.q, k.is_trait.trait)) return false;
        if (v.ts.flags(try free(v.ts, k.is_trait.args)).has_via) return false;
    }
    return true;
}

/// Whether an item written for T can serve `T via W`. The trait may mention
/// Self only where it converts: a `Set<Self>` made for T has T's order.
pub fn itemAgrees(ts: ty.Types, q: anytype, tr: Def, args: Term, item: Def, signature: bool) anyerror!bool {
    var v: Settled(@TypeOf(q)) = .{ .ts = ts, .q = q, .tr = tr, .args = args };
    const n = ts.items(args).len;
    const all = try @import("solve/root.zig").concat(ts, ts.items(args), ts.items(try q.identity(item))[n..]);
    if (q.kind(item) == .assoc_type) return predicatesAgree(&v, try q.itemBounds(item), all);
    if (!try predicatesAgree(&v, try q.predicates(item), all)) return false;
    if (!signature) return true;
    const t = if (q.kind(item) == .assoc_fn) q.types.field((try q.signature(item)).sig, .sig, .tys) else try q.typeOf(item);
    return !ts.flags(try free(ts, try v.visit(try fold.subst(ts, t, all)))).has_via;
}

pub fn agrees(s: anytype, id: Def, tr: Def, args: Term) anyerror!bool {
    const imp = try s.q.impl(id);
    for ((try s.q.trait(tr)).items) |item| {
        if (s.q.kind(item) != .assoc_type and imp.provides(s.q, item) == null) continue;
        if (!try itemAgrees(s.ts, s.q, tr, args, item, true)) return false;
    }
    return true;
}

pub fn agreesAll(s: anytype, tr: Def, args: Term) anyerror!bool {
    for ((try s.q.trait(tr)).items) |item| if (!try itemAgrees(s.ts, s.q, tr, args, item, true)) return false;
    return true;
}
