//! Outlives predicates that types alone cannot decide. A body erases its
//! regions, so whoever needs such a predicate owes it: the debt lives in the
//! inference table (a rollback forgets it with the probe that made it), the
//! body checker gives it a place, and `flow` has to pay it.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const query = @import("query.zig");
const Def = @import("../ids.zig").Def;
const Expr = @import("../ids.zig").Expr;
const Term = ty.Term;
const ArrayList = std.ArrayList;

/// What a body has to show about lifetimes that it erased.
pub const Need = union(enum) {
    /// Indexes `declared(q, def)`.
    predicate: u32,
    /// The header of impl `def` wants `subject` to be `'static`.
    header,
    /// A trait or projection predicate that holds when its lifetimes agree.
    /// Everything erased, `def` is none.
    goal: Term,
    /// The result type of fn `def` is well formed, which its inputs do not say.
    result,
};

/// Null `at`: found inside a proof. `open`: nothing is owed if inference
/// gives `goal` no lifetime.
pub const Owed = struct {
    at: ?Expr = null,
    def: Def,
    need: Need,
    args: ty.List,
    subject: Term = .err,
    open: bool = false,
};

pub fn is(ts: ty.Types, pred: Term) bool {
    return switch (ts.tag(pred)) {
        .outlives_ty, .outlives_region => true,
        else => false,
    };
}

pub fn declared(q: anytype, def: Def) ![]const ty.Pred {
    return if (q.kind(def) == .opaque_type) q.itemBounds(def) else q.predicates(def);
}

pub fn mentions(ts: ty.Types, t: Term) bool {
    const f = ts.flags(t);
    return f.has_region or f.has_hidden;
}

/// A goal as the records name it.
pub fn key(ts: ty.Types, goal: Term) !Term {
    var k = ts.get(try fold.erase(ts, goal));
    if (k == .is_trait) k.is_trait.constness = .not;
    return ts.make(k);
}

/// Same answer for every lifetime.
pub fn indifferent(lang: anytype) bool {
    return switch (lang orelse return false) {
        .sized,
        .meta_sized,
        .pointee_sized,
        .freeze,
        .destruct,
        .tuple_trait,
        .fn_ptr_trait,
        .discriminant_kind,
        .pointee_trait,
        .transmute_trait,
        => true,
        else => false,
    };
}

/// An impl header that fixes a lifetime, or names one twice.
pub const Repeats = struct {
    ts: ty.Types,
    /// What the impl takes, when known: a type without lifetimes can be named twice.
    args: []const ty.Arg = &.{},
    seen: std.AutoHashMapUnmanaged(Term, void) = .empty,
    sensitive: bool = false,

    pub fn visit(w: *Repeats, t: Term) ty.Error!Term {
        switch (w.ts.tag(t)) {
            .re_static => w.sensitive = true,
            .re_param, .param => |tag| if (tag == .param and
                w.args.len != 0 and
                !mentions(w.ts, w.args[w.ts.field(t, .param, .index)].term()))
            {
                return t;
            } else if ((try w.seen.getOrPut(w.ts.allocator(), t)).found_existing) {
                w.sensitive = true;
            },
            else => return fold.mapChildren(w.ts, t, w),
        }
        return t;
    }
};

/// Whether an impl whose header has these arguments takes any lifetimes. What its conditions ignore, they say
/// themselves.
pub fn takesAny(ts: ty.Types, args: ty.List) ty.Error!bool {
    var walk: Repeats = .{ .ts = ts };
    defer walk.seen.deinit(ts.allocator());
    _ = try walk.visit(args);
    return !walk.sensitive;
}

/// `open`: an inference variable still hides the answer.
pub const Verdict = enum { proved, open, owed };

/// `subject` and `bound` are instantiated; `closures` lists what each closure captures.
pub fn judge(ts: ty.Types, q: anytype, env: Term, closures: anytype, subject: Term, bound: Term) !Verdict {
    if (subject == Term.re_static) return .proved;
    if (subject == bound and subject != Term.re_erased) return .proved;
    if (ts.tag(bound) == .re_infer) return .open;
    switch (ts.tag(subject)) {
        .re_infer => return .open,
        .re_erased, .re_param, .re_bound, .re_placeholder => return .owed,
        else => {},
    }
    var walk: Holds(@TypeOf(q), @TypeOf(closures)) = .{ .ts = ts, .q = q, .env = env, .closures = closures };
    defer walk.seen.deinit(ts.allocator());
    _ = try walk.visit(subject);
    return if (walk.loan) .owed else if (walk.open) .open else .proved;
}

/// A bound in scope as a body without lifetimes knows it. `T: 'static` holds for each lifetime,
/// `T: 'a` for one that is not known any more, so the two stay apart.
pub fn eraseBound(ts: ty.Types, bound: Term) !Term {
    const k = ts.get(bound);
    if (k != .outlives_ty or k.outlives_ty.region != Term.re_static) return fold.eraseFree(ts, bound);
    return ts.make(.{ .outlives_ty = .{
        .regions = k.outlives_ty.regions,
        .ty = try fold.eraseFree(ts, k.outlives_ty.ty),
        .region = .re_static,
    } });
}

/// Whether a type can hold a loan. A projection cannot when its arguments do not.
fn Holds(comptime Q: type, comptime Closures: type) type {
    return struct {
        ts: ty.Types,
        q: Q,
        env: Term,
        closures: Closures,
        loan: bool = false,
        open: bool = false,
        depth: u32 = 0,
        seen: IdMap(Term, void) = .empty,

        pub fn visit(w: *@This(), t: Term) anyerror!Term {
            if (w.loan) return t;
            switch (w.ts.get(t)) {
                // A constant may name the parameters around it, but its value holds no loan.
                .prim, .re_static, .ct_unevaluated => {},
                .infer, .ct_infer, .re_infer => w.open = true,
                .param, .alias => if (!try w.static(t)) {
                    if (w.ts.tag(t) == .param) w.loan = true else return w.children(t);
                },
                inline .closure, .coroutine_closure => |x| {
                    const known = if (Closures == void) null else w.closures.get(x.def);
                    if (known) |callable| {
                        if (callable.known != .all) w.open = true else _ = try w.visit(callable.captures);
                    } else w.loan = true;
                },
                .re_erased, .re_param, .re_bound, .re_placeholder, .placeholder, .dynamic, .coroutine => w.loan = true,
                .fn_ptr => {
                    w.loan = mentions(w.ts, t);
                    return if (w.loan) t else w.children(t);
                },
                else => return w.children(t),
            }
            return t;
        }

        fn children(w: *@This(), t: Term) anyerror!Term {
            if ((try w.seen.getOrPut(w.ts.allocator(), t)).found_existing) return t;
            if (w.depth == ty.nesting_limit) return error.FoldOverflow;
            w.depth += 1;
            defer w.depth -= 1;
            return fold.mapChildren(w.ts, t, w);
        }

        fn static(w: *@This(), t: Term) !bool {
            for (w.ts.items(w.env)) |fact| switch (w.ts.get(fact.term())) {
                .outlives_ty => |p| if (p.regions == 0 and p.region == Term.re_static and p.ty == t) return true,
                else => {},
            };
            if (w.ts.tag(t) != .alias) return false;
            const alias = w.ts.get(t).alias;
            for (try w.q.itemBounds(alias.def)) |p| switch (w.ts.get(p)) {
                .outlives_ty => |o| if (o.regions == 0 and
                    o.region == Term.re_static and
                    try fold.subst(w.ts, o.ty, alias.args) == t) return true,
                else => {},
            };
            return false;
        }
    };
}

/// A well-formed `&'a T` or `S<'a, T>` already proves the bounds that it
/// needs. Inputs of a function and the header of an impl are such evidence;
/// a function's result is not. `fields` also reads what the fields of a
/// nominal type need, which the language infers for its parameters.
pub fn implied(ts: ty.Types, q: anytype, def: Def, pred: Term, comptime fields: bool) !bool {
    const Q = @TypeOf(q.*);
    var walk: Evidence(@TypeOf(q), fields) = .{ .ts = ts, .q = q, .pred = pred };
    defer walk.seen.deinit(ts.allocator());
    switch (q.kind(def)) {
        .impl => {
            const imp = try q.impl(def);
            _ = try walk.visit(imp.self);
            if (imp.trait) |tr| _ = try walk.visit(tr.args);
        },
        .fn_, .assoc_fn => if (comptime @hasDecl(Q, "signature")) {
            const tys = ts.items(ts.field((try q.signature(def)).sig, .sig, .tys));
            for (tys[0 .. tys.len - 1]) |t| _ = try walk.visit(t.term());
        },
        else => {},
    }
    return walk.found;
}

pub fn Evidence(comptime Q: type, comptime fields: bool) type {
    return struct {
        ts: ty.Types,
        q: Q,
        pred: Term,
        found: bool = false,
        /// A projection could still hide evidence.
        hidden: bool = false,
        depth: u32 = 0,
        seen: IdMap(Term, void) = .empty,

        pub fn visit(w: *@This(), t: Term) anyerror!Term {
            if (w.found or (try w.seen.getOrPut(w.ts.allocator(), t)).found_existing) return t;
            if (w.depth == ty.nesting_limit) return error.FoldOverflow;
            w.depth += 1;
            defer w.depth -= 1;
            switch (w.ts.get(t)) {
                .ref => |r| {
                    const x = try read(w.ts, w.pred);
                    if (!x.binder and r.region == x.bound and try component(w.ts, r.ty, x.subject, 0)) w.found = true;
                },
                .adt => |x| {
                    for (try w.q.predicates(x.def)) |p| {
                        if (is(w.ts, p) and try fold.subst(w.ts, p, x.args) == w.pred) w.found = true;
                    }
                    if (comptime fields and infers(Q)) {
                        if (!w.found) {
                            for (try w.q.inferredOutlives(x.def)) |p| {
                                const wanted = try read(w.ts, w.pred);
                                const said = try instance(w.ts, p, x.args);
                                if (!wanted.binder and
                                    said.bound == wanted.bound and
                                    try component(w.ts, said.subject, wanted.subject, 0))
                                {
                                    w.found = true;
                                }
                            }
                        }
                    }
                },
                // Binders shift regions, and a projection's arguments need not be well-formed uses.
                .alias => {
                    w.hidden = true;
                    return t;
                },
                .fn_ptr, .dynamic => return t,
                else => {},
            }
            return fold.mapChildren(w.ts, t, w);
        }
    };
}

pub const Bound = struct { subject: Term, bound: Term };
const Bounds = std.array_hash_map.Auto(Bound, void);

/// What the result type of fn `def` needs to be well formed and its inputs do
/// not say, in the terms of its signature. Lifetimes that the signature binds stay bound.
pub fn formed(ts: ty.Types, q: anytype, def: Def, comptime fields: bool) ![]const Bound {
    const sig = try q.signature(def);
    const tys = ts.items(ts.field(sig.sig, .sig, .tys));
    const output = tys[tys.len - 1].term();
    if (!holds(ts, output)) return &.{};
    var walk: Formed(@TypeOf(q), fields) = .{ .ts = ts, .q = q };
    defer walk.seen.deinit(ts.allocator());
    defer walk.found.deinit(ts.allocator());
    _ = try walk.visit(output);
    var kept: ArrayList(Bound) = .empty;
    for (walk.found.keys()) |b| {
        const subject = try fold.shift(ts, b.subject, 1);
        const bound = try fold.shift(ts, b.bound, 1);
        if (!try implied(ts, q, def, try predicate(ts, subject, bound), fields)) try kept.append(ts.allocator(), b);
    }
    return kept.toOwnedSlice(ts.allocator());
}

/// The bounds that a projection's trait, and with `.item` also the item itself, put on their parameters: whoever names
/// the item owes them. rustc infers a type's own bounds from those of the trait alone.
pub fn behind(ts: ty.Types, q: anytype, alias: @FieldType(ty.Kind, "alias"), of: enum { trait, item }) ![]const Bound {
    if (alias.kind != .projection) return &.{};
    const tr = q.parent(alias.def) orelse return error.MissingProjectionParent;
    const args = try query.front(q, ts, tr, alias.args);
    var list: ArrayList(Bound) = .empty;
    for ([_]Def{ tr, alias.def }, [_]ty.List{ args, alias.args }, 0..) |d, with, i| {
        if (i == 0 or of == .item) {
            for (try q.predicates(d)) |p| {
                if (is(ts, p)) {
                    const said = try instance(ts, p, with);
                    if (!said.binder) {
                        try list.append(ts.allocator(), .{ .subject = said.subject, .bound = said.bound });
                    }
                }
            }
        }
    }
    return list.items;
}

/// What the regions and parameters of `terms` satisfy if each of them is well formed and `env` holds: `S<'a>: 'b` says `'a:
/// 'b`.
pub fn granted(ts: ty.Types, q: anytype, env: Term, terms: []const Term) ![]const Bound {
    var walk: Formed(@TypeOf(q), true) = .{ .ts = ts, .q = q };
    defer walk.seen.deinit(ts.allocator());
    for (terms) |t| _ = try walk.visit(t);
    for (ts.items(env)) |p| {
        if (ts.tag(p.term()) == .outlives_ty) {
            const said = try read(ts, p.term());
            if (!said.binder) try walk.need(said.subject, said.bound);
        }
    }
    return walk.found.keys();
}

fn holds(ts: ty.Types, t: Term) bool {
    const f = ts.flags(t);
    return f.has_region or f.has_param or f.has_placeholder;
}

fn Formed(comptime Q: type, comptime fields: bool) type {
    return struct {
        ts: ty.Types,
        q: Q,
        found: Bounds = .empty,
        seen: std.AutoHashMapUnmanaged(Term, void) = .empty,
        depth: u32 = 0,

        pub fn visit(w: *@This(), t: Term) anyerror!Term {
            if (!holds(w.ts, t)) return t;
            if ((try w.seen.getOrPut(w.ts.allocator(), t)).found_existing) return t;
            if (w.depth == ty.nesting_limit) return error.FoldOverflow;
            w.depth += 1;
            defer w.depth -= 1;
            switch (w.ts.get(t)) {
                .ref => |r| try w.need(r.ty, r.region),
                .adt => |x| {
                    for (try w.q.predicates(x.def)) |p| {
                        if (is(w.ts, p)) {
                            const i = try instance(w.ts, p, x.args);
                            if (!i.binder) try w.need(i.subject, i.bound);
                        }
                    }
                    if (comptime fields and infers(Q)) {
                        for (try w.q.inferredOutlives(x.def)) |p| {
                            const i = try instance(w.ts, p, x.args);
                            try w.need(i.subject, i.bound);
                        }
                    }
                },
                .alias => |x| {
                    for (try behind(w.ts, w.q, x, .item)) |b| try w.need(b.subject, b.bound);
                    return t;
                },
                .dynamic => |x| {
                    if (comptime supers(Q)) {
                        for (w.ts.items(x.preds)) |p| switch (w.ts.get(p.term())) {
                            .exists_trait => |e| try w.object(
                                e.trait,
                                try @import("solve/root.zig").concat(w.ts, &.{.of(.ty, .err)}, w.ts.items(e.args)),
                                x.region,
                            ),
                            else => {},
                        };
                    }
                    return t;
                },
                .fn_ptr => return t,
                else => {},
            }
            return fold.mapChildren(w.ts, t, w);
        }

        /// `dyn Tr + 'r` is no more than `'r` if `Tr` or a trait above it asks its implementors, here `err`, for more.
        fn object(w: *@This(), tr: Def, args: ty.List, r: Term) anyerror!void {
            if (w.depth == ty.nesting_limit) return error.FoldOverflow;
            w.depth += 1;
            defer w.depth -= 1;
            for (try w.q.superPredicates(tr)) |p| {
                const said = try fold.subst(w.ts, p, args);
                switch (w.ts.get(said)) {
                    .is_trait => |x| if (x.regions == 0 and w.ts.items(x.args)[0].term() == Term.err)
                        try w.object(x.trait, x.args, r),
                    .outlives_ty => |x| if (x.regions == 0 and x.ty == Term.err) {
                        // The object's own binder is around `said`.
                        const bound = (try read(w.ts, said)).bound;
                        if (w.ts.flags(bound).outer == 0) try w.need(r, bound);
                    },
                    else => {},
                }
            }
        }

        fn need(w: *@This(), t: Term, r: Term) !void {
            return divide(w.ts, t, r, &w.found);
        }
    };
}

/// Adds `t: 'r` for each part of `t` that can hold a loan.
fn divide(ts: ty.Types, t: Term, r: Term, found: *Bounds) !void {
    const Parts = struct {
        ts: ty.Types,
        r: Term,
        found: *Bounds,
        /// Inside an object or a fn pointer, whose own lifetimes constrain nothing.
        within: bool = false,
        /// A binder is around something that the parts so far do not say.
        hidden: bool = false,

        fn put(p: *@This(), x: Term) !void {
            try p.found.put(p.ts.allocator(), .{ .subject = x, .bound = p.r }, {});
        }

        pub fn visit(p: *@This(), x: Term) anyerror!Term {
            if (!holds(p.ts, x) or x == Term.re_static or x == p.r) return x;
            switch (p.ts.tag(x)) {
                .re_bound, .alias => if (p.within and p.ts.flags(x).outer != 0) {
                    p.hidden = p.hidden or p.ts.tag(x) == .alias;
                } else try p.put(x),
                .param, .re_param, .re_placeholder, .placeholder => try p.put(x),
                .dynamic, .fn_ptr => {
                    if (p.within) return fold.mapChildren(p.ts, x, p);
                    p.within = true;
                    p.hidden = p.ts.flags(x).outer != 0;
                    _ = try fold.mapChildren(p.ts, x, p);
                    p.within = false;
                    if (p.hidden) try p.put(x);
                },
                .ct_param, .ct_unevaluated => {},
                else => return fold.mapChildren(p.ts, x, p),
            }
            return x;
        }
    };
    var parts: Parts = .{ .ts = ts, .r = r, .found = found };
    _ = try parts.visit(t);
}

fn infers(comptime Q: type) bool {
    return @hasDecl(if (@typeInfo(Q) == .pointer) std.meta.Child(Q) else Q, "inferredOutlives");
}

fn supers(comptime Q: type) bool {
    return @hasDecl(if (@typeInfo(Q) == .pointer) std.meta.Child(Q) else Q, "superPredicates");
}

/// Where the language infers a bound for a type's parameters: it holds a lifetime and something else.
fn inferable(q: anytype, d: Def) !bool {
    const g = try q.generics(d);
    if (g.count() < 2) return false;
    for (g.own) |p| if (p.sort == .region) return true;
    return false;
}

/// The bounds between the parameters of type `d` that its fields need. `'static` is no such bound: it has to be
/// written. Types that hold each other are settled together, so the depth of a syntax tree's types does not matter.
pub fn inferred(q: anytype, d: Def) ![]const ty.Pred {
    if (!try inferable(q, d)) return &.{};
    const ts = q.types;
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse ts.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    const Use = struct { by: u32, of: u32, args: ty.List };
    const Uses = struct {
        ts: ty.Types,
        q: @TypeOf(q),
        a: std.mem.Allocator,
        owner: Def,
        nodes: std.array_hash_map.Auto(Def, Bounds) = .empty,
        uses: ArrayList(Use) = .empty,
        at: u32 = 0,
        seen: std.AutoHashMapUnmanaged(Term, void) = .empty,

        fn need(w: *@This(), subject: Term, bound: Term) !void {
            // A lifetime that a fn pointer or an object binds is no parameter of the type.
            if (w.ts.tag(bound) == .re_param) try divide(w.ts, subject, bound, &w.nodes.values()[w.at]);
        }

        pub fn visit(w: *@This(), t: Term) anyerror!Term {
            if (!holds(w.ts, t) or (try w.seen.getOrPut(w.a, t)).found_existing) return t;
            switch (w.ts.get(t)) {
                .ref => |r| try w.need(r.ty, r.region),
                .adt => |x| {
                    for (try w.q.predicates(x.def)) |p| {
                        if (is(w.ts, p)) {
                            const i = try instance(w.ts, p, x.args);
                            if (!i.binder) try w.need(i.subject, i.bound);
                        }
                    }
                    if (x.def.crate != w.owner.crate) {
                        for (try w.q.inferredOutlives(x.def)) |p| {
                            const i = try instance(w.ts, p, x.args);
                            try w.need(i.subject, i.bound);
                        }
                    } else if (try inferable(w.q, x.def)) {
                        const slot = try w.nodes.getOrPutValue(w.a, x.def, .empty);
                        try w.uses.append(w.a, .{ .by = w.at, .of = @intCast(slot.index), .args = x.args });
                    }
                },
                // What a projection, a fn pointer or an object names has to be well formed as well.
                .alias => |x| for (try behind(w.ts, w.q, x, .trait)) |b| try w.need(b.subject, b.bound),
                else => {},
            }
            return fold.mapChildren(w.ts, t, w);
        }
    };
    var w: Uses = .{ .ts = ts, .q = q, .a = a, .owner = d };
    defer for (w.nodes.values()) |*b| b.deinit(ts.allocator());
    try w.nodes.put(a, d, .empty);
    while (w.at < w.nodes.count()) : (w.at += 1) {
        w.seen.clearRetainingCapacity();
        for ((try q.adt(w.nodes.keys()[w.at])).variants) |variant| {
            for (variant.fields) |f| {
                _ = try w.visit(try q.typeOf(f));
            }
        }
    }
    var changed = true;
    while (changed) {
        changed = false;
        for (w.uses.items) |u| {
            const to = &w.nodes.values()[u.by];
            const before = to.count();
            var i: usize = 0;
            while (i < w.nodes.values()[u.of].count()) : (i += 1) {
                // A type that holds itself with ever larger arguments has no end.
                if (i == 1024) return error.GapInferredBounds;
                const b = w.nodes.values()[u.of].keys()[i];
                const bound = try fold.subst(ts, b.bound, u.args);
                if (ts.tag(bound) == .re_param) try divide(ts, try fold.subst(ts, b.subject, u.args), bound, to);
            }
            changed = changed or to.count() != before;
        }
    }
    var out: ArrayList(ty.Pred) = .empty;
    for (w.nodes.values()[0].keys()) |b| {
        if (ts.flags(b.subject).outer == 0) try out.append(q.a, try predicate(ts, b.subject, b.bound));
    }
    return out.toOwnedSlice(q.a);
}

pub fn predicate(ts: ty.Types, subject: Term, bound: Term) !Term {
    return ts.make(if (ty.isRegion(ts.tag(subject)))
        .{ .outlives_region = .{ .regions = 0, .a = subject, .b = bound } }
    else
        .{ .outlives_ty = .{ .regions = 0, .ty = subject, .region = bound } });
}

/// `t: 'r` holds only when each component's does.
pub fn component(ts: ty.Types, t: Term, part: Term, depth: u32) !bool {
    if (t == part) return true;
    if (depth == ty.nesting_limit) return error.FoldOverflow;
    switch (ts.get(t)) {
        inline .ref, .slice, .array, .ptr, .pattern => |x, tag| {
            if (tag == .ref and x.region == part) return true;
            const inner = if (@hasField(@TypeOf(x), "ty")) x.ty else x.elem;
            return component(ts, inner, part, depth + 1);
        },
        .tuple => |x| return any(ts, x.elems, part, depth),
        .adt => |x| return any(ts, x.args, part, depth),
        // What its own binder binds constrains nothing, and is never the part that we look for.
        .dynamic => |x| {
            if (ts.flags(part).outer != 0) return false;
            if (x.region == part) return true;
            for (ts.items(x.preds)) |p| switch (ts.get(p.term())) {
                .exists_trait => |v| if (try any(ts, v.args, part, depth)) return true,
                .exists_projection => |v| if (try any(ts, v.args, part, depth) or
                    v.term.sort != .const_ and try component(ts, v.term.term(), part, depth + 1)) return true,
                else => {},
            };
            return false;
        },
        .fn_ptr => |x| return ts.flags(part).outer == 0 and try any(ts, ts.field(x.sig, .sig, .tys), part, depth),
        else => return false,
    }
}

fn any(ts: ty.Types, args: Term, part: Term, depth: u32) error{FoldOverflow}!bool {
    for (ts.items(args)) |arg| if (arg.sort != .const_ and try component(ts, arg.term(), part, depth + 1)) return true;
    return false;
}

/// The smallest types around each `'static` of an impl header. A body cannot
/// see the region itself, and the whole type being `'static` is enough.
pub const Permanent = struct {
    ts: ty.Types,
    found: ArrayList(Term) = .empty,
    here: bool = false,
    depth: u32 = 0,

    pub fn visit(w: *Permanent, t: Term) anyerror!Term {
        if (t == Term.re_static) w.here = true;
        if (!w.ts.flags(t).has_region) return t;
        if (w.depth == ty.nesting_limit) return error.FoldOverflow;
        w.depth += 1;
        defer w.depth -= 1;
        // An argument list belongs to the type that holds it.
        if (w.ts.tag(t) == .list) return fold.mapChildren(w.ts, t, w);
        const outer = w.here;
        w.here = false;
        _ = try fold.mapChildren(w.ts, t, w);
        if (w.here) try w.found.append(w.ts.allocator(), t);
        w.here = outer;
        return t;
    }
};

/// What a declared predicate says about these arguments.
pub fn instance(ts: ty.Types, pred: Term, args: ty.List) !Said {
    return read(ts, try fold.subst(ts, pred, args));
}

pub const Said = struct { subject: Term, bound: Term, binder: bool };

/// As `instance`, for a predicate in the terms at hand.
pub fn read(ts: ty.Types, pred: Term) !Said {
    const subject, const bound, const regions = switch (ts.get(pred)) {
        .outlives_ty => |p| .{ p.ty, p.region, p.regions },
        .outlives_region => |p| .{ p.a, p.b, p.regions },
        else => return error.UnsupportedPredicate,
    };
    if (regions != 0) {
        // `for<'a> T: P<'a> + 'static` says it once for all of them, and what outlives each `'a` outlives `'static`.
        if (ts.flags(subject).outer == 0) {
            if (ts.flags(bound).outer == 0) return .{ .subject = subject, .bound = bound, .binder = false };
            if (ts.tag(bound) == .re_bound and ts.field(bound, .re_bound, .depth) == 0) {
                return .{ .subject = subject, .bound = .re_static, .binder = false };
            }
        }
        return .{ .subject = subject, .bound = bound, .binder = true };
    }
    // A binder that binds nothing still shifts what is bound outside of it.
    return .{
        .subject = try fold.open(ts, subject, .no_args),
        .bound = try fold.open(ts, bound, .no_args),
        .binder = false,
    };
}
