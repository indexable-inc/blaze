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
pub const Owed = struct { at: ?Expr = null, def: Def, need: Need, args: ty.List, subject: Term = .err, open: bool = false };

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
        .sized, .meta_sized, .pointee_sized, .freeze, .destruct, .tuple_trait, .fn_ptr_trait, .discriminant_kind, .pointee_trait, .transmute_trait => true,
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
    pub fn visit(w: *Repeats, t: Term) anyerror!Term {
        switch (w.ts.tag(t)) {
            .re_static => w.sensitive = true,
            .re_param, .param => |tag| if (tag == .param and w.args.len != 0 and !mentions(w.ts, w.args[w.ts.get(t).param.index].term())) {
                return t;
            } else if ((try w.seen.getOrPut(w.ts.allocator(), t)).found_existing) {
                w.sensitive = true;
            },
            else => return fold.mapChildren(w.ts, t, w),
        }
        return t;
    }
};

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
            if (w.depth == 128) return error.FoldOverflow;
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
                .outlives_ty => |o| if (o.regions == 0 and o.region == Term.re_static and try fold.subst(w.ts, o.ty, alias.args) == t) return true,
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
            const tys = ts.items(ts.get((try q.signature(def)).sig).sig.tys);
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
            if (w.depth == 128) return error.FoldOverflow;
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
                    if (fields and !w.found and x.args != Term.no_args) for ((try w.q.adt(x.def)).variants) |variant| {
                        for (variant.fields) |f| _ = try w.visit(try fold.subst(w.ts, try w.q.typeOf(f), x.args));
                    };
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
/// What the result type of fn `def` needs to be well formed and its inputs do
/// not say, in the terms of its signature. Lifetimes that the signature binds stay bound.
pub fn formed(ts: ty.Types, q: anytype, def: Def, comptime fields: bool) ![]const Bound {
    const sig = try q.signature(def);
    const tys = ts.items(ts.get(sig.sig).sig.tys);
    const output = tys[tys.len - 1].term();
    if (!holds(ts, output)) return &.{};
    var walk: Formed(@TypeOf(q), fields) = .{ .ts = ts, .q = q };
    defer walk.seen.deinit(ts.allocator());
    defer walk.found.deinit(ts.allocator());
    _ = try walk.visit(output);
    var kept: std.ArrayList(Bound) = .empty;
    for (walk.found.keys()) |b| {
        const subject = try fold.shift(ts, b.subject, 1);
        const bound = try fold.shift(ts, b.bound, 1);
        const pred = try ts.make(if (ty.isRegion(ts.tag(subject)))
            .{ .outlives_region = .{ .regions = 0, .a = subject, .b = bound } }
        else
            .{ .outlives_ty = .{ .regions = 0, .ty = subject, .region = bound } });
        if (!try implied(ts, q, def, pred, fields)) try kept.append(ts.allocator(), b);
    }
    return kept.toOwnedSlice(ts.allocator());
}

/// The bounds that the trait of a projection puts on its own parameters: whoever names the item owes them.
pub fn behind(ts: ty.Types, q: anytype, alias: @FieldType(ty.Kind, "alias")) ![]const Bound {
    if (alias.kind != .projection) return &.{};
    const tr = q.parent(alias.def) orelse return error.MissingProjectionParent;
    const args = try query.front(q, ts, tr, alias.args);
    var list: std.ArrayList(Bound) = .empty;
    for (try q.predicates(tr)) |p| if (is(ts, p)) {
        const said = try instance(ts, p, args);
        if (!said.binder) try list.append(ts.allocator(), .{ .subject = said.subject, .bound = said.bound });
    };
    return list.items;
}

/// What the regions and parameters of `terms` satisfy if each of them is well formed.
pub fn granted(ts: ty.Types, q: anytype, terms: []const Term) ![]const Bound {
    var walk: Formed(@TypeOf(q), true) = .{ .ts = ts, .q = q };
    defer walk.seen.deinit(ts.allocator());
    for (terms) |t| _ = try walk.visit(t);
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
        found: std.array_hash_map.Auto(Bound, void) = .empty,
        seen: std.AutoHashMapUnmanaged(Term, void) = .empty,
        depth: u32 = 0,

        pub fn visit(w: *@This(), t: Term) anyerror!Term {
            if (!holds(w.ts, t)) return t;
            if ((try w.seen.getOrPut(w.ts.allocator(), t)).found_existing) return t;
            if (w.depth == 128) return error.FoldOverflow;
            w.depth += 1;
            defer w.depth -= 1;
            switch (w.ts.get(t)) {
                .ref => |r| try w.need(r.ty, r.region),
                .adt => |x| {
                    for (try w.q.predicates(x.def)) |p| if (is(w.ts, p)) {
                        const i = try instance(w.ts, p, x.args);
                        if (!i.binder) try w.need(i.subject, i.bound);
                    };
                    // Only a bound of `'static` has to be written.
                    if (fields and w.ts.items(x.args).len > 1 and w.ts.flags(x.args).has_region) for ((try w.q.adt(x.def)).variants) |variant| {
                        for (variant.fields) |f| _ = try w.visit(try fold.subst(w.ts, try w.q.typeOf(f), x.args));
                    };
                },
                .alias => |x| {
                    for (try behind(w.ts, w.q, x)) |b| try w.need(b.subject, b.bound);
                    return t;
                },
                .fn_ptr, .dynamic => return t,
                else => {},
            }
            return fold.mapChildren(w.ts, t, w);
        }
        /// `t: 'r` for each part of `t` that can hold a loan.
        fn need(w: *@This(), t: Term, r: Term) !void {
            var parts: Parts = .{ .w = w, .r = r };
            _ = try parts.visit(t);
        }
        const Parts = struct {
            w: *Self,
            r: Term,
            const Self = Formed(Q, fields);
            pub fn visit(p: *Parts, t: Term) anyerror!Term {
                if (!holds(p.w.ts, t) or t == Term.re_static or t == p.r) return t;
                switch (p.w.ts.tag(t)) {
                    .param, .re_param, .re_bound, .re_placeholder, .placeholder, .alias, .dynamic, .fn_ptr => try p.w.found.put(p.w.ts.allocator(), .{ .subject = t, .bound = p.r }, {}),
                    .ct_param, .ct_unevaluated => {},
                    else => return fold.mapChildren(p.w.ts, t, p),
                }
                return t;
            }
        };
    };
}

/// `t: 'r` holds only when each component's does.
pub fn component(ts: ty.Types, t: Term, part: Term, depth: u32) !bool {
    if (t == part) return true;
    if (depth == 128) return error.FoldOverflow;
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
                .exists_projection => |v| if (try any(ts, v.args, part, depth) or v.term.sort != .const_ and try component(ts, v.term.term(), part, depth + 1)) return true,
                else => {},
            };
            return false;
        },
        .fn_ptr => |x| return ts.flags(part).outer == 0 and try any(ts, ts.get(x.sig).sig.tys, part, depth),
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
    found: std.ArrayList(Term) = .empty,
    here: bool = false,
    depth: u32 = 0,

    pub fn visit(w: *Permanent, t: Term) anyerror!Term {
        if (t == Term.re_static) w.here = true;
        if (!w.ts.flags(t).has_region) return t;
        if (w.depth == 128) return error.FoldOverflow;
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
    if (regions != 0) return .{ .subject = subject, .bound = bound, .binder = true };
    // A binder that binds nothing still shifts what is bound outside of it.
    return .{ .subject = try fold.open(ts, subject, .no_args), .bound = try fold.open(ts, bound, .no_args), .binder = false };
}
