//! Outlives predicates that types alone cannot decide. A body erases its
//! regions, so whoever needs such a predicate owes it: the debt lives in the
//! inference table (a rollback forgets it with the probe that made it), the
//! body checker gives it a place, and `flow` has to pay it.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const Def = @import("../ids.zig").Def;
const Expr = @import("../body/hir.zig").Expr;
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
    seen: std.AutoHashMapUnmanaged(Term, void) = .empty,
    sensitive: bool = false,
    pub fn visit(w: *Repeats, t: Term) anyerror!Term {
        switch (w.ts.tag(t)) {
            .re_static => w.sensitive = true,
            .re_param, .param => if ((try w.seen.getOrPut(w.ts.allocator(), t)).found_existing) {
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
                .prim, .re_static => {},
                .infer, .ct_infer, .re_infer => w.open = true,
                .param, .alias => if (!try w.static(t)) {
                    if (w.ts.tag(t) == .param) w.loan = true else return w.children(t);
                },
                .closure => |x| {
                    const known = if (Closures == void) null else w.closures.get(x.def);
                    if (known) |callable| {
                        _ = try w.visit(callable.captures);
                    } else w.loan = true;
                },
                .re_erased, .re_param, .re_bound, .re_placeholder, .placeholder, .dynamic, .fn_ptr, .coroutine, .coroutine_closure => w.loan = true,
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

fn holds(ts: ty.Types, t: Term) bool {
    const f = ts.flags(t);
    return f.has_region or f.has_param;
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
                .alias, .fn_ptr, .dynamic => return t,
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
                    .param, .re_param, .re_bound, .alias, .dynamic, .fn_ptr => try p.w.found.put(p.w.ts.allocator(), .{ .subject = t, .bound = p.r }, {}),
                    .ct_param => {},
                    else => return fold.mapChildren(p.w.ts, t, p),
                }
                return t;
            }
        };
    };
}

/// `t: 'r` holds only when each component's does.
fn component(ts: ty.Types, t: Term, part: Term, depth: u32) !bool {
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
const Said = struct { subject: Term, bound: Term, binder: bool };
fn read(ts: ty.Types, pred: Term) !Said {
    const subject, const bound, const regions = switch (ts.get(pred)) {
        .outlives_ty => |p| .{ p.ty, p.region, p.regions },
        .outlives_region => |p| .{ p.a, p.b, p.regions },
        else => return error.UnsupportedPredicate,
    };
    if (regions != 0) return .{ .subject = subject, .bound = bound, .binder = true };
    // A binder that binds nothing still shifts what is bound outside of it.
    return .{ .subject = try fold.open(ts, subject, .no_args), .bound = try fold.open(ts, bound, .no_args), .binder = false };
}

test "rust.body a declared 'static matches erased types and is owed" {
    const decl = " #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Cp{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} #[lang=\"deref\"] trait De{#[lang=\"deref_target\"] type Target:?Sized; fn deref(&self)->&Self::Target;} trait Say{fn say(&self){}} trait Any{} impl Say for dyn Any+'static {} impl<T:Say> Say for Own<T>{} struct Own<T>(T); struct Ptr<T:?Sized>(*const T); impl<T:?Sized+Say> Say for Ptr<T>{} impl Say for &'static str{} trait From<T>{fn from(t:T)->Self;} impl From<&'static str> for u8{fn from(t:&'static str)->u8{1}} trait Get{type X;fn get(&self)->Self::X;} impl Get for u8{type X=&'static str; fn get(&self)->&'static str{\"a\"}} fn say<T:Say>(_:T){} fn take(_:&str){} fn need<T:Get<X=&'static str>>(_:T){} trait Tab{type Y:From<&'static str>;} impl dyn Any{fn is(&self)->bool{true}} trait Put<'a>{fn put(&self,x:&'a u8);} impl Put<'static> for bool{fn put(&self,x:&'static u8){}}";
    try expectOwed(decl, &.{
        .{ .owed = 1, .sound = true, .source = "fn f(p:Ptr<dyn Any>){say(p)}" },
        .{ .owed = 1, .sound = true, .source = "fn f(){say(\"a\")}" },
        .{ .owed = 1, .source = "fn f(x:&str){say(x)}" },
        .{ .owed = 1, .source = "fn f(x:&str){say(Own(x))}" },
        .{ .owed = 1, .sound = true, .source = "fn f(){let x:u8=From::from(\"a\");}" },
        .{ .owed = 1, .source = "fn f(a:&str){let x=<u8 as From<_>>::from(a);}" },
        .{ .owed = 0, .source = "fn f(x:u8){let mut a=\"b\"; a=x.get(); let z=[a,x.get()]; take(z[0])}" },
        .{ .owed = 0, .source = "fn f(x:u8){need(x)}" },
        .{ .owed = 0, .source = "fn f<T:From<&'static str>>()->T{T::from(\"a\")}" },
        .{ .owed = 0, .source = "fn f<T:Tab>()->T::Y{<T::Y as From<_>>::from(\"a\")}" },
        .{ .owed = 1, .source = "fn f(x:&dyn Any)->bool{x.is()}" },
        .{ .owed = 1, .source = "fn f(t:bool,x:u8){t.put(&x)}" },
        .{ .owed = 1, .source = "fn f(x:&u8){Own(1u8).put(x)} trait P<'a>{fn put(&self,x:&'a u8);} impl P<'static> for Own<u8>{fn put(&self,x:&'static u8){}}" },
    });
}

// `sound` bodies are valid Rust that only regions can prove.
const Case = struct { owed: usize, sound: bool = false, source: []const u8 };
fn expectOwed(decl: []const u8, cases: []const Case) !void {
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case.source});
        var buf: [4096]u8 = undefined;
        const text = try std.fmt.bufPrint(&buf, "{s}{s}", .{ case.source, decl });
        try std.testing.expectEqual(case.owed, try @import("../tests/solve.zig").owes(text, !case.sound));
    }
}

test "rust.body outlives obligations are proved from types or handed to flow" {
    const decl = " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait Cp{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} #[lang=\"fn_once\"] trait Once<A>{#[lang=\"fn_once_output\"] type Output;} fn want<T:'static>(_:T){} trait Any{} impl<T:'static> Any for T{} fn any<T:Any>(_:T){} struct Own<T>(T); trait Long:'static{} trait Longer:Long{} struct Held<'a,T:'a>(&'a T); trait Show{} impl<'a,T:'a> Show for Held<'a,T>{} fn show<T:Show>(_:T){} fn near<'a,T:'a>(_:&'a T){} fn far<'a,T:'a>(_:T,_:&'a u8){} struct Cell<T>(*mut T); fn none<T>()->Cell<T>{loop{}} fn get<T>(_:&Cell<T>)->T{loop{}} fn put<T>(_:&Cell<T>,_:T){} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type T; fn deref(&self)->&Self::T;} struct Ptr<T>(T); struct In{a:u8} impl In{fn n(&self)->u8{0}} impl<T:'static> D for Ptr<T>{type T=In; fn deref(&self)->&In{loop{}}}";
    try expectOwed(decl, &.{
        // `T: 'static` through a call, directly and through an impl's condition.
        .{ .owed = 1, .source = "fn f(x:&u8){want(x)}" },
        .{ .owed = 1, .source = "fn f<T>(x:T){want(x)}" },
        .{ .owed = 1, .source = "fn f(x:&u8){any(x)}" },
        .{ .owed = 1, .source = "fn f(x:&u8){any(Own(x))}" },
        // The second proof must not find the first one's debt paid by a cache.
        .{ .owed = 2, .source = "fn f(x:&u8){any(x); any(x)}" },
        .{ .owed = 0, .source = "fn f(x:u8){want(x); any(Own(x))}" },
        .{ .owed = 0, .source = "fn f<T:'static>(x:T){want(Own(x))}" },
        .{ .owed = 0, .source = "fn f<T:Longer>(x:T){want(x)}" },
        // A goal that waits for its type owes once, at its own place.
        .{ .owed = 1, .source = "fn f(x:&u8){let o=none(); any(get(&o)); put(&o,x)}" },
        .{ .owed = 2, .source = "fn f(x:&u8){let o=none(); any(get(&o)); any(get(&o)); put(&o,x)}" },
        .{ .owed = 0, .source = "fn f(x:u8){let o=none(); any(get(&o)); put(&o,x)}" },
        // So does a dereference on the way to a member.
        .{ .owed = 1, .source = "fn f(x:Ptr<&u8>)->u8{x.a}" },
        .{ .owed = 1, .source = "fn f(x:Ptr<&u8>)->u8{x.n()}" },
        .{ .owed = 0, .source = "fn f(x:Ptr<u8>)->u8{x.n()}" },
        // A closure owes for what it captures.
        .{ .owed = 1, .source = "fn f(x:u8){let r=&x; want(move||{r;})}" },
        .{ .owed = 0, .source = "fn f(x:u8){want(move||{x;})}" },
        // A struct's own bound, and one that its header or a reference implies.
        .{ .owed = 1, .sound = true, .source = "fn f<'a,T>(x:&'a T)->Bound<'a,T>{Bound(x)} struct Bound<'a,T:'a>(&'a T);" },
        // The trait's own `'static` wins over the reference's lifetime.
        .{ .owed = 0, .source = "fn f<'a>(x:&'a dyn Fixed)->&'a (dyn Fixed+'static){x} trait Fixed:'static{}" },
        .{ .owed = 0, .source = "fn f<T:Show>(x:T){show(x)}" },
        .{ .owed = 0, .source = "fn f<'a,T>(x:Held<'a,T>){show(x)}" },
        .{ .owed = 0, .source = "fn f<T>(x:&T){near(x)}" },
        .{ .owed = 1, .sound = true, .source = "fn f<T>(x:T,y:&u8){far(x,y)}" },
        .{ .owed = 1, .source = "fn f<'a>(x:&'a u8)->impl Show+'static{Mine(x)} struct Mine<'a>(&'a u8); impl<'a> Show for Mine<'a>{}" },
    });
}
