//! `T via W` has the layout of T and takes the traits of the named impl W from W.
//! It is a type of its own, so `Set<T>` and `Set<T via W>` never meet. Every
//! rule here answers "no" or refuses when T's impl and W's could disagree.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const ids = @import("../../ids.zig");
const query = @import("../../items/query.zig");
const Context = @import("../../items/context.zig").Context;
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
    return q.db.index.witnesses(q.parent(w) orelse .none, q.name(w));
}

pub fn lower(q: anytype, d: Def, c: *Context, x: anytype) Error!Term {
    const t = try @import("../../items/lower.zig").lower(q, d, c, x.ty);
    if (q.types.tag(t) == .via) return q.fail(d, "a witness type takes one witness");
    const tree = &q.source(d).tree;
    for (tree.list(tree.as(.path, x.witness).segments)) |seg|
        if (tree.as(.segment, seg).args != .none) return q.fail(d, "a witness takes no arguments");
    const r = q.path(d, x.witness) orelse return q.fail(d, "unresolved witness");
    if (r.unresolved != 0 or r.res != .def or !named(q, r.res.def)) return q.fail(d, "a witness must be a named impl");
    const w = r.res.def;
    const wanted = query.SelfKey.of(q.types, try q.typeOf(w));
    const key = query.SelfKey.of(q.types, t);
    if (wanted != .any and key != .any and !std.meta.eql(wanted, key)) return q.fail(d, "the witness is for another type");
    return q.types.make(.{ .via = .{ .ty = t, .witness = w } });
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
            if (p == .is_trait and p.is_trait.polarity == .positive) try set.put(a, p.is_trait.trait, {});
        }
    }
    return set;
}

/// Impls of these state facts about the type itself, which no scope can change.
fn fixed(q: anytype, tr: Def) Error!bool {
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

fn replace(ts: ty.Types, args: Term, from: Term, to: Term) !Term {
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
    return replace(ts, args, via, ts.get(via).via.ty);
}

const Free = struct {
    ts: ty.Types,

    pub fn visit(f: Free, t: Term) std.mem.Allocator.Error!Term {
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
pub fn represent(ts: ty.Types, t: Term) std.mem.Allocator.Error!Term {
    const Walk = struct {
        ts: ty.Types,

        pub fn visit(w: @This(), x: Term) std.mem.Allocator.Error!Term {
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

const Bare = struct {
    ts: ty.Types,

    pub fn visit(b: Bare, t: Term) std.mem.Allocator.Error!Term {
        if (!b.ts.flags(t).has_via) return t;
        const k = b.ts.get(t);
        return if (k == .via) b.visit(k.via.ty) else fold.mapChildren(b.ts, t, b);
    }
};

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
            if (v.depth == 128) return error.WitnessDepth;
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
fn itemAgrees(ts: ty.Types, q: anytype, tr: Def, args: Term, item: Def, signature: bool) anyerror!bool {
    var v: Settled(@TypeOf(q)) = .{ .ts = ts, .q = q, .tr = tr, .args = args };
    const n = ts.items(args).len;
    const all = try @import("../../types/solve/root.zig").concat(ts, ts.items(args), ts.items(try q.identity(item))[n..]);
    if (q.kind(item) == .assoc_type) return predicatesAgree(&v, try q.itemBounds(item), all);
    if (!try predicatesAgree(&v, try q.predicates(item), all)) return false;
    if (!signature) return true;
    const t = if (q.kind(item) == .assoc_fn) q.types.get((try q.signature(item)).sig).sig.tys else try q.typeOf(item);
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

/// Checks what only a named impl must satisfy. The result is its trait's arguments
/// as `T via d` sees them, against which its items are checked.
pub fn header(q: anytype, d: Def, i: *const query.Impl) Error!Term {
    const tr = i.trait.?;
    if (tr.polarity == .negative) return q.fail(d, "negative named impl");
    if (i.has_defaults) return q.fail(d, "a named impl cannot be specialized");
    if (try fixed(q, tr.def)) return refuse(q, d, tr.def, "cannot override");
    const a = q.types.allocator();
    var over = try above(q, a, tr.def);
    defer over.deinit(a);
    supers: for (over.keys()) |super| {
        if (try fixed(q, super)) continue;
        for (group(q, d)) |other| if ((try q.impl(other)).trait.?.def == super) continue :supers;
        return refuse(q, d, super, "must also implement");
    }
    const args = try wrap(q.types, tr.args, i.self, d);
    for ((try q.trait(tr.def)).items) |item| {
        if (q.kind(item) != .assoc_type and i.provides(q, item) == null) continue;
        const ok = itemAgrees(q.types, q, tr.def, args, item, q.kind(item) != .assoc_fn) catch |err|
            return @import("../../items/coherence.zig").propagate(q, d, err);
        if (!ok) return refuse(q, d, item, "cannot supply, because of where it uses `Self`:");
    }
    return args;
}

fn refuse(q: anytype, d: Def, other: Def, what: []const u8) Error {
    return q.fail(d, try std.fmt.allocPrint(q.a, "named impl `{s}` {s} `{s}`", .{ q.text(q.name(d)), what, q.text(q.name(other)) }));
}

/// A variable may already stand for a witness type.
pub fn mentions(c: anytype, t: Term) !bool {
    const f = c.ts.flags(t);
    return f.has_via or f.has_infer and c.ts.flags(try c.table.resolve(t)).has_via;
}

/// Coerces between types that differ only by freely converting witnesses.
/// Null leaves the pair to the other coercions.
pub fn convert(c: anytype, e: anytype, a: Term, b: Term) anyerror!?Term {
    const eq = @import("../../types/relate.zig").eq;
    const x = c.ts.get(a);
    const y = c.ts.get(b);
    // A literal has a number's own type before it takes a witness.
    if (x == .infer and x.infer.kind != .general and y == .via and try eq(&c.table, a, y.via.ty)) {
        try c.adjust(e, .witness, b);
        return b;
    }
    if (x == .infer or y == .infer or try eq(&c.table, a, b)) return null;
    const from = try c.table.resolve(a);
    const to = try c.table.resolve(b);
    if (x == .ref and y == .ref and (x.ref.mutability == .mut or y.ref.mutability == .not)) {
        const inner = c.ts.get(from).ref.ty;
        if (try eq(&c.table, try free(c.ts, inner), try free(c.ts, c.ts.get(to).ref.ty))) {
            const borrow = try c.ts.make(.{ .ref = .{ .ty = inner, .region = .re_erased, .mutability = y.ref.mutability } });
            try c.adjust(e, .{ .deref = null }, inner);
            try c.adjust(e, .{ .borrow = .{ .mutability = y.ref.mutability, .two_phase = false } }, borrow);
            try c.adjust(e, .witness, b);
            return b;
        }
    } else if (try eq(&c.table, try free(c.ts, from), try free(c.ts, to))) {
        try c.adjust(e, .witness, b);
        return b;
    }
    // Only the witnesses differ, inside a type that may depend on them.
    if (try eq(&c.table, try Bare.visit(.{ .ts = c.ts }, from), try Bare.visit(.{ .ts = c.ts }, to))) return c.fault(e, .mismatched_types, a, b);
    return null;
}

pub const core =
    " #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} enum O{L,G}" ++
    " trait Eq{fn same(&self,o:&Self)->bool;} trait Ord:Eq{fn cmp(&self,o:&Self)->O; fn top(self,o:Self)->Self where Self:Sized{self}}" ++
    " struct S; struct T; struct Set<X>(X); fn need<X:Ord>(_:&X){} fn show<X:Show>(_:X){} trait Show{fn show(&self);}" ++
    " impl Eq for S{fn same(&self,o:&S)->bool{true}} impl Ord for S{fn cmp(&self,o:&S)->O{O::L}}" ++
    " impl W:Eq for S{fn same(&self,o:&S)->bool{true}} impl W:Ord for S{fn cmp(&self,o:&S)->O{O::G}}";

test "rust.ext_types witnesses never meet another impl" {
    const check = @import("../../types/solve/source_test.zig").check;
    const Case = struct { []const u8, ?@import("../../body/typed.zig").Code };
    for ([_]Case{
        // Values convert, containers do not.
        .{ "fn f(x:S)->S via W{x}", null },
        .{ "fn f(x:S via W)->S{x}", null },
        .{ "fn f(x:&[S])->&[S via W]{x}", null },
        .{ "fn f(x:&mut S)->&S via W{x}", null },
        .{ "fn f(x:&S)->&mut S via W{x}", .mismatched_types },
        .{ "fn f(x:(S,[S via W;2]))->(S via W,[S;2]){x}", null },
        .{ "fn f(x:Set<S>)->Set<S via W>{x}", .mismatched_types },
        .{ "fn f(x:Set<S via W>)->Set<S>{x}", .mismatched_types },
        .{ "fn f(x:&Set<S>)->&Set<S via W>{x}", .mismatched_types },
        .{ "fn f(x:Set<S via W>)->Set<S via W>{x}", null },
        // The witness serves bounds and methods.
        .{ "fn f(x:&S via W){need(x)}", null },
        .{ "fn f(x:&S via W,y:&S via W)->O{x.cmp(y)}", null },
        .{ "fn f(x:S via P)->u8{x.pick()} trait Pick{type Out; fn pick(&self)->Self::Out;} impl P:Pick for S{type Out=u8; fn pick(&self)->Self::Out{1}} impl Pick for S{type Out=u16; fn pick(&self)->u16{1}}", null },
        .{ "fn f(x:S)->u16{x.pick()} trait Pick{type Out; fn pick(&self)->Self::Out;} impl P:Pick for S{type Out=u8; fn pick(&self)->Self::Out{1}} impl Pick for S{type Out=u16; fn pick(&self)->u16{1}}", null },
        // Nothing selects a named impl by itself.
        .{ "fn f(x:T){show(x)} impl N:Show for T{fn show(&self){}}", .unsatisfied_bound },
        .{ "fn f(x:T via N){show(x)} impl N:Show for T{fn show(&self){}}", null },
        // Blanket impls are solved again, other impls come from the type.
        .{ "fn f(x:S via W){show(x)} impl<X:Ord> Show for X{fn show(&self){}}", null },
        .{ "fn f(x:T via N){show(x)} trait Name{} impl N:Name for T{} impl<X:Name> Show for X{fn show(&self){}}", null },
        .{ "fn f(x:S via W){show(x)} impl Show for S{fn show(&self){}}", null },
        // An open argument is settled by the witness's only impl, not by T's.
        .{ "fn f(x:S via P){let v=make();to(&x,&v);low(&v)} fn make<X>()->X{loop{}} fn to<X:To<Y>,Y>(_:&X,_:&Y){} fn low<X:Low>(_:&X){} trait Low{} impl Low for u8{} impl Low for u32{} trait To<Y>{} impl P:To<u8> for S{} impl To<u16> for S{}", null },
        .{ "fn f(x:S){let v=make();to(&x,&v);low(&v)} fn make<X>()->X{loop{}} fn to<X:To<Y>,Y>(_:&X,_:&Y){} fn low<X:Low>(_:&X){} trait Low{} impl Low for u8{} impl Low for u32{} trait To<Y>{} impl P:To<u8> for S{} impl To<u16> for S{}", .unsatisfied_bound },
        // The index has learned the header's shape, of S, before `S via W` asks.
        .{ "fn f(x:S,y:S via W){show(x);show(y)} impl Show for S{fn show(&self){}}", null },
        .{ "fn f(x:S via W){copy(x)} impl Copy for S{} fn copy<X:Copy>(_:X){}", null },
        .{ "fn f(x:S via W){copy(x)} fn copy<X:Copy>(_:X){}", .unsatisfied_bound },
        // T's impl of a trait below or above the witness's could disagree.
        .{ "fn f(x:S via W){low(x)} trait Low:Ord{} impl Low for S{} fn low<X:Low>(_:X){}", .unsatisfied_bound },
        // This impl hands out a set in T's order.
        .{ "fn f(x:S via W){all(x)} trait All{fn all(&self)->Set<Self>;} impl All for S{fn all(&self)->Set<S>{loop{}}} fn all<X:All>(_:X){}", .unsatisfied_bound },
        .{ "fn f<X>(x:X via G){need(&x)} impl<X> G:Eq for X{fn same(&self,o:&X)->bool{true}} impl<X> G:Ord for X{fn cmp(&self,o:&X)->O{O::L}}", null },
        // The words stay ordinary names.
        .{ "fn f(via:u8)->u8{let with=via; let using=with; using}", null },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var buf: [4096]u8 = undefined;
        try std.testing.expectEqual(case[1], try check(try std.fmt.bufPrint(&buf, "{s}{s}", .{ case[0], core })));
    }
}

test "rust.ext_types named impls are refused by name" {
    const items = @import("../../types/solve/source_test.zig").items;
    for ([_]struct { []const u8, ?[]const u8 }{
        .{ "", null },
        .{ "impl C:Copy for S{}", "named impl `C` cannot override `Copy`" },
        .{ "unsafe trait U{} unsafe impl C:U for S{}", "named impl `C` cannot override `U`" },
        .{ "impl C:Ord for S{fn cmp(&self,o:&S)->O{O::L}}", "named impl `C` must also implement `Eq`" },
        .{ "impl W:Eq for S{fn same(&self,o:&S)->bool{true}}", "duplicate named impl" },
        .{ "impl W:Show for T{fn show(&self){}}", "impls of one witness are for different types" },
        .{ "impl C:Show for S{}", "E0046" },
        .{ "impl C:Show for S{fn show(&self,x:u8){}}", "E0050" },
        .{ "trait All{fn all(&self)->Set<Self>;} impl C:All for S{fn all(&self)->Set<S>{loop{}}}", "E0053" },
        .{ "trait All{fn all(&self)->Set<Self>;} impl C:All for S{fn all(&self)->Set<S via C>{loop{}}}", null },
        .{ "trait All{fn all<X:Into<Self>>(&self,x:X);} trait Into<X>{} impl C:All for S{fn all<X:Into<S>>(&self,x:X){}}", "named impl `C` cannot supply, because of where it uses `Self`: `all`" },
        .{ "impl Show for S via W{fn show(&self){}}", "impl for a witness type" },
        .{ "fn g(x:T via W){}", "the witness is for another type" },
        .{ "fn g(x:S via T){}", "a witness must be a named impl" },
        .{ "fn g(x:S via W<u8>){}", "a witness takes no arguments" },
        .{ "fn g(x:(S via W) via W){}", "a witness type takes one witness" },
        .{ "fn g(x:W){}", "E0573" },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var buf: [4096]u8 = undefined;
        const got = try items(try std.fmt.bufPrint(&buf, "{s}{s}", .{ case[0], core }));
        if (case[1]) |want| try std.testing.expectEqualStrings(want, got orelse "accepted") else if (got) |reason| {
            std.debug.print("{s}\n", .{reason});
            return error.Refused;
        }
    }
}

test "rust.ext_types witness conversions keep ownership, loans and drops" {
    const lib = " struct S(u8); struct D(u8); trait Tr{} impl W:Tr for S{} impl V:Tr for D{}" ++
        " #[lang=\"sized\"] trait Sz{} #[lang=\"copy\"] trait Cp{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} impl Dr for D{fn drop(&mut self){}}";
    // Source, the fault's code or 0, calls to `drop`.
    for ([_]struct { []const u8, u16, usize }{
        .{ "fn f(x:S)->S via W{x}", 0, 0 },
        .{ "fn f(x:&S)->&S via W{x}", 0, 0 },
        .{ "fn f(x:&[S via W])->&[S]{x}", 0, 0 },
        .{ "fn f(x:S)->S via W{let y:S via W=x; let z=x; y}", 382, 0 },
        .{ "fn f(x:&mut S)->u8{let y:&S via W=x; let z:&S=y; let v=z.0; x.0=3; v}", 0, 0 },
        .{ "fn f(x:&mut S)->u8{let y:&S via W=x; x.0=3; let z:&S=y; z.0}", 506, 0 },
        .{ "fn f()->&'static S via W{let x=S(1); &x}", 515, 0 },
        // T's `drop` runs on the same paths, whichever witness the value carries.
        .{ "fn f(x:D){}", 0, 2 },
        .{ "fn f(x:D via V){}", 0, 2 },
        .{ "fn f(x:D)->D{x}", 0, 2 },
        .{ "fn f(x:D)->D via V{x}", 0, 2 },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const r = try @import("../../flow/test.zig").single(a, try std.mem.concat(a, u8, &.{ case[0], lib }));
        const out = try r.out;
        try std.testing.expectEqual(case[1], if (out == .fault) @backingInt(out.fault.code) else 0);
        if (out == .fault) continue;
        var calls: usize = 0;
        for (out.body.blocks) |b| if (b.terminator == .call) {
            calls += 1;
        };
        try std.testing.expectEqual(case[2], calls);
    }
}

/// Traits, impls and a generic caller for programs that run.
pub const native =
    " #[lang=\"copy\"] trait Copy{} impl Copy for i32{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} struct S(i32); struct Two{a:S,b:S}" ++
    " trait Rank{type Out; fn rank(&self)->i32; fn twice(&self)->i32{let a=self.rank(); two(a,self.rank())}} fn two(a:i32,b:i32)->i32{b}" ++
    " impl Rank for S{type Out=S; fn rank(&self)->i32{1}} impl W:Rank for S{type Out=Two; fn rank(&self)->i32{self.0}}" ++
    " impl V:Rank for S{type Out=S; fn rank(&self)->i32{3}}" ++
    " fn call<X:Rank>(x:&X)->i32{x.rank()} fn deep<X:Rank>(x:&X)->i32{call(x)} fn own<X:Rank>(x:X)->i32{x.twice()}" ++
    " impl Rank for i32{type Out=S; fn rank(&self)->i32{4}} impl N:Rank for i32{type Out=S; fn rank(&self)->i32{*self}} struct Box<X>{x:X} fn held<X:Rank>(b:&Box<X>)->i32{b.x.rank()}" ++
    " trait Show{fn show(&self)->i32;} impl<X:Rank> Show for X{fn show(&self)->i32{self.rank()}} fn show<X:Show>(x:&X)->i32{x.show()}";

test "rust.ext_types a witness runs its own impl" {
    const run = @import("../../code/dispatch.zig").expectSource;
    for ([_]struct { []const u8, i32 }{
        .{ "fn f()->i32{let b=Box{x:8}; held(&b)}", 4 },
        .{ "fn f()->i32{let x=S(2); call(&x)}", 1 },
        .{ "fn f()->i32{let x=S(2); call::<S via W>(&x)}", 2 },
        .{ "fn f()->i32{let x=S(2); call::<S via V>(&x)}", 3 },
        .{ "fn f()->i32{let x=S(2); deep::<S via W>(&x)}", 2 },
        .{ "fn f()->i32{own::<S via W>(S(7))}", 7 },
        .{ "fn f()->i32{let x:S via W=S(2); let y:S=x; y.rank()}", 1 },
        .{ "fn f()->i32{let x:S via W=S(5); x.rank()}", 5 },
        .{ "fn f()->i32{let x=S(6); show::<S via W>(&x)}", 6 },
        .{ "fn f()->i32{let b:Box<i32 via N>=Box{x:8}; held(&b)}", 8 },
        .{ "fn f()->i32{at(call)} fn at(p:fn(&S via W)->i32)->i32{let x=S(9); p(&x)}", 9 },
    }) |case| {
        var buf: [4096]u8 = undefined;
        try run(try std.fmt.bufPrint(&buf, "{s}{s}", .{ case[0], native }), case[1]);
    }
}

test "rust.ext_types a trait object of a witness is refused by name" {
    const mono = @import("../../mono/mod.zig");
    for ([_]struct { []const u8, ?anyerror }{ .{ "&3i32", null }, .{ "wit(&3i32)", error.GapWitnessObject } }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const text = try std.mem.replaceOwned(u8, a, mono.virtual_fixture, "&3i32", case[0]);
        var out: mono.Product = .{};
        errdefer std.debug.print("{s} {?s}\n", .{ case[0], out.fault });
        const r = mono.single(a, try std.mem.concat(a, u8, &.{ text, " impl W:Get for i32{fn get(&self)->i32{1}} fn wit(x:&i32 via W)->&i32 via W{x}" }), null, &out);
        if (case[1]) |want| try std.testing.expectError(want, r) else try r;
    }
}
