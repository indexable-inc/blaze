const std = @import("std");
const t = std.testing;
const items = @import("../../items/mod.zig");
const ty = @import("../../types/ty.zig");
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const Allocator = std.mem.Allocator;

test "rust.items overlap relies only on impls that no other crate may add" {
    const Session = sessions.Session;
    const Input = struct {
        const Case = struct { source: []const u8, fault: ?[]const u8 = null };
        const conversion = "trait Sem { type T; } struct Ended<T>(T); struct Unmade<S: Sem>(S); ";
        const wrapped = conversion ++ "impl<S: Sem, E: dep::Into<Ended<S::T>>> dep::From<E> for Unmade<S> {}";
        const cases = [_]Case{
            // #4928: no value of S::T permits the reverse conversion unless an impl supplies it.
            .{ .source = wrapped },
            .{ .source = wrapped ++ " impl<S: Sem> dep::From<Unmade<S>> for Ended<S::T> {}", .fault = "E0119" },
            // A downstream crate can own the unwrapped S::T and implement the conversion.
            .{
                .source = conversion ++ "impl<S: Sem, E: dep::Into<S::T>> dep::From<E> for Unmade<S> {}",
                .fault = "E0119",
            },
            .{ .source = "trait B {} struct W; impl<T:dep::A> B for T {} impl B for W {}" },
            .{ .source = "trait B {} struct W<T>(T); impl<T:dep::A> B for T {} impl<U> B for W<U> {}" },
            .{ .source = "trait B {} impl<T:dep::A+dep::F> B for T {} impl B for u8 {}" },
            .{ .source = "trait B {} impl<T:dep::A> B for T {} impl B for u8 {}", .fault = "E0119" },
            .{ .source = "trait B {} impl<T:dep::F> B for T {} impl B for u8 {}" },
            // The crate below cannot tell, but it is not asked.
            .{ .source = "struct W; struct X; impl dep::E<X> for W {}" },
            // A downstream crate may write `P<Theirs> for W`.
            .{
                .source = "trait B<X> {} struct W; impl<X,T:dep::P<X>> B<X> for T {} impl<X> B<X> for W {}",
                .fault = "E0119",
            },
            .{
                .source = "trait B {} struct W; impl dep::I for W { type O=u8; } impl<T:dep::I<O=u16>> B for T {} impl B for W {}",
            },
            .{ .source = "trait B {} struct W; impl<T> B for T where <T as dep::I>::O:B, T:dep::I {} impl B for W {}" },
            .{ .source = "trait B {} impl<T:dep::I<O=u16>> B for T {} impl B for u8 {}", .fault = "E0119" },
            .{
                .source = "trait B {} struct W<T>(T); impl<T> dep::I for W<T> { type O=u8; } impl<T:dep::I<O=u16>> B for T {} impl<U> B for W<U> {}",
            },
            .{
                .source = "trait B {} struct W<T>(T); impl<T> dep::I for W<T> { type O=T; } impl<T:dep::I<O=u16>> B for T {} impl<U> B for W<U> {}",
                .fault = "E0119",
            },
            // One goal down it is the same rule.
            .{
                .source = "trait B {} trait C {} impl<T:dep::A> C for T {} impl<T:C> B for T {} impl B for u8 {}",
                .fault = "E0119",
            },
            .{
                .source = "trait B {} trait C {} struct W; impl<T:dep::A> C for T {} impl<T:C> B for T {} impl B for W {}",
            },
            .{ .source = "trait B {} trait C {} impl C for u16 {} impl<T:C> B for T {} impl B for u8 {}" },
            // An impl that is there keeps nothing apart either if another crate could have had it.
            .{ .source = "trait B {} impl<T:dep::I<O=u16>> B for T {} impl B for dep::V {}", .fault = "E0119" },
            .{
                .source = "trait B {} trait C {} impl<T:dep::I<O=u16>> C for T {} impl<T:C> B for T {} impl B for dep::V {}",
                .fault = "E0119",
            },
        };
        threadlocal var source: []const u8 = "";

        fn read(_: Allocator, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "a.rs")) {
                return "#[lang=\"sized\"] #[fundamental] pub trait S {} pub trait A {} #[fundamental] pub trait F {} pub trait P<X> {} pub trait I { type O; } pub struct V; impl I for V { type O=u8; } pub trait E<K> {} impl<Q:A,K> E<K> for Q {}" ++
                    " pub trait From<T> {} impl<T> From<T> for T {} pub trait Into<T> {} impl<T,U:From<T>> Into<U> for T {}";
            }
            return source;
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for (Input.cases) |case| {
        Input.source = case.source;
        var s = try Session.init(a, &.{});
        const dep = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .file = "a.rs",
            .name = "dep",
            .read = Input.read,
            .edition = .rust2021,
        });
        const root = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(1),
            .file = "b.rs",
            .name = "input",
            .read = Input.read,
            .edition = .rust2021,
            .deps = &.{.{ .name = "dep", .crate = dep }},
        });
        try t.expectEqual(0, root.faults().len);
        var db = try s.queries(1);
        var q = db.worker(a, 0);
        errdefer debug.print("{s}\n", .{case.source});
        try q.buildIndex();
        for (db.definitions) |d| {
            if (q.kind(d) == .impl) items.check.coherence(&q, d) catch |err| if (err != error.Reported) return err;
        }
        try t.expectEqual(@as(usize, if (case.fault == null) 0 else 1), q.faults.items.len);
        if (case.fault) |fault| try t.expectEqualStrings(fault, q.text(q.faults.items[0].reason));
    }
}

test "rust.items infer inline constant types from the enclosing body" {
    const Session = sessions.Session;
    const Input = struct {
        fn read(_: Allocator, _: []const u8) ![]const u8 {
            return "fn f()->u16 { const { 3 } } fn g()->bool { const { 3 } }";
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try Session.init(a, &.{});
    const root = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .file = "input.rs",
        .name = "input",
        .read = Input.read,
        .edition = .rust2021,
    });
    try t.expectEqual(0, root.faults().len);
    var db = try s.queries(1);
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
    try q.buildIndex();
    var count: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .anon_const) continue;
        if (count == 0) {
            try t.expectEqual(ty.Term.prim(.u16), try q.typeOf(d));
        } else try t.expectError(error.Reported, q.typeOf(d));
        count += 1;
    }
    try t.expectEqual(2, count);
}

const Edition = @import("../../ids.zig").Edition;
const sessions = @import("../../session.zig");
const modesLang = "#[lang=\"sized\"] trait Sized{} ";

const ModesInput = struct {
    threadlocal var source: []const u8 = "";

    fn read(_: Allocator, file: []const u8) ![]const u8 {
        if (mem.eql(u8, file, "dep.rs")) return "pub trait Compare { fn cmp(&self, other:&Self)->u8; }";
        return source;
    }

    fn database(a: Allocator, edition: Edition, text: []const u8) !sessions.Database {
        source = text;
        var s = try sessions.Session.init(a, &.{});
        const dep = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .file = "dep.rs",
            .name = "dep",
            .read = read,
            .edition = .rust2024,
        });
        const root = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(1),
            .file = "input.rs",
            .name = "input",
            .read = read,
            .edition = edition,
            .deps = &.{.{ .name = "dep", .crate = dep }},
        });
        try t.expectEqual(0, dep.faults().len);
        try t.expectEqual(0, root.faults().len);
        return s.queries(1);
    }
};

// Parse the expected Rust spelling as a function pointer. Compare the whole interned signature,
// including binder indices, default object lifetimes and mutability.
fn expectSignature(edition: Edition, source: []const u8, expected: []const u8) !void {
    errdefer debug.print("{t} {s} -> {s}\n", .{ edition, source, expected });
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const text = try mem.concat(
        a,
        u8,
        &.{ modesLang, "struct X; type Number=u32; trait Tr{} ", source, " type Expected=", expected, ";" },
    );
    var db = try ModesInput.database(a, edition, try @import("../../syntax/spelled.zig").spelled(a, edition, text));
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
    try q.buildIndex();
    const want = for (db.definitions) |d| {
        if (mem.eql(u8, q.text(q.name(d)), "Expected")) break q.types.get(try q.typeOf(d)).fn_ptr;
    } else return error.MissingExpectedType;
    for (db.definitions) |d| {
        if (!mem.eql(u8, q.text(q.name(d)), "f")) continue;
        const got = try q.signature(d);
        try t.expectEqual(want.regions, got.regions);
        try t.expectEqual(want.sig, got.sig);
        return;
    }
    return error.MissingFunction;
}

test "rust.items modes parameter and result signatures" {
    const p = "type P(text:&str) ";
    for ([_][2][]const u8{
        .{ "fn f(a:X,mut b:X,move c:X,move mut d:X){}", "fn(&X,&mut X,X,X)" },
        .{
            "fn f(a:u32,b:f32,c:bool,d:char,e:(),g:!,h:&X,i:*const X,j:extern \"C\" fn(X)){}",
            "fn(u32,f32,bool,char,(),!,&X,*const X,extern \"C\" fn(X))",
        },
        .{
            "fn f(a:u32,b:f32,c:bool,d:char,e:(),g:!,h:&X,i:*const X,j:unsafe fn(X)){}",
            "fn(u32,f32,bool,char,(),!,&X,*const X,unsafe fn(X))",
        },
        .{ "fn f(a:Number, mut b:u8, c:(X,X)){}", "fn(&u32,&mut u8,&(X,X))" },
        .{ "fn f(a:str,b:[u8],c:dyn Tr){}", "fn(&str,&[u8],&dyn Tr)" },
        .{ "extern \"C\" fn f(x:X){}", "extern \"C\" fn(X)" },
        .{
            "type Pin<T>(T) impl X{fn f(self:Pin<&mut Self>,x:X)->&X{loop{}}}",
            "for<'a,'b> fn(Pin<&'a mut X>,&'b X)->&'a X",
        },
        .{ "impl X{fn f(self,x:X)->&X{loop{}}}", "for<'a,'b> fn(&'a X,&'b X)->&'a X" },
        .{ "impl X{fn f(self:&X,x:X)->&X{loop{}}}", "for<'a,'b> fn(&'a X,&'b X)->&'a X" },
        .{ "type Y=X; impl X{fn f(self:&Y,x:X)->&X{loop{}}}", "for<'a,'b> fn(&'a X,&'b X)->&'a X" },
        .{
            "type Pin<T>(T) type Y=X; impl X{fn f(self:Pin<&mut Y>,x:X)->&X{loop{}}}",
            "for<'a,'b> fn(Pin<&'a mut X>,&'b X)->&'a X",
        },
        .{
            "type Pin<T>(T) type Y=X; impl X{fn f(self:Pin<&Y>,x:X)->&X from self{loop{}}}",
            "for<'a,'b> fn(Pin<&'a X>,&'b X)->&'a X",
        },
        .{
            "type Pin<T>(T) type Y<'a>=Pin<&'a X>; impl X{fn f(self:Y<'_>,x:X)->&X{loop{}}}",
            "for<'a,'b> fn(Pin<&'a X>,&'b X)->&'a X",
        },
        .{
            "type G<T>(t:T) impl G<&'static G<X>>{fn f(self:&G<&'static G<X>>,x:X)->&X{loop{}}}",
            "for<'a,'b> fn(&'a G<&'static G<X>>,&'b X)->&'a X",
        },
        .{
            "type Y=X; impl X{extern \"C\" fn f(self:&Y,x:&X)->&X{loop{}}}",
            "for<'a,'b> extern \"C\" fn(&'a X,&'b X)->&'a X",
        },
        .{
            "impl Q for (X,X){extern \"C\" fn f(self:&(X,X),x:&X)->&(X,X){self}} trait Q{extern \"C\" fn f(self:&Self,x:&X)->&Self;}",
            "for<'a,'b> extern \"C\" fn(&'a (X,X),&'b X)->&'a (X,X)",
        },
        .{ "impl X{fn f(self:&&X,x:X)->&X{loop{}}}", "for<'a,'b> fn(&'a &'b X,&'a X)->&'a X" },
        .{ "type Y=X; impl X{fn f(self:&&Y,x:X)->&X{loop{}}}", "for<'a,'b> fn(&'a &'b X,&'a X)->&'a X" },
        .{ "impl X{fn f(mut self,x:X)->&X from self{loop{}}}", "for<'a,'b> fn(&'a mut X,&'b X)->&'a X" },
        .{ "impl X{fn f(self,x:X)->&X from x{loop{}}}", "for<'a,'b> fn(&'a X,&'b X)->&'b X" },
        .{ "impl X{fn f(move self,x:X)->&X{loop{}}}", "fn(X,&X)->&X" },
        .{ "fn f(a:X, mut b:X, c:&X)->(&X,&X){loop{}}", "for<'a> fn(&'a X,&'a mut X,&'a X)->(&'a X,&'a X)" },
        .{ "fn f(a:X,b:X)->&'static X{loop{}}", "for<'a,'b> fn(&'a X,&'b X)->&'static X" },
        .{ "fn f(a:X,b:X)->&X from a{loop{}}", "for<'a,'b> fn(&'a X,&'b X)->&'a X" },
        .{ "fn f(a:X,b:X,c:X)->&X from a,c{loop{}}", "for<'a,'b> fn(&'a X,&'b X,&'a X)->&'a X" },
        .{ p ++ "fn f(a:str,b:str)->P{loop{}}", "for<'a> fn(&'a str,&'a str)->P<'a>" },
        .{ "type D<'a>(s:&'a str) fn f(a:D<'_>)->&str from a.s{loop{}}", "for<'a,'b> fn(&'a D<'b>)->&'b str" },
        .{ p ++ "fn f(a:P,b:&str)->&str{loop{}}", "for<'a,'b> fn(&'a P<'b>,&'a str)->&'a str" },
        .{ p ++ "fn f(move a:P<'_>,move b:P)->&str{loop{}}", "for<'a> fn(P<'a>,P<'a>)->&'a str" },
        .{ "fn f(move pair:(&str,u8),other:X)->&str from pair{loop{}}", "for<'a,'b> fn((&'a str,u8),&'b X)->&'a str" },
        .{ p ++ "fn f(a:P)->&str from a.text{loop{}}", "for<'a,'b> fn(&'a P<'b>)->&'b str" },
    }) |row| try expectSignature(.blaze2027, row[0], row[1]);
    for ([_]Edition{ .rust2024, .blaze }) |edition| {
        try expectSignature(edition, "fn f(a:X,mut b:X,c:Number){}", "fn(X,X,u32)");
        try expectSignature(edition, "impl X{fn f(mut self,x:X){}}", "fn(X,X)");
    }
}

test "rust.items modes trait method agrees with a Rust trait and an opaque input stays Sized" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try ModesInput.database(a, .blaze2027, modesLang ++
        \\type X()
        \\impl dep::Compare for X { fn cmp(self,other:Self)->u8{0} }
        \\trait Local { fn cmp(self,other:Self)->u8; }
        \\trait Tr{}
        \\fn opaque(x:impl Tr){}
    );
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
    try q.buildIndex();
    var methods: usize = 0;
    var sized_input = false;
    for (db.definitions) |d| {
        if (q.kind(d) == .impl) try items.check.wellFormed(&q, d);
        if (q.kind(d) == .assoc_fn) {
            const sig = try q.signature(d);
            try t.expectEqual(2, sig.regions);
            const args = q.types.items(q.types.get(sig.sig).sig.tys);
            const lhs = q.types.get(args[0].term()).ref;
            const rhs = q.types.get(args[1].term()).ref;
            try t.expectEqual(lhs.ty, rhs.ty);
            try t.expectEqual(.not, lhs.mutability);
            try t.expectEqual(.not, rhs.mutability);
            methods += 1;
        }
        if (q.kind(d) != .fn_) continue;
        const sig = try q.signature(d);
        const input = q.types.items(q.types.get(sig.sig).sig.tys)[0].term();
        const underlying = q.types.get(input).ref.ty;
        try t.expectEqual(.param, q.types.tag(underlying));
        for (try q.predicates(d)) |pred| {
            const k = q.types.get(pred);
            if (k == .is_trait and mem.eql(u8, q.text(q.name(k.is_trait.trait)), "Sized")) {
                try t.expectEqual(underlying, q.types.items(k.is_trait.args)[0].term());
                sized_input = true;
            }
        }
    }
    try t.expectEqual(3, methods);
    try t.expect(sized_input);
}

test "rust.items modes hidden region precedes type parameters and survives constructors and impls" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try ModesInput.database(a, .blaze2027, modesLang ++
        \\type Parser(text:&str, tail:&str)
        \\type Wrapper(Parser<'_>)
        \\type P<T>(x:&T)
        \\type E { One(&str) | Two(&str) }
        \\union U { text:&str }
        \\impl Parser { fn word(mut self)->&str from self.text {loop{}} }
        \\trait Tr {}
        \\impl Tr for Parser {}
    );
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
    try q.buildIndex();
    var cache: @import("../../types/mod.zig").solve.Cache = .{};
    var types: usize = 0;
    var impls: usize = 0;
    var constructors: usize = 0;
    var word = false;
    for (db.definitions) |d| {
        const kind = q.kind(d);
        if (kind == .struct_ or kind == .enum_ or kind == .union_) {
            types += 1;
            const own = (try q.generics(d)).own;
            try t.expect(own[0].synthetic and own[0].sort == .region);
            const ways = try @import("../../types/variance.zig").of(a, q.types, &q, &cache, d);
            try t.expectEqual(.co, ways.at(0));
            if (mem.eql(u8, q.text(q.name(d)), "P")) {
                try t.expectEqual(2, own.len);
                try t.expectEqual(.co, ways.at(1));
                const inferred = try q.inferredOutlives(d);
                try t.expectEqual(1, inferred.len);
                const bound = q.types.get(inferred[0]).outlives_ty;
                try t.expectEqual(0, q.types.get(bound.region).re_param.index);
                try t.expectEqual(1, q.types.get(bound.ty).param.index);
            }
        }
        if (kind == .constructor) {
            const sig = try q.signature(d);
            const args = q.types.items(q.types.get(sig.sig).sig.tys);
            const arg = q.types.get(args[0].term());
            const region = if (arg == .ref) arg.ref.region else q.types.items(arg.adt.args)[0].term();
            try t.expectEqual(region, q.types.items(q.types.get(args[1].term()).adt.args)[0].term());
            try t.expectEqual(0, q.types.get(region).re_param.index);
            constructors += 1;
        }
        if (kind == .impl) {
            const self = (try q.impl(d)).self;
            try t.expectEqual(0, q.types.get(q.types.items(q.types.get(self).adt.args)[0].term()).re_param.index);
            impls += 1;
        }
        if (kind == .assoc_fn and mem.eql(u8, q.text(q.name(d)), "word")) {
            const sig = try q.signature(d);
            const args = q.types.items(q.types.get(sig.sig).sig.tys);
            const receiver = q.types.get(args[0].term()).ref;
            const result = q.types.get(args[1].term()).ref;
            try t.expect(result.region != receiver.region);
            try t.expectEqual(q.types.items(q.types.get(receiver.ty).adt.args)[0].term(), result.region);
            word = true;
        }
    }
    try t.expectEqual(5, types);
    try t.expectEqual(3, constructors);
    try t.expectEqual(2, impls);
    try t.expect(word);
}
