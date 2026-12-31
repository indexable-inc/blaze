const std = @import("std");
const items = @import("../solve.zig").items;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

const lang =
    \\#![feature(no_core)] #![no_core]
    \\#[lang="pointee_sized"] trait PointeeSized{} #[lang="meta_sized"] trait MetaSized:PointeeSized{}
    \\#[lang="sized"] trait Sized:MetaSized{} #[lang="sync"] auto trait Sync{} impl<T:?Sized> !Sync for *const T{}
    \\trait A{} impl A for u8{} trait B{type X;} impl B for u8{type X=u16;}
;

const receivers = @import("written.zig").receivers;

fn table(cases: []const struct { []const u8, ?[]const u8 }) !void {
    for (cases) |case| {
        const got = items(try mem.concat(heap.page_allocator, u8, &.{ lang, case[0] })) catch |err| {
            const why = if (err == error.NameFault)
                "the row and the prelude `lang` may both define this name: use a longer one"
            else
                "";
            debug.print("{s}\n{s}\n", .{ case[0], why });
            return err;
        };
        errdefer debug.print("{s}: {s}\n", .{ case[0], got orelse "accepted" });
        try testing.expectEqual(case[1] == null, got == null);
        if (case[1]) |code| try testing.expectEqualStrings(code, got.?);
    }
}

test "rust.items a variadic definition requires a C calling convention" {
    try table(&.{.{ "unsafe extern \"Rust\" fn f(x:i32, mut rest:...) {}", "E0045" }});
}

test "rust.items a trait whose bound on an associated type needs the trait itself has no end" {
    // The query of the trait itself says E0391 for it, as rustc does.
    try table(&.{.{ "trait Up{type T;} trait Down:Up<T:Down>{}", "E0275" }});
}

// Every row was run through rustc.
test "rust.items an alias that has no last value is refused" {
    const more = " trait O{type X;} struct W<T>(T); trait T<X>{} trait P<'a>{type A;} trait Q{type O;} ";
    inline for (.{
        .{ "fn f<Y>() where Y:O<X=<Y as M>::Y>+M<Y=<Y as O>::X>{} trait M{type Y;}", "E0275" },
        .{ "fn f<Y>() where Y:O<X=<Y as O>::X>{}", "E0275" },
        .{ "fn f<Y>() where Y:O<X=W<<Y as O>::X>>{}", "E0275" },
        .{ "struct S<Y>(Y) where Y:O<X=W<<Y as O>::X>>;", "E0275" },
        .{ "impl<Y> A for W<Y> where Y:O<X=W<<Y as O>::X>>{}", "E0275" },
        .{ "trait R<Y> where Y:O<X=W<<Y as O>::X>>{}", "E0275" },
        // The type is the same one again, one function deeper.
        .{ "fn f<X>() where X:for<'a> P<'a,A=for<'b> fn(<X as P<'b>>::A)>,():T<<X as P<'static>>::A>{}", "E0275" },
        .{ "fn f<X>() where X:for<'a> P<'a,A=for<'b> fn(<X as P<'b>>::A)>{}", null },
        .{ "fn f<Y>() where Y:O<X=W<<Y as B>::X>>+B<X=u8>,():T<<Y as O>::X>{}", null },
        .{ "fn f<Y:O>() where ():T<<Y as O>::X>{}", null },
        .{ "impl<Y:N> N for W<Y>{type N=<W<Y::N> as N>::N;} trait N{type N:N;}", "E0275" },
        .{ "impl<Y:N> N for W<Y>{type N=W<Y::N>;} trait N{type N:N;}", null },
    }) |row| try table(&.{.{ row[0] ++ more, row[1] }});
}

// Every row was run through rustc.
test "rust.items a lifetime of a binder that its result names is one that its inputs decide" {
    const more =
        " #[lang=\"future_trait\"] trait Fut{#[lang=\"future_output\"] type Output;} #[rustc_builtin_macro(define_opaque)] macro define_opaque($t:tt){} trait N<Y>{type O;} struct V<T>(T); impl<T,Y> N<Y> for V<T>{type O=u8;}" ++
        " type Ty<'a>=impl Sized; #[define_opaque(Ty)] fn de<'a>(s:&'a u8)->Ty<'a>{s} ";
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "type C=for<'a> fn()->&'a u8;", "E0581" },
        // What a function's own opaque result captures is not named.
        .{ "async fn f<'b>(){}", null },
        .{ "async fn f<'b>(x:&u8){}", null },
        .{ "fn f<'b>()->impl Sized{}", null },
        .{ "fn f<'b>()->impl Sized+'b{}", null },
        .{ "fn f<'b>()->V<impl Sized>{V(1u8)}", null },
        .{ "fn f<'b>(x:<V<&'b u8> as N<u8>>::O)->impl Sized{}", null },
        .{ "struct S;impl S{async fn f<'b>(&self){}}", null },
        .{ "trait Q{fn f<'b>(&self)->impl Sized;}", null },
        .{ "trait Q{async fn f<'b>(&self);}", null },
        .{ "type C=for<'a> fn(&'a u8)->&'a u8;", null },
        .{ "type C=for<'a> fn(<V<&'a u8> as N<u8>>::O)->&'a u8;", "E0581" },
        .{ "type C=fn(<V<&u8> as N<u8>>::O)->&u8;", "E0581" },
        .{ "type C=for<'a> fn()->for<'b> fn(&'a u8,&'b u8);", "E0581" },
        .{ "type C=for<'a> fn()->for<'b> fn(&'b u8)->&'b u8;", null },
        .{ "type C=for<'a> fn(for<'b> fn(&'a u8,&'b u8))->&'a u8;", null },
        .{ "type C=for<'a> fn(fn(&'a u8))->fn()->&'a u8;", null },
        .{ "type C=for<'a> fn()-><V<&'a u8> as N<u8>>::O;", "E0581" },
        .{ "type C=for<'a> fn(E<'a>)->&'a u8; type E<'a>=u8;", "E0581" },
        .{ "type C=for<'a> fn(E<'a>)->&'a u8; type E<'a>=&'a u8;", null },
        .{ "type C=for<'a> fn()->Ty<'a>;", "E0581" },
        .{ "type C=for<'a> fn(Ty<'a>)->&'a u8;", "E0581" },
        .{ "fn f(x:&dyn for<'a> N<u8,O=&'a u8>){}", "E0582" },
        .{ "fn f(x:&dyn N<u8,O=u8,O=u8>){}", "E0719" },
        .{ "fn f<T:N<u8,O=u8,O=u8>>(x:impl N<u8,O=u8,O=u8>){}", null },
        .{ "fn f(x:&dyn for<'a> N<&'a u8,O=&'a u8>){}", null },
        .{ "fn f(x:&dyn for<'a> Up<&'a u8>){} trait Up<Y>:N<u8,O=Y>{}", "E0582" },
        .{ "fn f(x:&dyn for<'a> Up<&'a u8>){} trait Mid<Y>:N<u8,O=Y>{} trait Up<Y>:Mid<Y>{}", "E0582" },
        .{ "fn f(x:&dyn for<'a> Up<&'a u8>){} trait Up<Y>:N<Y,O=Y>{}", null },
        .{ "fn f<'a>(x:&dyn Up<&'a u8>){} trait Up<Y>:N<u8,O=Y>{}", null },
        .{ "fn f(x:&dyn for<'a> Up<&'a u8>){} trait Up<Y>:for<'b> N<&'b Y,O=&'b u8>{}", null },
        .{ "fn f<T:for<'a> N<u8,O=&'a u8>>(){}", "E0582" },
        .{ "fn f<T>() where for<'a> &'a T:N<u8,O=&'a u8>{}", null },
        .{ "fn f<T>() where for<'a> T:N<u8,O=&'a u8>{}", "E0582" },
        .{ "fn f<T:for<'a> N<Ty<'a>,O=&'a u8>>(){}", "E0582" },
        .{ "fn f<T:for<'a> N<&'a u8,O:N<u8,O=&'a u8>>>(){}", "E0582" },
        .{ "fn f<T:for<'a> G<X<'a>=&'a u8>>(){} trait G{type X<'a>;}", null },
        .{ "fn f<T:H<O=u8>>(){} trait H:for<'a> N<&'a u8>{}", null },
        .{ "fn f(x:<V<&u8> as N<u8>>::O)->&u8{loop{}}", null },
        .{ "fn f<'a>(x:<V<&'a u8> as N<u8>>::O)->&'a u8{loop{}}", null },
        .{ "fn f(x:Ty<'_>)->&u8{loop{}}", "E0581" },
        .{ "fn f<'a>(x:Ty<'a>)->&'a u8{loop{}}", "E0581" },
        .{ "fn f<'a>(x:Ty<'a>,y:&'a u8)->&'a u8{loop{}}", null },
        .{ "fn f<'a>(x:u8)->Ty<'a>{loop{}}", null },
        .{ "fn f(x:Ty<'_>)->Ty<'_>{x}", "E0581" },
        .{ "fn f(x:Ty<'_>)->u8{1}", null },
        .{ "fn f(x:E<'_>)->&u8{loop{}} type E<'a>=(u8,Ty<'a>);", "E0581" },
        .{ "fn f(x:E<'_>)->&u8{loop{}} type E<'a>=(&'a u8,Ty<'a>);", null },
        .{ "fn f<T>(x:Ub<T>){} type Ub<T:A>=impl Sized; #[define_opaque(Ub)] fn e<T:A>()->Ub<T>{1u8}", "E0277" },
        .{ "fn f<T:A>(x:Ub<T>){} type Ub<T:A>=impl Sized; #[define_opaque(Ub)] fn e<T:A>()->Ub<T>{1u8}", null },
    };
    for (cases) |case| {
        const use = if (mem.startsWith(u8, case[0], "type C=")) " fn u(x:C){}" else "";
        try table(&.{.{ try mem.concat(heap.page_allocator, u8, &.{ more, case[0], use }), case[1] }});
    }
}

// Every row was run through rustc.
test "rust.items a type names each lifetime of an associated type" {
    const more =
        " trait G{type A<'a>:H;type B<'a,Y>;type C<'a,'b>;} trait H{} struct R<'a>{x:&'a u8} impl H for R<'_>{} impl H for u8{} impl G for u8{type A<'a>=R<'a>;type B<'a,Y>=u8;type C<'a,'b>=u8;} ";
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "fn f<T:G>(x:T::A){loop{}}", "E0107" },
        .{ "fn f<T:G>(x:T::A<'_>){loop{}}", null },
        .{ "fn f<T:G>(x:&T::A)->u8{loop{}}", "E0107" },
        .{ "fn f<T:G>(x:<T as G>::A){loop{}}", "E0107" },
        .{ "fn f<T:G>(x:T::B<u8>){loop{}}", "E0107" },
        .{ "fn f<T:G>(x:T::C<'static>){loop{}}", "E0107" },
        .{ "fn f<T:G<A=u8>>(){}", "E0107" },
        .{ "fn f<T:G<A<'static>=u8>>(){}", null },
        .{ "fn f<T:G<A:H>>(){}", "E0107" },
        .{ "struct S<T:G>(T::A);", "E0107" },
        .{ "struct S<'a,T:G>(T::A<'a>,&'a u8);", null },
        .{ "fn f<T:G>() where T::A:Sized{}", "E0107" },
        .{ "trait K:G{fn k(&self)->Self::A;}", "E0107" },
    };
    for (cases) |case| try table(&.{.{ try mem.concat(heap.page_allocator, u8, &.{ more, case[0] }), case[1] }});
}

// Every row was run through rustc. windows-implement writes `T<>`.
test "rust.items an empty argument list is none" {
    try table(&.{
        .{ "trait Has{type O;} fn f<T:Has<>>(x:T<>,y:u8<>,z:T<>::O<>,w:<T<> as Has<>>::O<>)->u8<>{loop{}}", null },
        .{ "struct Uu;impl Uu<>{fn f(x:Self<>)->Self<>{x}}", null },
        .{ "struct Vv<T>(T);fn f(x:Vv<>){}", "E0107" },
        .{ "fn f<T>(x:T<u8>){}", "E0109" },
        .{ "fn f(x:u8<'static>){}", "E0109" },
        .{ "struct Uu;impl Uu{fn f(x:Self<u8>){}}", "E0109" },
    });
}

test "rust.items a method of an impl serves wherever the trait's is called" {
    const more =
        "struct Co<'a,T>(&'a T); struct In<'a>(&'a mut &'a u8,fn(&'a u8)->&'a u8); struct W<'a>(&'a u8); trait P{type V;} trait Mk<'a>{type V;} #[lang=\"send\"] unsafe auto trait Send{} enum Option<T>{None,Some(T)} ";
    // Every verdict is rustc's, and every code but the one for `+'static`, which it calls E0477.
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "trait T{fn m(&self)->&W<'_>;} impl T for u8{fn m(&self)->&W<'static>{loop{}}}", null },
        .{ "trait T{fn m(&self)->&W<'static>;} impl T for u8{fn m(&self)->&W<'_>{loop{}}}", "E0803" },
        .{
            "trait T{fn m<'a>(&self,x:&'a u8)->&'a u8;} impl T for u8{fn m<'a>(&'a self,x:&'a u8)->&'a u8{x}}",
            "E0803",
        },
        .{
            "trait T{fn m<'a>(&self,x:&'a u8)->&'a u8;} impl T for u8{fn m<'a,'b>(&'b self,x:&'a u8)->&'b u8{loop{}}}",
            "E0803",
        },
        .{
            "trait T{fn m<'a,'b>(x:&'a u8,y:&'b u8)->&'a u8;} impl T for u8{fn m<'a>(x:&'a u8,y:&'a u8)->&'a u8{x}}",
            "E0803",
        },
        .{
            "trait T{fn m<'a,'b>(x:&'a u8,y:&'b u8)->In<'a>;} impl T for u8{fn m<'a>(x:&'a u8,y:&'a u8)->In<'a>{loop{}}}",
            "E0803",
        },
        .{ "trait T{fn m<'a,'b>(x:In<'a>,y:In<'b>);} impl T for u8{fn m<'a>(x:In<'a>,y:In<'a>){}}", "E0803" },
        .{ "trait T{fn m<'a,'b>(x:Co<'a,u8>,y:Co<'b,u8>);} impl T for u8{fn m<'a>(x:Co<'a,u8>,y:Co<'a,u8>){}}", null },
        .{ "trait T{fn m<'a>(x:&'a u8);} impl T for u8{fn m(x:&'static u8){}}", "E0478" },
        .{ "trait T{fn m(x:&'static u8);} impl T for u8{fn m<'a>(x:&'a u8){}}", null },
        .{
            "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for W<'a> where 'i:'a{fn m(x:&'a u8)->W<'a>{W(x)}}",
            null,
        },
        .{ "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for W<'a>{fn m(x:&'a u8)->W<'a>{W(x)}}", "E0478" },
        .{
            "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for &'a &'i u8{fn m(x:&'a u8)->&'a &'i u8{loop{}}}",
            null,
        },
        .{ "trait T{fn m<'a,'b>(z:&'a &'b u8,x:&'b u8);} impl T for u8{fn m<'a>(z:&'a &'a u8,x:&'a u8){}}", null },
        // A reference to an object or a fn pointer proves its lifetime of all that their own binders do not hide.
        .{
            "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for &'a (dyn Qt+'i){fn m(x:&'a u8)->Self{loop{}}} trait Qt{} trait Q1<X:?Sized>{}",
            null,
        },
        .{
            "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for &'a dyn Q1<&'i u8>{fn m(x:&'a u8)->Self{loop{}}} trait Qt{} trait Q1<X:?Sized>{}",
            null,
        },
        .{
            "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for &'a dyn Q1<dyn Qt+'i>{fn m(x:&'a u8)->Self{loop{}}} trait Qt{} trait Q1<X:?Sized>{}",
            null,
        },
        .{
            "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for &'a fn(&'i u8){fn m(x:&'a u8)->Self{loop{}}} trait Qt{} trait Q1<X:?Sized>{}",
            null,
        },
        .{
            "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for &'a dyn for<'x> Q1<&'x &'i u8>{fn m(x:&'a u8)->Self{loop{}}} trait Qt{} trait Q1<X:?Sized>{}",
            null,
        },
        .{
            "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for &'i (dyn Qt+'a){fn m(x:&'a u8)->Self{loop{}}} trait Qt{} trait Q1<X:?Sized>{}",
            "E0478",
        },
        .{
            "trait T<'i>{fn m(x:&'i u8)->Self;} impl<'a,'i> T<'i> for &'a for<'x> fn(<W<'i> as Mk<'x>>::V){fn m(x:&'a u8)->Self{loop{}}} impl<'a,'b> Mk<'a> for W<'b>{type V=u8;} trait Qt{} trait Q1<X:?Sized>{}",
            "E0478",
        },
        .{
            "trait E<R:?Sized=Self>{fn e(&self,o:&R);} impl<'a> E for dyn Qt+'a{fn e(&self,o:&dyn Qt){}} trait Qt{}",
            null,
        },
        .{
            "trait E<R:?Sized=Self>{fn e(&self,o:&R);} impl<'a> E for dyn Qt+'a{fn e(&self,o:&(dyn Qt+'static)){}} trait Qt{}",
            "E0478",
        },
        // An object lasts as long as its trait asks: `dyn S+'a` proves `'a: 'static`.
        .{
            "trait E<R:?Sized=Self>{fn e(&self,o:&R);} impl<'a> E for dyn S+'a{fn e(&self,o:&dyn S){}} trait S:'static{}",
            null,
        },
        .{
            "trait E<R:?Sized=Self>{fn e(&self,o:&R);} impl<'a> E for dyn D+'a{fn e(&self,o:&dyn D){}} trait S:'static{} trait D:S{}",
            null,
        },
        .{ "trait T<X>{fn m(x:X);} impl<'a,'b> T<&'a &'b u8> for W<'b>{fn m(x:&'a &'a u8){}}", null },
        .{ "trait T{fn m(f:fn(&'static u8));} impl T for u8{fn m(f:for<'a> fn(&'a u8)){}}", "E0478" },
        .{ "trait T{fn m(f:for<'a> fn(&'a u8));} impl T for u8{fn m(f:fn(&'static u8)){}}", null },
        .{ "trait T{fn m(f:for<'a> fn(&'a u8)->&'a u8);} impl T for u8{fn m<'b>(f:fn(&'b u8)->&'b u8){}}", null },
        .{ "trait T{fn m<'b>(f:fn(&'b u8)->&'b u8);} impl T for u8{fn m(f:for<'a> fn(&'a u8)->&'a u8){}}", "E0478" },
        .{ "trait T{fn m<V:P>(v:V)->V::V;} impl T for u8{fn m<V:P>(v:V)-><V as P>::V{loop{}}}", null },
        .{
            "trait T<'d>{type E;fn m<V:Mk<'d>>(self,v:V)->(V::V,Self::E);} impl<'d,'a,E> T<'d> for Co<'a,E>{type E=E;fn m<V>(self,v:V)->(V::V,E) where V:Mk<'d>{loop{}}}",
            null,
        },
        .{
            "trait T<'d>{type E;fn m<V:Mk<'d>>(self,v:V)->(V::V,Self::E);} impl<'d,'a,E> T<'d> for Co<'a,E>{type E=E;fn m<V>(self,v:V)->(V::V,u8) where V:Mk<'d>{loop{}}}",
            "E0053",
        },
        .{
            "trait T{fn m(&self)->impl P;} impl T for u8{fn m(&self)->impl P{Q}} struct Q; impl P for Q{type V=u8;}",
            null,
        },
        .{ "trait T{fn m(&self)->impl P;} impl T for u8{fn m(&self)->Q{Q}} struct Q; impl P for Q{type V=u8;}", null },
        .{
            "trait T{fn m(&self,x:u8)->Option<impl P>;} impl T for u8{fn m(&self,x:u16)->Option<Q>{loop{}}} struct Q; impl P for Q{type V=u8;}",
            "E0053",
        },
        .{
            "trait T{fn m(&self)->Option<impl P>;} impl T for u8{fn m(&self)->Q{Q}} struct Q; impl P for Q{type V=u8;}",
            "E0053",
        },
        .{ "trait T{fn m(x:&mut dyn P<V=u8>);} impl T for u8{fn m<'a>(x:&'a mut (dyn P<V=u8>+'a)){}}", null },
        .{
            "type R<'a>=Co<'a,W<'a>>; trait T{fn m<'a>(&'a self)->R<'a>;} impl<'a> T for R<'a>{fn m(&self)->R<'a>{loop{}}}",
            null,
        },
        .{
            "trait T{type L:'static;type B<'a>;fn m<'a>(y:&'a W<'a>)->&'a Self::B<'a>;} impl T for u8{type L=W<'static>;type B<'a>=W<'a>;fn m<'a>(y:&'a W<'a>)->&'a Self::B<'a>{y}}",
            null,
        },
        .{
            "trait T{type B<'a>;fn m<'a>(y:&'a Self::B<'a>)->&'a Self::B<'a>;} impl T for u8{type B<'a>=W<'a>;fn m<'a>(y:&'a W<'a>)->&'a Self::B<'a>{y}}",
            null,
        },
        .{
            "trait T{type B<'a>;fn m<'a>(y:&'a u8)->Self::B<'a>;} impl T for u8{type B<'a>=W<'a>;fn m<'a>(y:&'a u8)->W<'static>{loop{}}}",
            null,
        },
        .{
            "trait T{type B<'a>;fn m<'a>(y:&'a u8)->Self::B<'static>;} impl T for u8{type B<'a>=W<'a>;fn m<'a>(y:&'a u8)->W<'a>{loop{}}}",
            "E0803",
        },
        .{ "trait T{fn m(&self)->impl P;} impl T for u8{fn m(&self)->W<'_>{loop{}}}", "E0277" },
        .{
            "trait T{fn m(&self)->impl P<V=u8>;} impl T for u8{fn m(&self)->Q{Q}} struct Q; impl P for Q{type V=u8;} struct Y<'a>(&'a u8); impl<'a> P for Y<'a>{type V=&'a u8;}",
            null,
        },
        .{
            "trait T{fn m(&self)->impl P<V=u16>;} impl T for u8{fn m(&self)->Q{Q}} struct Q; impl P for Q{type V=u8;} struct Y<'a>(&'a u8); impl<'a> P for Y<'a>{type V=&'a u8;}",
            "E0271",
        },
        .{
            "trait T{fn m<'a>(&self,x:&'a u8)->impl P<V=&'a u8>;} impl T for u8{fn m<'a>(&self,x:&'a u8)->Y<'a>{Y(x)}} struct Q; impl P for Q{type V=u8;} struct Y<'a>(&'a u8); impl<'a> P for Y<'a>{type V=&'a u8;}",
            null,
        },
        .{
            "trait T{fn m<'a>(&self,x:&'a u8)->impl P<V=&'a u8>;} impl T for u8{fn m<'a>(&self,x:&'a u8)->Y<'static>{loop{}}} struct Q; impl P for Q{type V=u8;} struct Y<'a>(&'a u8); impl<'a> P for Y<'a>{type V=&'a u8;}",
            "E0478",
        },
        .{
            "trait T{fn m<'a>(&self,x:&'a u8)->impl P<V=&'a u8>;} impl T for u8{fn m<'a>(&self,x:&'a u8)->impl P<V=&'a u8>{Y(x)}} struct Q; impl P for Q{type V=u8;} struct Y<'a>(&'a u8); impl<'a> P for Y<'a>{type V=&'a u8;}",
            null,
        },
        .{
            "trait T{fn m<'a>(&self,x:&'a u8)->impl P+'a;} impl T for u8{fn m<'a>(&self,x:&'a u8)->Y<'a>{Y(x)}} struct Q; impl P for Q{type V=u8;} struct Y<'a>(&'a u8); impl<'a> P for Y<'a>{type V=&'a u8;}",
            null,
        },
        .{
            "trait T{fn m<'a>(&self,x:&'a u8)->impl P+'static;} impl T for u8{fn m<'a>(&self,x:&'a u8)->Y<'a>{Y(x)}} struct Q; impl P for Q{type V=u8;} struct Y<'a>(&'a u8); impl<'a> P for Y<'a>{type V=&'a u8;}",
            "E0803",
        },
        // The body is refused for the value that cannot be both.
        .{
            "trait T{fn m()->impl P<V=u8,V=u16>;} impl T for u8{fn m()->impl P<V=u8,V=u16>{Q}} struct Q; impl P for Q{type V=u8;}",
            null,
        },
        .{ "trait T{fn m<X:P>(x:X)->impl P+'static;} impl T for u8{fn m<X:P>(x:X)->X{x}}", "E0310" },
        .{ "trait T{fn m<X:P>(x:X)->impl P;} impl T for u8{fn m<X:P>(x:X)->X{x}}", null },
        .{
            "trait T{fn m()->impl P<V=impl P>;} impl T for u8{fn m()->Z{Z}} struct Z; impl P for Z{type V=Q;} struct Q; impl P for Q{type V=u8;} struct Y<'a>(&'a u8); impl<'a> P for Y<'a>{type V=&'a u8;}",
            null,
        },
        .{
            "trait T{fn m()->impl P<V=impl P>;} impl T for u8{fn m()->Q{Q}} struct Q; impl P for Q{type V=u8;} struct Y<'a>(&'a u8); impl<'a> P for Y<'a>{type V=&'a u8;}",
            "E0277",
        },
        .{
            "trait T{fn m<'a,X:P+'static,S:P>(&'a self,s:&'a S)->impl P+'a;} impl T for u8{fn m<'a,X:P+'static,S:P>(&'a self,s:&'a S)->impl P+'a{s}} impl<'a,S:P> P for &'a S{type V=u8;}",
            null,
        },
        .{
            "trait T{fn m<'a,X:P+'static,S:P>(&'a self,s:&'a S)->impl P+'a;} impl T for u8{fn m<'a,X:P+'static,S:P>(&'a self,s:&'a S)->&'a S{s}} impl<'a,S:P> P for &'a S{type V=u8;}",
            null,
        },
        .{ "trait T{fn m<'a,S:P>(&'a self,s:S)->impl P+'a;} impl T for u8{fn m<'a,S:P>(&'a self,s:S)->S{s}}", "E0309" },
        .{ "trait T{fn m(x:&[u8]);} impl T for u8{fn m(x:&[u16]){}}", "E0053" },
        .{
            "trait D{type G:?Sized;fn m(&mut self)->&mut Self::G;} struct M<'a,X:?Sized>(&'a mut X); impl<'a,X:?Sized+'a> D for M<'a,X>{type G=X;fn m(&mut self)->&mut X{loop{}}}",
            null,
        },
        .{
            "trait D{type O;fn m(self)->Self::O;} struct S<X>(X); struct M<'o,X>(&'o mut S<X>); impl<'o,X:'o> D for M<'o,X>{type O=&'o mut S<X>;fn m(self)->&'o mut S<X>{loop{}}}",
            null,
        },
        .{ "struct C; impl C{const M:usize=1;} struct S<X>{a:&'static [u8;C::M],p:X}", null },
        .{ "struct S<X>{a:&'static [X;1]}", "E0310" },
        .{
            "trait L{type G:'static;} trait Au{type U:Bu;} trait Bu:D{} trait D where Self:'static{} struct Wu<X>(X); impl<X:Au> L for Wu<X>{type G=X::U;}",
            null,
        },
        .{
            "trait L{type G:'static;} trait Au{type U:Bu;} trait Bu:D{} trait D{} struct Wu<X>(X); impl<X:Au> L for Wu<X>{type G=X::U;}",
            "E0310",
        },
        .{
            "trait L<'a>{type G:'a;} trait Au{type U:Bu<'static>;} trait Bu<'b>:'b{} struct Wu<X>(X); impl<'a,X:Au> L<'a> for Wu<X>{type G=X::U;}",
            null,
        },
        // What the fields of a type need counts for whoever names it, also through types that hold each other.
        .{ "struct S<X>{a:C<'static,X>} struct C<'a,X>{a:E<'a,X>} struct E<'a,X>{a:&'a X}", "E0310" },
        .{ "struct S<X>{a:C<'static,X>} struct C<'a,X>{a:&'a E<'a,X>} struct E<'a,X>{a:&'a C<'a,X>,b:&'a X}", "E0310" },
        .{ "struct S<'b,X>{a:C<'b,X>} struct C<'a,X>{a:&'a E<'a,X>} struct E<'a,X>{a:&'a C<'a,X>,b:&'a X}", null },
        .{ "struct S<X>{a:C<'static,X>} struct C<'a,X>{a:&'a u8,b:X}", null },
        .{ "trait Y<'a>:'static{} trait N<X:'static>{} impl<X:for<'a> Y<'a>> N<X> for u8{}", null },
        .{ "trait Y<'a>{} trait N<X:'static>{} impl<X:for<'a> Y<'a>> N<X> for u8{}", "E0310" },
        .{ "trait Y<'a>:'a{} trait N<X:'static>{} impl<X:for<'a> Y<'a>> N<X> for u8{}", null },
        .{ "trait N<X:'static>{} impl<X> N<X> for u8 where for<'a> X:'a{}", null },
        .{ "trait N<'a,X>:'a{} impl<'a,X> N<'a,X> for &'a mut (dyn P<V=X>+'a){}", null },
        .{ "trait N<'a,X>:'a{} impl<'a,X> N<'a,X> for *mut (dyn P<V=X>+'a){}", "E0309" },
        .{ "trait T{fn m<A,B>(a:A,b:B);} impl T for u8{fn m<A,B>(a:B,b:A){}}", "E0053" },
        .{ "trait T{fn m<const I:u8>();} impl T for u8{fn m<const I:usize>(){}}", "E0053" },
        .{ "type Byte=u8; trait T{fn m<const I:u8>();} impl T for u8{fn m<const J:Byte>(){}}", null },
        .{ "trait T{fn m<A>();} impl T for u8{fn m<const I:u8>(){}}", "E0053" },
        .{ "trait T{} trait U{fn m()->dyn T;} fn m()->dyn T{loop{}}", "E0746" },
    };
    inline for (cases) |case| try table(&.{.{ more ++ case[0], case[1] }});
}

test "rust.items a member of an impl asks for no more than the trait's" {
    try table(&.{
        .{ "trait T{fn m<X:A>(x:X);} impl T for u8{fn m<X:A>(x:X){}}", null },
        .{ "trait T{fn m<X:A>(x:X);} impl T for u8{fn m<X>(x:X){}}", null },
        .{ "trait T{fn m<X>(x:X);} impl T for u8{fn m<X:A>(x:X){}}", "E0276" },
        .{ "trait T{fn m<X:?Sized>(x:&X);} impl T for u8{fn m<X>(x:&X){}}", "E0276" },
        .{ "trait S:A{} trait T{fn m<X:S>(x:X);} impl T for u8{fn m<X>(x:X) where X:A{}}", null },
        .{ "trait T<Y>{fn m(y:Y);} impl T<u8> for u8{fn m(y:u8) where u8:A{}}", null },
        .{ "trait T<Y>{fn m(y:Y);} impl<Y> T<Y> for u8{fn m(y:Y) where Y:A{}}", "E0276" },
        .{ "trait T{type Y;fn m<X:B<X=Self::Y>>(x:X);} impl T for u8{type Y=u16;fn m<X:B<X=u16>>(x:X){}}", null },
        .{ "trait T{type Y;fn m<X:B<X=Self::Y>>(x:X);} impl T for u8{type Y=u16;fn m<X:B<X=u8>>(x:X){}}", "E0271" },
        // Lifetimes. The types in a signature say some of it. E0276 is what rustc's own tests want for them.
        .{ "trait T<'a>{fn m<'b>(x:&'b u8) where 'b:'a;} impl<'a> T<'a> for u8{fn m<'b:'a>(x:&'b u8){}}", null },
        .{ "trait T<'a>{fn m<'b>(x:&'b u8) where 'b:'b;} impl<'a> T<'a> for u8{fn m<'b:'a>(x:&'b u8){}}", "E0276" },
        .{ "trait T<'a>{fn m<X>(x:&'a X);} impl<'a> T<'a> for u8{fn m<X:'a>(x:&'a X){}}", null },
        .{ "trait T<'a>{fn m<X>(x:X);} impl<'a> T<'a> for u8{fn m<X:'a>(x:X){}}", "E0276" },
        // Associated types with parameters.
        .{ "trait T{type G<X:A>;} impl T for u8{type G<X:A>=X;}", null },
        .{ "trait T{type G<X>;} impl T for u8{type G<X:A>=X;}", "E0276" },
        .{
            "trait T{type G<'a> where Self:'a;} struct R<'r>(&'r u8); impl<'r> T for R<'r>{type G<'a>=&'a u8 where 'r:'a;}",
            null,
        },
        .{ "trait T{type G<'a>;} struct R<'r>(&'r u8); impl<'r> T for R<'r>{type G<'a>=&'a u8 where 'r:'a;}", "E0276" },
        .{ "trait T{type G<X>;} impl T for u8{type G=u8;}", "E0049" },
        .{ "trait T{type G<'a>;} impl T for u8{type G=u8;}", "E0195" },
    });
}

// Every row was run through rustc.
test "rust.items a constant of an impl has the type that the trait's has" {
    const more = "struct O<T:?Sized>(*const T); ";
    inline for (.{
        .{ "trait T{const C:u8;} impl T for u8{const C:u8=0;}", null },
        .{ "trait T{const C:u8;} impl T for u8{const C:u16=0;}", "E0326" },
        .{ "trait T{const C:u8=1;} impl T for u8{const C:u16=0;}", "E0326" },
        .{ "trait T{const C:Self;} impl T for u8{const C:u8=0;}", null },
        .{ "trait T{const C:Self;} impl T for u8{const C:u16=0;}", "E0326" },
        .{ "trait T<X>{const C:O<X>;} impl T<u8> for u8{const C:O<u8>=O(&0);}", null },
        .{ "trait T<X>{const C:O<X>;} impl T<u8> for u8{const C:O<u16>=O(&0);}", "E0326" },
        .{ "trait T{type Y;const C:Self::Y;} impl T for u8{type Y=u8;const C:u8=0;}", null },
        .{ "trait T{type Y;const C:Self::Y;} impl T for u8{type Y=u8;const C:u16=0;}", "E0326" },
        .{ "trait T:B{const C:O<Self::X>;} impl T for u8{const C:O<u16>=O(&0);}", null },
        .{ "trait T:B{const C:O<Self::X>;} impl T for u8{const C:O<u8>=O(&0);}", "E0326" },
        .{ "trait T{const C:[u8;2];} impl T for u8{const C:[u8;2]=[0,0];}", null },
        .{ "trait T{const C:[u8;2];} impl T for u8{const C:[u8;3]=[0,0,0];}", "E0326" },
        .{ "trait T{const C:!;} impl T for u8{const C:u8=0;}", "E0326" },
        .{ "trait T{const C:&'static u8;} impl<'a> T for &'a (){const C:&'a u8=&0;}", "E0478" },
        .{ "trait T{const C:&'static u8;} impl<'a> T for &'a (){const C:&'static u8=&0;}", null },
        .{ "trait T<'a>{const C:&'a u8;} impl<'a> T<'a> for u8{const C:&'static u8=&0;}", null },
        .{ "trait T<'a,'b>{const C:&'b u8;} impl<'a,'b> T<'a,'b> for u8{const C:&'a u8=&0;}", "E0478" },
        .{ "trait T<'a:'b,'b>{const C:&'b u8;} impl<'a:'b,'b> T<'a,'b> for u8{const C:&'a u8=&0;}", null },
        .{ "trait T{const C:for<'a> fn(&'a u8);} impl T for u8{const C:fn(&'static u8)=loop{};}", "E0478" },
        .{ "trait T{const C:fn(&'static u8);} impl T for u8{const C:fn(&u8)=loop{};}", null },
    }) |row| try table(&.{.{ more ++ row[0], row[1] }});
}

test "rust.items a method of an impl has the lifetime parameters of the trait's" {
    // Every verdict is rustc's, in both editions.
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "trait M{async fn f<'a>(&self);} impl M for u8{async fn f(&self){}}", "E0195" },
        .{ "trait M{async fn f(&self);} impl M for u8{async fn f<'a>(&self){}}", "E0195" },
        .{ "trait M{async fn f<'a>(&self);} impl M for u8{async fn f<'b>(&self){}}", null },
        .{ "trait M{async fn f<'a>(&'a self);} impl M for u8{async fn f(&self){}}", null },
        .{ "trait M{fn f<'a>(&self);} impl M for u8{fn f(&self){}}", null },
        .{ "trait M{fn f<'a>(&self)->impl Sized;} impl M for u8{fn f(&self)->impl Sized{}}", "E0195" },
        .{ "trait M{fn f<'a>(&self) where 'a:'a;} impl M for u8{fn f(&self){}}", "E0195" },
        .{ "trait M{fn f<'a>(&self,x:&'a u8);} impl M for u8{fn f<'a:'a>(&self,x:&'a u8){}}", "E0195" },
        .{ "trait M{fn f<'a,T:'a>(&self,x:T);} impl M for u8{fn f<T>(&self,x:T){}}", "E0195" },
        .{ "trait M{fn f<'a,T>(&self,x:T) where 'a:'a;} impl M for u8{fn f(&self,x:u8){}}", "E0049" },
    };
    for (cases) |case| {
        for ([_]@import("../../ids.zig").Edition{ .rust2021, .rust2024 }) |edition| {
            errdefer debug.print("row failed {s}: {s}\n", .{ @tagName(edition), case[0] });
            const got = try @import("../solve.zig").itemsIn(
                edition,
                try mem.concat(
                    heap.page_allocator,
                    u8,
                    &.{ lang, "#[lang=\"future_trait\"] trait Fut{#[lang=\"future_output\"] type Output;} ", case[0] },
                ),
            );
            try testing.expectEqualStrings(case[1] orelse "accepted", got orelse "accepted");
        }
    }
}

test "rust.items a type that holds itself by value has no size" {
    try table(&.{
        .{ "struct S{x:S}", "E0072" },
        .{ "struct S(*const S,&'static S,[&'static S;2]);", null },
        .{ "struct P{q:Q} struct Q{p:P}", "E0072" },
        .{ "enum E{N,C(u8,(u8,E))}", "E0072" },
        .{ "struct S([S;2]);", "E0072" },
        .{ "enum O<T>{N,S(T)} struct S{x:O<S>}", "E0072" },
        .{ "struct R<T>(*const T); struct S{x:R<S>}", null },
        .{ "struct I<T>(u8,T); struct O<T>(I<T>); union U{x:u8} struct S{x:O<S>}", "E0072" },
        .{ "struct W<T>(T); struct S<T>(W<T>); struct Z(S<u8>);", null },
    });
}

test "rust.items a named type meets the bounds of what it names" {
    try table(&.{
        // Fields, signatures, constants and headers.
        .{ "struct S<T:A>(T); struct Z(S<u8>);", null },
        .{ "struct S<T:A>(T); struct Z(S<u16>);", "E0277" },
        .{ "struct S<T:A>(T); struct Z<T>(S<T>);", "E0277" },
        .{ "struct S<T:A>(T); struct Z<T:A>(S<T>);", null },
        .{ "struct S<T:A>(T); fn f(x:&S<u16>){}", "E0277" },
        .{ "struct S<T:A>(T); fn f()->*const S<u16>{loop{}}", "E0277" },
        .{ "struct S<T:A>(T); trait Q{} impl Q for S<u16>{}", "E0277" },
        .{ "struct S<T:A>(T); trait Q<T>{} impl Q<S<u16>> for u8{}", "E0277" },
        .{ "struct S<T:A>(T); fn f<T>() where S<T>:B{}", "E0277" },
        .{ "struct S(<u8 as B>::X);", null },
        .{ "struct S(<u16 as B>::X);", "E0277" },
        .{ "struct S<T>(T) where T:B<X=u8>; struct Z(S<u8>);", "E0271" },
        .{ "struct S<T>(T) where T:B<X=u16>; struct Z(S<u8>);", null },
        .{ "trait Q<T:A>{} fn f<T>()->impl Q<T>{loop{}}", "E0277" },
        .{ "trait Q<T:A>{} fn f<T:A>()->impl Q<T>{loop{}}", null },
        .{ "struct C(u8); trait D:Sync{} struct H{f:&'static dyn D} static X:H=0;", null },
        .{ "trait D<'a>:Sync{} struct H{f:&'static dyn for<'a> D<'a>} static X:H=0;", null },
        .{ "trait D<'a>{} struct H{f:&'static dyn for<'a> D<'a>} static X:H=0;", "E0277" },
        .{
            "trait I{type T;} trait P{type T;type J:I<T=Self::T>;} struct W<X,Y>(X,Y); impl<X:I,Y:I<T=X::T>> I for W<X,Y>{type T=X::T;} struct V<X,Y>(X,Y); impl<X:P,Y:P<T=X::T>> P for V<X,Y>{type T=X::T;type J=W<X::J,Y::J>;}",
            null,
        },
        .{ "trait I{type T;} fn f<L,R>() where for<'a> &'a L:I, for<'a> &'a R:I<T=<&'a L as I>::T>{}", null },
        // Sizes.
        .{ "struct S{x:[u8],y:u8}", "E0277" },
        .{ "struct S{y:u8,x:[u8]}", null },
        .{ "#[repr(packed)] struct S<T:?Sized>{x:T}", "E0277" },
        .{ "#[repr(packed)] struct S{x:[u8]}", null },
        .{ "enum E{C([u8])}", "E0277" },
        .{ "struct S<T:?Sized>{x:T,y:u8}", "E0277" },
        .{ "struct S(&'static [[u8]]);", "E0277" },
        .{ "fn f(x:[u8]){}", "E0277" },
        .{ "trait Q{fn f(x:[u8]);}", null },
        .{ "fn f<T:?Sized>()->T{loop{}}", "E0277" },
        .{ "static X:*const u8=0 as *const u8;", "E0277" },
        .{ "static mut X:*const u8=0 as *const u8;", null },
        .{ "extern \"C\"{static X:*const u8;}", null },
        .{ "extern \"C\"{type T; static X:T;}", null },
        .{ "extern \"C\"{static X:[u8];}", "E0277" },
        .{
            "trait P{type X;} impl<T> P for *mut T{type X=u8;} struct C<T:?Sized>(T); struct S(C<<*mut S as P>::X>); static X:S=0;",
            null,
        },
        // What a trait asks of its impls.
        .{ "trait Q:A{} impl Q for u8{}", null },
        .{ "trait Q:A{} impl Q for u16{}", "E0277" },
        .{ "trait Q:A{} impl<T> Q for T{}", "E0277" },
        .{ "trait Q:A{} impl<T:A> Q for T{}", null },
        .{ "trait Q{type Y:A;} impl Q for u8{type Y=u8;}", null },
        .{ "trait Q{type Y:A;} impl Q for u8{type Y=u16;}", "E0277" },
        .{ "trait Q{type Y;} impl Q for u8{type Y=[u8];}", "E0277" },
        .{ "trait Q{type Y:B<X=u8>;} impl Q for u8{type Y=u8;}", "E0271" },
        .{ "trait Q{fn f(self);} impl<T> Q for T{fn f(self){}}", null },
        .{ "trait Q{fn f(self){}}", "E0277" },
        .{ "trait Q{fn f(self) where Self:Sized{}}", null },
    });
}

test "rust.items an impl's trait argument may be computed from its own self type" {
    try table(&.{
        .{
            "trait F<R=<Self as T>::R>{} trait T:F{type R;} struct N<T>(T); impl<U> T for N<U>{type R=u8;} impl<U> F for N<U>{}",
            null,
        },
        .{
            "trait F<R=<Self as T>::R>{} trait T:F{type R;} struct N<T>(T); impl<U> T for N<U>{type R=u8;} impl<U> F<u16> for N<U>{}",
            "E0277",
        },
    });
}

test "rust.items an associated type is looked up where its parameter or impl declares it" {
    try table(&.{
        // The parameters of an item inside a function have the numbers of the function's own.
        .{ "trait C{type X;} fn f<T:B>() where T::X:A{fn g<T:C>() where T::X:A{}}", null },
        .{ "trait C{type X;} fn f<T:B+C>() where T::X:A{}", "E0221" },
        .{ "trait C{} fn f<T:B>(){fn g<T:C>() where T::X:A{}}", "E0220" },
        // A macro's `$t:ty` arrives in parentheses.
        .{ "trait C{type X;} fn f<T>(x:T::X) where (T):C{}", null },
        .{ "trait C{type X;} trait D where (Self):C{fn f(x:Self::X);}", null },
        .{ "trait C{type X;} fn f<T,U>(x:T::X) where (U):C{}", "E0220" },
        // `Self` in an impl of a trait.
        .{
            "trait C<R>{type X; fn f()->Self::X;} struct N<T>(T); impl<T:B> C<N<T>> for T{type X=u8; fn f()->Self::X{loop{}}}",
            null,
        },
        .{ "trait C{fn f(x:&u8);} impl<T:B> C for T{fn f(x:&Self::X){}}", "E0220" },
        .{ "trait C{type X; fn f()->Self::X;} struct Q; impl C for Q{type X=u8; fn f()-><Self>::X{loop{}}}", null },
        .{ "trait C{type X; fn f()->Self::X;} struct Q; impl C for Q{type X=u8; fn f()-><(Self)>::X{loop{}}}", null },
    });
}

test "rust.items an object type names a trait that a vtable can stand for" {
    const more =
        "#[lang=\"unsize\"] trait Unsize<T:?Sized>{} #[lang=\"dispatch_from_dyn\"] trait Go<T>{} #[lang=\"send\"] unsafe auto trait Send{} #[lang=\"clone\"] trait Clone:Sized{fn clone(&self)->Self;} struct P<T:?Sized>(*const T); impl<T:?Sized+Unsize<U>,U:?Sized> Go<P<U>> for P<T>{} struct N<T:?Sized>(*const T); trait G<T:?Sized>{} trait Bad{fn f();} trait E{} " ++ receivers ++ "impl<T:?Sized> Lr for P<T>{} impl<T:?Sized> De for P<T>{type Target=T;} impl<T:?Sized> Lr for N<T>{} impl<T:?Sized> De for N<T>{type Target=T;} ";
    const cases = [_]struct { []const u8, bool }{
        // Every verdict is rustc's.
        .{ "trait D{fn f();} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f() where Self:Sized;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f() where Self:Clone;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f<X>(&self,x:X);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f<X>(&self,x:X) where Self:Sized;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(&self,x:impl E);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f<const K:usize>(&self);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f<'a>(&'a mut self,x:&'a u8)->&'a dyn D;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(&self)->Self;} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(&self,x:&Self);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(&self,x:&dyn G<Self>);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(&self)->impl E;} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(self);} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(self:P<Self>);} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(self:N<Self>);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(self:P<P<Self>>);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(self:&P<Self>);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(self:&&Self);} fn u(_:&dyn D){}", false },
        .{ "trait D:Sized{} fn u(_:&dyn D){}", false },
        .{ "trait D where Self:Sized{} fn u(_:&dyn D){}", false },
        .{ "trait D:Clone{} fn u(_:&dyn D){}", false },
        .{ "trait D:Bad{} fn u(_:&dyn D){}", false },
        .{ "trait D:G<Self>{} fn u(_:&dyn D){}", false },
        .{ "trait C:G<Self>{} trait D:C{} fn u(_:&dyn D){}", false },
        .{ "trait D:G<u8>+Send{} fn u(_:&dyn D){}", true },
        .{ "trait D{const K:u8;} fn u(_:&dyn D){}", false },
        .{ "trait D{type X<'a>;} fn u(_:&dyn D){}", false },
        .{ "trait D{type X<'a> where Self:Sized;} fn u(_:&dyn D){}", true },
        .{ "trait D{type X;fn f(&self)->Self::X;} fn u(_:&dyn D<X=u8>){}", true },
        .{ "trait D:B<X=u8>{fn f(&self)->Self::X;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(&self)->Self::X where Self:B;} fn u(_:&dyn D){}", false },
        .{ "trait D{type X:G<Self>;} fn u(_:&dyn D<X=u8>){}", false },
        .{ "trait D{type X:G<Self::Y>;type Y;} fn u(_:&dyn D<X=u8,Y=u8>){}", true },
        .{ "trait D{fn f(&self) where Self:E;} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(&self) where Self:Send;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f<'a>(&'a self) where Self:'a;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(&self) where u8:G<Self>;} fn u(_:&dyn D){}", false },
        // Where it is named.
        .{ "struct S(P<dyn Bad>);", false },
        .{ "type T=dyn Bad;", true },
        .{ "type T=dyn Bad; fn f(_:&T){}", false },
        .{ "impl E for dyn Bad{}", false },
        .{ "impl G<dyn Bad> for u8{}", false },
        .{ "impl dyn Bad{}", false },
        .{ "fn f(_:fn(&dyn Bad)){}", false },
        .{ "fn f<X:G<dyn Bad>>(){}", false },
        .{ "trait Q{type O:?Sized;} impl Q for u8{type O=dyn Bad;}", false },
        .{ "trait Q{fn m(&self,x:&dyn Bad);}", false },
        .{ "trait Q{fn f(&self,x:&dyn Q)->Self;}", false },
    };
    var wrong: usize = 0;
    for (cases) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        const got = try items(try mem.concat(heap.page_allocator, u8, &.{ lang, more, case[0] }));
        if (mem.eql(u8, got orelse "", if (case[1]) "" else "E0038")) continue;
        debug.print("{s}: {s}\n", .{ case[0], got orelse "accepted" });
        wrong += 1;
    }
    try testing.expectEqual(0, wrong);
}

// Every row was run through rustc.
test "rust.items an object type says the value of each associated type" {
    try table(&.{
        .{ "fn f(x:&dyn B){}", "E0191" },
        .{ "fn f(x:&dyn B<X=u8>){}", null },
        .{ "trait C:B{} fn f(x:&dyn C){}", "E0191" },
        .{ "trait C:B{} fn f(x:&dyn C<X=u8>){}", null },
        .{ "trait C:B<X=u8>{} fn f(x:&dyn C){}", null },
        .{ "trait C where Self:B<X=u8>{} fn f(x:&dyn C){}", null },
        .{ "trait C:B<X=<Self as C>::Y>{type Y;} fn f(x:&dyn C<Y=u8>){}", "E0191" },
        .{ "trait C{type Y where Self:Sized;} fn f(x:&dyn C){}", null },
        .{ "trait H<T>{type Y;} trait G:H<u8>+H<u16>{} fn f(x:&dyn G){}", "E0191" },
        .{ "trait H<T>{type Y;} trait G:H<u8,Y=u8>+H<u16>{} fn f(x:&dyn G){}", "E0191" },
        .{ "trait H<T>{type Y;} trait G:H<u8,Y=u8>+H<u16,Y=u8>{} fn f(x:&dyn G){}", null },
        .{ "trait J<'a>{type Y;} trait K:for<'a> J<'a>{} fn f(x:&dyn K){}", "E0191" },
        .{ "trait J<'a>{type Y;} trait K:for<'a> J<'a,Y=u8>{} fn f(x:&dyn K){}", null },
        .{ "trait J<'a>{type Y;} fn f(x:&dyn for<'a> J<'a,Y=u8>){}", null },
        .{ "trait J<'a>{type Y;} fn f(x:&dyn for<'a> J<'a>){}", "E0191" },
        .{ "trait C{type Y;fn m()->Self;} fn f(x:&dyn C){}", "E0191" },
        .{ "trait C{type G<'a>;} fn f(x:&dyn C){}", "E0038" },
        // A where clause without bounds still names a type.
        .{ "trait Bad:Sized{} fn f() where dyn Bad:{}", "E0038" },
        .{ "trait Bad:Sized{} struct K<T:?Sized>(*const T); fn f() where K<dyn Bad>:{}", "E0038" },
        .{ "trait Bad:Sized{} struct K<T:?Sized>(*const T); struct S where K<dyn Bad>:;", "E0038" },
        .{ "trait Bad{fn m() where dyn Bad:;}", "E0038" },
        .{ "trait Bad{fn m() where for<'a> &'a mut dyn Bad:;}", "E0038" },
        .{ "trait Fine{fn m(&self) where dyn Fine:;}", null },
        .{ "struct K<T:?Sized>(*const T); fn f<T>() where for<'a> K<&'a T>:,T:,u8:{}", null },
        .{ "#[rustc_dyn_incompatible_trait] trait Bad{} fn f(x:&dyn Bad){}", "E0038" },
        .{ "const trait K{} trait Q:const K{} fn f(x:&dyn Q){}", "E0038" },
        .{ "const trait K{} const trait Q:[const] K{} fn f(x:&dyn Q){}", null },
        .{ "const trait K{} fn f(x:&dyn K){}", null },
        .{ "trait H<T>{type Y;} trait G<T>:H<T>{} fn f<T>(x:&dyn G<T,Y=T>){}", null },
        .{ "trait M<T:?Sized>{} trait C:M<dyn B<X=u8>>{} fn f(x:&dyn C){}", null },
        .{ "trait C{type Y;fn m(&self,x:&dyn C<Y=u8>);} fn f(x:&dyn C<Y=u8>){}", null },
        .{ "trait P{type X;} trait Q:P{type X;} fn f(x:&dyn Q<X=u8>){}", "E0191" },
        .{ "struct K<T:?Sized>(*const T); struct S(K<dyn B>);", "E0191" },
        .{ "trait C:B<X=u8>{} trait D:C{} fn f(x:&dyn D){}", null },
        .{ "trait H<T>{type Y;} trait I2<T>:H<T,Y=T>{} fn f(x:&dyn I2<u8>){}", null },
    });
}

// Every row was run through rustc, with std's names for these.
test "rust.items a receiver leads to the type of its impl" {
    const more = receivers ++
        " #[lang=\"receiver\"] trait Re{#[lang=\"receiver_target\"] type Target:?Sized;} impl<P:?Sized,T:?Sized> Re for P where P:De<Target=T>{type Target=T;} struct S; struct G<T>(T);" ++
        " struct P<T:?Sized>(*const T); impl<T:?Sized> Lr for P<T>{} impl<T:?Sized> De for P<T>{type Target=T;} struct D<T:?Sized>(*const T); impl<T:?Sized> De for D<T>{type Target=T;} ";
    try table(&.{
        .{ more ++ "impl S{fn m(self:Self){} fn n(self:&Self){} fn o(self:&mut Self){} fn p(self:&&Self){}}", null },
        .{ more ++ "impl S{fn m(self:P<Self>){}}", null },
        .{ more ++ "impl S{fn m(self:P<&Self>){}}", null },
        .{ more ++ "impl S{fn m(self:&P<Self>){}}", null },
        .{ more ++ "impl S{fn m(self:S){} fn n(self:&S){}}", null },
        .{ more ++ "fn m(self:u8){}", "misplaced receiver" },
        .{ more ++ "extern \"C\"{fn m(self:u8);}", "misplaced receiver" },
        .{ more ++ "impl S{fn m(self:u8){}}", "E0307" },
        .{ more ++ "impl S{fn m(self:&u8){}}", "E0307" },
        .{ more ++ "trait T{fn m(self:&u8);}", "E0307" },
        .{ more ++ "trait T{fn m(self:P<Self>);}", null },
        .{ more ++ "trait T{fn m(self:D<Self>);}", "E0658" },
        .{ more ++ "impl S{fn m(self:D<Self>){}}", "E0658" },
        .{ more ++ "impl S{fn m(self:*const Self){}}", "E0658" },
        .{ more ++ "impl S{fn m<X:De<Target=Self>>(self:X){}}", "E0801" },
        .{ more ++ "impl S{fn m<X:De<Target=Self>>(self:&X){}}", "E0801" },
        .{ more ++ "impl S{fn m(self:impl De<Target=Self>)->u8{0}}", "E0801" },
        .{ more ++ "impl S{fn m(self:impl A){}}", "E0801" },
        .{ more ++ "impl S{fn m(self:&impl A)->u8{0}}", "E0801" },
        .{ more ++ "impl S{fn m(self:P<impl A>){}}", "E0801" },
        .{ more ++ "trait T{fn m(self:&impl A);}", "E0801" },
        .{ more ++ "impl S{fn m(self:&impl De<Target=Self>,x:&u8)->&u8{x}}", "E0801" },
        .{ more ++ "impl S{fn m(self:P<impl A>,x:&u8)->&u8{x}}", "E0801" },
        .{ more ++ "impl S{fn m(self:G<impl De<Target=u8>>,x:&u8)->&u8{x}}", "E0307" },
        .{ more ++ "impl S{fn m(self:P<G<impl A>>,x:&u8)->&u8{x}}", "E0307" },
        .{ more ++ "impl<X> G<X>{fn m(self:G<X>){}}", null },
        .{ more ++ "impl<X> G<X>{fn m(self:G<u8>){}}", "E0307" },
        .{ more ++ "impl G<u8>{fn m(self:P<G<u8>>){}}", null },
        .{ more ++ "type L=S; impl S{fn m(self:P<L>){}}", null },
        .{ more ++ "trait Id{type O;} impl<X> Id for X{type O=X;} impl S{fn m(self:&<S as Id>::O){}}", null },
        .{ more ++ "trait T{type O;fn m(self:Self::O);}", "E0307" },
        .{
            more ++
                "struct L<'a,'b>(&'a u8,&'b u8); impl<'a,'b> L<'a,'b>{fn m(self:L<'a,'b>){} fn n(self:&&L<'a,'b>){} fn o(self:P<L<'a,'b>>){}}",
            null,
        },
        .{ more ++ "struct L<'a,'b>(&'a u8,&'b u8); impl<'a,'b> L<'a,'b>{fn m(self:L<'b,'a>){}}", "E0308" },
        .{ more ++ "struct L<'a>(&'a u8); impl<'a> L<'a>{fn m(self:&mut L){}}", "E0308" },
        .{ more ++ "struct L<'a>(&'a u8); impl<'a> L<'a>{fn m(self:P<L<'static>>){}}", "E0308" },
        .{ more ++ "impl G<&u8>{fn m(self:&G<&u8>){}}", "E0308" },
        .{ more ++ "impl G<&u8>{fn m(self:&Self){}}", null },
        .{ more ++ "trait T:De{fn m(self:&Self::Target);}", "E0307" },
    });
}

test "rust.items the types that an item writes have the lifetimes that their parts ask for" {
    // Every verdict is rustc's, and every code is the one that its own tests expect.
    const declared =
        \\#![feature(no_core,type_alias_impl_trait)] #![no_core]
        \\#[lang="pointee_sized"] trait PointeeSized{} #[lang="meta_sized"] trait MetaSized:PointeeSized{} #[lang="sized"] trait Sized:MetaSized{}
        \\trait Z{} trait A{type X;} trait L<'a>:'a{type P;} trait M<'a,T:'a>{type Y;} trait G{type I<'a> where Self:'a;} trait W{type J<'a:'static>;} struct St<T:'static>(T); struct Rf<'a,T:'a>(&'a T); struct Bx<T:?Sized>(*const T); struct Kv<T>(T); impl<T> A for Kv<T>{type X=u8;} struct Ks<T>(T); impl<T> A for Ks<T>{type X=T;} struct Rr<'a,'b:'a>(&'a &'b u8); struct Ri<'a,'b>(&'a &'b u8);
    ;
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "impl<'a,T> A for (&'a u8,T){type X=&'a T;}", "E0309" },
        .{ "type Fo=impl Sized; #[define_opaque(Fo)] fn f()->Fo{0u8} struct Q(&'static Fo);", null },
        .{ "type Fo<T>=impl Sized; #[define_opaque(Fo)] fn f<T>(t:T)->Fo<T>{t} struct Q<T>(&'static Fo<T>);", "E0310" },
        .{ "impl<'a,T> A for &'a T{type X=&'a T;}", null },
        .{ "impl<'a,T:'a> A for (&'a u8,T){type X=&'a T;}", null },
        .{ "impl<'a,'b> A for (&'a u8,&'b u8){type X=&'a &'b u8;}", "E0491" },
        .{ "impl<'a,'b> A for &'a &'b u8{type X=&'a &'b u8;}", null },
        .{ "impl<'a,'b> A for (&'a u8,&'b u8){type X=&'a Bx<&'b u8>;}", "E0491" },
        .{ "impl<'a,'b:'a> A for (&'a u8,&'b u8){type X=&'a Bx<&'b u8>;}", null },
        .{ "impl<'a,'b> A for (&'a u8,&'b u8){type X=Rf<'a,&'b u8>;}", "E0477" },
        .{ "impl<T> A for Bx<T>{type X=St<T>;}", "E0310" },
        .{ "impl<T> A for Bx<T>{type X=&'static T;}", "E0310" },
        .{ "impl<'a> A for &'a u8{type X=&'static &'a u8;}", "E0491" },
        .{ "impl<'a> A for &'a u8{type X=St<&'a u8>;}", "E0477" },
        .{ "impl<'a,T> A for (&'a u8,T){type X=&'a fn(T);}", "E0309" },
        .{ "impl<T> A for Bx<T>{type X=fn(&T)->&T;}", null },
        .{ "impl<T> G for Bx<T>{type I<'a>=&'a T where Self:'a;}", null },
        .{ "impl<T> G for Bx<T>{type I<'a>=&'a T;}", "E0309" },
        .{ "struct Q<T>(fn()->&'static T);", "E0310" },
        .{ "struct Q<T>(fn(&'static T));", "E0310" },
        .{ "struct Q<T>(fn(&T));", null },
        .{ "struct Q<'a,T>(fn(&'a T));", null },
        .{ "struct Q<'a,'b>(Bx<dyn L<'a,P=u8>+'b>);", "E0478" },
        .{ "struct Q<'a,'b:'a>(Bx<dyn L<'a,P=u8>+'b>);", null },
        .{ "struct Q<'a:'b,'b>(Bx<dyn L<'a,P=u8>+'b>);", "E0478" },
        .{ "struct Q<'a>(Bx<dyn L<'a,P=u8>>);", null },
        .{ "struct Q<'a>(Bx<dyn L<'a,P=u8>+'static>);", null },
        .{ "struct Q<'a>(Bx<dyn for<'x> L<'x,P=u8>+'a>);", null },
        .{ "struct Q<'a,T:W>(T::J<'a>);", "E0478" },
        .{ "struct Q<T:W>(T::J<'static>);", null },
        .{ "struct Q<'a,T:G>(T::I<'a>);", "E0309" },
        .{ "struct Q<'a,T:G+'a>(T::I<'a>);", null },
        .{ "struct Q<'a,T,U:M<'a,T>>(U::Y,&'a T);", null },
        .{ "struct Q<'a,T,U:M<'a,T>>(U::Y);", null },
        .{ "struct Q<'a,T:'a,U:M<'a,T>>(U::Y);", null },
        .{ "struct Q<'a,T>(&'a u8,T) where &'a T:Z;", "E0309" },
        .{ "struct Q<'a,T>(&'a T) where &'a T:Z;", null },
        .{ "fn f<'a,T>() where &'a T:Z{}", "E0309" },
        .{ "fn f<'a,T>(x:&'a T) where &'a T:Z{}", null },
        .{ "fn f<T>() where for<'a> &'a T:Z{}", null },
        .{ "fn f<T>() where &'static T:Z{}", "E0310" },
        .{ "fn f<'a,'b>() where &'a &'b u8:Z{}", "E0491" },
        .{ "fn f<'a,T>()->&'a T where &'a T:Z{loop{}}", null },
        .{ "fn f<'a,T,U:M<'a,T>>(){}", "E0309" },
        .{ "fn f<'a,T,U>() where U:M<'a,T>{}", "E0309" },
        .{ "fn f<'a,T,U:M<'a,T>>(x:&'a T){}", null },
        .{ "fn f<'a,U:M<'a,&'a u8>>(){}", null },
        .{ "fn f<'a,U:L<'a>>(){}", null },
        .{ "fn f<T:A<X=&'static U>,U>(){}", "E0310" },
        .{ "fn f<T:Z>() where St<T>:Z{}", "E0310" },
        .{ "impl<'a,T> Z for T where &'a T:Z{}", "E0309" },
        .{ "impl<'a,T> Bx<T> where &'a T:Z{}", "E0309" },
        .{ "impl<'a,T> Bx<&'a T> where &'a T:Z{}", null },
        .{ "trait V<'a>{type P;type R:M<'a,Self::P>;}", "E0309" },
        .{ "trait V<'a>{type P:'a;type R:M<'a,Self::P>;}", null },
        .{ "trait V<'a>{fn m(&'a self) where &'a Self:Z;}", null },
        .{ "trait V<'a>{fn m(&self) where &'a Self:Z;}", "E0309" },
        .{ "trait V<'a>:Sized where &'a Self:Z{}", "E0309" },
        .{ "trait V<T>{const C:&'static T;}", "E0310" },
        .{ "impl<'a> Bx<&'a u8>{const C:&'static &'a u8=loop{};}", "E0491" },
        .{ "impl<'a> Bx<&'a u8>{const C:&'static u8=&0;}", null },
        .{ "trait V<'a>:A{} struct Q<'a,T:V<'a>>(&'a T::X);", null },
        .{ "struct Q<'a,T:A>(&'a T::X);", null },
        .{ "struct Q<T:A>(&'static T::X);", "E0310" },
        .{ "struct Q<T:A>(&'static T::X) where T::X:'static;", null },
        .{ "struct Q<T:A>(&'static T::X) where T:'static;", null },
        .{ "struct Q<'a>(St<&'a u8>);", "E0477" },
        .{ "enum Q<'a>{V(St<&'a u8>)}", "E0477" },
        .{ "impl<T:A> A for Bx<T> where T::X:'static{type X=St<T::X>;}", null },
        .{ "impl<'a,T:A> A for (&'a T,Bx<T>){type X=&'a T::X;}", null },
        .{ "impl<'a,T:A> A for &'a (T,T::X){type X=&'a T::X;}", null },
        .{ "struct Rg<'a,T>(&'a T); impl<'a,T> A for Rg<'a,T>{type X=&'a T;}", null },
        .{ "struct Sl<'a,T>(&'a [T]); impl<'a,T> A for Sl<'a,T>{type X=&'a T;}", null },
        .{ "struct Q<'a,'b>(&'a u8,&'b u8) where &'b u8:L<'a>;", null },
        .{ "struct Q<T>(&'static <Kv<T> as A>::X);", null },
        .{ "struct Q<T>(&'static <Ks<T> as A>::X);", "E0310" },
        .{ "struct Q<T:'static>(&'static <Ks<T> as A>::X);", null },
        .{ "struct Q<T>(St<<Kv<T> as A>::X>);", null },
        .{ "struct Q<T>(St<<Ks<T> as A>::X>);", "E0310" },
        .{ "struct Q<'a>(St<<Kv<&'a u8> as A>::X>);", null },
        .{ "impl<'a,'b> A for (&'a u8,&'b u8){type X=Rr<'a,'b>;}", "E0478" },
        .{ "impl<'a,'b> A for (&'a u8,&'b u8){type X=Ri<'a,'b>;}", "E0478" },
        .{ "impl<'a,T:M<'a,T>> A for (&'a u8,T){type X=<T as M<'a,T>>::Y;}", "E0309" },
        .{ "struct Q<T>(Bx<dyn A<X=&'static T>>);", "E0310" },
        .{ "struct Q<'a,T:for<'x> L<'x>>(<T as L<'a>>::P);", null },
        .{ "struct Q<T:for<'x> L<'x>>(&'static T);", null },
        .{ "struct Q<'a,T>(&'a u8,T) where for<'x> &'x T:M<'x,T>;", null },
        .{ "struct Q<'a,T>(&'a u8,T) where for<'x> &'x T:M<'a,T>;", "E0309" },
        .{ "trait V{type Y<'a>:A<X=&'a Self>;}", "E0309" },
        .{ "trait V{type Y<'a>:A<X=&'a Self> where Self:'a;}", null },
        .{ "trait V{const C:&'static Self;}", "E0310" },
        .{ "trait V:'static{const C:&'static Self;}", null },
        .{ "impl<T> Bx<T>{const C:&'static T=loop{};}", "E0310" },
        .{ "impl<T:'static> Bx<T>{const C:&'static T=loop{};}", null },
        .{ "impl<'a,T> Bx<&'a T>{const C:&'a T=loop{};}", null },
        .{ "fn f<'a,T:G>(x:T::I<'a>){}", null },
        .{ "fn f<'a,'b>(x:Bx<dyn L<'a,P=u8>+'b>){}", null },
    };
    var wrong: usize = 0;
    for (cases) |case| {
        const got = items(try mem.concat(heap.page_allocator, u8, &.{ declared, " ", case[0] })) catch |err|
            @errorName(err);
        if (mem.eql(u8, case[1] orelse "accepted", got orelse "accepted")) continue;
        debug.print("row failed: {s}: {s}, not {s}\n", .{ case[0], got orelse "accepted", case[1] orelse "accepted" });
        wrong += 1;
    }
    try testing.expectEqual(0, wrong);
}

test "rust.items a convention has a name that Rust knows and a system that has it" {
    try table(&.{
        .{ "extern \"C\"{fn f();} extern \"system-unwind\"{} struct S{f:extern \"efiapi\" fn()}", null },
        .{ "extern \"\"{}", "E0703" },
        .{ "extern \"'\"{}", "E0703" },
        .{ "extern \"systen\"{fn f();}", "E0703" },
        .{ "extern \"rust-intrinsic\" fn f(){}", "E0703" },
        .{ "struct S{f:extern \"c\" fn()}", "E0703" },
        .{ "extern \"rust-invalid\" fn f(){}", "E0570" },
        .{ "trait T{extern \"riscv-interrupt-m\" fn f();}", "E0570" },
    });
}

test "rust.items an auto trait says nothing about the size of its type" {
    const more =
        "auto trait Au{} trait N{} struct M<T:MetaSized>(*const T); unsafe extern \"C\"{type E;} impl Au for E{} ";
    try table(&.{
        .{ more ++ "struct S<T:N+PointeeSized>(M<T>);", null },
        .{ more ++ "struct S<T:Au+PointeeSized>(M<T>);", "E0277" },
        .{ more ++ "struct S<T:Au+?Sized>(M<T>);", null },
        .{ more ++ "trait Al=Au; struct S<T:Al+PointeeSized>(M<T>);", null },
        .{ more ++ "trait Al=; struct S<T:Al+PointeeSized>(M<T>);", null },
        .{ more ++ "trait Al=Au+PointeeSized; struct S<T:Al+PointeeSized>(M<T>);", "E0277" },
        .{ more ++ "trait K{type X:Au+PointeeSized;} impl K for u8{type X=E;}", null },
        .{ more ++ "impl N for E{}", "E0277" },
        .{ more ++ "impl<T:PointeeSized> N for T{}", "E0277" },
        .{ more ++ "trait P:PointeeSized{} impl<T:PointeeSized> P for T{}", null },
        .{ more ++ "impl<T:?Sized> N for T{}", null },
        .{ more ++ "trait S:Au{} impl S for E{}", "E0277" },
        .{ more ++ "trait S where Self:PointeeSized{} impl S for E{}", "E0277" },
        .{ more ++ "trait Al=Au where Self:PointeeSized; struct S<T:Al+PointeeSized>(M<T>);", null },
        .{ more ++ "trait S:Au+PointeeSized{} impl S for E{}", null },
        .{ more ++ "trait Al=Au; trait S:Al+PointeeSized{} impl S for E{}", "E0277" },
    });
}

test "rust.items the values of an enum's variants fit its tag and differ" {
    try table(&.{
        .{ "enum E{A=1,B,C=5}", null },
        .{ "enum E{A=1,B=1}", "E0081" },
        .{ "enum E{A=1,B=0,C}", "E0081" },
        .{ "#[repr(u8)] enum E{A(u8)=1,B=1}", "E0081" },
        .{ "const K:isize=2; enum E{A=K,B=-K}", null },
        .{ "const K:isize=2; enum E{A=K,B=1+1}", "E0081" },
        .{ "#[repr(u8)] enum E{A=254,B}", null },
        .{ "#[repr(u8)] enum E{A=255,B}", "E0370" },
        .{ "#[repr(i8)] enum E{A=127,B}", "E0370" },
        .{ "#[repr(i8)] enum E{A=-1,B,C}", null },
        .{ "enum E{A=9223372036854775807,B}", "E0370" },
        .{ "#[repr(i128)] enum E{A=9223372036854775807,B}", null },
        .{ "#[repr(u128)] enum E{A=0xffffffff_ffffffff_ffffffff_ffffffff,B}", "E0370" },
    });
}

// Every row was run through rustc.
test "rust.items an associated type is as visible as its trait and what the impl is for" {
    const more =
        "struct P; trait V{type Y;} impl V for P{type Y=u8;} pub trait G{type O;} pub trait H<T>{type O;} pub struct W<T>(T); ";
    try table(&.{
        .{ more ++ "impl G for u8{type O=u8;}", null },
        .{ more ++ "impl G for u8{type O=P;}", "E0446" },
        .{ more ++ "impl G for u8{type O=W<P>;}", "E0446" },
        .{ more ++ "impl G for u8{type O=fn(P);}", "E0446" },
        .{ more ++ "impl G for u8{type O=*const dyn V<Y=u8>;}", "E0446" },
        .{ more ++ "impl G for u8{type O=<P as V>::Y;}", "E0446" },
        .{ more ++ "impl G for P{type O=P;}", null },
        .{ more ++ "impl G for [P;2]{type O=P;}", null },
        .{ more ++ "impl G for fn(P){type O=P;}", null },
        .{ more ++ "impl H<P> for u8{type O=P;}", null },
        .{ more ++ "impl H<u8> for u8{type O=P;}", "E0446" },
        .{ more ++ "impl V for u8{type Y=P;}", null },
        .{ more ++ "impl G for <P as V>::Y{type O=P;}", "E0446" },
        .{ more ++ "impl<T:V> G for W<T>{type O=u8;}", null },
        .{ "mod m{pub(super) struct P; pub trait G{type O;} impl G for u8{type O=P;}}", "E0446" },
        .{ "mod m{pub struct P; pub trait G{type O;} impl G for u8{type O=P;}}", null },
        .{ "mod m{pub(super) struct P; pub(crate) trait G{type O;} impl G for u8{type O=P;}}", null },
        .{ "mod m{struct P; pub(super) trait G{type O;} impl G for u8{type O=P;}}", "E0446" },
        .{ more ++ "pub trait K{type O:V;}", null },
        .{ more ++ "pub trait K{type O<T:V>;}", "E0446" },
        .{ more ++ "trait K{type O<T:V>;}", null },
        .{ more ++ "pub trait K{const C:P;}", null },
        .{ more ++ "pub trait K{fn f()->impl V;}", "E0446" },
        .{ more ++ "pub trait K{fn f()->W<impl H<P>>;}", "E0446" },
        .{ more ++ "pub trait K{fn f()->P;}", null },
        .{ more ++ "trait K{fn f()->impl V;}", null },
    });
}

// As typenum has them: its number 2^63 is a type 64 deep.
test "rust.items a type may be nested a hundred deep" {
    const deep = comptime nested("W<", 100, "u8", ">");
    const held = comptime nested("W<", 100, "&'l u8", ">");
    const kept = comptime nested("W<", 100, "T", ">");
    try table(&.{
        .{ "pub struct W<T>(T); pub trait G{type O;} impl G for u8{type O=" ++ deep ++ ";}", null },
        .{ "pub struct W<T>(T); pub trait G{type O;} impl<'l> G for &'l u8{type O=" ++ held ++ ";}", null },
        .{ "pub struct W<T>(T); pub trait G{type O;} impl<T> G for W<T>{type O=" ++ kept ++ ";}", null },
        .{
            "pub struct W<T>(T); pub struct S<'l,T>(" ++
                held ++
                "," ++
                kept ++
                "); pub fn f<'l,T>(x:&'l S<'l,T>)->&'l " ++
                kept ++
                "{&x.1}",
            null,
        },
    });
}

fn nested(
    comptime open: []const u8,
    comptime n: usize,
    comptime inner: []const u8,
    comptime close: []const u8,
) []const u8 {
    var out: []const u8 = inner;
    for (0..n) |_| out = open ++ out ++ close;
    return out;
}

// Every row was run through rustc.
test "rust.items an impl has the supertraits of its supertraits" {
    try table(&.{
        .{ "trait P:A{} trait C:P{} impl<T> P for T where T:C{} impl<T> C for T{}", "E0277" },
        .{ "trait P:A{} trait C:P{} impl<T> P for T where T:C{} impl<T:A> C for T{}", null },
        .{ "trait P:A{} trait C:P{} impl<T> P for T where T:C{} impl C for u8{}", null },
        .{ "trait P:A{} trait C:P{} impl<T> P for T where T:C{} impl C for u16{}", "E0277" },
        .{
            "trait P<X:?Sized>:A{} trait C{type O:P<Self>;} impl<T> P<T> for T::O where T:C{} impl<T> C for T{type O=T;}",
            "E0277",
        },
        .{
            "trait P<X:?Sized>:A{} trait C{type O:P<Self>;} impl<T> P<T> for T::O where T:C{} impl<T:A> C for T{type O=T;}",
            null,
        },
        .{ "trait P:A{} trait C:P{} trait D:C{} impl<T:D> P for T{} impl<T:D> C for T{} impl D for u16{}", "E0277" },
        .{ "trait G<T:A>{} trait K<T>=G<T>;", "E0277" },
        .{ "trait G<T:A>{} trait K<T:A>=G<T>;", null },
        .{ "auto trait N{} impl<T> !N for [T]{} struct W<T:N+?Sized>(*const T); struct S(W<str>);", "E0277" },
        .{ "auto trait N{} struct W<T:N+?Sized>(*const T); struct S(W<str>);", null },
    });
}

// Every row was run through rustc.
test "rust.items a lifetime that only the bounds of an impl name is as short as they let it be" {
    const more = "trait Dv<'a>{} trait Sq<'a>:Dv<'a>{} struct In<P,K>(P,K); trait Rf<'a>{} ";
    try table(&.{
        .{ more ++ "impl<'a:'k,'k,P,K:'k> Dv<'a> for In<P,K>{} impl<'a,P,K> Sq<'a> for In<P,K>{}", null },
        .{
            more ++ "impl<'a:'k,'k,P,K:'k+Rf<'k>> Dv<'a> for In<P,K>{} impl<'a,P,K:Rf<'a>> Sq<'a> for In<P,K>{}",
            "E0309",
        },
        .{
            more ++ "impl<'a:'k,'k,P,K:'k+Rf<'k>> Dv<'a> for In<P,K>{} impl<'a,P,K:Rf<'a>+'a> Sq<'a> for In<P,K>{}",
            null,
        },
        .{ more ++ "impl<'a:'k,'k:'a,P,K:'k> Dv<'a> for In<P,K>{} impl<'a,P,K> Sq<'a> for In<P,K>{}", "E0309" },
        .{ more ++ "impl<'a:'k,'k:'a,P,K:'k> Dv<'a> for In<P,K>{} impl<'a,P,K:'a> Sq<'a> for In<P,K>{}", null },
        .{ more ++ "impl<'a,'k:'a,P,K:'k> Dv<'a> for In<P,K>{} impl<'a,P,K> Sq<'a> for In<P,K>{}", "E0309" },
        .{ more ++ "impl<'a,'k:'a,P,K:'k> Dv<'a> for In<P,K>{} impl<'a,P,K:'a> Sq<'a> for In<P,K>{}", null },
        .{ more ++ "impl<'a,P,K:'a> Dv<'a> for In<P,K>{} impl<'a,P,K> Sq<'a> for In<P,K>{}", "E0309" },
        .{ more ++ "impl<'a,'k,P,K:'k> Dv<'a> for In<P,K>{} impl<'a,P,K> Sq<'a> for In<P,K>{}", null },
        .{ more ++ "impl<'a,P,K:'static> Dv<'a> for In<P,K>{} impl<'a,P,K> Sq<'a> for In<P,K>{}", "E0310" },
        .{ more ++ "impl<'a:'k,'k,'j:'k,P,K:'j> Dv<'a> for In<P,K>{} impl<'a,P,K> Sq<'a> for In<P,K>{}", null },
        .{ more ++ "impl<'a,'k:'static,P,K:'k> Dv<'a> for In<P,K>{} impl<'a,P,K> Sq<'a> for In<P,K>{}", "E0310" },
        .{
            more ++
                "impl<'a:'k,'k,P,K:'k> Dv<'a> for In<P,K>{} struct W<'a,X:Dv<'a>>(&'a X); fn f<'a,P,K>(x:W<'a,In<P,K>>){}",
            null,
        },
        .{
            more ++
                "impl<'a:'k,'k,P,K:'k> Dv<'a> for In<P,K>{} trait T{type X:Dv<'static>;} impl<P,K> T for (P,K){type X=In<P,K>;}",
            null,
        },
    });
}

// Every row was run through rustc, whose code for some of these is E0478.
test "rust.items an impl has its supertraits, and its types their bounds, for every lifetime" {
    try table(&.{
        .{ "trait Z{} trait Y:Z{} impl Z for &'static u8{} impl Y for &u8{}", "E0308" },
        .{ "trait Z{} trait Y:Z{} impl Z for &'static u8{} impl Y for &'static u8{}", null },
        .{ "trait Z{} trait Y:Z{} impl<'a> Z for &'a u8{} impl Y for &u8{}", null },
        .{ "trait Z{} trait Y:Z{} impl<'a> Z for (&'a u8,&'a u8){} impl<'a,'b> Y for (&'a u8,&'b u8){}", "E0308" },
        .{
            "trait Z{} trait Y:Z{} impl<'a,'b:'a> Z for (&'a u8,&'b u8){} impl<'a,'b> Y for (&'a u8,&'b u8){}",
            "E0308",
        },
        .{
            "trait Z{} trait Y:Z{} impl<'a,'b:'a> Z for (&'a u8,&'b u8){} impl<'a,'b:'a> Y for (&'a u8,&'b u8){}",
            null,
        },
        .{ "trait Z{} trait Y:Z{} impl<T:'static> Z for T{} impl<T> Y for T{}", "E0310" },
        .{ "trait Z{} trait Y:Z{} impl<T:'static> Z for T{} impl<T:'static> Y for T{}", null },
        .{ "trait Z{} trait Y:Z{} trait D{} impl Z for &dyn D{} impl Y for &(dyn D+'_){}", "E0308" },
        .{ "trait Z{} trait P{type A:Z;} impl Z for &'static u8{} impl<'a> P for &'a u8{type A=&'a u8;}", "E0308" },
        .{ "trait Z{} trait P{type A:Z;} impl Z for &'static u8{} impl<'a> P for &'a u8{type A=&'static u8;}", null },
        .{
            "trait Z{} trait P{type A<'x>:Z where Self:'x;} impl<'a> Z for &'a u8{} impl P for u8{type A<'x>=&'x u8;}",
            null,
        },
        .{
            "trait Z<'a>{} trait P{type A:for<'x> Z<'x>;} impl<'a> Z<'a> for u8{} impl<'a> P for &'a u8{type A=u8;}",
            null,
        },
        .{ "trait Z<'a>{} trait Y<'a>:Z<'a>{} impl<'a,'b> Z<'a> for &'b u8{} impl<'a,'b> Y<'b> for &'a u8{}", null },
        // What a trait asks of its implementors is known of each type that has it.
        .{
            "trait V:'static{} struct Wk<T>(*const T); trait Bk{} impl<'a,T:'a> Bk for &'a Wk<T>{} trait Hk{type O:Bk;} impl<'a,T:V> Hk for (&'a u8,T){type O=&'a Wk<T>;}",
            null,
        },
        .{
            "trait V{} struct Wk<T>(*const T); trait Bk{} impl<'a,T:'a> Bk for &'a Wk<T>{} trait Hk{type O:Bk;} impl<'a,T:V> Hk for (&'a u8,T){type O=&'a Wk<T>;}",
            "E0309",
        },
        .{
            "trait V:'static{} trait N{type Q:V;} struct Wk<T>(*const T); trait Bk{} impl<'a,T:'a> Bk for &'a Wk<T>{} trait Hk{type O:Bk;} impl<'a,X:N> Hk for (&'a u8,X){type O=&'a Wk<X::Q>;}",
            null,
        },
        .{
            "trait V{} trait N{type Q:V;} struct Wk<T>(*const T); trait Bk{} impl<'a,T:'a> Bk for &'a Wk<T>{} trait Hk{type O:Bk;} impl<'a,X:N> Hk for (&'a u8,X){type O=&'a Wk<X::Q>;}",
            "E0309",
        },
    });
}

// Every row was run through the pinned rustc.
test "rust.items a function pointer lives as long as all that it names, but for the lifetimes that it binds" {
    const pre =
        "trait Z<'a>{} trait Y<'a>:Z<'a>{} trait Yu<'a,U>:Z<'a>{} impl<'a,T:'a+?Sized> Z<'a> for T{} struct Vy<T>(T); trait Dy<T>{} trait Tr<X>{type A;} trait Ts<X>{type A:'static;} trait As{type O;} impl<'x,'c> As for (&'x u8,&'c u8){type O=&'c u8;} ";
    // rustc accepts these.
    try table(&.{
        .{ pre ++ "impl<'a> Y<'a> for fn(&u8)->&u8{}", null },
        .{ pre ++ "impl<'a> Y<'a> for for<'x> fn(fn(&'x u8,&u8)){}", null },
        .{ pre ++ "impl<'a> Y<'a> for fn(&'a u8){}", null },
        .{ pre ++ "impl<'a,'c:'a> Y<'a> for fn(&'c u8){}", null },
        .{ pre ++ "impl<'a,U:'a> Y<'a> for fn(Vy<U>){}", null },
        .{ pre ++ "impl<'a,'c:'a> Y<'a> for fn(&(dyn Dy<&'c u8>+'a)){}", null },
        .{ pre ++ "impl<'a> Y<'a> for fn(&(dyn for<'x> Dy<&'x u8>+'a)){}", null },
        .{ pre ++ "impl<'a> Y<'a> for (fn(&u8),*const (dyn Dy<u8>+'a)){}", null },
        .{ pre ++ "impl<'a> Y<'a> for (fn(&u8),*const (dyn Dy<&'a u8>+'a)){}", null },
        // Its argument says that `'c` outlives `'a`, which is not read. The object alone is enough.
        .{ pre ++ "impl<'a,'c> Y<'a> for *const (dyn Dy<&'a &'c u8>+'a){}", null },
        .{ pre ++ "impl<'a,U:Tr<u8>+'a> Yu<'a,U> for fn(U::A){}", null },
        .{ pre ++ "impl<'a,U:for<'x> Tr<&'x u8>+'a> Yu<'a,U> for for<'x> fn(<U as Tr<&'x u8>>::A){}", null },
        .{ pre ++ "impl<'a,U:Ts<u8>> Yu<'a,U> for fn(U::A,&'a u8){}", null },
        .{ pre ++ "impl<'a,'c:'a> Y<'a> for for<'x> fn(<(&'x u8,&'c u8) as As>::O){}", null },
        .{
            "trait Hz{type I;} trait Lz<'a>:Hz<I=Self::S<'a>> where Self:'a{type S<'b> where Self:'b;} struct Mz<T,F>(T,F); impl<T,F> Hz for Mz<T,F>{type I=T;} impl<'a> Lz<'a> for Mz<&'a u8,fn(&u8)->&u8>{type S<'b>=&'b u8 where Self:'b;}",
            null,
        },
    });
    // rustc accepts these. A fold goes `ty.nesting_limit` terms deep, and each of the structs is three of them.
    const deep = comptime nested("Vy<*const ", 100, "u8", ">");
    const held = comptime nested("Vy<*const ", 60, "&'a u8", ">");
    const param = comptime nested("Vy<*const ", 100, "U", ">");
    // The value of `U::A` stands in a type as deep again.
    const value = comptime nested("Vy<*const ", 45, "U::A", ">");
    const loan = comptime nested("Vy<*const ", 45, "&'a u8", ">");
    const other = comptime nested("Vy<*const ", 45, "V", ">");
    const open = "trait Mo<'a,U>{fn m()->impl Sized+'a;} ";
    try table(&.{
        .{ pre ++ "impl<'a> Y<'a> for " ++ held ++ "{}", null },
        .{ pre ++ "impl<'a> Y<'a> for (fn(&u8)," ++ deep ++ "){}", null },
        .{ pre ++ "impl<'a> Y<'a> for (fn(&u8)," ++ held ++ "){}", null },
        .{ pre ++ "trait Mo<'a>{fn m()->impl Sized+'a;} impl<'a> Mo<'a> for u8{fn m()->" ++ deep ++ "{loop{}}}", null },
        .{ pre ++ open ++ "impl<'a,U:'a> Mo<'a,U> for u8{fn m()->" ++ param ++ "{loop{}}}", null },
        .{
            pre ++ open ++ "impl<'a,U:Tr<u8,A=" ++ loan ++ ">> Mo<'a,U> for u8{fn m()->" ++ value ++ "{loop{}}}",
            null,
        },
    });
    const quantified = "trait Zd<'a>{} trait Yb<'a>:Z<'a>+Zd<'a>{} ";
    const both = "impl<'a> Yb<'a> for fn(&u8){}";
    // rustc refuses these. They stay open, because the parts of a pointer prove but do not refuse.
    try table(&.{
        .{ pre ++ "impl<'a,'c> Y<'a> for fn(&'c u8){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,'c> Y<'a> for for<'x> fn(fn(&'x u8,&'c u8)){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,U> Y<'a> for fn(Vy<U>){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,'c> Y<'a> for fn(&(dyn Dy<&'c u8>+'a)){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,'c> Y<'a> for (fn(&u8),*const (dyn Dy<&'c u8>+'a)){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,'c> Y<'a> for (*const (dyn Dy<&'c u8>+'a),fn(&u8)){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,U:Tr<u8>> Yu<'a,U> for fn(U::A){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,'c> Y<'a> for for<'x> fn(<(&'x u8,&'c u8) as As>::O){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,'c> Y<'a> for (fn(&u8),&'c u8){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,'c> Y<'a> for (fn(u8),&'c u8){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,'c> Y<'a> for (fn(u8),*const (dyn Dy<&'c u8>+'a)){}", "GapTraitOpaque" },
        // What the second trait asks proves nothing, and then the pointer that the first one meets is a gap.
        .{ pre ++ quantified ++ "impl<'a,T> Zd<'a> for T where for<'q> &'q T:'q{} " ++ both, "GapTraitOpaque" },
        // In a method such a pointer is not read: an open lifetime would be chosen to fit.
        .{
            "trait Mo{fn m<'x>(x:fn(&'x u8))->impl Sized+'static;} impl Mo for u8{fn m<'x>(x:fn(&'x u8))->fn(&'x u8){x}}",
            "GapTraitOpaque",
        },
        .{
            "trait Yc{} impl Yc for fn(&'static u8){} trait Mo{fn m<'x>(x:fn(&'x u8))->impl Yc+'static;} impl Mo for u8{fn m<'x>(x:fn(&'x u8))->fn(&'x u8){x}}",
            "GapTraitOpaque",
        },
    });
    // rustc accepts these.
    try table(&.{
        // It takes from `&'a &'c u8` that `'c` outlives `'a`, and from `&'a U` that `U` does.
        .{ pre ++ "impl<'a,'c> Y<'a> for (fn(&'a &'c u8),&'c u8){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,U> Yu<'a,U> for fn(&'a U){}", "GapTraitOpaque" },
        // The same where the pointer names nothing, so what stands beside it must not be refused either.
        .{ pre ++ "impl<'a,'c> Y<'a> for (fn(u8),*const (dyn Dy<&'a &'c u8>+'a),&'c u8){}", "GapTraitOpaque" },
        .{ pre ++ "impl<'a,U:Tr<u8>> Yu<'a,U> for (fn(u8),*const (dyn Dy<&'a U>+'a),U){}", "GapTraitOpaque" },
        // It tries each of the two clauses about `U::A`.
        .{ pre ++ "impl<'a,'b,U:Tr<u8,A:'b>+'a> Yu<'a,(U,&'b u8)> for fn(U::A){}", "GapTraitOpaque" },
        // The value of `U::A` is too deep to prove anything, and then the pointer is a gap.
        .{
            pre ++ "impl<'a,U:Tr<u8,A=" ++ other ++ ">,V:'a> Yu<'a,(U,V)> for (fn(&u8)," ++ value ++ "){}",
            "GapTraitOpaque",
        },
        .{ pre ++ quantified ++ "impl<'a,T:'static> Zd<'a> for T where for<'q> &'q T:'q{} " ++ both, "GapTraitOpaque" },
        // Methods.
        .{
            "trait Mo<'a>{fn m()->impl Sized+'a;} impl<'a> Mo<'a> for u8{fn m()->fn(&'a u8){loop{}}}",
            "GapTraitOpaque",
        },
        .{ "trait Mo<'a>{fn m()->impl Sized+'a;} impl<'a> Mo<'a> for u8{fn m()->fn(u8){loop{}}}", "GapTraitOpaque" },
        .{
            pre ++
                "trait Mo<'a,'b,U:Tr<u8,A:'b>+'a>{fn m()->impl Sized+'a;} impl<'a,'b,U:Tr<u8,A:'b>+'a> Mo<'a,'b,U> for u8{fn m()->(fn(u8),U::A){loop{}}}",
            "GapTraitOpaque",
        },
        .{ "trait Mo<'a>{fn m();} impl<'a> Mo<'a> for u8{fn m() where fn(&u8):'a{}}", "GapTraitOpaque" },
    });
}

// Every row was run through the pinned rustc.
test "rust.items an impl has all that stands above its trait and what its associated types ask" {
    const pre =
        " trait K{} trait P:K{} trait C:P{} impl<T> P for T where T:C{} trait Lk<'a>{} trait Ph:for<'a> Lk<'a>{} trait Ch:Ph{} impl<T> Ph for T where T:Ch{} trait It{type X;} trait Pi:It<X=u8>{} trait Ci:Pi{} impl<T> Pi for T where T:Ci{} trait Q<X:?Sized>:K{} trait Cq{type A:Q<Self>;} impl<T> Q<T> for T::A where T:Cq{} struct U; struct V; impl K for V{} impl<'a> Lk<'a> for V{} impl It for U{type X=u16;} impl It for V{type X=u8;} trait D{type G<T:K>;} trait E{type A where Self:K;} trait F{type A where Self:Sized;} ";
    inline for (.{
        .{ "impl<T> C for T{}", "E0277" },
        .{ "impl<T:K> C for T{}", null },
        .{ "impl C for U{}", "E0277" },
        .{ "impl C for V{}", null },
        .{ "impl Ch for U{}", "E0277" },
        .{ "impl Ch for V{}", null },
        .{ "impl Ci for U{}", "E0271" },
        .{ "impl Ci for V{}", null },
        .{ "impl<T> Cq for T{type A=T;}", "E0277" },
        .{ "impl<T:K> Cq for T{type A=T;}", null },
        .{ "impl Cq for V{type A=U;}", "E0277" },
        .{ "impl Cq for U{type A=V;}", null },
        .{ "impl D for U{type G<T>=u8;}", "E0277" },
        .{ "impl D for U{type G<T:K>=T;}", null },
        .{ "impl D for U{type G<T>=u8 where T:K;}", null },
        .{ "impl E for U{type A=u8;}", "E0277" },
        .{ "impl E for V{type A=u8;}", null },
        .{ "impl<T> E for T{type A=u8;}", "E0277" },
        .{ "impl<T:K> E for T{type A=u8;}", null },
        .{ "impl<T:?Sized> F for T{type A=u8;}", "E0277" },
        .{ "impl<T> F for T{type A=u8;}", null },
        .{ "impl E for U{}", "E0046" },
        .{ "impl<T> E for T{type A=u8 where Self:K;}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

test "rust.items a clause without parameters has to be true" {
    const pre =
        " trait K{} struct U; struct V; impl K for V{} struct Al<T>(T); trait N{type X;} impl N for V{type X=u8;} trait L<'a>{} trait E{type A where Self:K;} ";
    inline for (.{
        .{ "fn f() where U:K{}", "E0277" },
        .{ "struct S where U:K;", "E0277" },
        .{ "impl Al<u8> where U:K{}", "E0277" },
        .{ "trait T where U:K{}", "E0277" },
        .{ "impl Al<u8>{fn m() where U:K{}}", "E0277" },
        .{ "impl Al<u8>{fn m() where Self:K{}}", "E0277" },
        .{ "type Aly where U:K=u8;", null },
        .{ "fn f<'a>() where &'a U:K{}", null },
        .{ "fn f() where for<'a> &'a U:K{}", null },
        .{ "fn f<T>() where Al<U>:K{}", "E0277" },
        .{ "trait T{fn m() where U:K;}", "E0277" },
        .{ "trait T{type A where U:K;}", "E0277" },
        .{ "enum S where U:K{A}", "E0277" },
        .{ "fn f() where str:Sized{}", "E0277" },
        .{ "fn f<T>() where T:K, U:K{}", "E0277" },
        .{ "fn f() where V:K{}", null },
        .{ "fn f() where fn(&u8):K{}", null },
        .{ "fn f() where fn(u8):K{}", "E0277" },
        .{ "fn f() where &'static U:K{}", "E0277" },
        .{ "fn f() where V:N<X=u16>{}", "E0271" },
        .{ "fn f() where V:N<X=u8>{}", null },
        .{ "fn f() where <V as N>::X:K{}", "E0277" },
        .{ "impl K for U where U:K{}", "E0275" },
        .{ "impl N for U{type X=u8 where V:K;}", null },
        .{ "impl E for U{type A=u8 where Self:K;}", "E0277" },
        .{ "fn f<const M:usize>() where [u8;M]:K{}", null },
        .{ "fn f() where U:for<'a> L<'a>{}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items an impl for one lifetime serves each that is known to equal it" {
    const pre =
        " struct F<'l>(&'l ()); trait Pr{} impl Pr for F<'static>{} trait C:Pr{} struct T2<'a,'b>(&'a u8,&'b u8); impl<'a> Pr for T2<'a,'a>{} trait Has{type X:Pr;} ";
    // rustc says E0478 of the two.
    inline for (.{
        .{ "impl<'l:'static> C for F<'l>{}", null },
        .{ "impl<'l> C for F<'l>{}", "E0308" },
        .{ "impl<'l:'m,'m:'l> C for T2<'l,'m>{}", null },
        .{ "impl<'l:'m,'m> C for T2<'l,'m>{}", "E0308" },
        .{ "impl<'l:'m,'m:'n,'n:'l> C for T2<'l,'n>{}", null },
        .{ "impl<'l:'m,'m:'static> C for T2<'l,'static>{}", null },
        .{ "impl<'l:'static> Has for &'l u8{type X=F<'l>;}", null },
        .{ "impl<'l> Has for &'static &'l u8{type X=F<'l>;}", null },
        .{ "impl<'l> C for F<'l> where F<'l>:Pr{}", null },
        .{ "impl<'l:'static> C for F<'l> where F<'l>:Pr{}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items whether an impl gives an item cannot depend on that item" {
    const pre = " trait Gr{type A;} trait Ga<X>{type A;} trait Bn{} impl Bn for u8{} struct St<T>(T); ";
    inline for (.{
        .{ "impl<T:Gr> Gr for (T,) where Self::A:Bn{type A=u8;}", "E0275" },
        .{ "impl<T:Gr> Gr for (T,) where T::A:Bn{type A=u8;}", null },
        .{ "impl<T:Gr> Gr for (T,) where <(T,) as Gr>::A:Bn{type A=u8;}", "E0275" },
        .{ "impl<T:Gr<A=Self::A>> Gr for (T,){type A=u8;}", "E0275" },
        .{ "impl<T> Gr for (T,) where Self:Gr{type A=u8;}", null },
        .{ "impl<T> Gr for (T,) where Self:Gr<A=u8>{type A=u8;}", null },
        .{ "impl<T,Y> Ga<Y> for St<T> where Self::A:Bn{type A=u8;}", "E0275" },
        .{ "impl<T,Y> Ga<Y> for St<T> where <St<T> as Ga<u8>>::A:Bn{type A=u8;}", "E0275" },
        .{ "impl Gr for u8 where Self::A:Bn{type A=u8;}", "E0275" },
        .{ "impl<T> Gr for St<T> where <St<St<T>> as Gr>::A:Bn{type A=u8;}", "E0275" },
        .{ "trait Gq:Gr{} impl<T> Gr for St<T> where Self:Gq,Self::A:Bn{type A=u8;}", null },
        .{ "impl<T> Gr for St<T>{type A=u8;} impl<T> St<T> where <Self as Gr>::A:Bn{}", null },
        .{
            "trait Mt{type A; fn f() where Self::A:Bn;} impl<T> Mt for St<T>{type A=u8; fn f() where Self::A:Bn{}}",
            null,
        },
        .{ "impl<T:Gr> Gr for St<T> where Self::A:Bn{type A=T::A;}", "E0275" },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items a binder that binds nothing in a lifetime bound changes nothing" {
    const pre = " trait Gq<'a>{} trait Bs:'static{} trait Mb{type B:Bs;} struct Rw<D>(D); ";
    inline for (.{
        .{
            "impl<D> Bs for Rw<D> where for<'a> D:Gq<'a>+'static{} impl<D> Mb for Rw<D> where for<'a> D:Gq<'a>+'static{type B=Self;}",
            null,
        },
        .{
            "impl<D> Bs for Rw<D> where for<'a> D:Gq<'a>+'static{} impl<D> Mb for Rw<D> where for<'a> D:Gq<'a>{type B=Self;}",
            "E0310",
        },
        .{
            "impl<D> Bs for Rw<D> where for<'a> D:Gq<'a>+'static{} impl<D:'static> Mb for Rw<D> where for<'a> D:Gq<'a>{type B=Self;}",
            null,
        },
        .{
            "impl<D> Bs for Rw<D> where for<'a> D:Gq<'a>+'a,D:'static{} impl<D> Mb for Rw<D> where for<'a> D:Gq<'a>+'a{type B=Self;}",
            null,
        },
        .{
            "impl<D> Bs for Rw<D> where for<'a> D:Gq<'a>+'a,D:'static{} impl<D> Mb for Rw<D> where for<'a> D:Gq<'a>{type B=Self;}",
            "E0310",
        },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc, which says E0309 where this says E0276.
test "rust.items a method may ask what its written signature needs, and a binder makes a false clause idle" {
    const pre =
        " struct Hsx<T,S>(T,S); trait Nox{} trait Itx{type O;} fn need<'n,X:'n>(){} trait Gtx{type I<'a> where Self:'a;} trait Sqx<T>{type I<'a> where Self:'a; fn k<'c>(&'c self)->Self::I<'c>; fn m<'b>(i:Self::I<'b>);} ";
    inline for (.{
        .{
            "trait Sqy<'p,T>{type I<'a> where Self:'a; fn k<'c>(&'c self)->Self::I<'c>; fn m<'b>(i:Self::I<'b>) where 'p:'b;} impl<'p,T,S> Sqy<'p,T> for Hsx<T,S>{type I<'a>=&'a T where Self:'a; fn k<'c>(&'c self)->Self::I<'c>{loop{}} fn m<'b>(i:Self::I<'b>) where 'p:'b,S:'b{loop{}}}",
            null,
        },
        .{
            "trait Sqy<'p,T>{type I<'a> where Self:'a; fn k<'c>(&'c self)->Self::I<'c>; fn m<'b>(i:Self::I<'b>) where 'p:'b;} impl<'p,T,S> Sqy<'p,T> for Hsx<T,S>{type I<'a>=&'a T where Self:'a; fn k<'c>(&'c self)->Self::I<'c>{loop{}} fn m<'b>(i:Self::I<'b>) where 'p:'b,S:'p{loop{}}}",
            "E0276",
        },
        .{ "impl Nox for Hsx<u8,u8> where for<'a> [()]:Nox{}", null },
        .{ "impl Nox for Hsx<u8,u8> where [()]:Nox{}", "E0277" },
        .{ "fn f() where for<'a> u8:Itx<O=u8>{}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items the clauses on an associated type's own parameters are asked of whoever gives them" {
    try table(&.{
        .{ "trait Up{} trait Of<T>:Up{} trait Has{type W<CM:Of<Self>>;}", null },
        .{ "trait Of<T>{} trait Has{type W:Of<Self>;}", "E0277" },
        .{ "trait Of<T>{} trait Has{fn f<CM:Of<Self>>();}", "E0277" },
        .{ "trait Of<T>{} trait Has{type W<'a,CM:Of<&'a Self>>;}", null },
        .{ "trait Of<T>{} trait Has{type W<'a>:Of<&'a Self>;}", "E0309" },
        .{ "trait Of<T>{} trait Has{type W where str:Of<str>;}", "E0277" },
        .{ "trait Of<T>{} trait Has{type W<CM:Of<str>>;} impl Has for u8{type W<CM:Of<str>>=u8;}", null },
    });
}

// Every row was run through the pinned rustc.
test "rust.items two impls are apart if a nested goal refutes one" {
    try table(&.{
        .{
            "struct Optx<T>(T); struct Std; struct It; trait I{type K; type J:I;} struct M<T>(T); impl<T> I for M<T>{type K=It; type J=Self;} impl<T> I for Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut &mut Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut T where T:I<K=It>{type K=It; type J=Self;}",
            null,
        },
        .{
            "struct Optx<T>(T); struct Std; struct It; trait I{type K; type J:I;} struct M<T>(T); impl<T> I for M<T>{type K=It; type J=Self;} impl<T> I for Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut T where T:I<K=It>{type K=It; type J=Self;}",
            null,
        },
        .{
            "struct Optx<T>(T); struct Std; struct It; trait I{type K; type J:I;} struct M<T>(T); impl<T> I for M<T>{type K=It; type J=Self;} impl<T> I for Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut &mut M<T>{type K=Std; type J=M<T>;} impl<T> I for &mut T where T:I<K=It>{type K=It; type J=Self;}",
            "E0119",
        },
        .{
            "struct Optx<T>(T); struct Std; struct It; trait I{type K; type J:I;} struct M<T>(T); impl<T> I for M<T>{type K=It; type J=Self;} impl<T> I for Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut &mut Optx<T>{type K=Std; type J=M<T>;} impl<T> I for &mut T where T:I<K=Std>{type K=It; type J=Self;}",
            "E0119",
        },
    });
}

// Every row was run through the pinned rustc.
test "rust.items a projection with a value from a clause lives as long as that value" {
    const pre = " trait Exx{type St;} trait Bnx{} struct Inx<'p,X:Exx>{s:&'p X::St} trait Nmx<Y>{} ";
    inline for (.{
        .{ "fn f<'p,'s,X:Exx,Z,O:Nmx<Inx<'s,Z>>>(a:&'s Inx<'p,X>,o:O) where 'p:'s,Z:Exx<St=X::St>{}", null },
        .{ "fn f<'p,'s,X:Exx,Z,O:Nmx<Inx<'s,Z>>>(a:&'s Inx<'p,X>,o:O) where 'p:'s,Z:Exx{}", "E0309" },
        .{ "fn f<'p,'s,X:Exx,Z,O:Nmx<Inx<'s,Z>>>(a:&'p u8,o:O) where 'p:'s,Z:Exx<St=X::St>{}", "E0309" },
        .{ "fn f<'s,T,Z,O:Nmx<Inx<'s,Z>>>(a:&'s T,o:O) where Z:Exx<St=T>{}", null },
        .{ "fn f<'s,T,Z,O:Nmx<Inx<'s,Z>>>(a:&'s u8,o:O) where Z:Exx<St=T>{}", "E0309" },
        .{ "fn f<'s,T,Z,O:Nmx<Inx<'s,Z>>>(a:&'s u8,o:O) where Z:Exx<St=(T,u8)>{}", "E0309" },
        .{ "fn f<'s,T,Z,O:Nmx<Inx<'s,Z>>>(a:&'s T,o:O) where Z:Exx<St=(T,u8)>{}", null },
        .{ "fn f<'s,Z,O:Nmx<Inx<'s,Z>>>(o:O) where Z:Exx<St=u8>{}", null },
        .{ "fn f<'s,'t,Z,O:Nmx<Inx<'s,Z>>>(o:O) where Z:Exx<St=&'t u8>{}", "E0477" },
        .{ "fn f<'s,'t:'s,Z,O:Nmx<Inx<'s,Z>>>(o:O) where Z:Exx<St=&'t u8>{}", null },
        .{ "struct Qx<'s,T,Z:Exx<St=T>>(Inx<'s,Z>,&'s T);", null },
        .{ "fn f<'s,T,Z,O:Nmx<&'s T>>(a:&'s Inx<'s,Z>,o:O) where Z:Exx<St=T>{}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items a signature owes what its projections ask for and their values do not show" {
    const pre =
        "struct Hsx<T>(T); struct Rxx<'r,T:'r>(&'r T); struct Stx<T:'static>(T); trait Gtx{type I<'a> where Self:'a;} impl<T> Gtx for Hsx<T>{type I<'a>=u8 where Self:'a;} trait Tlx<'k,T:'k>{type O;} impl<'k,T:'k> Tlx<'k,T> for u8{type O=u8;} trait Idx{type O;} impl<T> Idx for T{type O=u8;} type Alx<'a,T>=&'a T; ";
    inline for (.{
        .{ "fn f<'b,T>(i:<Hsx<T> as Gtx>::I<'b>){}", "E0309" },
        .{ "fn f<'b,T>()-><Hsx<T> as Gtx>::I<'b>{0}", "E0309" },
        .{ "fn f<'b,T:'b>()-><Hsx<T> as Gtx>::I<'b>{0}", null },
        .{ "fn f<'b,T>(i:<Hsx<T> as Gtx>::I<'b>,j:&'b T){}", null },
        .{ "fn f<'b,T>(i:<Hsx<T> as Gtx>::I<'b>)->&'b T{loop{}}", null },
        .{ "fn f<'b,T>()->&'b T{loop{}}", null },
        .{ "fn f<'b,T>()->Rxx<'b,T>{loop{}}", null },
        .{ "fn f<T>()->Stx<T>{loop{}}", null },
        .{ "fn f<T>(x:Stx<T>){}", null },
        .{ "fn f<'b,T>(i:<u8 as Tlx<'b,T>>::O){}", "E0309" },
        .{ "fn f<'b,T>(i:<&'b T as Idx>::O){}", null },
        .{ "fn f<'b,T>()-><&'b T as Idx>::O{0}", null },
        .{ "fn f<'b,T>(i:<Stx<T> as Idx>::O){}", null },
        .{ "fn f<'b,'c>(i:<&'b &'c u8 as Idx>::O){}", null },
        .{ "fn f<'b,'c>(i:&'b &'c u8){}", null },
        .{ "fn f<T:Gtx>(i:T::I<'static>){}", null },
        .{ "fn f<'b,T:Gtx>()->T::I<'b>{loop{}}", null },
        .{ "fn f<T>(g:fn(&T)){}", null },
        .{ "trait Mex<T>{fn f<'b>(i:<Hsx<T> as Gtx>::I<'b>);}", "E0309" },
        .{ "trait Mex<T>{fn f<'b>()->&'b T;}", null },
        .{ "struct Nex<T>(T); impl<T> Nex<T>{fn f<'b>()->&'b T{loop{}}}", null },
        .{ "struct Nex<T>(T); impl<T> Nex<T>{fn f<'b>(&'b self)->&'b T{loop{}}}", null },
        .{ "fn f<'b,T>(i:Alx<'b,T>){}", null },
        .{ "fn f<'b,T>(i:<Hsx<T> as Gtx>::I<'b>,j:Rxx<'b,T>){}", null },
        .{ "fn f<'b,T:'static>(i:<Hsx<T> as Gtx>::I<'b>){}", null },
        .{ "fn f<'b>(i:<Hsx<u8> as Gtx>::I<'b>){}", null },
        .{ "fn f<'b,'c>(i:<Hsx<&'c u8> as Gtx>::I<'b>){}", "E0623" },
        .{ "fn f<'b,'c:'b>(i:<Hsx<&'c u8> as Gtx>::I<'b>){}", null },
        .{ "fn f<T>(i:<Hsx<T> as Gtx>::I<'_>){}", "E0311" },
        .{ "fn f<T>(i:&<Hsx<T> as Gtx>::I<'_>){}", "E0311" },
        .{ "fn f<T>(i:&T,j:<Hsx<T> as Gtx>::I<'static>){}", "E0310" },
        .{ "struct Nex<T>(T); impl<T> Nex<T>{fn f<'b>(&'b self)-><Hsx<T> as Gtx>::I<'b>{0}}", null },
        .{ "struct Nex<T>(T); impl<T> Nex<T>{fn f<'b>(&self)-><Hsx<T> as Gtx>::I<'b>{0}}", "E0309" },
        .{
            "struct Nex<T>(T); impl<T> Gtx for Nex<T>{type I<'a>=&'a T where Self:'a;} impl<T> Nex<T>{fn f<'b>(i:<Self as Gtx>::I<'b>){}}",
            null,
        },
        .{
            "struct Nex<T>(T); impl<T> Gtx for Nex<T>{type I<'a>=&'a T where Self:'a;} impl<T> Nex<T>{fn f<'b>()-><Self as Gtx>::I<'b>{loop{}}}",
            null,
        },
        .{ "fn f<'b,T:Gtx>(i:<Hsx<T::I<'b>> as Gtx>::I<'b>){}", "E0309" },
        .{ "fn f<'b,'c,T:Gtx>(i:<T::I<'c> as Idx>::O,j:<T as Gtx>::I<'b>){}", null },
        // The value alone says what the caller proved.
        .{ "fn f<'b,T:Gtx>(i:<T::I<'b> as Idx>::O,j:<Hsx<T> as Gtx>::I<'b>){}", "E0309" },
        .{ "fn f<'b,T:Gtx>(i:T::I<'b>,j:<Hsx<T> as Gtx>::I<'b>){}", null },
        .{ "fn f<'b,T:Gtx>(i:<&'b T::I<'b> as Idx>::O,j:<Hsx<T> as Gtx>::I<'b>){}", "E0309" },
        .{ "fn f<'b,T:Gtx>(i:<Hsx<T::I<'b>> as Gtx>::I<'b>,j:&'b T){}", null },
        .{ "fn f<'b,T:Gtx>(i:<&'b T::I<'b> as Idx>::O,j:<Hsx<T::I<'b>> as Gtx>::I<'b>){}", "E0309" },
        .{ "fn f<'b,T:Gtx>(i:<Rxx<'b,T> as Idx>::O,j:<Hsx<T> as Gtx>::I<'b>){}", "E0309" },
        .{ "fn f<'b,T>(i:<&'b T as Idx>::O,j:<Hsx<T> as Gtx>::I<'b>){}", "E0309" },
        .{ "fn f<'b,T>(i:<Stx<T> as Idx>::O,j:<Hsx<T> as Gtx>::I<'b>){}", "E0309" },
        .{ "fn f<'b,T>(i:<<Hsx<T> as Gtx>::I<'b> as Idx>::O){}", "E0309" },
        .{ "fn f<'b,T>(i:<Hsx<<Hsx<T> as Gtx>::I<'b>> as Idx>::O){}", "E0309" },
        .{ "fn f<'b,T>(i:<&'b <Hsx<T> as Gtx>::I<'b> as Idx>::O){}", "E0309" },
        .{ "fn f<'b,T>(i:<<u8 as Tlx<'b,T>>::O as Idx>::O){}", "E0309" },
        .{ "fn f<'b,T:Idx>(i:<T as Idx>::O,j:<Hsx<T> as Gtx>::I<'b>){}", "E0309" },
        .{ "trait Wex<A>{type O;} fn f<'b,T,R:Wex<&'b T>>(i:R::O,j:<Hsx<T> as Gtx>::I<'b>){}", null },
        .{ "fn f<'b,T>(i:Hsx<&'b T>,j:<Hsx<T> as Gtx>::I<'b>){}", null },
        .{ "trait Jdx{type O;} impl<T:'static> Jdx for Hsx<T>{type O=u8;} fn f<T>(i:<Hsx<T> as Jdx>::O){}", "E0310" },
        // rustc: E0478.
        .{
            "trait Jdx{type O;} impl<T> Jdx for &'static T{type O=u8;} fn f<'b,T>(i:<&'b T as Jdx>::O){}",
            "GapUnnormalizedAlias",
        },
        .{
            "trait Jdx{type O;} impl<T:Kdx> Jdx for Hsx<T>{type O=u8;} trait Kdx{} impl<T:'static> Kdx for Hsx<T>{} fn f<T>(i:<Hsx<Hsx<T>> as Jdx>::O){}",
            "E0310",
        },
        .{
            "trait Jdx{type O;} impl<T> Jdx for Hsx<T> where T:'static{type O=T;} fn f<T>(i:<Hsx<T> as Jdx>::O){}",
            "E0310",
        },
        .{
            "trait Jdx{type O;} impl<'a,T:'a> Jdx for (&'a u8,T){type O=&'a T;} fn f<'b,T>(i:<(&'b u8,T) as Jdx>::O){}",
            null,
        },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items the value of a projection without parameters keeps its lifetimes" {
    const pre =
        "trait Dmx{type O;} struct Ccx<'d>(&'d u8); struct Mkx; impl Dmx for Mkx{type O=Ccx<'static>;} struct Bkx; struct Hsx<T>(T); impl<T> Dmx for Hsx<T>{type O=Ccx<'static>;} ";
    inline for (.{
        .{ "const X:&'static <Mkx as Dmx>::O=&Ccx(&1);", null },
        .{ "impl Bkx{const X:&'static <Mkx as Dmx>::O=&Ccx(&1);}", null },
        .{ "struct Hdx{x:&'static <Mkx as Dmx>::O}", null },
        .{ "static X:&'static <Mkx as Dmx>::O=&Ccx(&1);", null },
        .{ "struct Hdx<'a>{x:&'static <Hsx<&'a u8> as Dmx>::O}", null },
        // Another item asks for the same value without its lifetimes, before and after.
        .{
            "fn f(x:<Mkx as Dmx>::O)-><Mkx as Dmx>::O{x} const X:&'static <Mkx as Dmx>::O=&Ccx(&1); fn g(x:<Mkx as Dmx>::O)-><Mkx as Dmx>::O{x}",
            null,
        },
        .{
            "trait Yox<'a>:'static{type U:'a;} impl<'a> Yox<'a> for Ccx<'static>{type U=Ccx<'a>;} trait Ddx{type O:for<'a> Yox<'a>;} impl Ddx for Mkx{type O=Ccx<'static>;} impl Bkx{const X:&'static <Mkx as Ddx>::O=&Ccx(&1);}",
            null,
        },
        // rustc: E0477.
        .{ "impl<'b> Dmx for &'b Mkx{type O=Ccx<'b>;} struct Hdx<'a>{x:&'static <&'a Mkx as Dmx>::O}", "E0491" },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items a clause asks nothing of an argument that names its binder's lifetime" {
    const pre =
        " struct Stx<T:'static>(T); trait Tkx<X>{} trait Fnx<A>{type O;} trait Itr{type Item;} struct Acc<'b>(&'b u8); trait Svx{type E;} trait Fcx{type E;type S:Svx<E=Self::E>;} struct Hnx<S>(S); struct Hsv<S>(S); ";
    inline for (.{
        .{ "fn f<T,F:for<'a> Tkx<(&'a u8,Stx<T>)>>(g:F){}", null },
        .{ "fn f<T,F:Tkx<(&'static u8,Stx<T>)>>(g:F){}", "E0310" },
        .{ "fn f<T,F:for<'a> Tkx<(u8,Stx<T>)>>(g:F){}", "E0310" },
        .{ "trait Tsk<T>:for<'a> Tkx<&'a Stx<T>>{}", null },
        .{ "trait Tsk<T>:Tkx<Stx<T>>{}", "E0310" },
        .{ "fn f<T,F:for<'a> Fnx<&'a u8,O=(&'a u8,Stx<T>)>>(g:F){}", "E0310" },
        .{ "fn f<T,F:for<'a> Fnx<&'a u8,O=Stx<T>>>(g:F){}", "E0310" },
        .{ "fn f<T,F>(g:F) where for<'a> (&'a u8,Stx<T>):Tkx<u8>{}", null },
        .{ "fn f<'a,'b,I:Itr<Item=&'a Acc<'b>>>(i:&mut I)->Hnx<I::Item>{loop{}}", null },
        .{
            "impl<S:Svx> Svx for Hnx<S> where S::E:'static{type E=u8;} impl<S:Fcx> Fcx for Hsv<S> where S::E:'static{type E=u8;type S=Hnx<S::S>;}",
            null,
        },
        .{
            "impl<S:Svx> Svx for Hnx<S> where S::E:'static{type E=u8;} impl<S:Fcx> Fcx for Hsv<S>{type E=u8;type S=Hnx<S::S>;}",
            "E0310",
        },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items a macro inside a binder is written with the binder's lifetimes" {
    const pre =
        " trait Wlt<'l>{type T:?Sized;} struct Hkt<T:?Sized>(*const T); macro_rules! inn{($($t:tt)*)=>{$($t)*}} macro_rules! hkx{(<$l:lifetime>=>$t:ty)=>{Hkt<dyn for<$l> Wlt<$l,T=$t>>}} ";
    inline for (.{
        .{ "type Rr<T>=hkx!(<'n>=> inn!(&'n T));", null },
        .{ "type Rr<T>=hkx!(<'n>=> inn!(inn!(&'n T)));", null },
        .{ "fn f(x:for<'q> fn(inn!(&'q u8))->inn!(&'q u8)){}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items an impl repeats the lifetime clauses of an associated type" {
    const pre =
        " struct Cu<'t>(&'t u8); struct Db<'d>(&'d u8); struct Ow<T>(T); trait Pl<'t>{} impl<'t> Pl<'t> for Cu<'t>{} impl<'t> Pl<'t> for u8{} trait Mk{} impl Mk for u8{} trait Ls{type X;} impl Ls for u8{type X=u8;} trait Gn{type C<'t> where Self:'t;} trait Gm{type C<'t>:Mk where Self:'t;} trait Gp{type C<'t>:Pl<'t> where Self:'t;} trait Gz{type C<'t>:Ls<X=u8> where Self:'t;} trait Go{type C<'t>:'t where Self:'t;} trait Gd<'d>{type C<'t>:Mk where 'd:'t;} trait Gt{type C<T>:Mk where T:Mk;} trait Gs{type C<'t> where Self:'t; fn g<'t>(&'t self)->Self::C<'t>;} trait Gy{type C<'t>:?Sized where Self:'t;} ";
    inline for (.{
        .{ "impl<'s> Gn for &'s u8{type C<'t>=u8;}", "E0477" },
        .{ "impl<'s> Gm for &'s u8{type C<'t>=u8;}", "E0477" },
        .{ "impl<'s> Gm for &'s u8{type C<'t>=u8 where Self:'t;}", null },
        .{ "impl<'s> Gm for &'s u8{type C<'t>=u8 where 's:'t;}", null },
        .{ "impl<'s> Gp for &'s u8{type C<'t>=Cu<'t>;}", "E0477" },
        .{ "impl<'s> Gd<'s> for u8{type C<'t>=u8;}", "E0478" },
        .{ "impl<'s> Gd<'s> for u8{type C<'t>=u8 where 's:'t;}", null },
        .{ "impl Gm for u8{type C<'t>=u8;}", null },
        .{ "impl<T> Gm for Ow<T>{type C<'t>=u8;}", "E0309" },
        .{ "impl<T> Gm for Ow<T>{type C<'t>=u8 where T:'t;}", null },
        .{ "impl<T:'static> Gm for Ow<T>{type C<'t>=u8;}", null },
        .{ "impl<T:Ls> Gm for (T,T::X){type C<'t>=u8 where Self:'t;}", null },
        .{ "impl<T:Ls> Gm for (T,T::X){type C<'t>=u8 where T:'t,T::X:'t;}", null },
        .{ "trait Hd{type C<'t>=u8 where Self:'t;} impl<'s> Hd for &'s u8{}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items an object has its own traits already, and a foreign function has one symbol" {
    const pre = " trait Kn{} trait Up:Kn{} trait Nn{fn n(&self);} trait Gn<T>{} trait Gp:Gn<u8>{} ";
    inline for (.{
        .{ "impl Kn for dyn Kn{}", "E0371" },
        .{ "impl Kn for dyn Up{}", "E0371" },
        .{ "impl Up for dyn Kn{}", null },
        .{ "impl Nn for dyn Kn{fn n(&self){}}", null },
        .{ "impl Gn<u16> for dyn Gp{}", "E0371" },
        .{ "impl<'a> Kn for &'a dyn Kn{}", null },
        .{ "impl<T:?Sized> Kn for T{}", null },
        .{ "type Aly=dyn Kn; impl Kn for Aly{}", "E0371" },
        .{ "extern \"C\"{fn f<T>();}", "E0044" },
        .{ "extern \"C\"{fn f<const M:usize>();}", "E0044" },
        .{ "extern \"C\"{fn f<'a>(x:&'a u8);}", null },
        .{ "extern \"C\"{fn f(x:impl Kn);}", "E0562" },
        .{ "extern \"C\"{fn f(x:u8,...);}", null },
        .{ "extern \"Rust\"{fn f(x:u8,...);}", "E0045" },
        .{ "extern \"system\"{fn f(x:u8,...);}", null },
        .{ "extern \"efiapi\"{fn f(x:u8,...);}", null },
        .{ "type Fp=fn(u8,...);", null },
        .{ "struct Sp(fn(u8,...));", "E0045" },
        .{ "struct Sp(unsafe extern \"C\" fn(u8,...));", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items what a trait alias says of another type names nothing of its own" {
    const pre =
        " struct Lt<T>(T); trait Kn{} trait Nx{type X;} trait Al<Y>=Kn where Y:Nx; trait Cl=Kn where Self:Nx; trait Dl<Y>=Nx where Y:Nx; ";
    inline for (.{
        .{ "fn f<T:Al<Y>,Y>()->Lt<T::X>{loop{}}", "E0220" },
        .{ "fn f<T:Al<Y>,Y>()->Lt<<Y as Nx>::X>{loop{}}", null },
        .{ "fn f<T:Cl>()->Lt<T::X>{loop{}}", null },
        .{ "fn f<T:Dl<Y>,Y>()->Lt<T::X>{loop{}}", null },
        .{ "fn f(x:&dyn Dl<u8,X=u8>){}", null },
        .{ "fn f(x:&dyn Al<u16>){}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items what a trait alias names meets its bounds" {
    const pre = " trait K{} struct U; struct V; impl K for V{} trait A1<T:K>{} trait A2<T>{} struct Sk<T:K>(T); ";
    inline for (.{
        .{ "trait Both<T>=A1<T>;", "E0277" },
        .{ "trait Both<T:K>=A1<T>;", null },
        .{ "trait Both<T>=A1<T> where T:K;", null },
        .{ "trait Both=A1<U>;", "E0277" },
        .{ "trait Both=A1<V>;", null },
        .{ "trait Both<T>=A2<Sk<T>>;", "E0277" },
        .{ "trait Both=A2<Sk<U>>;", "E0277" },
        .{ "trait Both<T>=A2<T> where Sk<T>:K;", "E0277" },
        .{ "trait Both<T>=Sized where T:A1<T>;", "E0277" },
        .{ "trait Both<T:K>=A1<T>; fn f<X:Both<U>>(){}", "E0277" },
        .{ "trait Both<T:K>=A1<T>; fn f<X:Both<V>>(){}", null },
        .{ "trait Both<T:K>=A1<T>; fn f<T,X:Both<T>>(){}", null },
        .{ "trait Both=A2<[u8]>;", "E0277" },
        .{ "trait Both=where U:K;", "E0277" },
        // Where an alias is assumed, so is all it says. What names no parameter has to be true.
        .{ "trait Both<T:K>=A1<T>; fn f<T,X:Both<T>>(t:Sk<T>){}", null },
        .{ "trait Wh<T>=A2<T> where Al<T>:K; struct Al<T>(T); fn f<X:Wh<u8>>(){}", "E0277" },
        .{ "trait Wh<T>=A2<T> where Al<T>:K; struct Al<T>(T); fn f<T,X:Wh<T>>(){}", null },
        .{ "trait Both<T:K>=A1<T>; struct St<T,X:Both<T>>(T,X);", null },
        .{ "trait Both<T:K>=A1<T>; struct St<T,X:Both<T>>(T,X); fn g<T,X>(s:St<T,X>){}", "E0277" },
        .{ "trait Both<T:K>=A1<T>; trait D{type Y:Both<U>;}", "E0277" },
        .{ "trait Both<T:K>=A1<T>; trait D<T>{type Y:Both<T>;}", "E0277" },
        .{ "trait Both<T:K>=A1<T>; trait Q<T>:Both<T>{}", null },
        .{ "trait Both<T:K>=A1<T>; trait Two<T>=Both<T>;", null },
        .{ "trait Both<T:K>=A1<T>; trait Two<T>=Both<T>; fn f<T,X:Two<T>>(t:Sk<T>){}", null },
        .{ "trait Both<T:K>=A1<T>; trait Two<T>=Both<T>; fn f<X:Two<U>>(){}", "E0277" },
        .{ "trait Both<T:K>=A1<T>; fn f<T>() where for<'a> &'a T:Both<T>{}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

test "rust.items a type written in an item has an end" {
    const pre =
        " trait N{type X;} trait I<T:?Sized>{} trait D{type V<T:D>;} impl<T> D for T{type V<U:D>=U::V<U>;} struct P<T:?Sized>(*const T); ";
    inline for (.{
        .{ "struct S{f:<u8 as D>::V<u8>}", "E0275" },
        .{ "struct S{f:P<<u8 as D>::V<u8>>}", "E0275" },
        .{ "enum S{A(<u8 as D>::V<u8>)}", "E0275" },
        .{ "fn f(x:<u8 as D>::V<u8>){}", "E0275" },
        .{ "trait T{fn f(x:&<u8 as D>::V<u8>);}", "E0275" },
        .{ "impl P<<u8 as D>::V<u8>>{fn g(){}}", "E0275" },
        .{ "fn f<T:I<<u8 as D>::V<u8>>>(){}", "E0275" },
        .{ "struct S<T>{f:P<<T as D>::V<T>>}", "E0275" },
        .{ "fn f<T:N<X=<T as N>::X>>(){}", "E0275" },
        .{ "struct S<T:N<X=<T as N>::X>>(T);", "E0275" },
        .{ "trait Q:N<X=<Self as N>::X>{}", "E0275" },
        .{ "fn f<T:N<X=P<<T as N>::X>>>(){}", "E0275" },
        .{ "impl<T:N<X=<T as N>::X>> P<T>{}", "E0275" },
        .{ "fn f<T:N>() where T::X:N<X=<T::X as N>::X>{}", "E0275" },
        .{ "type Al=<u8 as D>::V<u8>;", null },
        .{ "struct S<T:N>{f:T::X}", null },
        .{ "fn f<A:N<X=B::X>,B:N>(){}", null },
        .{ "fn f<T:N>() where T::X:N<X=<T as N>::X>{}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every row was run through the pinned rustc.
test "rust.items an associated type whose value leads back to itself has none" {
    const pre =
        " trait N{type X;} trait M{type Y:M;} trait D{type X;type Y;} trait E{type X<T>;} struct G<T>(T); struct P<T:?Sized>(*const T); ";
    inline for (.{
        .{ "impl<T> N for G<T>{type X=<G<T> as N>::X;}", "E0275" },
        .{ "impl N for u8{type X=G<<u8 as N>::X>;}", "E0275" },
        .{ "impl N for u8{type X=P<<u8 as N>::X>;}", "E0275" },
        .{ "impl N for u8{type X=fn(<u8 as N>::X);}", "E0275" },
        .{ "impl N for u8{type X=<u16 as N>::X;} impl N for u16{type X=<u8 as N>::X;}", "E0275" },
        .{ "impl N for u8{type X=Z;} type Z=<u8 as N>::X;", "E0275" },
        .{ "impl D for u8{type X=<u8 as D>::Y;type Y=<u8 as D>::X;}", "E0275" },
        .{ "impl E for u8{type X<T>=<u8 as E>::X<u8>;}", "E0275" },
        .{ "impl E for u8{type X<T>=<u8 as E>::X<G<T>>;}", "E0275" },
        .{ "impl<T:M> M for G<T>{type Y=<G<T> as M>::Y;}", "E0275" },
        // It never comes back, and never ends.
        .{ "impl<T> N for G<T>{type X=<G<G<T>> as N>::X;}", "E0275" },
        .{ "impl<T:M> M for G<T>{type Y=<G<T::Y> as M>::Y;}", "E0275" },
        .{ "impl<T:N> N for G<T>{type X=<G<T::X> as N>::X;}", "E0277" },
        .{ "impl<T:N> N for G<T>{type X=<T as N>::X;}", null },
        .{ "impl D for u8{type X=<u8 as D>::Y;type Y=u8;}", null },
        // A field's type is asked for by what uses the struct.
        .{ "struct S(P<<u8 as N>::X>); impl N for u8{type X=S;}", null },
    }) |row| try table(&.{.{ pre ++ row[0], row[1] }});
}

// Every verdict is rustc's, and every code but E0491, which it now calls E0477.
test "rust.items the types that an item names have the lifetimes that they need" {
    const more = "struct Bx<X:?Sized>(*const X); trait It{type Item;} ";
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "struct S<X>{a:fn()->&'static X}", "E0310" },
        .{ "struct S<X>{a:fn(&'static X)}", "E0310" },
        .{ "struct S<'a,X>{a:fn(&'a X)}", null },
        .{ "trait O<X>{} struct S<X>{a:Bx<dyn O<&'static X>>}", "E0310" },
        .{ "struct S<X>{a:for<'b> fn(&'b X)}", null },
        .{ "struct S<'a>{a:for<'b> fn(&'b &'a u8)}", null },
        .{ "struct S<'a>{a:for<'b> fn(&'a &'b u8)}", null },
        .{ "trait W<'t>:'t{} struct S<'a,'b>{a:Bx<dyn W<'a>+'b>}", "E0478" },
        .{ "trait W<'t>:'t{} struct S<'a,'b:'a>{a:Bx<dyn W<'a>+'b>}", null },
        .{ "trait W<'t>:'t{} struct S<'a,'b>{a:Bx<dyn W<'b>+'a>}", "E0478" },
        .{ "trait W<'t>:'t{} struct S<'a,'b:'a>{a:Bx<dyn W<'b>+'a>}", "E0478" },
        .{ "trait W<'t>:'t{} struct S<'a>{a:&'a dyn W<'a>}", null },
        .{ "trait W:'static{} struct S<'a>{a:Bx<dyn W+'a>}", "E0478" },
        .{ "trait W<X:'static>{} struct S<X>{a:Bx<dyn W<X>>}", null },
        .{ "trait W<'a,X:'a>{} struct S<'a,X>{a:Bx<dyn W<'a,X>+'a>}", null },
        .{ "trait W<'a,X:'a>{type O;} struct S<'a,X:W<'a,X>>{a:X::O}", null },
        .{ "trait W<'a>{type O;} impl<'a,T:'a> W<'a> for T{type O=();} struct S<'a,T>{a:<T as W<'a>>::O}", "E0309" },
        .{ "trait W<'a>{type O;} impl<'a,T:'a> W<'a> for T{type O=();} struct S<'a,T:'a>{a:<T as W<'a>>::O}", null },
        .{
            "trait W<'a>{type O;} impl<'a,T:'a> W<'a> for T{type O=();} struct S<'a,T>{a:<T as W<'a>>::O,b:&'a T}",
            null,
        },
        .{ "trait T<'a>{type O;} impl<'a,X> T<'a> for X{type O=&'a X;}", "E0309" },
        .{ "trait T<'a>{type O;} impl<'a,X> T<'a> for &'a X{type O=&'a X;}", null },
        .{ "trait T<'a,'b>{type O;} impl<'a,'b> T<'a,'b> for u8{type O=&'a &'b u8;}", "E0491" },
        .{ "trait T<'a,'b>{type O;} impl<'a,'b:'a> T<'a,'b> for u8{type O=&'a &'b u8;}", null },
        .{ "struct F<'a>(&'a u8); trait T<'a,'b>{type O;} impl<'a,'b> T<'a,'b> for u8{type O=&'a F<'b>;}", "E0491" },
        .{ "struct F<'a,X:'a>(&'a X); trait T<'a>{type O;} impl<'a,X> T<'a> for X{type O=F<'a,X>;}", "E0309" },
        .{ "trait T<'a>{type A;type B=&'a Self::A;}", "E0309" },
        .{ "trait T<'a>{type A:'a;type B=&'a Self::A;}", null },
        .{
            "trait T{type I<'a> where Self:'a;} struct S<'b,X>(&'b mut [X]); impl<'b,X:'b> T for S<'b,X>{type I<'a>=&'a mut X;}",
            "E0477",
        },
        .{
            "trait T{type I<'a> where Self:'a;} struct S<'b,X>(&'b mut [X]); impl<'b,X:'b> T for S<'b,X>{type I<'a>=&'a mut X where Self:'a;}",
            null,
        },
        .{ "trait T{type I<'a>;} impl<X> T for X{type I<'a>=&'a X;}", "E0309" },
        .{ "trait T{type I<'a>;} impl<X:'static> T for X{type I<'a>=&'a X;}", null },
        .{ "trait X{type Y<'a:'static>;} struct C<'a,T:X>{f:T::Y<'a>}", "E0478" },
        .{ "trait X{type Y<'a:'static>;} struct C<T:X>{f:T::Y<'static>}", null },
        .{ "trait X{type Y<'a> where Self:'a;} struct C<'a,T:X>{f:T::Y<'a>}", "E0309" },
        .{ "trait X{type Y<'a> where Self:'a;} struct C<'a,T:X+'a>{f:T::Y<'a>}", null },
        .{
            "struct V<A>(A); trait D{type E;} impl<'a,A> D for V<&'a A>{type E=A;} fn r<'a,T>() where <V<&'a T> as D>::E:Sized{}",
            "E0309",
        },
        .{ "struct Q<'a,T:'a>(&'a T); fn r<'a,T>() where Q<'a,T>:Sized{}", "E0309" },
        .{ "struct Q<'a,T:'a>(&'a T); trait Z{} fn r<'a,T>() where &'a T:Z{}", "E0309" },
        .{ "struct Q<'a,T:'a>(&'a T); trait Z{} fn r<'a,T>(x:&'a T) where &'a T:Z{}", null },
        .{ "trait Z<X:'static>{} fn r<T,U:Z<T>>(){}", "E0310" },
        .{ "trait Z<X:'static>{} fn r<T:'static,U:Z<T>>(){}", null },
        .{ "trait Z{} struct S<'a,T>(&'a T) where &'a T:Z;", null },
        .{ "trait Z{} struct S<'a,T>(T,&'a u8) where &'a T:Z;", "E0309" },
        .{ "trait Z{} impl<'a,T> Z for (T,&'a u8) where &'a T:Sized{}", "E0309" },
        .{ "trait Z{} trait Y<'a>:Sized where &'a Self:Z{}", "E0309" },
        .{ "trait Z{} trait Y<'a>:Sized where &'a Self:Z,Self:'a{}", null },
        .{ "static S:&'static &'static u8=&&1;", null },
        .{ "struct G<'a,'b>{x:&'a &'b u8} fn f<'a,'b>()->G<'a,'b>{loop{}}", null },
        .{ "fn f<'a,'b>()->fn(&'a &'b u8){loop{}}", null },
        .{ "trait T{fn m<'a,'b>()->&'a &'b u8;}", null },
        .{ "fn f<'a,X>(x:fn(&'a X)){}", null },
        .{ "trait T<'a>{type O:Z<&'a Self>;} trait Z<X>{}", "E0309" },
        .{ "trait T<'a>{type O:Z<&'a u8>;} trait Z<X>{}", null },
        .{ "trait Z<X>{} trait T<'a>:Z<&'a Self>{}", "E0309" },
        .{ "trait Z<X:'static>{} trait T<Y>:Z<Y>{}", "E0310" },
        .{ "type Al<'a,X>=&'a X; trait T<'a>{type O;} impl<'a,X> T<'a> for (X,){type O=Al<'a,X>;}", "E0309" },
        .{ "trait P{type V;} trait T{type O;} impl<X:P> T for X{type O=&'static X::V;}", "E0310" },
        .{ "trait P{type V:'static;} trait T{type O;} impl<X:P> T for X{type O=&'static X::V;}", null },
        .{ "struct S<X:?Sized+'static>(X); trait Ob{} struct U<'a>(Bx<S<dyn Ob+'a>>);", "E0477" },
        .{ "struct S<X:'static>(X); impl<X> S<X>{fn m(){}}", null },
        .{ "fn f<'a,'b,T>() where &'a T:'b{}", "E0309" },
        .{ "fn f<'a,T>() where &'a T:'a{}", null },
        .{ "trait X{type O;} struct S<T>{a:<&'static T as X>::O} impl<T> X for &'static T{type O=u8;}", null },
        .{ "trait X{type O;} struct S<T>{a:<&'static T as X>::O} impl<T> X for T{type O=u8;}", null },
        .{ "trait K<'a>{const C:&'a Self;}", "E0309" },
        .{ "struct W<'a,X>(X,&'a u8); impl<'a,X> W<'a,X>{const C:&'a X=loop{};}", "E0309" },
        .{
            "trait Z{type O;} impl<X> Z for X{type O=();} trait T<'a>{type O;} impl<'a,X> T<'a> for X{type O=&'a <X as Z>::O;}",
            null,
        },
        .{ "trait Z{type O;} trait T<'a>{type O;} impl<'a,X:Z> T<'a> for X{type O=&'a X::O;}", "E0309" },
        .{ "trait Z{type O;} trait T<'a>{type O;} impl<'a,X:Z> T<'a> for X where X::O:'a{type O=&'a X::O;}", null },
        .{
            "trait Z{type O;} struct I<'a,X:Z>(&'a X::O); trait T{type O;} impl<'a,X:Z> T for I<'a,X>{type O=&'a X::O;}",
            null,
        },
        .{
            "trait Z{type O;} struct I<'a,X:Z>(&'a X); trait T{type O;} impl<'a,X:Z> T for I<'a,X>{type O=&'a X::O;}",
            null,
        },
        .{ "trait Z<X:'static>{} fn f<T>() where for<'b> &'b T:Z<T>{}", "E0310" },
        .{ "trait Z<'a,X:'a>{} fn f<T>() where for<'b> u8:Z<'b,T>{}", null },
        .{ "trait Z<'a,X:'a>{} fn f<'a,T>() where T:Z<'a,T>{}", "E0309" },
        .{ "trait Z<'a,X:'a>{} fn f<'a,T,U:Z<'a,T>>()->&'a T{loop{}}", null },
        .{ "fn f<'a,T,U:It<Item=&'a T>>(){}", "E0309" },
        .{ "fn f<'a,T,U:It<Item=&'a T>>(u:U)->&'a T{loop{}}", null },
        .{ "struct S<'a,T,U:It<Item=&'a T>>{u:U}", "E0309" },
        .{ "struct S<'a,T,U:It<Item=&'a T>>{u:U,t:&'a T}", null },
        .{ "struct S<U>{u:U} impl<'a,T,U:It<Item=&'a T>> S<U>{fn m(){}}", "E0309" },
        .{ "trait Z{} impl<'a,T,U:It<Item=&'a T>> Z for (U,&'a T){}", null },
        .{ "trait Z{} impl<'a,T,U:It<Item=&'a T>> Z for (U,T){}", "E0309" },
        .{ "trait Z{} impl<'a,T:'a,U:It<Item=&'a T>> Z for (U,T){}", null },
        .{ "fn f<'a,T>(x:impl It<Item=&'a T>){}", "E0309" },
        .{ "trait D<'a>{type O;} impl<'a,T:D<'a>+'a> D<'a> for Bx<T>{type O=&'a T::O;}", null },
        .{ "trait D<'a>{type O:'a;} impl<'a,T:D<'a>> D<'a> for Bx<T>{type O=&'a T::O;}", null },
        .{ "type Al<X>=&'static X; struct S<X>(Al<X>);", "E0310" },
        .{ "union U<X>{a:&'static X}", "E0310" },
        .{ "enum E<X>{A(Bx<&'static X>)}", "E0310" },
    };
    var wrong: usize = 0;
    for (cases) |case| {
        const got = items(try mem.concat(heap.page_allocator, u8, &.{ lang, more, case[0] })) catch |err|
            @errorName(err);
        const right = if (case[1]) |code| got != null and mem.eql(u8, code, got.?) else got == null;
        if (right) continue;
        debug.print("{s}: {s}\n", .{ case[0], got orelse "accepted" });
        wrong += 1;
    }
    try testing.expectEqual(0, wrong);
}
