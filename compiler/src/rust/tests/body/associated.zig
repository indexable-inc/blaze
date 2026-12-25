const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const solver = @import("../../types/solve/root.zig");
const Def = ids.Def;

test "rust.body method forwarding through fields" {
    const std = @import("std");
    const rust = @import("../../mod.zig");
    const t = std.testing;
    const lang = "#[lang=\"sized\"] trait S {} #[lang=\"deref\"] trait D {#[lang=\"deref_target\"] type T;}";
    const qualified =
        "mod m {pub trait A {fn f(&self)->u8;}} struct P; struct Q(P); impl m::A for P{fn f(&self)->u8{0}} ";
    const pin = "struct M; struct P<X>(X); impl<X:?S> D for P<&X>{type T=X;} impl<X:?S> D for P<&mut X>{type T=X;} ";
    const glob =
        "struct M; mod m{pub trait B{fn b(&self){}} pub trait C{fn c(&self){}} impl B for super::M{} impl C for super::M{} pub mod p{pub use super::B as _; pub use super::C as _;}} ";
    const rhs =
        "struct M; trait E<R:?S=Self>{fn e(&self,r:&R);} impl E for M{fn e(&self,r:&M){}} impl E<u8> for M{fn e(&self,r:&u8){}} trait R<X>{fn r(&self)->&X;} impl R<M> for M{fn r(&self)->&M{self}} impl R<u8> for M{fn r(&self)->&u8{loop{}}} ";
    const held = "mod m{pub struct W<X>{v:X} impl<X> super::D for W<X>{type T=X;}} struct Row{v:u8} ";
    const kind = "#[lang=\"discriminant_kind\"] trait K{type Q;} fn a<X>(x:&X)-><X as K>::Q{loop{}} ";
    const fixed =
        "const trait A{fn a(&self);} const trait B:[const] A{fn b(&self);} const fn always<T:const A>(_:&T){} ";
    const cow =
        "struct M; trait O{} impl O for str{} struct Cow<B:?S>(*const B); impl<B:?S+O> D for Cow<B>{type T=B;} trait F<X>{} impl F<&M> for Cow<str>{} impl F<&M> for Cow<u8>{} fn from<'a,B:?S>(m:&'a M)->Cow<B> where Cow<B>:F<&'a M>{loop{}} fn text(_:&str){} fn loose(_:&u8){} ";
    const object =
        "struct W<X:?S>(*const X); impl<X:?S> D for W<X>{type T=X;} trait Shown{fn fmt(&self)->u8;} mod m{pub trait Debug{fn fmt(&self)->u16;}} trait Er:Shown+m::Debug{} impl<X:?S+Shown> Shown for W<X>{fn fmt(&self)->u8{0}} ";
    const copied =
        "trait I{type X;} struct It<'a>(&'a u8); impl<'a> I for It<'a>{type X=&'a u8;} struct C<J>(J); trait P{} impl P for u8{} trait Q{} impl<'a,J,T:'a> I for C<J> where J:I<X=&'a T>,T:P {type X=T;} fn need<J:I>(_:J) where J::X:P{} fn other<J:I>(_:J) where J::X:Q{} ";
    const special =
        "trait A{type X;fn n(&self)->Self::X;} impl<T> A for T{type X=u16; default fn n(&self)->u16{0}} impl A for u8{fn n(&self)->u16{1}} ";
    const wide =
        "#[lang=\"arbitrary_int\"] trait Ai{} trait Shown{fn fmt(&self)->u8;} trait Debug{fn fmt(&self)->u16;} impl<T:Ai> Debug for T{fn fmt(&self)->u16{0}} struct M; impl Shown for M{fn fmt(&self)->u8{0}} fn shown()->impl Shown{M} ";
    const infers =
        "fn id<T>(t:T)->T{t} trait Tw<X=u8>{fn w()->X;} impl Tw for u16{fn w()->u8{1}} impl Tw<u32> for u16{fn w()->u32{1}} ";
    const record = "struct M; struct R<X>{v:X} trait Mk{type O; fn g()->Self::O;} ";
    const held_self =
        "trait Ar{type A;} trait To{fn to(&self)->u8;} struct G; enum Ag{X(u8),Y} impl Ar for G{type A=Ag;} struct H; struct Ah{v:u8} impl Ar for H{type A=Ah;} ";
    const option = "enum O<T>{N,S(T)} type A<T>=O<T>; ";
    const both =
        "struct M; impl M{fn s(&self)->u8{0} fn m(&mut self)->u8{0}} impl<X> [X]{fn s(&self)->u8{0}} impl<X,const N:usize> [X;N]{fn a(&self)->u8{0}} impl u8{fn v(self)->u8{0}} " ++
        "trait T{fn s(&self)->u16{1} fn m(&self)->u16{1} fn a(&self)->u16{1} fn v(&self)->u16{1}} impl T for M{} impl T for [u8]{} impl T for [u8;3]{} impl T for u8{} ";
    var noise: std.ArrayList(u8) = .empty;
    defer noise.deinit(t.allocator);
    for (0..99) |i| {
        try noise.print(t.allocator, "trait N{d}{{fn hit(&self);}} impl N{d} for Y{{fn hit(&self){{}}}} ", .{ i, i });
    }
    const single =
        "struct X; struct Y; trait A{fn hit(&self);} impl A for X{fn hit(&self){}} fn g(x:X){x.hit();x.hit();}";
    try noise.appendSlice(t.allocator, single);
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        .{ single, null },
        .{ noise.items, null },
        .{ copied ++ "fn g(x:C<It<'_>>){need(x)}", null },
        .{ record ++ "type Same<X>=X; fn f()->R<u8>{Same::<R<u8>>{v:1}}", null },
        .{ record ++ "type Same<X>=X; type Two<X>=Same<X>; fn f()->R<u8>{Two::<R<_>>{v:1}}", null },
        .{ record ++ "type Same<X>=X; fn f()->R<u8>{Same::<R<u16>>{v:1}}", .mismatched_types },
        .{ record ++ "type Same<X>=X; fn f(r:R<u8>)->u8{let Same::<R<u8>>{v}=r; v}", null },
        .{ record ++ "type Same<X>=X; fn f(r:R<u8>)->u8{let Same::<R<_>>{v}=r; v}", null },
        .{ record ++ "type Same<X>=X; fn f(r:R<u8>)->u8{let Same::<R<u16>>{v}=r; 0}", .mismatched_types },
        .{ record ++ "fn f(r:R<u8>)->u8{let R::<u8>{v}=r; v}", null },
        .{ record ++ "fn f(r:R<u8>)->u8{let R::<_>{v}=r; v}", null },
        .{ record ++ "fn f(r:R<u8>)->u8{let R::<u16>{v}=r; 0}", .mismatched_types },
        .{ record ++ "fn f(r:R<u8>)->u8{let R::<u8,u8>{v}=r; v}", .wrong_generic_count },
        .{ option ++ "fn f(s:O<u8>)->u8{match s{O::<u8>::S(x)=>x,O::N::<u8> =>0}}", null },
        .{ option ++ "fn f(s:O<u8>)->u8{match s{O::S::<u16>(x)=>0,_=>0}}", .mismatched_types },
        .{ option ++ "fn f(s:O<u8>)->u8{match s{O::<u8>::S::<u8>(x)=>x,_=>0}}", .other },
        .{ option ++ "fn f(s:O<u8>)->u8{match s{A::<u8>::S(x)=>x,_=>0}}", null },
        .{ option ++ "fn f(s:O<u8>)->u8{match s{A::<u16>::S(x)=>0,_=>0}}", .mismatched_types },
        .{ option ++ "fn f(s:O<u8>)->u8{match s{A::<u8>::S::<u8>(x)=>x,_=>0}}", .other },
        .{ option ++ "fn f(s:O<u8>)->u8{match s{A::S::<u8>(x)=>x,_=>0}}", .other },
        .{ option ++ "impl O<u8>{fn f(s:O<u8>)->u8{match s{Self::S::<u8>(x)=>x,_=>0}}}", .other },
        .{ record ++ "impl Mk for M{type O=R<u8>; fn g()->R<u8>{Self::O{v:1}}}", null },
        .{ held_self ++ "impl To for <G as Ar>::A{fn to(&self)->u8{match self{Self::X(x)=>*x,Self::Y=>0}}}", null },
        .{ held_self ++ "impl To for <H as Ar>::A{fn to(&self)->u8{let Self{v}=self; let n=Self{v:1}; n.v}}", null },
        .{ record ++ "impl Mk for M{type O=R<u8>; fn g()->R<u8>{<M as Mk>::O{v:true}}}", .mismatched_types },
        .{
            record ++ "impl Mk for M{type O=R<u8>; fn g()->R<u8>{loop{}}} fn g<X:Mk<O=R<u8>>>()->R<u8>{X::O{v:1}}",
            null,
        },
        .{ wide ++ "fn g()->u8{shown().fmt()}", null },
        .{ wide ++ "fn g(x:u8)->u16{x.fmt()}", .no_method },
        .{ infers ++ "fn g()->u8{id::<>(3)}", null },
        .{ infers ++ "fn g(){let _=<u16 as Tw>::w();}", null },
        .{ infers ++ "fn g()->u32{<u16 as Tw<>>::w()}", .mismatched_types },
        .{ cow ++ "fn g(m:&M){text(&from(m))}", null },
        .{ cow ++ "fn g(m:&M){loose(&from(m))}", .unsatisfied_bound },
        .{ object ++ "fn g(b:&W<dyn Er>)->u8{b.fmt()}", null },
        .{ object ++ "fn g(b:&dyn Er)->u8{b.fmt()}", .ambiguous_method },
        .{ fixed ++ "const fn g<T:[const] B>(x:&T){x.a();x.b();A::a(x)}", null },
        .{ fixed ++ "const fn g<T:B>(x:&T){x.a()}", .not_const },
        .{ fixed ++ "const fn g<T:[const] B>(x:&T){always(x)}", .unsatisfied_bound },
        .{ fixed ++ "fn g<T:const B>(x:&T){always(x)}", null },
        .{ fixed ++ "fn g<T:B>(x:&T){x.a()}", null },
        // A constant inside a constant still knows the function's bounds.
        .{ fixed ++ "fn g<T:const B>(x:&T){const{const{const fn h<U:B>()->u8{0} h::<T>()}};}", null },
        .{ fixed ++ "fn g<T>(x:&T){const{const{const fn h<U:B>()->u8{0} h::<T>()}};}", .unsatisfied_bound },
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
        .{
            "struct P;impl P{fn read(&self)->u8{0}} struct Q;trait A{type X;} fn g<T:A<X=Q>>(x:&T::X)->u8{x.read()}",
            .no_method,
        },
        .{ "struct P;impl P{fn read(&self)->u8{0}} struct W;impl D for W{type T=P;} fn g(x:W)->u8{x.read()}", null },
        .{ "struct P;impl P{fn read(&self)->u8{0}} struct W;fn g(x:W)->u8{x.read()}", .no_method },
        .{ "trait A<V>{type E;fn make(x:V)->Self::E;} fn g<V,U:A<V>>(x:V)->U::E{U::make(x)}", null },
        .{ "trait A<V>{type E;fn make(x:V)->Self::E;} fn g<V,U:A<V>>(x:V)->u8{U::make(x)}", .mismatched_types },
        .{
            "trait A{fn pick(self,v:Self)->Self;} impl A for u8{fn pick(self,v:u8)->u8{v}} impl A for u32{fn pick(self,v:u32)->u32{v}} fn g(v:u8)->u8{let x=1;x.pick(v)}",
            null,
        },
        .{
            "trait A{fn pick(self,v:Self)->Self;} impl A for f32{fn pick(self,v:f32)->f32{v}} fn g(v:f32){let x=1.0;let _=x.pick(v);}",
            null,
        },
        .{
            "trait A{fn pick(self,v:Self)->Self;} impl A for f32{fn pick(self,v:f32)->f32{v}} fn g(v:u8)->u8{let x=1;x.pick(v)}",
            .no_method,
        },
        // A method whose result cannot be is passed over, as `Either::iter` is; any other bound that fails is an error.
        .{
            "struct No;struct V<T>(T);trait P{type X;} struct In;impl In{fn m(&self)->u8{0}} struct O<T>(T);impl<T> D for O<T>{type T=In;} impl<T> O<T>{fn m(&self)->V<T::X> where T:P{loop{}}} fn g(x:&O<No>)->u8{x.m()}",
            null,
        },
        .{
            "struct No;struct V<T>(T);trait P{type X;} struct In;impl In{fn m(&self)->u8{0}} struct O<T>(T);impl<T> D for O<T>{type T=In;} impl<T> O<T>{fn m(&self)->V<T::X> where T:P{loop{}}} impl P for No{type X=u8;} fn g(x:&O<No>)->u8{x.m()}",
            .mismatched_types,
        },
        .{
            "struct No;struct V<T>(T);trait P{type X;} struct In;impl In{fn m(&self)->u8{0}} struct O<T>(T);impl<T> D for O<T>{type T=In;} impl<T> O<T>{fn m(&self)->V<T::X> where T:P{loop{}}} fn g<T:P>(x:&O<T>)->V<T::X>{x.m()}",
            null,
        },
        .{
            "struct No;struct V<T>(T);trait P{type X;} struct In;impl In{fn m(&self)->u8{0}} struct O<T>(T);impl<T> D for O<T>{type T=In;} impl<T> O<T>{fn m(&self)->u8 where T:P{0}} fn g(x:&O<No>)->u8{x.m()}",
            .unsatisfied_bound,
        },
        // What an opaque type's associated type yields is what its own bound says: zip loops over one so.
        .{
            "trait I{type X; fn n(&mut self)->Self::X;} trait E{type X; type J:I<X=Self::X>; fn i(self)->Self::J;} impl I for u8{type X=(u8,u16); fn n(&mut self)->(u8,u16){(1,2)}} impl<T:I> E for T{type X=T::X; type J=T; fn i(self)->T{self}} fn o()->impl E<X=(u8,u16)>{1u8} fn g()->u8{let mut j=o().i(); let (a,b)=j.n(); a}",
            null,
        },
        .{
            "trait I{type X; fn n(&mut self)->Self::X;} trait E{type X; type J:I<X=Self::X>; fn i(self)->Self::J;} impl I for u8{type X=(u8,u16); fn n(&mut self)->(u8,u16){(1,2)}} impl<T:I> E for T{type X=T::X; type J=T; fn i(self)->T{self}} fn o()->impl E<X=(u8,u16)>{1u8} fn g()->u8{let mut j=o().i(); let (a,b)=j.n(); b}",
            .mismatched_types,
        },
        .{
            "trait I{type X; fn n(&mut self)->Self::X;} trait E{type X; type J:I<X=Self::X>; fn i(self)->Self::J;} impl I for u8{type X=(u8,u16); fn n(&mut self)->(u8,u16){(1,2)}} impl<T:I> E for T{type X=T::X; type J=T; fn i(self)->T{self}} fn o()->impl E<X=(u8,u16)>{1u8} fn g<R:M>(r:R)->u8{let mut j=o().i(); let (a,b)=j.n(); a} trait M{}",
            null,
        },
        // A bound on what another bound says is a parameter: borsh reads `Box<T>` so.
        .{ "trait A{type X;} trait B{fn b()->u8;} fn g<T:A<X=U>,U>()->u8 where T::X:B{T::X::b()}", null },
        .{ "trait A{type X;} trait B{fn b()->u8;} fn g<T:A<X=U>,U>()->u8 where T::X:B{U::b()}", null },
        .{ "trait A{type X;} trait B{fn b(&self)->u8;} fn g<T:A<X=U>,U>(u:U)->u8 where T::X:B{u.b()}", null },
        .{ "trait A{type X;} trait B{fn b()->u8;} fn g<T:A<X=U>,U:B>()->u8{T::X::b()}", null },
        .{ "trait A{type X;} trait B{fn b()->u8;} fn g<T:A<X=U>,U,V:A>()->u8 where V::X:B{T::X::b()}", .no_method },
        .{ "trait A{const V:Self;} fn g<T:A>()->T{T::V}", null },
        .{ "trait A{const V:Self;} fn g<T>()->T{T::V}", .no_method },
        .{
            "struct X; trait A{fn hit(&self);} trait B{fn hit(&self);} impl A for X{fn hit(&self){}} impl B for X{fn hit(&self){}} fn g(x:X){x.hit()}",
            .ambiguous_method,
        },
        .{
            "trait A{fn f(self)->usize where Self:S;} struct W<I>{it:I} impl<I:A> A for W<I>{fn f(self)->usize{self.it.f()}}",
            null,
        },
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
        .{
            "trait B{fn b(&self);} mod m{pub trait O{fn b(&self);}} trait A{type X:B+m::O;} fn g<T:A>(x:&T::X){x.b()}",
            null,
        },
        .{
            pin ++
                "impl M{fn r(self:P<&Self>){} fn w(self:P<&mut Self>){} fn f(self:P<&Self>){self.r()} fn h(self:P<&mut Self>){self.w()}}",
            null,
        },
        .{ pin ++ "impl M{fn w(self:P<&mut Self>){} fn f(self:P<&Self>){self.w()}}", .no_method },
        .{ pin ++ "impl M{fn r(self:P<&Self>){}} fn f(x:M){x.r()}", .no_method },
        .{ pin ++ "impl M{fn r(self:&P<&Self>)->u8{0}} fn f(x:P<&M>)->u8{x.r()}", null },
        .{
            pin ++
                "impl M{fn r(self:P<&Self>)->u8{0}} trait V{fn r(self)->bool;} impl V for P<&M>{fn r(self)->bool{true}} fn f(x:P<&M>)->u8{x.r()}",
            null,
        },
        .{ pin ++ "mod m{pub trait Q{fn q(self:super::P<&mut Self>);}} fn f<X:m::Q>(x:P<&mut X>){x.q()}", null },
        .{ "trait B{const N:u8;} trait A{type X;} fn g<T:A>()->u8{T::X::N}", .no_method },
        .{
            "trait B{const N:u8;} trait C{type Y:B;} trait A{type X:C;} fn g<T:A>()->u8{T::X::Y::N}",
            .ambiguous_member_type,
        },
        .{ "trait B{const N:u8;} trait C{type Y:B;} trait A{type X:C;} fn g<T:A>()->u8{<T::X as C>::Y::N}", null },
        .{
            "trait A{type X;fn a()->u8;} struct W;impl W{const N:u8=0;} impl A for W{type X=W;fn a()->u8{Self::X::N}}",
            null,
        },
        .{
            "trait A{type X;fn a()->u8;} struct W;impl W{const N:u8=0;} impl A for W{type X=W;fn a()->u8{<Self>::X::N}}",
            null,
        },
        .{ "trait A{type X;} struct W;impl W{const N:u8=0;} impl A for W{type X=W;} fn g()->u8{<W as A>::X::N}", null },
        .{
            "trait A{type X;} struct W;impl W{const N:u8=0;} impl A for W{type X=u8;} fn g()->u8{<W as A>::X::N}",
            .no_method,
        },
        .{
            "trait A{type X;} struct W;impl W{const N:u8=0;} impl A for u8{type X=W;} fn g()->u8{<<u8 as A>::X>::N}",
            null,
        },
        .{
            "trait A<V>{fn a(&self,v:V);} impl A<u8> for u32{fn a(&self,v:u8){}} impl A<bool> for u32{fn a(&self,v:bool){}} fn g(x:&u32){A::<u8>::a(x,1)}",
            null,
        },
        .{
            "trait A<V>{fn a(&self,v:V);} impl A<u8> for u32{fn a(&self,v:u8){}} impl A<bool> for u32{fn a(&self,v:bool){}} fn g(x:&u32,y:u8){A::<bool>::a(x,y)}",
            .mismatched_types,
        },
        .{ "trait A{type X;const V:Self::X;} impl A for u8{type X=u8;const V:Self::X=1;} fn g()->u8{u8::V&1}", null },
        .{
            "trait A{type X;const V:Self::X;} impl A for u8{type X=bool;const V:Self::X=true;} fn g()->u8{u8::V&1}",
            .mismatched_types,
        },
        .{
            "trait A{type X;fn n(&self)->Self::X;} impl<Y> A for &Y{type X=(Y,u8);fn n(&self)->(Y,u8){loop{}}} fn g(x:&u8)->u8{let (a,b)=A::n(&x);a&b}",
            null,
        },
        .{
            "trait A{type X;fn n(&self)->Self::X;} impl A for u8{type X=&'static (u8,bool);fn n(&self)->Self::X{loop{}}} fn g(x:u8)->bool{let (_,b)=A::n(&x);*b}",
            null,
        },
        .{
            "trait A{type X;fn n(&self)->Self::X;} impl A for u8{type X=(u8,);fn n(&self)->Self::X{loop{}}} fn g(x:u8){let (_,_)=A::n(&x);}",
            .mismatched_types,
        },
        .{
            "struct M; trait A{fn a(&self);} impl A for M{fn a(&self){}} fn g(x:&M){trait B{fn b(&self);} impl B for M{fn b(&self){}} x.b();M::b(x);x.a()}",
            null,
        },
        .{
            "struct M; mod m{pub trait B{fn b(&self);} impl B for super::M{fn b(&self){}}} fn g(x:&M){{use m::B;x.b();} x.b()}",
            .no_method,
        },
        .{
            "struct M; mod m{pub trait B{fn b(&self);} impl B for super::M{fn b(&self){}}} fn g(x:&M){{use m::B;{x.b()}} {use m::B as _;x.b()}}",
            null,
        },
        .{ glob ++ "use m::p::*; fn g(x:&M){x.b();x.c()}", null },
        .{ glob ++ "use m::B as _; fn g(x:&M){x.b();x.c()}", .no_method },
        .{ "struct M; fn g(x:&M){struct G{a:u8} impl G{fn n(&self)->u8{self.a}} let g=G{a:1};g.n();}", null },
        .{ "struct M; fn g(x:&M){mod q{pub struct G{a:u8}} let g=q::G{a:1};}", .private_member },
        .{ "mod q{pub union G{pub a:u8,b:u8}} fn g(){let g=q::G{a:1};}", null },
        .{ "mod q{pub union G{pub a:u8,b:u8}} fn g(){let g=q::G{b:1};}", .private_member },
        .{ held ++ "fn g(x:m::W<Row>)->u8{x.v}", null },
        .{ held ++ "fn g(x:m::W<u8>)->u8{x.v}", .private },
        .{ held ++ "fn g(x:m::W<Row>)->u8{x.w}", .no_field },
        .{ "fn g()->usize{builtin # offset_of(R,c)} struct R{a:u8}", .no_field },
        .{ "fn g()->usize{builtin # offset_of((u8,u8),2)}", .no_field },
        .{ rhs ++ "fn g(x:&M,y:&M){<M as E>::e(x,y.r())}", null },
        .{ rhs ++ "fn g(x:&M,y:&u8){<M as E>::e(x,y)}", .mismatched_types },
        .{ rhs ++ "fn g(x:&M,y:&u8){E::e(x,y)}", null },
        .{ kind ++ "fn g<X>(x:&X)-><X as K>::Q{a(x)}", null },
        .{ kind ++ "fn g<X,Y>(x:&X)-><Y as K>::Q{a(x)}", .mismatched_types },
        .{ qualified ++ "impl m::A for Q {fn f(&self)->u8{self.0.f()}}", null },
        .{ qualified ++ "fn g(x:Q)->u8{x.0.f()}", .no_method },
        .{ qualified ++ "impl m::A for Q {fn f(&self)->u8{fn inner(x:&P)->u8{x.f()} inner(&self.0)}}", null },
        .{ qualified ++ "impl Q {fn f(&self)->u8{fn inner(x:&P)->u8{x.f()} inner(&self.0)}}", .no_method },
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
        const names = try rust.names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = "lib.rs",
            .read = fixture.read,
            .edition = .rust2024,
        });
        try t.expectEqual(0, names.faults().len);
        var db = try rust.items.Database(rust.names.Crate).init(
            a,
            symbols,
            ts.global,
            &.{&names},
            &.{names.rows.len},
            1,
            &rust.mono.above,
        );
        var q = db.worker(a, 0);
        try q.buildIndex();
        const roots = names.children(names.table.root);
        var d: Def = .none;
        for (roots) |root| {
            if (q.kind(root) == .fn_) d = root;
            if (q.kind(root) == .impl) {
                for (q.children(root)) |child| {
                    if (q.kind(child) == .assoc_fn) d = child;
                }
            }
        }
        try t.expect(d != Def.none);
        // A function of this name inside the last one is the case.
        for (names.children(d)) |scope| {
            for (names.children(scope)) |item| {
                if (std.mem.eql(u8, symbols.get(q.name(item)), "inner")) d = item;
            }
        }
        const b = try rust.body.lower(a, &names, d, symbols);
        var cache: solver.Cache = .{};
        const result = rust.body.checkCached(a, ts, &q, &b, &cache) catch |err| {
            std.debug.print("{s} {t}\n", .{ case[0], err });
            failed = true;
            continue;
        };
        if (index < 2) try t.expectEqual(1, cache.evaluations.load(.monotonic));
        if (result.faults.len != @intFromBool(case[1] != null) or
            (case[1] != null and result.faults[0].code != case[1].?))
        {
            std.debug.print("{s} {any}\n", .{ case[0], result.faults });
            failed = true;
        }
    }
    try t.expect(!failed);
}

test "rust.body method search leaves a gated item for last" {
    const std = @import("std");
    const across = @import("../solve.zig").across;
    const dep =
        "#[lang=\"sized\"] pub trait Z{} #[stable(feature=\"s\",since=\"1\")] pub struct M; #[unstable(feature=\"gate\",issue=\"none\")] impl M{pub fn a(&self)->u8{0} pub fn u(&self)->u8{0} #[stable(feature=\"s\",since=\"1\")] pub fn s(&self)->u8{0}} " ++
        "pub trait S{#[unstable(feature=\"gate\",issue=\"none\")] fn b(&self)->u8{2}} impl S for M{}";
    const mine =
        " use dep::{M,S}; trait T{fn a(&self)->u16;fn b(&self)->u16;fn s(&self)->u16;} impl T for M{fn a(&self)->u16{1} fn b(&self)->u16{1} fn s(&self)->u16{1}} trait W{fn u(self)->u16;} impl W for &&M{fn u(self)->u16{1}}";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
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

test "rust.body a method of a primitive exists where its crate is linked" {
    const beside = @import("../solve.zig").beside;
    const dep = "#![rustc_coherence_is_core] #[lang=\"sized\"] pub trait Z{} impl u8{pub fn away(&self)->u8{0}}";
    try @import("std").testing.expectEqual(null, try beside(dep, "fn g(x:u8)->u8{x.away()} extern crate dep;"));
    try @import("std").testing.expectEqual(.no_method, try beside(dep, "fn g(x:u8)->u8{x.away()}"));
}
