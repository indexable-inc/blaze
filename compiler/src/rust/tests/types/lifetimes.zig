//! Lifetimes inside trait and projection predicates and in a call's result, against rustc's verdicts.
//! The solver ignores lifetimes and owes them to `flow`; losing one anywhere on the way accepts a `broken` row.
const std = @import("std");
const solve = @import("../solve.zig");
const testing = std.testing;

const decl =
    \\#[lang="sized"] trait Sized{}
    \\#[lang="drop"] trait Drop{fn drop(&mut self);}
    \\#[lang="destruct"] trait Destruct{}
    \\#[lang="tuple_trait"] trait Tuple{}
    \\#[lang="copy"] trait Copy{} impl<T:?Sized> Copy for &T{}
    \\#[lang="deref"] trait Deref{#[lang="deref_target"] type Target:?Sized; fn deref(&self)->&Self::Target;}
    \\#[lang="add"] trait Add<R>{type Output; fn add(self,r:R)->Self::Output;}
    \\#[lang="unsize"] trait Unsize<T:?Sized>{}
    \\#[lang="coerce_unsized"] trait CoerceUnsized<T:?Sized>{} impl<'a,'b:'a,T:?Sized+Unsize<U>,U:?Sized> CoerceUnsized<&'a U> for &'b T{}
    \\#[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang="fn_once_output"] type Output;}
    \\#[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{}
    \\#[lang="fn"] #[rustc_paren_sugar] trait Fn<A>:FnMut<A>{}
    \\trait Get{type X;fn get(self)->Self::X;} impl<'a> Get for &'a u8{type X=&'a u8;fn get(self)->&'a u8{self}}
    \\trait From<T>{fn from(t:T)->Self;} struct W<'a>(&'a u8); impl<'a> From<&'a u8> for W<'a>{fn from(t:&'a u8)->W<'a>{W(t)}}
    \\trait Same<T>{fn same(self,t:T);} impl<T> Same<T> for T{fn same(self,t:T){}}
    \\trait Pair<T>{fn pair(self,t:T);} impl<'a> Pair<&'a u8> for &'a u8{fn pair(self,t:&'a u8){}}
    \\struct Own<T>(T); trait Say{fn say(self);} impl<T:Get<X=&'static u8>> Say for Own<T>{fn say(self){}}
    \\fn need<T:Get<X=&'static u8>>(_:T){} fn from<T:From<&'static u8>>(_:T){} fn same<T:Same<U>,U>(_:T,_:U){} fn pair<T:Pair<U>,U>(_:T,_:U){} fn say<T:Say>(_:T){} fn stat<T:Same<&'static u8>>(_:T){}
    \\fn link<'a,T:Get<X=&'a u8>>(t:T,x:&'a u8)->&'a u8{x}
    \\impl<T:Get<X=&'static u8>> Own<T>{fn inh(self){} fn new(t:T)->Own<T>{Own(t)}} struct Wf<T:Get<X=&'static u8>>(T); struct Rf<T:Get<X=&'static u8>>{t:T}
    \\fn mk<T>()->Own<T>{loop{}} fn wf<T:Get<X=&'static u8>>()->Own<T>{loop{}}
    \\impl Deref for Own<&'static u8>{type Target=u8;fn deref(&self)->&u8{self.0}} struct Ad<T>(T); impl Add<&'static u8> for Ad<u8>{type Output=u8;fn add(self,r:&'static u8)->u8{1}} impl<T:Get<X=&'static u8>> Add<u8> for Ad<T>{type Output=u8;fn add(self,r:u8)->u8{1}}
    \\trait Obj{fn go(&self){}} impl<T:Get<X=&'static u8>> Obj for Ad<T>{} fn call<F:Fn()->&'static u8>(f:F){} fn arg<F:Fn(&'static u8)>(f:F){} fn hr<F:Fn(&u8)->&u8>(f:F){}
    \\struct Mix<T:Get>(T::X); fn cl<'a,F:Fn()->&'a u8>(f:F,x:&'a u8){}
;
const sound = [_][]const u8{
    // Only the impl's own bound says what `I::X` is.
    "impl<I,T,E> It for H<'_,I,E> where I:It<Item=R<T,E>>{type Item=T; fn next(&mut self)->Op<Self::Item>{let item=self.1.next(); self.g(item)}} trait It{type Item; fn next(&mut self)->Op<Self::Item>;} enum Op<T>{S(T),N} struct R<T,E>(T,E); struct H<'a,I,E:'a>(&'a mut E,I); impl<I,E> H<'_,I,E>{fn g<T>(&mut self,x:Op<R<T,E>>)->Op<T>{loop{}}}",
    "fn f(x:&'static u8){need(x)}",
    "fn f(x:&'static u8){let y=W(x); from(y)}",
    "fn f(x:&'static u8){stat(x)}",
    "fn f(x:&'static u8){say(Own(x))}",
    "fn f(x:&'static u8){Own(x).say()}",
    "fn f(x:&'static u8){Own(x).inh()}",
    "fn f(x:&'static u8){let y=Wf(x);}",
    "fn f(x:&'static u8){let y=Rf{t:x};}",
    "fn f<'a>(x:&'a u8,y:&'a u8)->W<'a>{From::from(y)}",
    "fn f<T:From<&'static u8>>(x:&'static u8)->T{T::from(x)}",
    "fn f<'a,T:Get<X=&'a u8>>(x:T)->&'a u8{x.get()}",
    "fn f<T:Get<X=&'static u8>>(x:T){need(x)}",
    "fn f<'a,T>(x:T)->&'a T{loop{}}",
    "fn f<'a,T:'a>(x:T)->&'a T{loop{}}",
    "fn f<'a>(x:&'a u8)->&'static &'a u8{loop{}}",
    "fn f<T:'static>(x:T){let y=stt::<T>();} fn stt<T>()->&'static T{loop{}}",
    "fn f(x:Own<&'static u8>)->u8{*x}",
    "fn f(x:&'static u8)->u8{Ad(1u8)+x}",
    "fn f(x:&'static u8)->u8{Ad(x)+1u8}",
    "fn f(x:&'static u8){let a=Ad(x); let b:&dyn Obj=&a;}",
    "fn f<F:Fn()->&'static u8>(g:F){call(g)}",
    "fn f<F:Fn(&u8)>(g:F){arg(g)}",
    "fn f<F:Fn(&u8)->&u8>(g:F){hr(g)}",
    "fn f<T:Sub<'static>>(x:T){need(x)} trait Sub<'a>:Get<X=&'a u8>{}",
    "fn f(x:&'static u8){let y=stu(x);} fn stu<T>(x:T)->&'static T{loop{}}",
    "fn f(x:&'static u8){prs(x)} fn prs<T:Pair<&'static u8>>(_:T){}",
    "fn f<'a,'b>(x:&'a u8,y:&'b u8){inv(&mut {x},&mut {y})} fn inv<A:Pair<B>,B>(_:&mut A,_:&mut B){}",
    "fn f<'a>(x:&'a u8,y:&'a u8)->&'a u8{lk(x,y)} trait Lk<'a,'b>{} impl<'a> Lk<'a,'a> for u8{} fn lk<'a,'b>(x:&'a u8,y:&'b u8)->&'a u8 where u8:Lk<'a,'b>{loop{}}",
    "fn f<'a>(x:&'a u8)->&'a u8{lk(x)} trait Lk<'a,'b>{} impl<'a> Lk<'a,'a> for u8{} fn lk<'a,'b>(x:&'a u8)->&'b u8 where u8:Lk<'a,'b>{loop{}}",
    "fn f<T:'static>(x:&'static T) where for<'b> &'b T:Mb,<&'static T as Mb>::X:Sized{let y:<&'static T as Mb>::X=loop{};} trait Mb{type X:?Sized;}",
    "fn f(x:&'static u8){sup(x)} trait Sp<'a>:'a{} fn sup<'s>(x:&'s u8) where dyn for<'x> Sp<'x>+'s:Sp<'static>{}",
    "fn f<'a,P:Pt>(p:P,x:Op<&'a u8>)->Op<&'a u8> where for<'b> P::S<'b>:Copy{let y=x; x} trait Pt{type S<'a>;} enum Op<T>{A(T),B} impl<T:Copy> Copy for Op<T>{}",
    "fn f<'a>(x:&'a u8,e:Op<<&'a u8 as Cv<&'a u8>>::E>)->Op<<&'a u8 as Cv<&'a u8>>::E>{let y=e; e} trait Cv<T>{type E;} impl<'a> Cv<&'a u8> for &'a u8{type E=u8;} enum Op<T>{A(T),B} impl<T:Copy> Copy for Op<T>{}",
    "impl<'a,T,const N:usize> Aw<'a,T,N>{fn nth(self)->Op<<Aw<'a,T,N> as It>::I>{lst(self)}} fn lst<J:It>(j:J)->Op<J::I>{loop{}} struct Aw<'a,T:'a,const N:usize>{v:&'a [T]} trait It{type I;} impl<'a,T,const N:usize> It for Aw<'a,T,N>{type I=&'a [T;N];} enum Op<T>{A(T),B}",
    "fn f<'a,T>(x:Pu<T>)->Bu<'a,T>{Bu{b:mk7(x)}} struct Bu<'a,T>{b:&'a T} struct Pu<T>(*const T); fn mk7<'a,T>(x:Pu<T>)->&'a T{loop{}}",
};
const broken = [_][]const u8{
    // The body erases both sides, so only flow can tell them apart.
    "fn f(){let y:&dyn Fn(&u8)=&st;} fn st(x:&'static u8){}",
    "fn f(x:&u8){need(x)}",
    "fn f(x:&u8){let y=W(x); from(y)}",
    "fn f(x:&u8){stat(x)}",
    "fn f(x:&u8){say(Own(x))}",
    "fn f(x:&u8){Own(x).say()}",
    "fn f(x:&u8){Own(x).inh()}",
    "fn f(x:&u8){let y=Own::new(x);}",
    "fn f(x:&u8){let y=Wf(x);}",
    "fn f(x:&u8){let y=Rf{t:x};}",
    "fn f<'a>(x:&'a u8){let y:Own<Wf<&'a u8>>=mk();}",
    "fn f<'a>(x:&'a u8){let g=need::<&'a u8>;}",
    "fn f<'a>(x:&'a u8){let g:fn(&'a u8)=need;}",
    "fn f<'a,'b>(x:&'a u8,y:&'b u8){let z=<W<'a> as From<&'b u8>>::from(y);}",
    "fn f<'a,'b>(x:&'a u8,y:&'b u8)->W<'a>{From::from(y)}",
    "fn f<'a,'b>(x:&'a u8,y:&'b u8)->&'a u8{link(x,y)}",
    "fn f<T:From<&'static u8>>(x:&u8)->T{T::from(x)}",
    "fn f<'a,T:Get<X=&'a u8>>(x:T)->&'static u8{x.get()}",
    "fn f<'a,T:Get<X=&'a u8>>(x:T){need(x)}",
    "fn f<'a>(x:&'a u8)->impl Get<X=&'static u8>{x}",
    "fn f<'a>(x:&'a u8)->impl Same<&'static u8>{x}",
    "fn f<'a>(x:Own<&'a u8>)->impl Say{x}",
    "fn f<T>(x:T){let y=stt::<T>();} fn stt<T>()->&'static T{loop{}}",
    "fn f(x:Own<&u8>)->u8{*x}",
    "fn f(x:&u8)->u8{Ad(1u8)+x}",
    "fn f(x:&u8)->u8{Ad(x)+1u8}",
    "fn f(x:&u8){let a=Ad(x); let b:&dyn Obj=&a;}",
    "fn f(x:&u8){call(||x)}",
    "fn f<'a,F:Fn()->&'a u8>(g:F){call(g)}",
    "fn f(x:&u8){let g=||need(x);}",
    "fn f<F:Fn(&'static u8)>(g:F,x:&u8){g(x)}",
    "fn f<'a,F:Fn(&'a u8)>(g:F){arg(g)}",
    "fn f<F:Fn(&'static u8)>(g:F){hr2(g)} fn hr2<F:Fn(&u8)>(f:F){}",
    "fn f<'a,F:Fn(&'a u8)->&'a u8>(g:F){hr(g)}",
    "fn f<'a,F:Fn(&u8)->&'a u8>(g:F,x:&'a u8){hr(g)}",
    "fn f<'a>(x:&'a u8,g:&dyn Fn(&'static u8)){g(x)}",
    "fn f<'a,T:Get<X=&'a u8>>(t:T,x:&'a u8){let z:&'static u8=t.get();}",
    "fn f<'a,T:Same<&'a u8>>(x:T){stat(x)}",
    "fn f<'a,T:Say2<Y=&'a u8>+Get<X=&'a u8>>(x:T){need(x)} trait Say2{type Y;}",
    "fn f<'a,T:Sub<'a>>(x:T){need(x)} trait Sub<'a>:Get<X=&'a u8>{}",
    "fn f<'a>(x:&'a u8)->Mix<&'a u8>{Mix::<&'static u8>(x)}",
    "fn f<'a,T:Get<X=&'a u8>>(x:T)->Wf<T>{Wf(x)}",
    "fn f<T>(x:&T){let y=stu(x);} fn stu<T>(x:&T)->&'static T{loop{}}",
    "fn f<'a>(x:&'a u8){let y=stu(x);} fn stu<T>(x:T)->&'static T{loop{}}",
    "fn f<'a>(x:&'a u8){let y=bd(x);} struct Bs<T:'static>(T); fn bd<T>(x:T)->Bs<T>{loop{}}",
    "fn f<'a>(x:&'a u8){x.pro();} trait Pro{fn pro(self)->&'static Self where Self:Sized{loop{}}} impl<'a> Pro for &'a u8{}",
    "fn f<'a>(x:&'a u8,y:&'static u8){let z=[mk2(x)];} fn mk2<'a,T>(x:&'a T)->&'static &'a T{loop{}}",
    "fn f(x:&u8){prs(x)} fn prs<T:Pair<&'static u8>>(_:T){}",
    "fn f<'a,'b>(x:&'a u8,y:&'b u8)->&'a u8{lk(x,y)} trait Lk<'a,'b>{} impl<'a> Lk<'a,'a> for u8{} fn lk<'a,'b>(x:&'a u8,y:&'b u8)->&'a u8 where u8:Lk<'a,'b>{loop{}}",
    "fn f<'a>(x:&'a u8)->&'static u8{lk(x)} trait Lk<'a,'b>{} impl<'a> Lk<'a,'a> for u8{} fn lk<'a,'b>(x:&'a u8)->&'b u8 where u8:Lk<'a,'b>{loop{}}",
    "fn f<'a,T:'static>(x:&'a T) where for<'b> &'b T:Mb,<&'static T as Mb>::X:Sized{let y:<&'a T as Mb>::X=loop{};} trait Mb{type X:?Sized;}",
    "fn f(x:&u8){sup(x)} trait Sp<'a>:'a{} fn sup<'s>(x:&'s u8) where dyn for<'x> Sp<'x>+'s:Sp<'static>{}",
    "fn f<'a,T>(x:Pu<T>,z:Nu<'a,T>)->Nu<'a,T>{un(mk7(x),z)} struct Nu<'a,T>{b:*const T,c:&'a u8} fn un<'a,T>(r:&'a T,z:Nu<'a,T>)->Nu<'a,T>{z} struct Pu<T>(*const T); fn mk7<'a,T>(x:Pu<T>)->&'a T{loop{}}",
    "fn f<T>(x:Cu<'_,T>){let z=mk5(x);} struct Cu<'a,T>{c:&'a T} fn mk5<T>(x:Cu<'_,T>)->&'static T{loop{}}",
};

fn verdict(row: []const u8) !bool {
    const text = try std.mem.concat(testing.allocator, u8, &.{ row, "\n", decl });
    defer testing.allocator.free(text);
    if (try solve.check(text) != null) return false;
    return solve.accepts(text);
}

test "rust.body a lifetime that a predicate needs is proved" {
    for (sound) |row| {
        errdefer std.debug.print("{s}\n", .{row});
        try testing.expect(try verdict(row));
    }
}

test "rust.body a lifetime that a predicate needs and lacks is never accepted" {
    for (broken) |row| {
        errdefer std.debug.print("{s}\n", .{row});
        // A named gap also refuses.
        try testing.expect(!(verdict(row) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => false,
        }));
    }
}

test "rust.body choosing the only impl owes the lifetimes that its header compares" {
    // Reading `y.0` needs the impl's header while its condition on `V` is still open.
    const tail =
        "{let y=any(); tw(x,y); let z=y.0; byte(z)} fn tw<T:Tw<'static,U>,U>(_:T,_:U){} fn any<T>()->T{loop{}} fn byte(_:u8){} trait Q{} impl Q for u8{} impl Q for u16{} trait Tw<'b,U>{} struct Lo<'a>(&'a u8); #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} ";
    try testing.expectEqual(
        1,
        try solve.goals("fn f<'a>(x:Lo<'a>)" ++ tail ++ "impl<'a,V:Q> Tw<'a,(V,)> for Lo<'a>{}"),
    );
    try testing.expectEqual(
        0,
        try solve.goals("fn f<'a>(x:Lo<'a>)" ++ tail ++ "impl<'a,'b,V:Q> Tw<'b,(V,)> for Lo<'a>{}"),
    );
}

test "rust.body an impl whose condition fails owes nothing for its other conditions" {
    const tail =
        "{nn(x)} trait Nn{} impl<T:Rg+Q> Nn for Own<T>{} impl<'a> Nn for Own<&'a u8>{} struct Own<T>(T); trait Rg{} impl Rg for &'static u8{} impl Rg for &'static u16{} trait Q{} impl<'a> Q for &'a u16{} fn nn<T:Nn>(_:T){} #[lang=\"sized\"] trait Sized{} ";
    try testing.expectEqual(0, try solve.goals("fn f<'a>(x:Own<&'a u8>)" ++ tail));
    try testing.expectEqual(1, try solve.goals("fn f<'a>(x:Own<&'a u16>)" ++ tail));
}
