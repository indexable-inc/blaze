//! Coroutines as whole programs: their layout, how they are resumed and how one that waits ends.
const programs = @import("../programs.zig");

pub const prelude = programs.items ++
    \\ #[lang="copy"] trait Copy {} impl Copy for i32{} impl Copy for bool{} impl<T:PointeeSized> Copy for *mut T{} impl<T:PointeeSized> Copy for &T{}
    \\ #[lang="drop"] trait Drop {fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T>(_:&mut T){}
    \\ #[lang="pin"] struct Pin<P>(P); #[lang="Context"] struct Cx<'a>(&'a i32); enum Poll<T>{#[lang="Ready"] Ready(T),#[lang="Pending"] Pending}
    \\ enum Option<T>{#[lang="None"] None,#[lang="Some"] Some(T)} use Option::*;
    \\ #[lang="future_trait"] trait Future{#[lang="future_output"] type Output; #[lang="poll"] fn poll(self:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<Self::Output>;}
    \\ trait Into{type Output; type IntoFuture:Future<Output=Self::Output>; #[lang="into_future"] fn into_future(self)->Self::IntoFuture;}
    \\ impl<F:Future> Into for F{type Output=F::Output; type IntoFuture=F; fn into_future(self)->F{self}}
    \\ #[lang="iterator"] trait Iterator{type Item; #[lang="next"] fn next(&mut self)->Option<Self::Item>;}
    \\ #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}} #[lang="panic_const_async_fn_resumed"] fn again()->!{loop{}} #[lang="panic_const_async_fn_resumed_panic"] fn after()->!{loop{}}
    \\ #[lang="panic_const_gen_fn_none_panic"] fn none_after()->!{loop{}}
    \\ struct Tick(i32); impl Future for Tick{type Output=i32; fn poll(self:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<i32>{let me=self.0; if me.0==0 {Poll::Ready(7)} else {me.0=0; Poll::Pending}}}
    \\ struct Loud(*mut i32,i32); impl Drop for Loud{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}}
    \\ fn poll<F:Future>(f:&mut F)->Poll<F::Output>{let n=0; F::poll(Pin(f),&mut Cx(&n))}
    \\ fn run<F:Future>(f:F)->F::Output{let mut f=f; loop{match poll(&mut f){Poll::Ready(v)=>break v,Poll::Pending=>{}}}}
    \\ fn polls<F:Future>(f:F)->i32{let mut f=f; let mut n=1; loop{match poll(&mut f){Poll::Ready(_)=>break n,Poll::Pending=>n=n+1}}}
    \\ fn end<T>(x:T){}
;

test "rust.code coroutines run, wait and end as rustc's do" {
    // What rustc 1.102 answers for each, over its own library.
    const rows = [_]struct { []const u8, i32 }{
        .{ "async fn one()->i32{37} fn f()->i32{run(one())}", 37 },
        .{ "async fn add(a:i32,b:i32)->i32{let x=Tick(1).await; a+b+x} fn f()->i32{run(add(10,20))}", 37 },
        .{ "async fn add(a:i32)->i32{let mut n=a; let mut i=0; while i<4 {n=n+Tick(1).await; i=i+1;} n} fn f()->i32{run(add(2))*10+polls(add(2))}", 305 },
        .{ "async fn inner(a:i32)->i32{a+Tick(1).await} async fn outer(a:i32)->i32{let x=inner(a).await; let y=inner(x).await; y*2} fn f()->i32{run(outer(3))}", 34 },
        .{ "fn f()->i32{let mut n=5; let r=&mut n; run(async {*r=*r+Tick(1).await; Tick(1).await; *r=*r*2;}); n}", 24 },
        .{ "fn f()->i32{let k=4; run(async move {let a=[k,Tick(1).await,9]; let s=&a; Tick(1).await; s[1]*10+s[2]+s[0]})}", 83 },
        // The state decides what is still there to drop.
        .{ "async fn g(a:Loud,l:*mut i32){let b=Loud(l,2); Tick(1).await; end(b); let c=Loud(l,3); Tick(1).await;} fn f()->i32{let mut l=0; let p=&raw mut l; end(g(Loud(p,1),p)); l}", 1 },
        .{ "async fn g(a:Loud,l:*mut i32){let b=Loud(l,2); Tick(1).await; end(b); let c=Loud(l,3); Tick(1).await;} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=g(Loud(p,1),p); poll(&mut x);} l}", 21 },
        .{ "async fn g(a:Loud,l:*mut i32){let b=Loud(l,2); Tick(1).await; end(b); let c=Loud(l,3); Tick(1).await;} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=g(Loud(p,1),p); poll(&mut x); poll(&mut x);} l}", 231 },
        .{ "async fn g(a:Loud,l:*mut i32){let b=Loud(l,2); Tick(1).await; end(b); let c=Loud(l,3); Tick(1).await;} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=g(Loud(p,1),p); poll(&mut x); poll(&mut x); poll(&mut x); l=l*10+9;} l}", 2319 },
        // One that waits inside another ends with it.
        .{ "async fn i(a:Loud){Tick(1).await; end(a)} async fn o(p:*mut i32){let k=Loud(p,4); i(Loud(p,5)).await; end(k)} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=o(p); poll(&mut x);} end(o(p)); l}", 54 },
        .{ "async fn maybe(c:bool,a:Loud)->i32{if c {end(a)} Tick(1).await} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=maybe(true,Loud(p,6)); poll(&mut x); l=l*10+1;} {let mut y=maybe(false,Loud(p,7)); poll(&mut y); l=l*10+2;} l}", 6127 },
        // Generic, and through the values of generic arguments.
        .{ "async fn both<A:Future<Output=i32>,B:Future<Output=i32>>(a:A,b:B)->i32{a.await*10+b.await} async fn k(n:i32)->i32{n} fn f()->i32{run(both(Tick(1),both(k(1),Tick(0))))}", 87 },
        .{ "async fn keep<T>(t:T)->T{Tick(1).await; t} fn f()->i32{let mut l=0; let p=&raw mut l; end(run(keep(Loud(p,8)))); {let mut x=keep(Loud(p,9)); poll(&mut x);} l+run(keep(1))}", 90 },
        .{ "fn make(n:i32)->impl Future<Output=i32>{async move {n+Tick(1).await}} fn f()->i32{let c=|n| async move {make(n).await*2}; run(c(3))}", 20 },
        // An iterator ends once, and stays there.
        .{ "fn f()->i32{let mut g=gen move {let mut i=1; while i<4 {yield i; i=i+1;}}; let mut n=0; loop{match g.next(){Some(x)=>n=n*10+x,None=>break}} match g.next(){Some(_)=>0,None=>n}}", 123 },
        .{ "fn f()->i32{let mut l=0; let p=&raw mut l; {let a=Loud(p,1); let mut g=gen move {let b=Loud(p,2); yield 5; end(a); yield 6;}; g.next();} l}", 21 },
        .{ "fn f()->i32{let mut l=0; let p=&raw mut l; {let a=Loud(p,1); let mut g=gen move {let b=Loud(p,2); yield 5; end(a); yield 6;}; g.next(); g.next(); l=l*10+3;} l}", 132 },
        // An enum around a coroutine finds room in its state alone.
        .{ "fn f()->i32{let mut o=Some(async {let b=true; let r=&b; Tick(1).await; if *r {5} else {6}}); match &mut o {Some(x)=>{poll(x);},None=>return 1} match o {Some(x)=>run(x),None=>2}}", 5 },
        // What a trait's method hides is what the chosen impl returns, or the trait's own body.
        .{ "trait S{async fn call(&self,x:i32)->i32; fn two(&self)->impl Future<Output=i32>{async move{self.call(1).await+self.call(2).await}}} struct A(i32); impl S for A{async fn call(&self,x:i32)->i32{x*self.0+Tick(1).await}} struct B; impl S for B{fn call(&self,x:i32)->impl Future<Output=i32>{Tick(x)}} async fn g<X:S>(x:&X)->i32{x.call(3).await+x.two().await} fn f()->i32{run(g(&A(10)))+run(g(&B))}", 102 },
        .{ "trait V{fn v(&self)->i32;} impl V for i32{fn v(&self)->i32{*self}} struct W<T>(T); impl<T:V> V for W<T>{fn v(&self)->i32{let W(x)=self; x.v()*2}} trait M<K>{fn m<U:V>(&self,u:U,k:K)->W<impl Future<Output=impl V>>;} impl<K:V> M<K> for bool{fn m<U:V>(&self,u:U,k:K)->W<impl Future<Output=impl V>>{W(async move{let n=k.v()+Tick(1).await; end(u); W(n)})}} fn f()->i32{let W(x)=true.m(1,30); run(x).v()}", 74 },
    };
    var all: programs.Rows = .{};
    for (rows) |row| all.check(programs.expectProgramIn(.rust2024, prelude, row[0], row[1]));
    try all.end();
}
