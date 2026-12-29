//! Coroutines as whole programs: their layout, how they are resumed and how one that waits ends.
const std = @import("std");
const programs = @import("../programs.zig");

/// What generators need. What only an older edition reads, such as `unsafe` without its hazard, stands apart.
pub const generators = programs.items ++
    \\ #[lang="copy"] trait Copy {} impl Copy for i32{} impl Copy for bool{} impl<T:PointeeSized> Copy for *mut T{} impl<T:PointeeSized> Copy for &T{}
    \\ #[lang="drop"] trait Drop {fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T>(_:&mut T){}
    \\ enum Option<T>{#[lang="None"] None,#[lang="Some"] Some(T)} use Option::*;
    \\ #[lang="iterator"] trait Iterator{type Item; #[lang="next"] fn next(&mut self)->Option<Self::Item>;}
    \\ #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}} #[lang="panic_const_async_fn_resumed"] fn again()->!{loop{}} #[lang="panic_const_async_fn_resumed_panic"] fn after()->!{loop{}}
    \\ #[lang="panic_const_gen_fn_none_panic"] fn none_after()->!{loop{}}
    \\ fn end<T>(x:T){}
;
pub const prelude = generators ++
    \\ struct Loud(*mut i32,i32); impl Drop for Loud{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}}
    \\ #[lang="pin"] struct Pin<P>(P); #[lang="Context"] struct Cx<'a>(&'a i32); enum Poll<T>{#[lang="Ready"] Ready(T),#[lang="Pending"] Pending}
    \\ #[lang="future_trait"] trait Future{#[lang="future_output"] type Output; #[lang="poll"] fn poll(self:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<Self::Output>;}
    \\ trait Into{type Output; type IntoFuture:Future<Output=Self::Output>; #[lang="into_future"] fn into_future(self)->Self::IntoFuture;}
    \\ impl<F:Future> Into for F{type Output=F::Output; type IntoFuture=F; fn into_future(self)->F{self}}
    \\ struct Tick(i32); impl Future for Tick{type Output=i32; fn poll(self:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<i32>{let me=self.0; if me.0==0 {Poll::Ready(7)} else {me.0=0; Poll::Pending}}}
    \\ fn poll<F:Future>(f:&mut F)->Poll<F::Output>{let n=0; F::poll(Pin(f),&mut Cx(&n))}
    \\ fn run<F:Future>(f:F)->F::Output{let mut f=f; loop{match poll(&mut f){Poll::Ready(v)=>break v,Poll::Pending=>{}}}}
    \\ fn polls<F:Future>(f:F)->i32{let mut f=f; let mut n=1; loop{match poll(&mut f){Poll::Ready(_)=>break n,Poll::Pending=>n=n+1}}}
;

test "rust.code coroutines run, wait and end as rustc's do" {
    // What rustc 1.102 answers for each, over its own library.
    const rows = [_]struct { []const u8, i32 }{
        .{ "async fn one()->i32{37} fn f()->i32{run(one())}", 37 },
        .{ "async fn add(a:i32,b:i32)->i32{let x=Tick(1).await; a+b+x} fn f()->i32{run(add(10,20))}", 37 },
        .{
            "async fn add(a:i32)->i32{let mut n=a; let mut i=0; while i<4 {n=n+Tick(1).await; i=i+1;} n} fn f()->i32{run(add(2))*10+polls(add(2))}",
            305,
        },
        .{
            "async fn inner(a:i32)->i32{a+Tick(1).await} async fn outer(a:i32)->i32{let x=inner(a).await; let y=inner(x).await; y*2} fn f()->i32{run(outer(3))}",
            34,
        },
        .{ "fn f()->i32{let mut n=5; let r=&mut n; run(async {*r=*r+Tick(1).await; Tick(1).await; *r=*r*2;}); n}", 24 },
        .{
            "fn f()->i32{let k=4; run(async move {let a=[k,Tick(1).await,9]; let s=&a; Tick(1).await; s[1]*10+s[2]+s[0]})}",
            83,
        },
        // The state decides what is still there to drop.
        .{
            "async fn g(a:Loud,l:*mut i32){let b=Loud(l,2); Tick(1).await; end(b); let c=Loud(l,3); Tick(1).await;} fn f()->i32{let mut l=0; let p=&raw mut l; end(g(Loud(p,1),p)); l}",
            1,
        },
        .{
            "async fn g(a:Loud,l:*mut i32){let b=Loud(l,2); Tick(1).await; end(b); let c=Loud(l,3); Tick(1).await;} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=g(Loud(p,1),p); poll(&mut x);} l}",
            21,
        },
        .{
            "async fn g(a:Loud,l:*mut i32){let b=Loud(l,2); Tick(1).await; end(b); let c=Loud(l,3); Tick(1).await;} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=g(Loud(p,1),p); poll(&mut x); poll(&mut x);} l}",
            231,
        },
        .{
            "async fn g(a:Loud,l:*mut i32){let b=Loud(l,2); Tick(1).await; end(b); let c=Loud(l,3); Tick(1).await;} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=g(Loud(p,1),p); poll(&mut x); poll(&mut x); poll(&mut x); l=l*10+9;} l}",
            2319,
        },
        // One that waits inside another ends with it.
        .{
            "async fn i(a:Loud){Tick(1).await; end(a)} async fn o(p:*mut i32){let k=Loud(p,4); i(Loud(p,5)).await; end(k)} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=o(p); poll(&mut x);} end(o(p)); l}",
            54,
        },
        .{
            "async fn maybe(c:bool,a:Loud)->i32{if c {end(a)} Tick(1).await} fn f()->i32{let mut l=0; let p=&raw mut l; {let mut x=maybe(true,Loud(p,6)); poll(&mut x); l=l*10+1;} {let mut y=maybe(false,Loud(p,7)); poll(&mut y); l=l*10+2;} l}",
            6127,
        },
        // Generic, and through the values of generic arguments.
        .{
            "async fn both<A:Future<Output=i32>,B:Future<Output=i32>>(a:A,b:B)->i32{a.await*10+b.await} async fn k(n:i32)->i32{n} fn f()->i32{run(both(Tick(1),both(k(1),Tick(0))))}",
            87,
        },
        .{
            "async fn keep<T>(t:T)->T{Tick(1).await; t} fn f()->i32{let mut l=0; let p=&raw mut l; end(run(keep(Loud(p,8)))); {let mut x=keep(Loud(p,9)); poll(&mut x);} l+run(keep(1))}",
            90,
        },
        .{
            "fn make(n:i32)->impl Future<Output=i32>{async move {n+Tick(1).await}} fn f()->i32{let c=|n| async move {make(n).await*2}; run(c(3))}",
            20,
        },
        // An iterator ends once, and stays there.
        .{
            "fn f()->i32{let mut g=gen move {let mut i=1; while i<4 {yield i; i=i+1;}}; let mut n=0; loop{match g.next(){Some(x)=>n=n*10+x,None=>break}} match g.next(){Some(_)=>0,None=>n}}",
            123,
        },
        .{
            "fn f()->i32{let mut l=0; let p=&raw mut l; {let a=Loud(p,1); let mut g=gen move {let b=Loud(p,2); yield 5; end(a); yield 6;}; g.next();} l}",
            21,
        },
        .{
            "fn f()->i32{let mut l=0; let p=&raw mut l; {let a=Loud(p,1); let mut g=gen move {let b=Loud(p,2); yield 5; end(a); yield 6;}; g.next(); g.next(); l=l*10+3;} l}",
            132,
        },
        // An enum around a coroutine finds room in its state alone.
        .{
            "fn f()->i32{let mut o=Some(async {let b=true; let r=&b; Tick(1).await; if *r {5} else {6}}); match &mut o {Some(x)=>{poll(x);},None=>return 1} match o {Some(x)=>run(x),None=>2}}",
            5,
        },
        // What a trait's method hides is what the chosen impl returns, or the trait's own body.
        .{
            "trait S{async fn call(&self,x:i32)->i32; fn two(&self)->impl Future<Output=i32>{async move{self.call(1).await+self.call(2).await}}} struct A(i32); impl S for A{async fn call(&self,x:i32)->i32{x*self.0+Tick(1).await}} struct B; impl S for B{fn call(&self,x:i32)->impl Future<Output=i32>{Tick(x)}} async fn g<X:S>(x:&X)->i32{x.call(3).await+x.two().await} fn f()->i32{run(g(&A(10)))+run(g(&B))}",
            102,
        },
        .{
            "trait V{fn v(&self)->i32;} impl V for i32{fn v(&self)->i32{*self}} struct W<T>(T); impl<T:V> V for W<T>{fn v(&self)->i32{let W(x)=self; x.v()*2}} trait M<K>{fn m<U:V>(&self,u:U,k:K)->W<impl Future<Output=impl V>>;} impl<K:V> M<K> for bool{fn m<U:V>(&self,u:U,k:K)->W<impl Future<Output=impl V>>{W(async move{let n=k.v()+Tick(1).await; end(u); W(n)})}} fn f()->i32{let W(x)=true.m(1,30); run(x).v()}",
            74,
        },
    };
    var all: programs.Rows = .{};
    for (rows) |row| all.check(programs.expectProgramIn(.rust2024, prelude, row[0], row[1]));
    try all.end();
}

const calls = prelude ++
    \\ #[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang="fn_once_output"] type Output; fn call_once(self,a:A)->Self::Output;} #[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{fn call_mut(&mut self,a:A)->Self::Output;} #[lang="fn"] #[rustc_paren_sugar] trait Fn<A>:FnMut<A>{fn call(&self,a:A)->Self::Output;}
    \\ #[lang="async_fn_once"] #[rustc_paren_sugar] trait AsyncFnOnce<A>{#[lang="call_once_future"] type CallOnceFuture:Future<Output=Self::Output>; #[lang="async_fn_once_output"] type Output; fn async_call_once(self,a:A)->Self::CallOnceFuture;}
    \\ #[lang="async_fn_mut"] #[rustc_paren_sugar] trait AsyncFnMut<A>:AsyncFnOnce<A>{#[lang="call_ref_future"] type CallRefFuture<'a>:Future<Output=Self::Output> where Self:'a; fn async_call_mut(&mut self,a:A)->Self::CallRefFuture<'_>;}
    \\ #[lang="async_fn"] #[rustc_paren_sugar] trait AsyncFn<A>:AsyncFnMut<A>{fn async_call(&self,a:A)->Self::CallRefFuture<'_>;}
;

test "rust.code coroutines of async closures borrow from the closure, or own what it held" {
    // What rustc 1.102 answers for each, over its own library.
    const rows = [_]struct { []const u8, i32 }{
        .{ "fn f()->i32{let k=4; let c=async|a:i32|a*k+Tick(1).await; run(c(10))+run(c(1))}", 58 },
        .{
            "fn f()->i32{let mut n=1; let mut c=async|a:i32|{n=n*a+Tick(1).await; n}; run(c(2)); let x=run(c(3)); x*10+n}",
            374,
        },
        .{ "fn f()->i32{let v=[1,2,3]; let c=async move|i:usize|{Tick(1).await; v[i]}; run(c(0))*10+run(c(2))}", 13 },
        .{
            "fn f()->i32{let mut l=0; let p=&raw mut l; {let a=Loud(p,1); let c=async move||{let r=&a; Tick(1).await; r.1}; let n=run(c()); l=l*10+n; run(c());} l*10+9}",
            119,
        },
        .{
            "fn f()->i32{let mut l=0; let p=&raw mut l; {let a=Loud(p,1); let c=async move|b:Loud|{Tick(1).await; end(a); end(b); 5}; let mut x=c(Loud(p,2)); poll(&mut x); poll(&mut x);} l}",
            12,
        },
        .{
            "fn f()->i32{let mut l=0; let p=&raw mut l; {let a=Loud(p,1); let c=async move|_:Loud|{end(a)}; end(c(Loud(p,2)));} l}",
            21,
        },
        .{ "fn f()->i32{let c=async|(a,b):(i32,i32),d:i32|{Tick(1).await+a*b+d}; run(c((2,3),4))}", 17 },
        .{
            "async fn twice(c:impl AsyncFn(i32)->i32)->i32{c(1).await*100+c(2).await} fn f()->i32{let k=4; run(twice(async|a|a*k+Tick(1).await))}",
            1115,
        },
        .{
            "async fn twice(mut c:impl AsyncFnMut(i32)->i32)->i32{c(1).await*100+c(2).await} fn f()->i32{let mut k=4; run(twice(async|a|{k=k+a; Tick(1).await+k}))}",
            1214,
        },
        .{
            "async fn once(c:impl AsyncFnOnce(i32)->i32)->i32{c(3).await} fn f()->i32{let k=4; run(once(async|a|a*k+Tick(1).await))}",
            19,
        },
        .{
            "async fn once(c:impl AsyncFnOnce(i32)->i32)->i32{c(3).await} fn f()->i32{let mut l=0; let p=&raw mut l; let a=Loud(p,1); let n=run(once(async move|x|{Tick(1).await; end(a); x+1})); l*10+n}",
            14,
        },
        .{
            "async fn once(c:impl AsyncFnOnce(i32)->i32)->i32{c(3).await} fn f()->i32{let mut l=0; let p=&raw mut l; let a=Loud(p,1); let n=run(once(async move|x|{let r=&a; Tick(1).await; x+r.1})); l*10+n}",
            14,
        },
        .{
            "async fn once(c:impl AsyncFnOnce(i32)->i32)->i32{c(3).await} fn f()->i32{let mut n=1; let mut b=2; run(once(async move|x|{n=n+x; b=b*n; Tick(1).await; b+n}))}",
            12,
        },
        .{
            "async fn once(c:impl AsyncFnOnce(i32)->i32)->i32{c(3).await} fn f()->i32{let mut n=1; let x=run(once(async|x|{n=n+x; Tick(1).await+n})); x*10+n}",
            114,
        },
        .{
            "fn call<R:Future<Output=i32>>(c:impl FnOnce(i32)->R)->i32{run(c(6))} fn f()->i32{let v=[1,2,3]; call(async move|x|{Tick(1).await+v[2]+x})}",
            16,
        },
        .{
            "fn call<R:Future<Output=i32>>(c:impl Fn(i32)->R)->i32{run(c(6))+run(c(7))} fn f()->i32{let v=[1,2,3]; call(async|x|{Tick(1).await+v[2]+x})}",
            33,
        },
        .{
            "async fn twice(c:impl AsyncFn(i32)->i32)->i32{c(1).await*100+c(2).await} async fn p(a:i32)->i32{a+Tick(1).await} fn f()->i32{run(twice(p))+run(twice(|x:i32|async move {x*2}))}",
            1013,
        },
        .{
            "async fn all<T>(c:impl AsyncFn(&T)->i32,t:T)->i32{c(&t).await+c(&t).await} fn f()->i32{let k=4; run(all(async|x:&i32|{let y=*x; Tick(1).await*k+y},5))}",
            66,
        },
        .{
            "fn f()->i32{let mut l=0; let p=&raw mut l; {let a=Loud(p,1); let c=async move||{a.1+Tick(1).await}; let mut x=c(); poll(&mut x); end(x); l=l*10+3;} l}",
            31,
        },
        // `call_once` of a closure that lends: the future owns what the closure held, and drops it once.
        .{
            "async fn once(c:impl AsyncFnOnce(i32)->i32)->i32{c(3).await} fn f()->i32{let k=4; let c=async move|x:i32|{x+k+Tick(1).await}; run(once(c))}",
            14,
        },
        .{
            "async fn once(c:impl AsyncFnOnce(i32)->i32)->i32{c(3).await} fn f()->i32{let mut l=0; let p=&raw mut l; let a=Loud(p,1); let b=4; let c=async move|x:i32|{let r=&a; Tick(1).await; x+r.1+b}; run(c(1)); let n=run(once(c)); n*10+l}",
            81,
        },
        .{
            "fn call<R:Future<Output=i32>>(c:impl FnOnce(i32)->R)->i32{run(c(6))} fn f()->i32{let mut n=1; let c=async move|x:i32|{n=n+x; let k=||n*10; Tick(1).await+k()}; call(c)}",
            77,
        },
        // One is cloned or copied as what it captured is.
        .{
            "#[lang=\"clone\"] trait Clone{fn clone(&self)->Self;} struct N(i32); impl Clone for N{fn clone(&self)->N{N(self.0+1)}} fn f()->i32{let n=N(3); let c=async move|a:i32|{let r=&n; a+r.0+Tick(1).await}; let d=c.clone(); run(c(1))*100+run(d(1))}",
            1112,
        },
        .{ "fn f()->i32{let k=3; let c=async move||k; let d=c; run(c())*10+run(d())}", 33 },
    };
    var all: programs.Rows = .{};
    for (rows) |row| all.check(programs.expectProgramIn(.rust2024, calls, row[0], row[1]));
    try all.end();
}

const overlap_prelude = prelude ++
    \\ impl Copy for u8{} impl Copy for usize{}
    \\ #[rustc_intrinsic] const fn size_of<T>() -> usize;
    \\ fn size_of_val<T>(_: &T) -> usize { size_of::<T>() }
    \\ fn opt_same_size<T>(_: &T) -> bool { size_of::<Option<T>>() == size_of::<T>() }
    \\ struct BigDrop(*mut i32, u8, [u8; 4096]);
    \\ impl Drop for BigDrop { fn drop(&mut self) { if self.2[0] == self.1 && self.2[4095] == self.1 { unsafe { *self.0 = *self.0 * 10 + self.1 as i32; } } } }
;

test "rust.code coroutine frames overlap non-conflicting saved locals" {
    const rows = [_]struct { []const u8, i32 }{
        // Sequential 4 x 4 KiB buffers in the same lexical scope overlap into ~4 KiB and preserve niche.
        .{
            \\async fn seq(s: u8) -> i32 {
            \\    let a = [s + 1; 4096]; let _ = Tick(1).await; let s1 = a[0] as i32 + a[4095] as i32;
            \\    let b = [s + 2; 4096]; let _ = Tick(1).await; let s2 = b[0] as i32 + b[4095] as i32;
            \\    let c = [s + 3; 4096]; let _ = Tick(1).await; let s3 = c[0] as i32 + c[4095] as i32;
            \\    let d = [s + 4; 4096]; let _ = Tick(1).await; let s4 = d[0] as i32 + d[4095] as i32;
            \\    s1 + s2 + s3 + s4
            \\}
            \\fn f() -> i32 {
            \\    let fut = seq(10);
            \\    let sz = size_of_val(&fut);
            \\    let niche = opt_same_size(&fut);
            \\    if sz >= 4096 && sz < 4300 && niche { run(fut) } else { -(sz as i32) }
            \\}
            ,
            100,
        },
        // Nested async fns: outer calling 4 sequential 4 KiB inner async fns stays ~4 KiB.
        .{
            \\async fn inner(tag: u8) -> i32 {
            \\    let buf = [tag; 4096]; let _ = Tick(1).await;
            \\    buf[0] as i32 + buf[2048] as i32 + buf[4095] as i32
            \\}
            \\async fn outer(s: u8) -> i32 {
            \\    let r1 = inner(s + 1).await;
            \\    let r2 = inner(s + 2).await;
            \\    let r3 = inner(s + 3).await;
            \\    let r4 = inner(s + 4).await;
            \\    r1 + r2 + r3 + r4
            \\}
            \\fn f() -> i32 {
            \\    let fut = outer(10);
            \\    let sz = size_of_val(&fut);
            \\    let niche = opt_same_size(&fut);
            \\    if sz >= 4096 && sz < 4300 && niche { run(fut) } else { -(sz as i32) }
            \\}
            ,
            150,
        },
        // Negative control: two locals simultaneously live across the same await must not overlap.
        .{
            \\async fn both() -> i32 {
            \\    let a = [11u8; 64];
            \\    let b = [22u8; 64];
            \\    let _ = Tick(1).await;
            \\    let mut i = 0usize;
            \\    let mut s = 0i32;
            \\    while i < 64 { if a[i] != 11 || b[i] != 22 { return -1; } s = s + a[i] as i32 + b[i] as i32; i = i + 1; }
            \\    s
            \\}
            \\fn f() -> i32 {
            \\    let fut = both();
            \\    if size_of_val(&fut) >= 128 { run(fut) } else { -2 }
            \\}
            ,
            2112,
        },
        // Negative control: two locals overlapping between awaits must not overlap.
        .{
            \\fn check(a: &[u8; 64], b: &[u8; 64]) -> i32 {
            \\    let mut i = 0usize;
            \\    let mut s = 0i32;
            \\    while i < 64 { if a[i] != 33 || b[i] != 44 { return -1; } s = s + a[i] as i32 + b[i] as i32; i = i + 1; }
            \\    s
            \\}
            \\async fn between() -> i32 {
            \\    let a = [33u8; 64];
            \\    let _ = Tick(1).await;
            \\    let b = [44u8; 64];
            \\    let s = check(&a, &b);
            \\    end(a);
            \\    let _ = Tick(1).await;
            \\    if b[0] != 44 || b[63] != 44 { return -2; }
            \\    s + b[0] as i32
            \\}
            \\fn f() -> i32 {
            \\    let fut = between();
            \\    if size_of_val(&fut) >= 128 { run(fut) } else { -3 }
            \\}
            ,
            4972,
        },
        // Negative control: raw pointer taken before await keeps local conflicting until storage_dead.
        .{
            \\async fn raw_held() -> i32 {
            \\    let a = [55u8; 64];
            \\    let p = &raw const a;
            \\    let _ = Tick(1).await;
            \\    let b = [66u8; 64];
            \\    let x = unsafe { (*p)[0] as i32 + (*p)[63] as i32 };
            \\    let _ = Tick(1).await;
            \\    x + b[0] as i32 + b[63] as i32
            \\}
            \\fn f() -> i32 {
            \\    let fut = raw_held();
            \\    if size_of_val(&fut) >= 128 { run(fut) } else { -1 }
            \\}
            ,
            242,
        },
        // Copy/move from one saved local to another must conflict (no partial-overlap copy).
        .{
            \\async fn copy_saved() -> i32 {
            \\    let a = [77u8; 64];
            \\    let _ = Tick(1).await;
            \\    let b = a;
            \\    let _ = Tick(1).await;
            \\    let mut i = 0usize;
            \\    while i < 64 { if b[i] != 77 { return -1; } i = i + 1; }
            \\    b[0] as i32
            \\}
            \\fn f() -> i32 { run(copy_saved()) }
            ,
            77,
        },
        // Drop-on-cancel and full drop ordering with large Drop buffers sharing overlapping storage.
        .{
            \\async fn drops(log: *mut i32) -> i32 {
            \\    let mut sum = 0i32;
            \\    { let a = BigDrop(log, 1, [1; 4096]); let _ = Tick(1).await; sum = sum + a.2[10] as i32; }
            \\    { let b = BigDrop(log, 2, [2; 4096]); let _ = Tick(1).await; sum = sum + b.2[20] as i32; }
            \\    { let c = BigDrop(log, 3, [3; 4096]); let _ = Tick(1).await; sum = sum + c.2[30] as i32; }
            \\    sum
            \\}
            \\fn f() -> i32 {
            \\    let mut full = 0;
            \\    let fut = drops(&raw mut full);
            \\    let sz = size_of_val(&fut);
            \\    if sz >= 4300 { return -(sz as i32); }
            \\    let sum = run(fut);
            \\    let mut cancel1 = 0;
            \\    { let mut g = drops(&raw mut cancel1); let _ = poll(&mut g); }
            \\    let mut cancel2 = 0;
            \\    { let mut g = drops(&raw mut cancel2); let _ = poll(&mut g); let _ = poll(&mut g); }
            \\    sum * 1000000 + full * 1000 + cancel1 * 100 + cancel2
            \\}
            ,
            6123112,
        },
        // Loop with sequential large buffers overlaps across stages within each iteration.
        .{
            \\async fn looped() -> i32 {
            \\    let mut sum = 0i32;
            \\    let mut i = 0u8;
            \\    while i < 3 {
            \\        let a = [i + 1; 4096];
            \\        let _ = Tick(1).await;
            \\        sum = sum + a[0] as i32;
            \\        let b = [i + 10; 4096];
            \\        let _ = Tick(1).await;
            \\        sum = sum + b[4095] as i32;
            \\        i = i + 1;
            \\    }
            \\    sum
            \\}
            \\fn f() -> i32 {
            \\    let fut = looped();
            \\    let sz = size_of_val(&fut);
            \\    if sz >= 4096 && sz < 4300 { run(fut) } else { -(sz as i32) }
            \\}
            ,
            39,
        },
        // Partial field writes across awaits preserve earlier fields alongside another live buffer.
        .{
            \\struct Pair([u8; 64], [u8; 64]);
            \\async fn partial() -> i32 {
            \\    let mut p = Pair([10u8; 64], [0u8; 64]);
            \\    let _ = Tick(1).await;
            \\    let c = [20u8; 64];
            \\    p.1 = [30u8; 64];
            \\    let _ = Tick(1).await;
            \\    if p.0[0] != 10 || p.0[63] != 10 || p.1[0] != 30 || c[0] != 20 { return -1; }
            \\    p.0[0] as i32 + p.1[63] as i32 + c[63] as i32
            \\}
            \\fn f() -> i32 {
            \\    let fut = partial();
            \\    if size_of_val(&fut) >= 192 { run(fut) } else { -2 }
            \\}
            ,
            60,
        },
        // Call destination and borrowed argument across distinct awaits must not alias during the call.
        .{
            \\fn transform_ref(x: &[u8; 64]) -> [u8; 64] {
            \\    let mut out = [0u8; 64];
            \\    let mut i = 0usize;
            \\    while i < 64 { out[i] = x[63 - i] + 1; i = i + 1; }
            \\    out
            \\}
            \\async fn call_ref_alias() -> i32 {
            \\    let a = [41u8; 64];
            \\    let _ = Tick(1).await;
            \\    let b = transform_ref(&a);
            \\    let _ = Tick(1).await;
            \\    if b[0] != 42 || b[63] != 42 { return -1; }
            \\    b[0] as i32 + b[63] as i32
            \\}
            \\fn f() -> i32 {
            \\    let fut = call_ref_alias();
            \\    if size_of_val(&fut) >= 128 { run(fut) } else { -2 }
            \\}
            ,
            84,
        },
        // Call taking a saved local by value through a stack temporary preserves all bytes cleanly.
        .{
            \\fn transform_val(x: [u8; 64]) -> [u8; 64] {
            \\    let mut out = [0u8; 64];
            \\    let mut i = 0usize;
            \\    while i < 64 { out[i] = x[63 - i] + 1; i = i + 1; }
            \\    out
            \\}
            \\async fn call_val() -> i32 {
            \\    let a = [41u8; 64];
            \\    let _ = Tick(1).await;
            \\    let b = transform_val(a);
            \\    let _ = Tick(1).await;
            \\    if b[0] != 42 || b[63] != 42 { return -1; }
            \\    b[0] as i32 + b[63] as i32
            \\}
            \\fn f() -> i32 { run(call_val()) }
            ,
            84,
        },
        // Raw pointer write via copy_nonoverlapping does not clobber a concurrently live local.
        .{
            \\#[rustc_intrinsic] unsafe fn copy_nonoverlapping<T>(src: *const T, dst: *mut T, count: usize);
            \\async fn raw_copy() -> i32 {
            \\    let mut dst = [0u8; 64];
            \\    let ptr = &raw mut dst as *mut u8;
            \\    let _ = Tick(1).await;
            \\    let src = [88u8; 64];
            \\    unsafe { copy_nonoverlapping(&raw const src as *const u8, ptr, 64); }
            \\    let _ = Tick(1).await;
            \\    if dst[0] != 88 || dst[63] != 88 || src[0] != 88 { return -1; }
            \\    dst[0] as i32 + src[63] as i32
            \\}
            \\fn f() -> i32 {
            \\    let fut = raw_copy();
            \\    if size_of_val(&fut) >= 128 { run(fut) } else { -2 }
            \\}
            ,
            176,
        },
    };
    var all: programs.Rows = .{};
    for (rows) |row| all.check(programs.expectProgramIn(.rust2024, overlap_prelude, row[0], row[1]));
    try all.end();
}
