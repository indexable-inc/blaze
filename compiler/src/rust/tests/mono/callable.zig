const std = @import("std");

test "rust.code clone of tuples, closures and functions" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable:Dup {} #[lang="drop"] trait Dispose {fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\#[lang="clone"] trait Dup:Sized {fn clone(&self)->Self; fn clone_from(&mut self,o:&Self){*self=o.clone()}}
        \\impl Dup for i32{fn clone(&self)->i32{*self}} impl Duplicable for i32{}
        \\struct N(i32); impl Dup for N{fn clone(&self)->N{N(self.0+1)}}
        \\#[lang="fn_ptr_trait"] trait Pointer:Duplicable {fn code(self)->Address; unsafe fn back(p:Address)->Self;} struct Address(*const u8); impl Dup for Address{fn clone(&self)->Address{*self}} impl Duplicable for Address{}
        \\fn twice<T:Dup>(x:&T)->T{let y=x.clone(); y.clone()}
        \\fn g()->i32{37}
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var failed: usize = 0;
    for ([_][]const u8{
        "let t=twice(&(1i32,2i32)); t.0+t.1+34",
        // Each field runs its own `clone`, also one tuple down.
        "let t=twice(&(10i32,N(20),(N(1),2i32))); t.0+t.1.0+(t.2).0.0+(t.2).1",
        "let n=N(33); let c=move||{let m=&n; m.0}; let d=twice(&c); d()+c()-31",
        "let n=33i32; let c=move|x:i32|n+x; twice(&c)(4)",
        "let p:fn()->i32=g; twice(&p)()",
        "twice(&g)()",
        "let p:fn()->i32=g; let a=p.code(); if a.0 as usize==p as usize {let q:fn()->i32=unsafe{Pointer::back(a)}; q()} else {0}",
        "twice(&()); let mut t=(N(1),0i32); t.clone_from(&(N(35),1)); t.0.0+t.1",
    }) |case| {
        dispatch.expectSource(
            try std.mem.concat(arena.allocator(), u8, &.{ prelude, "fn f()->i32{", case, "} " }),
            37,
        ) catch |err| {
            std.debug.print("clone case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try std.testing.expectEqual(0, failed);
}

test "rust.code closures as function pointers" {
    const mono = @import("../../mono/mod.zig");
    const prelude = mono.closure_fixture[0..comptime std.mem.indexOf(
        u8,
        mono.closure_fixture,
        "#[unsafe(no_mangle)]",
    ).?] ++ "#[lang=\"drop\"] trait Dispose {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} ";
    var failed: usize = 0;
    for ([_][]const u8{
        "fn f()->i32{let p:fn(i32)->i32=|x|x+1; p(36)}",
        "fn f()->i32{let p:fn()->i32=||37; p()}",
        "fn f()->i32{let p=(||37) as for<'a> fn()->i32; p()}",
        // A default method of an impl whose bound has a lifetime of its own.
        "struct W<P>(P); trait Has{type X; fn n(&self)->i32{37}} impl<P:Fn(&i32)->i32> Has for W<P>{type X=i32;} fn d(x:&i32)->i32{*x} fn f()->i32{W(d).n()}",
        // A closure lends to a cast what the reference points at, through as many references as the cast does.
        "fn f()->i32{let mut b=30; let mut r=&mut b; let q=&mut r; let mut g=||{*(q as &mut i32)+=5;}; g(); g(); **q-=3; b}",
        // The place that `x` borrows is its own, not the literal.
        "fn f()->i32{if let ref mut x @ 30=30 {*x+=7; *x} else {0}}",
        // A constant that is an argument itself, not through a local.
        "fn at(g:fn()->i32,n:i32)->i32{g()+n} fn add()->i32{30} const J:fn()->i32=||1; const K:fn()->i32=add; fn f()->i32{at(J,2)+at(K,4)}",
        "enum O<T>{N,S(T)} impl<T> O<T>{fn or(self,d:T)->T{match self{O::S(x)=>x,O::N=>d}}} const J:fn()->i32=||37; fn f()->i32{let o:O<fn()->i32> =O::N; o.or(J)()}",
        // The same closure behind a safe and an unsafe pointer, and behind generic arguments.
        "fn f()->i32{let c=|x:i32,y:i32|x-y; let p:fn(i32,i32)->i32=c; let q:unsafe fn(i32,i32)->i32=c; p(40,20)+unsafe{q(20,3)}}",
        "fn pick<T>(b:bool)->fn(T,T)->T{if b {|x,_|x} else {|_,y|y}} fn f()->i32{pick::<i32>(true)(30,1)+(pick::<u8>(false)(1,7) as i32)}",
        "struct Big(u64,u64,i32); fn f()->i32{let p:fn(Big,&Big)->Big=|a,b|Big(a.0,b.1,a.2+b.2); p(Big(1,2,30),&Big(3,4,7)).2}",
        "fn add(n:i32)->i32{n+1} const P:fn(i32)->i32=add; const C:fn(i32)->i32=|x|x+2; fn f()->i32{P(4)+C(30)}",
        // A captured field has the type that the body names, without the pointer's own lifetimes.
        "fn id<'a>(x:&'a i32)->&'a i32{x} fn f()->i32{let g:for<'a> fn(&'a i32)->&'a i32=id; let x=37; let c=move||*g(&x); c()}",
        // An associated type that a general function pointer decides.
        "trait Step{type By;} struct W<P>(P); impl<P:Fn(&i32)->i32> Step for W<P>{type By=i32;} trait Out{type O;} impl<S:Step> Out for S{type O=S::By;} fn g<G>(x:G)->G{x} fn t<S:Out>(x:S::O)->S::O{g::<S::O>(x)} fn f()->i32{t::<W<fn(&i32)->i32>>(37)}",
        // A closure that holds itself with other arguments.
        "fn wrap<F:Fn(i32)->i32>(f:F)->impl Fn(i32)->i32{move|n:i32|f(n)+5} fn f()->i32{wrap(wrap(|n:i32|n))(27)}",
        // Each impl asks its parts for the trait and both types again: what a closure answers is kept, or
        // every level of nesting multiplies the work.
        "trait G<I>{} impl<I> G<I> for i32{} struct R<O,E>(O,E); trait P<I>{type O;type E:G<I>;fn run(&self,i:I)->R<Self::O,Self::E>;} impl<I,O,E:G<I>,F:Fn(I)->R<O,E>> P<I> for F{type O=O;type E=E;fn run(&self,i:I)->R<O,E>{self(i)}} " ++
            "struct C<A>(A); impl<I:Duplicable,O,E:G<I>,A:P<I,O=O,E=E>,B:P<I,O=O,E=E>> P<I> for C<(A,B)>{type O=O;type E=E;fn run(&self,i:I)->R<O,E>{((self.0).0).run(i);((self.0).1).run(i)}} struct M<A>(A); impl<I,A:P<I>> P<I> for M<A>{type O=A::O;type E=A::E;fn run(&self,i:I)->R<A::O,A::E>{(self.0).run(i)}} " ++
            "fn c<I:Duplicable,O,E:G<I>,A,B>(a:A,b:B)->impl P<I,O=O,E=E> where C<(A,B)>:P<I,O=O,E=E>{C((a,b))} fn l<I,E:G<I>>(e:E)->impl P<I,O=i32,E=i32>{|_:I|R(30,7)} fn f()->i32{let r=c(M(c(M(c(M(c(M(c(M(c(M(l(1)),l(1))),l(1))),l(1))),l(1))),l(1))),l(1)).run(1u8);r.0+r.1}",
    }) |case| @import("../programs.zig").expectProgram(prelude, case, 37) catch |err| {
        std.debug.print("case {t}: {s}\n", .{ err, case });
        failed += 1;
    };
    try std.testing.expectEqual(0, failed);
}
