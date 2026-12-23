const std = @import("std");
const typed = @import("../../body/typed.zig");
const ty = @import("../../types/ty.zig");
const eq = @import("../../types/relate.zig").eq;
const T = ty.Term;
const solve = @import("../../body/check/calls.zig").solve;

test "rust.body inferred receivers and operands wait for the goals that decide them" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs =
        \\ #[lang="sized"] trait S{} #[lang="deref"] trait D{#[lang="deref_target"] type T;} trait R<T:?S>{fn r(&self)->&T;}
        \\struct L{a:u8} impl L{fn n(&self)->u8{0}} struct M;
        \\#[lang="add"] trait Add<R=Self>{type O;fn add(self,r:R)->Self::O;}
        \\impl Add for u8{type O=u8;fn add(self,r:u8)->u8{self}} impl Add<L> for M{type O=bool;fn add(self,r:L)->bool{true}}
        \\#[lang="eq"] trait Eq<R:?S=Self>{fn eq(&self,r:&R)->bool;fn ne(&self,r:&R)->bool;}
        \\impl Eq for u8{fn eq(&self,r:&u8)->bool{true} fn ne(&self,r:&u8)->bool{true}}
        \\impl Eq for L{fn eq(&self,r:&L)->bool{true} fn ne(&self,r:&L)->bool{true}}
        \\enum O<T>{N,V(T)} fn none<T>()->O<T>{loop{}} fn get<T>(o:&O<T>)->T{loop{}} fn put<T>(o:&O<T>,v:T){}
    ;
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f<T:R<L>>(x:&T)->u8{let s=x.r();s.n()}", null },
        .{ "fn f<T:R<L>>(x:&T)->u8{x.r().a}", null },
        .{ "fn f<T:R<L>>(x:&T)->u8{x.r().b}", .no_field },
        .{ "fn f<T:R<[u8]>>(x:&T)->u8{x.r()[0]}", null },
        .{ "fn f<T:R<fn()->u8>>(x:&T)->u8{(x.r())()}", null },
        .{ "fn f<T:R<u8>>(x:&T)->u8{*x.r()+1}", null },
        .{ "fn f<T:R<u8>>(x:&T)->bool{*x.r()+1}", .mismatched_types },
        .{ "fn f<T:R<L>>(x:&T,y:&L)->bool{*x.r()==*y}", null },
        // The patterns come before the first guard.
        .{ "fn f()->u8{match get(&none()){v if v.n()==0=>v.a,L{a}=>a}}", null },
        .{ "fn f()->u8{match get(&none()){v if v.n()==0=>1,L{a:1}=>1,true=>2,_=>0}}", .mismatched_types },
        // Both operands are open until the statement after the operator.
        .{ "fn f()->u8{let o=none();let n=get(&o)+get(&o);put(&o,1u8);n}", null },
        .{ "fn f()->bool{let o=none();let n=get(&o)==get(&o);put(&o,L{a:0});n}", null },
        .{ "fn f(){let o=none();let _=get(&o)+get(&o);put(&o,true);}", .unsatisfied_bound },
        .{ "fn f()->bool{let o=none();let n=M+get(&o);put(&o,L{a:0});n}", null },
        // One impl fits a pair, so the literal beside `x` is a `u8` and not the default.
        .{ "impl<A:Eq,B:Eq> Eq for (A,B){fn eq(&self,r:&(A,B))->bool{true} fn ne(&self,r:&(A,B))->bool{true}} impl Eq for i32{fn eq(&self,r:&i32)->bool{true} fn ne(&self,r:&i32)->bool{true}} fn f(x:u8)->bool{let n=1;(x,n)==(1,1)}", null },
        // No number is a pointer, so `m` is a method of `W` itself.
        .{ "fn f()->u8{W(1).m()} struct W<T>(T); impl<T> W<T>{fn m(&self)->u8{0}} impl<T:D> D for W<T>{type T=T::T;} impl<T:?S> D for &T{type T=T;}", null },
    };
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var source: [2048]u8 = undefined;
        try t.expectEqual(case[1], try check(try std.fmt.bufPrint(&source, "{s}{s}", .{ case[0], defs })));
    }
    try t.expectEqual(.type_annotations_needed, try check("fn f<T:R<L>+R<M>>(x:&T)->u8{let s=x.r();s.n()}" ++ defs));
}

// Every row was run through the pinned rustc.
test "rust.body a projection that a body writes needs what its trait asks, whatever it stands for" {
    const defs = " #[lang=\"sized\"] trait Sized{} trait K{} struct U; struct V; impl K for V{} struct W<T>(*const T); trait D{type G<T:K>; type H<T> where T:K;} impl D for u8{type G<T:K>=T;type H<T>=u8 where T:K;} trait R<X:K>{type O;} impl<X:K> R<X> for u8{type O=u8;} type Tg<T>=<u8 as D>::G<T>; fn n<T>(){}";
    inline for ([_]struct { []const u8, ?typed.Code }{
        .{ "fn f(){let _:<u8 as D>::G<U>;}", .unsatisfied_bound },
        .{ "fn f(){let _:<u8 as D>::G<V>;}", null },
        .{ "fn f(){let _:<u8 as D>::H<U>;}", .unsatisfied_bound },
        .{ "fn f(){let _:Tg<U>;}", .unsatisfied_bound },
        .{ "fn f(){let _:W<<u8 as D>::H<U>>;}", .unsatisfied_bound },
        .{ "fn f<T>(){let _:<u8 as D>::G<T>;}", .unsatisfied_bound },
        .{ "fn f<T:K>(){let _:<u8 as D>::G<T>;}", null },
        .{ "fn f(){let x=0u8 as <u8 as D>::H<U>;}", .unsatisfied_bound },
        .{ "fn f(){let x=n::<<u8 as D>::H<U>>();}", .unsatisfied_bound },
        .{ "fn f(){let x=n::<<u8 as D>::H<V>>();}", null },
        .{ "fn f(){let x=|a:<u8 as D>::H<U>|{};}", .unsatisfied_bound },
        .{ "fn f(){let _:<u8 as R<U>>::O;}", .unsatisfied_bound },
        .{ "fn f(){let _:<u8 as D>::G<_>=V;}", null },
        .{ "fn f(){let _:<u8 as D>::G<_>=U;}", .unsatisfied_bound },
    }) |row| {
        errdefer std.debug.print("{s}\n", .{row[0]});
        try std.testing.expectEqual(row[1], try @import("../solve.zig").check(row[0] ++ defs));
    }
}

// Every row was run through rustc.
test "rust.body a type that only diverges is `!`, in every edition" {
    const defs = " #[lang=\"sized\"] trait Sized{} trait D{fn d()->Self;} impl D for (){fn d(){}} trait Z{} impl Z for !{} impl Z for (){} enum R{A(u8),B} fn d<T:D>()->T{T::d()} fn z<T:Z>()->T{loop{}} fn n<T>()->T{loop{}}";
    inline for ([_]struct { []const u8, ?typed.Code }{
        .{ "fn f(r:R){match r{R::A(_)=>d(),R::B=>return};}", .unsatisfied_bound },
        .{ "fn f(r:R){match r{R::A(_)=>z(),R::B=>return};}", null },
        .{ "fn f(r:R){match r{R::A(_)=>n(),R::B=>return};}", null },
        .{ "fn f(r:R){let x=match r{R::A(_)=>d(),R::B=>return};let ():()=x;}", null },
        .{ "fn f(b:bool){let x=if b{d()}else{return};}", .unsatisfied_bound },
        .{ "fn f(){let x=return;let y=d();let z=[x,y];}", .unsatisfied_bound },
    }) |row| for ([_]@import("../../ids.zig").Edition{ .rust2015, .rust2021, .rust2024 }) |edition| {
        errdefer std.debug.print("row failed {t} {s}\n", .{ edition, row[0] });
        try std.testing.expectEqual(row[1], try @import("../solve.zig").checkIn(edition, row[0] ++ defs));
    };
}

// Every row was run through rustc.
test "rust.body a destructor is not called by name" {
    const defs = " #[lang=\"sized\"] trait Sized{} #[lang=\"drop\"] trait Drop{fn drop(&mut self){Drop::pin(self)} fn pin(&mut self){}} struct S; impl Drop for S{fn drop(&mut self){}} trait U:Drop{fn m(&mut self);} struct W(S); impl W{fn drop(&mut self){}}";
    inline for ([_]struct { []const u8, ?typed.Code }{
        .{ "fn f(mut s:S){s.drop()}", .named_destructor },
        .{ "fn f(mut s:S){Drop::drop(&mut s)}", .named_destructor },
        .{ "fn f(mut s:S){S::drop(&mut s)}", .named_destructor },
        .{ "fn f(){let g=<S as Drop>::drop;}", .named_destructor },
        .{ "fn f(x:&mut dyn U){x.drop()}", .named_destructor },
        .{ "fn f<T:U>(x:&mut T){T::drop(x)}", .named_destructor },
        .{ "impl Drop for W{fn drop(&mut self){self.0.drop()}}", .named_destructor },
        .{ "fn f(mut s:W){s.drop()}", null },
        .{ "trait Q{fn drop(&mut self);} fn f<T:Q>(s:&mut T){s.drop()}", null },
    }) |row| {
        errdefer std.debug.print("row failed {s}\n", .{row[0]});
        try std.testing.expectEqual(row[1], try @import("../solve.zig").check(row[0] ++ defs));
    }
}
