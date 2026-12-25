const std = @import("std");
const typed = @import("../../body/typed.zig");
const ty = @import("../../types/ty.zig");
const eq = @import("../../types/relate.zig").eq;
const T = ty.Term;
const solve = @import("../../body/check/calls.zig").solve;
const debug = std.debug;
const testing = std.testing;

test "rust.body inferred receivers and operands wait for the goals that decide them" {
    const t = testing;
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
        .{
            "impl<A:Eq,B:Eq> Eq for (A,B){fn eq(&self,r:&(A,B))->bool{true} fn ne(&self,r:&(A,B))->bool{true}} impl Eq for i32{fn eq(&self,r:&i32)->bool{true} fn ne(&self,r:&i32)->bool{true}} fn f(x:u8)->bool{let n=1;(x,n)==(1,1)}",
            null,
        },
        // No number is a pointer, so `m` is a method of `W` itself.
        .{
            "fn f()->u8{W(1).m()} struct W<T>(T); impl<T> W<T>{fn m(&self)->u8{0}} impl<T:D> D for W<T>{type T=T::T;} impl<T:?S> D for &T{type T=T;}",
            null,
        },
    };
    for (cases) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        var source: [2048]u8 = undefined;
        try t.expectEqual(case[1], try check(try std.fmt.bufPrint(&source, "{s}{s}", .{ case[0], defs })));
    }
    try t.expectEqual(.type_annotations_needed, try check("fn f<T:R<L>+R<M>>(x:&T)->u8{let s=x.r();s.n()}" ++ defs));
}

// Every row was run through the pinned rustc.
test "rust.body a projection that a body writes needs what its trait asks, whatever it stands for" {
    const defs =
        " #[lang=\"sized\"] trait Sized{} trait K{} struct U; struct V; impl K for V{} struct W<T>(*const T); trait D{type G<T:K>; type H<T> where T:K;} impl D for u8{type G<T:K>=T;type H<T>=u8 where T:K;} trait R<X:K>{type O;} impl<X:K> R<X> for u8{type O=u8;} type Tg<T>=<u8 as D>::G<T>; fn n<T>(){}";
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
        errdefer debug.print("{s}\n", .{row[0]});
        try testing.expectEqual(row[1], try @import("../solve.zig").check(row[0] ++ defs));
    }
}

// Every row was run through rustc.
test "rust.body a type that only diverges is `!`, in every edition" {
    const defs =
        " #[lang=\"sized\"] trait Sized{} trait D{fn d()->Self;} impl D for (){fn d(){}} trait Z{} impl Z for !{} impl Z for (){} enum R{A(u8),B} fn d<T:D>()->T{T::d()} fn z<T:Z>()->T{loop{}} fn n<T>()->T{loop{}}";
    inline for ([_]struct { []const u8, ?typed.Code }{
        .{ "fn f(r:R){match r{R::A(_)=>d(),R::B=>return};}", .unsatisfied_bound },
        .{ "fn f(r:R){match r{R::A(_)=>z(),R::B=>return};}", null },
        .{ "fn f(r:R){match r{R::A(_)=>n(),R::B=>return};}", null },
        .{ "fn f(r:R){let x=match r{R::A(_)=>d(),R::B=>return};let ():()=x;}", null },
        .{ "fn f(b:bool){let x=if b{d()}else{return};}", .unsatisfied_bound },
        .{ "fn f(){let x=return;let y=d();let z=[x,y];}", .unsatisfied_bound },
    }) |row| {
        for ([_]@import("../../ids.zig").Edition{ .rust2015, .rust2021, .rust2024 }) |edition| {
            errdefer debug.print("row failed {t} {s}\n", .{ edition, row[0] });
            try testing.expectEqual(row[1], try @import("../solve.zig").checkIn(edition, row[0] ++ defs));
        }
    }
}

// Every row was run through rustc.
test "rust.body a destructor is not called by name" {
    const defs =
        " #[lang=\"sized\"] trait Sized{} #[lang=\"drop\"] trait Drop{fn drop(&mut self){Drop::pin(self)} fn pin(&mut self){}} struct S; impl Drop for S{fn drop(&mut self){}} trait U:Drop{fn m(&mut self);} struct W(S); impl W{fn drop(&mut self){}}";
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
        errdefer debug.print("row failed {s}\n", .{row[0]});
        try testing.expectEqual(row[1], try @import("../solve.zig").check(row[0] ++ defs));
    }
}

const modeLang =
    \\ #[lang="sized"] trait Sized{} #[lang="copy"] trait Copy{} impl Copy for i32{}
    \\
;
const modeItems = modeLang ++ "type Row(i32) ";
const olderItems = modeLang ++ "struct Row(i32); ";

test "rust.body modes each argument spelling meets the resolved formal" {
    const check = @import("../solve.zig").checkIn;
    const defs =
        \\ fn see(x:&Row){} fn write(x:&mut Row){} fn eat(move x:Row){}
        \\ fn take<T>(move x:T){} fn change(mut x:Row){} fn look(x:Row){}
        \\ fn make<T>()->T{loop{}}
        \\ fn lend(x:&mut Row)->&mut Row{x}
        \\ type Handler() impl Handler{fn see(self,x:Row){} fn write(self,mut x:Row){} fn eat(self,move x:Row){}}
    ;
    for ([_]struct { []const u8, ?typed.Code }{
        .{ "see(x)", null },
        .{ "see(mut x)", .needless_change },
        .{ "see(move x)", .mismatched_types },
        .{ "write(x)", .unmarked_change },
        .{ "write(mut x)", null },
        .{ "write(move x)", .mismatched_types },
        .{ "eat(x)", .unmarked_keep },
        .{ "eat(mut x)", .mismatched_types },
        .{ "eat(move x)", null },
        .{ "write(&mut x)", null },
        .{ "write(lend(mut x))", null },
        .{ "let y=&mut x; write(y)", .unmarked_change },
        .{ "let y=&mut x; write(mut y)", null },
        .{ "let y=&x; see(y)", null },
        .{ "take(x)", .unmarked_keep },
        .{ "take(mut x)", null },
        .{ "let y=make(); take(y); let _:&mut Row=y", .unmarked_keep },
        .{ "let y=make(); take(y); let _:i32=y", null },
        .{ "let y=make(); take(y); let _:Row=y", .unmarked_keep },
        .{ "take(move x)", null },
        .{ "take(x.0)", null },
        .{ "take((x,).0)", null },
        .{ "let a=(x,); take(a.0)", .unmarked_keep },
        .{ "let a=[x]; take(a[0])", .unmarked_keep },
        .{ "take(|n:i32|n)", null },
        .{ "change(mut x); look(x)", null },
        .{ "Handler().see(x)", null },
        .{ "Handler().write(x)", .unmarked_change },
        .{ "Handler().eat(x)", .unmarked_keep },
        .{ "Handler().eat(move x)", null },
        .{ "let f=|y:&mut Row|{}; f(mut x)", null },
        .{ "let f=|y:Row|{}; f(x)", .unmarked_keep },
        .{ "let f:fn(&mut Row)=write; f(mut x)", null },
    }) |row| {
        errdefer debug.print("{s}\n", .{row[0]});
        var buf: [2048]u8 = undefined;
        const source = try std.fmt.bufPrint(&buf, "fn f(){{let mut x=Row(0); {s};}}{s}{s}", .{
            row[0],
            modeItems,
            defs,
        });
        try testing.expectEqual(row[1], try check(.blaze2027, source));
    }
}

test "rust.body modes calls keep the rules of the calling edition" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const check = @import("../solve.zig").checkIn;
    const defs =
        \\ fn see(x:&Row){} fn write(x:&mut Row){} fn sized<T>(x:&T){} fn any<T:?Sized>(x:&T){}
        \\ fn slice(x:&[i32]){} fn text(x:&str){} struct Buffer(); struct String();
        \\ #[lang="unsize"] trait Unsize<T:?Sized>{}
        \\ #[lang="deref"] trait Deref{#[lang="deref_target"] type Target:?Sized;fn deref(self:&Self)->&Self::Target;}
        \\ impl Deref for Buffer{type Target=[i32];fn deref(self:&Self)->&[i32]{loop{}}}
        \\ impl Deref for String{type Target=str;fn deref(self:&Self)->&str{loop{}}}
    ;
    for ([_]struct { []const u8, ?typed.Code, ?typed.Code }{
        .{ "fn f(){let x=Row(0); see(x)}", null, .mismatched_types },
        .{ "fn f(x:&Row){see(x)}", null, null },
        .{ "fn f(x:&mut Row){write(x)}", .unmarked_change, null },
        .{ "fn f(){let x=Row(0); let g=|v:&Row|{}; g(x)}", null, .mismatched_types },
        // A bare fn parameter in Blaze 2027 would test a generic callback.
        .{ "fn f(){let g:fn(&Row)=see; let x=Row(0); g(x)}", null, .mismatched_types },
        .{ "fn f(){let g:fn(Row)=|_|{}; let x=Row(0); g(x)}", .unmarked_keep, null },
        .{ "fn f(){let x=Row(0); let _=Wrapper(x);} struct Wrapper(Row);", null, null },
        .{ "fn f(x:&str){sized(x)}", null, .unsatisfied_bound },
        .{ "fn f(x:&str){any(x)}", null, null },
        .{ "fn f(x:&[i32]){sized(x)}", null, .unsatisfied_bound },
        .{ "fn f(){let x=[1,2]; slice(x)}", null, .mismatched_types },
        .{ "fn f(){let x=Buffer(); slice(x)}", null, .mismatched_types },
        .{ "fn f(){let x=String(); text(x)}", null, .mismatched_types },
        .{ "fn f(){let x=String(); text(&x)}", null, null },
    }) |row| {
        var buf: [2048]u8 = undefined;
        const source = try std.fmt.bufPrint(&buf, "{s}{s}{s}", .{ row[0], olderItems, defs });
        for ([_]@import("../../ids.zig").Edition{ .blaze2027, .rust2024, .blaze }) |ed| {
            errdefer debug.print("{t} {s}\n", .{ ed, row[0] });
            try testing.expectEqual(
                if (ed == .blaze2027) row[1] else row[2],
                try check(ed, try @import("../../syntax/spelled.zig").spelled(arena.allocator(), ed, source)),
            );
        }
    }
}

test "rust.body modes two phase change and reborrowing preserve the original place" {
    const run = @import("../programs.zig").expectSourceIn;
    try run(.blaze2027,
        \\ #[lang="copy"] trait Copy{} impl Copy for i32{} #[lang="drop"] trait Drop{}
        \\ type Row(i32) impl Row{fn len(self)->i32{self.0}}
        \\ fn push(mut v:Row,n:i32){v.0=if n<100{n+1}else{0};}
        \\ fn add(v:&mut Row){push(mut v,v.len()); push(mut v,v.len());}
        \\ fn look(x:Row)->i32{x.0} fn again(x:Row)->i32{look(x)}
        \\ fn f()->i32{let mut v=Row(5);push(mut v,v.len());add(mut v);again(v)}
    , 8);
}

test "rust.body modes calls through a callable bound borrow the declared input" {
    const check = @import("../solve.zig").checkIn;
    const source =
        \\ fn f<F:FnOnce(&Row)>(g:F){let x=Row(1);g(x)}
        \\ #[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang="fn_once_output"] type Output;fn call_once(self,a:A)->Self::Output;}
    ;
    try testing.expectEqual(null, try check(.blaze2027, source ++ modeItems));
    inline for (.{ .rust2024, .blaze }) |ed| {
        try testing.expectEqual(.mismatched_types, try check(ed, source ++ olderItems));
    }
}

test "rust.body modes for selects the shared or mutable iterator from its mark" {
    const check = @import("../solve.zig").checkIn;
    const defs =
        \\ type Option<T>{#[lang="None"] None | #[lang="Some"] Some(T)}
        \\ trait Iterator{type Item; #[lang="next"] fn next(mut self)->Option<Self::Item>;}
        \\ trait IntoIterator{type Item; type IntoIter:Iterator<Item=Self::Item>; #[lang="into_iter"] fn into_iter(move self)->Self::IntoIter;}
        \\ type Iter<T>(T)
        \\ impl<T> Iterator for Iter<T>{type Item=T;fn next(mut self)->Option<T>{loop{}}}
        \\ impl IntoIterator for &Row{type Item=i32;type IntoIter=Iter<i32>;fn into_iter(move self)->Iter<i32>{loop{}}}
        \\ impl IntoIterator for &mut Row{type Item=bool;type IntoIter=Iter<bool>;fn into_iter(move self)->Iter<bool>{loop{}}}
    ;
    try testing.expectEqual(
        null,
        try check(
            .blaze2027,
            "fn f(){let mut x=Row(1);for i in x{let _:i32=i;} for b in mut x{let _:bool=b;}}" ++ modeItems ++ defs,
        ),
    );
    try testing.expectEqual(
        null,
        try check(
            .blaze2027,
            "fn f(x:&mut Row){for b in x{let _:bool=b;} for b in mut x{let _:bool=b;}}" ++ modeItems ++ defs,
        ),
    );
}
