const std = @import("std");
const rust = @import("../mod.zig");
const ty = @import("../types/ty.zig");
const typed = @import("../body/typed.zig");
const Edition = @import("../ids.zig").Edition;

pub fn check(source: []const u8) !?typed.Code {
    return (try run(.body, .{}, source)).code;
}
/// Checks the first item of a crate that uses the crate `dep`.
pub fn across(dep: []const u8, source: []const u8) !?typed.Code {
    return (try run(.body, .{ .dep = dep }, source)).code;
}
pub fn checkIn(edition: Edition, source: []const u8) !?typed.Code {
    return (try run(.body, .{ .edition = edition }, source)).code;
}
/// How many predicates about outliving the body leaves to `flow`, which must not accept a `broken` body that owes any.
pub fn owes(source: []const u8, broken: bool) !usize {
    const out = try run(.body, .{}, source);
    if (out.code != null) return error.Refused;
    if (broken and out.outlives != 0) try std.testing.expect(!(accepts(source) catch |err| switch (err) {
        // Flow cannot name a hidden type that borrows yet, so it refuses the body, as it does
        // for a debt that it did not come across.
        error.GapOpaqueMemberConstraint, error.GapOutlives => false,
        else => return err,
    }));
    return out.outlives;
}

/// Whether checking and `flow` together accept the first body. An error is a named gap.
pub fn accepts(source: []const u8) !bool {
    return (try run(.flow, .{}, source)).accepted;
}

/// How many goals the body leaves to `flow` because their proof ignored a lifetime.
pub fn goals(source: []const u8) !usize {
    const out = try run(.body, .{}, source);
    return if (out.code == null) out.goals else error.Refused;
}

/// The reason the first item is refused by its own checks, not its body's.
pub fn items(source: []const u8) !?[]const u8 {
    return run(.coherence, .{}, source);
}
pub fn itemsIn(edition: Edition, source: []const u8) !?[]const u8 {
    return run(.coherence, .{ .edition = edition }, source);
}

const In = struct { dep: []const u8 = "", edition: Edition = .rust2024 };
fn run(comptime what: enum { body, flow, coherence }, in: In, source: []const u8) !(if (what == .coherence) ?[]const u8 else struct { code: ?typed.Code, outlives: usize, goals: usize, accepted: bool }) {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const Input = struct {
        threadlocal var texts: [2][]const u8 = undefined;
        fn read(_: std.mem.Allocator, file: []const u8) anyerror![]const u8 {
            return texts[@intFromBool(std.mem.eql(u8, file, "ui.rs"))];
        }
    };
    Input.texts = .{ in.dep, source };
    const lib = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "dep", .file = "dep.rs", .read = Input.read, .edition = .rust2024 });
    try std.testing.expectEqual(0, lib.faults().len);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(1), .name = "sample", .file = "ui.rs", .read = Input.read, .edition = in.edition, .deps = &.{.{ .name = "dep", .crate = &lib }} });
    try std.testing.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{ &lib, &names }, &.{ lib.rows.len, names.rows.len }, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    q.current = names.options.id;
    try q.buildIndex();
    if (what == .coherence) {
        for (db.definitions) |d| {
            inline for (.{ rust.items.check.coherence, rust.items.check.wellFormed }) |pass| pass(&q, d) catch |err| switch (err) {
                error.Reported => return std.heap.page_allocator.dupe(u8, q.faults.items[q.faults.items.len - 1].reason) catch unreachable,
                else => return err,
            };
        }
        return null;
    }
    errdefer for (q.faults.items) |f| std.debug.print("item fault: {s}\n", .{f.reason});
    // The first item, or the first method of an impl.
    const first = names.children(names.table.root)[0];
    const owner = if (q.kind(first) != .impl) first else for (names.children(first)) |d| {
        if (q.kind(d) == .assoc_fn) break d;
    } else return error.MissingMethod;
    const body = try rust.body.lower(a, &names, owner, symbols);
    var answers: rust.types.solve.Cache = .{};
    const out = try rust.body.checkCached(a, ts, &q, &body, in.edition, &answers);
    // An answer that another body left in the cache owes what it owed there.
    if (what == .flow) try std.testing.expectEqualDeep(out.outlives, (try rust.body.checkCached(a, ts, &q, &body, in.edition, &answers)).outlives);
    const accepted = out.faults.len == 0 and what == .flow and blk: {
        const tys = ts.items(ts.get((try q.signature(body.owner)).sig).sig.tys);
        const output = try rust.types.fold.erase(ts, tys[tys.len - 1].term());
        var cache: rust.flow.Cache = .{};
        const result = try rust.flow.runWithItems(a, ts, &q, &cache, &body, &out, output, in.edition, true);
        break :blk result == .body;
    };
    var outlives: usize = 0;
    var goals_owed: usize = 0;
    for (out.outlives) |o| switch (o.need) {
        .predicate, .header => outlives += 1,
        .goal => goals_owed += 1,
        .result => {},
    };
    return .{ .accepted = accepted, .code = if (out.faults.len == 0) null else out.faults[0].code, .outlives = outlives, .goals = goals_owed };
}

test "rust.types.solve overlap depends on whether downstream impls are possible" {
    const t = std.testing;
    const decl = " #[lang=\"sized\"] trait S{} trait A{} trait B{} struct V<T>(T); impl<T:A>B for T{} ";
    try t.expect(try run(.coherence, .{}, decl ++ "impl<T>B for V<T>{}") == null);
    try t.expectEqualStrings("E0119", (try run(.coherence, .{}, decl ++ "impl A for V<u8>{} impl B for V<u8>{}")).?);
}

test "rust.body an associated type equals its declared value, or only itself" {
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="copy"] trait Copy{} #[lang="deref"] trait Deref{#[lang="deref_target"] type Target:?Sized; fn deref(&self)->&Self::Target;} #[lang="eq"] trait PartialEq<R:?Sized=Self>{fn eq(&self,o:&R)->bool;}
        \\ enum Option<T>{Some(T),None} use Option::*; impl<T> Option<T>{fn unwrap(self)->T{loop{}}}
        \\ #[lang="fn_once"] trait FnOnce<A>{#[lang="fn_once_output"] type Output;} #[lang="fn_mut"] trait FnMut<A>:FnOnce<A>{}
        \\ trait Iterator{type Item; fn next(&mut self)->Option<Self::Item>; fn fold<B,F:FnMut<(B,Self::Item),Output=B>>(self,b:B,f:F)->B where Self:Sized{loop{}} fn each<F:FnMut<(Self::Item,),Output=()>>(self,f:F) where Self:Sized{} fn last(self)->Option<Self::Item> where Self:Sized{loop{}}}
        \\ trait IntoIterator{type Item; type IntoIter:Iterator<Item=Self::Item>; fn into_iter(self)->Self::IntoIter;} impl<I:Iterator> IntoIterator for I{type Item=I::Item; type IntoIter=I; fn into_iter(self)->I{self}}
        \\ struct Bytes; struct OsStr{b:Bytes} struct OsString{b:Bytes} struct Text; impl Deref for OsString{type Target=OsStr; fn deref(&self)->&OsStr{loop{}}} impl Deref for Text{type Target=str; fn deref(&self)->&str{loop{}}}
        \\ impl PartialEq for OsStr{fn eq(&self,o:&OsStr)->bool{true}} impl PartialEq<str> for OsStr{fn eq(&self,o:&str)->bool{true}} impl PartialEq for str{fn eq(&self,o:&str)->bool{true}} impl<T> PartialEq for *const T{fn eq(&self,o:&*const T)->bool{true}}
        \\ struct Keys<'a,K>(&'a K); impl<'a,K> Iterator for Keys<'a,K>{type Item=&'a K; fn next(&mut self)->Option<&'a K>{loop{}}} struct Pairs<'a,K,V>(&'a K,&'a V); impl<'a,K,V> Iterator for Pairs<'a,K,V>{type Item=(&'a K,&'a V); fn next(&mut self)->Option<(&'a K,&'a V)>{loop{}}}
        \\ trait Join<S>{type Output; fn join(&self,s:S)->Self::Output;} impl Join<&str> for Text{type Output=Text; fn join(&self,s:&str)->Text{Text}} fn text(_:&str)->u8{1}
        \\ trait Pattern{type Searcher; fn into(self)->Self::Searcher;} impl<F:FnMut<(char,),Output=bool>> Pattern for F{type Searcher=u8; fn into(self)->u8{1}}
    ;
    const sound = [_][]const u8{
        "fn f<I:Iterator>(mut i:I){let a=[i.next().unwrap(),i.next().unwrap()];}",
        "fn f<I:Iterator,const N:usize>(a:[I::Item;N])->[I::Item;N]{a}",
        "fn f(a:&OsString,b:&OsString)->bool{**a==**b}",
        "fn f(a:&OsString,b:&str)->bool{**a==*b}",
        "fn f(t:Text){text(&t.join(\"a\"));}",
        "fn f(t:Text)->u8{let s:&str=&t.join(\"a\"); text(s)}",
        "fn f(x:Option<&Text>)->&str{match x{Some(s)=>s,None=>\"\"}}",
        "fn f(b:bool,t:&Text)->&str{if b{\"a\"}else{t}}",
        "fn f<'a,K,B,F:FnMut<(B,&'a K),Output=B>>(k:Keys<'a,K>,b:B,g:F)->B{k.fold(b,g)}",
        "fn f<T:IntoIterator<Item=(u8,u16)>>(t:T){t.into_iter().each(|(k,v)|{let a:u8=k;})}",
        "fn f<C:IntoIterator>(c:C)->Option<C::Item>{c.into_iter().last()}",
        "fn f<T,I:IntoIterator<Item=T>>(i:I)->Option<T>{i.into_iter().next()}",
        "fn f<P:Pattern>(p:P)->P::Searcher{p.into()}",
        "fn f<P:Pattern>(p:P)-><P as Pattern>::Searcher{Pattern::into(p)}",
        "fn f<P:Pattern>(p:P){let x=Pattern::into(p); let y=x;}",
        // The value of an alias decides which coercion applies.
        "fn f<P:Deref>(p:&P)->&P::Target{p}",
        "fn f<P:Deref<Target=Text>>(p:&P)->&str{p}",
        "fn f(p:&OsString)->&<OsString as Deref>::Target{p}",
        "fn f(b:bool,t:&Text,s:&&str){let x=if b{\"a\"}else{t}; let y=if b{t}else{\"a\"}; let z=match b{true=>s,false=>\"a\"}; text(x); text(y); text(z);}",
        "fn f(x:*const u8,y:*mut u8,z:&u8)->bool{x==y && x==z && z as *const _==y as *mut _}",
        "impl Q for u8{type I=W<fn(u8)->u8>; fn i(self)->Self::I{p(h)}} fn h(x:u8)->u8{x} trait Q{type I; fn i(self)->Self::I;} struct W<F>(F); fn p<F:FnMut<(u8,)>>(f:F)->W<F>{W(f)}",
        "impl<K> Q for (K,){type I=fn(&K)->u8; fn i(self)->Self::I{g}} fn g<K>(x:&K)->u8{0} trait Q{type I; fn i(self)->Self::I;}",
        "fn f(){n::<A>()} fn n<T:U+?Sized>(){} auto trait U{} trait D:U{} struct A(&'static dyn D);",
        "impl<T:Iterator> Iterator for Rep<T>{type Item=T::Item; fn next(&mut self)->Option<T::Item>{self.0.next()}} struct Rep<T>(T);",
        "impl<I:Iterator> Step<I>{fn go(&mut self)->Option<I::Item>{self.spec()}} struct Step<I>(I); trait By<I>{type Item; fn spec(&mut self)->Option<Self::Item>;} impl<I:Iterator> By<I> for Step<I>{type Item=I::Item; fn spec(&mut self)->Option<I::Item>{loop{}}}",
    };
    const broken = [_][]const u8{
        "fn f<T:IntoIterator<Item=u8>>(t:T)->Option<u16>{t.into_iter().next()}",
        "fn f<I:Iterator,J:Iterator>(mut i:I)->Option<J::Item>{i.next()}",
        "fn f<I:Iterator>(mut i:I)->Option<u8>{i.next()}",
        "fn f<P:Pattern>(p:P)->u8{p.into()}",
        "fn f(x:*const u8,y:*mut u16)->bool{x==y}",
        "fn f(b:bool,t:&Text,s:&OsString){let x=if b{s}else{t};}",
        "fn f(b:bool,t:&Text,s:&mut str){let x:&mut str=if b{s}else{t};}",
        "fn f(){n::<A>()} fn n<T:U+?Sized>(){} auto trait U{} trait D{} struct A(&'static dyn D);",
        "fn f<P:Deref,Q:Deref>(p:&P)->&Q::Target{p}",
        "fn f<P:Pattern>(p:&P)->&P::Searcher{p}",
        "fn f<'a,K,B,F:FnMut<(B,K),Output=B>>(k:Keys<'a,K>,b:B,g:F)->B{k.fold(b,g)}",
        "fn f(a:&OsString,b:&Text)->bool{**a==*b}",
        "fn f(t:Text)->&'static [u8]{let s:&[u8]=&t.join(\"a\"); s}",
    };
    inline for (.{ sound, broken }, .{ false, true }) |cases, refused| for (cases) |source| {
        const text = try std.mem.concat(std.testing.allocator, u8, &.{ source, decl });
        defer std.testing.allocator.free(text);
        errdefer std.debug.print("{s}\n", .{source});
        try std.testing.expectEqual(refused, try check(text) != null);
    };
}

test "rust.body a conditionally const bound can be called, and only it in a const fn" {
    const decl = " #[lang=\"sized\"] trait Sized{} #[lang=\"destruct\"] const trait Destruct{} #[lang=\"tuple_trait\"] trait Tuple{} #[lang=\"fn_once\"] #[rustc_paren_sugar] const trait FnOnce<A:Tuple>{#[lang=\"fn_once_output\"] type Output; extern \"rust-call\" fn call_once(self,a:A)->Self::Output;}";
    try std.testing.expectEqual(null, try check("const fn f<F:[const] FnOnce(u8)->u8>(g:F)->u8{g(1)}" ++ decl));
    try std.testing.expectEqual(null, try check("fn f<F:FnOnce(u8)->u8>(g:F)->u8{g(1)}" ++ decl));
    try std.testing.expectEqual(typed.Code.not_const, try check("const fn f<F:FnOnce(u8)->u8>(g:F)->u8{g(1)}" ++ decl));
}

test "rust.body an empty payload needs no arm unless the value is behind a pointer" {
    const decl = " #[lang=\"sized\"] trait Sized{} enum R<T,E>{Ok(T),Err(E)} enum V{} union U{a:R<u8,!>} mod m{pub struct P(!);}";
    for ([_][]const u8{
        "fn f(r:R<u8,!>)->u8{match r{R::Ok(x)=>x}}",
        "fn f(r:R<u8,V>)->u8{let R::Ok(x)=r;x}",
        "fn f(r:R<u8,(u8,!)>)->u8{match r{R::Ok(x)=>x}}",
        "fn f(r:(R<u8,!>,u8))->u8{match r.0{R::Ok(x)=>x}}",
        "fn g()->R<u8,!>{loop{}} fn f()->u8{match g(){R::Ok(x)=>x}}",
    }) |source| {
        errdefer std.debug.print("{s}\n", .{source});
        const text = try std.mem.concat(std.testing.allocator, u8, &.{ source, decl });
        defer std.testing.allocator.free(text);
        try std.testing.expectEqual(null, try check(text));
    }
    for ([_][]const u8{
        "fn f(r:&R<u8,!>)->u8{match r{R::Ok(x)=>1}}",
        "fn f(r:&R<u8,!>)->u8{match *r{R::Ok(x)=>1}}",
        "fn f(r:&(R<u8,!>,u8))->u8{match r.0{R::Ok(x)=>1}}",
        "fn f(r:R<u8,&!>)->u8{match r{R::Ok(x)=>x}}",
        "fn f<E>(r:R<u8,E>)->u8{match r{R::Ok(x)=>x}}",
        "fn f(r:R<u8,m::P>)->u8{match r{R::Ok(x)=>x}}",
        "fn f(r:U)->u8{unsafe{match r.a{R::Ok(x)=>1}}}",
    }) |source| {
        errdefer std.debug.print("{s}\n", .{source});
        const text = try std.mem.concat(std.testing.allocator, u8, &.{ source, decl });
        defer std.testing.allocator.free(text);
        try std.testing.expectEqual(typed.Code.non_exhaustive, try check(text));
    }
}

test "rust.body only a default type leaves its projection open, and the attribute exempts one body" {
    const decl = " #[lang=\"sized\"] trait Sized{} struct R<A>(A); trait Fast{}";
    try std.testing.expectEqual(null, try check("fn f<A>(r:R<A>)->A{r.n()} trait M{type I;fn n(self)->Self::I;} impl<A> M for R<A>{type I=A;default fn n(self)->A{loop{}}}" ++ decl));
    try std.testing.expect(try check("fn f<A>(r:R<A>)->A{r.n()} trait M{type I;fn n(self)->Self::I;} impl<A> M for R<A>{default type I=A;default fn n(self)->Self::I{loop{}}}" ++ decl) != null);
    try std.testing.expectEqual(null, try check("#[rustc_do_not_const_check] const fn f()->u8{g()} fn g()->u8{1}" ++ decl));
    try std.testing.expectEqual(typed.Code.not_const, try check("const fn f()->u8{g()} fn g()->u8{1}" ++ decl));
}

test "rust.body an object with for<'a> takes what holds for every lifetime" {
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="unsize"] trait Unsize<T:?Sized>{} #[lang="tuple_trait"] trait Tuple{}
        \\ #[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A:Tuple>{#[lang="fn_once_output"] type Output;} #[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A:Tuple>:FnOnce<A>{} #[lang="fn"] #[rustc_paren_sugar] trait Fn<A:Tuple>:FnMut<A>{}
        \\ fn call<R>(_:&dyn Fn(&u8)->R)->R{loop{}} fn get(x:&u8)->u8{*x} fn wide(x:&u16)->u8{0}
        \\ struct Own<T:?Sized>(T); #[lang="coerce_unsized"] trait CoerceUnsized<T>{} impl<T:?Sized+Unsize<U>,U:?Sized> CoerceUnsized<Own<U>> for Own<T>{} fn own<T>(x:T)->Own<T>{Own(x)}
        \\ trait Send{} impl Send for u8{} trait P<'a>{fn put(&self,x:&'a u8)->&'a u8;} struct S; impl<'a> P<'a> for S{fn put(&self,x:&'a u8)->&'a u8{x}} fn takes(_:&dyn for<'a> P<'a>){}
    ;
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f()->u8{call(&get)}", null },
        .{ "fn f()->u8{call(&|x|*x)}", null },
        .{ "fn f()->u8{call(&|x:&u8|*x)}", null },
        .{ "fn f(k:u8)->u8{call(&|x|get(x)+k)}", null },
        .{ "fn f()->Own<dyn Fn(&u8)->u8>{own(|x|*x)}", null },
        .{ "fn f<F:Fn(&u8)->u8>(g:F)->Own<dyn Fn(&u8)->u8>{own(g)}", null },
        .{ "fn f<'x>(d:&dyn for<'a> P<'a>,x:&'x u8)->&'x u8{takes(d); d.put(x)}", null },
        .{ "fn f(){takes(&S)}", null },
        .{ "fn f()->u8{call(&wide)}", .unsatisfied_bound },
        .{ "fn f()->u16{call::<u16>(&get)}", .unsatisfied_bound },
        .{ "fn f<F:Fn(&u16)->u8>(g:F)->Own<dyn Fn(&u8)->u8>{own(g)}", .unsatisfied_bound },
        .{ "fn f(){takes(&1u8)}", .unsatisfied_bound },
    };
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        const source = try std.mem.concat(std.testing.allocator, u8, &.{ case[0], decl });
        defer std.testing.allocator.free(source);
        try std.testing.expectEqual(case[1], try check(source));
    }
}

test "rust.body coerce arms, operands and tuple parts to the type that is wanted there" {
    const t = std.testing;
    const defs = " #[lang=\"sized\"] trait S{} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target;fn deref(&self)->&Self::Target;}" ++
        " #[lang=\"eq\"] trait Eq<R=Self>{fn eq(&self,r:&R)->bool;fn ne(&self,r:&R)->bool{loop{}}} impl<A:Eq<B>,B> Eq<&B> for &A{fn eq(&self,r:&&B)->bool{loop{}}}" ++
        " struct V; struct W; impl D for V{type Target=W;fn deref(&self)->&W{loop{}}} fn w(x:&W){} fn a(x:&mut u8){} fn b(x:&mut u8){} fn c(x:&u8){} fn p(f:fn(&mut u8)){}" ++
        " trait I{type X;} struct H<T>{x:T} impl I for u8{type X=H<u8>;} impl I for u16{type X=(&'static u8,u8);} fn two<T:I>(_:T,_:T::X){}";
    const cases = [_]struct { []const u8, ?@import("../body/typed.zig").Code }{
        .{ "fn f(x:bool){p(if x {a} else {b})}", null },
        .{ "fn f(x:bool,i:&mut u8){(match x {true=>a,false=>b})(i)}", null },
        .{ "fn f(x:bool){let g=if x {a} else {c};}", .mismatched_types },
        // Behind any number of references.
        .{ "fn f(x:&V){w(&x)}", null },
        .{ "fn f(x:&V){w(&&&x)}", null },
        .{ "fn f(x:&H<u8>){w(&x)}", .mismatched_types },
        // The one impl for references says that the right side is a shared one.
        .{ "fn f<K:Eq>(x:K,y:&mut K)->bool{&x==y}", null },
        .{ "fn f<K:Eq>(x:K,y:K)->bool{&x==y}", .mismatched_types },
        // An associated type is known by its value, in a parameter and in an argument.
        .{ "fn f(x:&<u8 as I>::X)->u8{x.x}", null },
        .{ "fn f(x:&'static mut u8){two(1u16,(x,1))}", null },
    };
    inline for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check(case[0] ++ defs));
    }
}

test "rust.body a macro in a body names an associated type of the function's parameter" {
    const defs = " #[lang=\"sized\"] trait S{} trait Ar{type I; type J:Ar;} fn size<T>()->usize{0} macro_rules! m{($($t:tt)*)=>{$($t)*}}";
    inline for (.{
        "fn f<A>()->usize where A:Ar{m!(size::<A::I>())}",
        "struct V<A:Ar>(A); impl<A:Ar> V<A>{fn f()->usize{m!(size::<(A::I,<A::J as Ar>::I)>())}}",
        "fn f<A:Ar>()->usize{m!(size::<<A as Ar>::J>())}",
    }) |text| try std.testing.expectEqual(null, try check(text ++ defs));
}

test "rust.body a deref step that is not taken owes nothing" {
    const defs = " #[lang=\"sized\"] trait S{} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target:?S; fn deref(&self)->&Self::Target;} trait Ar{type I;} struct V<A:Ar>(A); impl<A:Ar> D for V<A>{type Target=[A::I]; fn deref(&self)->&[A::I]{loop{}}} impl<A:Ar> V<A>{fn new()->V<A>{loop{}} fn grow(&mut self,_:usize){}}";
    try std.testing.expectEqual(null, try check("fn f<A:Ar>(n:usize)->V<A>{let mut v=V::new(); v.grow(n); v}" ++ defs));
}

test "rust.body find a method on an opaque type, and behind an associated type in its impl header" {
    const t = std.testing;
    const defs = " #[lang=\"sized\"] trait S{} trait P<I>{fn go(&self,_:&I)->u8{0}} trait It{fn go(&self,_:u8)->bool{true}} impl<T:It> It for &T{} struct A<T>(T); impl<T> P<T> for A<T>{} fn a<T>()->A<T>{loop{}}" ++
        " fn hide<I,F:P<I>>(f:F)->impl P<I>{f} trait Try{type Output;} struct C<B,X>(B,X); impl<R:Try> C<R,R::Output>{fn done(self)->R{loop{}}} impl Try for u8{type Output=bool;}" ++
        " trait Q<I,O>{fn run(&mut self,i:&mut I)->O;} trait St{type T;} struct V<P,I,O>(P,I,O); impl<P:Q<I,O>,I,O> Q<I,u8> for V<P,I,O>{fn run(&mut self,i:&mut I)->u8{0}} fn val<P:Q<I,O>,I,O>(p:P)->V<P,I,O>{loop{}}" ++
        " struct L; impl<I:St> Q<I,I::T> for L{fn run(&mut self,i:&mut I)->I::T{loop{}}} fn lit<I:St>()->impl Q<I,<I as St>::T>{L} fn wrap<I,O>(p:impl Q<I,O>)->impl Q<I,O>{p}";
    const cases = [_]struct { []const u8, ?@import("../body/typed.zig").Code }{
        // Its bounds are all that is known of an opaque type, so `It` is not a candidate.
        .{ "fn f(i:&u16)->u8{hide(a()).go(i)}", null },
        .{ "fn f(c:C<u8,bool>)->u8{c.done()}", null },
        .{ "fn f<R:Try>(c:C<R,R::Output>)->R{c.done()}", null },
        .{ "fn f(c:C<u8,u8>)->u8{c.done()}", .no_method },
        // The only impl or bound names `I::T` before anything says what `I` is.
        .{ "fn f<I:St>(i:&mut I)->I::T{wrap(L).run(i)}", null },
        .{ "fn f<I:St>(i:&mut I)->u8{wrap(L).run(i)}", .mismatched_types },
        .{ "fn f<I:St>(i:&mut I)->u8{val(lit()).run(i)}", null },
        .{ "fn f<I>(i:&mut I)->u8{val(lit()).run(i)}", .unsatisfied_bound },
    };
    inline for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check(case[0] ++ defs));
    }
}
