const std = @import("std");
const debug = std.debug;

test "rust.types.solve trait aliases require every bound and associated equality" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs =
        " #[lang=\"sized\"] trait S {} trait A {type X;} trait B {} trait Both=A<X=u8>+B; fn need<T:Both>(_:T){} struct V; impl A for V{type X=u8;}";
    try t.expect(try check("fn f(){need(V)}" ++ defs ++ " impl B for V{}") == null);
    try t.expect(try check("fn f(){need(V)}" ++ defs) == .unsatisfied_bound);
    try t.expect(try check("fn f(){need(W)}" ++
        defs ++
        " struct W; impl B for W{} impl A for W{type X=u16;}") == .projection_mismatch);
}

test "rust.types.solve a type around an associated type without a value decides" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs =
        " #[lang=\"sized\"] trait S{} trait A{type X;} trait B{} impl B for &u8{} trait C{} impl<T> C for &T{} fn need<T:C>(_:T){} fn exact<T:B>(_:T){}";
    try t.expect(try check("fn f<T:A>(x:&T::X){need(x)}" ++ defs) == null);
    try t.expect(try check("fn f<T:A>(x:&T::X){exact(x)}" ++ defs) == .unsatisfied_bound);
    try t.expect(try check("fn f<T:A<X=u8>>(x:&T::X){exact(x)}" ++ defs) == null);
}

test "rust.types.solve const trait calls require a const implementation or conditional bound" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs = " #[lang=\"sized\"] trait S{} const trait A{fn n(&self)->u8;} struct V;";
    try t.expect(try check("const fn f(v:&V)->u8{v.n()}" ++ defs ++ " impl const A for V{fn n(&self)->u8{1}}") == null);
    try t.expect(try check("const fn f(v:&V)->u8{v.n()}" ++ defs ++ " impl A for V{fn n(&self)->u8{1}}") == .not_const);
    try t.expect(try check("const fn f<T:[const] A>(v:&T)->u8{v.n()}" ++ defs) == null);
    try t.expect(try check("const fn f<T:A>(v:&T)->u8{v.n()}" ++ defs) == .not_const);
    // An inherent `const impl` makes its functions const, under the bounds of the block.
    const block = defs ++
        " struct P; struct W<T>(T); impl const A for V{fn n(&self)->u8{1}} impl A for P{fn n(&self)->u8{1}} const impl<T:[const] A> W<T>{fn m(v:&T)->u8{v.n()}} impl W<u8>{fn r()->u8{1}}";
    try t.expectEqual(null, try check("const fn f(v:&V)->u8{W::<V>::m(v)}" ++ block));
    try t.expectEqual(.unsatisfied_bound, try check("const fn f(v:&P)->u8{W::<P>::m(v)}" ++ block));
    try t.expectEqual(null, try check("fn f(v:&P)->u8{W::<P>::m(v)}" ++ block));
    try t.expectEqual(.not_const, try check("const fn f()->u8{W::<u8>::r()}" ++ block));
    try t.expectEqual(null, try check("const impl<T:[const] A> W<T>{fn m(v:&T)->u8{v.n()}} struct W<T>(T);" ++ defs));
    try t.expectEqual(.not_const, try check("const impl<T:A> W<T>{fn m(v:&T)->u8{v.n()}} struct W<T>(T);" ++ defs));
}

test "rust.types.solve the bodies of a const trait and its const impls run in constants" {
    const t = std.testing;
    const solve = @import("../solve.zig");
    const defs =
        " #[lang=\"sized\"] trait S{} const trait A{fn n(&self)->u8;} struct V; struct W<T>(T); fn r()->u8{1} const fn c()->u8{1}" ++
        " #[lang=\"deref\"] const trait Deref{#[lang=\"deref_target\"] type Target:?S; fn deref(&self)->&Self::Target;} struct D(V); struct E(V); impl V{const fn k(&self)->u8{1}}" ++
        " const impl Deref for D{type Target=V;fn deref(&self)->&V{&self.0}} impl Deref for E{type Target=V;fn deref(&self)->&V{&self.0}}" ++
        " const trait M{#[rustc_non_const_trait_method] fn n(&self)->u8{1} fn m(&self)->u8{1}} const impl M for V{} ";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        .{ "const impl A for V{fn n(&self)->u8{c()}}", null },
        .{ "const impl A for V{fn n(&self)->u8{r()}}", .not_const },
        .{ "impl A for V{fn n(&self)->u8{r()}}", null },
        .{ "const impl<T:[const] A> A for W<T>{fn n(&self)->u8{self.0.n()}}", null },
        .{ "const impl<T:A> A for W<T>{fn n(&self)->u8{self.0.n()}}", .not_const },
        .{
            "const impl B for V{fn m<T:[const] A>(&self,t:&T)->u8{t.n()}} const trait B{fn m<T:[const] A>(&self,t:&T)->u8;}",
            null,
        },
        .{ "const trait B{fn n(&self)->u8{self.m()} fn m(&self)->u8;}", null },
        .{ "const trait B{fn n(&self)->u8{r()}}", .not_const },
        .{ "trait B{fn n(&self)->u8{r()}}", null },
        .{ "const trait B{#[rustc_non_const_trait_method] fn n(&self)->u8{r()}}", null },
        // The impl's own body is checked all the same.
        .{
            "const impl B for V{fn n(&self)->u8{r()}} const trait B{#[rustc_non_const_trait_method] fn n(&self)->u8;}",
            .not_const,
        },
        .{ "const fn f(v:&V)->u8{M::m(v)}", null },
        .{ "const fn f(v:&V)->u8{M::n(v)}", .not_const },
        .{ "const fn f<T:[const] M>(v:&T)->u8{M::n(v)}", .not_const },
        .{ "const fn f(d:&D)->u8{d.k()}", null },
        .{ "const fn f(d:&E)->u8{d.k()}", .not_const },
    };
    inline for (cases) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try solve.check(case[0] ++ defs));
    }
    const block = "#[lang=\"sized\"] trait S{} struct V; const impl V{";
    try t.expectEqual(null, try solve.items(block ++ "fn x()->u8{1}}"));
    try t.expectEqualStrings("redundant const in a const impl", (try solve.items(block ++ "const fn x()->u8{1}}")).?);
}

test "rust.types.solve a const callable bound asks the signature of the function item" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const gate = "#![feature(const_closures)] ";
    const defs =
        "#[lang=\"sized\"] trait S{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] const trait O<A:Tu>{#[lang=\"fn_once_output\"] type Output;} " ++
        "const trait A{fn n(self)->u8;} struct V; struct N(u8); struct P; impl const A for V{fn n(self)->u8{1}} impl A for P{fn n(self)->u8{1}}" ++
        "const fn need<X:Tu,F:const O<X,Output=R>,R>(_:X,_:F){} const fn c(x:u8)->bool{true} fn r(x:u8)->bool{true} const fn cond<T:[const] A>(x:T)->u8{0} const fn may<X:Tu,F:[const] O<X,Output=R>,R>(_:X,_:F){} ";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        .{ "need((0u8,),c)", null },
        .{ "need((0u8,),r)", .unsatisfied_bound },
        .{ "need((true,),c)", .call_inputs },
        .{ "need((0u8,),N)", null },
        .{ "need((0u8,),c as fn(u8)->bool)", .unsatisfied_bound },
        .{ "need((V,),V::n)", null },
        .{ "need((P,),P::n)", .unsatisfied_bound },
        .{ "need((V,),cond::<V>)", null },
        .{ "need((P,),cond::<P>)", .unsatisfied_bound },
        // The arguments of the call say what `T` is.
        .{ "need((V,),cond)", null },
        .{ "need((P,),cond)", .unsatisfied_bound },
        .{ "need((0u8,),const |x| x)", null },
        .{ "need((0u8,),const |x| c(x))", null },
        .{ "need((0u8,),const |x| r(x))", .not_const },
        .{ "need((0u8,),|x| c(x))", .unsatisfied_bound },
        .{ "let g=const |x:u8| c(x); need((0u8,),g)", null },
    };
    inline for (cases) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check(gate ++ "fn f(){" ++ case[0] ++ "} " ++ defs));
    }
    // The closure is as const as the bounds it is written under.
    try t.expectEqual(null, try check(gate ++ "const fn f<T:[const] A>(v:T){may((v,),const |x| x.n())} " ++ defs));
    try t.expectEqual(
        .unsatisfied_bound,
        try check(gate ++ "const fn f<T:[const] A>(v:T){need((v,),const |x| x.n())} " ++ defs),
    );
    try t.expectEqual(.not_const, try check(gate ++ "const fn f<T:A>(v:T){may((v,),const |x| x.n())} " ++ defs));
}

test "rust.types.solve compare associated types on both sides of a bound" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs =
        "fn f(){need(V)} #[lang=\"sized\"] trait S{} trait A{type X;} struct V; struct W; impl A for V{type X=u8;} fn need<T:A<X=<W as A>::X>>(_:T){}";
    try t.expect(try check(defs ++ " impl A for W{type X=u8;}") == null);
    try t.expect(try check(defs ++ " impl A for W{type X=u16;}") == .projection_mismatch);
}

// Every row was run through rustc.
test "rust.types.solve give one fn pointer its own lifetime at each depth" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    // `Own` stands once by itself and once inside of `for<'x>`.
    const defs =
        " #[lang=\"sized\"] trait S{} trait P<T>{type X;} struct V; impl<T> P<T> for V{type X=T;} type Of<U>=for<'y> fn(&'y u8,<U as P<&'y u8>>::X); type Own=Of<V>; " ++
        "type Last=(Own,for<'x> fn(&'x u8,Own)); type First=(for<'x> fn(&'x u8,Own),Own); trait Is<T>{} fn need<T>() where V:Is<T>{} ";
    const near = "for<'x> fn(&'x u8,for<'y> fn(&'y u8,&'y u8))";
    const far = "for<'x> fn(&'x u8,for<'y> fn(&'y u8,&'x u8))";
    const alone = "for<'y> fn(&'y u8,&'y u8)";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        .{ "fn f(){need::<Last>()} impl Is<(" ++ alone ++ "," ++ near ++ ")> for V{}", null },
        .{ "fn f(){need::<First>()} impl Is<(" ++ near ++ "," ++ alone ++ ")> for V{}", null },
        .{ "fn f(){need::<Last>()} impl Is<(" ++ alone ++ "," ++ far ++ ")> for V{}", .unsatisfied_bound },
        .{ "fn f(){need::<First>()} impl Is<(" ++ far ++ "," ++ alone ++ ")> for V{}", .unsatisfied_bound },
        // The value is not known here.
        .{
            "fn f<U:for<'z> P<&'z u8>>(_:(for<'x> fn(&'x u8,Of<U>),Of<U>)){}",
            null,
        },
    };
    inline for (cases) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check(case[0] ++ defs));
    }
}

test "rust.types.solve settle what only a where clause, a closure or a computed length decides" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs =
        "#[lang=\"sized\"] trait S{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] trait O<A:Tu>{#[lang=\"fn_once_output\"] type Output;} " ++
        "trait It{type X; fn map<G:O<(Self::X,)>>(self,g:G);} struct C<I>(I); struct R<'a>(&'a u8); impl<'a> It for R<'a>{type X=&'a u8;} impl<'a,I:It<X=&'a T>,T:'a> It for C<I>{type X=T;} " ++
        "trait P<'a>{type Z; } trait Rev<'a>{} struct Zs<'a>(&'a u8); impl<'a> Rev<'a> for Zs<'a>{} impl<'a> P<'a> for u8{type Z=Zs<'a>;} impl<'a> P<'a> for u16{type Z=Zs<'static>;} fn rev<T>(_:T) where for<'a> T:P<'a,Z:Rev<'a>>{} " ++
        "trait Pat{} impl Pat for u8{} impl<F:O<(u8,),Output=bool>> Pat for F{} fn find<T:Pat>(_:T){} fn eat(_:u8)->bool{true} " ++
        "trait D{fn d()->Self;} trait Never{} impl<T:Never> D for T{fn d()->T{loop{}}} impl D for [u8;4-1]{fn d()->[u8;4-1]{loop{}}} impl D for [u8;4-2]{fn d()->[u8;4-2]{loop{}}} " ++
        "trait Out<'a>{type O;} impl<'a> Out<'a> for u8{type O=&'a u8;} trait Lend{type L<'a>; fn lend<'a>(self,x:&'a u8)->Self::L<'a>;} impl Lend for u8{type L<'a>=&'a u8; fn lend<'a>(self,x:&'a u8)->&'a u8{x}} " ++
        "fn ptr(p:for<'a> fn(&'a u8)-><u8 as Out<'a>>::O)->for<'a> fn(&'a u8)->&'a u8{p} fn open<T:for<'a> Out<'a>>(p:for<'a> fn(&'a T)-><T as Out<'a>>::O,x:&T){p(x);} fn pick(x:&u8)->&u8{x} fn wide(x:&u8)->&bool{loop{}} " ++
        "struct Two{a:u8,b:bool} impl D for Two{fn d()->Two{loop{}}} unsafe fn risky()->u8{1} " ++
        "#[lang=\"copy\"] trait Cp{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} enum Sign{Up=7,Down=-3} struct Of<const Which:Sign>; struct Num<const N:i8>; struct Wide<const N:isize>; const LOW:i8=-128; trait Is<T>{} impl<T> Is<T> for T{} fn same<T,U:Is<T>>(){} ";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        .{ "C(R(&1)).map(|x|{let y:u8=x;})", null },
        .{ "C(R(&1)).map(|x|{let y:bool=x;})", .mismatched_types },
        .{ "rev(1u8)", null },
        .{ "find(|c| eat(c))", null },
        .{ "find(|c|{let x:u8=c; true})", null },
        .{ "find(|c|{1u8})", .projection_mismatch },
        .{ "let x:[u8;3]=D::d();", null },
        .{ "let x:[u8;4]=D::d();", .unsatisfied_bound },
        .{ "let x=Two{a:1,..D::d()};", null },
        .{ "let x=Two{a:1,..true};", .mismatched_types },
        .{ "unsafe{const{risky()};}", .not_const },
        .{ "const{risky()};", .needs_unsafe },
        .{ "const{|x:u8|eat(x)};", null },
        .{ "let x:&u8=ptr(pick)(&1);", null },
        .{ "let x:&u8=ptr(wide)(&1);", .mismatched_types },
        .{ "open::<u8>(pick,&1)", null },
        .{ "let x:&u8=1u8.lend(&1);", null },
        .{ "same::<Of<{Sign::Down}>,Of<{Sign::Down}>>()", null },
        .{ "same::<Of<{Sign::Down}>,Of<{Sign::Up}>>()", .unsatisfied_bound },
        .{ "same::<Num<{-1}>,Num<-1>>()", null },
        .{ "same::<Num<-128>,Num<LOW>>()", null },
        .{ "same::<Wide<{-1}>,Wide<-1>>()", null },
        .{ "same::<Num<{-1}>,Num<1>>()", .unsatisfied_bound },
        .{ "same::<Wide<0x1_0000_0000_0000_0005>,Wide<5>>()", null },
    };
    inline for (cases) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check("fn f(){" ++ case[0] ++ "} " ++ defs));
    }
}

test "rust.types.solve match an impl header around the associated types in it" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs =
        "#[lang=\"sized\"] trait S{} trait A{type X;} impl A for u8{type X=u16;} struct M<T>(T); struct H<T>(T); " ++
        "trait D<'a,T>{} impl<T:A> D<'_,H<T>> for M<T::X>{} trait E<T>{} impl<T:A> E<H<T>> for M<T::X>{} " ++
        "fn any<T,V:for<'a> D<'a,H<T>>>(){} fn one<T,V:E<H<T>>>(){} ";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        // The goal's own region has to reach the header, and T is known only from the second argument.
        .{ "fn f<T:A>(){any::<T,M<T::X>>()}", null },
        .{ "fn f<T:A,V:A>(){any::<T,M<V::X>>()}", .unsatisfied_bound },
        .{ "fn f(){any::<u8,M<u16>>()}", null },
        .{ "fn f(){one::<u8,M<u16>>()}", null },
        .{ "fn f(){one::<u8,M<u8>>()}", .unsatisfied_bound },
        .{ "fn f(){one::<u16,M<u16>>()}", .unsatisfied_bound },
    };
    inline for (cases) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check(case[0] ++ " " ++ defs));
    }
}

test "rust.types.solve each part of a goal waits for what the other parts decide" {
    const check = @import("../solve.zig").check;
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"copy\"] trait Cy{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} " ++
        "#[lang=\"fn_once\"] #[rustc_paren_sugar] trait O<A:Tu>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait M<A:Tu>:O<A>{} " ++
        "trait P{type X;type E;} struct Bi<I>(I); struct Cp<T>(T); impl<I> P for Bi<I>{type X=Cp<I>;type E=u8;} trait Of<T>{} impl<I> Of<<Bi<I> as P>::X> for Bi<I>{} fn of<A:Of<B>,B>(){} fn same<A:P,B:P<E=A::E>>(){} " ++
        "trait N{fn last(self)->u8 where Self:S;} impl<T> !N for [T]{} struct V<T>(T); impl<T> [T]{fn last(&self)->&T{loop{}}} impl<T> V<T>{fn new()->V<T>{loop{}} fn put(&self,t:T){} fn all(&self)->&[T]{loop{}}} " ++
        "#[lang=\"add\"] trait A<R>{type Out;fn add(self,r:R)->Self::Out;} impl A<u8> for u8{type Out=u8;fn add(self,r:u8)->u8{r}} impl A<u32> for u32{type Out=u32;fn add(self,r:u32)->u32{r}} impl<'a> A<&'a str> for V<u8>{type Out=u8;fn add(self,r:&'a str)->u8{1}} " ++
        "trait Id{type This:?S;} trait Tr{type A:Id<This:Cy>;} fn cp<T:Cy>(t:T){} fn id<T>(t:T)->T{t} fn call<F:M(u8)->u8>(f:F){} fn once<F:O(u8)->u8>(f:F)->F{f} fn mut_<F:M(u8)->u8>(f:F)->F{f} fn both<F:O(u8)->u8+M(u8)->u8>(f:F)->F{f} enum K{L{a:V<u8>,b:u8},R(u8)} struct G<T:?S>(*const T); type Ga<T>=G<T>; impl<T:?S> G<T>{fn mk(){}} struct L<const Z:usize>(u8); const Z:usize=3; " ++
        "#[lang=\"unsize\"] trait Un<T:?S>{} #[lang=\"coerce_unsized\"] trait Co<T>{} fn stat(x:&'static u8)->u8{1} fn take<X:O<(&'static u8,),Output=u8>>(x:X){} ";
    const Code = @import("../../body/typed.zig").Code;
    inline for ([_]struct { []const u8, ?Code }{
        .{ "fn f<T>(){of::<Bi<T>,Cp<T>>()}", null },
        .{ "fn f<T>(){of::<Bi<T>,Cp<u8>>()}", .unsatisfied_bound },
        .{ "fn f<E,A:P<E=E>,B:P<E=E>>(){same::<A,B>()}", null },
        .{ "fn f<E,X,A:P<E=E>,B:P<E=X>>(){same::<A,B>()}", .projection_mismatch },
        .{ "fn f(){let v=V::new(); v.all().last(); v.put(1u8)}", null },
        .{ "fn f(n:u32)->u32{let x=id(1); id(x)+n}", null },
        .{ "fn f(n:u32)->u32{let x=1; let y:&u8=&x; x+n}", .mismatched_types },
        .{ "fn f(v:V<u8>,s:&&str)->u8{v+s}", null },
        .{ "fn f(v:V<u8>,s:&u8)->u8{v+s}", .mismatched_types },
        .{ "fn f(k:K){call(|n|match k{K::L{b,..}=>b,K::R(b)=>b})}", null },
        .{ "fn f(k:K){call(|n|{if let K::L{b,..}=k{b}else{n}})}", null },
        .{ "fn f(k:K){call(|n|match k{K::L{a,b}=>b,K::R(b)=>b})}", .moved_capture },
        .{ "fn f(k:K){call(|n|match {k}{K::L{b,..}=>b,K::R(b)=>b})}", .moved_capture },
        .{ "fn f(){call(mut_(|n|n))}", null },
        .{ "fn f(){call(both(|n|n))}", null },
        .{ "fn f(){let c=|n:u8|n; call(once(c))}", null },
        .{ "fn f(){call(once(|n|n))}", .closure_kind },
        .{ "fn f<T:Tr>(x:<T::A as Id>::This) where <T::A as Id>::This:S{cp(x)}", null },
        .{ "fn f<T:Tr>(x:T::A) where T::A:Id<This=T::A>{cp(x)}", .unsatisfied_bound },
        // sec1 names its sizes so, and elliptic-curve says there that arrays of them are Copy.
        .{ "trait Ms:Id<This=Self::C>{type C;} fn f<T:Tr<A:Ms>>(x:<T::A as Ms>::C){cp(x)}", null },
        .{ "trait Ms:Id{type C;} fn f<T:Tr<A:Ms>>(x:<T::A as Ms>::C){cp(x)}", .unsatisfied_bound },
        .{
            "trait Ar{type E;} trait Ms:Id<This=Self::C>{type C:Ar;} trait Cu{type F:Id<This:Ar<E:Cy>>;} fn f<T:Cu<F:Ms>>(x:<<T::F as Ms>::C as Ar>::E){cp(x)}",
            null,
        },
        .{ "trait Ub{type B;} fn f<T:Tr+Ub>(x:T::B) where T::A:Id<This=T::B>{cp(x)}", .unsatisfied_bound },
        .{ "fn f<T:?S>(){Ga::<T>::mk()}", null },
        .{ "fn f(x:&'static L<Z>)->&'static L<3>{x}", null },
        .{ "fn f(x:&'static L<Z>)->&'static L<4>{x}", .mismatched_types },
        .{ "fn f(){take(stat)}", null },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try std.testing.expectEqual(case[1], try check(case[0] ++ defs));
    }
}
