const std = @import("std");

test "rust.types.solve trait aliases require every bound and associated equality" {
    const t = @import("std").testing;
    const check = @import("../solve.zig").check;
    const defs = " #[lang=\"sized\"] trait S {} trait A {type X;} trait B {} trait Both=A<X=u8>+B; fn need<T:Both>(_:T){} struct V; impl A for V{type X=u8;}";
    try t.expect(try check("fn f(){need(V)}" ++ defs ++ " impl B for V{}") == null);
    try t.expect(try check("fn f(){need(V)}" ++ defs) == .unsatisfied_bound);
    try t.expect(try check("fn f(){need(W)}" ++ defs ++ " struct W; impl B for W{} impl A for W{type X=u16;}") == .unsatisfied_bound);
}

test "rust.types.solve a type around an associated type without a value decides" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs = " #[lang=\"sized\"] trait S{} trait A{type X;} trait B{} impl B for &u8{} trait C{} impl<T> C for &T{} fn need<T:C>(_:T){} fn exact<T:B>(_:T){}";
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
}

test "rust.types.solve a const callable bound asks the signature of the function item" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs = "#[lang=\"sized\"] trait S{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] const trait O<A:Tu>{#[lang=\"fn_once_output\"] type Output;} " ++
        "const trait A{fn n(self)->u8;} struct V; struct N(u8); struct P; impl const A for V{fn n(self)->u8{1}} impl A for P{fn n(self)->u8{1}}" ++
        "const fn need<X:Tu,F:const O<X,Output=R>,R>(_:X,_:F){} const fn c(x:u8)->bool{true} fn r(x:u8)->bool{true} const fn cond<T:[const] A>(x:T)->u8{0} ";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        .{ "need((0u8,),c)", null },
        .{ "need((0u8,),r)", .unsatisfied_bound },
        .{ "need((true,),c)", .unsatisfied_bound },
        .{ "need((0u8,),N)", null },
        .{ "need((0u8,),c as fn(u8)->bool)", .unsatisfied_bound },
        .{ "need((V,),V::n)", null },
        .{ "need((P,),P::n)", .unsatisfied_bound },
        .{ "need((V,),cond::<V>)", null },
        .{ "need((P,),cond::<P>)", .unsatisfied_bound },
    };
    inline for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check("fn f(){" ++ case[0] ++ "} " ++ defs));
    }
}

test "rust.types.solve compare associated types on both sides of a bound" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs = "fn f(){need(V)} #[lang=\"sized\"] trait S{} trait A{type X;} struct V; struct W; impl A for V{type X=u8;} fn need<T:A<X=<W as A>::X>>(_:T){}";
    try t.expect(try check(defs ++ " impl A for W{type X=u8;}") == null);
    try t.expect(try check(defs ++ " impl A for W{type X=u16;}") == .projection_mismatch);
}

test "rust.types.solve settle what only a where clause, a closure or a computed length decides" {
    const t = std.testing;
    const check = @import("../solve.zig").check;
    const defs = "#[lang=\"sized\"] trait S{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] trait O<A:Tu>{#[lang=\"fn_once_output\"] type Output;} " ++
        "trait It{type X; fn map<G:O<(Self::X,)>>(self,g:G);} struct C<I>(I); struct R<'a>(&'a u8); impl<'a> It for R<'a>{type X=&'a u8;} impl<'a,I:It<X=&'a T>,T:'a> It for C<I>{type X=T;} " ++
        "trait P<'a>{type Z; } trait Rev<'a>{} struct Zs<'a>(&'a u8); impl<'a> Rev<'a> for Zs<'a>{} impl<'a> P<'a> for u8{type Z=Zs<'a>;} impl<'a> P<'a> for u16{type Z=Zs<'static>;} fn rev<T>(_:T) where for<'a> T:P<'a,Z:Rev<'a>>{} " ++
        "trait Pat{} impl Pat for u8{} impl<F:O<(u8,),Output=bool>> Pat for F{} fn find<T:Pat>(_:T){} fn eat(_:u8)->bool{true} " ++
        "trait D{fn d()->Self;} trait Never{} impl<T:Never> D for T{fn d()->T{loop{}}} impl D for [u8;4-1]{fn d()->[u8;4-1]{loop{}}} impl D for [u8;4-2]{fn d()->[u8;4-2]{loop{}}} " ++
        "struct Two{a:u8,b:bool} impl D for Two{fn d()->Two{loop{}}} unsafe fn risky()->u8{1} ";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        .{ "C(R(&1)).map(|x|{let y:u8=x;})", null },
        .{ "C(R(&1)).map(|x|{let y:bool=x;})", .mismatched_types },
        .{ "rev(1u8)", null },
        .{ "find(|c| eat(c))", null },
        .{ "find(|c|{let x:u8=c; true})", null },
        .{ "find(|c|{1u8})", .unsatisfied_bound },
        .{ "let x:[u8;3]=D::d();", null },
        .{ "let x:[u8;4]=D::d();", .unsatisfied_bound },
        .{ "let x=Two{a:1,..D::d()};", null },
        .{ "let x=Two{a:1,..true};", .mismatched_types },
        .{ "unsafe{const{risky()};}", .not_const },
        .{ "const{risky()};", .needs_unsafe },
        .{ "const{|x:u8|eat(x)};", null },
    };
    inline for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check("fn f(){" ++ case[0] ++ "} " ++ defs));
    }
}
