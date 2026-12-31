const std = @import("std");
const t = std.testing;
const Edition = @import("../../ids.zig").Edition;
const Code = @import("../../body/typed.zig").Code;
const source = @import("../solve.zig");
const debug = std.debug;
// Fst<T, X> is T, so a receiver can name any X without changing its type.
const first_type = "trait First{type T;} impl<T,X> First for (T,X){type T=T;} type Fst<T,X>=<(T,X) as First>::T; ";
pub const receivers =
    "#[lang=\"legacy_receiver\"] trait Lr{} impl<T:?Sized> Lr for &T{} impl<T:?Sized> Lr for &mut T{} #[lang=\"deref\"] trait De{#[lang=\"deref_target\"] type Target:?Sized;} impl<T:?Sized> De for &T{type Target=T;} impl<T:?Sized> De for &mut T{type Target=T;} ";
const lang = " #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} impl Copy for u8{} ";

fn expectItems(edition: Edition, text: []const u8, want: ?[]const u8) !void {
    errdefer debug.print("{s}\n", .{text});
    try expectVerdict(try source.itemsIn(edition, text), want);
}

fn expectVerdict(got: ?[]const u8, want: ?[]const u8) !void {
    if (want) |code| try t.expectEqualStrings(code, got orelse return error.Accepted) else if (got) |code| {
        debug.print("{s}\n", .{code});
        return error.Refused;
    }
}

test "rust.items inferred named constants use the initializer signature rather than a use site" {
    const make = "const fn pair(below:u32)->[u32;2]{[below,below]} const PAIR = pair(below:30);";
    try t.expectEqual(null, try source.checkIn(.blaze2027, "fn first()->[u32;2]{PAIR}" ++ make ++ lang));
    try t.expectEqual(.mismatched_types, try source.checkIn(.blaze2027, "fn first()->bool{PAIR}" ++ make ++ lang));
    try t.expectEqual(
        null,
        try source.checkIn(.blaze2027, "fn first()->bool{COPY} const COPY = YES; const YES = { true };" ++ lang),
    );
    try t.expectEqual(null, try source.checkIn(.blaze2027, "fn first()->u16{N} const N = 0xf32u16;" ++ lang));
    try t.expectEqual(null, try source.checkIn(.blaze2027, "fn first()->u7{N} const N = 5u7;" ++ lang));
    try t.expectEqual(null, try source.checkIn(.blaze2027, "fn first()->f32{X} const X = 1.5f32;" ++ lang));
    inline for (.{ "const N = 1;", "const N = 0xf32;", "const N = make(); const fn make<T>()->T{loop{}}" }) |src|
        try expectItems(.blaze2027, src ++ lang, "E0282");
    try expectItems(.blaze2027, "const A = B; const B = A;" ++ lang, "E0391 ConstantCycle");
}

test "rust.items a path to a trait is a trait object before edition 2021" {
    const defs = lang ++ "trait E{} mod m{pub trait E{}} struct B<T:?Sized>(*const T); trait Has{type X;} ";
    inline for (.{
        "fn f(x:&E){}",
        "fn f(x:&m::E,y:&'static mut E){}",
        "fn f(x:B<E>)->*const E{x.0}",
        "impl Has for B<E>{type X=B<m::E>;}",
        "impl Has for E{type X=u8;}",
    }) |text| {
        try expectItems(.rust2015, defs ++ text, null);
        try expectItems(.rust2018, defs ++ text, null);
        try expectItems(.rust2021, defs ++ text, "E0782");
        try expectItems(.rust2024, defs ++ text, "E0782");
    }
    try t.expectEqual(null, try source.checkIn(.rust2018, "fn f(x:&dyn E){let y:&E=x;}" ++ defs));
}

test "rust.items a destructor that runs while compiling needs fields that end there" {
    const defs =
        " #[lang=\"pointee_sized\"] trait PointeeSized{} #[lang=\"meta_sized\"] trait MetaSized:PointeeSized{} #[lang=\"sized\"] trait Sized:MetaSized{} #[lang=\"copy\"] trait Copy{} impl Copy for u8{}" ++
        " #[lang=\"drop\"] const trait Drop{fn drop(&mut self);} #[lang=\"destruct\"] const trait Destruct:PointeeSized{} struct N; impl Drop for N{fn drop(&mut self){}} enum Option<T>{None,Some(T)}";
    inline for (.{
        .{ "struct A(N); const impl Drop for A{fn drop(&mut self){}}", "E0367" },
        .{ "struct A(N); impl Drop for A{fn drop(&mut self){}}", null },
        .{ "struct A(u8,Option<N>); const impl Drop for A{fn drop(&mut self){}}", "E0367" },
        .{ "struct A(u8,&'static N); const impl Drop for A{fn drop(&mut self){}}", null },
        .{ "struct A<T>(T); const impl<T> Drop for A<T>{fn drop(&mut self){}}", "E0367" },
        .{ "struct A<T>(T); const impl<T:[const] Destruct> Drop for A<T>{fn drop(&mut self){}}", null },
        .{ "struct A<T:Copy>(T); const impl<T:Copy> Drop for A<T>{fn drop(&mut self){}}", "E0367" },
        .{ "struct A<T>([T;0]); const impl<T> Drop for A<T>{fn drop(&mut self){}}", "E0367" },
    }) |case| try expectItems(.rust2024, case[0] ++ defs, case[1]);
}

test "rust.items a destructor or a refused auto trait is for the whole type" {
    const defs = lang ++
        " #[lang=\"drop\"] trait Drop{fn drop(&mut self);} auto trait Au{} trait B{} trait P{type X;} ";
    const body = "{fn drop(&mut self){}}";
    inline for (.{
        .{ "struct A<T>(T); impl<T> Drop for A<T>", null },
        .{ "struct A<T>(T); impl Drop for A<u8>", "E0366" },
        .{ "struct A<T,U>(T,U); impl<T> Drop for A<T,T>", "E0366" },
        .{ "struct A<T,U>(T,U); impl<U,T> Drop for A<T,U>", null },
        .{ "struct A<'a>(&'a u8); impl Drop for A<'static>", "E0366" },
        .{ "struct A<'a>(&'a u8); impl Drop for A<'_>", null },
        .{ "struct A<const N:usize>; impl Drop for A<3>", "E0366" },
        .{ "struct A<T>(T); impl<T:B> Drop for A<T>", "E0367" },
        .{ "struct A<T:B>(T); impl<X:B> Drop for A<X>", null },
        .{ "trait C:B{} struct A<T:C>(T); impl<X:C+B> Drop for A<X>", null },
        .{ "struct A<T:P>(T); impl<T:P<X=u8>> Drop for A<T>", "E0367" },
        .{ "struct A<T:P<X=u8>>(T); impl<T:P<X=u8>> Drop for A<T>", null },
        .{ "struct A<T:?Sized>(*const T); impl<T> Drop for A<T>", "E0367" },
        .{ "struct A<'a,'b>(&'a u8,&'b u8); impl<'a,'b:'a> Drop for A<'a,'b>", "E0367" },
        .{ "struct A<'a,'b:'a,'c:'b>(&'a u8,&'b u8,&'c u8); impl<'a,'b,'c:'a> Drop for A<'a,'b,'c>", null },
        .{ "struct A<'a,T>(&'a T); impl<'b,U:'b> Drop for A<'b,U>", null },
        .{ "struct A<'a,T>(&'a T); impl<'b,U:'static> Drop for A<'b,U>", "E0367" },
        .{ "struct A<T>(T); impl<'r,T:'r> Drop for A<T>", null },
        .{ "struct A(u8); impl Drop for &'static A", "E0120" },
    }) |case| try expectItems(.rust2024, defs ++ case[0] ++ body, case[1]);
    inline for (.{
        .{ "struct A<T>(T); impl<T> !Au for A<T>{}", null },
        .{ "struct A<T>(T); impl<T:B> !Au for A<T>{}", "E0367" },
        .{ "struct A<T,U>(T,U); impl<T> !Au for A<T,T>{}", "E0366" },
        .{ "struct A<T>(T); impl !Au for A<u8>{}", "E0366" },
        .{ "struct A<T>(T); impl !B for A<u8>{}", null },
        .{ "struct A(u8); impl Copy for A{} impl Drop for A{fn drop(&mut self){}}", "E0184" },
        .{ "struct A<T>(T); impl<T:Copy> Copy for A<T>{} impl<T> Drop for A<T>{fn drop(&mut self){}}", "E0184" },
    }) |case| try expectItems(.rust2024, defs ++ case[0], case[1]);
}

test "rust.items a Copy impl needs every field to be Copy" {
    const defs = lang ++ "struct N; ";
    inline for (.{
        .{ "struct A(u8); impl Copy for A{}", null },
        .{ "struct A(N); impl Copy for A{}", "E0204" },
        .{ "struct A<T>(T); impl<T:Copy> Copy for A<T>{}", null },
        .{ "struct A<T>(T); impl<T> Copy for A<T>{}", "E0204" },
        .{ "struct A<'a,T>(&'a T,*mut N); impl<'a,T> Copy for A<'a,T>{}", null },
        .{ "struct A<'a>(&'a mut u8); impl<'a> Copy for A<'a>{}", "E0204" },
        .{ "enum A{X(u8),Y{n:N}} impl Copy for A{}", "E0204" },
        .{ "struct A{unsafe n:u8} impl Copy for A{}", "E0200" },
        .{ "struct A{unsafe n:u8} unsafe impl Copy for A{}", null },
        .{ "struct A{n:u8} unsafe impl Copy for A{}", "E0199" },
        .{ "trait P{type X;} struct A<T:P>(T::X); impl<T:P> Copy for A<T> where T::X:Copy{}", null },
        .{ "trait P{type X;} struct A<T:P>(T::X); impl<T:P> Copy for A<T>{}", "E0204" },
    }) |case| try expectItems(.rust2024, defs ++ case[0], case[1]);
}

// Every row was run through the pinned rustc.
test "rust.items a Copy impl needs every field to be Copy for its lifetimes" {
    const defs = lang ++
        "struct F<'l>(&'l ()); impl Copy for F<'static>{} trait Q{} impl Q for &'static u8{} struct G<T>(T); impl<T:Q+Copy> Copy for G<T>{} struct T2<'a,'b>(&'a u8,&'b u8); impl<'a> Copy for T2<'a,'a>{} ";
    inline for (.{
        .{ "struct B<'l>(F<'l>); impl<'l> Copy for B<'l>{}", "E0204" },
        .{ "struct B<'l>(F<'l>); impl Copy for B<'static>{}", null },
        .{ "struct B<'l>(F<'l>); impl<'l> Copy for B<'l> where 'l:'static{}", null },
        .{ "struct B<'l>(F<'l>); impl<'l> Copy for B<'l> where F<'l>:Copy{}", null },
        .{ "struct B(F<'static>); impl Copy for B{}", null },
        .{ "struct B<'l>(G<&'l u8>); impl<'l> Copy for B<'l>{}", "E0204" },
        .{ "struct B(G<&'static u8>); impl Copy for B{}", null },
        .{ "struct B<'l>(&'l F<'l>); impl<'l> Copy for B<'l>{}", null },
        .{ "struct B<'l>(T2<'l,'l>); impl<'l> Copy for B<'l>{}", null },
        .{ "struct B<'l,'m>(T2<'l,'m>); impl<'l,'m> Copy for B<'l,'m>{}", "E0204" },
        .{ "struct B<'l,'m>(T2<'l,'m>); impl<'l> Copy for B<'l,'l>{}", null },
        .{ "struct B<'l,'m>(T2<'l,'m>); impl<'l:'m,'m:'l> Copy for B<'l,'m>{}", null },
        .{ "struct H<T>(T); impl<T:Copy+'static> Copy for H<T>{} struct B(H<fn(&u8)>); impl Copy for B{}", null },
        .{
            "struct H<T>(T); impl<T:Copy+'static> Copy for H<T>{} struct B<'l>(H<fn(&u8)>,H<&'l u8>); impl<'l> Copy for B<'l>{}",
            "E0204",
        },
        // rustc accepts this one: it tries each of the two clauses about `U::A`.
        .{
            "trait Kind{type A;} struct W<'g,T>(&'g u8,T); impl<'g,T:Copy+'g> Copy for W<'g,T>{} struct B<'l,'m,U:Kind>(W<'l,(fn(u8),*const U::A)>,&'m u8); impl<'l,'m,U:Kind<A:Copy+'m>+Copy+'l> Copy for B<'l,'m,U>{}",
            "GapTraitOpaque",
        },
        // It is E0204, but the parts of a function pointer do not refuse.
        .{
            "struct H<T>(T); impl<T:Copy+'static> Copy for H<T>{} struct B<'l>(H<fn(&'l u8)>); impl<'l> Copy for B<'l>{}",
            "GapTraitOpaque",
        },
    }) |case| try expectItems(.rust2024, defs ++ case[0], case[1]);
}

test "rust.items a Drop impl covers a whole type of its crate" {
    const dep =
        "#[lang=\"sized\"] pub trait Sized{} #[lang=\"copy\"] pub trait Copy{} impl Copy for u8{} #[lang=\"drop\"] pub trait Drop{fn drop(&mut self);} pub trait Clone{} pub struct V<T>(T); #[fundamental] pub struct Pin<T>(T);";
    const defs = "use dep::*; struct A; struct N<T>(T); trait Q{type X;} trait Z:Q{} ";
    // Every verdict is rustc's.
    for ([_]struct { []const u8, []const u8, ?[]const u8 }{
        .{ "", "&A", "E0120" },
        .{ "", "Pin<A>", "E0120" },
        .{ "", "dyn Q<X=u8>", "E0120" },
        .{ "", "A", null },
        .{ "type U=N<u8>;", "U", "E0366" },
        .{ "", "N<u8>", "E0366" },
        .{ "struct R<'a,'b>(&'a u8,&'b u8);", "<'a>R<'a,'a>", "E0366" },
        .{ "struct R<'a>(&'a u8);", "R<'static>", "E0366" },
        .{ "struct R<'a>(&'a u8);", "R<'_>", null },
        .{ "struct R<T,U>(T,U);", "<T>R<T,T>", "E0366" },
        .{ "struct R<T,U:Copy>(T,U);", "<U:Copy,T>R<T,U>", null },
        .{ "struct R<T,U:Copy>(T,U);", "<U:Copy,T:Copy>R<T,U>", "E0367" },
        .{ "struct R<const K:usize>;", "R<3>", "E0366" },
        .{ "struct R<const K:usize>;", "<const J:usize>R<J>", null },
        .{ "", "<T:Copy>N<T>", "E0367" },
        .{ "", "<T>N<T> where u8:Copy", null },
        .{ "struct R<T:?Sized>(*const T);", "<T>R<T>", "E0367" },
        .{ "struct R<T:?Sized>(*const T);", "<T:?Sized>R<T>", null },
        .{ "struct R<'a,T>(&'a T);", "<'a,T:'a>R<'a,T>", null },
        .{ "", "<T:'static>N<T>", "E0367" },
        .{ "struct R<'a,'b>(&'a u8,&'b u8);", "<'a,'b:'a>R<'a,'b>", "E0367" },
        .{ "struct R<'a,'b:'a>(&'a u8,&'b u8);", "<'a,'b:'a>R<'a,'b>", null },
        .{ "struct R<T:Q>(T);", "<T:Q<X=u8>>R<T>", "E0367" },
        .{ "struct R<T:Z>(T);", "<T:Z+Q>R<T>", null },
        .{ "struct R<T>(T) where V<T>:Clone;", "<T>R<T> where V<T>:Clone", null },
    }) |row| {
        const cut = if (row[1][0] == '<') std.mem.findScalar(u8, row[1], '>').? + 1 else 0;
        // `<T:Q<X=u8>>` ends one later.
        const end = if (cut != 0 and row[1][cut] == '>') cut + 1 else cut;
        const text = try std.mem.concat(
            t.allocator,
            u8,
            &.{ defs, row[0], " impl", row[1][0..end], " Drop for ", row[1][end..], "{fn drop(&mut self){}}" },
        );
        defer t.allocator.free(text);
        errdefer debug.print("{s}\n", .{text});
        try expectVerdict(try source.itemsFrom(dep, text), row[2]);
    }
    const conditional =
        "#![feature(const_trait_impl)] use dep::*; #[lang=\"destruct\"] const trait Destruct{} const trait Foo{} ";
    inline for (.{
        .{ "struct A<T:Foo>(*const T); const impl<T:[const] Foo> Drop for A<T>", null },
        .{ "struct A<T>(*const T); const impl<T:[const] Foo> Drop for A<T>", "E0367" },
        .{ "struct A<T:Foo>(*const T); const impl<T:const Foo> Drop for A<T>", "E0367" },
        .{ "struct A<T:const Foo>(*const T); const impl<T:const Foo> Drop for A<T>", null },
        .{ "struct A<T:Foo>(*const T); impl<T:const Foo> Drop for A<T>", "E0367" },
        .{ "struct A<T>(T); const impl<T:[const] Destruct> Drop for A<T>", null },
        .{ "struct A<T>(T); impl<T:const Destruct> Drop for A<T>", "E0367" },
    }) |row| try expectVerdict(try source.itemsFrom(dep, conditional ++ row[0] ++ "{fn drop(&mut self){}}"), row[1]);
    const twice = "use dep::*; struct A; impl Drop for A{fn drop(&mut self){}} impl Copy for A{}";
    try expectVerdict(try source.itemsFrom(dep, twice), "E0184");
    inline for (.{ .{ "", "E0569" }, .{ "unsafe ", null } }) |row| {
        try expectVerdict(
            try source.itemsFrom(
                dep,
                std.fmt.comptimePrint(
                    "use dep::*; struct A<T>(T); {s}impl<#[may_dangle] T> Drop for A<T>{{fn drop(&mut self){{}}}}",
                    .{row[0]},
                ),
            ),
            row[1],
        );
    }
    // A default that is not stable is one to write out.
    const later =
        "#[lang=\"sized\"] pub trait Sized{} pub trait D{#[rustc_default_body_unstable(feature=\"later\",issue=\"1\")] fn d(&self){} fn e(&self){}}";
    try expectVerdict(try source.itemsFrom(later, "struct A; impl dep::D for A{}"), "E0046");
    try expectVerdict(try source.itemsFrom(later, "struct A; impl dep::D for A{fn d(&self){}}"), null);
    try expectVerdict(try source.itemsFrom(later, "#![feature(later)] struct A; impl dep::D for A{}"), null);
}

test "rust.items a declared value beside a variant with fields needs a named tag type" {
    inline for (.{
        .{ "enum E{A=1,B(u8)}", "E0732" },
        .{ "enum E{A=1,B()}", "E0732" },
        .{ "enum E{A()=1}", "E0732" },
        .{ "enum E{A=1,B{}}", "E0732" },
        .{ "#[repr(C)] enum E{A=1,B(u8)}", "E0732" },
        .{ "#[repr(u8)] enum E{A=1,B(u8)=4}", null },
        .{ "#[repr(C,u8)] enum E{A=1,B(u8)}", null },
        .{ "enum E{A=1,B}", null },
        .{ "enum E{A,B(u8)}", null },
    }) |case| try expectItems(.rust2024, lang ++ case[0], case[1]);
}

// Every row was run through the pinned rustc.
test "rust.items only a parameter and `Self` have items by name, and every supertrait counts" {
    const defs = lang ++ "struct Lt<T>(T); trait Up{type X;} trait Nd<T>{} trait Dn:Up{type X; type Y:Up;} ";
    inline for (.{
        .{ "fn f<T:Dn>()->Lt<T::X>{loop{}}", "E0221" },
        .{ "fn f<T:Dn>()->Lt<<T as Dn>::X>{loop{}}", null },
        .{ "fn f<T:Dn<X=u8>>(){}", null },
        .{ "trait Tz:Dn{fn f()->Lt<Self::X>;}", "E0221" },
        .{ "trait Tz:Up{type X; fn f()->Lt<Self::X>;}", "E0221" },
        .{ "trait Tz:Up{type X; fn f()->Lt<<Self as Tz>::X>;}", null },
        .{
            "impl Up for u8{type X=u8;} trait Tw:Up{type X; fn f()->Lt<u8>;} impl Tw for u8{type X=u8; fn f()->Lt<Self::X>{loop{}}}",
            "E0221",
        },
        .{ "trait Tz:Nd<Self::X>{type X;}", null },
        .{ "trait Tz:Up+Nd<Self::X>{type X;}", "E0221" },
        .{ "trait Tz:Up<X=<Self as Tz>::X>{type X;}", null },
        .{ "fn f<T:Up+Dn>()->Lt<T::X>{loop{}}", "E0221" },
        .{ "fn f<T:Dn>()->Lt<<T::Y as Up>::X>{loop{}}", null },
        .{ "fn f<T:Dn>()->Lt<<T::Y>::X>{loop{}}", "E0223" },
        .{ "fn f<T:Dn>()->Lt<T::Y::X>{loop{}}", "E0223" },
        .{ "fn f<T:Dn>()where T::Y:Up<X=u8>,<T::Y>::X:Nd<u8>{}", "E0223" },
        .{ "fn f<T:Dn>()->Lt<<T>::Y>{loop{}}", null },
        .{ "type Al<T>=T; fn f<T:Up>()->Lt<Al<T>::X>{loop{}}", "E0223" },
        .{ "struct Sg; impl Up for Sg{type X=u8;} fn f()->Lt<Sg::X>{loop{}}", "E0223" },
        .{ "struct Sg; impl Up for Sg{type X=u8;} impl Sg{fn f()->Lt<Self::X>{loop{}}}", "E0223" },
        .{ "fn f(x:impl Dn<X=u8>){}", null },
    }) |case| try expectItems(.rust2024, defs ++ case[0], case[1]);
    inline for (.{ "trait Tz:Up<X=Self::X>{type X;}", "trait Tz where Self:Up<X=Self::X>{type X;}" }) |case| {
        try t.expectError(error.Cycle, source.itemsIn(.rust2024, defs ++ case));
    }
}

test "rust.items an associated type through a higher-ranked bound" {
    const defs = lang ++
        "trait P<'a>:Q{type X;} trait Q{type Y;} trait S:for<'a> P<'a>{type Z;} trait V<A>{type W;} trait H{type I:for<'a> P<'a>;} ";
    inline for (.{
        .{ "fn f<T:for<'a> P<'a>>(x:&T::X){}", "E0212" },
        .{ "fn f<T>(x:&T::X)where for<'a> T:P<'a>{}", "E0212" },
        .{ "fn f<T:S>(x:&T::X){}", "E0212" },
        .{ "fn f<T:H>(x:&<T::I as S>::Z)where T::I:S{}", null },
        .{ "fn f<T:H>(x:&<T::I as P<'static>>::X){}", null },
        .{ "fn f<T:S>(x:&T::Y,y:&T::Z){}", null },
        .{ "fn f<T:for<'a> P<'a>>(x:&T::Y){}", null },
        .{ "trait R:V<u8>+for<'a> V<&'a u8>{} fn f<T:R>(x:&T::W){}", "E0221" },
        .{ "fn f<T:for<'a> P<'a>>(x:&T)where T::X:Copy{}", "E0212" },
        // A supertrait's arguments name an item of another supertrait.
        .{ "trait M:Q+for<'a> V<&'a Self::Y>{fn m(x:&Self::Y,y:&Self::W);}", "E0212" },
        .{ "trait M:Q+for<'a> V<&'a Self::Y>{fn m(x:&Self::Y);}", null },
        .{ "trait M:Q+V<Self::Y>{fn m(x:&Self::Y,y:&Self::W);} fn f<T:M>(x:&T::W){}", null },
        // The trait that declares the item is met again above a bound.
        .{ "trait M{type U;fn m(x:&Self::U)where Self:N;} trait N:M{}", null },
        // A bound on the item of a supertrait is not a supertrait.
        .{ "trait G{type U;} trait I:Q<Y:G>{type U;type L:I<U=Self::U>;} fn f<T:I>(x:&T::U){}", null },
        .{ "trait G{type U;} trait I:Q<Y:G>{} fn f<T:I>(x:&T::U){}", "E0220" },
        // Hundreds of supertraits, of which one path leads to the item.
        .{
            "trait B0<A>{} trait B1<A>:B0<A>+B0<(A,)>+B0<[A;0]>+B0<*const A>{} trait B2<A>:B1<A>+B1<(A,)>+B1<[A;0]>+B1<*const A>{} trait B3<A>:B2<A>+B2<(A,)>+B2<[A;0]>+B2<*const A>{} trait B4<A>:B3<A>+B3<(A,)>+B3<[A;0]>+B3<*const A>{} trait B5<A>:B4<A>+B4<(A,)>+B4<[A;0]>+B4<*const A>+Q{} fn f<T:B5<u8>>(x:&T::Y){}",
            null,
        },
        .{ "trait M where Self:Q,Self:V<Self::Y>{fn m(x:&Self::Y,y:&Self::W);}", null },
    }) |case| try expectItems(.rust2024, defs ++ case[0], case[1]);
    // A constraint on the trait that declares the item is read to find it, a bound on it is not.
    const above = defs ++ "trait D{type A;type B;} trait DD:D{} ";
    inline for (.{
        "trait T:Q<Y=Self::Y>{}",
        "trait T:DD<A=Self::B>{}",
        "trait T where Self:D<A=Self::B>{}",
        "trait T:D<A=Self::Y>+Q<Y=Self::A>{}",
        "fn f<T:D<A=T::B>>(){}",
    }) |case| try t.expectError(error.Cycle, source.itemsIn(.rust2024, above ++ case));
    inline for (.{
        "trait T:D<A=u8>+Q<Y=Self::A>{}",
        "trait T:D<A=Self::Y>+Q{}",
        "trait T:D<A=<Self as D>::B>{}",
        "trait T:Q<Y=Self::Z>{type Z;}",
        "trait T:Q<Y:V<Self::Y>>{}",
        "trait T{type Z:Q<Y=Self::Z>;}",
    }) |case| try expectItems(.rust2024, above ++ case, null);
    // A constraint through the supertrait's binder holds for each of its lifetimes.
    const pair = "trait K<'b>:for<'a> O<'a,'b>{} trait O<'a,'b>{type J;} " ++ defs;
    inline for (.{
        .{ "fn f<T:S<X=u8>>(x:<T as P<'static>>::X)->u8{x}", null },
        .{ "fn f<T:S<X=u8>>(x:<T as P<'static>>::X)->u16{x}", .mismatched_types },
        .{ "fn f<T:for<'b> K<'b,J=u8>>(x:<T as O<'static,'static>>::J)->u8{x}", null },
        .{ "fn f<T:S<X:Copy>>(){c::<<T as P<'static>>::X>()} fn c<A:Copy>(){}", null },
        .{ "fn f<T:S>(){c::<<T as P<'static>>::X>()} fn c<A:Copy>(){}", .unsatisfied_bound },
        .{ "fn f(x:&dyn S<X=u8,Y=u8,Z=u8>){}", null },
    }) |case| {
        try t.expectEqual(
            @as(?@import("../../body/typed.zig").Code, case[1]),
            try source.checkIn(.rust2024, case[0] ++ pair),
        );
    }
    // A body infers the lifetime.
    try t.expectEqual(
        null,
        try source.checkIn(
            .rust2024,
            "fn some<A>()->*const A{loop{}} fn f<T:for<'a> P<'a>>(x:&T){let y=some::<T::X>();let z:*const T::X=some();}" ++ defs,
        ),
    );
}

// Every row was run through the pinned rustc.
test "rust.items a binder in a bound on an associated type joins the one around it" {
    const pre = lang ++
        "trait A<'a>{type X;} trait B<'a,'b>{type Y;} trait C<'a,'b,'c>{} trait D<T>{} trait I{type X;} trait H:for<'h> A<'h>{} trait P<'p>{} trait Q<'q>:for<'r> P<'r>{} struct S; impl<'a> A<'a> for S{type X=S;} fn f<T>() where for<'a> T:A<'a,X:for<'b> B<'a,'b>>{} fn p<T:for<'x> P<'x>>(){} fn main(){} ";
    inline for (.{
        .{ "fn g<T:for<'a> A<'a,X:for<'b> B<'a,'b>>>(){}", null },
        .{ "fn g<T>() where for<'a> T:A<'a,X:for<'b> B<'a,'b,Y:for<'c> C<'a,'b,'c>>>{}", null },
        .{ "fn g<T>() where for<'a> T:A<'a,X:for<'b> B<'a,'b>+for<'c> B<'c,'a>+'a>{}", null },
        .{ "fn g<T>() where for<'a> T:A<'a,X:for<'b> B<'a,'b,Y=&'b &'a u8>>{}", null },
        .{ "fn g<T>() where for<'a> T:A<'a,X:for<'b> D<fn(&'b u8)->&'a u8>>{}", null },
        .{ "fn g<T:H<X:for<'b> B<'b,'b>>>(){}", null },
        .{ "trait T:for<'a> A<'a,X:for<'b> B<'a,'b>>{type Z:for<'a> A<'a,X:for<'b> B<'a,'b>>;}", null },
        .{ "fn g(x:impl for<'a> A<'a,X:for<'b> B<'a,'b>>){}", null },
        .{ "fn g<T>() where for<'a> T:for<'b> B<'a,'b>{}", "E0316" },
        .{ "fn g<T>() where for<'a> T:I<X:'a>+for<'b> P<'b>{}", "E0316" },
    }) |row| try expectItems(.rust2021, pre ++ row[0], row[1]);
    inline for (.{ "for<'a> A<'a,X:for<'b> B<'a,'b>>", "I<X:'static>", "I<X:?Sized>", "I<X:>" }) |object| {
        try expectItems(
            .rust2021,
            pre ++ "fn g(x:&dyn " ++ object ++ "){}",
            "E0191 a trait object gives an associated type a value: `X = T`, not a bound",
        );
    }
    inline for (.{
        .{ "fn g(){f::<S>()} impl<'a,'b> B<'a,'b> for S{type Y=u8;}", null },
        .{ "fn g(){f::<S>()} impl<'a> B<'a,'static> for S{type Y=u8;}", .unsatisfied_bound },
        .{ "fn g(){f::<S>()} impl<'a> B<'a,'a> for S{type Y=u8;}", .unsatisfied_bound },
        .{
            "fn g(){k::<K>()} struct K; impl<'a> A<'a> for K{type X=&'a u8;} impl H for K{} fn k<T:H<X:for<'b> P<'b>>>(){} impl<'a,'b> P<'b> for &'a u8{}",
            null,
        },
        .{
            "fn g(){k::<K>()} struct K; impl<'a> A<'a> for K{type X=&'a u8;} impl H for K{} fn k<T:H<X:for<'b> P<'b>>>(){} impl<'a> P<'a> for &'a u8{}",
            .unsatisfied_bound,
        },
        .{ "fn g<T>() where for<'a> T:A<'a,X:for<'b> Q<'b>>{p::<<T as A<'static>>::X>()}", null },
        .{
            "fn g<T>() where for<'a> T:A<'a,X:for<'b> B<'a,'b,Y:for<'c> P<'c>>>{p::<<<T as A<'static>>::X as B<'static,'static>>::Y>()}",
            null,
        },
        .{
            "fn g<T>() where for<'a> T:A<'a,X:for<'b> B<'a,'b>>{p::<<<T as A<'static>>::X as B<'static,'static>>::Y>()}",
            .unsatisfied_bound,
        },
    }) |row| {
        errdefer debug.print("{s}\n", .{row[0]});
        try t.expectEqual(
            @as(?Code, row[1]),
            try source.checkIn(.rust2021, row[0] ++ pre),
        );
    }
}

test "rust.items an output elides a lifetime that the inputs write, not one that their types hide" {
    const defs = lang ++
        "#[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<X>{#[lang=\"fn_once_output\"] type R;} #[lang=\"future_trait\"] trait Fu{#[lang=\"future_output\"] type O;} trait Tr<'a>{type E;fn g(x:&Self::E)->&u8;} struct W<'a>(&'a u8); trait O<'a>{} type A=&'static u8; type G<'a>=fn(&'a u8); trait M<X>{} struct Bx<T>(T); struct P<'a,T>(&'a T); trait It{type Item;} impl<T> Lr for Bx<T>{} impl<T> De for Bx<T>{type Target=T;} impl<T> Lr for P<'_,T>{} impl<T> De for P<'_,T>{type Target=T;} " ++
        receivers;
    inline for (.{
        "impl Tr<'_> for u8{type E=u8;fn g(x:&Self::E)->&u8{loop{}}}",
        "impl W<'_>{fn f(x:&Self)->&u8{loop{}}}",
        "fn f(y:&'static u8)->&u8{loop{}}",
        "fn f(x:&u8,y:A)->&u8{loop{}}",
        "fn f<'a>(x:fn(&'a u8),y:&u8)->&u8{loop{}}",
        "fn f<'a>(x:&'a dyn O<'a>)->&u8{loop{}}",
        "fn f<'a>(x:*const dyn O<'a>)->&u8{loop{}}",
        "fn f(x:*const dyn O<'_>)->&u8{loop{}}",
        "fn f(x:&dyn for<'b> O<'b>)->&u8{loop{}}",
        "fn f(x:W)->&u8{loop{}}",
        "fn f<'a>(x:impl O<'a>,y:&u8)->&u8{loop{}}",
        "fn f<'a>(x:*const dyn M<fn(&'a u8)>,y:&u8)->&u8{loop{}}",
        "fn f<'a>(x:fn(&'a u8)->&u8){}",
        "impl<'a> W<'a>{fn f(self:Self,x:&u8)->&u8{loop{}}}",
        "impl<'a> W<'a>{fn f(self:&'a W<'a>,x:&u8)->&u8{loop{}}}",
        "impl<'a> W<'a>{fn f(self:W<'a>,x:&u8)->&u8{loop{}}}",
        "struct N;impl N{fn f(self:&Bx<Self>)->&u8{loop{}}}",
        "struct N;impl N{fn f(self:&Bx<N>)->&u8{loop{}}}",
        "impl<'a> W<'a>{fn f(self:&Bx<W<'a>>)->&u8{loop{}}}",
        "struct N;impl N{fn f(self:&P<'_,Self>)->&u8{loop{}}}",
        "struct N;trait As{type E;} impl As for N{type E=N;} impl N{fn f(self:&<N as As>::E)->&u8{loop{}}}",
        "struct N;trait As{type E;} impl As for N{type E=N;} impl N{async fn f(self:Bx<&<N as As>::E>)->&u8{loop{}}}",
        "async fn f(x:impl It<Item=&u8>){}",
        "async fn f(x:impl O<'_>+It<Item=(&u8,&u8)>,y:impl It<Item=impl O<'_>>){}",
        "async fn f<'a,T:O<'a>>(x:impl It<Item=&u8>,y:&'a T)->&'a T{loop{}}",
        "async fn f(x:impl FnOnce(&u8)->&u8){}",
        "macro_rules! r{($t:ty)=>{&$t}} struct N;impl M<r!(N)> for r!(N){}",
        "macro_rules! r{($t:ty)=>{&'a $t}} fn f<'a>(x:r!(u8)){}",
        "struct N;impl N{fn f(self:&&Self,x:&'static u8)->(){loop{}}}",
    }) |case| try expectItems(.rust2021, defs ++ case, null);
    inline for (.{
        "struct N;impl N{fn f(self:&&Self)->&u8{loop{}}}",
        "struct N;impl N{fn f(self:&Bx<&Self>)->&u8{loop{}}}",
        "struct N;impl N{fn f(self:P<'_,Self>)->&u8{loop{}}}",
        "async fn f(x:impl It<Item=&u8>)->&u8{loop{}}",
        "impl<'a> W<'a>{fn f(x:Self)->&u8{loop{}}}",
        "fn f<'a>(x:&'a u8,y:&'static u8)->&u8{loop{}}",
        "fn f(y:A)->&u8{loop{}}",
        "fn f<'a>(x:fn(&'a u8))->&u8{loop{}}",
        "fn f<'a>(x:G<'a>,y:&u8)->&u8{loop{}}",
        "fn f<'a>(x:&dyn O<'a>)->&u8{loop{}}",
        "fn f(x:*const (dyn O<'_>+'_))->&u8{loop{}}",
        "fn f(x:*const dyn for<'b> O<'b>)->&u8{loop{}}",
        "fn f(x:&W)->&u8{loop{}}",
        "impl<'a> W<'a>{fn f(self:W<'a>)->&u8{loop{}}}",
    }) |case| try expectItems(.rust2021, defs ++ case, "E0106");
}

test "rust.items a receiver lends its lifetime where its type is written as `Self` or as in the header" {
    const defs = lang ++
        receivers ++
        "struct S; type A=S; type I<T>=T; trait As{type E;} struct M; impl As for M{type E=S;} " ++
        "trait Q{fn q<'a>(&self,x:&'a u8)->&'a u8;} trait R{fn r<'a>(&'a self,x:&u8)->&'a u16;} " ++
        "struct V<X:?Sized>(*const X); type J<X>=V<X>; trait Tr<X:?Sized>{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} ";
    const macros =
        "macro_rules! m{($t:ty)=>{$t}} macro_rules! i{($t:ty)=>{impl $t{fn f(self:&$t,x:&u8)->&$t{self}}}} ";
    inline for (.{
        .{ "impl S{fn f(self:&S,x:&u8)->&S{self}}", true },
        .{ "impl A{fn f(self:&Self,x:&u8)->&S{self}}", true },
        .{ "impl S{fn f(self:&I<S>,x:&u8)->&S{self}}", true },
        .{ "impl S{fn f(self:&(S),x:&u8)->&S{self}}", true },
        .{ "impl S{fn f(self:&m!(S),x:&u8)->&S{self}}", true },
        .{ "impl m!(S){fn f(self:&S,x:&u8)->&S{self}}", true },
        .{ "i!(S);", true },
        .{ "impl R for u16{fn r(self:&u16,x:&u8)->&u16{self}}", true },
        .{ "impl S{fn f(self:&A,x:&u8)->&A{self}}", false },
        .{ "impl A{fn f(self:&A,x:&u8)->&A{self}}", false },
        .{ "impl A{fn f(self:&S,x:&u8)->&S{self}}", false },
        .{ "impl (S){fn f(self:&S,x:&u8)->&S{self}}", false },
        .{ "impl S{fn f<'a>(self:&'a A,x:&u8)->&A{self}}", false },
        .{ "impl V<fn(V<u8>)>{fn f(self:&J<fn(V<u8>)>,x:&u8)->&V<fn(V<u8>)>{self}}", true },
        .{ "impl V<fn()->V<u8>>{fn f(self:&J<fn()->V<u8>>,x:&u8)->&V<fn()->V<u8>>{self}}", true },
        .{ "impl V<dyn Tr<V<u8>>>{fn f(self:&J<dyn Tr<V<u8>>>,x:&u8)->&V<dyn Tr<V<u8>>>{self}}", true },
        .{ "impl<'a> V<fn(&'a V<u8>)>{fn f(self:V<fn(&'a V<u8>)>,x:&'a u8,y:&u8)->&u8{x}}", true },
        .{ "impl<'a> V<dyn Tr<&'a V<u8>>>{fn f(self:V<dyn Tr<&'a V<u8>>>,x:&'a u8,y:&u8)->&u8{x}}", true },
        .{ "impl S{fn f(self:&A,x:&u8)->&u8{x}}", true },
        .{ "impl A{fn f(self:&S,x:&u8)->&u8{x}}", true },
        .{ "impl S{fn f<'a>(self:&A,x:&'a u8)->&u8{x}}", true },
        .{ "impl S{fn f<'a>(self:&'a A,x:&u8)->&u8{x}}", true },
        .{ "impl S{fn f(self:&&A,x:&u8)->&u8{x}}", true },
        .{ "impl S{fn f(self:&<M as As>::E,x:&u8)->&u8{x}}", true },
        .{ "impl<T> Q for T{fn q(self:&T,x:&u8)->&u8{x}}", true },
        .{ "impl Q for [u8]{fn q(self:&[u8],x:&u8)->&u8{x}}", true },
        .{ "impl S{fn f(self:&S,x:&u8)->&u8{x}}", false },
        .{ "impl A{fn f(self:&Self,x:&u8)->&u8{x}}", false },
        .{ "impl Q for u16{fn q(self:&u16,x:&u8)->&u8{x}}", false },
        .{ "impl V<fn(V<u8>)>{fn f(self:&J<fn(V<u8>)>,x:&u8)->&u8{x}}", false },
        .{ "impl V<dyn Tr<V<u8>>>{fn f(self:&J<dyn Tr<V<u8>>>,x:&u8)->&u8{x}}", false },
    }) |row| {
        errdefer debug.print("{s}\n", .{row[0]});
        try t.expectEqual(row[1], try source.acceptsIn(.rust2021, macros ++ row[0] ++ defs));
    }
    inline for (.{
        "impl S{fn f(self:&A)->&A{self}}",
        "impl S{fn f(self:&A,x:u8)->&A{self}}",
        "impl S{fn f(self:&A,x:&u8,y:&u8)->&u8{x}}",
        "impl S{fn f<'a>(self:&&'a S,x:&u8)->&S{self}}",
        "impl V<fn(&V<u8>)>{fn f(self:&V<fn(&V<u8>)>,x:&u8)->&V<fn(&V<u8>)>{self}}",
        "impl V<dyn for<'x> Tr<&'x V<u8>>>{fn f(self:&V<dyn for<'x> Tr<&'x V<u8>>>,x:&u8)->&u8{x}}",
    }) |case| try expectItems(.rust2021, defs ++ case, "E0106");
    // A trait inside of a method reads the header of the impl around it. One inside of the header does not.
    const first = first_type ++ "struct K<const N:usize>; ";
    inline for (.{
        .{ "impl S{fn g(){trait T:Sized{fn f<'a>(self:Fst<Self,&'a S>,x:&u8,y:&u8)->&u8;}}}", null },
        .{ "impl K<{trait T:Sized{fn f<'a>(self:Fst<Self,&'a K<1>>,x:&u8,y:&u8)->&u8;} 1}>{}", "E0106" },
    }) |row| try expectItems(.rust2021, defs ++ first ++ row[0], row[1]);
}

test "rust.items an `impl Trait` in a receiver lends the references to `Self` in its bounds" {
    const defs = lang ++
        receivers ++
        "struct S; type A=S; struct R<'a>(&'a u8); struct V<X:?Sized>(*const X); trait Tr<X:?Sized>{} trait It{type Item;} " ++
        first_type ++
        "struct W<T,X>(T,X); impl<T,X> Lr for W<T,X>{} impl<T,X> De for W<T,X>{type Target=T;} " ++
        "#[lang=\"fn_once\"] #[rustc_paren_sugar] trait O<A>{#[lang=\"fn_once_output\"] type Output;} " ++
        "#[lang=\"future_trait\"] trait Fut{#[lang=\"future_output\"] type Output;} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} ";
    const macros = "macro_rules! m{($t:ty)=>{$t}} ";
    // The body fits a result that has the lifetime of `x`.
    inline for (.{
        .{ "f(self:Fst<Self,impl Copy>,x:&u8)", true },
        .{ "f(self:Fst<Self,impl Tr<u8>>,x:&u8)", true },
        .{ "f(self:Fst<Self,impl O()>,x:&u8)", true },
        .{ "f(self:Fst<Self,impl O(u32)->u32>,x:&u8)", true },
        .{ "f(self:Fst<Self,impl It<Item=u8>>,x:&u8)", true },
        .{ "f(self:Fst<Self,impl Copy+for<'x> Tr<&'x u8>>,x:&u8)", true },
        .{ "f<'a>(self:Fst<Self,impl Tr<&'a u8>>,x:&u8)", true },
        .{ "f<'a>(self:Fst<Self,impl Tr<&'a A>>,x:&u8)", true },
        .{ "f<'a>(self:Fst<Self,&'a impl Tr<u8>>,x:&u8)", true },
        .{ "f<'a>(self:Fst<Self,impl Tr<&'a Self>>,x:&'a u8)", true },
        .{ "f<'a>(self:Fst<Self,(impl Tr<&'a Self>,impl It<Item=&'a S>)>,x:&'a u8,y:&u8)", true },
        .{ "f<'a>(self:Fst<Self,impl Tr<&'a Self>>,x:&u8)", false },
        .{ "f<'a>(self:Fst<Self,impl Tr<&'a S>>,x:&u8)", false },
        .{ "f<'a>(self:Fst<Self,&'a impl Tr<Self>>,x:&u8)", false },
        .{ "f<'a>(self:Fst<Self,impl It<Item=&'a Self>>,x:&u8)", false },
        .{ "f<'a>(self:Fst<Self,impl It<Item=impl Tr<&'a Self>>>,x:&u8)", false },
        .{ "f<'a>(self:Fst<Self,&'a impl It<Item=impl Tr<Self>>>,x:&u8)", false },
        .{ "f<'a>(self:Fst<Self,(impl Tr<u8>,impl Tr<&'a Self>)>,x:&u8)", false },
        .{ "f<'a>(self:Fst<Self,m!(impl Tr<&'a Self>)>,x:&u8)", false },
        .{ "f<'a>(self:Fst<Self,impl Tr<m!(&'a Self)>>,x:&u8)", false },
        .{ "f<'a>(self:Fst<Self,impl Tr<V<dyn Tr<&'a Self>>>>,x:&u8)", false },
    }) |row| {
        errdefer debug.print("{s}\n", .{row[0]});
        try t.expectEqual(
            row[1],
            try source.acceptsIn(.rust2021, macros ++ "impl S{fn " ++ row[0] ++ "->&u8{x}}" ++ defs),
        );
    }
    inline for (.{
        .{ "fn f<'a>(self:Fst<Self,impl Tr<&'a Self>>)->&u8{loop{}}", null },
        .{ "fn f<'a,'b>(self:Fst<Self,(impl Tr<&'a Self>,impl Tr<&'b Self>)>,x:&u8)->&u8{x}", "E0106" },
        .{ "fn f<'a,'b>(self:Fst<Self,impl It<Item=(&'a Self,&'b Self)>>,x:&u8)->&u8{x}", "E0106" },
        // rustc also says E0801 for each of these.
        .{ "fn f(self:&impl Copy)->&u8{loop{}}", "E0106" },
        .{ "fn f(self:&impl Tr<u8>)->&u8{loop{}}", "E0106" },
        // Each lifetime that the bounds of an `async fn` leave out is another one.
        .{ "async fn f(self:Fst<Self,(impl Tr<&u8>,impl Tr<&Self>)>)->&u8{loop{}}", null },
        .{ "async fn f(self:Fst<Self,(impl Tr<&Self>,impl Tr<&Self>)>)->&u8{loop{}}", "E0106" },
        .{ "async fn f(self:Fst<Self,impl It<Item=(impl Tr<&Self>,&Self)>>)->&u8{loop{}}", "E0106" },
        .{ "async fn f(self:Fst<Self,impl It<Item=(m!(impl Copy),&Self)>>)->&u8{loop{}}", null },
        .{ "async fn f(self:Fst<Self,impl It<Item=(m!(impl Tr<&Self>),&Self)>>)->&u8{loop{}}", "E0106" },
        // rustc says E0658: only an `async fn` may leave a lifetime out there.
        .{ "fn f(self:Fst<Self,impl Tr<&Self>>,x:&u8)->&u8{x}", "E0106" },
        // rustc crashes.
        .{ "fn f(self:Fst<Self,impl for<'x> Tr<&'x Self>>,x:&u8)->&u8{x}", "E0106" },
        .{ "fn f(self:Fst<Self,impl O(&Self)>,x:&u8)->&u8{x}", "E0106" },
        // rustc says E0562: it does not allow `impl Trait` in a function pointer.
        .{ "fn f(self:V<fn(impl Tr<u8>)>){}", "E0307" },
        .{ "fn f(self:fn(impl Copy)){}", "E0307" },
    }) |row| try expectItems(.rust2021, macros ++ defs ++ "impl S{" ++ row[0] ++ "}", row[1]);
    // A signature is made before what it implies is known.
    const bounded =
        "trait Q{} struct B<T:Q,X>(T,X); impl<T:Q,X> Lr for B<T,X>{} impl<T:Q,X> De for B<T,X>{type Target=T;} ";
    inline for (.{ "", "#![feature(blaze_implied_bounds)] ", "#![feature(blaze_anon_params)] " }, 0..) |feature, i| {
        inline for (.{
            .{ "impl S{fn f(self:&impl Tr<u8>,x:&u8)->&u8{x}}", "E0801" },
            .{ "impl S{fn f<'a>(self:W<Self,impl Tr<&'a Self>>,x:&u8)->&u8{loop{}}}", null },
            .{ "impl<'a> R<'a>{fn f(self:W<R<'static>,impl Copy>,x:&u8)->&u8{x}}", "E0308" },
            .{ "impl<'a> R<'a>{fn f(self:W<R<'static>,impl Tr<u8>>,x:&u8)->&u8{x}}", "E0308" },
            .{ "trait T:Sized{fn f(self:B<Self,impl Tr<u8>>,x:&u8)->&u8;}", if (i == 0) "E0307" else null },
        }) |row| try expectItems(.rust2021, feature ++ defs ++ bounded ++ row[0], row[1]);
    }
}

test "rust.items an async function and an impl may leave a lifetime out of a path in places" {
    const defs = lang ++
        "trait P<T:?Sized>{} struct R<'a>(&'a u8); struct S; #[lang=\"fn_once\"] #[rustc_paren_sugar] trait O<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"future_trait\"] trait Fut{#[lang=\"future_output\"] type Output;} ";
    // What rustc 1.102 says of each.
    inline for (.{
        "async fn f(x:R<'_>){}",         "async fn f(x:fn(R)){}",        "async fn f(x:&u8)->R{loop{}}",
        "async fn f(x:&dyn O(R)->()){}", "async fn f(x:impl O(R)){}",    "trait A{async fn f(x:R);}",
        "impl P<fn(R)> for S{}",         "impl P<dyn O(R)->()> for S{}", "impl P<R<'_>> for R<'_>{}",
        "fn f(x:R){}",
    }) |case| try expectItems(.rust2021, defs ++ case, null);
}

test "rust.items a lifetime left out where it must be named" {
    const defs = lang ++
        "trait P<T:?Sized>{} struct R<'a>(&'a u8); trait X{type X;} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait O<A>{#[lang=\"fn_once_output\"] type Output;} ";
    inline for (.{
        .{ "trait A where u8:P<&u8>{}", "E0637" },
        .{ "trait A{type X:P<&u8>;}", "E0637" },
        .{ "struct S<T:P<&u8>>(T);", "E0637" },
        .{ "struct S<T=&u8>(T);", "E0637" },
        .{ "struct S<const N:&u8>;", "E0637" },
        .{ "impl X for u8{type X=R<'_>;}", "E0637" },
        .{ "fn f<T>() where &u8:P<T>{}", "E0637" },
        .{ "fn f<T:'_>(){}", "E0637" },
        .{ "fn f<T>() where T:P<dyn P<&u8>>{}", "E0637" },
        .{ "fn f<T:X<X=&u8>>(){}", "E0637" },
        .{ "struct Q<'a,'b>(&'a u8,&'b u8); fn f<'a>(x:Q<'a>){}", "E0107" },
        .{ "fn f<'a>(x:R<'a,'a>){}", "E0107" },
        .{ "struct Q<'a,T>(&'a T); fn f<'a>(x:Q<u8,'a>){}", "E0747" },
        .{ "fn f<T>() where T:P<R>{}", "E0106" },
        .{ "fn f<T>() where T:O()->&u8{}", "E0106" },
        .{ "impl X for u8{type X=R;}", "E0106" },
        .{ "trait A:P<&u8>{}", "E0106" },
        .{ "struct S(R<'_>);", "E0106" },
        .{ "async fn f(x:R){}", "E0726" },
        .{ "async fn f(x:&R){}", "E0726" },
        .{ "async fn f(x:&dyn L){} trait L<'a>{}", "E0726" },
        .{ "async fn f(x:impl L){} trait L<'a>{}", "E0726" },
        .{ "async fn f(x:A){} type A<'a>=R<'a>;", "E0726" },
        .{ "impl P<R> for u8{}", "E0726" },
        .{ "impl P<u8> for &R{}", "E0726" },
    }) |case| try expectItems(.rust2024, defs ++ case[0], case[1]);
}

// Every row was run through rustc, whose code is E0478 where the lifetimes differ.
test "rust.items a panic handler has the type of the declaration it stands for" {
    const defs =
        "struct I<'a>(&'a u8); unsafe extern \"Rust\"{#[lang=\"panic_impl\"] fn hook(i:&I<'_>)->!;} #[panic_handler] ";
    inline for ([_]struct { []const u8, ?[]const u8 }{
        .{ "fn p(i:&I)->!{loop{}}", null },
        .{ "unsafe fn p<'a,'b>(i:&'b I<'a>)->!{loop{}}", null },
        .{ "fn p(i:I)->!{loop{}}", "E0308" },
        .{ "fn p(i:&I){}", "E0308" },
        .{ "fn p()->!{loop{}}", "E0308" },
        .{ "fn p(i:&mut I)->!{loop{}}", "E0308" },
        .{ "extern \"C\" fn p(i:&I)->!{loop{}}", "E0308" },
        .{ "fn p(i:&'static I)->!{loop{}}", "E0308" },
        .{ "fn p<'a>(i:&'a I<'a>)->!{loop{}}", "E0308" },
        .{ "fn p<T>(i:&I)->!{loop{}}", "`#[panic_handler]` with parameters" },
    }) |case| try expectItems(.rust2024, lang ++ defs ++ case[0], case[1]);
}

test "rust.items an object is its trait where what it lists meets the bounds of the items" {
    const defs = lang ++
        " trait Super{type Y:Copy;} trait X:Super{} trait Is{type T;} impl<U> Is for U{type T=U;} trait O{type U:Is<T=Self::V>;type V;} trait L{type W:?Sized;} struct N; fn x<A:X+?Sized>(){} fn s<A:Super+?Sized>(){} fn o<A:O+?Sized>(){} fn l<A:L+?Sized>(){}";
    inline for (.{
        .{ "fn f(){x::<dyn X<Y=u8>>();s::<dyn X<Y=u8>>()}", null },
        .{ "fn f(){x::<dyn X<Y=N>>()}", .unsatisfied_bound },
        .{ "fn f(){s::<dyn X<Y=N>>()}", .unsatisfied_bound },
        .{ "fn f<B:Copy>(){s::<dyn Super<Y=B>>()}", null },
        .{ "fn f<B>(){s::<dyn Super<Y=B>>()}", .unsatisfied_bound },
        .{ "fn f<B>()where dyn Super<Y=B>:Super{s::<dyn Super<Y=B>>()}", null },
        .{ "fn f(){o::<dyn O<U=u8,V=u8>>();l::<dyn L<W=str>>()}", null },
        .{ "fn f(){o::<dyn O<U=u8,V=N>>()}", .projection_mismatch },
        .{
            "fn f<B>(){e::<dyn E<P=B,R=B>>()} trait D{type P;type R;} trait E:D<P=<Self as D>::R>{} fn e<A:E+?Sized>(){}",
            null,
        },
        .{
            "fn f<B,C>(){e::<dyn E<P=B,R=C>>()} trait D{type P;type R;} trait E:D<P=<Self as D>::R>{} fn e<A:E+?Sized>(){}",
            .projection_mismatch,
        },
        .{
            "fn f(){e::<dyn H<P=u8,R=u16>>()} trait D{type P;type R;} trait E:D<P=<Self as D>::R>{} trait H:E{} fn e<A:H+?Sized>(){}",
            .projection_mismatch,
        },
        .{
            "fn f(){e::<dyn E<P=u8,R=u16>>()} trait D{type P;type R;} trait E:D<P=<Self as D>::R>{} fn e<A:D+?Sized>(){}",
            null,
        },
    }) |case| {
        try t.expectEqual(
            @as(?@import("../../body/typed.zig").Code, case[1]),
            try source.checkIn(.rust2024, case[0] ++ defs),
        );
    }
}

test "rust.items elided lifetimes inside an object and behind a wrapped self" {
    const defs = lang ++
        "trait I{type X;} struct Pin<P>(P); #[lang=\"fn_once\"] #[rustc_paren_sugar] trait O<A>{#[lang=\"fn_once_output\"] type Output;} struct S; impl<T> Lr for Pin<T>{} impl<T:De> De for Pin<T>{type Target=T::Target;} " ++
        receivers;
    inline for (.{
        .{ "fn f(x:&mut dyn I<X=&u8>){}", null },
        .{ "fn f(x:&dyn I<X=&u8>)->&u8{loop{}}", "E0106" },
        .{ "static A:&dyn I<X=&u8>=loop{};", null },
        .{ "fn f(x:*const dyn O(u8)->&u8){}", "E0106" },
        .{ "trait L:'static{} fn f(x:&dyn L)->&u8{loop{}}", null },
        .{ "trait L:'static{} fn f(x:*const dyn L)->&u8{loop{}}", "E0106" },
        .{ "impl S{fn f(self:Pin<&mut Self>,x:&u8)->&u8{loop{}}}", null },
        .{ "impl S{fn f(x:&u8,y:&u8)->&u8{loop{}}}", "E0106" },
    }) |case| try expectItems(.rust2024, defs ++ case[0], case[1]);
}

test "rust.items a named lifetime of an outer binder reaches an object and a fn pointer inside it" {
    const defs = lang ++
        "trait W<'a>{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait O<A>{#[lang=\"fn_once_output\"] type Output;} ";
    inline for (.{
        .{ "fn f<I>(i:I) where I:for<'x> O(&'x u8)->*const (dyn W<'x>+'x){}", null },
        .{ "fn f<I>(i:I) where I:for<'x> O(&'x u8)->*const dyn O(&'x u8)->fn(&'x u8)->&'x u8{}", null },
        .{ "fn f(x:for<'x> fn(&'x u8)->*const dyn for<'y> O(&'y u8)->*const (dyn W<'x>+'y)){}", null },
        .{ "fn f(x:for<'x> fn(&'x u8,fn()->&u8)){}", "E0106" },
    }) |case| try expectItems(.rust2024, defs ++ case[0], case[1]);
}

test "rust.items a _ in a body's type is a variable and in a declaration is refused" {
    const defs = lang ++ "struct W<T>(T); struct N<'a,H>{a:&'a u8,h:H} ";
    const cases = [_]struct { []const u8, ?Code }{
        .{ "fn f(x:u8){let y:W<_>=W(x); let z:u8=y.0;}", null },
        .{ "fn f(x:&u8){let y:*const _=x; let z:*const u8=y;}", null },
        .{ "fn f(x:&u8)->*const u8{x as *const _ as *const u8}", null },
        .{ "fn f(x:*const u8){let y=x as *const _; let z:*const bool=y;}", null },
        .{ "fn f(x:&u8){let y=x as *const _; let z:*const bool=y;}", .invalid_cast },
        .{ "fn f(x:&u8){let y:(W<_>,_)=(W(x),true); let z:u8=y.1;}", .mismatched_types },
        .{ "fn f<'a>(a:&'a u8)->N<'a,bool>{N::<'a>{a,h:true}}", null },
        .{ "fn f<'a>(a:&'a u8)->N<'a,bool>{N::<'a,u8>{a,h:true}}", .mismatched_types },
    };
    for (cases) |case| {
        var buffer: [512]u8 = undefined;
        const text = try std.fmt.bufPrint(&buffer, "{s} {s}", .{ case[0], defs });
        errdefer debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try source.check(text));
    }
    try expectItems(.rust2024, defs ++ "fn f(x:W<_>){}", "E0121");
    // A closure takes what its annotation leaves out from the body around it.
    inline for (.{
        "fn f(){let c=||->W<_>{W(1u8)};}",
        "fn f(){let c=|x:W<_>|->u8{x.0};}",
        "fn f(b:&u8){let c=|x:u8|->&u8{b};}",
        "fn f(b:&u8){let c=|x:&u8|->W<&u8>{W(b)};}",
    }) |text| {
        try expectItems(.rust2024, defs ++ text, null);
    }
}

test "rust.items Rust crates can request implied bounds alone or with anonymous parameters" {
    const defs = lang ++ "trait Read{} struct W<T:Read>(T);";
    const implied = "#![feature(blaze_implied_bounds)] " ++ defs;
    const anon = "#![feature(blaze_anon_params)] " ++ defs;
    const named = "fn f<T>(x:&W<T>){}";
    const unnamed = "fn f(x:&W<_>){}";
    try expectItems(.rust2021, implied ++ named, null);
    try expectItems(.rust2021, implied ++ unnamed, "E0121");
    try expectItems(.rust2021, anon ++ named, null);
    try expectItems(.rust2021, anon ++ unnamed, null);
}

test "rust.items a const fn belongs in an inherent impl, not in a trait or its impl" {
    inline for (.{
        .{ "struct S; impl S{const fn f(){}}", null },
        .{ "trait T{const fn f(){}}", "E0379" },
        .{ "trait T{const fn f();}", "E0379" },
        .{ "trait T{fn f();} impl T for u8{const fn f(){}}", "E0379" },
        .{ "const trait T{fn f();} impl const T for u8{fn f(){}}", null },
    }) |case| try expectItems(.rust2024, lang ++ case[0], case[1]);
}

test "rust.items a constant parameter has a type that values of it can be compared in" {
    const defs = lang ++
        "#[lang=\"const_param_ty\"] trait P{} impl P for u8{} impl P for usize{} impl P for i32{} impl P for str{} impl<T:P+?Sized> P for &T{} impl<T:P,const N:usize> P for [T;N]{} impl<T:P> P for (T,u8){} struct D; struct E(u8); impl P for E{} ";
    const plain = "a constant parameter of this type";
    const some = "#![feature(adt_const_params)] ";
    const all = "#![feature(adt_const_params,unsized_const_params)] ";
    inline for (.{
        .{
            "",
            "type I=u8; struct A<const N:I,const B:bool,const C:char>; fn f<const N:i128>(){} trait T{fn m<const N:usize>();}",
            null,
        },
        .{ "", "struct A<const N:f32>;", plain },
        .{ "", "fn f<const N:&'static str>(){}", plain },
        .{ "", "struct A; impl A{fn f<const N:()>(){}}", plain },
        .{ "", "trait T{fn m<const N:E>();}", plain },
        .{ "", "type A<const N:f32>=u8;", plain },
        .{ "", "trait T{type X;} impl T for u8{type X=u8;} struct A<const N:<u8 as T>::X>;", plain },
        .{ some, "struct A<const N:E,const M:[u8;2],const K:(E,u8)>;", null },
        .{ some, "struct A<const N:D>;", "E0741" },
        .{ some, "struct A<const N:f32>;", "E0741" },
        .{ some, "fn f<const N:&'static str>(){}", "E0658" },
        .{ some, "fn f<const N:(&'static u8,u8)>(){}", "E0658" },
        .{ all, "fn f<const N:&'static str,const M:(&'static u8,u8)>(){}", null },
        .{ all, "fn f<const N:&'static D>(){}", "E0741" },
        // Each field too, whatever the impl says.
        .{ some, "struct F(u8,D); impl P for F{}", "E0204" },
        .{ some, "struct F(&'static u8); impl P for F{}", "E0204" },
        .{ all, "struct F(&'static u8); impl P for F{}", null },
        .{ some, "struct F<T>(T); impl<T> P for F<T>{}", "E0204" },
        .{ some, "struct F<T>(T); impl<T:P> P for F<T>{}", null },
        // `Self` can hide a parameter.
        .{ some, "impl E{fn f<const N:Self>(){}}", null },
        .{ some, "struct F<T>(T); impl<T> F<T>{fn f<const N:Self>(){}}", "E0770" },
        .{ "", "trait T{fn f<const N:i32>();} impl T for i32{fn f<const N:Self>(){}}", null },
    }) |case| try expectItems(.rust2024, case[0] ++ defs ++ case[1], case[2]);
}

// Every row was run through rustc.
test "rust.items a program needs a main that the runtime can call" {
    const defs = lang ++
        "#[lang=\"termination\"] trait Te{} impl Te for (){} impl Te for !{} enum Rs<T,E>{A(T),B(E)} impl<T:Te,E:De> Te for Rs<T,E>{} trait De{} impl De for u8{} #[lang=\"future_trait\"] trait Fu{#[lang=\"future_output\"] type O;} ";
    const dep = "pub fn go(){} pub fn drop<T>(_:T){} pub fn exit(_:u8)->!{loop{}}";
    inline for (.{
        .{ "fn main(){}", null },
        .{ "const fn main(){}", null },
        .{ "fn main()->!{loop{}}", null },
        .{ "fn main()->Rs<(),u8>{loop{}}", null },
        .{ "fn main()->impl Te{}", null },
        .{ "mod m{pub fn main(){}} use m::*;", null },
        .{ "mod m{pub fn go(){}} use m::go as main;", null },
        .{ "macro_rules! k{()=>{fn main(){}}} k!();", null },
        .{ "use dep::go as main;", null },
        .{ "#![no_main] async fn main(){}", null },
        .{ "fn f(){}", "E0601" },
        .{ "mod m{pub fn main(){}}", "E0601" },
        .{ "struct main;", "E0601" },
        .{ "const main: fn()=||{};", "E0601" },
        .{ "enum E{main} use E::main;", "E0601" },
        .{ "fn main<T>(){}", "E0131" },
        .{ "fn main<'a>(){}", "E0131" },
        .{ "fn main() where u8:Copy {}", "E0646" },
        .{ "async fn main(){}", "E0752" },
        .{ "async fn main<T>(x:T){}", "E0752" },
        .{ "mod m{pub async fn go(){}} use m::go as main;", "E0752" },
        .{ "fn main()->u8{0}", "E0277" },
        .{ "fn main(x:u8)->u8{0}", "E0277" },
        .{ "fn main()->Rs<u8,u8>{loop{}}", "E0277" },
        .{ "struct N; fn main()->Rs<(),N>{loop{}}", "E0277" },
        .{ "fn main()->impl Copy{0u8}", "E0277" },
        .{ "fn main(x:u8){}", "E0580" },
        .{ "fn main(x:&u8){}", "E0580" },
        .{ "unsafe fn main(){}", "E0580" },
        .{ "extern \"C\" fn main(){}", "E0580" },
        .{ "use dep::exit as main;", "E0580" },
        .{ "use dep::drop as main;", "E0580" },
        .{ "", "E0601" },
        .{ "fn f(){fn main(){}}", "E0601" },
        .{ "fn main<>() where{}", null },
        .{ "async fn main() where u8:De{}", "E0752" },
        .{ "fn main(_:&u8)->&(){loop{}}", "E0131" },
        .{ "fn main(x:impl De){}", "E0580" },
        .{ "fn main()->&'static u8{&0}", "E0277" },
        .{ "#[track_caller] fn main(){}", "`main` is `#[track_caller]`" },
        .{ "unsafe extern \"C\"{fn main();}", "`main` is declared in an `extern` block" },
    }) |row| {
        errdefer debug.print("{s}\n", .{row[0]});
        try expectVerdict(try source.itemsOfProgram(dep, row[0] ++ " " ++ defs), row[1]);
    }
}

test "rust.items modes from requires a borrowed source and an elided result" {
    const defs = lang ++ "type Parser(text:&str,n:u8) ";
    inline for (.{
        .{ "fn f(a:Parser)->&str from a.other{loop{}}", "invalid `from a.other`. Name a field of this parameter." },
        .{
            "fn f(a:Parser)->&str from a.n{loop{}}",
            "invalid `from a.n`. Name a field that holds the type's only lifetime.",
        },
        .{
            "fn f(a:u8)->&str from a{loop{}}",
            "invalid `from a`. Name a borrowed parameter or a value carrying one lifetime.",
        },
        .{ "fn f(a:Parser)->&'static str from a{loop{}}", "remove from or leave a lifetime out of the result" },
        .{ "fn f(a:Parser)->bool from a{loop{}}", "remove from or leave a lifetime out of the result" },
        .{ "fn f(a:u8)->&str{loop{}}", "E0106" },
        .{ "type Holder(Parser)", "missing lifetime in field, write `Parser<'_>`" },
        .{ "type Holder(Parser<'_>)", null },
        .{ "type P<T>(x:&T) impl<T> P<T>{}", null },
        .{ "fn f<'x>(move a:Parser<'x>)->&'x str{loop{}}", null },
        .{ "trait Tr{} fn f(a:str,b:[u8],c:dyn Tr){}", null },
    }) |row| try expectItems(.blaze2027, defs ++ row[0], row[1]);
    // Names report a source that is no parameter.
    try t.expectError(error.NameFault, expectItems(.blaze2027, defs ++ "fn f(a:Parser)->&str from b{loop{}}", null));
    try t.expectEqual(
        null,
        try source.checkIn(.blaze2027, "fn f(s:&str){let p:Parser=Parser::<'_>{text:s,n:0};}" ++ defs),
    );
}

test "rust.items Rust and first Blaze keep lifetime errors" {
    for ([_]Edition{ .rust2024, .blaze }) |edition| {
        try expectItems(edition, lang ++ "struct Parser{text:&str}", "E0106");
        try expectItems(edition, lang ++ "struct Parser<'a>{text:&'a str} trait Tr{} impl Tr for &Parser{}", "E0726");
        try expectItems(edition, lang ++ "fn f(a:&str,b:&str)->&str{loop{}}", "E0106");
    }
}
