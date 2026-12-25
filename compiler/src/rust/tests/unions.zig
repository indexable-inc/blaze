const std = @import("std");
const debug = std.debug;
const mem = std.mem;
const testing = std.testing;

test "rust.ext_types a residual visits each propagation site and success visits none" {
    const run = @import("programs.zig").expectSourceIn;
    try run(.blaze,
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {}
        \\enum Route { #[lang="Continue"] Go(i32), #[lang="Break"] Stop(i32) }
        \\#[lang="branch"] fn split(x:i32)->Route { if x<0 {Route::Stop(x)} else {Route::Go(x)} }
        \\#[lang="from_residual"] fn stop(x:i32)->i32 {x}
        \\#[rustc_diagnostic_item="blaze_trace_residual"] fn frame(x:i32, name:&'static str)->i32 {x << 1}
        \\fn inner(x:i32)->i32 {x?}
        \\fn outer(x:i32)->i32 {inner(x)?}
        \\fn f()->i32 {if outer(10)==10 {outer(-1)} else {0}}
    , -4);
}

test "rust.ext_types canonical sets and injection paths" {
    const check = @import("solve.zig").check;
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"error_union\"] struct U<M>(M); #[lang=\"error_union_from\"] trait Fits<T>{type P;} struct A; struct B; struct C; enum M{P,Q(u8)} enum R<T,E>{V(T),W(E)}";
    const bound = " fn need<X: Fits<Y>,Y>(_:X,_:Y){}";
    const route =
        " enum Route { #[lang=\"Continue\"] Value(u8), #[lang=\"Break\"] Stop(A) } #[lang=\"branch\"] fn split(x:u8)->Route {loop{}} #[lang=\"from_residual\"] fn residual<X: Fits<A>>(x:A)->X {loop{}}";
    const Case = struct { []const u8, ?@import("../body/typed.zig").Code };
    for ([_]Case{
        .{ "fn f(x:u8,y:A|B)->B|A{let _=x?;y}" ++ defs ++ route, null },
        .{ "fn f(x:u8,y:C|B)->C|B{let _=x?;y}" ++ defs ++ route, .unsatisfied_bound },
        .{ "fn f(x:A | B)->B | (A | B){x}" ++ defs, null },
        .{ "fn f(x:A | !)->A{x}" ++ defs, null },
        .{ "fn f(x:A)->A|B{x}" ++ defs ++ " #[lang=\"error_union_widen\"] fn w<X,Y:Fits<X>>(x:X)->Y{loop{}}", null },
        .{ "fn f(x:A | A)->A{x}" ++ defs, null },
        .{ "fn f(x:A | B)->A | C{x}" ++ defs, .mismatched_types },
        .{ "fn f(x:A | B){need(x,A)}" ++ defs ++ bound, null },
        .{ "fn f(x:A | B){need(x,C)}" ++ defs ++ bound, .unsatisfied_bound },
        .{ "fn f(x:A | B | C,y:C | A){need(x,y)}" ++ defs ++ bound, null },
        .{ "fn f(x:A | B,y:B | C){need(x,y)}" ++ defs ++ bound, .unsatisfied_bound },
        .{ "fn f(x:A|M)->u8{match x{A=>0,M::P=>1,M::Q(v)=>v}}" ++ defs, null },
        .{ "fn f(x:A|M)->u8{match x{A=>0,M::P=>1}}" ++ defs, .non_exhaustive },
        .{ "fn f(x:&(A|M))->u8{match x{A=>0,M::P=>1,M::Q(v)=>*v}}" ++ defs, null },
        .{ "fn f(x:A|B)->u8{match x{A=>0,C=>1,B=>2}}" ++ defs, .mismatched_types },
        .{ "fn f(x:A|B|C)->B|C{match x{A=>loop{},rest=>rest}}" ++ defs, null },
        .{ "fn f(x:A|B|C)->B|C{match x{A if true=>loop{},rest=>rest}}" ++ defs, .mismatched_types },
        .{ "fn f(x:A|M|C)->M|C{match x{A=>loop{},M::P=>loop{},rest=>rest}}" ++ defs, null },
        .{ "fn f(x:A|M|C)->C{match x{A=>loop{},M::P|M::Q(_)=>loop{},rest=>rest}}" ++ defs, null },
        .{ "fn f(x:A|M|C)->M|C{match x{A=>loop{},M::Q(1)=>loop{},rest=>rest}}" ++ defs, null },
        .{ "fn f(x:R<u8,A|B|C>)->B|C{match x{R::V(_)=>loop{},R::W(A)=>loop{},R::W(e)=>e}}" ++ defs, null },
        .{ "fn f(x:(A|B,A|C))->A|C{match x{(A,A)=>loop{},(_,e)=>e}}" ++ defs, null },
        .{ "fn f(x:&(A|B))->&B{match x{A=>loop{},b=>b}}" ++ defs, null },
        .{ "fn f(x:A|B)->B{match x{a @ A=>{let _:A=a;loop{}},b=>b}}" ++ defs, null },
        .{ "fn f(x:u8 | u16){need(x)}" ++ defs ++ "fn need<X: Fits<u16,P=((),)>>(_:X){}", null },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        try testing.expectEqual(case[1], try check(case[0]));
    }
}

const lib =
    " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait Copy{} #[lang=\"error_union\"] struct U<M>(M); #[lang=\"error_union_from\"] trait Fits<T>{type P;} #[lang=\"error_union_widen\"] fn widen<X,Y:Fits<X>>(x:X)->Y{loop{}}" ++
    " enum Result<T,E>{#[lang=\"Ok\"] Ok(T),#[lang=\"Err\"] Err(E)} use Result::*; trait From<T>{fn from(t:T)->Self;} impl<T> From<T> for T{fn from(t:T)->T{t}}" ++
    " enum Option<T>{Some(T),None} use Option::*; enum Flow<B,C>{#[lang=\"Continue\"] Go(C),#[lang=\"Break\"] Stop(B)} #[lang=\"Try\"] trait Try{type Output; type Residual; #[lang=\"from_output\"] fn from_output(x:Self::Output)->Self{loop{}} #[lang=\"branch\"] fn branch(self)->Flow<Self::Residual,Self::Output>;} trait FromResidual<R>{#[lang=\"from_residual\"] fn from_residual(r:R)->Self;}" ++
    " impl<T,E> Try for Result<T,E>{type Output=T; type Residual=Result<!,E>; fn branch(self)->Flow<Result<!,E>,T>{loop{}}} impl<T,E,F:From<E>> FromResidual<Result<!,E>> for Result<T,F>{fn from_residual(r:Result<!,E>)->Result<T,F>{loop{}}}" ++
    " impl<T> Try for Option<T>{type Output=T; type Residual=Option<!>; fn branch(self)->Flow<Option<!>,T>{loop{}}} impl<T> FromResidual<Option<!>> for Option<T>{fn from_residual(r:Option<!>)->Option<T>{loop{}}}" ++
    " #[lang=\"fn_once\"] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] trait FnMut<A>:FnOnce<A>{} #[lang=\"fn\"] trait Fn<A>:FnMut<A>{}" ++
    " struct A; struct B; struct C; struct W<T>(T);";
/// In the library an impl of its own makes a member one of the union, which overlaps here.
const wide = lib ++
    " impl<X,Y:Fits<X>> From<X> for Y{fn from(x:X)->Y{widen(x)}} fn a()->Result<u8,A>{Err(A)} fn b()->Result<u16,B>{Err(B)} fn some()->Option<u8>{None} fn yes()->bool{loop{}}";

test "rust.ext_types a body says the errors of its function" {
    var gpa = std.heap.ArenaAllocator.init(testing.allocator);
    defer gpa.deinit();
    const checkIn = @import("solve.zig").checkIn;
    // The errors, and the function `f` that has them. No type but the same one is accepted where the set is asked for.
    for ([_][2][]const u8{
        .{ "!", "fn f()->Result<u8,_>{Ok(1)}" },
        .{ "!", "fn f()->Result<u8,_>{loop{}}" },
        .{ "A", "fn f()->Result<u8,_>{Err(A)}" },
        .{ "A", "fn f()->Result<u8,_>{let x=a()?; Ok(x)}" },
        .{ "A|B", "fn f()->Result<u8,_>{let x=a()?; b()?; Ok(x)}" },
        .{ "A|B", "fn f()->Result<u8,_>{b()?; let x=a()?; Ok(x)}" },
        .{ "A|B", "fn f()->Result<u8,_>{if yes(){return Err(B)} match yes(){true=>Err(A),false=>{Ok(2)}}}" },
        .{ "A|B", "fn f()->Result<u8,_>{let e=B; if yes(){return Err(e)} loop{if yes(){break Err(A)}}}" },
        .{ "A|B|C", "fn f()->Result<u8,_>{g()?; Err(C)} fn g()->Result<u8,_>{b()?; Err(A)}" },
        // A function that only hands on what another returns has its errors.
        .{ "A|B", "fn f()->Result<u8,_>{g()} fn g()->Result<u8,_>{b()?; Err(A)}" },
        .{ "A|B", "fn f()->Result<u8,_>{let r=g(); return r} fn g()->Result<u8,_>{b()?; Err(A)}" },
        // The order of a chain is that of the questions.
        .{ "A", "fn f()->Result<u8,_>{g()} fn g()->Result<u8,_>{h()} fn h()->Result<u8,_>{a()}" },
        // What cannot run says its errors all the same.
        .{ "A|B", "fn f()->Result<u8,_>{return Err(A); Err(B)}" },
        // What leaves a closure does not leave the function.
        .{ "B", "fn f()->Result<u8,_>{let g=||{let x=a()?; Ok::<u8,A>(x)}; Err(B)}" },
        .{ "A|B", "fn f()->Result<u8,_>{let g=|x:Result<u8,A>|->Result<u8,A>{let y=x?; Ok(y)}; g(a())?; Err(B)}" },
        // The type around it says nothing of the errors.
        .{ "A", "fn f()->(Result<u8,_>){Err(A)}" },
        .{ "W<A>", "fn f()->Result<u8,_>{Err(W(A))}" },
        .{ "u8", "fn f()->Result<u8,_>{Err(1u8)}" },
        .{ "i32", "fn f()->Result<u8,_>{Err(1)}" },
        .{ "&'static str", "fn f()->Result<u8,_>{Err(\"no\")}" },
    }) |case| {
        errdefer debug.print("{s} = {s}\n", .{ case[1], case[0] });
        const caller = try std.fmt.allocPrint(gpa.allocator(), "fn t(){{let _:Result<u8,{s}>=f();}} {s}", .{
            case[0],
            case[1],
        });
        try testing.expectEqual(null, try checkIn(.blaze, try mem.concat(gpa.allocator(), u8, &.{ caller, wide })));
        // The body meets the set that it said.
        try testing.expectEqual(null, try checkIn(.blaze, try mem.concat(gpa.allocator(), u8, &.{ case[1], wide })));
        const other = try std.fmt.allocPrint(gpa.allocator(), "fn t(){{let _:Result<u8,C>=f();}} {s}{s}", .{
            case[1],
            wide,
        });
        try testing.expectEqual(.mismatched_types, try checkIn(.blaze, other));
    }
    for ([_][]const u8{
        // An error behind a parameter is that parameter.
        "fn t(){let _:Result<u8,A>=f(A);} fn f<E>(e:E)->Result<u8,_>{Err(e)}",
        "fn t(){let _:Result<u8,A>=f(a());} fn f<T,E>(r:Result<T,E>)->Result<T,_>{let x=r?; Ok(x)}",
        "fn t(w:W<u8>){let _:Result<u8,A|B>=w.f();} impl<T> W<T>{fn f(self)->Result<T,_>{b()?; if yes(){return Err(A)} Ok(self.0)}}",
    }) |source| {
        errdefer debug.print("{s}\n", .{source});
        try testing.expectEqual(null, try checkIn(.blaze, try mem.concat(gpa.allocator(), u8, &.{ source, wide })));
    }
}

test "rust.ext_types a body is checked against the errors that it said" {
    const checkIn = @import("solve.zig").checkIn;
    const Case = struct { []const u8, @import("../body/typed.zig").Code };
    for ([_]Case{
        // In blaze-2026.11 only the error itself widens.
        .{ "fn f()->Result<u8,_>{if yes(){return a()} Err(B)}", .mismatched_types },
        // `?` takes no `None` to an error, as where the errors are written.
        .{ "fn f()->Result<u8,_>{let x=some()?; Ok(x)}", .unsatisfied_bound },
        .{ "fn f()->Result<u8,_>{let x=a()?; Ok(yes())}", .mismatched_types },
        .{ "fn f()->Result<u8,_>{Err(any())} fn any<T:Copy>()->T{loop{}}", .type_annotations_needed },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        const source = try mem.concat(testing.allocator, u8, &.{ case[0], wide });
        defer testing.allocator.free(source);
        // A caller cannot tell a body with a fault from one without an answer.
        const got: anyerror!?@import("../body/typed.zig").Code = checkIn(.blaze, source);
        if (case[1] == .type_annotations_needed or mem.find(u8, case[0], "Ok(yes())") != null) {
            try testing.expectError(error.Reported, got);
        } else {
            try testing.expectEqual(case[1], try got);
        }
    }
}

test "rust.ext_types what cannot say its errors is refused" {
    var gpa = std.heap.ArenaAllocator.init(testing.allocator);
    defer gpa.deinit();
    const itemsIn = @import("solve.zig").itemsIn;
    const only = "E0121 `_` can stand only for the errors of a function that returns `Result<T, _>`: write the type";
    const bodiless = "E0121 this function has no body here that says its errors: write them in place of `_`";
    const method = "E0121 who calls a trait's method does not know which body runs: write its errors in place of `_`";
    for ([_][2][]const u8{
        .{ "fn f()->_{1}", only },
        .{ "fn f()->Option<_>{None}", only },
        .{ "fn f()->Result<_,A>{Err(A)}", only },
        .{ "fn f()->Result<_,_>{Err(A)}", only },
        .{ "fn f()->Result<u8,W<_>>{Err(W(A))}", only },
        .{ "fn f()->W<Result<u8,_>>{W(Err(A))}", only },
        .{ "fn f(x:Result<u8,_>){}", only },
        .{ "fn f(x:fn()->Result<u8,_>){}", only },
        // An alias can put its argument anywhere.
        .{ "type R<T,X>=Result<X,T>; fn f()->R<u8,_>{Ok(1)}", only },
        .{ "extern \"C\"{fn f()->Result<u8,_>;}", bodiless },
        .{ "trait T{fn f()->Result<u8,_>;}", bodiless },
        .{ "trait T{fn f()->Result<u8,_>{Err(A)}}", method },
        .{ "trait T{fn f()->Result<u8,A>;} impl T for u8{fn f()->Result<u8,_>{Err(A)}}", method },
        .{
            "fn f()->Result<u8,_>{f()?; Err(A)}",
            "E0391 the errors of `f` depend on themselves: write them in place of `_`",
        },
        .{
            "fn f()->Result<u8,_>{g()} fn g()->Result<u8,_>{h()} fn h()->Result<u8,_>{f()}",
            "E0391 the errors of `f` depend on themselves through `g` and `h`: write them in place of `_`",
        },
        .{
            "fn f()->Result<u8,_>{Err(||1)}",
            "E0121 an error of this function has a type without a name, which no caller can write: give it a type with one",
        },
        .{ "fn f<E>(e:E)->Result<u8,_>{a()?; Err(e)}", "non-ground error union member" },
        .{ "fn f()->Result<u8,_>{a()?; Err(\"no\")}", "non-ground error union member" },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        const got = try itemsIn(
            .blaze,
            try mem.concat(gpa.allocator(), u8, &.{ case[0], lib, " fn a()->Result<u8,A>{Err(A)}" }),
        );
        try testing.expectEqualStrings(case[1], got orelse "accepted");
    }
    // In Rust it is no type of a signature.
    try testing.expectEqualStrings("E0121", (try itemsIn(.rust2024, "fn f()->Result<u8,_>{Err(A)}" ++ lib)).?);
}

test "rust.ext_types a function of another crate says its errors" {
    const solve = @import("solve.zig");
    try testing.expectEqual(
        null,
        try solve.acrossIn(
            .blaze,
            comptime "pub fn f()->Result<u8,_>{b()?; Err(A)}" ++ public(wide),
            "fn t(){let _:dep::Result<u8,dep::A|dep::B>=dep::f();}",
        ),
    );
    try testing.expectEqual(
        .mismatched_types,
        try solve.acrossIn(
            .blaze,
            comptime "pub fn f()->Result<u8,_>{b()?; Err(A)}" ++ public(wide),
            "fn t(){let _:dep::Result<u8,dep::A>=dep::f();}",
        ),
    );
}

fn public(comptime source: []const u8) []const u8 {
    @setEvalBranchQuota(200_000);
    // A library signature also exposes the trait of a projected type such as Try::Output.
    var library = source;
    inline for (.{ "struct ", "enum ", "trait " }) |kind| {
        var out: []const u8 = "";
        var rest = library;
        while (mem.find(u8, rest, kind)) |at| {
            out = out ++ rest[0..at] ++ "pub " ++ kind;
            rest = rest[at + kind.len ..];
        }
        library = out ++ rest;
    }
    return library;
}

test "rust.ext_types omitted exits still require unit success after error inference" {
    const solve = @import("solve.zig");
    const library = comptime public(wide);
    const defs = " use std::Result;";
    try testing.expectEqual(null, try solve.withStd(library, "fn f()->Result<(),_>{}" ++ defs));
    try testing.expectEqual(null, try solve.withStd(library, "fn f()->Result<(),_>{return;}" ++ defs));
    try testing.expectEqual(.mismatched_types, try solve.withStd(library, "fn f()->Result<u8,_>{}" ++ defs));
    try testing.expectEqual(.missing_return_value, try solve.withStd(library, "fn f()->Result<u8,_>{return;}" ++ defs));
}

test "rust.ext_types only a returned subset widens in blaze-2027" {
    const solve = @import("solve.zig");
    const library = comptime public(wide);
    const defs = " use std::{Result,A,B,C}; fn a()->Result<u8,A>{loop{}} fn b()->Result<u8,B>{loop{}}";
    inline for (.{
        "fn f()->Result<u8,A|B>{a()}",
        "fn f()->Result<u8,A|B>{let r=a(); return r}",
        "fn f()->Result<u8,_>{if true{return a()} b()}",
        "fn f()->Result<u8,_>{b()?; a()}",
        "fn f()->Result<u8,_>{b()?; a()} #[rustc_diagnostic_item=\"blaze_trace_residual\"] fn frame<R>(move r:R, _: &'static str)->R{r}",
        "fn f()->Result<u8,_>{loop{if true{break a()} break b()}}",
        "fn f()->Result<u8,A|B>{'outer: loop{loop{break 'outer a()}}}",
        "fn f()->Result<u8,A|B|C>{g()} fn g()->Result<u8,B|A>{loop{}}",
    }) |src| {
        errdefer debug.print("{s}\n", .{src});
        try testing.expectEqual(null, try solve.withStd(library, src ++ defs));
    }
    inline for (.{
        "fn f()->Result<u8,B|C>{a()}",
        "fn f()->Result<u16,A|B>{return a()}",
        "fn f()->Result<u8,A|B>{let r:Result<u8,A|B> = a(); r}",
        "fn f()->Result<u8,A|B>{let r:Result<u8,A|B> = loop{break a()}; r}",
    }) |src| {
        errdefer debug.print("{s}\n", .{src});
        try testing.expectEqual(.mismatched_types, try solve.withStd(library, src ++ defs));
    }
}
