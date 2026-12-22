const std = @import("std");

test "rust.ext_types canonical sets and injection paths" {
    const check = @import("solve.zig").check;
    const defs = " #[lang=\"sized\"] trait S{} #[lang=\"error_union\"] struct U<M>(M); #[lang=\"error_union_from\"] trait Fits<T>{type P;} struct A; struct B; struct C; enum M{P,Q(u8)} enum R<T,E>{V(T),W(E)}";
    const bound = " fn need<X: Fits<Y>,Y>(_:X,_:Y){}";
    const route = " enum Route { #[lang=\"Continue\"] Value(u8), #[lang=\"Break\"] Stop(A) } #[lang=\"branch\"] fn split(x:u8)->Route {loop{}} #[lang=\"from_residual\"] fn residual<X: Fits<A>>(x:A)->X {loop{}}";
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
        errdefer std.debug.print("{s}\n", .{case[0]});
        try std.testing.expectEqual(case[1], try check(case[0]));
    }
}
