const std = @import("std");
const typed = @import("../../../body/typed.zig");
const testing = std.testing;

test "rust.body coverage of open domains and constants" {
    const Code = typed.Code;
    const check = @import("../../solve.zig").check;
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait Copy{} impl Copy for usize{} impl Copy for u8{} #[lang=\"structural_peq\"] trait Same{} " ++
        "const A:u8=1; const B:u8=A+1; const Z:usize=0; const M:i8=-128; const T:&str=\"t\"; const L:&[u8;2]=b\"ab\"; const Y:&u8=&3; " ++
        "struct P(u8); impl Same for P{} impl P{const Q:P=P(1); const N:u8=7;} struct R(u8); const X:R=R(1); " ++
        "enum E{F,G} impl E{const F:u8=0; const H:E=E::G; fn m(&self)->u8{match self{Self::F=>1,Self::G=>2}} fn n(self)->u8{match self{Self::H=>1,_=>2}}} impl Same for E{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} type W=E; struct J(E); impl Same for J{} impl J{const O:J=J(E::F); const T:J=J(E::G);} struct Y1<T>(T); impl<T> Y1<T>{const O:u8=1;} trait K{const C:u8;} const V:Pair=(1,true); type Pair=(u8,bool);";
    inline for ([_]struct { []const u8, ?Code }{
        .{ "fn f(x:usize)->u8{match x{0=>1,1..=9=>2,_=>3}}", null },
        .{ "fn f(x:usize)->u8{match x{0=>1,1..=9=>2}}", .non_exhaustive },
        .{ "fn f(x:usize)->u8{match x{0..=9=>1,10.. =>2}}", null },
        .{ "fn f(x:usize)->u8{match x{0..=0xffff_ffff_ffff_ffff=>1}}", .non_exhaustive },
        .{ "fn f(x:isize)->u8{match x{..0=>1,0=>2,1.. =>3}}", null },
        .{ "fn f(x:isize)->u8{match x{-0x8000_0000_0000_0000..=0x7fff_ffff_ffff_ffff=>1}}", .non_exhaustive },
        // A number past the end of its type wraps here too.
        .{
            "#[allow(overflowing_literals)] fn f(x:usize)->u8{match x{0..=0x1_0000_0000_0000_0000=>1}}",
            .non_exhaustive,
        },
        .{ "#[allow(overflowing_literals)] fn f(x:usize)->u8{match x{0x1_0000_0000_0000_0000.. =>1}}", null },
        .{
            "#[allow(overflowing_literals)] fn f(x:usize)->u8{match x{0..=0xffff_ffff_ffff_ffff=>1,0x1_0000_0000_0000_0000=>2}}",
            .non_exhaustive,
        },
        .{ "#[allow(overflowing_literals)] fn f(x:isize)->u8{match x{..=0x8000_0000_0000_0000=>1}}", .non_exhaustive },
        .{ "#[allow(overflowing_literals)] fn f(x:isize)->u8{match x{-0x8000_0000_0000_0001.. =>1}}", .non_exhaustive },
        .{ "fn f(x:(usize,bool))->u8{match x{(Z,true)=>1,(1..,_)=>2,(_,false)=>3}}", null },
        .{ "fn f(x:&str)->u8{match x{\"a\"|\"b\"=>1,T=>2,_=>3}}", null },
        .{ "fn f(x:&str)->u8{match x{\"a\"=>1,T=>2}}", .non_exhaustive },
        .{ "fn f(x:&str)->u8{match x{1=>1,_=>2}}", .mismatched_types },
        .{ "fn f(x:(&str,bool))->u8{match x{(\"a\",true)=>1,(_,true)=>2,(_,false)=>3}}", null },
        .{ "fn f(x:f64)->u8{match x{0.0=>1,1.0..=2.0=>2,_=>3}}", null },
        .{ "fn f(x:f64)->u8{match x{..0.0=>1,0.0.. =>2}}", .non_exhaustive },
        .{ "fn f(x:&[u8])->u8{match x{b\"ab\"=>1,L=>4,[]=>2,[_,..]=>3}}", .mismatched_types },
        .{ "fn f(x:&[u8])->u8{match x{b\"ab\"=>1,b\"\"=>2,[_,..]=>3}}", null },
        .{ "fn f(x:&[u8;2])->u8{match x{L=>1,_=>2}}", null },
        .{ "fn f(x:u8)->u8{match x{0=>0,A=>1,B..=255=>2}}", null },
        .{ "fn f(x:u8)->u8{match x{0=>0,A=>1,B=>2}}", .non_exhaustive },
        .{ "fn f(x:i8)->u8{match x{M..=-1=>0,0..=127=>2}}", null },
        .{ "fn f(x:(u8,bool))->u8{match x{(0|A,_)=>0,(B..,true)=>1,(2..=255,false)=>2}}", null },
        .{ "fn f(x:u8)->u8{match x{P::N=>1,<P>::N=>2,_=>3}}", null },
        .{ "fn f(x:usize)->u8{match x{A=>1,_=>3}}", .mismatched_types },
        .{ "fn f(x:P)->u8{match x{P::Q=>1,_=>3}}", null },
        .{ "fn f(x:R)->u8{match x{X=>1,_=>3}}", .unsatisfied_bound },
        .{ "fn f(x:&u8)->u8{match x{Y=>1,_=>3}}", null },
        .{ "fn f(x:&u8)->u8{match x{A=>1,_=>3}}", .mismatched_types },
        .{ "fn f(x:E)->u8{match x{E::H=>1,W::F=>2,W::G=>3}}", null },
        .{ "fn f(x:E)->u8{match x{E::H=>1,E::F=>2}}", null },
        .{ "fn f(x:J)->u8{match x{J::O=>1,J::T=>2}}", null },
        .{ "fn f(x:J)->u8{match x{J::O=>1}}", .non_exhaustive },
        .{ "fn f(x:(J,bool))->u8{match x{(J::O,_)=>1,(J::T,true)=>2,(J(E::G),false)=>3}}", null },
        .{ "fn f(x:Pair)->u8{match x{V=>1,(0|2..,_)=>2,(1,false)=>3}}", null },
        .{ "fn f<const N:u8>(x:u8)->u8{match x{N=>1,_=>3}}", .open_constant },
        .{ "fn f<const N:u8>(x:&&u8)->u8{match x{N=>1,_=>3}}", .open_constant },
        .{ "fn f<const N:bool>(x:u8)->u8{match x{N=>1,_=>3}}", .mismatched_types },
        .{ "fn f<const N:bool>(x:&u8)->u8{match x{N=>1,_=>3}}", .mismatched_types },
        .{ "fn f<const N:u8>(x:u8)->u8{match x{N..=5=>1,_=>3}}", .open_constant },
        .{ "#[allow(overflowing_literals)] fn f<const N:u8>(x:u8)->u8{match x{N..=256=>1,_=>3}}", .open_constant },
        // Each instance has its own value for a block.
        .{ "#[allow(overflowing_literals)] fn f<const N:u8>(x:u8)->u8{match x{const{N}..=261=>1,_=>3}}", null },
        .{ "fn f<const N:u8>(x:u8)->u8{match x{const{N}=>1,_=>3}}", null },
        .{ "fn f<T>(x:u8)->u8{match x{const{let y=|z:u8|z;5}..=9=>1,_=>3}}", null },
        .{ "fn f<const N:u8>(x:u8)->u8{match x{const{5}=>1,_=>3}}", null },
        .{ "fn f<T>(x:u8)->u8{match x{const{5}..=9=>1,_=>3}}", null },
        .{ "fn f()->u8{match E::m{E::m=>1,_=>2}}", .function_pattern },
        .{ "fn f(x:u8)->u8{match x{E::m=>1,_=>2}}", .function_pattern },
        .{ "fn f(){let E::m=E::m;}", .function_pattern },
        .{ "fn f(x:u8)->u8{match x{S..=5=>1,_=>3}} static S:u8=0;", .runtime_pattern },
        .{ "fn f(x:u8)->u8{match x{0..=S=>1,_=>3}} static mut S:u8=0;", .runtime_pattern },
        .{ "fn f(x:u8)->u8{let n=1;match x{n..=5=>1,_=>3}}", .runtime_pattern },
        // Only the end says of which type the range is.
        .{ "fn f(){let g=|x|match x{Void..=Void=>1,_=>3};} struct Void;", .unordered_range },
        .{ "fn f(){let g=|x|match x{m..=m=>1,_=>3};} fn m(){}", .unordered_range },
        .{ "fn f(){let g=|x|match x{S..=S=>1,_=>3};} static S:u8=1;", .runtime_pattern },
        .{ "fn f<T:K>(x:u8)->u8{match x{T::C=>1,_=>3}}", .open_constant },
        .{ "fn f<T>(x:u8)->u8{match x{Y1::<T>::O=>1,_=>3}}", null },
        .{ "fn f<T:K>(x:u8)->u8{match x{<Y1<T> as K>::C=>1,_=>3}} impl<T:K> K for Y1<T>{const C:u8=1;}", null },
        .{ "fn f<T:K>(x:u8)->u8{match x{<Y1<T> as K>::C..=9=>1,_=>3}} impl<T:K> K for Y1<T>{const C:u8=1;}", null },
        .{
            "fn f<T:M>(x:u8)->u8{match x{<Y1<T> as K>::C=>1,_=>3}} trait M{} impl<T:M> M for Y1<T>{} impl<S:M> K for S{const C:u8=1;}",
            null,
        },
        .{
            "fn f<T:M>(x:bool)->u8{match x{<Y1<T> as B2>::C=>1,false=>3}} trait M{} impl<T:M> M for Y1<T>{} trait B2{const C:bool;} impl<S:M> B2 for S{const C:bool=true;}",
            null,
        },
        .{
            "fn f<T:m::M>(x:u8)->u8{match x{<Y1<T> as K>::C=>1,_=>3}} mod m{pub trait M{} impl<T:M> M for super::Y1<T>{} impl<S:M> super::K for S{const C:u8=1;}}",
            null,
        },
        .{
            "fn f<T>(x:bool)->u8{match x{<Y1<T> as D>::C=>1,false=>3}} trait D{const C:bool=true;} impl<T> D for Y1<T>{}",
            null,
        },
        .{
            "fn f<T>(x:u8)->u8{match x{<Y1<T> as D>::C=>1,_=>3}} trait D:K{const C:u8=<Self as K>::C;} impl<T> K for Y1<T>{const C:u8=1;} impl<T> D for Y1<T>{}",
            null,
        },
        .{
            "fn f<T:K>(x:u8)->u8{match x{<Y1<T> as D>::C=>1,_=>3}} trait D:K{const C:u8=<Self as K>::C;} impl<T:K> K for Y1<T>{const C:u8=T::C;} impl<T:K> D for Y1<T>{}",
            .open_constant,
        },
        .{ "fn f<T:D>(x:u8)->u8{match x{T::C=>1,_=>3}} trait D{const C:u8=1;}", .open_constant },
        .{
            "fn f<T>(x:u8)->u8 where Y1<T>:K{match x{<Y1<T> as K>::C=>1,_=>3}} impl K for Y1<u8>{const C:u8=1;}",
            .open_constant,
        },
        .{
            "fn f<'a>(x:u8,_y:&'a u8)->u8{match x{<U<'a> as K>::C=>1,_=>3}} struct U<'a>(&'a u8); impl<'a> K for U<'a>{const C:u8=1;}",
            null,
        },
        .{
            "fn f<'a>(x:bool,_y:&'a u8)->u8{match x{U::<'a>::O=>1,false=>3}} struct U<'a>(&'a u8); impl<'a> U<'a>{const O:bool=true;}",
            null,
        },
        .{
            "fn f<'a,T:K>(x:u8,_y:&'a T)->u8{match x{<U<'a,T> as K>::C=>1,_=>3}} struct U<'a,T>(&'a T); impl<'a,T:K> K for U<'a,T>{const C:u8=T::C;}",
            .open_constant,
        },
        .{
            "fn f(x:[E;24])->u8{match x{[E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F]=>1,_=>3}}",
            null,
        },
        .{
            "fn f(x:&[u8])->u8{match x{[b'!',b'E',b'L',b'E',b'M',b'E',b'N',b'T',..]=>1,[b'!',b'A',b'T',b'T',b'L',b'I',b'S',b'T',..]=>2,[b'?',..]=>3,_=>4}}",
            null,
        },
        .{ "fn f(x:Pair)->u8{match x{V=>1,(_,true)=>2,(_,false)=>3}}", null },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try testing.expectEqual(case[1], try check(case[0] ++ defs));
    }
}

test "rust.body an end of a range that is no constant has the error itself" {
    const checkAt = @import("../../solve.zig").checkAt;
    const lang = " #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} impl Copy for u8{}";
    for ([_]struct { []const u8, []const u8, []const u8, typed.Code }{
        .{ "n", "u8", "fn f(x:u8,n:u8)->u8{match x{0..n=>1,_=>3}}", .runtime_pattern },
        .{ "S", "u8", "fn f(x:u8)->u8{match x{0..=S=>1,_=>3}} static S:u8=1;", .runtime_pattern },
        .{ "N", "u8", "fn f<const N:u8>(x:u8)->u8{match x{0..=N=>1,_=>3}}", .open_constant },
        .{ "T", "u8", "fn f<T:K>(x:u8)->u8{match x{0..=T::C=>1,_=>3}} trait K{const C:u8;}" ++ lang, .open_constant },
        // Its type is wrong too, and that is the only error.
        .{ "S", "bool", "fn f(x:u8)->u8{match x{S..=5=>1,_=>3}} static S:bool=true;", .mismatched_types },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[2]});
        try testing.expectEqual(case[3], try checkAt(case[0], case[1], case[2]));
    }
    // In our language `n` is a reference here, and its name stands for what that points to.
    const change = "fn f(x:u8,mut n:u8)->u8{match x{0..n=>1,_=>3}}";
    try testing.expectEqual(.runtime_pattern, try @import("../../solve.zig").checkIn(.blaze2027, change));
}

test "rust.body a constant of another type has that type, and the value has the one that is expected" {
    const expectMismatch = @import("../../solve.zig").expectMismatch;
    try expectMismatch("C", "bool", "u8", "fn f(x:u8)->u8{match x{C=>1,_=>3}} const C:bool=true;");
    try expectMismatch("N", "bool", "u8", "fn f<const N:bool>(x:u8)->u8{match x{N=>1,_=>3}}");
    // The references of the value do not count for a parameter.
    try expectMismatch("N", "bool", "u8", "fn f<const N:bool>(x:&u8)->u8{match x{N=>1,_=>3}}");
}
