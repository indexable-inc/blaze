const std = @import("std");
const ty = @import("../../types/ty.zig");
const eq = @import("../../types/relate.zig").eq;
const witness = @import("../../types/witness.zig");
const T = ty.Term;

test "rust.ext_types a with scope replaces an impl everywhere or refuses" {
    const check = @import("../solve.zig").checkIn;
    const constant = " trait K{const N:u8;} impl K for S{const N:u8=1;} impl V:K for S{const N:u8=2;}";
    const list = " impl<X:Ord> Set<X>{fn new()->Set<X>{loop{}} fn put(&mut self,x:X){}}";
    const Case = struct { []const u8, ?@import("../../body/typed.zig").Code };
    for ([_]Case{
        .{ "fn f(x:S){with W{need(&x)}}", null },
        .{ "fn f(x:S)->O{with W{x.cmp(&x)}}", null },
        .{ "fn f(x:S)->O{with W{x.cmp(&S)}}", null },
        // Only W has the impl.
        .{ "fn f(x:P){need(&x)}", .unsatisfied_bound },
        .{ "fn f(x:P){with Q{need(&x)}}", null },
        .{ "fn f(x:P)->O{with Q{x.cmp(&x)}}", null },
        // An untouched type keeps its impl.
        .{ "fn f(x:R){with W{need(&x)}}", null },
        .{ "fn f<X:Ord>(x:X){with W{need(&x)}}", null },
        // Two impls for one trait and type name no choice, in either order.
        .{ "fn f(x:S){with W,V{need(&x)}}", .ambiguous_witness },
        .{ "fn f(x:S){with V,W{need(&x)}}", .ambiguous_witness },
        .{ "fn f(x:S,y:P){with W,Q{need(&x); need(&y)}}", null },
        .{ "fn f(x:S){with W{with V{need(&x)}}}", null },
        .{ "fn f(x:S){with S{need(&x)}}", .not_a_witness },
        // A container built outside holds T's order.
        .{ "fn f(x:&Set<S>){with W{all(x)}} fn all<X:Ord>(_:&Set<X>){}", .witness_unreached },
        .{ "fn f(x:S)->Set<S>{with W{make(x)}} fn make<X:Ord>(x:X)->Set<X>{Set(x)}", .witness_unreached },
        .{ "fn f(x:S)->Set<S via W>{with W{make(x)}} fn make<X:Ord>(x:X)->Set<X>{Set(x)}", null },
        .{ "fn f(x:S){with W{need::<S>(&x)}}", .witness_unreached },
        // The impl for Set<S> rests on S's.
        .{ "fn f(x:Set<S>){with W{low(&x)}} trait Low{} impl<X:Ord> Low for Set<X>{} fn low<X:Low>(_:&X){}", .witness_unreached },
        .{ "fn f(x:S via V){with W{need(&x)}}", null },
        .{ "fn f(x:S)->Set<S via W>{with W{let mut s=Set::new(); s.put(x); s}}" ++ list, null },
        .{ "fn f(x:S)->Set<S>{with W{let mut s=Set::new(); s.put(x); s}}" ++ list, .mismatched_types },
        .{ "fn f(s:&mut Set<S>,x:S){with W{s.put(x)}}" ++ list, .mismatched_types },
        .{ "fn f(x:S){with W{let g=|y:&S|need(y); g(&x)}}", null },
        .{ "fn f(x:S){with W{let g=need; g(&x)}}", null },
        .{ "fn f(x:S){with W{let g:fn(&S)=need; g(&x)}}", .witness_unreached },
        // An object, a constant and a path each pick an impl without a call.
        .{ "fn f(x:S){with V{let y:&dyn Show=&x;}} impl Show for S{fn show(&self){}} impl V:Show for S{fn show(&self){}} #[lang=\"unsize\"] trait Unsize<X:?Sized>{} #[lang=\"coerce_unsized\"] trait CoerceUnsized<X>{}", .witness_unreached },
        .{ "fn f()->u8{with V{S::N}}" ++ constant, null },
        .{ "fn f()->u8{with V{<S as K>::N}}" ++ constant, .witness_unreached },
        .{ "fn f(x:S)->O{with W{Ord::cmp(&x,&x)}}", null },
        .{ "fn f(x:S)->O{with W{S::cmp(&x,&x)}}", null },
        .{ "fn f(x:S)->O{with W{<S as Ord>::cmp(&x,&x)}}", .witness_unreached },
        // The choice ends with the scope.
        .{ "fn f(x:S){with W{need(&x)}; need(&x)}", null },
        .{ "fn f(x:S)->impl Ord{with W{keep(x)}} fn keep<X:Ord>(x:X)->X{x}", .witness_escapes },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var buf: [4096]u8 = undefined;
        try std.testing.expectEqual(case[1], try check(.blaze, try std.fmt.bufPrint(&buf, "{s}{s}{s}", .{
            case[0], witness.core,
            " impl V:Eq for S{fn same(&self,o:&S)->bool{false}} impl V:Ord for S{fn cmp(&self,o:&S)->O{O::L}} struct P; struct R;" ++
                " impl Q:Eq for P{fn same(&self,o:&P)->bool{true}} impl Q:Ord for P{fn cmp(&self,o:&P)->O{O::L}}" ++
                " impl Eq for R{fn same(&self,o:&R)->bool{true}} impl Ord for R{fn cmp(&self,o:&R)->O{O::L}}",
        })));
    }
}

test "rust.ext_types a with scope runs the impl it names" {
    const run = @import("../programs.zig").expectSourceIn;
    const equal = " #[lang=\"eq\"] trait Same<R>{fn eq(&self,o:&R)->bool; fn ne(&self,o:&R)->bool;} impl Same<S> for S{fn eq(&self,o:&S)->bool{self.0==o.0} fn ne(&self,o:&S)->bool{self.0!=o.0}}" ++
        " impl Always:Same<S> for S{fn eq(&self,o:&S)->bool{true} fn ne(&self,o:&S)->bool{false}} fn same<X:Same<X>>(a:&X,b:&X)->i32{if a.eq(b) {1} else {2}}";
    const add = " #[lang=\"add\"] trait Add<R>{type Output; fn add(self,r:R)->Self::Output;} impl Plus:Add<S> for S{type Output=S; fn add(self,r:S)->S{S(r.0)}}" ++
        " impl Wrap:Add<i32> for i32{type Output=i32; fn add(self,r:i32)->i32{9}}";
    for ([_]struct { []const u8, i32 }{
        .{ "fn f()->i32{let x=S(2); call(&x)}", 1 },
        .{ "fn f()->i32{let x=S(2); with W{call(&x)}}", 2 },
        .{ "fn f()->i32{let x=S(2); with W{deep(&x)}}", 2 },
        .{ "fn f()->i32{let x=S(2); with W{x.rank()}}", 2 },
        .{ "fn f()->i32{let x=S(2); with W{with V{call(&x)}}}", 3 },
        .{ "fn f()->i32{let x=S(2); let a=with W{call(&x)}; call(&x)}", 1 },
        .{ "fn f()->i32{with W{own(S(7))}}", 7 },
        .{ "fn f()->i32{let x=S(6); with W{show(&x)}}", 6 },
        .{ "fn f()->i32{let x=8i32; with N{call(&x)}}", 8 },
        .{ "fn f()->i32{let x=S(5); with W{S::rank(&x)}}", 5 },
        .{ "fn f()->i32{let x=S(5); with W{Rank::rank(&x)}}", 5 },
        .{ "fn f()->i32{with V{S::N}} trait K{const N:i32;} impl K for S{const N:i32=1;} impl V:K for S{const N:i32=2;}", 2 },
        .{ "fn f()->i32{let x=S(5); with W{let g=|y:&S|y.rank(); g(&x)}}", 5 },
        .{ "fn f()->i32{let a=S(4); let b=S(5); if a==b {1} else {2}}" ++ equal, 2 },
        .{ "fn f()->i32{let a=S(4); let b=S(5); with Always{if a==b {1} else {2}}}" ++ equal, 1 },
        .{ "fn f()->i32{let a=S(4); let b=S(5); with Always{same(&a,&b)}}" ++ equal, 1 },
        .{ "fn f()->i32{let x=S(2); with Plus{(x+S(3)).0}}" ++ add, 3 },
        .{ "fn f()->i32{let x=2; with Wrap{x+3i32}}" ++ add, 9 },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var buf: [4096]u8 = undefined;
        try run(.blaze, try std.fmt.bufPrint(&buf, "{s}{s}", .{ case[0], witness.native }), case[1]);
    }
}
