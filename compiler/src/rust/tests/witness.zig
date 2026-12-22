const std = @import("std");

pub const core =
    " #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} enum O{L,G}" ++
    " trait Eq{fn same(&self,o:&Self)->bool;} trait Ord:Eq{fn cmp(&self,o:&Self)->O; fn top(self,o:Self)->Self where Self:Sized{self}}" ++
    " struct S; struct T; struct Set<X>(X); fn need<X:Ord>(_:&X){} fn show<X:Show>(_:X){} trait Show{fn show(&self);}" ++
    " impl Eq for S{fn same(&self,o:&S)->bool{true}} impl Ord for S{fn cmp(&self,o:&S)->O{O::L}}" ++
    " impl W:Eq for S{fn same(&self,o:&S)->bool{true}} impl W:Ord for S{fn cmp(&self,o:&S)->O{O::G}}";

test "rust.ext_types witnesses never meet another impl" {
    const check = @import("solve.zig").check;
    const Case = struct { []const u8, ?@import("../body/typed.zig").Code };
    for ([_]Case{
        // Values convert, containers do not.
        .{ "fn f(x:S)->S via W{x}", null },
        .{ "fn f(x:S via W)->S{x}", null },
        .{ "fn f(x:&[S])->&[S via W]{x}", null },
        .{ "fn f(x:&mut S)->&S via W{x}", null },
        .{ "fn f(x:&S)->&mut S via W{x}", .mismatched_types },
        .{ "fn f(x:(S,[S via W;2]))->(S via W,[S;2]){x}", null },
        .{ "fn f(x:Set<S>)->Set<S via W>{x}", .mismatched_types },
        .{ "fn f(x:Set<S via W>)->Set<S>{x}", .mismatched_types },
        .{ "fn f(x:&Set<S>)->&Set<S via W>{x}", .mismatched_types },
        .{ "fn f(x:Set<S via W>)->Set<S via W>{x}", null },
        // The witness serves bounds and methods.
        .{ "fn f(x:&S via W){need(x)}", null },
        .{ "fn f(x:&S via W,y:&S via W)->O{x.cmp(y)}", null },
        .{ "fn f(x:S via P)->u8{x.pick()} trait Pick{type Out; fn pick(&self)->Self::Out;} impl P:Pick for S{type Out=u8; fn pick(&self)->Self::Out{1}} impl Pick for S{type Out=u16; fn pick(&self)->u16{1}}", null },
        .{ "fn f(x:S)->u16{x.pick()} trait Pick{type Out; fn pick(&self)->Self::Out;} impl P:Pick for S{type Out=u8; fn pick(&self)->Self::Out{1}} impl Pick for S{type Out=u16; fn pick(&self)->u16{1}}", null },
        // Nothing selects a named impl by itself.
        .{ "fn f(x:T){show(x)} impl N:Show for T{fn show(&self){}}", .unsatisfied_bound },
        .{ "fn f(x:T via N){show(x)} impl N:Show for T{fn show(&self){}}", null },
        // Blanket impls are solved again, other impls come from the type.
        .{ "fn f(x:S via W){show(x)} impl<X:Ord> Show for X{fn show(&self){}}", null },
        .{ "fn f(x:T via N){show(x)} trait Name{} impl N:Name for T{} impl<X:Name> Show for X{fn show(&self){}}", null },
        .{ "fn f(x:S via W){show(x)} impl Show for S{fn show(&self){}}", null },
        // An open argument is settled by the witness's only impl, not by T's.
        .{ "fn f(x:S via P){let v=make();to(&x,&v);low(&v)} fn make<X>()->X{loop{}} fn to<X:To<Y>,Y>(_:&X,_:&Y){} fn low<X:Low>(_:&X){} trait Low{} impl Low for u8{} impl Low for u32{} trait To<Y>{} impl P:To<u8> for S{} impl To<u16> for S{}", null },
        .{ "fn f(x:S){let v=make();to(&x,&v);low(&v)} fn make<X>()->X{loop{}} fn to<X:To<Y>,Y>(_:&X,_:&Y){} fn low<X:Low>(_:&X){} trait Low{} impl Low for u8{} impl Low for u32{} trait To<Y>{} impl P:To<u8> for S{} impl To<u16> for S{}", .unsatisfied_bound },
        // The index has learned the header's shape, of S, before `S via W` asks.
        .{ "fn f(x:S,y:S via W){show(x);show(y)} impl Show for S{fn show(&self){}}", null },
        .{ "fn f(x:S via W){copy(x)} impl Copy for S{} fn copy<X:Copy>(_:X){}", null },
        .{ "fn f(x:S via W){copy(x)} fn copy<X:Copy>(_:X){}", .unsatisfied_bound },
        // T's impl of a trait below or above the witness's could disagree.
        .{ "fn f(x:S via W){low(x)} trait Low:Ord{} impl Low for S{} fn low<X:Low>(_:X){}", .unsatisfied_bound },
        // This impl hands out a set in T's order.
        .{ "fn f(x:S via W){all(x)} trait All{fn all(&self)->Set<Self>;} impl All for S{fn all(&self)->Set<S>{loop{}}} fn all<X:All>(_:X){}", .unsatisfied_bound },
        .{ "fn f<X>(x:X via G){need(&x)} impl<X> G:Eq for X{fn same(&self,o:&X)->bool{true}} impl<X> G:Ord for X{fn cmp(&self,o:&X)->O{O::L}}", null },
        // The words stay ordinary names.
        .{ "fn f(via:u8)->u8{let with=via; let using=with; using}", null },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var buf: [4096]u8 = undefined;
        try std.testing.expectEqual(case[1], try check(try std.fmt.bufPrint(&buf, "{s}{s}", .{ case[0], core })));
    }
}

test "rust.ext_types named impls are refused by name" {
    const items = @import("solve.zig").items;
    for ([_]struct { []const u8, ?[]const u8 }{
        .{ "", null },
        .{ "impl C:Copy for S{}", "named impl `C` cannot override `Copy`" },
        .{ "unsafe trait U{} unsafe impl C:U for S{}", "named impl `C` cannot override `U`" },
        .{ "impl C:Ord for S{fn cmp(&self,o:&S)->O{O::L}}", "named impl `C` must also implement `Eq`" },
        .{ "impl W:Eq for S{fn same(&self,o:&S)->bool{true}}", "duplicate named impl" },
        .{ "impl W:Show for T{fn show(&self){}}", "impls of one witness are for different types" },
        .{ "impl C:Show for S{}", "E0046" },
        .{ "impl C:Show for S{fn show(&self,x:u8){}}", "E0050" },
        .{ "trait All:Sized{fn all(&self)->Set<Self>;} impl C:All for S{fn all(&self)->Set<S>{loop{}}}", "E0053" },
        .{ "trait All:Sized{fn all(&self)->Set<Self>;} impl C:All for S{fn all(&self)->Set<S via C>{loop{}}}", null },
        .{ "trait All:Sized{fn all<X:Into<Self>>(&self,x:X);} trait Into<X>{} impl C:All for S{fn all<X:Into<S>>(&self,x:X){}}", "named impl `C` cannot supply, because of where it uses `Self`: `all`" },
        .{ "impl Show for S via W{fn show(&self){}}", "impl for a witness type" },
        .{ "fn g(x:T via W){}", "the witness is for another type" },
        .{ "fn g(x:S via T){}", "a witness must be a named impl" },
        .{ "fn g(x:S via W<u8>){}", "a witness takes no arguments" },
        .{ "fn g(x:(S via W) via W){}", "a witness type takes one witness" },
        .{ "fn g(x:W){}", "E0573" },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var buf: [4096]u8 = undefined;
        const got = try items(try std.fmt.bufPrint(&buf, "{s}{s}", .{ case[0], core }));
        if (case[1]) |want| try std.testing.expectEqualStrings(want, got orelse "accepted") else if (got) |reason| {
            std.debug.print("{s}\n", .{reason});
            return error.Refused;
        }
    }
}

test "rust.ext_types witness conversions keep ownership, loans and drops" {
    const lib = " struct S(u8); struct D(u8); trait Tr{} impl W:Tr for S{} impl V:Tr for D{}" ++
        " #[lang=\"sized\"] trait Sz{} #[lang=\"copy\"] trait Cp{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} impl Dr for D{fn drop(&mut self){}}";
    // Source, the fault's code or 0, drops.
    for ([_]struct { []const u8, u16, usize }{
        .{ "fn f(x:S)->S via W{x}", 0, 0 },
        .{ "fn f(x:&S)->&S via W{x}", 0, 0 },
        .{ "fn f(x:&[S via W])->&[S]{x}", 0, 0 },
        .{ "fn f(x:S)->S via W{let y:S via W=x; let z=x; y}", 382, 0 },
        .{ "fn f(x:&mut S)->u8{let y:&S via W=x; let z:&S=y; let v=z.0; x.0=3; v}", 0, 0 },
        .{ "fn f(x:&mut S)->u8{let y:&S via W=x; x.0=3; let z:&S=y; z.0}", 506, 0 },
        .{ "fn f()->&'static S via W{let x=S(1); &x}", 515, 0 },
        // T's `drop` runs on the same paths, whichever witness the value carries.
        .{ "fn f(x:D){}", 0, 1 },
        .{ "fn f(x:D via V){}", 0, 1 },
        .{ "fn f(x:D)->D{x}", 0, 0 },
        .{ "fn f(x:D)->D via V{x}", 0, 0 },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const r = try @import("flow.zig").single(a, try std.mem.concat(a, u8, &.{ case[0], lib }));
        const out = try r.out;
        try std.testing.expectEqual(case[1], if (out == .fault) @backingInt(out.fault.code) else 0);
        if (out == .fault) continue;
        var drops: usize = 0;
        for (out.body.blocks) |b| if (b.terminator == .drop) {
            drops += 1;
        };
        try std.testing.expectEqual(case[2], drops);
    }
}

/// Traits, impls and a generic caller for programs that run.
pub const native =
    " #[lang=\"copy\"] trait Copy{} impl Copy for i32{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} struct S(i32); struct Two{a:S,b:S}" ++
    " trait Rank{type Out; fn rank(&self)->i32; fn twice(&self)->i32{let a=self.rank(); two(a,self.rank())}} fn two(a:i32,b:i32)->i32{b}" ++
    " impl Rank for S{type Out=S; fn rank(&self)->i32{1}} impl W:Rank for S{type Out=Two; fn rank(&self)->i32{self.0}}" ++
    " impl V:Rank for S{type Out=S; fn rank(&self)->i32{3}}" ++
    " fn call<X:Rank>(x:&X)->i32{x.rank()} fn deep<X:Rank>(x:&X)->i32{call(x)} fn own<X:Rank>(x:X)->i32{x.twice()}" ++
    " impl Rank for i32{type Out=S; fn rank(&self)->i32{4}} impl N:Rank for i32{type Out=S; fn rank(&self)->i32{*self}} struct Box<X>{x:X} fn held<X:Rank>(b:&Box<X>)->i32{b.x.rank()}" ++
    " trait Show{fn show(&self)->i32;} impl<X:Rank> Show for X{fn show(&self)->i32{self.rank()}} fn show<X:Show>(x:&X)->i32{x.show()}";

test "rust.ext_types a witness runs its own impl" {
    const run = @import("programs.zig").expectSource;
    for ([_]struct { []const u8, i32 }{
        .{ "fn f()->i32{let b=Box{x:8}; held(&b)}", 4 },
        .{ "fn f()->i32{let x=S(2); call(&x)}", 1 },
        .{ "fn f()->i32{let x=S(2); call::<S via W>(&x)}", 2 },
        .{ "fn f()->i32{let x=S(2); call::<S via V>(&x)}", 3 },
        .{ "fn f()->i32{let x=S(2); deep::<S via W>(&x)}", 2 },
        .{ "fn f()->i32{own::<S via W>(S(7))}", 7 },
        .{ "fn f()->i32{let x:S via W=S(2); let y:S=x; y.rank()}", 1 },
        .{ "fn f()->i32{let x:S via W=S(5); x.rank()}", 5 },
        .{ "fn f()->i32{let x=S(6); show::<S via W>(&x)}", 6 },
        .{ "fn f()->i32{let b:Box<i32 via N>=Box{x:8}; held(&b)}", 8 },
        .{ "fn f()->i32{at(call)} fn at(p:fn(&S via W)->i32)->i32{let x=S(9); p(&x)}", 9 },
    }) |case| {
        var buf: [4096]u8 = undefined;
        try run(try std.fmt.bufPrint(&buf, "{s}{s}", .{ case[0], native }), case[1]);
    }
}

test "rust.ext_types a trait object of a witness is refused by name" {
    const mono = @import("../mono/mod.zig");
    for ([_]struct { []const u8, ?anyerror }{ .{ "&3i32", null }, .{ "wit(&3i32)", error.GapWitnessObject } }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const text = try std.mem.replaceOwned(u8, a, mono.virtual_fixture, "&3i32", case[0]);
        var out: mono.Product = .{};
        errdefer std.debug.print("{s} {?s}\n", .{ case[0], out.fault });
        const r = @import("../compile.zig").single(a, try std.mem.concat(a, u8, &.{ text, " impl W:Get for i32{fn get(&self)->i32{1}} fn wit(x:&i32 via W)->&i32 via W{x}" }), null, &out);
        if (case[1]) |want| try std.testing.expectError(want, r) else try r;
    }
}
