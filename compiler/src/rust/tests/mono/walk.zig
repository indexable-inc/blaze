//! Loops over functions that yield, as whole programs: what they compute, in which order values end when a loop is
//! left, and that nothing asks for the next value any more.
const std = @import("std");
const mono = @import("../../mono/mod.zig");
const compile = @import("../../compile.zig");
const programs = @import("../programs.zig");
const ssa = @import("../../../ir/ssa/mod.zig");

fn times(comptime n: usize, comptime text: []const u8) *const [n * text.len]u8 {
    comptime {
        @setEvalBranchQuota(1000 + 2 * n * text.len);
        var out: [n * text.len]u8 = undefined;
        for (&out, 0..) |*byte, i| byte.* = text[i % text.len];
        const all = out;
        return &all;
    }
}

const prelude = @import("coroutine.zig").generators ++
    \\ impl Copy for usize{}
    \\ #[lang="panic_const_add_overflow"] fn over()->!{loop{}} #[lang="panic_const_sub_overflow"] fn under()->!{loop{}} #[lang="panic_const_mul_overflow"] fn large()->!{loop{}}
    \\ #[lang="panic_const_rem_by_zero"] fn zero()->!{loop{}} #[lang="panic_const_rem_overflow"] fn rem()->!{loop{}}
    \\ trait IntoIterator{type Item; type IntoIter:Iterator<Item=Self::Item>; #[lang="into_iter"] fn into_iter(self)->Self::IntoIter;}
    \\ impl<I:Iterator> IntoIterator for I{type Item=I::Item; type IntoIter=I; fn into_iter(self)->I{self}}
    \\ #[lang="walk"] trait Walk:Iterator{#[lang="walk_run"] fn run(self) yields Self::Item;}
    \\ struct Loud(*mut i32,i32); impl Drop for Loud{fn drop(&mut self){log(self.0,self.1)}} fn log(p:*mut i32,n:i32){unsafe(ptr){*p=*p*10+n;}}
    \\ fn up(n:i32) yields i32 {let mut i=1; while i<n {yield i; i=i+1;}}
    \\ fn odd(a:impl Iterator<Item=i32>) yields i32 {for x in a {if x%2==1 {yield x}}}
    \\ fn three(n:i32) yields i32 {yield n; for x in up(3) {yield x} yield 9;}
    \\ fn loud(p:*mut i32) yields i32 {let a=Loud(p,1); yield 5; let b=Loud(p,2); yield 6; end(a); yield 7;}
    \\ fn thru(a:impl Iterator<Item=i32>,k:Loud) yields i32 {for x in a {yield x}}
    \\ struct Down(i32); impl Iterator for Down{type Item=i32; fn next(&mut self)->Option<i32>{self.0=self.0-1; if self.0<0 {None} else {Some(self.0)}}}
    \\ struct Plus<I>(I,i32); impl<I:Iterator<Item=i32>> Iterator for Plus<I>{type Item=i32; fn next(&mut self)->Option<i32>{match self.0.next() {Some(x)=>Some(x+self.1),None=>None}}}
    \\ impl<I:Iterator<Item=i32>> Walk for Plus<I>{fn run(self) yields i32 {for x in self.0 {yield x+self.1}}}
    \\ struct Above<I>(I,i32); impl<I:Iterator<Item=i32>> Iterator for Above<I>{type Item=i32; fn next(&mut self)->Option<i32>{loop {match self.0.next() {Some(x)=>if x>self.1 {return Some(x);},None=>return None}}}}
    \\ impl<I:Iterator<Item=i32>> Walk for Above<I>{fn run(self) yields i32 {for x in self.0 {if x>self.1 {yield x}}}}
    \\ struct Held<A,I,B>(A,I,B);
    \\
;

test "rust.code a loop over a walk runs its body where the walk yields" {
    const rows = [_]struct { []const u8, i32 }{
        .{ "fn f()->i32{let mut s=0; for x in up(5) {s=s*10+x;} s}", 1234 },
        .{ "fn f()->i32{let mut s=0; for x in up(9) {if x==4 {break;} s=s*10+x;} s}", 123 },
        .{ "fn f()->i32{let mut s=0; for x in up(6) {if x==3 {continue;} s=s*10+x;} s}", 1245 },
        .{ "fn g()->i32{for x in up(9) {if x*x>20 {return x;}} 0} fn f()->i32{g()}", 5 },
        .{ "fn f()->i32{let mut s=7; for x in up(1) {s=s*10+x;} s}", 7 },
        // A walk over a walk.
        .{ "fn f()->i32{let mut s=0; for x in odd(up(8)) {s=s*10+x;} s}", 1357 },
        .{ "fn f()->i32{let mut s=0; for x in odd(odd(three(5))) {s=s*10+x;} s}", 519 },
        .{ "fn f()->i32{let mut s=0; for x in up(3) {for y in up(3) {s=s*10+x*y;}} s}", 1224 },
        // Several yields, with a small body that is there for each and a large one that is there once.
        .{ "fn f()->i32{let mut s=0; for x in three(5) {s=s*10+x;} s}", 5129 },
        .{
            "fn f()->i32{let mut s=0; let mut t=0; for x in three(5) {" ++
                comptime times(40, "t=t+x; if t>40 {t=t-3;} ") ++ "s=s*10+x;} s}",
            5129,
        },
        .{
            "fn f()->i32{let mut s=0; let mut t=0; for x in three(5) {" ++
                comptime times(40, "t=t+x; if t>40 {t=t-3;} ") ++ "if x==2 {break;} s=s*10+x;} s}",
            51,
        },
        // The walk is made before the loop, in one of two ways, or by a function that hides what it is.
        .{
            "fn g(c:bool)->i32{let w=if c {up(3)} else {up(4)}; let mut s=0; for x in w {s=s*10+x;} s} fn f()->i32{g(true)*1000+g(false)}",
            12123,
        },
        .{
            "fn some(n:i32)->impl Iterator<Item=i32>{odd(up(n))} fn f()->i32{let mut s=0; for x in some(6) {s=s*10+x;} s}",
            135,
        },
        // Somebody else asks it too, so it stays a value.
        .{ "fn f()->i32{let mut w=up(5); w.next(); let mut s=0; for x in w {s=s*10+x;} s}", 234 },
        .{ "fn f()->i32{let mut w=up(5); let mut s=0; loop {match w.next() {Some(x)=>s=s*10+x,None=>break}} s}", 1234 },
        // What it yields can borrow from what the caller lent it.
        .{
            "fn each(a:&[i32;3]) yields &i32 {let mut i=0; while i<3 {yield &a[i]; i=i+1;}} fn f()->i32{let a=[4,5,6]; let mut s=0; for x in each(&a) {s=s*10+*x;} s}",
            456,
        },
        // A generator without a name is the same thing.
        .{ "fn f()->i32{let k=3; let mut s=0; for x in gen move {yield k; yield k+1;} {s=s*10+x;} s}", 34 },
        // An iterator that says how it runs a loop runs it. This one counts one higher, which no real one may.
        .{
            "impl Walk for Down{fn run(mut self) yields i32 {while self.0>0 {yield self.0; self.0=self.0-1;}}} fn f()->i32{let mut s=0; for x in Down(4) {s=s*10+x;} s}",
            4321,
        },
        .{ "fn f()->i32{let mut s=0; for x in Down(4) {s=s*10+x;} s}", 3210 },
        // A walk in an adapter that maps, in one that filters, and one of these in the other.
        .{ "fn f()->i32{let mut s=0; for x in Plus(up(4),1) {s=s*10+x;} s}", 234 },
        .{ "fn f()->i32{let mut s=0; for x in Above(up(6),3) {s=s*10+x;} s}", 45 },
        .{ "fn f()->i32{let mut s=0; for x in Plus(Above(up(6),3),1) {s=s*10+x;} s}", 56 },
        .{ "fn f()->i32{let mut s=0; for x in Above(Plus(up(6),1),3) {s=s*10+x;} s}", 456 },
        .{
            "fn sum(w:Plus<impl Iterator<Item=i32>>)->i32{let mut s=0; for x in w {s=s*10+x;} s} fn f()->i32{sum(Plus(up(4),1))}",
            234,
        },
        // An iterator that a caller hands over runs its loop too. This one counts one higher, which no real one may.
        .{
            "impl Walk for Down{fn run(self) yields i32 {let mut i=self.0-1; while i>=0 {yield i+1; i=i-1;}}} fn sum(mut w:Down)->i32{let mut s=0; loop {match w.next() {Some(x)=>s=s*10+x,None=>break}} s} fn f()->i32{sum(Down(4))}",
            4321,
        },
        // A type with an alignment promises it for the address of its fields, so it stays whole. Both buffers are
        // small, so two that stood alone could not both be at such an address.
        .{
            "#[repr(C,align(64))] struct Wide<I>([i32;3],I); fn f()->i32{let mut a=Wide([1,2,3],up(4)); let mut b=Wide([4,5,6],up(3)); let mut s=0; loop {match a.1.next() {Some(x)=>s=s*10+x,None=>break}} loop {match b.1.next() {Some(x)=>s=s*10+x,None=>break}} if (&raw const a.0) as usize%64!=0 {return 1;} if (&raw const b.0) as usize%64!=0 {return 2;} s}",
            12312,
        },
    };
    var all: programs.Rows = .{};
    for (rows) |row| all.check(programs.expectProgramIn(.blaze, prelude, row[0], row[1]));
    try all.end();
}

test "rust.code what a walk owns ends where its loop is left" {
    const start = "fn f()->i32{let mut l=0; let p=&raw mut l; ";
    const rows = [_]struct { []const u8, i32 }{
        // To its end: `a` was given away between the last two yields.
        .{ start ++ "for x in loud(p) {log(p,x);} l}", 56172 },
        .{ start ++ "for x in loud(p) {if x==5 {break;} log(p,x);} l}", 1 },
        .{ start ++ "for x in loud(p) {if x==6 {break;} log(p,x);} l}", 521 },
        .{ start ++ "for x in loud(p) {if x==7 {break;} log(p,x);} l}", 5612 },
        // What the body owns ends before what the walk owns.
        .{ start ++ "for x in loud(p) {let c=Loud(p,3); log(p,x); if x==6 {break;}} l}", 536321 },
        .{
            "fn g(p:*mut i32)->i32{let d=Loud(p,4); for x in loud(p) {let c=Loud(p,3); if x==6 {return x;}} 0} " ++
                start ++
                "let r=g(p); l*10+r}",
            332146,
        },
        // From the outside in: the walk that is asked by another ends first, then what the other owns.
        .{ start ++ "for x in thru(loud(p),Loud(p,8)) {if x==6 {break;} log(p,x);} l}", 5218 },
        .{ start ++ "for x in thru(loud(p),Loud(p,8)) {} l}", 128 },
        .{ start ++ "'a: for y in up(3) {for x in loud(p) {if x==6 {continue 'a;} log(p,x+y-1);}} l}", 521621 },
        // The inner walks are made anew in each turn of the outer one, and it is left in the second.
        .{
            "fn rounds(p:*mut i32) yields i32 {for k in up(3) {for x in thru(loud(p),Loud(p,8)) {yield x+k}}} " ++
                start ++
                "for x in rounds(p) {if x==9 {break;}} l}",
            128128,
        },
        .{ start ++ "for k in up(3) {for x in thru(loud(p),Loud(p,8)) {if x+k==8 {break;}}} l}", 128218 },
        // A walk between two owned fields: they end in the order of declaration.
        .{
            "fn g(p:*mut i32){let mut h=Held(Loud(p,8),loud(p),Loud(p,9)); loop {match h.1.next() {Some(x)=>{if x==6 {break;} log(p,x);},None=>break}}} " ++ start ++ "g(p); l}",
            58219,
        },
        // A type with a destructor of its own is ended by it first, and is not taken apart.
        .{
            "struct Kept<I>(I,*mut i32); impl<I> Drop for Kept<I>{fn drop(&mut self){log(self.1,3)}} fn g(p:*mut i32){let mut h=Kept(loud(p),p); loop {match h.0.next() {Some(x)=>{if x==6 {break;} log(p,x);},None=>break}}} " ++ start ++ "g(p); l}",
            5321,
        },
        // One that no loop runs still has what it was given.
        .{ start ++ "end(thru(up(3),Loud(p,8))); l}", 8 },
        // An owned value in each turn is the body's.
        .{
            "fn give(p:*mut i32) yields Loud {yield Loud(p,1); yield Loud(p,2); yield Loud(p,3);} " ++
                start ++
                "for x in give(p) {if x.1==3 {break;} log(p,7);} l}",
            71723,
        },
        .{
            "fn give(p:*mut i32) yields Loud {yield Loud(p,1); yield Loud(p,2);} " ++
                start ++
                "for _ in give(p) {log(p,7);} l}",
            7172,
        },
    };
    var all: programs.Rows = .{};
    for (rows) |row| all.check(programs.expectProgramIn(.blaze, prelude, row[0], row[1]));
    try all.end();
}

test "rust.code nothing asks for the next value in a loop over a walk" {
    // The loop alone is in `sum`, which neither calls anything nor has a value in memory: no walk and no `Option`.
    const rows = [_][]const u8{
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in up(n) {s=s+x;} s} fn f()->i32{sum(4)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in odd(up(n)) {s=s+x;} s} fn f()->i32{sum(6)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in Plus(up(n),1) {s=s+x;} s} fn f()->i32{sum(4)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in Above(up(n),3) {s=s+x;} s} fn f()->i32{sum(6)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in Plus(Above(up(n),3),1) {s=s+x;} s} fn f()->i32{sum(6)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in Above(Plus(up(n),1),3) {s=s+x;} s} fn f()->i32{sum(6)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in three(n) {if x==9 {break;} s=s+x;} s} fn f()->i32{sum(6)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in three(n) {" ++
            comptime times(40, "s=s+x; if s>40 {s=s-3;} ") ++ "} s} fn f()->i32{sum(6)}",
    };
    for (rows) |src| {
        errdefer std.debug.print("{s}\n", .{src});
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        errdefer std.debug.print("fault {?s}\n", .{product.said.fault});
        try compile.singleEdition(
            a,
            try std.mem.concat(a, u8, &.{ prelude, src, "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{f()}" }),
            null,
            &product,
            .blaze,
        );
        var found: usize = 0;
        for (product.module.functions.items) |*f| {
            if (f.attrs.inlining != .never) continue;
            found += 1;
            // The front end leaves the empty hulls of the walks, which this takes away without looking at a call.
            _ = try @import("../../../ir/opt.zig").optimizeFunc(a, f);
            for (f.insts.items(.op), f.insts.items(.aux)) |op, target| switch (op) {
                .stack_alloc => return error.StillInMemory,
                // What reports an overflow never comes back.
                .call => if (std.mem.findScalar(
                    ssa.Op,
                    product.module.functions.items[target].insts.items(.op),
                    .ret,
                ) != null) {
                    std.debug.print("still calls function {d}\n", .{target});
                    return error.CallLeft;
                },
                else => {},
            };
        }
        try std.testing.expectEqual(1, found);
    }
}
