//! Loops over functions that yield, as whole programs: what they compute, in which order values end when a loop is
//! left, and that nothing asks for the next value any more.
const std = @import("std");
const mono = @import("../../mono/mod.zig");
const compile = @import("../../compile.zig");
const programs = @import("../programs.zig");
const ssa = @import("../../../ir/ssa/mod.zig");
const debug = std.debug;
const testing = std.testing;
const heap = std.heap;
const mem = std.mem;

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
    \\ fn same(a:impl Iterator<Item=i32>) yields i32 {for x in a {yield x}}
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
        // The next walk is made while this one is lent, and nothing names this one again.
        .{
            "fn f()->i32{let mut s=0; let mut n=0; let mut w=Plus(three(4),0); while n<4 {let r=&mut w; let v=Plus(three(n),0); match r.next() {Some(x)=>s=s*10+x,None=>{}} w=v; n=n+1;} s}",
            4012,
        },
        // The walk that took the first one from `x` is over, but it only ends when `x` has the second one.
        .{
            "fn f()->i32{let mut s=0; let mut x=same(up(3)); let mut n=0; while n<3 {{let mut c=same(x); loop {match c.next() {Some(v)=>s=s*10+v,None=>break}} x=same(up(4));} let z=up(6); n=n+1; if n!=7 {continue;} {let d=x;} x=same(z);} s}",
            12123123,
        },
        // What a walk yields can point to what it captured, and that is there until the walk is over.
        .{
            "fn own(k:i32)->impl Iterator<Item=*mut i32>{let mut k=k; gen move {yield &raw mut k; k=k+1; yield &raw mut k;}} " ++ pointed,
            105,
        },
        .{
            "fn addr(x:&mut i32)->*mut i32{x} fn own(k:i32)->impl Iterator<Item=*mut i32>{let mut k=k; gen move {yield addr(&mut k); k=k+1; yield addr(&mut k);}} " ++ pointed,
            105,
        },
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
        // One whose type needs no end is made anew in each turn of a loop, and is left before its last value.
        .{
            count ++ "fn f()->i32{let mut s=0; for i in up(3) {for x in Count(0,5) {if x==3 {break;} s=s*10+x+i;}} s}",
            2334,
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

/// Makes a second walk that takes the place of the first, and only then reads what the first one gave away.
const pointed =
    "fn f()->i32{let mut w=Plus(own(5),0); let p=match w.0.next() {Some(p)=>p,None=>return 0}; " ++
    "let v=Plus(own(9),100); let r=unsafe(ptr){*p}; w=v; r+w.1}";

/// A walk that owns four values, whose ends take room at each exit of its loop.
const own =
    "struct Mute(i32); impl Drop for Mute{fn drop(&mut self){}} fn own(a:impl Iterator<Item=i32>,k:Loud,x:Mute,y:Mute,z:Mute) yields i32 {for v in a {yield v}} ";

/// The rest of the calls of a chain, the innermost first: what each walk owns, and the end of its arguments. Each `Mute`
/// is one more end at each exit of the loop, so the chain uses up the room of its loop early.
fn owners(comptime n: usize) []const u8 {
    comptime {
        var out: []const u8 = "";
        for (1..n + 1) |i| out = out ++ std.fmt.comptimePrint(",Loud(p,{d}),Mute(1),Mute(2),Mute(3))", .{i});
        return out;
    }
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
        // A chain that is too long for one loop. The walks that are asked end in their turn too, from the inside out.
        .{
            own ++ start ++ "for x in " ++ comptime times(
                8,
                "own(",
            ) ++ "up(9)" ++ owners(8) ++ " {if x==2 {break;}} l}",
            12345678,
        },
        // The walk of a type can own more than a value of the type does, also inside of one that owns nothing. What is
        // open is counted, as `next` opens nothing.
        .{ keeps ++ start ++ "for x in Plus(Keeps(up(9),p),1) {if x==3 {break;}} l}", 0 },
        .{ keeps ++ start ++ "for x in thru(Keeps(up(9),p),Loud(p,8)) {if x==3 {break;}} l}", 8 },
        .{
            keeps ++
                start ++
                "for x in same(Keeps(up(9),p)) {if x==3 {break;}} l}",
            0,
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

/// An iterator that owns nothing by its type, and whose loop runs over a walk.
const count =
    "struct Count(i32,i32); impl Iterator for Count{type Item=i32; fn next(&mut self)->Option<i32>{self.0=self.0+1; if self.0<=self.1 {Some(self.0)} else {None}}} " ++
    "impl Walk for Count{fn run(self) yields i32 {for x in up(self.1-self.0+1) {yield x+self.0}}} fn upto(n:i32)->Count{Count(0,n)} ";

test "rust.code a walk is made in the place of one that was left early, also where its iterator has no end" {
    // A walk that is not in place needs a function that gives its next value.
    for ([_][]const u8{ "Count(0,n)", "upto(n)", "Plus(Count(0,n),0)" }) |over| {
        errdefer debug.print("{s}\n", .{over});
        const whole = try functionsOf(over, "");
        try testing.expectEqual(whole, try functionsOf(over, "if x==3 {break;}"));
        try testing.expectEqual(whole, try functionsOf(over, "if x==3 {continue 'a;}"));
    }
}

/// How many functions there are if a loop over `over` stands in another loop and starts with `first`.
fn functionsOf(over: []const u8, first: []const u8) !usize {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = try mem.concat(a, u8, &.{
        count,
        "fn sum(n:i32)->i32{let mut s=0; 'a: for i in up(3) {for x in ",
        over,
        " {",
        first,
        " s=s+x+i;}} s} fn f()->i32{sum(6)}",
    });
    return (try compiled(a, src)).module.functions.items.len;
}

test "rust.code a walk that two loops share stays whole where the first has no room for what holds it" {
    const start = "fn g(c:bool)->i32{let mut l=0; let p=&raw mut l; let w=up(5); let mut s=0; if c {for x in ";
    const other = " {if x==9 {break;} s=s*10+x;}} else {for x in w {if x==9 {break;} s=s*10+x;}} s} " ++
        "fn f()->i32{g(true)*10000+g(false)}";
    const big = "fn big(a:impl Iterator<Item=i32>) yields i32 {let mut n=0; for x in a {" ++
        comptime times(170, "if n>x {n=n-1;} ") ++ "yield x}} ";
    var all: programs.Rows = .{};
    for ([_][]const u8{
        big ++ start ++ "big(w)" ++ other,
        own ++ start ++ comptime times(4, "own(") ++ "w" ++ owners(4) ++ other,
    }) |src| all.check(programs.expectProgramIn(.blaze, prelude, src, 12341234));
    try all.end();
}

fn compiled(a: mem.Allocator, src: []const u8) !mono.Product {
    var product: mono.Product = .{};
    errdefer debug.print("fault {?s}\n", .{product.fault});
    try compile.singleEdition(
        a,
        try mem.concat(a, u8, &.{ prelude, src, "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{f()}" }),
        null,
        &product,
        .blaze,
    );
    return product;
}

/// The one function of a program that is never put into another.
fn apart(product: *const mono.Product) !*ssa.Function {
    var found: ?*ssa.Function = null;
    for (product.module.functions.items) |*f| {
        if (f.attrs.inlining == .never) {
            if (found != null) return error.SeveralApart;
            found = f;
        }
    }
    return found orelse error.NoneApart;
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
        // Walks that own nothing add nothing where the loop is left, however long the chain is.
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in " ++
            comptime times(12, "Plus(") ++
                "up(n)" ++
                times(12, ",1)") ++
                " {if x==20 {break;} s=s+x;} s} fn f()->i32{sum(4)}",
        // A loop in a loop that is left before its walk is at its end. In the next turn there is a new one.
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for i in up(3) {for x in Plus(up(n),1) {if x==3 {break;} s=s+x+i;}} s} fn f()->i32{sum(6)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; let mut i=0; while i<3 {i=i+1; for x in odd(up(n)) {if x==3 {break;} s=s+x;}} s} fn f()->i32{sum(6)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; 'a: for i in up(3) {for x in Plus(Plus(Plus(up(n),1),1),1) {if x==5 {continue 'a;} s=s+x+i;}} s} fn f()->i32{sum(6)}",
        // Many loops one after the other. None takes room from another, nor the locals that are followed.
        then ++
            "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; " ++
            comptime times(10, "for x in then(then(then(up(n),up(3)),up(3)),up(3)) {s=s+x;} ") ++
                "s} fn f()->i32{sum(4)}",
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in three(n) {" ++
            comptime times(40, "s=s+x; if s>40 {s=s-3;} ") ++ "} s} fn f()->i32{sum(6)}",
    };
    for (rows) |src| {
        errdefer debug.print("{s}\n", .{src});
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const product = try compiled(a, src);
        const f = try apart(&product);
        // The front end leaves the empty hulls of the walks, which this takes away without looking at a call.
        _ = try @import("../../../ir/opt.zig").optimizeFunc(a, f);
        for (f.insts.items(.op), f.insts.items(.aux)) |op, target| switch (op) {
            .stack_alloc => return error.StillInMemory,
            // What reports an overflow never comes back.
            .call => if (mem.findScalar(
                ssa.Op,
                product.module.functions.items[target].insts.items(.op),
                .ret,
            ) != null) {
                debug.print("still calls function {d}\n", .{target});
                return error.CallLeft;
            },
            else => {},
        };
    }
}

const then =
    "fn then(a:impl Iterator<Item=i32>,b:impl Iterator<Item=i32>) yields i32 {for x in a {yield x} for x in b {yield x}} ";

/// An iterator that owns nothing, though its walk makes a value that has to be ended.
const keeps =
    "struct Open(*mut i32); impl Drop for Open{fn drop(&mut self){unsafe(ptr){*self.0=*self.0-1;}}} " ++
    "fn open(p:*mut i32)->Open{unsafe(ptr){*p=*p+1;} Open(p)} struct Keeps<I>(I,*mut i32); " ++
    "impl<I:Iterator<Item=i32>> Iterator for Keeps<I>{type Item=i32; fn next(&mut self)->Option<i32>{self.0.next()}} " ++
    "impl<I:Iterator<Item=i32>> Walk for Keeps<I>{fn run(self) yields i32 {let k=open(self.1); for x in self.0 {yield x}}} ";

/// A loop over `depth` walks, each of which has two loops over what it is given, and an owned value.
fn chain(comptime depth: usize) []const u8 {
    return "fn both(a:impl Iterator<Item=i32>,b:impl Iterator<Item=i32>,k:Loud) yields i32 {for x in a {yield x} for x in b {yield x}} " ++
        "#[inline(never)] fn sum(n:i32,p:*mut i32)->i32{let mut s=0; for x in " ++
        comptime times(depth, "both(") ++
            "up(n)" ++
            times(depth, ",up(3),Loud(p,0))") ++
            " {if x==9 {break;} s=s+x;} s} fn f()->i32{let mut l=0; sum(4,&raw mut l)}";
}

test "rust.code a long chain of walks stops growing its loop" {
    try programs.expectProgramIn(.blaze, prelude, chain(12), 6 + 3 * 12);
    // Both are at the limit, so the fifth link adds next to nothing. Without the limit it doubles the loop.
    const four = try blocksOf(chain(4));
    const five = try blocksOf(chain(5));
    errdefer debug.print("{d} and {d} blocks\n", .{ four, five });
    try testing.expect(five < four + four / 4);
}

/// The blocks of `sum` in a program.
fn blocksOf(src: []const u8) !usize {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    return (try apart(&try compiled(arena.allocator(), src))).blocks.items.len;
}

/// `loops` loops one after the other, each over `links` adapters.
fn plain(comptime loops: usize, comptime links: usize) []const u8 {
    @setEvalBranchQuota(100_000);
    return "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; " ++
        comptime times(
            loops,
            "for x in " ++ times(links, "Plus(") ++ "up(n)" ++ times(links, ",1)") ++ " {if x==99 {break;} s=s+x;} ",
        ) ++ "s} fn f()->i32{sum(4)}";
}

test "rust.code loops over walks that own nothing grow by the same amount with each loop and each link" {
    const one = try blocksOf(plain(1, 3));
    const ten = try blocksOf(plain(10, 3));
    errdefer debug.print("{d} blocks for one loop, {d} for ten\n", .{ one, ten });
    try testing.expect(ten <= 10 * one);
    const short = try blocksOf(plain(1, 10));
    const long = try blocksOf(plain(1, 45));
    errdefer debug.print("{d} blocks for 10 links, {d} for 45\n", .{ short, long });
    // Four for each link that is called, as the loop has room for only some of them. In place a link adds two.
    try testing.expect(long <= short + 4 * 35);
}

test "rust.code a chain past the room of its loop is not copied on the stack by each link" {
    const some = try frameOf(comptime plain(1, 26));
    const more = try frameOf(comptime plain(1, 40));
    errdefer debug.print("{d} bytes for 26 links, {d} for 40\n", .{ some, more });
    // What holds each of the links that are called has all of those below it. That is a little more than twice as much.
    try testing.expect(more < 3 * some);
}

test "rust.code a loop over what comes back to itself does not take all the room of its loop" {
    const defs =
        "struct Nil(i32,i32); impl Iterator for Nil{type Item=i32; fn next(&mut self)->Option<i32>{if self.0<self.1 {self.0=self.0+1; Some(self.0)} else {None}}} " ++
        "impl Walk for Nil{fn run(self) yields i32 {let mut i=self.0; while i<self.1 {i=i+1; yield i}}} " ++
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in deep(START) {if x==99 {break;} s=s+x;} s} fn f()->i32{sum(5)} ";
    const fall =
        "struct Fall(i32); impl Iterator for Fall{type Item=i32; fn next(&mut self)->Option<i32>{if self.0>0 {self.0=self.0-1; Some(self.0)} else {None}}} " ++
        "impl Walk for Fall{fn run(self) yields i32 {let mut i=self.0; while i>0 {i=i-1; yield i}}} " ++
        "struct Own(i32); impl Iterator for Own{type Item=i32; fn next(&mut self)->Option<i32>{if self.0>0 {self.0=self.0-1; Some(self.0)} else {None}}} " ++
        "impl Walk for Own{fn run(self) yields i32 {if self.0>0 {yield self.0-1; for x in CALL {yield x}}}} ";
    // What a function makes that calls itself: an iterator, a walk, and an iterator that holds a walk. The next one
    // calls itself through another. In the last two a walk has a loop over its own type.
    inline for (.{
        .{ "n", "fn deep(n:i32)->Nil{if n>3 {CALL} else {Nil(0,n)}}", "Nil(1,n)", "deep(n-1)", 6 },
        .{ "up(n),n", "fn deep<W>(w:W,n:i32)->W{if n>3 {CALL} else {w}}", "w", "deep(w,n-1)", 10 },
        .{
            "up(n),n",
            "fn deep<W>(w:W,n:i32)->Plus<W>{if n>3 {CALL} else {Plus(w,0)}}",
            "Plus(w,1)",
            "deep(w,n-1)",
            10,
        },
        .{
            "up(n),n",
            "fn deep<W>(w:W,n:i32)->W{if n>3 {CALL} else {w}} fn other<W>(w:W,n:i32)->W{if n>4 {deep(w,n)} else {w}}",
            "w",
            "other(w,n-1)",
            10,
        },
        .{ "n", fall ++ "fn deep(n:i32)->Own{Own(n)}", "Fall(self.0-1)", "Own(self.0-1)", 10 },
        .{ "n", fall ++ "fn deep(n:i32)->Own{Own(n)}", "Fall(self.0-1)", "deep(self.0-1)", 10 },
    }) |case| {
        const start, const maker, const once, const again, const answer = case;
        const source = comptime swap(defs, "START", start) ++ maker;
        try programs.expectProgramIn(.blaze, prelude, comptime swap(source, "CALL", again), answer);
        const some = try blocksOf(comptime swap(source, "CALL", once));
        const more = try blocksOf(comptime swap(source, "CALL", again));
        errdefer debug.print("{s}\n{d} blocks, and {d} with a call of itself\n", .{ maker, some, more });
        try testing.expect(more < 2 * some);
    }
}

fn swap(comptime text: []const u8, comptime word: []const u8, comptime by: []const u8) []const u8 {
    @setEvalBranchQuota(100_000);
    const at = mem.indexOf(u8, text, word).?;
    return text[0..at] ++ by ++ text[at + word.len ..];
}

/// How many bytes the locals take that the front end puts on the stack.
fn frameOf(src: []const u8) !usize {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const f = try apart(&try compiled(arena.allocator(), src));
    var bytes: usize = 0;
    for (f.insts.items(.op), f.insts.items(.lhs)) |op, size| {
        if (op == .stack_alloc) bytes += size;
    }
    return bytes;
}

test "rust.code a function with many loops grows by the same amount with each" {
    // Beyond `limits.walks` in thread.zig a loop calls `next`, and what it tests is in no copy of another block.
    const some = try blocksOf(comptime gens(60));
    const more = try blocksOf(comptime gens(80));
    const many = try blocksOf(comptime gens(120));
    errdefer debug.print("{d}, {d} and {d} blocks for 60, 80 and 120 loops\n", .{ some, more, many });
    try testing.expect(many - more <= 2 * (more - some));
}

/// `loops` loops, each over a walk that is made where the loop stands.
fn gens(comptime loops: usize) []const u8 {
    @setEvalBranchQuota(100_000);
    return "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; " ++
        times(loops, "for x in gen move {yield n; yield 2;} {s=s+x;} ") ++ "s} fn f()->i32{sum(4)}";
}

test "rust.code an array of walks that own nothing is not ended where its loop is left" {
    const start = "fn hold<T>(a:impl Iterator<Item=i32>,w:[T;2]) yields i32 {for x in a {yield x}} " ++
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in ";
    const left = " {if x==9 {break;} s=s+x;} s} fn f()->i32{sum(4)}";
    const whole = " {if x==9 {s=s+1;} s=s+x;} s} fn f()->i32{sum(4)}";
    const numbers = start ++ "hold(hold(up(n),[1,2]),[1,2])";
    const walks = start ++ "hold(hold(up(n),[up(3),up(4)]),[up(3),up(4)])";
    // Where a function that yields is done it ends what it still holds. That is there once and no matter here.
    const ended = try blocksOf(walks ++ whole) - try blocksOf(numbers ++ whole);
    try testing.expectEqual(ended, try blocksOf(walks ++ left) - try blocksOf(numbers ++ left));
}

/// A loop over `links` pairs of walks, one after the other, as the library's `Chain` holds them.
fn linked(comptime links: usize) []const u8 {
    @setEvalBranchQuota(100_000);
    return "struct Link<A,B>(Option<A>,Option<B>); impl<A:Iterator<Item=i32>,B:Iterator<Item=i32>> Iterator for Link<A,B>{type Item=i32; fn next(&mut self)->Option<i32>{" ++
        "match &mut self.0 {Some(a)=>match a.next() {Some(x)=>return Some(x),None=>{}},None=>{}} self.0=None; " ++
        "match &mut self.1 {Some(b)=>match b.next() {Some(x)=>return Some(x),None=>{}},None=>{}} self.1=None; None}} " ++
        "impl<A:Iterator<Item=i32>,B:Iterator<Item=i32>> Walk for Link<A,B>{fn run(self) yields i32 {match self.0 {Some(a)=>for x in a {yield x},None=>{}} match self.1 {Some(b)=>for x in b {yield x},None=>{}}}} " ++
        "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in " ++
        comptime times(links, "Link(Some(") ++
            "up(n)" ++
            times(links, "),Some(up(3)))") ++
            " {if x==9 {break;} s=s+x;} s} fn f()->i32{sum(4)}";
}

test "rust.code a walk in an enum that owns nothing is not ended at the exits of its loop" {
    try programs.expectProgramIn(.blaze, prelude, linked(3), 6 + 3 * 3);
    // Twice as many if each `Option` is ended at each exit.
    const n = try blocksOf(linked(3));
    errdefer debug.print("{d} blocks\n", .{n});
    try testing.expect(n < 240);
    // Past the limit the loop asks the inner links for their values.
    try programs.expectProgramIn(.blaze, prelude, linked(20), 6 + 20 * 3);
    // A longer chain only adds calls, however deep its type is.
    const twenty = try blocksOf(linked(20));
    const thirty = try blocksOf(linked(30));
    const forty = try blocksOf(linked(40));
    errdefer debug.print("{d}, {d} and {d} blocks for 20, 30 and 40 links\n", .{ twenty, thirty, forty });
    try testing.expectEqual(thirty - twenty, forty - thirty);
}

test "rust.code a chain of walks that is too large is refused by name" {
    @setEvalBranchQuota(100_000);
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    try testing.expectError(
        error.FrameTooLarge,
        compiled(
            arena.allocator(),
            "#[inline(never)] fn sum(n:i32)->i32{let mut s=0; for x in " ++ comptime times(
                30,
                "same(",
            ) ++ "up(n)" ++ times(30, ")") ++ " {if x==9 {break;} s=s+x;} s} fn f()->i32{sum(4)}",
        ),
    );
}
