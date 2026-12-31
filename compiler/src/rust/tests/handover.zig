//! What a call passes in memory without a copy, and the programs that need one. Each callee here writes to the place
//! that it was given before it is done, so a place that is still needed or can be reached another way shows.
const std = @import("std");
const t = std.testing;
const run = @import("unwinding.zig").run;
const heap = std.heap;

/// A value in memory that logs its number when it ends, and one that does not.
const items =
    \\struct Big([i64;9],*mut i32,i32); impl Dispose for Big{fn drop(&mut self){log(self.1,self.2)}}
    \\struct Flat([i64;9],i32);
    \\fn big(p:*mut i32,n:i32)->Big{Big([0,1,2,3,4,5,6,7,8],p,n)}
    \\fn flat(n:i32)->Flat{Flat([0,1,2,3,4,5,6,7,8],n)}
    \\struct Look(*mut Flat,*mut i32); impl Dispose for Look{fn drop(&mut self){unsafe{log(self.1,(*self.0).1)}}}
    \\
;

test "rust.code a result is made in the caller's place only where nobody else needs it" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try all(a, &.{
        // Through a call, a binding, both arms of an `if` and a loop.
        .{
            "fn thru(n:i32)->Flat{flat(n)} fn run(p:*mut i32){let a=thru(3); log(p,a.1); let b={let c=thru(4); c}; log(p,b.1); let d=if b.1==4 {thru(5)} else {flat(6)}; log(p,d.1); let mut i=0; while i<3 {i=i+1; let e=thru(i); log(p,e.1);}}",
            345123,
        },
        // `x = f(&x)`, where `f` reads its argument after its result is there.
        .{
            "fn next(o:*mut Flat,p:*mut i32)->Flat{let l=Look(o,p); flat(7)} fn run(p:*mut i32){let mut x=flat(1); x=next(&raw mut x,p); log(p,x.1);}",
            17,
        },
        .{
            "fn next(o:&Flat,p:*mut i32)->Flat{let l=Look(o as *const Flat as *mut Flat,p); flat(7)} fn run(p:*mut i32){let mut x=flat(1); let mut i=0; while i<2 {i=i+1; x=next(&x,p);} log(p,x.1);}",
            177,
        },
        // The callee panics after its result is there. The caller still has the old value, and ends it. Nobody ends the
        // result of a function whose own local panics at its end: rustc does not either.
        .{
            "fn next(p:*mut i32)->Flat{let b=Bomb(p); flat(7)} fn run(p:*mut i32){let mut x=flat(1); let l=Look(&raw mut x,p); x=next(p);}",
            1000091,
        },
        .{
            "fn next(p:*mut i32)->Big{let b=Bomb(p); big(p,7)} fn run(p:*mut i32){let mut x=big(p,1); x=next(p);}",
            1000091,
        },
        // `x = f(x)` with and without a panic.
        .{
            "fn next(b:Big,p:*mut i32)->Big{let c=D(p,3); big(p,b.2+1)} fn run(p:*mut i32){let mut x=big(p,1); x=next(x,p); log(p,x.2);}",
            3122,
        },
        .{
            "fn next(b:Big,p:*mut i32)->Big{let c=Bomb(p); big(p,b.2+1)} fn run(p:*mut i32){let mut x=big(p,1); x=next(x,p); log(p,x.2);}",
            1000091,
        },
        // Behind a pointer, where the pointer itself changes during the call.
        .{
            "fn next(q:*mut *mut Flat,o:*mut Flat)->Flat{unsafe{*q=o} flat(7)} fn run(p:*mut i32){let mut x=flat(1); let mut y=flat(2); let mut q=&raw mut x; let o=&raw mut y; unsafe{*q=next(&raw mut q,o);} log(p,x.1); log(p,y.1);}",
            17,
        },
        // A result inside a larger one, and one that is thrown away.
        .{
            "struct Two(Flat,Flat); fn two(n:i32)->Two{Two(flat(n),flat(n+1))} fn run(p:*mut i32){let t=two(3); log(p,t.0.1); log(p,t.1.1); let _=big(p,6); big(p,7); log(p,8);}",
            34678,
        },
    });
}

test "rust.code a small result comes back in registers with all its bytes" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const small =
        \\enum Res{Ok(()),Err(())} enum Pick{A,B(u8,u32),C([u8;5])} struct Odd(u8,u8,u8); struct Wide(u32,u64); struct Six(u16,u16,u16);
        \\fn res(b:bool)->Res{if b {Res::Ok(())} else {Res::Err(())}}
        \\fn is(r:Res)->i32{match r {Res::Ok(_)=>1,Res::Err(_)=>2}}
        \\fn pick(n:i32)->Pick{if n==0 {Pick::A} else if n==1 {Pick::B(3,4)} else {Pick::C([5,6,7,8,9])}}
        \\fn see(p:*mut i32,x:Pick){match x {Pick::A=>log(p,1),Pick::B(a,b)=>{log(p,a as i32); log(p,b as i32)},Pick::C(c)=>{log(p,c[0] as i32); log(p,c[4] as i32)}}}
        \\
    ;
    try all(arena.allocator(), &.{
        .{
            small ++
                "fn run(p:*mut i32){log(p,is(res(true))); log(p,is(res(false))); let f:fn(bool)->Res=res; log(p,is(f(true)));}",
            121,
        },
        .{ small ++ "fn run(p:*mut i32){see(p,pick(0)); see(p,pick(1)); see(p,pick(2));}", 13459 },
        // One to sixteen bytes, some with no whole word at their end.
        .{
            small ++
                "fn odd(n:u8)->Odd{Odd(n,n+1,n+2)} fn run(p:*mut i32){let mut all=[odd(0),odd(1),odd(2)]; all[1]=odd(4); log(p,all[0].2 as i32); log(p,all[1].0 as i32); log(p,all[1].2 as i32); log(p,all[2].0 as i32);}",
            2462,
        },
        .{
            small ++
                "fn wide(n:u32)->Wide{Wide(n,(n as u64)+1)} fn six(n:u16)->Six{Six(n,n+1,n+2)} fn run(p:*mut i32){let w=wide(3); log(p,w.0 as i32); log(p,w.1 as i32); let s=six(5); log(p,s.0 as i32); log(p,s.2 as i32);}",
            3457,
        },
        .{
            "fn row(n:u8)->[u8;11]{let mut r=[n;11]; r[10]=n+1; r} fn run(p:*mut i32){let r=row(3); log(p,r[0] as i32); log(p,r[8] as i32); log(p,r[10] as i32);}",
            334,
        },
        // The right side runs first, then the place is found.
        .{
            small ++
                "fn next(q:*mut *mut Odd,o:*mut Odd)->Odd{unsafe{*q=o} Odd(7,7,7)} fn run(p:*mut i32){let mut x=Odd(1,1,1); let mut y=Odd(2,2,2); let mut q=&raw mut x; let o=&raw mut y; unsafe{*q=next(&raw mut q,o);} log(p,x.1 as i32); log(p,y.1 as i32);}",
            17,
        },
        // A panic after the result is there leaves the old value.
        .{
            small ++
                "fn next(p:*mut i32)->Odd{let b=Bomb(p); Odd(7,7,7)} struct See(*mut Odd,*mut i32); impl Dispose for See{fn drop(&mut self){unsafe{log(self.1,(*self.0).1 as i32)}}} fn run(p:*mut i32){let mut x=Odd(1,1,1); let l=See(&raw mut x,p); x=next(p);}",
            1000091,
        },
    });
}

const Case = struct { []const u8, i32 };

/// Runs each program as it is and optimized. What it logs, digit by digit, and 1000000 more if a panic was caught.
fn all(a: std.mem.Allocator, cases: []const Case) !void {
    var failed: usize = 0;
    for (cases) |case| {
        for ([_]bool{ false, true }) |optimized| {
            run(a, try std.mem.concat(a, u8, &.{ items, case[0] }), case[1], optimized) catch |err| {
                std.debug.print("{t}, optimized {}: {s}\n", .{ err, optimized, case[0] });
                failed += 1;
            };
        }
    }
    try t.expectEqual(0, failed);
}

test "rust.code a callee owns its argument in the caller's place only if the value moved there for good" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const eat = "fn eat(mut a:[i32;20])->i32{let n=a[0]; a[0]=n+1; a[0]} ";
    const num = "fn num(b:Big)->i32{b.2} fn look(b:&Big)->i32{b.2} ";
    try all(arena.allocator(), &.{
        // The source is read after the call, or passed twice.
        .{ eat ++ "fn run(p:*mut i32){let x=[1;20]; log(p,eat(x)); log(p,eat(x)); log(p,x[0]);}", 221 },
        .{
            "fn both(mut a:[i32;20],mut b:[i32;20])->i32{a[0]=a[0]+1; b[0]=b[0]+2; a[0]*10+b[0]} fn run(p:*mut i32){let x=[1;20]; log(p,both(x,x)); log(p,x[0]);}",
            231,
        },
        // Another argument reaches the source.
        .{
            "fn see(o:*mut Flat,f:Flat,p:*mut i32){let mut f=f; f.1=f.1+1; log(p,unsafe{(*o).1}); log(p,f.1);} fn run(p:*mut i32){let mut x=flat(1); let o=&raw mut x; see(o,x,p);}",
            12,
        },
        // A part of a value, whose other part the caller still ends, and a value behind a pointer.
        .{ num ++ "struct Two(Big,Big); fn run(p:*mut i32){let t=Two(big(p,1),big(p,2)); num(t.0); log(p,3);}", 132 },
        .{
            eat ++ "fn run(p:*mut i32){let mut x=[1;20]; let q=&mut x; log(p,eat(*q)); log(p,eat(*q)); log(p,q[0]);}",
            221,
        },
        // The callee panics before and after it ended its argument, and the caller before the call.
        .{ "fn take(b:Big){raise()} fn run(p:*mut i32){let y=big(p,2); let x=big(p,1); take(x);}", 1000012 },
        .{ "fn take(b:Big){{let c=b;} raise()} fn run(p:*mut i32){let y=big(p,2); let x=big(p,1); take(x);}", 1000012 },
        .{
            "fn take(b:Big,n:i32){} fn boom()->i32{raise()} fn run(p:*mut i32){let y=big(p,2); let x=big(p,1); take(x,boom());}",
            1000012,
        },
        // Moved on one way only.
        .{
            num ++
                "fn may(p:*mut i32,c:bool){let x=big(p,1); if c {num(x);} log(p,3);} fn run(p:*mut i32){may(p,true); may(p,false);}",
            1331,
        },
        // The place gets a new value afterwards.
        .{ num ++ "fn run(p:*mut i32){let mut x=big(p,1); num(x); x=big(p,2); log(p,3);}", 132 },
        .{ num ++ "fn run(p:*mut i32){let mut i=0; while i<3 {i=i+1; let b=big(p,i); let n=look(&b); num(b);}}", 123 },
        // Through functions that give back what they get, changed or not.
        .{ "fn pass(b:Big)->Big{b} fn run(p:*mut i32){let x=pass(pass(big(p,1))); log(p,3);}", 31 },
        .{
            "fn change(mut b:Big)->Big{b.2=b.2+1; b} fn run(p:*mut i32){let mut x=big(p,1); x=change(x); x=change(x); log(p,x.2);}",
            33,
        },
        .{
            "fn down(mut f:Flat,n:i32)->Flat{if n==0 {return f;} f.1=f.1+1; let g=down(f,n-1); g} fn run(p:*mut i32){log(p,down(flat(1),5).1);}",
            6,
        },
        .{
            "fn sum(a:[i32;20],n:i32)->i32{if n==0 {return a[0];} let mut b=a; b[0]=b[0]+1; sum(b,n-1)+a[0]} fn run(p:*mut i32){log(p,sum([1;20],3));}",
            10,
        },
        // A function pointer and a closure.
        .{ num ++ "fn run(p:*mut i32){let f:fn(Big)->i32=num; log(p,f(big(p,2)));}", 22 },
        .{
            "fn once<F:FnOnce()->i32>(f:F)->i32{f()} fn run(p:*mut i32){let b=big(p,6); log(p,once(move||{let c=b; c.2})); log(p,1);}",
            661,
        },
    });
}

test "rust.code locals share a place only while one of them matters" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    try all(arena.allocator(), &.{
        .{
            "fn run(p:*mut i32){let mut a=flat(1); let mut b=flat(2); let mut i=0; while i<3 {i=i+1; let t=a; a=b; b=t;} log(p,a.1); log(p,b.1);}",
            21,
        },
        .{
            "fn pick(c:bool)->Flat{let x=flat(1); let y; if c {y=x} else {y=flat(5)} y} fn run(p:*mut i32){log(p,pick(true).1); log(p,pick(false).1);}",
            15,
        },
        .{
            "struct Two(Flat,Flat); fn run(p:*mut i32){let a=flat(1); let b=flat(2); let t=Two(b,a); log(p,t.0.1); log(p,t.1.1);}",
            21,
        },
        .{
            "fn run(p:*mut i32){let x=[1;20]; let mut y=x; y[0]=2; log(p,x[0]); log(p,y[0]); let z=y; y[0]=3; log(p,z[0]); log(p,y[0]);}",
            1223,
        },
        // Arguments and the result come with a place each, and an argument is there before the first statement.
        .{
            "fn over(a:Flat,mut b:Flat,p:*mut i32)->Flat{log(p,b.1); b=a; log(p,b.1); b} fn run(p:*mut i32){log(p,over(flat(1),flat(2),p).1);}",
            211,
        },
        // The old value is needed on the way of a panic.
        .{
            "fn next(p:*mut i32)->Big{let r=big(p,7); if r.2==7 {let c=r; raise()} r} fn run(p:*mut i32){let mut x=big(p,1); let y=x; x=next(p);}",
            1000071,
        },
        .{
            "fn both(a:Flat,b:Flat)->Flat{let mut a=a; let mut b=b; a.1=a.1+b.1; b.1=0; a} fn run(p:*mut i32){let a=flat(1); let b=flat(2); let c=both(a,b); let d=both(c,flat(4)); log(p,d.1);}",
            7,
        },
    });
}

/// Runs a whole program on the processor. What its `main` returns is 0 if all is right.
fn native(
    a: std.mem.Allocator,
    comptime source: []const u8,
    product: *@import("../mono/mod.zig").Product,
    optimized: bool,
) !void {
    const mono = @import("../mono/mod.zig");
    const prelude = comptime mono.closure_fixture[0..std.mem.indexOf(
        u8,
        mono.closure_fixture,
        "#[unsafe(no_mangle)]",
    ).?];
    errdefer std.debug.print("fault {?s}\n", .{product.said.fault});
    try @import("../compile.zig").single(
        a,
        prelude ++ "#[lang=\"panic_bounds_check\"] fn bounds(i:usize,n:usize)->!{loop {}}" ++ source,
        null,
        product,
    );
    if (optimized) try @import("../../codegen/tests/calling.zig").optimize(a, &product.module);
    var code = try @import("../../codegen/tests/calling.zig").publish(a, &product.module);
    defer code.deinit();
    try t.expectEqual(0, (try code.getFn(*const fn () callconv(.c) i32, product.entry))());
}

test "rust.code a table's method and the C convention leave the caller's value as it was" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    for ([_]bool{ false, true }) |optimized| {
        var product: @import("../mono/mod.zig").Product = .{};
        try native(arena.allocator(),
            \\#[lang="drop"] trait Dispose{fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T:PointeeSized>(_:&mut T){}
            \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized{} #[lang="coerce_unsized"] trait CoerceUnsized<T>{}
            \\impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a U> for &'a T{}
            \\trait Eats{fn all(&self,a:[i32;20],b:[i32;20])->i32;} struct Me(i32); struct Other(i32);
            \\impl Eats for Me{fn all(&self,mut a:[i32;20],mut b:[i32;20])->i32{a[0]=a[0]+1; b[0]=b[0]+2; a[0]*10+b[0]+self.0}}
            \\impl Eats for Other{fn all(&self,mut a:[i32;20],b:[i32;20])->i32{a[0]=0; b[0]}}
            \\#[inline(never)] fn ask(d:&dyn Eats,x:[i32;20])->i32{let n=d.all(x,x); n*10+x[0]}
            \\#[repr(C)] struct C([i64;9],i32); impl Duplicable for C{} #[inline(never)] extern "C" fn put(mut c:C)->i32{c.1=c.1+1; c.1}
            \\#[inline(never)] extern "C" fn over(a:C,mut b:C)->i32{let n=b.1; b=a; n*10+b.1}
            \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{
            \\    let x=[1;20]; if ask(&Me(0),x)!=231 {return 1;} if ask(&Other(0),x)!=11 {return 2;} if x[0]!=1 {return 3;}
            \\    let c=C([0,1,2,3,4,5,6,7,8],1); if put(c)!=2 {return 4;} if put(c)!=2 {return 5;} if c.1!=1 {return 6;}
            \\    if over(c,C([0,1,2,3,4,5,6,7,8],2))!=21 {return 7;} 0
            \\}
        , &product, optimized);
    }
}

// A copy past the end of a row changes what lies behind it in the frame, so the numbers are wrong or the program
// crashes.
test "rust.code a table of one long row ends where that row does" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    for ([_]bool{ false, true }) |optimized| {
        var product: @import("../mono/mod.zig").Product = .{};
        try native(arena.allocator(),
            \\#[inline(never)] fn see(t:&mut [[i64;40];1])->i64{t[0][0]+t[0][39]}
            \\#[inline(never)] fn all(n:i64)->i64{let mut c=[[n+2;40];1]; let mut b=[[n+1;40];1]; let mut a=[[n;40];1]; c=[[n+5;40];1]; see(&mut a)*10000+see(&mut b)*100+see(&mut c)}
            \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{if all(1)==20412 {0} else {1}}
        , &product, optimized);
    }
}

test "rust.code a constant argument is a copy, and passing on a large value takes no frame" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var product: @import("../mono/mod.zig").Product = .{};
    try native(arena.allocator(),
        \\const C:[i32;20]=[3;20]; fn eat(mut a:[i32;20])->i32{let n=a[0]; a[0]=9; n}
        \\fn give(a:[u8;729000])->[u8;729000]{pass(a)} fn pass(a:[u8;729000])->[u8;729000]{a}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{if eat(C)!=3 {return 1;} if eat(C)!=3 {return 2;} if eat([5;20])!=5 {return 3;} let x=give([7;729000]); if x[728999]!=7u8 {return 4;} 0}
    , &product, false);
    var large: usize = 0;
    for (product.module.functions.items) |*f| {
        var bytes: u64 = 0;
        for (f.insts.items(.op), f.insts.items(.lhs)) |op, size| bytes += if (op == .stack_alloc) size else 0;
        if (bytes >= 729000) large += 1;
        // `main` has the argument and the result.
        try t.expect(bytes < 3 * 729000);
    }
    try t.expectEqual(1, large);
}
