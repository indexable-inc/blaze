//! What a call passes in memory without a copy, and the programs that need one. Each callee here writes to the place
//! that it was given before it is done, so a place that is still needed or can be reached another way shows.
const std = @import("std");
const t = std.testing;
const run = @import("unwinding.zig").run;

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
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    for ([_]struct { []const u8, i32 }{
        // Through a call, a binding, both arms of an `if` and a loop.
        .{ "fn thru(n:i32)->Flat{flat(n)} fn run(p:*mut i32){let a=thru(3); log(p,a.1); let b={let c=thru(4); c}; log(p,b.1); let d=if b.1==4 {thru(5)} else {flat(6)}; log(p,d.1); let mut i=0; while i<3 {i=i+1; let e=thru(i); log(p,e.1);}}", 345123 },
        // `x = f(&x)`, where `f` reads its argument after its result is there.
        .{ "fn next(o:*mut Flat,p:*mut i32)->Flat{let l=Look(o,p); flat(7)} fn run(p:*mut i32){let mut x=flat(1); x=next(&raw mut x,p); log(p,x.1);}", 17 },
        .{ "fn next(o:&Flat,p:*mut i32)->Flat{let l=Look(o as *const Flat as *mut Flat,p); flat(7)} fn run(p:*mut i32){let mut x=flat(1); let mut i=0; while i<2 {i=i+1; x=next(&x,p);} log(p,x.1);}", 177 },
        // The callee panics after its result is there. The caller still has the old value, and ends it. Nobody ends the
        // result of a function whose own local panics at its end: rustc does not either.
        .{ "fn next(p:*mut i32)->Flat{let b=Bomb(p); flat(7)} fn run(p:*mut i32){let mut x=flat(1); let l=Look(&raw mut x,p); x=next(p);}", 1000091 },
        .{ "fn next(p:*mut i32)->Big{let b=Bomb(p); big(p,7)} fn run(p:*mut i32){let mut x=big(p,1); x=next(p);}", 1000091 },
        // `x = f(x)` with and without a panic.
        .{ "fn next(b:Big,p:*mut i32)->Big{let c=D(p,3); big(p,b.2+1)} fn run(p:*mut i32){let mut x=big(p,1); x=next(x,p); log(p,x.2);}", 3122 },
        .{ "fn next(b:Big,p:*mut i32)->Big{let c=Bomb(p); big(p,b.2+1)} fn run(p:*mut i32){let mut x=big(p,1); x=next(x,p); log(p,x.2);}", 1000091 },
        // Behind a pointer, where the pointer itself changes during the call.
        .{ "fn next(q:*mut *mut Flat,o:*mut Flat)->Flat{unsafe{*q=o} flat(7)} fn run(p:*mut i32){let mut x=flat(1); let mut y=flat(2); let mut q=&raw mut x; let o=&raw mut y; unsafe{*q=next(&raw mut q,o);} log(p,x.1); log(p,y.1);}", 17 },
        // A result inside a larger one, and one that is thrown away.
        .{ "struct Two(Flat,Flat); fn two(n:i32)->Two{Two(flat(n),flat(n+1))} fn run(p:*mut i32){let t=two(3); log(p,t.0.1); log(p,t.1.1); let _=big(p,6); big(p,7); log(p,8);}", 34678 },
    }) |case| for ([_]bool{ false, true }) |optimized| {
        run(a, try std.mem.concat(a, u8, &.{ items, case[0] }), case[1], optimized) catch |err| {
            std.debug.print("{t}, optimized {}: {s}\n", .{ err, optimized, case[0] });
            failed += 1;
        };
    };
    try t.expectEqual(0, failed);
}
