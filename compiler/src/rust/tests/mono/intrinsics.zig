const std = @import("std");
const debug = std.debug;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
/// The language items, without the program that follows them.
const core = blk: {
    @setEvalBranchQuota(100_000);
    const all = @import("../../mono/mod.zig").fixture;
    break :blk all[0..mem.find(u8, all, "fn leaf").?];
};

test "rust.code atomics of every width and pointers, and addresses as numbers" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
        \\enum O{Relaxed,Release,Acquire,AcqRel,SeqCst}
        \\#[rustc_intrinsic] unsafe fn atomic_load<T,const R:O,const V:bool>(p:*const T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_store<T,const R:O,const V:bool>(p:*mut T,v:T);
        \\#[rustc_intrinsic] unsafe fn atomic_xchg<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_cxchg<T,const R:O,const F:O>(p:*mut T,o:T,v:T)->(T,bool);
        \\#[rustc_intrinsic] unsafe fn atomic_cxchgweak<T,const R:O,const F:O>(p:*mut T,o:T,v:T)->(T,bool);
        \\#[rustc_intrinsic] unsafe fn atomic_xadd<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_xsub<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_and<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_nand<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_or<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_xor<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_max<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_min<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_umax<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_umin<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_fence<const R:O>();
        \\#[rustc_intrinsic] unsafe fn atomic_singlethreadfence<const R:O>();
        \\#[rustc_intrinsic] const unsafe fn arith_offset<T>(p:*const T,n:isize)->*const T;
        \\
    ;
    var failed: usize = 0;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{
        "let mut x=5u8; let p=&raw mut x; atomic_store::<_,{O::Release},false>(p,250u8); let o=atomic_xadd::<_,u8,{O::AcqRel}>(p,9u8); if o==250 {atomic_load::<_,{O::Acquire},false>(p) as i32+34} else {0}",
        "let mut x=-7i64; let p=&raw mut x; atomic_max::<_,{O::SeqCst}>(p,3i64); atomic_min::<_,{O::Relaxed}>(p,-40i64); atomic_xsub::<_,i64,{O::Release}>(p,-77i64); atomic_load::<_,{O::SeqCst},true>(p) as i32",
        "let mut x=0xffffu16; let p=&raw mut x; let a=atomic_umin::<_,{O::Acquire}>(p,40u16); let b=atomic_umax::<_,{O::Acquire}>(p,33u16); if a==0xffff && b==40 {x as i32-3} else {0}",
        "let mut x=0b1100u32; let p=&raw mut x; atomic_and::<_,u32,{O::AcqRel}>(p,0b0110u32); atomic_or::<_,u32,{O::AcqRel}>(p,0b1u32); atomic_xor::<_,u32,{O::AcqRel}>(p,0b100000u32); let o=atomic_nand::<_,u32,{O::AcqRel}>(p,0u32); if x== !0 {o as i32} else {0}",
        "let mut x=30usize; let p=&raw mut x; let (o,y)=atomic_cxchg::<_,{O::AcqRel},{O::Acquire}>(p,30usize,36usize); let (n,z)=atomic_cxchg::<_,{O::SeqCst},{O::Relaxed}>(p,30usize,99usize); atomic_fence::<{O::SeqCst}>(); atomic_singlethreadfence::<{O::Release}>(); if y && !z && o==30 {n as i32+1} else {0}",
        // A pointer is exchanged as one, and counted in bytes.
        "let mut a=[36i32,37]; let mut p=&raw mut a[0]; let q=&raw mut p; let mut d=0i32; let old=atomic_xadd::<*mut i32,usize,{O::AcqRel}>(q,4usize); let r=atomic_load::<*mut i32,{O::Acquire},false>(q); let v=*old+*r; atomic_store::<*mut i32,{O::Release},false>(q,&raw mut d); atomic_xchg::<*mut i32,{O::AcqRel}>(q,r); loop{ let (_,y)=atomic_cxchgweak::<*mut i32,{O::AcqRel},{O::Relaxed}>(q,r,old); if y {break} } v-*p",
        // Sixteen bytes: a carry, both signs, and a pair that differs in one half.
        "let mut x=(1u128<<64)-1; let p=&raw mut x; let o=atomic_xadd::<_,u128,{O::AcqRel}>(p,5u128); atomic_xsub::<_,u128,{O::AcqRel}>(p,1u128<<64); atomic_or::<_,u128,{O::Relaxed}>(p,1u128<<100); let v=atomic_load::<_,{O::Acquire},false>(p); if o==(1u128<<64)-1 && v==(1u128<<100|4) {v as i32+33} else {0}",
        "let mut x=-1i128; let p=&raw mut x; let a=atomic_max::<_,{O::SeqCst}>(p,3i128<<70); let b=atomic_min::<_,{O::SeqCst}>(p,-5i128); let c=atomic_xchg::<_,{O::SeqCst}>(p,40i128); let d=atomic_nand::<_,i128,{O::SeqCst}>(p,0i128); if a== -1 && b==3i128<<70 && x== -1 {(c+d) as i32+2} else {0}",
        "let mut x=5u128; let p=&raw mut x; atomic_store::<_,{O::SeqCst},false>(p,7u128<<64|5); let (o,y)=atomic_cxchg::<_,{O::AcqRel},{O::Acquire}>(p,5u128,1u128); let (n,z)=atomic_cxchgweak::<_,{O::AcqRel},{O::Acquire}>(p,7u128<<64|5,30u128); let m=atomic_umax::<_,{O::Relaxed}>(p,9u128); atomic_umin::<_,{O::Relaxed}>(p,1u128<<90); atomic_xor::<_,u128,{O::Relaxed}>(p,1u128<<64|1); atomic_and::<_,u128,{O::Relaxed}>(p,!(1u128<<64)); if y || !z || o!=n || o!=(7u128<<64|5) || m!=30 {0} else {x as i32+6}",
        "let a=[1u32,2,3,37]; let p=arith_offset(&raw const a[0],100); *arith_offset(p,-97) as i32",
        // The address of a constant may leave its allocation and come back, and may have none.
        "const S:*const u8=unsafe{arith_offset(1usize as *const u8,-2)}; const A:[i32;2]=[1,37]; const P:*const i32=unsafe{arith_offset(arith_offset(&A[0] as *const i32,-9),10)}; if S as usize==!0 {*P} else {0}",
        "let a=[1u16,37]; let n=&raw const a[0] as usize; let p=(n+2) as *const u16; let w=n as u128+2; let q=(&raw const a[0] as u128+2==w) as i32; *p as i32+q-1",
        "fn g()->i32{37} let f:fn()->i32=g; let n=f as usize; if n!=0 && n as u8==f as u8 {f()} else {0}",
        "let p=37usize as *const u8; let q=-1i8 as *const u8; let w=(1u128<<64|5) as *const u8; if q as usize==!0 && w as usize==5 {arith_offset(p,5) as usize as i32-5} else {0}",
    }) |case| {
        dispatch.expectSource(
            try mem.concat(a, u8, &.{ prelude, "fn f()->i32{unsafe{", case, "}} " }),
            37,
        ) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
    // A target that declares no sixteen byte atomics gets no instruction for them, but for the exchange that
    // the library's `cmpxchg16b` is.
    const mono = @import("../../mono/mod.zig");
    var product: mono.Product = .{};
    const wide =
        "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{let x=5u128; atomic_load::<_,{O::Acquire},false>(&raw const x) as i32}}";
    try testing.expectError(
        error.GapAtomicWidth,
        @import("../../compile.zig").single(a, try mem.concat(a, u8, &.{ core, prelude, wide }), null, &product),
    );

    product = .{ .target = .sysv };
    const swap =
        "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{let mut x=5u128; let (o,_)=atomic_cxchg::<_,{O::AcqRel},{O::Acquire}>(&raw mut x,5u128,6u128); o as i32}}";
    try @import("../../compile.zig").single(a, try mem.concat(a, u8, &.{ core, prelude, swap }), null, &product);

    // Neither a lost update nor half of one: every call sees another count.
    product = .{ .cfg = &.{.{ .key = "target_has_atomic", .value = "128" }} };
    const add =
        "static mut N:u128=0; #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{let p=&raw mut N; let o=atomic_xadd::<_,u128,{O::AcqRel}>(p,1u128<<64|1); let v=atomic_load::<_,{O::Acquire},false>(p); if (o>>64) as u64==o as u64 && (v>>64) as u64==v as u64 {o as i32} else {-1}}}";
    try @import("../../compile.zig").single(a, try mem.concat(a, u8, &.{ core, prelude, add }), null, &product);
    var code = try @import("../../../codegen/tests/calling.zig").publish(a, &product.module);
    defer code.deinit();
    const Shared = struct {
        run: *const fn () callconv(.c) i32,
        sum: std.atomic.Value(i64) = .init(0),
        torn: std.atomic.Value(u32) = .init(0),

        fn work(x: *@This()) void {
            for (0..20_000) |_| {
                const n = x.run();
                if (n < 0) _ = x.torn.fetchAdd(1, .monotonic) else _ = x.sum.fetchAdd(n, .monotonic);
            }
        }
    };
    var shared: Shared = .{ .run = try code.getFn(*const fn () callconv(.c) i32, 0) };
    var threads: [4]std.Thread = undefined;
    for (&threads) |*t| t.* = try std.Thread.spawn(.{}, Shared.work, .{&shared});
    for (threads) |t| t.join();
    try testing.expectEqual(0, shared.torn.load(.monotonic));
    try testing.expectEqual(80_000 * 79_999 / 2, shared.sum.load(.monotonic));
}

test "rust.code three way comparison gives the ordering enum" {
    const dispatch = @import("../programs.zig");
    try dispatch.expectSource(
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\#[repr(i8)] enum Order{Less=-1,Equal=0,Greater=1}
        \\#[rustc_intrinsic] const fn three_way_compare<T>(x:T,y:T)->Order;
        \\const fn digit(o:Order)->i32{match o {Order::Less=>1,Order::Equal=>2,Order::Greater=>3}}
        \\const fn all<T:Duplicable>(x:T,y:T)->i32{digit(three_way_compare(x,y))*100+digit(three_way_compare(y,x))*10+digit(three_way_compare(x,x))}
        \\const fn run()->i32{
        \\  if all(-1i8,1i8)!=132 {return 1} if all(200u8,3u8)!=312 {return 2} if all(-5i64,-4i64)!=132 {return 3}
        \\  if all(1u128<<100,5u128)!=312 {return 4} if all(-1i128,0i128)!=132 {return 5} if all('a','b')!=132 {return 6} if all(true,false)!=312 {return 7}
        \\  37 }
        \\const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}}
    , 37);
}

test "rust.code fills, overlapping copies and volatile accesses" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] const fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn write_bytes<T>(d:*mut T,v:u8,n:usize);
        \\#[rustc_intrinsic] const unsafe fn copy<T>(s:*const T,d:*mut T,n:usize);
        \\#[rustc_intrinsic] const unsafe fn volatile_set_memory<T>(d:*mut T,v:u8,n:usize);
        \\#[rustc_intrinsic] const unsafe fn volatile_copy_memory<T>(d:*mut T,s:*const T,n:usize);
        \\#[rustc_intrinsic] const unsafe fn volatile_copy_nonoverlapping_memory<T>(d:*mut T,s:*const T,n:usize);
        \\#[rustc_intrinsic] const unsafe fn volatile_load<T>(s:*const T)->T;
        \\#[rustc_intrinsic] const unsafe fn volatile_store<T>(d:*mut T,v:T);
        \\#[rustc_intrinsic] const unsafe fn unaligned_volatile_load<T>(s:*const T)->T;
        \\#[rustc_intrinsic] const unsafe fn unaligned_volatile_store<T>(d:*mut T,v:T);
        \\struct Pair(u64,u8,u16);
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    for ([_][]const u8{
        // A word, a tail and what lies on both sides.
        "let mut a=[1u8;13]; write_bytes(&raw mut a[1],7,11); a[0] as i32+a[1] as i32+a[8] as i32+a[9] as i32+a[11] as i32+a[12] as i32+7",
        "let mut a=[9u16;5]; write_bytes(&raw mut a[0],1,4); write_bytes(&raw mut a[0],5,0); if a[0]==257&&a[3]==257&&a[4]==9 {37} else {0}",
        "let mut a=Pair(1,2,3); write_bytes(&raw mut a,0xff,1); if a.0==18446744073709551615&&a.1==255&&a.2==65535 {37} else {0}",
        "let mut u=(); write_bytes(&raw mut u,1,9); copy(&raw const u,&raw mut u,9); 37",
        "let mut a=[1u32,2,3,4,5]; let p=&raw mut a[0]; copy(p as *const u32,&raw mut a[1],4); if a[0]==1&&a[1]==1&&a[2]==2&&a[4]==4 {37} else {0}",
        "let mut a=[1u32,2,3,4,5]; copy(&raw const a[1],&raw mut a[0],4); copy(&raw const a[0],&raw mut a[3],0); if a[0]==2&&a[3]==5&&a[4]==5 {37} else {0}",
        "let mut a=[1u16,2,3,4]; volatile_copy_memory(&raw mut a[1],&raw const a[0],3); volatile_set_memory(&raw mut a[0],2,1); if a[0]==514&&a[1]==1&&a[3]==3 {37} else {0}",
        "let a=[1u64,2]; let mut b=[0u64;2]; volatile_copy_nonoverlapping_memory(&raw mut b[0],&raw const a[0],2); b[1] as i32+35",
        "let mut a=[0u8;24]; let p=&raw mut a[3]; unaligned_volatile_store(p as *mut u32,70000); unaligned_volatile_store(&raw mut a[7] as *mut u64,1<<40); if a[2]==0&&a[3]==112&&a[12]==1&&unaligned_volatile_load(p as *const u32)==70000&&unaligned_volatile_load(&raw const a[7] as *const u64)==1<<40 {37} else {0}",
        // More units than are written out one by one.
        "let mut a=[1u32;100]; let mut b=a; b[99]=36; volatile_store(&raw mut a,b); let c=volatile_load(&raw const a); (c[0]+c[99]) as i32",
        // Down, onto itself, and up.
        "let mut to=0usize; let mut good=37; while to<7 { let mut a=[0u32;80]; let mut i=0usize; while i<80 {a[i]=i as u32; i+=1;} copy(&raw const a[3],&raw mut a[to],70); i=0; while i<80 { let want=if i>=to&&i<to+70 {i+3-to} else {i}; if a[i]!=want as u32 {good=0;} i+=1; } to+=1; } good",
        "let mut to=0usize; let mut good=37; while to<7 { let mut a=[0u32;80]; let mut i=0usize; while i<80 {a[i]=i as u32; i+=1;} volatile_copy_memory(&raw mut a[to],&raw const a[3],70); i=0; while i<80 { let want=if i>=to&&i<to+70 {i+3-to} else {i}; if a[i]!=want as u32 {good=0;} i+=1; } to+=1; } good",
        "let mut a=[1u64;40]; a[0]=30; a[39]=7; let p=&raw mut a; let q=p; *p=*q; let b=a; (b[0]+b[39]) as i32",
        "let mut x=1u128<<100; volatile_store(&raw mut x,1u128<<90|37); let y=volatile_load(&raw const x); if (y>>90) as i32==1 {y as i32} else {0}",
    }) |case| {
        dispatch.expectSource(
            try mem.concat(
                a,
                u8,
                &.{
                    prelude,
                    "const fn run()->i32{unsafe{",
                    case,
                    "}} const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}}",
                },
            ),
            37,
        ) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

test "rust.code a copy into room moves the values, and a constant refuses room that is not there" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] const fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn copy_into_room<T>(s:*const T,d:*mut T,n:usize,room:usize);
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const start =
        "const fn run(n:usize,room:usize)->i32{unsafe{let s=[7u16,8,9]; let mut d=[1u16;20]; copy_into_room(&raw const s[0],&raw mut d[2],n,room); (d[0]+d[1]+d[2]+d[3]) as i32}} ";
    for ([_]struct { []const u8, ?i32 }{
        .{ "2,18", 17 },   .{ "3,3", 17 },   .{ "2,2", 17 },                     .{ "3,18", 17 },
        // One more than the array has, fewer than there are values, and more bytes than an address can say.
        .{ "2,19", null }, .{ "3,2", null }, .{ "2,9223372036854775809", null },
    }) |case| {
        errdefer debug.print("copy {s}\n", .{case[0]});
        const source = try mem.concat(a, u8, &.{ prelude, start, "const K:i32=run(", case[0], "); fn f()->i32{K}" });
        if (case[1]) |want| {
            try dispatch.expectSource(source, want);
            // The same in the program.
            try dispatch.expectSource(
                try mem.concat(a, u8, &.{ prelude, start, "fn f()->i32{run(", case[0], ")}" }),
                want,
            );
        } else {
            var product: @import("../../mono/mod.zig").Product = .{};
            try testing.expectError(
                error.OutOfBounds,
                @import("../../compile.zig").single(
                    a,
                    try mem.concat(
                        a,
                        u8,
                        &.{ dispatch.items, source, "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{f()}" },
                    ),
                    null,
                    &product,
                ),
            );
        }
    }
}

test "rust.code copies and fills of every short length, at every distance, touch their range alone" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const most = 72;
    var src: std.Io.Writer.Allocating = .init(a);
    try src.writer.writeAll(core ++
        \\#[rustc_intrinsic] unsafe fn write_bytes<T>(d:*mut T,v:u8,n:usize);
        \\#[rustc_intrinsic] unsafe fn copy<T>(s:*const T,d:*mut T,n:usize);
        \\#[rustc_intrinsic] unsafe fn copy_nonoverlapping<T>(s:*const T,d:*mut T,n:usize);
        \\#[lang="panic_const_div_by_zero"] fn by_zero()->!{loop{}}
        \\#[repr(C)] pub struct Job { dst:*mut u8, src:*const u8, n:usize, v:u8 }
        \\#[unsafe(no_mangle)] pub extern "C" fn main(kind:i32, p:*mut Job) -> i32 { unsafe {
        \\  let d=(*p).dst; let s=(*p).src; let n=(*p).n; let v=(*p).v;
        \\  match kind { 0=>copy_nonoverlapping(s,d,n), 1=>copy(s,d,n), 2=>write_bytes(d,v,n), 3=>copy(s as *const u32,d as *mut u32,n/4),
    );
    // The same lengths where the compiler sees them.
    for (0..most) |n| {
        try src.writer.print("{d}=>copy_nonoverlapping(s,d,{d}),{d}=>copy(s,d,{d}),{d}=>write_bytes(d,v,{d}),\n", .{
            100 + n,
            n,
            200 + n,
            n,
            300 + n,
            n,
        });
    }
    try src.writer.writeAll("_=>{} } } 37 }");
    var out: @import("../../mono/mod.zig").Product = .{};
    try @import("../../compile.zig").single(a, src.written(), null, &out);
    var image = try @import("../../../codegen/tests/calling.zig").publish(a, &out.module);
    defer image.deinit();
    const Job = extern struct { dst: [*]u8, src: [*]const u8, n: usize, v: u8 };
    const run = try image.getFn(*const fn (i32, *Job) callconv(.c) i32, out.entry);
    var start: [6000]u8 = undefined;
    for (&start, 0..) |*byte, i| byte.* = @truncate(i *% 167 +% i / 251);
    const from = 80;
    for ([_]usize{ 127, 128, 129, 1000, 4096 } ++ @as([most]usize, std.simd.iota(usize, most))) |n| {
        for (0..2 * most + 1) |shift| {
            // `copy` may go either way over itself.
            const to = from + shift - most;
            for ([_]i32{ 0, 1, 2, 3, 100, 200, 300 }) |kind| {
                if (kind >= 100 and n >= most) continue;
                if (kind == 3 and n % 4 != 0) continue;
                const apart = to + n <= from or from + n <= to;
                if (!apart and (kind == 0 or kind == 100)) continue;
                var got = start;
                var want = start;
                if (kind == 2 or kind == 300) {
                    @memset(want[to..][0..n], 0xa5);
                } else {
                    @memcpy(want[to..][0..n], start[from..][0..n]);
                }
                var job: Job = .{ .dst = got[to..].ptr, .src = got[from..].ptr, .n = n, .v = 0xa5 };
                try t.expectEqual(37, run(if (kind >= 100) kind + @as(i32, @intCast(n)) else kind, &job));
                t.expectEqualSlices(u8, &want, &got) catch |err| {
                    debug.print("kind {d} length {d} from {d} to {d}\n", .{ kind, n, from, to });
                    return err;
                };
            }
        }
    }
}

test "rust.code array repeats hold the encoded element across the fill loop" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = core ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {}
        \\#[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\#[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
        \\struct Byte(u8); struct Pair(u16,u16); impl Copy for Byte {} impl Copy for Pair {}
        \\pub fn check(x:i32)->i32 {
        \\    let a=[Byte(x as u8);1027]; let b=[Pair(513,x as u16);1027];
        \\    let mut i=0usize;
        \\    while i<1027 {
        \\        if a[i].0!=x as u8 || b[i].0!=513 || b[i].1!=x as u16 {return 1}
        \\        i+=1;
        \\    }
        \\    0
        \\}
    ;
    var out: @import("../../mono/mod.zig").Product = .{ .roots = &.{.{
        .name = "check",
        .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } },
    }} };
    try @import("../../compile.zig").single(a, src, null, &out);
    const f = out.module.functions.items[0];
    // A fill never has to read the previous iteration's result.
    var fills: usize = 0;
    for (f.blocks.items, 0..) |block, id| {
        const end = f.terminator(@intCast(id));
        if (end.op != .branch or end.rhs != id) continue;
        for (f.insts.items(.op)[block.inst_start..block.inst_end]) |op| {
            try testing.expect(!op.isLoad());
            if (op == .store8 or op == .store32) fills += 1;
        }
    }
    try testing.expectEqual(2, fills);
    var image = try @import("../../../codegen/tests/calling.zig").publish(a, &out.module);
    defer image.deinit();
    const run = try image.getFn(*const fn (i32) callconv(.c) i32, 0);
    for ([_]i32{ 0, -1, 0x1234, 0x81f7 }) |x| try testing.expectEqual(0, run(x));
}

test "rust.code an array repeats an element of several words, short and long" {
    const dispatch = @import("../programs.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    for ([_]usize{ 1, 2, 3, 5, 7, 8, 9, 40 }) |n| {
        // The elements have 24 bytes, 12 with a tail, and 3. Each field of each element is looked at.
        const src = try fmt.allocPrint(arena.allocator(),
            \\#[lang="copy"] trait Duplicable {{}} #[lang="drop"] trait Dispose {{}} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {{}} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{{loop{{}}}}
            \\struct A(u64,u64,u32); struct B(u32,u32,u8); struct C(u8,u8,u8); impl Duplicable for A {{}} impl Duplicable for B {{}} impl Duplicable for C {{}}
            \\fn all(x:u64)->i32{{ let a=[A(x,x+1,2);{0d}]; let b=[B(3,x as u32,5);{0d}]; let c=[C(6,7,x as u8);{0d}]; let mut i=0usize;
            \\  while i<{0d} {{ if a[i].0!=x||a[i].1!=x+1||a[i].2!=2||b[i].0!=3||b[i].1!=x as u32||b[i].2!=5||c[i].0!=6||c[i].1!=7||c[i].2!=x as u8 {{return i as i32+100}} i+=1; }} 37 }}
            \\fn f()->i32{{all(200)}}
        , .{n});
        try dispatch.expectSource(src, 37);
    }
}

test "rust.code whole array copies preserve every byte" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = core ++
        \\#[lang="copy"] trait Copy {}
        \\impl Copy for [u8; 1027] {}
        \\#[repr(C)] pub struct Buffers { dst:[u8;1027], src:[u8;1027] }
        \\#[unsafe(no_mangle)] pub extern "C" fn main(_:i32, p:*mut Buffers) -> i32 {
        \\    unsafe {
        \\        (*p).dst = (*p).src;
        \\        (*p).dst = (*p).dst;
        \\    }
        \\    37
        \\}
    ;
    var out: @import("../../mono/mod.zig").Product = .{};
    try @import("../../compile.zig").single(a, src, null, &out);
    const f = out.module.functions.items[out.entry];
    // One word-copy loop, no intermediate array copy or self-assignment.
    try t.expectEqual(1, mem.countScalar(@import("../../../ir/ssa/mod.zig").Op, f.insts.items(.op), .store64));
    var image = try @import("../../../codegen/tests/calling.zig").publish(a, &out.module);
    defer image.deinit();
    const Buffers = extern struct { dst: [1027]u8, src: [1027]u8 };
    const run = try image.getFn(*const fn (i32, *Buffers) callconv(.c) i32, out.entry);
    var buffers: Buffers = .{ .dst = @splat(0), .src = undefined };
    for (&buffers.src, 0..) |*byte, i| byte.* = @truncate(i * 37);
    try t.expectEqual(37, run(0, &buffers));
    try t.expectEqualSlices(u8, &buffers.src, &buffers.dst);
}

test "rust.code array assignment snapshots possibly overlapping pointees" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = core ++
        \\#[lang="copy"] trait Copy {}
        \\impl Copy for [u8; 17] {}
        \\#[repr(C)] pub struct Pair { dst:*mut [u8;17], src:*const [u8;17] }
        \\#[unsafe(no_mangle)] pub extern "C" fn main(_:i32, p:*mut Pair) -> i32 {
        \\    unsafe { *(*p).dst = *(*p).src; }
        \\    37
        \\}
    ;
    var out: @import("../../mono/mod.zig").Product = .{};
    try @import("../../compile.zig").single(a, src, null, &out);
    var image = try @import("../../../codegen/tests/calling.zig").publish(a, &out.module);
    defer image.deinit();
    const Pair = extern struct { dst: *[17]u8, src: *const [17]u8 };
    const run = try image.getFn(*const fn (i32, *Pair) callconv(.c) i32, out.entry);
    for ([_]usize{ 0, 1, 8, 16, 17 }) |off| {
        var bytes: [34]u8 = undefined;
        for (&bytes, 0..) |*byte, i| byte.* = @intCast(i);
        const before = bytes;
        var pair: Pair = .{ .dst = bytes[off..][0..17], .src = bytes[0..17] };
        try t.expectEqual(37, run(0, &pair));
        try t.expectEqualSlices(u8, before[0..17], pair.dst);
    }
}

const reflective =
    \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
    \\#[lang="panic_nounwind"] const fn quiet(s:&'static str)->!{unsafe{unreachable()}}
    \\#[rustc_intrinsic] const unsafe fn unreachable()->!;
    \\#[rustc_intrinsic] const fn type_id<T:PointeeSized>()->Id;
    \\#[rustc_intrinsic] const fn type_name<T:PointeeSized>()->&'static str;
    \\#[rustc_intrinsic] const fn assert_zero_valid<T>();
    \\#[rustc_intrinsic] const fn assert_mem_uninitialized_valid<T>();
    \\#[rustc_intrinsic] const fn assert_inhabited<T>();
    \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
    \\#[rustc_intrinsic] unsafe fn float_to_int_unchecked<F,I>(x:F)->I;
    \\#[rustc_intrinsic] const fn fsub_algebraic<T>(a:T,b:T)->T;
    \\trait First{type X;} trait Both:First<X=u8>{type Y;} struct N<const K:i8>;
    \\struct Id{data:[*const ();2]} struct Text{at:*const [u8;64],len:usize}
    \\const fn id<T:PointeeSized>()->u128{unsafe{transmute(type_id::<T>())}}
    \\trait Shape {} struct W<T>(T); struct V<T>(T); mod inner{pub struct Deep; pub fn work(){}}
    \\#[repr(u8)] enum One{A=1,B=2} #[repr(i8)] enum Gap{A= -1,B=1} enum Two{A,B} enum Solo{A(&'static ())} #[repr(u8)] enum Big{A(u64,u64,u64)=1,B(u64)=2} enum Void{} enum Opt<T>{N,S(T)}
    \\struct S(u32,fn()); struct Fine(u32,bool,char); union U{a:&'static u8,b:fn()}
    \\
;

test "rust.code types have identities and names" {
    const dispatch = @import("../programs.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    for ([_][]const u8{
        "id::<u8>()==id::<u8>() && id::<W<V<u8>>>()==id::<W<V<u8>>>() && id::<&'static u8>()==id::<&u8>()",
        "id::<u8>()!=id::<i8>() && id::<W<u8>>()!=id::<V<u8>>() && id::<W<V<u8>>>()!=id::<V<W<u8>>>()",
        "id::<[u8;2]>()!=id::<[u8;3]>() && id::<[u8]>()!=id::<[u8;0]>() && id::<&u8>()!=id::<&mut u8>() && id::<*const u8>()!=id::<&u8>()",
        "id::<(u8,u16)>()!=id::<(u16,u8)>() && id::<((u8,),u8)>()!=id::<(u8,(u8,))>() && id::<dyn Shape>()!=id::<W<u8>>()",
        // A lifetime that a pointer binds is part of its type.
        "id::<for<'a> fn(&'a u8)>()!=id::<fn(&'static u8)>() && id::<for<'a,'b> fn(&'a u8,&'b u8)>()!=id::<for<'a> fn(&'a u8,&'a u8)>()",
        "id::<for<'a> fn(&'a u8,&'static u8)>()!=id::<for<'a> fn(&'static u8,&'a u8)>() && id::<W<for<'a> fn(&'a u8)->&'a u8>>()!=id::<W<for<'a> fn(&'a u8)->&'static u8>>()",
        // Only the places of its lifetimes make a binder, not their names or order.
        "id::<for<'a,'b> fn(&'a u8,&'b i8)>()==id::<for<'b,'a> fn(&'a u8,&'b i8)>() && id::<for<'a,'b> fn(&'a u8,&'b u8,&'a u8)>()!=id::<for<'a,'b> fn(&'a u8,&'b u8,&'b u8)>()",
        // What a supertrait says is no part of the object's type.
        "id::<dyn Both<X=u8,Y=i8>>()==id::<dyn Both<Y=i8>>() && id::<dyn Both<Y=u8>>()!=id::<dyn Both<Y=i8>>()",
        // Two items with one name, in two blocks of one function.
        "({struct L;id::<L>()})!=({struct L;id::<L>()})",
    }) |case| {
        dispatch.expectSource(
            try mem.concat(
                a,
                u8,
                &.{ reflective, "const K:bool=", case, "; fn f()->i32{if K&&", case, "{37} else {0}}" },
            ),
            37,
        ) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    for ([_]struct { []const u8, []const u8 }{
        .{ "u8", "u8" },
        .{ "W<Opt<&'static str>>", "entry::W<entry::Opt<&str>>" },
        .{ "(inner::Deep,)", "(entry::inner::Deep,)" },
        .{ "[*mut u8;3]", "[*mut u8; 3]" },
        .{ "fn(u8)", "fn(u8)" },
        .{ "&'static dyn Shape", "&dyn entry::Shape" },
        .{ "for<'a> fn(&'a u8,&'static u8)->&'a i8", "fn(&'_ u8, &u8) -> &'_ i8" },
        .{ "dyn Both<X=u8,Y=i8>", "dyn entry::Both<Y = i8>" },
        .{ "N<{-3}>", "entry::N<-3>" },
    }) |case| {
        const call =
            "{let t:Text=unsafe{transmute(type_name::<{s}>())}; let want=b\"{s}\"; let mut i=0; let mut ok=t.len=={d}; while ok&&i<{d}{ok=unsafe{(*t.at)[i]==want[i]}; i+=1;} ok}";
        const body = try mem.replaceOwned(
            u8,
            a,
            try mem.replaceOwned(u8, a, call, "::<{s}>", try fmt.allocPrint(a, "::<{s}>", .{case[0]})),
            "{s}",
            case[1],
        );
        const text = try mem.replaceOwned(u8, a, body, "{d}", try fmt.allocPrint(a, "{d}", .{case[1].len}));
        dispatch.expectSource(
            try mem.concat(
                a,
                u8,
                &.{
                    reflective,
                    "const fn run()->bool",
                    text,
                    " const K:bool=run(); fn f()->i32{if K&&run(){37} else {0}}",
                },
            ),
            37,
        ) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case[0] });
            failed += 1;
        };
    }
    for ([_][]const u8{
        "unsafe{float_to_int_unchecked::<f64,i32>(37.9)}",
        "unsafe{float_to_int_unchecked::<f32,i64>(-3.5) as i32+40}",
        "fsub_algebraic(40.0f64,3.0) as i32",
    }) |case| {
        dispatch.expectSource(try mem.concat(a, u8, &.{ reflective, "fn f()->i32{", case, "}" }), 37) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

test "rust.code a type's identity does not depend on what else a build holds" {
    const mono = @import("../../mono/mod.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var ids: [2]i32 = undefined;
    for (&ids, [_][]const u8{
        "auto trait X{} auto trait Y{}",
        "struct Extra; mod other{pub struct Deep;} auto trait Y{} auto trait X{} impl Shape for Extra{}",
    }) |*id, items| {
        const main =
            " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{struct L; id::<(W<inner::Deep>,&'static (dyn Shape+X+Y),L,Opt<u8>)>() as i32}";
        var product: mono.Product = .{};
        errdefer debug.print("{?s}: {s}\n", .{ product.said.fault, items });
        try @import("../../compile.zig").single(
            a,
            try mem.concat(a, u8, &.{ core, items, reflective, main }),
            null,
            &product,
        );
        var code = try @import("../../../codegen/tests/calling.zig").publish(a, &product.module);
        defer code.deinit();
        id.* = (try code.getFn(*const fn () callconv(.c) i32, 0))();
    }
    try testing.expectEqual(ids[0], ids[1]);
}

test "rust.code places of fields, counts, masks, boxes and caught panics" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\#[rustc_intrinsic] #[lang="offset_of"] const fn offset_of<T:PointeeSized>(variant:u32,field:u32)->usize;
        \\#[rustc_intrinsic] const fn variant_count<T>()->usize;
        \\#[rustc_intrinsic] const fn blaze_int_cast<S,D>(x:S)->D;
        \\#[rustc_intrinsic] fn ptr_mask<T>(p:*const T,mask:usize)->*const T;
        \\#[rustc_intrinsic] unsafe fn nontemporal_store<T>(p:*mut T,v:T);
        \\#[rustc_intrinsic] unsafe fn fadd_fast<T>(a:T,b:T)->T;
        \\#[rustc_intrinsic] unsafe fn catch_unwind<D>(f:unsafe fn(*mut D),d:*mut D,c:unsafe fn(*mut D,*mut u8))->bool;
        \\struct Hold<T>(*mut T); #[rustc_intrinsic] fn write_box_via_move<T>(b:Hold<T>,x:T)->Hold<T>;
        \\#[repr(C)] struct In{a:u8,b:(u32,)} #[repr(C)] struct Out<T>{x:u16,y:T,z:In} union Any{a:u8,b:u64} enum Three{A,B(u8),C} enum Void{} struct Trio(u64,u64,i32);
        \\const fn at<T>()->usize{const{builtin # offset_of(Out<T>,z)}}
        \\unsafe fn run(p:*mut i32){unsafe{*p=37;}} unsafe fn caught(p:*mut i32,_:*mut u8){unsafe{*p=1;}}
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    for ([_][]const u8{
        "if (builtin # offset_of(Out<u64>,y))==8&&(builtin # offset_of(Out<u64>,z.b.0))==20&&(builtin # offset_of(Any,b))==0 {37} else {0}",
        "const K:usize=at::<u64>()*10+at::<u8>(); (K-127) as i32",
        "if variant_count::<Three>()==3&&variant_count::<Void>()==0&&variant_count::<Trio>()==1&&variant_count::<u8>()==0 {37} else {0}",
        "if blaze_int_cast::<i8,u32>(-1)==0xffffffff&&blaze_int_cast::<u64,u8>(0x125)==37&&blaze_int_cast::<i32,i128>(-2)== -2 {37} else {0}",
        "let x=37u64; let p=(&raw const x as usize+3) as *const u8; *(ptr_mask(p,!7) as *const u64) as i32",
        "let mut x=0; nontemporal_store(&raw mut x,37); x",
        "fadd_fast(30.5f64,6.5) as i32",
        "let mut t=Trio(0,0,0); let b=write_box_via_move(Hold(&raw mut t),Trio(1,2,37)); (*b.0).2",
        "let mut n=0; if catch_unwind(run,&raw mut n,caught) {0} else {n}",
    }) |case| {
        dispatch.expectSource(try mem.concat(a, u8, &.{ prelude, "fn f()->i32{unsafe{", case, "}}" }), 37) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

test "rust.code integers of odd widths in memory, enums, calls and intrinsics" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {}
        \\#[rustc_intrinsic] const fn blaze_int_cast<S,D>(x:S)->D;
        \\#[rustc_intrinsic] const fn add_with_overflow<T>(x:T,y:T)->(T,bool);
        \\#[rustc_intrinsic] const fn sub_with_overflow<T>(x:T,y:T)->(T,bool);
        \\#[rustc_intrinsic] const fn mul_with_overflow<T>(x:T,y:T)->(T,bool);
        \\#[rustc_intrinsic] const fn wrapping_add<T>(x:T,y:T)->T;
        \\#[rustc_intrinsic] const fn saturating_add<T>(x:T,y:T)->T;
        \\#[rustc_intrinsic] const fn saturating_sub<T>(x:T,y:T)->T;
        \\#[rustc_intrinsic] const fn ctpop<T>(x:T)->u32;
        \\#[rustc_intrinsic] const fn ctlz<T>(x:T)->u32;
        \\#[rustc_intrinsic] const fn cttz<T>(x:T)->u32;
        \\#[rustc_intrinsic] const fn size_of<T>()->usize;
        \\#[rustc_intrinsic] const unsafe fn transmute<S,D>(x:S)->D;
        \\enum Maybe<T>{Some(T),None} struct Two(i24,u40); struct Big(u8,i72);
        \\fn n<T>(x:i128)->T{unsafe{blaze_int_cast(x)}} fn w<T>(x:T)->i128{unsafe{blaze_int_cast(x)}} fn swap(x:i24,y:i72)->(i72,i24){(y,x)}
        \\const fn wraps()->i24{unsafe{wrapping_add(8388607i24,1i24)}} const MIN:i24=wraps();
        \\const fn over()->bool{unsafe{mul_with_overflow(4194304i24,2i24).1}}
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    for ([_][]const u8{
        "if w(MIN)== -8388608&&transmute::<i24,u32>(MIN)==0xff800000 {37} else {0}",
        "let x=wrapping_add(n::<i24>(8388607),n(1)); if w(x)== -8388608&&x as i64== -8388608&&transmute::<i24,u32>(x)==0xff800000 {37} else {0}",
        "let a=add_with_overflow(n::<i24>(8388607),n(1)); let b=sub_with_overflow(n::<u24>(0),n(1)); if w(a.0)== -8388608&&a.1&&w(b.0)==16777215&&b.1&& !add_with_overflow(n::<i24>(1),n(1)).1 {37} else {0}",
        "let a=mul_with_overflow(n::<u40>(1<<20),n(1<<20)); let b=mul_with_overflow(n::<i40>(1<<20),n(1<<18)); if w(a.0)==0&&a.1&& !b.1&&over() {37} else {0}",
        "let a=mul_with_overflow(n::<u72>(1<<40),n(1<<32)); let b=add_with_overflow(n::<i72>(1<<70),n(1<<70)); if w(a.0)==0&&a.1&&w(b.0)== -(1i128<<71)&&b.1&& !mul_with_overflow(n::<i72>(-3),n(5)).1 {37} else {0}",
        "if w(saturating_add(n::<i24>(8388600),n(100)))==8388607&&w(saturating_sub(n::<u7>(3),n(9)))==0&&w(saturating_sub(n::<i7>(-60),n(9)))== -64&&w(saturating_add(n::<u7>(120),n(9)))==127 {37} else {0}",
        "if ctpop(n::<i24>(-1))==24&&ctlz(n::<u24>(1))==23&&cttz(n::<u24>(0))==24&&cttz(n::<i24>(8))==3&&ctlz(n::<i72>(1))==71&&cttz(n::<u72>(0))==72 {37} else {0}",
        "let x=Maybe::Some(n::<i24>(-5)); let y=Maybe::<i24>::None; if size_of::<Maybe<i24>>()==4&&(match x{Maybe::Some(v)=>w(v)== -5,Maybe::None=>false})&&(match y{Maybe::Some(_)=>false,Maybe::None=>true}) {37} else {0}",
        "let x=Maybe::Some(n::<i72>(-5)); if size_of::<Maybe<i72>>()==16&&(match x{Maybe::Some(v)=>w(v)== -5,Maybe::None=>false}) {37} else {0}",
        "let t=Two(n(-7),n(9)); let b=Big(1,n(-7)); let [_,k,_]=[n::<u24>(1),n(2),n(3)]; let s=swap(n(-1),n(-2)); if w(t.0)== -7&&w(t.1)==9&&w(b.1)== -7&&w(k)==2&&w(s.0)== -2&&w(s.1)== -1 {37} else {0}",
        "let [c]=[(n::<u72>(1),n::<u72>(2))]; let x=n::<i24>(-1); if x as u8==255&&w(x as u40)==0xffffffffff&&w(x as u72)==(1i128<<72)-1&&w(0x1ffffffu32 as i24)== -1&&w(c.1)==2 {37} else {0}",
        "fn same(a:&u5,b:&u5)->bool{w(*a)==w(*b)} let x=n::<u5>(9); if same(&x,&n(9))&& !same(&x,&n(10)) {37} else {0}",
        "fn least<'a>(a:&'a i72,b:&'a i72)->&'a i72{if w(*a)<w(*b) {a} else {b}} let mut x=n::<i72>(-9); let y=n(4); let p=&raw mut x; *p=n(-3); let q=&mut x; *q=wrapping_add(*q,n(-2)); if w(*least(&y,&x))== -5 {37} else {0}",
        "let big=1e9f64; let low= -1e30f64; let x=n::<i24>(-3); let y=n::<i72>(-3); if w(big as i24)==8388607&&w(low as i72)== -(1i128<<71)&&w(low as u72)==0&&x as f64== -3.0&&y as f32== -3.0 {37} else {0}",
    }) |case| {
        dispatch.expectProgram(
            "#![blaze::arbitrary_ints] " ++ dispatch.items,
            try mem.concat(a, u8, &.{ prelude, "fn f()->i32{unsafe{", case, "}}" }),
            37,
        ) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

test "rust.code refuses the filled values that rustc refuses" {
    const mono = @import("../../mono/mod.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    // Whether zeroes and ones pass, as a program that rustc built answered.
    for ([_]struct { []const u8, u1, u1 }{
        .{ "u32", 1, 1 },             .{ "bool", 1, 1 },             .{ "char", 1, 0 },
        .{ "&'static u8", 0, 0 },     .{ "&'static ()", 0, 1 },      .{ "&'static [u8]", 0, 1 },
        .{ "&'static [u32]", 0, 0 },  .{ "&'static str", 0, 1 },     .{ "&'static dyn Shape", 0, 0 },
        .{ "*const u8", 1, 1 },       .{ "*const [u8]", 1, 1 },      .{ "*const dyn Shape", 0, 0 },
        .{ "fn()", 0, 1 },            .{ "S", 0, 1 },                .{ "Fine", 1, 0 },
        .{ "U", 1, 1 },               .{ "One", 0, 1 },              .{ "Gap", 1, 1 },
        .{ "Two", 1, 1 },             .{ "Solo", 0, 1 },             .{ "Big", 0, 1 },
        .{ "[&'static u8;1]", 1, 1 }, .{ "Opt<&'static u8>", 1, 1 }, .{ "Opt<bool>", 1, 1 },
        .{ "Opt<One>", 1, 1 },        .{ "(u8,fn())", 0, 1 },        .{ "()", 1, 1 },
        .{ "Void", 0, 0 },
    }) |case| {
        for ([_][]const u8{
            "assert_zero_valid",
            "assert_mem_uninitialized_valid",
            "assert_inhabited",
        }, [_]bool{ case[1] == 1, case[2] == 1, !mem.eql(u8, case[0], "Void") }) |name, want| {
            const text = try fmt.allocPrint(
                a,
                "{s}{s}const K:()={s}::<{s}>(); #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{{K; {s}::<{s}>(); 37}}",
                .{ core, reflective, name, case[0], name, case[0] },
            );
            var product: mono.Product = .{};
            const got = if (@import("../../compile.zig").single(a, text, null, &product)) true else |err| switch (err) {
                error.UnreachableExecuted => false,
                else => {
                    debug.print("{t} {?s}: {s} {s}\n", .{ err, product.said.fault, name, case[0] });
                    failed += 1;
                    continue;
                },
            };
            if (got == want) continue;
            debug.print("{s}::<{s}> passed: {}\n", .{ name, case[0], got });
            failed += 1;
        }
    }
    try testing.expectEqual(0, failed);
}

test "rust.code a niche of sixteen bytes in each half and across both" {
    try @import("../programs.zig").expectSource(
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\#[rustc_builtin_macro(pattern_type)] macro_rules! pattern_type {($($t:tt)*)=>{}} #[rustc_intrinsic] const fn size_of<T>()->usize; #[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\struct Low(pattern_type!(u128 is 1..)); struct High(pattern_type!(u128 is 0..=0xffffffffffffffff_fffffffffffffffc)); struct Mid(pattern_type!(u128 is 0..=0xfffffffffffffffe));
        \\enum One{Empty,Full(Low)} enum Two{A,Full(High),B} enum Three{A,B,Full(Mid)} struct Held(u8,Two);
        \\const fn one(x:One)->u128{match x {One::Empty=>1,One::Full(n)=>unsafe{transmute(n)}}}
        \\const fn two(x:Two)->u128{match x {Two::A=>1,Two::B=>2,Two::Full(n)=>unsafe{transmute(n)}}}
        \\const fn three(x:Three)->u128{match x {Three::A=>1,Three::B=>2,Three::Full(n)=>unsafe{transmute(n)}}}
        \\const fn low(n:u128)->One{One::Full(unsafe{transmute(n)})} const fn high(n:u128)->Two{Two::Full(unsafe{transmute(n)})} const fn mid(n:u128)->Three{Three::Full(unsafe{transmute(n)})}
        \\const fn run()->i32{unsafe{
        \\  if size_of::<One>()!=16||size_of::<Two>()!=16||size_of::<Three>()!=16||size_of::<Held>()!=32 {return 1}
        \\  if one(One::Empty)!=1||one(low(1<<64))!=1<<64||one(low(5))!=5 {return 2}
        \\  if two(Two::A)!=1||two(Two::B)!=2||two(high(0))!=0||two(high(0xffffffffffffffff_fffffffffffffffc))!=0xffffffffffffffff_fffffffffffffffc {return 3}
        \\  if three(Three::A)!=1||three(Three::B)!=2||three(mid(0))!=0||three(mid(0xfffffffffffffffe))!=0xfffffffffffffffe {return 4}
        \\  let mut h=Held(3,high(9)); h.1=Two::B; if h.0!=3||two(h.1)!=2 {return 5}
        \\  let a:u128=transmute(One::Empty); let b:u128=transmute(Two::A); let c:u128=transmute(Two::B); if a!=0||b!=0xffffffffffffffff_fffffffffffffffd||c!=0xffffffffffffffff_ffffffffffffffff {return 6}
        \\  let a:u128=transmute(Three::A); let b:u128=transmute(Three::B); if a!=0xffffffffffffffff||b!=1<<64 {return 7}
        \\  37}}
        \\const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}}
    , 37);
}

test "rust.code barriers and hints are the instructions that rustc emits" {
    const Barrier = @import("../../../ir/ssa/mod.zig").Barrier;
    // From `rustc -O`, for each option that the library names.
    inline for (.{
        .{
            Barrier.Kind.dmb,
            [_]u8{ 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15 },
            [_]u32{
                0xd50331bf, 0xd50332bf, 0xd50333bf, 0xd50335bf, 0xd50336bf, 0xd50337bf, 0xd50339bf, 0xd5033abf,
                0xd5033bbf, 0xd5033dbf, 0xd5033ebf, 0xd5033fbf,
            },
        },
        .{
            Barrier.Kind.dsb,
            [_]u8{ 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15 },
            [_]u32{
                0xd503319f, 0xd503329f, 0xd503339f, 0xd503359f, 0xd503369f, 0xd503379f, 0xd503399f, 0xd5033a9f,
                0xd5033b9f, 0xd5033d9f, 0xd5033e9f, 0xd5033f9f,
            },
        },
        .{ Barrier.Kind.isb, [_]u8{15}, [_]u32{0xd5033fdf} },
        .{
            Barrier.Kind.hint,
            [_]u8{ 0, 1, 2, 3, 4, 5 },
            [_]u32{ 0xd503201f, 0xd503203f, 0xd503205f, 0xd503207f, 0xd503209f, 0xd50320bf },
        },
        // `brk #0xf000`.
        .{ Barrier.Kind.breakpoint, [_]u8{0}, [_]u32{0xd43e0000} },
    }) |row| {
        for (row[1], row[2]) |option, word| {
            try testing.expectEqual(word, (Barrier{ .kind = row[0], .option = option }).aarch64().?);
        }
    }
    inline for (.{
        .{ Barrier.Kind.pause, "\xf3\x90" },      .{ Barrier.Kind.lfence, "\x0f\xae\xe8" },
        .{ Barrier.Kind.mfence, "\x0f\xae\xf0" }, .{ Barrier.Kind.sfence, "\x0f\xae\xf8" },
        .{ Barrier.Kind.breakpoint, "\xcc" },
    }) |row|
        try testing.expectEqualStrings(row[1], (Barrier{ .kind = row[0] }).x86_64().?);

    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const native: std.meta.Tag(@FieldType(Barrier.Row, "code")) = if (@import("builtin").cpu.arch == .aarch64)
        .aarch64
    else
        .x86_64;
    var declared: std.ArrayList(u8) = .empty;
    var calls: std.ArrayList(u8) = .empty;
    try declared.appendSlice(
        a,
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} const SY:i32=15; unsafe extern \"llvm-intrinsic\"{",
    );
    for (Barrier.rows) |row| {
        if (row.code == native) {
            if (row.link) |link| {
                const n = Barrier.options(row.kind);
                try declared.print(a, "#[link_name=\"{s}\"] fn {t}({s});", .{
                    link,
                    row.kind,
                    if (n == 0) "" else "_:i32",
                });
                if (n == 0) try calls.print(a, "{t}();", .{row.kind});
                // `wfe` and `wfi` wait for something that may not come.
                for (0..n) |option| {
                    if (row.kind != .hint or (option != 2 and option != 3)) {
                        try calls.print(a, "{t}({d});", .{ row.kind, option });
                    }
                }
                if (n == 16) try calls.print(a, "{t}(SY);", .{row.kind});
            }
        }
    }
    try declared.appendSlice(a, "} ");
    const programs = @import("../programs.zig");
    try programs.expectSource(
        try mem.concat(a, u8, &.{ declared.items, "fn f()->i32{let x=37; unsafe{", calls.items, "} x}" }),
        37,
    );

    // The library calculates what the instruction holds from its own constant.
    try programs.expectSource(
        "unsafe extern \"llvm-intrinsic\"{#[link_name=\"llvm.prefetch.p0\"] fn fetch(p:*const i32,w:i32,near:i32,data:i32);} " ++
            "fn hint<const S:i32>(p:*const i32){unsafe{fetch(p,(S>>2)&1,S&3,1)}} fn f()->i32{let x=37; hint::<7>(&raw const x); hint::<0>(&raw const x); x}",
        37,
    );

    const mono = @import("../../mono/mod.zig");
    const other =
        "#[lang=\"copy\"] trait Duplicable {} unsafe extern \"llvm-intrinsic\"{#[link_name=\"llvm.aarch64.hint\"] fn hint(_:i32); #[link_name=\"llvm.aarch64.crc32b\"] fn crc(_:i32);} fn wait(n:i32){unsafe{hint(n)}} ";
    inline for (.{
        // Hint 25 signs the return address: it changes a register.
        .{ error.GapBarrierOption, "hint(25);" },
        .{ error.GapBarrierOption, "wait(1);" },
        .{ error.GapVendorIntrinsic, "crc(1);" },
    }) |case| {
        var product: mono.Product = .{};
        const source = try mem.concat(
            a,
            u8,
            &.{ core, other, "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{", case[1], "} 0}" },
        );
        try testing.expectError(case[0], @import("../../compile.zig").single(a, source, null, &product));
    }
}

test "rust.code blaze_code_of in an associated constant sees each closure instance" {
    try @import("../programs.zig").expectProgram(@import("../quote.zig").header,
        \\trait Plan { const TEXT: &'static str; }
        \\impl<F> Plan for F {
        \\    const TEXT: &'static str = plan(blaze_code_of::<F>());
        \\}
        \\const fn plan(s: &'static str) -> &'static str {
        \\    let text: Text = unsafe { transmute(&*s) };
        \\    if text.len > 6 && unsafe { (*text.at)[6] == b'2' } { s } else { "" }
        \\}
        \\fn read<F: Plan>(_: &F) -> &'static str { F::TEXT }
        \\fn generic<T>(x: T) -> &'static str { read(&move |r: bool| x) }
        \\fn f() -> i32 {
        \\    if !same(generic(7i32), r#"(code 2 1 (capture 0 0 val "i32"))"#) { return 1; }
        \\    if !same(generic(true), r#"(code 2 1 (capture 0 0 val "bool"))"#) { return 2; }
        \\    37
        \\}
    , 37);
}

test "rust.code reflected kinds carry dynamic predicate identities" {
    try @import("../programs.zig").expectSource(reflective ++
        \\struct Trait { ty: Id, auto: bool }
        \\struct Predicate(Trait);
        \\struct Dyn(&'static [Predicate]);
        \\struct Str {}
        \\enum Kind { Tuple, Array, Slice, DynTrait(Dyn), Struct, Enum, Union, Bool, Char, Int, Float, Str(Str), Reference, Pointer, FnPtr, Other }
        \\struct Info { kind: Kind }
        \\#[rustc_intrinsic] const fn type_id_type_of(id: Id) -> Info;
        \\#[rustc_intrinsic] const fn type_id_size_of(id: Id) -> Opt<usize>;
        \\#[rustc_intrinsic] const fn type_id_is_signed(id: Id) -> bool;
        \\const fn probe() -> i32 {
        \\    if !type_id_is_signed(type_id::<i16>()) || type_id_is_signed(type_id::<bool>()) { return 1; }
        \\    match type_id_size_of(type_id::<u64>()) { Opt::S(8) => (), _ => return 2 }
        \\    match type_id_size_of(type_id::<dyn Shape>()) { Opt::N => (), _ => return 3 }
        \\    match type_id_type_of(type_id::<W<u8>>()).kind { Kind::Struct => (), _ => return 4 }
        \\    match type_id_type_of(type_id::<dyn Shape>()).kind {
        \\        Kind::DynTrait(d) => {
        \\            if d.0[0].0.auto { return 5; }
        \\            let i: &[u64;2] = unsafe { transmute(&d.0[0].0.ty) };
        \\            if (i[0] as u128 | ((i[1] as u128) << 64)) == id::<dyn Shape>() { 37 } else { 6 }
        \\        }
        \\        _ => 7,
        \\    }
        \\}
        \\const K: i32 = probe();
        \\fn f() -> i32 { K }
    , 37);
}

test "rust.code reflected vtables require an impl independent of erased lifetimes" {
    try @import("../programs.zig").expectSource(reflective ++
        \\#[lang="unsize"] trait Unsize<T:PointeeSized>: PointeeSized {}
        \\impl Shape for i32 {}
        \\impl Shape for &'static u8 {}
        \\impl<T:Shape> Shape for W<T> {}
        \\impl<T> Shape for &V<T> {}
        \\trait Same<T> {}
        \\impl<T> Same<T> for T {}
        \\struct Metadata(*const ());
        \\#[rustc_intrinsic] const fn type_id_vtable(source:Id, target:Id)->Opt<Metadata>;
        \\const fn has<T>() -> bool {
        \\    match type_id_vtable(type_id::<T>(), type_id::<dyn Shape>()) {
        \\        Opt::S(_) => true, Opt::N => false,
        \\    }
        \\}
        \\const K: bool = has::<i32>() && has::<W<i32>>() && has::<&V<u8>>()
        \\    && !has::<u32>() && !has::<&'static u8>() && !has::<W<&'static u8>>()
        \\    && match type_id_vtable(type_id::<i32>(), type_id::<dyn Same<i32>>()) {
        \\        Opt::S(_) => false, Opt::N => true,
        \\    };
        \\fn f() -> i32 { if K { 37 } else { 0 } }
    , 37);
}

const reflected_fields = reflective ++
    \\#[lang="field_representing_type"] struct Field<T,const V:u32,const I:u32>(T);
    \\#[rustc_intrinsic] const fn blaze_type_name_of(t:Id)->&'static str;
    \\#[rustc_intrinsic] const fn type_id_variants(t:Id)->usize;
    \\#[rustc_intrinsic] const fn type_id_variant_name(t:Id,v:usize)->&'static str;
    \\#[rustc_intrinsic] const fn type_id_fields(t:Id,v:usize)->usize;
    \\#[rustc_intrinsic] const fn type_id_field_representing_type(t:Id,v:usize,i:usize)->Id;
    \\#[rustc_intrinsic] const fn field_representing_type_actual_type_id(t:Id)->Id;
    \\#[rustc_intrinsic] const fn field_representing_type_name(t:Id)->&'static str;
    \\#[rustc_intrinsic] const fn field_representing_type_offset(t:Id)->usize;
    \\#[repr(C)] struct Row<T> { tag:u8, value:T }
    \\const fn key()->Id { type_id_field_representing_type(type_id::<Row<u32>>(),0,1) }
    \\const fn bits(t:Id)->u128 { unsafe { transmute(t) } }
    \\
;

test "rust.code reflected fields preserve identity, declaration order and padded offsets" {
    try @import("../programs.zig").expectSource(reflected_fields ++
        \\const fn probe()->i32 {
        \\    if type_id_fields(type_id::<Row<u32>>(),0)!=2 || type_id_fields(type_id::<u32>(),0)!=0 { return 1; }
        \\    if type_id_variants(type_id::<Big>())!=2 || type_id_fields(type_id::<Big>(),1)!=1 { return 2; }
        \\    if type_id_fields(type_id::<(i8,u16)>(),0)!=2 || type_id_fields(type_id::<U>(),0)!=2 { return 3; }
        \\    if bits(key())!=id::<Field<Row<u32>,0,1>>() { return 4; }
        \\    if bits(field_representing_type_actual_type_id(key()))!=id::<u32>() { return 5; }
        \\    if field_representing_type_offset(key())!=4 { return 6; }
        \\    let name:Text=unsafe{transmute(blaze_type_name_of(type_id::<Row<u32>>()))};
        \\    if name.len!=8 || unsafe{(*name.at)[0]!=b'R'} { return 8; }
        \\    let a:Text=unsafe{transmute(field_representing_type_name(key()))};
        \\    let b:Text=unsafe{transmute(type_id_variant_name(type_id::<Big>(),1))};
        \\    let c:Text=unsafe{transmute(field_representing_type_name(type_id_field_representing_type(type_id::<Big>(),1,0)))};
        \\    if a.len==5 && b.len==1 && c.len==1 && unsafe{(*c.at)[0]==b'0' && (*a.at)[0]==b'v' && (*b.at)[0]==b'B'} {37} else {7}
        \\}
        \\const K:i32=probe(); fn f()->i32 { K }
    , 37);
}

test "rust.code reflected indices never wrap or select another variant" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{
        "type_id_fields(type_id::<Big>(),2)",
        "type_id_fields(type_id::<Row<u32>>(),4294967296)",
        "field_representing_type_offset(type_id_field_representing_type(type_id::<Big>(),1,1))",
    }) |call| {
        const source = try mem.concat(
            a,
            u8,
            &.{
                core,
                reflected_fields,
                "const K:usize=",
                call,
                "; #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{K as i32}",
            },
        );
        var out: @import("../../mono/mod.zig").Product = .{};
        try testing.expectError(error.ReflectionIndex, @import("../../compile.zig").single(a, source, null, &out));
    }
}

test "rust.code reflection walks generic arguments, indirect types and function signatures" {
    try @import("../programs.zig").expectSource(reflective ++
        \\struct Life {} struct Arg { ty:Id } enum Generic { Life(Life), Type(Arg), Const(Arg) }
        \\enum Abi { Named(&'static str), Rust, C }
        \\struct Sig(bool,Abi,&'static [Id],Id,bool,bool,u8);
        \\#[rustc_intrinsic] const fn type_id_generics(t:Id)->&'static [Generic];
        \\#[rustc_intrinsic] const fn type_id_function_ptr(t:Id)->Opt<Sig>;
        \\#[rustc_intrinsic] const fn type_id_element_ty(t:Id)->Opt<Id>;
        \\#[rustc_intrinsic] const fn type_id_points_to(t:Id)->Opt<Id>;
        \\const fn bits(t:Id)->u128 { unsafe { transmute(t) } }
        \\const fn probe()->i32 {
        \\    match type_id_element_ty(type_id::<[i8;4]>()) { Opt::S(x)=>if bits(x)!=id::<i8>() {return 1;}, Opt::N=>return 2 }
        \\    match type_id_points_to(type_id::<*mut u32>()) { Opt::S(x)=>if bits(x)!=id::<u32>() {return 3;}, Opt::N=>return 4 }
        \\    match type_id_element_ty(type_id::<u32>()) { Opt::S(_)=>return 5, Opt::N=>() }
        \\    match &type_id_generics(type_id::<W<i8>>())[0] { Generic::Type(x)=>{let p:&[u64;2]=unsafe{transmute(&x.ty)}; if (p[0] as u128 | ((p[1] as u128)<<64))!=id::<i8>() {return 6;}}, _=>return 7 }
        \\    match type_id_function_ptr(type_id::<unsafe extern "C" fn(u16)->u8>()) {
        \\        Opt::S(Sig(true,Abi::C,inputs,out,false,false,_))=>{
        \\            let p:&[u64;2]=unsafe{transmute(&inputs[0])};
        \\            if bits(out)==id::<u8>() && (p[0] as u128 | ((p[1] as u128)<<64))==id::<u16>() {37} else {8}
        \\        }
        \\        _=>9
        \\    }
        \\}
        \\const K:i32=probe(); fn f()->i32 { K }
    , 37);
}

test "rust.mono overflow_checks and ub_checks honor crate options, edition and const eval" {
    const mono = @import("../../mono/mod.zig");
    const compile = @import("../../compile.zig");
    const src =
        \\#![no_main]
        \\#[lang="pointee_sized"] trait PointeeSized {}
        \\#[lang="meta_sized"] trait MetaSized: PointeeSized {}
        \\#[lang="sized"] trait Sized: MetaSized {}
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait Drop {}
        \\#[lang="panic_const_add_overflow"] fn add_overflow() -> ! { loop {} }
        \\#[lang="panic_const_shl_overflow"] fn shl_overflow() -> ! { loop {} }
        \\#[rustc_intrinsic] const fn overflow_checks() -> bool;
        \\#[rustc_intrinsic] const fn ub_checks() -> bool;
        \\const CONST_CHECKS: (bool, bool) = (overflow_checks(), ub_checks());
        \\#[inline(never)]
        \\#[rustc_inherit_overflow_checks]
        \\fn inherited_add(a: u8, b: u8) -> u8 { a + b }
        \\#[unsafe(no_mangle)]
        \\pub extern "C" fn main() -> i32 {
        \\    let c = (CONST_CHECKS.0 as i32) | ((CONST_CHECKS.1 as i32) << 1);
        \\    let r = (overflow_checks() as i32) << 2 | ((ub_checks() as i32) << 3);
        \\    let sum = if overflow_checks() { inherited_add(10, 20) } else { inherited_add(250, 10) };
        \\    c | r | ((sum as i32) << 4)
        \\}
    ;
    const cases = [_]struct {
        edition: @import("../../ids.zig").Edition,
        flags: []const []const u8,
        want: i32,
        want_panic_call: bool,
    }{
        .{ .edition = .rust2024, .flags = &.{}, .want = 3 | (4 << 4), .want_panic_call = false },
        .{ .edition = .rust2024, .flags = &.{"overflow_checks"}, .want = 3 | 4 | (30 << 4), .want_panic_call = true },
        .{ .edition = .rust2024, .flags = &.{"ub_checks"}, .want = 3 | 8 | (4 << 4), .want_panic_call = false },
        .{
            .edition = .rust2024,
            .flags = &.{ "overflow_checks", "ub_checks" },
            .want = 3 | 12 | (30 << 4),
            .want_panic_call = true,
        },
        .{ .edition = .blaze2027, .flags = &.{}, .want = 3 | 4 | (30 << 4), .want_panic_call = true },
    };
    for (cases) |c| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{ .cfg_flags = c.flags };
        try compile.singleEdition(a, src, null, &product, c.edition);
        var has_panic_call = false;
        for (product.module.functions.items) |*f| {
            if (f.param_count != 2) continue;
            for (f.insts.items(.op)) |op| {
                if (op == .call) has_panic_call = true;
            }
        }
        try testing.expectEqual(c.want_panic_call, has_panic_call);
        var code = try @import("../../../codegen/tests/calling.zig").publish(a, &product.module);
        defer code.deinit();
        const run = try code.getFn(*const fn () callconv(.c) i32, product.entry);
        try testing.expectEqual(c.want, run());
    }
}
