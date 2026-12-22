const std = @import("std");

test "rust.code atomics of every width and pointers, and addresses as numbers" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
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
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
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
        "let a=[1u32,2,3,37]; let p=arith_offset(&raw const a[0],100); *arith_offset(p,-97) as i32",
        "let a=[1u16,37]; let n=&raw const a[0] as usize; let p=(n+2) as *const u16; let w=n as u128+2; let q=(&raw const a[0] as u128+2==w) as i32; *p as i32+q-1",
        "fn g()->i32{37} let f:fn()->i32=g; let n=f as usize; if n!=0 && n as u8==f as u8 {f()} else {0}",
        "let p=37usize as *const u8; let q=-1i8 as *const u8; let w=(1u128<<64|5) as *const u8; if q as usize==!0 && w as usize==5 {arith_offset(p,5) as usize as i32-5} else {0}",
    }) |case| {
        dispatch.expectSource(try std.mem.concat(a, u8, &.{ prelude, "fn f()->i32{unsafe{", case, "}} " }), 37) catch |err| {
            std.debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try std.testing.expectEqual(0, failed);
}
