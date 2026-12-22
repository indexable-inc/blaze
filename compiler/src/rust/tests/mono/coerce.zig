const std = @import("std");

test "rust.code unsizing through structs, to slices and to objects" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#![feature(no_core,lang_items)] #![no_core] #![no_main]
        \\#[lang="pointee_sized"] trait PointeeSized {} #[lang="meta_sized"] trait MetaSized:PointeeSized {} #[lang="sized"] trait Sized:MetaSized {}
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {fn drop(&mut self);} #[lang="panic_bounds_check"] const fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized {} #[lang="coerce_unsized"] trait CoerceUnsized<T:PointeeSized>:Sized {}
        \\impl<'a,'b:'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a U> for &'b T {}
        \\impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<*const U> for *const T {}
        \\#[lang="phantom_data"] struct Ghost<T:PointeeSized>; impl<T:PointeeSized> Duplicable for *const T {} impl<T:PointeeSized> Duplicable for &T {}
        \\struct Raw<T:PointeeSized>{p:*const T} impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<Raw<U>> for Raw<T> {}
        \\struct Held<T:PointeeSized,A>{tag:A,raw:Raw<T>,owns:Ghost<T>} impl<T:PointeeSized+Unsize<U>,U:PointeeSized,A> CoerceUnsized<Held<U,A>> for Held<T,A> {}
        \\struct Counted<T:PointeeSized>{n:u8,data:T}
        \\trait Get{fn get(&self)->i32;} impl Get for i32{fn get(&self)->i32{*self}}
        \\#[rustc_intrinsic] const fn ptr_metadata<P:PointeeSized,M>(p:*const P)->M;
        \\const fn sum(s:&[i32])->i32{let n:usize=ptr_metadata(s as *const [i32]); let mut i=0usize; let mut t=0; while i<n {t=t+s[i]; i=i+1;} t}
        \\fn hold<T:PointeeSized>(x:&T,tag:i32)->Held<T,i32>{Held{tag,raw:Raw{p:x},owns:Ghost}}
        \\
    ;
    var failed: usize = 0;
    for ([_][]const u8{
        "fn f()->i32{let a=[1i32,2,30]; let h:Held<[i32],i32>=hold(&a,4); let s=unsafe{&*h.raw.p}; sum(s)+h.tag}",
        "fn f()->i32{let a=33i32; let h:Held<dyn Get,i32>=hold(&a,4); unsafe{&*h.raw.p}.get()+h.tag}",
        "fn f()->i32{let c=Counted{n:7,data:[10i32,20]}; let s:&Counted<[i32]>=&c; sum(&s.data)+s.n as i32}",
        "fn f()->i32{let c=Counted{n:7,data:[10i32,20]}; let h:Held<Counted<[i32]>,i32>=hold(&c,7); let s=unsafe{&*h.raw.p}; sum(&s.data)+h.tag}",
        "const fn g()->i32{let c=Counted{n:7,data:[10i32,20]}; let h:Raw<Counted<[i32]>>=Raw{p:&c as *const Counted<[i32;2]>}; let s=unsafe{&*h.p}; sum(&s.data)+s.n as i32} const K:i32=g(); fn f()->i32{K}",
    }) |case| dispatch.expectProgram(prelude, case, 37) catch |err| {
        std.debug.print("case {t}: {s}\n", .{ err, case });
        failed += 1;
    };
    try std.testing.expectEqual(0, failed);
}
