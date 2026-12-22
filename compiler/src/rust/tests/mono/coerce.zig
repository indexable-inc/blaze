const std = @import("std");

test "rust.mono boxed objects run, end and measure what their vtable names" {
    const items = "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} #[lang=\"unsize\"] trait Unsize<T:PointeeSized>:PointeeSized{} #[lang=\"coerce_unsized\"] trait CoerceUnsized<T>{} " ++
        "#[lang=\"manually_drop\"] struct M<T>(T); #[lang=\"drop_glue\"] unsafe fn glue<T:PointeeSized>(_:&mut T){} #[lang=\"phantom_data\"] struct Phantom<T:PointeeSized>; " ++
        "#[rustc_intrinsic] unsafe fn size_of_val<T:PointeeSized>(p:*const T)->usize; #[rustc_intrinsic] unsafe fn align_of_val<T:PointeeSized>(p:*const T)->usize; " ++
        "impl<T:PointeeSized> Copy for *mut T{} impl<T:PointeeSized> Copy for *const T{} " ++
        "struct Unique<T:PointeeSized>{p:*mut T,mark:Phantom<T>} impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<Unique<U>> for Unique<T>{} " ++
        "#[lang=\"owned_box\"] struct Box<T:PointeeSized>(Unique<T>,*mut i32); impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<Box<U>> for Box<T>{} " ++
        "impl<T:PointeeSized> Drop for Box<T>{fn drop(&mut self){unsafe{*self.1=*self.1*10+9;}}} " ++
        "struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} " ++
        "trait Show{fn show(&self)->i32;} impl Show for D{fn show(&self)->i32{self.1+3}} impl Show for i32{fn show(&self)->i32{*self}} " ++
        "trait Once{fn once(self)->i32;} impl Once for D{fn once(self)->i32{self.1+3}} #[repr(align(32))] struct Wide(u8,i32); impl Show for Wide{fn show(&self)->i32{self.1}} struct Tail<T:?Sized>{head:u16,rest:T} fn f()->i32{let mut n=0; go(&mut n); n} ";
    inline for (.{
        // The object is called, its contents end through the vtable, then the box ends.
        .{ "fn go(l:*mut i32){let mut d=D(l,4); let b:Box<dyn Show>=Box(Unique{p:&mut d,mark:Phantom},l); let v=b.0.p; unsafe{*l=(*v).show();}}", 7494 },
        // Nothing to run for the contents.
        .{ "fn go(l:*mut i32){let mut d:i32=5; let b:Box<dyn Show>=Box(Unique{p:&mut d,mark:Phantom},l); unsafe{*l=(*b).show();}}", 59 },
        // The call takes the contents and ends them, and what is left of the box ends after it.
        .{ "fn go(l:*mut i32){let mut d=M(D(l,4)); let b:Box<dyn Once>=Box(Unique{p:&mut d.0,mark:Phantom},l); let v=(*b).once(); unsafe{*l=*l*100+v;}}", 4079 },
        .{ "fn go(l:*mut i32){let mut d=Wide(1,2); let v:*mut dyn Show=&mut d; unsafe{*l=(size_of_val(v)*100+align_of_val(v)) as i32;}}", 3232 },
        .{ "fn go(l:*mut i32){let t=Tail{head:1,rest:Wide(1,2)}; let v:&Tail<dyn Show>=&t; unsafe{*l=(size_of_val(v)*100+align_of_val(v)) as i32;}}", 6432 },
        .{ "fn go(l:*mut i32){let t=Tail{head:1,rest:[1u8,2,3]}; let v:&Tail<[u8]>=&t; unsafe{*l=(size_of_val(v)*100+align_of_val(v)) as i32;}}", 602 },
    }) |row| try @import("../programs.zig").expectSource(items ++ row[0], row[1]);
}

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
