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
