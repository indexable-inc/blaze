const std = @import("std");
const debug = std.debug;
const heap = std.heap;
const testing = std.testing;

test "rust.mono boxed objects run, end and measure what their vtable names" {
    const programs = @import("../programs.zig");
    var rows: programs.Rows = .{};
    const items =
        "#[lang=\"copy\"] trait Copy {} #[lang=\"panic_bounds_check\"] fn bounds(i:usize,n:usize)->!{loop{}} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} #[lang=\"unsize\"] trait Unsize<T:PointeeSized>:PointeeSized{} #[lang=\"coerce_unsized\"] trait CoerceUnsized<T>{} " ++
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
        .{
            "fn go(l:*mut i32){let mut d=D(l,4); let b:Box<dyn Show>=Box(Unique{p:&mut d,mark:Phantom},l); let v=b.0.p; unsafe{*l=(*v).show();}}",
            7494,
        },
        // Nothing to run for the contents.
        .{
            "fn go(l:*mut i32){let mut d:i32=5; let b:Box<dyn Show>=Box(Unique{p:&mut d,mark:Phantom},l); unsafe{*l=(*b).show();}}",
            59,
        },
        // The call takes the contents and ends them, and what is left of the box ends after it.
        .{
            "fn go(l:*mut i32){let mut d=M(D(l,4)); let b:Box<dyn Once>=Box(Unique{p:&mut d.0,mark:Phantom},l); let v=(*b).once(); unsafe{*l=*l*100+v;}}",
            4079,
        },
        // The length that an index is checked against is in the pointer inside the box, also behind a reference.
        .{
            "fn at(b:&Box<[i32]>,i:usize)->i32{b[i]} fn go(l:*mut i32){let mut d=[5,6,7]; let mut b:Box<[i32]>=Box(Unique{p:&mut d,mark:Phantom},l); b[1]=8; let n=at(&b,1)*10+b[2]; unsafe{*l=n;}}",
            879,
        },
        .{
            "fn go(l:*mut i32){let mut d=Wide(1,2); let v:*mut dyn Show=&mut d; unsafe{*l=(size_of_val(v)*100+align_of_val(v)) as i32;}}",
            3232,
        },
        .{
            "fn go(l:*mut i32){let t=Tail{head:1,rest:Wide(1,2)}; let v:&Tail<dyn Show>=&t; unsafe{*l=(size_of_val(v)*100+align_of_val(v)) as i32;}}",
            6432,
        },
        .{
            "fn go(l:*mut i32){let t=Tail{head:1,rest:[1u8,2,3]}; let v:&Tail<[u8]>=&t; unsafe{*l=(size_of_val(v)*100+align_of_val(v)) as i32;}}",
            602,
        },
        // The object starts where its own alignment lets it, also inside another struct and behind a second pointer.
        .{
            "fn go(l:*mut i32){let t=Tail{head:1,rest:Wide(1,30)}; let v:&Tail<dyn Show>=&t; let u=Tail{head:1,rest:7i32}; let w:&Tail<dyn Show>=&u; unsafe{*l=v.rest.show()+w.rest.show();}}",
            37,
        },
        .{
            "fn go(l:*mut i32){let t=Tail{head:1,rest:Tail{head:2,rest:Wide(1,30)}}; let v:&Tail<Tail<dyn Show>>=&t; let r=&v; let s=&r.rest.rest; unsafe{*l=s.show()+r.rest.head as i32+5;}}",
            37,
        },
    }) |row| {
        rows.check(programs.expectProgram(
            "#![feature(unsized_fn_params)] " ++ programs.items,
            items ++ row[0],
            row[1],
        ));
    }
    try rows.end();
}

test "rust.mono an object is called through a receiver that wraps its pointer" {
    var rows: @import("../programs.zig").Rows = .{};
    // A counted value lies behind a header, as in `Rc`, so the pointer leads to a struct that ends in the object.
    const items =
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"unsize\"] trait Unsize<T:PointeeSized>:PointeeSized{} #[lang=\"coerce_unsized\"] trait CoerceUnsized<T>{} #[lang=\"dispatch_from_dyn\"] trait Dispatch<T>{} " ++
        "#[lang=\"manually_drop\"] struct M<T>(T); #[lang=\"drop_glue\"] unsafe fn glue<T:PointeeSized>(_:&mut T){} #[lang=\"phantom_data\"] struct Phantom<T:PointeeSized>; " ++
        "impl<T:PointeeSized> Copy for *mut T{} impl<T:PointeeSized> Copy for *const T{} impl<T:PointeeSized> Copy for &T{} " ++
        "impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a mut U> for &'a mut T{} impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> Dispatch<&'a mut U> for &'a mut T{} " ++
        "struct Unique<T:PointeeSized>{p:*mut T,mark:Phantom<T>} impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<Unique<U>> for Unique<T>{} impl<T:PointeeSized+Unsize<U>,U:PointeeSized> Dispatch<Unique<U>> for Unique<T>{} " ++
        "#[lang=\"owned_box\"] struct Box<T:PointeeSized>(Unique<T>,()); impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<Box<U>> for Box<T>{} impl<T:PointeeSized+Unsize<U>,U:PointeeSized> Dispatch<Box<U>> for Box<T>{} impl<T:PointeeSized> Drop for Box<T>{fn drop(&mut self){}} " ++
        "#[lang=\"pin\"] struct Pin<P>{p:P} impl<P:CoerceUnsized<U>,U> CoerceUnsized<Pin<U>> for Pin<P>{} impl<P:Dispatch<U>,U> Dispatch<Pin<U>> for Pin<P>{} " ++
        "struct Counted<T:?Sized>{n:u8,value:T} struct Rc<T:?Sized>{p:*mut Counted<T>,mark:Phantom<T>} impl<T:?Sized+Unsize<U>,U:?Sized> CoerceUnsized<Rc<U>> for Rc<T>{} impl<T:?Sized+Unsize<U>,U:?Sized> Dispatch<Rc<U>> for Rc<T>{} " ++
        "struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} fn boxed<T>(p:&mut T)->Box<T>{Box(Unique{p,mark:Phantom},())} ";
    inline for (.{
        "trait Go{fn go(self:Box<Self>,k:i32)->i32;} impl Go for i32{fn go(self:Box<Self>,k:i32)->i32{*self+k}} fn f()->i32{let mut x=30; let b:Box<dyn Go>=boxed::<i32>(&mut x); b.go(7)}",
        // The call takes the box and ends its contents once.
        "trait Go{fn go(self:Box<Self>);} impl Go for D{fn go(self:Box<Self>){unsafe{*(*self).0=3;}}} fn f()->i32{let mut n=0; let mut d=M(D(&mut n,7)); let b:Box<dyn Go>=boxed::<D>(&mut d.0); b.go(); n}",
        "trait Go{fn go(self:Pin<&mut Self>,k:i32)->i32;} impl Go for i32{fn go(self:Pin<&mut Self>,k:i32)->i32{*self.p=*self.p+k; *self.p}} fn f()->i32{let mut x=30; let p:Pin<&mut dyn Go>=Pin{p:&mut x}; p.go(3)+x-29}",
        "trait Go{fn go(self:Pin<Box<Self>>)->i32;} impl Go for i32{fn go(self:Pin<Box<Self>>)->i32{*self.p}} fn f()->i32{let mut x=37; let p:Pin<Box<dyn Go>>=Pin{p:boxed::<i32>(&mut x)}; p.go()}",
        // A lifetime in a where clause is a parameter of the method.
        "trait Go<D>{fn go<'m>(self:Box<Self>,k:&'m D)->&'m D where Self:'m;} impl Go<i32> for i32{fn go<'m>(self:Box<Self>,k:&'m i32)->&'m i32 where Self:'m{k}} fn f()->i32{let mut x=30; let b:Box<dyn Go<i32>>=boxed::<i32>(&mut x); *b.go(&37)}",
        // Slots of a supertrait, and a body that the trait gives.
        "trait Up{fn up(self:Box<Self>)->i32;} trait Go:Up{fn go(self:Box<Self>)->i32{7} fn no(&self)->i32{1}} impl Up for i32{fn up(self:Box<Self>)->i32{*self}} impl Go for i32{} fn f()->i32{let mut x=30; let b:Box<dyn Go>=boxed::<i32>(&mut x); let c:Box<dyn Go>=boxed::<i32>(&mut x); let u:Box<dyn Up>=b; u.up()+c.go()}",
        "trait Go{fn go(self:Rc<Self>)->i32;} #[repr(align(32))] struct W(i32); impl Go for W{fn go(self:Rc<Self>)->i32{unsafe{(*self.p).value.0+(*self.p).n as i32}}} fn f()->i32{let mut c=Counted{n:7,value:W(30)}; let r:Rc<dyn Go>=Rc{p:&mut c,mark:Phantom}; r.go()}",
    }) |row| rows.check(@import("../programs.zig").expectSource(items ++ row, 37));
    try rows.end();
}

test "rust.code unsizing through structs, to slices and to objects" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#![feature(no_core,lang_items)] #![no_core] #![no_main]
        \\#[lang="pointee_sized"] trait PointeeSized {} #[lang="meta_sized"] trait MetaSized:PointeeSized {} #[lang="sized"] trait Sized:MetaSized {}
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] const fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized {} #[lang="coerce_unsized"] trait CoerceUnsized<T:PointeeSized>:Sized {}
        \\impl<'a,'b:'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a U> for &'b T {}
        \\impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<*const U> for *const T {}
        \\#[lang="phantom_data"] struct Ghost<T:PointeeSized>; impl<T:PointeeSized> Duplicable for *const T {} impl<T:PointeeSized> Duplicable for &T {}
        \\struct Raw<T:PointeeSized>{p:*const T} impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<Raw<U>> for Raw<T> {}
        \\struct Held<T:PointeeSized,A>{tag:A,raw:Raw<T>,owns:Ghost<T>} impl<T:PointeeSized+Unsize<U>,U:PointeeSized,A> CoerceUnsized<Held<U,A>> for Held<T,A> {}
        \\struct Counted<T:PointeeSized>{n:u8,data:T}
        \\trait Get{fn get(&self)->i32;} impl Get for i32{fn get(&self)->i32{*self}}
        \\#[rustc_intrinsic] const fn ptr_metadata<P:PointeeSized,M>(p:*const P)->M;
        \\#[rustc_intrinsic] const fn aggregate_raw_ptr<P,D,M>(d:D,m:M)->P; #[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn vtable_size(p:*const ())->usize; #[rustc_intrinsic] const unsafe fn vtable_align(p:*const ())->usize;
        \\struct Table<T:PointeeSized>{at:*const (),of:Ghost<T>} const fn table(x:&dyn Get)->Table<dyn Get>{ptr_metadata(x as *const dyn Get)}
        \\const fn facts(x:&dyn Get)->usize{unsafe{let p=transmute::<Table<dyn Get>,*const ()>(table(x)); vtable_size(p)*10+vtable_align(p)}}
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
        "fn f()->i32{let a=5i32; let b=37i32; let p:*const dyn Get=aggregate_raw_ptr(&b as *const i32,table(&a)); unsafe{&*p}.get()}",
        "impl Get for [u16;3]{fn get(&self)->i32{0}} fn f()->i32{let a=[1u16,2,3]; facts(&a) as i32-25}",
        "impl Get for [u16;3]{fn get(&self)->i32{0}} const K:usize={let a=[1u16,2,3]; facts(&a)}; fn f()->i32{K as i32-25}",
        "const fn g()->usize{let a=5i32; let p:*const dyn Get=aggregate_raw_ptr(&a as *const i32,table(&a)); facts(unsafe{&*p})} const K:usize=g(); fn f()->i32{K as i32-7}",
        // Only the field of a record names the struct that it points to.
        "struct Two(usize,usize); fn f()->i32{let a=5i32; let r:Raw<Counted<[i32;2]>>=unsafe{transmute(Raw{p:&a as *const i32})}; let w:Raw<Counted<[i32]>>=r; let t:Two=unsafe{transmute(w)}; t.1 as i32+35}",
    }) |case| dispatch.expectProgram(prelude, case, 37) catch |err| {
        debug.print("case {t}: {s}\n", .{ err, case });
        failed += 1;
    };
    try testing.expectEqual(0, failed);
}

test "rust.code pointers and integers behind a pattern" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] const fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized {} #[lang="coerce_unsized"] trait CoerceUnsized<T:PointeeSized>:Sized {}
        \\impl<'a,'b:'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a U> for &'b T {}
        \\impl<T:PointeeSized> Duplicable for *const T {} impl<T:PointeeSized> Duplicable for &T {}
        \\#[rustc_builtin_macro(pattern_type)] macro_rules! refined {($($t:tt)*)=>{}} #[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\struct Solid<T:PointeeSized>{p:refined!(*const T is !null)} struct Boxed<T:PointeeSized>(Solid<T>,()); struct Pos(refined!(u32 is 1..)); enum Maybe<T>{No,Yes(T)}
        \\const fn solid<T>(x:&T)->Boxed<T>{Boxed(Solid{p:unsafe{transmute(x)}},())} const fn many<'a>(x:&'a [i32])->Boxed<[i32]>{Boxed(Solid{p:unsafe{transmute(x)}},())}
        \\const fn see<'a>(b:&'a Boxed<[i32]>)->&'a [i32]{unsafe{&*transmute::<refined!(*const [i32] is !null),*const [i32]>(b.0.p)}}
        \\struct Inner{a:u8,code:i32}
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    for ([_][]const u8{
        "const fn run()->i32{let x=[1,30,7]; let b=many(&x); let s=see(&b); s[1]+s[2]}",
        // A reference to a value with a pattern is one word.
        "const fn same(x:&refined!(u32 is 1..))->&refined!(u32 is 1..){x} const fn run()->i32{let x:Pos=unsafe{transmute(37u32)}; let y=*same(&x.0); unsafe{transmute(y)}}",
        // Both operands of an operator have their types read through the pointer inside a box.
        "#[lang=\"owned_box\"] struct Own<T:PointeeSized>(Solid<T>,()); struct Held{m:Own<[i32;3]>} const fn run()->i32{let mut x=[1,30,7]; let mut h=Held{m:Own(Solid{p:unsafe{transmute(&mut x)}},())}; h.m[1]+=6; h.m[1]+1}",
        "const fn run()->i32{let x=Inner{a:1,code:37}; let b=solid(&x); let c=b; unsafe{(*transmute::<refined!(*const Inner is !null),&Inner>(c.0.p)).code}}",
        "const fn run()->i32{let x:Pos=unsafe{transmute(37u32)}; let m=Maybe::Yes(x); match m{Maybe::Yes(v)=>unsafe{transmute::<Pos,i32>(v)},Maybe::No=>0}}",
        "const fn run()->i32{let m:Maybe<Pos>=unsafe{transmute(0u32)}; match m{Maybe::Yes(_)=>0,Maybe::No=>37}}",
        // A named constant that is a struct has a place, and a transmute reads it there.
        "const P:Pos=unsafe{transmute(37u32)}; const fn run()->i32{unsafe{transmute(P)}}",
        "const fn pass(b:Boxed<[i32]>,n:usize)->Boxed<[i32]>{b} const fn run()->i32{let x=[1,37]; let b=pass(many(&x),2); let m=Maybe::Yes(b); match m{Maybe::Yes(b)=>see(&b)[1],Maybe::No=>0}}",
    }) |case| {
        dispatch.expectSource(
            try std.mem.concat(
                a,
                u8,
                &.{ prelude, case, " const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}}" },
            ),
            37,
        ) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

test "rust.code a niche of sixteen bytes marks the other variants" {
    const prelude =
        \\#[lang="copy"] trait Copy{} #[lang="drop"] trait Drop{fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[rustc_builtin_macro(pattern_type)] macro_rules! refined {($($t:tt)*)=>{}}
        \\struct Pos(refined!(u128 is 1..)); struct Low(refined!(u128 is 0..=0xffff_ffff_ffff_ffff_0000_0000_0000_0000)); struct Neg(refined!(i128 is ..=-1));
        \\enum Maybe<T>{No,Yes(T)} enum Four<T>{A,B,Yes(T),C}
        \\const fn pos(n:u128)->Pos{unsafe{transmute(n)}} const fn plain(x:Pos)->u128{unsafe{transmute(x.0)}}
        \\const fn some(n:u128)->Maybe<Pos>{if n==0{Maybe::No}else{Maybe::Yes(pos(n))}} const fn get(m:Maybe<Pos>)->u128{match m{Maybe::Yes(x)=>plain(x),Maybe::No=>9}}
        \\const fn four(n:i32)->Four<Low>{if n==0{Four::A}else if n==1{Four::B}else if n==2{Four::C}else{Four::Yes(Low(unsafe{transmute(0xffff_ffff_ffff_fffe_ffff_ffff_ffff_ffff_u128)}))}}
        \\const fn which(x:&Four<Low>)->i32{match x{Four::A=>1,Four::B=>2,Four::C=>3,Four::Yes(_)=>4}}
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var failed: usize = 0;
    for ([_][]const u8{
        "const fn run()->i32{let a=get(some(0)); let b=get(some(1<<64)); let c=get(some(27)); (a+(b>>64)+c) as i32}",
        "const fn run()->i32{(which(&four(0))*1000+which(&four(1))*100+which(&four(2))*10+which(&four(3)))-1197}",
        "const fn run()->i32{let n:u128=unsafe{transmute(Maybe::<Pos>::No)}; let a:u128=unsafe{transmute(four(0))}; let c:u128=unsafe{transmute(four(2))}; if n==0&&a==0xffff_ffff_ffff_ffff_0000_0000_0000_0001&&c==0xffff_ffff_ffff_ffff_0000_0000_0000_0004{37}else{0}}",
        "const fn run()->i32{let m:Maybe<Neg>=unsafe{transmute(0i128)}; let k:Maybe<Neg>=unsafe{transmute(-5i128)}; let a=match m{Maybe::No=>30,_=>0}; match k{Maybe::No=>0,Maybe::Yes(_)=>a+7}}",
        "const fn run()->i32{let mut p=(5u8,Maybe::Yes(pos(3))); p.1=Maybe::No; let a=match p.1{Maybe::No=>30,_=>0}; p.1=Maybe::Yes(pos(2)); match p.1{Maybe::Yes(x)=>a+p.0 as i32+plain(x) as i32,_=>0}}",
    }) |case| {
        @import("../programs.zig").expectSource(
            try std.mem.concat(
                arena.allocator(),
                u8,
                &.{ prelude, case, " const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}}" },
            ),
            37,
        ) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

test "rust.code a variant that no value can have needs no tag" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const prelude =
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} enum Void{} ";
    // Before the niche's variants, after them, and between them.
    for ([_][]const u8{
        "enum E{Never(Void),Flag(bool),A,B}",
        "enum E{Flag(bool),A,B,Never(Void)}",
        "enum E{A,Never(Void),Flag(bool),B}",
    }) |e| {
        try @import("../programs.zig").expectSource(
            try std.fmt.allocPrint(arena.allocator(), "{s}{s} {s}", .{
                prelude,
                e,
                "const fn make(v:Void)->E{E::Never(v)} const fn pick(n:i32)->E{if n==0{E::A}else if n==1{E::B}else{E::Flag(n==2)}} const fn digit(e:E)->i32{match e{E::Never(v)=>digit(make(v)),E::A=>1,E::B=>2,E::Flag(true)=>3,E::Flag(false)=>4}} const fn run()->i32{digit(pick(0))*1000+digit(pick(1))*100+digit(pick(2))*10+digit(pick(3))-1197} const K:i32=run(); const F:fn(Void)->E=make; fn f()->i32{let g=F; if K==37 {run()} else {K+1000}}",
            }),
            37,
        );
    }
}

test "rust.code a type may hold a pointer to an array of itself" {
    const prelude =
        "#![no_main] #[lang=\"pointee_sized\"] trait PointeeSized{} #[lang=\"meta_sized\"] trait MetaSized:PointeeSized{} #[lang=\"sized\"] trait Sized:MetaSized{} #[lang=\"copy\"] trait Copy{} impl<T> Copy for &T{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"panic_bounds_check\"] fn bounds(_:usize,_:usize)->!{loop{}} #[rustc_intrinsic] const fn size_of<T>()->usize; const N:usize=2*2-1; trait Has{type X;} ";
    for ([_][]const u8{
        "struct Leaf<'a,V>{n:i32,vals:[V;N],up:[Opt<&'a Leaf<'a,V>>;N]} enum Opt<T>{No,Yes(T)} enum Value<'a>{Num(i32),Map(Opt<&'a Leaf<'a,Value<'a>>>)} fn f()->i32{let l=Leaf{n:20,vals:[Value::Num(17),Value::Num(2),Value::Map(Opt::No)],up:[Opt::No,Opt::No,Opt::No]}; match &Value::Map(Opt::Yes(&l)){Value::Map(Opt::Yes(l))=>match &l.vals[0]{Value::Num(n)=>l.n+*n,_=>1},_=>2}}",
        "struct Tail<T:Has>{n:i32,last:T::X} struct Me<'a>(&'a Tail<Me<'a>>,i32); impl<'a> Has for Me<'a>{type X=[Me<'a>;0];} fn f()->i32{let t=Tail::<Me>{n:21,last:[]}; let m=Me(&t,16); m.0.n+m.1+(size_of::<Me>() as i32)-16}",
    }) |case| try @import("../programs.zig").expectProgram(prelude, case, 37);
}

test "rust.code constants read and write packed fields" {
    const prelude =
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] const fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[repr(C,packed)] struct P{a:u8,n:u32,w:u64} #[repr(C,packed(2))] struct Two{a:u8,n:u64,s:[u16;2]} #[repr(C,packed)] struct Refs<'a>{a:u8,r:&'a i32,s:&'a [i32]}
        \\#[repr(C)] struct Whole{x:u32,y:u32} #[repr(C,packed)] struct Holds{a:u8,w:Whole,o:Maybe<u32>} enum Maybe<T>{No,Yes(T)}
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var failed: usize = 0;
    for ([_][]const u8{
        "const fn run()->i32{let mut p=P{a:1,n:30,w:5}; p.n=p.n+1; p.n as i32+p.w as i32+p.a as i32}",
        "const fn run()->i32{let mut p=Two{a:1,n:30,s:[2,3]}; p.s[1]=4; p.n as i32+p.s[0] as i32+p.s[1] as i32+p.a as i32}",
        "const fn run()->i32{let x=30; let y=[1,7]; let p=Refs{a:1,r:&x,s:&y}; *p.r+p.s[1]}",
        "const fn run()->i32{let mut p=Holds{a:1,w:Whole{x:1,y:2},o:Maybe::No}; p.w=Whole{x:20,y:10}; p.w.y=11; p.o=Maybe::Yes(5); match p.o{Maybe::Yes(n)=>p.w.x as i32+p.w.y as i32+n as i32+p.a as i32,Maybe::No=>0}}",
    }) |case| {
        @import("../programs.zig").expectSource(
            try std.mem.concat(
                arena.allocator(),
                u8,
                &.{ prelude, case, " const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}}" },
            ),
            37,
        ) catch |err| {
            debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

// rustc gives each the same answer.
test "rust.code an integer in a constant holds neither a pointer nor nothing" {
    const programs = @import("../programs.zig");
    const head = programs.items ++
        "#[lang=\"copy\"] trait Copy{} impl Copy for u32{} impl Copy for usize{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] unsafe fn glue<T:PointeeSized>(_:&mut T){} #[lang=\"sync\"] unsafe auto trait Sync{} #[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U; union Maybe{no:(),yes:u32} static X:i32=37; ";
    inline for (.{
        .{ "const K:u32=unsafe{let n:u32=transmute(Maybe{yes:37}); let m=n; m};", null },
        .{ "const K:u32=unsafe{let n:u32=transmute(Maybe{no:()}); 37};", null },
        .{ "const K:u32=unsafe{let n:u32=transmute(Maybe{no:()}); n+1};", "Uninitialized" },
        .{ "const K:u32=unsafe{let n:usize=transmute(&raw const X); 37};", null },
        .{ "const K:u32=unsafe{let n:usize=transmute(&raw const X); (n+1) as u32};", "PointerAsInteger" },
    }) |row| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        errdefer debug.print("{s}\n", .{row[0]});
        if (@as(?[]const u8, row[1])) |fault| {
            var product: @import("../../mono/mod.zig").Product = .{};
            const made = @import("../../compile.zig").singleEdition(
                arena.allocator(),
                head ++ row[0] ++ "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{K as i32}",
                null,
                &product,
                .rust2024,
            );
            if (made) |_| {
                return error.TestUnexpectedResult;
            } else |err| {
                try testing.expectEqualStrings(fault, @errorName(err));
            }
        } else try programs.expectProgram(head, row[0] ++ " fn f()->i32{K as i32}", 37);
    }
}

// The results are the ones of rustc.
test "rust.code the fields of a packed value end where a reference may point" {
    const items =
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] unsafe fn glue<T:PointeeSized>(_:&mut T){} impl<T:PointeeSized> Copy for *mut T{} " ++
        "struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{if (self as *mut D as usize)&7==0{*self.0=*self.0*10+self.1;}}}} " ++
        "#[repr(C,packed)] struct P{a:u8,x:D,y:D} #[repr(C,packed(2))] struct Q(u8,D,(D,u8)); #[repr(C,packed)] struct R{a:u8,x:D,y:D} impl Drop for R{fn drop(&mut self){let l=self.x.0; unsafe{*l=*l*10+7;}}} #[repr(C,packed)] struct G<T>(u8,T); fn f()->i32{let mut n=0; go(&mut n); n} ";
    var rows: @import("../programs.zig").Rows = .{};
    inline for (.{
        .{ "fn go(l:*mut i32){let p=P{a:1,x:D(l,1),y:D(l,2)};}", 12 },
        .{ "fn go(l:*mut i32){let p=Q(1,D(l,1),(D(l,2),3));}", 12 },
        .{ "fn go(l:*mut i32){let p=R{a:1,x:D(l,1),y:D(l,2)};}", 712 },
        .{ "fn go(l:*mut i32){let mut p=G(1,D(l,1)); p.1=D(l,2);}", 12 },
        .{ "fn go(l:*mut i32){let p=P{a:1,x:D(l,1),y:D(l,2)}; let x=p.x; unsafe{*l=3;}}", 312 },
    }) |row| rows.check(@import("../programs.zig").expectSource(items ++ row[0], row[1]));
    try rows.end();
}

// The bound on P says that its sum is U, and the value of U is that sum. The result is the one of rustc.
test "rust.code a projection of an alias takes the alias's value before the bounds it declares" {
    try @import("../programs.zig").expectSource(
        "struct A;struct B;struct C;struct One; trait Plus<R>{type Out;} impl Plus<One> for A{type Out=B;} impl Plus<A> for B{type Out=C;} trait Num{const N:i32;} impl Num for C{const N:i32=37;} " ++
            "trait Size:Sized{type P:Plus<Self,Out=Self::U>;type U;} impl<T> Size for T where T:Plus<One>,<T as Plus<One>>::Out:Plus<T>{type P=<T as Plus<One>>::Out;type U=<Self::P as Plus<T>>::Out;} fn f()->i32{<<A as Size>::U as Num>::N}",
        37,
    );
}

// The results are the ones of rustc.
test "rust.code a constant comes from an impl for a static lifetime" {
    var failed: usize = 0;
    for ([_][]const u8{
        "struct Name<'a>(&'a i32); trait Kind{const K:i32;} impl Kind for Name<'static>{const K:i32=37;} fn kind<T:Kind>()->i32{T::K} fn f()->i32{kind::<Name<'static>>()}",
        "#[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output; extern \"rust-call\" fn call_once(self,a:A)->Self::Output;} trait Give{type G;} impl<B,F:FnOnce(i32)->B> Give for F{type G=B;} trait Same<T>{fn same(&self)->i32;} impl<I:Give<G=T>,T> Same<T> for I{fn same(&self)->i32{37}} trait Show<'a>{} fn call<I:Give>(i:I)->i32{Same::<I::G>::same(&i)} fn none()->&'static dyn for<'a> Show<'a>{loop{}} fn f()->i32{call(|_:i32|none())}",
        "trait Size{const N:i32;} trait Show<'a>{} impl Size for &'static dyn for<'a> Show<'a>{const N:i32=30;} impl Size for for<'a> fn(&'a i32){const N:i32=7;} fn n<T:Size>()->i32{T::N} fn f()->i32{n::<&'static dyn for<'a> Show<'a>>()+n::<for<'a> fn(&'a i32)>()}",
        "struct Name<'a>(&'a i32); trait Read{fn read()->i32;} trait Kind:Read{const K:i32;} impl<T:Kind> Read for T{fn read()->i32{Self::K}} impl Kind for Name<'static>{const K:i32=37;} fn f()->i32{Name::read()}",
    }) |case| @import("../programs.zig").expectSource(case, 37) catch |err| {
        debug.print("case {t}: {s}\n", .{ err, case });
        failed += 1;
    };
    try testing.expectEqual(0, failed);
}

test "rust.code matches constants that hold a pattern type or a raw pointer" {
    const prelude =
        \\#[lang="copy"] trait Copy{} #[lang="drop"] trait Drop{fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="structural_peq"] trait Same{} #[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[rustc_builtin_macro(pattern_type)] macro_rules! refined {($($t:tt)*)=>{}}
        \\struct Inner(refined!(u32 is 1..)); trait Zeroable{type Inner;} impl Zeroable for u32{type Inner=Inner;} struct Nz<T:Zeroable>(T::Inner); struct Fault(Nz<u32>); struct Raw(*const i32,u8);
        \\impl Same for Inner{} impl<T:Zeroable> Same for Nz<T>{} impl Same for Fault{} impl Same for Raw{}
        \\const fn fault(n:u32)->Fault{Fault(Nz(Inner(unsafe{transmute(n)})))} const LOW:Fault=fault(5); const HIGH:Fault=fault(0x80000001); const NULL:Raw=Raw(unsafe{transmute(0usize)},3); const TOP:Raw=Raw(unsafe{transmute(0xffff_ffff_ffff_ffff_usize)},3);
        \\
    ;
    var failed: usize = 0;
    inline for (.{
        .{
            "fn g(x:&Fault)->i32{match *x{LOW=>1,HIGH=>2,_=>3}} fn f()->i32{g(&fault(5))*100+g(&fault(0x80000001))*10+g(&fault(1))}",
            123,
        },
        .{
            "fn g(x:&Raw)->i32{match *x{NULL=>1,TOP=>2,_=>3}} fn f()->i32{let n=1; g(&NULL)*1000+g(&TOP)*100+g(&Raw(&n,3))*10+g(&Raw(unsafe{transmute(0usize)},4))}",
            1233,
        },
    }) |row| @import("../programs.zig").expectSource(prelude ++ row[0], row[1]) catch |err| {
        debug.print("case {t}: {s}\n", .{ err, row[0] });
        failed += 1;
    };
    try testing.expectEqual(0, failed);
}

test "rust.code matches a constant that has strings among its parts" {
    const prelude =
        \\#[lang="copy"] trait Copy{} #[lang="drop"] trait Drop{fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T:?Sized>(_: &mut T) {} #[lang="structural_peq"] trait Same{} #[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[lang="eq"] trait Eq<R:?Sized=Self>{fn eq(&self,o:&R)->bool;} impl Eq for str{fn eq(&self,o:&str)->bool{let a:&[u8]=unsafe{transmute(self)}; let b:&[u8]=unsafe{transmute(o)}; match (a,b){([x,y],[z,w])=>*x==*z&&*y==*w,([],[])=>true,_=>false}}}
        \\enum Source<'a>{Atom(u8,&'a str),Held(i32)} struct Mime<'a>{s:Source<'a>,n:usize} impl Same for Source<'_>{} impl Same for Mime<'_>{} 
        \\const A:Mime<'static>=Mime{s:Source::Atom(1,"ab"),n:2}; const B:Mime<'static>=Mime{s:Source::Atom(1,"cd"),n:2}; const E:Mime<'static>=Mime{s:Source::Atom(1,""),n:2}; const L:&[&str]=&["ab","cd"];
        \\const fn m<'a>(w:&'a str,n:usize)->Mime<'a>{Mime{s:Source::Atom(1,w),n}}
        \\
    ;
    var failed: usize = 0;
    inline for (.{
        .{
            "fn g(x:&Mime)->i32{match *x{A=>1,B=>2,E=>3,_=>4}} fn f()->i32{g(&m(\"ab\",2))*10000+g(&m(\"cd\",2))*1000+g(&m(\"\",2))*100+g(&m(\"ab\",3))*10+g(&Mime{s:Source::Held(1),n:2})}",
            12344,
        },
        .{
            "fn g(x:&[&str])->i32{match x{L=>1,_=>2}} fn f()->i32{g(&[\"ab\",\"cd\"])*100+g(&[\"ab\",\"ce\"])*10+g(&[\"ab\"])}",
            122,
        },
    }) |row| @import("../programs.zig").expectSource(prelude ++ row[0], row[1]) catch |err| {
        debug.print("case {t}: {s}\n", .{ err, row[0] });
        failed += 1;
    };
    try testing.expectEqual(0, failed);
}

test "rust.code the opaque type of an alias is what its defining items give it" {
    const prelude =
        "#![no_main] #[lang=\"pointee_sized\"] trait PointeeSized{} #[lang=\"meta_sized\"] trait MetaSized:PointeeSized{} #[lang=\"sized\"] trait Sized:MetaSized{} #[lang=\"copy\"] trait Copy{} impl<T> Copy for &T{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} " ++
        "#[rustc_builtin_macro(define_opaque)] macro define_opaque($t:tt){} #[rustc_intrinsic] const fn size_of<T>()->usize; trait Has{fn size(&self)->i32;} impl<T> Has for T{fn size(&self)->i32{size_of::<T>() as i32}} trait Get{fn get(&self)->i32;} impl Get for i32{fn get(&self)->i32{*self}} impl Get for &i32{fn get(&self)->i32{**self}} ";
    for ([_][]const u8{
        "type L=impl Get; #[define_opaque(L)] fn m()->L{37i32} fn f()->i32{m().get()}",
        "type L<'a>=impl Get; #[define_opaque(L)] fn m(x:&i32)->L<'_>{x} fn f()->i32{m(&37).get()}",
        // The function's parameters are the alias's in another order.
        "struct P<A,B>(A,[B;2]); type L<A,B>=impl Has; #[define_opaque(L)] fn m<T,U:Copy>(t:T,u:[U;2])->L<U,T>{P(t,u)} fn f()->i32{let x:L<u8,[u8;35]>=m([0u8;35],[1u8,2]); x.size()}",
        // Another item than the one that defines it holds it.
        "type L=impl Get; struct Hold{n:i32,l:L} fn f()->i32{let h=Hold{n:30,l:m()}; h.n+h.l.get()} #[define_opaque(L)] fn m()->L{7i32}",
        "type L=impl Get; #[define_opaque(L)] fn m()->L{30i32} #[define_opaque(L)] fn k()->L{7i32} fn f()->i32{m().get()+k().get()}",
        "type L=impl Get; #[define_opaque(L)] const C:L=37i32; fn f()->i32{C.get()}",
    }) |case| try @import("../programs.zig").expectProgram(prelude, case, 37);
    // Two values of different types have no common layout.
    try testing.expectError(
        error.GapOpaqueInstantiation,
        @import("../programs.zig").expectProgram(
            prelude,
            "type L=impl Has; #[define_opaque(L)] fn m()->L{1u8} #[define_opaque(L)] fn k()->L{1u16} fn f()->i32{m().size()+k().size()}",
            0,
        ),
    );
}

test "rust.code a written cast adjusts its operand once" {
    var rows: @import("../programs.zig").Rows = .{};
    const items =
        "#[lang=\"copy\"] trait Copy {} #[lang=\"unsize\"] trait Unsize<T:?Sized> {} impl<T:?Sized> Copy for &T {} " ++
        "trait Show{fn show(&self)->i32;} impl Show for i32{fn show(&self)->i32{*self}} ";
    inline for (.{
        "fn wide(x:&[i32;2])->&[i32]{x as &[i32]} fn f()->i32{match wide(&[30,7]){[a,b]=>*a+*b,_=>0}}",
        "fn wide(x:&mut [i32;2])->&mut [i32]{x as &mut [i32]} fn f()->i32{match wide(&mut [30,7]){[a,b]=>*a+*b,_=>0}}",
        "fn wide(x:&i32)->&dyn Show{x as &dyn Show} fn f()->i32{wide(&37).show()}",
        // The target is known only after the cast, or is the type of the value.
        "fn f()->i32{let x=&37; let y=x as _; let z:&i32=y; *z}",
        // The two lifetimes need not agree, also inside a tuple.
        "fn pair<'a>(x:(&'a i32,i32))->(&'a i32,i32){x as (&i32,i32)} fn f()->i32{let p=pair((&30,7)); *p.0+p.1}",
    }) |row| rows.check(@import("../programs.zig").expectSource(items ++ row, 37));
    try rows.end();
}

test "rust.code a comparison as an index fills the register that a failed check passes on" {
    const items = "#[lang=\"panic_bounds_check\"] fn failed(i:usize,_:usize)->!{while i<9 {} loop{}} ";
    try @import("../programs.zig").expectSource(
        items ++ "fn at(b:u16,a:[i32;2])->i32{a[(b==1) as usize]} fn f()->i32{at(1,[5,30])+at(2,[7,5])}",
        37,
    );
}

test "rust.code a whole and copies of its parts are bound together" {
    var rows: @import("../programs.zig").Rows = .{};
    const items =
        "#[lang=\"copy\"] trait Copy {} #[lang=\"panic_bounds_check\"] fn bounds(i:usize,n:usize)->!{loop{}} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] unsafe fn glue<T:?Sized>(_:&mut T){} impl<T:?Sized> Copy for *mut T{} " ++
        "struct C([i32;3]); struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} enum O{A(D,i32),B} ";
    inline for (.{
        "fn f()->i32{let x@C([_,a,b])=C([1,2,4]); let C([p,q,r])=x; p+q*a+b*r+q*b+r*2}",
        "fn whole(x@C([a,_,b]):C)->i32{let C([p,q,r])=x; a*10+b+p+q+r} fn f()->i32{whole(C([2,3,6]))}",
        // The part was copied before the reference changed it.
        "fn f()->i32{let mut v=C([3,4,5]); let ref mut x@C([a,..])=v; x.0=[34,0,0]; a+v.0[0]}",
        // The guard sees both, and the value ends once.
        "fn go(l:*mut i32,o:O)->i32{match o{w@O::A(_,n) if n>7=>{let k=w; n},O::A(_,n)=>n*2,O::B=>0}} fn f()->i32{let mut n=0; let a=go(&mut n,O::A(D(&mut n,2),8)); let b=go(&mut n,O::A(D(&mut n,1),4)); a+b+n}",
    }) |row| rows.check(@import("../programs.zig").expectSource(items ++ row, 37));
    try rows.end();
}

test "rust.code a float literal beyond its type is infinity" {
    var rows: @import("../programs.zig").Rows = .{};
    const items =
        "#[lang=\"neg\"] trait Neg{type Output; fn neg(self)->Self::Output;} fn is(b:bool)->i32{if b{37}else{0}} ";
    inline for (.{
        // While compiling: x86-64 compares two f16 with a routine of the library, which a row does not have.
        "const B:bool={let m=1e+16; let x:f16=65504.0; x<m}; fn f()->i32{is(B)}",
        "fn f()->i32{let m=1e39_f32; let x:f32=3.4e38; is(x<m && m==m+x)}",
        "fn f()->i32{let m=1e400_f64; let x:f64=1.7e308; is(x<m && m==m+x)}",
    }) |row| rows.check(@import("../programs.zig").expectSource(items ++ row, 37));
    try rows.end();
}

test "rust.code a number written in a cast has the bits of the target" {
    try @import("../programs.zig").expectSource(
        "fn f()->i32{let a=0xff_0000_0025 as u64; let b=0x25 as char; if (a>>32) as i32==255 && b as i32==37 {a as i32}else{0}}",
        37,
    );
}
