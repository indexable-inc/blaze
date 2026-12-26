const std = @import("std");

test "rust.code an assignment inside another value ends the old one first" {
    var rows: @import("../programs.zig").Rows = .{};
    const prefix =
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} struct R(*mut i32,i32); impl Drop for R{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1}}} struct W<T>{a:T,b:i32} struct G<T>{a:T} impl<T> Drop for G<T>{fn drop(&mut self){}} ";
    inline for (.{
        // Behind a reference, then the owner.
        .{ "fn put<T>(x:&mut T,y:T){*x=y} fn g(n:*mut i32){let mut x=R(n,1); put(&mut x,R(n,2));}", 12 },
        .{ "fn put<T>(x:&mut W<T>,y:T){x.a=y} fn g(n:*mut i32){let mut x=W{a:R(n,1),b:0}; put(&mut x,R(n,2));}", 12 },
        // In a value with a destructor.
        .{ "fn g(n:*mut i32){let mut x=G{a:R(n,1)}; x.a=R(n,2);}", 12 },
        // Moved out first, so there is nothing to end.
        .{ "fn g(n:*mut i32){let mut x=W{a:R(n,1),b:0}; let y=x.a; x.a=R(n,2);}", 12 },
        .{ "fn take<T>(x:W<T>)->T{x.a} fn g(n:*mut i32){let y=take(W{a:R(n,3),b:0}); R(n,4);}", 43 },
    }) |row| {
        rows.check(@import("../programs.zig").expectSource(
            prefix ++ row[0] ++ " fn f()->i32{let mut n=0; g(&raw mut n); n}",
            row[1],
        ));
    }
    try rows.end();
}

test "rust.code patterns with alternatives, nested bindings and slice rests run" {
    var rows: @import("../programs.zig").Rows = .{};
    const prefix =
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} #[lang=\"panic_bounds_check\"] fn bounds(_:usize,_:usize)->!{loop{}} enum O{A(i32),B(i32),C} ";
    inline for (.{
        .{ "fn g(x:O)->i32{match x{O::A(y)|O::B(y)=>y,O::C=>5}} fn f()->i32{g(O::A(100))+g(O::B(20))+g(O::C)}", 125 },
        .{ "fn g(x:i32,y:i32)->i32{match (x,y){(1,z)|(z,1)=>z,_=>0}} fn f()->i32{g(1,40)+g(2,1)+g(3,3)}", 42 },
        .{ "fn g(x:i32)->i32{match x{-5..=-2=>1,-1=>2,y@(3|4)=>y*10,_=>0}} fn f()->i32{g(-5)+g(-1)+g(4)+g(-6)}", 43 },
        .{
            "#[allow(overflowing_literals)] fn g(x:u8)->i32{match x{0..=257=>1,_=>2}} fn f()->i32{g(0)*100+g(1)*10+g(2)}",
            112,
        },
        .{
            "#[allow(overflowing_literals)] fn g<const N:u8>(x:u8)->i32{match x{const{N}..=261=>1,_=>2}} fn f()->i32{g::<5>(5)*10+g::<6>(5)}",
            12,
        },
        // The value of the block after `else` is a `!` that an arm moves there.
        .{
            "enum R<T>{Yes(T),No(i32)} fn g(x:O)->i32{let O::A(y)=x else {match R::No(7) {R::Yes(v)=>v,R::No(n)=>return n}}; y} fn f()->i32{g(O::A(30))+g(O::C)}",
            37,
        },
        .{ "fn g(x:&[i32])->i32{match x{[a,m@..,b]=>*a+*b+g(m),[a]=>*a*100,[]=>0}} fn f()->i32{g(&[1,2,3,4,5])}", 312 },
        // Part of an array is a shorter array.
        .{ "fn f()->i32{let x=[1,2,3,4,5]; let [a,m@..,b]=&x; *a+*b*10+m[1]*100+m[2]*1000}", 4351 },
        .{ "fn f()->i32{let [_,m@..]=[1,2,3]; m[0]*10+m[1]}", 23 },
        .{ "fn f()->i32{let x=[[1,2,3],[4,5,6]]; let [_,[_,m@..]]=&x; m[0]*10+m[1]}", 56 },
        .{ "fn f()->i32{let mut x=[1,2,3]; let [_,m@..]=&mut x; m[1]=7; x[1]*10+x[2]}", 27 },
    }) |row| rows.check(@import("../programs.zig").expectSource(prefix ++ row[0], row[1]));
    try rows.end();
}

test "rust.code the offset of a nested field, of a variant's field and in a union" {
    var rows: @import("../programs.zig").Rows = .{};
    const prefix =
        "#![feature(no_core,lang_items,offset_of_enum)] #![no_core] #![no_main] #[lang=\"pointee_sized\"] pub trait PointeeSized {} #[lang=\"meta_sized\"] pub trait MetaSized: PointeeSized {} #[lang=\"sized\"] pub trait Sized: MetaSized {} " ++
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} #[rustc_intrinsic] #[lang=\"offset_of\"] const fn offset_of<T:PointeeSized>(variant:u32,field:u32)->usize; ";
    inline for (.{
        .{
            "#[repr(C)] struct B{x:u16,y:i64} #[repr(C)] struct R{a:u8,b:B} fn f()->i32{(builtin # offset_of(R,b.y)) as i32}",
            16,
        },
        .{
            "#[repr(C)] struct R<T>(u8,T); fn g<T>()->usize{const{builtin # offset_of(R<T>,1)}} fn f()->i32{(g::<u8>()*100+g::<i64>()) as i32}",
            108,
        },
        .{ "enum O<T>{N(u8),S(u8,T)} fn f()->i32{(builtin # offset_of(O<i64>,S.1)) as i32}", 8 },
        .{ "union U{a:u8,b:i64} #[repr(C)] struct R{a:u8,u:U} fn f()->i32{(builtin # offset_of(R,u.a)) as i32}", 8 },
    }) |row| rows.check(@import("../programs.zig").expectProgram(prefix, row[0], row[1]));
    try rows.end();
}

test "rust.code closures over parts of a place run" {
    var rows: @import("../programs.zig").Rows = .{};
    const prefix =
        "#[lang=\"drop\"] trait Dispose {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} struct V{a:i32,b:(i32,i32)} fn once<F:FnOnce()->i32>(f:F)->i32{f()} #[lang=\"unsize\"] trait Unsize<T:PointeeSized>:PointeeSized{} #[lang=\"coerce_unsized\"] trait CoerceUnsized<T:PointeeSized>{} ";
    const mono = @import("../../mono/mod.zig");
    const callable = mono.closure_fixture[0..comptime std.mem.indexOf(
        u8,
        mono.closure_fixture,
        "#[unsafe(no_mangle)]",
    ).?];
    inline for (.{
        .{
            "fn g(s:&mut V)->i32{let mut k=||{s.b.1+=s.a; s.b.0}; k()+k()} fn f()->i32{let mut v=V{a:3,b:(10,1)}; let r=g(&mut v); r+v.b.1}",
            27,
        },
        .{ "fn g(s:&V)->i32{let k=||{let h=||s.a*s.b.1; h()+s.b.0}; k()} fn f()->i32{g(&V{a:3,b:(10,4)})}", 22 },
        .{ "fn g(s:&V)->i32{once(move||s.a+once(||s.b.1))} fn f()->i32{g(&V{a:3,b:(10,4)})}", 7 },
        // A callable field behind a reference, and an unsized field behind one.
        .{
            "struct X<F>{n:i32,f:F} impl<F:FnMut(i32)->i32> X<F>{fn go(&mut self)->i32{let mut k=|a|(self.f)(a); k(3)+k(4)+self.n}} fn f()->i32{let mut t=1; X{n:10,f:|a:i32|{t+=a;t}}.go()}",
            22,
        },
        .{
            "trait L{fn at(&self,i:usize)->i32;} impl L for [i32]{fn at(&self,i:usize)->i32{if i==0{5}else{6}}} struct P<T:?Sized>{a:usize,d:T} fn g(s:&mut P<[i32]>)->i32{once(||s.d.at(s.a))} fn f()->i32{let mut p=P{a:1,d:[1,2]}; g(&mut p)}",
            6,
        },
        // itertools' `format_with`: a closure is given another as a trait object whose argument is one too.
        .{
            "trait Show{fn show(&self,x:&mut i32)->i32;} impl Show for i32{fn show(&self,x:&mut i32)->i32{*x+=*self;*x}} struct W<F>{f:F} trait G{fn go(self,x:&mut i32)->i32;} " ++
                "impl<F:FnMut(i32,&mut dyn FnMut(&dyn Show)->i32)->i32> G for W<F>{fn go(self,x:&mut i32)->i32{let mut f=self.f; let a=f(3,&mut |d:&dyn Show|d.show(x)); let mut r=|e:i32|f(e,&mut |d:&dyn Show|d.show(x)); a+r(28)}} " ++
                "fn f()->i32{let mut x=0; W{f:|e:i32,g:&mut dyn FnMut(&dyn Show)->i32|g(&e)}.go(&mut x)+3}",
            37,
        },
        // A comparison picks the element, of an array in a record and of one made in place.
        .{
            "#[lang=\"panic_bounds_check\"] fn bounds(_:usize,_:usize)->!{loop{}} struct D{p:[i32;2]} impl D{fn at(&self,n:usize)->i32{self.p[(n>=32) as usize]}} fn pick(n:i32)->i32{[n*2,9][(n*2>9) as usize]} fn f()->i32{let d=D{p:[4,8]}; d.at(3)+d.at(40)+pick(8)+pick(8)+pick(3)+1}",
            37,
        },
        // tracing-core reads the bits of a named constant whose niche is taken by None.
        .{
            "#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U; #[repr(usize)] enum L{A=0,B=32} struct W(L); enum O{Some(W),None} #[repr(transparent)] struct F(O); impl F{const OFF:F=F(O::None); const N:usize=unsafe{transmute(F::OFF)}; const B:usize=unsafe{transmute(L::B)};} fn f()->i32{let _=O::Some(W(L::A)); F::N as i32+F::B as i32+6}",
            37,
        },
        // One slice is used whole, through its methods and by index.
        .{
            "#[lang=\"panic_bounds_check\"] fn bounds(_:usize,_:usize)->!{loop{}} trait L{fn n(&self)->i32;} impl L for [i32]{fn n(&self)->i32{2}} fn h(a:&[i32],b:&[i32])->i32{a[0]+b[1]} fn g(s:&[i32],p:i32)->i32{let k=|i:usize|if s[i]!=p{s.n()}else{h(s,s)}; k(0)*10+k(1)} fn f()->i32{g(&[3,4],4)}",
            27,
        },
        // A written cast to a reference converts its value once.
        .{
            "fn n(s:&[i32])->i32{match s{[a,m@..]=>*a+n(m)*10,[]=>0}} fn g(s:&[i32;3])->i32{n(s as &[i32])} fn h(s:&mut [i32;2])->i32{n(s as &mut [i32])} fn f()->i32{g(&[1,2,3])+h(&mut [4,5])*1000}",
            54321,
        },
        // Each closure has constants of its own.
        .{
            "#[lang=\"panic_bounds_check\"] fn bounds(_:usize,_:usize)->!{loop{}} fn f()->i32{let g=|i:usize|->i32{let r:&'static i32=&[3,5][i]; *r}; let h=||->i32{let r:&'static (i32,)=&(7,); r.0}; g(1)*10+h()}",
            57,
        },
    }) |row| rows.check(@import("../programs.zig").expectProgram(callable, prefix ++ row[0], row[1]));
    try rows.end();
}

test "rust.code borrowed constants, struct updates and repeated constants run" {
    var rows: @import("../programs.zig").Rows = .{};
    const prefix =
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} #[lang=\"panic_bounds_check\"] fn bounds(_:usize,_:usize)->!{loop{}} struct W(i32); enum E{A,B(i32),C{x:W}} ";
    inline for (.{
        .{
            "fn g()->&'static [E;3]{&[E::A,E::B(3),E::C{x:W(-1)}]} fn v(e:&E)->i32{match e{E::A=>10,E::B(n)=>*n,E::C{x}=>x.0}} fn f()->i32{let [a,b,c]=g(); v(a)+v(b)+v(c)}",
            12,
        },
        .{
            "struct P{a:W,b:W,c:i32} fn g(p:P)->P{P{b:W(5),..p}} fn f()->i32{let p=g(P{a:W(1),b:W(20),c:300}); p.a.0+p.b.0+p.c}",
            306,
        },
        .{ "fn f()->i32{const N:W=W(4); let [a,_,c]=[N;3]; a.0+c.0}", 8 },
        .{
            "struct P{a:[i32;3],b:W} fn g(i:usize)->&'static i32{const N:P=P{a:[1,2,4],b:W(8)}; &N.a[i]} fn h()->&'static W{const N:P=P{a:[1,2,4],b:W(8)}; &N.b} fn f()->i32{*g(0)*100+*g(2)*10+h().0}",
            148,
        },
        .{ "fn g(i:usize)->&'static i32{&[3,5][i]} fn f()->i32{*g(0)*10+*g(1)}", 35 },
        .{
            "struct P{a:i32,b:i32} fn g()->&'static P{const N:P=P{a:1,b:2}; &P{a:N.b+40,..N}} fn f()->i32{let p=g(); p.a*10+p.b}",
            422,
        },
        .{
            "fn g()->&'static (i32,i32,bool){const N:i32=-7; &(N/2,-N%4,N<2)} fn f()->i32{let r=g(); if r.2{r.0*10+r.1}else{0}}",
            -27,
        },
        // The statements run once for each borrow.
        .{
            "fn g(n:&mut i32)->&'static i32{&{*n+=1; 40}} fn f()->i32{let mut n=0; let a=*g(&mut n)+*g(&mut n); a+n}",
            82,
        },
        .{
            "enum O{N,S(i32,W)} fn g()->&'static i32{const N:O=O::S(3,W(4)); match N{O::S(_,ref w)=>&w.0,O::N=>&9}} fn h()->&'static i32{let (ref a,b)=(5,6); a} fn f()->i32{*g()*10+*h()}",
            45,
        },
        .{
            "impl Drop for W{fn drop(&mut self){}} enum O{N,S(W)} const N:O=if true{O::N}else{O::N}; fn g()->&'static O{&N} fn f()->i32{match g(){O::N=>7,O::S(w)=>w.0}}",
            7,
        },
        .{ "impl W{fn n(&self)->&i32{&self.0}} fn g()->&'static i32{W(6).n()} fn f()->i32{*g()}", 6 },
    }) |row| rows.check(@import("../programs.zig").expectSource(prefix ++ row[0], row[1]));
    try rows.end();
}

// The shared form of each operator gives the first half and the mutable one the second, so the result says which ran.
test "rust.code a place that is borrowed to change it is reached mutably all the way down" {
    var rows: @import("../programs.zig").Rows = .{};
    const prefix =
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} #[lang=\"deref\"] trait Deref{#[lang=\"deref_target\"] type Target:?Sized; fn deref(&self)->&Self::Target;} #[lang=\"deref_mut\"] trait DerefMut:Deref{fn deref_mut(&mut self)->&mut Self::Target;} " ++
        "#[lang=\"index\"] trait Index<I>{type Output:?Sized; fn index(&self,i:I)->&Self::Output;} #[lang=\"index_mut\"] trait IndexMut<I>:Index<I>{fn index_mut(&mut self,i:I)->&mut Self::Output;} " ++
        "struct N(i32); impl N{fn set(&mut self,n:i32){self.0=n;} fn get(&self)->i32{self.0}} struct H{n:N} " ++
        "struct V<T>(T,T); impl<T> Index<usize> for V<T>{type Output=T; fn index(&self,_:usize)->&T{&self.0}} impl<T> IndexMut<usize> for V<T>{fn index_mut(&mut self,_:usize)->&mut T{&mut self.1}} " ++
        "struct P<T>(T,T); impl<T> Deref for P<T>{type Target=T; fn deref(&self)->&T{&self.0}} impl<T> DerefMut for P<T>{fn deref_mut(&mut self)->&mut T{&mut self.1}} ";
    inline for (.{
        .{ "fn f()->i32{let mut v=V(N(1),N(2)); v[0].set(5); v.0.0*10+v.1.0}", 15 },
        .{ "fn f()->i32{let v=V(N(1),N(2)); v[0].get()}", 1 },
        .{ "fn f()->i32{let mut p=P(N(1),N(2)); (*p).set(5); p.0.0*10+p.1.0}", 15 },
        .{ "fn f()->i32{let mut p=P(N(1),N(2)); p.set(5); p.0.0*10+p.1.0}", 15 },
        .{ "fn f()->i32{let mut p=P(H{n:N(1)},H{n:N(2)}); p.n.set(5); p.0.n.0*10+p.1.n.0}", 15 },
        .{
            "fn f()->i32{let mut p=P(V(N(1),N(2)),V(N(3),N(4))); p[0].set(5); p.0.0.0*1000+p.0.1.0*100+p.1.0.0*10+p.1.1.0}",
            1235,
        },
        // The index is only read.
        .{ "fn f()->i32{let w=V(0,1); let mut v=V(N(1),N(2)); v[w[0]].set(5); v.0.0*10+v.1.0}", 15 },
        // The result of `index_mut` is what the body owes, though the check began with `index`.
        .{ "fn f()->i32{let mut a=N(1); let mut b=N(2); {let mut v=V(&mut a,&mut b); v[0].set(5);} a.0*10+b.0}", 15 },
        .{
            "fn g(n:&mut N){n.set(5);} fn f()->i32{let mut a=N(1); let mut b=N(2); {let mut p=P(&mut a,&mut b); g(*p);} a.0*10+b.0}",
            15,
        },
        .{
            "fn g(n:&mut N){n.set(5);} struct R<'a>{n:&'a mut N} fn f()->i32{let mut a=N(1); let mut b=N(2); {let mut p=P(R{n:&mut a},R{n:&mut b}); g(p.n);} a.0*10+b.0}",
            15,
        },
        // A reborrow, a pattern and a call borrow a place as a method does.
        .{
            "fn f()->i32{let mut p=P(H{n:N(1)},H{n:N(2)}); match *p{H{n:ref mut n}=>n.set(5)} let H{n:ref m}=*p; p.1.n.0*10+m.0}",
            51,
        },
        .{
            "#[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output; extern \"rust-call\" fn call_once(self,a:A)->Self::Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A:Tu>:FnOnce<A>{extern \"rust-call\" fn call_mut(&mut self,a:A)->Self::Output;} " ++
                "impl FnOnce<(i32,)> for N{type Output=(); extern \"rust-call\" fn call_once(mut self,a:(i32,)){self.0+=a.0;}} impl FnMut<(i32,)> for N{extern \"rust-call\" fn call_mut(&mut self,a:(i32,)){self.0+=a.0;}} fn f()->i32{let mut p=P(N(1),N(2)); p(5); p.0.0*10+p.1.0}",
            17,
        },
    }) |row| rows.check(@import("../programs.zig").expectSource(prefix ++ row[0], row[1]));
    try rows.end();
}
