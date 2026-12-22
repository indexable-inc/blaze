test "rust.code an assignment inside another value ends the old one first" {
    const prefix = "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} struct R(*mut i32,i32); impl Drop for R{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1}}} struct W<T>{a:T,b:i32} struct G<T>{a:T} impl<T> Drop for G<T>{fn drop(&mut self){}} ";
    inline for (.{
        // Behind a reference, then the owner.
        .{ "fn put<T>(x:&mut T,y:T){*x=y} fn g(n:*mut i32){let mut x=R(n,1); put(&mut x,R(n,2));}", 12 },
        .{ "fn put<T>(x:&mut W<T>,y:T){x.a=y} fn g(n:*mut i32){let mut x=W{a:R(n,1),b:0}; put(&mut x,R(n,2));}", 12 },
        // In a value with a destructor.
        .{ "fn g(n:*mut i32){let mut x=G{a:R(n,1)}; x.a=R(n,2);}", 12 },
        // Moved out first, so there is nothing to end.
        .{ "fn g(n:*mut i32){let mut x=W{a:R(n,1),b:0}; let y=x.a; x.a=R(n,2);}", 12 },
        .{ "fn take<T>(x:W<T>)->T{x.a} fn g(n:*mut i32){let y=take(W{a:R(n,3),b:0}); R(n,4);}", 43 },
    }) |row| try @import("../programs.zig").expectSource(prefix ++ row[0] ++ " fn f()->i32{let mut n=0; g(&raw mut n); n}", row[1]);
}

test "rust.code patterns with alternatives, nested bindings and slice rests run" {
    const prefix = "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} enum O{A(i32),B(i32),C} ";
    inline for (.{
        .{ "fn g(x:O)->i32{match x{O::A(y)|O::B(y)=>y,O::C=>5}} fn f()->i32{g(O::A(100))+g(O::B(20))+g(O::C)}", 125 },
        .{ "fn g(x:i32,y:i32)->i32{match (x,y){(1,z)|(z,1)=>z,_=>0}} fn f()->i32{g(1,40)+g(2,1)+g(3,3)}", 42 },
        .{ "fn g(x:i32)->i32{match x{-5..=-2=>1,-1=>2,y@(3|4)=>y*10,_=>0}} fn f()->i32{g(-5)+g(-1)+g(4)+g(-6)}", 43 },
        .{ "fn g(x:&[i32])->i32{match x{[a,m@..,b]=>*a+*b+g(m),[a]=>*a*100,[]=>0}} fn f()->i32{g(&[1,2,3,4,5])}", 312 },
    }) |row| try @import("../programs.zig").expectSource(prefix ++ row[0], row[1]);
}
