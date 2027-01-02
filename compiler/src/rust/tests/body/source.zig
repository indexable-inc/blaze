const std = @import("std");
const ty = @import("../../types/ty.zig");
const rust = @import("../../mod.zig");
const Symbols = @import("../../symbols.zig").Symbols;
const typed = @import("../../body/typed.zig");
const lower = @import("../../body/lower/mod.zig").lower;
const check = @import("../../body/check/mod.zig").check;
const Rows = @import("../programs.zig").Rows;
const mem = std.mem;
const testing = std.testing;

test "rust.body source to erased columns and rustc UI codes" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f() {}", null },
        .{ "static TABLE:[u64;WIDTH*2]=[0,1,2,3]; const WIDTH:usize=2;", null },
        .{ "const DATA:([u8;N],bool)=([1,2],true); const N:usize=2;", null },
        .{ "const DATA:[u8;N]=[1,2,3]; const N:usize=2;", .mismatched_types },
        .{ "fn f(x:bool,a:&[u8],b:&[u8;2]){let _=loop{if x{break a}break b};}", null },
        .{ "fn f(x:bool,a:&[u8;2],b:&[u8]){let _=loop{if x{break a}break b};}", .mismatched_types },
        .{ "fn f(x:bool)->u8{let g=loop{if x{break a}break b};g()}fn a()->u8{1}fn b()->u8{2}", .mismatched_types },
        .{ "fn f(x:bool)->u8{let g='k:{if x{break 'k a}b};g()}fn a()->u8{1}fn b()->u8{2}", .mismatched_types },
        .{ "fn f(x:bool){let _=loop{if x{break}break 3u8};}", .mismatched_types },
        .{ "fn f(){let unknown;}", .type_annotations_needed },
        .{ "fn f(){let empty=[];}", .type_annotations_needed },
        .{ "fn f()->fn(&u8)->u8{|x|*x}", null },
        .{ "fn f()->fn(&u8)->u8{|x:&u8|->u8{*x}}", null },
        .{ "fn f()->fn(&u8)->&u8{|x:&u8|->&u8{x}}", null },
        .{ "fn f()->fn(&u8)->u8{|_:&u16|0}", .mismatched_types },
        .{ "fn f()->for<'a> fn(&'a u8)->&'a u8{|x|x}", null },
        .{ "fn f()->bool{||true}", .mismatched_types },
        .{ "fn f(x:bool,a:*const u8,b:*mut u8){let _=if x{b}else{a};}", null },
        .{ "fn f(x:bool,a:*const u8,b:&u8){let _=if x{b}else{a};}", null },
        .{ "fn f(x:bool,a:*mut u8,b:&u8){let _=if x{a}else{b};}", .mismatched_types },
        .{ "fn f(x:&[u8;5])->*const [u8]{x as _}", null },
        .{ "fn f(x:*mut [u8;5])->*const [u8]{x as *const [u8]}", null },
        .{ "fn f(x:&[u8;2])->&[u8]{x as &[u8]}", null },
        .{ "fn f(x:&[u8;2])->*const u8{x as &_ as *const u8}", null },
        .{ "fn f(x:&[u8;2])->*const u16{x as &_ as *const u16}", .invalid_cast },
        .{ "fn f(x:&mut u8)->&u8{x as &u8}", null },
        .{ "fn f(x:&u8)->&u16{x as &u16}", .non_primitive_cast },
        .{ "fn f(x:&u8)->&mut u8{x as &mut u8}", .non_primitive_cast },
        .{ "fn f(x:&u8)->usize{x as usize}", .invalid_cast },
        .{ "fn f(x:&u8)->*mut u8{x as *mut u8}", .invalid_cast },
        .{ "fn f(x:&u8)->*const i8{x as *const i8}", .invalid_cast },
        .{ "fn f()->u64{read(*b\"ABC\\0DEFG\")} fn read(x:[u8;8])->u64{0}", null },
        .{ "fn f(x:*const u8)->*const [u8]{x as _}", .thin_to_wide },
        .{ "fn f(x:[u8;2]){let [a]=x;}", .array_pattern_length },
        .{ "fn f(x:[u8;2]){let [a,b,c,..]=x;}", .array_pattern_minimum },
        .{ "fn f(x:u8){let [a]=x;}", .expected_sequence },
        // A pattern without a rest says how long an array of unknown length is.
        .{ "fn f()->u8{let [a,b]=some();a+b} fn some<const N:usize>()->[u8;N]{loop{}}", null },
        .{ "fn f(){let [a,b]=same([1u8;3]);} fn same<const N:usize>(x:[u8;N])->[u8;N]{x}", .array_pattern_length },
        .{ "fn f(){let [a,..]:[u8;_]=some();} fn some<const N:usize>()->[u8;N]{loop{}}", .array_pattern_open },
        // `O::N::<T>` and `O::<T>::N` both give the arguments of the enum.
        .{
            "fn f(x:O<u8>)->bool{match x{O::N::<u8> =>true,O::<u8>::S(_)=>false}} enum O<T>{N,S(T)} #[lang=\"sized\"] trait Z{}",
            null,
        },
        .{
            "fn f(x:O<u8>)->bool{match x{N::<_> =>true,S::<u8>(_)=>false}} enum O<T>{N,S(T)} use O::{N,S}; #[lang=\"sized\"] trait Z{}",
            null,
        },
        .{ "fn f(x:P<u8>)->u8{let P::<u8>{v}=x;v} struct P<T>{v:T} #[lang=\"sized\"] trait Z{}", null },
        .{
            "fn f(x:O<u8>)->bool{match x{O::N::<u16> =>true,_=>false}} enum O<T>{N,S(T)} #[lang=\"sized\"] trait Z{}",
            .mismatched_types,
        },
        .{
            "fn f(x:O<u8>)->bool{match x{O::N::<u8,u8> =>true,_=>false}} enum O<T>{N,S(T)} #[lang=\"sized\"] trait Z{}",
            .wrong_generic_count,
        },
        .{ "fn f<const N:usize>(x:[u8;N]){let [a]=x;}", .mismatched_types },
        .{ "fn f<const N:usize>(x:[u8;N]){let [a,..]=x;}", .array_pattern_open },
        .{ "fn f()->S{S{x:1,x:2}}struct S{x:u8}", .duplicate_field },
        .{ "fn f()->u8{let [a,b]=pair::<2>();a+b} fn pair<const N:usize>()->[u8;N]{[1;N]}", null },
        .{ "fn f(a:&[u8;2],b:&[u8;3]){let _: &[&[u8]]=&[a,b];}", null },
        .{ "fn f()->[u8;6]{macro_rules! a{($n:expr)=>{[1;$n*2]}} a!(3)}", null },
        .{ "fn f()->[u8;2]{macro_rules! a{()=>{[1;3]}} a!()}", .mismatched_types },
        // A captured statement keeps its value: at the end it is the block's, and before that it must be ().
        .{ "fn f()->u8{macro_rules! t{($s:stmt)=>{{$s}}} macro_rules! one{()=>{7}} t!(one!())}", null },
        .{ "fn f(){macro_rules! m{($s:stmt)=>{$s;}} m!(g());} fn g(){}", null },
        .{ "fn f(){macro_rules! m{($s:stmt)=>{$s;}} m!(g());} fn g()->u8{1}", .mismatched_types },
        .{ "fn f(x:bool)->u8{let g:_=if x {a}else{b};g()}fn a()->u8{1}fn b()->u8{2}", null },
        .{ "fn f(x:bool)->u8{let g=if x {|n:u8|n} else {|n:u8|n+1};g(5)}", null },
        .{ "fn f(x:u8)->u8{let g=[a,|n:u8|n+1];g[0](x)} fn a(n:u8)->u8{n}", null },
        .{ "fn f(x:u8){let _=[|n:u8|n+x,|n:u8|n];}", .mismatched_types },
        .{ "fn f(x:bool)->u8{let g=if x {a} else {b};g()} fn a()->u8{1} fn b()->u8{2}", null },
        .{ "fn f(x:u8)->u8{let g=match x {0=>a,1=>b,_=>return 0};g()} fn a()->u8{1} fn b()->u8{2}", null },
        .{ "fn f(x:bool,a:&mut u8,b:&u8)->u8{let p=if x {a}else{b}; *p}", null },
        .{ "fn f(x:bool){let _=if x {&[1u8]}else{&[2u8,3]};}", .mismatched_types },
        .{ "fn f(x:*const [u8])->*const Bytes {x as _} struct Bytes([u8]);", null },
        .{ "fn f()->usize {g as usize} fn g(){}", null },
        .{ "fn f(x:fn())->*mut () {x as *mut ()}", null },
        .{ "fn f()->fn(u8)->u8 { (|x:u8| x) as fn(u8)->u8 }", null },
        // The pointer that a later use asks for says what the function's own argument is.
        .{ "fn f()->fn(u8)->u8{g as _} fn g<T>(x:T)->T{x} #[lang=\"sized\"] trait Z{}", null },
        .{
            "fn f()->S{let p=g as _; S{p}} struct S{p:fn(u8)->u8} fn g<T>(x:T)->T{x} #[lang=\"sized\"] trait Z{}",
            null,
        },
        .{ "fn f()->S{let p=(|x| x) as _; S{p}} struct S{p:fn(u8)->u8}", null },
        .{
            "fn f()->S{let p=g as _; S{p}} struct S{p:fn(u8)->u16} fn g<T>(x:T)->T{x} #[lang=\"sized\"] trait Z{}",
            .non_primitive_cast,
        },
        .{ "fn f(){let p=g as _;} fn g(){}", .type_annotations_needed },
        .{ "fn f()->[u8;2*2]{[1,2,3,4]}", null },
        .{ "fn f()->[u8;2*2]{[1,2,3]}", .mismatched_types },
        .{ "fn f(x:[u8;4])->[u8;4]{same::<{2*2}>(x)} fn same<const N:usize>(x:[u8;N])->[u8;N]{x}", null },
        .{
            "fn encode()->[u8;WIDTH]{pack([1,2,3])} const WIDTH:usize=SIZE; const SIZE:usize=3; fn pack(x:[u8;WIDTH])->[u8;SIZE]{x}",
            null,
        },
        .{
            "fn count(x:&Entry)->u8{match x{Entry::Func(_)=>1,_=>0}} enum Entry<'a>{Func(&'a Entry<'a>),List(&'a [Entry<'a>]),End}",
            null,
        },
        .{ "fn leaf()->i32{take([1,2,3])} const N:usize=3; fn take(x:[u8;N])->i32{7}", null },
        .{ "fn leaf()->i32{take([1,2])} const N:usize=3; fn take(x:[u8;N])->i32{7}", .mismatched_types },
        .{
            "fn f(p:P)-><Q as A>::X{p.get()} trait A{type X;fn get(self)->Self::X;} struct P;struct Q;impl A for P{type X=u8;fn get(self)->u8{1}} impl A for Q{type X=u8;fn get(self)->u8{2}}",
            null,
        },
        .{ "fn f()->u8 {macro_rules! val { () => {{ let v:(u8,bool)=(7,true); v.0 }} } val!()}", null },
        .{ "fn f(shared:&(u8,u8))->u8 {let g=||shared.0+shared.1;g()}", null },
        .{ "fn f(x:[bool;2]) {match x {[true,..] | [false,true] | [false,false]=>()}}", null },
        .{ "fn f(x:&[bool]) {match x {[]=>(),[true,..]=>(),[..,false]=>(),[_,_,..]=>()}}", null },
        .{ "fn f(x:&[bool]) {match x {[]=>(),[true,..]=>(),[..,false]=>()}}", .non_exhaustive },
        // Only the low bits of a number count, so these are the 0 and the least number that stand in the other arm.
        .{
            "#[allow(overflowing_literals)] fn f(x:usize)->u8 {match x {0..=0xffff_ffff_ffff_ffff=>1,0x1_0000_0000_0000_0000=>2}}",
            .non_exhaustive,
        },
        .{
            "#[allow(overflowing_literals)] fn f(x:isize)->u8 {match x {-0x8000_0000_0000_0000..=0x7fff_ffff_ffff_ffff=>1,0x8000_0000_0000_0000=>2}}",
            .non_exhaustive,
        },
        .{ "#[allow(overflowing_literals)] fn f(x:usize)->u8 {match x {1.. =>1,0x1_0000_0000_0000_0000=>2}}", null },
        .{ "fn f(p:(bool,u8))->u8 {let g=||{let (_,last)=p;last};g()}", null },
        .{ "fn f(p:P)->u8 {let g=||{let P{last,..}=p;last};g()} struct P{first:bool,last:u8}", null },
        // An overloaded dereference borrows the whole field, and a box is a place of its own.
        .{
            "fn f(p:P)->u16 {let g=||(*p.last).b;g()} #[lang=\"sized\"] trait Z{} struct P{first:bool,last:D} #[lang=\"deref\"] trait Deref{#[lang=\"deref_target\"] type Target; fn deref(&self)->&Self::Target;} struct D(T); struct T{a:u8,b:u16} impl Deref for D{type Target=T;fn deref(&self)->&T{&self.0}}",
            null,
        },
        .{
            "fn f(p:P)->u16 {let g=||p.last.b;g()} struct P{first:bool,last:D} #[lang=\"deref\"] trait Deref{#[lang=\"deref_target\"] type Target; fn deref(&self)->&Self::Target;} struct D(T); struct T{a:u8,b:u16} impl Deref for D{type Target=T;fn deref(&self)->&T{&self.0}}",
            null,
        },
        .{
            "fn f(boxed:Box<P>)->u8 {let g=||boxed.v;g()} struct P{a:bool,v:u8} #[lang=\"owned_box\"] struct Box<T>(*const T);",
            null,
        },
        .{ "fn f(p:P)->fn(){move ||{let _=p;}} struct P;", .mismatched_types },
        .{ "fn f()-><P as A>::X { 5u8 } trait A { type X; } struct P; impl A for P {type X=u8;}", null },
        .{ "fn f(mut a:u8,mut b:u8)->u8 {(a,b)=(b,a); _=b; a}", null },
        .{ "fn f(mut a:u8,x:[u8;3])->u8 { [_,..,a]=x; a }", null },
        .{ "fn f(mut a:u8,p:P)->u8 { P { x:a,.. }=p; a } struct P{x:u8,y:bool}", null },
        .{ "fn f(mut a:u8,x:(bool,u8)) { (a,_)=x; }", .mismatched_types },
        .{ "fn f(x:i32)->i32 { let x = x+1; { let x = true; x; } x }", null },
        .{ "fn f(x:bool)->u8 { if x { 1 } else { 2 } }", null },
        .{ "fn f(x:u32)->u32 { if x==0 { return 1; } x*f(x-1) }", null },
        .{ "fn f(x:&[u8])->u8 { x[0] }", null },
        .{ "fn f(x:&[u8;3])->&[u8] { x }", null },
        .{ "fn f()->(i32,f64) { let n=1; let y=2.0; (n,y) }", null },
        .{ "fn f(x:(u8,bool))->u8 {let (n,_)=x; n}", null },
        .{ "fn f(x:bool)->i32 {match x { true=>1, false=>2 }}", null },
        .{ "fn f()->i32 {loop {break 1;}}", null },
        .{ "fn f(x:*const u8)->u8 {unsafe {*x}}", null },
        .{ "fn f(x:f32)->u8 {x as u8}", null },
        .{ "fn f(t:(i32,i32))->i32 {let add=|x:i32| x+t.1; add(2)}", null },
        .{ "fn f(mut x:i32)->i32 {let mut inc=|| {x+=1;}; inc(); x}", null },
        .{ "fn f(p:(u32,u32))->u32 { let outer = || { let inner = || p.1; inner() }; outer() }", null },
        .{ "fn f(p:P)->u32 { let g = || p.v.0; g() } struct P { v:(u32,u32) }", null },
        .{ "fn f()->fn(i32)->i32 {|x| x+1}", null },
        .{ "fn f()->u8 { let x = const { 3 }; x }", null },
        .{ "fn f()->[u32;3] { [const { 7 }; 3] }", null },
        .{ "fn f()->u8 { const { true } }", .mismatched_types },
        .{ "fn f()->E { E::Item { a:3 } } enum E { Item { a:u32 } }", null },
        .{ "fn f()->R { R { a:3 } } struct R { a:u32, b:u32 }", .missing_field },
        .{ "fn f(x:bool)->i32 { 'done: { if x {break 'done 4;} 3 } }", null },
        .{ "fn f()->u8 { GLOBAL } static GLOBAL:u8=1;", null },
        .{ "fn f()->u8 { GLOBAL } static mut GLOBAL:u8=1;", .needs_unsafe },
        .{ "fn f(p:*const u8)->u8 { let g=||unsafe{*p}; g() }", null },
        .{
            "fn f(x: V)->u32 { x.read() } struct V; trait A { fn read(self)->u32; } impl A for V { fn read(self)->u32 {1} }",
            null,
        },
        .{ "fn f()->u32 { <V>::read() } struct V; impl V { fn read()->u32 {1} }", null },
        .{
            "fn f()->u32 { <V as A>::read() } struct V; trait A { fn read()->u32; } impl A for V { fn read()->u32 {1} }",
            null,
        },
        .{ "fn f(p:P)->u8 { p.1 } struct P(bool,u8);", null },
        .{ "fn f()->u8 { const C:u8=1; C }", null },
        .{ "fn f(x:V)->u8{x} struct V;", .mismatched_types },
        .{ "fn f()->u8 { macro_rules! put { ($v:ident) => { let $v = 1; } } put!(n); n }", null },
        .{ "fn f()->i32 {true}", .mismatched_types },
        .{ "fn f(){f(1);}", .argument_count },
        .{ "fn f(){(1u8+1)+=1;}", .invalid_changed_place },
        .{ "fn f(){ unsafe { p(1u8, 2, 3.5, &4u8, 'a'); } } unsafe extern \"C\" { fn p(x: u8, ...); }", null },
        .{ "fn f(){ unsafe { p(); } } unsafe extern \"C\" { fn p(x: u8, ...); }", .variadic_argument_count },
        .{ "fn f(){ unsafe { p(1, 2.5f32); } } unsafe extern \"C\" { fn p(x: u8, ...); }", .unpromoted_variadic },
        .{ "fn f(){ unsafe { p(1, f); } } unsafe extern \"C\" { fn p(x: u8, ...); }", .unpromoted_variadic },
        .{ "fn f(x:bool)->bool {x+x}", .invalid_operand },
        .{ "fn f(mut x:f32,y:bool){x&=y}", .assigned_operand },
        .{ "fn f(x:u32)->u32{-x}", .unary_operand },
        .{ "fn f(x:i32){*x;}", .not_dereferencable },
        .{ "fn f(x:*const u8)->u8 {*x}", .needs_unsafe },
        // Every row with an unsafe field was run through rustc.
        .{ "fn f(s:S){let S{a:_,b}=s;} struct S{unsafe a:u32,b:u32}", .needs_unsafe },
        .{ "fn f(S{a,b}:S){} struct S{unsafe a:u32,b:u32}", .needs_unsafe },
        .{ "fn f(s:&S)->bool{match s{S{a:3,..}=>true,_=>false}} struct S{unsafe a:u32,b:u32}", .needs_unsafe },
        .{ "fn f(s:S)->S{S{b:1,..s}} struct S{unsafe a:u32,b:u32}", .needs_unsafe },
        .{ "fn f(s:&mut S){s.a=1;} struct S{unsafe a:u32,b:u32}", .needs_unsafe },
        .{ "fn f(s:S){let p=&raw const s.a;} struct S{unsafe a:u32,b:u32}", .needs_unsafe },
        .{ "fn f(s:S){let c=move||s.a;} struct S{unsafe a:u32,b:u32}", .needs_unsafe },
        .{ "fn f()->E{E::V{a:1}} enum E{V{unsafe a:u32},W}", .needs_unsafe },
        .{ "fn f(u:&mut U){u.a=1;} union U{unsafe a:u32,b:u32}", .needs_unsafe },
        .{ "fn f()->U{U{b:1}} union U{unsafe a:u32,b:u32}", .needs_unsafe },
        .{ "fn f(s:S){let S{b,..}=s;} struct S{unsafe a:u32,b:u32}", null },
        .{ "fn f(s:S)->S{unsafe{S{b:1,..s}}} struct S{unsafe a:u32,b:u32}", null },
        .{ "fn f(s:&mut S)->u32{s.b=1;unsafe{s.a}} struct S{unsafe a:u32,b:u32}", null },
        .{ "unsafe fn f(s:S)->u32{s.a} struct S{unsafe a:u32,b:u32}", null },
        .{ "fn f(s:S){unsafe{let S{a,b}=s;}} struct S{unsafe a:u32,b:u32}", null },
        .{ "fn f()->E{E::W} enum E{V{unsafe a:u32},W}", null },
        .{ "fn f(e:E)->bool{match e{E::V{..}=>true,_=>false}} enum E{V{unsafe a:u32},W}", null },
        .{ "fn f(u:&mut U){u.b=1;} union U{unsafe a:u32,b:u32}", null },
        .{ "fn f(x:bool)->i32 {match x {true=>1}}", .non_exhaustive },
        .{ "fn f(x:E)->u8{x as u8} enum E{A,B}", null },
        .{ "fn f(x:E)->u8{x as u8} enum E{A(u8)}", .non_primitive_cast },
        .{ "fn f(x:*const [u8])->*const [u16]{x as *const [u16]}", null },
        .{ "fn f(x:*const [u8])->usize{x as usize}", .invalid_cast },
        .{ "fn f(x:&[u8;4])->*const u8{x as *const u8}", null },
        .{ "fn f(x:u16)->char{x as char}", .cast_to_char },
        .{ "fn f()->char{0x1b as char}", null },
        .{ "fn f()->char{({7}) as char}", null },
        .{ "fn f()->char{(3+4) as char}", .cast_to_char },
        .{ "fn f()->u64{0xffff_ffff_ff as u64+(-1 as i64) as u64}", null },
        .{ "fn f(x:i32)->bool{x as bool}", .cast_to_bool },
        .{ "fn f(x:bool)->f32 {x as f32}", .invalid_cast },
        .{
            "#![blaze::arbitrary_ints] fn f(x:u24,y:i7,b:bool,c:char,g:f32)->u32{let _=(y as u24,x as i7,b as u3,c as u24,g as i7,y as f64,3u8 as u3);x as u32}",
            null,
        },
        .{ "#![blaze::arbitrary_ints] fn f(x:u24)->char{x as char}", .cast_to_char },
        .{ "#![blaze::arbitrary_ints] fn f(x:u24)->bool{x as bool}", .cast_to_bool },
        .{ "#![blaze::arbitrary_ints] fn f(x:&u24)->u24{x as u24}", .invalid_cast },
        .{ "fn f(x:i32){x();}", .not_callable },
    };
    // A refused body names all that is wrong with it, and nothing that only follows.
    const several = [_]struct { []const u8, []const typed.Code }{
        .{
            "fn f()->u8{let a:u8=true;let _:bool=1u8;1u8.none();a+a;'c'}",
            &.{ .mismatched_types, .mismatched_types, .no_method, .mismatched_types },
        },
        // Nothing is known of `a`, and `b` has the type that it says.
        .{
            "fn f(){let a=1u8.none();a.b;a.c();a+1;a[0];*a;a();-a;g(a,true);let b:u8=true;b+1;let c=a;c.d;match a{1=>c.e,_=>()}}fn g(_:u8,_:bool){}",
            &.{ .no_method, .mismatched_types },
        },
        .{ "fn f(){let _=&raw const (1u8,2u8).5;let _=&raw const 1u8.none();}", &.{ .no_field, .no_method } },
        .{ "fn f(){let a=1u8.none();let g=|x|{x};g(a);for_(a);if a{}}fn for_<T>(_:T){}", &.{.no_method} },
        .{
            "fn f(){let a=1u8.none();a.b(1u8.c());a(1u8.d());a+1u8.e();a[1u8.g()];(a as u8).h();}",
            &.{ .no_method, .no_method, .no_method, .no_method, .no_method, .no_method },
        },
        .{
            "fn f(a:u8,b:bool){a&&b;b||a;a&&a;let _:u8=a==b;}",
            &.{ .mismatched_types, .mismatched_types, .mismatched_types, .mismatched_types, .mismatched_types },
        },
        // Two arguments of the wrong type are one error of the call. What is wrong inside one is its own.
        .{ "fn f(){g(true,1u8);g(1u8,1u8);}fn g(_:u8,_:bool){}", &.{ .mismatched_types, .mismatched_types } },
        .{ "fn f(){g(true,1u8.none());}fn g(_:u8,_:bool){}", &.{ .mismatched_types, .no_method } },
        // Each branch and arm, and a branch only once.
        .{ "fn f(x:bool)->u8{if x{true}else{'c'}}", &.{ .mismatched_types, .mismatched_types } },
        .{
            "fn f(x:u8)->u8{match x{true=>1,'c'=>2,_=>true}}",
            &.{ .mismatched_types, .mismatched_types, .mismatched_types },
        },
        .{ "fn f(){let (a,b,c)=(1u8,true);let d:u8=a;let e:bool=1u8;}", &.{ .mismatched_types, .mismatched_types } },
        // As in rustc, the arms of a statement agree with each other, and only then the whole with `()`.
        .{
            "fn f(x:u8){match x{1=>1,2=>2,_=>3}match x{1=>true,2=>(),_=>false}}",
            &.{ .mismatched_types, .mismatched_types },
        },
        .{
            "fn f(x:bool)->u8{let _=if x{true}else{'c'};let _=if x{1u8.none()}else{'c'};let g=||{if x{return 1u8}true};if x{return 1u8}true}",
            &.{ .mismatched_types, .no_method, .mismatched_types, .mismatched_types },
        },
        // What a closure captures is not asked for once a pattern in it has no type.
        .{ "fn f(v:&mut V){||{let x;V(x)=v;v.0=0;};}struct V(i32);", &.{.mismatched_types} },
        .{ "fn f(){let a=const{let b:u8=true;1u8};let d:u8=true;}", &.{ .mismatched_types, .mismatched_types } },
    };
    var rows: Rows = .{};
    for (cases) |case| {
        judge(&rows, a, symbols, ts, case[0], if (case[1]) |code| &.{code} else &.{}) catch |err|
            rows.wrong(case[0], "the columns that the test names", @errorName(err), "");
    }
    for (several) |case| {
        judge(&rows, a, symbols, ts, case[0], case[1]) catch |err| rows.wrong(case[0], "faults", @errorName(err), "");
    }
    try rows.end();
    var asked = try @import("../asked.zig").Rustc.open(a) orelse return;
    for (cases) |case| try asked.check(case[0], if (case[1]) |code| @backingInt(code) else 0);
    try asked.close();
}

/// Checks one source, and what else the row's shape says about the columns.
fn judge(
    rows: *Rows,
    a: mem.Allocator,
    symbols: *Symbols,
    ts: ty.Types,
    source: []const u8,
    want: []const typed.Code,
) !void {
    const t = testing;
    const Fixture = struct {
        threadlocal var text: []const u8 = "";

        fn read(_: mem.Allocator, _: []const u8) anyerror![]const u8 {
            return text;
        }
    };
    Fixture.text = source;
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "ui.rs",
        .read = Fixture.read,
        .edition = .rust2024,
    });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(
        a,
        symbols,
        ts.global,
        &.{&names},
        &.{names.rows.len},
        1,
        &rust.mono.above,
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    errdefer for (q.faults.items) |f| std.debug.print("item fault: {s}; ", .{q.text(f.reason)});
    var scratch = std.heap.ArenaAllocator.init(t.allocator);
    defer scratch.deinit();
    const b = try lower(scratch.allocator(), &names, names.children(names.table.root)[0], symbols);
    const out = try check(scratch.allocator(), ts, &q, &b);
    try t.expect(scratch.queryCapacity() < 1024 * 1024);
    const got = try a.alloc(typed.Code, out.faults.len);
    for (got, out.faults) |*to, f| to.* = f.code;
    if (!mem.eql(typed.Code, want, got)) {
        return rows.wrong(
            source,
            try std.fmt.allocPrint(a, "{any}", .{want}),
            try std.fmt.allocPrint(a, "{any}", .{got}),
            "",
        );
    }
    if (want.len != 0) {
        if (want[0] == .type_annotations_needed) {
            try t.expect(out.faults[0].origin.place.node != b.expr_origins[@backingInt(b.value)].place.node);
        }
    } else {
        if (mem.indexOf(u8, source, "|x:i32|") != null) {
            try t.expectEqual(1, out.closures.len);
            const cl = out.closures[0];
            try t.expectEqual(ty.ClosureKind.fn_, cl.kind);
            try t.expectEqual(1, cl.captures.len);
            try t.expectEqual(1, cl.captures[0].path.len);
            try t.expectEqual(1, cl.captures[0].path[0].field.index);
            try t.expect(cl.captures[0].mode.by_ref == .shared);
        }
        if (mem.indexOf(u8, source, "shared.0") != null) {
            const caps = out.closures[0].captures;
            try t.expectEqual(1, caps.len);
            try t.expectEqual(1, caps[0].path.len);
            try t.expect(caps[0].path[0] == .deref);
        }
        if (mem.indexOf(u8, source, "last") != null) {
            const caps = out.closures[0].captures;
            try t.expectEqual(1, caps.len);
            try t.expectEqual(1, caps[0].path.len);
            try t.expectEqual(1, caps[0].path[0].field.index);
        }
        if (mem.indexOf(u8, source, "last:D") != null) try t.expect(out.closures[0].captures[0].mode.by_ref == .shared);
        if (mem.indexOf(u8, source, "boxed") != null) {
            const path = out.closures[0].captures[0].path;
            try t.expectEqual(2, path.len);
            try t.expect(path[0] == .deref);
            try t.expectEqual(1, path[1].field.index);
        }
        if (mem.indexOf(u8, source, "mut inc") != null) {
            try t.expectEqual(ty.ClosureKind.fn_mut, out.closures[0].kind);
            try t.expect(out.closures[0].captures[0].mode.by_ref == .mutable);
        }
        if (mem.indexOf(u8, source, "let outer") != null) {
            try t.expectEqual(2, out.closures.len);
            for (out.closures) |cl| {
                try t.expectEqual(1, cl.captures.len);
                try t.expectEqual(1, cl.captures[0].path[0].field.index);
            }
        }
        if (mem.indexOf(u8, source, "p.v.0") != null) {
            try t.expectEqual(2, out.closures[0].captures[0].path.len);
        }
        if (mem.indexOf(u8, source, "&[u8;4]") != null) {
            try t.expectEqual(2, out.adjusts.len);
            try t.expect(out.adjusts[1].kind == .borrow_raw);
        }
        if (mem.indexOf(u8, source, "[u8;5]") != null) {
            try t.expect(out.adjusts.len >= 2);
            try t.expect(out.adjusts[out.adjusts.len - 1].kind == .unsize);
        }
        if (mem.indexOf(u8, source, "&[&[u8]]") != null) {
            try t.expectEqual(9, out.adjusts.len);
            for ([_]usize{ 2, 5, 8 }) |idx| try t.expect(out.adjusts[idx].kind == .unsize);
        }
        if (mem.indexOf(u8, source, "x:&[u8;3])->") != null) {
            try t.expectEqual(3, out.adjusts.len);
            try t.expect(out.adjusts[2].kind == .unsize);
        }
        try t.expectEqual(out.expr_ty.len + 1, out.adjust_at.len);
        try t.expectEqual(out.adjusts.len, out.adjust_at[out.expr_ty.len]);
        for ([_][]const ty.Term{ out.expr_ty, out.local_ty, out.pat_ty, out.ty_nodes }) |col| {
            for (col) |v| try t.expect(!v.isLocal() and v == try rust.types.fold.erase(ts, v) and v != ty.Term.err);
        }
    }
}

test "rust.body expanded functions use item signatures" {
    const fixture = struct {
        fn read(_: mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\#[lang="sized"] trait S {}
            \\#[lang="fn_once"] #[rustc_paren_sugar] trait Invoke<Args> {
            \\    #[lang="fn_once_output"] type Result;
            \\    fn run(self, args:Args)->Self::Result;
            \\}
            \\macro_rules! inc { ($x:expr) => { $x + 1 } }
            \\fn choose<T>(x:T)->T{x}
            \\fn pick(a:bool)->u32 { let g=choose(if a {add}else{twice}); g(5) }
            \\fn select(a:bool)->u32 { let g=choose(match a {true=>add,false=>twice}); g(5) }
            \\fn add(x:u32)->u32 { inc!(x) }
            \\fn twice(x:u32)->u32 { add(add(x)) }
            \\struct Pair { x:u32, y:u32 }
            \\fn replace(p:Pair)->Pair { Pair { x:p.y, ..p } }
            \\fn apply<T,F:Invoke(T)->u32>(f:F,v:T)->u32 { f(v) }
            \\fn borrowed<F:for<'a> Invoke(&'a u32)->u32>(f:F,v:&u32)->u32 { f(v) }
            \\fn use_it(p:Pair)->u32 { apply(|v| v.x,p) }
            \\#[lang="deref"] trait Project { #[lang="deref_target"] type View; fn deref(&self)->&Self::View; }
            \\struct Wrap(Pair);
            \\impl Project for Wrap { type View=Pair; fn deref(&self)->&Pair {&self.0} }
            \\fn project(x:&Wrap)->u32 {x.x}
            \\fn convert(x:&Wrap)->&Pair {x}
            \\struct Buffer([u32;4]);
            \\impl Project for Buffer { type View=[u32;4]; fn deref(&self)->&[u32;4] {&self.0} }
            \\fn indexed(x:&Buffer)->u32 {x[0]}
            \\trait Sequence { type Part; fn parts(&self)->&[Self::Part]; }
            \\impl<T,const N:usize> Sequence for [T;N] {
            \\    type Part=T;
            \\    fn parts(&self)->&[Self::Part] { self }
            \\}
            \\trait Count { fn count(self)->usize; }
            \\struct Wrapped<I> { iter:I }
            \\impl<I:Count> Count for Wrapped<I> {
            \\    fn count(self)->usize { self.iter.count() }
            \\}
            \\trait Assoc { type X; }
            \\fn normalize<T:Assoc<X=u8>>(x:T::X)->u8 { x }
            \\struct Cell<T>(T);
            \\impl<T> Cell<T>{fn pack<U>(t:T,u:U)->(T,U){(t,u)}}
            \\fn both()->(u8,bool){ Cell::<u8>::pack::<bool>(2,true) }
            \\trait Build<T>{fn make(t:T)->Self;}
            \\impl Build<u32> for Pair {fn make(t:u32)->Self{Pair{x:t,y:t}}}
            \\impl<'a> Wrapper<'a> { pub fn helper(&self)->u32{*self.0} }
            \\struct Wrapper<'a>(&'a u32);
            \\fn generated(w:&Wrapper)->u32{Wrapper::helper(w)}
            \\fn cast<T,U>(p:*mut T)->*mut U { p as *mut U }
            \\fn addr(p:*const Pair)->usize { p as usize }
            \\#[lang="unsize"] trait Widen<T:?S> {}
            \\trait Parent {}
            \\trait Child: Parent {}
            \\fn up(p:&dyn Child)->&dyn Parent { p }
            \\fn projected<T:Assoc<X=u8>>(a:&[u8;2])->&[T::X] { a }
            \\#[lang="coerce_unsized"] trait Convert<T> {}
            \\struct Holder<T:?S>(*const T);
            \\impl Convert<Holder<[u8]>> for Holder<[u8;4]> {}
            \\fn widen(x:Holder<[u8;4]>)->Holder<[u8]> { x }
            \\struct Tail<T:?S>(u32,T);
            \\fn tail(x:&Tail<[u8;2]>)->&Tail<[u8]> { x }
            \\fn slice<T:?S+Widen<U>,U:?S>(x:&T)->&U { x }
            \\#[lang="CStr"] struct Terminated([u8]);
            \\fn terminated()->&'static Terminated { c"abc" }
            \\fn dyn_arg(y:u32) { let _: &dyn Invoke(u32)->u32 = &|x| x + y; }
            \\auto trait Marker {}
            \\impl dyn Parent { fn accepts<T:Parent>(&self)->bool { true } }
            \\fn forward<T:Parent>(x:&(dyn Parent+Marker+'static))->bool { <dyn Parent>::accepts::<T>(x) }
            \\fn qualified()->Pair{ <Pair as Build<u32>>::make(7) }
            \\trait Items { type Item; fn next(self)->Self::Item; }
            \\struct Each<'a>(&'a Pair);
            \\impl<'a> Items for Each<'a> { type Item=&'a Pair; fn next(self)->&'a Pair { self.0 } }
            \\fn mapped<I:Items,F:Invoke(I::Item)->u32>(i:I,f:F)->u32 { f(i.next()) }
            \\fn kept<I:Items,F:for<'a> Invoke(&'a I::Item)->u32>(i:I,f:F)->u32 { let x=i.next(); f(&x) }
            \\fn through(p:&Pair)->u32 { mapped(Each(p),|v| v.x) }
            \\fn through_ref(p:&Pair)->u32 { kept(Each(p),|v| v.x) }
            \\fn written(v:&u32)->u32 { borrowed(|x:&u32| *x,v) }
            \\fn first<I:Items>(i:I)->I::Item { i.next() }
            \\fn named(p:&Pair)->u32 { apply(first_x,Each(p)) }
            \\fn first_x(e:Each)-><u32 as Assoc>::X { e.0.x }
            \\impl Assoc for u32 { type X=u32; }
            \\enum Either<A,B> { Left(A), Right(B) }
            \\trait Attempt { type Good; fn good(self)->Self::Good; }
            \\impl<A,B> Attempt for Either<A,B> { type Good=A; fn good(self)->A { loop {} } }
            \\fn guess<F:Assoc>()->Either<F,F::X> { loop {} }
            \\fn good<T:Attempt>(x:T)->T::Good { x.good() }
            \\fn settled()->u32 { let n:u32=good(guess()); n }
            \\struct Own<T:?S>(*const T);
            \\impl<T:?S+Widen<U>,U:?S> Convert<Own<U>> for Own<T> {}
            \\impl<T:?S> Project for Own<T> { type View=T; fn deref(&self)->&T { loop {} } }
            \\fn own<T>(x:T)->Own<T> { loop {} }
            \\impl Parent for Pair {}
            \\fn erased(p:Pair)->Own<dyn Parent> { own(p) }
            \\fn erased_call()->Own<dyn Invoke(u32)->u32> { own(|v| v) }
            \\fn erased_later(a:Own<dyn Parent>,p:Pair,c:bool)->(Own<dyn Parent>,u8) { let q=if c {(a,1)} else {let s=own(p) as Own<_>; (s,1)}; q }
            \\fn invoked(f:Own<dyn Invoke(u32)->u32>)->u32 { f(1) }
            \\fn carried<T>(x:&T)->&T { let y=good(wrapped(x)); y }
            \\fn wrapped<A>(x:A)->Either<A,u8> { loop {} }
            \\trait Lasting: 'static {}
            \\impl<T:'static> Lasting for T {}
            \\fn lasting<T:Lasting>(x:T)->T { x }
            \\fn lasts()->u32 { lasting(1u32) }
            \\trait Seg {}
            \\impl Seg for usize {}
            \\impl<T:?S+Seg> Seg for &T {}
            \\fn segments(a:&usize)->[&dyn Seg;2] { [a,&7] }
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    try testing.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(
        a,
        symbols,
        ts.global,
        &.{&names},
        &.{names.rows.len},
        1,
        &rust.mono.above,
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    var checked: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .fn_ and !(q.kind(d) == .assoc_fn and q.kind(q.parent(d).?) == .impl)) continue;
        errdefer {
            std.debug.print("body {s}\n", .{q.text(q.name(d))});
            for (q.faults.items) |f| std.debug.print("{s}\n", .{q.text(f.reason)});
        }
        var b = try lower(a, &names, d, symbols);
        if (mem.eql(u8, q.text(q.name(d)), "generated")) {
            // Derive expansion supplies an already-resolved path to the helper.
            const h = @import("../../body/hir.zig");
            const nodes = try a.dupe(h.Node, b.exprs);
            const path = try a.create(h.Path);
            const helper = for (db.definitions) |id| {
                if (q.kind(id) == .assoc_fn and mem.eql(u8, q.text(q.name(id)), "helper")) break id;
            } else return error.MissingHelper;
            path.* = .{ .base = .{ .res = .{ .def = helper } }, .rest = &.{}, .args = &.{} };
            for (nodes) |*node| {
                if (node.* != .path) continue;
                node.path = path;
                break;
            } else return error.MissingHelperCall;
            b.exprs = nodes;
        }
        const result = try check(a, ts, &q, &b);
        try testing.expectEqual(0, result.faults.len);
        checked += 1;
    }
    try testing.expectEqual(58, checked);
}
