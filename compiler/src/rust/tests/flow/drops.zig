const std = @import("std");
const g = @import("../../flow/graph.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;
const testing = std.testing;

test "rust.flow consuming capture and partial struct move use field drop flags" {
    const rust = @import("../../mod.zig");
    const Input = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(x:Pair)->R {let take=move || x; let y=take(); y.0}
            \\fn invalid(x:Locked)->R {x.0}
            \\struct Locked(R);
            \\impl D for Locked {fn release(&mut self){}}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {fn release(&mut self);}
            \\struct R(i32);
            \\struct Pair(R,R);
            \\impl D for R {fn release(&mut self){}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "flow.rs",
        .read = Input.read,
        .edition = .rust2024,
    });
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
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const t = try rust.body.check(a, ts, &q, &h);
    var children: std.ArrayList(g.Body) = .empty;
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.family(
        a,
        ts,
        &q,
        &cache,
        &h,
        &t,
        t.expr_ty[@backingInt(h.value)],
        .rust2024,
        true,
        &children,
        .whole,
    );
    try testing.expect(result == .body);
    try testing.expectEqual(1, children.items.len);
    // The closure hands its capture on. The caller calls it and ends the field nobody took.
    // Where that destructor panics the result is not ended: the path only resumes.
    for ([_]g.Body{ result.body, children.items[0] }, [_][2]usize{ .{ 2, 0 }, .{ 0, 0 } }) |body, expected| {
        var calls: [2]usize = @splat(0);
        for (body.blocks) |bb| {
            if (bb.terminator == .call or bb.terminator == .drop) calls[@intFromBool(bb.cleanup)] += 1;
        }
        try testing.expectEqual(expected, calls);
    }
    const bad = try rust.body.lower(a, &names, names.children(names.table.root)[1], symbols);
    const typed = try rust.body.check(a, ts, &q, &bad);
    const rejected = try rust.flow.runWithItems(
        a,
        ts,
        &q,
        &cache,
        &bad,
        &typed,
        typed.expr_ty[@backingInt(bad.value)],
        .rust2024,
        true,
    );
    try testing.expect(rejected == .fault);
    try testing.expectEqual(509, @backingInt(rejected.fault.code));
}

// The drops of rustc in the 2021 edition, then in the 2024 edition.
test "rust.flow temporaries of a block tail end where the edition says" {
    var rows: @import("../programs.zig").Rows = .{};
    const traits =
        "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} fn drop<T>(_:T){} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} enum E{Two(D,D),One(D),No} fn peek(_:&D)->i32{8} ";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    inline for (.{
        .{
            "fn go(l:*mut i32,_:bool){let x={let a=D(l,1); peek(&D(l,2))}; unsafe{*l=*l*10+x;}}",
            .{ 128, 128, 218, 218 },
        },
        .{
            "fn go(l:*mut i32,_:bool){let x={let a=D(l,1); peek(&D(l,2))+{let b=D(l,3); peek(&D(l,4))}}; unsafe{*l=*l*10+x;}}",
            .{ 31436, 31436, 43226, 43226 },
        },
        .{
            "fn go(l:*mut i32,c:bool){let _a=D(l,1); if c {let b=D(l,2); peek(&D(l,3)); peek(&D(l,4)); } else {let b=D(l,5); peek(&D(l,6));}}",
            .{ 651, 3421, 651, 3421 },
        },
        // The head of a `for` keeps nothing for the block whose tail the loop is.
        .{
            "fn go(l:*mut i32,c:bool){let _a=D(l,1); for _ in one(&D(l,2)) {peek(&D(l,3)); if c {return}}} struct It(i32); fn one(_:&D)->It{It(1)} enum O<T>{#[lang=\"None\"] None,#[lang=\"Some\"] Some(T)} #[lang=\"into_iter\"] fn start(x:It)->It{x} #[lang=\"next\"] fn step(x:&mut It)->O<i32>{if x.0==0 {O::None} else {x.0=0; O::Some(1)}}",
            .{ 321, 321, 321, 321 },
        },
        .{
            "fn go(l:*mut i32,c:bool){let a=D(l,1); match if c {E::One(D(l,2))} else {E::No} {E::One(d)=>{peek(&D(l,3)); drop(d)}, E::Two(..)=>{}, E::No=>{}}}",
            .{ 1, 321, 1, 321 },
        },
        .{
            "fn go(l:*mut i32,c:bool){inner(l,c); unsafe{*l=*l*10+7;}} fn inner(l:*mut i32,c:bool)->i32{let a=D(l,1); peek(&D(l,2))}",
            .{ 127, 127, 217, 217 },
        },
        .{
            "fn go(l:*mut i32,c:bool){let _a=D(l,1); if let E::Two(..)=(if c {E::Two(D(l,2),D(l,3))} else {E::One(D(l,4))}) {peek(&D(l,5));} else {peek(&D(l,6));} peek(&D(l,7));}",
            .{ 6471, 52371, 4671, 52371 },
        },
        .{
            "fn go(l:*mut i32,c:bool){let _a=D(l,1); let x=if let 8=peek(&D(l,2)) {if c {peek(&D(l,3))} else {4}} else {5}; peek(&D(l,6));}",
            .{ 261, 3261, 261, 3261 },
        },
        .{
            "fn go(l:*mut i32,c:bool){let _a=D(l,1); if let 9=peek(&D(l,2)) {} else if let 8=peek(&D(l,3)) {if c {return;} peek(&D(l,4));}}",
            .{ 4312, 312, 2431, 231 },
        },
        .{
            "fn go(l:*mut i32,c:bool){inner(l,c);} fn inner(l:*mut i32,c:bool)->i32{let _a=D(l,1); two(D(l,2),peek(&D(l,3))+if c {return 5} else {4})} fn two(_:D,n:i32)->i32{n}",
            .{ 213, 213, 231, 321 },
        },
        .{
            "fn go(l:*mut i32,c:bool){inner(l,c);} fn inner(l:*mut i32,c:bool)->i32{let _a=D(l,1); let x=two(D(l,2),peek(&D(l,3))+two(D(l,4),peek(&D(l,5))+if c {return 5} else {4})); x} fn two(_:D,n:i32)->i32{n}",
            .{ 42531, 42531, 42531, 42531 },
        },
        .{
            "fn go(l:*mut i32,c:bool){inner(l,c);} fn t(_:D,n:i32)->bool{n>0} fn inner(l:*mut i32,c:bool)->i32{if t(D(l,2),peek(&D(l,3))+{if c {return 5} 1}) {1} else {2}}",
            .{ 23, 32, 23, 32 },
        },
        .{
            "fn go(l:*mut i32,c:bool){inner(l,c);} fn t(_:D,n:i32)->bool{n>0} fn inner(l:*mut i32,c:bool)->i32{if let true=t(D(l,2),peek(&D(l,3))+{if c {return 5} 1}) {1} else {2}}",
            .{ 23, 23, 23, 23 },
        },
        .{
            "fn go(l:*mut i32,c:bool){inner(l,c);} fn t(_:D,n:i32)->bool{n>0} fn inner(l:*mut i32,c:bool)->i32{let x=t(D(l,2),peek(&D(l,3))+{if c {return 5} 1}) && {unsafe{*l=*l*10+4;} true}; 1}",
            .{ 234, 32, 234, 32 },
        },
        .{
            "fn go(l:*mut i32,c:bool){inner(l,c);} fn t(_:D,n:i32)->bool{n>0} fn inner(l:*mut i32,c:bool)->i32{match 1 {_ if t(D(l,2),peek(&D(l,3))+{if c {return 5} 1})=>1,_=>2}}",
            .{ 23, 32, 23, 32 },
        },
        .{
            "fn go(l:*mut i32,c:bool){inner(l,c);} fn inner(l:*mut i32,c:bool)->i32{let _a=D(l,1); let x=two(D(l,2),match peek(&D(l,3)) {9=>1,_=>two(D(l,4),peek(&D(l,5))+if c {return 5} else {4})}); x} fn two(_:D,n:i32)->i32{n}",
            .{ 45231, 45231, 45231, 45231 },
        },
    }) |row| {
        inline for (.{ skip, run, skip, run }, [_]@import("../../ids.zig").Edition{
            .rust2021,
            .rust2021,
            .rust2024,
            .rust2024,
        }, row[1]) |end, edition, expected| {
            rows.check(@import("../programs.zig").expectSourceIn(edition, traits ++ row[0] ++ end, expected));
        }
    }
    try rows.end();
}

// The drops of rustc with the macros in a crate of one edition and the calls in a crate of the other.
test "rust.flow a block follows the edition of the macro that wrote it" {
    const Edition = @import("../../ids.zig").Edition;
    const macros =
        \\#[lang="sized"] pub trait Sized {} #[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop {fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\pub struct D(pub *mut i32,pub i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} pub fn peek(_:&D)->i32{8}
        \\#[macro_export] macro_rules! tail{($a:expr,$b:expr)=>{{let _a=$a; $b}}}
        \\#[macro_export] macro_rules! when{($a:expr,$b:expr,$c:expr)=>{if let 9=$a {$b} else {$c}}}
        \\#[macro_export] macro_rules! pass{($($t:tt)*)=>{$($t)*}}
    ;
    const end = " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{let mut n=0; go(&mut n); n}";
    var rows: @import("../programs.zig").Rows = .{};
    inline for (.{
        .{ "fn go(l:*mut i32){let x=dep::tail!(D(l,1),peek(&D(l,2))); unsafe{*l=*l*10+x;}}", .{ 128, 128, 218, 218 } },
        .{
            "fn go(l:*mut i32){let x=dep::pass!({let _a=D(l,1); peek(&D(l,2))}); unsafe{*l=*l*10+x;}}",
            .{ 128, 218, 128, 218 },
        },
        .{
            "fn go(l:*mut i32){let _a=D(l,1); dep::when!(peek(&D(l,2)),{peek(&D(l,3));},{peek(&D(l,4));}); peek(&D(l,5));}",
            .{ 4251, 4251, 2451, 2451 },
        },
        .{
            "fn go(l:*mut i32){let _a=D(l,1); let x=dep::tail!(D(l,2),{let _b=D(l,3); peek(&D(l,4))}); unsafe{*l=*l*10+x;}}",
            .{ 32481, 43281, 34281, 43281 },
        },
        .{
            "fn go(l:*mut i32){inner(l);} fn inner(l:*mut i32)->i32{let _g=D(l,1); dep::tail!(D(l,2),peek(&D(l,3)))}",
            .{ 213, 231, 321, 321 },
        },
    }) |row| {
        for ([_][2]Edition{
            .{ .rust2021, .rust2021 },
            .{ .rust2021, .rust2024 },
            .{ .rust2024, .rust2021 },
            .{ .rust2024, .rust2024 },
        }, @as([4]i32, row[1])) |editions, expected| {
            rows.check(@import("../programs.zig").expectAcross(
                macros,
                "#![no_main] use dep::{D,peek,Drop}; " ++ row[0] ++ end,
                editions,
                expected,
            ));
        }
    }
    try rows.end();
}

const trace_drops =
    "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} fn drop<T>(_:T){} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} ";

// Each number is the order of the drops as rustc runs them, one digit each.
test "rust.flow a value moved or replaced in part drops the rest once" {
    var rows: @import("../programs.zig").Rows = .{};
    const traits = trace_drops ++ "enum E{Two(D,D),One(D),No} enum W{In(E,D),Out} ";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    inline for (.{
        .{
            "fn go(l:*mut i32,c:bool){let o=E::Two(D(l,1),D(l,2)); if let E::Two(a,_)=o {if c {drop(a);} unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}",
            5162,
            1562,
        },
        .{
            "fn go(l:*mut i32,c:bool){let o=if c {E::Two(D(l,1),D(l,2))} else {E::One(D(l,3))}; match o {E::Two(_,b)=>drop(b), E::One(_)=>{}, E::No=>{}} unsafe{*l=*l*10+6;}}",
            63,
            261,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut o=E::Two(D(l,1),D(l,2)); if c {if let E::Two(a,_)=o {drop(a);} o=E::One(D(l,3));} unsafe{*l=*l*10+6;} o=E::One(D(l,4)); unsafe{*l=*l*10+7;}}",
            61274,
            126374,
        },
        .{
            "fn go(l:*mut i32,c:bool){let t=(D(l,4),W::In(E::Two(D(l,1),D(l,2)),D(l,3))); if c {if let W::In(E::Two(_,b),_)=t.1 {drop(b);}} unsafe{*l=*l*10+6;}}",
            64123,
            26413,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut i=0; while i<2 {let o=E::Two(D(l,1),D(l,2)); if c==(i==0) {if let E::Two(_,b)=o {drop(b);}} i=i+1; unsafe{*l=*l*10+6;}}}",
            612261,
            261612,
        },
        .{
            "struct P{a:D,b:D} fn go(l:*mut i32,c:bool){let mut p=P{a:D(l,1),b:D(l,2)}; if c {drop(p.a);} p.a=D(l,3); unsafe{*l=*l*10+6;}}",
            1632,
            1632,
        },
        .{
            "struct P{a:D,b:D} fn go(l:*mut i32,c:bool){let mut p=P{a:D(l,1),b:D(l,2)}; let r=&mut p; if c {r.b=D(l,3);} unsafe{*l=*l*10+6;}}",
            612,
            2613,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut p=D(l,1); if c {set(&mut p,D(l,2));} unsafe{*l=*l*10+6;}} fn set<T>(p:&mut T,v:T){*p=v;}",
            61,
            162,
        },
        .{
            "struct P{a:D,b:D} fn go(l:*mut i32,c:bool){let p=(P{a:D(l,1),b:D(l,2)},D(l,3)); if c {drop(p.0.b);} else {drop(p.1);} unsafe{*l=*l*10+6;}}",
            3612,
            2613,
        },
        .{
            "fn go(l:*mut i32,c:bool){let p=[D(l,1),D(l,2),D(l,3)]; if c {let [_,b,_]=p; unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}",
            6123,
            52613,
        },
        // A run of the elements of an array moves, and the others end where they stand.
        .{
            "fn go(l:*mut i32,c:bool){let p=[D(l,1),D(l,2),D(l,3)]; if c {let [_a,_b@..]=p; unsafe{*l=*l*10+5;}} else {let [_b@..,_a]=p; unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}",
            53126,
            52316,
        },
        .{
            "fn go(l:*mut i32,c:bool){let p=[D(l,1),D(l,2)]; let [_,b@..,_]=p; if c {drop(b);} unsafe{*l=*l*10+6;}}",
            612,
            612,
        },
        .{
            "fn look(d:&[D;2],c:bool)->bool{c&&d[1].1==3} fn go(l:*mut i32,c:bool){match [D(l,1),D(l,2),D(l,3)] {[_,b@..] if look(&b,c)=>{unsafe{*l=*l*10+5;}},[b@..,_]=>{unsafe{*l=*l*10+6;}}}}",
            6123,
            5231,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut p=[D(l,1),D(l,2),D(l,3)]; if c {let [_a,..]=p; unsafe{*l=*l*10+5;}} else {let [_a,_,_]=p; let [_,ref mut b@..]=p; b[0].1=7;} unsafe{*l=*l*10+6;}}",
            1673,
            51623,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut p=[E::One(D(l,1)),E::One(D(l,2)),E::No]; if c {if let [_,E::One(_a),_]=p {unsafe{*l=*l*10+5;}} let [ref mut b@..,_,_]=p; b[0]=E::One(D(l,4));} unsafe{*l=*l*10+6;}}",
            612,
            52164,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut p=[D(l,1),D(l,2),D(l,3),D(l,4)]; if c {let [_,_a@..,_]=p; unsafe{*l=*l*10+5;}} else {let [ref mut b@..,_]=p; b[2].1=7;} unsafe{*l=*l*10+6;}}",
            61274,
            523614,
        },
        .{
            "fn go(l:*mut i32,c:bool){let p=[[D(l,1),D(l,2)],[D(l,3),D(l,4)]]; let [[_a,_],_]=p; if c {let [_,_b@..]=p; unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}",
            61234,
            534612,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut p=[D(l,1),D(l,2),D(l,3)]; let [_a,_b@..]=p; if c {p=[D(l,4),D(l,5),D(l,7)]; let [_b@..,_]=p; unsafe{*l=*l*10+8;}} unsafe{*l=*l*10+6;}}",
            6231,
            84562317,
        },
        .{
            "fn look(d:&D,c:bool)->bool{unsafe{*d.0=*d.0*10+8;} c} fn go(l:*mut i32,c:bool){let o=E::Two(D(l,1),D(l,2)); match o {E::Two(a,_) if look(&a,c)=>{unsafe{*l=*l*10+5;}}, E::Two(_,b)=>drop(b), _=>{}} unsafe{*l=*l*10+6;}}",
            8261,
            85162,
        },
        // The guard runs for each alternative, which binds another part.
        .{
            "fn pick(d:&D,c:bool)->bool{unsafe{*d.0=*d.0*10+8;} if c {d.1==2} else {false}} fn go(l:*mut i32,c:bool){let t=(D(l,1),D(l,2)); match t {(a,_)|(_,a) if pick(&a,c)=>{unsafe{*l=*l*10+5;}},_=>{}} unsafe{*l=*l*10+6;}}",
            88612,
            885261,
        },
        // `Two` is in parts on one path, all of `o` is gone on another. `One` has parts too, but is whole wherever `o`
        // is.
        .{
            "fn go(l:*mut i32,c:bool){let r=inner(if c {E::One(D(l,3))} else {E::Two(D(l,1),D(l,2))},l); unsafe{*l=*l*10+6;}} fn eat(_:E,l:*mut i32)->D{D(l,4)} fn inner(e:E,l:*mut i32)->D{let mut o=e; loop {match o {E::Two(a,_)=>return a, E::One(b)=>o=E::Two(b,D(l,5)), _=>return eat(o,l)}}}",
            261,
            563,
        },
        .{
            "fn go(l:*mut i32,c:bool){let o; if c {o=E::Two(D(l,1),D(l,2)); match o {E::Two(a,_)=>drop(a), E::One(b)=>loop {}, E::No=>{}}} unsafe{*l=*l*10+6;}}",
            6,
            162,
        },
        .{
            "union U{a:u32,b:u8} fn go(l:*mut i32,c:bool){let u=if c {U{b:3}} else {U{a:259}}; unsafe{*l=*l*10+u.b as i32;}}",
            3,
            3,
        },
    }) |row| {
        inline for (.{ skip, run }, .{ row[1], row[2] }) |end, expected| {
            rows.check(@import("../programs.zig").expectSourceIn(.rust2024, traits ++ row[0] ++ end, expected));
        }
    }
    try rows.end();
}

test "rust.flow a run of an array borrowed mutably can replace the variant just tested" {
    const programs = @import("../programs.zig");
    const source = trace_drops ++
        \\enum Slot{Full(D),Empty}
        \\fn go(l:*mut i32,c:bool){
        \\    let mut p=[if c{Slot::Full(D(l,1))}else{Slot::Empty},Slot::Empty];
        \\    if let [Slot::Full(_a),_]=p {unsafe{*l=*l*10+5;}}
        \\    else {let [ref mut r@..,_]=p; r[0]=Slot::Full(D(l,4));}
        \\    unsafe{*l=*l*10+6;}
        \\}
    ;
    try programs.expectSource(source ++ "fn f()->i32{let mut n=0; go(&mut n,true); n}", 516);
    // The failed match proved that slot empty only until the borrow. Its replacement must end once.
    try programs.expectSource(source ++ "fn f()->i32{let mut n=0; go(&mut n,false); n}", 64);
}

// The digit 9 is the box's own destructor: it follows what the box still owns.
test "rust.flow a box ends what it still owns and then itself" {
    var rows: @import("../programs.zig").Rows = .{};
    const traits =
        "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} fn drop<T>(_:T){} #[lang=\"drop_glue\"] unsafe fn glue<T:PointeeSized>(_:&mut T){} #[lang=\"manually_drop\"] struct M<T>(T); #[lang=\"owned_box\"] struct Box<T:PointeeSized>(*mut T,*mut i32); impl<T:PointeeSized> Drop for Box<T>{fn drop(&mut self){unsafe{*self.1=*self.1*10+9;}}} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} struct P{a:D,b:D} enum O{Some(Box<L>),None} struct L(D,O); ";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    inline for (.{
        .{
            "fn go(l:*mut i32,c:bool){let mut m=M(D(l,1)); let b=Box(&mut m.0 as *mut D,l); if c {drop(*b);} unsafe{*l=*l*10+6;}}",
            619,
            169,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut m=M(D(l,1)); let mut b=Box(&mut m.0 as *mut D,l); if c {drop(*b); *b=D(l,3);} unsafe{*l=*l*10+6;}}",
            619,
            1639,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut m=M(D(l,1)); let mut b=Box(&mut m.0 as *mut D,l); if c {*b=D(l,3);} unsafe{*l=*l*10+6;}}",
            619,
            1639,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut m=M(P{a:D(l,1),b:D(l,2)}); let b=Box(&mut m.0 as *mut P,l); if c {drop(b.a);} else {drop((*b).b);} unsafe{*l=*l*10+6;}}",
            2619,
            1629,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut m=M(L(D(l,1),O::None)); let mut n=M(L(D(l,2),O::Some(Box(&mut m.0 as *mut L,l)))); let b=Box(&mut n.0 as *mut L,l); if c {let L(_,o)=*b; unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}",
            62199,
            519629,
        },
        .{
            "struct G{s:D,e:Box<K>} enum K{A(D,D),B(D)} fn go(l:*mut i32,c:bool){let mut m=M(K::A(D(l,1),D(l,2))); let g=G{s:D(l,3),e:Box(&mut m.0 as *mut K,l)}; inner(g,l,c); unsafe{*l=*l*10+6;}} fn inner(g:G,l:*mut i32,c:bool)->Q{let mut g=g; if let K::A(mut x,y)=*g.e {if c {return Q::P(x);} else {*g.e=K::A(x,y);}} return Q::G(g);} enum Q{P(D),G(G)}",
            31296,
            23916,
        },
        .{
            "fn go(l:*mut i32,c:bool){let mut m=M(7); let b=Box(&mut m.0 as *mut i32,l); unsafe{if c {*l=*b;}} unsafe{*l=*l*10+6;}}",
            69,
            769,
        },
    }) |row| {
        inline for (.{ skip, run }, .{ row[1], row[2] }) |end, expected| {
            rows.check(@import("../programs.zig").expectSourceIn(.rust2024, traits ++ row[0] ++ end, expected));
        }
    }
    try rows.end();
}

test "rust.flow a box whose pointer has a pattern ends the part that is left in it" {
    const traits =
        "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} fn drop<T>(_:T){} #[lang=\"drop_glue\"] unsafe fn glue<T:PointeeSized>(_:&mut T){} #[lang=\"manually_drop\"] struct M<T>(T); " ++
        "#[rustc_builtin_macro(pattern_type)] macro_rules! refined {($($t:tt)*)=>{}} #[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U; struct Solid<T:PointeeSized>(refined!(*const T is !null)); " ++
        "#[lang=\"owned_box\"] struct Box<T:PointeeSized>(Solid<T>,*mut i32); impl<T:PointeeSized> Drop for Box<T>{fn drop(&mut self){unsafe{*self.1=*self.1*10+9;}}} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} struct P{a:D,b:D} ";
    try @import("../programs.zig").expectSourceIn(.rust2024, traits ++
        "fn f()->i32{let mut n=0; go(&mut n); n} fn go(l:*mut i32){let mut m=M(P{a:D(l,1),b:D(l,2)}); let b=Box(Solid(unsafe{transmute::<*mut P,refined!(*const P is !null)>(&mut m.0 as *mut P)}),l); drop(b.a); unsafe{*l=*l*10+6;}}", 1629);
}

test "rust.flow jumps out of n live values share their way down" {
    const rust = @import("../../mod.zig");
    const Input = struct {
        threadlocal var text: []const u8 = "";

        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return text;
        }
    };
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var sizes: [3][2]usize = undefined;
    for (&sizes, 1..) |*size, n| {
        var source = std.Io.Writer.Allocating.init(a);
        try source.writer.writeAll("fn f(c:bool){");
        for (0..8 * n) |i| try source.writer.print("let a{d}=if c {{return}} else {{R(0)}};", .{i});
        try source.writer.writeAll(
            "} #[lang=\"sized\"] trait S {} #[lang=\"copy\"] trait C {} #[lang=\"drop\"] trait D {fn release(&mut self);} struct R(i32); impl D for R {fn release(&mut self){}}",
        );
        Input.text = source.written();
        const symbols = try a.create(rust.names.Symbols);
        try symbols.init(a);
        const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
        try ts.global.init(a);
        try ts.local.?.init(a);
        const names = try rust.names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = "flow.rs",
            .read = Input.read,
            .edition = .rust2024,
        });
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
        const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
        const t = try rust.body.check(a, ts, &q, &h);
        var cache: rust.flow.Cache = .{};
        const result = try rust.flow.runWithItems(
            a,
            ts,
            &q,
            &cache,
            &h,
            &t,
            t.expr_ty[@backingInt(h.value)],
            .rust2024,
            true,
        );
        try testing.expect(result == .body);
        size.* = .{ result.body.blocks.len, result.body.statements.len };
    }
    for (0..2) |i| try testing.expectEqual(sizes[1][i] - sizes[0][i], sizes[2][i] - sizes[1][i]);
}

// Nothing runs these: the audit of their drops is the test.
test "rust.flow the audit owes nothing for a reference or for a variant that a match ruled out" {
    var rows: @import("../programs.zig").Rows = .{};
    const traits =
        "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} enum R<T,E>{Ok(T),Err(E)} fn any<T>()->T{loop{}} ";
    const many = comptime blk: {
        var text: []const u8 = "enum A<T>{";
        for (0..32) |i| text = text ++ std.fmt.comptimePrint("V{d}(u8),", .{i});
        break :blk text;
    };
    const go =
        " fn go<T>(a:A<T>)->R<T,u8>{match a {A::S(s)=>R::Ok(s),A::V3(o)=>R::Err(o),_=>R::Err(1)}} fn f()->i32{if false {go::<D>(any());} 1}";
    inline for (.{
        "struct N<'a>(D,&'a mut D); fn eat(_:D){} fn go(n:N,d:D){eat(n.0); *n.1=d;} fn f()->i32{if false {go(any(),any());} 1}",
        many ++ "S(T)}" ++ go,
        many ++ "S(T),W(T)}" ++ go,
        "enum A<T>{B(T),V3(u8),S(T)}" ++ go,
    }) |row| rows.check(@import("../programs.zig").expectSourceIn(.rust2024, traits ++ row, 1));
    try rows.end();
}

// The digits are the destructors in the order that rustc runs them: 7 and 8 are those of types with a lifetime.
test "rust.flow a value with a lifetime is dropped once, also after a match took its enum apart" {
    var rows: @import("../programs.zig").Rows = .{};
    const traits =
        "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} #[lang=\"drop_glue\"] unsafe fn glue<T:PointeeSized>(_:&mut T){} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} struct S<'a>(D,&'a i32); impl Drop for S<'_>{fn drop(&mut self){unsafe{*self.0.0=*self.0.0*10+7;}}} struct R<'a>{s:O<S<'a>>,l:*mut i32} impl<'a> Drop for R<'a>{fn drop(&mut self){unsafe{*self.l=*self.l*10+8;}}} enum O<T>{Some(T),None} enum E<T,U>{Ok(T),Err(U)} fn some<'a>(l:*mut i32,k:&'a i32)->O<S<'a>>{O::Some(S(D(l,1),k))} fn up<T>(o:O<T>)->T{match o{O::Some(v)=>v,O::None=>loop{}}} fn ok<T,U>(e:E<T,U>)->O<T>{match e{E::Ok(v)=>O::Some(v),E::Err(_)=>O::None}} ";
    inline for (.{
        .{
            "fn go(l:*mut i32,c:bool){let k=3; let r=R{s:some(l,&k),l}; if c {let _x=up(O::Some(r)); unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}",
            6871,
            58716,
        },
        .{
            "fn go(l:*mut i32,c:bool){let k=3; let e=if c {E::Ok(R{s:some(l,&k),l})} else {E::Err(some(l,&k))}; let _o=ok(e); unsafe{*l=*l*10+6;}}",
            716,
            6871,
        },
        .{
            "fn go(l:*mut i32,c:bool){let k=3; let mut r=R{s:some(l,&k),l}; if c {r.s=O::None;} unsafe{*l=*l*10+6;}}",
            6871,
            7168,
        },
        .{
            "fn go(l:*mut i32,c:bool){let k=3; let mut o=O::None; let mut n=0; loop{match o{O::None=>{o=O::Some(R{s:some(l,&k),l}); if c {if n==0 {n=1; o=O::None;}}} O::Some(_)=>break}} unsafe{*l=*l*10+6;}}",
            6871,
            8716871,
        },
        .{
            "fn go(l:*mut i32,c:bool){let k=3; let mut o=O::None; let p=&mut o as *mut O<R<'_>>; if let O::None=o {if c {let r=&mut o; *r=O::Some(R{s:some(l,&k),l});}} let _=p; unsafe{*l=*l*10+6;}}",
            6,
            6871,
        },
        .{
            "fn go(l:*mut i32,c:bool){let k=3; let o=if c {some(l,&k)} else {O::None}; if let O::Some(ref s)=o {unsafe{*l=*l*10+*s.1;}} unsafe{*l=*l*10+6;}}",
            6,
            3671,
        },
        .{
            "fn half<T,U>(e:E<T,U>,c:bool)->O<U>{match e{E::Ok(_)=>O::None,E::Err(u)=>if c {O::Some(u)} else {O::None}}} fn go(l:*mut i32,c:bool){let k=3; let _a=half(E::<S<'_>,_>::Err(R{s:some(l,&k),l}),c); let _b=half(E::<_,D>::Ok(S(D(l,2),&k)),c); unsafe{*l=*l*10+6;}}",
            871726,
            726871,
        },
        .{
            "fn two<'a>(e:E<(S<'a>,D),D>)->O<D>{match e{E::Ok((_,d))=>O::Some(d),E::Err(d)=>O::Some(d)}} fn go(l:*mut i32,c:bool){let k=3; let _a=two(if c {E::Ok((S(D(l,1),&k),D(l,2)))} else {E::Err(D(l,4))}); unsafe{*l=*l*10+6;}}",
            64,
            7162,
        },
        .{
            "fn go(l:*mut i32,c:bool){let k=3; let r=R{s:some(l,&k),l}; let g=move ||{let _x=&r; 5}; if c {let _h=O::Some(g); unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}",
            6871,
            58716,
        },
        .{
            "fn go(l:*mut i32,c:bool){let k=3; let o=O::Some(R{s:some(l,&k),l}); let g=move ||{match o{O::Some(r)=>{let _r=r; unsafe{*l=*l*10+5;}} O::None=>{}}}; if c {g();} unsafe{*l=*l*10+6;}}",
            6871,
            58716,
        },
        .{
            "struct W<'a>(O<S<'a>>,*mut i32); impl Drop for W<'_>{fn drop(&mut self){let l=self.1; let g=|s:&S<'_>|{unsafe{*l=*l*10+*s.1;}}; match self.0{O::Some(ref s)=>g(s),O::None=>{}}}} fn go(l:*mut i32,c:bool){let k=3; let w=W(if c {some(l,&k)} else {O::None},l); let _z=ok(E::<_,D>::Ok(w)); unsafe{*l=*l*10+6;}}",
            6,
            6371,
        },
    }) |row| {
        inline for (.{ "false", "true" }, .{ row[1], row[2] }) |c, expected| {
            rows.check(@import("../programs.zig").expectSourceIn(
                .rust2024,
                traits ++ row[0] ++ " fn f()->i32{let mut n=0; go(&mut n," ++ c ++ "); n}",
                expected,
            ));
        }
    }
    try rows.end();
}
