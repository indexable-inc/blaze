//! Whole small programs, from source to native code.
const std = @import("std");
const mono = @import("../mono/mod.zig");
const compile = @import("../compile.zig");
const ids = @import("../ids.zig");
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
const calling = @import("../../codegen/tests/calling.zig");

/// A table of programs, all of which run, so that one run names every row that fails:
/// `rows.check(expectSource(..))` for each, then `try rows.end()`.
pub const Rows = struct {
    failed: usize = 0,

    /// The program prints its own source.
    pub fn check(rows: *Rows, result: anyerror!void) void {
        result catch |err| {
            debug.print("row failed: {t}\n", .{err});
            rows.failed += 1;
        };
    }

    /// One line for a row that is wrong. `note` says what else was found.
    pub fn wrong(rows: *Rows, source: []const u8, expected: []const u8, got: []const u8, note: []const u8) void {
        debug.print("row failed: {s} | expected {s}, got {s} {s}\n", .{ source, expected, got, note });
        rows.failed += 1;
    }

    pub fn end(rows: Rows) !void {
        if (rows.failed != 0) return error.RowsFailed;
    }
};

/// Add the coordinator's reduced program as a call to expectSource. Supply
/// an f() -> i32 and any additional declarations its body needs.
/// The lang items that `expectSource` declares.
pub const items = mono.fixture_items;

pub fn expectSource(source: []const u8, expected: i32) !void {
    return expectSourceIn(.rust2024, source, expected);
}

/// `prefix` declares the lang items.
pub fn expectProgram(prefix: []const u8, source: []const u8, expected: i32) !void {
    return expectProgramIn(.rust2024, prefix, source, expected);
}

pub fn expectSourceIn(edition: ids.Edition, source: []const u8, expected: i32) !void {
    return expectProgramIn(edition, items, source, expected);
}

pub fn expectProgramIn(edition: ids.Edition, prefix: []const u8, source: []const u8, expected: i32) !void {
    const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }";
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{ .cfg = &.{.{ .key = "target_has_atomic", .value = "128" }} };
    errdefer debug.print("source {s} fault {?s}\n", .{ source, product.fault });
    try compile.singleEdition(a, try mem.concat(a, u8, &.{ prefix, source, entry }), null, &product, edition);
    var code = try calling.publish(a, &product.module);
    defer code.deinit();
    const run = try code.getFn(*const fn () callconv(.c) i32, 0);
    try testing.expectEqual(expected, run());
}

/// `src` uses the crate `dep`.
pub fn expectAcross(dep: []const u8, src: []const u8, editions: [2]ids.Edition, expected: i32) !void {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try @import("../session.zig").Session.init(a, &.{});
    var product: mono.Product = .{ .cfg = &.{.{ .key = "target_has_atomic", .value = "128" }} };
    errdefer debug.print("{t} {t}: {s} fault {?s}\n", .{ editions[0], editions[1], src, product.fault });
    const macros = try compile.add(&s, dep, &product, editions[0], &.{});
    try compile.onTop(a, &s, src, null, &product, editions[1], &.{.{ .name = "dep", .crate = macros }});
    var code = try calling.publish(a, &product.module);
    defer code.deinit();
    try testing.expectEqual(expected, (try code.getFn(*const fn () callconv(.c) i32, 0))());
}

test "rust.code reify a function item from a lowered source program" {
    try expectSource("fn leaf()->i32 {37} fn f()->i32{let p:fn()->i32=leaf; p()}", 37);
    try expectSource(
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} struct Table{call:unsafe fn()->i32,at:*const ()} fn leaf()->i32{37} const T:Table=Table{call:leaf,at:leaf as fn()->i32 as *const ()}; fn f()->i32{let t=&T; let p=leaf as fn()->i32 as *const (); if t.at==p {unsafe{(t.call)()}} else {0}}",
        37,
    );
    try expectSource("fn leaf()->i32 {41} fn pass(p:fn()->i32)->fn()->i32{p} fn f()->i32{pass(leaf)()}", 41);
}

test "rust.code a trait method whose result is an associated type is cast to a function pointer" {
    // As `i64::bitor as fn(i64, i64) -> i64`, with an impl for each right-hand side.
    const ops =
        "trait B<R = Self> { type O; fn m(self, r: R) -> Self::O; } impl B for i64 { type O = i64; fn m(self, r: i64) -> i64 { r } } impl<'a> B<&'a i64> for i64 { type O = i64; fn m(self, r: &'a i64) -> i64 { *r } } ";
    try expectSource(ops ++ "fn f() -> i32 { let p = i64::m as fn(i64, i64) -> i64; p(1, 37) as i32 }", 37);
    try expectSource(ops ++ "fn f() -> i32 { let p = <i64 as B>::m as fn(i64, i64) -> i64; p(1, 37) as i32 }", 37);
    try expectSource(
        ops ++
            "fn g(p: fn(i64, i64) -> i64) -> i64 { p(1, 37) } fn f() -> i32 { g(i64::m as fn(i64, i64) -> i64) as i32 }",
        37,
    );
}

test "rust.body statement macros that end in themselves are flat" {
    // One statement a round: more rounds than a body may nest, and a `let` that the next round and `n` see.
    const ones: [600]u8 = @bitCast(@as([300][2]u8, @splat(" 1".*)));
    try expectProgram(
        "#![recursion_limit=\"400\"]" ++ items,
        "macro_rules! put { ($v:ident) => {}; ($v:ident $t:tt $($r:tt)*) => { let $v=$t; put!($v $($r)*); } } fn f()->i32{let n=2; put!(n" ++ ones ++ " 37); n}",
        37,
    );
}

test "rust.names a captured path needs no `::` before its arguments, also after another macro handed it on" {
    try expectSource(
        "struct V<T,U>{t:T,u:U} impl V<u8,u16>{fn new(n:i32)->i32{n}} macro_rules! comma{(,)=>{u16}} macro_rules! call{($p:path)=>{$p(37)}} macro_rules! hand{($($t:tt)*)=>{$($t)*(0)}} macro_rules! on{($p:path)=>{hand!($p)}} fn f()->i32{on!(V<u8,u16>::new); call!(V<u8,comma![,]>::new)}",
        37,
    );
}

const tracked_caller =
    \\#![no_main]
    \\#[lang="sized"] trait Sized {}
    \\#[lang="panic_location"] struct Location<'a> { filename: &'a str, line: u32, col: u32 }
    \\#[rustc_intrinsic] fn caller_location() -> &'static Location<'static>;
    \\#[track_caller] fn tracked() -> i32 { caller_location().line as i32 }
    \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
    \\
;

test "rust.names a tracked call made by a transparent foreign macro reports the invocation" {
    const dep =
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro call($f:ident) { $f() }
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro pass($($t:tt)*) { $($t)* }
    ;
    const editions = [2]ids.Edition{ .rust2024, .rust2024 };
    try expectAcross(dep, tracked_caller ++ "dep::pass!(\n    tracked()\n) }", editions, 8);
    try expectAcross(dep, tracked_caller ++ "dep::call!(\n    tracked\n) }", editions, 7);
}

const SpanProbe = @import("../host/expander.zig").SpanProbe;

test "rust.host procedural spans on generated parentheses report the invocation to tracked calls" {
    for (SpanProbe.sites) |span| {
        try expectTracked(
            .{ .answer = .{ .parens = span } },
            tracked_caller ++ "provider::invoke!(\n    tracked\n) }",
            7,
        );
    }
    try expectTracked(.{ .answer = .forward }, tracked_caller ++ "provider::invoke!(\n    tracked()\n) }", 8);
}

fn expectTracked(reply: SpanProbe, source: []const u8, line: i32) !void {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var probe = reply;
    const c = try probe.build(a, source);
    var product: mono.Product = .{};
    try compile.compile(a, &.{ c.options.deps[0].crate, c }, c, null, &product);
    var code = try calling.publish(a, &product.module);
    defer code.deinit();
    try testing.expectEqual(line, (try code.getFn(*const fn () callconv(.c) i32, 0))());
    const buffer = @import("../names/places_fixture.zig").newest(c);
    const tags = c.view(buffer).tokens.tags;
    const open = mem.findScalar(@TypeOf(tags[0]), tags, .l_paren) orelse return error.MissingParenthesis;
    const spot = try c.find(.{ .buffer = buffer, .node = .none }, @intCast(open)) orelse return error.MissingLocation;
    try testing.expectEqual(@as(u32, @intCast(line)), spot.line());
    try testing.expectEqual(reply.answer == .parens, spot.expanded);
    const origin = c.view(buffer).origin(@intCast(open));
    const direct = try c.findOrigin(origin) orelse return error.MissingOrigin;
    try testing.expectEqual(spot, direct);
}

test "rust.names an argument of a macro is read in the edition of the crate that wrote it" {
    const dep =
        "#[macro_export] macro_rules! join { ($l:expr, $r:expr $(,)?) => { $l | $r } } #[macro_export] macro_rules! either { ($a:ty | $b:ty) => { 1 } }";
    const caller = items ++
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} struct Rate(i32); fn paid(n: i32) -> i32 using rate: &Rate { n | rate.0 } #[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { let four = Rate(4); ";
    for ([_]ids.Edition{ .rust2018, .rust2021, .rust2024, .blaze }) |writer| {
        try expectAcross(dep, caller ++ "dep::join!(with rate = &four { paid(32) }, 1) }", .{ writer, .blaze }, 37);
        try expectAcross(
            dep,
            caller ++ "dep::join!({ with rate = &four { paid(1) } }, with rate = &four { paid(32) }) }",
            .{ writer, .blaze },
            37,
        );
    }
    // After a type the `|` belongs to the older macro.
    try expectAcross(dep, caller ++ "four.0 | 32 | dep::either!(i32 | u32) }", .{ .rust2024, .blaze }, 37);
}

test "rust.code a place without a value stands for one of any type" {
    try expectSource(
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} enum Way{Known(i32),Gone(!)} struct Big(i64,i64,i64); fn big(x:&!)->Big{*x} fn open(w:&Way)->i32{match w{Way::Known(n)=>*n,Way::Gone(x)=>if big(x).1==0{*x}else{let y: ! = *x;y}}} fn f()->i32{open(&Way::Known(37))}",
        37,
    );
    // A variant without values has no tag when it comes before the ones that have, and code can still name it.
    try expectSource(
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} enum W<T>{Gone(T),Two(bool),N} fn make<T:Duplicable>(x:&T)->W<T>{W::Gone(*x)} fn code<T>(w:W<T>)->i32{match w{W::Two(true)=>37,W::Two(false)=>1,W::N=>2,W::Gone(_)=>3}} enum Way{Known(i32),Gone(!)} fn open(w:&Way)->i32{match w{Way::Known(n)=>*n,Way::Gone(x)=>code(make(x))}} fn f()->i32{code(W::<!>::Two(true))+code(W::<!>::N)-2+open(&Way::Known(0))}",
        37,
    );
}

test "rust.code an enum behind pointers and elements that no step names" {
    // No value of an enum's own type is anywhere: that would record its layout. Each row has one way to it.
    const declared =
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} #[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U; #[repr(i32)] enum E{A=5,B=6} ";
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    for ([_][]const u8{
        "fn see(x:&&E)->i32{match **x{E::A=>1,E::B=>37}} fn f()->i32{let n=6; let p=&n; see(unsafe{transmute(&p)})}",
        "fn see(x:&&&E)->i32{match x{E::A=>1,E::B=>37}} fn f()->i32{let n=6; let p=&n; let q=&p; see(unsafe{transmute(&q)})}",
        "fn see(x:&[&E;2])->i32{let [_,e]=x; match **e{E::A=>1,E::B=>37}} fn f()->i32{let n=6; let p=[&5,&n]; see(unsafe{transmute(&p)})}",
    }) |source| rows.check(expectSource(try mem.concat(arena.allocator(), u8, &.{ declared, source }), 37));
    try rows.end();
}

// The lifetimes of the two binders differ in number: `T` holds one of them.
test "rust.code a value that holds an fn pointer passes for one whose binder has fewer lifetimes" {
    const more =
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} enum Op<T>{No,Yes(T)} struct Two<T>(T,i64,i64); struct M<T>{j:Op<fn(&T)->i32>,k:Two<fn(&T)->i32>} fn see(x:&&i32)->i32{**x} fn no(_:&&i32)->i32{0} " ++
        "fn run<T>(j:Op<fn(&T)->i32>,x:&T)->i32{match j{Op::Yes(g)=>g(x),Op::No=>1}} ";
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var rows: Rows = .{};
    for ([_][]const u8{
        "fn on(j:Op<fn(&&i32)->i32>)->i32{let n=37; run::<&i32>(j,&&n)} fn f()->i32{on(Op::Yes(see))}",
        "fn set(m:&mut M<&i32>,j:Op<fn(&&i32)->i32>,k:Two<fn(&&i32)->i32>){m.j=j; m.k=k;} fn f()->i32{let n=30; let q=&n; let mut m:M<&i32>=M{j:Op::No,k:Two(no,1,2)}; set(&mut m,Op::Yes(see),Two(see,3,4)); let g=m.k.0; g(&q)+(m.k.1+m.k.2) as i32}",
        "fn arr<'a>(j:[fn(&&i32)->i32;3])->[fn(&&'a i32)->i32;3]{j} fn tup<'a>(j:(i64,fn(&&i32)->i32,i64))->(i64,fn(&&'a i32)->i32,i64){j} fn f()->i32{let n=18; let [_,g,_]=arr([no,see,no]); let h=tup((1,see,1)).1; g(&&n)+h(&&n)+1}",
        "const fn keep<'a>(j:[fn(&&i32)->i32;3])->(i64,[fn(&&'a i32)->i32;3]){(1,j)} const K:(i64,[fn(&&'static i32)->i32;3]) =keep([no,see,no]); fn f()->i32{let [_,g,_]=K.1; g(&&37)}",
    }) |source| rows.check(expectSource(try mem.concat(arena.allocator(), u8, &.{ more, source }), 37));
    try rows.end();
}

test "rust.code scalar record arguments and returns preserve the field" {
    const traits =
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} ";
    inline for (.{
        "struct Number { value:i32 } fn pass(n:Number)->Number { n } fn f()->i32{ pass(Number { value: 37 }).value }",
        "struct Number { value:i32 } fn put(n:&mut Number,v:Number){*n=v;} fn f()->i32{let mut x=Number{value:0}; put(&mut x,Number{value:37});x.value}",
        "struct Number { value:i32 } fn make()->Number{Number{value:37}} fn put(n:&mut Number){*n=make();} fn f()->i32{let mut x=Number{value:0}; put(&mut x);x.value}",
        "#[repr(C)] struct At{p:*const i32} extern \"C\" fn pass(a:At)->At{a} fn f()->i32{let x=37; unsafe{*pass(At{p:&raw const x}).p}}",
        "struct Empty {} fn pass(e:Empty)->Empty { e } fn take(e:Empty,n:i32)->i32{n} fn f()->i32{ take(pass(Empty {}),37) }",
    }) |source| try expectSource(traits ++ source, 37);
}

test "rust.code aggregates of every layout" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const traits =
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} #[lang=\"panic_bounds_check\"] fn bounds(i:usize,n:usize)->!{loop{}} ";
    const turn =
        "#[rustc_intrinsic] unsafe fn transmute_unchecked<T,U>(x:T)->U; unsafe fn turn<T,U>(x:T)->U{unsafe{transmute_unchecked(x)}} ";
    const shape = "enum Shape{Dot,Rect(i32,i32,bool),Ball{r:u64}} ";
    const area_fn =
        "fn area(s:&Shape)->i32{match s{Shape::Dot=>1,Shape::Rect(w,h,b)=>if *b {*w * *h} else {0},Shape::Ball{r}=>*r as i32}} ";
    var failed: usize = 0;
    const three = "struct P { a:u32, b:u32, c:i32 } ";
    const mixed = "struct M { a:u8, b:u64, c:u16, d:i32 } ";
    const nest = "struct T(u32,u8); struct N { t:T, q:u64, m:M } " ++ mixed;
    const make = "fn make(d:i32)->N{N{t:T(1,2),q:3,m:M{a:4,b:5,c:6,d}}} ";
    for ([_][]const u8{
        three ++ "fn make(c:i32)->P{P{a:1,b:2,c}} fn f()->i32{make(37).c}",
        three ++ "fn pass(p:P)->P{p} fn f()->i32{pass(P{a:1,b:2,c:37}).c}",
        three ++ "fn get(p:&P)->i32{p.c} fn f()->i32{let p=P{a:1,b:2,c:37}; get(&p)}",
        three ++ "fn put(p:&mut P,v:P){*p=v;} fn f()->i32{let mut p=P{a:1,b:2,c:3}; put(&mut p,P{a:1,b:2,c:37}); p.c}",
        three ++ "fn set(p:&mut P){p.c=37;} fn f()->i32{let mut p=P{a:1,b:2,c:3}; set(&mut p); p.c}",
        mixed ++ "fn f()->i32{let m=M{a:4,b:5,c:6,d:37}; let n=m; n.d}",
        nest ++ make ++ "fn f()->i32{make(37).m.d}",
        nest ++ make ++ "fn f()->i32{let n=make(37); let m=n.m; m.d}",
        nest ++ make ++ "fn get(n:&N)->i32{n.m.d} fn f()->i32{get(&make(37))}",
        nest ++
            make ++
            "fn put(n:&mut N,t:T){n.t=t; n.m.d=37;} fn f()->i32{let mut n=make(1); put(&mut n,T(8,9)); n.m.d}",
        // The evaluator builds the same shapes.
        three ++ "const fn make(c:i32)->P{P{a:1,b:2,c}} const K:i32=make(37).c; fn f()->i32{K}",
        nest ++ "const " ++ make ++ "const K:i32=make(37).m.d; fn f()->i32{K}",
        "const fn make(c:i32)->(u8,(u64,i32,u8)){(1,(2,c,3))} const K:i32=(make(37).1).1; fn f()->i32{K}",
        "enum E{A,B(i32)} const fn get(e:E)->i32{match e{E::A=>1,E::B(n)=>n}} const K:i32=get(E::B(37)); fn f()->i32{K}",
        // A callee that changes its argument must not reach the caller's copy.
        "struct K{a:i32,b:i32,c:i32} fn eat(mut k:K)->i32{k.c=1; k.c} fn f()->i32{let k=K{a:0,b:0,c:36}; let n=K{a:0,b:0,c:k.c}; eat(k) + n.c}",
        "fn make(c:i32)->(u32,u8,i32){(1,2,c)} fn f()->i32{make(37).2}",
        "fn make(c:i32)->(u8,(u64,i32,u8)){(1,(2,c,3))} fn f()->i32{let t=make(37); let u=t.1; u.1}",
        "fn get(t:&(u8,i32))->i32{t.1} fn f()->i32{let t=(1u8,37); get(&t)}",
        "struct A{n:u8,a:[i32;5]} fn at(a:&A,i:usize)->i32{a.a[i]} fn f()->i32{at(&A{n:1,a:[1,2,3,37,5]},3)}",
        "struct S{n:u8,p:*const i32} fn get(s:S)->i32{unsafe{*s.p}} fn f()->i32{let x=37; let p:*const i32=&x; get(S{n:1,p})}",
        "struct Z{s:*const [i32],n:i32} fn at(z:&Z)->i32{unsafe{(*z.s)[1]}} fn f()->i32{let a=[1,37]; let s:&[i32]=&a; let s:*const [i32]=s; at(&Z{s,n:0})}",
        "enum E{A,B(i32),C} fn get(e:&E)->i32{match e{E::A=>1,E::B(n)=>*n,E::C=>2}} fn f()->i32{let e=E::B(37); get(&e)}",
        "enum E{A,B(i32),C} struct H{n:u8,m:u64,e:E} fn get(h:&H)->i32{match h.e{E::A=>1,E::B(_)=>2,E::C=>37}} fn f()->i32{let mut h=H{n:1,m:2,e:E::B(3)}; h.e=E::C; get(&h)}",
        "enum E{A,B(bool)} struct H{n:u8,m:u64,e:E} fn get(h:H)->i32{match h.e{E::A=>1,E::B(b)=>if b {37} else {2}}} fn f()->i32{get(H{n:1,m:2,e:E::B(true)})}",
        "enum O{N,S(fn()->i32)} fn x()->i32{30} fn get(o:O)->i32{match o{O::N=>7,O::S(p)=>p()}} fn f()->i32{get(O::S(x))+get(O::N)}",
        shape ++ area_fn ++ "fn f()->i32{area(&Shape::Rect(5,7,true))+area(&Shape::Dot)+area(&Shape::Ball{r:1})}",
        shape ++
            area_fn ++
            "fn pass(s:Shape)->Shape{s} fn f()->i32{area(&pass(Shape::Rect(5,7,true)))+area(&pass(Shape::Ball{r:2}))}",
        shape ++
            area_fn ++
            "fn grow(s:&mut Shape){match s{Shape::Dot=>{*s=Shape::Ball{r:9};},Shape::Rect(w,_,_)=>{*w=6;},Shape::Ball{r}=>{*r=4;}}} fn f()->i32{let mut a=Shape::Rect(5,5,true); grow(&mut a); let mut b=Shape::Ball{r:1}; grow(&mut b); let mut d=Shape::Dot; grow(&mut d); area(&a)+area(&b)+area(&d)-6}",
        shape ++
            "const " ++
            area_fn ++
            "const K:i32=area(&Shape::Rect(5,7,true))+area(&Shape::Dot)+area(&Shape::Ball{r:1}); fn f()->i32{K}",
        "enum R{Good(i32),Bad(i32)} fn go(n:i32)->R{if n>0 {R::Good(n)} else {R::Bad(n)}} fn get(r:R)->i32{match r{R::Good(n)=>n,R::Bad(n)=>n-1}} fn f()->i32{get(go(38))+get(go(0))}",
        "enum Maybe<T>{No,Yes(T)} struct P{a:u32,b:u64,c:i32} fn get(m:Maybe<P>)->i32{match m{Maybe::No=>7,Maybe::Yes(p)=>p.c}} fn f()->i32{get(Maybe::Yes(P{a:1,b:2,c:30}))+get(Maybe::No)}",
        // The tag is the bool's spare values, four bytes into the value.
        "enum W{A(u32,bool),B,C} fn get(w:W)->i32{match w{W::A(_,b)=>if b {30} else {1},W::B=>5,W::C=>2}} fn f()->i32{get(W::A(9,true))+get(W::B)+get(W::C)}",
        "enum In{X(i32),Y(u8)} enum Out{P(In),Q,S} fn get(o:&Out)->i32{match o{Out::P(In::X(n))=>*n,Out::P(In::Y(_))=>1,Out::Q=>2,Out::S=>3}} fn f()->i32{get(&Out::P(In::X(31)))+get(&Out::P(In::Y(8)))+get(&Out::Q)+get(&Out::S)}",
        "struct P{a:u32,b:u64,c:i32} enum E{A(*const P,u8),B} fn get(e:&E)->i32{match e{E::A(p,_)=>unsafe{(**p).c},E::B=>1}} fn f()->i32{let p=P{a:1,b:2,c:36}; get(&E::A(&p,3))+get(&E::B)}",
        "enum Never{} enum R{Good(i32),Bad(Never)} fn get(r:R)->i32{match r{R::Good(n)=>n,R::Bad(_)=>1}} fn f()->i32{get(R::Good(37))}",
        "enum U{A(()),B} fn get(u:U)->i32{match u{U::A(_)=>30,U::B=>7}} fn f()->i32{get(U::A(()))+get(U::B)}",
        "enum L{A([i32;3],u8),B(i64)} fn get(l:&L,i:usize)->i32{match l{L::A(a,_)=>a[i],L::B(_)=>0}} fn f()->i32{get(&L::A([1,37,3],2),1)+get(&L::B(5),0)}",
        // Only the pointer, or only the outer record, names the inner type.
        "struct In{a:u64,b:u32,c:i32} struct Out{n:u8,i:In} fn pass(o:&Out)->&Out{o} fn get(o:&Out)->i32{o.i.c} fn make(c:i32)->Out{Out{n:1,i:In{a:2,b:3,c}}} fn f()->i32{let mut a=make(1); a=make(37); get(pass(&a))}",
        "struct In{a:u64,c:i32} impl In{fn get(&self)->i32{self.c} fn set(&mut self,c:i32){self.c=c;}} struct Out{n:u64,i:In} fn go(o:&mut Out)->i32{o.i.set(37); o.i.get()} fn f()->i32{let mut o=Out{n:1,i:In{a:2,c:3}}; go(&mut o)}",
        turn ++
            "struct A{x:u32,y:u32,z:u32} struct B{b:[u8;12]} fn f()->i32{let b:B=unsafe{turn(A{x:1,y:37,z:3})}; b.b[4] as i32}",
        turn ++
            "struct A{x:u32,y:i32} fn f()->i32{let n:u64=unsafe{turn(A{x:1,y:37})}; let a:A=unsafe{turn(n)}; a.y+(n as i32)-1}",
        turn ++
            "struct A{a:u64,b:u64} fn f()->i32{let n:u128=unsafe{turn(A{a:30,b:7})}; let a:A=unsafe{turn(n)}; (a.a+a.b) as i32}",
        turn ++
            "enum M{N,S(fn()->i32)} fn x()->i32{37} fn f()->i32{let p:fn()->i32=x; let m:M=unsafe{turn(p)}; match m{M::N=>1,M::S(p)=>p()}}",
        turn ++ "fn f()->i32{let c:char=unsafe{turn(37u32)}; let b:bool=unsafe{turn(1u8)}; if b {c as i32} else {0}}",
        "fn stop()->!{loop{}} fn get(b:bool)->i32{if b {37} else {stop()}} fn f()->i32{get(true)}",
        "enum M{N,S((i32,u8))} fn stop()->!{loop{}} fn get(m:M)->(i32,u8){match m{M::S(t)=>t,M::N=>stop()}} fn f()->i32{get(M::S((37,1))).0}",
        turn ++
            "struct W{n:u32,s:[i32]} fn wide(a:&[i32;3])->&W{unsafe{turn((a,2usize))}} fn last(w:&W)->i32{match &w.s {[_,x]=>*x,_=>0}} fn f()->i32{last(wide(&[1,2,37]))}",
        turn ++
            "struct W{n:i32,s:[i32]} fn n(w:&W)->&i32{&w.n} fn f()->i32{let a=[37,2,3]; let w:&W=unsafe{turn((&a,2usize))}; *n(w)}",
        turn ++
            "struct W{s:[i32]} struct H<'a>(&'a W); fn get(h:H)->i32{match &h.0.s {[_,x]=>*x,_=>0}} fn f()->i32{let a=[1,37]; let s:&[i32]=&a; get(H(unsafe{&*(s as *const [i32] as *const W)}))}",
        turn ++
            "struct W{n:u32,s:[i32]} struct H<'a>{x:u64,y:u64,w:&'a W} fn len(w:&W)->i32{match &w.s {[_,_,x]=>*x,_=>0}} fn f()->i32{let a=[1,2,3,37]; let w:&W=unsafe{turn((&a,3usize))}; let h=H{x:1,y:2,w}; len(h.w)}",
        "enum E{A=5,B=-3,C,D=300} fn n(e:E)->i32{match e{E::A=>1,E::B=>6,E::C=>10,E::D=>20}} fn f()->i32{n(E::A)+n(E::B)+n(E::C)+n(E::D)}",
        "#[repr(i8)] enum E{A=-1,B=-128,C=127} fn n(e:&E)->i32{match e{E::A=>30,E::B=>5,E::C=>2}} fn f()->i32{n(&E::A)+n(&E::B)+n(&E::C)}",
        "#[repr(u8)] enum E{A(i32)=200,B{x:i32,y:i32}=7,C} fn n(e:E)->i32{match e{E::A(x)=>x,E::B{x,y}=>x-y,E::C=>4}} fn f()->i32{n(E::A(30))+n(E::B{x:5,y:2})+n(E::C)}",
        "const K:u8=6; #[repr(u8)] enum E<'a,T>{A(T)=200,B(&'a T)=K+1,C} fn n<T>(e:&E<T>)->i32{match e{E::A(_)=>30,E::B(_)=>5,E::C=>2}} fn f()->i32{n(&E::A(1u8))+n(&E::B(&1u64))+n::<u8>(&E::C)}",
        "trait H{type O;} enum M{N,S(i32)} impl H for u8{type O=M;} enum E<X:H>{A(X::O),B} struct G<X:H>{o:X::O} fn n(e:&E<u8>)->i32{match e{E::A(M::S(x))=>*x,E::A(M::N)=>5,E::B=>1}} fn g<X:H<O=M>>(g:G<X>)->i32{match g{G{o:M::S(x)}=>x,G{o:M::N}=>2}} fn f()->i32{n(&E::A(M::S(20)))+n(&E::A(M::N))+n(&E::B)+g(G::<u8>{o:M::S(9)})+g(G::<u8>{o:M::N})}",
        "const K:isize=30; enum E{A=K+1,B} enum One{A=9} fn n(e:E)->i32{match e{E::A=>1,E::B=>36}} fn o(e:One)->i32{match e{One::A=>0}} fn f()->i32{n(E::A)+n(E::B)+o(One::A)}",
        "#[repr(i8)] enum E{A=-1,B=127} enum F{A=300,B} fn f()->i32{(E::A as i32)+(E::B as i32)+(F::B as i32)-390}",
        "#[rustc_intrinsic] const fn discriminant_value<T>(x:&T)->isize; enum E{A=-5,B=42} fn v(e:&E)->isize{discriminant_value(e)} fn f()->i32{(v(&E::A)+v(&E::B)) as i32}",
        "struct P{x:i32,y:u64,z:u8} fn f()->i32{let mut i=1; let mut a=[P{x:1,y:2,z:3},P{x:4,y:5,z:6}]; a[i].x=30; i=0; a[1].z=5; a[i].x+a[1].x+(a[1].z as i32)+1}",
        "fn len(s:&str)->i32{let b:&[u8]=unsafe{&*(s as *const str as *const [u8])}; match b {[_,_,_]=>3,_=>0}} fn f()->i32{let i=1; let a=[\"ab\",\"abc\"]; let s:&[&str]=&a; len(s[i])+len(a[1])+31}",
        "fn f()->i32{let mut a=[[1,2,3],[4,5,6]]; let i=1; a[i][2]=30; let r=&mut a; r[i][0]=7; a[1][2]+a[1][0]}",
        "fn f()->i32{let x=30; let y=7; let i=0; let a=[&x,&y]; let r=&a; *a[i]+*r[1]}",
        "struct P{x:i32,y:u64,z:u8} impl Duplicable for P{} fn f()->i32{let n=2; let a=[P{x:9,y:2,z:3};4]; a[0].x+a[1].x+a[n].x+a[3].x+1}",
        "struct B{b:[u64;20],x:i32} impl Duplicable for B{} fn f()->i32{let n=2; let mut v=B{b:[3;20],x:9}; v.b[19]=1; let a=[v;4]; a[0].x+a[1].x+a[n].x+a[3].x+(a[3].b[19] as i32)}",
        // A write to a constant changes a copy that nobody sees. Reading it needs no copy.
        "const T:[i32;4]=[1,2,30,7]; fn f()->i32{let i=2; T[i]=5; T[i]+=1; T[i]+T[3]}",
        "const T:[i32;4]=[1,2,30,7]; fn at(i:usize)->i32{let mut t=T; t[i]=5; let r=&mut T[i]; *r+=1; T[i]+t[i]+*r-T[i]} fn f()->i32{at(2)+at(0)-6}",
        "struct C{t:[(u8,i32);3],n:i32} const K:C=C{t:[(1,2),(3,30),(5,6)],n:7}; fn at(i:usize)->i32{match K.t[i] {(3,x)=>x,(_,x)=>x-x}} fn f()->i32{let (a,_)=K.t[0]; at(1)+at(2)+K.n+(a as i32)-1}",
        "fn at(i:usize)->i32{[4,30,7][i]} fn f()->i32{at(1)+at(2)}",
        "enum E{N,S(i32,u8)} fn f()->i32{let i=1; let a=[E::N,E::S(37,2)]; match &a[i] {E::S(x,_)=>*x,E::N=>0}}",
        "enum E{N,S(i32,u8)} impl Duplicable for E{} fn f()->i32{let i=1; let a=[E::N,E::S(37,2)]; match a[i] {E::S(x,_)=>x,E::N=>0}}",
        "struct P{x:i32,y:u64,z:u8} fn last(s:&[P])->i32{match s {[..,p]=>p.x,_=>0}} fn f()->i32{let a=[P{x:1,y:2,z:3},P{x:37,y:5,z:6}]; last(&a)}",
        "struct S<'a>{n:u64,k:u64,s:&'a [i32]} fn f()->i32{let v=[1,37]; let i=1; let a=[S{n:1,k:2,s:&v},S{n:3,k:4,s:&v}]; let r=&a; r[i].s[i]}",
        "fn f()->i32{let a=[(1u8,2i32),(3,37)]; let i=1; let [x,_]=[a[i],a[0]]; x.1}",
        "fn f()->i32{let mut a=[(1i32,2i32),(3,37)]; a=[a[1],a[0]]; a[0].1}",
        "enum One{A} fn get(o:&One)->i32{match o{One::A=>37}} fn f()->i32{get(&One::A)}",
        "fn pick(t:&mut (u8,i32))->&mut i32{&mut t.1} fn f()->i32{let mut t=(1u8,3); *pick(&mut t)=37; t.1}",
        "fn put(n:&mut i32){*n=37;} fn f()->i32{let mut t=(1u8,3); put(&mut t.1); t.1}",
        "fn f()->i32{let u=(); let v=u; let w=[v;2]; let x=(w[1],37); x.1}",
        "#[rustc_intrinsic] const unsafe fn offset<P,D>(p:P,d:D)->P; fn f()->i32{let a=[1,7,30]; let p:*const i32=&a[0]; unsafe{let q=offset(p,2usize); *q+*offset(q,-1isize)}}",
    }) |source| expectSource(try mem.concat(arena.allocator(), u8, &.{ traits, source }), 37) catch |err| {
        debug.print("aggregate case {t}: {s}\n", .{ err, source });
        failed += 1;
    };
    const callable = mono.closure_fixture[0..comptime mem.indexOf(
        u8,
        mono.closure_fixture,
        "#[unsafe(no_mangle)]",
    ).?] ++
        "impl Duplicable for bool {} #[lang=\"drop\"] trait Dispose {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} ";
    for ([_][]const u8{
        // A closure is a record: passed, held in a struct, captured by another.
        "fn go<F:Fn(i32)->i32>(g:F)->i32{g(36)} fn f()->i32{go(|x:i32|x+1)}",
        "fn up(x:i32)->i32{x+1} fn go<F:FnOnce(i32)->i32>(g:F)->i32{g(36)} fn f()->i32{go(up)}",
        "fn up(x:i32)->i32{x+1} fn go<F:Fn(i32)->i32>(g:F)->i32{g(36)} fn f()->i32{let p:fn(i32)->i32=up; go(p)}",
        "fn go<F:FnOnce(i32)->i32>(g:F)->i32{g(36)} fn f()->i32{let n=1; go(|x:i32|x+n)}",
        "struct P(i32,bool); fn go<F:FnOnce(i32,bool)->P>(g:F)->P{g(37,true)} fn f()->i32{go(P).0}",
        "enum E{A(i32),B} fn go<F:Fn(i32)->E>(g:F)->E{g(37)} fn f()->i32{match go(E::A){E::A(n)=>n,E::B=>0}}",
        "fn go<F:FnMut(i32)>(mut g:F){g(30)} fn once<F:FnOnce(i32)>(g:F){g(6)} fn f()->i32{let mut n=1; go(|x:i32|n=n+x); once(|x:i32|n=n+x); n}",
        "struct H<F>{n:u8,g:F} fn go<F:Fn(i32)->i32>(h:H<F>)->i32{(h.g)(30)} fn f()->i32{let a=5; let b=2; go(H{n:1,g:move |x:i32|x+a+b})}",
        "struct H<F>{n:i32,g:F} fn go<F:Fn(i32)->i32>(h:&H<F>)->i32{(h.g)(h.n)} fn f()->i32{go(&H{n:36,g:|x:i32|x+1})}",
        "fn f()->i32{let a=30; let b=1u8; let c=6u64; let g=move |x:i32|x+a+(b as i32)+(c as i32); let h=move |y:i32|g(y); h(0)}",
        "fn go<F:FnMut(i32)>(mut g:F){g(30); g(6);} fn f()->i32{let mut n=1; go(|x:i32|n=n+x); n}",
        "fn go<F:Fn(i32)->i32>(g:F)->i32{g(4)} fn f()->i32{let a=[3,30]; let s:&[i32]=&a; go(|x:i32|match *s{[a,b]=>a+b+x,_=>0})}",
        // The type of an instance can borrow a closure, which holds lifetimes that no type names.
        "impl<A:Tuple,F:FnMut<A>> FnOnce<A> for &mut F{type Output=F::Output; extern \"rust-call\" fn call_once(self,a:A)->F::Output{(*self).call_mut(a)}} impl<A:Tuple,F:FnMut<A>> FnMut<A> for &mut F{extern \"rust-call\" fn call_mut(&mut self,a:A)->F::Output{(**self).call_mut(a)}} fn go<F:FnMut(i32)>(mut g:F){g(30); g(6);} fn f()->i32{let mut n=1; let mut g=|x:i32|n=n+x; go(&mut g); n}",
        // A function item inside a type names the item that runs, as its value does.
        "trait Up{fn up(self)->i32;} impl Up for i32{fn up(self)->i32{self+1}} struct H<F>{n:i32,g:F} fn go<F:Fn(i32)->i32>(g:F,p:(F,i32))->i32{g(p.1)} fn f()->i32{let h=H{n:0,g:<i32 as Up>::up}; go(h.g,(<i32 as Up>::up,36))}",
    }) |source| expectProgram(callable, source, 37) catch |err| {
        debug.print("aggregate case {t}: {s}\n", .{ err, source });
        failed += 1;
    };
    try testing.expectEqual(0, failed);
}

test "rust.body float literals read the same with and without separators" {
    try expectSource(
        "fn f()->i32{ let x=3_7.2__5_f64; let y=37.25; let z=3_7f64; if x==y { z as i32 } else { 0 } }",
        37,
    );
}

test "rust.code a framework import reaches the library its block names" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const t = testing;
    const head =
        \\#![feature(no_core,lang_items)]
        \\#![no_core]
        \\#![no_main]
        \\#[lang="pointee_sized"] pub trait PointeeSized {}
        \\#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
        \\#[lang="sized"] pub trait Sized: MetaSized {}
        \\
    ;
    const tail =
        \\ unsafe extern "C" { #[link_name="CFStringConvertEncodingToWindowsCodepage"] fn page(x:u32)->i32; }
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { unsafe { page(134217984) } }
    ;
    inline for (.{
        .{ "#[link(name=\"CoreFoundation\", kind=\"framework\")]", null },
        .{ "#[link(kind=\"framework\", name=\"CoreFoundation\",)]", null },
        .{ "#[link(name=\"z\", modifiers=\"+verbatim\")]", "z" },
        .{ "#[link(name=\"c\")] #[link(name=\"CoreFoundation\", kind=\"framework\")]", null },
        .{ "#[link(name=\"nowhere\")]", "nowhere" },
        .{ "#[link(name=\"nowhere\", kind=\"static\")]", "nowhere" },
        .{ "#[link(wasm_import_module=\"env\")] #[link(name=\"CoreFoundation\", kind=\"framework\")]", null },
        .{ "#[link(name=\"z\")] #[link(name=\"objc\", kind=\"dylib\")]", "libz.1.dylib or libobjc.A.dylib" },
        .{ "#[link(name=\"CoreFoundation\", kind=\"static\")]", "CoreFoundation" },
        .{ "#[cfg_attr(all(), link(name=\"nowhere\"))]", "nowhere" },
        // As psm has it.
        .{
            "macro_rules! item { ($($t:tt)+) => { unsafe extern \"C\" $($t)+ } } item! { { #![cfg_attr(all(), link(name=\"nowhere\"))] #[link_name=\"CFStringConvertEncodingToWindowsCodepage\"] fn page(x:u32)->i32; } } #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { unsafe { page(134217984) } }",
            "nowhere",
        },
        .{ "#[link(name=\"z\", kind=\"own\")]", error.NameFault },
        .{ "#[link(kind=\"framework\")]", error.GapLinkedLibrary },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer debug.print("{s}: {?s}\n", .{ case[0], out.fault });
        const written = comptime mem.startsWith(u8, case[0], "macro_rules!");
        const answer = compile.single(a, head ++ case[0] ++ if (written) "" else tail, null, &out);
        if (@typeInfo(@TypeOf(case[1])) == .error_set) {
            try t.expectError(case[1], answer);
            continue;
        }
        try answer;
        const missing = try @import("../mono/linked.zig").unlinked(&out.module);
        if (@as(?[]const u8, case[1])) |library| {
            // It has code, and no image.
            try t.expectEqualStrings(library, missing.?.library.?);
            try t.expectEqualStrings("CFStringConvertEncodingToWindowsCodepage", missing.?.name);
            var code = try @import("../../codegen/aarch64.zig").compileForTest(a, &out.module);
            try t.expectError(error.UnresolvedExternSymbol, @import("../../codegen/jit.zig").JitArena.load(a, &code));
            continue;
        }
        try t.expectEqual(null, missing);
        try t.expectEqualStrings(
            "/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation!CFStringConvertEncodingToWindowsCodepage",
            out.module.extern_syms.items[0],
        );
        var code = try @import("../../codegen/aarch64.zig").compileForTest(a, &out.module);
        var image = try @import("../../codegen/jit.zig").JitArena.load(a, &code);
        defer image.deinit();
        const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
        try t.expectEqual(65001, run());
    }
}

test "rust.code a block for Linux names the file of a library that every system has under one name" {
    const t = testing;
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    for ([_]struct { []const u8, []const u8, bool }{
        .{ "#[link(name=\"asound\")]", "libasound.so.2!f", true },
        .{ "#[link(name=\"asound\", kind=\"dylib\")]", "libasound.so.2!f", true },
        .{ "#[link(name=\"c\")]", "f", true },
        // Each name finds its library by itself.
        .{ "#[link(name=\"X11\")] #[link(name=\"Xi\")]", "f", true },
        .{ "#[link(name=\"z\")]", "z!f", false },
        .{ "#[link(name=\"X11\")] #[link(name=\"z\")]", "libX11.so.6 or z!f", false },
        .{ "#[link(name=\"asound\", kind=\"static\")]", "asound!f", false },
        .{ "#[link(name=\"asound\", kind=\"framework\")]", "asound!f", false },
        // As std has it for its unwinder.
        .{ "#[link(name=\"asound\", cfg(not(target_feature=\"crt-static\")))]", "libasound.so.2!f", true },
        .{ "#[link(cfg(all()), name=\"asound\",)]", "libasound.so.2!f", true },
        .{ "#[link(name=\"asound\", kind=\"static\", cfg(target_feature=\"crt-static\"))]", "f", true },
        .{ "#[link(name=\"z\", cfg(any()))] #[link(name=\"asound\", cfg(all()),)]", "libasound.so.2!f", true },
        // As `dlib` has it, by which `wayland-sys` names its libraries.
        .{
            "macro_rules! block { ($n:expr, $k:expr) => { #[link(name=$n, kind=$k)] unsafe extern \"C\" { fn f() -> i32; } } } block!(\"asound\", \"dylib\");",
            "libasound.so.2!f",
            true,
        },
    }) |case| {
        for ([_]@import("../../ir/ssa/mod.zig").convention.Target{ .sysv, .aapcs64 }) |target| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var out: mono.Product = .{ .target = target };
            errdefer debug.print("{s}: {?s}\n", .{ case[0], out.fault });
            const block = if (case[0][0] == '#') " unsafe extern \"C\" { fn f() -> i32; }" else "";
            try compile.single(
                a,
                try mem.concat(
                    a,
                    u8,
                    &.{
                        start,
                        case[0],
                        block,
                        " #[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { unsafe { f() } }",
                    },
                ),
                null,
                &out,
            );
            try t.expectEqual(1, out.module.extern_syms.items.len);
            try t.expectEqualStrings(case[1], out.module.extern_syms.items[0]);
            try t.expectEqual(case[2], try @import("../mono/linked.zig").unlinked(&out.module) == null);
        }
    }
}

test "rust.code a library that a block names is loaded by its own path" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const t = testing;
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    inline for (.{
        .{
            "#[link(name=\"z\")] unsafe extern \"C\" { fn zlibCompileFlags()->u64; } fn run()->i32{unsafe{(zlibCompileFlags()!=0) as i32*37}}",
            "/usr/lib/libz.1.dylib!zlibCompileFlags",
        },
        .{
            "#[link(name=\"objc\", kind=\"dylib\")] unsafe extern \"C\" { fn objc_autoreleasePoolPush()->*mut u8; fn objc_autoreleasePoolPop(p:*mut u8); } fn run()->i32{unsafe{objc_autoreleasePoolPop(objc_autoreleasePoolPush());} 37}",
            "/usr/lib/libobjc.A.dylib!objc_autoreleasePoolPop",
        },
        .{ "#[link(name=\"m\")] unsafe extern \"C\" { fn abs(x:i32)->i32; } fn run()->i32{unsafe{abs(-37)}}", "abs" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer debug.print("{s}: {?s}\n", .{ case[0], out.fault });
        try compile.single(
            a,
            start ++ case[0] ++ " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { run() }",
            null,
            &out,
        );
        for (out.module.extern_syms.items) |name| {
            if (mem.eql(u8, name, case[1])) break;
        } else return error.ImportMissing;
        var code = try @import("../../codegen/aarch64.zig").compileForTest(a, &out.module);
        var image = try @import("../../codegen/jit.zig").JitArena.load(a, &code);
        defer image.deinit();
        const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
        try t.expectEqual(37, run());
    }
}

test "a loop over an iterator, a key function and wrappers of one block calls nothing" {
    const program = items ++
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait Drop {}
        \\#[lang="panic_bounds_check"] fn bounds(_:usize,_:usize)->!{loop{}}
        \\#[lang="panic_const_add_overflow"] fn overflow()->!{loop{}}
        \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized{}
        \\#[lang="coerce_unsized"] trait CoerceUnsized<T>{}
        \\impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a U> for &'a T{}
        \\#[rustc_intrinsic] const fn ptr_metadata<P:PointeeSized,M>(p:*const P)->M;
        \\impl<T> [T] { #[inline] fn len(&self)->usize{ptr_metadata(self as *const [T])} }
        \\trait Word:Sized { fn of(x:u128)->Self; fn above(&self,x:&Self)->bool; }
        \\impl Word for u64 { #[inline(always)] fn of(x:u128)->u64{x as u64} fn above(&self,x:&u64)->bool{*self>*x} }
        \\trait Key { fn image(&self)->u128; }
        \\impl Key for u64 { #[inline(always)] fn image(&self)->u128{*self as u128} }
        \\#[inline(always)] fn image<T:Key,W:Word>(k:&T)->W{W::of(k.image())}
        \\fn keep<T:Key,W:Word>(k:&T,limit:&W)->bool{image::<T,W>(k).above(limit)}
        \\enum Maybe<T>{None,Some(T)}
        \\struct Steps<'a>{x:&'a [u64],i:usize}
        \\impl<'a> Steps<'a>{ fn next(&mut self)->Maybe<&'a u64>{ if self.i<self.x.len() {let v=&self.x[self.i];self.i+=1;Maybe::Some(v)} else {Maybe::None} } }
        \\fn step<'a,'b>(s:&'b mut Steps<'a>)->Maybe<&'a u64>{s.next()}
        \\#[inline(never)] fn count_above(x:&[u64],limit:u64)->i32{
        \\    let mut s=Steps{x:x,i:0}; let mut n=0i32;
        \\    loop { match step(&mut s) { Maybe::Some(v)=>{ if keep(v,&limit) {n+=1;} else {return n;} } Maybe::None=>{return n;} } }
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{ let x=[9u64,8,7,6,5,4,3,2]; count_above(&x,4) }
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    errdefer debug.print("fault {?s}\n", .{product.fault});
    try compile.single(a, program, null, &product);
    const m = &product.module;
    _ = try @import("../../ir/opt.zig").optimizeModule(a, m);
    var found: usize = 0;
    for (m.functions.items) |*f| {
        if (f.attrs.inlining != .never) continue;
        found += 1;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, target| {
            if (op != .call or m.functions.items[target].attrs.noreturn_) continue;
            debug.print("still calls {s}\n", .{m.functions.items[target].name});
            return error.CallLeft;
        }
    }
    try testing.expectEqual(1, found);
    var code = try calling.publish(a, m);
    defer code.deinit();
    try testing.expectEqual(5, (try code.getFn(*const fn () callconv(.c) i32, product.entry))());
}

test "rust.mono byte and word maps vectorize slices and preserve independent prefix checks" {
    try checkedSliceMap("u8", "0x25");
    try checkedSliceMap("u32", "0xabcd0125");
    try checkedSliceMap("u64", "0x12345678abcd0125");
}

fn checkedSliceMap(element: []const u8, mask: []const u8) !void {
    const native = @import("../../codegen/native.zig");
    const ssa = @import("../../ir/ssa/mod.zig");
    const executable = @import("../../codegen/executable.zig");
    const program = items ++
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait Drop {}
        \\#[lang="panic_bounds_check"] fn bounds(_:usize,_:usize)->!{loop{}}
        \\#[lang="panic_const_add_overflow"] fn overflow()->!{loop{}}
        \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized{}
        \\#[lang="coerce_unsized"] trait CoerceUnsized<T>{}
        \\impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a mut U> for &'a mut T{}
        \\#[rustc_intrinsic] const fn ptr_metadata<P:PointeeSized,M>(p:*const P)->M;
        \\impl<T> [T] { #[inline] fn len(&self)->usize{ptr_metadata(self as *const [T])} }
        \\#[rustc_inherit_overflow_checks]
        \\fn flip(x:&mut [Word], mask:Word){let mut i=0usize;while i<x.len(){x[i]^=mask;i+=1;}}
        \\fn prefix(x:&mut [Word;49],n:usize){let mut i=0usize;while i<n{x[i]^=1;i+=1;}}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{
        \\    let mut x=[0 as Word;49];flip(&mut x,MASK);prefix(&mut x,1);
        \\    let mut i=1usize;while i<49{if x[i]!=MASK{return 0;}i+=1;} if x[0]==(MASK^1){36}else{0}
        \\}
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{ .cfg_flags = &.{"overflow_checks"} };
    const source = try mem.concat(a, u8, &.{ program, "type Word=", element, "; const MASK:Word=", mask, ";" });
    try compile.single(a, source, null, &product);
    const view = try native.prepare(a, a, &product.module);
    var maps: usize = 0;
    for (view.functions.items, product.module.functions.items) |*f, *original| {
        // `main` calls the others.
        if (original.param_count == 0 or mem.findScalar(ssa.Op, original.insts.items(.op), .phi) == null) continue;
        try @import("../../ir/ssa/mod.zig").validateFunc(a, f, &view);
        // Both source loops have a panic edge, and only the slice length proves an index valid.
        try testing.expect(mem.findScalar(ssa.Op, original.insts.items(.op), .call) != null);
        maps += @intFromBool(mem.findScalar(ssa.Op, f.insts.items(.op), .store128) != null);
    }
    // Groups of turns ask whether one of them would panic. A target without vectors in the IR keeps the turns one by
    // one.
    try testing.expectEqual(if (executable.host_vectors) 2 else 0, maps);
    var dir = testing.tmpDir(.{});
    defer dir.cleanup();
    const home = try dir.dir.realPathFileAlloc(testing.io, ".", a);
    var hits: usize = 0;
    const target = executable.Target.host orelse return error.SkipZigTest;
    var image = try native.compile(a, testing.io, home, target, &product.module, &hits);
    defer image.deinit(a);
    switch (image) {
        .aarch64_macos, .aarch64_linux => |m| {
            const xor = @import("../../codegen/aarch64/enc.zig").eor16B(0, 0, 0);
            for (m.words.items) |word| {
                if (word & 0xffe0fc00 == xor) break;
            } else return error.MissingVectorXor;
        },
        .x86_64_linux, .x86_64_windows, .wasm32 => {},
    }
    var code = switch (image) {
        .wasm32 => unreachable,
        inline else => |*compiled| try @import("../../codegen/jit.zig").JitArena.load(a, compiled),
    };
    defer code.deinit();
    const run = try code.getFn(*const fn () callconv(.c) i32, product.entry);
    try testing.expectEqual(36, run());
}

test "rust.code a program links what it needs of an archive" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const t = testing;
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    const given: mono.Archive = .{ .name = "given", .bytes = @embedFile("archive.a") };
    const source = start ++
        \\#[link(name="given", kind="static")] unsafe extern "C" { fn first(x: i32) -> i32; }
        \\#[unsafe(no_mangle)] pub extern "C" fn from_rust(x: i32) -> i32 { x + 6 }
        \\#[unsafe(no_mangle)] pub extern "C" fn nobody_calls(x: i32) -> i32 { x - 6 }
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
        \\    // -2350 each time, and then what each case adds.
        \\    let sum = unsafe { first(0) + first(1) + first(2) + first(3) + first(4) + first(5) };
        \\    if sum == 6 * -2350 + 21 + 119 + 2000 + 5 + 45 + 1 { 37 } else { 1 }
        \\}
    ;
    // `entries` is what `blaze build` says: only the start. The archive alone names `from_rust`.
    for ([_]struct { []const mono.Archive, ?anyerror, bool }{
        .{ &.{given}, null, false },
        .{ &.{given}, null, true },
        // All of it needs a function that nothing has. The system could have it, so only the loader can say so.
        .{ &.{.{ .name = "given", .bytes = given.bytes, .whole = true }}, error.NotLoaded, false },
        .{ &.{.{ .name = "given", .bytes = given.bytes[0 .. given.bytes.len - 900] }}, error.InvalidObject, false },
        .{ &.{.{ .name = "given", .bytes = "nothing" }}, error.GapObjectFormat, false },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{ .archives = case[0] };
        errdefer debug.print("{?s}\n", .{out.fault});
        compile.single(a, source, null, &out) catch |err| {
            try t.expectEqual(case[1] orelse error.Compiles, @as(anyerror, err));
            continue;
        };
        try t.expectEqual(null, try @import("../mono/linked.zig").unlinked(&out.module));
        const entries = [_]@TypeOf(out.entry){out.entry};
        if (case[2]) out.module.entries = &entries;
        // The way that `blaze build` goes, since only a whole image has room for every kind of reference.
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
        const file = try std.fs.path.join(a, &.{ home, "program" });
        var hits: usize = 0;
        const native = @import("../../codegen/native.zig");
        const image = try native.compile(a, t.io, home, .aarch64_macos, &out.module, &hits);
        // `nobody_calls` is gone then, and only then is anything. Where it was says nothing: what comes after it can
        // be of the archive, which starts at a round address.
        const view = try native.optimized(a, t.allocator, &out.module, .speed);
        var gone: usize = 0;
        for (out.module.functions.items, view.functions.items[0..out.module.functions.items.len]) |*all, *left| {
            gone += @intFromBool(left.absent() and !all.absent());
        }
        try t.expectEqual(case[2], gone != 0);
        try image.write(a, t.io, file, out.entry, "program");
        const got = try std.process.run(a, t.io, .{ .argv = &.{file} });
        const died = got.term == .signal;
        try t.expectEqual(case[1] != null, died);
        if (!died) try t.expectEqual(37, got.term.exited);
    }
}

// A program of this system that calls the thread-locals of C in `archive_threads.c`, each way that a compiler reaches
// one.
test "rust.code every thread of a program has its own thread-locals of an archive" {
    const t = testing;
    const builtin = @import("builtin");
    const Target = @import("../../codegen/executable.zig").Target;
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    for ([_]struct { Target, []const u8, bool }{
        .{
            .aarch64_macos,
            @embedFile("aarch64-macos-threads.a"),
            builtin.os.tag == .macos and builtin.cpu.arch == .aarch64,
        },
        .{
            .aarch64_linux,
            @embedFile("aarch64-linux-gnu-threads.a"),
            builtin.os.tag == .linux and builtin.cpu.arch == .aarch64,
        },
        .{
            .x86_64_linux,
            @embedFile("x86_64-linux-gnu-threads.a"),
            builtin.os.tag == .linux and builtin.cpu.arch == .x86_64,
        },
    }) |case| {
        const target, const archive, const here = case;
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{
            .target = target.convention(),
            .cfg = &.{.{ .key = "target_os", .value = if (target == .aarch64_macos) "macos" else "linux" }},
            .archives = &.{.{ .name = "given", .bytes = archive }},
        };
        errdefer debug.print("{t}: {?s}\n", .{ target, out.fault });
        try compile.single(a, start ++
            \\#[link(name="given", kind="static")] unsafe extern "C" { fn threads() -> i32; fn threads_wide() -> i32; }
            \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
            \\    let (plain, wide) = unsafe { (threads(), threads_wide()) };
            \\    // An exit function of the archive makes 37 of it.
            \\    if plain != 37 { plain } else if wide != 37 { 10 + wide } else { 30 }
            \\}
        , null, &out);
        try t.expectEqual(null, try @import("../mono/linked.zig").unlinked(&out.module));
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
        const file = try std.fs.path.join(a, &.{ home, "program" });
        var hits: usize = 0;
        const image = try @import("../../codegen/native.zig").compile(a, t.io, home, target, &out.module, &hits);
        // Every system writes each image. Only its own can run it.
        try image.write(a, t.io, file, out.entry, "program");
        if (!here) continue;
        const got = try std.process.run(a, t.io, .{ .argv = &.{file} });
        try t.expectEqual(std.process.Child.Term{ .exited = 37 }, got.term);
    }
}

test "rust.code the entry of a program for Linux calls the constructors of an archive" {
    const t = testing;
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    const given: mono.Archive = .{ .name = "given", .bytes = @embedFile("archive_linux.a") };
    const source = start ++
        \\#[link(name="given", kind="static")] unsafe extern "C" { fn second(x: i32) -> i32; }
        \\#[unsafe(no_mangle)] pub extern "C" fn from_rust(x: i32) -> i32 { x }
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { unsafe { second(1) } }
    ;
    for ([_]bool{ false, true }) |whole| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{
            .target = .aapcs64,
            .cfg = &.{.{ .key = "target_os", .value = "linux" }},
            .archives = &.{.{ .name = given.name, .bytes = given.bytes, .whole = whole }},
        };
        errdefer debug.print("{?s}\n", .{out.fault});
        try compile.single(a, source, null, &out);
        // It loads each address from the globals, and the loader puts the code of the archive there.
        const insts = out.module.functions.items[out.entry].insts;
        var calls: usize = 0;
        var last: u64 = std.math.maxInt(u64);
        for (insts.items(.op), insts.items(.aux)) |op, callee| {
            if (op != .call_indirect or insts.items(.op)[callee] != .load64) continue;
            const from = insts.get(insts.items(.lhs)[callee]);
            try t.expectEqual(.global_addr, from.op);
            // The fourth member lies behind the second and has a priority, so it comes first.
            try t.expect(from.lhs < last);
            last = from.lhs;
            const held = for (out.module.data_pointers.items) |p| {
                if (p.at == from.lhs) break p.target.external;
            } else return error.NoPointer;
            try t.expectEqualStrings("\x01archives", out.module.extern_syms.items[held.sym]);
            calls += 1;
        }
        try t.expectEqual(@as(usize, if (whole) 2 else 1), calls);
    }
}

test "rust.code statics lie in the sections they name, and start functions run before main" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const t = testing;
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    const main = " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { unsafe { run() } }";
    const list = "#[used] #[unsafe(link_section=\"__DATA,__list\")] static ";
    const asm_ = "#[rustc_builtin_macro] macro_rules! global_asm{()=>{}} ";
    const bounds =
        " unsafe extern \"C\" { #[link_name=\"\\x01section$start$__DATA$__list\"] static FIRST: i32; #[link_name=\"\\x01section$end$__DATA$__list\"] static LAST: i32; } ";
    inline for (.{
        // Nothing names either static or the functions.
        .{
            "static mut N: i32 = 1; const _: () = { #[used] #[unsafe(link_section=\"__DATA,__mod_init_func,mod_init_funcs\")] static A: extern \"C\" fn() = { extern \"C\" fn a() { unsafe { N = N * 10; } } a }; }; #[used] #[link_section=\"__DATA,__mod_init_func\"] static B: fn() = b; fn b() { unsafe { N = N + 5; } } unsafe fn run()->i32{N}",
            15,
            null,
        },
        .{
            list ++
                "A: i32 = 5; static OTHER: i32 = 100; const _: () = { " ++
                list ++
                "B: i32 = 32; };" ++
                bounds ++
                "unsafe fn run()->i32{ let p = &raw const FIRST; let q = &raw const LAST; if q as usize - p as usize == 8 { *p + *((p as usize + 4) as *const i32) } else { OTHER } }",
            37,
            null,
        },
        .{ bounds ++ "unsafe fn run()->i32{ (&raw const LAST as usize - &raw const FIRST as usize) as i32 }", 0, null },
        // Text puts words beside the static, in front of it.
        .{
            asm_ ++
                "static X: i32 = 30; fn two()->i32{2} global_asm!(\".pushsection __DATA,__list,regular,no_dead_strip\\n.p2align 3\\n.quad {0}\\n.quad {1}\\n.long 5\\n.popsection\", sym X, sym two); " ++
                list ++
                "B: i32 = 0;" ++
                bounds ++
                "unsafe fn run()->i32{ let p = &raw const FIRST as usize; let q = &raw const LAST as usize; if q - p != 24 { return 1 } **(p as *const &i32) + (*((p + 8) as *const fn()->i32))() + *((p + 16) as *const i32) }",
            37,
            null,
        },
        .{
            asm_ ++
                "global_asm!(\".pushsection __DATA,__mod_init_func\\n.quad 0\\n.popsection\"); unsafe fn run()->i32{ 0 }",
            0,
            error.GapLinkSection,
        },
        .{
            asm_ ++ "global_asm!(\".pushsection __DATA,__list\\na: .quad 0\\n.popsection\"); unsafe fn run()->i32{ 0 }",
            0,
            error.GapAssembly,
        },
        .{
            asm_ ++ "global_asm!(\".pushsection __DATA,__list\\n.quad 0\"); unsafe fn run()->i32{ 0 }",
            0,
            error.GapAssembly,
        },
        .{ asm_ ++ "global_asm!(\".weak _other\"); unsafe fn run()->i32{ 0 }", 0, error.GapAssembly },
        .{
            "#[used] #[unsafe(link_section=\"__TEXT,__words\")] static A: (i32, i32) = (30, 7); unsafe fn run()->i32{ A.0 + A.1 }",
            37,
            null,
        },
        .{
            "#[used] #[unsafe(link_section=\"__TEXT,__words\")] static A: &i32 = &7; unsafe fn run()->i32{ 0 }",
            0,
            error.GapLinkSection,
        },
        // rustc's program does not call it either.
        .{
            "static mut N: i32 = 37; #[used] #[unsafe(link_section=\"__DATA,__mod_term_func\")] static A: fn() = a; fn a() { unsafe { N = 0; } } unsafe fn run()->i32{ N }",
            37,
            null,
        },
        .{
            "#[unsafe(link_section=\".own,end.X\")] static mut A: i32 = 30; #[unsafe(link_section=\".own,end.X\")] static B: i32 = 7; unsafe extern \"C\" { #[link_name=\"\\x01section$start$.own$end.X\"] static FIRST: i32; } unsafe fn run()->i32{ A = A + 0; if &raw const FIRST as usize == &raw const A as usize { A + B } else { 0 } }",
            37,
            null,
        },
        .{
            "#[unsafe(link_section=\"__DATA,__code\")] fn a() {} unsafe fn run()->i32{ a(); 0 }",
            0,
            error.GapLinkSection,
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer debug.print("{s}: {?s}\n", .{ case[0], out.fault });
        const answer = compile.single(a, start ++ case[0] ++ main, null, &out);
        if (@as(?anyerror, case[2])) |fault| {
            try t.expectError(fault, answer);
            continue;
        }
        try answer;
        var code = try @import("../../codegen/aarch64.zig").compileForTest(a, &out.module);
        var image = try @import("../../codegen/jit.zig").JitArena.load(a, &code);
        defer image.deinit();
        const run = try image.getFn(*const fn (i32, [*]const ?[*:0]const u8) callconv(.c) i32, out.entry);
        try t.expectEqual(case[1], run(1, &.{ "x", null }));
    }
}

const ArchiveImage = struct {
    const S = []const u8;

    fn read(comptime T: type, b: S, at: usize) T {
        return mem.readInt(T, b[at..][0..@sizeOf(T)], .little);
    }

    // Use only the loader's view of the output to derive virtual addresses.
    fn address(b: S, win: bool, at: usize) !u64 {
        if (win) {
            for (0..read(u16, b, 134)) |i| {
                const row = 0x98 + 240 + 40 * i;
                const file = read(u32, b, row + 20);
                if (at >= file and at - file < read(u32, b, row + 16)) {
                    return read(u64, b, 0x98 + 24) + read(u32, b, row + 12) + (at - file);
                }
            }
        } else for (0..read(u16, b, 56)) |i| {
            const row = read(u64, b, 32) + i * 56;
            if (read(u32, b, row) != 1) continue;
            const file = read(u64, b, row + 8);
            if (at >= file and at - file < read(u64, b, row + 32)) return read(u64, b, row + 16) + (at - file);
        }
        return error.Unmapped;
    }

    // LLVM encodes trailing bytes as addends. Exercise the equivalent COFF
    // relocation types in the six adjacent fields reserved by the fixture.
    fn trailing(a: mem.Allocator) ![]u8 {
        const bytes = try a.dupe(u8, @embedFile("x86_64-windows-gnu.a"));
        var ar = @import("../../codegen/object.zig").Archive.init(bytes).?;
        const obj = (try ar.next()).?.bytes;
        const rel = @intFromPtr(obj.ptr) - @intFromPtr(bytes.ptr) + read(u32, obj, 20 + 24);
        for (0..6) |i| {
            const row = rel + (4 + i) * 10;
            try testing.expectEqual(22 + i * 4, read(u32, bytes, row));
            try testing.expectEqual(4, read(u16, bytes, row + 8));
            bytes[row + 8] = @intCast(4 + i);
        }
        return bytes;
    }

    fn check(win: bool) !void {
        const t = testing;
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const target: @import("../../codegen/executable.zig").Target = if (win) .x86_64_windows else .x86_64_linux;
        const archive: mono.Archive = .{
            .name = "answer",
            .bytes = if (win) try trailing(a) else @embedFile("x86_64-linux-gnu.a"),
        };
        var out: mono.Product = .{
            .target = target.convention(),
            .cfg = &.{.{ .key = "target_os", .value = if (win) "windows" else "linux" }},
            .archives = &.{archive},
        };
        errdefer debug.print("{?s}\n", .{out.fault});
        const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
        try compile.single(a, start ++
            \\#[link(name="answer",kind="static")] unsafe extern "C" { fn answer() -> i32; }
            \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { unsafe { answer() } }
        , null, &out);
        try t.expectEqual(null, try @import("../mono/linked.zig").unlinked(&out.module));
        var hits: usize = 0;
        const image = try @import("../../codegen/native.zig").build(a, t.io, null, target, &out.module, &hits, .{
            .name = "answer",
        });
        const b = try image.link(a, out.entry, "answer");
        const code = mem.find(u8, b, "\x3b\xe2\x4f\x17") orelse return error.NoCode;
        const marker = mem.find(u8, b, "\xbd\x5a\x23\x64") orelse return error.NoData;
        const p = try address(b, win, code);
        const m = try address(b, win, marker);
        const v = try address(
            b,
            win,
            mem.find(u8, b, "\x55\x48\x89\xe5\xb8\x29\x00\x00\x00\x5d\xc3") orelse return error.NoValue,
        );
        try t.expectEqual(1, mem.count(u8, b, "\x12\x95\xed\x74"));
        const text = b[code..];
        // The real C call, the C++ function pointer and the constructor.
        const call: usize = if (win) 0x3b else 0x45;
        try t.expectEqual(v - p - call - 4, read(u32, text, call));
        const entry = out.module.functions.items[out.entry].insts;
        var starts: usize = 0;
        for (entry.items(.op), entry.items(.aux)) |op, callee| {
            if (op != .call_indirect or entry.items(.op)[callee] != .load64) continue;
            const from = entry.get(entry.items(.lhs)[callee]);
            if (from.op != .global_addr) continue;
            const globals = if (win) image.x86_64_windows.globals else image.x86_64_linux.globals;
            const data = marker - (mem.find(u8, globals, "\xbd\x5a\x23\x64") orelse return error.NoData);
            try t.expectEqual(p + 0x50, read(u64, b, data + from.lhs));
            try t.expectEqual(v, read(u64, b, data + from.lhs - 8));
            starts += 1;
        }
        try t.expectEqual(1, starts);
        if (win) {
            const info = try @import("../../codegen/pe_coff.zig").verifyPe32Plus(b);
            try t.expectEqual(m + 2, read(u64, text, 4));
            try t.expectEqual(m + 3 - info.image_base, read(u32, text, 12));
            try t.expectEqual(m - info.image_base - info.data_rva, read(u32, text, 16));
            try t.expectEqual(3, read(u16, text, 20));
            for (0..6) |i| {
                const at = 22 + 4 * i;
                try t.expectEqual(m - p - at - 4 - i, read(u32, text, at));
            }
            const ref = p + 0x5b + read(u32, text, 0x57);
            try t.expectEqual(m, read(u64, b, marker + ref - m));
            // The common int is the last global, padded to the TLS directory's alignment.
            const directory = info.image_base + read(u32, b, 0x98 + 184);
            try t.expectEqual(directory - 8 - p - 0x63, read(u32, text, 0x5f));
            const index = directory + 40;
            try t.expectEqual(index - p - 0x7a, read(u32, text, 0x76));
            try t.expectEqual(0, read(u32, text, 0x8c));
        } else {
            try t.expectEqual(m + 1 - p - 4, read(u32, text, 4));
            try t.expectEqual(v - p - 13, read(u32, text, 9));
            try t.expectEqual(m + 2, read(u32, text, 13));
            try t.expectEqual(m + 3, read(u32, text, 20));
            try t.expectEqual(m + 4, read(u64, text, 24));
            try t.expectEqual(m + 5 - p - 32, read(u64, text, 32));
            const initial = v - p + 0x17;
            const first_tls: u64 = @bitCast(@as(i64, -8));
            try t.expectEqual(-4, read(i32, text, v - p + 0x28));
            const resolver = mem.find(u8, text, "\x64\x48\x8b\x04\x25\x00\x00\x00\x00\x48\x03\x07\xc3") orelse
                return error.NoResolver;
            try t.expectEqual(resolver - 0x84, read(u32, text, 0x80));
            for ([_]usize{
                40,
                46,
                53,
                0x57,
                0x60,
                0x78,
                initial,
            }, [_]u64{ m, v, m, m, m + 8, first_tls, first_tls }) |at, want| {
                const got = p + at + read(u32, text, at) + @as(usize, if (at == 40) 0 else 4);
                try t.expectEqual(want, read(u64, b, marker + got - m));
            }
        }
    }
};

test "base.nm reads Linux objects on either host" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    const tool = @import("../../base/tool.zig");
    const nm = @import("../../base/nm.zig");
    const Archive = @import("../../codegen/object.zig").Archive;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var x86 = Archive.init(@embedFile("x86_64-linux-gnu.a")).?;
    const bytes = (try x86.next()).?.bytes;
    var cmd: tool.Tool = .{
        .a = arena.allocator(),
        .name = "nm",
        .args = &.{ "-B", "-" },
        .env = &.empty,
        .input = bytes,
        .out = .{ .fd = null },
    };
    try t.expectEqual(0, try nm.run(&cmd));
    try t.expectEqualStrings(
        \\                 U __tls_get_addr
        \\0000000000000040 T answer
        \\0000000000000070 T get_local
        \\0000000000000000 d init
        \\0000000000000000 D local
        \\                 U marker
        \\0000000000000000 R once
        \\0000000000000004 C shared
        \\0000000000000050 t start
        \\                 U value
        \\
    , cmd.out.text.items);

    var arm = Archive.init(@embedFile("archive_linux.a")).?;
    cmd.input = (try arm.next()).?.bytes;
    cmd.out.text.clearRetainingCapacity();
    cmd.args = &.{ "-gU", "-" };
    try t.expectEqual(0, try nm.run(&cmd));
    try t.expectEqualStrings(
        \\0000000000000000 W chosen
        \\0000000000000008 T first
        \\0000000000000010 C shared
        \\
    , cmd.out.text.items);

    cmd.out.text.clearRetainingCapacity();
    cmd.args = &.{ "-j", "-" };
    try t.expectEqual(0, try nm.run(&cmd));
    try t.expectEqualStrings(
        "abs\nchosen\ncounter\nenviron\nfirst\nfrom_rust\nnames\none\nsecond\nshared\ntable\ntwo\nzeros\n",
        cmd.out.text.items,
    );

    cmd.out.text.clearRetainingCapacity();
    cmd.args = &.{ "-a", "-" };
    try t.expectEqual(0, try nm.run(&cmd));
    try t.expect(mem.find(u8, cmd.out.text.items, " t $x\n") != null);
    try t.expect(mem.find(u8, cmd.out.text.items, " a archive.c\n") != null);
    try t.expect(mem.find(u8, cmd.out.text.items, " b zeros\n") != null);

    cmd.input = bytes[0 .. bytes.len - 1];
    try t.expectError(tool.Error.Unsupported, nm.run(&cmd));
    try t.expectEqualStrings("nm: the malformed ELF object -", cmd.why);
}

test "rust.code x86 archive ELF relocation bytes" {
    try ArchiveImage.check(false);
}

test "rust.code x86 archive COFF relocation bytes" {
    try ArchiveImage.check(true);
}

test "rust.code x86 archive refuses an unknown relocation by member and kind" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const bytes = try ArchiveImage.trailing(a);
    var ar = @import("../../codegen/object.zig").Archive.init(bytes).?;
    const obj = (try ar.next()).?.bytes;
    const rel = @intFromPtr(obj.ptr) - @intFromPtr(bytes.ptr) + ArchiveImage.read(u32, obj, 44);
    bytes[rel + 8] = 12;
    var out: mono.Product = .{
        .target = .win64,
        .cfg = &.{.{ .key = "target_os", .value = "windows" }},
        .archives = &.{.{ .name = "answer", .bytes = bytes, .whole = true }},
    };
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    try t.expectError(
        error.GapObjectRelocation,
        compile.single(a, start ++ "#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { 0 }", null, &out),
    );
    try t.expect(mem.find(u8, out.fault.?, "answer.o") != null);
    try t.expect(mem.find(u8, out.fault.?, "SECREL7") != null);
}

test "rust.code x86 archive refuses overflow before writing any byte of a field" {
    const t = testing;
    const Field = @import("../../ir/ssa/mod.zig").Machine.Field;
    var failed: ?Field.Origin = null;
    const image: @import("../../codegen/x86_64/fields.zig").Layout = .{ .code = 0, .data = 0, .failed = &failed };
    const unchanged: [8]u8 = @splat(0xcc);
    for ([_]struct { Field.Kind, u64, i64 }{
        .{ .pointer, std.math.maxInt(u64), 1 }, .{ .pointer, 0, -1 },
        .{ .pc32, 1 << 31, 0 },                 .{ .pc32, 0, -(1 << 31) - 1 },
        .{ .pc64, 1 << 63, 0 },                 .{ .unsigned32, 1 << 32, 0 },
        .{ .signed32, 1 << 31, 0 },             .{ .rva, 0, -1 },
        .{ .secrel, 1 << 32, 0 },               .{ .section, 0, 65535 },
        .{ .tpoff32, 0, -(1 << 31) - 1 },       .{ .tpoff64, 1 << 63, 0 },
    }) |case| {
        var code = unchanged;
        const f: Field = .{
            .data = false,
            .at = 0,
            .target = if (case[0] == .section) .{ .code = 0 } else .{ .absolute = case[1] },
            .addend = case[2],
            .kind = case[0],
            .origin = .{ .member = "test.o", .relocation = @tagName(case[0]) },
        };
        try t.expectError(error.ObjectRelocationOverflow, image.apply(&.{f}, &code, &.{}));
        try t.expectEqualDeep(f.origin, failed.?);
        try t.expectEqualSlices(u8, &unchanged, &code);
    }
}

test "rust.calls inferred named constants retain an array result through evaluation" {
    try expectSourceIn(.blaze2027,
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {}
        \\const fn sample(value:i32) -> [i32;2] { [0,value] }
        \\const TABLE = sample(value:37);
        \\fn f() -> i32 { let [_,result] = TABLE; result }
    , 37);
}

test "rust.calls labels check a function and a method without changing the receiver or order" {
    try expectSourceIn(.blaze2027,
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {}
        \\#[lang="panic_const_add_overflow"] fn overflow() -> ! { loop {} }
        \\type Score(value: i32)
        \\impl Score { fn add(self, r#for: i32) -> i32 { self.value + r#for } }
        \\fn points(base: i32, bonus: i32) -> i32 { base + bonus }
        \\fn f() -> i32 { Score { value: 30 }.add(for: points(4, bonus: 3)) }
    , 37);
}

test "rust.ext_named direct record arguments fill declaration constants" {
    try expectSourceIn(.blaze,
        \\const BASE: i32 = 21;
        \\fn choose(opts: (value: i32 = BASE, enable: bool = false)) -> i32 {
        \\    if opts.enable { opts.value } else { 0 }
        \\}
        \\fn f() -> i32 {
        \\    let _ = choose();
        \\    let _ = choose(());
        \\    let _ = choose((value: 3, enable: true));
        \\    choose((enable: true))
        \\}
    , 21);
}

test "rust.ext_named a default and separate arguments emit the same AArch64 instructions" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const main = "#[unsafe(no_mangle)] pub extern \"C\" fn main(x: i32, _: *const u8) -> i32 { ";
    const native = @import("../../codegen/native.zig");
    var words: [3]std.EnumArray(native.Goal, []const u32) = undefined;
    for ([_][]const u8{
        // A record has its fields in the order of their names (design/records.md), and travels in the registers of that
        // order.
        "fn pick(hide: bool, value: i32) -> i32 { if hide { 0 } else { value } }" ++ main ++ "pick(false, x) }",
        "fn pick(opts: (value: i32, hide: bool = false)) -> i32 { if opts.hide { 0 } else { opts.value } }" ++
            main ++
            "pick((value: x)) }",
        "fn pick(opts: (value: i32, hide: bool)) -> i32 { if opts.hide { 0 } else { opts.value } }" ++
            main ++
            "pick((value: x, hide: false)) }",
    }, &words) |src, *result| {
        var out: mono.Product = .{};
        try compile.singleEdition(a, try mem.concat(a, u8, &.{ items, src }), null, &out, .blaze);
        for (std.enums.values(native.Goal)) |goal| {
            const image = (try native.emit(a, .aarch64_macos, &out.module, goal)).aarch64_macos;
            result.set(goal, image.words.items[0..image.code_words]);
        }
    }
    for (std.enums.values(native.Goal)) |goal| {
        errdefer debug.print("goal {t}: {any}, {any} and {any}\n", .{
            goal,
            words[0].get(goal),
            words[1].get(goal),
            words[2].get(goal),
        });
        const separate, const default, const written = .{ words[0].get(goal), words[1].get(goal), words[2].get(goal) };
        try testing.expectEqualSlices(u32, written, default);
        // `pick` masks a scalar parameter on entry but not the fields of a record, so only the callers are the same.
        const ret = 0xd65f03c0;
        const caller = 1 + mem.findScalar(u32, separate, ret).?;
        try testing.expectEqualSlices(u32, separate[0..caller], default[0..caller]);
        try testing.expect(caller < default.len and default.len <= separate.len);
    }
}

test "rust.ext_named a method takes its defaults from the trait" {
    try expectSourceIn(.blaze,
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {}
        \\trait Read { fn read(&self, opts: (value: i32 = 17)) -> i32; }
        \\struct Reader;
        \\impl Read for Reader {
        \\    fn read(&self, opts: (value: i32)) -> i32 { opts.value }
        \\}
        \\fn f() -> i32 { Reader.read() }
    , 17);
}

test "rust.ext_named a rest pattern skips fields on either side in layout order" {
    try expectSourceIn(.blaze,
        \\fn read(row: (z: i32, b: i32, a: i32)) -> i32 {
        \\    let (b: value, ..) = row;
        \\    value
        \\}
        \\fn f() -> i32 { read((z: 8, a: 2, b: 5)) }
    , 5);
}

test "rust.ext_named alias defaults are independent of record identity" {
    try expectSourceIn(.blaze,
        \\type Options = (value: i32 = 14);
        \\fn read(opts: Options) -> i32 { opts.value }
        \\fn f() -> i32 { read() }
    , 14);
}

test "rust.ext_named record update inherits fields from a single base" {
    try expectSourceIn(.blaze,
        \\fn base() -> (x: i32, show: bool) { (x: 7, show: false) }
        \\fn updated() -> (show: bool, x: i32) { (show: true, ..base()) }
        \\fn f() -> i32 { let row = updated(); if row.show { row.x } else { 0 } }
    , 7);
}

test "rust.ext_named a place supplies nested struct types and defaults" {
    try expectSourceIn(.blaze2027,
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {}
        \\#[lang="panic_const_add_overflow"] fn overflow() -> ! { loop {} }
        \\#[lang="panic_bounds_check"] fn bounds(_: usize, _: usize) -> ! { loop {} }
        \\type Point(x: i32, y: i32 = 2)
        \\type Line(start: Point, end: Point)
        \\fn origin() -> Point { (x: 0) }
        \\fn sum(line: Line) -> i32 { line.start.y + line.end.x }
        \\fn f() -> i32 {
        \\    let points: [Point; 2] = [(x: 3), (x: 4, ..origin())];
        \\    let p: Point = (x: points[0].x);
        \\    sum((start: (x: p.x), end: (x: points[1].x)))
        \\}
    , 6);
}

test "rust.ext_named typed constructors and empty records use field defaults" {
    try expectSourceIn(.blaze2027,
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {}
        \\#[lang="panic_const_add_overflow"] fn overflow() -> ! { loop {} }
        \\type Setting(value: i32 = 9)
        \\fn f() -> i32 {
        \\    let initial: Setting = ();
        \\    let Setting(value: n) = Setting(value: 4);
        \\    initial.value + n
        \\}
    , 13);
}

test "rust.ext_named evaluate arguments in source order and fill omitted parameters" {
    try expectSourceIn(.blaze2027,
        \\#[lang="panic_const_sub_overflow"] fn overflow() -> ! { loop {} }
        \\fn read(a: i32, b: i32 = 3) -> i32 { a - b }
        \\fn f() -> i32 {
        \\    let mut value = 1;
        \\    let first = read(b: { value = 9; 2 }, a: value);
        \\    read(a: first)
        \\}
    , 4);
}

test "rust.ext_named products and choices run in Blaze 2027, and no macro builds them" {
    const lang = "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} ";
    const declared = "pub type Number(pub value: i32) pub type State { Empty | Full(Number) } ";
    const uses =
        \\fn f() -> i32 {
        \\    match State::Full(Number(value: 37)) {
        \\        State::Empty => 0,
        \\        State::Full(n) => n.value,
        \\    }
        \\}
    ;
    try expectSourceIn(.blaze2027, lang ++ declared ++ uses, 37);
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const made =
        \\macro_rules! make {
        \\    ($p:ident, $e:ident, $t:ty) => {
        \\        pub type $p(pub value: $t)
        \\        pub type $e { Empty | Full($p) }
        \\    }
        \\}
        \\make!(Number, State, i32);
    ;
    var product: mono.Product = .{};
    const main = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }";
    try testing.expectError(
        error.NameFault,
        compile.singleEdition(arena.allocator(), items ++ lang ++ made ++ uses ++ main, null, &product, .blaze2027),
    );
    try testing.expectEqualStrings("compile_error", product.fault.?);
}

test "rust.mono overlapping task loans carry no atomic reference count" {
    const program = items ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {}
        \\struct Input { word: i32 }
        \\struct Work<'a> { input: &'a Input }
        \\fn finish(work: Work<'_>) -> i32 { work.input.word }
        \\#[unsafe(no_mangle)] pub extern "C" fn main(word: i32, _: *const u8) -> i32 {
        \\    let input = Input { word };
        \\    let a = Work { input: &input };
        \\    let b = Work { input: &input };
        \\    finish(a) | finish(b)
        \\}
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    try compile.single(a, program, null, &product);
    const view = try @import("../../codegen/native.zig").prepare(a, a, &product.module);
    try testing.expect(view.functions.items.len != 0);
    for (view.functions.items) |*f| {
        for (f.insts.items(.op)) |op| {
            try testing.expect(@backingInt(op) < @backingInt(@TypeOf(op).atomic_load) or
                @backingInt(op) > @backingInt(@TypeOf(op).atomic_fence));
        }
    }
    const image = try @import("../../codegen/aarch64.zig").compileForTest(a, &product.module);
    try testing.expect(image.code_words > 0);
    for (image.words.items[0..image.code_words]) |word| {
        // Exclusive and acquire/release accesses, then LSE read-modify-write.
        try testing.expect(word & 0x3f00_0000 != 0x0800_0000);
        try testing.expect(word & 0x3f20_0c00 != 0x3820_0000);
    }
}

test "rust.code array literals lower deref coercions across heterogeneous references" {
    const source =
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait Drop {}
        \\#[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\#[lang="unsize"] trait Unsize<T: ?Sized> {}
        \\#[lang="coerce_unsized"] trait CoerceUnsized<T> {}
        \\impl<'a, 'b: 'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a U> for &'b T {}
        \\#[lang="deref"] trait Deref { #[lang="deref_target"] type Target: ?Sized; fn deref(&self) -> &Self::Target; }
        \\#[lang="deref_mut"] trait DerefMut: Deref { fn deref_mut(&mut self) -> &mut Self::Target; }
        \\#[lang="panic_bounds_check"] fn bounds(_: usize, _: usize) -> ! { loop {} }
        \\#[rustc_intrinsic] unsafe fn transmute<T, U>(x: T) -> U;
        \\struct OwnedStr(&'static str);
        \\impl Deref for OwnedStr { type Target = str; fn deref(&self) -> &str { self.0 } }
        \\struct OwnedBytes([u8; 2]);
        \\impl Deref for OwnedBytes { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } }
        \\struct MyBox<T>(T);
        \\impl<T> Deref for MyBox<T> { type Target = T; fn deref(&self) -> &T { &self.0 } }
        \\impl<T> DerefMut for MyBox<T> { fn deref_mut(&mut self) -> &mut T { &mut self.0 } }
        \\fn bytes(s: &str) -> &[u8] { unsafe { transmute(s) } }
        \\fn sum_first_bytes(xs: &[&str]) -> i32 {
        \\    (bytes(xs[0])[0] - b'a') as i32 + (bytes(xs[1])[0] - b'a') as i32
        \\}
        \\fn first<T>(xs: &[T]) -> &T { &xs[0] }
        \\fn second<T>(xs: &[T]) -> &T { &xs[1] }
        \\fn bump_all(xs: &mut [&mut i32]) -> i32 {
        \\    *xs[0] += 10; *xs[1] += 20; *xs[0] + *xs[1]
        \\}
        \\fn f() -> i32 {
        \\    let mut s = OwnedStr("c");
        \\    let r1 = sum_first_bytes(&[&s, "e"]);
        \\    let a: &str = *first(&[&s, "e"]);
        \\    let r2a = (bytes(a)[0] - b'a') as i32;
        \\    let b: &str = *second(&[&mut s, "g"]);
        \\    let r2 = r2a + (bytes(b)[0] - b'a') as i32;
        \\    let arr = [&s, "d"];
        \\    let r3 = (bytes(arr[0])[0] - b'a') as i32 + (bytes(arr[1])[0] - b'a') as i32;
        \\    let buf = OwnedBytes([4, 5]);
        \\    let raw: &[u8] = &[6, 7];
        \\    let b0: &[u8] = *first(&[&buf, raw]);
        \\    let b1: &[u8] = *second(&[&buf, raw]);
        \\    let r4 = (b0[0] + b1[1]) as i32;
        \\    let mut mb = MyBox(3i32);
        \\    let mut n = 4i32;
        \\    let r5 = bump_all(&mut [&mut mb, &mut n]);
        \\    let r6 = **first(&[&mut mb, &mut n]);
        \\    if r1 == 6 && r2 == 8 && r3 == 5 && r4 == 11 && r6 == 13 { r5 } else { 0 }
        \\}
    ;
    try expectSource(source, 37);
}

test "rust.code literal link_name calls local, foreign and archive symbols" {
    const t = testing;
    const prefix = if (@import("builtin").os.tag.isDarwin()) "\\x01_" else "\\x01";
    try expectAcross(
        "#[lang=\"sized\"] pub trait Sized {} #[lang=\"copy\"] pub trait Copy {} #[unsafe(no_mangle)] pub static BASE:i32 = 12;",
        "#![no_main] use dep::Sized; mod local { #[unsafe(no_mangle)] pub extern \"C\" fn add_ten(x:i32)->i32 { x + 10 } #[unsafe(export_name=\"" ++
            prefix ++
            "exported_val\")] pub extern \"C\" fn hidden()->i32 { 5 } }" ++
            " unsafe extern \"C\" { #[link_name=\"" ++
            prefix ++
            "add_ten\"] fn call_add(x:i32)->i32; #[link_name=\"" ++
            prefix ++
            "BASE\"] static REF_BASE:i32; fn exported_val()->i32; #[link_name=\"" ++
            prefix ++
            "abs\"] fn c_abs(x:i32)->i32; }" ++
            " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { unsafe { call_add(REF_BASE) + exported_val() + c_abs(-10) } }",
        .{ .rust2024, .rust2024 },
        37,
    );
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    const Case = struct {
        target: @import("../../ir/ssa/mod.zig").convention.Target,
        os: []const u8,
        archive: mono.Archive,
        decl: []const u8,
        linked: bool,
    };
    for ([_]Case{
        .{
            .target = .sysv,
            .os = "linux",
            .archive = .{ .name = "answer", .bytes = @embedFile("x86_64-linux-gnu.a") },
            .decl = "#[link(name=\"answer\",kind=\"static\")] unsafe extern \"C\" { #[link_name=\"\\x01answer\"] fn run()->i32; }",
            .linked = true,
        },
        .{
            .target = .win64,
            .os = "windows",
            .archive = .{ .name = "answer", .bytes = @embedFile("x86_64-windows-gnu.a") },
            .decl = "#[link(name=\"answer\",kind=\"static\")] unsafe extern \"C\" { #[link_name=\"\\x01answer\"] fn run()->i32; }",
            .linked = true,
        },
        .{
            .target = .aapcs64,
            .os = "linux",
            .archive = .{ .name = "given", .bytes = @embedFile("archive_linux.a") },
            .decl = "#[link(name=\"given\",kind=\"static\")] unsafe extern \"C\" { #[link_name=\"\\x01first\"] fn run(x:i32)->i32; }",
            .linked = true,
        },
        .{
            .target = .apple_arm64,
            .os = "macos",
            .archive = .{ .name = "given", .bytes = @embedFile("archive.a") },
            .decl = "#[link(name=\"given\",kind=\"static\")] unsafe extern \"C\" { #[link_name=\"\\x01_first\"] fn run(x:i32)->i32; }",
            .linked = true,
        },
        // On Mach-O, `\x01first` (without `_`) must not match the archive's `_first`.
        .{
            .target = .apple_arm64,
            .os = "macos",
            .archive = .{ .name = "given", .bytes = @embedFile("archive.a") },
            .decl = "#[link(name=\"given\",kind=\"static\")] unsafe extern \"C\" { #[link_name=\"\\x01first\"] fn run(x:i32)->i32; }",
            .linked = false,
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{
            .target = case.target,
            .cfg = &.{.{ .key = "target_os", .value = case.os }},
            .archives = &.{case.archive},
        };
        errdefer debug.print("{t} {s}: {?s}\n", .{ case.target, case.decl, out.fault });
        const body = if (mem.eql(u8, case.archive.name, "answer"))
            "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { unsafe { run() } }"
        else
            "#[unsafe(no_mangle)] pub extern \"C\" fn from_rust(x:i32)->i32 { x + 6 } #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { unsafe { run(0) } }";
        try compile.single(a, try mem.concat(a, u8, &.{ start, case.decl, body }), null, &out);
        const missing = try @import("../mono/linked.zig").unlinked(&out.module);
        try t.expectEqual(case.linked, missing == null);
    }
}
