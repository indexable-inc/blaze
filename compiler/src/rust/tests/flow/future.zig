const std = @import("std");
const flow = @import("../../flow/mod.zig");
const g = @import("../../flow/graph.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;
const testing = std.testing;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;

test "rust.flow coroutines are two machines over what they captured" {
    const rust = @import("../../mod.zig");
    const Fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D { fn drop(&mut self); }
            \\#[lang="drop_glue"] fn glue<T:?Sized>(x:&mut T) {}
            \\#[lang="future_trait"] trait F { #[lang="future_output"] type O; }
            \\#[lang="pin"] struct Holder<T>(T);
            \\#[lang="Context"] struct Task;
            \\enum Step { #[lang="Ready"] Done(bool), #[lang="Pending"] Wait } enum May<T> { #[lang="Some"] One(T), #[lang="None"] No }
            \\#[lang="into_future"] fn start(x:bool)->bool { x }
            \\#[lang="poll"] fn advance(x:Holder<&mut bool>,t:&mut Task)->Step {loop{}}
            \\struct Owned; impl D for Owned { fn drop(&mut self) {} }
            \\async fn waits()->bool { true.await }
            \\async fn immediate()->bool {true}
            \\async fn holds(a:Owned,b:[u8;2],i:usize)->u8 { let c=Owned; true.await; b[i] }
            \\fn blocks(x:i32,y:Owned) { let _g=gen move {yield x;yield 2i32;}; let _f=async move {let y=y; x}; let _nested=async move { let _in=async { x }; }; }
            ;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
        .read = Fixture.read,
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
    // The states that each machine can be entered in.
    const Row = struct { []const u8, []const usize };
    var seen: usize = 0;
    for ([_]Row{
        .{ "waits", &.{4} },             .{ "immediate", &.{3} }, .{ "holds", &.{4} },
        .{ "blocks", &.{ 5, 3, 3, 3 } },
    }) |row| {
        for (names.children(names.table.root)) |owner| {
            if (!mem.eql(u8, symbols.get(q.name(owner)), row[0])) continue;
            seen += 1;
            errdefer std.debug.print("{s}\n", .{row[0]});
            const h = try rust.body.lower(a, &names, owner, symbols);
            const t = try rust.body.check(a, ts, &q, &h);
            const sig = ts.items(ts.get((try q.signature(owner)).sig).sig.tys);
            var children: ArrayList(g.Body) = .empty;
            var cache: flow.Cache = .{};
            const parent = try flow.family(
                a,
                ts,
                &q,
                &cache,
                &h,
                &t,
                sig[sig.len - 1].term(),
                .rust2024,
                true,
                &children,
                .whole,
            );
            try testing.expect(parent == .body);
            try testing.expectEqual(sig.len - 1, parent.body.args);
            try testing.expectEqual(2 * row[1].len, children.items.len);
            for (children.items, 0..) |child, i| {
                try flow.validate(&child);
                const frame = child.frame.?;
                try testing.expectEqual(i % 2 == 0, frame.entry == .resume_);
                try testing.expectEqual(row[1][i / 2], frame.states);
                try testing.expectEqual(row[1][i / 2], child.blocks[0].terminator.switch_int.targets.len);
            }
        }
    }
    try testing.expectEqual(4, seen);
}

pub const tasks =
    \\ enum May<T>{#[lang="Some"] Some(T),#[lang="None"] None}
    \\ #[lang="pin"] struct Pin<P>(P); #[lang="Context"] struct Cx<'a>(&'a u8); enum Poll<T>{#[lang="Ready"] Ready(T),#[lang="Pending"] Pending}
    \\ #[lang="future_trait"] trait Future{#[lang="future_output"] type Output; #[lang="poll"] fn poll(s:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<Self::Output>;}
    \\ trait Into{type Output; type IntoFuture:Future<Output=Self::Output>; #[lang="into_future"] fn into_future(self)->Self::IntoFuture;}
    \\ impl<F:Future> Into for F{type Output=F::Output; type IntoFuture=F; fn into_future(self)->F{self}}
    \\ #[lang="iterator"] trait Iterator{type Item;}
    \\ struct V; impl D for V{fn release(&mut self){}} async fn tick(){} fn use_<T>(x:T){} fn look<T>(x:&T){}
;

test "rust.flow what a raw pointer reaches is not known after a suspension" {
    const rust = @import("../../mod.zig");
    // How many checks each keeps, in the two machines together. The build is optimized.
    const rows = [_]struct { []const u8, usize }{
        .{ "async fn f(a:[u8;4],mut n:usize)->u8 {let p=&raw mut n; if n<4 {tick().await; a[n]} else {0}}", 1 },
        .{
            "async fn f(a:[u8;4],mut n:usize)->u8 {let r=&mut n; let p=r as *mut usize; if *r<4 {tick().await; a[*r]} else {0}}",
            1,
        },
        .{
            "async fn f(a:[u8;4],mut n:usize)->u8 {let p=&raw mut n; tick().await; if n<4 {unsafe{*p=9}; a[n]} else {0}}",
            1,
        },
        .{ "async fn f(a:[u8;4],n:&mut usize)->u8 {if *n<4 {tick().await; a[*n]} else {0}}", 1 },
        .{ "async fn f(a:[u8;4],n:usize)->u8 {if n<4 {tick().await; a[n]} else {0}}", 0 },
    };
    const Source = struct {
        threadlocal var text: []const u8 = "";

        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return text;
        }
    };
    for (rows) |row| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        errdefer std.debug.print("{s}\n", .{row[0]});
        const a = arena.allocator();
        Source.text = try mem.concat(a, u8, &.{ row[0], tasks, @import("../flow.zig").markers });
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
            .read = Source.read,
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
        const owner = for (names.children(names.table.root)) |d| {
            if (mem.eql(u8, symbols.get(q.name(d)), "f")) break d;
        } else unreachable;
        const h = try rust.body.lower(a, &names, owner, symbols);
        const t = try rust.body.check(a, ts, &q, &h);
        try testing.expectEqual(0, t.faults.len);
        const sig = ts.items(ts.get((try q.signature(owner)).sig).sig.tys);
        var children: ArrayList(g.Body) = .empty;
        var cache: flow.Cache = .{};
        const parent = try flow.family(
            a,
            ts,
            &q,
            &cache,
            &h,
            &t,
            sig[sig.len - 1].term(),
            .rust2024,
            false,
            &children,
            .whole,
        );
        try testing.expect(parent == .body);
        try testing.expectEqual(2, children.items.len);
        var checks: usize = 0;
        for (children.items) |child| {
            for (child.blocks) |block| {
                checks += @intFromBool(block.terminator == .assert and block.terminator.assert.message == .bounds);
            }
        }
        try testing.expectEqual(row[1], checks);
    }
}

test "rust.flow coroutine bodies obey the borrow checker across suspensions" {
    // What rustc 1.102 says of each, in edition 2024.
    const rows = .{
        .{ "async fn f(x:&mut u8,d:V)->u8 {let r=&mut *x; tick().await; *r=1; *r}", 0 },
        .{ "async fn f(d:V) {let e=d; tick().await; use_(d)}", 382 },
        .{ "async fn f(d:V) {let e=async move {tick().await; use_(d)}; e.await}", 0 },
        .{ "fn f(d:V)->impl Future<Output=V> {async move {tick().await; d}}", 0 },
        .{ "fn f(d:V) {let e=async move {tick().await; use_(d)}; use_(d)}", 382 },
        .{ "fn f(d:V) {let mut n=0; let e=async {n=1; tick().await;}; n=2; use_(e)}", 506 },
        .{ "fn f(d:V) {let n=0; let e=async move {n=1; tick().await;}; use_(e)}", 594 },
        .{ "fn f(d:V) {let e; {let n=0u8; e=async {look(&n); tick().await;};} use_(e)}", 597 },
        .{ "fn f<'a>(x:&'a u8)->impl Future<Output=&'a u8>+'a {async move {tick().await; x}}", 0 },
        .{ "fn f<'a>(x:&'a u8,y:&u8)->impl Future<Output=&'a u8> {async move {tick().await; y}}", 1 },
        .{
            "fn f<'s,'p,E:Ep<'s>>(i:&mut Ir<'s,'p,E>) {let e=async {go(i); tick().await;};} trait Ep<'a>{type E:'a;} struct Ir<'s,'p,E:Ep<'s>>(&'p mut E::E,&'s u8); fn go<'s,'p,E:Ep<'s>>(i:&mut Ir<'s,'p,E>){}",
            0,
        },
        .{ "async fn f<'a>(x:&'a u8,y:&u8)->&'a u8 {tick().await; y}", 1 },
        .{ "async fn f<'a>(x:&'a u8,y:&u8)->&'a u8 {tick().await; let z:&'a u8=x; z}", 0 },
        .{ "async fn f(d:V)->&'static u8 {let n=1u8; tick().await; &n}", 515 },
        .{ "async fn f(d:V) {let n:u8; tick().await; look(&n)}", 381 },
        .{ "async fn f(d:V) {let mut v=V; let r=&v; tick().await; use_(v); look(r)}", 505 },
        .{ "async fn f(d:V) {loop {let e=V; if true {break} tick().await; if false {continue}; use_(e)}}", 0 },
        .{ "async fn f(t:(V,V)) {use_(t.0); tick().await; use_(t.1)}", 0 },
        .{ "async fn f(t:(V,V)) {use_(t.0); tick().await; use_(t)}", 382 },
        .{ "async fn f(d:V)->u8 {let c=|x:u8| {look(&d); x}; tick().await; c(1)}", 0 },
        .{ "fn f(d:V) {let mut g=gen move {let e=V; yield 1u8; use_(e); yield 2;}; use_(g);}", 0 },
        .{ "fn f(d:V) {let mut g=gen move {let e=V; let r=&e; yield 1u8; look(r);}; use_(g);}", 626 },
        .{ "fn f(d:V) {let mut g=gen move {let e=V; look(&e); yield 1u8; look(&e);}; use_(g);}", 0 },
        .{ "fn f(d:&mut V) {let mut g=gen move {let r=&mut *d; yield 1u8; look(r);}; use_(g);}", 0 },
        .{ "async fn f(d:V) {let a=[1u8,2]; let mut i=0; while i<2 {tick().await; look(&a[i]); i=i+1;}}", 0 },
        .{ "fn f<'a>(x:&'a mut u8)->impl Future<Output=()> {let e=async {*x=1; tick().await;}; *x=2; e}", 506 },
        .{ "async fn f<I:Into>(i:I,p:I::Output)->(I::Output,u8) {tick().await; (p,1)}", 0 },
        .{ "async fn f<I:Into>(i:I,p:I::Output)->(I::Output,I::Output) {tick().await; (p,p)}", 382 },
        .{ "async fn f(self_:&V,x:&u8)->u8 {let y=async {tick().await; *x}; y.await}", 0 },
    };
    inline for (rows) |row| comptime std.debug.assert(row.len == 2);
    var cases: [rows.len]struct { []const u8, u16 } = undefined;
    inline for (rows, &cases) |row, *case| case.* = .{ row[0] ++ tasks, row[1] };
    try @import("../flow.zig").sources(false, cases);
}

const kinds =
    \\ #[lang="sync"] unsafe auto trait Sync{} unsafe auto trait Send{} unsafe impl<T:Sync+?S> Send for &T{}
    \\ struct N(u8); impl !Send for N{} struct L(u8); impl !Sync for L{} fn send<T:Send>(x:T){}
    \\ async fn holds(){let n=N(1); tick().await; use_(n)} async fn plain(d:V){tick().await;}
    \\ struct Z(N); impl D for Z{fn release(&mut self){}} enum R<A,B>{O(A),E(B)} fn two<A,B>(a:A,b:B)->R<A,B>{R::O(a)}
    \\ fn get()->impl Future<Output=R<V,Z>>+Send {async {tick().await; two(V,Z(N(1)))}}
;

test "rust.flow coroutine is Send when what it holds across a suspension is" {
    // What rustc 1.102 says of each, in edition 2024.
    const rows = .{
        .{ "fn f(d:V) {send(async move {tick().await; use_(d)})}", 0 },
        .{ "fn f(d:V) {send(async {let n=N(1); tick().await; look(&n)})}", 277 },
        .{ "fn f(d:V) {send(async {let n=N(1); look(&n); tick().await;})}", 277 },
        .{ "fn f(d:V) {send(async {{let n=N(1); look(&n);} tick().await;})}", 0 },
        .{ "fn f(d:V) {send(async {let n=N(1); use_(n); tick().await;})}", 0 },
        .{ "fn f(d:V) {send(async {let n=N(1); look(&n); use_(n); tick().await;})}", 277 },
        .{ "fn f(n:N) {send(async move {let m=n; use_(m); tick().await;})}", 277 },
        .{ "fn f(n:N) {send(async move {tick().await;})}", 0 },
        .{ "fn f(n:N) {send(async move {tick().await; look(&n)})}", 277 },
        .{ "fn f(n:L) {send(async {tick().await; look(&n)})}", 277 },
        .{ "fn f(n:L) {send(async move {tick().await; use_(n)})}", 0 },
        .{ "fn f(n:L) {send(async move {let r=&n; tick().await; look(r)})}", 277 },
        .{ "fn f(d:V) {send(plain(d))}", 0 },
        // `Output` is stated by the opaque type of an `async fn` that borrows.
        .{
            "fn f(d:V) {send(async move {let m=Md::F(peek(&d)); tick().await; use_(m)})} enum Md<F:Future>{F(F),D(F::Output)} async fn peek(d:&V)->u8 {tick().await; 1}",
            0,
        },
        .{
            "fn f(d:V) {send(async move {let m=Md::F(peek(&d)); tick().await; use_(m)})} enum Md<F:Future>{F(F),D(F::Output)} async fn peek(d:&V)->N {tick().await; N(1)}",
            277,
        },
        .{ "fn f(d:V) {send(async {plain(d).await; holds().await})}", 277 },
        .{ "fn f(d:V) {let e=async {tick().await; look(&d)}; let g=async {e.await}; send(g)}", 0 },
        .{ "fn f<T>(x:T) {send(async move {tick().await; use_(x)})}", 277 },
        .{ "fn f<T:Send>(x:T) {send(async move {tick().await; use_(x)})}", 0 },
        .{ "fn f<T:Send>(x:&T) {send(async move {tick().await; look(x)})}", 277 },
        .{ "fn f<T:Send+Sync>(x:&T) {send(async move {tick().await; look(x)})}", 0 },
        .{ "fn f(d:V)->impl Future<Output=()>+Send {async move {let n=N(1); tick().await; use_(d)}}", 0 },
        .{ "fn f(d:V)->impl Future<Output=()>+Send {async move {N(1); tick().await; use_(d)}}", 0 },
        .{ "fn f(d:V) {send(async {match N(1) {N(x)=>{tick().await; use_(x)}}})}", 0 },
        .{ "fn f(d:V) {send(async {let x=N(1).0; tick().await; use_(x)})}", 0 },
        .{ "fn f(d:V) {send(gen move {let n=N(1); yield 1u8; use_(n)})}", 277 },
        .{ "fn f(d:V) {send(gen move {{let n=N(1); look(&n);} yield 1u8;})}", 0 },
        .{ "fn f(d:V) {send(async {let n; if true {n=N(1); use_(n)} else {tick().await}; tick().await;})}", 0 },
        .{ "fn f(c:bool) {send(async move {let n=N(1); if c {use_(n)}; tick().await;})}", 0 },
        .{ "fn f(d:V) {let c=|| async {let n=N(1); tick().await; look(&n)}; send(c())}", 277 },
        .{ "fn f(d:V) {send(async {loop {let n=N(1); if false {break} look(&n)} tick().await})}", 0 },
        .{
            "fn f(d:V) {send(async {let a=match two(1u8,N(1)) {R::O(v)=>v, R::E(e)=>return use_(e)}; tick().await; use_(a)})}",
            0,
        },
        .{
            "fn f(d:V) {send(async {let a=match two(V,Z(N(1))) {R::O(v)=>v, R::E(e)=>return use_(e)}; tick().await; use_(a)})}",
            0,
        },
        .{
            "fn f(d:V) {send(async {let a=match two(V,Z(N(1))) {R::O(v)=>v, R::E(e)=>return look(&e)}; tick().await; use_(a)})}",
            0,
        },
        .{ "fn f(d:V) {send(async {match two(V,Z(N(1))) {R::O(v)=>{tick().await; use_(v)}, R::E(e)=>use_(e)}})}", 277 },
        .{
            "fn f(d:V) {send(async {match &two(V,Z(N(1))) {R::O(v)=>{tick().await; use_(v)}, R::E(e)=>use_(e)}})}",
            277,
        },
        .{
            "fn f(d:V) {send(async {let r=two(L(1),2u8); match &r {R::E(e) if ok(e)=>tick().await, _=>{}} use_(r)})} fn ok<T>(x:&T)->bool{true}",
            0,
        },
        .{
            "fn f(d:V) {send(async {let r=two(L(1),2u8); match &r {R::O(e) if ok(e)=>{tick().await; look(e)}, _=>{}} use_(r)})} fn ok<T>(x:&T)->bool{true}",
            277,
        },
        .{
            "fn f(d:V) {send(async {let a=match get().await {R::O(v)=>v, R::E(e)=>return use_(e)}; tick().await; use_(a)})}",
            0,
        },
        .{ "fn f(d:V) {send(async {let a=get().await; use_(a); tick().await;})}", 0 },
        .{ "fn f(d:V) {send(async {get().await; tick().await;})}", 0 },
        .{
            "fn f(d:V) {send(async {let a=match get().await {R::O(v)=>v, R::E(e)=>return look(&e)}; tick().await; use_(a)})}",
            0,
        },
        .{ "fn f(d:V) {send(async {match get().await {R::O(v)=>tick().await, R::E(e)=>use_(e)}})}", 277 },
        .{
            "fn f(d:V) {send(async {let a=W(V); tick().await; use_(a)})} trait Al{} impl Al for V{} struct W<A:Al>(A); unsafe impl<A:Al+Send> Send for W<A>{}",
            0,
        },
    };
    var cases: [rows.len]struct { []const u8, u16 } = undefined;
    inline for (rows, &cases) |row, *case| case.* = .{ row[0] ++ tasks ++ kinds, row[1] };
    try @import("../flow.zig").sources(false, cases);
    // Another body's coroutine is known when this one is checked.
    try @import("../flow.zig").sources(false, [_]struct { void, []const u8, u16 }{.{
        {},
        "fn f(d:V) {send(holds())}" ++ tasks ++ kinds,
        277,
    }});
}

test "rust.flow coroutine is Send for the lifetimes that it captured" {
    const impls =
        \\ struct Iv<L,T>(*const u8,fn(L)->L,fn(T)->T); unsafe impl<L> Send for Iv<L,L>{} struct St<T>(*const u8,T); unsafe impl Send for St<&'static u8>{}
        \\ struct Li<L,T>(*const u8,L,T); unsafe impl<L:Lk> Send for Li<L,L::T> where L::T:Send{} trait Lk{type T;} impl<'a> Lk for &'a u8{type T=&'a u8;}
        \\ fn make<'a>(x:&'a u8)->Iv<&'a u8,&'a u8>{loop{}} struct Me<'a>(R<&'a Me<'a>,u8>,Iv<&'a u8,&'a u8>); unsafe impl<'a> Sync for Me<'a>{}
    ;
    // What rustc 1.102 says of each, in edition 2024.
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:Li<&'a u8,&'a u8>) {send(async move {use_(x)})}" ++ tasks ++ kinds ++ impls, 0 },
        .{ "fn f<'a>(x:Li<&'a u8,&'a u8>) {send(move|| {look(&x)})}" ++ tasks ++ kinds ++ impls, 0 },
        .{
            "fn f<'a>(x:(R<Iv<&'a u8,&'a u8>,u8>,u8)) {send(async move {tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                impls,
            0,
        },
        .{
            "fn f<'a>(x:Iv<&'a u8,&'a u8>) {send(async move {send(async move {use_(x)})})}" ++ tasks ++ kinds ++ impls,
            0,
        },
        .{ "fn f<'a>(x:Me<'a>) {send(async move {use_(x)})}" ++ tasks ++ kinds ++ impls, 0 },
        .{ "fn f(x:(St<&'static u8>,u8)) {send(async move {tick().await; use_(x)})}" ++ tasks ++ kinds ++ impls, 0 },
        .{ "fn f<'a>(x:(St<&'a u8>,u8)) {send(async move {use_(x)})}" ++ tasks ++ kinds ++ impls, 1 },
        .{ "fn f<'a,'b>(x:Iv<&'a u8,&'b u8>) {send(async move {use_(x)})}" ++ tasks ++ kinds ++ impls, 1 },
        .{ "fn f<'a,'b>(x:Iv<&'a u8,&'b u8>) {send(x)}" ++ tasks ++ kinds ++ impls, 1 },
    });
    // The second holds a local of the same type as a capture, and nothing says that their lifetimes agree.
    try @import("../flow.zig").sources(false, [_]struct { void, []const u8, u16 }{
        .{
            {},
            "fn f<'a>(z:&'a u8) {send(async move {let x=make(z); tick().await; use_(x)})}" ++ tasks ++ kinds ++ impls,
            1,
        },
        .{
            {},
            "fn f<'a>(y:Iv<&'a u8,&'a u8>,z:&'a u8) {send(async move {let x=make(z); tick().await; use_(x); use_(y)})}" ++ tasks ++ kinds ++ impls,
            1,
        },
    });
}

test "rust.flow coroutine is Send when a projection in what it holds stands for something that is" {
    const items =
        \\ trait It{type V;} trait Kn:It{type K;} impl<P:?S+It<V=R<T,E>>,T,E> Kn for P{type K=T;} fn mk<T>()->T{loop{}} struct Bx<P:?S>(*const P);
        \\ struct Hd<P:?S+Kn>(R<P::K,u8>,*const P); unsafe impl<P:?S+Kn> Send for Hd<P> where P::K:Send{}
        \\ impl<P:?S+It> It for Bx<P>{type V=P::V;} trait Az{} impl It for dyn Az{type V=R<u8,u8>;}
        \\ trait Ap<A>{type V;} impl<F,A,Q> Ap<A> for F where F:FnOnce(A)->Q{type V=Q;} fn id(x:u8)->u8{x} fn st(x:&'static u8)->u8{1}
        \\ struct Hf<A,F:Ap<A>>(R<F::V,u8>,*const (A,F)); unsafe impl<A,F:Ap<A>> Send for Hf<A,F> where F::V:Send{} fn hf<A,F:Ap<A>>(f:F)->Hf<A,F>{loop{}}
        \\ trait Sv{type V;} struct Dy<'l>(&'l u8); trait Fr<T>{} impl<'l,E:Az+'l> Fr<E> for Dy<'l>{} impl Az for u8{} trait In<T>{} impl<T,U:Fr<T>> In<U> for T{}
        \\ struct Hg<X:Sv>(*const X); unsafe impl<X:Sv> Send for Hg<X> where X::V:In<Dy<'static>>{}
        \\ struct Cs; impl Fr<Cs> for Dy<'static>{} struct Hy<'a>(&'a u8); impl<'a> Sv for Hy<'a>{type V=Cs;} fn oq(x:u8)->impl Az{x}
        \\ trait Ar{type I;} impl<T> Ar for [T;8]{type I=T;} impl<T> Ar for [T;7]{type I=T;} struct Hs<X:Ar>(*const X); unsafe impl<X:Ar> Send for Hs<X> where X::I:Send{}
        \\ struct Hk<'a>(&'a u8); impl<'a> Hk<'a>{const L:usize=8;}
        \\ struct Hj<F:Ap<u8>>(*const F); unsafe impl<F:Ap<u8>> Send for Hj<F> where F::V:Az{} fn hj<F:Ap<u8>>(f:F)->Hj<F>{loop{}}
        \\ struct Pa<A:It,B:It>(*const (A,B)); unsafe impl<A:It,B:It<V=A::V>> Send for Pa<A,B>{} struct Pw<'a>(&'a u8); impl<'a> It for Pw<'a>{type V=u8;}
        \\ struct Pv<'a>(&'a u8); impl<'a> It for Pv<'a>{type V=R<<Pw<'a> as It>::V,u8>;} struct Pl<'a>(&'a u8); impl<'a> It for Pl<'a>{type V=&'a u8;}
        \\ struct Hv<A:It>(R<A::V,u8>,*const A); unsafe impl<A:It> Send for Hv<A> where A::V:Send{} fn hv<A:It>(a:A)->Hv<A>{loop{}}
        \\ fn op<'a>(x:&'a u8)->impl It<V=u8>{Pw(x)} struct Pq<'a>(&'a u8); impl<'a> It for Pq<'a>{type V=N;} fn on<'a>(x:&'a u8)->impl It<V=N>{Pq(x)}
        \\ struct Hi<'a>(&'a u8); impl<'a> Sv for Hi<'a>{type V=&'a u8;} struct Fl<I,G>(I,G); trait Pk{type V;} impl<I:Sv,G:FnOnce(I::V)->bool> Pk for Fl<I,G>{type V=I;} struct Hq<X:Pk>(X::V); impl<X:Pk> Az for Hq<X>{} fn hq<X:Pk>(x:X)->Hq<X>{loop{}} struct Hn<'a>(&'a u8,N); impl<'a> Sv for Hn<'a>{type V=&'a u8;}
    ;
    const ever =
        " struct Ck<X,Y>(X,Y); impl<X,T:'static> Sv for Ck<X,T>{type V=T;} impl<A:Sv> Sv for &mut A{type V=A::V;} struct Hc<X:Sv>(X::V); fn hc<X:Sv>(x:X)->Hc<X>{loop{}}";
    const owned = tasks ++
        kinds ++
        items ++
        ever ++
        " struct Owned(Hc<Ck<u8,&'static u8>>); fn spawn<F:Future+Send+'static>(_:F){}";
    // What rustc 1.102 says of each, in edition 2024.
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f() {send(async {let x=mk::<Hd<dyn It<V=R<u8,u8>>>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f() {send(async {let x=mk::<Hd<Bx<dyn It<V=R<u8,u8>>>>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f() {send(async {let x=mk::<Hd<dyn It<V=R<N,u8>>>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            277,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hf::<u8,_>(|x:u8|x); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hf::<u8,_>(|x:u8|N(x)); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            277,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hf::<&u8,_>(|x:&u8|1u8); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hf::<u8,_>(id); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hf::<u8,_>(|x:u8|z); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a,X:Sv<V=u8>>(z:&'a u8,y:&'a X) {send(async move {let x=mk::<Hg<X>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a,X:Sv<V=u16>>(z:&'a u8,y:&'a X) {send(async move {let x=mk::<Hg<X>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            277,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=mk::<Hg<Hy<'a>>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hj(|x:u8|{let y=z; oq(x)}); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hj(|x:u8|{let y=z; N(x)}); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            277,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=mk::<Hs<[&'a u8;Hk::L]>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=mk::<Hs<[N;Hk::L]>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            277,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=mk::<Pa<Pw<'a>,Pw<'a>>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=mk::<Pa<Pv<'a>,Pv<'a>>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hv(op(z)); tick().await; use_(x)})}" ++ tasks ++ kinds ++ items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hv(on(z)); tick().await; use_(x)})}" ++ tasks ++ kinds ++ items,
            277,
        },
        // One projection stands for another.
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hz(Hw(|x:u8|Hy(z))); tick().await; use_(x)})} struct Hw<F>(F); impl<F:Ap<u8>> Sv for Hw<F>{type V=F::V;} struct Hz<X:Sv>(<X::V as Sv>::V) where X::V:Sv; fn hz<X:Sv>(x:X)->Hz<X> where X::V:Sv{loop{}}" ++ tasks ++ kinds ++ items,
            0,
        },
        // An impl for a parameter that outlives every lifetime.
        .{
            "fn f<'a,T:Send+'static>(z:&'a u8,k:T) {send(async move {let mut c=Ck(z,k); let x=hc(&mut c); tick().await; use_(x)})}" ++ tasks ++ kinds ++ items ++ ever,
            0,
        },
        .{
            "fn f<'a,T:Send+'static>(z:&'a u8,k:T) {send(async move {let x=hc(Ck(z,k)); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items ++
                ever,
            0,
        },
        .{
            "fn f<'a,T:'static>(z:&'a u8) {send(async move {let x=hc(mk::<Ck<&'a u8,T>>()); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items ++
                ever,
            277,
        },
        // The projected field needs T: 'static even when hidden behind a return type or held over await.
        .{ "fn f(){send(make())} impl Az for Owned{} fn make()->impl Az{mk::<Owned>()}" ++ owned, 0 },
        .{ "fn f(x:Owned){spawn(run(x))} async fn run(x:Owned){tick().await; use_(x)}" ++ owned, 0 },
        .{ "fn f(){spawn(run())} async fn run(){let x=mk::<Owned>(); tick().await; use_(x)}" ++ owned, 0 },
        .{ "fn f(){spawn(async {let x=mk::<Owned>(); tick().await; use_(x)})}" ++ owned, 0 },
        .{
            "fn f(x:&u8){spawn(run(x))} async fn run(x:&u8){let y=mk::<Owned>(); tick().await; use_((y,x))}" ++ owned,
            1,
        },
        .{ "fn f(){spawn(async {let y=mk::<(Owned,N)>(); tick().await; use_(y)})}" ++ owned, 277 },
        // Held locals and hidden types that mention lifetimes or closures still pay their impl debts.
        .{
            "fn f(x:&[u8]){send(run(x))} async fn run(x:&[u8]){let p=(x,mk::<Owned>()); tick().await; use_(p)}" ++
                owned,
            0,
        },
        .{
            "fn f(x:&[u8]){send(run(x))} struct Ctx<'a>(&'a [u8],Owned); async fn run(x:&[u8]){let c=Ctx(x,mk::<Owned>()); tick().await; use_(c)}" ++ owned,
            0,
        },
        .{
            "fn f(x:&[u8]){send(outer(x))} async fn leaf(x:&[u8]){let o=mk::<Owned>(); tick().await; use_((o,x))} async fn outer(x:&[u8]){leaf(x).await}" ++ owned,
            0,
        },
        .{
            "fn f(x:&[u8]){send(make(x))} impl Az for (&[u8],Owned){} fn make(x:&[u8])->impl Az+'_{ (x,mk::<Owned>()) }" ++ owned,
            0,
        },
        .{
            "fn f(){send(run())} async fn run(){let o=mk::<Owned>(); let c=move||use_(o); tick().await; c()}" ++ owned,
            0,
        },
        .{
            "fn f(){send(run())} async fn run(){let g=async{let o=mk::<Owned>(); tick().await; use_(o)}; tick().await; g.await}" ++ owned,
            0,
        },
        .{
            "fn f(){send(make())} fn make()->impl FnOnce(){let o=mk::<Owned>(); move||use_(o)}" ++ owned,
            0,
        },
        .{
            "fn f(s:&Svc,x:&[u8]){send(s.go(x))} trait Go{async fn go(&self,x:&[u8]);} struct Svc; impl Go for Svc{async fn go(&self,x:&[u8]){let o=mk::<Owned>(); tick().await; use_((o,x))}}" ++ owned,
            0,
        },
        .{
            "fn f(s:&Svc,x:&[u8]){send(s.go(x))} trait Go{async fn go(&self,x:&[u8]){let o=mk::<Owned>(); tick().await; use_((o,x))}} struct Svc; impl Go for Svc{}" ++ owned,
            0,
        },
        .{
            "fn f(x:&[u8]){send(async move{let o=mk::<Owned>(); let p=(x,o); tick().await; use_(p)})}" ++ owned,
            0,
        },
        .{
            "fn f(s:&Svc,x:&[u8]){send(async move{s.go(x).await})} trait Go{async fn go(&self,x:&[u8]);} struct Svc; impl Go for Svc{async fn go(&self,x:&[u8]){let n=N(1); tick().await; use_((n,x))}}" ++ owned,
            277,
        },
        .{
            "fn f(x:&[u8]){send(async move{let p=(x,N(1)); tick().await; use_(p)})}" ++ owned,
            277,
        },
        .{
            "fn f(x:&[u8]){send(run(x))} trait Pr{type St:Send;} struct Q<D>(D); struct S0<D>(D); impl<D:Send+'static> Pr for Q<D>{type St=S0<D>;} struct Sy<P:Pr>(P::St); async fn run(x:&[u8]){let y=mk::<Sy<Q<&'static u8>>>(); tick().await; use_((y,x))}" ++ owned,
            0,
        },
        .{
            "fn f(s:&Svc,x:&[u8]){send(s.go(x))} trait Pr{type St:Send;} struct Q<D>(D); struct S0<D>(D); impl<D:Send+'static> Pr for Q<D>{type St=S0<D>;} struct Sy<P:Pr>(P::St); trait Go{async fn go(&self,x:&[u8]);} struct Svc; impl Go for Svc{async fn go(&self,x:&[u8]){let y=mk::<Sy<Q<&'static u8>>>(); tick().await; use_((y,x))}}" ++ owned,
            0,
        },
        .{
            "fn f(x:&u8){send(run(x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Gd<'a>((Bs<'static>,&'a u8)); async fn run(x:&u8){let y=mk::<Gd<'_>>(); tick().await; use_((y,x))}" ++ owned,
            0,
        },
        .{
            "fn f(x:&u8){send(run(mk::<Bs<'static>>(),x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} async fn run<T>(a:T,x:&u8){tick().await; use_((a,x))}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(x:&'a u8){send(run(mk::<Bs<'a>>(),x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} async fn run<T>(a:T,x:&u8){tick().await; use_((a,x))}" ++ owned,
            1,
        },
        .{
            "fn f(s:&Svc,x:&u8){send(s.go(mk::<Bs<'static>>(),x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} trait Go{async fn go<T>(&self,a:T,x:&u8);} struct Svc; impl Go for Svc{async fn go<T>(&self,a:T,x:&u8){tick().await; use_((a,x))}}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(s:&Svc,x:&'a u8){send(s.go(mk::<Bs<'a>>(),x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} trait Go{async fn go<T>(&self,a:T,x:&u8);} struct Svc; impl Go for Svc{async fn go<T>(&self,a:T,x:&u8){tick().await; use_((a,x))}}" ++ owned,
            1,
        },
        .{
            "fn f(s:&Svc,x:&u8){send(s.go(mk::<Bs<'static>>(),x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} trait Go{async fn go<T>(&self,a:T,x:&u8){tick().await; use_((a,x))}} struct Svc; impl Go for Svc{}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(s:&Svc,x:&'a u8){send(s.go(mk::<Bs<'a>>(),x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} trait Go{async fn go<T>(&self,a:T,x:&u8){tick().await; use_((a,x))}} struct Svc; impl Go for Svc{}" ++ owned,
            1,
        },
        // Non-coroutine default trait method returning a lifetime-sensitive concrete type.
        .{
            "fn f(s:&Svc,x:Bs<'static>){send(s.go(x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} trait Go{fn go<T>(&self,x:T)->impl Az{Wp(x)}} struct Svc; impl Go for Svc{}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(s:&Svc,x:Bs<'a>){send(s.go(x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} trait Go{fn go<T>(&self,x:T)->impl Az{Wp(x)}} struct Svc; impl Go for Svc{}" ++ owned,
            1,
        },
        // Default and overridden trait methods returning opaques with swapped lifetime-bearing arguments.
        .{
            "fn f<'a>(s:&Svc,x:Bs<'static>,y:Bs<'a>){send(s.go(x,y))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} fn hold<A,B>(a:A,_:B)->impl Az{Wp(a)} trait Go<A,B>{fn go(&self,a:A,b:B)->impl Az{hold(b,a)}} struct Svc; impl<A,B> Go<A,B> for Svc{}" ++ owned,
            1,
        },
        .{
            "fn f<'a>(s:&Svc,x:Bs<'a>,y:Bs<'static>){send(s.go(x,y))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} fn hold<A,B>(a:A,_:B)->impl Az{Wp(a)} trait Go<A,B>{fn go(&self,a:A,b:B)->impl Az{hold(b,a)}} struct Svc; impl<A,B> Go<A,B> for Svc{}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(s:&Svc,x:Bs<'static>,y:Bs<'a>){send(s.go(x,y))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} fn hold<A,B>(a:A,_:B)->impl Az{Wp(a)} trait Go<A,B>{fn go(&self,a:A,b:B)->impl Az;} struct Svc; impl<X,Y> Go<X,Y> for Svc{fn go(&self,a:X,b:Y)->impl Az{hold(b,a)}}" ++ owned,
            1,
        },
        .{
            "fn f<'a>(s:&Svc,x:Bs<'a>,y:Bs<'static>){send(s.go(x,y))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} fn hold<A,B>(a:A,_:B)->impl Az{Wp(a)} trait Go<A,B>{fn go(&self,a:A,b:B)->impl Az;} struct Svc; impl<X,Y> Go<X,Y> for Svc{fn go(&self,a:X,b:Y)->impl Az{hold(b,a)}}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(x:&'a u8){send(run(mk::<Bd<'a>>(),x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Bd<'a>((Bs<'a>,&'a u8)); async fn run<T>(y:T,x:&u8){tick().await; use_((y,x))}" ++ owned,
            1,
        },
        // Nested opaque inside a trait method's associated-type bound preserves caller lifetimes.
        .{
            "fn f(s:&Svc,x:Bs<'static>){send(hv(s.go(x)))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} struct Ig<T>(T); impl<T> It for Ig<T>{type V=Wp<T>;} trait Go{fn go<T>(&self,x:T)->impl It<V=impl Az>;} struct Svc; impl Go for Svc{fn go<T>(&self,x:T)->Ig<T>{Ig(x)}}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(s:&Svc,x:Bs<'a>){send(hv(s.go(x)))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} struct Ig<T>(T); impl<T> It for Ig<T>{type V=Wp<T>;} trait Go{fn go<T>(&self,x:T)->impl It<V=impl Az>;} struct Svc; impl Go for Svc{fn go<T>(&self,x:T)->Ig<T>{Ig(x)}}" ++ owned,
            1,
        },
        // Nested projection inside a tuple return normalizes while preserving caller lifetimes.
        .{
            "fn f(s:&Svc,x:Bs<'static>){send(s.go(x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} struct Ig<T>(T); impl<T> It for Ig<T>{type V=(Wp<T>,u8);} trait Go{fn go<T>(&self,x:T)->(u8,(impl Az,u8));} struct Svc; impl Go for Svc{fn go<T>(&self,x:T)->(u8,<Ig<T> as It>::V){(0,(Wp(x),1))}}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(s:&Svc,x:Bs<'a>){send(s.go(x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Wp<T>(T); impl<T> Az for Wp<T>{} struct Ig<T>(T); impl<T> It for Ig<T>{type V=(Wp<T>,u8);} trait Go{fn go<T>(&self,x:T)->(u8,(impl Az,u8));} struct Svc; impl Go for Svc{fn go<T>(&self,x:T)->(u8,<Ig<T> as It>::V){(0,(Wp(x),1))}}" ++ owned,
            1,
        },
        // Caller-supplied lifetime-sensitive value paired with a local borrow across await.
        .{
            "fn f(){send(run(mk::<Bs<'static>>()))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} async fn run<T>(a:T){let n=1u8; let p=(a,&n); tick().await; use_(p)}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(a:Bs<'a>){send(run(a))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} async fn run<T>(a:T){let n=1u8; let p=(a,&n); tick().await; use_(p)}" ++ owned,
            1,
        },
        .{
            "fn f(){send(run(mk::<Bs<'static>>()))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Pair<A,B>(A,B); async fn run<T>(a:T){let n=1u8; let p=Pair(a,&n); tick().await; use_(p)}" ++ owned,
            0,
        },
        .{
            "fn f<'a>(a:Bs<'a>){send(run(a))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Pair<A,B>(A,B); async fn run<T>(a:T){let n=1u8; let p=Pair(a,&n); tick().await; use_(p)}" ++ owned,
            1,
        },
        .{
            "fn f(s:&Svc,x:&[u8]){send(async move{s.go(x).await})} trait Go{async fn go(&self,x:&[u8]){tick().await; use_(x)}} struct Svc; impl Go for Svc{async fn go(&self,x:&[u8]){let n=N(1); tick().await; use_((n,x))}}" ++ owned,
            277,
        },
        .{
            "fn f(s:&Svc,x:&[u8]){send(s.go(x))} trait Go{async fn go(&self,x:&[u8]){let n=N(1); tick().await; use_((n,x))}} struct Svc; impl Go for Svc{async fn go(&self,x:&[u8]){let o=mk::<Owned>(); tick().await; use_((o,x))}}" ++ owned,
            0,
        },
        .{
            "fn f(x:&[u8]){send(top(x))} async fn leaf(x:&[u8]){let o=mk::<Owned>(); tick().await; use_((o,x))} async fn mid(x:&[u8]){let a=leaf(x); let b=leaf(x); tick().await; a.await; b.await} async fn top(x:&[u8]){let a=mid(x); let b=mid(x); tick().await; a.await; b.await}" ++ owned,
            0,
        },
        // The body that made an opaque type proved the projections in it.
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hide(z); tick().await; use_(x)})} fn hide<'r,'a:'r>(z:&'a u8)->impl Az+'r{hq(Fl(Hi(z),move|r:&'a u8|true))}" ++ tasks ++ kinds ++ items,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hide(z); tick().await; use_(x)})} fn hide<'r,'a:'r>(z:&'a u8)->impl Az+'r{hq(Fl(Hn(z,N(1)),move|r:&'a u8|true))}" ++ tasks ++ kinds ++ items,
            277,
        },
    });
    // An impl that asks for a bound with any lifetime.
    const wide =
        " struct Ins<F>(F); impl<A,F:for<'x> Ap<&'x A,V=()>> Ap<A> for Ins<F>{type V=A;} struct Hh<T>(*const T); unsafe impl<T> Send for Hh<T> where for<'x> &'x T:Al{} trait Al{} impl Al for &'static u8{} impl<'x> Al for &'x u16{}";
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hf::<u8,_>(Ins(|x:&u8|{let y=z;})); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items ++
                wide,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=hf::<N,_>(Ins(|x:&N|{let y=z;})); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items ++
                wide,
            277,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=mk::<Hh<u16>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items ++
                wide,
            0,
        },
        .{
            "fn f<'a>(z:&'a u8) {send(async move {let x=mk::<Hh<u8>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items ++
                wide,
            277,
        },
    });
    // A bound for any lifetime gives an item without its value.
    const any =
        " fn mk<T>()->T{loop{}} trait Ex<'c>{type D:Db;} trait Db{type Q;} trait Ds{type Q:Send;} trait Es<'c>{type D:Ds;} trait Tk<'c>{type V;} impl<'c> Tk<'c> for &'c mut u8{type V=N;} struct Zl<T>(*const T); unsafe impl<T> Send for Zl<T>{} struct Zm<T>(T);";
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,X>(z:&'a mut X) where for<'b> &'b mut X:Ex<'b> {send(async move {let x=mk::<Zl<<<&'a mut X as Ex<'a>>::D as Db>::Q>>(); tick().await; use_(x)})}" ++ tasks ++ kinds ++ any,
            0,
        },
        .{
            "fn f<'a,X>(z:&'a mut X) where for<'b> &'b mut X:Es<'b> {send(async move {let x=mk::<Zm<<<&'a mut X as Es<'a>>::D as Ds>::Q>>(); tick().await; use_(x)})}" ++ tasks ++ kinds ++ any,
            0,
        },
        .{
            "fn f<'a,X>(z:&'a mut X) where for<'b> &'b mut X:Tk<'b> {send(async move {let x=mk::<Zm<<&'a mut u8 as Tk<'a>>::V>>(); tick().await; use_(x)})}" ++ tasks ++ kinds ++ any,
            277,
        },
    });
    // The impl is only for an object that lives for ever, or the parameter has one lifetime. Nobody outside knows those
    // of a local.
    try @import("../flow.zig").sources(false, [_]struct { void, []const u8, u16 }{
        .{
            {},
            "fn f<'a,T:Send+'a>(z:&'a u8,k:T) {send(async move {let x=hc(Ck(z,k)); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items ++
                ever,
            310,
        },
        .{
            {},
            "fn f<'a,X>(z:&'a mut X) where for<'b> &'b mut X:Ex<'b> {send(async move {let x=mk::<Zm<<<&'a mut X as Ex<'a>>::D as Db>::Q>>(); tick().await; use_(x)})}" ++ tasks ++ kinds ++ any,
            277,
        },
        .{ {}, "fn f() {send(async {let x=mk::<Hd<dyn Az>>(); tick().await; use_(x)})}" ++ tasks ++ kinds ++ items, 1 },
        .{
            {},
            "fn f() {send(async {let x=mk::<Hd<Bx<dyn Az>>>(); tick().await; use_(x)})}" ++ tasks ++ kinds ++ items,
            1,
        },
        .{
            {},
            "fn f<'a>(z:&'a u8) {send(async move {let x=hf::<&'static u8,_>(st); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            1,
        },
        .{
            {},
            "fn f<'a>(z:&'a u8) {send(async move {let x=hq(Fl(Hi(z),move|r:&'a u8|true)); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            1,
        },
        .{
            {},
            "fn f<'a>(z:&'a u8) {send(async move {let x=hf::<&'a u8,_>(|x:&'a u8|1u8); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            1,
        },
        .{
            {},
            "fn f<'a>(z:&'a u8) {send(async move {let x=mk::<Pa<Pl<'a>,Pl<'a>>>(); tick().await; use_(x)})}" ++
                tasks ++
                kinds ++
                items,
            1,
        },
        .{
            {},
            "fn f(){send(run())} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} async fn run(){let n=1u8; let b=Bs(&n); tick().await; use_(b)}" ++ tasks ++ kinds,
            1,
        },
        .{
            {},
            "fn f(x:&'static u8){send(run(x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} async fn run(x:&u8){let n=1u8; let b=Bs(&n); tick().await; use_((b,x))}" ++ tasks ++ kinds,
            1,
        },
        .{
            {},
            "fn f(x:&'static u8){send(Bs(x)); let m=1u8; send(run(&m))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} async fn run(x:&u8){let n=1u8; let b=Bs(&n); tick().await; use_((b,x))}" ++ tasks ++ kinds,
            1,
        },
        .{
            {},
            "fn f(x:&u8){send(run(x))} struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{} struct Bd<'a>((Bs<'a>,&'a u8)); async fn run(x:&u8){let y=mk::<Bd<'_>>(); tick().await; use_((y,x))}" ++ owned,
            1,
        },
    });
    // Exact gap errors for unproved erased opaque locals and depth-exhausted auto-trait wrappers.
    {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const markers = @import("../flow.zig").markers;
        const bs = " struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{}";
        const gap_cases = .{
            "fn f(){send(run())} async fn run(){let n=1u8; let b=Bs(&n); tick().await; use_(b)}" ++
                bs ++ tasks ++ kinds ++ markers,
            "fn f(x:&'static u8){send(run(x))} async fn run(x:&u8){let n=1u8; let b=Bs(&n); tick().await; use_((b,x))}" ++
                bs ++ tasks ++ kinds ++ markers,
            "fn f(x:&'static u8){send(Bs(x)); let m=1u8; send(run(&m))} async fn run(x:&u8){let n=1u8; let b=Bs(&n); tick().await; use_((b,x))}" ++
                bs ++ tasks ++ kinds ++ markers,
            "fn f(x:&u8){send(run(x))} struct Bd<'a>((Bs<'a>,&'a u8)); async fn run(x:&u8){let y=mk::<Bd<'_>>(); tick().await; use_((y,x))}" ++
                bs ++ owned ++ markers,
            "fn f(){send(run())} unsafe impl<'a> Send for (&'a u8,) where 'a:'static{} async fn run(){let n=1u8; let p=(&n,); tick().await; use_(p)}" ++
                tasks ++ kinds ++ markers,
        };
        inline for (gap_cases) |src| {
            const res = try @import("../flow.zig").single(a, src);
            try testing.expectError(error.GapOutlives, res.out);
        }
        const open = "(((((((((((((((((((((((((((((((((((((((((((((((((";
        const close =
            ",),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),),)";
        const wrapped = try @import("../flow.zig").single(
            a,
            "fn f(){send(" ++ open ++ "run()" ++ close ++
                ")} async fn run(){let n=1u8; let b=Bs(&n); tick().await; use_(b)}" ++
                bs ++ tasks ++ kinds ++ markers,
        );
        try testing.expectError(error.GapOutlives, wrapped.out);
        const limit = ty.nesting_limit;
        var deep_src: ArrayList(u8) = .empty;
        try deep_src.appendSlice(
            a,
            try fmt.allocPrint(
                a,
                "#![recursion_limit=\"{d}\"] fn f(){{send(wrap(run()))}} fn wrap<T>(_:T)->W0<T>{{loop{{}}}} async fn run(){{let n=1u8; let b=Bs(&n); tick().await; use_(b)}} ",
                .{limit + 44},
            ),
        );
        for (0..limit + 1) |i| {
            if (i == limit) {
                try deep_src.appendSlice(a, try fmt.allocPrint(a, "struct W{d}<T>(T); ", .{limit}));
            } else {
                try deep_src.appendSlice(a, try fmt.allocPrint(a, "struct W{d}<T>(W{d}<T>); ", .{ i, i + 1 }));
            }
        }
        try deep_src.appendSlice(a, bs ++ tasks ++ kinds ++ markers);
        const deep = try @import("../flow.zig").single(a, deep_src.items);
        try testing.expectError(error.GapRegionDepth, deep.out);
    }
}

test "rust.flow deep async chains, combinators, sequential awaits and recursive held ADTs" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const bs = " struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{}";
    const ph = " #[lang=\"phantom_data\"] struct Ph<T:?S>;";
    var rows: ArrayList(struct { []const u8, u16 }) = .empty;

    // 1. Large sequential multi-await async fn (100 awaits with locals, slices, closures, and Send checks).
    {
        var seq_ok: ArrayList(u8) = .empty;
        try seq_ok.appendSlice(
            a,
            "enum Res<T,E>{Ok(T),Err(E)} struct Err; fn step(_:&[u8],_:u8)->impl Future<Output=Res<u8,Err>>{async{tick().await; Res::Ok(1)}} ",
        );
        try seq_ok.appendSlice(
            a,
            "async fn big<T>(xs:&[u8],b:T)->Res<(),Err>{let mut acc=0u8; let add=|x:u8,y:u8|x; ",
        );
        for (0..100) |i| {
            try seq_ok.appendSlice(a, try fmt.allocPrint(
                a,
                "let v{d}=match step(xs,{d}).await{{Res::Ok(v)=>v,Res::Err(e)=>return Res::Err(e)}}; acc=add(acc,v{d}); ",
                .{ i, i % 251, i },
            ));
        }
        try seq_ok.appendSlice(a, "use_((acc,v0,v99,b)); Res::Ok(())} ");
        const common = try mem.concat(a, u8, &.{ seq_ok.items, bs, tasks, kinds });
        try rows.append(
            a,
            .{ try mem.concat(a, u8, &.{ "fn f(xs:&'static [u8],x:&'static u8){send(big(xs,Bs(x)))} ", common }), 0 },
        );
        try rows.append(
            a,
            .{ try mem.concat(a, u8, &.{ "fn f(xs:&'static [u8]){let n=1u8; send(big(xs,Bs(&n)))} ", common }), 597 },
        );

        var seq_nonsend: ArrayList(u8) = .empty;
        try seq_nonsend.appendSlice(a, "fn f(n:N){send(async move{let mut acc=0u8; ");
        for (0..80) |i| {
            try seq_nonsend.appendSlice(
                a,
                try fmt.allocPrint(a, "tick().await; let l{d}=acc; acc=l{d}; ", .{ i, i }),
            );
        }
        try seq_nonsend.appendSlice(a, "use_((acc,n));})} " ++ tasks ++ kinds);
        try rows.append(a, .{ seq_nonsend.items, 277 });
    }

    // 2. Deep nested async fn chain (40 levels) with lifetime-dependent Send.
    {
        var chain: ArrayList(u8) = .empty;
        try chain.appendSlice(a, "async fn a0<T>(x:T)->T{tick().await; x} ");
        for (1..41) |i| {
            try chain.appendSlice(
                a,
                try fmt.allocPrint(a, "async fn a{d}<T>(x:T)->T{{a{d}(x).await}} ", .{ i, i - 1 }),
            );
        }
        const common = try mem.concat(a, u8, &.{ chain.items, bs, tasks, kinds });
        try rows.append(a, .{ try mem.concat(a, u8, &.{ "fn f(x:&'static u8){send(a40(Bs(x)))} ", common }), 0 });
        try rows.append(a, .{ try mem.concat(a, u8, &.{ "fn f(){let n=1u8; send(a40(Bs(&n)))} ", common }), 597 });
    }

    // 3. Deep nested combinator wrapper (60 levels) with lifetime-dependent Send.
    {
        var comb: ArrayList(u8) = .empty;
        for (0..60) |i| {
            if (i == 59) {
                try comb.appendSlice(a, "struct C59<T>(T); ");
            } else {
                try comb.appendSlice(a, try fmt.allocPrint(a, "struct C{d}<T>(C{d}<T>); ", .{ i, i + 1 }));
            }
        }
        try comb.appendSlice(a, "fn wrap<T>(_:T)->C0<T>{loop{}} ");
        const common = try mem.concat(a, u8, &.{ comb.items, bs, tasks, kinds });
        try rows.append(a, .{ try mem.concat(a, u8, &.{ "fn f(x:&'static u8){send(wrap(Bs(x)))} ", common }), 0 });
        try rows.append(a, .{ try mem.concat(a, u8, &.{ "fn f(){let n=1u8; send(wrap(Bs(&n)))} ", common }), 597 });
    }

    // 4. Recursive ADT with mixed caller and erased local lifetimes held across await, including replay across calls.
    {
        const common =
            "struct Rec<'b,T>(T,&'b u8,Ph<Rec<'b,T>>); async fn run<T>(x:T){let n=1u8; let r=Rec(x,&n,Ph); tick().await; use_(r)} " ++
            ph ++ bs ++ tasks ++ kinds;
        try rows.append(a, .{ "fn f(x:&'static u8){send(run(Bs(x)))} " ++ common, 0 });
        try rows.append(a, .{ "fn f(x:&'static u8){send(run(Bs(x))); send(run(Bs(x)))} " ++ common, 0 });
        try rows.append(a, .{ "fn f(){let m=1u8; send(run(Bs(&m)))} " ++ common, 597 });
        try rows.append(a, .{ "fn f(x:&'static u8){send(run(Bs(x))); let m=1u8; send(run(Bs(&m)))} " ++ common, 597 });
    }

    // 5. Mutually recursive coinductive cycle must not cache a dependent type as lifetime-independent when its root
    //    fails.
    {
        const order1 = "struct Ma<'a>(Ph<Mb<'a>>,Bs<'a>); struct Mb<'a>(Ph<Ma<'a>>,&'a u8); " ++
            ph ++ bs ++ tasks ++ kinds;
        const order2 = "struct Ma<'a>(Bs<'a>,Ph<Mb<'a>>); struct Mb<'a>(Ph<Ma<'a>>,&'a u8); " ++
            ph ++ bs ++ tasks ++ kinds;
        try rows.append(a, .{
            "fn f<'a>(x:&'a u8) where 'a:'static {send(Ma(Ph,Bs(x))); send(Mb(Ph,x));} " ++ order1,
            0,
        });
        try rows.append(
            a,
            .{
                "fn f<'a>(x:&'a u8) where 'a:'static {send(Ma(Ph,Bs(x))); let n=1u8; send(Mb(Ph,&n));} " ++ order1,
                597,
            },
        );
        try rows.append(
            a,
            .{
                "fn f<'a>(x:&'a u8) where 'a:'static {send(Ma(Bs(x),Ph)); let n=1u8; send(Mb(Ph,&n));} " ++ order2,
                597,
            },
        );
    }

    // 6. Branching projection chain inside an ADT field forces `Plain.visit` and stays linear via memoization.
    {
        var proj: ArrayList(u8) = .empty;
        try proj.appendSlice(
            a,
            "trait P{type O;} struct L0; impl P for L0{type O=u8;} struct Inner<'a,U>(&'a u8,U); struct Outer<'a,T:P>(Inner<'a,<T as P>::O>); ",
        );
        for (1..25) |i| {
            try proj.appendSlice(
                a,
                try fmt.allocPrint(a, "struct L{d}; impl P for L{d}{{type O=(<L{d} as P>::O,<L{d} as P>::O);}} ", .{
                    i, i, i - 1, i - 1,
                }),
            );
        }
        try proj.appendSlice(a, "fn mk<T>()->T{loop{}} ");
        const common = try mem.concat(a, u8, &.{ proj.items, tasks, kinds });
        try rows.append(
            a,
            .{ try mem.concat(a, u8, &.{ "fn f<'a>(x:&'a u8){send(mk::<Outer<'a,L24>>())} ", common }), 0 },
        );
    }

    // 7. Exact adjacent depth boundary around `ty.nesting_limit`: `limit - 2` wrappers pass/reject cleanly,
    //    while `limit - 1` wrappers with the exact same construction exhaust `max_depth` with `GapRegionDepth`.
    {
        const limit = ty.nesting_limit;
        const attr = try fmt.allocPrint(a, "#![recursion_limit=\"{d}\"] ", .{limit + 44});
        var accept_defs: ArrayList(u8) = .empty;
        for (0..limit - 2) |i| {
            if (i == limit - 3) {
                try accept_defs.appendSlice(a, try fmt.allocPrint(a, "struct D{d}<T>(T); ", .{limit - 3}));
            } else {
                try accept_defs.appendSlice(a, try fmt.allocPrint(a, "struct D{d}<T>(D{d}<T>); ", .{ i, i + 1 }));
            }
        }
        try accept_defs.appendSlice(a, "fn wrap<T>(_:T)->Ph<D0<T>>{Ph} ");
        const accept_common = try mem.concat(a, u8, &.{ accept_defs.items, ph, bs, tasks, kinds });
        try rows.append(
            a,
            .{ try mem.concat(a, u8, &.{ attr, "fn f(x:&'static u8){send(wrap(Bs(x)))} ", accept_common }), 0 },
        );
        try rows.append(
            a,
            .{ try mem.concat(a, u8, &.{ attr, "fn f(){let n=1u8; send(wrap(Bs(&n)))} ", accept_common }), 597 },
        );

        const markers = @import("../flow.zig").markers;
        var exceed_defs: ArrayList(u8) = .empty;
        try exceed_defs.appendSlice(a, attr);
        try exceed_defs.appendSlice(a, "fn f(x:&'static u8){send(wrap(Bs(x)))} fn wrap<T>(_:T)->Ph<E0<T>>{Ph} ");
        for (0..limit - 1) |i| {
            if (i == limit - 2) {
                try exceed_defs.appendSlice(a, try fmt.allocPrint(a, "struct E{d}<T>(T); ", .{limit - 2}));
            } else {
                try exceed_defs.appendSlice(a, try fmt.allocPrint(a, "struct E{d}<T>(E{d}<T>); ", .{ i, i + 1 }));
            }
        }
        try exceed_defs.appendSlice(a, ph ++ bs ++ tasks ++ kinds ++ markers);
        const exceeded = try @import("../flow.zig").single(a, exceed_defs.items);
        try testing.expectError(error.GapRegionDepth, exceeded.out);
    }

    try @import("../flow.zig").sources(false, rows.items);
}

const hrtb_items =
    \\ trait Source:Send+'static{type Item:Send+'static; fn next(&mut self)->impl Future<Output=Self::Item>+Send;}
    \\ struct Wrap<'a,L:Source>(&'a L::Item);
    \\ trait Maker<A>{type Out; type Fut:Future<Output=Self::Out>; fn call(&mut self,a:A)->Self::Fut;}
    \\ trait SendFut:Future+Send{}
    \\ struct Runner<L,M,S>{l:L,m:M,s:fn()->S}
    \\ fn spawn<F:Future+Send+'static>(_:F){}
    \\ fn mk<T>()->T{loop{}}
    \\ struct Pair<'a,'b>(N,fn(&'a u8)->&'a u8,fn(&'b u8)->&'b u8);
    \\ struct FnWrap<F:?S>(N,F); fn mk_fn<'r>(_:&'r u8)->FnWrap<for<'b> fn(&'r u8,&'b u8)>{loop{}}
    \\ struct Hold<M,A>(<M as Maker<A>>::Out) where M:Maker<A>;
    \\ trait Tag<'a>{} struct Gate<T>(*const T); unsafe impl<T> Send for Gate<T> where for<'a> T:Tag<'a>{}
    \\ trait Base<'a,'b>{} trait Sub<'a>:for<'b> Base<'a,'b>{}
    \\ struct Gate2<T>(*const T); unsafe impl<T> Send for Gate2<T> where for<'a,'b> T:Base<'a,'b>{}
    \\ struct Ck<X,Y>(X,Y); trait Sv{type V;} impl<X,T:'static> Sv for Ck<X,T>{type V=T;}
    \\ struct Hc<X:Sv>(X::V); struct Owned(Hc<Ck<u8,&'static u8>>);
    \\ async fn step<L:Source,M,S>(m:&mut M,io:L::Item)
    \\ where M:for<'a> Maker<Wrap<'a,L>,Out=S>+Send+'static,
    \\   for<'a> <M as Maker<Wrap<'a,L>>>::Fut:Send, S:Send+'static
    \\ { let _=m.call(Wrap(&io)).await; }
    \\ async fn run_one<L:Source,M,S>(mut r:Runner<L,M,S>)
    \\ where M:for<'a> Maker<Wrap<'a,L>,Out=S>+Send+'static,
    \\   for<'a> <M as Maker<Wrap<'a,L>>>::Fut:Send, S:Send+'static
    \\ { let io=r.l.next().await; step::<L,M,S>(&mut r.m,io).await; }
    \\ async fn run_stop<L:Source,M,S,F>(mut r:Runner<L,M,S>,sig:F)
    \\ where M:for<'a> Maker<Wrap<'a,L>,Out=S>+Send+'static,
    \\   for<'a> <M as Maker<Wrap<'a,L>>>::Fut:Send, S:Send+'static, F:Future<Output=()>+Send+'static
    \\ { spawn(async move{sig.await;}); let io=r.l.next().await; step::<L,M,S>(&mut r.m,io).await; }
;

test "rust.flow higher-ranked bounds in scope prove coroutine Send" {
    const base = tasks ++ kinds ++ hrtb_items;
    const h = "where M:for<'a> Maker<Wrap<'a,L>,Out=S>+Send+'static, for<'a> <M as Maker<Wrap<'a,L>>>::Fut:";
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<L:Source,M,S>(r:Runner<L,M,S>) " ++ h ++ "Send, S:Send+'static " ++
            "{spawn(async move{run_one(r).await})}" ++ base, 0 },
        .{ "fn f<L:Source,M,S,F>(r:Runner<L,M,S>,sig:F) " ++ h ++
            "Send, S:Send+'static, F:Future<Output=()>+Send+'static " ++
            "{spawn(async move{run_stop(r,sig).await;})}" ++ base, 0 },
        .{ "fn f<L:Source,M,S>(mut m:M,io:L::Item) " ++ h ++ "SendFut, S:Send+'static " ++
            "{spawn(async move{let _=m.call(Wrap(&io)).await;})}" ++ base, 0 },
        .{ "fn f<L:Source,M,S>(r:Runner<L,M,S>) " ++ h ++ "Send, S:Send+'static " ++
            "{spawn(async move{let o=mk::<Owned>(); run_one(r).await; use_(o)})}" ++ base, 0 },
        .{ "fn f() where for<'a,'b> Pair<'a,'b>:Send " ++
            "{send(async{let a=1u8; let b=2u8; let p:Pair<'_,'_>=mk(); tick().await; use_((p,&a,&b))})}" ++ base, 0 },
        .{ "fn f() where for<'a> FnWrap<for<'b> fn(&'a u8,&'b u8)>:Send " ++
            "{send(async{let n=1u8; let w=mk_fn(&n); tick().await; use_(w)})}" ++ base, 0 },
        .{ "fn f() where for<'a,'c,'d> FnWrap<&'d (dyn for<'b> Base<'a,'b>+'c)>:Send " ++
            "{send(async{let n=1u8; let w:FnWrap<&(dyn for<'b> Base<'_,'b>+'_)>=mk(); " ++
            "tick().await; use_((w,&n))})}" ++ base, 0 },
        .{ "fn f<T>() where for<'a> T:Tag<'a> {send(async{let g=mk::<Gate<T>>(); tick().await; use_(g)})}" ++
            base, 0 },
        .{ "fn f<T>() where for<'a> T:Sub<'a> {send(async{let g=mk::<Gate2<T>>(); tick().await; use_(g)})}" ++
            base, 0 },
        .{ "fn f<L:Source,M,S>(io:L::Item) where M:for<'a> Maker<Wrap<'a,L>,Out=S>+Send+'static, S:Send+'static " ++
            "{send(async move{let h:Hold<M,Wrap<'_,L>>=mk(); tick().await; use_((h,&io))})}" ++ base, 0 },
        .{ "fn f<L:Source,M,S>(mut m:M,io:L::Item) where M:for<'a> Maker<Wrap<'a,L>,Out=S>+Send+'static, " ++
            "S:Send+'static {spawn(async move{let _=m.call(Wrap(&io)).await;})}" ++ base, 277 },
        .{ "fn f<L:Source,M,S>(io:L::Item) where M:for<'a> Maker<Wrap<'a,L>,Out=S>+Send+'static, S:'static " ++
            "{send(async move{let h:Hold<M,Wrap<'_,L>>=mk(); tick().await; use_((h,&io))})}" ++ base, 277 },
        .{ "fn f<L:Source,M,S>(mut m:M,io:L::Item) where M:Maker<Wrap<'static,L>,Out=S>+Send+'static, " ++
            "<M as Maker<Wrap<'static,L>>>::Fut:Send, S:Send+'static " ++
            "{spawn(async move{let _=m.call(Wrap(&io)).await;})}" ++ base, 597 },
    });
}

test "rust.flow higher-ranked bounds reject lifetime-specific and shadowed cases" {
    const extra =
        \\ trait Has{type A;} struct PairT<'a,'b,T>(N,fn(&'a u8)->&'a u8,fn(&'b u8)->&'b u8,T);
        \\ struct Bs<'a>(&'a u8); unsafe impl<'a> Send for Bs<'a> where 'a:'static{}
        \\ async fn run_mix<T>(a:T) { let n=1u8; let t=(a,N(1),&n); tick().await; use_(t) }
        \\ async fn hold_op<'b,L:Source,M,S>(io:L::Item) where M:for<'a> Maker<Wrap<'a,L>>, M:Maker<Wrap<'b,L>,Out=S>
        \\ { let h:Hold<M,Wrap<'_,L>>=mk(); tick().await; use_((h,&io)) }
    ;
    const base = tasks ++ kinds ++ hrtb_items ++ extra;
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'r>(x:Pair<'r,'r>) where for<'a> Pair<'a,'a>:Send {send(async move{tick().await; use_(x)})}" ++
            base, 0 },
        .{ "fn f(x:Pair<'static,'static>) where for<'a> Pair<'a,'a>:Send {send(async move{tick().await; use_(x)})}" ++
            base, 0 },
        .{ "fn f<'r1,'r2>(x:Pair<'r1,'r2>) where for<'a> Pair<'a,'a>:Send {send(async move{tick().await; use_(x)})}" ++
            base, 1 },
        .{ "fn f<'r>(x:Pair<'static,'r>) where for<'a> Pair<'a,'a>:Send {send(async move{tick().await; use_(x)})}" ++
            base, 1 },
        .{ "fn f<'r>(x:Pair<'r,'static>) where for<'a> Pair<'a,'a>:Send {send(async move{tick().await; use_(x)})}" ++
            base, 1 },
        .{ "fn f<'b,'r1,'r2>(x:Pair<'r1,'r2>) where for<'a> Pair<'a,'b>:Send " ++
            "{send(async move{tick().await; use_(x)})}" ++ base, 1 },
        .{ "fn f<'b,'c,L:Source,M,S>(x:<M as Maker<Wrap<'c,L>>>::Fut) " ++
            "where M:for<'a> Maker<Wrap<'a,L>,Out=S>, <M as Maker<Wrap<'b,L>>>::Fut:Send " ++
            "{send(async move{tick().await; use_(x)})}" ++ base, 1 },
        .{ "fn f<'r>(b:Bs<'r>) {send(async move{run_mix(b).await})}" ++ base, 1 },
        .{ "fn f(b:Bs<'static>) {send(async move{run_mix(b).await})}" ++ base, 277 },
        .{ "fn f(d:V) {let _=async move{let n=1u8; let r:&'static u8=&n; tick().await; use_(r)}; " ++
            "use_(d); use_(d)}" ++ base, 382 },
    });
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const markers = @import("../flow.zig").markers;
    const reject_cases = .{
        "fn f<'b,L:Source,M,S>(mut m:M,io:L::Item) where M:for<'a> Maker<Wrap<'a,L>,Out=S>+Send+'static, " ++
            "<M as Maker<Wrap<'b,L>>>::Fut:Send, S:Send+'static " ++
            "{send(async move{let _=m.call(Wrap(&io)).await;})}" ++ base ++ markers,
        "fn f() where for<'a> Pair<'a,'a>:Send " ++
            "{send(async{let a=1u8; let b=2u8; let p:Pair<'_,'_>=mk(); tick().await; use_((p,&a,&b))})}" ++
            base ++ markers,
        "fn f<'b>() where for<'a> Pair<'a,'b>:Send " ++
            "{send(async{let a=1u8; let b=2u8; let p:Pair<'_,'_>=mk(); tick().await; use_((p,&a,&b))})}" ++
            base ++ markers,
        "fn f<'b,T:Has<A=u8>>() where PairT<'b,'b,T::A>:Send " ++
            "{send(async{let a=1u8; let b=2u8; let p:PairT<'_,'_,u8>=mk(); tick().await; use_((p,&a,&b))})}" ++
            base ++ markers,
        "fn f<'b,T:Has<A=u8>>() where PairT<'b,'b,u8>:Send " ++
            "{send(async{let a=1u8; let b=2u8; let p:PairT<'_,'_,T::A>=mk(); tick().await; use_((p,&a,&b))})}" ++
            base ++ markers,
        "fn f<'b,L:Source,M,S>(io:L::Item) where M:for<'a> Maker<Wrap<'a,L>>, M:Maker<Wrap<'b,L>,Out=S>, S:Send " ++
            "{send(hold_op::<'b,L,M,S>(io))}" ++ base ++ markers,
    };
    inline for (reject_cases) |src| {
        const res = try @import("../flow.zig").single(a, src);
        try testing.expectError(error.GapOutlives, res.out);
    }
    var multi_src: ArrayList(u8) = .empty;
    const limit = ty.nesting_limit;
    try multi_src.appendSlice(a, try fmt.allocPrint(a, "#![recursion_limit=\"{d}\"] ", .{limit + 44}));
    try multi_src.appendSlice(
        a,
        "fn f<'b>() where for<'a> Pair<'a,'b>:Send {" ++
            "let _=async{let n=1u8; let r:&'static u8=&n; tick().await; use_(r)}; " ++
            "let _=async{send(wrap_bs(hold_bs()))}; " ++
            "send(async{let a=1u8; let b=2u8; let p:Pair<'_,'_>=mk(); tick().await; use_((p,&a,&b))})" ++
            "} async fn hold_bs(){let n=1u8; let b=Bs(&n); tick().await; use_(b)} " ++
            "fn wrap_bs<T>(_:T)->W0<T>{loop{}} ",
    );
    for (0..limit + 1) |i| {
        if (i == limit) {
            try multi_src.appendSlice(a, try fmt.allocPrint(a, "struct W{d}<T>(T); ", .{limit}));
        } else {
            try multi_src.appendSlice(a, try fmt.allocPrint(a, "struct W{d}<T>(W{d}<T>); ", .{ i, i + 1 }));
        }
    }
    try multi_src.appendSlice(a, base ++ markers);
    const multi_child = try @import("../flow.zig").single(a, multi_src.items);
    try testing.expectError(error.GapRegionDepth, multi_child.out);
}

const calls =
    \\ #[lang="async_fn_once"] #[rustc_paren_sugar] trait AsyncFnOnce<A>{#[lang="call_once_future"] type CallOnceFuture:Future<Output=Self::Output>; #[lang="async_fn_once_output"] type Output; fn async_call_once(self,a:A)->Self::CallOnceFuture;}
    \\ #[lang="async_fn_mut"] #[rustc_paren_sugar] trait AsyncFnMut<A>:AsyncFnOnce<A>{#[lang="call_ref_future"] type CallRefFuture<'a>:Future<Output=Self::Output> where Self:'a; fn async_call_mut(&mut self,a:A)->Self::CallRefFuture<'_>;}
    \\ #[lang="async_fn"] #[rustc_paren_sugar] trait AsyncFn<A>:AsyncFnMut<A>{fn async_call(&self,a:A)->Self::CallRefFuture<'_>;}
    \\ struct W(i32); fn fixed(_:&'static i32){} fn calls<F:Fn()->R,R:Future>(_:F){} fn calls_mut<F:FnMut()->R,R:Future>(_:F){} fn calls_once<F:FnOnce()->R,R:Future>(_:F){}
    \\ fn gets<F:FnOnce()->R,R:Future>(f:F)->R{f()} fn tasks(_:impl AsyncFn()){} fn gives(_:impl AsyncFn()->&'static i32){} fn reads(_:impl AsyncFn(&V)){}
;

test "rust.flow coroutine of an async closure borrows from it what the closure owns" {
    // What rustc 1.102 says of each, in edition 2024. 1: a lifetime is too short.
    const rows = .{
        .{ "fn f<'a>(r:&'a i32)->impl Future<Output=i32> {let c=async move||*r; c()}", 0 },
        .{ "fn f<'a>(r:&'a W)->impl Future<Output=()> {let c=async move||{look(&r.0);}; c()}", 0 },
        .{ "async fn f(x:V) {let c=async||{look(&x);}; let g=c(); use_(c); g.await}", 0 },
        .{ "async fn f() {let mut n=0; let mut c=async||{n=1;}; let g=c(); use_(c); g.await}", 505 },
        .{ "async fn f() {let mut n=0; let mut c=async||{n=1;}; let g=c(); let h=c(); g.await; h.await}", 499 },
        .{ "async fn f() {let mut n=0; let mut c=async||{n=1;}; c().await; c().await}", 0 },
        .{ "async fn f(x:V) {let c=async move||{look(&x);}; let g=c(); use_(c); g.await}", 505 },
        .{ "async fn f(x:V) {let c=async move||{use_(x);}; let g=c(); g.await}", 0 },
        .{ "async fn f(x:V) {let c=async move||{use_(x);}; c().await; c().await}", 382 },
        .{ "async fn f(x:V) {let c=async||{use_(x);}; let g=c(); g.await}", 0 },
        .{ "async fn f(x:V) {let c=async|y:V|{look(&x); tick().await; use_(y);}; c(V).await; c(V).await}", 0 },
        .{ "async fn f(x:V) {let c=async|y:V|{use_(y); use_(y);}; c(V).await}", 382 },
        .{ "async fn f() {let c=async|(_a,b):(V,V)|{use_(b);}; c((V,V)).await}", 0 },
        .{ "fn f() {let _c=async|x:&i32|fixed(x);}", 1 },
        .{ "fn f<'a>(r:&'a i32) {let _c=async||fixed(r);}", 1 },
        .{ "fn f(i:i32) {let _c=async move||fixed(&i);}", 1 },
        .{ "fn f() {let _c=async|x:&i32|->&i32 {x};}", 1 },
        .{ "async fn f() {let c=async|x:&i32|{look(x);}; let g={let i=1; c(&i)}; g.await}", 597 },
        .{ "fn f(i:V) {calls(async||{look(&i);})}", 0 },
        .{ "fn f(i:V) {calls_once(async move||{look(&i);})}", 0 },
        .{ "fn f(i:V) {tasks(async move||{look(&i);})}", 0 },
        .{ "fn f(i:i32) {gives(async move||&i)}", 1 },
        .{ "fn f(i:&'static i32) {gives(async move||i)}", 0 },
        .{ "fn f<'a>(i:&'a i32) {gives(async move||i)}", 1 },
        .{ "fn f(i:i32) {let _c=async move||&i;}", 1 },
        .{ "fn f(v:V) {reads(async|x:&V|{look(x); look(&v);})}", 0 },
        .{ "fn f<'a>(v:&'a V) {reads(async|x:&'a V|{look(x);})}", 1 },
        .{ "fn f(v:V) {let c=async||{let k=||look(&v); tick().await; k()}; tasks(c)}", 0 },
        .{ "fn f(v:V) {let c=||async||{look(&v);}; use_(c())}", 0 },
        .{ "fn f(v:V)->impl AsyncFn() {async move||{look(&v);}}", 0 },
        .{ "fn f<'a>(v:&'a V)->impl AsyncFn()->&'a V {async move||v}", 0 },
        .{ "async fn f(v:V) {let c=async||{look(&v);}; let d=c; c().await; d().await}", 0 },
        .{ "async fn f(v:V) {let c=async move||{look(&v);}; let d=c; c().await; d().await}", 382 },
        // `call_once`: the future holds what the closure held.
        .{ "fn f(v:V)->impl Future<Output=()> {let c=async move||{look(&v);}; gets(c)}", 0 },
        .{ "fn f(mut n:i32)->impl Future<Output=()> {let c=async move||{n=1;}; gets(c)}", 0 },
        .{ "async fn f() {let g={let mut n=0; let c=async||{n=1;}; gets(c)}; g.await}", 597 },
        .{ "async fn f(v:V) {let c=async move||{look(&v);}; let g=gets(c); use_(c); g.await}", 382 },
        .{ "async fn f(mut n:i32) {let c=async||{n=1; tick().await;}; let g=gets(c); g.await; look(&n);}", 0 },
        .{ "async fn f(mut n:i32) {let c=async||{n=1; tick().await;}; let g=gets(c); look(&n); g.await}", 502 },
        .{ "fn f<'a>(r:&'a mut i32)->impl Future<Output=()> {let c=async move||{*r=1; tick().await;}; gets(c)}", 0 },
        .{
            "fn f<'a>(r:&'a mut i32)->impl Future<Output=()>+'static {let c=async move||{*r=1; tick().await;}; gets(c)}",
            1,
        },
    };
    var cases: [rows.len]struct { []const u8, u16 } = undefined;
    inline for (rows, &cases) |row, *case| case.* = .{ row[0] ++ tasks ++ calls, row[1] };
    try @import("../flow.zig").sources(false, cases);
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(v:V) {let c=async move||{look(&v); tick().await;}; send(gets(c))}" ++ tasks ++ kinds ++ calls, 0 },
        .{ "fn f(v:N) {let c=async move||{look(&v); tick().await;}; send(gets(c))}" ++ tasks ++ kinds ++ calls, 277 },
    });
    // A closure that lends to its future is no `Fn` or `FnMut`. rustc says E0597, E0594 and E0507 of the others.
    try @import("../flow.zig").sources(false, [_]struct { void, []const u8, u16 }{
        .{ {}, "fn f()->impl Future<Output=i32> {let i=1; let c=async move||i; c()}" ++ tasks ++ calls, 0 },
        .{ {}, "fn f<'a>(r:&'a i32)->impl Future<Output=&'a i32> {let c=async move||r; c()}" ++ tasks ++ calls, 0 },
        .{ {}, "fn f<'a>(r:&'a W)->impl Future<Output=()> {let c=async move||{look(&r);}; c()}" ++ tasks ++ calls, 0 },
        .{ {}, "async fn f() {let n=0; let mut c=async move||{n=1;}; c().await}" ++ tasks ++ calls, 0 },
        .{ {}, "fn f(i:V) {tasks(async move||{use_(i);})}" ++ tasks ++ calls, 0 },
        .{ {}, "fn f(v:V)->impl AsyncFn() {async||{look(&v);}}" ++ tasks ++ calls, 0 },
        .{ {}, "fn f(i:V) {calls(async move||{look(&i);})}" ++ tasks ++ calls, 0 },
        .{ {}, "fn f(mut i:i32) {calls_mut(async||{i=1;})}" ++ tasks ++ calls, 0 },
    });
}

test "rust.flow a closure inside an async closure borrows what has a lifetime" {
    // What rustc 1.100 says of each, in edition 2024. 1: a lifetime is too short.
    const rows = .{
        .{ "fn f(b:H<'static>) {let _c=async move||{let _k=||{let _:&H<'static>=&b;};};}", 0 },
        .{ "fn f<'a>(b:H<'a>) {let _c=async move||{let _k=||{let _:&H<'a>=&b;};};}", 0 },
        .{ "fn f<'a>(b:H<'a>) {let _c=async move||{let _k=||{let _:&H<'static>=&b;};};}", 1 },
        .{ "fn f<'a:'b,'b>(b:H<'a>,_:&'b i32) {let _c=async move||{let _k=||{let _:&H<'b>=&b;};};}", 0 },
        .{ "fn f<'a,'b>(b:H<'a>,_:&'b i32) {let _c=async move||{let _k=||{let _:&H<'b>=&b;};};}", 1 },
        .{ "fn f(b:H<'static>) {let _c=async move||{let _g=async {let _:&H<'static>=&b;};};}", 0 },
        .{ "fn f<'a>(b:H<'a>) {let _c=async move||{let _g=async {let _:&H<'static>=&b;};};}", 1 },
        .{ "fn f<'a>(b:H<'a>) {let _c=async move||{let _d=async move||{let _k=||{let _:&H<'a>=&b;};};};}", 0 },
        .{ "fn f<'a>(b:H<'a>) {let _c=async move||{let _d=async move||{let _k=||{let _:&H<'static>=&b;};};};}", 1 },
        .{ "fn f() {let _c=async|b:&'static i32|{let _k=||{let _:&&'static i32=&b;};};}", 0 },
        .{ "fn f() {let _c=async|b:&i32|{let _k=||{let _:&&'static i32=&b;};};}", 1 },
        .{ "fn f(b:H<'static>) {let _k=||{let _:&H<'static>=&b;}; let _c=async||{look(&b.1);};}", 0 },
        // Called.
        .{
            "async fn f(b:H<'static>) {let c=async move||{let k=||{let _:&H<'static>=&b;}; k()}; c().await; c().await}",
            0,
        },
        .{ "async fn f<'a>(b:H<'a>) {let c=async move||{let k=||{let _:&H<'static>=&b;}; k()}; c().await}", 1 },
        .{
            "fn f<'a>(b:H<'a>)->impl Future<Output=()> {let c=async move||{let k=||{let _:&H<'a>=&b;}; k()}; gets(c)}",
            0,
        },
        .{
            "fn f<'a>(b:H<'a>)->impl Future<Output=()> {let c=async move||{let k=||{let _:&H<'static>=&b;}; k()}; gets(c)}",
            1,
        },
    };
    var cases: [rows.len]struct { []const u8, u16 } = undefined;
    inline for (rows, &cases) |row, *case| {
        case.* = .{ row[0] ++ " struct H<'a>(&'a i32,V);" ++ tasks ++ calls, row[1] };
    }
    try @import("../flow.zig").sources(false, cases);
}

test "rust.flow a coroutine that holds itself has no size" {
    const more =
        \\ struct Bx<T:?S>(*const T); impl<T:Future+?S> Future for Bx<T>{type Output=T::Output; fn poll(s:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<T::Output>{loop{}}}
        \\ struct Hold<F>(F); impl<F:Future> Future for Hold<F>{type Output=F::Output; fn poll(s:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<F::Output>{loop{}}}
        \\ async fn other(){f().await} async fn leaf(){tick().await}
        \\ trait Fst{type Two:Snd; async fn first(self)->Self::Two;} trait Snd{async fn second(self);} struct Aa; struct Bb;
        \\ impl Fst for Aa{type Two=Aa; async fn first(self)->Aa{Aa}} impl<C:Fst> Snd for C{async fn second(self){self.first().await.second().await;}}
        \\ impl Fst for Bb{type Two=u8; async fn first(self)->u8{1}} impl Snd for u8{async fn second(self){tick().await}}
        \\ trait Walk{async fn walk(&self);} impl Walk for u8{async fn walk(&self){tick().await}} impl<T:Walk> Walk for (T,){async fn walk(&self){self.0.walk().await}}
    ;
    // What rustc 1.102 says of each, in edition 2024.
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{ "async fn f(){f().await}" ++ tasks ++ more, 733 },
        .{ "async fn f(){other().await}" ++ tasks ++ more, 733 },
        .{ "async fn f(){Hold(f()).await}" ++ tasks ++ more, 733 },
        .{ "async fn f(){let x=(f(),1u8); tick().await; use_(x)}" ++ tasks ++ more, 733 },
        .{ "fn f()->impl Future<Output=()> {async {f().await}}" ++ tasks ++ more, 733 },
        .{ "async fn f(){let g=async {f().await}; g.await}" ++ tasks ++ more, 733 },
        .{ "fn f(){let x=async {Aa.first().await.second().await;}; use_(x)}" ++ tasks ++ more, 733 },
        .{ "fn f(){let x=async {Bb.first().await.second().await;}; use_(x)}" ++ tasks ++ more, 0 },
        .{ "async fn f(){((1u8,),).walk().await}" ++ tasks ++ more, 0 },
        .{ "async fn f(){Bx(&f() as *const _).await}" ++ tasks ++ more, 733 },
        .{ "async fn f(){let x=b(f()); x.await} fn b<T>(x:T)->Bx<T>{loop{}}" ++ tasks ++ more, 0 },
        .{ "async fn f(){use_(f()); leaf().await}" ++ tasks ++ more, 0 },
        .{ "async fn f(){leaf().await; leaf().await}" ++ tasks ++ more, 0 },
    });
}

test "rust.flow a coroutine that holds itself through another crate's has no size" {
    const dep =
        \\ #[lang="sized"] pub trait S{} #[lang="copy"] pub trait C{} impl<T:?S> C for &T{} #[lang="drop"] pub trait D{fn release(&mut self);}
        \\ #[lang="drop_glue"] fn glue<T:?S>(x:&mut T){} #[lang="unpin"] pub auto trait Un{} #[lang="freeze"] pub auto trait Fr{}
        \\ pub enum May<T>{#[lang="Some"] Some(T),#[lang="None"] None}
        \\ #[lang="pin"] pub struct Pin<P>(P); #[lang="Context"] pub struct Cx<'a>(&'a u8); pub enum Poll<T>{#[lang="Ready"] Ready(T),#[lang="Pending"] Pending}
        \\ #[lang="future_trait"] pub trait Future{#[lang="future_output"] type Output; #[lang="poll"] fn poll(s:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<Self::Output>;}
        \\ pub trait Into{type Output; type IntoFuture:Future<Output=Self::Output>; #[lang="into_future"] fn into_future(self)->Self::IntoFuture;}
        \\ impl<F:Future> Into for F{type Output=F::Output; type IntoFuture=F; fn into_future(self)->F{self}}
        \\ pub async fn tick(){} pub trait Step{async fn step(self);} pub async fn run<T:Step>(x:T){tick().await; x.step().await}
    ;
    const accepts = @import("../solve.zig").acceptsFrom;
    const step = "async fn f(){run(A).await} use dep::*; struct A; impl Step for A{async fn step(self){";
    try testing.expect(!try accepts(dep, step ++ "run(A).await}}"));
    try testing.expect(try accepts(dep, step ++ "tick().await}}"));
    // One opaque type in a bound of another, whose value is in the parameters of who asks.
    const nested = dep ++
        " pub trait It{type Item;} pub struct Ref<'a,A,B>(pub &'a A,pub B); pub struct Own<B>(B); impl<B> It for Own<B>{type Item=B;}" ++
        " pub trait Ad{fn ad(self)->impl Future<Output=impl It<Item=u8>>;} impl<'a,A,B:It<Item=u8>> Ad for Ref<'a,A,B>{fn ad(self)->impl Future<Output=impl It<Item=u8>>{async move{tick().await; self.1}}}" ++
        " pub async fn all<X:Ad>(x:X){let _y=x.ad().await; tick().await;}";
    const outer =
        "async fn f<P,Q,R:It<Item=u8>>(q:Q,r:R){all(Ref(&q,r)).await; run(A).await} use dep::*; struct A; impl Step for A{async fn step(self){";
    try testing.expect(!try accepts(nested, outer ++ "run(A).await}}"));
    try testing.expect(try accepts(nested, outer ++ "tick().await}}"));
}
