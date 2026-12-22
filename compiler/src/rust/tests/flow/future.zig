const std = @import("std");
const flow = @import("../../flow/mod.zig");
const g = @import("../../flow/graph.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;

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
            \\enum Step { #[lang="Ready"] Done(bool), #[lang="Pending"] Wait }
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
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Fixture.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    // The states that each machine can be entered in.
    const Row = struct { []const u8, []const usize };
    var seen: usize = 0;
    for ([_]Row{ .{ "waits", &.{4} }, .{ "immediate", &.{3} }, .{ "holds", &.{4} }, .{ "blocks", &.{ 5, 3, 3, 3 } } }) |row| {
        for (names.children(names.table.root)) |owner| {
            if (!std.mem.eql(u8, symbols.get(q.name(owner)), row[0])) continue;
            seen += 1;
            errdefer std.debug.print("{s}\n", .{row[0]});
            const h = try rust.body.lower(a, &names, owner, symbols);
            const t = try rust.body.check(a, ts, &q, &h, .rust2024);
            const sig = ts.items(ts.get((try q.signature(owner)).sig).sig.tys);
            for ([_]flow.Part{ .whole, .proof }) |part| {
                var children: std.ArrayList(g.Body) = .empty;
                var cache: flow.Cache = .{};
                const parent = try flow.family(a, ts, &q, &cache, &h, &t, sig[sig.len - 1].term(), .rust2024, true, &children, part);
                try std.testing.expect(parent == .body);
                try std.testing.expectEqual(sig.len - 1, parent.body.args);
                if (part == .proof) continue;
                try std.testing.expectEqual(2 * row[1].len, children.items.len);
                for (children.items, 0..) |child, i| {
                    try flow.validate(&child);
                    try std.testing.expectEqual(2 - i % 2, child.args);
                    try std.testing.expectEqual(row[1][i / 2], child.blocks[0].terminator.switch_int.targets.len);
                }
            }
        }
    }
    try std.testing.expectEqual(4, seen);
}

test "rust.flow coroutine bodies obey the borrow checker across suspensions" {
    const tasks =
        \\ #[lang="pin"] struct Pin<P>(P); #[lang="Context"] struct Cx<'a>(&'a u8); enum Poll<T>{#[lang="Ready"] Ready(T),#[lang="Pending"] Pending}
        \\ #[lang="future_trait"] trait Future{#[lang="future_output"] type Output; #[lang="poll"] fn poll(s:Pin<&mut Self>,c:&mut Cx<'_>)->Poll<Self::Output>;}
        \\ trait Into{type Output; type IntoFuture:Future<Output=Self::Output>; #[lang="into_future"] fn into_future(self)->Self::IntoFuture;}
        \\ impl<F:Future> Into for F{type Output=F::Output; type IntoFuture=F; fn into_future(self)->F{self}}
        \\ #[lang="iterator"] trait Iterator{type Item;} #[lang="drop_glue"] fn glue<T:?S>(x:&mut T){}
        \\ struct V; impl D for V{fn release(&mut self){}} async fn tick(){} fn use_<T>(x:T){} fn look<T>(x:&T){}
    ;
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
