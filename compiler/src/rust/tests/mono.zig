const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;

const work = @import("../../fast/work_pool.zig");

const mono = @import("../mono/mod.zig");

const Product = mono.Product;

const single = @import("../compile.zig").single;

const fixture_source = mono.fixture;

const bounds_fixture = mono.bounds_fixture;

const virtual_fixture = mono.virtual_fixture;

const foreign_fixture = mono.foreign_fixture;

const start_fixture = mono.start_fixture;

const reduced = mono.reduced;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

test "rust.mono only statics evaluated for each other count against their limit" {
    const header = reduced[0..mem.find(u8, reduced, "pub const fn identity").?];
    const Case = struct {
        /// Of functions, each of which calls the next. The last one reads the first static.
        calls: u32,
        /// Of statics and constants in turn, each of which has the value of the next.
        values: u32,
        wrong: ?anyerror = null,
    };
    const limit = @import("../nesting.zig").limit / 8;
    for ([_]Case{
        .{ .calls = 2 * limit, .values = 1 },
        .{ .calls = 1, .values = limit },
        .{ .calls = 2 * limit, .values = limit },
        .{ .calls = 1, .values = limit + 1, .wrong = error.ConstantDepth },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        var source: std.Io.Writer.Allocating = .init(arena.allocator());
        const w = &source.writer;
        try w.print("{s}\n#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{{f0()}}\n", .{header});
        for (0..case.calls) |i| try w.print("fn f{d}()->i32{{f{d}()}}\n", .{ i, i + 1 });
        try w.print("fn f{d}()->i32{{V0}}\n", .{case.calls});
        for (0..case.values) |i| {
            try w.print("{s} V{d}:i32=", .{ if (i % 2 == 0) "static" else "const", i });
            if (i + 1 == case.values) try w.writeAll("7;\n") else try w.print("V{d};\n", .{i + 1});
        }
        var out: Product = .{};
        errdefer debug.print("{any}: {?s}\n", .{ case, out.said.fault });
        const made = single(arena.allocator(), source.written(), null, &out);
        if (case.wrong) |wrong| try testing.expectError(wrong, made) else try made;
    }
}

test "rust.mono reachable function items share dense ids and ignore dead bodies" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var out: Product = .{};
    errdefer debug.print("fault {?s}\n", .{out.said.fault});
    try single(arena.allocator(), fixture_source ++ "\nfn dead() -> i32 { false }", null, &out);
    try testing.expectEqual(2, out.module.functions.items.len);
    try testing.expectEqual(2, out.chain);
    out = .{};
    if (@import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64) {
        try single(arena.allocator(), bounds_fixture, null, &out);
        // The foreign function is called by its symbol and has no instance.
        try testing.expectEqual(1, out.module.extern_syms.items.len);
        try testing.expectEqual(4, out.module.functions.items.len);
        out = .{};
        try single(arena.allocator(), foreign_fixture, null, &out);
        try testing.expectEqual(1, out.module.extern_syms.items.len);
        out = .{};
    }
    try single(arena.allocator(), mono.mutable_fixture, null, &out);
    // The initial value is data, so nothing runs before `main`.
    try testing.expectEqual(0, out.entry);
    try testing.expectEqual(
        37,
        mem.readInt(i32, out.module.globals.items[out.module.globals.items.len - 4 ..][0..4], .little),
    );
    out = .{};
    try single(arena.allocator(), mono.closure_fixture, null, &out);
    try testing.expectEqual(2, out.module.functions.items.len);
    out = .{};
    try single(arena.allocator(), virtual_fixture, null, &out);
    try testing.expectEqual(1, out.module.vtable_entries.items.len);
    const offset = out.module.vtable_entries.items[0].rodata_offset;
    // The constant 3, then the table on eight bytes: size, alignment, its one method.
    try testing.expectEqual(20, offset);
    try testing.expectEqual(8, out.module.rodata_alignment);
    try testing.expectEqual(3, mem.readInt(u32, out.module.rodata.items[0..4], .little));
    try testing.expect(out.module.vtable_entries.items[0].callee < out.module.functions.items.len);
    // `main`, `through` and `call`; then `get`, and the function that asks the table for it.
    try testing.expectEqual(3, out.chain);
    try testing.expectEqual(5, out.module.functions.items.len);
    out = .{};
    try single(arena.allocator(), start_fixture, null, &out);
    try testing.expectEqual(2, out.entry);
    out = .{};
    try single(arena.allocator(), mono.iterator_fixture, null, &out);
    try testing.expectEqual(3, out.module.functions.items.len);
    out = .{};
    try single(arena.allocator(), reduced, null, &out);
    try testing.expectEqual(2, out.module.functions.items.len);
}

test "rust.mono recursion, repeated demands, scalar data and named failures" {
    const t = testing;
    const prefix = fixture_source[0..comptime mem.indexOf(u8, fixture_source, "fn leaf").?];
    const entry = fixture_source[comptime mem.indexOf(u8, fixture_source, "#[unsafe").?..];
    const cases = [_]struct { S, usize }{
        .{ "fn leaf()->i32 { leaf() }", 2 },
        .{ "fn leaf()->i32 { let f=|| 37; f() }", 3 },
        .{ "fn leaf()->i32 { let x=37; let f=move || x; f() }", 3 },
        .{ "fn leaf()->i32 { let x=37; let f=|| x; f() }", 3 },
        .{ "fn leaf()->i32 { let x=34; let y=3; let f=move || x+y; f() }", 3 },
        .{ "fn leaf()->i32 { let x=34; let y=3; let f=|| x+y; f() }", 3 },
        .{
            "#[lang=\"drop\"] trait D{} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} #[lang=\"copy\"] trait C{} struct Own(i32); fn take(x:Own)->Own { let f=move || x; f() } fn leaf()->i32 { take(Own(37)).0 }",
            4,
        },
        .{ "fn f()->i32{37} fn leaf()->i32 { let p:fn()->i32=f; p() }", 3 },
        .{
            "trait Get { fn get(&self)->i32; } impl Get for i32 { fn get(&self)->i32{37} } fn leaf()->i32{ 3i32.get() }",
            3,
        },
        .{
            "#[lang=\"unsize\"] trait Widen<T:PointeeSized>:PointeeSized{} trait Get { fn get(&self)->i32; } impl Get for i32 { fn get(&self)->i32{37} } fn call(x:&dyn Get)->i32{x.get()} fn leaf()->i32{let n=3i32; call(&n)}",
            4,
        },
        .{ "fn other()->i32{3} fn leaf()->i32{ if true {other()} else {other()} }", 3 },
        .{ "const N:usize=3; #[unsafe(no_mangle)] fn take(x:[u8;N])->i32{7} fn leaf()->i32{1}", 3 },
        .{ "const fn value()->i32{21} const fn nested()->i32{value()} const K:i32=nested(); fn leaf()->i32{ K }", 2 },
        .{ "fn length(_: &str)->i32{37} fn leaf()->i32{length(\"a\\nb\")}", 3 },
        .{
            "mod local { #[unsafe(no_mangle)] pub extern \"C\" fn handle(x:i32)->i32{x} } unsafe extern \"C\" { #[link_name=\"handle\"] fn request(x:i32)->i32; } fn leaf()->i32 { unsafe { request(37) } }",
            3,
        },
        .{
            "mod local { #[unsafe(no_mangle)] pub extern \"C\" fn handle(x:i32)->i32{x} } unsafe extern \"C\" { fn handle(x:i32)->i32; } fn leaf()->i32 { let f = handle as unsafe extern \"C\" fn(i32)->i32; unsafe { f(37) } }",
            3,
        },
        .{
            "mod local { #[unsafe(no_mangle)] #[unsafe(export_name=\"handle\")] pub extern \"C\" fn other(x:i32)->i32{x} } unsafe extern \"C\" { #[link_name=\"handle\"] fn request(x:i32)->i32; } fn leaf()->i32 { unsafe { request(37) } }",
            3,
        },
        .{
            "mod provider { #[rustc_std_internal_symbol] pub unsafe fn work(x:i32)->i32{x} } unsafe extern \"Rust\" { #[rustc_std_internal_symbol] fn work(x:i32)->i32; } fn leaf()->i32 { unsafe { work(37) } }",
            3,
        },
        .{
            "#[lang=\"drop\"] trait D{} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} #[lang=\"copy\"] trait C{} struct One(i32); mod provider { #[rustc_std_internal_symbol] pub unsafe extern \"C\" fn __rdl_work(x:i32)->i32{x} } unsafe extern \"Rust\" { #[rustc_std_internal_symbol] fn __rust_work(x:One)->i32; } fn leaf()->i32 { unsafe { __rust_work(One(37)) } }",
            4,
        },
        .{
            "mod provider { #[panic_handler] fn stop(x:i32)->i32{x} } unsafe extern \"Rust\" { #[lang=\"panic_impl\"] fn hook(x:i32)->i32; } fn leaf()->i32 { unsafe { hook(37) } }",
            3,
        },
        .{ "#[rustc_intrinsic] fn rotate_left<T>(x:T,n:u32)->T; fn leaf()->i32{rotate_left(1u128,3u32) as i32}", 2 },
        .{ "const K:i32=42; fn leaf()->i32{ K }", 2 },
        .{ "static N:i32=9; fn leaf()->i32{ N }", 2 },
        .{
            "trait Get { const N:i32; } impl Get for i32 { const N:i32=37; } fn take(x:i32)->i32{x} fn pass<T:Get>()->i32{take(const{T::N})} fn leaf()->i32{pass::<i32>()}",
            4,
        },
    };
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    for (cases) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{};
        errdefer debug.print("case {s} fault {?s}\n", .{ case[0], out.said.fault });
        try single(a, try mem.concat(a, u8, &.{ prefix, case[0], entry }), lease.pool, &out);
        try t.expectEqual(case[1], out.module.functions.items.len);
    }
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var out: Product = .{};
    try t.expectError(
        error.BodyFault,
        single(
            arena.allocator(),
            try mem.concat(
                arena.allocator(),
                u8,
                &.{ prefix, "#[thread_local] static T:i32=9; static N:i32=T; fn leaf()->i32{ N }", entry },
            ),
            null,
            &out,
        ),
    );
    try t.expectEqualStrings("thread_local_in_constant", out.said.fault.?);
    out = .{};
    try t.expectError(error.GapStartRuntime, single(arena.allocator(), "fn main() {}", null, &out));
}

test "rust.mono constants and statics keep their memory from evaluation to native code" {
    const t = testing;
    const head =
        \\#![feature(no_core,lang_items)]
        \\#![no_core]
        \\#![no_main]
        \\#[lang="pointee_sized"] pub trait PointeeSized {}
        \\#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
        \\#[lang="sized"] pub trait Sized: MetaSized {}
        \\#[lang="copy"] trait Copy {} impl Copy for i32 {} impl Copy for u8 {} impl Copy for u16 {} impl<T> Copy for &T {}
        \\#[lang="freeze"] unsafe auto trait Freeze {} #[lang="sync"] unsafe auto trait Sync {} #[lang="drop"] trait Drop { fn drop(&mut self); } #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\#[lang="panic_bounds_check"] fn failed(_: usize, _: usize) -> ! { loop {} }
        \\#[lang="unsafe_cell"] struct Cell<T>{v:T}
        \\#[lang="unsize"] trait Unsize<T: PointeeSized>: PointeeSized {} #[lang="coerce_unsized"] trait CoerceUnsized<T> {}
        \\impl<'a, 'b: 'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a U> for &'b T {}
        \\struct Point { a: u8, b: i32, c: [u16; 3] } impl Copy for Point {}
        \\enum Mode { Off, Level(i32), Pair(u8, i32) } impl Copy for Mode {}
        \\const fn point(b: i32) -> Point { Point { a: 3, b, c: [4, 5, 6] } }
        \\const fn read(m: Mode) -> i32 { match m { Mode::Off => 1, Mode::Level(n) => n, Mode::Pair(a, b) => a as i32 + b } }
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { run() }
        \\
    ;
    for ([_]struct { S, i32 }{
        .{ "const P: Point = point(70000); fn run() -> i32 { P.b + P.a as i32 + P.c[2] as i32 }", 70009 },
        .{
            "const P: Point = point(8); const Q: Point = P; fn b(p: Point) -> i32 { p.b } fn run() -> i32 { b(Q) + read(M) + read(N) } const M: Mode = Mode::Level(16); const N: Mode = Mode::Pair(2, 30);",
            56,
        },
        .{
            "const D: &[u8; 4] = &[7, 8, 9, 10]; const X: i32 = D[3] as i32; fn run() -> i32 { X * 100 + D[1] as i32 }",
            1008,
        },
        .{ "const P: &Point = &Q; static Q: Point = point(44); fn run() -> i32 { P.b + P.c[0] as i32 }", 48 },
        .{
            "static A: i32 = 5; static B: i32 = 6; static T: (&i32, &i32) = (&B, &A); fn run() -> i32 { *T.0 * 10 + *T.1 }",
            65,
        },
        .{
            "trait Cs { fn n(&self) -> i32; } struct Z(i32); impl Cs for Z { fn n(&self) -> i32 { self.0 } } struct Id(&'static (dyn Cs + Sync)); const K: Z = Z(7); static M: Id = Id(&K); fn run() -> i32 { M.0.n() }",
            7,
        },
        // Only data names either table, one constant reads another, and an upcast reads what lies before a table.
        .{
            "trait A { fn a(&self) -> i32; } trait B { fn b(&self) -> i32; } trait Both: A + B { fn c(&self) -> i32; } struct Z(i32); impl A for Z { fn a(&self) -> i32 { self.0 } } impl B for Z { fn b(&self) -> i32 { self.0 * 2 } } impl Both for Z { fn c(&self) -> i32 { self.0 * 3 } } const K: Z = Z(7); const C: &dyn Both = &K; const D: &dyn B = C; fn run() -> i32 { let up: &dyn B = C; C.c() * 10000 + up.b() * 100 + D.b() + C.a() }",
            211421,
        },
        .{ "static A: i32 = 5; static T: &i32 = &A; const C: &i32 = &A; fn run() -> i32 { *T * 10 + *C }", 55 },
        .{
            "static A: Cell<i32> = Cell { v: 5 }; fn run() -> i32 { let p = &A.v as *const i32 as *mut i32; unsafe { *p = 9; } A.v }",
            9,
        },
        .{ "static mut A: (i32, i32) = (5, 6); fn run() -> i32 { unsafe { A.1 = 9; A.0 * 10 + A.1 } }", 59 },
        .{ "fn add(n: i32) -> i32 { n + 1 } static F: fn(i32) -> i32 = add; fn run() -> i32 { F(4) }", 5 },
        .{
            "fn add(n: i32) -> i32 { n + 1 } fn double(n: i32) -> i32 { n * 2 } const T: [fn(i32) -> i32; 3] = [add, double, add]; fn at(i: usize, n: i32) -> i32 { T[i](n) } fn run() -> i32 { at(0, 4) * 100 + at(1, 4) * 10 + at(2, 6) }",
            587,
        },
        .{
            "struct Ops { n: i32, run: fn(i32) -> i32, next: Next } enum Next { None, Some(&'static Ops) } fn same<T>(x: T) -> T { x } fn double(n: i32) -> i32 { n * 2 } static A: Ops = Ops { n: 7, run: double, next: Next::Some(&B) }; static B: Ops = Ops { n: 9, run: same::<i32>, next: Next::None }; fn go(o: &Ops) -> i32 { let n = (o.run)(o.n); match o.next { Next::None => n, Next::Some(o) => n * 10 + go(o) } } fn run() -> i32 { go(&A) }",
            149,
        },
        .{
            "enum Hook { Off, On(fn() -> i32) } fn seven() -> i32 { 7 } static mut H: Hook = Hook::Off; static G: Hook = Hook::On(seven); fn call(h: &Hook) -> i32 { match h { Hook::Off => 1, Hook::On(f) => f() } } fn run() -> i32 { unsafe { let n = call(&*(&raw const H)); H = Hook::On(seven); n * 100 + call(&*(&raw const H)) * 10 + call(&G) } }",
            177,
        },
        // Statics that point at themselves and at each other, by way of unnamed memory, and a constant that points at
        // one.
        .{
            "enum Go { To(&'static [(i32, Go); 2]), End } const BACK: &[(i32, Go); 2] = &X; static X: [(i32, Go); 2] = [(1, Go::To(&Y)), (2, Go::To(&X))]; static Y: [(i32, Go); 2] = [(3, Go::To(&X)), (4, Go::To(&[(5, Go::To(&Y)), (6, Go::End)]))]; fn walk(at: &[(i32, Go); 2], i: usize, left: i32) -> i32 { let n = at[i].0; match left { 0 => n, _ => match at[i].1 { Go::End => n, Go::To(next) => n + 10 * walk(next, 1 - i, left - 1) } } } fn run() -> i32 { walk(BACK, 0, 4) }",
            54541,
        },
        .{ "static P: (i32, &i32) = (7, &P.0); fn run() -> i32 { *P.1 }", 7 },
        // An array without bytes, in a record without bytes, is copied, passed, indexed and borrowed.
        .{
            "struct Z; impl Copy for Z {} struct D { at: [Z; 3] } fn own(z: [Z; 3], n: i32) -> i32 { let _y = z[2]; n } fn see(_z: &[Z; 3], n: i32) -> i32 { n } fn make() -> D { D { at: [Z, Z, Z] } } fn run() -> i32 { let d = make(); let e = D { at: d.at }; let _z = e.at[1]; own(e.at, 30) + see(&d.at, 7) }",
            37,
        },
        .{
            "static COUNT: fn(i32) -> i32 = count; fn count(n: i32) -> i32 { match n { 0 => 3, _ => COUNT(n - 1) + 1 } } fn run() -> i32 { COUNT(4) }",
            7,
        },
        .{
            "macro_rules! fold { ($($n:literal)*) => { 0 $(+ step::<$n>() * 3 + step::<{ $n + 1 }>())* } } fn step<const N: i32>() -> i32 { N } fn run() -> i32 { fold!(1 2) }",
            14,
        },
        .{
            "struct W<const M: Mode>; impl<const M: Mode> W<M> { fn get(&self) -> i32 { read(M) } } const L: Mode = Mode::Level(16); fn run() -> i32 { W::<L>.get() * 100 + W::<{ Mode::Pair(1, 2) }>.get() }",
            1603,
        },
        // The body gives the constant its type and needs its value, inside a closure too.
        .{
            "struct S; impl S { fn m<const N: i32>(&self) -> i32 { N } } fn run() -> i32 { let c = |x: &S| x.m::<{ 1 + 2 }>(); c(&S) * 10 + S.m::<{ 2 + 2 }>() }",
            34,
        },
        // Erased lifetimes leave none in a goal, so one impl parameter meets a `'static` and a lifetime of the type.
        .{
            "struct Own(i32); struct V<'a>(&'a i32); trait Mv<'a> { type Owned; fn own(&self) -> Self::Owned; } impl<'a> Mv<'a> for V<'a> { type Owned = Own; fn own(&self) -> Own { Own(*self.0) } } struct Ov<V>(V); impl<V: Mv<'static>> Ov<V> { fn to(&self) -> V::Owned { self.0.own() } } fn run() -> i32 { Ov(V(&5)).to().0 }",
            5,
        },
        // The type that a trait's method hides, asked of a `Self` that is a projection.
        .{
            "trait N { fn n(&self) -> i32; } impl N for i32 { fn n(&self) -> i32 { *self } } trait B { fn build(self) -> impl N; } trait C { type B: B; fn b(self) -> Self::B; } struct M(i32); struct Mb(i32); impl B for Mb { fn build(self) -> impl N { self.0 } } impl C for M { type B = Mb; fn b(self) -> Mb { Mb(self.0) } } fn f<X: C>(x: X) -> i32 { x.b().build().n() } fn run() -> i32 { f(M(7)) }",
            7,
        },
        // A method whose clause the object does not meet has no slot, so the value's own need not exist.
        .{
            "trait K { const N: i32; } trait It { fn a(&self) -> i32; fn b(&self) -> i32 where Self: K; fn c(&self) -> i32; } struct W<T>(T); impl<T> It for W<T> { fn a(&self) -> i32 { 1 } fn b(&self) -> i32 where Self: K { Self::N } fn c(&self) -> i32 { 5 } } impl<T: K> K for W<T> { const N: i32 = T::N; } fn call(x: &dyn It) -> i32 { x.a() * 10 + x.c() } fn run() -> i32 { call(&W(3)) }",
            15,
        },
        // What only a const caller owes takes no slot away: a destructor that is not const.
        .{
            "#[lang=\"destruct\"] const trait Destruct {} struct D(i32); impl Drop for D { fn drop(&mut self) {} } const trait It { type I; fn a(&self) -> i32; fn b(&self) -> i32 where Self::I: [const] Destruct; } struct W(i32); impl It for W { type I = D; fn a(&self) -> i32 { 1 } fn b(&self) -> i32 { self.0 } } fn call(x: &dyn It<I = D>) -> i32 { x.a() * 10 + x.b() } fn run() -> i32 { call(&W(3)) }",
            13,
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{};
        errdefer debug.print("case {s} fault {?s}\n", .{ case[0], out.said.fault });
        try single(a, try mem.concat(a, u8, &.{ head, case[0] }), null, &out);
        var image = try @import("../../codegen/tests/calling.zig").publish(a, &out.module);
        defer image.deinit();
        const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
        try t.expectEqual(case[1], run());
    }
    // An address does not need the value behind it. A read does.
    for ([_]struct { anyerror, S }{
        .{ error.ConstantCycle, "static N: i32 = *&N; fn run() -> i32 { let _x = &N; 1 }" },
        .{ error.ConstantCycle, "static M: i32 = N; static N: i32 = M; fn run() -> i32 { let _x = &N; 1 }" },
        .{
            error.ConstantCycle,
            "struct R(&'static R, i32); static M: R = R(&N, N.1); static N: R = R(&M, M.1); fn run() -> i32 { let _x = &N; 1 }",
        },
        // Its size is known only to the processor that runs it, so it is never laid out as the element that it names.
        .{
            error.GapScalableVector,
            "#[rustc_scalable_vector(4)] struct V(i32); fn lanes(v: V) -> i32 { 1 } fn run() -> i32 { lanes(V(1)) }",
        },
        .{
            error.UndefinedRustSymbol,
            "unsafe extern \"Rust\" { fn missing(); } fn run() -> i32 { unsafe { missing() } 1 }",
        },
        .{
            error.GapScalableVector,
            "#[rustc_intrinsic] unsafe fn sve_tuple_get<T, V, const I: i32>(t: T) -> V; fn run() -> i32 { unsafe { sve_tuple_get::<i32, i32, 0>(1) } }",
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{};
        try t.expectError(case[0], single(a, try mem.concat(a, u8, &.{ head, case[1] }), null, &out));
    }
}

test "rust.mono what the program supplies is open in a library and missing in a program" {
    const t = testing;
    const cases = [_]struct { S, S }{
        .{ "unsafe extern \"Rust\" { #[lang=\"panic_impl\"] fn asked(x:i32)->i32; }", "GapRuntimeHook" },
        .{ "unsafe extern \"Rust\" { #[rustc_std_internal_symbol] fn asked(x:i32)->i32; }", "GapInternalSymbol" },
        .{ "unsafe extern \"Rust\" { fn asked(x:i32)->i32; }", "UndefinedRustSymbol asked" },
    };
    const Text = struct {
        var now: S = "";

        fn readSource(_: A, _: S) !S {
            return now;
        }
    };
    for (cases) |case| {
        for ([_]bool{ false, true }) |program| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            Text.now = try mem.concat(
                a,
                u8,
                &.{ fixture_source, "\n", case[0], " pub fn asks()->i32 { unsafe { asked(37) } }" },
            );
            var session = try @import("../session.zig").Session.init(a, &.{});
            const root = try session.add(.{
                .symbols = session.symbols,
                .name = "sample",
                .file = "test.rs",
                .id = @fromBackingInt(0),
                .edition = .rust2024,
                .read = Text.readSource,
                .program = program,
            });
            var db = try session.queries(1);
            var out: Product = .{};
            var coverage: mono.Coverage = .{ .root = root.options.id };
            try mono.fromDatabase(a, &db, root, null, &out, .{ .backing = t.allocator, .coverage = &coverage });
            errdefer for (coverage.failures.items) |f|
                debug.print("{s} program {}: {t} {s}\n", .{ case[0], program, f.step, f.reason });
            try t.expectEqual(@as(usize, if (program) 1 else 0), coverage.failures.items.len);
            if (program) try t.expectEqualStrings(case[1], coverage.failures.items[0].reason);
        }
    }
}

test "rust.mono bounded parallel scoring retains only reached instances" {
    const t = testing;
    const inputs = struct {
        fn readSource(_: A, _: S) !S {
            return fixture_source[0..comptime mem.indexOf(u8, fixture_source, "fn leaf").?] ++
                \\fn id<T>(x:T)->T{x}
                \\fn a()->i32{id(1)}
                \\fn b()->i32{id(2)}
                \\fn c()->i32{a()}
                \\fn d()->i32{b()}
                \\fn e()->i32{c()}
                \\fn f()->i32{d()}
                \\fn g()->i32{e()}
                \\fn h()->i32{f()}
                \\fn i()->i32{false}
                \\fn j()->i32{g()}
                \\fn k()->i32{h()}
                \\struct Holds<T>{x:T}
                \\struct Bad{n:i32,x:Holds}
                \\fn l(b:&Bad)->i32{b.n}
                \\struct Gone{x:Missing}
                \\struct Outer{n:i32,x:Gone}
                \\fn m(b:&mut Outer){b.n=1}
                \\fn n(b:&mut Outer){b.n=2}
                \\#[lang="panic_fmt"] const fn report()->!{loop{}}
                \\struct Never<T>{x:T}
                \\impl<T> Never<T>{const V:()=report();}
                \\#[inline] fn o(){let _=Never::<u8>::V;}
                \\#[inline(never)] fn p(){let _=Never::<u16>::V;}
            ;
        }
    };
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try @import("../session.zig").Session.init(a, &.{});
    const root = try session.add(.{
        .symbols = session.symbols,
        .name = "sample",
        .file = "test.rs",
        .id = @fromBackingInt(0),
        .edition = .rust2024,
        .read = inputs.readSource,
    });
    var db = try session.queries(2);
    var out: Product = .{};
    var coverage: mono.Coverage = .{ .root = root.options.id };
    try mono.fromDatabase(a, &db, root, lease.pool, &out, .{ .backing = t.allocator, .coverage = &coverage });
    errdefer for (coverage.failures.items) |f| debug.print("failure {t} {s}\n", .{ f.step, f.reason });
    try t.expectEqual(12, coverage.done.items.len);
    var refused: usize = 0;
    var panics: usize = 0;
    for (coverage.failures.items) |f| {
        if (f.why) |why| {
            // Its code met the refused field after the queries had run.
            refused += 1;
            try t.expectEqualStrings(
                if (mem.indexOfScalar(u8, "mn", session.symbols.get(root.column(f.def, .name))[0]) == null)
                    "E0107"
                else
                    "refused name",
                session.symbols.get(why.reason),
            );
        } else if (mem.startsWith(u8, f.reason, "ConstantPanics")) {
            panics += 1;
            try t.expect(mem.endsWith(u8, f.reason, "::V<u16>"));
        } else try t.expectEqualStrings(coverage.failures.items[0].reason, f.reason);
    }
    try t.expectEqual(3, refused);
    // Only a program that calls an inline function has its code, and the constants of that.
    try t.expectEqual(1, panics);
    try t.expectEqual(1, coverage.panicking);
    try t.expect(coverage.failures.items.len > 1);
    try t.expectEqual(2, out.chain);
}

test "rust.mono native single operation inlining respects inline attributes and effects" {
    const t = testing;
    const head = @import("programs.zig").items ++ "#[lang=\"copy\"] trait Copy {} ";
    for ([_]struct { S, bool }{
        .{ "#[inline]", true },
        .{ "#[inline(always)]", true },
        .{ "#[inline(never)]", false },
        .{ "", false },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const src = try mem.concat(a, u8, &.{
            head, case[0],
            \\fn flip(x:u64, y:u64) -> u64 { y ^ x }
            \\static mut N:u64 = 0;
            \\#[inline(always)] fn store(n:u64) -> u64 { unsafe { N=n; } n }
            \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { store(flip(32, 5)) as i32 }
        });
        var out: Product = .{};
        try single(a, src, null, &out);
        const view = try @import("../../ir/opt.zig").inlineSingle(a, &out.module);
        const Op = @import("../../ir/ssa/mod.zig").Op;
        try t.expectEqual(2, mem.countScalar(Op, out.module.functions.items[out.entry].insts.items(.op), .call));
        const ops = view.functions.items[out.entry].insts.items(.op);
        try t.expectEqual(if (case[1]) @as(usize, 1) else 2, mem.countScalar(Op, ops, .call));
        var image = try @import("../../codegen/tests/calling.zig").publish(a, &view);
        defer image.deinit();
        const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
        try t.expectEqual(37, run());
    }
}

test "rust.mono closure call_mut shim receives always-inline and collapses directly in inlineSingle" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = @import("programs.zig").items ++
        \\#[lang="copy"] trait Copy {}
        \\#[lang="tuple_trait"] trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A: Tuple> {
        \\    #[lang="fn_once_output"] type Output;
        \\    extern "rust-call" fn call_once(self, args: A) -> Self::Output;
        \\}
        \\#[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A: Tuple>: FnOnce<A> {
        \\    extern "rust-call" fn call_mut(&mut self, args: A) -> Self::Output;
        \\}
        \\#[inline(never)] fn apply<F: FnMut(u64, u64) -> u64>(mut f: F, a: u64, b: u64) -> u64 {
        \\    f(a, b)
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
        \\    let bias: u64 = 5;
        \\    apply(|x: u64, y: u64| x * 3 + y + bias, 10, 7) as i32
        \\}
    ;
    var out: Product = .{};
    try single(a, src, null, &out);
    const Op = @import("../../ir/ssa/mod.zig").Op;
    const main_insts = out.module.functions.items[out.entry].insts;
    const apply_call = mem.indexOfScalar(Op, main_insts.items(.op), .call) orelse return error.MissingApply;
    const apply_id = main_insts.items(.aux)[apply_call];
    const apply_insts = out.module.functions.items[apply_id].insts;
    const shim_call = mem.indexOfScalar(Op, apply_insts.items(.op), .call) orelse return error.MissingShim;
    const shim_id = apply_insts.items(.aux)[shim_call];
    try t.expectEqual(.always, out.module.functions.items[shim_id].attrs.inlining);
    const shim_insts = out.module.functions.items[shim_id].insts;
    const closure_call = mem.indexOfScalar(Op, shim_insts.items(.op), .call) orelse return error.MissingClosure;
    const closure_id = shim_insts.items(.aux)[closure_call];

    const view = try @import("../../ir/opt.zig").inlineSingle(a, &out.module);
    const after_apply = view.functions.items[apply_id].insts;
    const direct_call = mem.indexOfScalar(Op, after_apply.items(.op), .call) orelse return error.MissingDirectCall;
    try t.expectEqual(closure_id, after_apply.items(.aux)[direct_call]);

    var image = try @import("../../codegen/tests/calling.zig").publish(a, &view);
    defer image.deinit();
    const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
    try t.expectEqual(42, run());
}

test "rust.mono native pure expressions survive repeated arguments and branches" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = @import("programs.zig").items ++
        \\#[lang="copy"] trait Copy {}
        \\#[inline] fn mix(x:u64, y:u64) -> u64 { (y ^ 12) | (x & 3) }
        \\#[inline(never)] fn keep(x:u64) -> u64 { (x ^ 7) & 255 }
        \\#[unsafe(no_mangle)] pub extern "C" fn probe(input:u64)->i32 {
        \\    let x = keep(input);
        \\    let y = if x > 30 { mix(x, 50) } else { mix(x,x) };
        \\    y as i32
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 {probe(34)}
    ;
    var out: Product = .{};
    try single(a, src, null, &out);
    const Op = @import("../../ir/ssa/mod.zig").Op;
    const main = out.module.functions.items[out.entry].insts;
    const call = mem.indexOfScalar(Op, main.items(.op), .call) orelse return error.MissingProbe;
    const probe = main.items(.aux)[call];
    const view = try @import("../../ir/opt.zig").inlineSingle(a, &out.module);
    try t.expectEqual(3, mem.countScalar(Op, out.module.functions.items[probe].insts.items(.op), .call));
    try t.expectEqual(1, mem.countScalar(Op, view.functions.items[probe].insts.items(.op), .call));
    var image = try @import("../../codegen/tests/calling.zig").publish(a, &view);
    defer image.deinit();
    const run = try image.getFn(*const fn (u64) callconv(.c) i32, probe);
    try t.expectEqual(63, run(34));
    try t.expectEqual(15, run(4));
}

test "rust.mono native projection through a forwarded call preserves argument order" {
    const t = testing;
    const Op = @import("../../ir/ssa/mod.zig").Op;
    const head = @import("programs.zig").items ++ "#[lang=\"copy\"] trait Copy {} ";
    for ([_]struct { S, usize }{
        .{ "#[inline(always)]", 0 },
        .{ "#[inline(never)]", 1 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const src = try mem.concat(a, u8, &.{
            head, case[0],
            \\fn pick(_x:u64, y:u64) -> u64 { y }
            \\#[inline] fn via(x:u64, y:u64) -> u64 { pick(y, x) }
            \\#[inline] fn same(n:u64) -> u64 { n }
            \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { same(via(37, 8)) as i32 }
        });
        var out: Product = .{};
        try single(a, src, null, &out);
        const view = try @import("../../ir/opt.zig").inlineSingle(a, &out.module);
        const ops = view.functions.items[out.entry].insts.items(.op);
        try t.expectEqual(case[1], mem.countScalar(Op, ops, .call));
        var image = try @import("../../codegen/tests/calling.zig").publish(a, &view);
        defer image.deinit();
        const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
        try t.expectEqual(37, run());
    }
}

test "rust.mono native expressions cross consecutive call continuations but keep branches" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = @import("programs.zig").items ++
        \\#[lang="copy"] trait Copy {}
        \\#[inline] fn flip(x:u64, y:u64) -> u64 { x ^ y }
        \\#[inline] fn mix(x:u64, y:u64) -> u64 { flip(flip(x, y), 17) }
        \\#[inline] fn choose(x:u64, y:u64) -> u64 { if x > y { x } else { y } }
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { choose(mix(55,3), 9) as i32 }
    ;
    var out: Product = .{};
    try single(a, src, null, &out);
    const Op = @import("../../ir/ssa/mod.zig").Op;
    const view = try @import("../../ir/opt.zig").inlineSingle(a, &out.module);
    const ops = view.functions.items[out.entry].insts.items(.op);
    try t.expectEqual(1, mem.countScalar(Op, ops, .call));
    try t.expectEqual(2, mem.countScalar(Op, ops, .bit_xor));
    var image = try @import("../../codegen/tests/calling.zig").publish(a, &view);
    defer image.deinit();
    const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
    try t.expectEqual(37, run());
}

test "rust.mono native field reads stay on opposite sides of a write" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = @import("programs.zig").items ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {}
        \\#[repr(C)] struct Fields { first:u64, second:u64 }
        \\impl Fields {
        \\    #[inline] fn get(&self) -> u64 { self.second }
        \\    #[inline] fn set(&mut self, x:u64) { self.second = x; }
        \\    #[inline] fn mixed(&self) -> u64 { self.get() ^ 7 }
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 {
        \\    let mut f = Fields { first:0, second:41 };
        \\    let before = f.get();
        \\    f.set(11);
        \\    (before ^ f.mixed()) as i32
        \\}
    ;
    var out: Product = .{};
    try single(a, src, null, &out);
    const view = try @import("../../ir/opt.zig").inlineSingle(a, &out.module);
    const Op = @import("../../ir/ssa/mod.zig").Op;
    const ops = view.functions.items[out.entry].insts.items(.op);
    try t.expectEqual(1, mem.countScalar(Op, ops, .call));
    var image = try @import("../../codegen/tests/calling.zig").publish(a, &view);
    defer image.deinit();
    const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
    try t.expectEqual(37, run());
}

test "rust.mono literal link_name prefix resolves local and foreign symbols per target" {
    const t = testing;
    const start = fixture_source[0..comptime mem.indexOf(u8, fixture_source, "fn leaf").?];
    const entry = " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { leaf() }";
    // ELF: `\x01foo` strips the prefix to `foo`, matching `#[no_mangle] foo`, while `\x01_foo` stays `_foo`.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{ .target = .sysv, .cfg = &.{.{ .key = "target_os", .value = "linux" }} };
        try single(
            a,
            start ++
                "mod local { #[unsafe(no_mangle)] pub extern \"C\" fn handle(x:i32)->i32{x} }" ++
                " unsafe extern \"C\" { #[link_name=\"\\x01handle\"] fn req(x:i32)->i32; #[link_name=\"\\x01ext_fn\"] fn ext(x:i32)->i32; #[link_name=\"\\x01_ext_u\"] fn ext_u(x:i32)->i32; #[link_name=\"\\x01ext_st\"] static ST:i32; }" ++
                " fn leaf()->i32 { unsafe { req(30) + ext(1) + ext_u(2) + ST } }" ++ entry,
            null,
            &out,
        );
        try t.expectEqual(3, out.module.extern_syms.items.len);
        try t.expectEqualStrings("ext_fn", out.module.extern_syms.items[0]);
        try t.expectEqualStrings("_ext_u", out.module.extern_syms.items[1]);
        try t.expectEqualStrings("ext_st", out.module.extern_syms.items[2]);
    }
    // Mach-O: `\x01_foo` matches `#[no_mangle] foo` (and normalizes to `foo` for `_foo`),
    // while `\x01foo` keeps `\x01` (emitting literal `foo` with no `_`) and does not match `#[no_mangle] foo`.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{ .target = .apple_arm64, .cfg = &.{.{ .key = "target_os", .value = "macos" }} };
        try single(
            a,
            start ++
                "mod local { #[unsafe(no_mangle)] pub extern \"C\" fn handle(x:i32)->i32{x} #[unsafe(export_name=\"\\x01raw_sym\")] pub extern \"C\" fn raw_impl(x:i32)->i32{x} }" ++
                " unsafe extern \"C\" { #[link_name=\"\\x01_handle\"] fn req(x:i32)->i32; #[link_name=\"\\x01raw_sym\"] fn call_raw(x:i32)->i32; #[link_name=\"\\x01handle\"] fn unprefixed(x:i32)->i32; #[link_name=\"\\x01_ext_fn\"] fn ext(x:i32)->i32; #[link_name=\"\\x01ext_st\"] static ST:i32; }" ++
                " fn leaf()->i32 { unsafe { req(20) + call_raw(10) + unprefixed(1) + ext(2) + ST } }" ++ entry,
            null,
            &out,
        );
        try t.expectEqual(3, out.module.extern_syms.items.len);
        try t.expectEqualStrings("\x01handle", out.module.extern_syms.items[0]);
        try t.expectEqualStrings("ext_fn", out.module.extern_syms.items[1]);
        try t.expectEqualStrings("\x01ext_st", out.module.extern_syms.items[2]);
    }
    // Mach-O `global_asm!` defines un-underscored literal symbols matched by `\x01raw` (not `raw`).
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{ .target = .apple_arm64, .cfg = &.{.{ .key = "target_os", .value = "macos" }} };
        try single(
            a,
            start ++
                "#[rustc_builtin_macro] macro_rules! global_asm{()=>{}} " ++
                "global_asm!(\".globl raw\\nraw: ret\"); " ++
                "unsafe extern \"C\" { #[link_name=\"\\x01raw\"] fn call_raw(); fn raw(); #[link_name=\"\\x01_\"] fn under(); } " ++
                "fn leaf()->i32 { unsafe { call_raw(); raw(); under(); } 1 }" ++ entry,
            null,
            &out,
        );
        try t.expectEqual(2, out.module.extern_syms.items.len);
        try t.expectEqualStrings("raw", out.module.extern_syms.items[0]);
        try t.expectEqualStrings("\x01_", out.module.extern_syms.items[1]);
    }
    // Linux literal section boundaries (`\x01__start_items`) resolve locally instead of importing.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{ .target = .sysv, .cfg = &.{.{ .key = "target_os", .value = "linux" }} };
        try single(
            a,
            start ++
                "#[used] #[unsafe(link_section=\"items\")] static A: i32 = 37; " ++
                "unsafe extern \"C\" { #[link_name=\"\\x01__start_items\"] static FIRST: i32; } " ++
                "fn leaf()->i32 { unsafe { FIRST } }" ++ entry,
            null,
            &out,
        );
        try t.expectEqual(0, out.module.extern_syms.items.len);
    }
    // Invalid literal names are rejected with `GapForeignName` on functions, statics, section bounds, and exports.
    for ([_]S{
        "unsafe extern \"C\" { #[link_name=\"\\x01\"] fn f()->i32; } fn leaf()->i32 { unsafe { f() } }",
        "unsafe extern \"C\" { #[link_name=\"\\x01a\\x01b\"] fn f()->i32; } fn leaf()->i32 { unsafe { f() } }",
        "unsafe extern \"C\" { #[link_name=\"\\x01a\\0b\"] fn f()->i32; } fn leaf()->i32 { unsafe { f() } }",
        "unsafe extern \"C\" { #[link_name=\"\\x01a\\nb\"] fn f()->i32; } fn leaf()->i32 { unsafe { f() } }",
        "unsafe extern \"C\" { #[link_name=\"\\x01a\\x7fb\"] fn f()->i32; } fn leaf()->i32 { unsafe { f() } }",
        "unsafe extern \"C\" { #[link_name=\"\\x01foo?\"] fn f()->i32; } fn leaf()->i32 { unsafe { f() } }",
        "unsafe extern \"C\" { #[link_name=\"\\x01\"] static S:i32; } fn leaf()->i32 { unsafe { S } }",
        "unsafe extern \"C\" { #[link_name=\"\\x01a\\x01b\"] static S:i32; } fn leaf()->i32 { unsafe { S } }",
        "unsafe extern \"C\" { #[link_name=\"\\x01section$start$a\\0b\"] static S:i32; } fn leaf()->i32 { unsafe { S } }",
        "#[unsafe(export_name=\"\\x01\")] pub extern \"C\" fn bad()->i32 { 0 } fn leaf()->i32 { 1 }",
        "#[unsafe(export_name=\"\\x01a\\x01b\")] pub extern \"C\" fn bad()->i32 { 0 } fn leaf()->i32 { 1 }",
    }) |bad| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        var out: Product = .{};
        try t.expectError(
            error.GapForeignName,
            single(arena.allocator(), try mem.concat(arena.allocator(), u8, &.{ start, bad, entry }), null, &out),
        );
    }
}
