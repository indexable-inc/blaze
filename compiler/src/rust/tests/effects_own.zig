//! A row speaks of the function's own code. What its caller gave it goes to the caller's row:
//! compiler/design/effects.md.
const std = @import("std");
const effect = @import("../effect.zig");
const rust = @import("../mod.zig");
const mono = rust.mono;
const S = []const u8;
const mem = std.mem;
const testing = std.testing;

const header = "#![feature(specialization)]\n" ++
    mono.closure_fixture[0..mem.find(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
    \\#[lang="drop"] trait Dispose { fn drop(&mut self); }
    \\#[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\unsafe extern "C" { fn grow()->i32 / {alloc}; fn read()->i32 / {io}; fn wait()->i32 / {block}; fn boom()->i32 / {panic}; }
    \\fn grows()->i32 { unsafe(ffi) { grow() } }
    \\fn reads()->i32 { unsafe(ffi) { read() } }
    \\fn waits()->i32 { unsafe(ffi) { wait() } }
    \\fn booms()->i32 / {panic} { unsafe(ffi) { boom() } }
    \\fn call<F:Fn()->i32>(f:F)->i32 / {} { f() }
    \\fn both<F:Fn()->i32,G:Fn()->i32>(f:F,g:G)->i32 / {} { f() ^ g() }
    \\fn map<T,U,F:Fn(&T)->U>(x:&T,f:F)->U / {alloc} { grows(); f(x) }
    \\struct Keep<F> { f:F }
    \\impl<F:Fn()->i32> Keep<F> { fn go(&self)->i32 / {} { (self.f)() } }
    \\struct Loud;
    \\impl Dispose for Loud { fn drop(&mut self) { reads(); } }
    \\trait Step { fn step(&self)->i32; fn again(&self)->i32 / {} { self.step() } }
    \\impl Step for Loud { fn step(&self)->i32 { reads() } }
    \\
;
const tables =
    "unsafe impl Frozen for Table {} trait Say { fn say()->i32; } impl Say for i32 { fn say()->i32 { 4 } } impl Say for Loud { fn say()->i32 { reads() } } " ++
    "struct Table { run:fn()->i32 } trait Entries { const TABLE:&'static Table; const OWN:&'static Table; } " ++
    "fn noisy<T>()->i32 { reads() } " ++
    "impl<T:Say> Entries for T { const TABLE:&'static Table=&Table{run:T::say}; const OWN:&'static Table=&Table{run:noisy::<T>}; } ";
const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 ";
const Expected = union(enum) { row: effect.Row, fault: S };
const Case = struct { S, Expected };

fn expect(case: Case) !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: mono.Product = .{ .audit_rows = true };
    errdefer std.debug.print("{s}\n  {s}\n", .{ case[0], out.said.fault orelse "" });
    const result = rust.compile.singleEdition(a, try mem.concat(a, u8, &.{ header, case[0] }), null, &out, .blaze);
    switch (case[1]) {
        .row => |bits| {
            try result;
            try testing.expectEqual(bits, out.effects[out.entry]);
        },
        .fault => |text| {
            try testing.expectError(error.EffectViolation, result);
            // The place of a limit is said behind it. It moves with the lines above.
            const said = out.said.fault.?;
            try testing.expectEqualStrings(text, said[0 .. mem.find(u8, said, " (limit at ") orelse said.len]);
        },
    }
}

fn all(cases: []const Case) !void {
    var rows: @import("programs.zig").Rows = .{};
    for (cases) |case| rows.check(expect(case));
    try rows.end();
}

const io = effect.bit(.io);
const alloc = effect.bit(.alloc);
const block = effect.bit(.block);
const given = effect.bit(.given);

test "rust.ext_effects a C function without a row does what is known of its name" {
    const c =
        "unsafe extern \"C\" { fn abort()->!; fn getpid()->i32; fn malloc(n:usize)->*mut u8; fn frobnicate()->i32; #[link_name=\"getpid\"] fn strlen()->i32; } ";
    try all(&.{
        .{
            c ++ "#[blaze::limit(io, alloc, block)] " ++ entry ++ "{ unsafe(ffi) { abort() } }",
            .{ .row = effect.bit(.diverge) },
        },
        .{ c ++ "#[blaze::limit(io)] " ++ entry ++ "{ unsafe(ffi) { malloc(1); } 0 }", .{ .row = alloc } },
        .{
            c ++ "#[blaze::limit(alloc)] " ++ entry ++ "{ unsafe(ffi) { malloc(1); } 0 }",
            .{ .fault = "Forbidden effect alloc in main -> malloc" },
        },
        .{
            c ++ "#[blaze::limit(io)] " ++ entry ++ "{ unsafe(ffi) { getpid() } }",
            .{ .fault = "Forbidden effect io in main -> getpid" },
        },
        // The name that is linked counts, not the one in the source.
        .{
            c ++ "#[blaze::limit(io)] " ++ entry ++ "{ unsafe(ffi) { strlen() } }",
            .{ .fault = "Forbidden effect io in main -> strlen" },
        },
        // Nobody knows this one, so it can do anything.
        .{
            c ++ "#[blaze::limit(io)] " ++ entry ++ "{ unsafe(ffi) { frobnicate() } }",
            .{ .fault = "Forbidden effect io in main -> frobnicate" },
        },
    });
}

test "rust.ext_effects callbacks count for the caller that wrote them" {
    try all(&.{
        .{ entry ++ "/ {alloc} { map(&3, |x:&i32| *x) }", .{ .row = alloc } },
        .{ entry ++ "/ {alloc,io} { map(&3, |x:&i32| *x ^ reads()) }", .{ .row = alloc | io } },
        .{
            entry ++ "/ {alloc} { map(&3, |x:&i32| *x ^ reads()) }",
            .{ .fault = "Forbidden effect io in main -> map -> <closure in main> -> reads -> read" },
        },
        .{ entry ++ "/ {} { call(reads) }", .{ .fault = "Forbidden effect io in main -> call -> reads -> read" } },
        // A closure that nobody calls does nothing.
        .{ entry ++ "/ {} { let f = || reads(); 3 }", .{ .row = 0 } },
        .{ entry ++ "/ {io,block} { both(|| reads(), || waits()) }", .{ .row = io | block } },
        .{
            entry ++ "/ {io} { both(|| reads(), || waits()) }",
            .{ .fault = "Forbidden effect block in main -> both -> <closure in main> -> waits -> wait" },
        },
        .{ entry ++ "/ {io} { Keep{f:|| reads()}.go() }", .{ .row = io } },
        .{
            entry ++ "/ {} { Keep{f:|| reads()}.go() }",
            .{ .fault = "Forbidden effect io in main -> go -> <closure in main> -> reads -> read" },
        },
    });
}

test "rust.ext_effects a generic function is held to what its definition does by itself" {
    try all(&.{
        .{
            "fn f<F:Fn()->i32>(f:F)->i32 / {} { reads() ^ f() } " ++ entry ++ "{ f(||3) }",
            .{ .fault = "Forbidden effect io in f -> reads -> read" },
        },
        // The instance has the same function in both places. The definition does not.
        .{
            "fn f<F:Fn()->i32>(f:F)->i32 / {} { f() ^ reads() } " ++ entry ++ "{ f(reads) }",
            .{ .fault = "Forbidden effect io in f -> reads -> read" },
        },
        .{
            "fn f<F:Fn()->i32>(f:F)->i32 / {} { f() ^ call(reads) } " ++ entry ++ "{ f(reads) }",
            .{ .fault = "Forbidden effect io in f -> call -> reads -> read" },
        },
        // Passed on.
        .{
            "fn f<F:Fn()->i32>(f:F)->i32 / {alloc} { grows() ^ call(f) } " ++ entry ++ "/ {alloc,io} { f(||reads()) }",
            .{ .row = alloc | io },
        },
        .{ "fn f<F:Fn()->i32>(f:F)->i32 / {} { Keep{f}.go() } " ++ entry ++ "/ {io} { f(||reads()) }", .{ .row = io } },
        .{
            "fn g<F:Fn()->i32>(f:F)->i32 { waits() ^ f() } fn f<F:Fn()->i32>(f:F)->i32 / {} { g(f) } " ++
                entry ++
                "{ f(||reads()) }",
            .{ .fault = "Forbidden effect block in f -> g -> waits -> wait" },
        },
        // A closure around what was given is the function's own, and what it calls is not.
        .{
            "fn f<F:Fn()->i32>(f:F)->i32 / {alloc} { call(|| grows() ^ f()) } " ++
                entry ++
                "/ {alloc,io} { f(||reads()) }",
            .{ .row = alloc | io },
        },
        .{
            "fn f<F:Fn()->i32>(f:F)->i32 / {} { call(|| grows() ^ f()) } " ++ entry ++ "{ f(||reads()) }",
            .{ .fault = "Forbidden effect alloc in f -> call -> <closure in f> -> grows -> grow" },
        },
        .{
            "fn f<F:Fn()->i32>(f:F)->i32 / {io} { both(f, || waits()) } " ++ entry ++ "{ f(||waits()) }",
            .{ .fault = "Forbidden effect block in f -> both -> <closure in f> -> waits -> wait" },
        },
        .{
            "fn f<F:Fn()->i32,G:Fn()->i32>(f:F,g:G)->i32 / {} { both(f,g) } " ++
                entry ++
                "/ {io,block} { f(||reads(), ||waits()) }",
            .{ .row = io | block },
        },
        // Without a row the effects are inferred.
        .{
            "fn f<F:Fn()->i32>(f:F)->i32 { f() } " ++ entry ++ "/ {panic} { f(||booms()) }",
            .{ .row = effect.bit(.panic) },
        },
        .{
            "fn f<F:Fn()->i32>(f:F)->i32 { f() } " ++ entry ++ "/ {} { f(||booms()) }",
            .{ .fault = "Forbidden effect panic in main -> f -> <closure in main> -> booms -> boom" },
        },
    });
}

test "rust.ext_effects a panic that constants rule out is none" {
    // As `u64::from(u32)` does in a build with assertions.
    const bounds = "const SMALL:u32=4294967295; const LARGE:u64=18446744073709551615; const LEAST:i8=-128; ";
    const zero = "#[lang=\"panic_const_div_by_zero\"] fn zero()->! { loop {} } ";
    const over = "#[lang=\"panic_const_div_overflow\"] fn over()->! { loop {} } ";
    const choose = "fn f<const N:usize>()->i32 { match N { 8 => 8, 16 => 16, 24 => booms(), 32 => 32, _ => 0 } } ";
    try all(&.{
        .{ choose ++ entry ++ "/ {} { f::<16>() }", .{ .row = 0 } },
        .{
            choose ++ entry ++ "/ {} { f::<24>() }",
            .{ .fault = "Forbidden effect panic in main -> f -> booms -> boom" },
        },
        .{
            "fn f(n:u32)->i32 { match n { 8 => 8, 16 => 16, 24 => booms(), _ => 0 } } " ++ entry ++ "/ {} { f(16) }",
            .{ .fault = "Forbidden effect panic in main -> f -> booms -> boom" },
        },
        .{
            "fn f()->i32 { let mut n = 16; let p = &mut n; *p = 24; match n { 8 => 8, 16 => 16, 24 => booms(), _ => 0 } } " ++ entry ++ "/ {} { f() }",
            .{ .fault = "Forbidden effect panic in main -> f -> booms -> boom" },
        },
        .{
            bounds ++
                "fn f()->i32 / {} { if !(SMALL as u128 <= LARGE as u128) { booms() } else { 3 } } " ++
                entry ++
                "{ f() }",
            .{ .row = 0 },
        },
        .{
            bounds ++ "fn f()->i32 / {} { if LEAST as i128 > 0 { booms() } else { 3 } } " ++ entry ++ "{ f() }",
            .{ .row = 0 },
        },
        .{
            bounds ++
                "fn f()->i32 / {} { if LARGE as u128 <= SMALL as u128 { 3 } else { booms() } } " ++
                entry ++
                "{ f() }",
            .{ .fault = "Forbidden effect panic in f -> booms -> boom" },
        },
        // The cast loses bits, so the numbers before it say nothing.
        .{
            bounds ++
                "fn f()->i32 / {} { if LARGE as u8 as u128 > SMALL as u128 { booms() } else { 3 } } " ++
                entry ++
                "{ f() }",
            .{ .fault = "Forbidden effect panic in f -> booms -> boom" },
        },
        // The bits of a float have another order than its numbers.
        .{
            "const LOW:f64=-1.0; fn f()->i32 / {} { if LOW < 1.0 { booms() } else { 3 } } " ++ entry ++ "{ f() }",
            .{ .fault = "Forbidden effect panic in f -> booms -> boom" },
        },
        .{
            "const LOW:f64=-0.0; fn f()->i32 / {} { if LOW == 0.0 { booms() } else { 3 } } " ++ entry ++ "{ f() }",
            .{ .fault = "Forbidden effect panic in f -> booms -> boom" },
        },
        // Those of an address do not.
        .{
            "const P:*const u8=0 as *const u8; const Q:*const u8=8 as *const u8; fn f()->i32 / {} { if P == Q { booms() } else { 3 } } " ++
                entry ++
                "{ f() }",
            .{ .row = 0 },
        },
        // A cast to or from a type of 24 bits keeps the number.
        .{ "fn f()->i32 / {} { if 1u24 as u32 > 3 { booms() } else { 3 } } " ++ entry ++ "{ f() }", .{ .row = 0 } },
        .{
            "fn f()->i32 / {} { if 1u32 as u24 as u32 > 3 { booms() } else { 3 } } " ++ entry ++ "{ f() }",
            .{ .row = 0 },
        },
        .{ "fn f()->i32 / {} { if -3i24 as i32 > 0 { booms() } else { 3 } } " ++ entry ++ "{ f() }", .{ .row = 0 } },
        // What is below zero is a target by its bits.
        .{
            bounds ++ "fn f()->i32 / {} { match LEAST { -128 => booms(), _ => 3 } } " ++ entry ++ "{ f() }",
            .{ .fault = "Forbidden effect panic in f -> booms -> boom" },
        },
        .{
            bounds ++ "fn f()->i32 / {} { match LEAST { -128 => 3, _ => booms() } } " ++ entry ++ "{ f() }",
            .{ .row = 0 },
        },
        // The last value before the look counts, and not the first.
        .{
            "fn f()->i32 / {} { let mut x=1u32; let p=&mut x; *p=9; if x > 3 { booms() } else { 3 } } " ++
                entry ++
                "{ f() }",
            .{ .fault = "Forbidden effect panic in f -> booms -> boom" },
        },
        .{
            "fn f(n:u32)->i32 / {} { if n > 3 { booms() } else { 3 } } " ++ entry ++ "{ f(2) }",
            .{ .fault = "Forbidden effect panic in f -> booms -> boom" },
        },
        .{ zero ++ "fn f(n:u32)->u32 / {} { n / 8 } " ++ entry ++ "{ f(9) as i32 }", .{ .row = 0 } },
        .{
            zero ++ "fn f(n:u32,d:u32)->u32 { n / d } " ++ entry ++ "/ {} { f(9,3) as i32 }",
            .{ .fault = "Forbidden effect panic in main -> f" },
        },
        .{
            zero ++
                "const LOW:f64=-1.0; fn f(n:u32)->u32 { n / ((1.0 < LOW) as u32) } " ++
                entry ++
                "/ {} { f(9) as i32 }",
            .{ .fault = "Forbidden effect panic in main -> f" },
        },
        // Only the number of the call decides these, so nothing looks at them before the call is known.
        .{
            zero ++ over ++ "fn f<const N:i32>(n:i32)->i32 { n / N } " ++ entry ++ "/ {} { f::<8>(9) }",
            .{ .row = 0 },
        },
        .{
            zero ++ over ++ "fn f<const N:i32>(n:i32)->i32 { n / N } " ++ entry ++ "/ {} { f::<-1>(9) }",
            .{ .fault = "Forbidden effect panic in main -> f" },
        },
        .{
            zero ++ "fn f<const N:usize>(n:usize)->usize { let a=N; let b=a; let c=b; n / c } " ++
                entry ++
                "/ {} { f::<8>(9) as i32 }",
            .{ .row = 0 },
        },
        // A copy keeps the number that it took, whatever is written to the first name later.
        .{
            zero ++ "fn f<const N:usize>()->usize { let mut d=N; let e=d; d=5; 9 / e } " ++
                entry ++
                "/ {} { f::<0>() as i32 }",
            .{ .fault = "Forbidden effect panic in main -> f" },
        },
        .{
            zero ++ "fn f<const N:usize>()->usize { let mut d=N; let e=d; d=0; 9 / e } " ++
                entry ++
                "/ {} { f::<5>() as i32 }",
            .{ .row = 0 },
        },
        .{
            zero ++ "fn f<const N:usize>()->usize { 9 / (N & 4) } " ++ entry ++ "/ {} { f::<12>() as i32 }",
            .{ .row = 0 },
        },
        .{
            zero ++ "fn f<const N:usize>()->usize { 9 / (N & 3) } " ++ entry ++ "/ {} { f::<12>() as i32 }",
            .{ .fault = "Forbidden effect panic in main -> f" },
        },
    });
}

test "rust.ext_effects asking for a type with values can panic only where the type may have none" {
    const ask =
        "#[lang=\"panic\"] fn panic(s:&'static str)->! { loop {} } #[lang=\"panic_nounwind\"] fn nounwind(s:&'static str)->! { loop {} } #[rustc_intrinsic] const fn assert_inhabited<T>(); #[rustc_intrinsic] const fn assert_zero_valid<T>(); enum Void {} enum Maybe<T>{No(Void),Yes(T)} struct Two<T>(u8,T); ";
    const panics = "Forbidden effect panic in f -> assert_inhabited";
    try all(&.{
        .{
            ask ++ "fn f<T>()->i32 / {} { assert_inhabited::<T>(); 3 } " ++ entry ++ "/ {} { f::<u8>() }",
            .{ .row = 0 },
        },
        .{
            ask ++ "fn f<T>()->i32 / {} { assert_inhabited::<Maybe<Two<T>>>(); 3 } " ++ entry ++ "/ {} { f::<u8>() }",
            .{ .row = 0 },
        },
        .{
            ask ++
                "fn f<T>()->i32 / {} { assert_inhabited::<Two<&'static Void>>(); 3 } " ++
                entry ++
                "/ {} { f::<u8>() }",
            .{ .row = 0 },
        },
        .{
            ask ++ "fn f<T>()->i32 / {} { assert_inhabited::<(T,Void)>(); 3 } " ++ entry ++ "{ f::<u8>() }",
            .{ .fault = panics },
        },
        .{
            ask ++ "fn f<T>()->i32 / {} { assert_inhabited::<Maybe<Two<Void>>>(); 3 } " ++ entry ++ "{ f::<u8>() }",
            .{ .fault = panics },
        },
        // The caller that chose the type answers for it.
        .{
            ask ++ "fn f<T>()->i32 / {} { assert_inhabited::<T>(); 3 } " ++ entry ++ "/ {} { f::<Void>() }",
            .{ .fault = "Forbidden effect panic in main -> f -> nounwind" },
        },
    });
}

test "rust.ext_effects a call that chooses by a constant comes only to what that leads to" {
    const order =
        \\enum Order{Get,Put,Both} impl Duplicable for Order {}
        \\fn load(o:Order)->i32 { match o { Order::Get => 3, Order::Put => reads(), Order::Both => 4 } }
        \\fn mid(n:i32,o:Order)->i32 { load(o) }
        \\fn two(a:Order,b:Order)->i32 { match (a,b) { (Order::Put,_) => 3, (_,Order::Put) => reads(), _ => 4 } }
        \\fn when(n:i32,b:bool)->i32 { if b { reads() } else { n } }
        \\fn wide<T>(x:&T,o:Order)->i32 { load(o) }
        \\trait Load { fn get(&self,o:Order)->i32; } impl<T> Load for Keep<T> { fn get(&self,o:Order)->i32 { load(o) } }
        \\
    ;
    const f = "fn f(n:i32)->i32 / {} ";
    const run = " " ++ entry ++ "{ f(1) }";
    const open = "Forbidden effect io in f -> load -> reads -> read";
    try all(&.{
        .{ order ++ f ++ "{ load(Order::Get) }" ++ run, .{ .row = 0 } },
        .{ order ++ f ++ "{ mid(n,Order::Both) }" ++ run, .{ .row = 0 } },
        .{ order ++ f ++ "{ let o = Order::Get; mid(n,o) }" ++ run, .{ .row = 0 } },
        .{ order ++ f ++ "{ two(Order::Put,Order::Put) }" ++ run, .{ .row = 0 } },
        .{ order ++ f ++ "{ when(n,false) }" ++ run, .{ .row = 0 } },
        .{ order ++ "fn f<T>(x:&T)->i32 / {} { wide(x,Order::Get) } " ++ entry ++ "{ f(&1) }", .{ .row = 0 } },
        .{
            order ++ "fn f<T>(x:&Keep<T>)->i32 / {} { x.get(Order::Get) } " ++ entry ++ "{ f(&Keep{f:1}) }",
            .{ .row = 0 },
        },
        .{
            order ++ f ++ "{ load(Order::Put) }" ++ run,
            .{ .fault = "Forbidden effect io in f -> load(Put) -> reads -> read" },
        },
        .{
            order ++ f ++ "{ mid(n,Order::Put) }" ++ run,
            .{ .fault = "Forbidden effect io in f -> mid(Put) -> load(Put) -> reads -> read" },
        },
        .{
            order ++ f ++ "{ two(Order::Get,Order::Put) }" ++ run,
            .{ .fault = "Forbidden effect io in f -> two(Get, Put) -> reads -> read" },
        },
        .{
            order ++ f ++ "{ when(n,true) }" ++ run,
            .{ .fault = "Forbidden effect io in f -> when(true) -> reads -> read" },
        },
        .{
            order ++ f ++ "{ load(Order::Get) ^ load(Order::Put) }" ++ run,
            .{ .fault = "Forbidden effect io in f -> load(Put) -> reads -> read" },
        },
        .{
            order ++ "fn f<T>(x:&T)->i32 / {} { wide(x,Order::Put) } " ++ entry ++ "{ f(&1) }",
            .{ .fault = "Forbidden effect io in f -> wide -> load(Put) -> reads -> read" },
        },
        // Nobody knows the value, so it counts as each.
        .{ order ++ "fn f(o:Order)->i32 / {} { load(o) } " ++ entry ++ "{ f(Order::Get) }", .{ .fault = open } },
        .{
            order ++ f ++ "{ let o = match n { 1 => Order::Get, _ => Order::Both }; load(o) }" ++ run,
            .{ .fault = open },
        },
        .{ order ++ "static O:Order=Order::Get; " ++ f ++ "{ load(O) }" ++ run, .{ .fault = open } },
        .{
            order ++ f ++ "{ let mut o = Order::Get; if n == 1 { o = Order::Put; } load(o) }" ++ run,
            .{ .fault = open },
        },
        .{
            order ++ f ++ "{ two(match n { 1 => Order::Get, _ => Order::Put },Order::Put) }" ++ run,
            .{ .fault = "Forbidden effect io in f -> two(Put) -> reads -> read" },
        },
        // The callee has another value by then, or something may have changed it.
        .{
            order ++
                "fn late(mut o:Order)->i32 { o = Order::Put; match o { Order::Put => reads(), Order::Get => 3, Order::Both => 3 } } " ++
                f ++
                "{ late(Order::Get) }" ++
                run,
            .{ .fault = "Forbidden effect io in f -> late -> reads -> read" },
        },
        .{
            order ++
                "fn turn(o:&mut Order) { *o = Order::Put; } fn late(mut o:Order)->i32 { turn(&mut o); match o { Order::Put => reads(), Order::Get => 3, Order::Both => 3 } } " ++
                f ++
                "{ late(Order::Get) }" ++
                run,
            .{ .fault = "Forbidden effect io in f -> late -> reads -> read" },
        },
        // A function that calls itself with another value.
        .{
            order ++
                "fn down(o:Order)->i32 { match o { Order::Get => down(Order::Both), Order::Both => down(Order::Put), Order::Put => reads() } } fn f(n:i32)->i32 / {diverge,unbounded} { down(Order::Get) }" ++
                run,
            .{ .fault = "Forbidden effect io in f -> down(Get) -> down(Both) -> down(Put) -> reads -> read" },
        },
    });
}

test "rust.ext_effects recursion through a callback belongs to the function that closes the circle" {
    try all(&.{
        .{
            "fn down(n:i32)->i32 / {diverge,unbounded} { if n == 0 { 1 } else { call(|| down(n)) } } " ++
                entry ++
                "{ down(3) }",
            .{ .row = effect.cycle },
        },
        .{
            "fn down(n:i32)->i32 / {} { if n == 0 { 1 } else { call(|| down(n)) } } " ++ entry ++ "{ down(3) }",
            .{ .fault = "Forbidden effect diverge in down" },
        },
        .{
            "fn down<F:Fn()->i32>(n:i32,f:&F)->i32 / {} { if n == 0 { f() } else { down(n,f) } } " ++
                entry ++
                "{ down(3,&||3) }",
            .{ .fault = "Forbidden effect diverge in down" },
        },
        .{
            "fn down<F:Fn()->i32>(n:i32,f:&F)->i32 / {} { if n == 0 { f() } else { call(|| down(n,f)) } } " ++
                entry ++
                "{ down(3,&||3) }",
            .{ .fault = "Forbidden effect diverge in down" },
        },
    });
}

test "rust.ext_effects a closure that a given method calls is code of the function that wrote it" {
    const each =
        \\trait Each { fn each<F:Fn()->i32>(&self,f:F)->i32; }
        \\impl Each for i32 { fn each<F:Fn()->i32>(&self,f:F)->i32 { f() } }
        \\trait Visit<V> { fn see(&self,v:V)->i32; } trait Walk { fn walk<X:Visit<i32>>(&self,x:X)->i32; }
        \\impl Walk for i32 { fn walk<X:Visit<i32>>(&self,x:X)->i32 { x.see(3) } }
        \\struct Mine<F>(F); impl<F:Fn()->i32> Visit<i32> for Mine<F> { fn see(&self,v:i32)->i32 { (self.0)() } }
        \\trait Take { fn take<X>(&self,x:X); } impl Take for i32 { fn take<X>(&self,x:X) {} }
        \\
    ;
    try all(&.{
        .{
            each ++ "fn f<T:Each>(x:&T)->i32 / {} { x.each(|| reads()) } " ++ entry ++ "{ f(&3) }",
            .{ .fault = "Forbidden effect io in f -> each -> <closure in f> -> reads -> read" },
        },
        .{
            each ++
                "fn f<T:Each,F:Fn()->i32>(x:&T,f:F)->i32 / {} { x.each(f) } " ++
                entry ++
                "/ {io} { f(&3,|| reads()) }",
            .{ .row = io },
        },
        .{
            each ++
                "fn f<T:Each,F:Fn()->i32>(x:&T,f:F)->i32 / {alloc} { x.each(|| grows() ^ f()) } " ++
                entry ++
                "/ {alloc,io} { f(&3,|| reads()) }",
            .{ .row = io | alloc },
        },
        .{
            each ++ "fn f<T:Walk>(x:&T)->i32 / {} { x.walk(Mine(|| reads())) } " ++ entry ++ "{ f(&3) }",
            .{ .fault = "Forbidden effect io in f -> walk -> see -> <closure in f> -> reads -> read" },
        },
        .{
            each ++
                "fn f<T:Walk,F:Fn()->i32>(x:&T,f:F)->i32 / {} { x.walk(Mine(f)) } " ++
                entry ++
                "/ {io} { f(&3,|| reads()) }",
            .{ .row = io },
        },
        .{
            each ++ "fn f<T:Take>(x:&T) / {} { x.take(Loud) } " ++ entry ++ "{ f(&3); 3 }",
            .{ .fault = "Forbidden effect io in f -> take -> <drop> -> drop -> reads -> read" },
        },
        .{
            each ++ "fn f<T:Take,X>(x:&T,y:X) / {} { x.take(y) } " ++ entry ++ "/ {io} { f(&3,Loud); 3 }",
            .{ .row = io },
        },
    });
}

test "rust.ext_effects a bound hides which method runs, and an impl that the function sees does not" {
    try all(&.{
        .{ "fn f<T:Step>(x:&T)->i32 / {} { x.step() } " ++ entry ++ "/ {io} { let x=Loud; f(&x) }", .{ .row = io } },
        .{
            "fn f<T:Step>(x:&T)->i32 / {} { x.step() } struct Q; impl Step for Q { fn step(&self)->i32 { reads() } } " ++ entry ++ "/ {} { f(&Q) }",
            .{ .fault = "Forbidden effect io in main -> f -> step -> reads -> read" },
        },
        // The body that a trait gives knows nothing of the type that has it.
        .{ entry ++ "/ {io} { let x=Loud; x.again() }", .{ .row = io } },
        .{
            "trait Own { fn own(&self)->i32 / {} { reads() } } impl Own for i32 {} " ++ entry ++ "{ 3i32.own() }",
            .{ .fault = "Forbidden effect io in own -> reads -> read" },
        },
        // Such a body is known, but a call of the method can run another.
        .{
            "trait Own { fn one(&self)->i32 / {} { self.two() } fn two(&self)->i32 { 3 } } impl Own for i32 { fn two(&self)->i32 { reads() } } " ++ entry ++ "/ {io} { 3i32.one() }",
            .{ .row = io },
        },
        .{
            "struct Q; impl Step for Q { fn step(&self)->i32 / {alloc} { reads() } } fn f<T:Step>(x:&T)->i32 / {} { x.step() } " ++ entry ++ "{ f(&Q) }",
            .{ .fault = "Forbidden effect io in step -> reads -> read" },
        },
        .{
            "trait Any { fn any(&self)->i32; } impl<T> Any for T { fn any(&self)->i32 { reads() } } fn f<T>(x:&T)->i32 / {} { x.any() } " ++ entry ++ "{ f(&3) }",
            .{ .fault = "Forbidden effect io in f -> any -> reads -> read" },
        },
        // Which impl a specialized trait has is the caller's choice where the bounds do not say it.
        .{
            "trait Any { fn any(&self)->i32; } impl<T> Any for T { default fn any(&self)->i32 { grows() } } impl<T:Step> Any for T { fn any(&self)->i32 { self.step() } } fn f<T>(x:&T)->i32 / {alloc} { x.any() } " ++ entry ++ "/ {io} { let x=Loud; f(&x) }",
            .{ .row = io },
        },
        .{
            "trait Any { fn any(&self)->i32; } impl<T> Any for T { default fn any(&self)->i32 { grows() } } impl<T:Step> Any for T { fn any(&self)->i32 { self.step() } } fn f<T>(x:&T)->i32 / {} { x.any() } " ++ entry ++ "{ f(&3) }",
            .{ .fault = "Forbidden effect alloc in f -> any -> grows -> grow" },
        },
        // Another type's impl says nothing about this one, also where nobody knows what that impl does.
        .{
            "trait Any { fn any(&self)->i32; } impl<T> Any for T { default fn any(&self)->i32 { 3 } } impl<T:Step> Any for T { fn any(&self)->i32 { let p:fn()->i32=waits; p() } } fn f<T,F:Fn()->i32>(x:&T,f:F)->i32 / {} { x.any() ^ f() } " ++ entry ++ "/ {io} { f(&3,||reads()) }",
            .{ .row = io },
        },
        // A method that the caller gave can call another method with a type of its own. Only what the program has then
        // counts.
        .{
            "trait Any { fn any(&self)->i32; } impl<T> Any for T { default fn any(&self)->i32 { 3 } } impl<T:Step> Any for T { fn any(&self)->i32 { let p:fn()->i32=waits; p() } } trait Sink { fn sink<X>(&self,x:&X)->i32; } struct Hole; impl Sink for Hole { fn sink<X>(&self,x:&X)->i32 { x.any() } } trait Pour { fn pour<S:Sink>(&self,s:&S)->i32; } impl Pour for i32 { fn pour<S:Sink>(&self,s:&S)->i32 { s.sink(self) ^ reads() } } fn f<T:Pour>(x:&T)->i32 / {} { let h=Hole; x.pour(&h) } " ++ entry ++ "/ {io} { f(&3) }",
            .{ .row = io },
        },
        // Each such impl is known, so what it does by itself is the function's. A closure of the function is too.
        .{
            "trait Any { fn any(&self)->i32; } impl<T> Any for T { default fn any(&self)->i32 { 3 } } impl Any for i32 { fn any(&self)->i32 { reads() } } fn f<T>(x:&T)->i32 / {} { x.any() } " ++ entry ++ "{ f(&3) }",
            .{ .fault = "Forbidden effect io in f -> any -> reads -> read" },
        },
        .{
            "trait Any { fn any(&self)->i32; } impl<T> Any for T { default fn any(&self)->i32 { 3 } } impl Any for i32 { fn any(&self)->i32 { reads() } } fn f<T>(x:&T)->i32 / {} { x.any() } " ++ entry ++ "/ {} { let x=3u8; f(&x) }",
            .{ .row = 0 },
        },
        .{
            "trait Any { fn any<F:Fn()->i32>(&self,f:F)->i32; } impl<T> Any for T { default fn any<F:Fn()->i32>(&self,f:F)->i32 { 3 } } impl<T:Step> Any for T { fn any<F:Fn()->i32>(&self,f:F)->i32 { f() } } fn f<T>(x:&T)->i32 / {} { x.any(||waits()) } " ++ entry ++ "{ let x=Loud; f(&x) }",
            .{ .fault = "Forbidden effect block in f -> any -> <closure in f> -> waits -> wait" },
        },
        .{
            "trait Make { type Out:Step; fn make(&self)->Self::Out; } impl Make for i32 { type Out=Loud; fn make(&self)->Loud { Loud } } fn f<T:Make>(x:&T)->i32 / {} { x.make().step() } " ++ entry ++ "/ {io} { f(&3) }",
            .{ .row = io },
        },
    });
}

test "rust.ext_effects the end of a given value is the caller's, and of the function's own value its own" {
    try all(&.{
        .{ "fn end<T>(x:T) / {} {} " ++ entry ++ "/ {io} { end(Loud); 3 }", .{ .row = io } },
        .{
            "fn end<T>(x:T) / {} {} " ++ entry ++ "/ {} { end(Loud); 3 }",
            .{ .fault = "Forbidden effect io in main -> end -> <drop> -> drop -> reads -> read" },
        },
        .{
            "struct Pair<A,B>(A,B); fn end<T>(x:T) / {} { let y=Pair(x,3); } " ++ entry ++ "/ {io} { end(Loud); 3 }",
            .{ .row = io },
        },
        .{
            "struct Pair<A,B>(A,B); fn end<T>(x:T) / {} { let y=Pair(x,Loud); } " ++ entry ++ "{ end(Loud); 3 }",
            .{ .fault = "Forbidden effect io in end -> <drop> -> <drop> -> drop -> reads -> read" },
        },
    });
}

test "rust.ext_effects a call through a pointer is given, and whoever made the pointer answers for it" {
    const p = "fn three()->i32 {3} fn f<F:Fn()->i32>(f:F,p:fn()->i32)->i32 / {given} { p() ^ f() } ";
    try all(&.{
        .{ p ++ entry ++ "/ {given,io} { f(||reads(),three) }", .{ .row = given | io } },
        .{ p ++ entry ++ "/ {given,block} { f(||3,waits) }", .{ .row = given | block } },
        .{
            p ++ entry ++ "/ {given} { f(||3,waits) }",
            .{ .fault = "Forbidden effect block in main -> waits -> wait" },
        },
        .{
            p ++ entry ++ "/ {given} { f(||3,||reads()) }",
            .{ .fault = "Forbidden effect io in main -> <closure in main> -> <closure in main> -> reads -> read" },
        },
        .{
            "fn f<F:Fn()->i32>(f:F,p:fn()->i32)->i32 / {} { p() ^ f() } " ++ entry ++ "{ f(||3,waits) }",
            .{ .fault = "Forbidden effect given in f" },
        },
        .{
            "fn f<F:Fn()->i32>(f:F,p:pure fn()->i32)->i32 / {} { p() ^ f() } fn three()->i32 {3} " ++
                entry ++
                "/ {io} { f(||reads(),three) }",
            .{ .row = io },
        },
        // The caller gave a pointer.
        .{
            "fn three()->i32 {3} " ++ entry ++ "/ {io} { let p:fn()->i32=three; call(p) }",
            .{ .fault = "Forbidden effect given in main -> call" },
        },
        // To make one that nobody calls counts too: it can go anywhere.
        .{ entry ++ "/ {} { let p:fn()->i32=reads; 3 }", .{ .fault = "Forbidden effect io in main -> reads -> read" } },
        // Which function a generic one points at can be its caller's choice.
        .{
            "trait Say { fn say()->i32; } impl Say for Loud { fn say()->i32 { reads() } } fn f<T:Say>()->fn()->i32 / {} { T::say } " ++ entry ++ "/ {io} { let p=f::<Loud>(); 3 }",
            .{ .row = io },
        },
        // A constant holds what somebody made, and has no caller to tell.
        .{
            "struct Table { run:fn()->i32 } const T:Table=Table{run:reads}; " ++ entry ++ "/ {given} { (T.run)() }",
            .{ .fault = "Forbidden effect io in main -> reads -> read" },
        },
        .{
            "struct Table { run:fn()->i32 } static T:Table=Table{run:reads}; " ++
                entry ++
                "/ {given,state} { (T.run)() }",
            .{ .fault = "Forbidden effect io in main -> reads -> read" },
        },
        // One that depends on a type parameter is read in its body: what the caller chose is still the caller's.
        .{
            tables ++
                "fn f<T:Say,F:Fn()->i32>(f:F)->i32 / {given} { (<T as Entries>::TABLE.run)() ^ f() } " ++
                entry ++ "/ {given,io} { f::<i32,_>(||reads()) }",
            .{ .row = given | io },
        },
        .{
            tables ++
                "fn f<T:Say,F:Fn()->i32>(f:F)->i32 / {given} { (<T as Entries>::TABLE.run)() ^ f() } " ++
                entry ++ "/ {given,io} { f::<Loud,_>(||3) }",
            .{ .row = given | io },
        },
        .{
            tables ++
                "fn f<T:Say,F:Fn()->i32>(f:F)->i32 / {given} { (<T as Entries>::OWN.run)() ^ f() } " ++
                entry ++ "/ {given,io} { f::<i32,_>(||3) }",
            .{ .fault = "Forbidden effect io in f -> noisy -> reads -> read" },
        },
        // Nobody made this one.
        .{
            "#[rustc_intrinsic] const unsafe(transmute) fn transmute<T,U>(x:T)->U; " ++
                entry ++
                "/ {given,state} { let p:fn()->i32=unsafe(transmute) { transmute(3u64) }; p() }",
            .{ .fault = "Forbidden effect panic in main" },
        },
        // Another view of a place that holds one makes none.
        .{
            "struct W<T>(*const T); fn three()->i32 {3} #[rustc_intrinsic] const unsafe(transmute) fn transmute<T,U>(x:T)->U; " ++ entry ++ "/ {state} { let p:fn()->i32=three; let w:W<fn()->i32>=unsafe(transmute) { transmute(&p as *const fn()->i32) }; 3 }",
            .{ .row = effect.bit(.state) },
        },
        .{
            "#[rustc_intrinsic] const unsafe(transmute) fn transmute<T,U>(x:T)->U; " ++
                entry ++
                "/ {state} { let p:*const fn()->i32=unsafe(transmute) { transmute(8u64) }; 3 }",
            .{ .row = effect.bit(.state) },
        },
        // The type of a pure pointer speaks of the whole instance.
        .{
            "struct Q; trait Say { fn say()->i32; } impl Say for Q { fn say()->i32 { reads() } } impl Say for i32 { fn say()->i32 { 3 } } fn f<T:Say>()->i32 / {} { T::say() } " ++ entry ++ "{ let p:pure fn()->i32=f::<i32>; p() }",
            .{ .row = 0 },
        },
        .{
            "struct Q; trait Say { fn say()->i32; } impl Say for Q { fn say()->i32 { reads() } } fn f<T:Say>()->i32 / {} { T::say() } " ++ entry ++ "{ let p:pure fn()->i32=f::<Q>; p() }",
            .{ .fault = "Forbidden effect io in f -> say -> reads -> read" },
        },
    });
}

const objects =
    \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized {}
    \\#[lang="coerce_unsized"] trait CoerceUnsized<T:PointeeSized> {}
    \\impl<'a,'b:'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a U> for &'b T {}
    \\impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a mut U> for &'a mut T {}
    \\trait Say { fn say(&self)->i32; fn other(&self)->i32 { 3 } }
    \\impl Say for i32 { fn say(&self)->i32 { *self } }
    \\impl Say for Loud { fn say(&self)->i32 { 3 } fn other(&self)->i32 { grows() } }
    \\struct Net; impl Say for Net { fn say(&self)->i32 { reads() } }
    \\
;

test "rust.ext_effects a call through an object is given, and whoever made the object answers for it" {
    try all(&.{
        .{
            objects ++ "fn f(x:&dyn Say)->i32 / {given} { x.say() } " ++ entry ++ "/ {given} { f(&3) }",
            .{ .row = given },
        },
        .{
            objects ++ "fn f(x:&dyn Say)->i32 / {} { x.say() } " ++ entry ++ "{ f(&3) }",
            .{ .fault = "Forbidden effect given in f" },
        },
        .{
            objects ++ "fn f(x:&dyn Say)->i32 / {given} { x.say() } " ++ entry ++ "/ {given,io} { f(&Net) }",
            .{ .row = given | io },
        },
        .{
            objects ++ "fn f(x:&dyn Say)->i32 / {given} { x.say() } " ++ entry ++ "/ {given} { f(&Net) }",
            .{ .fault = "Forbidden effect io in main -> say -> reads -> read" },
        },
        // All that it can do, called or not, and its end.
        .{
            objects ++ "fn f(x:&dyn Say) / {} {} " ++ entry ++ "/ {io,alloc} { let x=Loud; f(&x); 3 }",
            .{ .row = io | alloc },
        },
        // Without input and output it may call what it was handed, and may not make what has them.
        .{
            objects ++ "#[blaze::sans_io] fn f(x:&dyn Say)->i32 { x.say() } " ++ entry ++ "{ f(&Net) }",
            .{ .row = given | io },
        },
        .{
            objects ++
                "fn f(x:&dyn Say)->i32 { x.say() } #[blaze::sans_io] fn g()->i32 { f(&Net) } " ++
                entry ++
                "{ g() }",
            .{ .fault = "Forbidden effect io in g -> say -> reads -> read" },
        },
        // Pure is a promise to whoever moves and merges calls.
        .{
            objects ++ "#[blaze::pure] fn f(x:&dyn Say)->i32 { x.say() } " ++ entry ++ "{ f(&3) }",
            .{ .fault = "Forbidden effect given in f" },
        },
        // Made of a value whose type the caller chose.
        .{ objects ++ "fn f<T:Say>(x:&T)->&dyn Say / {} { x } " ++ entry ++ "/ {io} { f(&Net); 3 }", .{ .row = io } },
        .{
            objects ++
                "struct Own<T>(T); impl<T> Say for Own<T> { fn say(&self)->i32 { reads() } } fn f<T>(x:&Own<T>)->&dyn Say / {} { x } " ++
                entry ++
                "{ f(&Own(3)); 3 }",
            .{ .fault = "Forbidden effect io in f -> say -> reads -> read" },
        },
        // Recursion through an object goes through the place that makes it.
        .{
            objects ++
                "struct Deep; fn ask(x:&dyn Say)->i32 / {given} { x.say() } impl Say for Deep { fn say(&self)->i32 { ask(&Deep) } } " ++
                entry ++
                "{ ask(&Deep) }",
            .{ .row = given | effect.cycle },
        },
    });
}

test "rust.ext_effects a call of what was handed in stays, and two of them are two" {
    // From 0 the first call makes 1 and the second 37, so it shows if one is lost, moved to compile time or merged.
    const source = objects ++
        \\trait Put { fn put(&mut self); }
        \\struct Seen(i32);
        \\impl Put for Seen { fn put(&mut self) { self.0 = if self.0 == 0 { 1 } else if self.0 == 1 { 37 } else { 5 }; } }
        \\#[inline(never)] fn quiet(x:&mut dyn Put)->i32 { x.put(); 3 }
        \\fn step(x:&mut i32) { *x = if *x == 0 { 1 } else if *x == 1 { 37 } else { 5 }; }
        \\#[inline(never)] fn point(x:&mut i32,p:fn(&mut i32))->i32 { p(x); 3 }
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 {
        \\    let mut s=Seen(0); let a=quiet(&mut s); let b=quiet(&mut s);
        \\    let mut n=0; let c=point(&mut n,step); let d=point(&mut n,step);
        \\    if a == b && c == d && n == 37 { s.0 } else { 1 }
        \\}
    ;
    for ([_]bool{ false, true }) |optimized| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer std.debug.print("optimized {}: {s}\n", .{ optimized, out.said.fault orelse "" });
        try rust.compile.singleEdition(a, header ++ source, null, &out, .blaze);
        if (optimized) try @import("../../codegen/tests/calling.zig").optimize(a, &out.module);
        var code = try @import("../../codegen/tests/calling.zig").publish(a, &out.module);
        defer code.deinit();
        try testing.expectEqual(37, (try code.getFn(*const fn () callconv(.c) i32, out.entry))());
    }
}

test "rust.ext_effects a pointer that is a constant names its function" {
    const pick = "fn three()->i32 {3} const fn pick<T>(yes:bool)->fn()->i32 { if yes {three} else {reads} } ";
    try all(&.{
        // `core` sorts so, and a crate without input or output may sort.
        .{
            pick ++ "fn f<T>()->i32 / {} { (const { pick::<T>(true) })() } " ++ entry ++ "/ {} { f::<u8>() }",
            .{ .row = 0 },
        },
        .{
            pick ++ "fn f<T>()->i32 { (const { pick::<T>(false) })() } " ++ entry ++ "/ {} { f::<u8>() }",
            .{ .fault = "Forbidden effect io in main -> f -> reads -> read" },
        },
        // It may hold another one by then.
        .{
            pick ++
                entry ++
                "/ {io} { let mut p=const { pick::<u8>(true) }; if reads()==3 { p=const { pick::<u8>(false) }; } p() }",
            .{ .fault = "Forbidden effect given in main" },
        },
        .{
            pick ++
                entry ++
                "/ {io} { let mut p=const { pick::<u8>(true) }; let q=&mut p; *q=const { pick::<u8>(false) }; p() }",
            .{ .fault = "Forbidden effect given in main" },
        },
    });
}

test "rust.ext_effects trust is about the function's own code, not about what it was given" {
    const safe =
        "#[blaze::nopanic(trusted = \"never fails\")] fn safe<F:Fn()->i32>(f:F)->i32 / {alloc,io} { booms() ^ f() } ";
    try all(&.{
        .{ safe ++ entry ++ "/ {} { safe(||3) }", .{ .row = 0 } },
        .{ safe ++ entry ++ "/ {io} { safe(||reads()) }", .{ .row = io } },
        .{
            safe ++ entry ++ "/ {} { safe(||booms()) }",
            .{ .fault = "Forbidden effect panic in main -> safe -> <closure in main> -> booms -> boom" },
        },
        // A given method can be one that needs no call.
        .{
            "#[blaze::nopanic(trusted = \"never fails\")] fn keep<T:Duplicable+Step>(x:T)->i32 { let y=x; booms() ^ x.step() } impl Step for i32 { fn step(&self)->i32 { *self } } " ++ entry ++ "/ {} { keep(3) }",
            .{ .row = 0 },
        },
        .{
            safe ++ "fn f<F:Fn()->i32>(f:F)->i32 / {} { safe(f) } " ++ entry ++ "/ {panic} { f(||booms()) }",
            .{ .row = effect.bit(.panic) },
        },
        .{
            safe ++ "fn f<F:Fn()->i32>(f:F)->i32 / {} { safe(||booms() ^ f()) } " ++ entry ++ "/ {} { f(||3) }",
            .{ .fault = "Forbidden effect panic in main -> f -> safe -> <closure in f> -> booms -> boom" },
        },
    });
}

// Trust answers a caller's row. The optimizer reads what the code of a function does and never the row.
test "rust.ext_effects a trusted function is not folded, moved or dropped as a pure one is" {
    const t = testing;
    const calls = " #[inline(never)] fn say()->i32 { reads(); 3 } #[inline(never)] fn plain()->i32 { 3 } " ++ entry;
    for ([_]struct { S, usize }{
        .{ calls ++ "{ say(); say(); 3 }", 2 },
        .{
            "#[blaze::limit(io, state, panic, alloc, block, trusted = \"the process ends there\")]" ++
                calls ++
                "/ {diverge,unbounded} { say(); say(); 3 }",
            2,
        },
        .{ calls ++ "{ plain(); plain(); 3 }", 0 },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer std.debug.print("{s}\n  {s}\n", .{ case[0], out.said.fault orelse "" });
        try rust.compile.singleEdition(a, try mem.concat(a, u8, &.{ header, case[0] }), null, &out, .blaze);
        const view = try @import("../../codegen/native.zig").optimized(a, t.allocator, &out.module, .speed);
        var left: usize = 0;
        for (view.functions.items[out.entry].insts.items(.op)) |op| {
            left += @intFromBool(op == .call or op == .call_indirect);
        }
        try t.expectEqual(case[1], left);
    }
}

test "rust.ext_effects shortest witness crosses from a generic definition into concrete callees" {
    try expect(.{
        "fn longer()->i32 { reads() } fn choose<T>(_:&T)->i32 / {} { longer() ^ reads() } " ++
            entry ++
            "/ {io} { choose(&3) }",
        .{ .fault = "Forbidden effect io in choose -> reads -> read" },
    });
}

test "rust.effects interception forwards a user's methods through one generic function" {
    try expect(.{
        \\struct Meter<T>(T);
        \\impl<T> Meter<T> {
        \\    fn intercept<Q,R,F:FnOnce(&mut T,Q)->R>(&mut self, name:&str, q:Q, run:F)->R {
        \\        reads();
        \\        run(&mut self.0,q)
        \\    }
        \\}
        \\#[blaze::intercept(Meter)]
        \\trait Gauge {
        \\    fn sample(&mut self, offset:i32)->i32;
        \\    fn base(&mut self)->i32 { 3 }
        \\}
        \\impl Gauge for i32 { fn sample(&mut self, offset:i32)->i32 { *self ^ offset } }
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 {
        \\    let mut g=Meter(4i32);
        \\    g.base() ^ g.sample(2)
        \\}
        ,
        .{ .row = effect.bit(.io) },
    });
}
