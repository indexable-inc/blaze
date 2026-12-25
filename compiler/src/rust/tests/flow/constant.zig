const std = @import("std");
const t = std.testing;
const rust = @import("../../mod.zig");

const items =
    \\ #[lang="pointee_sized"] #[rustc_coinductive] trait PointeeSized {} #[lang="meta_sized"] #[rustc_coinductive] trait MetaSized: PointeeSized {} #[lang="sized"] #[rustc_coinductive] trait Sized: MetaSized {}
    \\ #[lang="copy"] trait Copy {} impl<T: PointeeSized> Copy for &T {}
    \\ #[lang="unsize"] trait Unsize<T: PointeeSized>: PointeeSized {} #[lang="coerce_unsized"] trait CoerceUnsized<T> {} impl<'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a mut U> for &'a mut T {}
    \\ #[lang="freeze"] unsafe auto trait Freeze {} #[lang="unsafe_cell"] struct Cell<T> { v: T } impl<T> !Freeze for Cell<T> {}
    \\ #[lang="drop"] const trait Drop { fn drop(&mut self); } #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="destruct"] const trait Destruct: PointeeSized {}
    \\ enum Option<T> { None, Some(T) } struct D; impl Drop for D { fn drop(&mut self) {} } struct S(D); struct K; const impl Drop for K { fn drop(&mut self) {} }
    \\ const N: Option<D> = Option::None; const M: Option<D> = Option::Some(D); const E: Option<Cell<u8>> = Option::None; const H: Cell<u8> = Cell { v: 1 };
    \\ const fn keep<T>(x: T) -> T { x }
    \\ struct Holds<T>(T); impl<T> Drop for Holds<T> { fn drop(&mut self) {} } const fn see<T>(_: &T) {} const fn change<T>(_: &mut T) {} const fn forget<T>(_x: T) {}
;

threadlocal var source: []const u8 = "";

fn read(_: std.mem.Allocator, path: []const u8) error{NoFile}![]const u8 {
    return if (std.mem.eql(u8, path, "constant.rs")) source else error.NoFile;
}

// rustc's answers, with `std::cell::Cell` and the real `Option`.
test "rust.flow a constant runs no destructor of its own and keeps no borrow that can change" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const seconds = &@import("../../flow/check/loans.zig").seconds;
    const before = seconds.load(.monotonic);
    var failed: usize = 0;
    for ([_]struct { []const u8, u16 }{
        .{ "const fn f(_x: D) {}", 493 },
        .{ "fn f(_x: D) {}", 0 },
        .{ "const fn f(x: D) -> D { x }", 0 },
        .{ "const fn f<T>(_x: T) {}", 493 },
        .{ "#![feature(const_destruct)] const fn f<T>(_x: T) {}", 493 },
        .{ "#![feature(const_destruct)] const fn f<T: [const] Destruct>(_x: T) {}", 0 },
        .{ "const fn f<T: [const] Destruct>(_x: T) {}", 493 },
        .{ "const fn f<T: Copy>(_x: T) {}", 0 },
        .{ "const fn f(_x: K) {}", 493 },
        .{ "#![feature(const_destruct)] const fn f(_x: K) {}", 0 },
        // A type that owns more of itself.
        .{
            "#![feature(const_destruct)] const fn f(_x: R) {} #[lang=\"owned_box\"] struct Box<T: PointeeSized>(*const T); const impl<T: PointeeSized> Drop for Box<T> { fn drop(&mut self) {} } struct R(Option<Box<R>>);",
            493,
        },
        .{
            "const fn f(_x: R) {} #[lang=\"owned_box\"] struct Box<T: PointeeSized>(*const T); const impl<T: PointeeSized> Drop for Box<T> { fn drop(&mut self) {} } struct R(Option<Box<R>>);",
            493,
        },
        .{
            "const fn f(x: R) -> R { x } #[lang=\"owned_box\"] struct Box<T: PointeeSized>(*const T); const impl<T: PointeeSized> Drop for Box<T> { fn drop(&mut self) {} } struct R(Option<Box<R>>);",
            0,
        },
        .{
            "#![feature(const_destruct)] const fn f() { let _x = O; } const O: Option<R> = Option::None; #[lang=\"owned_box\"] struct Box<T: PointeeSized>(*const T); const impl<T: PointeeSized> Drop for Box<T> { fn drop(&mut self) {} } struct R(Option<Box<R>>);",
            0,
        },
        .{
            "#![feature(const_destruct)] const fn f() { let _x = O; } const O: R = R(Option::None); #[lang=\"owned_box\"] struct Box<T: PointeeSized>(*const T); const impl<T: PointeeSized> Drop for Box<T> { fn drop(&mut self) {} } struct R(Option<Box<R>>);",
            0,
        },
        .{ "const fn f() { let _x: Option<D> = Option::None; }", 0 },
        .{ "const fn f() { let mut _x: Option<D> = Option::None; _x = Option::Some(D); }", 493 },
        .{ "const fn f() { let _x = N; }", 0 },
        .{ "const fn f() { let _x = M; }", 493 },
        .{ "const fn f() { let _x = keep(N); }", 493 },
        .{ "const fn f(x: S) -> D { x.0 }", 493 },
        .{ "const fn f(x: (D, u8)) -> u8 { x.1 }", 493 },
        .{
            "#![feature(const_precise_live_drops, const_destruct)] const fn f<T>(x: Option<T>) -> T { match x { Option::Some(v) => v, Option::None => loop {} } }",
            0,
        },
        .{
            "#![feature(const_precise_live_drops, const_destruct)] const fn f(x: Option<D>) -> Option<D> { match x { Option::Some(v) => Option::Some(v), Option::None => Option::None } }",
            0,
        },
        .{
            "#![feature(const_precise_live_drops, const_destruct)] const fn f<T>(x: Option<Option<T>>) -> Option<T> { match x { Option::Some(Option::Some(v)) => Option::Some(v), Option::Some(Option::None) => Option::None, Option::None => Option::None } }",
            0,
        },
        .{
            "#![feature(const_precise_live_drops, const_destruct)] const fn f(x: Option<D>) -> bool { match x { Option::Some(_) => true, Option::None => false } }",
            493,
        },
        .{
            "#![feature(const_precise_live_drops, const_destruct)] const fn f<T>(x: (Option<T>, T)) -> Option<T> { match x.0 { Option::Some(v) => Option::Some(v), Option::None => Option::None } }",
            493,
        },
        .{
            "#![feature(const_precise_live_drops, const_destruct)] const fn f<T>(mut x: Option<T>, y: Option<T>) -> u8 { match x { Option::Some(v) => { x = y; loop {} } Option::None => { x = y; 1 } } }",
            493,
        },
        .{
            "#![feature(const_precise_live_drops, const_destruct, staged_api)] #[rustc_const_unstable(feature = \"x\", issue = \"1\")] const fn f<T>(x: Option<T>) -> T { match x { Option::Some(v) => v, Option::None => loop {} } }",
            0,
        },
        .{
            "#![feature(const_precise_live_drops, const_destruct, staged_api)] #[rustc_const_stable(feature = \"x\", since = \"1.0.0\")] const fn f<T>(x: Option<T>) -> T { match x { Option::Some(v) => v, Option::None => loop {} } }",
            493,
        },
        .{
            "#![feature(const_precise_live_drops, const_destruct, staged_api)] #[rustc_const_stable(feature = \"x\", since = \"1.0.0\")] #[rustc_allow_const_fn_unstable(other, const_precise_live_drops)] const fn f<T>(x: Option<T>) -> T { match x { Option::Some(v) => v, Option::None => loop {} } }",
            0,
        },
        .{
            "const fn f<K>(e: Option<&mut K>) -> bool { match e { Option::Some(_) => true, Option::None => false } }",
            0,
        },
        .{
            "const fn f<K>(e: Option<(&mut K, u8)>) -> u8 { match e { Option::Some((_, n)) => n, Option::None => 0 } }",
            0,
        },
        .{
            "const fn f<K>(e: Option<(u8, K)>) -> u8 { match e { Option::Some((n, _)) => n, Option::None => 0 } }",
            493,
        },
        .{ "const fn f<T>(x: Holds<T>) { see(&x.0); forget(x); }", 0 },
        .{ "const fn f<T>(mut x: T) -> T { change(&mut x); x }", 0 },
        .{ "const fn f(mut x: S) -> S { change(&mut x); let y = x; y }", 0 },
        .{ "const fn f(mut x: S, c: bool) -> S { if c { change(&mut x) } else { change(&mut x) } x }", 0 },
        // rustc refuses this one: see `untested` in ladder/reject.zig.
        .{ "const fn f(mut x: S, c: bool) -> S { if c { let _r = &mut x; } x }", 0 },
        .{ "const fn f(mut x: S) { change(&mut x); }", 493 },
        .{ "const fn f(mut x: S) -> S { let _r = &mut x; x }", 493 },
        .{ "const fn f(mut x: (S, u8)) -> (S, u8) { let _r = &mut x.1; x }", 0 },
        .{ "const fn f<T>(x: Holds<T>) -> Holds<T> { let _r = &x.0; x }", 493 },
        .{ "const F: u8 = { let _d = D; 1 };", 493 },
        .{ "static F: u8 = (D, 3u8).1;", 493 },
        .{ "const F: &Cell<u8> = &Cell { v: 1 };", 492 },
        .{ "const F: &Option<Cell<u8>> = &Option::None;", 0 },
        .{ "const F: &Option<Cell<u8>> = &E;", 0 },
        .{ "const F: &Cell<u8> = &H;", 492 },
        .{ "const F: u8 = { let c = Cell { v: 1u8 }; let r = &c; 2 };", 0 },
        .{ "const F: &mut u8 = &mut 1;", 764 },
        .{ "const F: &mut [u8; 0] = &mut [];", 764 },
        .{ "const F: &mut [u8] = &mut [];", 764 },
        .{ "const F: &mut [u8] = { let x: &mut [u8; 0] = &mut []; x };", 0 },
        .{ "static mut F: &mut [u8] = &mut [];", 0 },
        .{ "static mut F: &mut u8 = &mut 1;", 764 },
        .{ "static mut F: &mut [u8] = &mut [1, 2];", 0 },
        .{ "const F: u8 = { let mut x = 1; let r = &mut x; *r = 2; x };", 0 },
        // A table owes the lifetimes that it names or lends, also where it stands in a promoted constant.
        .{ "static F: &[(u8, &[u8])] = &[(1, &[2, 3]), (4, &[5])];", 0 },
        .{ "static F: [P<&'static [u8]>; 2] = [P(&[1], &2), P(&[2, 3], &4)]; struct P<T>(T, &'static u8);", 0 },
        .{ "const F: &[&'static u8] = &[&1, { let x = 2; &x }];", 597 },
        .{ "const F: &[for<'a> fn(&'a u8) -> &'static u8] = &[g]; fn g<'a>(x: &'a u8) -> &'a u8 { x }", 308 },
        .{ "fn f<'a>(_x: &'a u8) -> &'static [&'static u8] { const { &[&1, &2] } }", 0 },
        .{ "fn f<'a>() -> &'static [Option<&'static u8>] { &[Option::None::<&'a u8>] }", 1 },
        .{
            "fn f<'a>() -> &'static [&'static u8] { &[Sam::<'a>::X] } struct Sam<'a>(&'a u8); impl<'a> Sam<'a> { const X: &'a u8 = &1; }",
            1,
        },
        .{ "fn f<'a>() -> &'static [Wr<'static>] { &[Wr::<'a> { v: &1 }] } struct Wr<'a> { v: &'a u8 }", 1 },
        .{
            "fn f<'a>() -> &'static [&'static u8] { &[&Sam::<'a>::X] } struct Sam<'a>(&'a u8); impl Sam<'static> { const X: u8 = 1; }",
            1,
        },
        .{
            "fn f<'a>() -> &'static [u8] { &[Sam::<'a>::X] } struct Sam<'a>(&'a u8); impl Sam<'static> { const X: u8 = 1; }",
            1,
        },
        .{
            "fn f<'a>() -> &'static [u8] { &[<&'a u8 as Q>::X] } trait Q { const X: u8; } impl Q for &'static u8 { const X: u8 = 1; }",
            1,
        },
    }) |row| {
        const symbols = try a.create(rust.names.Symbols);
        try symbols.init(a);
        const global = try a.create(@import("../../types/ty.zig").Global);
        try global.init(a);
        source = try std.mem.concat(a, u8, &.{ row[0], items });
        const names = try a.create(rust.names.Crate);
        names.* = try rust.names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "constant",
            .file = "constant.rs",
            .read = read,
            .edition = .rust2024,
        });
        try t.expectEqual(0, names.faults().len);
        var db = try rust.items.Database(rust.names.Crate).init(
            a,
            symbols,
            global,
            &.{names},
            &.{names.rows.len},
            1,
            &rust.mono.above,
        );
        var q = db.worker(a, 0);
        try q.buildIndex();
        const got: anyerror!u16 = switch ((try @import("../../flow/stored.zig").graph(
            &q,
            names.children(names.table.root)[0],
            false,
        )).*) {
            .family => 0,
            .fault => |f| @backingInt(f.code),
            .refused => |r| r.err,
        };
        if (got) |code| {
            if (code == row[1]) continue;
        } else |_| {}
        failed += 1;
        std.debug.print("row failed: expected {d}, got {any}: {s}\n", .{ row[1], got, row[0] });
    }
    if (failed != 0) return error.RowsFailed;
    // The shortcut for a table was taken, and the full check agreed with it.
    try t.expect(seconds.load(.monotonic) > before + 1);
}
