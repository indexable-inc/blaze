//! What changes the digest of a function and what does not: `mono/code_digest.zig`.
const std = @import("std");
const mono = @import("../mono/mod.zig");
const compile = @import("../compile.zig");
const programs = @import("programs.zig");
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

const header = mono.closure_fixture[0..mem.find(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
    \\impl Duplicable for bool {}
    \\impl Duplicable for u32 {}
    \\impl<T: PointeeSized> Duplicable for &T {}
    \\#[lang="unsize"] pub trait Unsize<T: PointeeSized>: PointeeSized {}
    \\#[lang="coerce_unsized"] pub trait CoerceUnsized<T: PointeeSized>: Sized {}
    \\impl<'a, 'b: 'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a U> for &'b T {}
    \\#[lang="dispatch_from_dyn"] pub trait DispatchFromDyn<T>: Sized {}
    \\impl<'a, T: PointeeSized + Unsize<U>, U: PointeeSized> DispatchFromDyn<&'a U> for &'a T {}
    \\#[lang="drop"] pub trait Dispose { fn drop(&mut self); }
    \\#[lang="drop_glue"] fn drop_glue<T: PointeeSized>(_: &mut T) {}
    \\#[lang="panic_bounds_check"] fn bounds(i: usize, n: usize) -> ! { loop {} }
    \\#[rustc_intrinsic] pub const unsafe fn transmute<T, U>(x: T) -> U;
    \\#[rustc_intrinsic] const fn blaze_code_digest<F>() -> [u8; 32];
    \\const fn digest<F: Duplicable>(_: F) -> [u64; 4] { unsafe { transmute(blaze_code_digest::<F>()) } }
    \\fn equal(a: [u64; 4], b: [u64; 4]) -> bool { a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3] }
    \\
;

const Pair = struct {
    what: []const u8,
    one: []const u8,
    two: []const u8,
};

fn expectPairs(pairs: []const Pair, same: bool) !void {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var failed = false;
    for (pairs) |pair| {
        const source = try std.fmt.allocPrint(arena.allocator(),
            \\mod one {{ use super::*; {s}
            \\}}
            \\mod two {{ use super::*; {s}
            \\}}
            \\fn f() -> i32 {{ if equal(const {{ digest(one::go) }}, const {{ digest(two::go) }}) {{ 1 }} else {{ 2 }} }}
            \\
        , .{ pair.one, pair.two });
        programs.expectProgram(header, source, if (same) 1 else 2) catch |err| {
            debug.print("{s}: {t}\n", .{ pair.what, err });
            failed = true;
        };
    }
    try testing.expect(!failed);
}

test "rust.digest what changes no meaning changes no digest" {
    try expectPairs(&.{
        .{
            .what = "comments, space and the names of locals",
            .one = "pub fn go(n: i32) -> i32 { let double = n + n; double * 3 }",
            .two =
            \\/// Three times the double.
            \\pub fn go(given: i32) -> i32 {
            \\
            \\    // First the double.
            \\    let twice = given + given; /* then */ twice * 3
            \\}
            ,
        },
        .{
            .what = "another module, another order and other names of what it uses",
            .one = "struct Pair { a: i32, b: i32 } fn sum(p: Pair) -> i32 { p.a + p.b } pub fn go(n: i32) -> i32 { sum(Pair { a: n, b: 4 }) }",
            .two = "pub fn go(n: i32) -> i32 { inner::total(inner::Two { x: n, y: 4 }) } mod inner { use super::super::*; pub fn total(p: Two) -> i32 { p.x + p.y } pub struct Two { pub x: i32, pub y: i32 } }",
        },
        .{
            .what = "code that nothing reaches",
            .one = "fn other() -> i32 { 1 } pub fn go() -> i32 { 5 }",
            .two = "fn other() -> i32 { 2 } pub fn go() -> i32 { 5 }",
        },
        .{
            .what = "a constant written otherwise",
            .one = "const N: i32 = 7; const T: [i32; 2] = [7, 1]; pub fn go(i: usize) -> i32 { N + T[i] }",
            .two = "const fn seven() -> i32 { 3 + 4 } const N: i32 = seven(); const T: [i32; 2] = [N, 1]; pub fn go(i: usize) -> i32 { N + T[i] }",
        },
        .{
            .what = "an instance and the function that it is",
            .one = "fn id<T>(x: T) -> T { x } pub fn go(n: i32) -> i32 { id::<i32>(n) }",
            .two = "fn id(x: i32) -> i32 { x } pub fn go(n: i32) -> i32 { id(n) }",
        },
        .{
            .what = "the names of functions that call each other",
            .one = "fn odd(n: i32) -> bool { if n == 0 { false } else { go(n - 1) } } pub fn go(n: i32) -> bool { if n == 0 { true } else { odd(n - 1) } }",
            .two = "pub fn go(n: i32) -> bool { if n == 0 { true } else { b(n - 1) } } fn b(n: i32) -> bool { if n == 0 { false } else { go(n - 1) } }",
        },
        .{
            .what = "a method of a trait with another name",
            .one = "trait Get { fn get(&self) -> i32; } impl Get for i32 { fn get(&self) -> i32 { *self } } fn read<T: Get>(x: &T) -> i32 { x.get() } pub fn go(n: i32) -> i32 { read(&n) }",
            .two = "trait Read { fn read(&self) -> i32; } impl Read for i32 { fn read(&self) -> i32 { *self } } fn take<U: Read>(x: &U) -> i32 { x.read() } pub fn go(n: i32) -> i32 { take(&n) }",
        },
        .{
            .what = "code that asks for its own digest",
            .one = "fn b(n: i32) -> bool { equal(digest(go), [1, 2, 3, 4]) } pub fn go(n: i32) -> bool { b(n) }",
            .two = "fn other(m: i32) -> bool { equal(digest(go), [1, 2, 3, 4]) } pub fn go(m: i32) -> bool { other(m) }",
        },
    }, true);
}

test "rust.digest a change in anything that is reached changes the digest" {
    try expectPairs(&.{
        .{ .what = "a literal", .one = "pub fn go() -> i32 { 5 }", .two = "pub fn go() -> i32 { 6 }" },
        .{
            .what = "an operation two calls away",
            .one = "fn b(n: i32) -> i32 { n + 2 } fn a(n: i32) -> i32 { b(n) } pub fn go(n: i32) -> i32 { a(n) }",
            .two = "fn b(n: i32) -> i32 { n * 2 } fn a(n: i32) -> i32 { b(n) } pub fn go(n: i32) -> i32 { a(n) }",
        },
        .{
            .what = "a type",
            .one = "pub fn go(n: i32) -> bool { n < 4 }",
            .two = "pub fn go(n: u32) -> bool { n < 4 }",
        },
        .{
            .what = "an entry of a table",
            .one = "const T: [i32; 3] = [1, 2, 3]; pub fn go(i: usize) -> i32 { T[i] }",
            .two = "const T: [i32; 3] = [1, 2, 4]; pub fn go(i: usize) -> i32 { T[i] }",
        },
        .{
            .what = "what a static points at",
            .one = "static N: i32 = 1; static T: &i32 = &N; pub fn go() -> i32 { *T }",
            .two = "static N: i32 = 2; static T: &i32 = &N; pub fn go() -> i32 { *T }",
        },
        .{
            .what = "a const argument",
            .one = "fn n<const N: i32>() -> i32 { N } pub fn go() -> i32 { n::<1>() }",
            .two = "fn n<const N: i32>() -> i32 { N } pub fn go() -> i32 { n::<2>() }",
        },
        .{
            .what = "the type argument, whose impl is another one",
            .one = "trait Get { fn get() -> i32; } impl Get for i32 { fn get() -> i32 { 1 } } impl Get for bool { fn get() -> i32 { 2 } } fn read<T: Get>() -> i32 { T::get() } pub fn go() -> i32 { read::<i32>() }",
            .two = "trait Get { fn get() -> i32; } impl Get for i32 { fn get() -> i32 { 1 } } impl Get for bool { fn get() -> i32 { 2 } } fn read<T: Get>() -> i32 { T::get() } pub fn go() -> i32 { read::<bool>() }",
        },
        .{
            .what = "the other one of two functions that call each other",
            .one = "fn odd(n: i32) -> bool { if n == 0 { false } else { go(n - 1) } } pub fn go(n: i32) -> bool { if n == 0 { true } else { odd(n - 1) } }",
            .two = "fn odd(n: i32) -> bool { if n == 0 { false } else { go(n - 3) } } pub fn go(n: i32) -> bool { if n == 0 { true } else { odd(n - 1) } }",
        },
        .{
            .what = "who is called again",
            .one = "fn a(n: i32) -> i32 { b(n) } fn b(n: i32) -> i32 { if n == 0 { 1 } else { a(n - 1) } } pub fn go(n: i32) -> i32 { a(n) }",
            .two = "fn a(n: i32) -> i32 { b(n) } fn b(n: i32) -> i32 { if n == 0 { 1 } else { b(n - 1) } } pub fn go(n: i32) -> i32 { a(n) }",
        },
        .{
            .what = "the body of a closure that is handed on",
            .one = "fn on<F: Fn(i32) -> i32>(f: F) -> i32 { f(1) } pub fn go(n: i32) -> i32 { on(move |x: i32| x + n) }",
            .two = "fn on<F: Fn(i32) -> i32>(f: F) -> i32 { f(1) } pub fn go(n: i32) -> i32 { on(move |x: i32| x - n) }",
        },
        .{
            .what = "a destructor",
            .one = "struct Bomb(i32); impl Dispose for Bomb { fn drop(&mut self) { self.0 = 1; } } pub fn go() { let b = Bomb(3); }",
            .two = "struct Bomb(i32); impl Dispose for Bomb { fn drop(&mut self) { self.0 = 2; } } pub fn go() { let b = Bomb(3); }",
        },
        .{
            .what = "the digest that it asks for",
            .one = "fn b() -> i32 { 1 } pub fn go() -> [u64; 4] { digest(b) }",
            .two = "fn b() -> i32 { 2 } pub fn go() -> [u64; 4] { digest(b) }",
        },
        .{
            .what = "the value of a variant",
            .one = "#[repr(i32)] enum E { A = 1, B = 2 } pub fn go(x: bool) -> i32 { (if x { E::A } else { E::B }) as i32 }",
            .two = "#[repr(i32)] enum E { A = 1, B = 3 } pub fn go(x: bool) -> i32 { (if x { E::A } else { E::B }) as i32 }",
        },
        .{
            .what = "a function whose pointer is called",
            .one = "fn a(n: i32) -> i32 { n + 1 } pub fn go(n: i32) -> i32 { let f: fn(i32) -> i32 = a; f(n) }",
            .two = "fn a(n: i32) -> i32 { n + 2 } pub fn go(n: i32) -> i32 { let f: fn(i32) -> i32 = a; f(n) }",
        },
        .{
            .what = "a function in a table",
            .one = "fn a(n: i32) -> i32 { n + 1 } fn b(n: i32) -> i32 { n } const T: [fn(i32) -> i32; 2] = [b, a]; pub fn go(n: i32) -> i32 { T[1](n) }",
            .two = "fn a(n: i32) -> i32 { n + 2 } fn b(n: i32) -> i32 { n } const T: [fn(i32) -> i32; 2] = [b, a]; pub fn go(n: i32) -> i32 { T[1](n) }",
        },
        .{
            .what = "a method behind an object",
            .one = "trait Get { fn get(&self) -> i32; } impl Get for i32 { fn get(&self) -> i32 { *self + 1 } } fn read(x: &dyn Get) -> i32 { x.get() } pub fn go(n: i32) -> i32 { read(&n) }",
            .two = "trait Get { fn get(&self) -> i32; } impl Get for i32 { fn get(&self) -> i32 { *self + 2 } } fn read(x: &dyn Get) -> i32 { x.get() } pub fn go(n: i32) -> i32 { read(&n) }",
        },
        .{
            .what = "which method of an object",
            .one = "trait Get { fn a(&self) -> i32; fn b(&self) -> i32; } impl Get for i32 { fn a(&self) -> i32 { 1 } fn b(&self) -> i32 { 2 } } fn read(x: &dyn Get) -> i32 { x.a() } pub fn go(n: i32) -> i32 { read(&n) }",
            .two = "trait Get { fn a(&self) -> i32; fn b(&self) -> i32; } impl Get for i32 { fn a(&self) -> i32 { 1 } fn b(&self) -> i32 { 2 } } fn read(x: &dyn Get) -> i32 { x.b() } pub fn go(n: i32) -> i32 { read(&n) }",
        },
    }, false);
}

test "rust.digest code that is not known is refused at its place" {
    const cases = [_]struct { source: []const u8, err: anyerror = error.UnknownCode, says: []const []const u8 }{
        .{
            .source = "fn on(g: fn(i32) -> i32) -> i32 { g(1) }\npub fn go(g: fn(i32) -> i32) -> i32 { on(g) }",
            .says = &.{ "`entry::one::on` calls a function pointer", "an argument can bring one", "entry.rs:2:35" },
        },
        .{
            .source = "pub trait Get { fn get(&self) -> i32; }\npub fn go(x: &dyn Get) -> i32 { x.get() }",
            .says = &.{
                "`entry::one::go` calls a method of a trait object",
                "an argument can bring one",
                "entry.rs:3:35",
            },
        },
        .{
            .source = "pub struct Job { run: fn() -> i32 } pub fn go(x: &Job) -> i32 { (x.run)() }",
            .says = &.{ "calls a function pointer", "an argument can bring one" },
        },
        .{
            .source = "pub fn go(n: usize) -> i32 { let g: fn() -> i32 = unsafe { transmute(n) }; g() }",
            .says = &.{ "calls a function pointer", "a transmute makes one of a number" },
        },
        .{
            .source = "struct Job { run: fn() -> i32 } pub fn go(n: usize) -> i32 { let g: Job = unsafe { transmute(n) }; (g.run)() }",
            .says = &.{ "calls a function pointer", "a transmute makes one of a number" },
        },
        .{
            .source = "static mut HOOK: fn() -> i32 = one; fn one() -> i32 { 1 } pub fn go() -> i32 { unsafe { HOOK() } }",
            .says = &.{ "calls a function pointer", "what writes to a static can put one there" },
        },
        .{
            .source = "unsafe extern \"C\" { fn outside() -> i32; } pub fn go() -> i32 { unsafe { outside() } }",
            .says = &.{ "`entry::one::go` calls the foreign function `outside`", "entry.rs:2:" },
        },
        // The constant would have itself in it.
        .{
            .source = "const OWN: [u64; 4] = digest(go); pub fn go() -> bool { equal(OWN, OWN) }",
            .err = error.ConstantCycle,
            .says = &.{},
        },
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lines = mem.count(u8, header, "\n");
    var failed = false;
    for (cases) |case| {
        const source = try mem.concat(
            a,
            u8,
            &.{
                header,
                "mod one { use super::*;\n",
                case.source,
                "\n}\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { const D: [u64; 4] = digest(one::go); if D[0] == 0 { 1 } else { 0 } }",
            },
        );
        var product: mono.Product = .{};
        const got: anyerror!void = compile.single(a, source, null, &product);
        const said = product.said.fault orelse "nothing";
        if (got) |_| {
            debug.print("not refused: {s}\n", .{case.source});
            failed = true;
        } else |err| if (err != case.err) {
            debug.print("{s}\n  {t}: {s}\n", .{ case.source, err, said });
            failed = true;
        } else for (case.says) |part| {
            // The header stands before each of them.
            const wanted = if (mem.startsWith(u8, part, "entry.rs:"))
                try std.fmt.allocPrint(a, "entry.rs:{d}{s}", .{
                    lines + try std.fmt.parseInt(usize, part["entry.rs:".len..][0..1], 10),
                    part["entry.rs:".len + 1 ..],
                })
            else
                part;
            if (mem.find(u8, said, wanted) != null) continue;
            debug.print("{s}\n  {t}: {s}\n  has no \"{s}\"\n", .{ case.source, err, said, wanted });
            failed = true;
        }
    }
    try testing.expect(!failed);
}

test "rust.digest names the call of this crate that leads to code that is not known" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const public = try mem.replaceOwned(u8, a, header, "\nconst fn digest", "\npub const fn digest");
    const dep = try mem.concat(
        a,
        u8,
        &.{ public, "pub fn on(f: fn() -> i32) -> i32 { inner(f) } fn inner(f: fn() -> i32) -> i32 { f() }" },
    );
    const source =
        "#![feature(no_core)] #![no_core] #![no_main]\nfn go(f: fn() -> i32) -> i32 { dep::on(f) }\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { const D: [u64; 4] = dep::digest(go); if D[0] == 0 { 1 } else { 0 } }";
    var s = try @import("../session.zig").Session.init(a, &.{});
    var product: mono.Product = .{};
    errdefer debug.print("{?s}\n", .{product.said.fault});
    const below = try compile.add(&s, dep, &product, .rust2024, &.{});
    try testing.expectError(
        error.UnknownCode,
        compile.onTop(a, &s, source, null, &product, .rust2024, &.{.{ .name = "dep", .crate = below }}),
    );
    try testing.expect(mem.find(u8, product.said.fault.?, "a call in `entry::go`, at entry.rs:2:") != null);
    try testing.expect(mem.find(
        u8,
        product.said.fault.?,
        "leads to `entry::inner`, which calls a function pointer",
    ) != null);
}

test "rust.digest is one number on every target" {
    const source = header ++
        \\trait Get { fn get(&self) -> i32; }
        \\impl Get for i32 { fn get(&self) -> i32 { *self + 1 } }
        \\struct Bomb(i32);
        \\impl Dispose for Bomb { fn drop(&mut self) { self.0 = 1; } }
        \\const T: [i32; 3] = [1, 2, 3];
        \\fn on<F: Fn(i32) -> i32>(f: F) -> i32 { f(1) }
        \\fn work(n: i32, i: usize) -> i32 { let b = Bomb(n); let x: &dyn Get = &b.0; on(move |k: i32| k + n) + x.get() + T[i] }
        \\static D: [u64; 4] = digest(work);
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { let d = &D; if d[0] == 0 { 1 } else { 0 } }
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var first: ?[]const u8 = null;
    for ([_]struct { @FieldType(mono.Product, "target"), []const u8 }{
        .{ .aapcs64, "linux" },
        .{ .sysv, "linux" },
        .{ .win64, "windows" },
    }) |target| {
        var product: mono.Product = .{ .target = target[0], .cfg = &.{.{ .key = "target_os", .value = target[1] }} };
        errdefer debug.print("{s}: {?s}\n", .{ target[1], product.said.fault });
        try compile.single(a, source, null, &product);
        const data = try mem.concat(a, u8, &.{ product.module.rodata.items, product.module.globals.items });
        try testing.expect(data.len >= 32);
        if (first) |known| try testing.expectEqualSlices(u8, known, data) else first = data;
    }
}
