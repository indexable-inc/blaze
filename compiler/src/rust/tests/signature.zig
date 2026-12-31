//! `T ! E`, `fail e`, the clauses after a signature and `Never`: `compiler/design/signature.md`.
const std = @import("std");
const rust = @import("../mod.zig");
const t = std.testing;
const S = []const u8;
const spelled = @import("../syntax/spelled.zig").spelled;
const programs = @import("programs.zig");

/// The library gives the parts of its type names that the language does not know.
const lib =
    \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop {} impl Copy for i32 {} impl Copy for bool {} impl<T> Copy for &T {}
    \\#[lang="freeze"] pub unsafe auto trait Freeze {}
    \\pub enum Outcome<T, E> { #[lang="Ok"] Good(T), #[lang="Err"] Bad(E) }
    \\#[lang="error_union"] pub struct Set<M: Members>(pub M::Repr); pub trait Members { type Repr; } pub enum Two<A, B> { First(A), Second(B) }
    \\impl<A, B> Members for (A, B) { type Repr = Two<A, B>; } #[lang="error_union_from"] pub trait Fits<T> { type P; }
    \\pub trait Inject<S, P> { fn inject(move x: S) -> Self; } impl<A, B> Inject<A, ()> for Set<(A, B)> { fn inject(move x: A) -> Self { Set(Two::First(move x)) } }
    \\impl<A, B> Inject<B, ((),)> for Set<(A, B)> { fn inject(move x: B) -> Self { Set(Two::Second(move x)) } }
    \\#[lang="error_union_widen"] pub fn widen<S, U>(move x: S) -> U where U: Fits<S> + Inject<S, <U as Fits<S>>::P> { <U as Inject<S, <U as Fits<S>>::P>>::inject(move x) }
    \\extern "C" { fn exit(code: i32) -> !; } #[lang="panic"] fn failed(_: &'static str) -> ! { unsafe(ffi) { exit(77) } }
    \\pub enum Choice<T> { #[lang="Some"] Has(T), #[lang="None"] Missing }
    \\pub enum Flow<B, C> { #[lang="Continue"] Go(C), #[lang="Break"] Stop(B) }
    \\#[lang="Try"] pub trait Try { type Output; type Residual; #[lang="from_output"] fn from_output(move x: Self::Output) -> Self; #[lang="branch"] fn branch(move self) -> Flow<Self::Residual, Self::Output>; }
    \\#[lang="FromResidual"] pub trait FromResidual<R> { #[lang="from_residual"] fn from_residual(move r: R) -> Self; }
    \\pub struct Failed<E>(E);
    \\impl<T, E> Try for Outcome<T, E> { type Output = T; type Residual = Failed<E>; fn from_output(move x: T) -> Self { Outcome::Good(move x) } fn branch(move self) -> Flow<Failed<E>, T> { match move self { Outcome::Good(x) => Flow::Go(move x), Outcome::Bad(e) => Flow::Stop(Failed(move e)) } } }
    \\impl<T, E> FromResidual<Failed<E>> for Outcome<T, E> { fn from_residual(move r: Failed<E>) -> Self { let Failed(e) = move r; Outcome::Bad(move e) } }
    \\#[lang="tuple_trait"] pub trait Tuple {}
    \\#[lang="fn_once"] #[rustc_paren_sugar] pub trait FnOnce<A: Tuple> { #[lang="fn_once_output"] type Output; fn call_once(move self, move args: A) -> Self::Output; }
    \\#[lang="fn_mut"] #[rustc_paren_sugar] pub trait FnMut<A: Tuple>: FnOnce<A> { fn call_mut(mut self, move args: A) -> Self::Output; } #[lang="fn"] #[rustc_paren_sugar] pub trait Fn<A: Tuple>: FnMut<A> { fn call(self, move args: A) -> Self::Output; }
    \\#[lang="panic_const_add_overflow"] fn overflow() -> ! { loop {} }
    \\pub struct Zero; pub struct Big(pub i32);
    \\
;

const Said = struct {
    /// The first reason that the source is refused for, or none.
    fn of(a: std.mem.Allocator, src: S) !?S {
        var session = try rust.session.Session.init(a, &.{});
        var product: rust.mono.Product = .{ .cfg = &.{} };
        const root = rust.compile.add(
            &session,
            try std.mem.concat(
                a,
                u8,
                &.{ try spelled(a, .blaze2027, programs.items ++ lib), spelled(a, .blaze2027, src) catch src },
            ),
            &product,
            .blaze2027,
            &.{},
        ) catch |err| {
            for (session.crates.items) |c| {
                for (c.faults()) |f| {
                    return try std.fmt.allocPrint(a, "{s} {s}", .{ f.text, product.said.fault orelse "" });
                }
            }
            return err;
        };
        var db = try session.queries(1);
        const report = try rust.check.program(a, t.allocator, &db, &.{.{ .crate = root }}, .{}, null, .types, null);
        for (report.faults) |f| {
            return try std.fmt.allocPrint(a, "{s} {s} {s} {s}", .{ f.record_hint, f.reason, f.left, f.right });
        }
        return if (report.status() == 0) null else error.Incomplete;
    }
};

/// Each source with a part of its message, or null where it is accepted.
fn table(cases: []const struct { S, ?S }) !void {
    var failed: usize = 0;
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const got: ?S = Said.of(arena.allocator(), case[0]) catch |err| @errorName(err);
        const right = if (case[1]) |want| got != null and std.mem.indexOf(u8, got.?, want) != null else got == null;
        if (right) continue;
        failed += 1;
        std.debug.print("row failed: {s}\n  expected {?s}\n  got {?s}\n", .{ case[0], case[1], got });
    }
    try t.expectEqual(0, failed);
}

fn runs(src: S, expected: i32) !void {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    return programs.expectProgramIn(
        .blaze2027,
        try spelled(a, .blaze2027, programs.items ++ lib),
        try spelled(a, .blaze2027, src),
        expected,
    );
}

test "rust.signature a value and its errors are one type wherever a type stands" {
    try table(&.{
        .{ "fn f(x: Outcome<i32, Zero>) -> &(i32 ! Zero) { &x }", null },
        .{ "fn f(move x: i32 ! Zero) -> Outcome<i32, Zero> { x }", null },
        .{ "struct Kept { last: i32 ! Zero } fn f(move k: Kept) -> Outcome<i32, Zero> { k.last }", null },
        .{ "fn f() { let x: i32 ! Zero = Outcome::Good(1); }", null },
        .{ "fn f(run: fn(i32) -> i32 ! Zero) -> Outcome<i32, Zero> { run(1) }", null },
        .{ "fn f(run: fn() ! Zero) -> Outcome<(), Zero> { run() }", null },
        .{ "type Answer = i32 ! Zero; fn f() -> Answer { Outcome::Good(1) }", null },
        .{ "fn f() -> i32 ! Zero | Big { 1 } fn g() -> Outcome<i32, Big | Zero> { f() }", null },
        .{ "fn f() ! Zero {} fn g() -> Outcome<(), Zero> { f() }", null },
        // The name in scope says nothing.
        .{ "struct Result<T, E>(T, E); fn f() -> i32 ! Zero { 1 } fn g() -> Outcome<i32, Zero> { f() }", null },
        .{ "struct Result<T, E>(T, E); fn f() -> i32 ! Zero { 1 } fn g() -> Result<i32, Zero> { f() }", "" },
        .{ "fn f(move x: i32 ! Zero) -> Outcome<i32, Big> { x }", "" },
        .{ "fn f() -> i32 ! {}", "the type of the error follows `!`" },
        .{ "fn f() -> i32 ! Zero ! Big { 1 }", "a type has one `!`" },
        .{ "fn f() -> (i32 ! Zero) ! Big { fail Big(1) }", null },
        .{ "fn f() -> ! Zero { fail Zero() }", "write `-> Never ! E`" },
        .{ "fn f() -> ! { loop {} }", null },
    });
}

test "rust.signature a type with `?` may have no value" {
    try table(&.{
        .{ "fn f(x: Choice<i32>) -> &(i32?) { &x }", null },
        .{ "fn f(x: i32) -> i32? { Choice::Has(x) }", null },
        .{ "fn f(xs: &[i32]) -> (&i32)? { Choice::Missing } fn g(x: &i32) -> Choice<&i32> { Choice::Missing }", null },
        .{ "struct Kept { last: i32? } fn f(move k: Kept) -> Choice<i32> { k.last }", null },
        .{ "fn f() { let x: i32?? = Choice::Has(Choice::Missing); }", null },
        // The `?` is part of the value, and the errors come after it.
        .{
            "fn f(x: i32) -> i32? ! Zero { if x == 0 { fail Zero() } Choice::Has(x) } fn g() -> Outcome<Choice<i32>, Zero> { f(1) }",
            null,
        },
        .{ "fn f(run: fn(i32) -> i32?) -> Choice<i32> { run(1) }", null },
        .{ "fn f<F: Fn(i32) -> i32? ! Zero>(run: F) -> Outcome<Choice<i32>, Zero> { run(1) }", null },
        .{ "fn f(run: impl Fn(i32) -> i32 ! Zero) -> Outcome<i32, Zero> { run(1) }", null },
        .{ "struct Option<T>(T); fn f() -> i32? { Choice::Has(1) } fn g() -> Choice<i32> { f() }", null },
        .{ "struct Option<T>(T); fn f() -> i32? { Choice::Has(1) } fn g() -> Option<i32> { f() }", "" },
        .{ "fn f() -> i32? { 1 }", "" },
        .{ "fn f(x: &i32?) {}", "write `(&T)?` for a reference that may be missing" },
        .{ "fn f(x: impl Copy?) {}", "in parentheses" },
        // The `?` after a cast is not part of its type.
        .{ "fn f<T: ?Sized>(x: &T) {}", null },
    });
}

test "rust.signature a range is a condition on a parameter or an answer" {
    try table(&.{
        // The value travels as its integer, so it needs no conversion on either side.
        .{ "fn pct(x: 0..100) -> 0..100 { x } fn f() -> usize { let a: usize = pct(99); a }", null },
        .{ "fn low(x: -5..5) -> i32 { x } fn f() -> i32 { low(-5) }", null },
        .{ "fn small(x: u8 is 1..=9) -> u8 { x } fn f() -> u8 { small(9) }", null },
        .{ "fn f(x: i32 is ..=9) -> i32 { x } fn g() -> i32 { f(-100) }", null },
        .{ "const MOST: u8 = 9; fn f(x: u8 is 1..=MOST) -> u8 { x }", null },
        .{ "const MOST: u8 = 9; fn f(x: u8 is const { MOST - 8 }..=const { MOST + 5 }) -> u8 { x }", null },
        .{ "fn f<const N: usize>(x: 0..const { N * 2 }) -> usize { x } fn g() -> usize { f::<4>(7) }", null },
        .{ "fn f(x: 0..const { true }) -> usize { x }", "" },
        .{
            "fn f(x: usize) -> 0..9 ! Zero { if x > 8 { fail Zero() } x } fn g() -> Outcome<usize, Zero> { f(1) }",
            null,
        },
        .{ "struct Door(i32); impl Door { fn at(self, x: 0..9, result: 0..9) -> 0..9 { x } }", null },
        .{ "fn f(x: u8 is 0..300) -> u8 { x }", "" },
        .{ "trait Get { fn get(self, x: 0..9); }", "a range in a signature needs a function body" },
        .{ "fn f(_: 0..9) {}", "a parameter whose type is a range needs a name" },
        .{ "fn f(x: 0..9 | Zero) {}", "a range cannot be one of several types" },
        .{ "fn f() -> 0..9? { Choice::Missing }", "a range cannot stand before `?` yet" },
    });
}

test "rust.signature `else` handles some errors and `?` passes the rest" {
    const two = "fn two(x: i32) -> i32 ! Zero | Big { if x == 0 { fail Zero() } if x > 9 { fail Big(x) } x } ";
    try table(&.{
        .{ two ++ "fn f(x: i32) -> i32 ! Big { two(x) else { Zero() => 7 }? }", null },
        .{ two ++ "fn f(x: i32) -> i32 { two(x) else { Zero() => 7, Big(n) => n } }", null },
        .{ two ++ "fn f(x: i32) -> i32 { two(x) else { _ => 7 } }", null },
        .{ two ++ "fn f(x: i32) -> i32 ! Zero | Big { two(x) else { Big(n) if n > 20 => n }? }", null },
        // An arm is a value of the same type, or leaves.
        .{ two ++ "fn f(x: i32) -> i32 ! Big { let y = two(x) else { Zero() => return 3 }?; y + 1 }", null },
        .{ two ++ "fn f(x: i32) -> i32 { let Outcome::Good(y) = two(x) else { return 3 }; y }", null },
        .{ two ++ "fn f(x: i32) -> i32 ! Zero { two(x) else { Zero() => 7 }? }", "" },
        .{ two ++ "fn f(x: i32) -> i32 ! Big { two(x) else { Zero() => true }? }", "" },
        .{ two ++ "fn f(x: i32) -> i32 { two(x) else { Zero() => 7 } }", "" },
    });
    const told =
        "fn told(move r: i32 ! Big) -> i32 { match r { Outcome::Good(v) => v, Outcome::Bad(Big(n)) => 100 + n } } ";
    try runs(
        two ++
            told ++
            "fn some(x: i32) -> i32 ! Big { two(x) else { Zero() => 7 }? } fn f() -> i32 { told(some(0)) + told(some(2)) + told(some(11)) }",
        7 + 2 + 111,
    );
    try runs(
        two ++
            "fn f() -> i32 { let g = |x: i32| -> i32 { two(x) else { Zero() => 7, Big(n) => n } }; g(0) + g(3) + g(20) }",
        30,
    );
}

test "rust.signature an exit gives the value and `fail` an error" {
    try table(&.{
        .{ "fn f(x: i32) -> i32 ! Zero { if x == 0 { fail Zero() } x }", null },
        .{ "fn f(x: i32) ! Zero { if x == 0 { return } fail Zero() }", null },
        .{ "fn f(x: i32) -> Never ! Big { fail Big(x) }", null },
        .{ "fn f<T, E>(move x: T ! E) -> T ! E { x? }", null },
        .{ "fn f() -> i32 ! Zero { Outcome::Bad(Zero()) }", "write `fail e` to return an error" },
        .{ "fn f() -> i32 ! Zero { return Outcome::Bad(Zero()) }", "write `fail e` to return an error" },
        .{
            "fn f(b: bool) -> i32 ! Zero { if b { Outcome::Bad(Zero()) } else { 1 } }",
            "write `fail e` to return an error",
        },
        .{ "fn f() -> i32 ! Zero { Outcome::Good(1) }", "write `x`, not `Ok(x)`" },
        .{ "fn f() -> i32 ! Zero { fail Big(1) }", "" },
        .{ "fn f() -> i32 { fail Zero() }", "" },
        // A written type that is not `T ! E` keeps its exits.
        .{ "fn f() -> Outcome<i32, Zero> { Outcome::Bad(Zero()) }", null },
        // `fail` is a name wherever one can stand.
        .{ "fn fail(x: i32) -> i32 { x } fn f() -> i32 { fail(1) }", null },
        .{ "fn f(fail: i32) -> i32 { let y = fail; if fail == y { fail } else { fail + 1 } }", null },
        .{
            "struct Has { fail: i32 } impl Has { fn fail(self) -> i32 { self.fail } } fn f(h: Has) -> i32 { h.fail() }",
            null,
        },
        .{ "mod fail { pub fn now() -> i32 { 1 } } fn f() -> i32 { fail::now() }", null },
    });
}

test "rust.signature exits run" {
    const code =
        " fn code(move x: i32 ! Big) -> i32 { match x { Outcome::Good(v) => v, Outcome::Bad(Big(n)) => 200 + n } }";
    try runs(
        "fn half(x: i32) -> i32 ! Big { if x > 50 { fail Big(x) } if x == 9 { return 4 } x & 3 } fn f() -> i32 { code(half(51)) + code(half(9)) + code(half(10)) }" ++ code,
        251 + 4 + 2,
    );
    // `?` passes the error on, and a closure is a function of its own.
    try runs(
        "fn one(x: i32) -> i32 ! Zero { if x == 0 { fail Zero() } x } fn two(x: i32) -> i32 ! Zero { let y = one(x)?; let same = |z: i32| -> i32 { return z + 1 }; same(y) } fn read(move r: i32 ! Zero) -> i32 { match r { Outcome::Good(v) => v, Outcome::Bad(_) => 70 } } fn f() -> i32 { read(two(0)) + read(two(2)) }",
        73,
    );
    try runs(
        "fn f() -> i32 { let pick = |x: i32| -> i32 ! Zero { if x == 0 { fail Zero() } x }; let a = match pick(0) { Outcome::Good(v) => v, Outcome::Bad(_) => 5 }; let b = match pick(6) { Outcome::Good(v) => v, Outcome::Bad(_) => 50 }; a + b }",
        11,
    );
    // A bare `return` and the end of the body succeed, in a method too.
    try runs(
        "struct Door(i32); impl Door { fn open(self) ! Big { if self.0 == 1 { return } if self.0 == 2 { fail Big(8) } } } fn told(move r: () ! Big) -> i32 { match r { Outcome::Good(_) => 1, Outcome::Bad(Big(n)) => n } } fn f() -> i32 { told(Door(1).open()) + told(Door(2).open()) + told(Door(3).open()) }",
        10,
    );
    // The same through a type parameter, in a trait and in a `const fn`.
    try runs(
        "trait Get { fn get(self) -> i32 ! Zero; } impl Get for bool { fn get(self) -> i32 ! Zero { if self { 3 } else { fail Zero() } } } const fn wrap(x: i32) -> i32 ! Zero { x } fn all<G: Get>(g: G) -> i32 ! Zero { g.get()? + wrap(4)? } fn f() -> i32 { match all(true) { Outcome::Good(v) => v, Outcome::Bad(_) => 0 } }",
        7,
    );
}

test "rust.signature clauses stand in one order" {
    const order = "the parts of a signature stand in this order";
    try table(&.{
        .{
            "fn f(x: i32) -> i32 never panic, alloc may block requires x > 0 requires x < 9 ensures result > 0 { x }",
            null,
        },
        .{ "fn f<T>(x: &T) where T: Copy never alloc {}", null },
        .{ "fn f(x: i32) -> i32 ! Zero | Big never alloc { x }", null },
        .{ "fn f() never alloc {}", null },
        .{ "trait Get { fn get(self) -> i32 never panic, alloc; }", null },
        .{ "fn f() may block never alloc {}", order },
        .{ "fn f(x: i32) -> i32 ensures result > 0 requires x > 0 { x }", order },
        .{ "fn f<T>(x: &T) never alloc where T: Copy {}", order },
        .{ "fn f() never alloc never panic {}", "write one `never` with every effect" },
        .{ "fn f() never alloc, alloc {}", "an effect may appear only once" },
        .{ "fn f() never sleep {}", "name effects" },
        .{ "fn f() never {}", "name an effect after `never` or `may`" },
        .{ "trait Get { fn get(self) -> i32 ensures result > 0; }", "need a function body" },
        .{ "fn f(x: i32) requires x > 0, x < 9 {}", "one condition follows each" },
        .{ "fn f(x: i32) requires {}", "a condition follows" },
        // The words stay names.
        .{
            "fn never(may: i32) -> i32 { let requires = may; let ensures = requires; ensures } fn f(result: i32) -> i32 { never(result) }",
            null,
        },
    });
}

test "rust.signature a clause limits effects as the attribute does" {
    for ([_][2]S{
        .{ "#[blaze::limit(alloc)] fn outer()->i32", "fn outer() -> i32 never alloc" },
        .{ "#[blaze::limit(alloc, io)] fn outer()->i32", "fn outer() -> i32 never alloc, io" },
    }) |pair| {
        for (pair) |head| {
            var arena = std.heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var out: rust.mono.Product = .{};
            const src = try std.mem.concat(
                a,
                u8,
                &.{
                    programs.items,
                    "unsafe extern \"C\" { fn leaf()->i32; } ",
                    head,
                    " { unsafe(ffi) { leaf() } } #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { outer() }",
                },
            );
            errdefer std.debug.print("{s}: {?s}\n", .{ head, out.said.fault });
            try t.expectError(error.EffectViolation, rust.compile.singleEdition(a, src, null, &out, .blaze2027));
            try t.expectEqualStrings("Forbidden effect alloc in outer -> leaf (limit at entry.rs:7)", out.said.fault.?);
        }
    }
}

test "rust.signature conditions speak of the answer by its name" {
    try table(&.{
        .{ "fn f(x: i32) -> i32 ensures result == x { x }", null },
        .{ "fn f(x: i32) -> i32 ! Zero ensures result == x { x }", null },
        .{ "fn f(x: i32) -> i32 ! Zero ensures result == x { if x == 0 { fail Zero() } x }", null },
        .{
            "fn f(x: i32) -> i32 ! Zero ensures result ^ x == 0 { if x == 0 { fail Zero() } x }",
            "inputs tried, so the program checks it at every exit",
        },
        .{ "struct Pair { left: i32 } fn f() -> Pair ensures result.left == 1 { Pair { left: 1 } }", null },
        .{
            "struct P { day: u32 } fn f(day: u32) -> P ! Zero never panic, block ensures result.day == day { P { day: day } }",
            null,
        },
        .{
            "struct P { a: i32, b: i32 } fn f(x: i32) -> P ensures result.b == x && result.a == 2 { P { b: x, a: 2 } }",
            null,
        },
        .{
            "struct P { a: i32, b: i32 } fn f(x: i32) -> P ensures result.b == x { P { b: 1, a: x } }",
            "postcondition fails for f(0)",
        },
        .{
            "struct P { day: i32 } fn f(x: i32) -> P ! Zero ensures result.day == x { P { day: 1 } }",
            "postcondition fails for f(0)",
        },
        .{
            "struct P { day: i32 } fn f(x: i32) -> P ensures result.day == x { let y = x; P { day: y } }",
            "not proved",
        },
        .{ "type P(day: u32, tag: u8 = 3) fn f(day: u32) -> P ensures result.day == day { P(day:day) }", "not proved" },
        .{
            "type Dir<T>(T) type Log(day:u32) fn f(day:u32)->Log ! Zero using d:Dir<u32> never panic, block ensures result.day == day { Log(day:day) }",
            null,
        },
        .{
            "type Dir<T>(T) type Log(day:u32) fn f(day:u32)->Log ! Zero using d:Dir<u32> ensures result.day == day { Log(day:42) }",
            "not proved",
        },
        .{ "fn f(result: i32) -> i32 ensures result > 0 { 1 }", "give the parameter `result` another name" },
        .{ "fn f(x: i32) -> i32 requires result > 0 { x }", "result" },
        .{ "fn f(x: i32) -> i32 ensures result { x }", "" },
        .{ "fn f(x: i32) -> i32 requires x { x }", "" },
    });
}

test "rust.signature `Never` is the type without values" {
    try table(&.{
        .{ "fn f() -> Never { loop {} } fn g() -> i32 { f() }", null },
        .{ "fn f() -> i32 ! Never { 1 }", null },
        .{ "struct Never(i32); fn f() -> Never { Never(1) }", null },
        .{ "fn f() -> Never { 1 }", "" },
    });
    try t.expectError(error.NameFault, @import("solve.zig").checkIn(.rust2024, "fn f() -> Never { loop {} }"));
    try t.expectError(error.NameFault, @import("solve.zig").checkIn(.rust2024, "fn f() never alloc { }"));
}

test "rust.signature `before` keeps what holds on entry" {
    const once = "`before(..)` is what holds on entry already";
    const later = "`before(..)` reads what holds when the function starts";
    try table(&.{
        .{ "fn f(x: i32) -> i32 ensures result == before(x) { x }", null },
        .{ "fn f(x: i32) -> i32 ensures before(x) <= result && result <= before(x) { x }", null },
        // The word is the condition's own, and elsewhere a name.
        .{ "fn before(x: i32) -> i32 { x } fn f() -> i32 { before(1) }", null },
        .{ "fn f(x: i32) -> i32 ensures result == before(before(x)) { x }", once },
        .{ "fn f(x: i32) -> i32 ensures result == before(result) { x }", later },
        .{ "fn f(x: i32) -> i32 ensures (match x { y => before(y) == result }) { x }", later },
        .{ "fn f(x: i32) -> i32 ensures result == before() { x }", "takes the expression to read on entry" },
        .{ "fn f(x: i32) -> i32 ensures result == before(x, 1) { x }", "takes one expression" },
        .{ "fn f(x: i32) -> i32 requires before(x) == 1 { x }", "before" },
        .{ "fn f(x: i32) -> i32 ensures result == before(true) { x }", "mismatched_types" },
    });
    const list = "type List(n: i32) impl List { fn len(self) -> i32 { self.n } fn push(mut self) { self.n = 4; } } ";
    // The list is changed in between, and lent the whole time.
    try runs(
        list ++
            "fn add(mut v: List) ensures v.len() == before(v.len()) + 1 { v.push() } fn f() -> i32 { let mut v = List(n: 3); add(mut v); v.n }",
        4,
    );
    try runs(
        list ++
            "fn add(mut v: List) -> i32 ! Zero ensures result == before(v.len()) { let n = v.n; v.push(); if n == 0 { fail Zero() } n } fn f() -> i32 { let mut v = List(n: 9); match add(mut v) { Outcome::Good(n) => n + v.n, Outcome::Bad(_) => 0 } }",
        13,
    );
}
