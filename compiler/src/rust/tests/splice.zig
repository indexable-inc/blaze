//! compiler/src/rust/flow/quoted-code.md
const std = @import("std");
const mono = @import("../mono/mod.zig");
const compile = @import("../compile.zig");
const programs = @import("programs.zig");
const mem = std.mem;
const testing = std.testing;

const header = mono.closure_fixture[0..mem.find(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
    \\impl Duplicable for bool {}
    \\impl Duplicable for f64 {}
    \\#[lang="drop"] trait Dispose {}
    \\#[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\pub trait Program { type Words; const TEXT: &'static str; }
    \\#[rustc_intrinsic] const fn blaze_code_of<F>() -> &'static str;
    \\#[rustc_intrinsic] fn blaze_code_run<F, P: Program, A, R>(f: &F, args: A) -> R;
    \\
;

test "rust.code splice round trips generic calls and both capture modes" {
    try programs.expectProgram(header,
        \\struct Original<F>(F);
        \\impl<F> Program for Original<F> {
        \\    type Words = ();
        \\    const TEXT: &'static str = blaze_code_of::<F>();
        \\}
        \\fn replay<F>(f: &F, n: i32) -> i32 {
        \\    blaze_code_run::<F,Original<F>,_,i32>(f, (n,))
        \\}
        \\fn id<T>(x: T) -> T { x }
        \\fn plus(x: &i32, n: i32) -> i32 { *x + n }
        \\fn f() -> i32 {
        \\    let n = 13i32;
        \\    let a = |x: i32| plus(&x, id(n));
        \\    let b = move |x: i32| x - n;
        \\    if replay(&a, 5) != a(5) || replay(&b, 32) != b(32) { return 0; }
        \\    replay(&a, 5) + replay(&b, 32)
        \\}
    , 37);
}

test "rust.code splice swaps calls, projects a filter on another row and folds a constant" {
    try programs.expectProgram(header,
        \\struct Row { live: bool, size: i32 }
        \\struct Small { size: i32 }
        \\#[lang="panic_const_div_by_zero"] fn zero() -> ! { loop {} }
        \\#[lang="panic_const_div_overflow"] fn overflow() -> ! { loop {} }
        \\fn big(n: i32) -> bool { 100 / n > 1 }
        \\fn valid(n: i32) -> bool { n != 0 }
        \\struct Swap;
        \\impl Program for Swap {
        \\    type Words = ();
        \\    const TEXT: &'static str = r#"(code 2 1 (and (call 1 "entry::valid" () (arg 0)) (call 0 "entry::big" (panic) (arg 0))))"#;
        \\}
        \\struct Project;
        \\impl Program for Project {
        \\    type Words = ();
        \\    const TEXT: &'static str = r#"(code 2 1 (gt (field (arg 0) "size" 0) (int 10 i32)))"#;
        \\}
        \\fn f() -> i32 {
        \\    let p = |x: i32| big(x) && valid(x);
        \\    if blaze_code_run::<_,Swap,_,bool>(&p, (0,)) { return 1; }
        \\    if !blaze_code_run::<_,Swap,_,bool>(&p, (5,)) { return 2; }
        \\    let q = |x: &Row| x.live && x.size > 2 * 5;
        \\    if blaze_code_run::<_,Project,_,bool>(&q, (&Small { size: 10 },)) { return 3; }
        \\    if blaze_code_run::<_,Project,_,bool>(&q, (&Small { size: 11 },)) { 37 } else { 4 }
        \\}
    , 37);
}

test "rust.code splice a derivative names cos by its function item type" {
    try programs.expectProgram(header,
        \\struct Derivative<W>(W);
        \\impl<W> Program for Derivative<W> {
        \\    type Words = (W,);
        \\    const TEXT: &'static str = "(code 2 1 (word 0 (arg 0)))";
        \\}
        \\fn derivative<F,W>(f: &F, _: W, x: f64) -> f64 {
        \\    blaze_code_run::<F,Derivative<W>,_,f64>(f, (x,))
        \\}
        \\// Taylor polynomials near zero.
        \\fn sin(x: f64) -> f64 { x - x*x*x/6.0 }
        \\fn cos(x: f64) -> f64 { 1.0 - x*x/2.0 }
        \\fn f() -> i32 {
        \\    let g = |x: f64| sin(x);
        \\    if derivative(&g, cos, 0.0) != 1.0 { return 1; }
        \\    if derivative(&g, |x: f64| cos(x), 0.5) != 0.875 { return 2; }
        \\    37
        \\}
    , 37);
}

test "rust.code splice charges panic to its function, and the closure and even unused words to whoever gave them" {
    const effect = @import("../effect.zig");
    const source = header ++
        \\unsafe extern "C" {
        \\    fn read() -> i32 / {io};
        \\    fn wait() -> i32 / {block};
        \\}
        \\fn word() -> i32 { unsafe(ffi) { wait() } }
        \\struct Plan<W>(W);
        \\impl<W> Program for Plan<W> {
        \\    type Words = (W,);
        \\    const TEXT: &'static str = "(code 2 0 (int 1 i32))";
        \\}
        \\fn use_plan<F,W>(f: &F, _: W) -> i32 / {panic} { blaze_code_run::<F,Plan<W>,_,i32>(f, ()) }
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 / {panic, io, block} {
        \\    use_plan(&|| unsafe(ffi) { read() }, word)
        \\}
    ;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var out: mono.Product = .{};
    errdefer std.debug.print("fault {?s}\n", .{out.said.fault});
    try compile.singleEdition(arena.allocator(), source, null, &out, .blaze);
    try testing.expectEqual(effect.bit(.io) | effect.bit(.block) | effect.bit(.panic), out.effects[out.entry]);
}

// A bar marks the byte in TEXT where the splice must fail.
fn reject(marked: []const u8, result: []const u8, words: []const u8) !void {
    const pos = mem.findScalar(u8, marked, '|').?;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source = try mem.concat(a, u8, &.{
        header,
        \\struct Row { size: i32 }
        \\fn id(x: i32) -> i32 { x }
        \\struct Plan;
        \\impl Program for Plan {
        \\    type Words =
        ,
        words,
        \\;
        \\    const TEXT: &'static str = r#"
        ,
        marked[0..pos],
        marked[pos + 1 ..],
        \\"#;
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
        \\    let n = 2i32;
        \\    let f = |r: &Row| id(r.size) + n;
        \\    let value = blaze_code_run::<_,Plan,_,
        ,
        result,
        \\>(&f, (Row { size: 3 },));
        \\    0
        \\}
    });
    var out: mono.Product = .{};
    const got = if (compile.single(a, source, null, &out)) |_|
        "accepted"
    else |err|
        out.said.fault orelse @errorName(err);
    const expected = try std.fmt.allocPrint(a, "bad_code at byte {d}: ", .{pos});
    errdefer std.debug.print("{s}: expected {s}reason, got {s}\n", .{ marked, expected, got });
    try testing.expect(mem.startsWith(u8, got, expected) and got.len > expected.len);
}

test "rust.code splice refuses invalid text and forged identities at their byte" {
    var rows: programs.Rows = .{};
    for ([_][]const u8{
        "(code |1 1 (int 3 i32))",
        "(code 2 |2 (int 3 i32))",
        "(code 2 1 (int 3 i32))|x",
        "(code 2 1 (int 3 i32)|",
        "(code 2 1 " ++
            @as([1005]u8, @bitCast(@as([201][5]u8, @splat("(neg ".*)))) ++
            "|(int 0 i32)" ++
            @as([202]u8, @splat(')')),
        "(code 2 1 |(opaque \"statements\" (panic)))",
        "(code 2 1 |(deref (arg 0)))",
        "(code 2 1 |(unknown 3))",
        "(code 2 1 |(int 128 i8))",
        "(code 2 1 |(int -1 u32))",
        "(code 2 1 |(int 1 bool))",
        "(code 2 1 |(int 1 xyz))",
        "(code 2 1 |(float \"1\" i32))",
        "(code 2 1 |(float \"?\" f32))",
        "(code 2 1 |(char 55296))",
        "(code 2 1 |(bool yes))",
        "(code 2 1 (str \"\\|z\"))",
        "(code 2 1 (str \"\\u{|110000}\"))",
        "(code 2 1 |(neg (int 1 u32)))",
        "(code 2 1 |(not (float \"1\" f32)))",
        "(code 2 1 |(add (int 1 i32) (int 1 u32)))",
        "(code 2 1 |(add (bool true) (bool true)))",
        "(code 2 1 (if |(int 1 i32) (int 0 i32) (int 1 i32)))",
        "(code 2 1 (if (bool true) (int 0 i32) |(bool true)))",
        "(code 2 1 |(arg 1))",
        "(code 2 1 |(bool true))",
        "(code 2 1 |(field (arg 0) \"size\" 1))",
        "(code 2 1 |(field (arg 0) \"other\" 0))",
        "(code 2 1 |(capture 1 0 ref \"i32\"))",
        "(code 2 1 |(capture 0 1 ref \"i32\"))",
        "(code 2 1 |(capture 0 0 val \"i32\"))",
        "(code 2 1 |(capture 0 0 ref \"u32\"))",
        "(code 2 1 |(call 1 \"entry::id\" () (int 3 i32)))",
        "(code 2 1 |(call 0 \"entry::other\" () (int 3 i32)))",
        "(code 2 1 |(call 0 \"entry::id\" ()))",
        "(code 2 1 |(call 0 \"entry::id\" () (int 1 i32) (int 2 i32)))",
        "(code 2 1 (call 0 \"entry::id\" () |(bool true)))",
        "(code 2 1 (call 0 \"entry::id\" (panic |panic) (int 3 i32)))",
        "(code 2 1 (call 0 \"entry::id\" (|bogus) (int 3 i32)))",
        "(code 2 1 (call 0 \"entry::id\" (alloc |panic) (int 3 i32)))",
        "(code 2 1 |(word 0))",
    }) |marked| rows.check(reject(marked, "i32", "()"));
    rows.check(reject("(code 2 1 |(arg 0))", "Row", "()"));
    rows.check(reject("(code 2 1 |(word 0))", "i32", "(i32,)"));
    try rows.end();
}
