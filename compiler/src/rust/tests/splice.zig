//! docs/plan/design/quoted-code.md
const std = @import("std");
const mono = @import("../mono/mod.zig");
const compile = @import("../compile.zig");
const programs = @import("programs.zig");

const header = mono.closure_fixture[0..std.mem.find(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
    \\impl Duplicable for bool {}
    \\impl Duplicable for f64 {}
    \\#[lang="drop"] trait Dispose {}
    \\#[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\#[lang="blaze_program"] pub trait Program { type Words; const TEXT: &'static str; }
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
