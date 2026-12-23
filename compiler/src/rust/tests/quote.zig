//! docs/plan/design/quoted-code.md
const std = @import("std");
const mono = @import("../mono/mod.zig");
const programs = @import("programs.zig");

const header = mono.closure_fixture[0..std.mem.find(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
    \\impl Duplicable for bool {}
    \\#[lang="drop"] trait Dispose {}
    \\#[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\#[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->! { loop {} }
    \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
    \\#[rustc_intrinsic] const fn blaze_code_of<F>() -> &'static str;
    \\fn code<F>(_: &F) -> &'static str { blaze_code_of::<F>() }
    \\struct Text { at: *const [u8;128], len: usize }
    \\fn same(got: &str, want: &str) -> bool {
    \\    let a: Text = unsafe { transmute(got) };
    \\    let b: Text = unsafe { transmute(want) };
    \\    let mut ok = a.len == b.len && a.len <= 128;
    \\    let mut i = 0;
    \\    while ok && i < a.len {
    \\        ok = unsafe { (*a.at)[i] == (*b.at)[i] };
    \\        i += 1;
    \\    }
    \\    ok
    \\}
    \\
;

test "rust.code blaze_code_of names typed expressions and trait calls" {
    try programs.expectProgram(header,
        \\struct Row { size: u64, a: i32 }
        \\impl Row { fn matches(&self, s: &str) -> bool { true } }
        \\#[lang="partial_ord"] trait PartialOrd<R = Self> { fn gt(&self, rhs: &R) -> bool; }
        \\impl PartialOrd for Row { fn gt(&self, rhs: &Row) -> bool { false } }
        \\const LIMIT: i32 = 42;
        \\fn f() -> i32 {
        \\    if !same(code(&|r: &Row| r.size > 10000), r#"(code 1 1 (gt (field (arg 0) "size" 0) (int 10000 u64)))"#) { return 1; }
        \\    if !same(code(&|r: &Row| -r.a), r#"(code 1 1 (neg (field (arg 0) "a" 1)))"#) { return 2; }
        \\    if !same(code(&|r: bool| !r && true || false), "(code 1 1 (or (and (not (arg 0)) (bool true)) (bool false)))") { return 3; }
        \\    if !same(code(&|r: &Row| r.matches(".rs\n\"\\")), r#"(code 1 1 (call "entry::Row::matches" (arg 0) (str ".rs\n\"\\")))"#) { return 4; }
        \\    if !same(code(&|r: Row, s: Row| r > s), r#"(code 1 2 (call "entry::PartialOrd::gt" (arg 0) (arg 1)))"#) { return 5; }
        \\    if !same(code(&|r: bool| if r { LIMIT } else { 0 }), "(code 1 1 (if (arg 0) (int 42 i32) (int 0 i32)))") { return 6; }
        \\    if !same(code(&|r: i32| { let a = r; a }), r#"(code 1 1 (opaque "statements"))"#) { return 7; }
        \\    if !same(code(&f), r#"(code 1 0 (opaque "not a closure"))"#) { return 8; }
        \\    if !same(code(&|r: i32| r + -3), "(code 1 1 (add (arg 0) (int -3 i32)))") { return 9; }
        \\    let row = Row { size: 1, a: 2 };
        \\    if !same(code(&|r: i32| r + row.a), r#"(code 1 1 (add (arg 0) (capture 0 0 ref "&i32")))"#) { return 10; }
        \\    37
        \\}
    , 37);
}

test "rust.code blaze_code_of follows nested closures and substitutes owner arguments" {
    try programs.expectProgram(header,
        \\fn generic<T>(x: T) -> &'static str { code(&move |r: bool| x) }
        \\fn f() -> i32 {
        \\    let n = 4i32;
        \\    if !same(code(&|r: i32| r > n), r#"(code 1 1 (gt (arg 0) (capture 0 0 ref "&i32")))"#) { return 1; }
        \\    if !same(generic(4i32), r#"(code 1 1 (capture 0 0 val "i32"))"#) { return 2; }
        \\    if !same(generic(true), r#"(code 1 1 (capture 0 0 val "bool"))"#) { return 3; }
        \\    let outer = |n: i32| code(&move |r: i32| r + n);
        \\    if !same(outer(1), r#"(code 1 1 (add (arg 0) (capture 0 0 val "i32")))"#) { return 4; }
        \\    let m = 7i32;
        \\    if !same(code(&move |r: i32| r + n + m), r#"(code 1 1 (add (add (arg 0) (capture 0 0 val "i32")) (capture 1 4 val "i32")))"#) { return 5; }
        \\    37
        \\}
    , 37);
}
