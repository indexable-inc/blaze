//! compiler/src/rust/flow/quoted-code.md
const std = @import("std");
const mono = @import("../mono/mod.zig");
const programs = @import("programs.zig");

pub const header = mono.closure_fixture[0..std.mem.find(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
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
        \\    if !same(code(&|r: &Row| r.size > 10000), r#"(code 2 1 (gt (field (arg 0) "size" 0) (int 10000 u64)))"#) { return 1; }
        \\    if !same(code(&|r: &Row| -r.a), r#"(code 2 1 (neg (field (arg 0) "a" 1)))"#) { return 2; }
        \\    if !same(code(&|r: bool| !r && true || false), "(code 2 1 (or (and (not (arg 0)) (bool true)) (bool false)))") { return 3; }
        \\    if !same(code(&|r: &Row| r.matches(".rs\n\"\\")), r#"(code 2 1 (call 0 "entry::Row::matches" () (arg 0) (str ".rs\n\"\\")))"#) { return 4; }
        \\    if !same(code(&|r: Row, s: Row| r > s), r#"(code 2 2 (call 0 "entry::PartialOrd::gt" () (arg 0) (arg 1)))"#) { return 5; }
        \\    if !same(code(&|r: bool| if r { LIMIT } else { 0 }), "(code 2 1 (if (arg 0) (int 42 i32) (int 0 i32)))") { return 6; }
        \\    if !same(code(&|r: i32| { let a = r; a }), r#"(code 2 1 (opaque "statements" ()))"#) { return 7; }
        \\    if !same(code(&f), r#"(code 2 0 (opaque "not a closure" (panic alloc block diverge io suspend positions unbounded state)))"#) { return 8; }
        \\    if !same(code(&|r: i32| r + -3), "(code 2 1 (add (arg 0) (int -3 i32)))") { return 9; }
        \\    let row = Row { size: 1, a: 2 };
        \\    if !same(code(&|r: i32| r + row.a), r#"(code 2 1 (add (arg 0) (capture 0 0 ref "i32")))"#) { return 10; }
        \\    37
        \\}
    , 37);
}

test "rust.code blaze_code_of follows nested closures and substitutes owner arguments" {
    try programs.expectProgram(header,
        \\fn generic<T>(x: T) -> &'static str { code(&move |r: bool| x) }
        \\fn f() -> i32 {
        \\    let n = 4i32;
        \\    if !same(code(&|r: i32| r > n), r#"(code 2 1 (gt (arg 0) (capture 0 0 ref "i32")))"#) { return 1; }
        \\    if !same(generic(4i32), r#"(code 2 1 (capture 0 0 val "i32"))"#) { return 2; }
        \\    if !same(generic(true), r#"(code 2 1 (capture 0 0 val "bool"))"#) { return 3; }
        \\    let outer = |n: i32| code(&move |r: i32| r + n);
        \\    if !same(outer(1), r#"(code 2 1 (add (arg 0) (capture 0 0 val "i32")))"#) { return 4; }
        \\    let m = 7i32;
        \\    if !same(code(&move |r: i32| r + n + m), r#"(code 2 1 (add (add (arg 0) (capture 0 0 val "i32")) (capture 1 4 val "i32")))"#) { return 5; }
        \\    37
        \\}
    , 37);
}

test "rust.code blaze_code_of numbers calls in text order and joins opaque effects" {
    try programs.expectProgram(header,
        \\fn id(x: i32) -> i32 { x }
        \\fn recur(x: i32) -> i32 { if x == 0 { 0 } else { recur(x) } }
        \\fn f() -> i32 {
        \\    if !same(code(&|x: i32| id(recur(x)) == id(x)), r#"(code 2 1 (eq (call 0 "entry::id" () (call 1 "entry::recur" (diverge unbounded) (arg 0))) (call 2 "entry::id" () (arg 0))))"#) { return 1; }
        \\    if !same(code(&|x: i32| { let y = 1 / x; recur(y) }), r#"(code 2 1 (opaque "statements" (panic diverge unbounded)))"#) { return 2; }
        \\    if !same(code(&|p: fn() -> i32| p()), r#"(code 2 1 (opaque "indirect call" (panic alloc block diverge io suspend positions unbounded state)))"#) { return 3; }
        \\    if !same(code(&|x: i32| recur(x) == { let y = 1 / x; y }), r#"(code 2 1 (eq (call 0 "entry::recur" (diverge unbounded) (arg 0)) (opaque "statements" (panic))))"#) { return 4; }
        \\    37
        \\}
    , 37);
}

test "rust.code blaze_code_of infers the row of each generic instance" {
    try programs.expectProgram(header,
        \\trait Read { fn read(&self) -> i32; }
        \\struct Plain(i32);
        \\struct Ratio(i32);
        \\impl Read for Plain { fn read(&self) -> i32 { self.0 } }
        \\impl Read for Ratio { fn read(&self) -> i32 { 1 / self.0 } }
        \\fn get<T: Read>(x: &T) -> i32 { x.read() }
        \\fn f() -> i32 {
        \\    if !same(code(&|x: &Plain| get(x)), r#"(code 2 1 (call 0 "entry::get" () (arg 0)))"#) { return 1; }
        \\    if !same(code(&|x: &Ratio| get(x)), r#"(code 2 1 (call 0 "entry::get" (panic) (arg 0)))"#) { return 2; }
        \\    if !same(code(&|x: &dyn Read| x.read()), r#"(code 2 1 (call 0 "entry::Read::read" (panic alloc block diverge io suspend positions unbounded state) (arg 0)))"#) { return 3; }
        \\    37
        \\}
    , 37);
}

test "rust.code blaze_code_of names explicit and implicit dereference and indexing calls" {
    try programs.expectProgram(header,
        \\#[lang="deref"] trait Deref { #[lang="deref_target"] type Target; fn deref(&self) -> &Self::Target; }
        \\#[lang="index"] trait Index<R> { fn index(&self, i: R) -> &i32; }
        \\struct Row { value: i32 }
        \\struct Wrap(Row);
        \\impl Deref for Wrap { type Target = Row; fn deref(&self) -> &Row { &self.0 } }
        \\impl Index<i32> for Wrap { fn index(&self, i: i32) -> &i32 { &self.0.value } }
        \\fn f() -> i32 {
        \\    if !same(code(&|w: Wrap| (*w).value), r#"(code 2 1 (field (call 0 "entry::Deref::deref" () (arg 0)) "value" 0))"#) { return 1; }
        \\    if !same(code(&|w: &Wrap| w.value), r#"(code 2 1 (field (call 0 "entry::Deref::deref" () (arg 0)) "value" 0))"#) { return 2; }
        \\    if !same(code(&|w: Wrap| w[1i32]), r#"(code 2 1 (call 0 "entry::Index::index" () (arg 0) (int 1 i32)))"#) { return 3; }
        \\    37
        \\}
    , 37);
}

test "rust.code source tokens and decoded text belong to the closure type" {
    try programs.expectProgram(header,
        \\#[rustc_intrinsic] const fn blaze_source_of<F>() -> &'static str;
        \\#[rustc_intrinsic] const fn blaze_text_template<F>() -> &'static str;
        \\fn source<F>(_: &F) -> &'static str { blaze_source_of::<F>() }
        \\fn template<F>(_: &F) -> &'static str { blaze_text_template::<F>() }
        \\fn f() -> i32 {
        \\    let x = 2;
        \\    if !same(source(&|| x + 1 == 3), "x + 1 == 3") { return 1; }
        \\    if !same(template(&|| "a\n{:>4}"), "a\n{:>4}") { return 2; }
        \\    if !same(template(&|| "{}"), "{}") { return 3; }
        \\    37
        \\}
    , 37);
}

test "rust.code a function item has a digest while its pointer does not" {
    try programs.expectProgram(header,
        \\#[rustc_intrinsic] const fn blaze_function_digest<F>() -> &'static str;
        \\fn digest<F>(_: &F) -> &'static str { blaze_function_digest::<F>() }
        \\fn first() {}
        \\fn second() {}
        \\fn f() -> i32 {
        \\    if same(digest(&first), "") || same(digest(&first), digest(&second)) { return 1; }
        \\    if !same(digest(&(first as fn())), "") { return 2; }
        \\    37
        \\}
    , 37);
}
