use blaze_lint_defs::LintId;

use super::check;

#[test]
fn overflow_uses_magnitude_and_unary_sign() {
    for text in [
        "fn f() { let x = 0x1_00_u8; }",
        "fn f() { let x = 2_56u8; }",
        "fn f() { let x = 0i8 - 128i8; }",
        "fn f(xs: &[i8]) -> i8 { xs[0] - 128i8 }",
        "fn f() { let x = 340282366920938463463374607431768211456_u128; }",
    ] {
        check("overflowing_literals", text, &[
            "fn f() { let x = 0xff_u8; }",
            "fn f() { let x = -1_28i8; }",
            "fn f() -> i8 { return -128i8; }",
            "fn f() -> i8 { #[cfg(all())] -128i8 }",
            "fn f() -> i8 { #![cfg(all())] -128i8 }",
            "fn f() { let x = 340282366920938463463374607431768211455_u128; }",
        ]);
    }
}

macro_rules! cases {
    ($($name:ident: $yes:expr, [$($no:expr),+ $(,)?];)+) => {
        pub(super) const COVERED: &[LintId] = &[$(LintId::named(stringify!($name))),+];

        $(#[test]
        fn $name() {
            check(stringify!($name), $yes, &[$($no),+]);
        })+
    };
}

cases! {
    missing_abi: "extern fn callback() {}",
        ["extern \"C\" fn callback() {}", "extern crate alloc;", "m!(extern fn callback() {});"];
    missing_unsafe_on_extern: "extern \"C\" { fn callback(); }",
        ["unsafe extern \"C\" { fn callback(); }", "extern \"C\" fn callback() {}"];
    unsafe_attr_outside_unsafe: "#[no_mangle] pub extern \"C\" fn callback() {}",
        ["#[unsafe(no_mangle)] pub extern \"C\" fn callback() {}", "#[inline] fn f() {}"];
    macro_use_extern_crate: "#[macro_use] extern crate alloc;",
        ["extern crate alloc;", "#[macro_use] mod util;"];
    invalid_macro_export_arguments: "#[macro_export(unknown)] macro_rules! m { () => {} }",
        ["#[macro_export(local_inner_macros)] macro_rules! m { () => {} }",
         "#[macro_export] macro_rules! m { () => {} }"];
    no_mangle_const_items: "#[unsafe(no_mangle)] pub const BYTE: u8 = 0;",
        ["#[unsafe(no_mangle)] pub static BYTE: u8 = 0;", "pub const BYTE: u8 = 0;",
         "#[unsafe(no_mangle)] pub const fn byte() -> u8 { 0 }"];
    unstable_features: "#![feature(portable_simd)] fn main() {}",
        ["#![allow(dead_code)] fn main() {}", "#![feature()] fn main() {}"];
    invalid_doc_attributes: "#[doc(masked)] fn f() {}",
        ["#[doc(masked)] extern crate alloc;", "#[doc(hidden)] fn f() {}"];
    unused_import_braces: "use std::mem::{size_of};",
        ["use std::mem::{self};", "use std::mem::{size_of, align_of};", "fn f() { { a; } }"];
    ellipsis_inclusive_range_patterns: "fn f(x: u8) { match x { 0...5 => (), _ => () } }",
        ["fn f(x: u8) { match x { 0..=5 => (), _ => () } }", "extern \"C\" { fn f(n: i32, ...); }"];
    raw_borrows_via_references: "fn f(a: u8) { let p = &a as *const u8; }",
        ["fn f(a: u8) { let p = &raw const a; }", "fn f(a: u8, b: u8) { let x = a & b; }"];
    ambiguous_negative_literals: "fn f() { let x = -1i32.abs(); }",
        ["fn f() { let x = (-1i32).abs(); }", "fn f() { let x = 5 - 1i32.abs(); }"];
    overflowing_literals: "fn f() { let x = 256u8; }",
        ["fn f() { let x = 255u8; let y = -128i8; }", "fn f() { let x = 256u16; }"];
    invalid_type_param_default: "fn f<T = i32>(x: T) {}",
        ["fn f<T>(x: T) {}", "struct S<T = i32>(T);"];
    break_with_label_and_loop: "fn f() { 'outer: loop { break 'outer loop { break }; } }",
        ["fn f() { 'outer: loop { break 'outer (loop { break }); } }",
         "fn f() { 'outer: loop { break 'outer; } }"];
    irrefutable_let_patterns: "fn f(x: u8) { if let _ = x {} }",
        ["fn f(x: u8) { let _ = x; }", "fn f(x: Option<u8>) { if let Some(y) = x {} }"];
    varargs_without_pattern: "unsafe extern \"C\" fn f(first: i32, ...) {}",
        ["unsafe extern \"C\" { fn f(first: i32, ...); }",
         "unsafe extern \"C\" fn f(first: i32, mut args: ...) {}"];
    invalid_nan_comparisons: "fn f(x: f32) -> bool { x == ::std::primitive::f32::NAN }",
        ["fn f(x: f32) -> bool { x.is_nan() }",
         "fn f(x: f32) -> bool { x == ::std::primitive::f32::NAN.max(0.0) }"];
    dyn_drop: "fn f(_: &dyn ::std::ops::Drop) {}",
        ["fn f(_: &dyn local::Drop) {}", "fn f<T: ::std::ops::Drop>(_: T) {}"];
    drop_bounds: "fn f<T: ::std::ops::Drop>(_: T) {}",
        ["fn f<T: local::Drop>(_: T) {}", "fn f(_: &dyn ::std::ops::Drop) {}"];
    for_loops_over_fallibles: "fn f() { for x in ::std::option::Option::Some(42) { use_it(x); } }",
        ["fn f() { for x in ::std::option::Option::Some(42).into_iter() { use_it(x); } }",
         "fn f() { for x in local::Option::Some(42) { use_it(x); } }"];
    unused_unsafe: "fn f() { unsafe {} }",
        ["unsafe fn f() {}", "fn f(x: *const u8) { unsafe { *x }; }"];
}
