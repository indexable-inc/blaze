use blaze_lint_defs::LintId;

use crate::wave1_tests::{Case, case_lints};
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

const CASES: [Case; 22] = [
    Case {
        name: "missing_abi",
        positive: "extern fn callback() {}",
        negative: &[
            "extern \"C\" fn callback() {}",
            "extern crate alloc;",
            "m!(extern fn callback() {});",
        ],
    },
    Case {
        name: "missing_unsafe_on_extern",
        positive: "extern \"C\" { fn callback(); }",
        negative: &["unsafe extern \"C\" { fn callback(); }", "extern \"C\" fn callback() {}"],
    },
    Case {
        name: "unsafe_attr_outside_unsafe",
        positive: "#[no_mangle] pub extern \"C\" fn callback() {}",
        negative: &[
            "#[unsafe(no_mangle)] pub extern \"C\" fn callback() {}",
            "#[inline] fn f() {}",
        ],
    },
    Case {
        name: "macro_use_extern_crate",
        positive: "#[macro_use] extern crate alloc;",
        negative: &["extern crate alloc;", "#[macro_use] mod util;"],
    },
    Case {
        name: "invalid_macro_export_arguments",
        positive: "#[macro_export(unknown)] macro_rules! m { () => {} }",
        negative: &[
            "#[macro_export(local_inner_macros)] macro_rules! m { () => {} }",
            "#[macro_export] macro_rules! m { () => {} }",
        ],
    },
    Case {
        name: "no_mangle_const_items",
        positive: "#[unsafe(no_mangle)] pub const BYTE: u8 = 0;",
        negative: &[
            "#[unsafe(no_mangle)] pub static BYTE: u8 = 0;",
            "pub const BYTE: u8 = 0;",
            "#[unsafe(no_mangle)] pub const fn byte() -> u8 { 0 }",
        ],
    },
    Case {
        name: "unstable_features",
        positive: "#![feature(portable_simd)] fn main() {}",
        negative: &["#![allow(dead_code)] fn main() {}", "#![feature()] fn main() {}"],
    },
    Case {
        name: "invalid_doc_attributes",
        positive: "#[doc(masked)] fn f() {}",
        negative: &["#[doc(masked)] extern crate alloc;", "#[doc(hidden)] fn f() {}"],
    },
    Case {
        name: "unused_import_braces",
        positive: "use std::mem::{size_of};",
        negative: &[
            "use std::mem::{self};",
            "use std::mem::{size_of, align_of};",
            "fn f() { { a; } }",
        ],
    },
    Case {
        name: "ellipsis_inclusive_range_patterns",
        positive: "fn f(x: u8) { match x { 0...5 => (), _ => () } }",
        negative: &[
            "fn f(x: u8) { match x { 0..=5 => (), _ => () } }",
            "extern \"C\" { fn f(n: i32, ...); }",
        ],
    },
    Case {
        name: "raw_borrows_via_references",
        positive: "fn f(a: u8) { let p = &a as *const u8; }",
        negative: &[
            "fn f(a: u8) { let p = &raw const a; }",
            "fn f(a: u8, b: u8) { let x = a & b; }",
        ],
    },
    Case {
        name: "ambiguous_negative_literals",
        positive: "fn f() { let x = -1i32.abs(); }",
        negative: &["fn f() { let x = (-1i32).abs(); }", "fn f() { let x = 5 - 1i32.abs(); }"],
    },
    Case {
        name: "overflowing_literals",
        positive: "fn f() { let x = 256u8; }",
        negative: &["fn f() { let x = 255u8; let y = -128i8; }", "fn f() { let x = 256u16; }"],
    },
    Case {
        name: "invalid_type_param_default",
        positive: "fn f<T = i32>(x: T) {}",
        negative: &["fn f<T>(x: T) {}", "struct S<T = i32>(T);"],
    },
    Case {
        name: "break_with_label_and_loop",
        positive: "fn f() { 'outer: loop { break 'outer loop { break }; } }",
        negative: &[
            "fn f() { 'outer: loop { break 'outer (loop { break }); } }",
            "fn f() { 'outer: loop { break 'outer; } }",
        ],
    },
    Case {
        name: "irrefutable_let_patterns",
        positive: "fn f(x: u8) { if let _ = x {} }",
        negative: &["fn f(x: u8) { let _ = x; }", "fn f(x: Option<u8>) { if let Some(y) = x {} }"],
    },
    Case {
        name: "varargs_without_pattern",
        positive: "unsafe extern \"C\" fn f(first: i32, ...) {}",
        negative: &[
            "unsafe extern \"C\" { fn f(first: i32, ...); }",
            "unsafe extern \"C\" fn f(first: i32, mut args: ...) {}",
        ],
    },
    Case {
        name: "invalid_nan_comparisons",
        positive: "fn f(x: f32) -> bool { x == ::std::primitive::f32::NAN }",
        negative: &[
            "fn f(x: f32) -> bool { x.is_nan() }",
            "fn f(x: f32) -> bool { x == ::std::primitive::f32::NAN.max(0.0) }",
        ],
    },
    Case {
        name: "dyn_drop",
        positive: "fn f(_: &dyn ::std::ops::Drop) {}",
        negative: &["fn f(_: &dyn local::Drop) {}", "fn f<T: ::std::ops::Drop>(_: T) {}"],
    },
    Case {
        name: "drop_bounds",
        positive: "fn f<T: ::std::ops::Drop>(_: T) {}",
        negative: &["fn f<T: local::Drop>(_: T) {}", "fn f(_: &dyn ::std::ops::Drop) {}"],
    },
    Case {
        name: "for_loops_over_fallibles",
        positive: "fn f() { for x in ::std::option::Option::Some(42) { use_it(x); } }",
        negative: &[
            "fn f() { for x in ::std::option::Option::Some(42).into_iter() { use_it(x); } }",
            "fn f() { for x in local::Option::Some(42) { use_it(x); } }",
        ],
    },
    Case {
        name: "unused_unsafe",
        positive: "fn f() { unsafe {} }",
        negative: &["unsafe fn f() {}", "fn f(x: *const u8) { unsafe { *x }; }"],
    },
];

pub(super) const COVERED: &[LintId] = &case_lints(&CASES);

#[test]
fn all_cases() {
    for case in &CASES {
        super::check(case.name, case.positive, case.negative);
    }
}
