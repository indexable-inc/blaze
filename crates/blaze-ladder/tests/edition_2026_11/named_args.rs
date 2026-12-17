//! Labels must follow the resolved value parameters, excluding a method receiver.

use super::check::{check, check_borrows};
use edition::BlazeEdition;
use blaze_typeck::DiagCode;

const BLAZE: &str = BlazeEdition::Blaze2026_11.manifest();
const ITEMS: &str = r#"
fn foo(offset: i32, len: i32) -> i32 { if offset == 1 && len == 2 { 12 } else { 0 } }
fn digits(a: i32, b: i32) -> i32 { if a == 1 && b == 2 { 12 } else { 0 } }
fn skip(_offset: i32, len: i32) -> i32 { len }
fn ignore(_: i32, len: i32) -> i32 { len }
fn select<T, U>(offset: T, len: U) -> T { offset }
fn different(offset: i32, enabled: bool) -> i32 { if enabled { offset } else { 0 } }
struct Slice;
impl Slice {
    fn slice(self, offset: i32, len: i32) -> i32 { if offset == 1 && len == 2 { 12 } else { 0 } }
}
"#;

fn call(edition: &str, body: &str, expected: Option<(DiagCode, &str)>) {
    let source = format!(r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {{}}
#[lang = "copy"] trait Copy {{}}
impl Copy for i32 {{}}
impl Copy for bool {{}}
{ITEMS}
fn caller() -> i32 {{ {body} }}
"#);
    check(edition, &source, "caller", |verdict| {
        assert!(verdict.gaps.is_empty() && verdict.refused.is_none() && verdict.undecided.is_empty(),
            "{body}: {verdict:?}");
        let Some((code, words)) = expected else {
            assert!(verdict.reads.is_some() && verdict.is_clean(), "{body}: {verdict:?}");
            return;
        };
        // A missing named argument can also produce the ordinary arity diagnostic.
        let Some(diag) = verdict.diagnostics.iter().find(|d| d.code == code.code()) else {
            panic!("{body}: missing {code:?} in {verdict:?}")
        };
        assert!(diag.start < diag.end && diag.text.contains(words), "{body}: {diag:?}");
    });
}

#[test]
fn adjacent_positional_arguments_use_resolved_types() {
    for body in ["foo(1, 2)", "let s = Slice; s.slice(1, 2)", "select(1, 2)"] {
        call(BLAZE, body, Some((DiagCode::AdjacentSameTypePositionalArgs, "same type")));
        call("2024", body, None);
    }
    for body in ["digits(1, 2)", "skip(1, 2)", "ignore(1, 2)"] {
        call(BLAZE, body, None);
        call("2024", body, None);
    }
    for body in [
        "foo(offset: 1, len: 2)",
        "let s = Slice; s.slice(offset: 1, len: 2)",
        "foo(1, len: 2)",
        "foo(offset: foo(offset: 1, len: 2), len: 3)",
        "select(1, true)",
        "select(offset: 1, len: 2)",
        "different(1, true)",
        "different(enabled: true, offset: 1)",
        "foo(len: 2, offset: 1)",
        "let s = Slice; s.slice(len: 2, offset: 1)",
    ] {
        call(BLAZE, body, None);
    }
}

#[test]
fn label_errors_come_from_the_resolved_signature() {
    call(BLAZE, "foo(offset: 1, offset: 2)", Some((DiagCode::DuplicateArgLabel, "offset")));
    call(BLAZE, "let s = Slice; s.slice(offset: 1, size: 2)", Some((DiagCode::UnknownArgLabel, "size")));
    call(BLAZE, "foo(offset: 1, 2)", Some((DiagCode::PositionalAfterNamedArg, "positional argument")));
    call(BLAZE, "foo(offset: 1)", Some((DiagCode::MissingArgLabel, "missing required argument")));
}

#[test]
fn invalid_required_method_default_points_to_its_declaration() {
    let source = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
trait Read { fn read(&self, offset: i32 = false) -> i32; }
fn caller<T: Read>(value: &T) -> i32 { value.read(0) }
"#;
    check(BLAZE, source, "caller", |verdict| {
        let Some(diag) = verdict.diagnostics.iter().find(|d| d.text.contains("parameter default")) else {
            panic!("missing default diagnostic in {verdict:?}")
        };
        assert_eq!((diag.start, diag.end), (0, 0));
        assert!(diag.text.contains("declared in `read`") && diag.text.contains("bytes "), "{diag:?}");
    });
}

#[test]
fn named_calls_evaluate_in_source_order_and_borrow_by_parameter() {
    let source = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
fn first<'a, 'b>(a: &'a u8, b: &'b u8) -> &'a u8 { a }
fn escapes(long: &'static u8) -> &'static u8 { let local = 1u8; first(b: long, a: &local) }
fn stays(long: &'static u8) -> &'static u8 {
    let local = 1u8;
    first(a: first(b: &local, a: long), b: &local)
}
fn pick<'a, 'b>(pad: i32 = 0, a: &'a u8, b: &'b u8, tail: i32 = 1) -> &'a u8 { a }
fn omitted_escapes(long: &'static u8) -> &'static u8 {
    let local = 1u8;
    pick(b: long, a: &local)
}
fn omitted_stays(long: &'static u8) -> &'static u8 {
    let local = 1u8;
    pick(b: &local, a: long)
}
struct Token;
fn inspect(x: &Token) {}
fn take(a: (), b: Token) {}
fn consume(a: Token, b: ()) {}
fn hold(a: Token, b: &Token) {}
fn moved(x: Token) { take(b: x, a: inspect(&x)); }
fn read_first(x: Token) { consume(b: inspect(&x), a: x); }
fn borrowed(x: Token) { hold(b: &x, a: x); }
"#;
    check_borrows(BLAZE, source, &[
        ("escapes", Some("E0515")),
        ("stays", None),
        ("omitted_escapes", Some("E0515")),
        ("omitted_stays", None),
        ("moved", Some("E0382")),
        ("read_first", None),
        ("borrowed", Some("E0505")),
    ]);
}

#[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn named_values_reach_free_and_method_parameters() -> Result<(), blaze_ladder::run::RunError> {
    for body in ["foo(offset: 1, len: 2)", "let s = Slice; s.slice(offset: 1, len: 2)"] {
        assert_eq!(super::jit::execute(BLAZE, ITEMS, body)?, 12, "{body}");
    }
    // Never execute this as foo(2, 1) until lowering applies the permutation.
    let result = super::jit::execute(BLAZE, ITEMS, "foo(len: 2, offset: 1)");
    assert!(matches!(&result, Err(error) if format!("{error:?}").contains("execution of reordered named arguments")),
        "{result:?}");
    Ok(())
}

#[test]
fn defaults_have_independent_type_and_value_imports() {
    let source = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
struct A;
struct B;
struct C;
fn defaults(
    first: A = { use crate::A as Local; let value: Local = Local; value },
    second: B = { use crate::B as Local; let value: Local = Local; value },
) -> C {
    use crate::C as Local;
    Local
}
"#;
    check(BLAZE, source, "defaults", |verdict| {
        assert!(verdict.reads.is_some() && verdict.is_clean(), "{verdict:?}");
    });
}
