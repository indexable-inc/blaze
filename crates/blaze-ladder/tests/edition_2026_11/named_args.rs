//! Labels must follow the resolved value parameters, excluding a method receiver.

use super::check::check;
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
fn named_calls_evaluate_in_source_order_and_borrow_by_parameter() {
    use super::assertions::{must_ok, must_some};
    use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
    use blaze_ladder::refusal::SourceFile;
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
struct Token;
fn inspect(x: &Token) {}
fn take(a: (), b: Token) {}
fn consume(a: Token, b: ()) {}
fn hold(a: Token, b: &Token) {}
fn moved(x: Token) { take(b: x, a: inspect(&x)); }
fn read_first(x: Token) { consume(b: inspect(&x), a: x); }
fn borrowed(x: Token) { hold(b: &x, a: x); }
"#;
    super::check::with_names(BLAZE, source, |names| {
        let files = [SourceFile { path: "src/main.rs", text: source }];
        let alloc = blaze_own::testing::heap().alloc();
        let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "inference frame");
        let mut world = must_ok(ProjectWorld::new(names, &frame, &files, alloc), "front2");
        for (name, expected) in [
            ("escapes", Some("E0515")),
            ("stays", None),
            ("moved", Some("E0382")),
            ("read_first", None),
            ("borrowed", Some("E0505")),
        ] {
            let key = names.items(0).find_map(|(key, _, _)| (names.item_text(key)?.name == Some(name)).then_some(key));
            let (types, borrows) = world.check_borrows(BodyRef::Free(must_some(key, name)), alloc);
            assert!(types.is_clean() && borrows.refused.is_none(), "{name}: {types:?} {borrows:?}");
            if let Some(code) = expected {
                assert!(borrows.findings.iter().any(|d| d.code == code), "{name}: {borrows:?}");
            } else {
                assert!(borrows.is_clean(), "{name}: {borrows:?}");
            }
        }
    });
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
