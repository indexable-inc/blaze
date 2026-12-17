//! Syntax errors must reach front2 before name lookup or type inference.
use super::check::check;
use blaze_ladder::front2::project::SYNTAX_CODE;
use edition::BlazeEdition;

const BLAZE: &str = BlazeEdition::Blaze2026_11.manifest();
const COLOR: &str = "enum Color { Red, Blue }";
const HEADER: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#[lang = "sized"] trait Sized {}
"#;

#[test]
fn removed_spellings_are_syntax_errors() {
    for function in [
        "fn probe() -> Color { .Red }",
        "fn probe(c: Color) -> i32 { match c { .Red => 42, Color::Blue => 0 } }",
        "fn probe(a: i32, b: i32) -> i32 { a ?: b }",
        r#"fn probe(x: i32) { let s = f"hello {x}"; }"#,
    ] {
        let source = format!("{HEADER}{COLOR}\n{function}");
        check(BLAZE, &source, "probe", |verdict| {
            let [diagnostic] = verdict.diagnostics.as_slice() else {
                panic!("{function} should have one syntax error: {verdict:?}");
            };
            assert_eq!(diagnostic.code, SYNTAX_CODE, "{function}: {verdict:?}");
            assert!(verdict.refused.is_none() && verdict.reads.is_none(), "{verdict:?}");
        });
    }
}

const MATCHES: [&str; 2] = [
    "Color::Red.match { Color::Red => 42, Color::Blue => 0 }",
    "Color::Red |> identity |> match { Color::Red => 42, Color::Blue => 0 }",
];
const IDENTITY: &str = "fn identity(c: Color) -> Color { c }";

#[test]
fn qualified_variants_and_match_suffixes_check() {
    for body in MATCHES {
        let source = format!("{HEADER}{COLOR}\n{IDENTITY}\nfn probe() -> i32 {{ {body} }}");
        check(BLAZE, &source, "probe", |verdict| {
            assert!(verdict.is_clean() && verdict.undecided.is_empty() && verdict.reads.is_some(),
                "{body}: {verdict:?}");
        });
    }
}

#[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn qualified_variants_and_match_suffixes_execute() -> Result<(), blaze_ladder::run::RunError> {
    let items = format!("{COLOR}\n{IDENTITY}");
    for body in MATCHES {
        assert_eq!(super::jit::execute(BLAZE, &items, body)?, 42, "{body}");
    }
    Ok(())
}
