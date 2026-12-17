//! `#![blaze::views]`'s view syntax on receivers (`&self.{a, mut b}`, `&self.{.. - b}`) and
//! arbitrary reference types (`&T.{a, mut b}`, `&mut T.{a, b}`, `&T.{.. - b}`).

use super::{has_run, parse_lines};
use crate::Edition;

#[test]
fn receiver_views_keep_tuple_projections_in_one_name() {
    for receiver in ["&self.{pair.0.1}", "&{pair.0.1} self", "&self.{pair.0. 1}"] {
        let tree = super::lang_2040::blaze_lines(&format!("fn f({receiver}) {{}}"));
        assert_eq!(tree.iter().filter(|line| *line == "NAME_REF").count(), 1, "{tree:#?}");
        assert!(!tree.iter().any(|line| line == "FIELD_EXPR"), "{tree:#?}");
    }
    super::check_blaze_error("fn f(&{cache.entries} self.{names}) {}");
    super::check_blaze_error("fn f(&self.{pair.0.}) {}");
}

/// The fields of a view are `NAME_REF`s in the `SELF_PARAM`, after `self`, its `.` and `{`.
#[test]
fn a_receiver_takes_a_view_of_fields() {
    for text in [
        "impl S { fn f(&self.{a, b}) {} }",
        "impl S { fn f(&'a mut self.{a,}, x: u8) {} }",
        "impl S { fn f(&self.{a, mut b}) {} }",
        "impl S { fn f(&self.{}) {} }",
        "impl S { fn f(&self.{.. - b}) {} }",
        "impl S { fn f(&mut self.{.. - a, - b}) {} }",
        "impl S { fn f(&self.{.. - a, mut b}) {} }",
    ] {
        let (tree, errors) = parse_lines(text, Edition::CURRENT);
        assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
        assert!(has_run(&tree, &["SELF_KW \"self\"", "DOT \".\"", "L_CURLY \"{\""]), "{text}: {tree:#?}");
    }
}

/// Arbitrary reference types `&T.{...}` and `&mut T.{...}` accept the same view syntax.
#[test]
fn ref_type_takes_a_view_of_fields() {
    for text in [
        "fn f(s: &S.{a, b}) {}",
        "fn f(s: &S.{a, mut b}) {}",
        "fn f(s: &mut S.{a, b}) {}",
        "fn f<'a>(s: &'a S.{.. - b}) {}",
        "fn f(s: &mut S.{.. - a, - b}) {}",
        "fn f(s: &S.{}) {}",
        "fn f(s: &S.{0, mut 1}) {}",
    ] {
        let (tree, errors) = parse_lines(text, Edition::CURRENT);
        assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
        assert!(has_run(&tree, &["DOT \".\"", "L_CURLY \"{\""]), "{text}: {tree:#?}");
    }
    let (tree, errors) = parse_lines("fn f(s: &S.{a, mut b}) {}", Edition::CURRENT);
    assert_eq!(errors, Vec::<String>::new());
    assert!(has_run(&tree, &["MUT_KW \"mut\"", "WHITESPACE \" \"", "NAME_REF", "IDENT \"b\""]), "{tree:#?}");
    let (tree, errors) = parse_lines("fn f(s: &S.{.. - b}) {}", Edition::CURRENT);
    assert_eq!(errors, Vec::<String>::new());
    assert!(
        has_run(&tree, &["DOT2 \"..\"", "WHITESPACE \" \"", "MINUS \"-\"", "WHITESPACE \" \"", "NAME_REF", "IDENT \"b\""]),
        "{tree:#?}"
    );
}

/// A receiver or reference type without a view parses as it does in Rust.
#[test]
fn a_receiver_without_a_view_is_unchanged() {
    for text in ["impl S { fn f(&self) { self.a; } }", "fn g(s: &S, m: &mut S) { let _ = (s, m); }"] {
        let (tree, errors) = parse_lines(text, Edition::CURRENT);
        assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
        assert!(!has_run(&tree, &["DOT \".\"", "L_CURLY \"{\""]), "{text}: {tree:#?}");
    }
}
