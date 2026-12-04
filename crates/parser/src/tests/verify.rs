//! blaze_verify's clauses (`grammar/verify.rs`).

use super::{has_run, parse_lines};
use crate::Edition;

/// A function with no `->` takes its clauses as clauses: `requires` is not read as a return
/// type that lost its `->` (the recovery for `fn foo() usize {}`).
#[test]
fn a_function_with_no_return_type_takes_its_clauses() {
    for text in ["fn f(x: u32) requires x < 10, {}", "fn f(x: u32) ensures ({ x < 10 }) {}"] {
        let (tree, errors) = parse_lines(text, Edition::CURRENT);
        assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
        assert!(!tree.iter().any(|it| it == "RET_TYPE"), "{text}: {tree:#?}");
        assert!(has_run(&tree, &["WHITESPACE \" \"", "SPEC_CLAUSE"]), "{text}: {tree:#?}");
    }
}

/// `-> (r: T)` names the return: a pattern and a type in the return type, not a tuple type
/// that stops at the `:`; `-> (a::B)` stays a parenthesized path.
#[test]
fn a_named_return_type_is_a_pattern_and_a_type() {
    let text = "fn f(x: u32) -> (r: u32) ensures r > x, { x + 1 }";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
    assert!(
        has_run(
            &tree,
            &["RET_TYPE", "THIN_ARROW \"->\"", "WHITESPACE \" \"", "L_PAREN \"(\"", "IDENT_PAT"]
        ),
        "{tree:#?}"
    );
    let (tree, errors) = parse_lines("fn f() -> (a::B) {}", Edition::CURRENT);
    assert_eq!(errors, Vec::<String>::new(), "{tree:#?}");
    assert!(has_run(&tree, &["L_PAREN \"(\"", "PATH_TYPE"]), "{tree:#?}");
}

#[test]
fn requires_and_ensures_paren_clauses_parse() {
    let text = "fn get(xs: &[u64], i: usize) -> u64 requires(i < xs.len()) ensures(result == xs[i]) { xs[i] }";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert_eq!(errors, Vec::<String>::new(), "{tree:#?}");
    assert!(has_run(&tree, &["SPEC_CLAUSE", "REQUIRES_KW \"requires\""]), "{tree:#?}");
    assert!(has_run(&tree, &["SPEC_CLAUSE", "ENSURES_KW \"ensures\""]), "{tree:#?}");
}

#[test]
fn out_ref_types_and_exprs_parse_without_breaking_out_ident() {
    let text = "fn init<'a>(a: &out u64, b: &'a out [u8]) { let x: u64; init(&out x, b); }";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert_eq!(errors, Vec::<String>::new(), "{tree:#?}");
    assert!(has_run(&tree, &["REF_TYPE", "AMP \"&\"", "OUT_KW \"out\""]), "{tree:#?}");
    assert!(has_run(&tree, &["LIFETIME", "LIFETIME_IDENT \"'a\"", "WHITESPACE \" \"", "OUT_KW \"out\""]), "{tree:#?}");
    assert!(has_run(&tree, &["REF_EXPR", "AMP \"&\"", "OUT_KW \"out\""]), "{tree:#?}");

    // Plain Rust identifiers/types named `out` keep parsing as plain references.
    for plain in [
        "fn f(x: &out, y: &out<u8>, z: &out::Foo) -> &out { let out = 1; let _ = &out; let _ = &out + 1; let _ = &out(1); x }",
    ] {
        let (tree, errors) = parse_lines(plain, Edition::CURRENT);
        assert_eq!(errors, Vec::<String>::new(), "{plain}: {tree:#?}");
        assert!(!tree.iter().any(|it| it.starts_with("OUT_KW")), "{plain}: {tree:#?}");
    }
}

/// Inline `where <expr>` refinements on parameters and named return types parse into
/// `SPEC_CLAUSE` nodes with zero parse errors.
#[test]
fn inline_param_and_return_refinement_predicates() {
    let text = "fn half(x: u32 where x % 2 == 0) -> (r: u32 where r * 2 == x) { x / 2 }";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
    assert_eq!(
        tree.iter().filter(|it| it.as_str() == "SPEC_CLAUSE").count(),
        2,
        "expected one SPEC_CLAUSE on the param and one on the named return: {tree:#?}"
    );
    assert!(
        has_run(&tree, &["SPEC_CLAUSE", "WHERE_KW \"where\"", "WHITESPACE \" \"", "BIN_EXPR"]),
        "{tree:#?}"
    );
}

/// `T is where <expr>` parses inside `PATTERN_TYPE` in type aliases and parameter types.
#[test]
fn bare_pattern_type_where_predicate() {
    for text in [
        "type NonZero = u32 is where self != 0;",
        "type Even = u32 is where self % 2 == 0;",
        "fn f(x: u32 is where x != 0) {}",
    ] {
        let (tree, errors) = parse_lines(text, Edition::CURRENT);
        assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
        assert!(tree.iter().any(|it| it == "PATTERN_TYPE"), "{text}: {tree:#?}");
        assert!(
            has_run(
                &tree,
                &["IS_KW \"is\"", "WHITESPACE \" \"", "WHERE_KW \"where\"", "WHITESPACE \" \""]
            ),
            "{text}: {tree:#?}"
        );
    }
}

/// Multiple comma-separated refined parameters and a refined named return type parse cleanly.
#[test]
fn multiple_refined_params_and_named_return() {
    let text =
        "fn safe_add(a: u32 where a < 100, b: u32 where b < 100) -> (r: u32 where r == a + b) { a + b }";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
    assert_eq!(
        tree.iter().filter(|it| it.as_str() == "SPEC_CLAUSE").count(),
        3,
        "expected 3 SPEC_CLAUSE nodes (two params + return): {tree:#?}"
    );
}

/// Standard Rust generic `where` clauses after a return type are unaffected by inline
/// refinement predicates (no `SPEC_CLAUSE`, no `PATTERN_TYPE`, normal `WHERE_CLAUSE`).
#[test]
fn generic_fn_where_clause_remains_unambiguous() {
    let text = "fn generic<T>(x: T) -> T where T: Copy { x }";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
    assert!(tree.iter().any(|it| it == "WHERE_CLAUSE"), "{tree:#?}");
    assert!(!tree.iter().any(|it| it == "SPEC_CLAUSE"), "{tree:#?}");
    assert!(!tree.iter().any(|it| it == "PATTERN_TYPE"), "{tree:#?}");
}
