//! Postfix `.do` suspension expressions (`packages/machine/sans-io-machines.md`):
//! `foo.do`, `dir.open_write(opts).do?.flush().do?`, `a.do.b`, and float recovery `x.0.do`.

use super::{clean, has_run, parse_lines};
use crate::Edition;

#[test]
fn postfix_do_parses_as_do_expr() {
    let tree = clean("fn f() { foo.do; }");
    assert_eq!(tree.iter().filter(|it| *it == "DO_EXPR").count(), 1, "{tree:#?}");
    assert!(has_run(&tree, &["DOT \".\"", "DO_KW \"do\""]), "{tree:#?}");
}

#[test]
fn postfix_do_chains_with_try_and_methods() {
    let tree = clean("fn f() { dir.open_write(opts).do?.flush().do?; }");
    assert_eq!(tree.iter().filter(|it| *it == "DO_EXPR").count(), 2, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "TRY_EXPR").count(), 2, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "METHOD_CALL_EXPR").count(), 2, "{tree:#?}");
    assert!(has_run(&tree, &["TRY_EXPR", "DO_EXPR", "METHOD_CALL_EXPR"]), "{tree:#?}");
}

#[test]
fn postfix_do_chains_with_field_and_tuple_float_recovery() {
    let field_tree = clean("fn f() { a.do.b; }");
    assert_eq!(field_tree.iter().filter(|it| *it == "DO_EXPR").count(), 1, "{field_tree:#?}");
    assert_eq!(field_tree.iter().filter(|it| *it == "FIELD_EXPR").count(), 1, "{field_tree:#?}");
    assert!(has_run(&field_tree, &["FIELD_EXPR", "DO_EXPR", "PATH_EXPR"]), "{field_tree:#?}");

    let tuple_tree = clean("fn f() { x.0.do; }");
    assert_eq!(tuple_tree.iter().filter(|it| *it == "DO_EXPR").count(), 1, "{tuple_tree:#?}");
    assert_eq!(tuple_tree.iter().filter(|it| *it == "FIELD_EXPR").count(), 1, "{tuple_tree:#?}");
}

#[test]
fn defer_block_parses_as_defer_expr() {
    let tree = clean("fn f() { defer { f.close().do; }; }");
    assert_eq!(tree.iter().filter(|it| *it == "DEFER_EXPR").count(), 1, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "DO_EXPR").count(), 1, "{tree:#?}");
    assert!(has_run(&tree, &["DEFER_EXPR", "DEFER_KW \"defer\"", "WHITESPACE \" \"", "BLOCK_EXPR"]), "{tree:#?}");

    // Block-like statement form without a trailing semicolon.
    let no_semi = clean("fn f() { defer { f.close().do; } work(); }");
    assert_eq!(no_semi.iter().filter(|it| *it == "DEFER_EXPR").count(), 1, "{no_semi:#?}");
    assert_eq!(no_semi.iter().filter(|it| *it == "CALL_EXPR").count(), 1, "{no_semi:#?}");
}

#[test]
fn cleanup_ranges_are_statements() {
    let tree = clean("fn f() { defer { ..=end; cleanup(); } errdefer { ..; cleanup(); } }");
    assert!(tree.iter().any(|it| it == "DEFER_EXPR"), "{tree:#?}");
    assert!(tree.iter().any(|it| it == "ERRDEFER_EXPR"), "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "RANGE_EXPR").count(), 2, "{tree:#?}");
}

#[test]
fn cleanup_blocks_require_the_enclosing_expression_to_reparse() {
    use crate::Reparser;
    use crate::SyntaxKind::{BLOCK_EXPR, DEFER_EXPR, ERRDEFER_EXPR, FN};

    for parent in [DEFER_EXPR, ERRDEFER_EXPR] {
        assert!(Reparser::for_node(BLOCK_EXPR, None, Some(parent)).is_none());
    }
    assert!(Reparser::for_node(BLOCK_EXPR, None, Some(FN)).is_some());
}

#[test]
fn defer_remains_ordinary_ident_outside_defer_block() {
    let tree = clean("fn defer() { let defer = 1; defer(2); x.defer; if defer { work(); } }");
    assert!(!tree.iter().any(|it| it == "DEFER_EXPR"), "{tree:#?}");
    assert!(!tree.iter().any(|it| it.starts_with("DEFER_KW")), "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "CALL_EXPR").count(), 2, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "FIELD_EXPR").count(), 1, "{tree:#?}");
}

#[test]
fn cleanup_names_preserve_rust_constructors() {
    for edition in Edition::iter() {
        for name in ["defer", "errdefer"] {
            let text = format!(
                "fn f() {{ {name} {{}}; {name} {{ a: 1 }}; {name} {{ a, }}; \
                 {name} {{ ..base }}; {name} {{ #[cfg(test)] a: 1 }}; \
                 {name} {{ #[cfg(test)] a, }}; {name} {{ #[cfg(test)] a }}; }}"
            );
            let (tree, errors) = parse_lines(&text, edition);
            assert!(errors.is_empty(), "{edition:?} {text}: {errors:?}");
            assert_eq!(tree.iter().filter(|it| *it == "RECORD_EXPR").count(), 7, "{tree:?}");

            let ambiguous = format!("fn f() {{ {name} {{ value }}; }}");
            let (tree, errors) = parse_lines(&ambiguous, edition);
            assert!(errors.is_empty(), "{edition:?} {ambiguous}: {errors:?}");
            assert!(tree.iter().any(|it| it == "RECORD_EXPR"), "{edition:?} {tree:?}");
        }
    }
    let shorthand = super::lang_2040::blaze_lines("fn f() { defer { value }; errdefer { value }; }");
    assert!(shorthand.iter().any(|it| it == "DEFER_EXPR"), "{shorthand:?}");
    assert!(shorthand.iter().any(|it| it == "ERRDEFER_EXPR"), "{shorthand:?}");
    assert!(!shorthand.iter().any(|it| it == "RECORD_EXPR"), "{shorthand:?}");

    let tree = clean("fn f() { defer { io::close(); } errdefer { io::close(); } }");
    assert!(tree.iter().any(|it| it == "DEFER_EXPR"));
    assert!(tree.iter().any(|it| it == "ERRDEFER_EXPR"));
}
