//! Parser tests for `using` capability clauses, `with` scoped capability blocks,
//! lexical `region tmp = ...;` statements, and `T in r` region-qualified types.

use super::{clean, has_run, parse_lines};
use crate::Edition;

#[test]
fn fn_using_clause_and_empty_using() {
    let tree = clean("fn parse(src: &str) -> Ast using alloc: &Alloc, mut clock: &mut Clock { src }");
    assert_eq!(tree.iter().filter(|it| *it == "USING_CLAUSE").count(), 1, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "USING_PARAM").count(), 2, "{tree:#?}");
    assert!(has_run(&tree, &["USING_CLAUSE", "USING_KW \"using\""]), "{tree:#?}");

    let no_ret = clean("fn log(msg: &str) using io: &Io {}");
    assert_eq!(no_ret.iter().filter(|it| *it == "USING_CLAUSE").count(), 1, "{no_ret:#?}");
    assert!(!no_ret.iter().any(|it| it == "RET_TYPE"), "{no_ret:#?}");

    let pure_fn = clean("fn pure_add(a: u32, b: u32) -> u32 using {} { a + b }");
    assert_eq!(pure_fn.iter().filter(|it| *it == "USING_CLAUSE").count(), 1, "{pure_fn:#?}");
    assert_eq!(pure_fn.iter().filter(|it| *it == "USING_PARAM").count(), 0, "{pure_fn:#?}");
    assert!(
        has_run(&pure_fn, &["USING_CLAUSE", "USING_KW \"using\"", "WHITESPACE \" \"", "L_CURLY \"{\"", "R_CURLY \"}\""]),
        "{pure_fn:#?}"
    );

    let paren_single = clean("fn build_msg() -> Vec<u8> using (alloc: Alloc) { Vec::new() }");
    assert_eq!(paren_single.iter().filter(|it| *it == "USING_CLAUSE").count(), 1, "{paren_single:#?}");
    assert_eq!(paren_single.iter().filter(|it| *it == "USING_PARAM").count(), 1, "{paren_single:#?}");

    let paren_multi = clean("fn build_msg() -> Vec<u8> using (alloc: Alloc<'_>, mut clock: &mut Clock,) { Vec::new() }");
    assert_eq!(paren_multi.iter().filter(|it| *it == "USING_CLAUSE").count(), 1, "{paren_multi:#?}");
    assert_eq!(paren_multi.iter().filter(|it| *it == "USING_PARAM").count(), 2, "{paren_multi:#?}");

    let paren_empty = clean("fn pure_sub(a: u32, b: u32) -> u32 using () { a - b }");
    assert_eq!(paren_empty.iter().filter(|it| *it == "USING_CLAUSE").count(), 1, "{paren_empty:#?}");
    assert_eq!(paren_empty.iter().filter(|it| *it == "USING_PARAM").count(), 0, "{paren_empty:#?}");

    let after_where_trailing_comma = clean("fn from_slice<T>(s: &[T]) -> Vec<T> where T: Clone, using (alloc: Alloc<'_>) { Vec::new() }");
    assert_eq!(after_where_trailing_comma.iter().filter(|it| *it == "WHERE_CLAUSE").count(), 1);
    assert_eq!(after_where_trailing_comma.iter().filter(|it| *it == "USING_CLAUSE").count(), 1);

    let after_where_no_comma = clean("fn from_slice<T>(s: &[T]) -> Vec<T> where T: Clone using (alloc: Alloc<'_>) { Vec::new() }");
    assert_eq!(after_where_no_comma.iter().filter(|it| *it == "WHERE_CLAUSE").count(), 1);
    assert_eq!(after_where_no_comma.iter().filter(|it| *it == "USING_CLAUSE").count(), 1);

    for text in ["fn f() using cap: Cap -> Value {}", "fn f() using { mut cap: Cap } -> Value {}"] {
        let prefix = clean(text);
        assert_eq!(prefix.iter().filter(|it| *it == "USING_PARAM").count(), 1);
        assert_eq!(prefix.iter().filter(|it| *it == "RET_TYPE").count(), 1);
    }

    let path_body = clean("fn f() using { module::run(); }");
    assert_eq!(path_body.iter().filter(|it| *it == "USING_PARAM").count(), 0);
    assert_eq!(path_body.iter().filter(|it| *it == "CALL_EXPR").count(), 1);
}

#[test]
fn with_expr_bare_and_paren_forms() {
    let bare = clean("fn f() { with alloc = &a, mut clk = &mut c { work(); } }");
    assert_eq!(bare.iter().filter(|it| *it == "WITH_EXPR").count(), 1, "{bare:#?}");
    assert_eq!(bare.iter().filter(|it| *it == "WITH_BINDING").count(), 2, "{bare:#?}");

    let paren = clean("fn f() { with(alloc = &a) { work(); } with (alloc = &a) { work(); } next(); }");
    assert_eq!(paren.iter().filter(|it| *it == "WITH_EXPR").count(), 2, "{paren:#?}");
    assert_eq!(paren.iter().filter(|it| *it == "WITH_BINDING").count(), 2, "{paren:#?}");
    assert_eq!(paren.iter().filter(|it| *it == "CALL_EXPR").count(), 3, "{paren:#?}");
}

#[test]
fn try_expressions_stay_inside_the_with_body() {
    use crate::SyntaxKind::{BLOCK_EXPR, STMT_LIST, TRY_EXPR, WITH_EXPR};

    for (body, expected) in [
        ("x?", 1),
        ("let y = read(x?)?; consume(y)?; finish()?", 4),
    ] {
        let source = format!("fn load() {{ with alloc = provider {{ {body} }} }}");
        let mut tries = 0;
        super::lang_2040::blaze_nodes(&source, |parents, kind| {
            if kind == TRY_EXPR {
                assert!(parents.windows(3).any(|p| p == [WITH_EXPR, BLOCK_EXPR, STMT_LIST]), "{source}");
                tries += 1;
            }
        });
        assert_eq!(tries, expected, "{source}");
    }
}

#[test]
fn try_expression_is_the_inner_with_tail() {
    use crate::SyntaxKind::{BLOCK_EXPR, FN, SOURCE_FILE, STMT_LIST, TRY_EXPR, WITH_EXPR};

    let source = "fn load() { with alloc = provider { with alloc = inner { read()? } } }";
    let mut tries = 0;
    super::lang_2040::blaze_nodes(source, |parents, kind| {
        if kind == TRY_EXPR {
            assert_eq!(parents, &[
                SOURCE_FILE, FN, BLOCK_EXPR, STMT_LIST,
                WITH_EXPR, BLOCK_EXPR, STMT_LIST,
                WITH_EXPR, BLOCK_EXPR, STMT_LIST,
            ]);
            tries += 1;
        }
    });
    assert_eq!(tries, 1);
}

#[test]
fn region_stmt_and_in_region_type() {
    let tree = clean("fn build() -> Ast in out using out: &Arena { region tmp = Arena::new(); let v: Vec<u32> in tmp = Vec::new(); v }");
    assert_eq!(tree.iter().filter(|it| *it == "REGION_STMT").count(), 1, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "IN_REGION_TYPE").count(), 2, "{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "USING_CLAUSE").count(), 1, "{tree:#?}");
    assert!(has_run(&tree, &["REGION_STMT", "REGION_KW \"region\""]), "{tree:#?}");

    let mut_reg = clean("fn f() { region mut r: Arena = Arena::new(); }");
    assert_eq!(mut_reg.iter().filter(|it| *it == "REGION_STMT").count(), 1, "{mut_reg:#?}");
}

#[test]
fn contextual_keywords_remain_ordinary_idents() {
    let tree = clean("fn using(with: u32, region: u32) { let using = with + region; region(1); with(2); x.region; x.with(3); }");
    assert!(!tree.iter().any(|it| it == "USING_CLAUSE"), "{tree:#?}");
    assert!(!tree.iter().any(|it| it == "WITH_EXPR"), "{tree:#?}");
    assert!(!tree.iter().any(|it| it == "REGION_STMT"), "{tree:#?}");
    assert!(!tree.iter().any(|it| it == "IN_REGION_TYPE"), "{tree:#?}");
}

#[test]
fn capabilities_after_where_require_a_type() {
    let typed = clean("fn f() where T: Clone using alloc: Alloc {}");
    assert!(typed.iter().any(|node| node == "USING_PARAM"), "{typed:#?}");

    let (tree, errors) = parse_lines("fn f() where T: Clone using alloc {}", Edition::CURRENT);
    assert!(tree.iter().any(|node| node == "USING_PARAM"), "{tree:#?}");
    assert!(errors.iter().any(|error| error.contains("expected COLON")), "{errors:#?}");
}

#[test]
fn using_and_by_start_where_predicates_before_and_after_a_comma() {
    for ty in ["using<T>", "using::Foo", "using!(T)", "by<T>", "by::Foo", "by!(T)"] {
        let text = format!("fn f<T>() where {ty}: Sized, {ty}: Copy, using cap: Cap {{}}");
        let tree = clean(&text);
        assert_eq!(tree.iter().filter(|node| *node == "WHERE_PRED").count(), 2, "{text}");
        assert_eq!(tree.iter().filter(|node| *node == "USING_CLAUSE").count(), 1, "{text}");
    }
}
