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
fn generic_regions_bind_to_individual_union_members() {
    use crate::SyntaxKind::{IN_REGION_TYPE, PATH_TYPE, TYPE_ARG, UNION_TYPE};

    let tree = clean("type A = Result<Ast in out, _>;");
    assert!(has_run(&tree, &["TYPE_ARG", "IN_REGION_TYPE", "PATH_TYPE"]), "{tree:?}");

    let mut regions = 0;
    let mut members = 0;
    super::lang_2040::blaze_nodes("type B = Result<T, Err in r | Other>;", |parents, kind| {
        if kind == IN_REGION_TYPE {
            assert!(parents.ends_with(&[TYPE_ARG, UNION_TYPE]));
            regions += 1;
        }
        if parents.last() == Some(&UNION_TYPE) {
            assert!(matches!(kind, IN_REGION_TYPE | PATH_TYPE));
            members += 1;
        }
    });
    assert_eq!((regions, members), (1, 2));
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

#[test]
fn is_patterns_stop_at_condition_operators_and_bodies() {
    use crate::SyntaxKind::{BIN_EXPR, BLOCK_EXPR, CALL_EXPR, IDENT_PAT, LET_EXPR, OR_PAT, PATTERN_TYPE};

    let source = "fn f(x: u32 is 1..=10) {
        let ok = tok is (A | B);
        let ok = tok is A | B;
        if x is Some(v) && v > 0 { use_it(v); }
        while iter.next() is Some(item) && !item.done() {}
        if !(req is Some(t)) {}
        if a is Some(x) || b is Some(y) {}
        if x is Foo {}
        if x is v { use_it(v); }
        if x is module::Foo {}
        let ok = !a + f() << 1 is 2 && ready;
    }";
    let mut tests = 0;
    let mut ors = 0;
    let mut blocks = 0;
    let mut bare = 0;
    let mut types = 0;
    let mut shifted = false;
    super::lang_2040::blaze_nodes(source, |parents, kind| {
        tests += usize::from(kind == LET_EXPR);
        ors += usize::from(kind == OR_PAT);
        blocks += usize::from(kind == BLOCK_EXPR);
        types += usize::from(kind == PATTERN_TYPE);
        if parents.last() == Some(&LET_EXPR) {
            bare += usize::from(kind == IDENT_PAT);
            shifted |= kind == BIN_EXPR;
            assert_ne!(kind, CALL_EXPR);
        }
    });
    assert_eq!((tests, ors, blocks, bare, types), (11, 2, 8, 2, 1));
    assert!(shifted);
    let tree = super::lang_2040::blaze_lines("fn test() { if x is A | B || y is C {} }");
    assert_eq!(tree.iter().filter(|line| *line == "IS_KW \"is\"").count(), 2);
    assert_eq!(tree.iter().filter(|line| *line == "PIPE2 \"||\"").count(), 1);
}

#[test]
fn open_is_ranges_leave_expression_delimiters_to_the_caller() {
    use crate::SyntaxKind::{
        BIN_EXPR, BLOCK_EXPR, IF_EXPR, LET_EXPR, LITERAL_PAT, PATH_PAT, RANGE_PAT,
    };

    for (statement, binary, bounds) in [
        ("let ok = x is 1..;", false, 1),
        ("let ok = x is 1.. && ready;", true, 1),
        ("let ok = x is 1.. || ready;", true, 1),
        ("let ok = x is 1.. < flag;", true, 1),
        ("let ok = x is 1.. < flag && y > ::limits::MIN;", true, 1),
        ("let ok = x is 1.. <= flag;", true, 1),
        ("let ok = x is 1.. << 2;", true, 1),
        ("let ok = x is 1.. <<= 2;", true, 1),
        ("let ok = x is 1.. != flag;", true, 1),
        ("let ok = x is 1.. == flag;", true, 1),
        ("let ok = x is 1.. >= flag;", true, 1),
        ("let ok = x is 1.. >> 2;", true, 1),
        ("let ok = x is 1.. >>= 2;", true, 1),
        ("let ok = x is 1.. - flag;", true, 1),
        ("let ok = x is 1.. -= 2;", true, 1),
        ("let ok = x is -5..-1;", false, 2),
        ("let ok = x is 1..<T as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<type as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<type is 1 as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<ty!{} as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<<T as A>::B as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<(A, B) as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<{ a: u8 } as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<&{ a: u8 } as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<for<'a> fn(&'a T) as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<fn[&]() as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<fn() / {suspend} as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<fn() -> { a: u8 } as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<&&T as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<Foo<{ 1 }> as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<[u8; 4] as Tr>::MAX;", false, 2),
        ("let ok = x is 1..<[u8; { 1; 4 }] as Tr>::MAX;", false, 2),
        ("let ok = (x is 1..);", false, 1),
        ("let ok = [x is 1..];", false, 1),
        ("check(x is 1.., ready);", false, 1),
        ("if x is 1.. {}", false, 1),
        ("if x is 1.. < flag { let a = 1; }", true, 1),
        ("if x is 1.. && ready {}", true, 1),
        ("let ok = x is 1..5 && ready;", true, 2),
    ] {
        let source = format!("fn f() {{ {statement} }}");
        let mut ranges = 0;
        let mut bound_count = 0;
        let mut if_bodies = 0;
        super::lang_2040::blaze_nodes(&source, |parents, kind| {
            if kind == BLOCK_EXPR && parents.last() == Some(&IF_EXPR) {
                if_bodies += 1;
            }
            if kind == RANGE_PAT {
                assert_eq!(parents.last(), Some(&LET_EXPR), "{source}");
                assert_eq!(parents.contains(&BIN_EXPR), binary, "{source}");
                ranges += 1;
            }
            if matches!(kind, LITERAL_PAT | PATH_PAT) && parents.last() == Some(&RANGE_PAT) {
                bound_count += 1;
            }
        });
        assert_eq!((ranges, bound_count), (1, bounds), "{source}");
        assert_eq!(if_bodies, usize::from(statement.starts_with("if ")), "{source}");
    }
}
