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

#[test]
fn verification_qualifiers_compose_with_function_modifiers() {
    for qualifier in ["ghost", "spec", "proof"] {
        for prefix in [
            "",
            "pub ",
            "const ",
            "default ",
            "default const ",
            "pure ",
            "pure comptime ",
            "final gen ",
            "gen unsafe ",
            "async gen unsafe ",
            "default const unsafe ",
            "default extern \"C\" ",
            "default gen ",
        ] {
            let text = format!("{prefix}{qualifier} fn f() {{}}");
            let (tree, errors) = parse_lines(&text, Edition::CURRENT);
            assert!(errors.is_empty(), "{text}: {errors:?}");
            assert!(tree.iter().any(|line| line == "FN"), "{tree:?}");
            let token = format!("{}_KW \"{qualifier}\"", qualifier.to_ascii_uppercase());
            assert_eq!(tree.iter().filter(|line| **line == token).count(), 1, "{tree:?}");
        }
        for suffix in ["const pure", "default", "default unsafe", "default const"] {
            let text = format!("{qualifier} {suffix} fn f() {{}}");
            let (_, errors) = parse_lines(&text, Edition::CURRENT);
            assert!(errors.is_empty(), "{text}: {errors:?}");
        }
        for signature in [
            "(x: u32)",
            "(x: u32) -> u32",
            "(x: u32) -> (r: u32)",
            "<T>(x: T) where T: Copy",
            "<T>(x: T) -> (r: T) where T: Copy,",
        ] {
            let text = format!(
                "{qualifier} fn f{signature} requires true recommends true ensures true decreases x {{ x }}"
            );
            let (tree, errors) = parse_lines(&text, Edition::CURRENT);
            assert!(errors.is_empty(), "{text}: {errors:?}");
            assert_eq!(tree.iter().filter(|line| line.as_str() == "SPEC_CLAUSE").count(), 4);
        }
    }
    let (_, errors) = parse_lines(
        "fn f<T>() where T: Copy, requires<T>: Clone, ensures: Copy {}",
        Edition::CURRENT,
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn duplicate_default_modifiers_are_rejected() {
    for text in [
        "default default fn f() {}",
        "default const default fn f() {}",
        "const default fn f() {}",
    ] {
        let (tree, errors) = parse_lines(text, Edition::CURRENT);
        assert!(!errors.is_empty(), "{text}: {tree:#?}");
    }
}

#[test]
fn where_predicates_and_negated_clauses_after_a_comma() {
    for (tail, clauses) in [
        ("requires: Clone", 0usize),
        ("requires<T>: Clone", 0),
        ("requires::Foo: Clone", 0),
        ("requires!(T): Clone", 0),
        ("requires!([T; 2]): Clone", 0),
        ("requires x > 0", 1),
        ("requires !x", 1),
        ("requires !(ready(x) && x > 0)", 1),
    ] {
        let text = format!("fn f<T>() where T: Copy, {tail} {{}}");
        let (tree, errors) = parse_lines(&text, Edition::CURRENT);
        assert!(errors.is_empty(), "{text}: {errors:?}");
        assert_eq!(tree.iter().filter(|line| line.as_str() == "SPEC_CLAUSE").count(), clauses);
    }
}

#[test]
fn long_qualifier_runs_recover_inside_one_function() {
    let text = "spec proof spec proof spec proof spec proof spec proof fn f() {}";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert_eq!(errors.len(), 9, "{errors:?}");
    assert!(errors.iter().all(|msg| msg.contains("verification qualifier")));
    assert_eq!(tree.iter().filter(|line| line.as_str() == "FN").count(), 1);
    assert_eq!(tree.iter().filter(|line| line.as_str() == "ERROR").count(), 9);
    assert!(has_run(&tree, &["FN", "SPEC_KW \"spec\""]));
}

#[test]
fn extra_qualifiers_are_errors_inside_the_recovered_function() {
    for first in ["spec", "proof", "ghost", "spec const"] {
        for extra in ["spec", "proof", "ghost"] {
            let text = format!("{first} {extra} fn f() {{}} fn next() {{}}");
            let (tree, errors) = parse_lines(&text, Edition::CURRENT);
            assert_eq!(errors.len(), 1, "{text}: {errors:?}");
            assert!(errors.iter().all(|msg| msg.contains("verification qualifier")));
            assert_eq!(tree.iter().filter(|line| line.as_str() == "FN").count(), 2);
            assert_eq!(
                tree.iter()
                    .filter(|line| {
                        line.starts_with("SPEC_KW")
                            || line.starts_with("PROOF_KW")
                            || line.starts_with("GHOST_KW")
                    })
                    .count(),
                1
            );
            assert!(has_run(&tree, &["ERROR", &format!("IDENT \"{extra}\"")]), "{tree:?}");
        }
    }
}

#[test]
fn proof_methods_keep_their_contracts_on_declarations_and_default_bodies() {
    let text = "trait Monoid {
            fn combine(&self, other: Self) -> Self;
            proof fn assoc(a: Self, b: Self, c: Self)
                ensures(a.combine(b).combine(c) == a.combine(b.combine(c)));
        }
        impl Monoid for u64 {
            fn combine(&self, other: Self) -> Self { *self + other }
            proof fn assoc(a: Self, b: Self, c: Self) {}
        }
        trait Canonical {
            ghost fn encode(&self) -> u64;
            proof fn canonical_eq(a: Self, b: Self)
                requires(a == b) ensures(a.encode() == b.encode());
            proof fn reflexive(a: Self) ensures(a.encode() == a.encode()) {}
        }";
    let tree = super::clean(text);
    for (kind, count) in [
        ("FN", 7),
        ("PROOF_KW \"proof\"", 4),
        ("GHOST_KW \"ghost\"", 1),
        ("SPEC_CLAUSE", 4),
        ("BLOCK_EXPR", 3),
    ] {
        assert_eq!(tree.iter().filter(|line| line.as_str() == kind).count(), count, "{kind}");
    }
}

#[test]
fn trait_proofs_and_qualified_methods_share_an_outline() {
    use crate::{Extensions, LexedStr, OutlineStep, Step, SyntaxKind, TopEntryPoint};
    let text = "trait Tr {
            law first(): true;
            spec fn s();
            proof fn p();
            ghost fn g();
            final proof fn declared();
            final proof fn provided() {}
        }
        impl Tr for T {
            proof first = 1 + 2;
            const spec fn s() { 1 }
            proof second = lean:Foo.bar;
            proof fn p() { ghost let x = 1; }
            default proof fn q() {}
            pub pure ghost fn g() { 2 }
            default unsafe proof fn checked() {}
            default async ghost fn delayed() {}
            default async unsafe spec fn combined() {}
        }
        ghost gen fn before() {}
        gen ghost fn after() {}
        async gen proof fn stream() {}";
    let edition = Edition::Edition2024;
    for outline in [false, true] {
        let lexed = match outline {
            false => LexedStr::new(edition, text),
            true => LexedStr::new_outline(edition, text),
        };
        assert!(lexed.errors().next().is_none());
        let bodies = (0..lexed.len()).filter(|&i| lexed.kind(i) == SyntaxKind::LAZY_BODY).count();
        assert_eq!(bodies, if outline { 11 } else { 0 });
        let input = lexed.to_input(edition);
        let tokens = input.tokens().with_extensions(Extensions::ALL_BLAZE);
        let out = match outline {
            false => TopEntryPoint::SourceFile.parse(tokens),
            true => TopEntryPoint::SourceFile.parse_outline(tokens),
        };
        let (mut functions, mut clauses, mut lazy) = (0usize, 0usize, 0usize);
        for step in out.steps() {
            match step {
                OutlineStep::Lazy { kind, .. } => {
                    assert_eq!(kind, SyntaxKind::BLOCK_EXPR);
                    lazy += 1;
                }
                OutlineStep::Step(Step::Enter { kind }) => {
                    functions += usize::from(kind == SyntaxKind::FN);
                    clauses += usize::from(kind == SyntaxKind::SPEC_CLAUSE);
                }
                OutlineStep::Step(Step::Error { msg }) => panic!("{msg}"),
                OutlineStep::Step(Step::Exit | Step::FloatSplit { .. } | Step::Token { .. }) => {}
            }
        }
        assert_eq!((functions, clauses, lazy), (15, 3, bodies));
    }
}

#[test]
fn ghost_bindings_require_initializers() {
    let text = "fn f() { ghost let x = 1; ghost let mut y: i32 = 2; ghost let (a, b) = pair; }";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(tree.iter().filter(|line| line.as_str() == "LET_STMT").count(), 3);
    assert_eq!(tree.iter().filter(|line| line.starts_with("GHOST_KW")).count(), 3);
    let (_, errors) = parse_lines("fn f() { ghost let x: i32; let y: i32; }", Edition::CURRENT);
    assert_eq!(errors.len(), 1);
    assert!(errors[0].contains("`ghost let` statement requires an initializer (`= <expr>`)"));
}

#[test]
fn verification_names_remain_identifiers_and_record_paths() {
    let text = "struct spec; struct proof; struct ghost;
        const spec: u32 = 1; const proof: u32 = 1; const ghost: u32 = 1;
        default const ghost: u32 = 1;
        fn f() { let ghost = 1; ghost(); ghost = 2; ghost::x();
                 let a = ghost { a: 1 }; let b = proof { a: 1 }; }";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(tree.iter().filter(|line| line.as_str() == "CONST").count(), 4);
    assert_eq!(tree.iter().filter(|line| line.as_str() == "RECORD_EXPR").count(), 2);
    for kw in ["GHOST_KW", "PROOF_KW", "SPEC_KW"] {
        assert!(!tree.iter().any(|line| line.starts_with(kw)), "{tree:?}");
    }
}

#[test]
fn verification_blocks_are_block_like_except_in_conditions() {
    use crate::{Extensions, LexedStr, Step, SyntaxKind, TopEntryPoint, VerificationEnabled};
    let text = "proof fn f() {
        ghost { proof { } }
        proof { ghost let x = 1; }
        let x = ghost { 1 };
        let y = proof { 2 };
        if ghost { }
        match proof { true => (), false => () }
    }";
    let input = LexedStr::new(Edition::CURRENT, text).to_input(Edition::CURRENT);
    assert_eq!(input.tokens().verification(), VerificationEnabled::Disabled);
    let tokens = input
        .tokens()
        .with_verification(VerificationEnabled::Enabled)
        .with_extensions(Extensions::NONE)
        .without_first_fragment()
        .ignoring_fragments();
    assert!(tokens.verification().is_enabled());
    let output = TopEntryPoint::SourceFile.parse(tokens);
    let mut kinds = Vec::<SyntaxKind>::new();
    for step in output.iter() {
        match step {
            Step::Enter { kind } | Step::Token { kind, .. } => kinds.push(kind),
            Step::Error { msg } => panic!("{msg}"),
            Step::Exit | Step::FloatSplit { .. } => {}
        }
    }
    for (kind, expected) in [(SyntaxKind::GHOST_KW, 2), (SyntaxKind::PROOF_KW, 3)] {
        assert_eq!(
            kinds
                .windows(2)
                .filter(|pair| pair[0] == SyntaxKind::BLOCK_EXPR && pair[1] == kind)
                .count(),
            expected
        );
    }
    for kw in [SyntaxKind::IF_KW, SyntaxKind::MATCH_KW] {
        assert!(kinds.windows(2).any(|pair| pair == [kw, SyntaxKind::PATH_EXPR]));
    }
}

#[test]
fn delegation_paths_follow_a_completed_where_predicate() {
    for text in [
        "impl T for S where U: Copy by ::module::value;",
        "impl T for S where U: Copy by <S as A>::VALUE;",
    ] {
        let (tree, errors) = parse_lines(text, Edition::CURRENT);
        assert!(errors.is_empty(), "{text}: {errors:?}");
        assert!(has_run(&tree, &["IMPL_DELEGATE", "BY_KW \"by\""]), "{tree:?}");
    }

    let text = "impl T for S where U: Copy, by::Value: Clone {}";
    let (tree, errors) = parse_lines(text, Edition::CURRENT);
    assert!(errors.is_empty(), "{text}: {errors:?}");
    assert!(!tree.iter().any(|node| node == "IMPL_DELEGATE"));

    let (_, errors) = parse_lines("fn f() where U: Copy by::Value: Clone {}", Edition::CURRENT);
    assert!(errors.iter().any(|msg| msg.contains("expected comma")), "{errors:?}");
}

#[test]
fn comma_before_a_clause_preserves_predicate_starters() {
    for predicate in ["(b)", "!(b)", "-x < 0", "*ptr", "&x", "[true]", "b", "true"] {
        let text = format!("fn f() requires a, ensures {predicate} {{}}");
        let (tree, errors) = parse_lines(&text, Edition::CURRENT);
        assert!(errors.is_empty(), "{text}: {errors:?}");
        assert_eq!(tree.iter().filter(|line| line.as_str() == "SPEC_CLAUSE").count(), 2, "{text}");
    }
}

#[test]
fn comma_before_a_clause_accepts_path_predicates() {
    for text in [
        "fn f() requires true, ensures ::flags::OK {}",
        "fn f() requires true, ensures <S as T>::OK {}",
    ] {
        let (tree, errors) = parse_lines(text, Edition::CURRENT);
        assert!(errors.is_empty(), "{text}: {errors:?}");
        assert_eq!(tree.iter().filter(|line| line.as_str() == "SPEC_CLAUSE").count(), 2, "{text}");
    }
}

#[test]
fn clause_keywords_can_be_predicate_names() {
    for predicates in [
        "ensures",
        "true, ensures",
        "true, ensures, false",
        "true, ensures && true",
        "true, ensures != false",
        "true, ensures < 5",
        "true, ensures.ready()",
    ] {
        let text = format!("fn f(ensures: bool) requires {predicates} {{}}");
        let (tree, errors) = parse_lines(&text, Edition::CURRENT);
        assert!(errors.is_empty(), "{text}: {errors:?}");
        assert_eq!(tree.iter().filter(|line| line.as_str() == "SPEC_CLAUSE").count(), 1);
        assert!(tree.iter().any(|line| line == "PATH_EXPR"), "{tree:?}");
    }
    let (tree, errors) = parse_lines("fn f() requires true, ensures !false {}", Edition::CURRENT);
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(tree.iter().filter(|line| line.as_str() == "SPEC_CLAUSE").count(), 2);
}

#[test]
fn empty_contract_requires_a_predicate() {
    let (_, errors) = parse_lines("fn f() requires {}", Edition::CURRENT);
    assert!(errors.iter().any(|msg| msg.contains("expected a contract expression")));
}
