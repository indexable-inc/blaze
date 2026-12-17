//! Parser tests for Track U55 ergonomics (100% Rust superset, zero conflict):
//! - Kotlin Elvis operator `lhs ?: rhs` + scoped `try { ... } ?: default`
//! - Rust `?.` (`(x?).field`) and `??` (`(x?)?`) zero-regression checks
//! - Trait delegation `impl Trait for Wrapper by self.inner;` / `{ ... }` (contextual `by`)
//! - Function pipe operator `x |> double |> add(3)`
//! - Zig-style `errdefer { ... }` / `errdefer expr;` (contextual `errdefer`)
//! - Expression string interpolation `f"hello {user.name} ({items.len()})"`

use crate::{Edition, LexedStr, StrStep, TopEntryPoint};

fn parse_tree(text: &str) -> (Vec<String>, Vec<String>) {
    let lexed = LexedStr::new(Edition::Edition2024, text);
    let input = lexed.to_input(Edition::Edition2024);
    let output = TopEntryPoint::SourceFile.parse(input.tokens());
    let mut tree = Vec::new();
    let mut errors = Vec::new();
    lexed.intersperse_trivia(&output, &mut |step| match step {
        StrStep::Enter { kind } => tree.push(format!("{kind:?}")),
        StrStep::Token { kind, text } => tree.push(format!("{kind:?} {text:?}")),
        StrStep::Error { msg, .. } => errors.push(msg.to_owned()),
        StrStep::Exit => {}
    });
    (tree, errors)
}

fn has_run(tree: &[String], run: &[&str]) -> bool {
    tree.windows(run.len()).any(|w| w.iter().zip(run).all(|(a, b)| a == b))
}

#[test]
fn elvis_operator_and_try_block_parse_without_breaking_rust_try() {
    let src = r#"
        fn demo(a: Option<i32>, b: Option<i32>, user: Option<User>) -> i32 {
            let x = a ?: 0;
            let chained = a ?: b ?: 42;
            let eq = a ?: 0 == b ?: 0;
            let arith = a ?: 1 + 2;
            let tight = a?:0;
            let scoped = try { user?.profile?.age } ?: 18;
            let _early = a ?: return 0;
            try { user?.profile?.age } ?: scoped + x + chained + arith + tight + if eq { 1 } else { 0 }
        }
    "#;
    let (tree, errors) = parse_tree(src);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(
        tree.iter().filter(|it| *it == "QUESTION_COLON \"?:\"").count(),
        9,
        "expected 9 Elvis operators: {tree:#?}"
    );
    assert_eq!(
        tree.iter().filter(|it| *it == "TRY_BLOCK_MODIFIER").count(),
        2,
        "expected 2 `try` blocks: {tree:#?}"
    );

    // Rule 4 `superset-of-rust`: standard Rust `foo()?.bar`, `x??`, and `?::core::marker::Sized`
    // MUST stay 100% untouched and never emit `QUESTION_COLON`.
    let rust_control = r#"
        fn check<T: ?::core::marker::Sized>(r: Result<Result<Option<i32>, ()>, ()>) -> Result<Option<i32>, ()> {
            let inner = r??;
            let _ = inner.map(|v| v + 1);
            let _ = Ok::<Option<i32>, ()>(inner)?.as_ref();
            Ok(inner)
        }
    "#;
    let (ctrl_tree, ctrl_errors) = parse_tree(rust_control);
    assert!(ctrl_errors.is_empty(), "{ctrl_errors:#?}\n{ctrl_tree:#?}");
    assert!(
        !ctrl_tree.iter().any(|it| it.starts_with("QUESTION_COLON")),
        "standard Rust `?.`, `??`, and `?::` must never produce QUESTION_COLON: {ctrl_tree:#?}"
    );
    assert_eq!(
        ctrl_tree.iter().filter(|it| *it == "TRY_EXPR").count(),
        3,
        "expected 3 TRY_EXPR nodes (`r??` + `Ok(...)?.as_ref()`): {ctrl_tree:#?}"
    );
}

#[test]
fn trait_delegation_by_clause_and_contextual_by_ident() {
    let src = r#"
        trait Greeter {
            fn greet(&self, who: &str) -> i32;
            fn bye(&self) -> i32;
        }
        struct Inner;
        struct Wrapper { inner: Inner }
        impl Greeter for Wrapper by self.inner;
        impl Greeter for Wrapper by self.inner {
            fn bye(&self) -> i32 { 0 }
        }
        impl<T: Greeter> Greeter for (T,) where T: Clone by self.0;
        impl<T: Greeter> Greeter for (T, i32) where T: Clone, by self.0;
        impl<T: Greeter> Greeter for [T; 1] by self[0] where T: Clone {}
    "#;
    let (tree, errors) = parse_tree(src);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(
        tree.iter().filter(|it| *it == "IMPL_DELEGATE").count(),
        5,
        "expected 5 IMPL_DELEGATE clauses: {tree:#?}"
    );
    assert_eq!(
        tree.iter().filter(|it| *it == "BY_KW \"by\"").count(),
        5,
        "expected 5 contextual BY_KW tokens: {tree:#?}"
    );

    // Contextual keyword control: `by` remains a valid variable, function, parameter, and type name.
    let ident_src = r#"
        struct by;
        trait T {}
        impl T for by {}
        fn by(by: i32) -> i32 {
            let by = by + 42;
            by
        }
    "#;
    let (id_tree, id_errors) = parse_tree(ident_src);
    assert!(id_errors.is_empty(), "{id_errors:#?}\n{id_tree:#?}");
    assert!(
        !id_tree.iter().any(|it| it == "IMPL_DELEGATE" || it.starts_with("BY_KW")),
        "`by` as an identifier or self-type must never become BY_KW/IMPL_DELEGATE: {id_tree:#?}"
    );
}

#[test]
fn pipe_operator_parses_left_associative_and_composes_with_elvis() {
    let src = r#"
        fn demo(x: i32) -> i32 {
            let a = x |> double |> add(3);
            let b = x + 1 |> double == 10;
            let c = x |> find_opt ?: 99;
            if b { a + c } else { c }
        }
    "#;
    let (tree, errors) = parse_tree(src);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(
        tree.iter().filter(|it| *it == "PIPE_GT \"|>\"").count(),
        4,
        "expected 4 PIPE_GT tokens: {tree:#?}"
    );
    assert_eq!(
        tree.iter().filter(|it| *it == "QUESTION_COLON \"?:\"").count(),
        1,
        "expected 1 QUESTION_COLON token: {tree:#?}"
    );
}

#[test]
fn postfix_match_keeps_the_receiver_and_chains_suffixes() {
    let (tree, errors) = parse_tree(r#"
        fn f() {
            x.match { 0 => 1, _ => 2 };
            x.foo().match { Some(v) => v, None => 0 }.bar();
            x.0.match { _ => work() }.await.do? + 1;
            #[outer] x.match { #![inner] #[arm] v if p(v) => v.match { _ => 1 }, _ => 2 };
            match x.field { _ => x.r#match() };
        }
    "#);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "MATCH_EXPR").count(), 6);
    assert_eq!(tree.iter().filter(|it| *it == "MATCH_ARM_LIST").count(), 6);
    assert!(has_run(&tree, &["DOT \".\"", "MATCH_KW \"match\""]));
    assert!(has_run(&tree, &["METHOD_CALL_EXPR", "MATCH_EXPR", "METHOD_CALL_EXPR"]));
    assert!(has_run(&tree, &[
        "BIN_EXPR", "TRY_EXPR", "DO_EXPR", "AWAIT_EXPR", "MATCH_EXPR", "FIELD_EXPR",
    ]));
    assert!(has_run(&tree, &["MATCH_EXPR", "MATCH_KW \"match\""]));
}

#[test]
fn long_pipes_and_postfix_matches_parse_iteratively() {
    for suffix in [" |> f", ".match { _ => x }", " |> match { _ => x }"] {
        let src = format!("fn f() {{ x{}; }}", suffix.repeat(2_048));
        let errors = super::parse_errors_only(TopEntryPoint::SourceFile, &src);
        assert!(errors.is_empty(), "{suffix}: {:?}", errors.first());
    }
}

#[test]
fn postfix_match_missing_arms_recovers_at_semicolon() {
    let (tree, errors) = parse_tree("fn f() { x.match; y.match { _ => 1 }; }");
    assert!(errors.iter().any(|msg| msg == "expected `{`"), "{errors:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "MATCH_ARM_LIST").count(), 1);
}

#[test]
fn joint_pipe_chains_calls_placeholders_and_match_arms() {
    let (tree, errors) = parse_tree("fn f() { x|>f(a, _)|>match { _ => 1 }.bar() |> g; }");
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert!(has_run(&tree, &["BIN_EXPR", "METHOD_CALL_EXPR", "MATCH_EXPR", "BIN_EXPR"]));
    assert!(has_run(&tree, &["PIPE_GT \"|>\"", "MATCH_KW \"match\""]));
    assert_eq!(tree.iter().filter(|it| *it == "UNDERSCORE_EXPR").count(), 1);

    for value in ["y", "{ value }", "{ value }.method()", "{ value } + 1", "{}"] {
        let text = format!("fn f() {{ x|>match {value} {{ _ => f }}; }}");
        let (tree, errors) = parse_tree(&text);
        assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
        assert!(has_run(&tree, &["PIPE_GT \"|>\"", "MATCH_EXPR", "MATCH_KW \"match\""]));
    }

    for text in ["fn f() { x | > f; }", "fn f() { x |/**/> f; }"] {
        let (tree, errors) = parse_tree(text);
        assert!(!errors.is_empty(), "{tree:#?}");
        assert!(!tree.iter().any(|it| it.starts_with("PIPE_GT")), "{tree:#?}");
    }
}

#[test]
fn match_suffixes_leave_the_condition_body_intact() {
    let (tree, errors) = parse_tree(r#"
        fn f() {
            if x.match { true => true, false => false } {}
            if x |> match { Some(v) if p(v) => true, _ => false } {}
            if x|>match {} {}
            if x|>match { #![inner] } { work(); }
            if x|>match {} { _ => f } {}
        }
    "#);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "IF_EXPR").count(), 5);
    assert_eq!(tree.iter().filter(|it| *it == "MATCH_ARM_LIST").count(), 5);
    assert!(has_run(&tree, &["PIPE_GT \"|>\"", "MATCH_KW \"match\""]));
    assert!(has_run(&tree, &["PIPE_GT \"|>\"", "MATCH_EXPR", "MATCH_KW \"match\""]));

    let (tree, errors) = parse_tree("fn f() { match x|>match {} { _ => 1 } }");
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert!(has_run(&tree, &["PIPE_GT \"|>\"", "MATCH_KW \"match\""]));

    let (tree, errors) = parse_tree("fn f() { if x|>match {} {} { work(); } }");
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert!(has_run(&tree, &["PIPE_GT \"|>\"", "MATCH_EXPR", "MATCH_KW \"match\""]));
}

#[test]
fn errdefer_block_and_expr_and_contextual_ident() {
    let src = r#"
        fn load() -> Result<i32, ()> {
            errdefer { cleanup_block(); }
            errdefer close_fd(1);
            Ok(42)
        }
    "#;
    let (tree, errors) = parse_tree(src);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(
        tree.iter().filter(|it| *it == "ERRDEFER_EXPR").count(),
        2,
        "expected 2 ERRDEFER_EXPR nodes: {tree:#?}"
    );
    assert!(
        has_run(&tree, &["ERRDEFER_EXPR", "ERRDEFER_KW \"errdefer\"", "WHITESPACE \" \"", "BLOCK_EXPR"]),
        "expected block form of errdefer: {tree:#?}"
    );

    // Contextual identifier control: `errdefer` remains a normal identifier/path/macro outside statement head.
    let ident_src = r#"
        fn errdefer(x: i32) -> i32 {
            let errdefer = x + 1;
            let a = errdefer - 1;
            let b = errdefer * 2;
            let c = errdefer < 5 || errdefer != 0;
            let d = errdefer | 1;
            let _ = errdefer::foo();
            let _ = errdefer!(1);
            if c { errdefer(a + b + d) } else { 0 }
        }
    "#;
    let (id_tree, id_errors) = parse_tree(ident_src);
    assert!(id_errors.is_empty(), "{id_errors:#?}\n{id_tree:#?}");
    assert!(
        !id_tree.iter().any(|it| it == "ERRDEFER_EXPR" || it.starts_with("ERRDEFER_KW")),
        "`errdefer` as a regular ident/fn must never parse as ERRDEFER_EXPR: {id_tree:#?}"
    );
}

#[test]
fn f_string_interpolation_lexes_and_parses_without_affecting_plain_strings() {
    let src = r#"
        fn render(user: &User, items: &[i32]) {
            let _a = f"hello {user.name} ({items.len()})";
            let _b = f"escaped {{braces}} and {items.len():#04x}";
            let _c = f"nested {lookup("key")} and {if true { 1 } else { 2 }}";
            let _d = f"unicode \u{1f600} {'a: loop { break 'a 1; }}";
            let f = "plain string";
            let _ = f;
        }
    "#;
    let (tree, errors) = parse_tree(src);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(
        tree.iter().filter(|it| it.starts_with("F_STRING ")).count(),
        4,
        "expected 4 F_STRING tokens: {tree:#?}"
    );
    assert!(
        tree.iter().any(|it| it == "STRING \"\\\"plain string\\\"\""),
        "plain string literals must stay STRING: {tree:#?}"
    );
}
