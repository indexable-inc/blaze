//! Parser coverage for Blaze call arguments, pipes, delegation and Rust syntax compatibility.

use super::has_run;
use crate::{Edition, Extensions, LexedStr, StrStep, TopEntryPoint};

fn parse_tree(text: &str) -> (Vec<String>, Vec<String>) {
    parse_with_extensions(text, Edition::Edition2024, Extensions::NONE)
}

fn parse_with_extensions(
    text: &str,
    edition: Edition,
    extensions: Extensions,
) -> (Vec<String>, Vec<String>) {
    let lexed = LexedStr::new(edition, text);
    let input = lexed.to_input(edition);
    let output = TopEntryPoint::SourceFile.parse(input.tokens().with_extensions(extensions));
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

#[test]
fn elvis_is_removed_and_rust_try_is_preserved() {
    for extensions in [Extensions::NONE, Extensions::BLAZE_2027] {
        for src in ["fn f() { x?:0 }", "fn f() { try { x? } ?: 1 }"] {
            let (tree, errors) = parse_with_extensions(src, Edition::Edition2024, extensions);
            assert!(!errors.is_empty(), "{src}: {tree:#?}");
            assert!(!tree.iter().any(|it| it.starts_with("QUESTION_COLON")));
            assert!(tree.iter().any(|it| it == "TRY_EXPR"));
        }
    }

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
fn pipe_operator_parses_left_associative_and_composes_with_try() {
    let src = r#"
        fn demo(x: i32) -> i32 {
            let a = x |> double |> add(3);
            let b = x + 1 |> double == 10;
            let c = try { x? } |> double;
            if b { a + c } else { c }
        }
    "#;
    let (tree, errors) = parse_tree(src);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "PIPE_GT \"|>\"").count(), 4);
    assert_eq!(tree.iter().filter(|it| *it == "TRY_BLOCK_MODIFIER").count(), 1);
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
fn interpolated_strings_are_no_longer_literals() {
    for extensions in [Extensions::NONE, Extensions::BLAZE_2027] {
        for src in [
            r#"fn f() { let s = f"hello {name}"; }"#,
            r#"fn f() { match x { f"hello" => 1 } }"#,
        ] {
            let (tree, errors) = parse_with_extensions(src, Edition::Edition2024, extensions);
            assert!(!errors.is_empty(), "{src}: {tree:#?}");
            assert!(!tree.iter().any(|it| it.starts_with("F_STRING ")));
        }
    }
    let (tree, errors) = parse_tree(r#"fn f() { let f = "plain string"; }"#);
    assert!(errors.is_empty(), "{errors:#?}");
    assert!(tree.iter().any(|it| it == "STRING \"\\\"plain string\\\"\""));
}

#[test]
fn named_call_arguments_are_record_fields_in_blaze() {
    let src = r#"
        fn f() {
            foo(offset: x, len: y);
            obj.read(buf, offset: x, len: size(of: buf),);
            foo(#[a] #[b([1, 2])] r#type: 1, 92);
        }
    "#;
    let (tree, errors) = parse_with_extensions(src, Edition::Edition2024, Extensions::BLAZE_2027);
    assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
    assert_eq!(tree.iter().filter(|it| *it == "RECORD_EXPR_FIELD").count(), 6);
    assert!(has_run(&tree, &["RECORD_EXPR_FIELD", "NAME_REF", "IDENT \"offset\"", "COLON \":\""]));
    assert!(has_run(&tree, &["RECORD_EXPR_FIELD", "ATTR"]));
    assert!(has_run(&tree, &["NAME_REF", "IDENT \"r#type\"", "COLON \":\""]));
    assert!(tree.iter().any(|it| it == "METHOD_CALL_EXPR"));
}

#[test]
fn positional_arguments_keep_their_expression_shape() {
    let src = "fn f() { foo(bar::baz, 'a: { 1 }, 'b: loop { break 'b }, #[attr] 92, true); }";
    for extensions in [Extensions::NONE, Extensions::BLAZE_2027] {
        let (tree, errors) = parse_with_extensions(src, Edition::Edition2024, extensions);
        assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
        assert!(!tree.iter().any(|it| it == "RECORD_EXPR_FIELD"));
        let (tree, errors) =
            parse_with_extensions("fn f() { foo(S { a: 1 }); }", Edition::Edition2024, extensions);
        assert!(errors.is_empty(), "{errors:#?}\n{tree:#?}");
        assert_eq!(tree.iter().filter(|it| *it == "RECORD_EXPR_FIELD").count(), 1);
        assert!(tree.iter().any(|it| it == "RECORD_EXPR"));
    }
}

#[test]
fn named_argument_gate_and_recovery() {
    for edition in Edition::iter() {
        for src in ["fn f() { foo(offset: x, len: y); }", "fn f() { foo(bar:); }"] {
            let (tree, errors) = parse_with_extensions(src, edition, Extensions::NONE);
            assert!(!errors.is_empty(), "{edition:?}: {tree:#?}");
            assert!(!tree.iter().any(|it| it == "RECORD_EXPR_FIELD"));
        }
    }
    for src in ["fn f() { foo(#[attr", "fn f() { foo(true: x); }"] {
        let (tree, errors) = parse_with_extensions(src, Edition::Edition2024, Extensions::BLAZE_2027);
        assert!(!errors.is_empty(), "{src}: {tree:#?}");
        assert!(!tree.iter().any(|it| it == "RECORD_EXPR_FIELD"));
    }
}
