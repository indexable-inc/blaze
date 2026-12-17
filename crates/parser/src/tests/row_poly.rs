//! Open row-polymorphic structural records (`{ pos: Pos, vel: Vel, ..R }`) and `Lacks`
//! disjointness bounds (`where R: Lacks<"hp">`, `where R: Lacks<hp>`, `fn f<R: Lacks<"hp">>`).

use crate::{BlazeEdition, Edition, Extensions, LexedStr, StrStep, SyntaxKind, Tokens, TopEntryPoint};

#[derive(Clone, Copy, PartialEq, Eq)]
enum StepExpect<'a> {
    Enter(SyntaxKind),
    Token(SyntaxKind, &'a str),
}

fn check_records_parse(text: &str, expected_run: &[StepExpect<'_>]) {
    check_parse(text, Extensions::RECORDS, expected_run);
}

fn check_parse(text: &str, extensions: Extensions, expected_run: &[StepExpect<'_>]) {
    let edition = Edition::CURRENT;
    let lexed = LexedStr::new(edition, text);
    let input = lexed.to_input(edition);
    let tokens = Tokens::from(&input).with_extensions(extensions);
    let output = TopEntryPoint::SourceFile.parse(tokens);

    let mut matched = 0usize;
    let mut found = expected_run.is_empty();
    lexed.intersperse_trivia(&output, &mut |step| {
        let cur = match step {
            StrStep::Token { kind, text } => StepExpect::Token(kind, text),
            StrStep::Enter { kind } => StepExpect::Enter(kind),
            StrStep::Exit => return,
            StrStep::Error { msg, pos } => {
                panic!("{text}: parse error {pos}: {msg}");
            }
        };
        if !found {
            if expected_run.get(matched) == Some(&cur) {
                matched += 1;
                if matched == expected_run.len() {
                    found = true;
                }
            } else if expected_run.first() == Some(&cur) {
                matched = 1;
            } else {
                matched = 0;
            }
        }
    });
    for (token, msg) in lexed.errors() {
        let pos = lexed.text_start(token);
        panic!("{text}: lex error {pos}: {msg}");
    }
    assert!(found, "{text}: expected syntax run was not produced");
}

fn check_parse_subseq(text: &str, extensions: Extensions, expected: &[StepExpect<'_>]) {
    let edition = Edition::CURRENT;
    let lexed = LexedStr::new(edition, text);
    let input = lexed.to_input(edition);
    let tokens = Tokens::from(&input).with_extensions(extensions);
    let output = TopEntryPoint::SourceFile.parse(tokens);

    let mut matched = 0usize;
    lexed.intersperse_trivia(&output, &mut |step| {
        let cur = match step {
            StrStep::Token { kind, text } => StepExpect::Token(kind, text),
            StrStep::Enter { kind } => StepExpect::Enter(kind),
            StrStep::Exit => return,
            StrStep::Error { msg, pos } => {
                panic!("{text}: parse error {pos}: {msg}");
            }
        };
        if expected.get(matched) == Some(&cur) {
            matched += 1;
        }
    });
    for (token, msg) in lexed.errors() {
        let pos = lexed.text_start(token);
        panic!("{text}: lex error {pos}: {msg}");
    }
    assert_eq!(matched, expected.len(), "{text}: expected syntax subsequence was not produced");
}

#[test]
fn explicit_record_literals_are_enabled_by_blaze_2026_11() {
    let extensions = BlazeEdition::Blaze2026_11.default_extensions();
    for text in [
        r#"fn f() { .{ a: 1, b: "hi" } }"#,
        "fn f() { .{ a, b } }",
        "fn f() { .{ a: 1, ..base } }",
        "fn f() { .{ .. } }",
        "fn f() { .{} }",
    ] {
        check_parse(text, extensions, &[
            StepExpect::Enter(SyntaxKind::RECORD_EXPR),
            StepExpect::Token(SyntaxKind::DOT, "."),
            StepExpect::Enter(SyntaxKind::RECORD_EXPR_FIELD_LIST),
        ]);
    }

    check_parse("fn f() { { a: 1 } }", extensions, &[
        StepExpect::Enter(SyntaxKind::RECORD_EXPR),
        StepExpect::Enter(SyntaxKind::RECORD_EXPR_FIELD_LIST),
    ]);

    let text = "fn f() { .{ a: 1 } }";
    for edition in Edition::iter() {
        let lexed = LexedStr::new(edition, text);
        let input = lexed.to_input(edition);
        let tokens = Tokens::from(&input).with_extensions(Extensions::NONE);
        let output = TopEntryPoint::SourceFile.parse(tokens);
        let mut error = false;
        lexed.intersperse_trivia(&output, &mut |step| match step {
            StrStep::Enter { kind: SyntaxKind::RECORD_EXPR } => panic!("record parsed in {edition:?}"),
            StrStep::Error { .. } => error = true,
            StrStep::Enter { .. } | StrStep::Exit | StrStep::Token { .. } => {}
        });
        assert!(error, "{edition:?} must reject the dot-brace opener");
    }
}

#[test]
fn comptime_functions_parse_typed_string_parameters() {
    let extensions = BlazeEdition::Blaze2026_11.default_extensions();
    check_parse("comptime fn route_id(s: &str) -> u32 { 1 }", extensions, &[
        StepExpect::Enter(SyntaxKind::FN),
        StepExpect::Token(SyntaxKind::COMPTIME_KW, "comptime"),
    ]);
    check_parse("comptime fn parse_tag(comptime tag: &str) -> usize { 0 }", extensions, &[
        StepExpect::Enter(SyntaxKind::PARAM),
        StepExpect::Token(SyntaxKind::COMPTIME_KW, "comptime"),
    ]);
}

#[test]
fn inferred_enum_literals_and_patterns_are_enabled_by_blaze_2026_11() {
    let extensions = BlazeEdition::Blaze2026_11.default_extensions();
    assert!(extensions.enum_literals());

    // Unit variant `.Precompiled` -> PATH_EXPR { DOT, NAME_REF("Precompiled") }
    check_parse("fn f() { let _ = .Precompiled; }", extensions, &[
        StepExpect::Enter(SyntaxKind::PATH_EXPR),
        StepExpect::Token(SyntaxKind::DOT, "."),
        StepExpect::Enter(SyntaxKind::NAME_REF),
        StepExpect::Token(SyntaxKind::IDENT, "Precompiled"),
    ]);

    // Tuple variant `.Some(1)` and nested `.Standalone(.{ link: .Full })`
    check_parse("fn f() { let _ = .Some(1); }", extensions, &[
        StepExpect::Enter(SyntaxKind::CALL_EXPR),
        StepExpect::Enter(SyntaxKind::PATH_EXPR),
        StepExpect::Token(SyntaxKind::DOT, "."),
        StepExpect::Enter(SyntaxKind::NAME_REF),
        StepExpect::Token(SyntaxKind::IDENT, "Some"),
    ]);
    check_parse("fn f() { let _ = .Standalone(.{ link: .Full }); }", extensions, &[
        StepExpect::Enter(SyntaxKind::RECORD_EXPR),
        StepExpect::Token(SyntaxKind::DOT, "."),
        StepExpect::Enter(SyntaxKind::RECORD_EXPR_FIELD_LIST),
    ]);

    // Struct variant `.Standalone { link: .Incremental }`
    check_parse("fn f() { let _ = .Standalone { link: .Incremental }; }", extensions, &[
        StepExpect::Enter(SyntaxKind::RECORD_EXPR),
        StepExpect::Token(SyntaxKind::DOT, "."),
        StepExpect::Enter(SyntaxKind::NAME_REF),
        StepExpect::Token(SyntaxKind::IDENT, "Standalone"),
        StepExpect::Enter(SyntaxKind::RECORD_EXPR_FIELD_LIST),
    ]);

    // Record literal containing inferred enum variants
    check_parse("fn f() { let _ = .{ emit: .Precompiled, profile: .Release }; }", extensions, &[
        StepExpect::Enter(SyntaxKind::RECORD_EXPR),
        StepExpect::Token(SyntaxKind::DOT, "."),
        StepExpect::Enter(SyntaxKind::RECORD_EXPR_FIELD_LIST),
    ]);

    // Patterns in `match`: unit, tuple, and struct variants
    check_parse(
        "fn f(m: Mode) -> u32 { match m { .Jit => 1, .Some(x) => x, .Standalone { link } => link } }",
        extensions,
        &[
            StepExpect::Enter(SyntaxKind::PATH_PAT),
            StepExpect::Token(SyntaxKind::DOT, "."),
            StepExpect::Enter(SyntaxKind::NAME_REF),
            StepExpect::Token(SyntaxKind::IDENT, "Jit"),
        ],
    );
    check_parse(
        "fn f(m: Mode) -> u32 { match m { .Some(x) => x, .Standalone { link } => link } }",
        extensions,
        &[
            StepExpect::Enter(SyntaxKind::TUPLE_STRUCT_PAT),
            StepExpect::Token(SyntaxKind::DOT, "."),
            StepExpect::Enter(SyntaxKind::NAME_REF),
            StepExpect::Token(SyntaxKind::IDENT, "Some"),
        ],
    );
    check_parse(
        "fn f(m: Mode) -> u32 { match m { .Standalone { link } => link } }",
        extensions,
        &[
            StepExpect::Enter(SyntaxKind::RECORD_PAT),
            StepExpect::Token(SyntaxKind::DOT, "."),
            StepExpect::Enter(SyntaxKind::NAME_REF),
            StepExpect::Token(SyntaxKind::IDENT, "Standalone"),
        ],
    );

    // Control-flow disambiguation: `if mode == .Jit { 1 } else { 2 }` must not treat `{ 1 }` as
    // a struct variant field list, and ranges / field access / dot-brace records remain intact.
    for clean in [
        "fn f(mode: Mode) -> u32 { if mode == .Jit { 1 } else { 2 } }",
        "fn f(xs: &[u8]) { let _ = (1..10, ..10, ..=10, &xs[..]); }",
        "fn f(foo: Foo) { let _ = (foo.bar, foo.0, .{ a: 1 }); }",
        "fn f() { let _ = .. .method(); }",
    ] {
        let lexed = LexedStr::new(Edition::CURRENT, clean);
        let input = lexed.to_input(Edition::CURRENT);
        let tokens = Tokens::from(&input).with_extensions(extensions);
        let output = TopEntryPoint::SourceFile.parse(tokens);
        lexed.intersperse_trivia(&output, &mut |step| {
            if let StrStep::Error { msg, .. } = step {
                panic!("{clean}: unexpected parse error: {msg}");
            }
        });
    }

    // Standard Rust 2015-2024 (Extensions::NONE) must reject leading-dot variant syntax.
    for rejected in [
        "fn f() { let _ = .Precompiled; }",
        "fn f() { let _ = .Some(1); }",
        "fn f() { let _ = .Standalone { link: 1 }; }",
        "fn f(m: Mode) { match m { .Jit => {} } }",
    ] {
        for edition in Edition::iter() {
            let lexed = LexedStr::new(edition, rejected);
            let input = lexed.to_input(edition);
            let tokens = Tokens::from(&input).with_extensions(Extensions::NONE);
            let output = TopEntryPoint::SourceFile.parse(tokens);
            let mut error = false;
            lexed.intersperse_trivia(&output, &mut |step| {
                if let StrStep::Error { .. } = step {
                    error = true;
                }
            });
            assert!(error, "{edition:?} must reject inferred enum syntax: {rejected}");
        }
    }
}

#[test]
fn open_row_record_types_and_lacks_predicates_parse_cleanly() {
    for text in [
        "fn move_sys<R>(e: &mut { pos: Pos, vel: Vel, ..R }) {}",
        "fn id_open<R>(e: { pos: f32, vel: f32, ..R }) -> { pos: f32, vel: f32, ..R } { e }",
        "fn add_hp<R>(e: { pos: f32, ..R }) -> { hp: i32, pos: f32, ..R } where R: Lacks<\"hp\"> { { hp: 100, ..e } }",
        "fn add_hp_ident<R: Lacks<hp>>(e: { pos: f32, ..R }) -> { hp: i32, pos: f32, ..R } { { hp: 100, ..e } }",
        "fn multi_lacks<R>(e: { pos: f32, ..R }) where R: Lacks<\"hp\"> + Lacks<\"mp\"> {}",
        "fn view_on_open<R>(e: &{ pos: Pos, vel: Vel, ..R }.{pos, mut vel}) {}",
        "fn where_open_record<R>(e: { pos: f32, ..R }) where { pos: f32, ..R }: Copy {}",
        "fn out_open_record<R>(e: &out { pos: f32, ..R }) {}",
        "fn tail_only<R>(e: { ..R }) -> { ..R } { e }",
        "fn closed_with_defaults(p: { a: u32, b: bool = false }) { let { a, .. } = p; }",
    ] {
        check_records_parse(text, &[]);
    }

    check_records_parse(
        "fn move_sys<R>(e: &mut { pos: Pos, vel: Vel, ..R }) {}",
        &[
            StepExpect::Enter(SyntaxKind::RECORD_FIELD),
            StepExpect::Token(SyntaxKind::DOT2, ".."),
            StepExpect::Enter(SyntaxKind::PATH_TYPE),
        ],
    );

    // Ensure `where T: Copy, { ... }` still treats `{` as the function body, NOT a where-predicate.
    check_records_parse(
        "fn body_after_where<T>() where T: Copy, { let x = 1; }",
        &[StepExpect::Enter(SyntaxKind::BLOCK_EXPR), StepExpect::Enter(SyntaxKind::STMT_LIST)],
    );
}

#[test]
fn record_type_omission_and_value_multi_spread_parse_cleanly() {
    let extensions = BlazeEdition::Blaze2026_11.default_extensions();

    for text in [
        "type Narrow = { ..A, -b };",
        "type Composed = { ..A, ..B, -b, -c, d: i32 };",
        "type GenericArg = Vec<{ ..A, -b }>;",
        "type UnionComposed = { ..A, -b } | { ..C, d: i32 };",
        "fn merge(a: A, b: B) { let _r1 = .{ ..a, ..b }; let _r2 = .{ ..a, ..b, c: 3 }; let _r3 = .{ c: 3, ..a, ..b, }; }",
        "fn single_fru(base: Foo) -> Foo { Foo { x: 1, ..base } }",
    ] {
        check_parse(text, extensions, &[]);
    }

    // Verify `-b` inside a record type produces a `RECORD_FIELD` carrying `MINUS` + `NAME`.
    check_parse(
        "type Narrow = { ..A, -b };",
        extensions,
        &[
            StepExpect::Enter(SyntaxKind::RECORD_FIELD),
            StepExpect::Token(SyntaxKind::MINUS, "-"),
            StepExpect::Enter(SyntaxKind::NAME),
            StepExpect::Token(SyntaxKind::IDENT, "b"),
        ],
    );

    // Verify `{ ..A, -b } | { ..C, d: i32 }` builds a `UNION_TYPE` of two `RECORD_TYPE`s.
    check_parse_subseq(
        "type U = { ..A, -b } | { ..C, d: i32 };",
        extensions,
        &[
            StepExpect::Enter(SyntaxKind::UNION_TYPE),
            StepExpect::Enter(SyntaxKind::RECORD_TYPE),
            StepExpect::Token(SyntaxKind::MINUS, "-"),
            StepExpect::Token(SyntaxKind::PIPE, "|"),
            StepExpect::Enter(SyntaxKind::RECORD_TYPE),
        ],
    );

    // Verify `.{ ..a, ..b, c: 3 }` emits two `DOT2` tokens and a `RECORD_EXPR_FIELD` inside
    // one `RECORD_EXPR_FIELD_LIST`.
    check_parse_subseq(
        "fn merge(a: A, b: B) { let _r = .{ ..a, ..b, c: 3 }; }",
        extensions,
        &[
            StepExpect::Enter(SyntaxKind::RECORD_EXPR),
            StepExpect::Enter(SyntaxKind::RECORD_EXPR_FIELD_LIST),
            StepExpect::Token(SyntaxKind::DOT2, ".."),
            StepExpect::Token(SyntaxKind::DOT2, ".."),
            StepExpect::Enter(SyntaxKind::RECORD_EXPR_FIELD),
        ],
    );
}

#[test]
fn regex_pattern_literals_parse_in_blaze_edition_and_leave_plain_rust_untouched() {
    let extensions = BlazeEdition::Blaze2026_11.default_extensions();
    let src = r##"fn content_type(name: &str) -> &str {
        match name {
            re".*\.tar\.gz" => "application/gzip",
            re"/v(?<ver>[0-9]+)" => "api",
            re#".*\.bzex01"# => "application/x-blaze-bundle",
            _ => "application/octet-stream",
        }
    }"##;

    check_parse(src, extensions, &[
        StepExpect::Enter(SyntaxKind::REGEX_PAT),
        StepExpect::Token(SyntaxKind::REGEX_STRING, r#"re".*\.tar\.gz""#),
    ]);
    check_parse(src, extensions, &[
        StepExpect::Enter(SyntaxKind::REGEX_PAT),
        StepExpect::Token(SyntaxKind::REGEX_STRING, r#"re"/v(?<ver>[0-9]+)""#),
    ]);
    check_parse(src, extensions, &[
        StepExpect::Enter(SyntaxKind::REGEX_PAT),
        StepExpect::Token(SyntaxKind::REGEX_STRING, r##"re#".*\.bzex01"#"##),
    ]);

    // Plain Rust 2024 (`Extensions::NONE`) must reject `re"..."` patterns.
    {
        let lexed = LexedStr::new(Edition::Edition2024, src);
        let input = lexed.to_input(Edition::Edition2024);
        let tokens = Tokens::from(&input).with_extensions(Extensions::NONE);
        let output = TopEntryPoint::SourceFile.parse(tokens);
        let mut saw_error = false;
        lexed.intersperse_trivia(&output, &mut |step| {
            if let StrStep::Error { .. } = step {
                saw_error = true;
            }
        });
        assert!(saw_error, "plain Rust 2024 must reject `re\"...\"` pattern literals");
    }

    // Plain Rust 2024 raw strings `r"..."` and `re` identifiers stay 100% untouched.
    let plain = r#"fn f(s: &str) -> usize {
        let re = r".*\.tar\.gz";
        match s {
            r".*\.tar\.gz" => re.len(),
            re => re.len(),
        }
    }"#;
    check_parse(plain, Extensions::NONE, &[
        StepExpect::Enter(SyntaxKind::LITERAL_PAT),
        StepExpect::Enter(SyntaxKind::LITERAL),
        StepExpect::Token(SyntaxKind::STRING, r#"r".*\.tar\.gz""#),
    ]);
}

#[test]
fn inline_struct_field_defaults_and_inferred_record_literal_parse_cleanly() {
    let extensions = BlazeEdition::Blaze2026_11.default_extensions();
    let src = r#"
struct ConnectOpts<'a> {
    host: &'a str,
    port: u16 = 443,
    tls: bool = true,
}

fn demo() {
    connect(.{ host: "ix.dev" });
    connect(ConnectOpts { host: "ix.dev", port: 8443 });
}
"#;

    check_parse(src, extensions, &[
        StepExpect::Enter(SyntaxKind::CONST_ARG),
        StepExpect::Enter(SyntaxKind::LITERAL),
        StepExpect::Token(SyntaxKind::INT_NUMBER, "443"),
    ]);
    check_parse(src, extensions, &[
        StepExpect::Enter(SyntaxKind::CONST_ARG),
        StepExpect::Enter(SyntaxKind::LITERAL),
        StepExpect::Token(SyntaxKind::TRUE_KW, "true"),
    ]);
    check_parse(src, extensions, &[
        StepExpect::Enter(SyntaxKind::RECORD_EXPR),
        StepExpect::Token(SyntaxKind::DOT, "."),
        StepExpect::Enter(SyntaxKind::RECORD_EXPR_FIELD_LIST),
        StepExpect::Token(SyntaxKind::L_CURLY, "{"),
    ]);

    // Plain Rust 2024 (`Extensions::NONE`) must reject `.{ host: "ix.dev" }` while keeping
    // standard Rust struct literals completely untouched.
    {
        let lexed = LexedStr::new(Edition::Edition2024, r#"fn demo() { connect(.{ host: "ix.dev" }); }"#);
        let input = lexed.to_input(Edition::Edition2024);
        let tokens = Tokens::from(&input).with_extensions(Extensions::NONE);
        let output = TopEntryPoint::SourceFile.parse(tokens);
        let mut saw_error = false;
        lexed.intersperse_trivia(&output, &mut |step| {
            if let StrStep::Error { .. } = step {
                saw_error = true;
            }
        });
        assert!(saw_error, "plain Rust 2024 must reject `.{{ host: \"ix.dev\" }}`");
    }

    check_parse(
        r#"struct Plain<'a> { host: &'a str, port: u16 } fn f() -> Plain<'static> { Plain { host: "ix.dev", port: 443 } }"#,
        Extensions::NONE,
        &[
            StepExpect::Enter(SyntaxKind::RECORD_EXPR_FIELD),
            StepExpect::Enter(SyntaxKind::NAME_REF),
            StepExpect::Token(SyntaxKind::IDENT, "port"),
        ],
    );
}
