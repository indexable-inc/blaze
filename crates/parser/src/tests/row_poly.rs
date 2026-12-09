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
            _ => {}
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
