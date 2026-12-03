//! Open row-polymorphic structural records (`{ pos: Pos, vel: Vel, ..R }`) and `Lacks`
//! disjointness bounds (`where R: Lacks<"hp">`, `where R: Lacks<hp>`, `fn f<R: Lacks<"hp">>`).

use std::fmt::Write;

use super::has_run;
use crate::{Edition, Extensions, LexedStr, Tokens, TopEntryPoint};

fn parse_records_lines(text: &str) -> (Vec<String>, Vec<String>) {
    let edition = Edition::CURRENT;
    let lexed = LexedStr::new(edition, text);
    let input = lexed.to_input(edition);
    let tokens = Tokens::from(&input).with_extensions(Extensions::RECORDS);
    let output = TopEntryPoint::SourceFile.parse(tokens);

    let mut tree = Vec::new();
    let mut errors = Vec::new();
    lexed.intersperse_trivia(&output, &mut |step| match step {
        crate::StrStep::Token { kind, text } => {
            let mut s = String::new();
            let _ = write!(s, "{kind:?} {text:?}");
            tree.push(s);
        }
        crate::StrStep::Enter { kind } => {
            let mut s = String::new();
            let _ = write!(s, "{kind:?}");
            tree.push(s);
        }
        crate::StrStep::Exit => {}
        crate::StrStep::Error { msg, pos } => {
            errors.push(format!("error {pos}: {msg}"));
        }
    });
    for (token, msg) in lexed.errors() {
        let pos = lexed.text_start(token);
        errors.push(format!("error {pos}: {msg}"));
    }
    (tree, errors)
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
        let (tree, errors) = parse_records_lines(text);
        assert_eq!(errors, Vec::<String>::new(), "{text}: {tree:#?}");
    }

    let (tree, errors) = parse_records_lines("fn move_sys<R>(e: &mut { pos: Pos, vel: Vel, ..R }) {}");
    assert_eq!(errors, Vec::<String>::new());
    assert!(has_run(&tree, &["RECORD_FIELD", "DOT2 \"..\"", "PATH_TYPE"]), "{tree:#?}");

    // Ensure `where T: Copy, { ... }` still treats `{` as the function body, NOT a where-predicate.
    let (tree, errors) = parse_records_lines("fn body_after_where<T>() where T: Copy, { let x = 1; }");
    assert_eq!(errors, Vec::<String>::new(), "{tree:#?}");
    assert!(has_run(&tree, &["BLOCK_EXPR", "STMT_LIST"]), "{tree:#?}");
}
