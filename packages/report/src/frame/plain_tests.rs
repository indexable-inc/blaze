//! The plain views' goldens (D70): the exact bytes of the agent and JSON views of a syntax
//! error, an unresolved import, and the type checker's unknown name with its fix, and of their
//! closing lines.

use super::plain::{
    Plain, PlainClosing, View, agent_into as agent, agent_closing_into as agent_closing, json_into as json,
    json_closing_into as json_closing, view,
};
use super::{Buffer, Counts, Coverage, Edit};
use crate::Severity;

const OWNERS: &str = "fn add(a: u32, b: u32) -> u32 { a + c }\n";
const SYNTAX: &str = "fn ok() {}\n\nfn f() { let x = ; }\n";
const IMPORT: &str = "mod a;\nuse crate::nope;\n";

fn at(text: &str, needle: &str) -> u32 {
    let Some(offset) = text.find(needle) else { panic!("missing {needle:?} in {text:?}") };
    super::frame_size(offset)
}

fn owners() -> Plain<'static> {
    let c = at(OWNERS, "c }");
    let b = super::index_of(at(OWNERS, "b:"));
    Plain {
        id: "e7k2q",
        severity: Severity::Error,
        code: "E0425",
        path: "src/main.rs",
        text: Some(OWNERS.as_bytes()),
        start: c,
        end: c + 1,
        message: "cannot find value `c` in this scope",
        fix: Some((Edit { start: c, end: c + 1, insert: &OWNERS[b..b + 1] }, "`b` is in scope, is a `u32`, and is never used")),
    }
}

fn syntax() -> Plain<'static> {
    let semi = at(SYNTAX, "; }");
    Plain {
        id: "4hx9m",
        severity: Severity::Error,
        code: "syntax",
        path: "src/lib.rs",
        text: Some(SYNTAX.as_bytes()),
        start: semi,
        end: semi + 1,
        message: "expected expression",
        fix: None,
    }
}

fn import() -> Plain<'static> {
    let nope = at(IMPORT, "nope");
    Plain {
        id: "s3ta8",
        severity: Severity::Error,
        code: "unresolved",
        path: "src/lib.rs",
        text: Some(IMPORT.as_bytes()),
        start: nope,
        end: nope + 4,
        message: "no `nope` in `crate`",
        fix: None,
    }
}

fn agent_of(plain: &Plain<'_>) -> String {
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    assert_eq!(agent(&mut out, plain), Ok(()));
    out.as_str().to_string()
}

fn json_of(plain: &Plain<'_>) -> String {
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    assert_eq!(json(&mut out, plain), Ok(()));
    out.as_str().to_string()
}

fn closing_of(errors: u32, fixes: &[&str], coverage: Option<Coverage<'_>>, as_json: bool) -> String {
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    let closing = PlainClosing { counts: Counts { errors, ..Counts::default() }, fixes, coverage, command: "blaze check" };
    match as_json {
        false => agent_closing(&mut out, &closing),
        true => json_closing(&mut out, &closing),
    }
    out.as_str().to_string()
}

/// D70's text, byte for byte.
#[test]
fn the_agent_view_of_the_owners_case_is_d70s_text() {
    let got = agent_of(&owners()) + &closing_of(1, &["e7k2q"], None, false);
    assert_eq!(
        got,
        "e7k2q  error[E0425]  src/main.rs:1:37  cannot find value `c` in this scope\n       fix: replace `c` with `b` (1:37-1:38): `b` is in scope, is a `u32`, and is never used\n1 error, 1 fix: blaze check --fix e7k2q\n"
    );
}

#[test]
fn the_agent_view_of_a_finding_without_a_fix_is_one_line() {
    assert_eq!(agent_of(&syntax()), "4hx9m  error[syntax]  src/lib.rs:3:18  expected expression\n");
    assert_eq!(agent_of(&import()), "s3ta8  error[unresolved]  src/lib.rs:2:12  no `nope` in `crate`\n");
}

/// What a check did not run is said in the agent view too, on its own line: an agent never
/// reads a pass that is not one.
#[test]
fn the_agent_closing_names_what_was_not_checked() {
    let coverage = Coverage { ran: &["manifests", "names"], not: &["types", "borrows"] };
    assert_eq!(closing_of(0, &[], Some(coverage), false), "incomplete: NOT checked: types, borrows\n0 errors: blaze check\n");
    assert_eq!(closing_of(2, &["s3ta8"], Some(coverage), false), "incomplete: NOT checked: types, borrows\n2 errors, 1 fix: blaze check --fix s3ta8\n");
    assert_eq!(closing_of(3, &["s3ta8", "e7k2q"], None, false), "3 errors, 2 fixes: blaze check --fix all\n");
}

#[test]
fn the_json_view_holds_the_same_fields_in_the_stated_order() {
    assert_eq!(
        json_of(&owners()),
        "{\"id\":\"e7k2q\",\"severity\":\"error\",\"code\":\"E0425\",\"path\":\"src/main.rs\",\"line\":1,\"col\":37,\"end_line\":1,\"end_col\":38,\"message\":\"cannot find value `c` in this scope\",\"fix\":{\"start_line\":1,\"start_col\":37,\"end_line\":1,\"end_col\":38,\"replace\":\"c\",\"with\":\"b\",\"reason\":\"`b` is in scope, is a `u32`, and is never used\"}}\n"
    );
    assert_eq!(
        json_of(&syntax()),
        "{\"id\":\"4hx9m\",\"severity\":\"error\",\"code\":\"syntax\",\"path\":\"src/lib.rs\",\"line\":3,\"col\":18,\"end_line\":3,\"end_col\":19,\"message\":\"expected expression\",\"fix\":null}\n"
    );
    assert_eq!(
        json_of(&import()),
        "{\"id\":\"s3ta8\",\"severity\":\"error\",\"code\":\"unresolved\",\"path\":\"src/lib.rs\",\"line\":2,\"col\":12,\"end_line\":2,\"end_col\":16,\"message\":\"no `nope` in `crate`\",\"fix\":null}\n"
    );
    let coverage = Coverage { ran: &["names"], not: &["types", "borrows"] };
    assert_eq!(
        closing_of(1, &["e7k2q"], Some(coverage), true),
        "{\"errors\":1,\"warnings\":0,\"fixes\":1,\"command\":\"blaze check --fix e7k2q\",\"not_checked\":[\"types\",\"borrows\"]}\n"
    );
}

/// A line's whole text deleted is said without its newline; a quote in a message is escaped.
#[test]
fn a_deleted_line_and_an_escaped_quote() {
    let text = "[dependencies]\nbstd = { path = \"x\" }\n";
    let start = at(text, "bstd");
    let plain = Plain {
        id: "m2c4v",
        severity: Severity::Error,
        code: "toolchain-crate-named",
        path: "Cargo.toml",
        text: Some(text.as_bytes()),
        start,
        end: super::frame_size(text.len()),
        message: "names \"bstd\"",
        fix: Some((Edit { start, end: super::frame_size(text.len()), insert: "" }, "the crate is `std` with no line")),
    };
    assert_eq!(
        agent_of(&plain),
        "m2c4v  error[toolchain-crate-named]  Cargo.toml:2:1  names \"bstd\"\n       fix: delete `bstd = { path = \"x\" }` (2:1-3:1): the crate is `std` with no line\n"
    );
    assert!(json_of(&plain).contains("\"message\":\"names \\\"bstd\\\"\""), "{}", json_of(&plain));
    assert!(json_of(&plain).contains("\"replace\":\"bstd = { path = \\\"x\\\" }\\n\""), "{}", json_of(&plain));
}

/// One test of the output, one home: a terminal gets the drawing, anything else the agent view,
/// unless a view is asked.
#[test]
fn the_default_view_follows_the_terminal() {
    assert_eq!(view(None, true), View::Person);
    assert_eq!(view(None, false), View::Agent);
    assert_eq!(view(Some(View::Json), true), View::Json);
    assert_eq!(View::parse("agent"), Some(View::Agent));
    assert_eq!(View::parse("eyes"), None);
}

#[test]
fn both_machine_views_reject_stale_locations_and_edits_without_source() {
    use super::plain::PlainError;
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    for (start, end) in [(1, 0), (0, 2), (u32::MAX, u32::MAX)] {
        let plain = Plain { text: Some(b"x"), start, end, ..syntax() };
        let bad = PlainError::OutOfText { start, end, len: 1 };
        assert_eq!(agent(&mut out, &plain), Err(bad));
        assert_eq!(json(&mut out, &plain), Err(bad));
    }
    let fix = Some((Edit { start: 0, end: 0, insert: "x" }, "insert"));
    let plain = Plain { text: None, start: 0, end: 0, fix, ..syntax() };
    let bad = PlainError::OutOfText { start: 0, end: 0, len: 0 };
    assert_eq!(agent(&mut out, &plain), Err(bad));
    assert_eq!(json(&mut out, &plain), Err(bad));
    assert!(out.as_str().is_empty());
}

#[test]
fn insertions_must_not_split_a_scalar() {
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    for start in 1..4 {
        let plain = Plain {
            text: Some("🦀".as_bytes()),
            start,
            end: start,
            fix: Some((Edit { start, end: start, insert: "x" }, "insert")),
            ..syntax()
        };
        let bad = super::plain::PlainError::OutOfText { start, end: start, len: 4 };
        assert_eq!(agent(&mut out, &plain), Err(bad));
        assert_eq!(json(&mut out, &plain), Err(bad));
        assert!(out.as_str().is_empty());
    }
}

#[test]
fn closing_commands_and_ids_stay_in_one_record() {
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    let closing = PlainClosing {
        counts: Counts::default(),
        fixes: &["bad\n\"id"],
        coverage: None,
        command: "a\"b\\c",
    };
    json_closing(&mut out, &closing);
    assert_eq!(
        out.as_str(),
        "{\"errors\":0,\"warnings\":0,\"fixes\":1,\"command\":\"a\\\"b\\\\c --fix bad\\n\\\"id\",\"not_checked\":[]}\n"
    );
    out.clear();
    agent_closing(&mut out, &closing);
    assert_eq!(out.as_str(), "0 errors, 1 fix: a\"b\\c --fix bad \"id\n");
}

#[test]
fn replacement_shows_the_removed_trailing_newline() {
    let plain = Plain {
        text: Some(b"a\n"),
        start: 0,
        end: 2,
        fix: Some((Edit { start: 0, end: 2, insert: "a" }, "join")),
        ..syntax()
    };
    assert!(agent_of(&plain).contains("fix: replace `a\\n` with `a` (1:1-2:1)"));
}

#[test]
fn removing_only_a_line_break_is_a_deletion() {
    let plain = Plain {
        text: Some(b"\r\n"),
        start: 0,
        end: 2,
        fix: Some((Edit { start: 0, end: 2, insert: "" }, "join")),
        ..syntax()
    };
    assert!(agent_of(&plain).contains("fix: delete `\\r\\n` (1:1-2:1)"));
}

#[test]
fn evidence_and_patches_follow_the_finding_in_both_views() {
    use super::plain::{PlainReport, agent_report, json_report};
    use crate::{PatchRef, WitnessStep};

    let effect = WitnessStep::effect_call("callee adds / {state}", Some("Foo::bar:42"));
    let model = WitnessStep::counterexample("idx=0, len=0", None);
    let hostile = WitnessStep::note("line\nbreak", Some("file\x1bname"));
    let plain = owners();
    let patch = PatchRef { start: 3, end: 6, with: "sum", reason: "rename" };
    let report = PlainReport {
        plain,
        witness: &[effect.as_ref(), model.as_ref(), hostile.as_ref()],
        patches: &[patch],
    };
    with alloc = blaze_own::testing::heap().alloc() {
        let mut lines = blaze_own::cap::String::new();
        assert_eq!(agent_report(&mut lines, &report), Ok(()));
        assert_eq!(
            lines.as_str(),
            agent_of(&plain) + concat!(
                "       witness[effect_call]: callee adds / {state} via Foo::bar:42\n",
                "       witness[counterexample]: SMT counterexample: idx=0, len=0\n",
                "       witness[note]: line break via file name\n",
                "       patch: replace `add` with `sum` (1:4-1:7): rename\n",
            )
        );
        lines.free();

        let mut data = blaze_own::cap::String::new();
        assert_eq!(json_report(&mut data, &report), Ok(()));
        let object = data.as_str();
        assert_eq!(object.lines().count(), 1);
        assert!(object.contains(r#""fix":{"start_line":1,"start_col":37"#));
        assert!(object.contains(concat!(
            r#""witness":[{"at":"Foo::bar:42","kind":"effect_call","detail":"callee adds / {state}"},"#,
            r#"{"at":null,"kind":"counterexample","detail":"idx=0, len=0"},"#,
        )));
        assert!(object.contains(r#"{"at":"file\u001bname","kind":"note","detail":"line\nbreak"}"#));
        assert!(object.ends_with(concat!(
            r#""patches":[{"start_line":1,"start_col":4,"end_line":1,"end_col":7,"#,
            r#""replace":"add","with":"sum","reason":"rename"}]}"#, "\n",
        )));
        data.free();
    }
}

#[test]
fn a_bad_later_patch_leaves_both_outputs_untouched() {
    use super::plain::{PlainError, PlainReport, agent_report, json_report};
    use crate::PatchRef;

    let plain = Plain { text: Some("é".as_bytes()), start: 0, end: 2, ..syntax() };
    let valid = PatchRef { start: 0, end: 2, with: "e", reason: "normalize" };
    with alloc = blaze_own::testing::heap().alloc() {
        let mut out = blaze_own::cap::String::from_str("prior\n");
        for (start, end) in [(1, 1), (2, 1), (0, 3)] {
            let report = PlainReport { plain, witness: &[], patches: &[valid, PatchRef { start, end, ..valid }] };
            let bad = PlainError::OutOfText { start, end, len: 2 };
            assert_eq!(agent_report(&mut out, &report), Err(bad));
            assert_eq!(json_report(&mut out, &report), Err(bad));
            assert_eq!(out.as_str(), "prior\n");
        }
        out.free();
    }
}

#[test]
fn colliding_edits_leave_both_outputs_untouched() {
    use super::plain::{PlainError, PlainReport, agent_report, json_report};
    use crate::PatchRef;

    with alloc = blaze_own::testing::heap().alloc() {
        let mut out = blaze_own::cap::String::from_str("prior\n");
        for (first_start, first_end, second_start, second_end) in [(1, 4, 3, 5), (2, 2, 2, 2), (1, 4, 2, 2)] {
            let first = PatchRef { start: first_start, end: first_end, with: "a", reason: "first" };
            let second = PatchRef { start: second_start, end: second_end, with: "b", reason: "second" };
            let bad = PlainError::OverlappingEdits { first_start, first_end, second_start, second_end };
            let patches = [second, first];
            let fix = Some((Edit { start: first_start, end: first_end, insert: first.with }, first.reason));
            for report in [
                PlainReport { plain: syntax(), witness: &[], patches: &patches },
                PlainReport { plain: Plain { fix, ..syntax() }, witness: &[], patches: &[second] },
            ] {
                assert_eq!(agent_report(&mut out, &report), Err(bad));
                assert_eq!(json_report(&mut out, &report), Err(bad));
                assert_eq!(out.as_str(), "prior\n");
            }
        }
        out.free();
    }
}

#[test]
fn out_of_order_patches_keep_their_order_and_character_columns() {
    use super::plain::{PlainReport, agent_report, json_report};
    use crate::PatchRef;

    let plain = Plain {
        text: Some("éa\r\nbc\nd".as_bytes()),
        start: 2,
        end: 6,
        fix: Some((Edit { start: 5, end: 7, insert: "x" }, "middle")),
        ..syntax()
    };
    let report = PlainReport {
        plain,
        witness: &[],
        patches: &[
            PatchRef { start: 8, end: 9, with: "z", reason: "last" },
            PatchRef { start: 0, end: 3, with: "y", reason: "first" },
            PatchRef { start: 5, end: 5, with: "w", reason: "boundary" },
        ],
    };
    with alloc = blaze_own::testing::heap().alloc() {
        let mut lines = blaze_own::cap::String::new();
        assert_eq!(agent_report(&mut lines, &report), Ok(()));
        assert_eq!(lines.as_str(), concat!(
            "4hx9m  error[syntax]  src/lib.rs:1:2  expected expression\n",
            "       fix: replace `bc` with `x` (2:1-2:3): middle\n",
            "       patch: replace `d` with `z` (3:1-3:2): last\n",
            "       patch: replace `éa` with `y` (1:1-1:3): first\n",
            "       patch: insert `w` (2:1-2:1): boundary\n",
        ));
        lines.free();

        let mut data = blaze_own::cap::String::new();
        assert_eq!(json_report(&mut data, &report), Ok(()));
        assert!(data.as_str().contains(r#""line":1,"col":2,"end_line":2,"end_col":2"#));
        assert!(data.as_str().ends_with(concat!(
            r#""patches":[{"start_line":3,"start_col":1,"end_line":3,"end_col":2,"replace":"d","with":"z","reason":"last"},"#,
            r#"{"start_line":1,"start_col":1,"end_line":1,"end_col":3,"replace":"éa","with":"y","reason":"first"},"#,
            r#"{"start_line":2,"start_col":1,"end_line":2,"end_col":1,"replace":"","with":"w","reason":"boundary"}]}"#, "\n",
        )));
        data.free();
    }
}

#[test]
fn agent_patches_distinguish_newlines_from_spaces_and_literal_escapes() {
    use super::plain::{PlainReport, agent_report};
    use crate::PatchRef;

    let plain = syntax();
    let report = PlainReport {
        plain,
        witness: &[],
        patches: &[
            PatchRef { start: 0, end: 0, with: "\n", reason: "newline" },
            PatchRef { start: 1, end: 1, with: " ", reason: "space" },
            PatchRef { start: 2, end: 2, with: "\t\r\x1b\\n", reason: "escapes" },
        ],
    };
    with alloc = blaze_own::testing::heap().alloc() {
        let mut lines = blaze_own::cap::String::new();
        assert_eq!(agent_report(&mut lines, &report), Ok(()));
        assert_eq!(
            lines.as_str(),
            agent_of(&plain) + concat!(
                "       patch: insert `\\n` (1:1-1:1): newline\n",
                "       patch: insert ` ` (1:2-1:2): space\n",
                "       patch: insert `\\t\\r\\u{1b}\\\\n` (1:3-1:3): escapes\n",
            )
        );
        lines.free();
    }
}
