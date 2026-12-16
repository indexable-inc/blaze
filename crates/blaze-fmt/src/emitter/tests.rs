use std::path::PathBuf;

use super::*;

fn config(mode: EmitMode) -> Config {
    let mut config = Config::default();
    config.set().emit_mode(mode);
    config
}

fn emit(emitter: &mut Emitter<'_>, original: &str, formatted: &str) -> (EmitterResult, String) {
    let filename = FileName::Real(PathBuf::from("/blaze-fmt-emitter-test/a.rs"));
    let mut out = Vec::new();
    emitter.emit_header(&mut out).unwrap();
    let result = emitter
        .emit_formatted_file(
            &mut out,
            FormattedFile {
                filename: &filename,
                original_text: original,
                formatted_text: formatted,
            },
        )
        .unwrap();
    emitter.emit_footer(&mut out).unwrap();
    (result, String::from_utf8(out).unwrap())
}

#[test]
fn files_unchanged_writes_nothing() {
    let mut emitter = Emitter::new(&config(EmitMode::Files), blaze_own::testing::heap().alloc());
    assert!(matches!(emitter, Emitter::Files { .. }));
    let (result, out) = emit(&mut emitter, "fn f() {}\n", "fn f() {}\n");
    assert!(!result.has_diff);
    assert_eq!(out, "");
}

#[test]
fn files_with_backup_unchanged_writes_nothing() {
    let mut config = config(EmitMode::Files);
    config.set().make_backup(true);
    let mut emitter = Emitter::new(&config, blaze_own::testing::heap().alloc());
    assert!(matches!(emitter, Emitter::Files { backup: true, .. }));
    let (result, out) = emit(&mut emitter, "fn f() {}\n", "fn f() {}\n");
    assert!(!result.has_diff);
    assert_eq!(out, "");
}

#[test]
fn stdout_and_coverage_print_the_text() {
    for mode in [EmitMode::Stdout, EmitMode::Coverage] {
        let mut config = config(mode);
        config.set().verbose(Verbosity::Quiet);
        let mut emitter = Emitter::new(&config, blaze_own::testing::heap().alloc());
        assert!(matches!(emitter, Emitter::Stdout(_)));
        let (result, out) = emit(&mut emitter, "fn f(){}\n", "fn f() {}\n");
        assert!(!result.has_diff);
        assert_eq!(out, "fn f() {}\n");
    }
}

#[test]
fn json_collects_until_the_footer() {
    let mut emitter = Emitter::new(&config(EmitMode::Json), blaze_own::testing::heap().alloc());
    assert!(matches!(emitter, Emitter::Json(_)));
    let (result, out) = emit(&mut emitter, "fn f(){}\n", "fn f() {}\n");
    assert!(result.has_diff);
    // Byte for byte rustfmt's (serde_json's) output: keys in declaration order, no blanks,
    // newlines in strings as `\n`.
    let expected = concat!(
        r#"[{"name":"/blaze-fmt-emitter-test/a.rs","mismatches":[{"original_begin_line":1,"#,
        r#""original_end_line":1,"expected_begin_line":1,"expected_end_line":1,"#,
        r#""original":"fn f(){}\n","expected":"fn f() {}\n"}]}]"#,
        "\n",
    );
    assert_eq!(out, expected);
}

#[test]
fn json_of_no_mismatch_is_an_empty_list() {
    let mut emitter = Emitter::new(&config(EmitMode::Json), blaze_own::testing::heap().alloc());
    let (result, out) = emit(&mut emitter, "fn f() {}\n", "fn f() {}\n");
    assert!(!result.has_diff);
    assert_eq!(out, "[]\n");
}

#[test]
fn modified_lines_reports_the_change() {
    let mut emitter = Emitter::new(&config(EmitMode::ModifiedLines), blaze_own::testing::heap().alloc());
    assert!(matches!(emitter, Emitter::ModifiedLines));
    let (result, out) = emit(&mut emitter, "fn f(){}\n", "fn f() {}\n");
    assert!(result.has_diff);
    assert!(out.contains("fn f() {}"));
}

#[test]
fn checkstyle_wraps_in_header_and_footer() {
    let mut emitter = Emitter::new(&config(EmitMode::Checkstyle), blaze_own::testing::heap().alloc());
    assert!(matches!(emitter, Emitter::Checkstyle));
    let (result, out) = emit(&mut emitter, "fn f(){}\n", "fn f() {}\n");
    assert!(!result.has_diff);
    assert!(out.starts_with(r#"<?xml version="1.0" encoding="utf-8"?>"#));
    assert!(out.contains(r#"<file name="/blaze-fmt-emitter-test/a.rs">"#));
    assert!(out.contains(r#"message="Should be `fn f() {}`""#));
    assert!(out.ends_with("</checkstyle>\n"));
}

#[test]
fn checkstyle_escapes_both_attributes() {
    let filename = FileName::Real(PathBuf::from("a\"&<\t\n.rs"));
    let mut out = Vec::new();
    checkstyle::output_checkstyle_file(&mut out, &filename, make_diff("", "x>\0\u{ffff}\n", 0))
        .unwrap();
    let out = String::from_utf8(out).unwrap();
    assert!(out.contains(r#"name="a&quot;&amp;&lt;&#9;&#10;.rs""#));
    assert!(out.contains("x&gt;\u{fffd}\u{fffd}"));
}

#[test]
fn diff_propagates_session_write_failure() {
    let mut emitter = Emitter::new(&config(EmitMode::Diff), blaze_own::testing::heap().alloc());
    let mut out: &mut [u8] = &mut [];
    let file = FormattedFile {
        filename: &FileName::Stdin,
        original_text: "a\n",
        formatted_text: "b\n",
    };
    assert_eq!(emitter.emit_formatted_file(&mut out, file).unwrap_err().kind(), io::ErrorKind::WriteZero);
}

#[test]
fn diff_names_the_misformatted_file() {
    let mut config = config(EmitMode::Diff);
    config.set().print_misformatted_file_names(true);
    let mut emitter = Emitter::new(&config, blaze_own::testing::heap().alloc());
    assert!(matches!(emitter, Emitter::Diff(_)));
    let (result, out) = emit(&mut emitter, "fn f(){}\n", "fn f() {}\n");
    assert!(result.has_diff);
    assert_eq!(out, "/blaze-fmt-emitter-test/a.rs\n");

    let (result, out) = emit(&mut emitter, "fn f() {}\r\n", "fn f() {}\n");
    assert!(result.has_diff);
    assert_eq!(out, "/blaze-fmt-emitter-test/a.rs\n");

    let (result, out) = emit(&mut emitter, "fn f() {}\n", "fn f() {}\n");
    assert!(!result.has_diff);
    assert_eq!(out, "");
}
