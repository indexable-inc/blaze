use std::path::PathBuf;
use std::{fs, io};

use super::{ConfigOutput, Emitter, EmitterResult, FormattedFile, checkstyle};
use crate::FileName;
use crate::config::{Config, EmitMode, Verbosity};
use crate::rustfmt_diff::make_diff;

#[track_caller]
fn ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("emitter operation failed: {error:?}"),
    }
}

fn config(mode: EmitMode) -> Config {
    let mut config = Config::default();
    config.set().emit_mode(mode);
    config
}

fn emit(emitter: &mut Emitter<'_>, original: &str, formatted: &str) -> (EmitterResult, String) {
    let filename = FileName::Real(PathBuf::from("/blaze-fmt-emitter-test/a.rs"));
    let mut out = Vec::new();
    ok(emitter.emit_header(&mut out));
    let result = ok(emitter.emit_formatted_file(
        &mut out,
        FormattedFile {
            filename: &filename,
            original_text: original,
            formatted_text: formatted,
        },
    ));
    ok(emitter.emit_footer(&mut out));
    (result, ok(String::from_utf8(out)))
}

#[test]
fn files_unchanged_writes_nothing() {
    let mut emitter = Emitter::new(&config(EmitMode::Files), blaze_own::testing::heap().alloc());
    assert!(matches!(emitter, Emitter::Files { .. }));
    let (result, out) = emit(&mut emitter, "fn f() {}\n", "fn f() {}\n");
    assert!(!result.has_diff);
    assert_eq!(out, "");
}

struct BackupDir(PathBuf);

impl BackupDir {
    fn new() -> Self {
        use core::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!("blaze-fmt-backup-{}-{id}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => return Self(dir),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(error) => panic!("creating {}: {error}", dir.display()),
            }
        }
    }
}

impl Drop for BackupDir {
    fn drop(&mut self) {
        if let Err(error) = fs::remove_dir_all(&self.0) {
            eprintln!("removing {}: {error}", self.0.display());
        }
    }
}

const ORIGINAL: &str = "\u{feff}fn café(){}\r\n";

fn check_backup(initial: Option<&str>, expected: io::ErrorKind) {
    let dir = BackupDir::new();
    let source = dir.0.join("a.rs");
    let saved = source.with_extension("bk");
    let formatted = "\u{feff}fn café() {}\r\n";
    ok(fs::write(&source, ORIGINAL));
    if let Some(text) = initial {
        ok(fs::write(&saved, text));
    }
    let output = ok(ConfigOutput::plan(saved.clone()));
    if initial.is_some() {
        ok(fs::remove_file(&saved));
    }
    let mut emitter = Emitter::Files { print_names: false, backup: true };
    ok(emitter.emit_formatted_file(&mut io::sink(), FormattedFile {
        filename: &FileName::Real(source.clone()),
        original_text: ORIGINAL,
        formatted_text: formatted,
    }));

    assert_eq!(output.write("edition = \"2024\"\n").unwrap_err().kind(), expected);
    assert_eq!(ok(fs::read_to_string(&saved)), ORIGINAL);
    assert_eq!(ok(fs::read_to_string(&source)), formatted);
}

#[test]
fn minimal_config_cannot_replace_a_backup_created_during_formatting() {
    check_backup(None, io::ErrorKind::AlreadyExists);
}

#[cfg(unix)]
#[test]
fn minimal_config_cannot_replace_a_backup_at_a_removed_config_path() {
    check_backup(Some("old config"), io::ErrorKind::Other);
}

#[cfg(unix)]
#[test]
fn minimal_config_cannot_replace_an_identical_backup_with_a_new_inode() {
    check_backup(Some(ORIGINAL), io::ErrorKind::Other);
}

#[test]
fn minimal_config_replaces_an_unchanged_file() {
    let dir = BackupDir::new();
    let path = dir.0.join("config.toml");
    ok(fs::write(&path, "before"));
    let output = ok(ConfigOutput::plan(path.clone()));
    ok(output.write("new"));
    assert_eq!(ok(fs::read_to_string(&path)), "new");
}

#[cfg(windows)]
#[test]
fn minimal_config_blocks_removal_while_planned() {
    let dir = BackupDir::new();
    let saved = dir.0.join("a.bk");
    ok(fs::write(&saved, "old config"));
    let output = ok(ConfigOutput::plan(saved.clone()));
    assert!(fs::remove_file(&saved).is_err());
    drop(output);
    ok(fs::remove_file(&saved));
}

#[test]
fn minimal_config_rechecks_bytes_after_an_in_place_edit() {
    let dir = BackupDir::new();
    let path = dir.0.join("config.toml");
    ok(fs::write(&path, "before"));
    let output = ok(ConfigOutput::plan(path.clone()));
    ok(fs::write(&path, "edited"));
    assert_eq!(output.write("new").unwrap_err().kind(), io::ErrorKind::Other);
    assert_eq!(ok(fs::read_to_string(&path)), "edited");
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
    ok(checkstyle::output_checkstyle_file(&mut out, &filename, make_diff("", "x>\0\u{ffff}\n", 0)));
    let out = ok(String::from_utf8(out));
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
