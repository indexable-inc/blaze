// Follows `src/tools/rustfmt/src/emitter.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use self::json::JsonEmitter;
use crate::FileName;
use crate::config::{Config, EmitMode, Verbosity};
use crate::rustfmt_diff::{ModifiedLines, make_diff, print_diff};
use blaze_own::Alloc;
use std::fs;
use std::io::{self, Write};
use std::path::Path;

mod checkstyle;
mod json;
#[cfg(test)]
mod tests;

pub(crate) struct FormattedFile<'a> {
    pub(crate) filename: &'a FileName,
    pub(crate) original_text: &'a str,
    pub(crate) formatted_text: &'a str,
}

#[derive(Debug, Default, Clone)]
pub(crate) struct EmitterResult {
    pub(crate) has_diff: bool,
}

/// The session's emitter, one variant per emit mode; the JSON one holds the allocator its
/// footer is written in.
pub(crate) enum Emitter<'a> {
    Files { print_names: bool },
    FilesWithBackup,
    Stdout(Verbosity),
    Json(JsonEmitter<'a>),
    ModifiedLines,
    Checkstyle,
    Diff(Config),
}

impl<'a> Emitter<'a> {
    /// The emitter of `config`'s emit mode; a JSON one writes its footer in `alloc`.
    pub(crate) fn new(config: &Config, alloc: Alloc<'a>) -> Emitter<'a> {
        match config.emit_mode() {
            EmitMode::Files if config.make_backup() => Self::FilesWithBackup,
            EmitMode::Files => Self::Files { print_names: config.print_misformatted_file_names() },
            EmitMode::Stdout | EmitMode::Coverage => Self::Stdout(config.verbose()),
            EmitMode::Json => Self::Json(JsonEmitter::new(alloc)),
            EmitMode::ModifiedLines => Self::ModifiedLines,
            EmitMode::Checkstyle => Self::Checkstyle,
            EmitMode::Diff => Self::Diff(config.clone()),
        }
    }

    pub(crate) fn emit_formatted_file(
        &mut self,
        output: &mut impl Write,
        FormattedFile { filename, original_text, formatted_text }: FormattedFile<'_>,
    ) -> Result<EmitterResult, io::Error> {
        let diff = |context| make_diff(original_text, formatted_text, context);
        let has_diff = match self {
            Self::Files { .. } | Self::FilesWithBackup => {
                let path = ensure_real_path(filename);
                if original_text != formatted_text {
                    if let Self::Files { print_names } = self {
                        fs::write(path, formatted_text)?;
                        if *print_names {
                            writeln!(output, "{}", path.display())?;
                        }
                    } else {
                        let tmp = path.with_extension("tmp");
                        fs::write(&tmp, formatted_text)?;
                        fs::rename(path, path.with_extension("bk"))?;
                        fs::rename(tmp, path)?;
                    }
                }
                false
            }
            Self::Stdout(verbosity) => {
                if *verbosity != Verbosity::Quiet {
                    writeln!(output, "{filename}:\n")?;
                }
                write!(output, "{formatted_text}")?;
                false
            }
            Self::Checkstyle => {
                checkstyle::output_checkstyle_file(output, filename, diff(0))?;
                false
            }
            Self::Json(json) => {
                let changes = diff(0);
                let changed = !changes.is_empty();
                if changed {
                    json.add_misformatted_file(filename, changes);
                }
                changed
            }
            Self::ModifiedLines => {
                let changes = diff(0);
                let changed = !changes.is_empty();
                write!(output, "{}", ModifiedLines::from(changes))?;
                changed
            }
            Self::Diff(config) => {
                let changes = diff(3);
                if !changes.is_empty() {
                    if config.print_misformatted_file_names() {
                        writeln!(output, "{filename}")?;
                    } else {
                        print_diff(changes, |line| format!("Diff in {filename}:{line}:"), config);
                    }
                    true
                } else if original_text != formatted_text {
                    // The line diff ignores line endings.
                    writeln!(output, "Incorrect newline style in {filename}")?;
                    true
                } else {
                    false
                }
            }
        };
        Ok(EmitterResult { has_diff })
    }

    pub(crate) fn emit_header(&self, output: &mut impl Write) -> Result<(), io::Error> {
        if let Self::Checkstyle = self {
            writeln!(output, r#"<?xml version="1.0" encoding="utf-8"?>"#)?;
            write!(output, r#"<checkstyle version="4.3">"#)?;
        }
        Ok(())
    }

    pub(crate) fn emit_footer(&self, output: &mut impl Write) -> Result<(), io::Error> {
        match self {
            Self::Checkstyle => writeln!(output, "</checkstyle>"),
            Self::Json(json) => json.emit_footer(output),
            Self::Files { .. } | Self::FilesWithBackup | Self::Stdout(_) | Self::ModifiedLines
            | Self::Diff(_) => Ok(()),
        }
    }
}

pub(super) fn ensure_real_path(filename: &FileName) -> &Path {
    match *filename {
        FileName::Real(ref path) => path,
        _ => panic!("cannot format `{filename}` and emit to files"),
    }
}
