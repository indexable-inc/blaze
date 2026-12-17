// Follows `src/tools/rustfmt/src/emitter.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use self::json::JsonEmitter;
use crate::FileName;
use crate::config::{Config, EmitMode, Verbosity};
use crate::rustfmt_diff::{ModifiedLines, make_diff, print_diff};
use blaze_own::Alloc;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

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
    Files { print_names: bool, backup: bool },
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
            EmitMode::Files => Self::Files {
                print_names: config.print_misformatted_file_names(),
                backup: config.make_backup(),
            },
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
            Self::Files { print_names, backup } => {
                let FileName::Real(path) = filename else {
                    return Err(io::Error::new(io::ErrorKind::InvalidInput, "cannot write stdin to files"));
                };
                if original_text != formatted_text {
                    let target = path.canonicalize()?;
                    let original = Original::Source { text: original_text, backup: *backup };
                    replace_file(path, &target, formatted_text, original)?;
                    if *print_names {
                        writeln!(output, "{}", path.display())?;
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
                if original_text != formatted_text {
                    if config.print_misformatted_file_names() {
                        writeln!(output, "{filename}")?;
                    } else {
                        let changes = diff(3);
                        if changes.is_empty() {
                            // The line diff ignores line endings.
                            writeln!(output, "Incorrect newline style in {filename}")?;
                        } else {
                            print_diff(output, changes, |line| format!("Diff in {filename}:{line}:"), config)?;
                        }
                    }
                }
                original_text != formatted_text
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
            Self::Files { .. } | Self::Stdout(_) | Self::ModifiedLines
            | Self::Diff(_) => Ok(()),
        }
    }
}

/// A source backup may appear at either a vacant or a previously occupied path.
/// Keep the planned file open so its inode cannot be reused during formatting.
pub(crate) enum ConfigOutput {
    Create(PathBuf),
    Replace { path: PathBuf, target: PathBuf, file: fs::File, bytes: Vec<u8> },
}

impl ConfigOutput {
    pub(crate) fn plan(path: PathBuf) -> io::Result<Self> {
        match path.symlink_metadata() {
            Ok(_) => {
                let target = path.canonicalize()?;
                if !target.symlink_metadata()?.is_file() {
                    return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
                }
                #[cfg(windows)]
                let mut file = {
                    use std::os::windows::fs::OpenOptionsExt;
                    // Omit FILE_SHARE_DELETE so the config cannot be moved aside or deleted.
                    fs::OpenOptions::new().read(true).share_mode(1 | 2).open(&target)?
                };
                #[cfg(not(windows))]
                let mut file = fs::File::open(&target)?;
                let mut bytes = Vec::new();
                file.read_to_end(&mut bytes)?;
                Ok(Self::Replace { path, target, file, bytes })
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(Self::Create(path)),
            Err(error) => Err(error),
        }
    }

    pub(crate) fn path(&self) -> &Path {
        match self {
            Self::Create(path) => path,
            Self::Replace { target, .. } => target,
        }
    }

    pub(crate) fn write(self, text: &str) -> io::Result<()> {
        match self {
            Self::Create(path) => publish_file(&path, text, None),
            Self::Replace { path, target, file, bytes } => {
                replace_file(&path, &target, text, Original::Config { file, bytes })
            }
        }
    }
}

enum Original<'a> {
    Source { text: &'a str, backup: bool },
    Config { file: fs::File, bytes: Vec<u8> },
}

struct Replacement<'a> {
    path: &'a Path,
    permissions: fs::Permissions,
    original: Original<'a>,
}

fn replace_file(
    path: &Path,
    target: &Path,
    text: &str,
    original: Original<'_>,
) -> io::Result<()> {
    let metadata = target.symlink_metadata()?;
    if !metadata.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
    }
    // Directory write access alone must not let formatting bypass source permissions.
    fs::OpenOptions::new().write(true).open(target)?;
    let replacement = Replacement { path, permissions: metadata.permissions(), original };
    publish_file(target, text, Some(replacement))
}

/// Stage beside the resolved target so the single publishing rename preserves symlinks
/// and never crosses filesystems. Only clean up a file we exclusively created.
fn publish_file(
    target: &Path,
    text: &str,
    existing: Option<Replacement<'_>>,
) -> io::Result<()> {
    use core::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);

    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        if existing.is_some() {
            options.mode(0o600);
        }
    }
    // The requested output itself may have a temporary-looking name.
    let prefix = if target.file_name().is_some_and(|s| s.as_encoded_bytes().starts_with(b".")) {
        "blaze-fmt"
    } else {
        ".blaze-fmt"
    };
    let (tmp, mut staged) = loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let tmp = target.with_file_name(format!("{prefix}-{}-{id}", std::process::id()));
        match options.open(&tmp) {
            Ok(file) => break (tmp, file),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    };
    let creating = existing.is_none();
    let publish = || -> io::Result<()> {
        staged.write_all(text.as_bytes())?;
        if let Some(file) = &existing {
            staged.set_permissions(file.permissions.clone())?;
        }
        staged.sync_all()?;
        drop(staged);
        let Some(file) = existing else {
            // A concurrently created config must not be overwritten.
            return fs::hard_link(&tmp, target);
        };
        // write_file supplies the exact original bytes, including BOM and CRLF.
        let changed = || io::Error::other(format!("{} changed during formatting", target.display()));
        let metadata = target.symlink_metadata()?;
        if !metadata.is_file()
            || metadata.permissions() != file.permissions
            || file.path.canonicalize()?.as_path() != target
        {
            return Err(changed());
        }
        let (bytes, backup) = match &file.original {
            Original::Source { text, backup } => (text.as_bytes(), *backup),
            Original::Config { file, bytes } => {
                let planned = file.metadata()?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::MetadataExt;
                    if (planned.dev(), planned.ino()) != (metadata.dev(), metadata.ino()) {
                        return Err(changed());
                    }
                }
                if planned.permissions() != metadata.permissions() {
                    return Err(changed());
                }
                (bytes.as_slice(), false)
            }
        };
        if fs::read(target)? != bytes {
            return Err(changed());
        }
        if backup {
            // Keep the original in place until publication. Never clobber an existing .bk.
            let saved = target.with_extension("bk");
            fs::hard_link(target, &saved).map_err(|error| {
                io::Error::new(error.kind(), format!("creating backup {}: {error}", saved.display()))
            })?;
            // Never unlink a backup name another writer could have replaced.
            return fs::rename(&tmp, target).map_err(|error| {
                io::Error::new(error.kind(), format!(
                    "replacing {} failed after creating backup {}: {error}",
                    target.display(), saved.display(),
                ))
            });
        }
        // On Windows the planned config handle would block our own rename.
        drop(file);
        fs::rename(&tmp, target)
    };
    if let Err(error) = publish() {
        if let Err(cleanup) = fs::remove_file(&tmp) {
            return Err(io::Error::new(
                error.kind(),
                format!("{error}; removing {} also failed: {cleanup}", tmp.display()),
            ));
        }
        return Err(error);
    }
    if creating {
        fs::remove_file(tmp)?;
    }
    Ok(())
}
