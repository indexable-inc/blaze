//! Snapshot tests, in place of the expect-test crate and with its behaviour: `expect![[r#"..."#]]`
//! holds the expected text in the test's own source, `expect_file!["x.txt"]` in a file beside
//! it, and a run with `UPDATE_EXPECT=1` set rewrites each one that differs to what the test saw
//! instead of failing.
//!
//! An inline literal is read as expect-test reads it: a text of one line is taken as written; a
//! text of more lines loses its first newline and the common indent of its non-blank lines
//! ([`trim_indent`]). An update writes the literal back in the same shape ([`format_patch`]):
//! a raw string with one more `#` than any `"#..` in the text, its lines indented four spaces
//! past the line of the call, unless the test said `indent(false)`. [`expect_text`] uses
//! the same rules without the macro's extra brackets around raw strings.
//!
//! The parts that read and write text are pure functions over strings ([`locate`],
//! [`format_patch`], [`Patchwork`]), so `tests` checks the round trip from a text to a literal
//! and back. Only the assertion paths touch the disk.

use core::{
    fmt,
    ops::Range,
    sync::atomic::{AtomicBool, Ordering},
};
use std::{
    collections::BTreeMap,
    fs,
    io::{self, Write},
    panic,
    path::{Path, PathBuf},
};

use blaze_core::lock::Lock;

const HELP: &str = "
You can update all snapshot tests by running:

    env UPDATE_EXPECT=1 blaze test

To update a single test, place the cursor on `expect` token and use `run` feature of rust-analyzer.
";

fn update_expect() -> bool {
    std::env::var_os("UPDATE_EXPECT").as_deref() == Some(std::ffi::OsStr::new("1"))
}

/// An expected text written in the test's source: `expect![[r#"..."#]]`, `expect!["..."]` or
/// `expect![[]]`.
#[macro_export]
macro_rules! expect {
    [$data:literal] => { $crate::expect![[$data]] };
    [[$data:literal]] => { $crate::Expect {
        position: $crate::expect::Position { file: file!(), line: line!(), column: column!() },
        data: $data,
        indent: true,
    } };
    [] => { $crate::expect![[""]] };
    [[]] => { $crate::expect![[""]] };
}

/// An expected text in a file, its path relative to the test's source file.
#[macro_export]
macro_rules! expect_file {
    [$path:expr] => { $crate::ExpectFile {
        path: std::path::PathBuf::from($path),
        position: file!(),
    } };
}

/// What `expect!` makes; see the module's text.
#[derive(Debug)]
pub struct Expect {
    #[doc(hidden)]
    pub position: Position,
    #[doc(hidden)]
    pub data: &'static str,
    #[doc(hidden)]
    pub indent: bool,
}

/// What `expect_file!` makes; see the module's text.
#[derive(Debug)]
pub struct ExpectFile {
    #[doc(hidden)]
    pub path: PathBuf,
    #[doc(hidden)]
    pub position: &'static str,
}

/// The source file and one-based coordinates of a snapshot call.
#[derive(Debug, Clone, Copy)]
pub struct Position {
    pub file: &'static str,
    pub line: u32,
    pub column: u32,
}

impl fmt::Display for Position {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:{}", self.file, self.line, self.column)
    }
}

/// Compare a snapshot using the same indentation rules as [`Expect::assert_eq`].
/// For `UPDATE_EXPECT=1`, pass a string literal directly to `expect_text`.
#[track_caller]
pub fn expect_text(expected: &str, actual: &str) {
    let caller = core::panic::Location::caller();
    let position = Position { file: caller.file(), line: caller.line(), column: caller.column() };
    assert_inline(position, expected, actual, true, Syntax::Function);
}

/// Compare or update a snapshot relative to the calling source file.
#[track_caller]
pub fn expect_file_at(rel_path: &str, actual: &str) {
    let position = core::panic::Location::caller().file();
    ExpectFile { path: PathBuf::from(rel_path), position }.assert_eq(actual);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Syntax {
    Macro,
    Function,
}

#[track_caller]
fn assert_inline(position: Position, data: &str, actual: &str, indent: bool, syntax: Syntax) {
    let expected = trimmed(data);
    if expected == actual {
        return;
    }
    if update_expect() {
        eprintln!("\x1b[1m\x1b[92mupdating\x1b[0m: {position}");
        update_inline(position, indent, syntax, actual);
        return;
    }
    fail(position.to_string(), &expected, actual);
}

impl Expect {
    /// Passes when `actual` is the expected text; else fails the test with a diff, or under
    /// `UPDATE_EXPECT` rewrites the literal to `actual`.
    #[track_caller]
    pub fn assert_eq(&self, actual: &str) {
        assert_inline(self.position, self.data, actual, self.indent, Syntax::Macro);
    }

    /// [`Expect::assert_eq`] of `actual`'s `{:#?}` form and a newline.
    #[track_caller]
    pub fn assert_debug_eq(&self, actual: &impl fmt::Debug) {
        self.assert_eq(&format!("{actual:#?}\n"));
    }

    /// Whether an update indents the new literal past the line of the `expect!` (the default).
    pub fn indent(&mut self, yes: bool) {
        self.indent = yes;
    }

    /// The literal as written, before any trimming.
    pub fn data(&self) -> &str {
        self.data
    }
}

/// The expected text a literal holds: as written when it is one line, else [`trim_indent`].
pub fn trimmed(data: &str) -> String {
    if !data.contains('\n') {
        return data.to_owned();
    }
    trim_indent(data)
}

impl ExpectFile {
    /// Passes when `actual` is the file's text; else fails the test with a diff, or under
    /// `UPDATE_EXPECT` writes `actual` to the file.
    #[track_caller]
    pub fn assert_eq(&self, actual: &str) {
        let path = self.abs_path().unwrap_or_else(|error| panic!("{}: {error}", self.position));
        let original = read_existing(&path)
            .unwrap_or_else(|error| panic!("can't read {}: {error}", path.display()));
        let expected = original.as_deref().map(|text| text.replace("\r\n", "\n"));
        let normalized = actual.replace("\r\n", "\n");
        if expected.as_deref() == Some(normalized.as_str()) {
            return;
        }
        if update_expect() {
            eprintln!("\x1b[1m\x1b[92mupdating\x1b[0m: {}", self.path.display());
            // A literal CR before CRLF would be lost on the next normalized read.
            let stored = if normalized.contains("\r\n") { actual } else { &normalized };
            publish(&path, stored, original.as_deref());
            return;
        }
        match expected {
            Some(text) => fail(self.path.display().to_string(), &text, &normalized),
            None => panic!("missing snapshot {}{HELP}", path.display()),
        }
    }

    /// [`ExpectFile::assert_eq`] of `actual`'s `{:#?}` form and a newline.
    #[track_caller]
    pub fn assert_debug_eq(&self, actual: &impl fmt::Debug) {
        self.assert_eq(&format!("{actual:#?}\n"));
    }

    /// The file's text with `\r\n` read as `\n`; a file that is not there reads as empty, so a
    /// new snapshot is made by an update.
    pub fn data(&self) -> io::Result<String> {
        Ok(read_existing(&self.abs_path()?)?.unwrap_or_default().replace("\r\n", "\n"))
    }

    fn abs_path(&self) -> io::Result<PathBuf> {
        if self.path.is_absolute() {
            return Ok(self.path.clone());
        }
        let Some(dir) = Path::new(self.position).parent() else {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "snapshot source has no directory"));
        };
        to_abs_ws_path(&dir.join(&self.path))
    }
}

/// Relative `file!()` paths start at the workspace root.
fn to_abs_ws_path(path: &Path) -> io::Result<PathBuf> {
    if path.is_absolute() {
        return Ok(path.to_owned());
    }
    Ok(crate::repo_root()?.join(path))
}

fn read_existing(path: &Path) -> io::Result<Option<String>> {
    match fs::read_to_string(path) {
        Ok(text) => Ok(Some(text)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

/// A sibling created exclusively also serializes publishers of the same target. A crash
/// before rename leaves the old snapshot intact and a visible conflict on the next update.
fn publish(path: &Path, text: &str, original: Option<&str>) {
    let mut name = path.as_os_str().to_owned();
    name.push(".expect.tmp");
    let temp = PathBuf::from(name);
    let mut file = fs::File::create_new(&temp)
        .unwrap_or_else(|error| panic!("can't reserve {}: {error}", temp.display()));
    let result = (|| -> io::Result<()> {
        match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() && !meta.permissions().readonly() => {
                file.set_permissions(meta.permissions())?;
            }
            Ok(_) => return Err(io::Error::other("expected a writable regular file")),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
        file.write_all(text.as_bytes())?;
        file.sync_all()?;
        drop(file);
        if read_existing(path)?.as_deref() != original {
            return Err(io::Error::other("file changed during snapshot update"));
        }
        fs::rename(&temp, path)
    })();
    if let Err(error) = result {
        if let Err(cleanup) = fs::remove_file(&temp) {
            panic!("can't update {}: {error}, can't remove {}: {cleanup}", path.display(), temp.display());
        }
        panic!("can't update {}: {error}", path.display());
    }
}

/// Only elects one printer. No data is published through this flag, so even on
/// weakly ordered targets the swap needs atomicity alone.
static HELP_PRINTED: AtomicBool = AtomicBool::new(false);

/// The source files rewritten in this process, each with the patches made to it so far: a
/// second update in one file finds its literal by the line it had in the original text.
static FILES: Lock<BTreeMap<&'static str, FileRuntime>> =
    Lock::new("test_utils::expect.files", BTreeMap::new());

struct FileRuntime {
    path: PathBuf,
    original_text: String,
    patchwork: Patchwork,
}

fn update_inline(position: Position, indent: bool, syntax: Syntax, actual: &str) {
    let mut files = FILES.lock();
    let file = files.entry(position.file).or_insert_with(|| {
        let path = to_abs_ws_path(Path::new(position.file))
            .unwrap_or_else(|error| panic!("{position}: {error}"));
        let original_text = match fs::read_to_string(&path) {
            Ok(text) => text,
            Err(error) => panic!("can't read {} to update it: {error}", path.display()),
        };
        let patchwork = Patchwork::new(original_text.clone());
        FileRuntime { path, original_text, patchwork }
    });
    let loc = locate_inline(&file.original_text, position, syntax)
        .unwrap_or_else(|error| panic!("{error} at {position}"));
    if actual.contains('\n') && trim_indent(&format!("\n{actual}")) != actual {
        panic!("inline snapshot at {position} would lose common indentation; use expect_file_at");
    }
    let patch = format_inline(indent.then_some(loc.line_indent), actual, syntax);
    let mut next = Patchwork {
        text: file.patchwork.text.clone(),
        indels: file.patchwork.indels.clone(),
    };
    next.patch(loc.literal_range.clone(), &patch).unwrap_or_else(|error| {
        panic!("cannot patch {:?} at {position}: {error:?}", loc.literal_range)
    });
    publish(&file.path, next.as_str(), Some(file.patchwork.as_str()));
    file.patchwork = next;
}

fn fail(position: String, expected: &str, actual: &str) -> ! {
    let help = if HELP_PRINTED.swap(true, Ordering::Relaxed) { "" } else { HELP };
    let diff = crate::format_diff(crate::__diff(expected, actual));
    let expected = crate::format_diff(vec![crate::Chunk::Equal(expected)]);
    let actual = crate::format_diff(vec![crate::Chunk::Equal(actual)]);
    eprintln!(
        "\n
\x1b[1m\x1b[91merror\x1b[97m: expect test failed\x1b[0m
   \x1b[1m\x1b[34m-->\x1b[0m {position}
{help}
\x1b[1mExpect\x1b[0m:
----
{expected}
----

\x1b[1mActual\x1b[0m:
----
{actual}
----

\x1b[1mDiff\x1b[0m:
----
{diff}
----
"
    );
    // `resume_unwind`, not `panic!`: a backtrace would be noise after the diff.
    panic::resume_unwind(Box::new(()))
}

/// Where a literal is in a source text, and the indent of the line the call is on.
#[derive(Debug, PartialEq, Eq)]
pub struct Location {
    pub line_indent: usize,
    /// The bytes to replace: the literal, with the `[`..`]` around it when written `[[..]]`.
    pub literal_range: Range<usize>,
}

/// The literal of the `expect!` at `position` in `file`, the text `position.file` had when the
/// test was compiled. Returns a diagnostic if the source no longer matches.
pub fn locate(file: &str, position: Position) -> Result<Location, &'static str> {
    locate_inline(file, position, Syntax::Macro)
}

fn call_at(file: &str, position: Position) -> Result<(&str, usize), &'static str> {
    let mut line_start = 0;
    for (i, line) in file.split_inclusive('\n').enumerate() {
        if u32::try_from(i + 1) == Ok(position.line) {
            // The column counts characters, while the patch range counts bytes.
            let Ok(column) = usize::try_from(position.column) else {
                return Err("invalid column")
            };
            let start = column.checked_sub(1).and_then(|index| line.char_indices().nth(index));
            let Some((offset, _)) = start else {
                return Err("invalid column")
            };
            let Some(call) = file.get(line_start + offset..) else {
                return Err("invalid column")
            };
            let indent = line.chars().take_while(|&it| it == ' ').count();
            return Ok((call, indent));
        }
        line_start += line.len();
    }
    Err("position past the end of the file")
}

fn locate_inline(file: &str, position: Position, syntax: Syntax) -> Result<Location, &'static str> {
    let (call, line_indent) = call_at(file, position)?;
    let (name, delimiter) = match syntax {
        Syntax::Macro => ("expect", '!'),
        Syntax::Function => ("expect_text", '('),
    };
    let (path, rest) = call.split_once(delimiter).ok_or("missing snapshot call delimiter")?;
    let path = path.trim_end();
    if path.rsplit("::").next() != Some(name)
        || !path.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | ':'))
    {
        return Err("unexpected snapshot call");
    }
    let (literal, literal_len, closing, diagnostic) = match syntax {
        Syntax::Function => {
            let literal = rest.trim_start();
            let len = find_str_lit_len(literal).ok_or("expect_text requires a literal to update")?;
            (literal, len, ',', "expected a comma after the expect_text literal")
        }
        Syntax::Macro => {
            let mut argument = rest.trim_start().chars();
            let closing = match argument.next() {
                Some('[') => ']',
                Some('(') => ')',
                Some('{') => '}',
                Some(_) | None => return Err("missing expect delimiter"),
            };
            let literal = argument.as_str().trim_start();
            let len = locate_end(literal).ok_or("no closing delimiter for the `expect!`")?;
            (literal, len, closing, "wrong closing delimiter for the `expect!`")
        }
    };
    let tail = literal.get(literal_len..).ok_or("invalid literal length")?;
    if !tail.trim_start().starts_with(closing) {
        return Err(diagnostic);
    }
    let start = file.len() - literal.len();
    Ok(Location { line_indent, literal_range: start..file.len() - tail.len() })
}

/// The length of the argument starting `arg_start_to_eof`: `[` literal `]`, a literal, or none.
fn locate_end(arg_start_to_eof: &str) -> Option<usize> {
    match arg_start_to_eof.chars().next()? {
        '[' => {
            let str_start_to_eof = arg_start_to_eof.strip_prefix('[')?.trim_start();
            let end = if str_start_to_eof.starts_with(']') {
                str_start_to_eof
            } else {
                str_start_to_eof.get(find_str_lit_len(str_start_to_eof)?..)?.trim_start()
            };
            Some(arg_start_to_eof.len() - end.strip_prefix(']')?.len())
        }
        // `expect![]`, `expect!{}`, `expect!()`.
        ']' | '}' | ')' => Some(0),
        _ => find_str_lit_len(arg_start_to_eof),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StrLitKind {
    Normal,
    /// A raw string with this many `#`.
    Raw(usize),
}

/// The length of the string literal (`"..."` or `r#"..."#`) that starts `text`.
fn find_str_lit_len(text: &str) -> Option<usize> {
    let mut s = text.chars();
    let kind = match s.next()? {
        '"' => StrLitKind::Normal,
        'r' => {
            let mut hashes = 0;
            loop {
                match s.next()? {
                    '#' if hashes < 255 => hashes += 1,
                    '"' => break StrLitKind::Raw(hashes),
                    _ => return None,
                }
            }
        }
        _ => return None,
    };
    loop {
        match (s.next()?, kind) {
            ('\\', StrLitKind::Normal) => {
                s.next()?;
            }
            ('"', StrLitKind::Normal) => break,
            // A `"` closes a raw literal when `n` `#` follow it; else what follows is read on.
            ('"', StrLitKind::Raw(n)) => {
                if s.as_str().as_bytes().get(..n).is_some_and(|it| it.iter().all(|&b| b == b'#')) {
                    s = s.as_str().get(n..)?.chars();
                    break;
                }
            }
            (_, StrLitKind::Normal | StrLitKind::Raw(_)) => {}
        }
    }
    Some(text.len() - s.as_str().len())
}

/// A rejected edit leaves the text and the recorded offsets unchanged.
#[derive(Debug)]
pub enum PatchError {
    InvalidRange,
    Overlap,
    Reserve(std::collections::TryReserveError),
}

/// Edits to a text given by ranges of its original, made one at a time in any order.
#[derive(Debug)]
pub struct Patchwork {
    text: String,
    /// Sorted by original start. Each entry maps an original range to the end
    /// of its replacement in the current text.
    indels: Vec<(Range<usize>, usize)>,
}

impl Patchwork {
    pub fn new(text: String) -> Patchwork {
        Patchwork { text, indels: Vec::new() }
    }

    /// Only edits through `patch` may move the offsets recorded for later updates.
    pub fn as_str(&self) -> &str {
        &self.text
    }

    /// Replaces `range` of the original text, which no earlier edit overlapped, by `patch`.
    pub fn patch(&mut self, range: Range<usize>, patch: &str) -> Result<(), PatchError> {
        if range.start > range.end {
            return Err(PatchError::InvalidRange);
        }
        let at = self.indels.partition_point(|(delete, _)| delete.start < range.start);
        let previous = at.checked_sub(1).and_then(|index| self.indels.get(index));
        if previous.is_some_and(|(prev, _)| prev.end > range.start)
            || self.indels.get(at).is_some_and(|(next, _)| {
                next.start == range.start || next.start < range.end
            })
        {
            return Err(PatchError::Overlap);
        }
        // Between edits the gap is unchanged. Avoid rescanning all earlier
        // edits on every append when snapshots are updated in source order.
        let (old_end, new_end) = previous.map_or((0, 0), |(deleted, end)| (deleted.end, *end));
        let shift = |pos: usize| pos.checked_sub(old_end)?.checked_add(new_end);
        let (Some(start), Some(end)) = (shift(range.start), shift(range.end)) else {
            return Err(PatchError::InvalidRange);
        };
        if self.text.get(start..end).is_none() {
            return Err(PatchError::InvalidRange);
        }
        let removed = end - start;
        self.text.try_reserve(patch.len().saturating_sub(removed)).map_err(PatchError::Reserve)?;
        self.indels.try_reserve(1).map_err(PatchError::Reserve)?;
        self.text.replace_range(start..end, patch);
        // Every later end includes the removed bytes and its shifted value
        // fits in the resized string.
        for (_, end) in self.indels.iter_mut().skip(at) {
            *end = *end - removed + patch.len();
        }
        self.indels.insert(at, (range, start + patch.len()));
        Ok(())
    }
}

#[cfg(test)]
thread_local! {
    /// The planted bug of the round-trip control: one `#` fewer than a raw literal needs.
    pub(crate) static TOO_FEW_HASHES: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// The `#` a raw literal of `patch` needs past the most that follow a `"` in it.
fn hashes_past(most: usize) -> usize {
    #[cfg(test)]
    if TOO_FEW_HASHES.with(core::cell::Cell::get) {
        return most;
    }
    most + 1
}

fn lit_kind_for_patch(patch: &str) -> StrLitKind {
    if !patch.contains('"') {
        let has_bslash_or_newline = patch.chars().any(|c| matches!(c, '\\' | '\n'));
        return if has_bslash_or_newline { StrLitKind::Raw(1) } else { StrLitKind::Normal };
    }
    let leading_hashes = |s: &str| s.chars().take_while(|&c| c == '#').count();
    let most = patch.split('"').skip(1).map(leading_hashes).max().unwrap_or(0);
    StrLitKind::Raw(hashes_past(most))
}

/// The literal an update writes for `patch`: `"text"` when nothing in it needs escaping, else
/// `[r#"..."#]` with enough `#`; a text of more lines starts on a new line, each non-blank line
/// indented `desired_indent + 4` and the closing quote at `desired_indent`.
pub fn format_patch(desired_indent: Option<usize>, patch: &str) -> String {
    format_inline(desired_indent, patch, Syntax::Macro)
}

fn format_inline(desired_indent: Option<usize>, patch: &str, syntax: Syntax) -> String {
    let kind = lit_kind_for_patch(patch);
    let is_multiline = patch.contains('\n');
    // Rust raw strings permit at most 255 hashes and normalize CRLF in source.
    if patch.contains('\r') || matches!(kind, StrLitKind::Raw(n) if n > 255) {
        if is_multiline {
            let data = format!("\n{patch}");
            return format!("{data:?}");
        }
        return format!("{patch:?}");
    }
    let mut buf = String::new();
    // Indentation is optional. Reserve the complete padded literal before emitting
    // any spaces so even a caller-supplied usize::MAX cannot overflow repeat.
    let indent = desired_indent
        .filter(|_| is_multiline && !patch.trim().is_empty())
        .filter(|&width| {
            let lines = patch.split_inclusive('\n').filter(|&line| line != "\n").count();
            let closing = if patch.ends_with('\n') { width } else { 0 };
            let delimiters = match kind {
                StrLitKind::Normal => 3,
                StrLitKind::Raw(n) => 6 + 2 * n,
            };
            width.checked_add(4)
                .and_then(|n| n.checked_mul(lines))
                .and_then(|n| n.checked_add(closing))
                .and_then(|n| n.checked_add(patch.len()))
                .and_then(|n| n.checked_add(delimiters))
                .is_some_and(|len| buf.try_reserve_exact(len).is_ok())
        });
    if let StrLitKind::Raw(n) = kind {
        if syntax == Syntax::Macro {
            buf.push('[');
        }
        buf.push('r');
        buf.extend((0..n).map(|_| '#'));
    }
    buf.push('"');
    if is_multiline {
        buf.push('\n');
    }
    let mut final_newline = false;
    for line in patch.split_inclusive('\n') {
        if is_multiline && line != "\n" {
            if let Some(indent) = indent {
                buf.extend((0..indent).map(|_| ' '));
                buf.push_str("    ");
            }
        }
        buf.push_str(line);
        final_newline = line.ends_with('\n');
    }
    if final_newline {
        if let Some(indent) = indent {
            buf.extend((0..indent).map(|_| ' '));
        }
    }
    buf.push('"');
    if let StrLitKind::Raw(n) = kind {
        buf.extend((0..n).map(|_| '#'));
        if syntax == Syntax::Macro {
            buf.push(']');
        }
    }
    buf
}

/// `text` without its first newline and the common indent of its non-blank lines; a line no
/// longer than that indent loses its leading whitespace only.
pub fn trim_indent(mut text: &str) -> String {
    if let Some(rest) = text.strip_prefix('\n') {
        text = rest;
    }
    let indent = text
        .lines()
        .filter(|it| !it.trim().is_empty())
        .map(|it| it.chars().take_while(|c| c.is_whitespace()).count())
        .min()
        .unwrap_or(0);
    text.split_inclusive('\n')
        .map(|line| {
            let mut chars = line.chars();
            for _ in 0..indent {
                if !chars.as_str().starts_with(|c: char| c != '\n' && c != '\r' && c.is_whitespace()) {
                    break;
                }
                let _ = chars.next();
            }
            chars.as_str()
        })
        .collect()
}

/// Reads the raw and unescaped literals used by the round-trip generator.
#[cfg(test)]
fn literal_text(literal: &str) -> Option<&str> {
    let inner = literal.strip_prefix('[').and_then(|it| it.strip_suffix(']')).unwrap_or(literal);
    let len = find_str_lit_len(inner)?;
    if len != inner.len() {
        return None;
    }
    match inner.strip_prefix('r') {
        Some(raw) => {
            let hashes = raw.len() - raw.trim_start_matches('#').len();
            raw.get(hashes + 1..raw.len() - hashes - 1)
        }
        None => inner.get(1..inner.len() - 1),
    }
}

#[cfg(test)]
mod tests {
    use blaze_sim::{Broke, Config, Tape};

    use super::{
        Patchwork, Position, Syntax, TOO_FEW_HASHES, expect_text, format_inline, format_patch,
        literal_text, locate, locate_inline, trim_indent, trimmed,
    };

    #[test]
    fn snapshot_publish_rejects_stale_contents_and_reserved_sibling() -> std::io::Result<()> {
        use std::{fs, panic::catch_unwind};

        let mut attempt = 0u64;
        let root = loop {
            let root = std::env::temp_dir().join(format!("expect-publish-{}-{attempt}", std::process::id()));
            match fs::create_dir(&root) {
                Ok(()) => break root,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => attempt += 1,
                Err(error) => return Err(error),
            }
        };
        let path = root.join("snapshot");
        let temp = root.join("snapshot.expect.tmp");
        super::publish(&path, "old", None);
        assert!(catch_unwind(|| super::publish(&path, "stale", None)).is_err());
        assert_eq!(fs::read_to_string(&path)?, "old");
        let reservation = fs::File::create_new(&temp)?;
        assert!(catch_unwind(|| super::publish(&path, "racing", Some("old"))).is_err());
        assert_eq!(fs::read_to_string(&path)?, "old");
        drop(reservation);
        fs::remove_file(temp)?;
        super::publish(&path, "new", Some("old"));
        assert_eq!(fs::read_to_string(&path)?, "new");
        fs::remove_file(path)?;
        fs::remove_dir(root)
    }

    #[test]
    fn earlier_edits_shift_later_replacement_ends() -> Result<(), super::PatchError> {
        let mut work = Patchwork::new("abcdefg".to_owned());
        work.patch(3..4, "λλ")?;
        work.patch(0..2, "")?;
        work.patch(2..2, "!")?;
        work.patch(5..6, "🦀")?;
        assert_eq!(work.text, "!cλλe🦀g");
        Ok(())
    }

    #[test]
    fn rejected_edits_preserve_text_and_offsets() -> Result<(), super::PatchError> {
        let mut work = Patchwork::new("λx".to_owned());
        assert!(matches!(work.patch(1..2, "x"), Err(super::PatchError::InvalidRange)));
        work.patch(0..2, "y")?;
        assert!(matches!(work.patch(0..3, "z"), Err(super::PatchError::Overlap)));
        work.patch(2..3, "!")?;
        assert_eq!(work.text, "y!");
        Ok(())
    }

    #[test]
    fn snapshot_updates_preserve_blank_lines() {
        for actual in ["\n", "  \n\n", "a\n  \nb\n"] {
            let literal = format_patch(Some(4), actual);
            assert_eq!(literal_text(&literal).map(trimmed).as_deref(), Some(actual));
        }
    }

    #[test]
    fn stale_snapshot_with_mismatched_delimiters_is_rejected() {
        let pos = Position { file: "t.rs", line: 1, column: 1 };
        assert_eq!(locate("expect![[\"old\"])", pos), Err("wrong closing delimiter for the `expect!`"));
    }

    #[test]
    fn function_updates_replace_only_the_first_literal() -> Result<(), String> {
        expect_text("\n    a\n      b\n  ", "a\n  b\n");
        let file = "λ(); test_utils::expect_text(\n    r#\"old, text\"#, &render(a, b));";
        let position = Position { file: "t.rs", line: 1, column: 6 };
        let loc = locate_inline(file, position, Syntax::Function)?;
        let actual = "one\n\"#two\n";
        let patch = format_inline(Some(loc.line_indent), actual, Syntax::Function);
        let mut work = Patchwork::new(file.to_owned());
        work.patch(loc.literal_range, &patch).map_err(|error| format!("{error:?}"))?;
        assert_eq!(
            work.as_str(),
            "λ(); test_utils::expect_text(\n    r##\"\n    one\n    \"#two\n\"##, &render(a, b));"
        );
        let again = locate_inline(work.as_str(), position, Syntax::Function)?;
        let literal = work.as_str().get(again.literal_range).ok_or("missing literal")?;
        assert_eq!(literal_text(literal).map(trimmed).as_deref(), Some(actual));
        Ok(())
    }

    #[test]
    fn function_updates_reject_nonliteral_or_stale_calls() {
        let pos = Position { file: "t.rs", line: 1, column: 1 };
        for source in [
            "expect_text(expected, actual)",
            "expect_text(\"old\".trim(), actual)",
            "expect_text([\"old\"], actual)",
            "other(\"old\", actual)",
        ] {
            assert!(locate_inline(source, pos, Syntax::Function).is_err());
        }
    }

    #[test]
    fn trim_indent_drops_the_first_newline_and_the_common_indent() {
        assert_eq!(trim_indent("\n    a\n      b\n\n    c\n  "), "a\n  b\n\nc\n");
        assert_eq!(trim_indent("  a\n b\n"), " a\nb\n");
        assert_eq!(trimmed("  one line  "), "  one line  ");
        assert_eq!(trimmed(""), "");
    }

    /// A text with no line that only has blanks before its end, at least one line starting
    /// with no blank, and every character an update has to quote.
    fn snapshot(tape: &Tape) -> String {
        let lines = tape.below(4, "lines") + 1;
        let mut text = String::new();
        for at in 0..lines {
            if at > 0 {
                text.push('\n');
            }
            let blank = at > 0 && tape.one_in(4, "blank");
            if blank {
                continue;
            }
            text.push_str(&tape.text_from("a\"#\\r", 1..=1, "first"));
            if at > 0 && tape.coin("indented") {
                text.insert_str(text.len() - 1, "  ");
            }
            text.push_str(&tape.text_from("a \"#\\r", 0..=8, "rest"));
        }
        if tape.coin("ends with a newline") {
            text.push('\n');
        }
        text
    }

    /// What `expect!` reads from the literal an update writes for `actual`.
    fn round_trip(tape: &Tape) -> Result<(), Broke> {
        let actual = snapshot(tape);
        let indent = if tape.coin("indent") { Some(tape.index(9, "line indent")) } else { None };
        let literal = format_patch(indent, &actual);
        let Some(data) = literal_text(&literal) else {
            return Err(Broke::Oracle(format!(
                "the literal {literal:?} written for {actual:?} ends before its end"
            )));
        };
        let read = trimmed(data);
        if read != actual {
            return Err(Broke::Oracle(format!(
                "the literal {literal:?} written for {actual:?} reads back as {read:?}"
            )));
        }
        Ok(())
    }

    /// The invariant: the literal an update writes reads back, through `expect!`'s trimming,
    /// as the text it was written for.
    #[test]
    fn an_updated_literal_reads_back_as_the_actual_text() {
        blaze_sim::check(Config::cases(500), round_trip);
    }

    #[derive(Clone, Copy, Debug)]
    enum Plant {
        Clean,
        TooFewHashes,
    }

    #[test]
    fn the_oracle_catches_too_few_hashes() {
        let run = |tape: &Tape, plant: Plant| {
            TOO_FEW_HASHES.with(|it| it.set(matches!(plant, Plant::TooFewHashes)));
            let ran = round_trip(tape);
            TOO_FEW_HASHES.with(|it| it.set(false));
            ran
        };
        let config = Config::cases(500);
        blaze_sim::control(config, Plant::Clean, Plant::TooFewHashes, "written for", run);
    }

    /// Two `expect!`s in one file, the first growing by lines: the second is found by its line
    /// in the original text and patched where it is now.
    #[test]
    fn two_updates_in_one_file_patch_both_literals() -> Result<(), String> {
        let file = "fn t() {\n    expect![[r#\"\n        old\n    \"#]].assert_eq(&a);\n    expect![\"x\"].assert_eq(&b);\n}\n";
        let first = Position { file: "t.rs", line: 2, column: 5 };
        let second = Position { file: "t.rs", line: 5, column: 5 };
        let mut patchwork = Patchwork::new(file.to_owned());
        for (position, actual) in [(first, "one\n\"#two\n"), (second, "y")] {
            let loc = locate(file, position)?;
            patchwork.patch(loc.literal_range, &format_patch(Some(loc.line_indent), actual))
                .map_err(|error| format!("{error:?}"))?;
        }
        assert_eq!(
            patchwork.text,
            "fn t() {\n    expect![[r##\"\n        one\n        \"#two\n    \"##]].assert_eq(&a);\n    expect![\"y\"].assert_eq(&b);\n}\n"
        );
        let again = locate(patchwork.as_str(), first)?;
        let literal = patchwork.as_str().get(again.literal_range).ok_or("invalid literal range")?;
        assert_eq!(literal_text(literal).map(trimmed).as_deref(), Some("one\n\"#two\n"));
        Ok(())
    }
}
