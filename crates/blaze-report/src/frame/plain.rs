//! The views of a finding that are not drawn for eyes (decision D70): `agent`, one or two plain
//! lines a finding with nothing decorative, plus migration guidance for hard edition gates, and
//! `json`, the same fields as data, one object a line. Both read the same facts the frame does
//! ([`Plain`]); the caller picks the view once,
//! at the command's edge ([`view`]).
//!
//! The agent view, exactly, for a finding with a fix and its closing line:
//!
//! ```text
//! e7k2q  error[E0425]  src/main.rs:1:37  cannot find value `c` in this scope
//!        fix: replace `c` with `b` (1:37-1:38): `b` is in scope, is a `u32`, and is never used
//! 1 error, 1 fix: blaze check --fix e7k2q
//! ```
//!
//! JSON fields, in this order: `id`, `severity`, `code`, `path`, `line`, `col`, `end_line`,
//! `end_col`, `message`, `fix` (`null`, or `start_line`, `start_col`, `end_line`, `end_col`,
//! `replace`, `with`, `reason`). Hard edition gates add `guidance`, an array of remedy options.
//! A note is `{"note": ..}`; the closing object's fields are `errors`, `warnings`, `fixes`,
//! `command`, `not_checked`.

use blaze_own::{Alloc, cap::String};
use blaze_text::{Put, Writes};

use super::{Caps, Counts, Coverage, Edit, Output, edition_fix_box, fix_box_into, line_col};
use super::text::Sink;
use crate::Severity;

/// Which view a command prints its findings in (`--view person|agent|json`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum View {
    /// The drawn diagnostic ([`super::render`]).
    Person,
    /// Plain lines for a program that reads them ([`agent`]).
    Agent,
    /// One JSON object a line ([`json`]).
    Json,
}

impl View {
    /// `person`, `agent` or `json`.
    pub fn parse(word: &str) -> Option<View> {
        match word {
            "person" => Some(View::Person),
            "agent" => Some(View::Agent),
            "json" => Some(View::Json),
            _ => None,
        }
    }
}

/// The view a command prints in: the one asked, else `person` on a terminal and `agent` off one
/// (a pipe, a file, a tool call), so a program that runs the command gets the compact view
/// without knowing a flag. `terminal` is the one test the command's edge made of its output, the
/// same value [`super::detect`] is given.
pub fn view(asked: Option<View>, terminal: bool) -> View {
    match (asked, terminal) {
        (Some(view), _) => view,
        (None, true) => View::Person,
        (None, false) => View::Agent,
    }
}

/// One finding, as the plain views say it.
#[derive(Clone, Copy, Debug)]
pub struct Plain<'a> {
    /// Its id as shown (D70: five characters, longer only where two share a prefix).
    pub id: &'a str,
    pub severity: Severity,
    /// The rule's name (`syntax`, `unresolved`, `E0425`).
    pub code: &'a str,
    /// Where it is: the file as shown, or, for a finding of no file, what it is about.
    pub path: &'a str,
    /// The file's text, for `line:col`; `None` for a finding of no file.
    pub text: Option<&'a [u8]>,
    /// File-relative: the printer added the item's place to the record's range.
    pub start: u32,
    pub end: u32,
    /// Plain words, code in backticks.
    pub message: &'a str,
    /// The one edit its fix makes, and why it is the fix.
    pub fix: Option<(Edit<'a>, &'a str)>,
}

/// Why a plain view was not written: the finding or fix does not fit its text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlainError {
    /// A range is outside the text, reversed, or an edit splits a character.
    OutOfText { start: u32, end: u32, len: usize },
    /// The edit covers invalid UTF-8, relative to its starting byte.
    InvalidUtf8 { start: u32, source: core::str::Utf8Error },
}

impl core::fmt::Display for PlainError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            PlainError::OutOfText { start, end, len } => {
                write!(f, "blaze_report::frame::plain: range {start}..{end} is not in its file of {len} bytes")
            }
            PlainError::InvalidUtf8 { start, source } => {
                write!(f, "blaze_report::frame::plain: a fix's edit starting at byte {start}: {source}")
            }
        }
    }
}

impl core::error::Error for PlainError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            PlainError::OutOfText { .. } => None,
            PlainError::InvalidUtf8 { source, .. } => Some(source),
        }
    }
}

// Validate before writing either view. Otherwise line_col clamps a stale
// location to EOF, and a fix without source text silently disappears.
fn checked_fix<'a>(plain: &Plain<'a>) -> Result<Option<(Edit<'a>, &'a str, &'a str, &'a [u8])>, PlainError> {
    if let Some(text) = plain.text {
        if plain.start > plain.end || super::index_of(plain.end) > text.len() {
            return Err(PlainError::OutOfText { start: plain.start, end: plain.end, len: text.len() });
        }
    }
    let Some((edit, reason)) = plain.fix else { return Ok(None) };
    let text = plain.text.ok_or(PlainError::OutOfText { start: edit.start, end: edit.end, len: 0 })?;
    Ok(Some((edit, reason, replaced(text, &edit)?, text)))
}

/// What a fix replaces: the text under it, checked to be text.
fn replaced<'t>(text: &'t [u8], edit: &Edit<'_>) -> Result<&'t str, PlainError> {
    let bad = PlainError::OutOfText { start: edit.start, end: edit.end, len: text.len() };
    let start = super::index_of(edit.start);
    let bytes = text.get(start..super::index_of(edit.end)).ok_or(bad)?;
    // An empty slice is valid UTF-8 even inside a scalar. Check only the possible
    // crossing scalar, since unrelated bytes in the file may be malformed.
    if bytes.is_empty() && matches!(text.get(start), Some(0x80..=0xbf)) {
        for lead in start.saturating_sub(3)..start {
            let len = match *text.get(lead).ok_or(bad)? {
                0xc2..=0xdf => 2,
                0xe0..=0xef => 3,
                0xf0..=0xf4 => 4,
                _ => 0,
            };
            if lead + len > start && text.get(lead..lead + len).is_some_and(|s| core::str::from_utf8(s).is_ok()) {
                return Err(bad);
            }
        }
    }
    core::str::from_utf8(bytes).map_err(|source| PlainError::InvalidUtf8 { start: edit.start, source })
}

/// `text` with every control character a space: a plain line stays one line.
fn plain_str(out: &mut impl Put, text: &str) {
    for c in text.chars() {
        out.char(if super::text::needs_escape(c) { ' ' } else { c });
    }
}

/// `line:col`.
fn at(out: &mut impl Put, (line, col): (u32, u32)) {
    out.int(line).str(":").int(col);
}

/// One finding in the agent view: `<id>  error[<code>]  <file:line:col>  <message>`, then, for a
/// fix, `fix: replace `x` with `y` (l:c-l:c): <reason>` under the code (`delete` and `insert`
/// where one side is empty; a replaced text that ends a line is shown without its newline).
/// An edition gate also lists its migration options as plain `fix` lines.
pub fn agent(out: &mut String, plain: &Plain<'_>) -> Result<(), PlainError> using alloc: Alloc<'_> {
    agent_into(&mut Sink(out, alloc), plain)
}

/// [`agent`] for a caller-supplied text sink.
pub(crate) fn agent_into<'a>(out: &mut impl Output<'a>, plain: &Plain<'_>) -> Result<(), PlainError> {
    let fix = checked_fix(plain)?;
    plain_str(out, plain.id);
    out.str("  ").str(plain.severity.label()).str("[");
    plain_str(out, plain.code);
    out.str("]  ");
    plain_str(out, plain.path);
    if let Some(text) = plain.text {
        out.str(":");
        at(out, line_col(text, plain.start));
    }
    out.str("  ");
    plain_str(out, plain.message);
    out.str("\n");
    if let Some((edit, reason, old, text)) = fix {
        for _ in 0..plain.id.chars().count() + 2 {
            out.char(' ');
        }
        out.str("fix: ");
        let old = match old {
            "\n" => "\\n",
            "\r\n" => "\\r\\n",
            line => line.strip_suffix("\r\n").or_else(|| line.strip_suffix('\n')).unwrap_or(line),
        };
        match (old.is_empty(), edit.insert.is_empty()) {
            (false, false) => {
                out.str("replace `");
                plain_str(out, old);
                out.str("` with `");
                plain_str(out, edit.insert);
                out.str("`");
            }
            (false, true) => {
                out.str("delete `");
                plain_str(out, old);
                out.str("`");
            }
            (true, _) => {
                out.str("insert `");
                plain_str(out, edit.insert);
                out.str("`");
            }
        }
        out.str(" (");
        at(out, line_col(text, edit.start));
        out.str("-");
        at(out, line_col(text, edit.end));
        out.str("): ");
        plain_str(out, reason);
        out.str("\n");
    }
    if let Some(guidance) = edition_fix_box(plain.code) {
        fix_box_into(out, &guidance, Caps::LINES);
    }
    Ok(())
}

/// One finding as one JSON object and a newline, fields in the module's stated order.
pub fn json(out: &mut String, plain: &Plain<'_>) -> Result<(), PlainError> using alloc: Alloc<'_> {
    json_into(&mut Sink(out, alloc), plain)
}

/// [`json`] for a caller-supplied text sink.
pub(crate) fn json_into(out: &mut impl Put, plain: &Plain<'_>) -> Result<(), PlainError> {
    let fix = checked_fix(plain)?;
    out.str("{\"id\":");
    out.json_str(plain.id);
    out.str(",\"severity\":");
    out.json_str(plain.severity.label());
    out.str(",\"code\":");
    out.json_str(plain.code);
    out.str(",\"path\":");
    out.json_str(plain.path);
    match plain.text {
        Some(text) => {
            let (line, col) = line_col(text, plain.start);
            let (end_line, end_col) = line_col(text, plain.end);
            out.str(",\"line\":").int(line).str(",\"col\":").int(col).str(",\"end_line\":").int(end_line).str(",\"end_col\":").int(end_col);
        }
        None => {
            out.str(",\"line\":null,\"col\":null,\"end_line\":null,\"end_col\":null");
        }
    }
    out.str(",\"message\":");
    out.json_str(plain.message);
    out.str(",\"fix\":");
    match fix {
        None => {
            out.str("null");
        }
        Some((edit, reason, old, text)) => {
            let (sl, sc) = line_col(text, edit.start);
            let (el, ec) = line_col(text, edit.end);
            out.str("{\"start_line\":").int(sl).str(",\"start_col\":").int(sc).str(",\"end_line\":").int(el).str(",\"end_col\":").int(ec);
            out.str(",\"replace\":");
            out.json_str(old);
            out.str(",\"with\":");
            out.json_str(edit.insert);
            out.str(",\"reason\":");
            out.json_str(reason);
            out.str("}");
        }
    }
    if let Some(guidance) = edition_fix_box(plain.code) {
        out.str(",\"guidance\":[");
        for (index, option) in guidance.options.iter().enumerate() {
            if index != 0 {
                out.char(',');
            }
            out.str("{\"label\":");
            out.json_str(option.label);
            out.str(",\"file_hint\":");
            out.json_str(option.file_hint);
            out.str(",\"command\":");
            out.json_str(option.command);
            out.str(",\"code_lines\":[");
            for (index, line) in option.code_lines.iter().enumerate() {
                if index != 0 {
                    out.char(',');
                }
                out.json_str(line);
            }
            out.str("]}");
        }
        out.char(']');
    }
    out.str("}\n");
    Ok(())
}

/// A note about the command in the JSON view: `{"note": ..}`. (The agent view's note is the
/// line form's `note: words`, [`super::note`] off a terminal.)
pub fn json_note(out: &mut String, words: &str) using alloc: Alloc<'_> {
    json_note_into(&mut Sink(out, alloc), words)
}

/// [`json_note`] for a caller-supplied text sink.
pub(crate) fn json_note_into(out: &mut impl Put, words: &str) {
    out.str("{\"note\":");
    out.json_str(words);
    out.str("}\n");
}

/// `--fix` refused, in the JSON view: `{"refused": ..}`.
pub fn json_refused(out: &mut String, words: &str) using alloc: Alloc<'_> {
    json_refused_into(&mut Sink(out, alloc), words)
}

/// [`json_refused`] for a caller-supplied text sink.
pub(crate) fn json_refused_into(out: &mut impl Put, words: &str) {
    out.str("{\"refused\":");
    out.json_str(words);
    out.str("}\n");
}

/// What a plain view's last line says.
#[derive(Clone, Copy, Debug)]
pub struct PlainClosing<'a> {
    pub counts: Counts,
    /// The ids of the findings whose fix this command can apply, in the order printed.
    pub fixes: &'a [&'a str],
    /// The stages the command is defined to run that it did not.
    pub coverage: Option<Coverage<'a>>,
    /// The command that was run: `blaze check`.
    pub command: &'a str,
}

/// The command that applies `fixes`: by its one id, or `all`.
fn fix_command<'a>(fixes: &[&'a str]) -> Option<&'a str> {
    match fixes {
        [] => None,
        [one] => Some(one),
        _ => Some("all"),
    }
}

/// The agent view's end: the stages NOT checked, one line, when any (an agent must never read a
/// pass that is not one), then `1 error, 1 fix: blaze check --fix e7k2q`, or `0 errors: blaze
/// check`: the counts, and the command to run next.
pub fn agent_closing(out: &mut String, closing: &PlainClosing<'_>) using alloc: Alloc<'_> {
    agent_closing_into(&mut Sink(out, alloc), closing)
}

/// [`agent_closing`] for a caller-supplied text sink.
pub(crate) fn agent_closing_into(out: &mut impl Put, closing: &PlainClosing<'_>) {
    if let Some(coverage) = closing.coverage {
        out.str("incomplete: NOT checked: ");
        for (i, stage) in coverage.not.iter().enumerate() {
            if i > 0 {
                out.str(", ");
            }
            plain_str(out, stage);
        }
        out.str("\n");
    }
    let counts = closing.counts;
    // A task that failed on its own is no error of the code: counted first, by itself.
    if counts.failures > 0 {
        out.int(counts.failures).str(if counts.failures == 1 { " failure, " } else { " failures, " });
    }
    out.int(counts.errors).str(if counts.errors == 1 { " error" } else { " errors" });
    if counts.warnings > 0 {
        out.str(", ").int(counts.warnings).str(if counts.warnings == 1 { " warning" } else { " warnings" });
    }
    let n = closing.fixes.len();
    if n > 0 {
        out.str(", ").int(n).str(if n == 1 { " fix" } else { " fixes" });
    }
    out.str(": ");
    plain_str(out, closing.command);
    if let Some(selector) = fix_command(closing.fixes) {
        out.str(" --fix ");
        plain_str(out, selector);
    }
    out.str("\n");
}

/// The JSON view's end: one object, `{"errors":1,"warnings":0,"fixes":1,"command":"blaze check
/// --fix e7k2q","not_checked":["types","borrows"]}`.
pub fn json_closing(out: &mut String, closing: &PlainClosing<'_>) using alloc: Alloc<'_> {
    json_closing_into(&mut Sink(out, alloc), closing)
}

/// [`json_closing`] for a caller-supplied text sink.
pub(crate) fn json_closing_into(out: &mut impl Put, closing: &PlainClosing<'_>) {
    let counts = closing.counts;
    out.str("{");
    // Only when there are any: a run with none keeps its object as before.
    if counts.failures > 0 {
        out.str("\"failures\":").int(counts.failures).str(",");
    }
    out.str("\"errors\":").int(counts.errors).str(",\"warnings\":").int(counts.warnings);
    out.str(",\"fixes\":").int(closing.fixes.len()).str(",\"command\":\"");
    blaze_text::escape::json(closing.command, out);
    if let Some(selector) = fix_command(closing.fixes) {
        out.str(" --fix ");
        blaze_text::escape::json(selector, out);
    }
    out.str("\",\"not_checked\":[");
    for (i, stage) in closing.coverage.into_iter().flat_map(|coverage| coverage.not).enumerate() {
        if i > 0 {
            out.str(",");
        }
        out.json_str(stage);
    }
    out.str("]}\n");
}
