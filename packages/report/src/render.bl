//! The one renderer of a [`Report`]: a pure function of the report, what the terminal can do
//! ([`Caps`]) and the directories paths are shown from ([`Roots`]). Nothing here reads the
//! environment or a clock; [`crate::terminal`] works out the caps.
//!
//! On a terminal (colour): the severity in its colour, names bold, metadata (versions, paths,
//! hashes, counts, the box) dim, code and commands as a code span (red-ish on a dim
//! background), the rest in the terminal's own colour; never a whole line one colour. Without
//! colour (a pipe, CI, `NO_COLOR`), code is in backticks and nothing else changes, so a log
//! reads the same. With a width, the lines of the box wrap at words; a command never wraps,
//! so it pastes whole.

use blaze_data::{ToValue, Value};
use blaze_json::{BytesAs, KeyOrder, WriteOptions};
use blaze_own::{Alloc, cap};

use crate::frame::text::{PATH_PUNCTUATION, encoded, escape_edit, wrap_preserving_spaces};
use crate::ui::visible_width;
use crate::{PatchEdit, Report, Severity, Span, Text, WitnessChain, WitnessKind};

/// Only the renderer writes terminal instructions. Use the same visible stand-ins
/// as source frames, borrowing the original field in the common case.
pub(crate) fn safe(text: &str) -> std::borrow::Cow<'_, str> {
    use crate::frame::text::{escape, needs_escape};
    let Some(at) = text.find(needs_escape) else { return std::borrow::Cow::Borrowed(text) };
    // A char predicate always finds a UTF-8 boundary.
    let (prefix, rest) = text.split_at(at);
    let mut out = String::from(prefix);
    for c in rest.chars() {
        if needs_escape(c) {
            let (bytes, len, _) = escape(c, true);
            if let Some(picture) = bytes.get(..usize::from(len)).and_then(|part| core::str::from_utf8(part).ok()) {
                out.push_str(picture);
            } else {
                out.extend(c.escape_unicode());
            }
        } else {
            out.push(c);
        }
    }
    std::borrow::Cow::Owned(out)
}

const RESET: &str = "\x1b[0m";
const BOLD: &str = "\x1b[1m";
const DIM: &str = "\x1b[2m";
/// The severities' colours: cargo's, bold and bright.
const ERROR: &str = "\x1b[1m\x1b[91m";
const WARN: &str = "\x1b[1m\x1b[93m";
const NOTE: &str = "\x1b[1m\x1b[92m";
/// A code span and a command, as the palette gives them to a terminal of 16 colours: a
/// report's renderer is told only whether there is colour ([`Caps`]), so it takes the values
/// every terminal has.
const CODE: &str = "\x1b[1m";
const COMMAND: &str = "\x1b[1;4m";

/// `text` as one line for `caps`, its paths shown from `roots`: a message outside a report's
/// box.
pub fn text_into(out: &mut String, text: &crate::Text, caps: Caps, roots: &Roots<'_>) {
    for span in &text.0 {
        piece(out, span, caps, roots);
    }
}

/// What the terminal a report is rendered for can do.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Caps {
    /// ANSI colour and styles.
    pub color: bool,
    /// OSC 8 hyperlinks, for paths.
    pub links: bool,
    /// The columns to wrap the box's lines at; `None` never wraps.
    pub width: Option<u16>,
}

impl Caps {
    /// A pipe, a file, CI: no escape of any kind, nothing wrapped.
    pub const PLAIN: Caps = Caps { color: false, links: false, width: None };
}

/// The directories a path is shown from: below the workspace's root as a relative path, else
/// below home as `~/...`, else whole.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Roots<'a> {
    pub workspace: Option<&'a str>,
    pub home: Option<&'a str>,
}

impl Roots<'static> {
    pub const NONE: Roots<'static> = Roots { workspace: None, home: None };
}

/// `report` rendered for `caps`, each line ending in a newline.
pub fn render(report: &Report, caps: Caps, roots: &Roots<'_>) -> String {
    let mut out = String::with_capacity(256); // alloc: a report's text, once
    render_into(&mut out, report, caps, roots);
    out
}

/// [`render`] at the end of `out`.
pub fn render_into(out: &mut String, report: &Report, caps: Caps, roots: &Roots<'_>) {
    let style = match report.severity {
        Severity::Error => ERROR,
        Severity::Warning => WARN,
        Severity::Note => NOTE,
    };
    painted(out, caps, style, report.severity.label());
    out.push_str(": ");
    // Leave at least half the row for the message, even for a long chain of causes.
    let limit = crate::ui::Theme::from_caps(&caps).width / 2;
    let scratch = blaze_own::Erased::new(std::alloc::Global);
    for (visit, report, depth) in report.walk(scratch.handle()) {
        let indent = (depth * 2).min(limit);
        match visit {
            crate::Visit::Enter => {
                if depth != 0 {
                    spaces(out, indent);
                    painted(out, caps, DIM, "caused by");
                    out.push_str(": ");
                }
                headline(out, report, caps, roots);
                body(out, report, caps, roots, indent);
            }
            crate::Visit::Leave => {
                fixes(out, report, caps, roots, indent);
                footer(out, report, caps, roots, indent);
            }
        }
    }
}

/// Compact lines for agents. Reports have no finding id, so the first
/// column is the severity and optional rule. Patch ranges are bytes.
/// Facts use `fact[key]:` so keys cannot impersonate other labels.
/// A single fix uses `fix:` and `patch:`. With alternatives, choose one
/// number per report and apply all its `fix[n]:` and `patch[n]:` rows together.
pub fn render_agent(report: &Report, roots: &Roots<'_>) -> String {
    let mut out = String::new();
    let scratch = blaze_own::Erased::new(std::alloc::Global);
    for (visit, item, depth) in report.walk(scratch.handle()) {
        if let crate::Visit::Enter = visit {
            if depth != 0 {
                out.push_str("caused by: ");
            }
            out.push_str(item.severity.label());
            if let Some(rule) = &item.rule {
                out.push('[');
                out.push_str(&safe(rule));
                out.push(']');
            }
            if let Some(at) = &item.at {
                out.push_str("  ");
                agent_text(&mut out, at, roots);
            }
            out.push_str("  ");
            agent_text(&mut out, &item.headline, roots);
            for fact in &item.facts {
                out.push_str("\n       fact[");
                out.push_str(&safe(&fact.key));
                out.push_str("]: ");
                agent_text(&mut out, &fact.text, roots);
            }
            if let Some(blocks) = &item.blocks {
                out.push_str("\n       ");
                agent_text(&mut out, &blocks.text(), roots);
            }
            if let Some(chain) = &item.witness {
                witness_lines(&mut out, chain, "\n       ", true);
            }
            for (number, fix) in (1_u64..).zip(&item.fixes) {
                let alternative = (item.fixes.len() > 1).then_some(number);
                if let Some(note) = &fix.note {
                    fix_label(&mut out, "\n       ", "fix", alternative);
                    agent_text(&mut out, note, roots);
                }
                for line in &fix.lines {
                    fix_label(&mut out, "\n       ", "fix", alternative);
                    out.push_str(&safe(line));
                }
                for row in patch_rows(fix.patches(), roots) {
                    match row {
                        Ok(patch) => {
                            fix_label(&mut out, "\n       ", "patch", alternative);
                            patch_body(&mut out, patch, Caps::PLAIN, roots);
                        }
                        Err(error) => {
                            fix_label(&mut out, "\n       ", "patch-refused", alternative);
                            out.push_str(&safe(&error.to_string()));
                        }
                    }
                }
            }
            if let Some(log) = &item.log {
                out.push_str("\n       log: ");
                shown_into(&mut out, log, roots);
            }
            out.push('\n');
        }
    }
    out
}

pub(super) fn fix_label(out: &mut String, indent: &str, kind: &str, alternative: Option<u64>) {
    out.push_str(indent);
    out.push_str(kind);
    if let Some(number) = alternative {
        out.push('[');
        crate::push_number(out, number);
        out.push(']');
    }
    out.push_str(": ");
}

fn agent_text(out: &mut String, text: &Text, roots: &Roots<'_>) {
    for span in &text.0 {
        match span {
            Span::Plain(words) => out.push_str(&safe(words)),
            Span::Code(_) | Span::Var(_) | Span::Path(_) | Span::Package { .. }
            | Span::Version(_) | Span::Hash(_) | Span::Command(_) | Span::Strong(_)
            | Span::Count(_) | Span::Took(_) => piece(out, span, Caps::PLAIN, roots),
        }
    }
}

fn witness_rows(chain: &WitnessChain, agent: bool) -> impl Iterator<Item = String> + '_ {
    let summary = chain.summary.iter().map(|words| format!("witness: {}", safe(words)));
    summary.chain(chain.steps.iter().map(move |step| {
        let mut row = String::new();
        if agent {
            row.push_str("witness[");
            row.push_str(step.kind.label());
            row.push_str("]: ");
        }
        if !agent || step.kind == WitnessKind::Counterexample {
            row.push_str(step.kind.prefix());
            row.push_str(": ");
        }
        row.push_str(&safe(&step.detail));
        if let Some(at) = &step.at {
            row.push_str(" via ");
            row.push_str(&safe(at));
        }
        row
    }))
}

pub(crate) fn witness_lines(out: &mut String, chain: &WitnessChain, before: &str, agent: bool) {
    for row in witness_rows(chain, agent) {
        out.push_str(before);
        out.push_str(&row);
    }
}

/// Validate the whole fix before exposing even its first edit.
fn patch_rows<'a>(patches: &'a [PatchEdit], roots: &Roots<'_>)
    -> impl Iterator<Item = Result<&'a PatchEdit, crate::PatchError>>
{
    let (edits, refusal): (&[PatchEdit], _) = match PatchEdit::validate_group_with_root(patches, roots.workspace) {
        Ok(()) => (patches, None),
        Err(error) => (&[], Some(Err(error))),
    };
    edits.iter().map(Ok).chain(refusal)
}

fn patch_line(out: &mut String, row: Result<&PatchEdit, crate::PatchError>, caps: Caps, roots: &Roots<'_>) {
    match row {
        Ok(patch) => {
            painted(out, caps, DIM, "patch: ");
            patch_body(out, patch, caps, roots);
        }
        Err(error) => {
            painted(out, caps, DIM, "patch (refused: ");
            out.push_str(&safe(&error.to_string()));
            painted(out, caps, DIM, ")");
        }
    }
}

pub(super) fn patch_body(out: &mut String, patch: &PatchEdit, caps: Caps, roots: &Roots<'_>) {
    path(out, patch.path(), caps, roots);
    out.push_str(" [");
    crate::push_number(out, u64::from(patch.start()));
    out.push_str("..");
    crate::push_number(out, u64::from(patch.end()));
    out.push_str("]: ");
    if patch.replace().is_empty() {
        out.push_str("insert ");
    } else {
        out.push_str(if patch.with().is_empty() { "delete " } else { "replace " });
        code(out, caps, |out| escape_edit(patch.replace(), |c| out.push(c)));
        if !patch.with().is_empty() {
            out.push_str(" with ");
        }
    }
    if patch.replace().is_empty() || !patch.with().is_empty() {
        code(out, caps, |out| escape_edit(patch.with(), |c| out.push(c)));
    }
    if !patch.reason().is_empty() {
        out.push_str(" (");
        out.push_str(&safe(patch.reason()));
        out.push(')');
    }
}

/// How a report is written as JSON: one line, each map's keys in the order its type declares
/// them (crate::data), no bytes.
const JSON: WriteOptions =
    WriteOptions { style: blaze_json::Style::Compact, keys: KeyOrder::Insertion, bytes: BytesAs::Refuse };

/// `report` as one line of JSON in `alloc`, without its newline: every field, nothing
/// shortened.
pub fn json(report: &Report) -> cap::String using alloc: Alloc<'_> {
    json_text(&report.to_value(alloc))
}

/// `report` as a `--message-format=json` line in `alloc`, without its newline:
/// `{"reason":"blaze-report","report":{...}}`.
pub fn json_message(report: &Report) -> cap::String using alloc: Alloc<'_> {
    let message = crate::data::map_of(
        [("reason", "blaze-report".to_value(alloc)), ("report", report.to_value(alloc))],
        alloc,
    );
    json_text(&message)
}

// The JSON writer still produces its own allocator-bound string.
fn json_text(value: &Value<Alloc<'_>>) -> cap::String using alloc: Alloc<'_> {
    match blaze_json::to_string_in(value, JSON, alloc) {
        Ok(text) => cap::String::from_str(text.as_str()),
        Err(error) => {
            use blaze_text::Writes;
            let mut line = crate::frame::Buffer::new(alloc);
            line.str(r#"{"reason":"blaze-report-error","error":"#).json_str(&error.to_string()).str("}");
            cap::String::from_str(line.as_str())
        }
    }
}

/// The headline, its rule in brackets, and the newline.
fn headline(out: &mut String, report: &Report, caps: Caps, roots: &Roots<'_>) {
    text_into(out, &report.headline, caps, roots);
    if let Some(rule) = &report.rule {
        out.push_str("  ");
        styled(out, caps, DIM, |out| {
            out.push('[');
            match rule.split_once(':') {
                Some((area, name)) => {
                    out.push_str(&safe(area));
                    out.push_str(": ");
                    out.push_str(&safe(name));
                }
                None => out.push_str(&safe(rule)),
            }
            out.push(']');
        });
    }
    out.push('\n');
}

/// The box (where, the facts, what it blocks), each line `indent` columns in.
fn body(out: &mut String, report: &Report, caps: Caps, roots: &Roots<'_>, indent: usize) {
    let blocks = report.blocks.as_ref().map(crate::Blocks::text);
    let witness: Vec<Text> = report.witness.iter()
        .flat_map(|chain| witness_rows(chain, false))
        .map(Text::plain)
        .collect();
    // alloc: a report's lines, once
    let items: Vec<&Text> = report
        .at
        .iter()
        .chain(report.facts.iter().map(|it| &it.text))
        .chain(blocks.iter())
        .chain(witness.iter())
        .collect();
    for (at, text) in items.iter().enumerate() {
        let last = at + 1 == items.len();
        let glyph = match (items.len(), at) {
            (1, _) => "─",
            (_, 0) => "┌",
            _ if last => "└",
            _ => "│",
        };
        boxed(out, text, caps, roots, indent, glyph, if last { " " } else { "│" });
    }
}

/// One line of the box, `glyph` before it and `rest` before each line it wraps onto.
fn boxed(
    out: &mut String,
    text: &Text,
    caps: Caps,
    roots: &Roots<'_>,
    indent: usize,
    glyph: &str,
    rest: &str,
) {
    spaces(out, indent + 2);
    painted(out, caps, DIM, glyph);
    out.push(' ');
    let Some(width) = caps.width.filter(|&cols| cols != 0) else {
        text_into(out, text, caps, roots);
        out.push('\n');
        return;
    };
    // Keep an indivisible word whole even when the margin occupies the entire row.
    let room = usize::from(width).saturating_sub(indent + 4).max(1);
    let mut atoms = Atoms::default();
    atoms.of(text, caps, roots);
    let mut column = 0;
    // An atom and every one glued to it (no space between) stay together.
    for run in crate::adjacent_runs(&atoms.list, |_, next| next.space == 0) {
        let group: usize = run.iter().map(|it| it.width).sum();
        let mut space = run.first().map_or(0, |atom| atom.space);
        if column > 0 && column + space + group > room {
            out.push('\n');
            spaces(out, indent + 2);
            match rest {
                " " => out.push(' '),
                _ => painted(out, caps, DIM, rest),
            }
            out.push(' ');
            column = 0;
            space = 0;
        }
        spaces(out, space);
        for atom in run {
            match atom.what {
                Piece::Word(word) => out.push_str(&safe(word)),
                Piece::Span(span) => piece(out, span, Atoms::caps(caps), roots),
            }
        }
        column += space + group;
    }
    out.push('\n');
}

/// `fix   <command>`, ` or   <command>`: each alternative, its commands under each other.
fn fixes(out: &mut String, report: &Report, caps: Caps, roots: &Roots<'_>, indent: usize) {
    if report.fixes.is_empty() {
        return;
    }
    let width = caps.width.filter(|&cols| cols != 0).map(usize::from);
    let prefix = indent + 8;
    let patch_indent = if width.is_some_and(|cols| cols < prefix + 2) { 0 } else { prefix };
    out.push('\n');
    for (at, fix) in report.fixes.iter().enumerate() {
        let label = if at == 0 { "fix" } else { " or" };
        let mut first = true;
        if let Some(cols) = width.filter(|&cols| cols < prefix + 2 && fix.note.is_none()
            && fix.lines.is_empty() && !fix.patches().is_empty())
        {
            let heap = blaze_own::Erased::new(std::alloc::Global);
            with alloc = heap.handle() {
                wrap_preserving_spaces(label.trim_start(), cols, |row, _| {
                    painted(out, caps, DIM, row);
                    out.push('\n');
                });
            }
            first = false;
        } else {
            spaces(out, indent + 2);
            painted(out, caps, DIM, label);
            out.push_str("   ");
        }
        if let Some(note) = &fix.note {
            text_into(out, note, caps, roots);
            out.push('\n');
            first = false;
        }
        for line in &fix.lines {
            if !first {
                spaces(out, indent + 8);
            }
            first = false;
            // A command is pasted: no backticks around it, ever.
            painted(out, caps, CODE, line);
            out.push('\n');
        }
        for patch in patch_rows(fix.patches(), roots) {
            if first && patch_indent == 0 {
                out.push('\n');
            } else if !first {
                spaces(out, patch_indent);
            }
            first = false;
            if let Some(cols) = width {
                let mut line = String::new();
                patch_line(&mut line, patch, caps, roots);
                let room = cols - patch_indent;
                let heap = blaze_own::Erased::new(std::alloc::Global);
                let mut continuation = false;
                with alloc = heap.handle() {
                    wrap_preserving_spaces(&line, room, |row, _| {
                        if continuation {
                            out.push('\n');
                            spaces(out, patch_indent);
                        }
                        out.push_str(row);
                        continuation = true;
                    });
                }
            } else {
                patch_line(out, patch, caps, roots);
            }
            out.push('\n');
        }
        if first {
            out.push('\n');
        }
    }
}

/// `log   <path>      more: blaze explain <name>`, or `more  blaze explain <name>`.
fn footer(out: &mut String, report: &Report, caps: Caps, roots: &Roots<'_>, indent: usize) {
    // The package's full list of what it blocks when the box names only some, else the rule's
    // long text.
    let more = report.blocks.as_ref().filter(|blocks| blocks.more())
        .and_then(|_| report.subject()).or(report.rule.as_deref());
    if report.log.is_none() && more.is_none() {
        return;
    }
    out.push('\n');
    spaces(out, indent + 2);
    // Styled where there is colour; without, `styled` writes the words alone.
    let explain = |out: &mut String, name: &str| {
        styled(out, caps, CODE, |out| {
            out.push_str("blaze explain ");
            out.push_str(&safe(name));
        })
    };
    match (&report.log, more) {
        (Some(log), more) => {
            painted(out, caps, DIM, "log");
            out.push_str("   ");
            path(out, log, caps, roots);
            if let Some(name) = more {
                out.push_str("      ");
                painted(out, caps, DIM, "more:");
                out.push(' ');
                explain(out, name);
            }
        }
        (None, Some(name)) => {
            painted(out, caps, DIM, "more");
            out.push_str("  ");
            explain(out, name);
        }
        (None, None) => {}
    }
    out.push('\n');
}

fn code(out: &mut String, caps: Caps, write: impl FnOnce(&mut String)) {
    if caps.color {
        styled(out, caps, CODE, write);
    } else {
        out.push('`');
        write(out);
        out.push('`');
    }
}

/// One span, styled for `caps`; its width on the terminal is that of the words it wrote
/// outside escapes.
fn piece(out: &mut String, span: &Span, caps: Caps, roots: &Roots<'_>) {
    match span {
        Span::Plain(words) => {
            // Legacy words-only reports retain explicit line breaks.
            for (i, line) in words.split('\n').enumerate() {
                if i != 0 {
                    out.push('\n');
                }
                out.push_str(&safe(line));
            }
        }
        Span::Code(words) | Span::Var(words) => code(out, caps, |out| out.push_str(&safe(words))),
        Span::Path(it) => path(out, it, caps, roots),
        Span::Package { name, version } => {
            painted(out, caps, BOLD, name);
            if let Some(version) = version {
                out.push(' ');
                painted(out, caps, DIM, version);
            }
        }
        Span::Version(version) => painted(out, caps, DIM, version),
        Span::Hash(hash) => {
            let cut: usize = blaze_unicode::graphemes(hash).take(8).map(str::len).sum();
            painted(out, caps, DIM, hash.get(..cut).unwrap_or(hash));
        }
        Span::Command(command) => match caps.color {
            true => painted(out, caps, COMMAND, command),
            false => {
                out.push('`');
                out.push_str(&safe(command));
                out.push('`');
            }
        },
        Span::Strong(words) => painted(out, caps, BOLD, words),
        Span::Count(count) => styled(out, caps, DIM, |out| crate::push_number(out, *count)),
        Span::Took(ns) => styled(out, caps, DIM, |out| took_into(out, *ns)),
    }
}

/// A path as shown from `roots`, dim, and a link to the file where the terminal has links.
fn path(out: &mut String, path: &str, caps: Caps, roots: &Roots<'_>) {
    // The file a link names, in pieces written one after another: the path itself when it is
    // absolute, else the path below the workspace's root; none for a relative path and no
    // workspace.
    let target: Option<[&str; 3]> = match (path.starts_with('/'), roots.workspace) {
        (true, _) => Some(["", "", path]),
        (false, Some(workspace)) => Some([workspace.trim_end_matches('/'), "/", path]),
        (false, None) => None,
    };
    let link = caps.links && target.is_some();
    if let (true, Some(target)) = (link, target) {
        out.push_str("\x1b]8;;file://");
        for byte in target.iter().flat_map(|piece| piece.bytes()) {
            encoded(byte, PATH_PUNCTUATION, |c| out.push(c));
        }
        out.push_str("\x1b\\");
    }
    styled(out, caps, DIM, |out| shown_into(out, path, roots));
    if link {
        out.push_str("\x1b]8;;\x1b\\");
    }
}

/// `path` from the workspace's root (`.` for the root), else from home as `~/...`, else whole,
/// at the end of `out`.
fn shown_into(out: &mut String, path: &str, roots: &Roots<'_>) {
    if let Some(rest) = roots.workspace.and_then(|root| below(path, root)) {
        return out.push_str(&safe(if rest.is_empty() { "." } else { rest }));
    }
    if let Some(rest) = roots.home.and_then(|home| below(path, home)) {
        out.push('~');
        if !rest.is_empty() {
            out.push('/');
            out.push_str(&safe(rest));
        }
        return;
    }
    out.push_str(&safe(path));
}

/// What of `path` is below `dir`: `""` for `dir` itself, `None` for a path outside it.
fn below<'p>(path: &'p str, dir: &str) -> Option<&'p str> {
    let dir = dir.trim_end_matches('/');
    if dir.is_empty() {
        return None;
    }
    let rest = path.strip_prefix(dir)?;
    match rest.strip_prefix('/') {
        Some(rest) => Some(rest.trim_start_matches('/')),
        None if rest.is_empty() => Some(rest),
        None => None,
    }
}

/// A time: `0.12s` below 10 seconds, `38s` below a minute, `1m12s`, `2h05m`.
pub(crate) fn took_into(out: &mut String, ns: u64) {
    use blaze_text::Writes;
    let secs = ns / 1_000_000_000;
    // At most 20 decimal digits followed by a unit, two digits and a unit.
    let mut time = blaze_own::FixedString::<24>::new();
    match secs {
        0..10 => time.int(secs).str(".").int_zeros((ns % 1_000_000_000) / 10_000_000, 2).str("s"),
        10..60 => time.int(secs).str("s"),
        60..3600 => time.int(secs / 60).str("m").int_zeros(secs % 60, 2).str("s"),
        _ => time.int(secs / 3600).str("h").int_zeros((secs % 3600) / 60, 2).str("m"),
    };
    out.push_str(time.as_str());
}

/// `text` in `style` where there is colour.
fn painted(out: &mut String, caps: Caps, style: &str, text: &str) {
    styled(out, caps, style, |out| out.push_str(&safe(text)));
}

/// What `write` writes, in `style` where there is colour.
fn styled(out: &mut String, caps: Caps, style: &str, write: impl FnOnce(&mut String)) {
    if caps.color {
        out.push_str(style);
    }
    write(out);
    if caps.color {
        out.push_str(RESET);
    }
}

fn spaces(out: &mut String, count: usize) {
    out.extend(core::iter::repeat(' ').take(count));
}

/// A text cut at its spaces for wrapping: each atom a word or a styled span, the spaces
/// before it, and its width on the terminal. A word is the text's own; a span is rendered
/// once into `scratch` to be measured and again where it is written, so no atom is an index
/// into a buffer.
#[derive(Default)]
struct Atoms<'t> {
    /// The span being measured, cleared for each.
    scratch: String,
    list: Vec<Atom<'t>>,
}

struct Atom<'t> {
    space: usize,
    what: Piece<'t>,
    width: usize,
}

/// What an atom writes: a word of a plain span, or a whole styled span.
#[derive(Clone, Copy)]
enum Piece<'t> {
    Word(&'t str),
    Span(&'t Span),
}

impl<'t> Atoms<'t> {
    /// The caps a span of the box is rendered with, measured and written alike: never wrapped
    /// inside.
    fn caps(caps: Caps) -> Caps {
        Caps { width: None, ..caps }
    }

    fn of(&mut self, text: &'t Text, caps: Caps, roots: &Roots<'_>) {
        // The spaces before the next atom; those at the end of a span carry into the next.
        let mut space = 0;
        for span in &text.0 {
            match span {
                Span::Plain(words) => {
                    // Each `' '` is one column of space; the empty pieces between two in a row
                    // are no word.
                    for (at, word) in words.split(' ').enumerate() {
                        if at > 0 {
                            space += 1;
                        }
                        if word.is_empty() {
                            continue;
                        }
                        let width = blaze_unicode::str_width(&safe(word));
                        // alloc: a report's atoms, once
                        self.list.push(Atom { space, what: Piece::Word(word), width });
                        space = 0;
                    }
                }
                Span::Code(_) | Span::Path(_) | Span::Package { .. } | Span::Version(_)
                | Span::Hash(_) | Span::Var(_) | Span::Count(_) | Span::Took(_)
                | Span::Command(_) | Span::Strong(_) => {
                    self.scratch.clear();
                    piece(&mut self.scratch, span, Atoms::caps(caps), roots);
                    let width = visible_width(&self.scratch);
                    // alloc: as above
                    self.list.push(Atom { space, what: Piece::Span(span), width });
                    space = 0;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Caps, PatchEdit, Report, Roots, WitnessChain, render, render_agent, visible_width};
    use crate::{Fix, WitnessStep};

    #[test]
    fn repeated_slashes_after_workspace_root_render_as_a_relative_path() {
        let roots = Roots { workspace: Some("/w"), home: None };
        let mut out = String::new();
        super::shown_into(&mut out, "/w//src/a.rs", &roots);
        assert_eq!(out, "src/a.rs");
    }

    #[test]
    fn workspace_aliases_refuse_the_entire_patch_group() -> Result<(), crate::PatchError> {
        let relative = PatchEdit::new("src/lib.rs", 0, 2, "ab", "x", "")?;
        let absolute = PatchEdit::new("/w/src/lib.rs", 1, 3, "bc", "y", "")?;
        let report = Report::text("issue", None).fix(Fix::patch(relative)?.with_patch(absolute)?);
        for text in [render(&report, Caps::PLAIN, &Roots::NONE), render_agent(&report, &Roots::NONE)] {
            assert_eq!(text.matches("patch: ").count(), 2, "{text}");
            assert!(!text.contains("refused"), "{text}");
        }
        let roots = Roots { workspace: Some("/w"), home: None };
        for (text, warning) in [
            (render(&report, Caps::PLAIN, &roots), "patch (refused: overlapping edits in /w/src/lib.rs"),
            (render_agent(&report, &roots), "patch-refused: overlapping edits in /w/src/lib.rs"),
        ] {
            assert_eq!(text.matches(warning).count(), 1, "{text}");
            assert!(!text.contains("patch: "), "{text}");
        }
        Ok(())
    }

    #[test]
    fn agent_distinguishes_controls_from_literal_edit_text() -> Result<(), crate::PatchError> {
        for (insert, expected) in [
            ("\n", r"insert `\n`"),
            ("␊", "insert `␊`"),
            (r"\n", r"insert `\\n`"),
            ("\r\t", r"insert `\r\t`"),
        ] {
            let edit = PatchEdit::new("a", 0, 0, "", insert, "")?;
            let report = Report::text("issue", None).fix(Fix::patch(edit)?);
            let agent = render_agent(&report, &Roots::NONE);
            assert!(agent.contains(expected), "{agent:?}");
        }
        Ok(())
    }

    #[test]
    fn empty_insertion_keeps_its_operand() -> Result<(), crate::PatchError> {
        let edit = PatchEdit::new("a", 0, 0, "", "", "noop")?;
        let report = Report::text("issue", None).fix(Fix::patch(edit)?);
        for text in [render(&report, Caps::PLAIN, &Roots::NONE), render_agent(&report, &Roots::NONE)] {
            assert!(text.contains("insert `` (noop)"), "{text:?}");
        }
        Ok(())
    }

    #[test]
    fn wide_patch_character_fits_in_nine_columns() -> Result<(), crate::PatchError> {
        let edit = PatchEdit::new("a", 0, 0, "", "界", "")?;
        let report = Report::text("issue", None).fix(Fix::patch(edit)?);
        let caps = Caps { width: Some(9), ..Caps::PLAIN };
        let mut wrapped = String::new();
        super::fixes(&mut wrapped, &report, caps, &Roots::NONE, 0);
        assert!(wrapped.starts_with("\nfix\n"));
        assert!(wrapped.contains('界'));
        assert!(wrapped.lines().all(|line| visible_width(line) <= 9), "{wrapped:?}");
        Ok(())
    }

    #[test]
    fn patch_starts_on_a_new_row_when_the_prefix_fills_the_width() -> Result<(), crate::PatchError> {
        let edit = PatchEdit::new("a", 0, 0, "", "  eight   spaces  ", "")?;
        let report = Report::text("issue", None).fix(Fix::patch(edit)?);
        let caps = Caps { width: Some(8), ..Caps::PLAIN };
        let mut wrapped = String::new();
        super::fixes(&mut wrapped, &report, caps, &Roots::NONE, 0);
        assert!(wrapped.lines().all(|line| visible_width(line) <= 8));
        assert!(wrapped.starts_with("\nfix\npatch: a\n"));
        let mut full = String::new();
        super::fixes(&mut full, &report, Caps::PLAIN, &Roots::NONE, 0);
        assert_eq!(
            wrapped.lines().skip(2).collect::<String>(),
            full.trim_start_matches("\n  fix   ").trim_end_matches('\n'),
        );
        Ok(())
    }

    #[test]
    fn wrapped_patches_preserve_every_space() -> Result<(), crate::PatchError> {
        for color in [false, true] {
            let caps = Caps { color, width: Some(24), links: false };
            let draw = |count| -> Result<String, crate::PatchError> {
                let edit = PatchEdit::new("a", 0, 0, "", " ".repeat(count), "")?;
                let report = Report::text("issue", None).fix(Fix::patch(edit)?);
                let tty = render(&report, caps, &Roots::NONE);
                assert!(tty.lines().all(|line| visible_width(line) <= 24));
                let plain = |text: &str| crate::frame::text::chunks(text)
                    .filter(|part| !part.starts_with('\x1b'))
                    .collect::<String>();
                let full = render(&report, Caps { width: None, ..caps }, &Roots::NONE);
                assert_eq!(plain(&tty).replace("\n        ", ""), plain(&full));
                Ok(tty)
            };
            assert_ne!(draw(16)?, draw(17)?);
        }
        Ok(())
    }

    #[test]
    fn replacement_backtick_cannot_move_text_into_the_reason() -> Result<(), crate::PatchError> {
        let draw = |insert: &str, reason: &str| -> Result<String, crate::PatchError> {
            let edit = PatchEdit::new("a", 0, 1, "y", insert, reason)?;
            let report = Report::text("issue", None).fix(Fix::patch(edit)?);
            Ok(render_agent(&report, &Roots::NONE))
        };
        let escaped = draw("x` (a", "b")?;
        assert!(escaped.contains(r"with `x\` (a` (b)"));
        assert_ne!(escaped, draw("x", "a` (b")?);
        Ok(())
    }

    #[test]
    fn witnesses_and_edits_survive_each_text_view() -> Result<(), crate::PatchError> {
        let chain = WitnessChain::new()
            .with_summary("failed proof")
            .effect_call("callee adds / {state}", Some("Foo::bar:42"))
            .counterexample("idx=0, len=0", None);
        let edit = PatchEdit::new("src/lib.rs", 7, 10, "old", "new", "rename")?;
        let report = Report::text("bad index", None).witness(chain).fix(Fix::patch(edit)?);
        let plain = render(&report, Caps::PLAIN, &Roots::NONE);
        let agent = render_agent(&report, &Roots::NONE);
        assert!(agent.contains("witness[effect_call]: callee adds"));
        assert!(agent.contains("witness[counterexample]: SMT counterexample"));
        let flat = report.flat();
        for text in [plain.as_str(), agent.as_str(), flat.as_str()] {
            assert!(text.contains("witness: failed proof"));
            assert!(text.contains("callee adds / {state} via Foo::bar:42"));
            assert!(text.contains("SMT counterexample: idx=0, len=0"));
            assert!(text.contains("patch: src/lib.rs [7..10]: replace `old` with `new` (rename)"));
        }
        let caps = Caps { color: true, width: Some(24), links: false };
        let tty = render(&report, caps, &Roots::NONE);
        assert!(tty.contains("\x1b["));
        assert!(tty.contains("Foo::bar:42"));
        assert!(tty.contains("rename"));
        assert!(tty.lines().count() > plain.lines().count());
        assert!(tty.lines().all(|line| visible_width(line) <= 24));
        Ok(())
    }

    #[test]
    fn witness_fields_cannot_inject_lines_or_terminal_commands() {
        let report = Report::text("issue", None)
            .witness_step(WitnessStep::note("detail\nforged", Some("x\x1b[2J\r")));
        assert!(!report.is_text());
        for text in [render(&report, Caps::PLAIN, &Roots::NONE), render_agent(&report, &Roots::NONE), report.flat()] {
            assert_eq!(text.lines().count(), 2);
            assert!(!text.contains('\x1b'));
            assert!(!text.contains('\r'));
        }
    }

    #[test]
    fn escapes_take_no_columns_around_multi_byte_characters() {
        // CSI, ended by its final byte.
        assert_eq!(visible_width("\u{e9}\x1b[1m\u{1f980}\x1b[0m\u{fc}"), 4);
        // OSC ended by BEL, and by ST.
        assert_eq!(visible_width("\x1b]0;t\u{ee}tle\x07\u{e9}"), 1);
        assert_eq!(visible_width("\x1b]8;;file:///\u{e9}\x1b\\\u{1f980}\x1b]8;;\x1b\\"), 2);
        // An OSC with both: the first of them ends it.
        assert_eq!(visible_width("\x1b]8;;\u{e9}\x1b\\\u{fc}\x1b]0;x\x07"), 1);
        assert_eq!(visible_width("\x1b]0;\u{e9}\x07\u{fc}\x1b]8;;\x1b\\"), 1);
        // An escape never ended takes the rest; a lone ESC takes only itself.
        assert_eq!(visible_width("\u{e9}\x1b]8;;\u{1f980}"), 1);
        assert_eq!(visible_width("\u{e9}\x1b[\u{1f980}"), 1);
        assert_eq!(visible_width("\u{e9}\x1b\u{fc}"), 2);
    }
}
