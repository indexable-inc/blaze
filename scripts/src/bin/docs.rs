//! docs: every document under docs/ says what it is, and the current ones are held to the tree.
//! The port of `tools/docs.py`, deleted once both were run on the same tree and agreed byte for
//! byte (docs/v2/plan/design/scripts.md, "Ports and their parity"): the same commands, text
//! printed, exit status and bytes written.
//!
//!     blaze run -q -p scripts --bin docs -- check      fail naming each problem (CI); else print
//!                                                      how many docs hold
//!     blaze run -q -p scripts --bin docs -- write      regenerate docs/README.md, the index, from
//!                                                      the front matter, and take the files that
//!                                                      are gone out of tools/python-allowed.txt
//!     blaze run -q -p scripts --bin docs -- python '{"left": 0}'   at most `left` Python files
//!                                                      remain
//!     blaze run -q -p scripts --bin docs -- selftest
//!
//! Each docs/**/*.md but docs/README.md (generated) and docs/upstream/ (others' text, as fetched)
//! opens with front matter, one `key: value` per line between `---` lines:
//!
//!     status: current | plan | record | superseded
//!     summary: one line, for the index
//!     date: YYYY-MM-DD        a plan's, a record's or a superseded doc's: when it was written
//!     superseded_by: path#anchor, relative to the doc as a link is, for a superseded doc alone
//!     unbuilt: [crates/x, crates/y/src/z.rs]   a plan's alone: the crates/ paths it names that
//!                                              are still to be made
//!
//! `current` says how blaze is now and is kept true: its links and anchors resolve, the repository
//! paths it names in backticks exist, and the BLAZE_* settings it names are in the code. The
//! other way round, a BLAZE_* setting blaze's own code reads (`reads`: a `"BLAZE_X"` literal in a
//! non-test source file under crates/ or harness/) is named by some doc under docs/. A `plan`
//! is a design not (fully) built, dated: its links and anchors resolve, and every `crates/...`
//! path it names in backticks exists or is listed under `unbuilt` (a listed path exempts the
//! paths below it too). A listed path that exists, or that the doc does not name, is refused, so
//! the list says exactly what is still to come; a plan's other paths (tools/, harness/, ...) may
//! name what is still to come. A crate path that is gone is how a doc goes on describing a
//! deleted crate as built and an agent builds a second copy of it (agents/feature-requests.md,
//! 2026-11-27). A `record` was true on its date and is never brought up to date: only the files
//! it links have to exist. A `superseded` doc names what replaced it and is left out of the
//! index. Outside docs/, every doc under docs/ that code or another document names exists.
//!
//! A table of a `current` doc has no two rows with one key (`duplicate_rows`): the key is a row's
//! first two cells in a table of three columns or more, its first cell in a narrower one. Two rows
//! with one key are two answers to one question, and one of them is stale (two rows for the
//! gate's workflow once stood one after the other in docs/harness.md and disagreed).
//!
//! No new Python: tools/python-allowed.txt lists every `.py` file in the tree, a path a line.
//! `check` fails for a `.py` file that is not listed and for a line whose file is gone; `write`
//! takes such lines out and never adds one, so the list only shrinks.
//!
//! Where this differs from the Python, on purpose: a heading's anchor keeps a character when
//! Rust's `char::is_alphanumeric` holds or it is in the combining-mark blocks of `mark`, where
//! Python asked `str.isalnum` and the Unicode category M; no heading of docs/ tells them apart.
//! The words after "the input is not JSON:" are blaze-json's (what, line and column), not
//! Python's; a key given twice is refused, where Python kept the last.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

use blaze_script::{
    Value, fail,
    pyjson::dumps,
    pystr::is_word,
    read_text,
    regex::{Captures, Regex},
    run,
};

/// What the Python called itself in every line it printed; kept so the output stayed the same
/// bytes through the switch.
const SAYS: &str = "tools/docs.py";
const STATUSES: [&str; 4] = ["current", "plan", "record", "superseded"];
const FRONT_FIELDS: [&str; 5] = ["status", "summary", "date", "superseded_by", "unbuilt"];
/// Top-level directories whose paths a doc names in backticks; anything else in backticks is a
/// command, a type or a relative path, not checked.
const TREE: [&str; 11] =
    ["crates", "harness", "tools", "docs", "site", "library", "vendor", ".github", "demo", "licenses", "scripts"];
/// Not checked for the docs they name: docs/ itself (its links are), the history, others' code,
/// the harness's vendored crates (as vendor/) and the flecs skills, about other projects.
const NOT_OURS: [&str; 6] =
    ["docs/", "library/", "vendor/", "crates/harness/vendor/", ".agents/skills/flecs/", ".agents/skills/flecs-ui/"];
const ALLOWED_HEAD: &str = "# The Python files left (docs/v2/plan/design/scripts.md). `blaze run -q -p scripts --bin docs --
# check` fails for a .py file that is not here; `... --bin docs -- write` takes out the lines whose
# file is gone and never adds one. A new script is written in Rust.
";

/// The patterns of tools/docs.py, compiled once. The ones Python wrote with a lookaround or a
/// backreference (`SETTING`, `DOC_NAMED`, `SPAN`) are code here (`settings`, `spans`) or a
/// pattern plus a check in code (`docs_named`).
struct Patterns {
    path: Regex,
    doc_named: Regex,
    link: Regex,
    ref_link: Regex,
    html_id: Regex,
    fence: Regex,
    heading: Regex,
    scheme: Regex,
    date: Regex,
    line_suffix: Regex,
    inline_link: Regex,
}

impl Patterns {
    fn new() -> Patterns {
        let re = |pattern: &str| match Regex::new(pattern) {
            Ok(it) => it,
            Err(e) => fail(SAYS, &format!("a pattern of its own does not compile: {e}")),
        };
        let tree: Vec<String> = TREE.iter().map(|it| blaze_script::regex::escape(it)).collect();
        Patterns {
            path: re(&format!(r"^(?:{})/[\w./@+-]*$", tree.join("|"))),
            doc_named: re(r"docs/[\w./-]+\.md\b"),
            link: re(r#"!?\[(?:[^\[\]]|\[[^\]]*\])*\]\(\s*<?([^)\s>]+)>?(?:\s+"[^"]*")?\s*\)"#),
            ref_link: re(r"(?m)^\s{0,3}\[[^\]]+\]:\s*<?(\S+?)>?(?:\s|$)"),
            html_id: re(r#"<a\s+(?:name|id)="([^"]+)""#),
            fence: re(r"^\s{0,3}(`{3,}|~{3,})"),
            heading: re(r"(?m)^\s{0,3}#{1,6}\s+(.+?)\s*#*\s*$"),
            scheme: re(r"^[a-z][a-z0-9+.-]*:"),
            date: re(r"^\d{4}-\d{2}-\d{2}$"),
            line_suffix: re(r":\d+(-\d+)?$"),
            inline_link: re(r"\[[^\]]*\]\([^)]*\)"),
        }
    }

    /// Python's `SETTING.findall`: `\bBLAZE_[A-Z0-9_]*[A-Z0-9](?![\w*])`. Every character of a
    /// run of `[A-Z0-9_]` is a word character, so only the whole run can be followed by something
    /// that is not: the match is the whole run, when it ends in a letter or a digit and what
    /// follows is neither a word character nor `*`.
    ///
    /// Hand-written, not a regex: it runs over every tracked file, and a substring search for
    /// `BLAZE_` is what makes `check` fast (a Unicode `\b` keeps the regex crate off its DFA).
    fn settings<'t>(&self, text: &'t str) -> Vec<&'t str> {
        let mut out = Vec::new();
        let mut from = 0;
        while let Some(at) = text[from..].find("BLAZE_").map(|at| from + at) {
            // `\b` before `B`: what comes before is no word character.
            let starts = !text[..at].chars().next_back().is_some_and(is_word);
            let name = |b: &u8| b.is_ascii_uppercase() || b.is_ascii_digit() || *b == b'_';
            let end = at + text[at..].bytes().take_while(name).count();
            from = if starts { end } else { at + 1 };
            if !starts {
                continue;
            }
            let ends = text[..end].chars().next_back().is_some_and(|c| c != '_');
            let next = text[end..].chars().next();
            if ends && !next.is_some_and(|c| is_word(c) || c == '*') {
                out.push(&text[at..end]);
            }
        }
        out
    }

    /// Python's `DOC_NAMED.findall`: `(?<![\w./:-])docs/[\w./-]+\.md\b`.
    fn docs_named<'t>(&self, line: &'t str) -> Vec<&'t str> {
        self.doc_named
            .find_iter(line)
            .filter(|m| {
                let before = line[..m.start()].chars().next_back();
                !before.is_some_and(|c| is_word(c) || matches!(c, '.' | '/' | ':' | '-'))
            })
            .map(|m| m.as_str())
            .collect()
    }
}

/// Python's `SPAN.finditer`, ``(`+)(.+?)\1``: what stands between a run of backticks and the
/// next run of as many, on one line. As the backtracking does: at a backtick, the longest run
/// first, then shorter ones; the first closing run wins; a match is passed over whole.
fn spans(body: &str) -> Vec<&str> {
    let bytes = body.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    'starts: while i < bytes.len() {
        if bytes[i] != b'`' {
            i += 1;
            continue;
        }
        let run = bytes[i..].iter().take_while(|&&b| b == b'`').count();
        let line_end = bytes[i..].iter().position(|&b| b == b'\n').map_or(bytes.len(), |n| i + n);
        for ticks in (1..=run).rev() {
            // `.+?` is one character or more, none a newline; `\1` is `ticks` backticks.
            let mut j = i + ticks;
            while j < line_end {
                // One character of `.+?`, whole: a backtick is one byte, so a slice is never cut.
                j += body[j..].chars().next().map_or(1, char::len_utf8);
                if j + ticks <= line_end && bytes[j..j + ticks].iter().all(|&b| b == b'`') {
                    out.push(&body[i + ticks..j]);
                    i = j + ticks;
                    continue 'starts;
                }
            }
        }
        i += 1;
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Front {
    status: String,
    summary: String,
    date: Option<String>,
    superseded_by: Option<String>,
    /// A plan's `crates/...` paths still to be made, as written in `unbuilt: [..]`.
    unbuilt: Vec<String>,
}

struct Doc {
    /// Relative to the root.
    path: String,
    front: Option<Front>,
    /// Without front matter or fenced code.
    body: String,
    /// The line of the file, from 1, that `body`'s first line is.
    first_line: usize,
}

fn strip_fences(p: &Patterns, text: &str) -> String {
    let mut out: Vec<&str> = Vec::new();
    let mut fence: Option<String> = None;
    for line in text.split('\n') {
        let opens = p.fence.captures(line).and_then(|c| c.get(1)).map(|m| m.as_str().to_owned());
        match (fence.clone(), opens) {
            (None, Some(opened)) => {
                fence = Some(opened);
                out.push("");
            }
            (Some(open), _) => {
                let mark = open.chars().next().unwrap_or('`');
                let closes = line.trim().starts_with(open.as_str()) && line.trim().trim_matches(mark).is_empty();
                if closes {
                    fence = None;
                }
                out.push("");
            }
            (None, None) => out.push(line),
        }
    }
    out.join("\n")
}

/// The combining marks a heading may hold (Unicode category M), by block: what Python asked
/// `unicodedata.category(c).startswith("M")` for.
fn mark(c: char) -> bool {
    matches!(
        c as u32,
        0x0300..=0x036F | 0x1AB0..=0x1AFF | 0x1DC0..=0x1DFF | 0x20D0..=0x20FF | 0xFE00..=0xFE0F | 0xFE20..=0xFE2F
            | 0xE0100..=0xE01EF
    )
}

fn slug(p: &Patterns, heading: &str, seen: &mut BTreeMap<String, usize>) -> String {
    // A link in a heading counts as its text: `m.group(0)[1:m.group(0).index("](")]`.
    let text = p.link.replace_all(heading, |m: &Captures<'_>| {
        let all = &m[0];
        let end = all.find("](").unwrap_or(all.len());
        all.get(1..end).unwrap_or("").to_owned()
    });
    let text: String = text
        .trim()
        .to_lowercase()
        .chars()
        .filter(|&c| c.is_alphanumeric() || matches!(c, '-' | '_' | ' ') || mark(c))
        .collect();
    let text = text.replace(' ', "-");
    let n = seen.get(&text).copied().unwrap_or(0);
    seen.insert(text.clone(), n + 1);
    if n == 0 { text } else { format!("{text}-{n}") }
}

fn anchors(p: &Patterns, body: &str) -> BTreeSet<String> {
    let mut seen = BTreeMap::new();
    let mut out: BTreeSet<String> = p.heading.captures_iter(body).map(|m| slug(p, &m[1], &mut seen)).collect();
    out.extend(p.html_id.captures_iter(body).map(|m| m[1].to_owned()));
    out
}

/// Python's `repr` of a str, for the one message that quotes a line.
fn py_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    let mut out = String::from(quote);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// The front matter of the doc at `path`, its body after the front matter, and the line of the
/// file (from 1) the body starts on.
fn parse_front(p: &Patterns, path: &str, text: &str, errors: &mut Vec<String>) -> (Option<Front>, String, usize) {
    if !text.starts_with("---\n") {
        errors.push(format!(
            "{path}: no front matter (`---`, then status, summary and the rest; scripts/src/bin/docs.rs)"
        ));
        return (None, text.to_owned(), 1);
    }
    let Some(end) = text[4..].find("\n---\n").map(|at| at + 4) else {
        errors.push(format!("{path}: front matter has no closing `---`"));
        return (None, text.to_owned(), 1);
    };
    let first_line = text[..end + 5].matches('\n').count() + 1;
    // In the order written, a later value of a key replacing the earlier, as a dict's.
    let mut fields: Vec<(String, String)> = Vec::new();
    for (n, line) in text[4..end].split('\n').enumerate() {
        let n = n + 2;
        let (key, value) = match line.split_once(": ") {
            Some((key, value)) if !value.trim().is_empty() => (key, value.trim()),
            _ => {
                errors.push(format!("{path}:{n}: front matter line is not `key: value`: {}", py_repr(line)));
                continue;
            }
        };
        match fields.iter_mut().find(|(k, _)| k == key) {
            Some(field) => {
                errors.push(format!("{path}:{n}: `{key}` given twice"));
                field.1 = value.to_owned();
            }
            None => fields.push((key.to_owned(), value.to_owned())),
        }
    }
    let body = text[end + 5..].to_owned();
    let unknown: BTreeSet<&str> =
        fields.iter().map(|(k, _)| k.as_str()).filter(|k| !FRONT_FIELDS.contains(k)).collect();
    if !unknown.is_empty() {
        let unknown: Vec<&str> = unknown.into_iter().collect();
        errors.push(format!(
            "{path}: unknown front matter {} (status, summary, date, superseded_by, unbuilt)",
            unknown.join(", ")
        ));
        return (None, body, first_line);
    }
    let field = |name: &str| fields.iter().find(|(k, _)| k == name).map(|(_, v)| v.clone());
    let (Some(status), Some(summary)) = (field("status"), field("summary")) else {
        errors.push(format!("{path}: front matter needs `status` and `summary`"));
        return (None, body, first_line);
    };
    let unbuilt = match field("unbuilt") {
        None => Vec::new(),
        Some(list) => unbuilt_list(p, path, &list, errors),
    };
    let front = Front { status, summary, date: field("date"), superseded_by: field("superseded_by"), unbuilt };
    if !STATUSES.contains(&front.status.as_str()) {
        errors.push(format!("{path}: status `{}` is not one of {}", front.status, STATUSES.join(", ")));
    }
    if front.status != "current" && front.date.is_none() {
        errors.push(format!("{path}: a {} doc needs `date: YYYY-MM-DD`", front.status));
    }
    if let Some(date) = &front.date
        && !p.date.is_match(date)
    {
        errors.push(format!("{path}: date `{date}` is not YYYY-MM-DD"));
    }
    if (front.status == "superseded") != front.superseded_by.is_some() {
        errors.push(format!("{path}: `superseded_by` goes with status superseded, and only with it"));
    }
    if front.status != "plan" && !front.unbuilt.is_empty() {
        errors.push(format!(
            "{path}: `unbuilt` goes with status plan, and only with it: a {} doc names no crate still to come",
            front.status
        ));
    }
    (Some(front), body, first_line)
}

/// `unbuilt`'s value, `[crates/x, crates/y/src/z.rs]`: each entry a `crates/...` path, none
/// twice. What is not is refused, naming the doc and the entry.
fn unbuilt_list(p: &Patterns, path: &str, list: &str, errors: &mut Vec<String>) -> Vec<String> {
    let Some(inner) = list.strip_prefix('[').and_then(|it| it.strip_suffix(']')) else {
        errors.push(format!("{path}: `unbuilt` is a list, `[crates/x, crates/y]`, not {}", py_repr(list)));
        return Vec::new();
    };
    let mut out: Vec<String> = Vec::new();
    for entry in inner.split(',').map(str::trim) {
        let entry = entry.trim_end_matches('/');
        if !(entry.starts_with("crates/") && p.path.is_match(entry)) {
            errors.push(format!("{path}: `unbuilt` lists {}, which is not a `crates/...` path", py_repr(entry)));
        } else if out.iter().any(|it| it == entry) {
            errors.push(format!("{path}: `unbuilt` lists `{entry}` twice"));
        } else {
            out.push(entry.to_owned());
        }
    }
    out
}

/// What a doc's backticked repository paths get wrong, each named by doc, line and path: in a
/// `current` doc every path under the tree's directories (`TREE`) exists; in a `plan` doc every
/// `crates/...` path exists or is at or below an `unbuilt` entry, and each `unbuilt` entry is
/// named by the doc and does not exist. `exists` answers for a path relative to the root.
fn missing_paths(p: &Patterns, doc: &Doc, front: &Front, exists: &dyn Fn(&str) -> bool) -> Vec<String> {
    let plan = front.status == "plan";
    if !plan && front.status != "current" {
        return Vec::new();
    }
    let mut errors = Vec::new();
    let mut used: BTreeSet<&str> = BTreeSet::new();
    for (n, line) in doc.body.split('\n').enumerate() {
        for span in spans(line) {
            let token = p.line_suffix.replace(span.trim(), "");
            let named = token.trim_end_matches('/');
            if !p.path.is_match(&token) || token.contains("...") || (plan && !named.starts_with("crates/")) {
                continue;
            }
            if plan && let Some(entry) = front.unbuilt.iter().find(|entry| listed_by(entry, named)) {
                used.insert(entry.as_str());
                continue;
            }
            if !exists(named) {
                let fix = if plan {
                    "; fix the path, say what exists, or list it under `unbuilt` in the front matter"
                } else {
                    ""
                };
                errors.push(format!("{}:{}: names `{token}`, which does not exist{fix}", doc.path, doc.first_line + n));
            }
        }
    }
    for entry in &front.unbuilt {
        if exists(entry) {
            errors.push(format!("{}: `unbuilt` lists `{entry}`, which exists: take it out of the list", doc.path));
        } else if !used.contains(entry.as_str()) {
            errors.push(format!("{}: `unbuilt` lists `{entry}`, which the doc does not name: take it out of the list", doc.path));
        }
    }
    errors
}

/// Whether the `unbuilt` entry `entry` covers the path `named`: it is the entry or below it.
fn listed_by(entry: &str, named: &str) -> bool {
    named == entry || named.strip_prefix(entry).is_some_and(|rest| rest.starts_with('/'))
}

/// A path relative to the root, with `/` between its parts.
/// The cells of one row of a table, trimmed: split at each `|` that is not escaped (`\|`) and
/// not inside a code span, without the empty cell before a leading `|` or after a trailing one.
fn cells(line: &str) -> Vec<String> {
    let line = line.trim();
    let chars: Vec<char> = line.chars().collect();
    let mut out = Vec::new();
    let mut cell = String::new();
    // The length of the run of backticks that opened the code span the scan is inside; 0 outside.
    let mut open = 0;
    let mut at = 0;
    while at < chars.len() {
        let c = chars[at];
        if c == '\\' && chars.get(at + 1) == Some(&'|') {
            cell.push('|');
            at += 2;
        } else if c == '`' {
            let run = chars[at..].iter().take_while(|it| **it == '`').count();
            if open == 0 {
                open = run;
            } else if open == run {
                open = 0;
            }
            cell.extend(&chars[at..at + run]);
            at += run;
        } else if c == '|' && open == 0 {
            out.push(cell.trim().to_owned());
            cell.clear();
            at += 1;
        } else {
            cell.push(c);
            at += 1;
        }
    }
    out.push(cell.trim().to_owned());
    if line.starts_with('|') {
        out.remove(0);
    }
    if line.ends_with('|') && !line.ends_with("\\|") {
        out.pop();
    }
    out
}

/// Whether `line` is a table's delimiter row: cells of dashes, each with or without a colon at
/// either end (`|---|:--:|`).
fn delimits(line: &str) -> bool {
    let cells = cells(line);
    line.contains('|')
        && !cells.is_empty()
        && cells.iter().all(|cell| {
            let dashes = cell.trim_start_matches(':').trim_end_matches(':');
            !dashes.is_empty() && dashes.chars().all(|c| c == '-')
        })
}

/// How many of a row's first cells are its key: two in a table of three columns or more (the
/// thing and its case, as `workflow | event | what runs`), one in a narrower table.
const fn key_cells(columns: usize) -> usize {
    if columns >= 3 { 2 } else { 1 }
}

/// Each table of `body` (a doc's text without fenced code) with two rows whose key cells are
/// equal, named by the table's header and the key. A row whose key cells are all empty goes on
/// from the row above it and is no key.
fn duplicate_rows(path: &str, body: &str) -> Vec<String> {
    let lines: Vec<&str> = body.split('\n').collect();
    let mut errors = Vec::new();
    let mut at = 0;
    while at + 1 < lines.len() {
        if !(lines[at].contains('|') && delimits(lines[at + 1])) {
            at += 1;
            continue;
        }
        let head = cells(lines[at]);
        let key = key_cells(head.len());
        let mut seen: BTreeSet<Vec<String>> = BTreeSet::new();
        let mut row = at + 2;
        while row < lines.len() && lines[row].contains('|') && !lines[row].trim().is_empty() {
            let mut first = cells(lines[row]);
            first.truncate(key);
            if first.iter().any(|it| !it.is_empty()) && !seen.insert(first.clone()) {
                errors.push(format!(
                    "{path}: the table headed `{}` has two rows whose first {} `{}`: one key, two rows, and a \
                     reader cannot tell which is true; merge them, or tell them apart in those cells",
                    head.join(" | "),
                    if key == 1 { "cell is" } else { "cells are" },
                    first.join("` | `"),
                ));
            }
            row += 1;
        }
        at = row;
    }
    errors
}

fn rel(root: &Path, full: &Path) -> String {
    let parts: Vec<String> = full
        .strip_prefix(root)
        .unwrap_or(full)
        .components()
        .map(|it| it.as_os_str().to_string_lossy().into_owned())
        .collect();
    parts.join("/")
}

/// Python's `os.walk(docs)` with both lists sorted and docs/upstream left out: a directory's
/// files, then each of its directories in turn.
fn walk(root: &Path, dir: &Path, p: &Patterns, docs: &mut Vec<Doc>, errors: &mut Vec<String>) {
    let entries = match std::fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(e) => fail(SAYS, &format!("{} is not read: {e}", dir.display())),
    };
    let (mut dirs, mut files) = (Vec::new(), Vec::new());
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        // A link to a directory is not walked into, as os.walk does not follow one.
        match entry.file_type().is_ok_and(|kind| kind.is_dir()) {
            true => dirs.push(name),
            false => files.push(name),
        }
    }
    dirs.sort();
    files.sort();
    let index = root.join("docs").join("README.md");
    for name in files {
        let full = dir.join(&name);
        if !name.ends_with(".md") || full == index {
            continue;
        }
        let path = rel(root, &full);
        let Some(text) = read_text(&full) else { fail(SAYS, &format!("{path} is not UTF-8 text")) };
        let (front, body, first_line) = parse_front(p, &path, &text, errors);
        docs.push(Doc { path, front, body: strip_fences(p, &body), first_line });
    }
    for name in dirs {
        let full = dir.join(&name);
        if full != root.join("docs").join("upstream") {
            walk(root, &full, p, docs, errors);
        }
    }
}

fn load(root: &Path, p: &Patterns) -> (Vec<Doc>, Vec<String>) {
    let (mut docs, mut errors) = (Vec::new(), Vec::new());
    walk(root, &root.join("docs"), p, &mut docs, &mut errors);
    (docs, errors)
}

fn links(p: &Patterns, body: &str) -> Vec<String> {
    let mut out: Vec<String> = p.link.captures_iter(body).map(|m| m[1].to_owned()).collect();
    out.extend(p.ref_link.captures_iter(body).map(|m| m[1].to_owned()));
    out
}

/// Python's `urllib.parse.unquote`: `%XX` as bytes, read as UTF-8 with what is not replaced.
fn unquote(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let hex = |b: u8| (b as char).to_digit(16);
        match (bytes[i], bytes.get(i + 1).copied().and_then(hex), bytes.get(i + 2).copied().and_then(hex)) {
            (b'%', Some(high), Some(low)) => {
                out.push((high * 16 + low) as u8);
                i += 3;
            }
            (b, _, _) => {
                out.push(b);
                i += 1;
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Python's `os.path.normpath(os.path.join(base, path))`, on `/` paths: `path` absolute replaces
/// `base`; `.` and empty parts go; `..` takes the part before it.
fn join_normal(base: &Path, path: &str) -> PathBuf {
    let joined = if path.starts_with('/') { PathBuf::from(path) } else { base.join(path) };
    let mut out = PathBuf::new();
    for part in joined.components() {
        match part {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                // `/..` is `/`; a relative path that runs out keeps its `..`.
                if !out.pop() && !out.has_root() {
                    out.push("..");
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn check_link(
    root: &Path,
    p: &Patterns,
    doc: &Doc,
    target: &str,
    anchored: bool,
    cache: &mut BTreeMap<PathBuf, BTreeSet<String>>,
    errors: &mut Vec<String>,
) {
    if p.scheme.is_match(target) || target.starts_with("//") {
        return;
    }
    let (path, anchor) = target.split_once('#').unwrap_or((target, ""));
    let path = unquote(path.split('?').next().unwrap_or(""));
    let doc_dir = Path::new(&doc.path).parent().unwrap_or(Path::new(""));
    let full = if path.is_empty() { root.join(&doc.path) } else { join_normal(&root.join(doc_dir), &path) };
    if !full.exists() {
        errors.push(format!("{}: links to {target}, which does not exist", doc.path));
        return;
    }
    if anchored && !anchor.is_empty() && full.to_string_lossy().ends_with(".md") {
        if !cache.contains_key(&full) {
            let Some(text) = read_text(&full) else { fail(SAYS, &format!("{} is not UTF-8 text", full.display())) };
            cache.insert(full.clone(), anchors(p, &strip_fences(p, &text)));
        }
        if !cache.get(&full).is_some_and(|found| found.contains(&unquote(anchor).to_lowercase())) {
            errors.push(format!(
                "{}: links to {target}, and {} has no heading #{anchor}",
                doc.path,
                rel(root, &full)
            ));
        }
    }
}

/// `git <args>` in the root, its output split at NULs; the script ends when git fails, as
/// `subprocess.run(check=True)` raised.
fn git_z(root: &Path, args: &[&str]) -> Vec<String> {
    let mut argv = vec!["git"];
    argv.extend_from_slice(args);
    match run(&argv, root) {
        Ok(ran) if ran.status == 0 => {
            ran.out().split('\0').filter(|it| !it.is_empty()).map(str::to_owned).collect()
        }
        Ok(ran) => fail(SAYS, &format!("git {} exited {}: {}", args.join(" "), ran.status, ran.err().trim())),
        Err(e) => fail(SAYS, &e),
    }
}

fn tracked(root: &Path) -> Vec<String> {
    git_z(root, &["ls-files", "-z"])
}

/// Every .py file in the tree that git does not ignore, tracked or not.
fn python_files(root: &Path) -> Vec<String> {
    let found = git_z(root, &["ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.py"]);
    let found: BTreeSet<String> = found.into_iter().filter(|it| root.join(it).exists()).collect();
    found.into_iter().collect()
}

fn allowed(text: &str) -> Vec<String> {
    text.split('\n')
        .filter(|line| !line.trim().is_empty() && !line.starts_with('#'))
        .map(|line| line.trim().to_owned())
        .collect()
}

/// What is wrong between the .py `files` of the tree and the paths `listed` as allowed.
fn python_problems(files: &[String], listed: &[String]) -> Vec<String> {
    let mut errors: Vec<String> = files
        .iter()
        .filter(|path| !listed.contains(path))
        .map(|path| {
            format!(
                "{path}: a new Python file: write it as a Rust script (docs/v2/plan/design/scripts.md); \
                 tools/python-allowed.txt only shrinks"
            )
        })
        .collect();
    errors.extend(listed.iter().filter(|path| !files.contains(path)).map(|path| {
        format!("tools/python-allowed.txt: {path} is gone: run `blaze run -q -p scripts --bin docs -- write` and commit it")
    }));
    let sorted: Vec<&String> = listed.iter().collect::<BTreeSet<_>>().into_iter().collect();
    if errors.is_empty() && listed.iter().collect::<Vec<_>>() != sorted {
        errors.push(
            "tools/python-allowed.txt: not sorted, or a path twice: run `blaze run -q -p scripts --bin docs -- write`".to_owned(),
        );
    }
    errors
}

/// The list `write` leaves: what was listed and is still there. Never a path that was not listed.
fn allowed_after(files: &[String], listed: &[String]) -> String {
    let kept: BTreeSet<&String> = listed.iter().filter(|path| files.contains(path)).collect();
    let mut out = ALLOWED_HEAD.to_owned();
    for path in kept {
        out.push_str(path);
        out.push('\n');
    }
    out
}

/// `python`'s input, `{"left": N}`: a field it does not have is refused.
// when bstd::data is released: derive by reflection.
fn left(text: &str) -> i64 {
    let value: Value = match blaze_script::json::parse(text) {
        Ok(value) => value,
        Err(e) => fail(SAYS, &format!("the input is not JSON: {e}")),
    };
    let Value::Map(fields) = &value else {
        fail(SAYS, &format!("the input is a JSON object, not {}", dumps(&value)))
    };
    let unknown: BTreeSet<&str> = fields.iter().map(|(key, _)| key).filter(|key| *key != "left").collect();
    if !unknown.is_empty() {
        let unknown: Vec<&str> = unknown.into_iter().collect();
        fail(SAYS, &format!("no field {} (the fields are left)", unknown.join(", ")));
    }
    match fields.get("left") {
        None => fail(SAYS, "field left is required"),
        Some(Value::Int(n)) if n.as_i64().is_some() => n.as_i64().unwrap_or(0),
        Some(other) => fail(SAYS, &format!("left is a int, not {}", dumps(other))),
    }
}

fn allowed_now(root: &Path) -> Vec<String> {
    allowed(&read_text(&root.join("tools").join("python-allowed.txt")).unwrap_or_default())
}

/// Whether `path` is a source file of blaze itself whose settings a person sets: under crates/
/// or harness/, and not a test, a bench, an example, a build script or a frontend case (a
/// program blaze builds, whose variables are its own). demo/ is left out for the same reason.
fn own_source(path: &str) -> bool {
    const OUT: [&str; 4] = ["/tests/", "/benches/", "/examples/", "/cases/"];
    path.ends_with(".rs")
        && (path.starts_with("crates/") || path.starts_with("harness/"))
        && !OUT.iter().any(|it| path.contains(it))
        && !path.ends_with("_tests.rs")
        && !path.ends_with("/tests.rs")
        && !path.ends_with("/build.rs")
}

/// The BLAZE_* settings a source file reads: each name that is a whole string literal
/// (`"BLAZE_X"`, what `std::env::var`, `option_env!` or a settings const is given), before the
/// file's first `#[cfg(test)]` line, where its test module starts. A name inside a longer
/// string is a message about a setting, not a read of one.
fn reads<'t>(p: &Patterns, text: &'t str) -> Vec<&'t str> {
    let code = match text.find("\n#[cfg(test)]") {
        Some(at) => &text[..at],
        None => text,
    };
    p.settings(code)
        .into_iter()
        .filter(|name| {
            let at = name.as_ptr() as usize - code.as_ptr() as usize;
            code[..at].ends_with('"') && code[at + name.len()..].starts_with('"')
        })
        .collect()
}

/// Each setting read in code (with the first file that reads it) that no doc names.
fn undocumented(read: &BTreeMap<String, String>, documented: &BTreeSet<&str>) -> Vec<String> {
    read.iter()
        .filter(|(name, _)| !documented.contains(name.as_str()))
        .map(|(name, path)| format!("{path}: reads {name}, which no doc under docs/ names"))
        .collect()
}

fn check(root: &Path, p: &Patterns) -> Vec<String> {
    let (docs, mut errors) = load(root, p);
    // A check of no doc holds nothing (vacuous success, agents/kb/facts.jsonl vac-2): the wrong
    // root, or a tree without docs/, is a failure and never an empty list of problems.
    if docs.is_empty() {
        errors.push(format!("{}: no doc was found under docs/: nothing was checked", root.display()));
    }
    errors.extend(python_problems(&python_files(root), &allowed_now(root)));
    let mut settings: BTreeSet<String> = BTreeSet::new();
    let mut read: BTreeMap<String, String> = BTreeMap::new();
    for path in tracked(root) {
        if NOT_OURS.iter().any(|ours| path.starts_with(ours)) {
            continue;
        }
        let Some(text) = read_text(&root.join(&path)) else { continue };
        let markdown = path.ends_with(".md");
        if !markdown && text.contains("BLAZE_") {
            settings.extend(p.settings(&text).into_iter().map(str::to_owned));
            if own_source(&path) {
                for name in reads(p, &text) {
                    read.entry(name.to_owned()).or_insert_with(|| path.clone());
                }
            }
        }
        // Most files name no doc: the substring search skips them, and every line but the
        // few that hold `docs/`, before any regex runs.
        if !text.contains("docs/") {
            continue;
        }
        let text = if markdown { strip_fences(p, &text) } else { text };
        for (n, line) in text.split('\n').enumerate() {
            if !line.contains("docs/") {
                continue;
            }
            for named in p.docs_named(line) {
                if !root.join(named).exists() {
                    errors.push(format!("{path}:{}: names {named}, which does not exist", n + 1));
                }
            }
        }
    }
    // Any doc, of any status, documents a setting, fenced examples too (`body` has its fences
    // blanked, so each doc is read whole): a plan names the ones it adds.
    let whole: Vec<String> = docs.iter().filter_map(|doc| read_text(&root.join(&doc.path))).collect();
    let documented: BTreeSet<&str> = whole.iter().flat_map(|text| p.settings(text)).collect();
    errors.extend(undocumented(&read, &documented));
    let mut cache = BTreeMap::new();
    for doc in &docs {
        let Some(front) = &doc.front else { continue };
        let status = front.status.as_str();
        if let Some(by) = &front.superseded_by {
            check_link(root, p, doc, by, true, &mut cache, &mut errors);
        }
        for target in links(p, &doc.body) {
            check_link(root, p, doc, &target, matches!(status, "current" | "plan"), &mut cache, &mut errors);
        }
        errors.extend(missing_paths(p, doc, front, &|named: &str| root.join(named).exists()));
        if status != "current" {
            continue;
        }
        errors.extend(duplicate_rows(&doc.path, &doc.body));
        let prose = p.inline_link.replace_all(&doc.body, "");
        let named: BTreeSet<&str> = p.settings(&prose).into_iter().collect();
        for name in named {
            if !settings.contains(name) {
                errors.push(format!("{}: names {name}, which no code reads", doc.path));
            }
        }
    }
    if errors.is_empty() && read_text(&root.join("docs").join("README.md")).as_deref() != Some(index(&docs).as_str())
    {
        errors.push("docs/README.md is stale: run `blaze run -q -p scripts --bin docs -- write` and commit it".to_owned());
    }
    errors
}

fn index(docs: &[Doc]) -> String {
    fn line(doc: &Doc, front: &Front) -> String {
        let when = match (front.status.as_str(), &front.date) {
            ("current", _) | (_, None) => String::new(),
            (_, Some(date)) => format!(" ({date})"),
        };
        let path = doc.path.strip_prefix("docs/").unwrap_or(&doc.path);
        format!("- [{path}]({path}){when}: {}", front.summary)
    }
    fn group(docs: &[Doc], status: &str, title: &str, intro: &str) -> Vec<String> {
        let mut chosen: Vec<(&Doc, &Front)> = docs
            .iter()
            .filter_map(|doc| doc.front.as_ref().filter(|front| front.status == status).map(|front| (doc, front)))
            .collect();
        if status != "current" {
            // Newest first, and among one date the later path first.
            chosen.sort_by(|a, b| (&b.1.date, &b.0.path).cmp(&(&a.1.date, &a.0.path)));
        }
        let mut out = vec![format!("## {title}"), String::new(), intro.to_owned(), String::new()];
        out.extend(chosen.into_iter().map(|(doc, front)| line(doc, front)));
        out.push(String::new());
        out
    }
    let mut out: Vec<String> = [
        "<!-- Generated by `blaze run -q -p scripts --bin docs -- write` from each doc's front matter; edit those, not this. -->",
        "# Documents",
        "",
        "Each document under docs/ says in its front matter what it is (scripts/src/bin/docs.rs). Superseded ones",
        "are left out here; each names what replaced it. docs/upstream/ holds others' text, as fetched.",
        "",
    ]
    .iter()
    .map(|it| (*it).to_owned())
    .collect();
    out.extend(group(
        docs,
        "current",
        "Current",
        "How blaze is now. Kept true: CI checks their links, paths and settings against the tree.",
    ));
    out.extend(group(docs, "plan", "Plans", "Designs not (fully) built, newest first."));
    out.extend(group(
        docs,
        "record",
        "Records",
        "Research, reports and measurements, true on their date and not brought up to date. Newest first.",
    ));
    format!("{}\n", out.join("\n").trim_end_matches('\n'))
}

fn write_file(path: &Path, text: &str) {
    if let Err(e) = std::fs::write(path, text) {
        fail(SAYS, &format!("{} is not written: {e}", path.display()));
    }
}

fn selftest(p: &Patterns) {
    let expect = |holds: bool, what: &str| blaze_script::expect(SAYS, holds, what);
    let paths = |names: &[&str]| -> Vec<String> { names.iter().map(|it| (*it).to_owned()).collect() };
    // tools/docs.py's selftest, case for case.
    expect(
        python_problems(&paths(&["a.py", "b/c.py"]), &paths(&["a.py", "b/c.py"])).is_empty(),
        "a tree that is its list holds",
    );
    let added = python_problems(&paths(&["a.py", "new.py"]), &paths(&["a.py"]));
    expect(
        added.len() == 1 && added[0].starts_with("new.py: a new Python file"),
        "a file that is not listed is refused, by name",
    );
    let gone = python_problems(&paths(&["a.py"]), &paths(&["a.py", "gone.py"]));
    expect(
        gone.len() == 1 && gone[0].contains("gone.py is gone"),
        "a line whose file is gone is refused, by name",
    );
    expect(
        !python_problems(&paths(&["a.py", "b.py"]), &paths(&["b.py", "a.py"])).is_empty(),
        "an unsorted list is refused",
    );
    expect(
        allowed(&allowed_after(&paths(&["a.py", "new.py"]), &paths(&["a.py", "gone.py"]))) == paths(&["a.py"]),
        "write drops what is gone and adds nothing",
    );
    expect(
        allowed(&format!("{ALLOWED_HEAD}\n a.py \n# b.py\n")) == paths(&["a.py"]),
        "comments and blank lines are not paths",
    );
    expect(python_problems(&[], &[]).is_empty(), "no Python and an empty list hold");
    // The patterns Python wrote with a lookaround or a backreference, one case each way.
    expect(
        p.settings("BLAZE_HOME, BLAZE_X_ (BLAZE_A_B) BLAZE_*, BLAZE_FOO* xBLAZE_NO BLAZE_lower")
            == ["BLAZE_HOME", "BLAZE_A_B"],
        "a setting is a whole BLAZE_ name, not a prefix of one or a glob",
    );
    // Both directions of a setting: one read in code is named by a doc (a doc's setting that no
    // code reads is refused in `check`, over the tree).
    let source = "let a = var(\"BLAZE_READ\");\nlet m = \"set BLAZE_MESSAGE to 1\";\nx(\"BLAZE_TWO\")\n#[cfg(test)]\nmod tests { var(\"BLAZE_TEST_ONLY\") }\n";
    expect(
        reads(p, source) == ["BLAZE_READ", "BLAZE_TWO"],
        "a read is a whole string literal before the test module, not a name in a message",
    );
    let read: BTreeMap<String, String> = [("BLAZE_READ", "crates/a/src/lib.rs"), ("BLAZE_TWO", "crates/a/src/lib.rs")]
        .iter()
        .map(|(name, path)| ((*name).to_owned(), (*path).to_owned()))
        .collect();
    expect(
        undocumented(&read, &["BLAZE_READ", "BLAZE_TWO"].into_iter().collect()).is_empty(),
        "settings that a doc names hold",
    );
    expect(
        undocumented(&read, &["BLAZE_READ"].into_iter().collect())
            == ["crates/a/src/lib.rs: reads BLAZE_TWO, which no doc under docs/ names"],
        "a setting read in code that no doc names is refused, naming the file",
    );
    expect(
        own_source("crates/a/src/lib.rs")
            && own_source("harness/x/src/main.rs")
            && !own_source("crates/a/src/lib_tests.rs")
            && !own_source("crates/a/tests/t.rs")
            && !own_source("crates/a/build.rs")
            && !own_source("harness/v2/frontend/cases/c/main.rs")
            && !own_source("demo/life/src/window.rs")
            && !own_source("scripts/src/bin/docs.rs"),
        "a setting is read by blaze's own non-test sources",
    );
    // Written with `{d}` so that this file names no doc that `check` would look for.
    let d = "docs";
    expect(
        p.docs_named(&format!("see {d}/a.md, x/{d}/b.md, {d}/c/d.md. and {d}/e.mdx"))
            == [format!("{d}/a.md"), format!("{d}/c/d.md")],
        "a doc is named by its path from the root, not as the tail of another path",
    );
    expect(
        spans("a `b` c ``d`e`` f `g\nh` ```i`` j`") == ["b", "d`e", " ", "i"],
        "a span ends at the next run of as many backticks, on its line",
    );
    expect(
        strip_fences(p, "a\n```rust\n`x`\n```\nb\n~~~\nc\n~~~~\nd") == "a\n\n\n\nb\n\n\n\nd",
        "fenced code is blanked, line for line",
    );
    let mut seen = BTreeMap::new();
    expect(
        slug(p, "The [gate](ci.md)'s `checks`, twice!", &mut seen) == "the-gates-checks-twice"
            && slug(p, "The gates checks twice", &mut seen) == "the-gates-checks-twice-1",
        "a heading's anchor is GitHub's, and a second of the same text is numbered",
    );
    expect(
        anchors(p, "# One\n\n## Two words ##\n<a id=\"three\"></a>\n")
            == ["one", "three", "two-words"].iter().map(|it| (*it).to_owned()).collect::<BTreeSet<String>>(),
        "a doc's anchors are its headings' and its `<a id>`s",
    );
    expect(
        links(p, "[a](b.md#c) ![i](<d e.png> \"t\") [n [m]](f.md)\n[r]: g.md\n") == ["b.md#c", "f.md", "g.md"],
        "inline, image and reference links are found",
    );
    expect(unquote("a%20b%C3%A9%zz") == "a b\u{e9}%zz", "a link's path is unquoted");
    expect(
        join_normal(Path::new("/r/docs/v2"), "../a/./b.md") == Path::new("/r/docs/a/b.md")
            && join_normal(Path::new("/r/docs"), "/abs/x.md") == Path::new("/abs/x.md"),
        "a link is resolved from its doc's directory",
    );
    let mut errors = Vec::new();
    let (front, body, first_line) =
        parse_front(p, "d.md", "---\nstatus: plan\nsummary: s\ndate: 2026-11-11\n---\nbody\n", &mut errors);
    expect(
        errors.is_empty()
            && body == "body\n"
            && first_line == 6
            && front
                == Some(Front {
                    status: "plan".to_owned(),
                    summary: "s".to_owned(),
                    date: Some("2026-11-11".to_owned()),
                    superseded_by: None,
                    unbuilt: Vec::new(),
                }),
        "front matter is read, and the body's first line counted",
    );
    // A crate path that is gone, in a current or a plan doc (agents/feature-requests.md,
    // 2026-11-27: docs went on calling deleted crates built). The tree here has crates/a alone.
    let exists = |named: &str| named == "crates/a" || named.starts_with("crates/a/");
    let doc_of = |text: &str| {
        let mut errors = Vec::new();
        let (front, body, first_line) = parse_front(p, "d.md", text, &mut errors);
        expect(errors.is_empty(), "the case's front matter is read");
        let Some(front) = front else { fail(SAYS, "the case has no front matter") };
        (Doc { path: "d.md".to_owned(), front: Some(front.clone()), body: strip_fences(p, &body), first_line }, front)
    };
    let plan = "---\nstatus: plan\nsummary: s\ndate: 2026-11-27\n";
    let (doc, front) = doc_of(&format!("{plan}---\n`crates/a/src/lib.rs` and `tools/next.py`\n\n```\n`crates/gone`\n```\n"));
    expect(
        missing_paths(p, &doc, &front, &exists).is_empty(),
        "a plan's crate path that exists holds, its other paths and fenced code are not checked",
    );
    let (doc, front) = doc_of(&format!("{plan}---\nintro\n`crates/gone/src/lib.rs:3` is built\n"));
    expect(
        missing_paths(p, &doc, &front, &exists)
            == ["d.md:7: names `crates/gone/src/lib.rs`, which does not exist; fix the path, say what exists, or list it under `unbuilt` in the front matter"],
        "a plan's crate path that is gone is refused, naming doc, line and path",
    );
    let current = "---\nstatus: current\nsummary: s\n---\n";
    let (doc, front) = doc_of(&format!("{current}`crates/gone` and `tools/gone.py`\n"));
    expect(
        missing_paths(p, &doc, &front, &exists)
            == ["d.md:5: names `crates/gone`, which does not exist", "d.md:5: names `tools/gone.py`, which does not exist"],
        "a current doc's paths that are gone are refused, each by line",
    );
    let (doc, front) = doc_of(&format!("{plan}unbuilt: [crates/next, crates/later/]\n---\n`crates/next/src/x.rs`, `crates/later`\n"));
    expect(
        front.unbuilt == ["crates/next", "crates/later"] && missing_paths(p, &doc, &front, &exists).is_empty(),
        "a path listed under `unbuilt`, or below one, holds",
    );
    let (doc, front) = doc_of(&format!("{plan}unbuilt: [crates/a, crates/never]\n---\n`crates/a`\n"));
    expect(
        missing_paths(p, &doc, &front, &exists)
            == [
                "d.md: `unbuilt` lists `crates/a`, which exists: take it out of the list",
                "d.md: `unbuilt` lists `crates/never`, which the doc does not name: take it out of the list",
            ],
        "an `unbuilt` entry that exists, or that the doc does not name, is refused",
    );
    let (doc, front) = doc_of("---\nstatus: record\nsummary: s\ndate: 2026-11-01\n---\n`crates/gone`\n");
    expect(missing_paths(p, &doc, &front, &exists).is_empty(), "a record's paths are not checked");
    let mut errors = Vec::new();
    parse_front(p, "d.md", "---\nstatus: current\nsummary: s\nunbuilt: crates/x\n---\n", &mut errors);
    parse_front(p, "d.md", "---\nstatus: current\nsummary: s\nunbuilt: [crates/x, tools/y, crates/x]\n---\n", &mut errors);
    expect(
        errors
            == [
                "d.md: `unbuilt` is a list, `[crates/x, crates/y]`, not 'crates/x'",
                "d.md: `unbuilt` lists 'tools/y', which is not a `crates/...` path",
                "d.md: `unbuilt` lists `crates/x` twice",
                "d.md: `unbuilt` goes with status plan, and only with it: a current doc names no crate still to come",
            ],
        "a malformed `unbuilt`, and one outside a plan, are refused",
    );
    let mut errors = Vec::new();
    parse_front(p, "d.md", "---\nstatus: plan\nsummary: s\nbad\n---\n", &mut errors);
    expect(
        errors
            == ["d.md:4: front matter line is not `key: value`: 'bad'", "d.md: a plan doc needs `date: YYYY-MM-DD`"],
        "a bad line and a missing date are refused, naming the doc",
    );
    // A table's key: two rows with one key are refused.
    let gate = "| workflow | event | what |\n|---|---|---|\n| `blaze.yaml` (`gate`) | pull request | every test |\n";
    expect(duplicate_rows("d.md", gate).is_empty(), "a table whose rows have their own keys holds");
    let twice = format!("{gate}| `blaze.yaml` (`gate`) | pull request | only the tests reached |\n");
    let found = duplicate_rows("d.md", &twice);
    expect(
        found.len() == 1 && found[0].starts_with("d.md: the table headed `workflow | event | what` has two rows whose first cells are ``blaze.yaml` (`gate`)` | `pull request`"),
        "two rows of a table with one key are refused, naming the table and the key",
    );
    println!("docs.py selftest: ok");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    // The checkout root: current working directory (hermetic builds set virtual CARGO_MANIFEST_DIR=/workspace/scripts).
    let root = Path::new(".");
    let p = Patterns::new();
    let end = |errors: Vec<String>| {
        if !errors.is_empty() {
            eprintln!("{}", errors.join("\n"));
            fail(SAYS, &format!("{} problems", errors.len()));
        }
    };
    match args.as_slice() {
        ["python", input] => {
            let (most, files) = (left(input), python_files(root));
            let mut errors = python_problems(&files, &allowed_now(root));
            if i64::try_from(files.len()).unwrap_or(i64::MAX) > most {
                errors.push(format!(
                    "{} Python files are left (tools/python-allowed.txt), more than {most}",
                    files.len()
                ));
            }
            end(errors);
        }
        ["selftest"] => selftest(&p),
        ["write"] => {
            let (docs, errors) = load(root, &p);
            if !errors.is_empty() {
                eprintln!("{}", errors.join("\n"));
                std::process::exit(1);
            }
            write_file(&root.join("docs").join("README.md"), &index(&docs));
            let kept = allowed_after(&python_files(root), &allowed_now(root));
            write_file(&root.join("tools").join("python-allowed.txt"), &kept);
        }
        ["check"] => {
            end(check(root, &p));
            // Said on success, with the count: the last line is this or an error, never nothing.
            println!("{SAYS}: {} docs hold", load(root, &p).0.len());
        }
        _ => fail(SAYS, "one subcommand: check, write, selftest, or python with its input"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every pattern compiles with the regex features the lock builds (a `(?i)` needs
    /// `unicode-case`), so a missing feature fails `blaze test`, not the script's first run.
    #[test]
    fn the_patterns_compile() {
        let _ = Patterns::new();
    }

    /// The script's own cases run under `blaze test` and `cargo test` too: one that fails ends
    /// the test process with status 1, which fails the run.
    #[test]
    fn the_selftest_holds() {
        selftest(&Patterns::new());
    }

    #[test]
    fn a_rows_cells_split_at_bars_outside_code_and_escapes() {
        assert_eq!(cells("| a | `b | c` | d \\| e |  |"), ["a", "`b | c`", "d | e", ""]);
        assert_eq!(cells("a | ``b ` | c`` | d"), ["a", "``b ` | c``", "d"]);
        assert_eq!(cells("|"), Vec::<String>::new());
        assert!(delimits("|---|:--:|--:|") && delimits("--- | ---"));
        assert!(!delimits("| a | b |") && !delimits("---") && !delimits("| - | x |"));
    }

    /// The instance: docs/harness.md's workflow table held two rows for
    /// `blaze.yaml` (`gate`) on a pull request, one after the other, that disagreed. The rule
    /// refuses the second, naming the table and the key.
    #[test]
    fn two_rows_of_a_table_with_one_key_are_refused() {
        let table = "| workflow | event | what runs |\n\
                     |---|---|---|\n\
                     | `blaze.yaml` (`gate`) | pull request | `blaze test --workspace`, every test |\n\
                     | `blaze.yaml` (`gate`) | pull request | `blaze test`, only the tests the change reached |\n\
                     | `blaze.yaml` (`gate`) | merge queue | the same |\n";
        let found = duplicate_rows("docs/harness.md", table);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].starts_with(
                "docs/harness.md: the table headed `workflow | event | what runs` has two rows whose first \
                 cells are ``blaze.yaml` (`gate`)` | `pull request`: one key, two rows"
            ),
            "{found:?}"
        );
    }

    /// The control: what must not be refused, so the rule cannot pass by refusing nothing or
    /// fail by refusing everything. The same first cell with another second cell is another
    /// key in a table of three columns; a table of two columns is keyed by its first cell; a
    /// row with empty key cells goes on from the row above; two tables do not share keys; and
    /// text with bars that is no table is not read as one.
    #[test]
    fn rows_that_differ_in_their_key_and_text_that_is_no_table_hold() {
        let wide = "| a | b | c |\n|---|---|---|\n| x | 1 | p |\n| x | 2 | p |\n|  |  | more of it |\n|  |  | and more |\n";
        assert_eq!(duplicate_rows("d.md", wide), Vec::<String>::new());
        let narrow = "| setting | meaning |\n|---|---|\n| `A` | one |\n| `B` | one |\n";
        assert_eq!(duplicate_rows("d.md", narrow), Vec::<String>::new());
        let again = format!("{narrow}| `A` | another |\n");
        let found = duplicate_rows("d.md", &again);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains("has two rows whose first cell is ``A``"), "{found:?}");
        let two = format!("{narrow}\ntext between\n\n{narrow}");
        assert_eq!(duplicate_rows("d.md", &two), Vec::<String>::new());
        let prose = "a | b\na | b\n\n`x | y` and `x | y`\n";
        assert_eq!(duplicate_rows("d.md", prose), Vec::<String>::new());
    }
}
