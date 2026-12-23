//! docs: every document under docs/ says what it is, and the current ones are held to the tree.
//! The port of `tools/docs.py`, deleted once both were run on the same tree and agreed byte for
//! byte (docs/plan/design/scripts.md, "Ports and their parity"): the same commands, text
//! printed, exit status and bytes written.
//!
//!     blaze run -q -p scripts --bin docs -- check      fail naming each problem (CI); else print
//!                                                      how many docs hold
//!     blaze run -q -p scripts --bin docs -- write      regenerate docs/README.md, the index, from
//!                                                      the front matter
//!     blaze run -q -p scripts --bin docs -- python '{"left": 0}'   at most `left` Python files
//!                                                      remain (hard-zero enforced)
//!     blaze run -q -p scripts --bin docs -- selftest
//!
//! Each docs/**/*.md but docs/README.md (generated) and docs/upstream/ (others' text, as fetched)
//! opens with front matter, one `key: value` per line between `---` lines:
//!
//!     status: current | plan | record | superseded
//!     summary: one line, for the index
//!     date: YYYY-MM-DD        a plan's, a record's or a superseded doc's: when it was written
//!     superseded_by: path#anchor, relative to the doc as a link is, for a superseded doc alone
//!     phase: unstarted | partial | unwired     a plan's alone (`complete` is refused: promote to
//!                                              `status: current` or delete under Rule 49)
//!     built: [crates/x, scripts/y.rs]          a plan's alone: existing repo paths already built
//!                                              (required non-empty for `partial`/`unwired`;
//!                                              empty/absent for `unstarted`)
//!     unbuilt: [crates/x, tools/y.txt]         a plan's alone: repo paths under `compiler/`, `crates/`,
//!                                              `scripts/`, `tools/`, `pins/`, `library/`,
//!                                              `agents/` still to be made
//!     switches: [old/path -> new/path]         a plan's alone: active rows in `tools/switches.txt`
//!
//! An article blaze's philosophy answers to (a record in docs/philosophy/) also has, all five:
//!
//!     url: https://...          where it was read
//!     author: who wrote it
//!     year: YYYY                when it was written, or read if the page gives no date
//!     principles: [1, 5]        the numbered sections of docs/philosophy.md it bears on
//!     stance: agree | partly | disagree     with what blaze does
//!
//! `current` says how blaze is now and is kept true: its links and anchors resolve, the repository
//! paths it names in backticks exist, and the BLAZE_* settings it names are in the code. The
//! other way round, a BLAZE_* setting blaze's own code reads (`reads`: a `"BLAZE_X"` literal in a
//! non-test source file under crates/ or harness/) is named by some doc under docs/. A `plan`
//! is a design not (fully) built, dated: its links and anchors resolve, and every repo path under
//! `compiler/`, `crates/`, `scripts/`, `tools/`, `pins/`, `library/`, `agents/` it names in backticks exists
//! or is listed under `unbuilt` (a listed path exempts the paths below it too). A listed `unbuilt`
//! path that exists, or that the doc does not name, is refused; a listed `built` path that does
//! not exist, or that the doc does not name, is refused. Plans with `phase: partial` or
//! `phase: unwired` must include a `## Today` or `## Where it stands` heading within their first
//! two `## ` headings, inside which strict `current`-grade path checking applies except on lines
//! inside a `Not built:` / `Unbuilt:` bullet. Legacy plans without `phase:` are held to a
//! shrinking ratchet (`tools/ratchets/plan-frontmatter.txt`). A `record` was true on its date and
//! is never brought up to date: only the files it links have to exist. A `superseded` doc names
//! what replaced it and is left out of the index. Outside docs/, every doc under docs/ that code
//! or another document names exists.
//!
//! A table of a `current` doc has no two rows with one key (`duplicate_rows`): the key is a row's
//! first two cells in a table of three columns or more, its first cell in a narrower one. Two rows
//! with one key are two answers to one question, and one of them is stale (two rows for the
//! gate's workflow once stood one after the other in docs/harness.md and disagreed).
//!
//! Zero Python (Rule 101): `check` fails on any `.py` file in the tree and refuses re-creating
//! the retired legacy allowlist (`tools/python-allowed.txt`).
//!
//! Where this differs from the Python, on purpose: a heading's anchor keeps a character when
//! Rust's `char::is_alphanumeric` holds or it is in the combining-mark blocks of `mark`, where
//! Python asked `str.isalnum` and the Unicode category M; no heading of docs/ tells them apart.
//! The words after "the input is not JSON:" are blaze-json's (what, line and column), not
//! Python's; a key given twice is refused, where Python kept the last.

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

use blaze_script::{
    Value, fail,
    pyjson::dumps,
    pystr::is_word,
    universal_newlines,
    regex::{Captures, Regex},
};

#[path = "thirdparty/atomic.rs"]
mod atomic;
#[path = "thirdparty/checkout.rs"]
mod checkout;
#[path = "thirdparty/lock.rs"]
mod lock;

const SAYS: &str = "docs";
const STATUSES: [&str; 4] = ["current", "plan", "record", "superseded"];
const PHASES: [&str; 3] = ["unstarted", "partial", "unwired"];
const FRONT_FIELDS: [&str; 13] = [
    "status",
    "summary",
    "date",
    "superseded_by",
    "unbuilt",
    "phase",
    "built",
    "switches",
    "url",
    "author",
    "year",
    "principles",
    "stance",
];
/// The fields an article under `ARTICLES` has beside a record's, all of them or none.
const ARTICLE_FIELDS: [&str; 5] = ["url", "author", "year", "principles", "stance"];
/// Where the articles are: one file each, and the README that lists them.
const ARTICLES: &str = "docs/philosophy/";
const STANCES: [&str; 3] = ["agree", "partly", "disagree"];
/// Top-level directories whose paths a doc names in backticks; anything else in backticks is a
/// command, a type or a relative path, not checked.
const TREE: [&str; 11] =
    ["crates", "harness", "tools", "docs", "site", "library", "vendor", ".github", "licenses", "scripts", "scripts-release"];
/// Top-level repo roots checked in a `plan` doc's body and valid in its `unbuilt` list.
const PLAN_ROOTS: [&str; 8] = ["compiler", "crates", "scripts", "scripts-release", "tools", "pins", "library", "agents"];
const PLAN_RATCHET: &str = "tools/ratchets/plan-frontmatter.txt";
const SWITCHES_FILE: &str = "tools/switches.txt";
/// Check docs/ links separately and skip upstream code, including the harness's vendored crates.
const NOT_OURS: [&str; 4] = ["docs/", "library/", "vendor/", "crates/harness/vendor/"];
const PLAN_RATCHET_HEAD: &str = "# Legacy `status: plan` docs that do not yet declare `phase: unstarted | partial | unwired`.
# `blaze run -q -p scripts --bin docs -- check` refuses any new plan doc missing `phase:`, and
# refuses any entry here that now declares `phase:`, is no longer a plan, or no longer exists.
# `... --bin docs -- write` takes out resolved entries and never adds one.
";

/// The patterns of tools/docs.py, compiled once. The ones Python wrote with a lookaround or a
/// backreference (`SETTING`, `DOC_NAMED`, `SPAN`) are code here (`settings`, `spans`) or a
/// pattern plus a check in code (`docs_named`).
struct Patterns {
    path: Regex,
    plan_path: Regex,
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
        let plan_roots: Vec<String> = PLAN_ROOTS.iter().map(|it| blaze_script::regex::escape(it)).collect();
        Patterns {
            path: re(&format!(r"^(?:{})/[\w./@+-]*$", tree.join("|"))),
            plan_path: re(&format!(r"^(?:{})/[\w./@+-]*$", plan_roots.join("|"))),
            doc_named: re(r"docs/[\w./-]+\.md\b"),
            link: re(r#"!?\[(?:[^\[\]]|\[[^\]]*\])*\]\(\s*(<[^<>\r\n]+>|[^)\s]+)(?:\s+"[^"]*")?\s*\)"#),
            ref_link: re(r"(?m)^\s{0,3}\[[^\]]+\]:\s*(<[^<>\r\n]+>|\S+?)(?:\s|$)"),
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
    fn settings<'t>(&self, text: &'t str, quoted_only: bool) -> Vec<&'t str> {
        let mut out = Vec::new();
        for (at, _) in text.match_indices("BLAZE_") {
            let before = text.get(..at).unwrap_or_else(|| fail(SAYS, "invalid setting start"));
            if before.chars().next_back().is_some_and(is_word) || (quoted_only && !before.ends_with('"')) {
                continue;
            }
            let tail = text.get(at..).unwrap_or_else(|| fail(SAYS, "invalid setting start"));
            let next = tail.trim_start_matches(|c: char| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
            let name = tail.get(..tail.len() - next.len()).unwrap_or_else(|| fail(SAYS, "invalid setting end"));
            if name.ends_with('_') || (quoted_only && !next.starts_with('"')) {
                continue;
            }
            if !next.chars().next().is_some_and(|c| is_word(c) || c == '*') {
                out.push(name);
            }
        }
        out
    }

    /// Python's `DOC_NAMED.findall`: `(?<![\w./:-])docs/[\w./-]+\.md\b`.
    fn docs_named<'t>(&self, line: &'t str) -> Vec<&'t str> {
        self.doc_named
            .find_iter(line)
            .filter(|m| {
                let prefix = line.get(..m.start()).unwrap_or_else(|| fail(SAYS, "invalid document match start"));
                let before = prefix.chars().next_back();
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
    let mut out = Vec::new();
    for mut line in body.split('\n') {
        'starts: while let Some((_, rest)) = line.split_once('`') {
            let run = rest.bytes().take_while(|&b| b == b'`').count() + 1;
            for ticks in (1..=run).rev() {
                let content = rest.get(ticks - 1..).unwrap_or_else(|| fail(SAYS, "invalid opening backtick run"));
                // Require one whole character before looking for a closing run.
                for (end, c) in content.char_indices().skip(1) {
                    if c == '`' && content.as_bytes().get(end..end + ticks).is_some_and(|bs| bs.iter().all(|&b| b == b'`')) {
                        out.push(content.get(..end).unwrap_or_else(|| fail(SAYS, "invalid span end")));
                        line = content.get(end + ticks..).unwrap_or_else(|| fail(SAYS, "invalid closing backtick run"));
                        continue 'starts;
                    }
                }
            }
            line = rest;
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Front {
    status: String,
    summary: String,
    date: Option<String>,
    superseded_by: Option<String>,
    /// A plan's lifecycle phase: `unstarted`, `partial`, or `unwired`.
    phase: Option<String>,
    /// A plan's existing repo paths already built, as written in `built: [..]`.
    built: Vec<String>,
    /// A plan's repo paths still to be made, as written in `unbuilt: [..]`.
    unbuilt: Vec<String>,
    /// Active `tools/switches.txt` keys `(old_path, new_path)` tied to this plan.
    switches: Vec<(String, String)>,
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
        u32::from(c),
        0x0300..=0x036F | 0x1AB0..=0x1AFF | 0x1DC0..=0x1DFF | 0x20D0..=0x20FF | 0xFE00..=0xFE0F | 0xFE20..=0xFE2F
            | 0xE0100..=0xE01EF
    )
}

fn slug(p: &Patterns, heading: &str, seen: &mut BTreeMap<String, usize>) -> String {
    // A link in a heading counts as its text: `m.group(0)[1:m.group(0).index("](")]`.
    let text = p.link.replace_all(heading, |m: &Captures<'_>| {
        let all = m.get(0).unwrap_or_else(|| fail(SAYS, "missing link match")).as_str();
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
    // Reserve generated suffixes too: "A", "A-1", "A" produce a, a-1, a-2.
    let mut candidate = text.clone();
    let mut n = seen.get(&text).copied().unwrap_or(0);
    while seen.contains_key(&candidate) {
        n += 1;
        candidate = format!("{text}-{n}");
    }
    seen.insert(text, n);
    seen.insert(candidate.clone(), 0);
    candidate
}

struct Anchors {
    headings: BTreeSet<String>,
    html_ids: BTreeSet<String>,
}

impl Anchors {
    fn contains(&self, fragment: &str) -> bool {
        self.html_ids.contains(fragment) || self.headings.contains(&fragment.to_lowercase())
    }
}

fn anchors(p: &Patterns, body: &str) -> Anchors {
    let mut seen = BTreeMap::new();
    Anchors {
        headings: p.heading.captures_iter(body).map(|m| {
            let heading = m.get(1).unwrap_or_else(|| fail(SAYS, "missing heading text"));
            slug(p, heading.as_str(), &mut seen)
        }).collect(),
        html_ids: p.html_id.captures_iter(body).map(|m| {
            m.get(1).unwrap_or_else(|| fail(SAYS, "missing HTML id")).as_str().to_owned()
        }).collect(),
    }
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
            c if c.is_ascii_control() => out.push_str(&format!("\\x{:02x}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// A front matter value as YAML reads it, so GitHub renders the front matter instead of a YAML error.
/// A plain value must not hold what YAML gives a meaning (`: `, ` #`, a leading indicator, a
/// leading `-`, `?` or `:` that a space or the end follows, a trailing `:`); such a value is
/// written in double quotes, with `\"` and `\\` its only escapes.
fn yaml_scalar(value: &str) -> Result<String, &'static str> {
    if let Some(quoted) = value.strip_prefix('"') {
        let inner = quoted.strip_suffix('"').ok_or("opens a double quote it does not close")?;
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            match c {
                '\\' => match chars.next() {
                    Some(c @ ('"' | '\\')) => out.push(c),
                    Some(_) | None => return Err("has an escape other than `\\\"` or `\\\\` in double quotes"),
                },
                '"' => return Err("has a `\"` in double quotes not written `\\\"`"),
                c => out.push(c),
            }
        }
        return Ok(out);
    }
    const INDICATORS: &[char] = &['`', '[', ']', '{', '}', '*', '&', '!', '|', '>', '\'', '%', '@', '#', ','];
    // `-`, `?` and `:` open a block (a list item, a key, a value) only when a space or the end
    // follows them: `-dash` is plain text, `- dash` a list.
    let opens_block = ['-', '?', ':']
        .into_iter()
        .any(|c| value.strip_prefix(c).is_some_and(|rest| rest.is_empty() || rest.starts_with(' ')));
    if value.contains(": ")
        || value.contains(" #")
        || value.ends_with(':')
        || value.starts_with(INDICATORS)
        || opens_block
    {
        return Err("holds `: `, ` #` or a leading YAML indicator, so it goes in double quotes");
    }
    Ok(value.to_owned())
}

/// The front matter of the doc at `path`, its body after the front matter, and the line of the
/// file (from 1) the body starts on.
fn parse_front(p: &Patterns, path: &str, text: &str, errors: &mut Vec<String>) -> (Option<Front>, String, usize) {
    let Some(rest) = text.strip_prefix("---\n") else {
        errors.push(format!(
            "{path}: no front matter (`---`, then status, summary and the rest; scripts/src/bin/docs.rs)"
        ));
        return (None, text.to_owned(), 1);
    };
    let Some((header, body)) = rest.split_once("\n---\n") else {
        errors.push(format!("{path}: front matter has no closing `---`"));
        return (None, text.to_owned(), 1);
    };
    let first_line = header.matches('\n').count() + 4;
    // In the order written, a later value of a key replacing the earlier, as a dict's.
    let mut fields: Vec<(String, String)> = Vec::new();
    for (n, line) in header.split('\n').enumerate() {
        let n = n + 2;
        let (key, value) = match line.split_once(": ") {
            Some((key, value)) if !value.trim().is_empty() => (key, value.trim()),
            Some(_) | None => {
                errors.push(format!("{path}:{n}: front matter line is not `key: value`: {}", py_repr(line)));
                continue;
            }
        };
        let value = if matches!(key, "unbuilt" | "built" | "switches" | "principles") {
            value.to_owned()
        } else {
            match yaml_scalar(value) {
                Ok(value) if value.trim().is_empty() => {
                    errors.push(format!("{path}:{n}: empty value for {key}"));
                    continue;
                }
                Ok(value) => value,
                Err(why) => {
                    errors.push(format!("{path}:{n}: `{key}` {why}: {}", py_repr(line)));
                    continue;
                }
            }
        };
        match fields.iter_mut().find(|(k, _)| k == key) {
            Some(field) => {
                errors.push(format!("{path}:{n}: `{key}` given twice"));
                field.1 = value;
            }
            None => fields.push((key.to_owned(), value)),
        }
    }
    let body = body.to_owned();
    let unknown: BTreeSet<&str> =
        fields.iter().map(|(k, _)| k.as_str()).filter(|k| !FRONT_FIELDS.contains(k)).collect();
    if !unknown.is_empty() {
        let unknown: Vec<&str> = unknown.into_iter().collect();
        errors.push(format!(
            "{path}: unknown front matter {} ({})",
            unknown.join(", "),
            FRONT_FIELDS.join(", ")
        ));
        return (None, body, first_line);
    }
    let field = |name: &str| fields.iter().find(|(k, _)| k == name).map(|(_, v)| v.clone());
    let (Some(status), Some(summary)) = (field("status"), field("summary")) else {
        errors.push(format!("{path}: front matter needs `status` and `summary`"));
        return (None, body, first_line);
    };
    errors.extend(article_problems(path, &status, &field));
    let phase = field("phase");
    let built_raw = field("built");
    let unbuilt_raw = field("unbuilt");
    let switches_raw = field("switches");
    let has_phase = phase.is_some();
    let has_built = built_raw.is_some();
    let has_unbuilt = unbuilt_raw.is_some();
    let has_switches = switches_raw.is_some();
    let (built, built_ok) = match built_raw {
        None => (Vec::new(), true),
        Some(list) => path_list(p, path, "built", &list, true, errors),
    };
    let (unbuilt, _) = match unbuilt_raw {
        None => (Vec::new(), true),
        Some(list) => path_list(p, path, "unbuilt", &list, false, errors),
    };
    let switches = match switches_raw {
        None => Vec::new(),
        Some(list) => switches_list(path, &list, errors),
    };
    let front = Front {
        status,
        summary,
        date: field("date"),
        superseded_by: field("superseded_by"),
        phase,
        built,
        unbuilt,
        switches,
    };
    if !STATUSES.contains(&front.status.as_str()) {
        errors.push(format!("{path}: status `{}` is not one of {}", front.status, STATUSES.join(", ")));
    }
    if front.status != "current" && front.date.is_none() {
        errors.push(format!("{path}: a {} doc needs `date: YYYY-MM-DD`", front.status));
    }
    if let Some(date) = &front.date {
        if !p.date.is_match(date) {
            errors.push(format!("{path}: date `{date}` is not YYYY-MM-DD"));
        }
    }
    if (front.status == "superseded") != front.superseded_by.is_some() {
        errors.push(format!("{path}: `superseded_by` goes with status superseded, and only with it"));
    }
    if front.status != "plan" {
        if has_phase {
            errors.push(format!("{path}: `phase` goes with status plan, and only with it"));
        }
        if has_built {
            errors.push(format!("{path}: `built` goes with status plan, and only with it"));
        }
        if has_unbuilt {
            errors.push(format!(
                "{path}: `unbuilt` goes with status plan, and only with it: a {} doc names no path still to come",
                front.status
            ));
        }
        if has_switches {
            errors.push(format!("{path}: `switches` goes with status plan, and only with it"));
        }
    } else if let Some(phase) = &front.phase {
        if phase == "complete" {
            errors.push(format!(
                "{path}: phase `complete` is not allowed: promote to `status: current` or delete under Rule 49"
            ));
        } else if !PHASES.contains(&phase.as_str()) {
            errors.push(format!("{path}: phase `{phase}` is not one of {}", PHASES.join(", ")));
        } else if matches!(phase.as_str(), "partial" | "unwired") && built_ok && front.built.is_empty() {
            errors.push(format!("{path}: phase `{phase}` requires a non-empty `built: [...]` list"));
        } else if phase == "unstarted" && !front.built.is_empty() {
            errors.push(format!("{path}: phase `unstarted` must not list `built` paths"));
        }
    }
    (Some(front), body, first_line)
}

/// What is wrong with the article fields of the doc at `path`: a record in `ARTICLES` has all of
/// `ARTICLE_FIELDS`, and no other doc has any.
fn article_problems(path: &str, status: &str, field: &dyn Fn(&str) -> Option<String>) -> Vec<String> {
    let mut errors = Vec::new();
    let is_article = path.starts_with(ARTICLES) && status == "record";
    for name in ARTICLE_FIELDS {
        match (is_article, field(name)) {
            (true, None) => errors.push(format!("{path}: an article needs `{name}`")),
            (false, Some(_)) => errors.push(format!("{path}: `{name}` goes with a record in {ARTICLES}, and only there")),
            (true, Some(_)) | (false, None) => {}
        }
    }
    if !is_article {
        return errors;
    }
    if let Some(url) = field("url").filter(|it| !it.starts_with("https://") && !it.starts_with("http://")) {
        errors.push(format!("{path}: url `{url}` is not an http or https address"));
    }
    if let Some(year) = field("year").filter(|it| it.len() != 4 || !it.bytes().all(|b| b.is_ascii_digit())) {
        errors.push(format!("{path}: year `{year}` is not YYYY"));
    }
    if let Some(stance) = field("stance").filter(|it| !STANCES.contains(&it.as_str())) {
        errors.push(format!("{path}: stance `{stance}` is not one of {}", STANCES.join(", ")));
    }
    if let Some(list) = field("principles") {
        let named: Vec<&str> = match list.strip_prefix('[').and_then(|it| it.strip_suffix(']')) {
            Some(inner) => inner.split(',').map(str::trim).collect(),
            None => Vec::new(),
        };
        let numbers = named.iter().all(|it| matches!(it.as_bytes(), [b'1'..=b'9']));
        let distinct = named.iter().collect::<BTreeSet<_>>().len() == named.len();
        if named.is_empty() || !numbers || !distinct {
            errors.push(format!(
                "{path}: `principles` is a list of sections of docs/philosophy.md, each once, `[1, 5]`, not {}",
                py_repr(&list)
            ));
        }
    }
    errors
}

/// A bracketed list of repo paths (`built: [...]` or `unbuilt: [...]`): each entry a valid repo
/// path, none twice. Returns `(entries, parsed_without_error)`.
fn path_list(
    p: &Patterns,
    path: &str,
    field: &str,
    list: &str,
    allow_all_tree: bool,
    errors: &mut Vec<String>,
) -> (Vec<String>, bool) {
    let Some(inner) = list.strip_prefix('[').and_then(|it| it.strip_suffix(']')) else {
        errors.push(format!("{path}: `{field}` is a list, `[crates/x, crates/y]`, not {}", py_repr(list)));
        return (Vec::new(), false);
    };
    if inner.trim().is_empty() {
        return (Vec::new(), true);
    }
    let mut out: Vec<String> = Vec::new();
    let mut ok = true;
    for entry in inner.split(',').map(str::trim) {
        let entry = entry.trim_end_matches('/');
        let valid = p.plan_path.is_match(entry) || (allow_all_tree && p.path.is_match(entry));
        if !valid {
            ok = false;
            errors.push(format!(
                "{path}: `{field}` lists {}, which is not a repo path under {}",
                py_repr(entry),
                PLAN_ROOTS.iter().map(|r| format!("`{r}/`")).collect::<Vec<String>>().join(", ")
            ));
        } else if out.iter().any(|it| it == entry) {
            ok = false;
            errors.push(format!("{path}: `{field}` lists `{entry}` twice"));
        } else {
            out.push(entry.to_owned());
        }
    }
    (out, ok)
}

/// `switches: [old/path -> new/path, ...]`: each entry matches a `(old_path, new_path)` key in
/// `tools/switches.txt`, none twice.
fn switches_list(path: &str, list: &str, errors: &mut Vec<String>) -> Vec<(String, String)> {
    let Some(inner) = list.strip_prefix('[').and_then(|it| it.strip_suffix(']')) else {
        errors.push(format!(
            "{path}: `switches` is a list, `[old/path -> new/path]`, not {}",
            py_repr(list)
        ));
        return Vec::new();
    };
    if inner.trim().is_empty() {
        return Vec::new();
    }
    let mut out: Vec<(String, String)> = Vec::new();
    for raw in inner.split(',').map(str::trim) {
        let Some((old, new)) = raw.split_once("->") else {
            errors.push(format!(
                "{path}: `switches` entry {} must be `<old path> -> <new path>` matching {SWITCHES_FILE}",
                py_repr(raw)
            ));
            continue;
        };
        let old = old.trim().trim_end_matches('/');
        let new = new.trim().trim_end_matches('/');
        if old.is_empty() || new.is_empty() || new.contains("->") {
            errors.push(format!(
                "{path}: `switches` entry {} must be `<old path> -> <new path>` matching {SWITCHES_FILE}",
                py_repr(raw)
            ));
            continue;
        }
        let pair = (old.to_owned(), new.to_owned());
        if out.iter().any(|it| it == &pair) {
            errors.push(format!("{path}: `switches` lists `{old} -> {new}` twice"));
        } else {
            out.push(pair);
        }
    }
    out
}

/// Heading text if `line` is a level-2 Markdown heading (`## ...`, not `###`).
fn h2_title(line: &str) -> Option<&str> {
    let rest = line.trim_start().strip_prefix("## ")?;
    Some(rest.trim().trim_end_matches('#').trim())
}

fn is_today_heading(title: &str) -> bool {
    matches!(title.to_ascii_lowercase().as_str(), "today" | "where it stands")
}

/// Line range `(start_after_heading, end_exclusive)` of a `## Today` or `## Where it stands`
/// section if it appears within the first 2 `## ` headings of `body`.
fn today_section(body: &str) -> Option<(usize, usize)> {
    let lines: Vec<&str> = body.split('\n').collect();
    let mut h2_count = 0usize;
    let mut start: Option<usize> = None;
    for (idx, line) in lines.iter().enumerate() {
        if let Some(title) = h2_title(line) {
            if let Some(s) = start {
                return Some((s, idx));
            }
            h2_count += 1;
            if h2_count <= 2 && is_today_heading(title) {
                start = Some(idx + 1);
            }
        }
    }
    start.map(|s| (s, lines.len()))
}

fn strip_list_marker(trimmed: &str) -> Option<&str> {
    for marker in ["- ", "* ", "+ "] {
        if let Some(rest) = trimmed.strip_prefix(marker) {
            return Some(rest);
        }
    }
    let digits = trimmed.bytes().take_while(u8::is_ascii_digit).count();
    if digits > 0 {
        return trimmed.get(digits..)?.strip_prefix(". ");
    }
    None
}

fn is_unbuilt_bullet(trimmed: &str) -> bool {
    let Some(rest) = strip_list_marker(trimmed) else { return false };
    let cleaned: String = rest.chars().filter(|&c| c != '*' && c != '_').take(12).collect();
    let lower = cleaned.trim_start().to_ascii_lowercase();
    lower.starts_with("not built:") || lower.starts_with("unbuilt:")
}

fn line_indent(line: &str) -> usize {
    line.bytes().take_while(|&b| b == b' ' || b == b'\t')
        .fold(0usize, |width, b| width.saturating_add(if b == b'\t' { 4 } else { 1 }))
}

/// What a doc's backticked repository paths get wrong, each named by doc, line and path: in a
/// `current` doc every path under the tree's directories (`TREE`) exists; in a `plan` doc every
/// path under `PLAN_ROOTS` exists or is at or below an `unbuilt` entry, each `unbuilt` entry is
/// named by the doc and does not exist, each `built` entry exists and is named by the doc, and
/// `phase: partial | unwired` requires a `## Today` or `## Where it stands` section within the
/// first 2 `## ` headings where strict `current`-grade path checking applies outside explicit
/// `Not built:` / `Unbuilt:` bullets. `exists` answers for a path relative to the root.
fn missing_paths(p: &Patterns, doc: &Doc, front: &Front, exists: &dyn Fn(&str) -> bool) -> Vec<String> {
    let plan = front.status == "plan";
    if !plan && front.status != "current" {
        return Vec::new();
    }
    let mut errors = Vec::new();
    let needs_today = plan && matches!(front.phase.as_deref(), Some("partial" | "unwired"));
    let today = if plan { today_section(&doc.body) } else { None };
    if needs_today && today.is_none() {
        let phase = front.phase.as_deref().unwrap_or("");
        errors.push(format!(
            "{}: phase `{phase}` requires a `## Today` or `## Where it stands` heading within the first 2 `## ` headings",
            doc.path
        ));
    }
    let mut built_used: BTreeSet<&str> = BTreeSet::new();
    let mut unbuilt_used: BTreeSet<&str> = BTreeSet::new();
    let mut unbuilt_bullet: Option<usize> = None;
    for (n, line) in doc.body.split('\n').enumerate() {
        let in_today = today.is_some_and(|(s, e)| n >= s && n < e);
        let in_today_unbuilt = if in_today {
            let trimmed = line.trim_start();
            let indent = line_indent(line);
            if trimmed.is_empty() {
                false
            } else if is_unbuilt_bullet(trimmed) {
                unbuilt_bullet = Some(indent);
                true
            } else if strip_list_marker(trimmed).is_some() {
                if unbuilt_bullet.is_some_and(|open| indent > open) {
                    true
                } else {
                    unbuilt_bullet = None;
                    false
                }
            } else if trimmed.starts_with('#') {
                unbuilt_bullet = None;
                false
            } else if unbuilt_bullet.is_some_and(|open| indent > open) {
                true
            } else {
                unbuilt_bullet = None;
                false
            }
        } else {
            unbuilt_bullet = None;
            false
        };
        let strict_today = in_today && !in_today_unbuilt;
        for span in spans(line) {
            let token = p.line_suffix.replace(span.trim(), "");
            let named = token.trim_end_matches('/');
            if token.contains("...") {
                continue;
            }
            let is_tree = p.path.is_match(&token);
            let is_plan_root = p.plan_path.is_match(&token);
            if !is_tree && !is_plan_root {
                continue;
            }
            if plan {
                for entry in &front.built {
                    if listed_by(entry, named) {
                        built_used.insert(entry.as_str());
                    }
                }
            }
            if strict_today {
                if !exists(named) {
                    errors.push(format!(
                        "{}:{}: `## Today` / `## Where it stands` names `{token}`, which does not exist (fix the path or move it under a `Not built:` / `Unbuilt:` bullet)",
                        doc.path,
                        doc.first_line + n
                    ));
                }
                continue;
            }
            if !plan && !is_tree {
                continue;
            }
            if plan && !is_plan_root {
                continue;
            }
            if plan {
                let mut covered = false;
                for entry in &front.unbuilt {
                    if listed_by(entry, named) {
                        unbuilt_used.insert(entry.as_str());
                        covered = true;
                    }
                }
                if covered {
                    continue;
                }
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
    for entry in &front.built {
        if !exists(entry) {
            errors.push(format!(
                "{}: `built` lists `{entry}`, which does not exist: fix the path, move it to `unbuilt`, or remove it",
                doc.path
            ));
        } else if !built_used.contains(entry.as_str()) {
            errors.push(format!(
                "{}: `built` lists `{entry}`, which the doc does not name: name it in backticks or take it out of the list",
                doc.path
            ));
        }
    }
    for entry in &front.unbuilt {
        if exists(entry) {
            errors.push(format!(
                "{}: `unbuilt` lists `{entry}`, which exists: move to `built` or promote doc",
                doc.path
            ));
        } else if !unbuilt_used.contains(entry.as_str()) {
            errors.push(format!(
                "{}: `unbuilt` lists `{entry}`, which the doc does not name: take it out of the list",
                doc.path
            ));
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
    let mut chars = line.strip_prefix('|').unwrap_or(line).chars().peekable();
    let mut out = Vec::new();
    let mut cell = String::new();
    // The length of the run of backticks that opened the code span the scan is inside; 0 outside.
    let mut open = 0;
    while let Some(c) = chars.next() {
        if c == '\\' && chars.next_if_eq(&'|').is_some() {
            cell.push('|');
        } else if c == '`' {
            let mut run = 1usize;
            cell.push(c);
            while chars.next_if_eq(&'`').is_some() {
                cell.push(c);
                run += 1;
            }
            if open == 0 {
                open = run;
            } else if open == run {
                open = 0;
            }
        } else if c == '|' && open == 0 {
            out.push(cell.trim().to_owned());
            cell.clear();
        } else {
            cell.push(c);
        }
    }
    out.push(cell.trim().to_owned());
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
    let mut lines = body.split('\n').peekable();
    let mut errors = Vec::new();
    while let Some(header) = lines.next() {
        if !header.contains('|') || lines.next_if(|line| delimits(line)).is_none() {
            continue;
        }
        let head = cells(header);
        let key = key_cells(head.len());
        let mut seen: BTreeSet<Vec<String>> = BTreeSet::new();
        while let Some(row) = lines.next_if(|line| line.contains('|')) {
            let mut first = cells(row);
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
        }
    }
    errors
}

fn read_doc(path: &Path) -> String {
    let meta = std::fs::symlink_metadata(path).unwrap_or_else(|e| fail(SAYS, &format!("{}: {e}", path.display())));
    if !meta.is_file() {
        fail(SAYS, &format!("{}: expected a regular Markdown file", path.display()));
    }
    universal_newlines(std::fs::read_to_string(path).unwrap_or_else(|e| fail(SAYS, &format!("{}: {e}", path.display()))))
}

fn target_exists(path: &Path) -> bool {
    path.try_exists().unwrap_or_else(|e| fail(SAYS, &format!("{}: {e}", path.display())))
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
    for entry in entries {
        let entry = entry.unwrap_or_else(|e| fail(SAYS, &format!("{}: {e}", dir.display())));
        let name = entry.file_name().into_string().unwrap_or_else(|bad| fail(SAYS, &format!("{}: non-UTF-8 name {bad:?}", dir.display())));
        // A link to a directory is not walked into, as os.walk does not follow one.
        match entry.file_type().unwrap_or_else(|e| fail(SAYS, &format!("{}: {e}", entry.path().display()))).is_dir() {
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
        let text = read_doc(&full);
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
    let dir = root.join("docs");
    let meta = std::fs::symlink_metadata(&dir).unwrap_or_else(|e| fail(SAYS, &format!("{}: {e}", dir.display())));
    if !meta.is_dir() {
        fail(SAYS, &format!("{}: expected a directory without a symlink", dir.display()));
    }
    walk(root, &dir, p, &mut docs, &mut errors);
    (docs, errors)
}

fn links(p: &Patterns, body: &str) -> Vec<String> {
    p.link.captures_iter(body)
        .chain(p.ref_link.captures_iter(body))
        .map(|m| {
            let raw = m.get(1).unwrap_or_else(|| fail(SAYS, "missing link target")).as_str();
            raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')).unwrap_or(raw).to_owned()
        })
        .collect()
}

/// Python's `urllib.parse.unquote`: `%XX` as bytes, read as UTF-8 with what is not replaced.
fn unquote(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(&byte) = bytes.get(i) {
        let hex = blaze_hex::nibble;
        match (byte, bytes.get(i + 1).copied().and_then(hex), bytes.get(i + 2).copied().and_then(hex)) {
            (b'%', Some(high), Some(low)) => {
                out.push(high << 4 | low);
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
                if out.ends_with("..") || (!out.pop() && !out.has_root()) {
                    out.push("..");
                }
            }
            std::path::Component::Prefix(_) | std::path::Component::RootDir | std::path::Component::Normal(_) => {
                out.push(part.as_os_str());
            }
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
    cache: &mut BTreeMap<PathBuf, Anchors>,
    errors: &mut Vec<String>,
) {
    if p.scheme.is_match(target) || target.starts_with("//") {
        return;
    }
    let (path, anchor) = target.split_once('#').unwrap_or((target, ""));
    let path = unquote(path.split('?').next().unwrap_or(""));
    let doc_dir = Path::new(&doc.path).parent().unwrap_or(Path::new(""));
    let full = if path.is_empty() { root.join(&doc.path) } else { join_normal(&root.join(doc_dir), &path) };
    // The checkout may have another spelling, e.g. /tmp on macOS.
    let resolved = match std::fs::canonicalize(&full) {
        Ok(path) if path.starts_with(root) => path,
        Ok(_) => {
            errors.push(format!("{}: link {target} resolves outside the checkout", doc.path));
            return;
        }
        Err(e) => {
            errors.push(format!("{}: cannot resolve link {target}: {e}", doc.path));
            return;
        }
    };
    if anchored && !anchor.is_empty() && full.to_string_lossy().ends_with(".md") {
        if !cache.contains_key(&full) {
            let text = read_doc(&resolved);
            cache.insert(full.clone(), anchors(p, &strip_fences(p, &text)));
        }
        let decoded = unquote(anchor);
        if !cache.get(&full).is_some_and(|found| found.contains(&decoded)) {
            errors.push(format!(
                "{}: links to {target}, and {} has no anchor #{anchor}",
                doc.path,
                rel(root, &full)
            ));
        }
    }
}

/// `git <args>` in the root, its output split at NULs; the script ends when git fails, as
/// `subprocess.run(check=True)` raised.
fn git_z(root: &Path, args: &[&str]) -> Vec<String> {
    checkout::git(root, args).unwrap_or_else(|e| fail(SAYS, &e))
        .split_terminator('\0').map(str::to_owned).collect()
}

fn tracked(root: &Path) -> Vec<String> {
    git_z(root, &["ls-files", "-z"])
}

fn entry_exists(path: &Path) -> bool {
    match std::fs::symlink_metadata(path) {
        Ok(_) => true,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(e) => fail(SAYS, &format!("{}: {e}", path.display())),
    }
}

/// Every .py file in the tree that git does not ignore, tracked or not (including dangling symlinks).
fn python_files(root: &Path) -> Vec<String> {
    let found = git_z(root, &["ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.py"]);
    let found: BTreeSet<String> = found
        .into_iter()
        .filter(|it| entry_exists(&root.join(it)))
        .collect();
    found.into_iter().collect()
}

fn allowed(text: &str) -> Vec<String> {
    text.split('\n')
        .filter(|line| !line.trim().is_empty() && !line.starts_with('#'))
        .map(|line| line.trim().to_owned())
        .collect()
}

/// Hard zero-Python check (Rule 101): refuse any `.py` file in the tree and refuse re-adding the
/// retired legacy `tools/python-allowed.txt` allowlist.
fn python_problems(files: &[String], has_legacy_allowlist: bool) -> Vec<String> {
    let mut errors: Vec<String> = files
        .iter()
        .map(|path| {
            format!(
                "{path}: Python is banned (Rule 101): write it as a Rust script in scripts/src/bin/ \
                 (docs/plan/design/scripts.md)"
            )
        })
        .collect();
    if has_legacy_allowlist {
        errors.push(
            "tools/python-allowed.txt: legacy Python allowlist was retired at 0 .py files; delete it"
                .to_owned(),
        );
    }
    errors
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

fn has_legacy_python_allowlist(root: &Path) -> bool {
    entry_exists(&root.join("tools").join("python-allowed.txt"))
}

/// Active `(old_path, new_path)` keys from `tools/switches.txt` (non-comment TAB-separated rows).
fn active_switches(text: &str) -> BTreeSet<(String, String)> {
    text.split('\n')
        .filter_map(|line| {
            let line = line.trim_end_matches('\r');
            if line.trim().is_empty() || line.starts_with('#') {
                return None;
            }
            let mut cols = line.split('\t');
            let old = cols.next()?.trim().trim_end_matches('/');
            let new = cols.next()?.trim().trim_end_matches('/');
            if old.is_empty() || new.is_empty() {
                return None;
            }
            Some((old.to_owned(), new.to_owned()))
        })
        .collect()
}

fn switches_now(root: &Path) -> BTreeSet<(String, String)> {
    active_switches(&std::fs::read_to_string(root.join(SWITCHES_FILE)).unwrap_or_else(|e| fail(SAYS, &format!("{SWITCHES_FILE}: {e}"))))
}

/// Each `switches:` entry on a plan doc that is no longer active in `tools/switches.txt`.
fn switches_problems(doc: &Doc, front: &Front, active: &BTreeSet<(String, String)>) -> Vec<String> {
    if front.status != "plan" {
        return Vec::new();
    }
    front
        .switches
        .iter()
        .filter(|pair| !active.contains(*pair))
        .map(|(old, new)| {
            format!(
                "{}: `switches` lists `{old} -> {new}`, which is not in {SWITCHES_FILE}: switch landed; update plan",
                doc.path
            )
        })
        .collect()
}

fn plan_ratchet_now(root: &Path) -> Vec<String> {
    allowed(&std::fs::read_to_string(root.join(PLAN_RATCHET)).unwrap_or_else(|e| fail(SAYS, &format!("{PLAN_RATCHET}: {e}"))))
}

/// Shrinking ratchet for legacy `status: plan` docs without `phase:`.
fn plan_ratchet_problems(docs: &[Doc], listed: &[String]) -> Vec<String> {
    let all_paths: BTreeSet<&str> = docs.iter().map(|doc| doc.path.as_str()).collect();
    let mut plans_without_phase: BTreeSet<&str> = BTreeSet::new();
    let mut plans_with_phase: BTreeSet<&str> = BTreeSet::new();
    for doc in docs {
        let Some(front) = &doc.front else { continue };
        if front.status == "plan" {
            if front.phase.is_some() {
                plans_with_phase.insert(doc.path.as_str());
            } else {
                plans_without_phase.insert(doc.path.as_str());
            }
        }
    }
    let listed_set: BTreeSet<&str> = listed.iter().map(String::as_str).collect();
    let mut errors = Vec::new();
    for path in &plans_without_phase {
        if !listed_set.contains(path) {
            errors.push(format!(
                "{path}: a plan doc must declare `phase: unstarted | partial | unwired` (not in {PLAN_RATCHET}, which only shrinks)"
            ));
        }
    }
    for path in listed {
        if plans_with_phase.contains(path.as_str()) {
            errors.push(format!("{PLAN_RATCHET}: {path} now declares `phase`: remove from `{PLAN_RATCHET}`"));
        } else if !all_paths.contains(path.as_str()) {
            errors.push(format!("{PLAN_RATCHET}: {path} no longer exists: remove from `{PLAN_RATCHET}`"));
        } else if !plans_without_phase.contains(path.as_str()) {
            errors.push(format!(
                "{PLAN_RATCHET}: {path} is no longer a plan without `phase`: remove from `{PLAN_RATCHET}`"
            ));
        }
    }
    let sorted: Vec<&String> = listed.iter().collect::<BTreeSet<_>>().into_iter().collect();
    if errors.is_empty() && listed.iter().collect::<Vec<_>>() != sorted {
        errors.push(format!(
            "{PLAN_RATCHET}: not sorted, or a path twice: run `blaze run -q -p scripts --bin docs -- write`"
        ));
    }
    errors
}

/// The ratchet `write` leaves: entries still naming a `status: plan` doc without `phase:`.
fn plan_ratchet_after(docs: &[Doc], listed: &[String]) -> String {
    let plans_without_phase: BTreeSet<&str> = docs
        .iter()
        .filter(|doc| doc.front.as_ref().is_some_and(|f| f.status == "plan" && f.phase.is_none()))
        .map(|doc| doc.path.as_str())
        .collect();
    let kept: BTreeSet<&String> = listed.iter().filter(|path| plans_without_phase.contains(path.as_str())).collect();
    let mut out = PLAN_RATCHET_HEAD.to_owned();
    for path in kept {
        out.push_str(path);
        out.push('\n');
    }
    out
}

/// Whether `path` is a source file of blaze itself whose settings a person sets: under crates/
/// or harness/, and not a test, a bench, an example, a build script or a frontend case (a
/// program blaze builds, whose variables are its own).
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
    let code = text.split_once("\n#[cfg(test)]").map_or(text, |(code, _)| code);
    p.settings(code, true)
}

/// Each setting read in code (with the first file that reads it) that no doc names.
fn undocumented(read: &BTreeMap<String, String>, documented: &BTreeSet<&str>) -> Vec<String> {
    read.iter()
        .filter(|(name, _)| !documented.contains(name.as_str()))
        .map(|(name, path)| format!("{path}: reads {name}, which no doc under docs/ names"))
        .collect()
}

fn check(root: &Path, p: &Patterns) -> (Vec<String>, usize) {
    let (docs, mut errors) = load(root, p);
    // Fail if the root is wrong or docs/ is empty. Otherwise the check could pass
    // without examining a single document.
    if docs.is_empty() {
        errors.push(format!("{}: no doc was found under docs/: nothing was checked", root.display()));
    }
    errors.extend(python_problems(&python_files(root), has_legacy_python_allowlist(root)));
    errors.extend(plan_ratchet_problems(&docs, &plan_ratchet_now(root)));
    let active = switches_now(root);
    let mut settings: BTreeSet<String> = BTreeSet::new();
    let mut read: BTreeMap<String, String> = BTreeMap::new();
    for path in tracked(root) {
        if NOT_OURS.iter().any(|ours| path.starts_with(ours)) {
            continue;
        }
        let markdown = path.ends_with(".md");
        // A tracked symlink can point at a directory (e.g. .claude/skills).
        let full = root.join(&path);
        if full.is_symlink() && full.is_dir() {
            continue;
        }
        let full = match std::fs::canonicalize(&full) {
            Ok(full) if full.starts_with(root) => full,
            Ok(_) => fail(SAYS, &format!("{path}: tracked path resolves outside the checkout")),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => fail(SAYS, &format!("{path}: {e}")),
        };
        match std::fs::metadata(&full) {
            Ok(meta) if meta.is_file() => {}
            Ok(_) => fail(SAYS, &format!("{path}: expected a regular tracked file")),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => fail(SAYS, &format!("{path}: {e}")),
        }
        let text = match std::fs::read_to_string(&full) {
            Ok(text) => blaze_script::universal_newlines(text),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) if e.kind() == std::io::ErrorKind::InvalidData && !markdown && !own_source(&path) => continue,
            Err(e) => fail(SAYS, &format!("{path}: {e}")),
        };
        if !markdown && text.contains("BLAZE_") {
            settings.extend(p.settings(&text, false).into_iter().map(str::to_owned));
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
                if !target_exists(&root.join(named)) {
                    errors.push(format!("{path}:{}: names {named}, which does not exist", n + 1));
                }
            }
        }
    }
    // Any doc, of any status, documents a setting, fenced examples too (`body` has its fences
    // blanked, so each doc is read whole): a plan names the ones it adds.
    let whole: Vec<String> = docs.iter().map(|doc| {
        read_doc(&root.join(&doc.path))
    }).collect();
    let documented: BTreeSet<&str> = whole.iter().flat_map(|text| p.settings(text, false)).collect();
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
        errors.extend(missing_paths(p, doc, front, &|named: &str| target_exists(&root.join(named))));
        errors.extend(switches_problems(doc, front, &active));
        if status != "current" {
            continue;
        }
        errors.extend(duplicate_rows(&doc.path, &doc.body));
        let prose = p.inline_link.replace_all(&doc.body, "");
        let named: BTreeSet<&str> = p.settings(&prose, false).into_iter().collect();
        for name in named {
            if !settings.contains(name) {
                errors.push(format!("{}: names {name}, which no code reads", doc.path));
            }
        }
    }
    if errors.is_empty() && read_doc(&root.join("docs").join("README.md")) != index(&docs)
    {
        errors.push("docs/README.md is stale: run `blaze run -q -p scripts --bin docs -- write` and commit it".to_owned());
    }
    (errors, docs.len())
}

fn index(docs: &[Doc]) -> String {
    fn line(doc: &Doc, front: &Front) -> String {
        let phase = match &front.phase {
            Some(phase) if front.status == "plan" => format!(" [{phase}]"),
            Some(_) | None => String::new(),
        };
        let when = match (front.status.as_str(), &front.date) {
            ("current", _) | (_, None) => String::new(),
            (_, Some(date)) => format!(" ({date})"),
        };
        let path = doc.path.strip_prefix("docs/").unwrap_or(&doc.path);
        format!("- [{path}]({path}){phase}{when}: {}", front.summary)
    }
    fn group(docs: &[Doc], status: &str, title: &str, intro: &str) -> Vec<String> {
        let mut chosen: Vec<(&Doc, &Front)> = docs
            .iter()
            // docs/philosophy/README.md lists the articles.
            .filter(|doc| status == "current" || !doc.path.starts_with(ARTICLES))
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
    if let Err(e) = atomic::write(path, text.as_bytes()) {
        fail(SAYS, &format!("{} is not written: {e}", path.display()));
    }
}

fn selftest(p: &Patterns) {
    let expect = |holds: bool, what: &str| blaze_script::expect(SAYS, holds, what);
    let paths = |names: &[&str]| -> Vec<String> { names.iter().map(|it| (*it).to_owned()).collect() };
    // Hard zero-Python enforcement (Rule 101).
    expect(python_problems(&[], false).is_empty(), "zero Python and no allowlist hold");
    let added = python_problems(&paths(&["new.py"]), false);
    expect(
        matches!(added.as_slice(), [message] if message.starts_with("new.py: Python is banned")),
        "any Python file is refused, by name",
    );
    let legacy = python_problems(&[], true);
    expect(
        matches!(legacy.as_slice(), [message] if message.starts_with("tools/python-allowed.txt:")),
        "retired python allowlist is refused",
    );
    expect(
        allowed("# comment\n a.md \n# b.md\n") == paths(&["a.md"]),
        "comments and blank lines are not paths",
    );
    // The patterns Python wrote with a lookaround or a backreference, one case each way.
    expect(
        p.settings("BLAZE_HOME, BLAZE_X_ (BLAZE_A_B) BLAZE_*, BLAZE_FOO* xBLAZE_NO BLAZE_lower", false)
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
            && !own_source("harness/frontend/cases/c/main.rs")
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
    let targets = anchors(p, "# One\n\n## Two words ##\n<a id=\"Three\"></a>\n<a name=\"four\"></a>\n");
    expect(
        targets.contains("one") && targets.contains("Two-Words") && targets.contains("two-words"),
        "heading fragments match regardless of case",
    );
    expect(
        targets.contains("Three") && !targets.contains("three") && targets.contains("four") && !targets.contains("Four"),
        "HTML anchor IDs and names match exactly",
    );
    expect(
        !anchors(p, "<a id=\"foo\"></a>").contains("Foo"),
        "a lowercase HTML ID does not accept a mixed-case fragment",
    );
    expect(
        anchors(p, "# A\n# A-1\n# A\n# A-1\n").contains("a-2"),
        "numbered headings skip occupied anchors",
    );
    expect(
        links(p, "[a](b.md#c) ![i](<d e.png> \"t\") [n [m]](f.md)\n[r]: g.md\n[s]: <h i.md>\n")
            == ["b.md#c", "d e.png", "f.md", "g.md", "h i.md"],
        "inline, image and reference links are found",
    );
    expect(
        links(p, "[x](missing<file.md) [y](<open.md)\n[r]: other<file.md\n[s]: close.md>\n")
            == ["missing<file.md", "<open.md", "other<file.md", "close.md>"],
        "bare link destinations retain unmatched angle brackets",
    );
    expect(unquote("a%20b%C3%A9%zz") == "a b\u{e9}%zz", "a link's path is unquoted");
    expect(
        join_normal(Path::new("/r/docs/plan"), "../a/./b.md") == Path::new("/r/docs/a/b.md")
            && join_normal(Path::new("./docs"), "../../../x.md") == Path::new("../../x.md")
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
                    phase: None,
                    built: Vec::new(),
                    unbuilt: Vec::new(),
                    switches: Vec::new(),
                }),
        "front matter is read, and the body's first line counted",
    );
    // An article's five fields go together, on a record in docs/philosophy/ alone.
    let mut errors = Vec::new();
    let article = "---\nstatus: record\nsummary: s\ndate: 2026-12-23\nurl: https://a.b/c\nauthor: A B\nyear: 2020\n";
    parse_front(p, "docs/philosophy/a.md", &format!("{article}principles: [1, 5]\nstance: partly\n---\n"), &mut errors);
    parse_front(p, "docs/philosophy/README.md", "---\nstatus: current\nsummary: s\n---\n", &mut errors);
    expect(errors.is_empty(), "an article's fields and the list of articles hold");
    parse_front(p, "docs/philosophy/a.md", &format!("{article}stance: maybe\n---\n"), &mut errors);
    parse_front(p, "docs/philosophy/a.md", &format!("{article}principles: [5, 5]\nstance: agree\n---\n"), &mut errors);
    parse_front(p, "d.md", "---\nstatus: current\nsummary: s\nyear: 2020\n---\n", &mut errors);
    expect(
        errors
            == [
                "docs/philosophy/a.md: an article needs `principles`",
                "docs/philosophy/a.md: stance `maybe` is not one of agree, partly, disagree",
                "docs/philosophy/a.md: `principles` is a list of sections of docs/philosophy.md, each once, `[1, 5]`, not '[5, 5]'",
                "d.md: `year` goes with a record in docs/philosophy/, and only there",
            ],
        "a missing, wrong or misplaced article field is refused",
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
    let (doc, front) = doc_of(&format!("{plan}---\n`crates/a/src/lib.rs` and `harness/next.py`\n\n```\n`crates/gone`\n```\n"));
    expect(
        missing_paths(p, &doc, &front, &exists).is_empty(),
        "a plan's existing path holds, non-plan-root paths outside Today and fenced code are not checked",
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
    let (doc, front) = doc_of(&format!(
        "{plan}unbuilt: [crates/next, tools/later.txt, scripts/todo.rs, pins/p, library/l, agents/a/]\n---\n\
         `crates/next/src/x.rs`, `tools/later.txt`, `scripts/todo.rs`, `pins/p`, `library/l`, `agents/a`\n"
    ));
    expect(
        front.unbuilt == ["crates/next", "tools/later.txt", "scripts/todo.rs", "pins/p", "library/l", "agents/a"]
            && missing_paths(p, &doc, &front, &exists).is_empty(),
        "a path listed under `unbuilt` across any plan root, or below one, holds",
    );
    let (doc, front) = doc_of(&format!("{plan}unbuilt: [crates/a, crates/never]\n---\n`crates/a`\n"));
    expect(
        missing_paths(p, &doc, &front, &exists)
            == [
                "d.md: `unbuilt` lists `crates/a`, which exists: move to `built` or promote doc",
                "d.md: `unbuilt` lists `crates/never`, which the doc does not name: take it out of the list",
            ],
        "an `unbuilt` entry that exists, or that the doc does not name, is refused",
    );
    let (doc, front) = doc_of("---\nstatus: record\nsummary: s\ndate: 2026-11-01\n---\n`crates/gone`\n");
    expect(missing_paths(p, &doc, &front, &exists).is_empty(), "a record's paths are not checked");
    let mut errors = Vec::new();
    parse_front(p, "d.md", "---\nstatus: current\nsummary: s\nunbuilt: crates/x\n---\n", &mut errors);
    parse_front(p, "d.md", "---\nstatus: current\nsummary: s\nunbuilt: [crates/x, foo/y, crates/x]\n---\n", &mut errors);
    expect(
        errors
            == [
                "d.md: `unbuilt` is a list, `[crates/x, crates/y]`, not 'crates/x'",
                "d.md: `unbuilt` goes with status plan, and only with it: a current doc names no path still to come",
                "d.md: `unbuilt` lists 'foo/y', which is not a repo path under `compiler/`, `crates/`, `scripts/`, `scripts-release/`, `tools/`, `pins/`, `library/`, `agents/`",
                "d.md: `unbuilt` lists `crates/x` twice",
                "d.md: `unbuilt` goes with status plan, and only with it: a current doc names no path still to come",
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
    let mut errors = Vec::new();
    let (front, _, _) =
        parse_front(p, "d.md", "---\nstatus: current\nsummary: \"a: b, \\\"c\\\" and `d`\"\n---\n", &mut errors);
    expect(
        errors.is_empty() && front.is_some_and(|f| f.summary == "a: b, \"c\" and `d`"),
        "a double-quoted value is read without its quotes and escapes",
    );
    let mut errors = Vec::new();
    parse_front(p, "d.md", "---\nstatus: current\nsummary: blaze: fast\n---\n", &mut errors);
    expect(
        matches!(errors.as_slice(), [first, _]
            if first.starts_with("d.md:3: `summary` holds `: `, ` #` or a leading YAML indicator")),
        "a plain value YAML would misread is refused, naming the line",
    );
    let mut errors = Vec::new();
    parse_front(p, "d.md", "---\nstatus: current\nsummary: `x` is y\n---\n", &mut errors);
    expect(errors.len() == 2, "a plain value opening with a YAML indicator is refused");
    for blank in ["\"\"", "\"  \""] {
        let mut errors = Vec::new();
        parse_front(p, "d.md", &format!("---\nstatus: current\nsummary: {blank}\n---\n"), &mut errors);
        expect(matches!(errors.as_slice(), [first, _] if first.ends_with("empty value for summary")), "a quoted summary needs text");
    }
    for plain in ["- a list", "? a key", "-", "ends with:"] {
        let mut errors = Vec::new();
        parse_front(p, "d.md", &format!("---\nstatus: current\nsummary: {plain}\n---\n"), &mut errors);
        expect(errors.len() == 2, "a plain value YAML reads as a list item, a key or a mapping is refused");
    }
    for plain in ["-dash", "?query", "a:b"] {
        let mut errors = Vec::new();
        parse_front(p, "d.md", &format!("---\nstatus: current\nsummary: {plain}\n---\n"), &mut errors);
        expect(errors.is_empty(), "`-`, `?` and `:` with no space after are plain text");
    }
    // Strict Today vs. Unbuilt plan enforcement: planted violations and controls.
    let mut errors = Vec::new();
    parse_front(p, "d.md", &format!("{plan}phase: complete\nbuilt: [crates/a]\n---\n"), &mut errors);
    expect(
        matches!(errors.as_slice(), [message] if message.contains("promote to `status: current` or delete under Rule 49")),
        "phase: complete is refused with promote-or-delete guidance",
    );
    let mut errors = Vec::new();
    parse_front(p, "d.md", &format!("{plan}phase: partial\n---\n"), &mut errors);
    parse_front(p, "d.md", &format!("{plan}phase: partial\nbuilt: []\n---\n"), &mut errors);
    parse_front(p, "d.md", &format!("{plan}phase: unstarted\nbuilt: [crates/a]\n---\n"), &mut errors);
    expect(
        matches!(errors.as_slice(), [first, second, third]
            if first.contains("requires a non-empty `built: [...]` list")
                && second.contains("requires a non-empty `built: [...]` list")
                && third.contains("must not list `built` paths")),
        "phase: partial with empty/absent built and phase: unstarted with built are refused",
    );
    let mut errors = Vec::new();
    parse_front(
        p,
        "d.md",
        "---\nstatus: current\nsummary: s\nphase: partial\nbuilt: [crates/a]\nswitches: [crates/a -> crates/b]\n---\n",
        &mut errors,
    );
    expect(
        matches!(errors.as_slice(), [first, second, third]
            if first.contains("`phase` goes with status plan")
                && second.contains("`built` goes with status plan")
                && third.contains("`switches` goes with status plan")),
        "phase, built and switches are refused on non-plan docs",
    );
    let (doc, front) = doc_of(&format!("{plan}phase: partial\nbuilt: [crates/missing, crates/a]\n---\n## Today\n- Built: `crates/a`\n"));
    let built_errs = missing_paths(p, &doc, &front, &exists);
    expect(
        matches!(built_errs.as_slice(), [message] if message.contains("`built` lists `crates/missing`, which does not exist")),
        "a `built` path missing on disk is refused",
    );
    let (doc, front) = doc_of(&format!("{plan}phase: partial\nbuilt: [crates/a]\n---\n## Today\nno path here\n"));
    let unnamed_built = missing_paths(p, &doc, &front, &exists);
    expect(
        matches!(unnamed_built.as_slice(), [message] if message.contains("`built` lists `crates/a`, which the doc does not name")),
        "a `built` path not named in the doc body is refused",
    );
    let (doc, front) = doc_of(&format!("{plan}phase: partial\nbuilt: [crates/a]\n---\n## One\n## Two\n## Today\n`crates/a`\n"));
    let late_today = missing_paths(p, &doc, &front, &exists);
    expect(
        matches!(late_today.as_slice(), [message] if message.contains("within the first 2 `## ` headings")),
        "phase: partial with missing or too-late `## Today` / `## Where it stands` is refused",
    );
    let (doc, front) = doc_of(&format!(
        "{plan}phase: partial\nbuilt: [crates/a]\nunbuilt: [crates/next]\n---\n## Why\nintro\n## Where it stands\n\
         - Built: `crates/a/src/lib.rs`\n- **Not built:** `crates/next`\n"
    ));
    expect(
        missing_paths(p, &doc, &front, &exists).is_empty(),
        "phase: partial with `## Where it stands` as 2nd heading and unbuilt path inside `Not built:` holds",
    );
    let (doc, front) = doc_of(&format!(
        "{plan}phase: partial\nbuilt: [crates/a]\nunbuilt: [crates/next]\n---\n## Today\n\
         - Built: `crates/a` and `crates/next`\n"
    ));
    let today_leak = missing_paths(p, &doc, &front, &exists);
    expect(
        today_leak.iter().any(|e| e.contains("`## Today` / `## Where it stands` names `crates/next`, which does not exist")),
        "a non-existent path in `## Today` outside a `Not built:` bullet is refused even if listed in `unbuilt`",
    );
    let active = active_switches("# comment\ncrates/old\tcrates/new\tD1\treason\n");
    let (doc, front) = doc_of(&format!(
        "{plan}phase: unwired\nbuilt: [crates/a]\nswitches: [crates/old -> crates/new, crates/done -> crates/new]\n---\n## Today\n`crates/a`\n"
    ));
    let sw_errs = switches_problems(&doc, &front, &active);
    expect(
        matches!(sw_errs.as_slice(), [message] if message.contains("switch landed; update plan")),
        "a landed switch not in tools/switches.txt is refused",
    );
    let legacy_path = format!("{d}/plan/design/legacy.md");
    let phased_path = format!("{d}/plan/design/phased.md");
    let new_path = format!("{d}/plan/design/new.md");
    let gone_path = format!("{d}/plan/design/gone.md");
    let legacy_doc = Doc {
        path: legacy_path.clone(),
        front: Some(Front {
            status: "plan".to_owned(),
            summary: "legacy".to_owned(),
            date: Some("2026-11-01".to_owned()),
            superseded_by: None,
            phase: None,
            built: Vec::new(),
            unbuilt: Vec::new(),
            switches: Vec::new(),
        }),
        body: String::new(),
        first_line: 1,
    };
    let phased_doc = Doc {
        path: phased_path.clone(),
        front: Some(Front {
            status: "plan".to_owned(),
            summary: "phased".to_owned(),
            date: Some("2026-11-27".to_owned()),
            superseded_by: None,
            phase: Some("partial".to_owned()),
            built: vec!["crates/a".to_owned()],
            unbuilt: Vec::new(),
            switches: Vec::new(),
        }),
        body: String::new(),
        first_line: 1,
    };
    let new_unphased = Doc {
        path: new_path.clone(),
        front: Some(Front {
            status: "plan".to_owned(),
            summary: "new".to_owned(),
            date: Some("2026-11-30".to_owned()),
            superseded_by: None,
            phase: None,
            built: Vec::new(),
            unbuilt: Vec::new(),
            switches: Vec::new(),
        }),
        body: String::new(),
        first_line: 1,
    };
    let docs_slice = [legacy_doc, phased_doc, new_unphased];
    let ratchet_errs = plan_ratchet_problems(
        &docs_slice,
        &[gone_path, legacy_path, phased_path],
    );
    expect(
        ratchet_errs.len() == 3
            && ratchet_errs.iter().any(|e| e.starts_with(&format!("{new_path}: a plan doc must declare `phase:")))
            && ratchet_errs.iter().any(|e| e.contains("phased.md now declares `phase`: remove from `tools/ratchets/plan-frontmatter.txt`"))
            && ratchet_errs.iter().any(|e| e.contains("gone.md no longer exists: remove from `tools/ratchets/plan-frontmatter.txt`")),
        "new unphased plan docs and stale ratchet entries are each refused",
    );
    let [legacy, phased, _] = docs_slice;
    let rendered = index(&[legacy, phased]);
    expect(
        rendered.contains("- [plan/design/phased.md](plan/design/phased.md) [partial] (2026-11-27): phased")
            && rendered.contains("- [plan/design/legacy.md](plan/design/legacy.md) (2026-11-01): legacy"),
        "index renders [phase] badges on plan docs that declare phase",
    );
    // A table's key: two rows with one key are refused.
    let gate = "| workflow | event | what |\n|---|---|---|\n| `blaze.yaml` (`gate`) | pull request | every test |\n";
    expect(duplicate_rows("d.md", gate).is_empty(), "a table whose rows have their own keys holds");
    let twice = format!("{gate}| `blaze.yaml` (`gate`) | pull request | only the tests reached |\n");
    let found = duplicate_rows("d.md", &twice);
    expect(
        matches!(found.as_slice(), [message] if message.starts_with("d.md: the table headed `workflow | event | what` has two rows whose first cells are ``blaze.yaml` (`gate`)` | `pull request`")),
        "two rows of a table with one key are refused, naming the table and the key",
    );
    println!("{SAYS} selftest: ok");
}

pub(crate) fn run_cli(args: &[String]) {
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    // The checkout root: current working directory (hermetic builds set virtual CARGO_MANIFEST_DIR=/workspace/scripts).
    let (checkout, _) = checkout::resolve(SAYS, ".", None);
    let checkout = std::fs::canonicalize(&checkout).unwrap_or_else(|e| fail(SAYS, &format!("{}: {e}", checkout.display())));
    let root = checkout.as_path();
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
            let mut errors = python_problems(&files, has_legacy_python_allowlist(root));
            if i64::try_from(files.len()).unwrap_or(i64::MAX) > most {
                errors.push(format!("{} Python files are left, more than {most}", files.len()));
            }
            end(errors);
        }
        ["selftest"] => selftest(&p),
        ["write"] => {
            // Serialize the scan and both publications so a stale writer cannot
            // restore a dropped plan or mix its index with another writer's list.
            let ratchet = root.join(PLAN_RATCHET);
            let dir = ratchet.parent().unwrap_or(root);
            let _guard = lock::directory(dir).unwrap_or_else(|e| fail(SAYS, &format!("locking {}: {e}", dir.display())));
            let (docs, errors) = load(root, &p);
            if !errors.is_empty() {
                eprintln!("{}", errors.join("\n"));
                std::process::exit(1);
            }
            if docs.is_empty() {
                fail(SAYS, "no docs found, refusing to overwrite the index and plan ratchet");
            }
            let kept_plans = plan_ratchet_after(&docs, &plan_ratchet_now(root));
            write_file(&root.join("docs").join("README.md"), &index(&docs));
            write_file(&ratchet, &kept_plans);
        }
        ["check"] => {
            let (errors, count) = check(root, &p);
            end(errors);
            println!("{SAYS}: {count} docs hold");
        }
        _ => fail(SAYS, "one subcommand: check, write, selftest, or python with its input"),
    }
}

fn main() {
    let args: Vec<String> = std::env::args_os().skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| fail(SAYS, &format!("non-UTF-8 argument {bad:?}"))))
        .collect();
    run_cli(&args);
}

#[cfg(test)]
mod tests {
    use super::{Patterns, cells, delimits, duplicate_rows, selftest};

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
