//! Pure `#![no_std]`, zero-unsafe, sans-IO structured CLI Help & Man-Page parser.
//!
//! Turns raw `--help` / `-h` / `help` / `man` output (`git --help`, `rg --help`,
//! `blaze --help`, `cargo --help`, GNU/clap/cobra/man pages) into a structured [`HelpDoc`]
//! with usage synopses, categorized subcommand/option sections, status/default badges,
//! runnable examples (parsed from `EXAMPLES:` or curated TLDR defaults), and footer notes.

use core::fmt;

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear, take_option};

use crate::help_parser::contains_ascii_ci;

/// Structured representation of a parsed CLI `--help` or `man` page.
pub struct HelpDoc<'a> {
    // The shell caches this document beyond the parser's allocation scope.
    alloc: Alloc<'a>,
    /// Root command / subcommand title (e.g. `"git"`, `"git switch"`, `"rg"`, `"blaze"`).
    pub command: String,
    /// Optional introductory summary paragraph above the sections.
    pub summary: Option<String>,
    /// Usage / synopsis lines (e.g. `["git [-v | --version] ... <command> [<args>]"]`).
    pub usage: Vec<String>,
    /// Categorized command / option / flag sections.
    pub sections: Vec<HelpSection>,
    /// Runnable practical examples (from tool output or curated TLDR examples).
    pub examples: Vec<HelpExample>,
    /// Trailing footer notes / references.
    pub notes: Vec<String>,
}

/// One categorized section of subcommands, options, or flags in a [`HelpDoc`].
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct HelpSection {
    pub title: String,
    /// Optional `(see also: <cmd>)` reference extracted from the section heading.
    pub see_also: Option<String>,
    pub items: Vec<HelpItem>,
}

/// One subcommand or flag row inside a [`HelpSection`].
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct HelpItem {
    /// Subcommand or flag syntax (e.g. `"switch"`, `"-C <path>"`, `"-p, --paginate"`).
    pub name: String,
    pub is_flag: bool,
    pub desc: String,
    /// Optional status/default pill badge (e.g. `"EXPERIMENTAL"`, `"default: auto"`).
    pub badge: Option<String>,
}

/// One runnable example command and its description.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct HelpExample {
    pub cmd: String,
    pub desc: String,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<HelpDoc<'static>>() == 152);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<HelpSection>() == 72);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<HelpItem>() == 80);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<HelpExample>() == 48);

impl Drop for HelpDoc<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.command, String::new()).drop_with(self.alloc);
        take_option(&mut self.summary).drop_with(self.alloc);
        replace_linear(&mut self.usage, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.sections, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.examples, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.notes, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

impl PartialEq for HelpDoc<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.command == other.command && self.summary == other.summary
            && self.usage == other.usage && self.sections == other.sections
            && self.examples == other.examples && self.notes == other.notes
    }
}

impl Eq for HelpDoc<'_> {}

impl fmt::Debug for HelpDoc<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        struct Lines<'s>(&'s [String]);
        impl fmt::Debug for Lines<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_list().entries(self.0.iter().map(String::as_str)).finish()
            }
        }
        f.debug_struct("HelpDoc")
            .field("command", &self.command.as_str())
            .field("summary", &self.summary.as_deref())
            .field("usage", &Lines(self.usage.as_slice()))
            .field("sections", &self.sections)
            .field("examples", &self.examples)
            .field("notes", &Lines(self.notes.as_slice()))
            .finish()
    }
}

impl fmt::Debug for HelpSection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HelpSection")
            .field("title", &self.title.as_str())
            .field("see_also", &self.see_also.as_deref())
            .field("items", &self.items)
            .finish()
    }
}

impl fmt::Debug for HelpItem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HelpItem")
            .field("name", &self.name.as_str())
            .field("is_flag", &self.is_flag)
            .field("desc", &self.desc.as_str())
            .field("badge", &self.badge.as_deref())
            .finish()
    }
}

impl fmt::Debug for HelpExample {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HelpExample")
            .field("cmd", &self.cmd.as_str())
            .field("desc", &self.desc.as_str())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for HelpSection {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.title.drop_with(alloc);
        self.see_also.drop_with(alloc);
        self.items.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for HelpItem {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.desc.drop_with(alloc);
        self.badge.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for HelpExample {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.cmd.drop_with(alloc);
        self.desc.drop_with(alloc);
    }
}

#[blaze::linear]
enum CleanLine<'s> {
    Borrowed(&'s str),
    Owned(String),
}

impl<'a> DropWith<Alloc<'a>> for CleanLine<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        if let Self::Owned(line) = self {
            line.drop_with(alloc);
        }
    }
}

impl CleanLine<'_> {
    fn as_str(&self) -> &str {
        match self {
            Self::Borrowed(s) => s,
            Self::Owned(s) => s.as_str(),
        }
    }
}

/// Strip ANSI CSI/OSC escape sequences so colored `--help` output parses cleanly.
fn strip_ansi_in<'s>(s: &'s str) -> CleanLine<'s> using alloc: Alloc<'_> {
    if !s.chars().any(char::is_control) {
        return CleanLine::Borrowed(s);
    }
    CleanLine::Owned(crate::help_parser::strip_ansi_and_overstrike_in(s))
}

fn starts_with_ascii_ci(haystack: &str, prefix: &str) -> bool {
    let h = haystack.as_bytes();
    let p = prefix.as_bytes();
    h.get(..p.len()).is_some_and(|head| head.eq_ignore_ascii_case(p))
}

/// True when `cmd_source` is a direct help/man invocation (not piped into another command).
pub fn is_help_invocation(cmd_source: &str) -> bool {
    let trimmed = cmd_source.trim();
    if trimmed.is_empty() || trimmed.contains(['|', '>', '<', '&', ';', '\n', '\r', '\0']) {
        return false;
    }
    let mut toks = trimmed.split_whitespace();
    let Some(first) = toks.next() else {
        return false;
    };
    if first == "man" || first == "tldr" {
        return toks.next().is_some();
    }
    let Some(second) = toks.next() else {
        return false;
    };
    if matches!(second, "help" | "--help" | "-h" | "-help") {
        return true;
    }
    toks.any(|t| matches!(t, "--help" | "-h" | "-help"))
}

/// Extract clean base command name from the user's invocation
/// (e.g. `"git switch --help"` -> `"git switch"`).
fn extract_command_name_in(cmd_source: &str, usage: &[String]) -> String using alloc: Alloc<'_> {
    let mut toks = cmd_source.split_whitespace();
    if let Some(first) = toks.next() {
        let mut out = String::new();
        let mut count = 0usize;
        let skip_first = matches!(first, "man" | "tldr");
        let mut push_part = |t: &str| -> bool {
            if matches!(t, "--help" | "-h" | "-help" | "help") {
                return true;
            }
            if t.starts_with('-') {
                return false;
            }
            if count > 0 {
                out.push(' ');
            }
            out.push_str(t);
            count += 1;
            count < 2
        };
        let mut keep_going = true;
        if !skip_first {
            keep_going = push_part(first);
        }
        if keep_going {
            for t in toks {
                if !push_part(t) {
                    break;
                }
            }
        }
        if count > 0 {
            return out;
        }
        out.free();
    }
    if let Some(word) = usage.first().and_then(|line| line.as_str().split_whitespace().next()) {
        return String::from_str(word);
    }
    String::from_str("command")
}

/// Split an indented two-column help row (`   clone      Clone a repo`, `  -v, --verbose  Desc`)
/// into `(name, description)`.
fn split_help_item_line(raw: &str) -> Option<(&str, &str)> {
    let trimmed = raw.trim_start();
    let indent = raw.len() - trimmed.len();
    if indent == 0 || trimmed.is_empty() {
        return None;
    }
    // Look for a tab or a run of >= 2 spaces separating the left item token from its description.
    let idx = trimmed.bytes().enumerate().position(|(i, b)| {
        b == b'\t' || (b == b' ' && trimmed.as_bytes().get(i + 1) == Some(&b' '))
    })?;
    let name = trimmed.get(..idx)?.trim();
    let desc = trimmed.get(idx..)?.trim();
    if name.is_empty() || desc.is_empty() || name.len() > 42 {
        return None;
    }
    // Reject ordinary indented prose sentences (e.g. wrapped continuation lines with double spaces).
    let is_flag = name.starts_with('-');
    if !is_flag {
        // Subcommands are 1-2 short tokens (e.g. `clone`, `add`, `worktree add`, `help [cmd]`).
        let word_count = name.split_whitespace().count();
        if word_count > 3 || name.ends_with('.') || name.ends_with(':') {
            return None;
        }
        let first_ch = name.chars().next()?;
        if !(first_ch.is_ascii_alphanumeric() || first_ch == '<' || first_ch == '[') {
            return None;
        }
    }
    Some((name, desc))
}

/// Extract optional `(see also: <cmd>)` suffix from a section heading (e.g. git's headings).
fn parse_section_heading(raw: &str) -> Option<(&str, Option<&str>)> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || raw.starts_with(' ') || raw.starts_with('\t') {
        return None;
    }
    if trimmed.len() > 86 {
        return None;
    }
    // Skip obvious footer/prose sentences (ends with period or starts with quote).
    if trimmed.ends_with('.') || trimmed.starts_with('\'') || trimmed.starts_with('"') {
        return None;
    }
    // Git-style `(see also: git help tutorial)` heading.
    if let Some((heading, suffix)) = trimmed.strip_suffix(')').and_then(|s| s.split_once("(see also:")) {
        let title = heading.trim().trim_end_matches(':');
        let see = suffix.trim();
        if !title.is_empty() {
            return Some((title, if see.is_empty() { None } else { Some(see) }));
        }
    }
    // Standard colon heading (`Commands:`, `Options:`, `Flags:`, `Arguments:`, `Examples:`).
    if let Some(stem) = trimmed.strip_suffix(':') {
        let s = stem.trim();
        let words = s.split_whitespace().count();
        if !s.is_empty() && words <= 6 {
            return Some((s, None));
        }
    }
    // ALL-CAPS man-page heading (`NAME`, `SYNOPSIS`, `OPTIONS`, `COMMANDS`, `EXAMPLES`).
    if trimmed.len() <= 32
        && trimmed.bytes().any(|b| b.is_ascii_uppercase())
        && trimmed
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b == b' ' || b == b'-' || b == b'/')
    {
        return Some((trimmed, None));
    }
    // Short unindented category line directly preceding indented items
    // (e.g. `grow, mark and tweak your common history`).
    if trimmed.split_whitespace().count() <= 9 && !trimmed.contains("  ") {
        return Some((trimmed, None));
    }
    None
}

/// Extract optional leading `EXPERIMENTAL:` / `DEPRECATED:` or trailing `[default: ...]` badge.
fn extract_item_badge(raw_desc: &str) -> (&str, Option<&str>) {
    let d = raw_desc.trim();
    for prefix in ["EXPERIMENTAL:", "DEPRECATED:", "BETA:", "UNSTABLE:"] {
        if let Some(rest) = d.strip_prefix(prefix) {
            return (rest.trim_start(), Some(prefix.trim_end_matches(':')));
        }
    }
    // A wrapped description may grow over many lines. Only the final 28
    // non-padding bytes can contain a valid badge, plus the opening '['.
    const MAX_BADGE: usize = 28;
    if let Some(body) = d.strip_suffix(']') {
        let body = body.trim_end();
        let start = body.len().saturating_sub(MAX_BADGE + 1);
        let Some(tail) = body.as_bytes().get(start..) else { return (d, None) };
        let Some(offset) = tail.windows(b"[default:".len()).rposition(|bytes| bytes == b"[default:") else {
            return (d, None);
        };
        let open = start + offset;
        let (Some(head), Some(value)) = (body.get(..open), body.get(open + 1..)) else {
            return (d, None);
        };
        let badge = value.trim();
        let clean = head.trim_end();
        if !clean.is_empty() {
            return (clean, Some(badge));
        }
    }
    (d, None)
}

/// Parse a CLI `--help` / `-h` / `man` output into a structured [`HelpDoc`] allocated in `alloc`.
/// Returns `None` if the text does not look like structured help output.
pub fn parse_help_doc_in<'a>(
    cmd_source: &str,
    raw_lines: &[&str],
    alloc: Alloc<'a>,
) -> Option<HelpDoc<'a>> {
    with alloc = alloc { parse_help_doc(cmd_source, raw_lines) }
}

fn last_mut<T>(#[blaze::consumes] items: &mut Vec<T>) -> Option<&mut T> {
    items.get_mut_at(items.len().checked_sub(1)?)
}

fn parse_help_doc<'a>(cmd_source: &str, raw_lines: &[&str]) -> Option<HelpDoc<'a>> using alloc: Alloc<'a> {
    if raw_lines.len() < 4 {
        return None;
    }
    let explicit_help = is_help_invocation(cmd_source);
    let mut clean_lines = LinearGuard::new(Vec::<CleanLine<'_>>::with_capacity(raw_lines.len().min(1024)), move |v| {
        v.drop_with_alloc_elems(alloc);
    });
    for &line in raw_lines {
        clean_lines.push(strip_ansi_in(line));
    }

    let mut doc = HelpDoc {
        alloc,
        command: String::new(),
        usage: Vec::new(),
        summary: None,
        sections: Vec::new(),
        examples: Vec::new(),
        notes: Vec::new(),
    };
    let HelpDoc { usage, summary, sections, examples, notes, .. } = &mut doc;
    let mut in_usage = false;
    let mut in_examples = false;
    let mut pending_example_desc: Option<&str> = None;

    for (i, line) in clean_lines.iter().enumerate() {
        let raw = line.as_str();
        let trimmed = raw.trim();

        if trimmed.is_empty() {
            in_usage = false;
            continue;
        }

        // 1. Usage / Synopsis block (`usage: git ...` / `Usage: rg ...` / `USAGE:`).
        if !raw.starts_with(' ')
            && (starts_with_ascii_ci(trimmed, "usage:")
                || trimmed.eq_ignore_ascii_case("synopsis")
                || trimmed.eq_ignore_ascii_case("synopsis:"))
        {
            in_usage = true;
            in_examples = false;
            if let Some((_, rest)) = trimmed.split_once(':') {
                let r = rest.trim();
                if !r.is_empty() {
                    usage.push(String::from_str(r));
                }
            }
            continue;
        }
        if in_usage && (raw.starts_with(' ') || raw.starts_with('\t')) {
            usage.push(String::from_str(trimmed));
            continue;
        }
        in_usage = false;

        // 2. Indented `EXAMPLES` section parsing.
        if in_examples && (raw.starts_with(' ') || raw.starts_with('\t')) {
            if let Some(comment) = trimmed.strip_prefix('#') {
                pending_example_desc = Some(comment.trim());
            } else if let Some((cmd_part, desc_part)) = split_help_item_line(raw) {
                examples.push(HelpExample {
                    cmd: String::from_str(cmd_part.trim_start_matches("$ ")),
                    desc: String::from_str(desc_part),
                });
            } else if let Some(cmd_s) = trimmed
                .strip_prefix("$ ")
                .or_else(|| trimmed.strip_prefix("> "))
            {
                examples.push(HelpExample {
                    cmd: String::from_str(cmd_s.trim()),
                    desc: String::from_str(pending_example_desc.take().unwrap_or("")),
                });
            } else if let Some(desc) = pending_example_desc.take() {
                examples.push(HelpExample {
                    cmd: String::from_str(trimmed),
                    desc: String::from_str(desc),
                });
            } else if let Some(last) = last_mut(examples).filter(|last| last.desc.is_empty()) {
                last.desc.push_str(trimmed);
            } else {
                examples.push(HelpExample {
                    cmd: String::from_str(trimmed),
                    desc: String::new(),
                });
            }
            continue;
        }

        // 3. Section headings (only treat unindented heading as a section if followed by indented
        //    rows or explicitly a known section header like `Options:` / `Commands:` / `Examples:`).
        if let Some((title, see_also)) = parse_section_heading(raw) {
            let next_nonempty = clean_lines.as_slice().get(i + 1..)?
                .iter()
                .find(|l| !l.as_str().trim().is_empty());
            if title.eq_ignore_ascii_case("examples") || title.eq_ignore_ascii_case("example") {
                in_examples = true;
                pending_example_desc = None;
                continue;
            }
            if let Some(next_line) = next_nonempty.filter(|line| line.as_str().starts_with([' ', '\t'])) {
                // Make sure the next indented line actually looks like a help item
                // (not an arbitrary indented quote).
                let next_str = next_line.as_str();
                if split_help_item_line(next_str).is_some()
                    || contains_ascii_ci(title, "command")
                    || contains_ascii_ci(title, "option")
                    || contains_ascii_ci(title, "flag")
                    || contains_ascii_ci(title, "argument")
                    || see_also.is_some()
                {
                    in_examples = false;
                    sections.push(HelpSection {
                        title: String::from_str(title),
                        see_also: see_also.map(|s| String::from_str(s)),
                        items: Vec::new(),
                    });
                    continue;
                }
            }
        }

        // 4. Indented item row (`   clone      Clone a repository...`) or wrapped continuation.
        if raw.starts_with(' ') || raw.starts_with('\t') {
            if let Some((name, raw_desc)) = split_help_item_line(raw) {
                let is_flag = name.starts_with('-');
                let (desc, badge) = extract_item_badge(raw_desc);
                if sections.is_empty() {
                    sections.push(HelpSection {
                        title: String::from_str(if is_flag { "Options" } else { "Commands" }),
                        see_also: None,
                        items: Vec::new(),
                    });
                }
                if let Some(sec) = last_mut(sections) {
                    sec.items.push(HelpItem {
                        name: String::from_str(name),
                        is_flag,
                        desc: String::from_str(desc),
                        badge: badge.map(|b| String::from_str(b)),
                    });
                }
                continue;
            }
            // Wrapped continuation of the previous item's description.
            if let Some(item) = last_mut(sections).and_then(|sec| last_mut(&mut sec.items)) {
                if !item.desc.is_empty() {
                    item.desc.push(' ');
                }
                item.desc.push_str(trimmed);
                if item.badge.is_none() {
                    let (clean_d, new_badge) = extract_item_badge(item.desc.as_str());
                    if let Some(b) = new_badge {
                        let badge_owned = String::from_str(b);
                        let clean_len = clean_d.len();
                        if item.desc.as_str().starts_with(clean_d) {
                            item.desc.truncate(clean_len);
                        } else {
                            let clean_owned = String::from_str(clean_d);
                            replace_linear(&mut item.desc, clean_owned).free();
                        }
                        replace_linear(&mut item.badge, Some(badge_owned)).drop_with(alloc);
                    }
                }
                continue;
            }
        }

        // 5. Unindented intro prose or trailing footer notes.
        in_examples = false;
        if sections.is_empty() {
            let summary = crate::fill_missing(summary, String::new);
            if !summary.is_empty() {
                summary.push(' ');
            }
            summary.push_str(trimmed);
        } else {
            // Join consecutive non-blank footer lines into clean paragraphs.
            let continuation = i.checked_sub(1)
                .and_then(|prev| clean_lines.as_slice().get(prev))
                .is_some_and(|line| !line.as_str().trim().is_empty())
                && !trimmed.starts_with('\'');
            if let Some(last_note) = last_mut(notes).filter(|_| continuation) {
                last_note.push(' ');
                last_note.push_str(trimmed);
            } else {
                notes.push(String::from_str(trimmed));
            }
        }
    }

    // Drop empty sections that captured no items.
    crate::help_parser::compact(sections, |_, section| !section.items.is_empty());
    let total_items: usize = sections.iter().map(|s| s.items.len()).sum();

    // Guard against false positives on ordinary stdout:
    // require either an explicit help invocation with structure, or a `usage:` header + >=3 items.
    if explicit_help {
        if total_items < 2 && usage.is_empty() {
            return None;
        }
    } else if usage.is_empty() || total_items < 3 {
        return None;
    }

    let command = extract_command_name_in(cmd_source, usage.as_slice());
    if examples.is_empty() {
        replace_linear(examples, curated_examples_for_in(command.as_str())).drop_with_alloc_elems(alloc);
    }
    replace_linear(&mut doc.command, command).free();
    Some(doc)
}

/// Curated practical TLDR-style examples for common CLIs when their `--help` omits an `EXAMPLES` block.
pub fn curated_examples_for_in(command: &str) -> Vec<HelpExample> using alloc: Alloc<'_> {
    let pairs: &[(&str, &str)] = match command {
        "git" => &[
            ("git status", "Inspect modified, staged, and untracked files"),
            ("git switch -c feat/topic", "Create and switch to a new branch"),
            ("git add -p", "Interactively stage specific hunks"),
            ("git commit -m \"message\"", "Record staged changes with a message"),
            ("git diff main...HEAD", "Compare current branch against main"),
            ("git log --oneline -n 15", "Compact recent commit history"),
        ],
        "git switch" => &[
            ("git switch main", "Switch to an existing branch"),
            ("git switch -c feat/new", "Create and switch to a new branch"),
            ("git switch -", "Jump back to the previous branch"),
        ],
        "git diff" => &[
            ("git diff", "Unstaged working tree changes"),
            ("git diff --staged", "Changes staged for the next commit"),
            ("git diff --stat main...HEAD", "Per-file churn summary vs main"),
        ],
        "git log" => &[
            ("git log --oneline -n 20", "Compact one-line commit list"),
            ("git log --graph --oneline --decorate -n 20", "Visual branch & merge graph"),
            ("git log -p -n 3", "Recent commits with full inline diffs"),
        ],
        "git rebase" => &[
            ("git rebase main", "Replay current branch commits onto main"),
            ("git rebase -i HEAD~4", "Interactively squash or reword last 4 commits"),
            ("git rebase --abort", "Cancel an in-progress rebase safely"),
        ],
        "git reset" => &[
            ("git reset --soft HEAD~1", "Undo last commit, keeping changes staged"),
            ("git reset HEAD <file>", "Unstage a file without losing edits"),
        ],
        "git stash" => &[
            ("git stash push -m \"wip\"", "Save uncommitted edits with a label"),
            ("git stash list", "List saved stashes"),
            ("git stash pop", "Re-apply and drop the latest stash"),
        ],
        "rg" | "ripgrep" => &[
            ("rg \"pattern\" src/", "Recursive regex search in src/"),
            ("rg -F \"literal\" -t rust", "Fixed-string search in Rust files only"),
            ("rg -l \"TODO\" -g \"!target\"", "List matching file paths, skipping target/"),
            ("rg -C 3 \"panic\"", "Show 3 lines of surrounding context"),
        ],
        "blaze" => &[
            ("blaze check", "Fast incremental typecheck & lint"),
            ("blaze test", "Build and run unit/integration tests"),
            ("blaze run -- --help", "Run default binary with arguments"),
            ("blaze check --fix", "Apply safe automatic lint fixes"),
        ],
        "cargo" => &[
            ("cargo check -p <crate>", "Fast compile check for one workspace crate"),
            ("cargo test -p <crate> -- <filter>", "Run matching tests in one crate"),
            ("cargo build --release", "Build optimized release artifacts"),
        ],
        "tar" => &[
            ("tar -czf archive.tar.gz dir/", "Create a gzip-compressed archive"),
            ("tar -xzf archive.tar.gz", "Extract a .tar.gz archive here"),
            ("tar -tf archive.tar.gz", "List contents without extracting"),
        ],
        "curl" => &[
            ("curl -fsSL https://example.com", "Fetch URL silently, following redirects"),
            ("curl -s https://api.example.com | from json", "Fetch JSON into structured table"),
            (
                "curl -X POST -H \"Content-Type: application/json\" -d '{}' <url>",
                "Send JSON POST request",
            ),
        ],
        "gh" => &[
            ("gh pr status", "Check status of your open pull requests"),
            ("gh pr create --fill", "Open a PR from current branch commits"),
            ("gh pr view --web", "Open current branch PR in browser"),
        ],
        "docker" => &[
            ("docker ps -a", "List running and stopped containers"),
            ("docker logs -f <container>", "Stream live logs from a container"),
            ("docker exec -it <container> sh", "Open an interactive shell inside container"),
        ],
        "fd" => &[
            ("fd -e rs", "Find all .rs files recursively"),
            ("fd \"test\" crates/", "Find files matching \"test\" under crates/"),
        ],
        "jq" => &[
            ("jq '.items[] | {name, id}' data.json", "Project selected fields from JSON array"),
            ("jq -r '.version' package.json", "Extract raw unquoted string field"),
        ],
        _ => &[],
    };
    let mut out = Vec::with_capacity(pairs.len());
    for &(cmd, desc) in pairs {
        out.push(HelpExample {
            cmd: String::from_str(cmd),
            desc: String::from_str(desc),
        });
    }
    out
}

/// Promote single-quoted CLI invocations like `'git help -a'` in footer notes into Markdown
/// inline `` `code` `` spans so they render as clickable chips.
pub fn promote_single_quoted_commands_in(text: &str, root_cmd: &str, alloc: Alloc<'_>) -> String {
    with alloc = alloc {
        let root = root_cmd.split_whitespace().next().unwrap_or(root_cmd);
        // Replacing single quotes with backticks preserves the byte length.
        let mut out = String::with_capacity(text.len().min(4096));
        let mut chars = text.chars();
        let mut prev_alnum = false;
        while let Some(ch) = chars.next() {
            if ch == '\'' && !prev_alnum {
                if let Some((inner, rest)) = chars.as_str().split_once('\'').filter(|(s, _)| (1..=48).contains(&s.len())) {
                    let matches_root = !root.is_empty()
                        && (inner == root
                            || inner
                                .strip_prefix(root)
                                .is_some_and(|rest| rest.starts_with(' ')));
                    if (matches_root || inner.starts_with('-')) && inner.split(' ').all(crate::literal_name) {
                        out.push('`');
                        out.push_str(inner);
                        out.push('`');
                        chars = rest.chars();
                        continue;
                    }
                }
            }
            out.push(ch);
            prev_alnum = ch.is_ascii_alphanumeric();
        }
        out
    }
}

/// Primary flag token to insert into composer when clicking a flag spec
/// (`"-p, --paginate"` -> `"--paginate"`, `"--color=<when>"` -> `"--color"`).
pub fn primary_flag_token(spec: &str) -> &str {
    for part in spec.split([',', '|']) {
        let tok = part.split_whitespace().next().unwrap_or("").trim();
        let name = crate::help_parser::split_inline_value(tok).0;
        if name.starts_with("--") && crate::literal_name(name) {
            return name;
        }
    }
    let tok = spec.split_whitespace()
        .next()
        .unwrap_or(spec)
        .trim_end_matches(',');
    let first = crate::help_parser::split_inline_value(tok).0;
    if first == "-?" || (first.starts_with('-') && crate::literal_name(first)) { first } else { "" }
}

#[cfg(test)]
mod tests {
    use blaze_own::DropWith;

    use super::{
        curated_examples_for_in, is_help_invocation, parse_help_doc_in, primary_flag_token,
        promote_single_quoted_commands_in,
    };
    use crate::test_support::must_some;

    #[test]
    fn recognizes_help_and_man_invocations() {
        assert!(is_help_invocation("git --help"));
        assert!(is_help_invocation("git -h"));
        assert!(is_help_invocation("git help switch"));
        assert!(is_help_invocation("git switch --help"));
        assert!(is_help_invocation("go -help"));
        assert!(is_help_invocation("man git"));
        assert!(is_help_invocation("tldr tar"));

        assert!(!is_help_invocation(""));
        assert!(!is_help_invocation("man"));
        assert!(!is_help_invocation("tldr"));
        assert!(!is_help_invocation("git status"));
        assert!(!is_help_invocation("git --help | head -n 5"));
        assert!(!is_help_invocation("git --help > out.txt"));
        assert!(!is_help_invocation("git --help; echo --help"));
        assert!(!is_help_invocation("git --help\nother"));
        assert!(crate::is_unsafe_to_exec_help("/usr/bin/ssh"));
        assert!(crate::is_unsafe_to_exec_help("./rm"));
    }

    #[test]
    fn parses_git_help_into_sections_badges_examples_and_notes() {
        let alloc = blaze_own::testing::heap().alloc();
        let sample = [
            "usage: git [-v | --version] [-h | --help] [-C <path>]",
            "           <command> [<args>]",
            "",
            "These are common Git commands used in various situations:",
            "",
            "start a working area (see also: git help tutorial)",
            "   clone      Clone a repository into a new directory",
            "   init       Create an empty Git repository",
            "",
            "grow, mark and tweak your common history",
            "   history    EXPERIMENTAL: Rewrite history",
            "   reset      Set `HEAD` or the index to a known state",
            "",
            "'git help -a' and 'git help -g' list available subcommands.",
        ];
        let doc = must_some(parse_help_doc_in("git --help", &sample, alloc));
        assert_eq!(doc.command.as_str(), "git");
        assert_eq!(
            doc.summary.as_deref(),
            Some("These are common Git commands used in various situations:")
        );
        assert_eq!(doc.usage.len(), 2);
        assert_eq!(doc.sections.len(), 2);
        assert_eq!(doc.sections[0].title.as_str(), "start a working area");
        assert_eq!(
            doc.sections[0].see_also.as_deref(),
            Some("git help tutorial")
        );
        assert_eq!(doc.sections[0].items.len(), 2);
        assert_eq!(doc.sections[0].items[0].name.as_str(), "clone");
        assert!(!doc.sections[0].items[0].is_flag);
        assert_eq!(
            doc.sections[1].items[0].badge.as_deref(),
            Some("EXPERIMENTAL")
        );
        assert_eq!(doc.sections[1].items[0].desc.as_str(), "Rewrite history");
        assert!(!doc.examples.is_empty(), "curated git examples attached");
        assert_eq!(doc.examples[0].cmd.as_str(), "git status");
        assert_eq!(doc.notes.len(), 1);
    }

    #[test]
    fn parses_clap_gnu_help_with_ansi_and_default_badges() {
        let alloc = blaze_own::testing::heap().alloc();
        let sample = [
            "\x1b[1mripgrep\x1b[0m — recursively search directories for a regex pattern",
            "",
            "\x1b[1;32mUsage:\x1b[0m rg [OPTIONS] PATTERN [PATH ...]",
            "",
            "\x1b[1;32mOptions:\x1b[0m",
            "  -i, --ignore-case       Case insensitive search",
            "      --color <WHEN>      Controls when to use color",
            "                          across output lines [default: auto]",
            "  -L, --follow            DEPRECATED: Follow symbolic links",
            "",
            "Commands:",
            "  search                  Run a search query",
            "  files                   List candidate files",
        ];
        let doc = must_some(parse_help_doc_in("rg --help", &sample, alloc));
        assert_eq!(doc.command.as_str(), "rg");
        assert_eq!(
            doc.summary.as_deref(),
            Some("ripgrep — recursively search directories for a regex pattern")
        );
        assert_eq!(doc.usage.len(), 1);
        assert_eq!(doc.usage[0].as_str(), "rg [OPTIONS] PATTERN [PATH ...]");
        assert_eq!(doc.sections.len(), 2);

        let opts = &doc.sections[0];
        assert_eq!(opts.title.as_str(), "Options");
        assert_eq!(opts.items.len(), 3);
        assert!(opts.items[0].is_flag);
        assert_eq!(opts.items[0].name.as_str(), "-i, --ignore-case");

        // Badge extracted from wrapped continuation line.
        assert_eq!(
            opts.items[1].desc.as_str(),
            "Controls when to use color across output lines"
        );
        assert_eq!(
            opts.items[1].badge.as_deref(),
            Some("default: auto")
        );

        // Leading DEPRECATED: badge stripped cleanly.
        assert_eq!(
            opts.items[2].badge.as_deref(),
            Some("DEPRECATED")
        );
        assert_eq!(opts.items[2].desc.as_str(), "Follow symbolic links");

        let cmds = &doc.sections[1];
        assert_eq!(cmds.title.as_str(), "Commands");
        assert_eq!(cmds.items.len(), 2);
        assert!(!cmds.items[0].is_flag);
        assert_eq!(cmds.items[0].name.as_str(), "search");
    }

    #[test]
    fn parses_explicit_examples_section_overriding_curated() {
        let alloc = blaze_own::testing::heap().alloc();
        let sample = [
            "Usage: mytool [OPTIONS] <INPUT>",
            "",
            "Options:",
            "  -v, --verbose      Enable verbose logging [default: false]",
            "  -o, --output FILE  Write output to FILE",
            "",
            "EXAMPLES:",
            "  # Run with verbose logging",
            "  $ mytool -v input.txt",
            "  mytool -o out.txt    Write result to out.txt",
            "  > mytool --check",
            "  Check syntax only",
        ];
        let doc = must_some(parse_help_doc_in("mytool --help", &sample, alloc));
        assert_eq!(doc.examples.len(), 3);
        assert_eq!(doc.examples[0].cmd.as_str(), "mytool -v input.txt");
        assert_eq!(doc.examples[0].desc.as_str(), "Run with verbose logging");
        assert_eq!(doc.examples[1].cmd.as_str(), "mytool -o out.txt");
        assert_eq!(doc.examples[1].desc.as_str(), "Write result to out.txt");
        assert_eq!(doc.examples[2].cmd.as_str(), "mytool --check");
        assert_eq!(doc.examples[2].desc.as_str(), "Check syntax only");
    }

    #[test]
    fn curated_examples_returns_entries_for_known_and_empty_for_unknown() {
        let alloc = blaze_own::testing::heap().alloc();
        let git_ex = with alloc = alloc { curated_examples_for_in("git") };
        assert!(git_ex.len() >= 4);
        assert_eq!(git_ex[0].cmd.as_str(), "git status");

        let sub_ex = with alloc = alloc { curated_examples_for_in("git switch") };
        assert_eq!(sub_ex.len(), 3);

        let unknown = with alloc = alloc { curated_examples_for_in("nonexistent-cli-xyz") };
        assert!(unknown.is_empty());
        unknown.drop_with_alloc_elems(alloc);
        sub_ex.drop_with_alloc_elems(alloc);
        git_ex.drop_with_alloc_elems(alloc);
    }

    #[test]
    fn promotes_single_quoted_commands_without_touching_contractions() {
        let alloc = blaze_own::testing::heap().alloc();
        let note = "Run 'git help -a' or 'git' with '-v'; don't touch 'other text' or it's fine.";
        let promoted = promote_single_quoted_commands_in(note, "git switch", alloc);
        assert_eq!(
            promoted.as_str(),
            "Run `git help -a` or `git` with `-v`; don't touch 'other text' or it's fine."
        );
        promoted.drop_with(alloc);
    }

    #[test]
    fn extracts_primary_flag_token_zero_alloc() {
        assert_eq!(primary_flag_token("-p, --paginate"), "--paginate");
        assert_eq!(primary_flag_token("-f | --force"), "--force");
        assert_eq!(primary_flag_token("--color=<when>"), "--color");
        assert_eq!(primary_flag_token("--color[=WHEN]"), "--color");
        assert_eq!(primary_flag_token("-o<FILE>"), "-o");
        assert_eq!(primary_flag_token("-c, --config=<path>"), "--config");
        assert_eq!(primary_flag_token("-C <path>"), "-C");
        assert_eq!(primary_flag_token("-v,"), "-v");
        assert_eq!(primary_flag_token(""), "");
        assert_eq!(primary_flag_token("--bad;echo"), "");
    }

    #[test]
    fn rejects_normal_non_help_output() {
        let alloc = blaze_own::testing::heap().alloc();
        let lines = ["hello world", "foo bar", "baz qux", "done"];
        assert!(parse_help_doc_in("echo hello", &lines, alloc).is_none());

        // Too few lines even with explicit --help.
        let short = ["usage: foo", "  -h  help"];
        assert!(parse_help_doc_in("foo --help", &short, alloc).is_none());

        // Non-help invocation with usage but fewer than 3 items is rejected.
        let sparse = [
            "usage: foo [OPTIONS]",
            "",
            "Options:",
            "  -a  Alpha",
            "  -b  Beta",
        ];
        assert!(parse_help_doc_in("foo", &sparse, alloc).is_none());
        // Explicit help invocation with the same text succeeds.
        assert!(parse_help_doc_in("foo --help", &sparse, alloc).is_some());
    }
}
