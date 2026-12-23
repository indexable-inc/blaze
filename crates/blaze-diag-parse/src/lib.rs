//! Pure `#![no_std]`, zero-unsafe, sans-IO inline-Markdown parser and universal compiler/CLI
//! diagnostic line classifier built on allocator capabilities.
//!
//! Covers:
//! - Parsing inline Markdown spans (`` `code` ``, ```` ``code`` ````, `**bold**`, `*italic*`,
//!   `[label](url)`) without panicking; unmatched delimiters stay literal text.
//! - Detecting source file paths and `file:line[:col]` references.
//! - Classifying uncolored compiler/linter/CLI diagnostic lines across `blaze check`, `rustc`,
//!   `clippy`, `rg`, `git`, panics, code frames, sub-notes (`= note:`, `= help:`, `fix:`), and
//!   summary lines.
//! - Detecting whether a batch of stdout lines contains structured diagnostics vs. plain output.
//! - Splitting optional trailing parenthetical source tags (e.g. `(engine_body_plan.rs)`).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

/// One inline Markdown token inside a diagnostic message.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub enum MdInline {
    Text(String),
    Code(String),
    Bold(String),
    Italic(String),
    Link { label: String, url: String },
}

impl<'a> DropWith<Alloc<'a>> for MdInline {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Text(s) | Self::Code(s) | Self::Bold(s) | Self::Italic(s) => s.drop_with(alloc),
            Self::Link { label, url } => {
                label.drop_with(alloc);
                url.drop_with(alloc);
            }
        }
    }
}

/// Parse inline Markdown (`` `code` ``, `**bold**`, `*italic*`, `[label](url)`).
/// Unmatched delimiters stay literal text. The guard owns the tokens and their strings.
pub fn parse_inline_markdown_in<'a>(
    input: &str,
) -> LinearGuard<Vec<MdInline>, impl FnOnce(Vec<MdInline>) + 'a> using alloc: Alloc<'a> {
    let mut out = LinearGuard::new(Vec::<MdInline>::new(), move |v| v.drop_with_alloc_elems(alloc));
    let bytes = input.as_bytes();
    let n = bytes.len();

    // Index backtick runs and links right-to-left. Many unmatched openers can
    // share a suffix, so repeatedly searching the suffix would be quadratic.
    let mut ticks = LinearGuard::new(Vec::<usize>::new(), move |v| v.drop_with(alloc));
    // Each candidate holds the opener, the tick width or link split, and the closer.
    let mut candidates = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    let mut link = None;
    let has_links = input.contains("](");
    let mut closes = LinearGuard::new(Vec::<usize>::new(), move |v| v.drop_with(alloc));
    let mut url_end = None;
    let mut chars = input.char_indices().rev().peekable();
    while let Some((i, ch)) = chars.next() {
        if ch == '`' {
            let mut start = i;
            while let Some((pos, _)) = chars.next_if(|&(_, c)| c == '`') {
                start = pos;
            }
            let Some(run) = bytes.get(start..=i) else { continue };
            let width = run.len();
            // A wider run cannot have a disjoint matching run.
            if width > n / 2 {
                continue;
            }
            if ticks.len() <= width {
                let Some(slots) = width.checked_add(1) else { continue };
                ticks.resize(slots, n);
            }
            if let Some(slot) = ticks.get_mut(width) {
                let end = core::mem::replace(slot, start);
                if end != n {
                    candidates.push((start, width, end));
                }
            }
        } else if has_links && ch == ')' {
            closes.push(i);
        } else if has_links && ch == '(' {
            // Match nested URL parentheses before the enclosing destination.
            url_end = closes.pop();
        } else if ch == ']' {
            link = url_end
                .filter(|&end| bytes.get(i..end).is_some_and(|s| s.starts_with(b"](") && s.len() > 2))
                .map(|end| (i, end));
        } else if ch == '[' {
            // Only the nearest opening bracket belongs to this label.
            if let Some((split, end)) = link.take() {
                if bytes.get(i..split).is_some_and(|s| s.len() > 1) {
                    candidates.push((i, split, end));
                }
            }
        } else if ch.is_whitespace() {
            closes.clear();
            if ch == '\n' || ch == '\r' {
                link = None;
            }
        }
    }

    let mut plain = 0;
    let mut i = 0;
    while i < n {
        let Some(&byte) = bytes.get(i) else { break };
        // Each delimiter is discarded at most once, including nested ones.
        while candidates.last().is_some_and(|&(start, _, _)| start < i) {
            let _ = candidates.pop();
        }
        let flush_plain = |out: &mut Vec<MdInline>| {
            out.reserve(2);
            if let Some(text) = input.get(plain..i).filter(|s| !s.is_empty()) {
                out.push(MdInline::Text(String::from_str(text)));
            }
        };
        if let Some(&(_, middle, end)) = candidates.last().filter(|&&(start, _, _)| start == i) {
            if byte == b'`' {
                let width = middle;
                let Some(start) = i.checked_add(width) else { break };
                let Some(after) = end.checked_add(width) else { break };
                let Some(code) = input
                    .get(start..end)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                else {
                    i = start;
                    continue;
                };
                flush_plain(&mut out);
                out.push(MdInline::Code(String::from_str(code)));
                i = after;
            } else if let (Some(label), Some(url)) =
                (input.get(i + 1..middle), input.get(middle..end).and_then(|s| s.strip_prefix("](")))
            {
                flush_plain(&mut out);
                let label = LinearGuard::new(String::from_str(label), move |s| s.drop_with(alloc));
                let url = String::from_str(url);
                out.push(MdInline::Link { label: LinearGuard::dismiss(label), url });
                if end >= n { break; }
                i = end + 1;
            } else {
                i += 1;
                continue;
            }
            plain = i;
            continue;
        }

        if byte == b'*' {
            let bold = bytes.get(i + 1) == Some(&b'*');
            let delimiter = if bold { "**" } else { "*" };
            let Some(start) = i.checked_add(delimiter.len()) else { break };
            if let Some((inner, rest)) = input
                .get(start..)
                .and_then(|rest| rest.split_once(delimiter))
                // A lone unmatched star must not steal the first star of
                // **bold**. A triple run can close italic and open bold.
                .filter(|(text, rest)| {
                    !text.is_empty() && (bold || !rest.starts_with('*') || rest.starts_with("**"))
                })
            {
                if !inner.starts_with(char::is_whitespace) && !inner.ends_with(char::is_whitespace) {
                    flush_plain(&mut out);
                    let text = String::from_str(inner);
                    out.push(if bold { MdInline::Bold(text) } else { MdInline::Italic(text) });
                    i = n.abs_diff(rest.len());
                    plain = i;
                    continue;
                }
            }
            i = start;
            continue;
        }

        // All delimiters are ASCII. Slice only at their boundaries.
        i += 1;
    }
    if let Some(text) = input.get(plain..).filter(|s| !s.is_empty()) {
        out.reserve(1);
        out.push(MdInline::Text(String::from_str(text)));
    }
    out
}

/// True when an inline code token looks like a source file path or `file:line:col` reference.
pub fn looks_like_file_path(s: &str) -> bool {
    let base = location_path(s).unwrap_or(s);
    is_source_path(base)
}

fn is_source_path(base: &str) -> bool {
    if base.contains("://") {
        return false;
    }
    if let Some((prefix, tail)) = base.rsplit_once(':') {
        // A malformed coordinate after a source extension must not turn
        // into part of the filename just because a directory is present.
        if has_source_extension(prefix)
            && !tail.contains('/')
            && !tail.contains('\\')
            && !has_source_extension(tail)
        {
            return false;
        }
    }
    if (base.contains('/') || base.contains('\\')) && base.len() >= 3 {
        return true;
    }
    has_source_extension(base)
}

fn has_source_extension(base: &str) -> bool {
    matches!(
        base.rsplit('.').next(),
        Some(
            "rs" | "toml"
                | "json"
                | "md"
                | "ts"
                | "tsx"
                | "js"
                | "py"
                | "c"
                | "h"
                | "sh"
                | "nix"
                | "lock"
        )
    ) && base.contains('.')
}

/// Visual severity category for a diagnostic callout card.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagSeverity {
    Error,
    Warning,
    Note,
    Help,
    /// Unstructured informational stderr on a zero-exit command (e.g. `git pull` ref updates).
    Info,
}

/// Parsed structure of one uncolored diagnostic output line (`stderr` or diagnostic `stdout`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClassifiedLine<'a> {
    Header {
        severity: DiagSeverity,
        badge: &'a str,
        /// Optional short fix/diagnostic id (e.g. `u7eys` in `blaze check` output).
        id: Option<&'a str>,
        /// Optional inline source location (e.g. `Cargo.toml:69:1`).
        location: Option<&'a str>,
        body: &'a str,
    },
    /// Indented `= note:`, `= help:`, `fix:`, `note:`, `help:` sub-annotation inside an existing card.
    SubNote {
        severity: DiagSeverity,
        badge: &'a str,
        body: &'a str,
    },
    /// Compiler source arrow `--> path/to/file.rs:42:10`.
    Location(&'a str),
    /// Compiler code frame line (`42 | let x = ...` or `   | ^^^`).
    CodeFrame(&'a str),
    /// Build/check summary line (e.g. `0 errors, 1 warning, 1 fix: blaze check --fix u7eys`).
    Summary {
        has_errors: bool,
        summary: &'a str,
        command: Option<&'a str>,
    },
    /// Plain line (body continuation or unstructured stderr).
    Plain(&'a str),
}

fn starts_with_ignore_ascii_case(s: &str, prefix: &str) -> bool {
    s.get(..prefix.len()).is_some_and(|start| start.eq_ignore_ascii_case(prefix))
}

fn is_short_tool_prefix(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 24
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
        && s.bytes().any(|b| b.is_ascii_alphabetic())
}

fn is_blaze_diag_id(s: &str) -> bool {
    (3..=12).contains(&s.len())
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
        && s.bytes().any(|b| b.is_ascii_alphabetic())
        && !s.contains('.')
        && !s.contains(':')
}

/// Strip one or two decimal coordinates from the right. Coordinates are
/// displayed verbatim, so no machine-sized integer conversion is needed.
fn location_path(tok: &str) -> Option<&str> {
    let decimal = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let (prefix, last) = tok.rsplit_once(':')?;
    if !decimal(last) {
        return None;
    }
    let file = match prefix.rsplit_once(':') {
        Some((file, line)) if decimal(line) => file,
        Some(_) | None => prefix,
    };
    if let Some((_, tail)) = file.rsplit_once(':') {
        if tail.is_empty() || decimal(tail) {
            return None;
        }
    }
    Some(file)
}

fn looks_like_inline_location(tok: &str) -> bool {
    location_path(tok).is_some_and(is_source_path)
}

fn parse_severity_token(tok: &str) -> Option<DiagSeverity> {
    if tok.eq_ignore_ascii_case("error")
        || (starts_with_ignore_ascii_case(tok, "error[") && tok.ends_with(']'))
    {
        Some(DiagSeverity::Error)
    } else if tok.eq_ignore_ascii_case("warning")
        || (starts_with_ignore_ascii_case(tok, "warning[") && tok.ends_with(']'))
    {
        Some(DiagSeverity::Warning)
    } else if tok.eq_ignore_ascii_case("note")
        || (starts_with_ignore_ascii_case(tok, "note[") && tok.ends_with(']'))
    {
        Some(DiagSeverity::Note)
    } else {
        None
    }
}

/// Parse blaze-style diagnostic header lines such as:
/// `u7eys  warning[unused-dependency]  Cargo.toml:69:1  dependency \`serde\` ...`
/// or `warning[unused-dependency]  Cargo.toml:69:1  dependency \`serde\` ...`
fn parse_blaze_diag_header(trimmed: &str) -> Option<ClassifiedLine<'_>> {
    let (first, rest) = trimmed.split_once(char::is_whitespace)?;
    let rest = rest.trim_start();
    if rest.is_empty() {
        return None;
    }

    // Plain compiler output puts the location before the badge.
    if let Some(location) = first.strip_suffix(':').filter(|s| looks_like_inline_location(s)) {
        let (badge, body) = split_badge(rest)?;
        return Some(ClassifiedLine::Header {
            severity: parse_severity_token(badge)?,
            badge,
            id: None,
            location: Some(location),
            body,
        });
    }

    let (id, severity, badge, after_sev) = if let Some(sev) = parse_severity_token(first) {
        (None, sev, first, rest)
    } else if is_blaze_diag_id(first) {
        let (sev_tok, after) = rest.split_once(char::is_whitespace)?;
        let sev = parse_severity_token(sev_tok)?;
        let after = after.trim_start();
        if after.is_empty() {
            return None;
        }
        (Some(first), sev, sev_tok, after)
    } else {
        return None;
    };

    // Optional inline `file:line:col` location token right after the severity badge.
    let (location, body) = if let Some((cand, rest)) = after_sev.split_once(char::is_whitespace) {
        if looks_like_inline_location(cand) {
            (Some(cand), rest.trim_start())
        } else {
            (None, after_sev)
        }
    } else if looks_like_inline_location(after_sev) {
        (Some(after_sev), "")
    } else {
        (None, after_sev)
    };

    // A bare severity without a location could just be prose.
    if id.is_none() && !badge.contains('[') && location.is_none() {
        return None;
    }
    Some(ClassifiedLine::Header {
        severity,
        badge,
        id,
        location,
        body,
    })
}

fn split_badge(line: &str) -> Option<(&str, &str)> {
    // Colons inside a namespaced lint (clippy::...) belong to the badge.
    let colon = if starts_with_ignore_ascii_case(line, "error[")
        || starts_with_ignore_ascii_case(line, "warning[")
        || starts_with_ignore_ascii_case(line, "note[")
    {
        line.find("]:")?.checked_add(1)?
    } else {
        line.find(':')?
    };
    Some((line.get(..colon)?, line.get(colon..)?.strip_prefix(':')?.trim_start()))
}

/// Parse a compact compiler/check summary line like:
/// `0 errors, 1 warning, 1 fix: blaze check --fix u7eys`
fn parse_summary_line(trimmed: &str) -> Option<ClassifiedLine<'_>> {
    if !trimmed.as_bytes().first()?.is_ascii_digit() {
        return None;
    }
    let (summary, command) = match trimmed.trim_end().split_once(": ") {
        Some((counts, cmd)) => {
            if cmd != "blaze check" {
                let selector = cmd.strip_prefix("blaze check --fix ")?;
                if selector.is_empty() || selector.contains(char::is_whitespace) {
                    return None;
                }
            }
            (counts, Some(cmd))
        }
        None => (trimmed.trim_end(), None),
    };

    // Consume the ordered fields emitted by agent_closing_into. Only sign
    // matters, so even counts wider than a machine word remain lossless.
    let mut fields = summary.split(", ").peekable();
    let mut count = |singular: &str, plural: &str| {
        let (digits, noun) = fields.peek().copied()?.split_once(' ')?;
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let significant = digits.trim_start_matches('0');
        let expected = if significant == "1" { singular } else { plural };
        if noun != expected {
            return None;
        }
        fields.next()?;
        Some(!significant.is_empty())
    };
    let failed = count("failure", "failures") == Some(true);
    let errors = count("error", "errors")?;
    // Validate the optional suffix in order. Neither count changes error severity.
    let _warnings = count("warning", "warnings");
    let _fixes = count("fix", "fixes");
    if fields.next().is_some() {
        return None;
    }
    Some(ClassifiedLine::Summary {
        has_errors: failed || errors,
        summary,
        command,
    })
}

fn looks_like_code_frame(raw: &str) -> bool {
    let trimmed = raw.trim_start();
    if trimmed.starts_with('|')
        || trimmed
            .strip_prefix("...")
            .is_some_and(|rest| rest.is_empty() || rest.starts_with(char::is_whitespace))
    {
        return true;
    }
    if let Some((num, _)) = trimmed.split_once('|') {
        let n = num.trim();
        if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) {
            return true;
        }
    }
    false
}

/// Classify an uncolored `stderr` / diagnostic `stdout` line into a structured diagnostic element.
pub fn classify_line(raw: &str, exit_code: i32) -> ClassifiedLine<'_> {
    let trimmed = raw.trim_start();
    let indent = raw.len().abs_diff(trimmed.len());

    if let Some(loc) = trimmed
        .strip_prefix("-->")
        .or_else(|| trimmed.strip_prefix(":::"))
    {
        let loc = loc.trim();
        if !loc.is_empty() {
            return ClassifiedLine::Location(loc);
        }
    }
    if let Some(rest) = trimmed.strip_prefix("= ") {
        if let Some(body) = rest.strip_prefix("note:") {
            return ClassifiedLine::SubNote {
                severity: DiagSeverity::Note,
                badge: "note",
                body: body.trim_start(),
            };
        }
        if let Some(body) = rest.strip_prefix("help:") {
            return ClassifiedLine::SubNote {
                severity: DiagSeverity::Help,
                badge: "help",
                body: body.trim_start(),
            };
        }
    }
    if indent > 0 {
        if let Some(body) = trimmed.strip_prefix("fix:") {
            return ClassifiedLine::SubNote {
                severity: DiagSeverity::Help,
                badge: "fix",
                body: body.trim_start(),
            };
        }
        if let Some(body) = trimmed
            .strip_prefix("help:")
            .or_else(|| trimmed.strip_prefix("hint:"))
        {
            return ClassifiedLine::SubNote {
                severity: DiagSeverity::Help,
                badge: "help",
                body: body.trim_start(),
            };
        }
        if let Some(body) = trimmed.strip_prefix("note:") {
            return ClassifiedLine::SubNote {
                severity: DiagSeverity::Note,
                badge: "note",
                body: body.trim_start(),
            };
        }
    }
    if looks_like_code_frame(raw) {
        return ClassifiedLine::CodeFrame(raw);
    }

    if indent == 0 {
        if let Some(summary) = parse_summary_line(trimmed) {
            return summary;
        }
        if let Some(blaze_hdr) = parse_blaze_diag_header(trimmed) {
            return blaze_hdr;
        }
        // Explicit `error[E0308]: ...`, `error: ...`, `fatal: ...`
        if let Some((head, body)) = split_badge(trimmed).filter(|(_, body)| !body.is_empty()) {
            let severity = if let Some(sev) = parse_severity_token(head) {
                Some(sev)
            } else if head.eq_ignore_ascii_case("fatal") || head.eq_ignore_ascii_case("panic") {
                Some(DiagSeverity::Error)
            } else if head.eq_ignore_ascii_case("warn") {
                Some(DiagSeverity::Warning)
            } else if head.eq_ignore_ascii_case("help")
                || head.eq_ignore_ascii_case("hint")
                || head.eq_ignore_ascii_case("suggestion")
            {
                Some(DiagSeverity::Help)
            } else if is_short_tool_prefix(head)
                && exit_code != 0
                && !trimmed.get(head.len()..).is_some_and(|suffix| {
                    suffix.starts_with("://")
                        || (head.len() == 1 && (suffix.starts_with(":/") || suffix.starts_with(":\\")))
                })
                && (trimmed.contains(char::is_whitespace) || !looks_like_inline_location(trimmed))
            {
                Some(DiagSeverity::Error)
            } else {
                None
            };
            if let Some(severity) = severity {
                return ClassifiedLine::Header {
                    severity,
                    badge: head,
                    id: None,
                    location: None,
                    body,
                };
            }
        }
        if trimmed.starts_with("thread '") && trimmed.contains("panicked") {
            return ClassifiedLine::Header {
                severity: DiagSeverity::Error,
                badge: "panic",
                id: None,
                location: None,
                body: trimmed,
            };
        }
    }

    ClassifiedLine::Plain(raw)
}

/// True when a group of uncolored `stdout` lines contains structured compiler/linter diagnostics
/// (e.g. `blaze check`, `rustc`, `clippy`) and should be rendered with rich diagnostic cards.
pub fn looks_like_diagnostic_output(lines: &[(i64, &str)], exit_code: i32) -> bool {
    lines.iter().any(|&(_, raw)| {
        if raw.trim().is_empty() {
            return false;
        }
        matches!(
            classify_line(raw, exit_code),
            ClassifiedLine::Header { .. } | ClassifiedLine::Location(_) | ClassifiedLine::Summary { .. }
        )
    })
}

/// Split an optional trailing parenthetical source hint like `(engine_body_plan.rs)` off the end
/// of a diagnostic message so it renders cleanly as a quiet muted tag.
pub fn split_trailing_source_tag(body: &str) -> (&str, Option<&str>) {
    let trimmed = body.trim_end();
    if let Some((message, inner)) = trimmed.strip_suffix(')').and_then(|s| s.rsplit_once(" (")) {
        if !inner.is_empty() && !inner.contains(' ') && looks_like_file_path(inner) {
            return (message.trim_end(), Some(inner));
        }
    }
    (body, None)
}

#[cfg(test)]
mod tests {
    use super::{
        ClassifiedLine, DiagSeverity, MdInline, classify_line, looks_like_diagnostic_output,
        looks_like_file_path, looks_like_inline_location, parse_inline_markdown_in, split_trailing_source_tag,
    };

    fn assert_spans(input: &str, expected: &[(&str, &str, &str)]) {
        with alloc = blaze_own::testing::heap().alloc() {
            let spans = parse_inline_markdown_in(input);
            assert_eq!(spans.len(), expected.len());
            for (span, &want) in spans.iter().zip(expected) {
                let actual = match span {
                    MdInline::Text(s) => ("text", s.as_str(), ""),
                    MdInline::Code(s) => ("code", s.as_str(), ""),
                    MdInline::Bold(s) => ("bold", s.as_str(), ""),
                    MdInline::Italic(s) => ("italic", s.as_str(), ""),
                    MdInline::Link { label, url } => ("link", label.as_str(), url.as_str()),
                };
                assert_eq!(actual, want);
            }
        }
    }

    #[test]
    fn parse_inline_markdown_handles_code_bold_italic_links_and_math() {
        assert_spans(
            "check `crates/globset/src/serde_impl.rs` and `#[cfg]` with **bold**, *italic*, [docs](https://ix.dev), and 2 * 3",
            &[
                ("text", "check ", ""),
                ("code", "crates/globset/src/serde_impl.rs", ""),
                ("text", " and ", ""),
                ("code", "#[cfg]", ""),
                ("text", " with ", ""),
                ("bold", "bold", ""),
                ("text", ", ", ""),
                ("italic", "italic", ""),
                ("text", ", ", ""),
                ("link", "docs", "https://ix.dev"),
                ("text", ", and 2 * 3", ""),
            ],
        );
    }

    #[test]
    fn parse_inline_markdown_handles_double_backticks_utf8_and_unmatched_delimiters() {
        assert_spans(
            "use `` `foo` ``, ** not bold **, *unclosed, [bad](a b), and café `src/lib.rs`",
            &[
                ("text", "use ", ""),
                ("code", "`foo`", ""),
                ("text", ", ** not bold **, *unclosed, [bad](a b), and café ", ""),
                ("code", "src/lib.rs", ""),
            ],
        );
        assert_spans("", &[]);
        assert_spans("raw `` ticks", &[("text", "raw `` ticks", "")]);
        assert_spans(
            "[a\n[b](c) [d](e\u{a0}f) `[x](y)`",
            &[
                ("text", "[a\n", ""),
                ("link", "b", "c"),
                ("text", " [d](e\u{a0}f) ", ""),
                ("code", "[x](y)", ""),
            ],
        );
    }

    #[test]
    fn unmatched_italic_does_not_split_bold() {
        assert_spans("*α**β**", &[("text", "*α", ""), ("bold", "β", "")]);
        assert_spans("*α***β**", &[("italic", "α", ""), ("bold", "β", "")]);
    }

    #[test]
    fn unmatched_brackets_do_not_capture_a_later_link() {
        assert_spans("[wiki](a(b)c)", &[("link", "wiki", "a(b)c")]);
        assert_spans("[wiki](a(b)", &[("text", "[wiki](a(b)", "")]);
        assert_spans(
            "[unclosed [α](β) [bare] [γ](δ) *\u{a0}literal*",
            &[
                ("text", "[unclosed ", ""),
                ("link", "α", "β"),
                ("text", " [bare] ", ""),
                ("link", "γ", "δ"),
                ("text", " *\u{a0}literal*", ""),
            ],
        );
    }

    #[test]
    fn classify_large_counts_and_preserve_locations_and_namespaced_badges() {
        let summary = "18446744073709551616 errors, 0 warnings";
        assert_eq!(
            classify_line(summary, 1),
            ClassifiedLine::Summary { has_errors: true, summary, command: None }
        );
        for (line, location) in [
            ("src/β.rs:1:8: warning[clippy::lint]: café", Some("src/β.rs:1:8")),
            ("warning[clippy::lint]: café", None),
        ] {
            assert_eq!(
                classify_line(line, 1),
                ClassifiedLine::Header {
                    severity: DiagSeverity::Warning,
                    badge: "warning[clippy::lint]",
                    id: None,
                    location,
                    body: "café",
                }
            );
        }
        assert_eq!(
            classify_line("error src/β.rs:7 missing item", 1),
            ClassifiedLine::Header {
                severity: DiagSeverity::Error,
                badge: "error",
                id: None,
                location: Some("src/β.rs:7"),
                body: "missing item",
            }
        );
        assert_eq!(classify_line("error rates", 0), ClassifiedLine::Plain("error rates"));
    }

    #[test]
    fn recognize_agent_closing_counts_in_order_and_reject_prose() {
        for (line, summary, command, has_errors) in [
            ("0 errors: blaze check", "0 errors", "blaze check", false),
            (
                "1 error, 1 fix: blaze check --fix e7k2q",
                "1 error, 1 fix",
                "blaze check --fix e7k2q",
                true,
            ),
            (
                "2 failures, 0 errors, 1 warning, 2 fixes: blaze check --fix all",
                "2 failures, 0 errors, 1 warning, 2 fixes",
                "blaze check --fix all",
                true,
            ),
        ] {
            assert_eq!(
                classify_line(line, 0),
                ClassifiedLine::Summary { has_errors, summary, command: Some(command) }
            );
            assert!(looks_like_diagnostic_output(&[(1, line)], 0));
        }
        for line in [
            "0 errors were found despite a warning",
            "0 errors: all clear",
            "1 failure, 1 warning",
            "0 errors, 1 fix, 2 warnings",
            "2 errors, many warnings",
        ] {
            assert_eq!(classify_line(line, 0), ClassifiedLine::Plain(line));
        }
    }

    #[test]
    fn location_suffix_preserves_colons_and_wide_coordinates() {
        let location = "gen:β.rs:18446744073709551616:999999999999999999999";
        assert!(looks_like_file_path(location));
        assert_eq!(
            classify_line("error gen:β.rs:18446744073709551616:999999999999999999999 bad", 1),
            ClassifiedLine::Header {
                severity: DiagSeverity::Error,
                badge: "error",
                id: None,
                location: Some(location),
                body: "bad",
            }
        );
        assert_eq!(
            classify_line(".../src:gen/a.rs:3: warning: bad", 1),
            ClassifiedLine::Header {
                severity: DiagSeverity::Warning,
                badge: "warning",
                id: None,
                location: Some(".../src:gen/a.rs:3"),
                body: "bad",
            }
        );
        for bad in ["src/a.rs::2", "src/a.rs:1:", "src/a.rs:1:2:3", "a.rs:bad:2", "src/a.rs:bad:2"] {
            assert!(!looks_like_inline_location(bad));
        }
    }

    #[test]
    fn drive_paths_urls_and_coordinates_are_not_tool_errors() {
        for line in [r"C:\src\β.rs:1:2", "a.rs:3", "https://host/path.rs"] {
            assert_eq!(classify_line(line, 1), ClassifiedLine::Plain(line));
        }
        assert!(!looks_like_file_path("https://host/path.rs"));
        assert!(looks_like_file_path("http/src"));
        for line in ["rg: src/a.rs:3", "git: https://host/path.rs"] {
            assert!(looks_like_diagnostic_output(&[(0, line)], 1));
        }
    }

    #[test]
    fn classify_location_first_note_with_drive_letter() {
        assert_eq!(
            classify_line(r"C:\src\β.rs:42:3: note[lint::rule]: see here", 1),
            ClassifiedLine::Header {
                severity: DiagSeverity::Note,
                badge: "note[lint::rule]",
                id: None,
                location: Some(r"C:\src\β.rs:42:3"),
                body: "see here",
            }
        );
    }

    #[test]
    fn looks_like_file_path_recognizes_paths_and_extensions() {
        assert!(looks_like_file_path("crates/blaze-shell/src/main.rs"));
        assert!(looks_like_file_path("Cargo.toml"));
        assert!(looks_like_file_path("Cargo.toml:69:1"));
        assert!(looks_like_file_path("engine_body_plan.rs"));
        assert!(looks_like_file_path("flake.nix"));
        assert!(!looks_like_file_path("https://ix.dev/blaze"));
        assert!(!looks_like_file_path("serde"));
        assert!(!looks_like_file_path("rs"));
        assert!(!looks_like_file_path("a/"));
    }

    #[test]
    fn classify_blaze_check_diagnostics_with_id_location_fix_and_summary() {
        assert_eq!(
            classify_line(
                "u7eys  warning[unused-dependency]  Cargo.toml:69:1  dependency `serde` is declared",
                0,
            ),
            ClassifiedLine::Header {
                severity: DiagSeverity::Warning,
                badge: "warning[unused-dependency]",
                id: Some("u7eys"),
                location: Some("Cargo.toml:69:1"),
                body: "dependency `serde` is declared",
            }
        );
        assert_eq!(
            classify_line(
                "warning[unused-dependency]  crates/foo/Cargo.toml:12:1  unused dep",
                0,
            ),
            ClassifiedLine::Header {
                severity: DiagSeverity::Warning,
                badge: "warning[unused-dependency]",
                id: None,
                location: Some("crates/foo/Cargo.toml:12:1"),
                body: "unused dep",
            }
        );
        assert_eq!(
            classify_line(
                "  fix: delete `serde = \"1.0.77\"` (69:1-70:1): remove unused dependency `serde`",
                0,
            ),
            ClassifiedLine::SubNote {
                severity: DiagSeverity::Help,
                badge: "fix",
                body: "delete `serde = \"1.0.77\"` (69:1-70:1): remove unused dependency `serde`",
            }
        );
        assert_eq!(
            classify_line("0 errors, 1 warning, 1 fix: blaze check --fix u7eys", 0),
            ClassifiedLine::Summary {
                has_errors: false,
                summary: "0 errors, 1 warning, 1 fix",
                command: Some("blaze check --fix u7eys"),
            }
        );
        assert_eq!(
            classify_line("2 errors, 0 warnings", 1),
            ClassifiedLine::Summary {
                has_errors: true,
                summary: "2 errors, 0 warnings",
                command: None,
            }
        );
    }

    #[test]
    fn classify_rustc_and_clippy_diagnostics() {
        assert_eq!(
            classify_line("error[E0308]: mismatched types", 1),
            ClassifiedLine::Header {
                severity: DiagSeverity::Error,
                badge: "error[E0308]",
                id: None,
                location: None,
                body: "mismatched types",
            }
        );
        assert_eq!(
            classify_line("warning: unused variable: `x`", 0),
            ClassifiedLine::Header {
                severity: DiagSeverity::Warning,
                badge: "warning",
                id: None,
                location: None,
                body: "unused variable: `x`",
            }
        );
        assert_eq!(
            classify_line("  --> src/main.rs:42:10", 1),
            ClassifiedLine::Location("src/main.rs:42:10")
        );
        assert_eq!(
            classify_line("  ::: crates/foo/src/lib.rs:10:5", 1),
            ClassifiedLine::Location("crates/foo/src/lib.rs:10:5")
        );
        assert_eq!(
            classify_line("42 | let x: u32 = \"hi\";", 1),
            ClassifiedLine::CodeFrame("42 | let x: u32 = \"hi\";")
        );
        assert_eq!(
            classify_line("   |            ^^^^ expected `u32`, found `&str`", 1),
            ClassifiedLine::CodeFrame("   |            ^^^^ expected `u32`, found `&str`")
        );
        assert_eq!(
            classify_line("   = note: `#[warn(clippy::needless_return)]` on by default", 0),
            ClassifiedLine::SubNote {
                severity: DiagSeverity::Note,
                badge: "note",
                body: "`#[warn(clippy::needless_return)]` on by default",
            }
        );
        assert_eq!(
            classify_line("   = help: for further information visit https://rust-lang.github.io/rust-clippy/", 0),
            ClassifiedLine::SubNote {
                severity: DiagSeverity::Help,
                badge: "help",
                body: "for further information visit https://rust-lang.github.io/rust-clippy/",
            }
        );
        assert_eq!(
            classify_line("thread 'main' panicked at src/lib.rs:10:5:", 101),
            ClassifiedLine::Header {
                severity: DiagSeverity::Error,
                badge: "panic",
                id: None,
                location: None,
                body: "thread 'main' panicked at src/lib.rs:10:5:",
            }
        );
    }

    #[test]
    fn classify_rg_and_git_cli_diagnostics() {
        assert_eq!(
            classify_line("rg: ripgrep requires at least one pattern", 2),
            ClassifiedLine::Header {
                severity: DiagSeverity::Error,
                badge: "rg",
                id: None,
                location: None,
                body: "ripgrep requires at least one pattern",
            }
        );
        assert_eq!(
            classify_line("fatal: not a git repository (or any of the parent directories): .git", 128),
            ClassifiedLine::Header {
                severity: DiagSeverity::Error,
                badge: "fatal",
                id: None,
                location: None,
                body: "not a git repository (or any of the parent directories): .git",
            }
        );
        assert_eq!(
            classify_line("hint: Using 'master' as the name for the initial branch.", 0),
            ClassifiedLine::Header {
                severity: DiagSeverity::Help,
                badge: "hint",
                id: None,
                location: None,
                body: "Using 'master' as the name for the initial branch.",
            }
        );
        // Zero-exit tool-like prefix should remain Plain so informational output isn't misclassified as Error.
        assert_eq!(
            classify_line("From: https://github.com/indexable-inc/blaze", 0),
            ClassifiedLine::Plain("From: https://github.com/indexable-inc/blaze")
        );
        assert_eq!(
            classify_line("git: 'stauts' is not a git command. See 'git --help'.", 1),
            ClassifiedLine::Header {
                severity: DiagSeverity::Error,
                badge: "git",
                id: None,
                location: None,
                body: "'stauts' is not a git command. See 'git --help'.",
            }
        );
    }

    #[test]
    fn split_trailing_source_tag_splits_only_trailing_file_paths() {
        assert_eq!(
            split_trailing_source_tag(
                "no unit checks this file when a `#[cfg]` is false (engine_body_plan.rs)"
            ),
            (
                "no unit checks this file when a `#[cfg]` is false",
                Some("engine_body_plan.rs"),
            )
        );
        assert_eq!(
            split_trailing_source_tag("see details (crates/blaze-cli/src/main.rs)  "),
            ("see details", Some("crates/blaze-cli/src/main.rs"))
        );
        assert_eq!(
            split_trailing_source_tag("not a file tag (plain prose here)"),
            ("not a file tag (plain prose here)", None)
        );
        assert_eq!(
            split_trailing_source_tag("no parenthetical at all"),
            ("no parenthetical at all", None)
        );
    }

    #[test]
    fn looks_like_diagnostic_output_accepts_diagnostics_and_rejects_plain_stdout() {
        let blaze_stdout = [
            (
                1i64,
                "note: `crates/globset/src/serde_impl.rs`: no unit checks this file",
            ),
            (
                2i64,
                "u7eys  warning[unused-dependency]  Cargo.toml:69:1  dependency `serde` is declared",
            ),
            (3i64, "  fix: delete `serde = \"1.0.77\"`"),
            (4i64, "0 errors, 1 warning, 1 fix: blaze check --fix u7eys"),
        ];
        assert!(looks_like_diagnostic_output(&blaze_stdout, 0));

        let rustc_loc_only = [(1i64, "  --> src/lib.rs:12:5")];
        assert!(looks_like_diagnostic_output(&rustc_loc_only, 1));

        let plain_stdout = [
            (1i64, ""),
            (2i64, "hello world"),
            (3i64, "total 42"),
            (4i64, "drwxr-xr-x  12 user staff 384 Nov 26 12:00 crates"),
            (5i64, "From https://github.com/indexable-inc/blaze"),
            (6i64, " - [deleted]         (none)     -> origin/feat/demo"),
        ];
        assert!(!looks_like_diagnostic_output(&plain_stdout, 0));
    }
}
