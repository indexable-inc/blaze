//! Pure `#![no_std]`, zero-unsafe, sans-IO command-line tokenizer and hover/tooltip explainer.
//!
//! Splits a shell command line into exact UTF-8 byte spans with semantic [`TokenRole`]
//! classification, and explains any token using parsed [`CliSpec`] flags/subcommands, `man`
//! page summaries, shell builtin summaries, and curated common-tool fallbacks.

use core::fmt::{self, Write as _};

use blaze_own::cap::{BTreeMap, String, Vec};
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard, replace_linear, take_option};

use crate::{CliSpec, FlagSpec, SpecSource};

/// Semantic role of one token in a shell command line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenRole {
    Command,
    Subcommand,
    Flag,
    FlagValue,
    Arg,
    Operator,
    Variable,
    Redir,
}

/// One tokenized span of a shell command line with exact UTF-8 byte offsets into `source`.
pub struct CommandToken<'a> {
    alloc: Alloc<'a>,
    /// Start byte offset in `source`.
    pub start: usize,
    /// Exclusive end byte offset in `source`.
    pub end: usize,
    /// Exact token text (`&source[start..end]`).
    pub text: String,
    /// Classified semantic role of the token.
    pub role: TokenRole,
    /// Normalized command name for this pipeline stage (e.g. `"git"`, `"rg"`, `"cargo"`).
    pub cmd_base: String,
    /// Active subcommand for this pipeline stage (e.g. `Some("log")` for `git log -n 4 --stat`).
    pub subcmd: Option<String>,
    /// Preceding flag without `=` whose value this token may be (e.g. `Some("-n")`).
    pub for_flag: Option<String>,
}

/// One structured detail row inside a [`TokenExplanation`].
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct ExplainLine {
    pub tag: String,
    pub text: String,
}

/// Structured explanation for a single [`CommandToken`].
pub struct TokenExplanation<'a> {
    alloc: Alloc<'a>,
    pub badge: &'static str,
    pub title: String,
    pub summary: String,
    pub details: Vec<ExplainLine>,
    pub source_note: String,
}

// Tokens and explanations escape to the shell, whose hover paths can return
// early. Keep one allocator per independent result for ordinary Drop.
impl Drop for CommandToken<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.text, String::new()).drop_with(self.alloc);
        replace_linear(&mut self.cmd_base, String::new()).drop_with(self.alloc);
        take_option(&mut self.subcmd).drop_with(self.alloc);
        take_option(&mut self.for_flag).drop_with(self.alloc);
    }
}

impl PartialEq for CommandToken<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.start == other.start && self.end == other.end && self.text == other.text
            && self.role == other.role && self.cmd_base == other.cmd_base
            && self.subcmd == other.subcmd && self.for_flag == other.for_flag
    }
}

impl Eq for CommandToken<'_> {}

impl fmt::Debug for CommandToken<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CommandToken")
            .field("start", &self.start)
            .field("end", &self.end)
            .field("text", &self.text.as_str())
            .field("role", &self.role)
            .field("cmd_base", &self.cmd_base.as_str())
            .field("subcmd", &self.subcmd.as_deref())
            .field("for_flag", &self.for_flag.as_deref())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for ExplainLine {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.tag.drop_with(alloc);
        self.text.drop_with(alloc);
    }
}

impl fmt::Debug for ExplainLine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExplainLine")
            .field("tag", &self.tag.as_str())
            .field("text", &self.text.as_str())
            .finish()
    }
}

impl Drop for TokenExplanation<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.title, String::new()).drop_with(self.alloc);
        replace_linear(&mut self.summary, String::new()).drop_with(self.alloc);
        replace_linear(&mut self.details, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.source_note, String::new()).drop_with(self.alloc);
    }
}

impl PartialEq for TokenExplanation<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.badge == other.badge && self.title == other.title && self.summary == other.summary
            && self.details == other.details && self.source_note == other.source_note
    }
}

impl Eq for TokenExplanation<'_> {}

impl fmt::Debug for TokenExplanation<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TokenExplanation")
            .field("badge", &self.badge)
            .field("title", &self.title.as_str())
            .field("summary", &self.summary.as_str())
            .field("details", &self.details)
            .field("source_note", &self.source_note.as_str())
            .finish()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RawKind {
    Word,
    Operator,
    Redir,
}

struct RawSpan {
    start: usize,
    end: usize,
    kind: RawKind,
}

/// Scan `source` into [`CommandToken`]s preserving exact UTF-8 byte spans `(start, end)`.
///
/// Respects single quotes (`'...'`), double quotes (`"..."` with `\"` escapes), and backslash
/// escapes; splits pipeline/control operators (`|`, `&&`, `||`, `;`) and I/O redirections;
/// tracks `KEY=VAL` prefixes, wrapper commands (`sudo`, `env`, `time`), subcommand CLIs,
/// flags, and flag values.
pub fn tokenize_command_spans<'a>(source: &str, alloc: Alloc<'a>) -> Vec<CommandToken<'a>> {
    with alloc = alloc { tokenize(source) }
}

fn tokenize<'a>(source: &str) -> Vec<CommandToken<'a>> using alloc: Alloc<'a> {
    let raw_spans = LinearGuard::new(scan_raw_spans(source), move |v| v.drop_with(alloc));
    let mut out = Vec::with_capacity(raw_spans.len());

    let mut stage_has_cmd = false;
    let mut in_wrapper = false;
    let mut wrapper_cmd: Option<&str> = None;
    let mut wrapper_prev_flag: Option<&str> = None;
    let mut cmd_base: &str = "";
    let mut subcmd: Option<&str> = None;
    let mut expect_subcmd = false;
    let mut after_double_dash = false;
    let mut prev_flag: Option<&str> = None;
    let mut prev_was_redir = false;

    for span in raw_spans.iter() {
        let raw = &source[span.start..span.end];
        let mut emit = |role, base: &str, sub: Option<&str>, flag: Option<&str>| {
            out.push(CommandToken {
                alloc,
                start: span.start,
                end: span.end,
                text: String::from_str(raw),
                role,
                cmd_base: String::from_str(base),
                subcmd: sub.map(|s| String::from_str(s)),
                for_flag: flag.map(|s| String::from_str(s)),
            });
        };
        match span.kind {
            RawKind::Operator => {
                emit(TokenRole::Operator, "", None, None);
                stage_has_cmd = false;
                in_wrapper = false;
                wrapper_cmd = None;
                wrapper_prev_flag = None;
                cmd_base = "";
                subcmd = None;
                expect_subcmd = false;
                after_double_dash = false;
                prev_flag = None;
                prev_was_redir = false;
            }
            RawKind::Redir => {
                emit(TokenRole::Redir, cmd_base, subcmd, None);
                prev_flag = None;
                prev_was_redir = raw != "2>&1";
            }
            RawKind::Word => {
                if prev_was_redir {
                    prev_was_redir = false;
                    let role = if raw.starts_with('$') {
                        TokenRole::Variable
                    } else {
                        TokenRole::Arg
                    };
                    emit(role, cmd_base, subcmd, None);
                    continue;
                }

                if !stage_has_cmd {
                    if in_wrapper {
                        if let Some(wf) = wrapper_prev_flag.take().filter(|_| !raw.starts_with('-')) {
                            let base = wrapper_cmd.unwrap_or("");
                            emit(TokenRole::FlagValue, base, None, Some(wf));
                            continue;
                        }
                        if raw.starts_with('-') && raw.len() >= 2 && raw != "--" {
                            let base = wrapper_cmd.unwrap_or("");
                            if !raw.contains('=') && is_known_value_flag(raw) {
                                wrapper_prev_flag = Some(raw);
                            }
                            emit(TokenRole::Flag, base, None, None);
                            continue;
                        }
                    }

                    if is_env_assignment(raw) {
                        emit(TokenRole::Arg, "", None, None);
                        continue;
                    }

                    if raw.starts_with('$') {
                        stage_has_cmd = true;
                        in_wrapper = false;
                        cmd_base = raw;
                        emit(TokenRole::Variable, raw, None, None);
                        continue;
                    }

                    let base = extract_cmd_base(raw);
                    if is_wrapper_cmd(base) {
                        in_wrapper = true;
                        wrapper_cmd = Some(base);
                        wrapper_prev_flag = None;
                        emit(TokenRole::Command, base, None, None);
                        continue;
                    }

                    stage_has_cmd = true;
                    in_wrapper = false;
                    wrapper_cmd = None;
                    wrapper_prev_flag = None;
                    cmd_base = base;
                    expect_subcmd = is_subcommand_cli(base);
                    emit(TokenRole::Command, base, None, None);
                    continue;
                }

                if !after_double_dash && raw == "--" {
                    after_double_dash = true;
                    prev_flag = None;
                    emit(TokenRole::Arg, cmd_base, subcmd, None);
                    continue;
                }

                if !after_double_dash && raw.starts_with('-') && raw.len() >= 2 && raw != "--" {
                    prev_flag = if raw.contains('=') { None } else { Some(raw) };
                    emit(TokenRole::Flag, cmd_base, subcmd, None);
                    continue;
                }

                if raw.starts_with('$') {
                    let attached = prev_flag.take();
                    emit(TokenRole::Variable, cmd_base, subcmd, attached);
                    continue;
                }

                if expect_subcmd && !after_double_dash {
                    if let Some(pf) = prev_flag.filter(|pf| is_known_value_flag(pf)) {
                        prev_flag = None;
                        emit(TokenRole::FlagValue, cmd_base, None, Some(pf));
                        continue;
                    }
                    prev_flag = None;
                    expect_subcmd = false;
                    subcmd = Some(raw);
                    emit(TokenRole::Subcommand, cmd_base, Some(raw), None);
                    continue;
                }

                let attached = prev_flag.take();
                let role = if attached.is_some_and(is_known_value_flag) {
                    TokenRole::FlagValue
                } else {
                    TokenRole::Arg
                };
                emit(role, cmd_base, subcmd, attached);
            }
        }
    }

    out
}

fn scan_raw_spans(source: &str) -> Vec<RawSpan> using alloc: Alloc<'_> {
    let mut spans = Vec::new();
    let len = source.len();
    let mut i = 0usize;

    while i < len {
        let rest = &source[i..];
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch.is_whitespace() && !matches!(ch, '\n' | '\r') {
            i += ch.len_utf8();
            continue;
        }

        if let Some((op_len, kind)) = match_boundary_operator_or_redir(rest) {
            spans.push(RawSpan {
                start: i,
                end: i + op_len,
                kind,
            });
            i += op_len;
            continue;
        }

        let start = i;
        let mut quote: Option<char> = None;
        let mut escape = false;

        while i < len {
            let tail = &source[i..];
            let Some(c) = tail.chars().next() else {
                break;
            };
            if escape {
                escape = false;
                i += c.len_utf8();
                continue;
            }
            if let Some(q) = quote {
                if q == '"' && c == '\\' {
                    escape = true;
                } else if c == q {
                    quote = None;
                }
                i += c.len_utf8();
                continue;
            }
            if c == '\\' {
                escape = true;
                i += 1;
                continue;
            }
            if c == '\'' || c == '"' {
                quote = Some(c);
                i += 1;
                continue;
            }
            if c.is_whitespace() || is_midword_delimiter(tail) {
                break;
            }
            i += c.len_utf8();
        }

        if i > start {
            spans.push(RawSpan {
                start,
                end: i,
                kind: RawKind::Word,
            });
        }
    }

    spans
}

fn match_boundary_operator_or_redir(rest: &str) -> Option<(usize, RawKind)> {
    if rest.starts_with("&&") || rest.starts_with("||") {
        return Some((2, RawKind::Operator));
    }
    if rest.starts_with(['|', ';', '\n', '\r']) || (rest.starts_with('&') && !rest.starts_with("&>")) {
        return Some((1, RawKind::Operator));
    }
    // A descriptor duplication operator owns its ampersand. Keep its target
    // separate except for the complete 2>&1 spelling explained below.
    let op = rest.trim_start_matches(|c: char| c.is_ascii_digit());
    if op.starts_with(">&") || op.starts_with("<&") {
        if let Some(tail) = rest.strip_prefix("2>&1") {
            if tail.is_empty() || tail.starts_with(char::is_whitespace) || is_midword_delimiter(tail) {
                return Some((4, RawKind::Redir));
            }
        }
        return Some((rest.len() - op.len() + 2, RawKind::Redir));
    }
    if rest.starts_with("2>>") || rest.starts_with("&>>") {
        return Some((3, RawKind::Redir));
    }
    if rest.starts_with("2>")
        || rest.starts_with("&>")
        || rest.starts_with(">>")
        || rest.starts_with("<<")
    {
        return Some((2, RawKind::Redir));
    }
    if rest.starts_with('>') || rest.starts_with('<') {
        return Some((1, RawKind::Redir));
    }
    None
}

fn is_midword_delimiter(tail: &str) -> bool {
    tail.starts_with('|')
        || tail.starts_with(';')
        || tail.starts_with('>')
        || tail.starts_with('<')
        || tail.starts_with('&')
}

fn extract_cmd_base(raw: &str) -> &str {
    let unquoted = strip_outer_quotes(raw);
    let no_caret = unquoted.strip_prefix('^').unwrap_or(unquoted);
    let base = match no_caret.rfind('/') {
        Some(idx) if idx + 1 < no_caret.len() => &no_caret[idx + 1..],
        Some(_) | None => no_caret,
    };
    base.strip_prefix('^').unwrap_or(base)
}

/// Remove one pair of matched shell quotes, preserving an empty argument.
pub fn strip_outer_quotes(s: &str) -> &str {
    let bytes = s.as_bytes();
    if bytes.len() >= 2
        && ((bytes[0] == b'"' && bytes[bytes.len() - 1] == b'"')
            || (bytes[0] == b'\'' && bytes[bytes.len() - 1] == b'\''))
    {
        &s[1..s.len() - 1]
    } else {
        s
    }
}

fn is_env_assignment(raw: &str) -> bool {
    let Some(eq) = raw.find('=') else {
        return false;
    };
    if eq == 0 {
        return false;
    }
    let name = &raw[..eq];
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_wrapper_cmd(cmd: &str) -> bool {
    matches!(cmd, "sudo" | "env" | "time")
}

fn is_subcommand_cli(cmd: &str) -> bool {
    matches!(
        cmd,
        "git"
            | "gh"
            | "cargo"
            | "blaze"
            | "docker"
            | "kubectl"
            | "npm"
            | "pnpm"
            | "bun"
            | "yarn"
            | "brew"
            | "rustup"
            | "jj"
            | "systemctl"
            | "tmux"
            | "ip"
            | "aws"
            | "gcloud"
            | "claude"
    )
}

fn is_known_value_flag(flag: &str) -> bool {
    known_value_flag_hint(flag).is_some()
}

fn known_value_flag_hint(flag: &str) -> Option<&'static str> {
    match flag {
        "-n" | "--max-count" | "--depth" => Some("<number>"),
        "-L" => Some("<range>"),
        "-C" => Some("<path>"),
        "-A" | "-B" => Some("<lines>"),
        "-m" => Some("<message>"),
        "-f" | "--file" => Some("<file>"),
        "-o" | "--output" => Some("<path>"),
        "-p" | "--package" => Some("<spec>"),
        "-t" | "--type" => Some("<type>"),
        "-g" | "--glob" => Some("<glob>"),
        "-e" => Some("<pattern>"),
        "-d" | "--data" => Some("<data>"),
        "-b" | "--branch" => Some("<branch>"),
        "-u" => Some("<user>"),
        "-H" | "--header" => Some("<header>"),
        "-X" | "--request" => Some("<method>"),
        "--format" => Some("<format>"),
        "--features" => Some("<features>"),
        "--bin" => Some("<name>"),
        "--cwd" => Some("<dir>"),
        "--cmd" => Some("<command>"),
        "--model" => Some("<model>"),
        "--effort" => Some("<level>"),
        "--target" => Some("<triple>"),
        "--profile" => Some("<profile>"),
        "--config" => Some("<path>"),
        _ => None,
    }
}

/// Explain a single [`CommandToken`] using optional [`CliSpec`], `man` page summary, and
/// builtin summary, allocating all output in `alloc`.
pub fn explain_token_in<'a>(
    tok: &CommandToken<'_>,
    spec: Option<&CliSpec<'_>>,
    man_summary: Option<&str>,
    builtin_summary: Option<&str>,
    alloc: Alloc<'a>,
) -> Option<TokenExplanation<'a>> {
    with alloc = alloc {
        explain_token(tok, spec, man_summary, builtin_summary)
    }
}

fn explain_token<'a>(
    tok: &CommandToken<'_>,
    spec: Option<&CliSpec<'_>>,
    man_summary: Option<&str>,
    builtin_summary: Option<&str>,
) -> Option<TokenExplanation<'a>> using alloc: Alloc<'a> {
    match tok.role {
        TokenRole::Operator => Some(explain_operator_in(tok)),
        TokenRole::Redir => Some(explain_redir_in(tok)),
        TokenRole::Variable => Some(explain_variable_in(tok)),
        TokenRole::Command => explain_command_in(tok, spec, man_summary, builtin_summary),
        TokenRole::Subcommand => explain_subcommand_in(tok, spec, man_summary),
        TokenRole::Flag => explain_flag_in(tok, spec),
        TokenRole::FlagValue => {
            let flag = tok.for_flag.as_ref()?.as_str();
            explain_flag_value_in(tok, flag, spec, true)
        }
        TokenRole::Arg => {
            let flag = tok.for_flag.as_ref()?.as_str();
            explain_flag_value_in(tok, flag, spec, false)
        }
    }
}

fn explain_operator_in<'a>(tok: &CommandToken<'_>) -> TokenExplanation<'a> using alloc: Alloc<'a> {
    let summary = match tok.text.as_str() {
        "|" => "Pipe structured value or stdout into the next command stage",
        "&&" => "Run the next command only if the previous command exits with status 0",
        "||" => "Run the next command only if the previous command exits with a non-zero status",
        ";" => "Run the next command sequentially regardless of the previous exit status",
        "&" => "Run the preceding command in the background",
        _ => "Shell command separator",
    };
    TokenExplanation {
        alloc,
        badge: "PIPE",
        title: String::from_str(tok.text.as_str()),
        summary: String::from_str(summary),
        details: Vec::new(),
        source_note: String::from_str("shell syntax"),
    }
}

fn explain_redir_in<'a>(tok: &CommandToken<'_>) -> TokenExplanation<'a> using alloc: Alloc<'a> {
    let summary = match tok.text.as_str() {
        ">" => "Redirect stdout to a file (overwrite)",
        ">>" => "Redirect stdout to a file (append)",
        "2>" => "Redirect stderr to a file (overwrite)",
        "2>>" => "Redirect stderr to a file (append)",
        "2>&1" => "Merge stderr into stdout",
        "&>" => "Redirect both stdout and stderr to a file (overwrite)",
        "&>>" => "Redirect both stdout and stderr to a file (append)",
        "<" => "Read stdin from a file",
        "<<" => "Read stdin from a here-document",
        _ => "Shell I/O redirection",
    };
    TokenExplanation {
        alloc,
        badge: "REDIR",
        title: String::from_str(tok.text.as_str()),
        summary: String::from_str(summary),
        details: Vec::new(),
        source_note: String::from_str("shell syntax"),
    }
}

fn explain_variable_in<'a>(tok: &CommandToken<'_>) -> TokenExplanation<'a> using alloc: Alloc<'a> {
    let raw = tok.text.as_str();
    let norm = raw
        .strip_prefix("${")
        .and_then(|s| s.strip_suffix('}'))
        .or_else(|| raw.strip_prefix('$'))
        .unwrap_or(raw);

    let summary = if norm == "env" || norm.starts_with("env.") {
        "Environment variables record (e.g. $env.PATH, $env.HOME)"
    } else {
        match norm {
            "in" => "Structured pipeline input value from the previous stage",
            "last" => "Result value from the previous command",
            "_" => "Last argument of the previous command",
            "HOME" => "Current user's home directory path",
            "PATH" => "Colon-separated executable search path",
            "PWD" => "Current working directory path",
            "USER" => "Current logged-in username",
            "SHELL" => "Path to the user's login shell",
            "?" => "Exit status code of the most recently executed command",
            "$" => "Process ID (PID) of the current shell",
            _ => "Shell variable expansion",
        }
    };

    TokenExplanation {
        alloc,
        badge: "VAR",
        title: String::from_str(raw),
        summary: String::from_str(summary),
        details: Vec::new(),
        source_note: String::from_str("shell syntax"),
    }
}

fn explain_command_in<'a>(
    tok: &CommandToken<'_>,
    spec: Option<&CliSpec<'_>>,
    man_summary: Option<&str>,
    builtin_summary: Option<&str>,
) -> Option<TokenExplanation<'a>> using alloc: Alloc<'a> {
    let cmd = if !tok.cmd_base.as_str().is_empty() {
        tok.cmd_base.as_str()
    } else {
        tok.text.as_str()
    };

    let spec = spec.filter(|sp| !sp.is_empty());
    if let Some(bs) = builtin_summary.map(str::trim).filter(|s| !s.is_empty()) {
        let details = spec_count_details(spec)?;
        return Some(TokenExplanation {
            alloc,
            badge: "BUILTIN",
            title: String::from_str(cmd),
            summary: String::from_str(bs),
            details,
            source_note: String::from_str("blaze-sh builtin"),
        });
    }

    if let Some(ms) = man_summary.map(str::trim).filter(|s| !s.is_empty()) {
        let details = spec_count_details(spec)?;
        let mut note = String::from_str("man ");
        note.push_str(cmd);
        return Some(TokenExplanation {
            alloc,
            badge: "COMMAND",
            title: String::from_str(cmd),
            summary: String::from_str(ms),
            details,
            source_note: note,
        });
    }

    if let Some(curated) = curated_command_summary(cmd) {
        let details = spec_count_details(spec)?;
        let source_note = match spec {
            Some(sp) => spec_source_note(sp, tok),
            None => String::from_str("curated spec"),
        };
        return Some(TokenExplanation {
            alloc,
            badge: "COMMAND",
            title: String::from_str(cmd),
            summary: String::from_str(curated),
            details,
            source_note,
        });
    }

    let sp = spec?;
    let mut summary = FixedString::<96>::new();
    let result = match (sp.flags.len(), sp.subcommands.len()) {
        (f, 0) => write!(summary, "Command with {f} flags"),
        (0, s) => write!(summary, "Command with {s} subcommands"),
        (f, s) => write!(summary, "Command with {f} flags and {s} subcommands"),
    };
    if result.is_err() {
        return None;
    }
    Some(TokenExplanation {
        alloc,
        badge: "COMMAND",
        title: String::from_str(cmd),
        summary: String::from_str(summary.as_str()),
        details: Vec::new(),
        source_note: spec_source_note(sp, tok),
    })
}

fn spec_count_details(spec: Option<&CliSpec<'_>>) -> Option<Vec<ExplainLine>> using alloc: Alloc<'_> {
    let Some(sp) = spec else { return Some(Vec::new()) };
    let mut text = FixedString::<96>::new();
    let result = match (sp.flags.len(), sp.subcommands.len()) {
        (f, 0) => write!(text, "{f} flags available"),
        (0, s) => write!(text, "{s} subcommands available"),
        (f, s) => write!(text, "{f} flags, {s} subcommands available"),
    };
    if result.is_err() {
        return None;
    }
    let mut details = Vec::new();
    details.push(ExplainLine {
        tag: String::from_str("spec"),
        text: String::from_str(text.as_str()),
    });
    Some(details)
}

fn explain_subcommand_in<'a>(
    tok: &CommandToken<'_>,
    spec: Option<&CliSpec<'_>>,
    man_summary: Option<&str>,
) -> Option<TokenExplanation<'a>> using alloc: Alloc<'a> {
    let cmd = tok.cmd_base.as_str();
    let sub = tok.text.as_str();
    let mut title = String::new();
    if !cmd.is_empty() {
        title.push_str(cmd);
        title.push(' ');
    }
    title.push_str(sub);

    let spec_sub = spec.and_then(|sp| {
        sp.subcommands
            .iter()
            .find(|s| s.name.as_str() == sub)
            .map(|s| (sp, s))
    });

    if let Some((sp, s)) = spec_sub.filter(|(_, s)| !s.description.is_empty()) {
        let mut details = Vec::new();
        if let Some(ms) = man_summary.map(str::trim)
            .filter(|m| !m.is_empty() && *m != s.description.as_str())
        {
            details.push(ExplainLine {
                tag: String::from_str("man"),
                text: String::from_str(ms),
            });
        }
        return Some(TokenExplanation {
            alloc,
            badge: "SUBCOMMAND",
            title,
            summary: String::from_str(s.description.as_str()),
            details,
            source_note: spec_source_note(sp, tok),
        });
    }

    if let Some(ms) = man_summary.map(str::trim).filter(|m| !m.is_empty()) {
        let mut note = String::from_str("man ");
        if !cmd.is_empty() {
            note.push_str(cmd);
            note.push('-');
        }
        note.push_str(sub);
        return Some(TokenExplanation {
            alloc,
            badge: "SUBCOMMAND",
            title,
            summary: String::from_str(ms),
            details: Vec::new(),
            source_note: note,
        });
    }

    if let Some(curated) = curated_subcommand_summary(cmd, sub) {
        return Some(TokenExplanation {
            alloc,
            badge: "SUBCOMMAND",
            title,
            summary: String::from_str(curated),
            details: Vec::new(),
            source_note: String::from_str("curated spec"),
        });
    }

    if let Some((sp, _)) = spec_sub {
        let mut summary = String::from_str("Subcommand of ");
        summary.push_str(cmd);
        return Some(TokenExplanation {
            alloc,
            badge: "SUBCOMMAND",
            title,
            summary,
            details: Vec::new(),
            source_note: spec_source_note(sp, tok),
        });
    }

    title.free();
    None
}

fn explain_flag_in<'a>(
    tok: &CommandToken<'_>,
    spec: Option<&CliSpec<'_>>,
) -> Option<TokenExplanation<'a>> using alloc: Alloc<'a> {
    let raw = tok.text.as_str();
    let (flag_part, inline_val) = split_flag_eq(raw);

    // 1. Exact flag lookup in `spec.flags` (handles --long, --long=val, -s, and single-dash long flags).
    if let Some((sp, f)) = spec.and_then(|sp| find_flag(sp, flag_part).map(|f| (sp, f))) {
        return Some(build_matched_flag_explanation(
            raw,
            flag_part,
            inline_val,
            f,
            sp,
            tok,
        ));
    }

    // 2. Combined short flags such as `-rf`, `-la`, `-xvf`.
    let combined = inline_val.is_none()
        && flag_part.starts_with('-')
        && !flag_part.starts_with("--")
        && flag_part.len() > 2;
    if let Some(sp) = spec.filter(|_| combined) {
        let mut details = Vec::new();
        let mut matched_count = 0usize;
        let mut total_count = 0usize;
        let mut short_buf = [0u8; 5];
        short_buf[0] = b'-';

        // Index once for the whole group. Reverse insertion keeps the first
        // matching declaration, just like the single-flag lookup.
        let mut aliases = BTreeMap::new();
        for flag in sp.flags.iter().rev() {
            for alias in [flag.short.as_deref(), flag.long.as_deref()].into_iter().flatten() {
                aliases.insert(alias, flag);
            }
        }
        for ch in flag_part[1..].chars() {
            total_count += 1;
            let ch_len = ch.encode_utf8(&mut short_buf[1..]).len();
            let short_str = core::str::from_utf8(&short_buf[..1 + ch_len]).expect("ASCII dash and one encoded character");
            if let Some(&f) = aliases.get(short_str) {
                matched_count += 1;
                let desc = if !f.description.as_str().is_empty() {
                    f.description.as_str()
                } else if let Some(l) = f.long.as_ref() {
                    l.as_str()
                } else if let Some(h) = f.value_hint.as_ref() {
                    h.as_str()
                } else {
                    "Option flag"
                };
                details.push(ExplainLine {
                    tag: String::from_str(short_str),
                    text: String::from_str(desc),
                });
            } else {
                details.push(ExplainLine {
                    tag: String::from_str(short_str),
                    text: String::from_str("unrecognized flag"),
                });
            }
        }

        aliases.free();
        if matched_count > 0 {
            let mut summary = FixedString::<96>::new();
            if write!(summary, "Combined short flags ({total_count} options)").is_err() {
                details.drop_with_alloc_elems(alloc);
                return None;
            }
            return Some(TokenExplanation {
                alloc,
                badge: "FLAG",
                title: String::from_str(raw),
                summary: String::from_str(summary.as_str()),
                details,
                source_note: spec_source_note(sp, tok),
            });
        }
        details.drop_with_alloc_elems(alloc);
    }

    // 3. Inline `--flag=value` fallback when no spec entry matched.
    if let Some(val) = inline_val {
        let mut summary = String::from_str("Option ");
        summary.push_str(flag_part);
        if let Some(hint) = known_value_flag_hint(flag_part) {
            summary.push(' ');
            summary.push_str(hint);
        }
        let mut details = Vec::new();
        details.push(ExplainLine {
            tag: String::from_str("value"),
            text: String::from_str(val),
        });
        return Some(TokenExplanation {
            alloc,
            badge: "FLAG",
            title: String::from_str(raw),
            summary,
            details,
            source_note: String::from_str("command syntax"),
        });
    }

    // 4. Universal convention fallback for --help / -h / --version.
    let universal = match flag_part {
        "--help" | "-h" => Some("Display help information"),
        "--version" => Some("Print version information"),
        _ => None,
    };
    if let Some(desc) = universal {
        return Some(TokenExplanation {
            alloc,
            badge: "FLAG",
            title: String::from_str(raw),
            summary: String::from_str(desc),
            details: Vec::new(),
            source_note: String::from_str("command syntax"),
        });
    }

    None
}

fn build_matched_flag_explanation<'a>(
    raw: &str,
    flag_part: &str,
    inline_val: Option<&str>,
    f: &FlagSpec,
    sp: &CliSpec<'_>,
    tok: &CommandToken<'_>,
) -> TokenExplanation<'a> using alloc: Alloc<'a> {
    let summary = if !f.description.as_str().is_empty() {
        String::from_str(f.description.as_str())
    } else if let Some(h) = f.value_hint.as_ref() {
        let mut s = String::from_str("Takes ");
        s.push_str(h.as_str());
        s
    } else {
        let mut s = String::from_str("Option for ");
        s.push_str(tok.cmd_base.as_str());
        s
    };

    let mut details = Vec::new();
    if let Some(val) = inline_val {
        let mut text = String::from_str(val);
        if let Some(h) = f.value_hint.as_ref() {
            text.push_str(" (");
            text.push_str(h.as_str());
            text.push(')');
        }
        details.push(ExplainLine {
            tag: String::from_str("value"),
            text,
        });
    } else if let Some(h) = f.value_hint.as_ref() {
        details.push(ExplainLine {
            tag: String::from_str("takes"),
            text: String::from_str(h.as_str()),
        });
    }

    if let (Some(l), Some(s)) = (f.long.as_ref(), f.short.as_ref()) {
        let alias = if flag_part == l.as_str() {
            s.as_str()
        } else {
            l.as_str()
        };
        details.push(ExplainLine {
            tag: String::from_str("alias"),
            text: String::from_str(alias),
        });
    }

    TokenExplanation {
        alloc,
        badge: "FLAG",
        title: String::from_str(raw),
        summary,
        details,
        source_note: spec_source_note(sp, tok),
    }
}

fn explain_flag_value_in<'a>(
    tok: &CommandToken<'_>,
    flag: &str,
    spec: Option<&CliSpec<'_>>,
    allow_known_fallback: bool,
) -> Option<TokenExplanation<'a>> using alloc: Alloc<'a> {
    let matched = spec.and_then(|sp| find_flag(sp, flag));
    let spec_takes_value = matched.is_some_and(|f| f.value_hint.is_some());
    if !spec_takes_value && !(allow_known_fallback && is_known_value_flag(flag)) {
        return None;
    }

    let hint = matched
        .and_then(|f| f.value_hint.as_deref())
        .or_else(|| known_value_flag_hint(flag));

    let mut summary = String::from_str("Argument for ");
    summary.push_str(flag);
    if let Some(h) = hint {
        summary.push(' ');
        summary.push_str(h);
    }

    let mut details = Vec::new();
    if let Some(f) = matched.filter(|f| !f.description.is_empty()) {
        details.push(ExplainLine {
            tag: String::from_str(flag),
            text: String::from_str(f.description.as_str()),
        });
    }

    let source_note = match (spec, matched) {
        (Some(sp), Some(_)) => spec_source_note(sp, tok),
        (None, None) | (None, Some(_)) | (Some(_), None) => String::from_str("command syntax"),
    };

    Some(TokenExplanation {
        alloc,
        badge: "VALUE",
        title: String::from_str(tok.text.as_str()),
        summary,
        details,
        source_note,
    })
}

fn split_flag_eq(raw: &str) -> (&str, Option<&str>) {
    if let Some(eq) = raw.find('=').filter(|&eq| eq >= 2) {
        return (&raw[..eq], Some(&raw[eq + 1..]));
    }
    (raw, None)
}

fn find_flag<'a, 'b>(spec: &'b CliSpec<'a>, flag: &str) -> Option<&'b FlagSpec> {
    spec.flags.iter().find(|f| {
        f.long.as_deref() == Some(flag)
            || f.short.as_deref() == Some(flag)
    })
}

fn spec_source_note<'a>(spec: &CliSpec<'_>, tok: &CommandToken<'_>) -> String using alloc: Alloc<'a> {
    let cmd = if !spec.command.as_str().is_empty() {
        spec.command.as_str()
    } else {
        tok.cmd_base.as_str()
    };
    let mut out = String::new();
    match spec.source {
        SpecSource::Man => {
            out.push_str("man ");
            for ch in cmd.chars() {
                out.push(if ch == ' ' { '-' } else { ch });
            }
        }
        SpecSource::Help => {
            out.push_str(cmd);
            out.push_str(" --help");
        }
        SpecSource::Fish => out.push_str("fish completions"),
        SpecSource::Manual => out.push_str("curated spec"),
        SpecSource::Merged => out.push_str("man / --help"),
    }
    out
}

fn curated_command_summary(cmd: &str) -> Option<&'static str> {
    match cmd {
        "git" => Some("Distributed version control system"),
        "gh" => Some("GitHub command-line tool"),
        "cargo" => Some("Rust package manager and build tool"),
        "blaze" => Some("Incremental Rust compiler, runner, tester, and linter"),
        "rg" => Some("Recursively search directories for a regex pattern (ripgrep)"),
        "fd" => Some("Find files and directories quickly"),
        "ls" => Some("List directory contents"),
        "cd" => Some("Change the current working directory"),
        "cp" => Some("Copy files and directories"),
        "mv" => Some("Move or rename files and directories"),
        "rm" => Some("Remove files or directories"),
        "mkdir" => Some("Create directories"),
        "cat" => Some("Concatenate and print files"),
        "head" => Some("Output the first part of files"),
        "tail" => Some("Output the last part of files"),
        "grep" => Some("Search for patterns in files or stdin"),
        "find" => Some("Search for files in a directory hierarchy"),
        "sed" => Some("Stream editor for filtering and transforming text"),
        "awk" => Some("Pattern scanning and text processing language"),
        "sort" => Some("Sort lines of text files"),
        "uniq" => Some("Report or omit repeated adjacent lines"),
        "wc" => Some("Count lines, words, and bytes"),
        "xargs" => Some("Build and execute command lines from stdin"),
        "curl" => Some("Transfer data from or to a server"),
        "wget" => Some("Non-interactive network downloader"),
        "tar" => Some("Archive and extract files"),
        "ssh" => Some("OpenSSH remote login client"),
        "scp" => Some("Secure remote file copy over SSH"),
        "rsync" => Some("Fast incremental file transfer and sync"),
        "docker" => Some("Build, run, and manage containers"),
        "kubectl" => Some("Control Kubernetes clusters"),
        "npm" => Some("Node.js package manager"),
        "pnpm" => Some("Fast, disk-space-efficient Node.js package manager"),
        "bun" => Some("JavaScript/TypeScript runtime, bundler, and package manager"),
        "yarn" => Some("JavaScript package manager"),
        "brew" => Some("Homebrew package manager for macOS and Linux"),
        "rustup" => Some("Rust toolchain installer and version manager"),
        "jj" => Some("Jujutsu Git-compatible version control system"),
        "systemctl" => Some("Control the systemd system and service manager"),
        "tmux" => Some("Terminal multiplexer"),
        "ip" => Some("Show and manipulate routing, network devices, and interfaces"),
        "aws" => Some("Amazon Web Services command-line interface"),
        "gcloud" => Some("Google Cloud command-line interface"),
        "claude" => Some("Anthropic Claude Code CLI agent"),
        "jq" => Some("Command-line JSON processor"),
        "sudo" => Some("Execute a command as another user (typically root)"),
        "env" => Some("Run a command in a modified environment"),
        "time" => Some("Measure execution time of a command"),
        "ps" => Some("Report a snapshot of running processes"),
        "kill" => Some("Send a signal to a process"),
        "chmod" => Some("Change file mode bits (permissions)"),
        "chown" => Some("Change file owner and group"),
        "ln" => Some("Create hard or symbolic links between files"),
        "touch" => Some("Create empty files or update timestamps"),
        "df" => Some("Report filesystem disk space usage"),
        "du" => Some("Estimate file and directory disk usage"),
        "echo" => Some("Write arguments to standard output"),
        "printf" => Some("Format and print data"),
        "man" => Some("Display system reference manuals"),
        "which" => Some("Locate an executable in PATH"),
        "sort-by" => Some("Sort a structured table or list by column"),
        "where" => Some("Filter rows matching a predicate"),
        "select" => Some("Project specific columns from a table"),
        _ => None,
    }
}

fn curated_subcommand_summary(cmd: &str, sub: &str) -> Option<&'static str> {
    match (cmd, sub) {
        ("git", "status") => Some("Show the working tree status"),
        ("git", "diff") => Some("Show changes between commits, index, and working tree"),
        ("git", "log") => Some("Show commit logs"),
        ("git", "add") => Some("Add file contents to the staging index"),
        ("git", "commit") => Some("Record changes to the repository"),
        ("git", "push") => Some("Update remote refs along with associated objects"),
        ("git", "pull") => Some("Fetch from and integrate with another repository"),
        ("git", "fetch") => Some("Download objects and refs from another repository"),
        ("git", "clone") => Some("Clone a repository into a new directory"),
        ("git", "checkout") => Some("Switch branches or restore working tree files"),
        ("git", "switch") => Some("Switch branches"),
        ("git", "branch") => Some("List, create, or delete branches"),
        ("git", "rebase") => Some("Reapply commits on top of another base tip"),
        ("git", "merge") => Some("Join two or more development histories together"),
        ("git", "stash") => Some("Stash changes in a dirty working directory"),
        ("git", "reset") => Some("Reset current HEAD to the specified state"),
        ("cargo", "build") => Some("Compile the current package"),
        ("cargo", "check") => Some("Analyze the current package without building binaries"),
        ("cargo", "test") => Some("Run unit and integration tests"),
        ("cargo", "run") => Some("Run a binary or example of the local package"),
        ("cargo", "clippy") => Some("Run Clippy lints on the current package"),
        ("blaze", "run") => Some("Compile and run a workspace binary"),
        ("blaze", "test") => Some("Run workspace tests"),
        ("blaze", "check") => Some("Type-check and lint workspace crates"),
        ("blaze", "export") => Some("Export an optimized native binary"),
        ("docker", "ps") => Some("List containers"),
        ("docker", "run") => Some("Create and run a new container from an image"),
        ("docker", "build") => Some("Build an image from a Dockerfile"),
        ("docker", "exec") => Some("Execute a command in a running container"),
        ("kubectl", "get") => Some("Display one or many Kubernetes resources"),
        ("kubectl", "apply") => Some("Apply a configuration to a resource"),
        ("kubectl", "logs") => Some("Print the logs for a container in a pod"),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{Erased, Inline};

    use super::*;
    use crate::SubcommandSpec;

    fn make_flag(
        long: Option<&str>,
        short: Option<&str>,
        value_hint: Option<&str>,
        desc: &str,
    ) -> FlagSpec using alloc: Alloc<'_> {
        FlagSpec {
            long: long.map(|s| String::from_str(s)),
            short: short.map(|s| String::from_str(s)),
            value_hint: value_hint.map(|s| String::from_str(s)),
            description: String::from_str(desc),
        }
    }

    #[test]
    fn tokenizes_and_explains_git_log_pipeline_on_stack_alloc() {
        let buf = Inline::<65536>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();

        let src = "git log -n 4 --stat";
        let toks = tokenize_command_spans(src, alloc);
        assert_eq!(toks.len(), 5);

        // Exact UTF-8 byte spans match source slices
        for t in toks.iter() {
            assert_eq!(&src[t.start..t.end], t.text.as_str());
        }

        assert_eq!(toks[0].role, TokenRole::Command);
        assert_eq!(toks[0].cmd_base.as_str(), "git");
        assert!(toks[0].subcmd.is_none());

        assert_eq!(toks[1].role, TokenRole::Subcommand);
        assert_eq!(toks[1].cmd_base.as_str(), "git");
        assert_eq!(toks[1].subcmd.as_deref(), Some("log"));

        assert_eq!(toks[2].role, TokenRole::Flag);
        assert_eq!(toks[2].subcmd.as_deref(), Some("log"));

        assert_eq!(toks[3].role, TokenRole::FlagValue);
        assert_eq!(toks[3].text.as_str(), "4");
        assert_eq!(toks[3].subcmd.as_deref(), Some("log"));
        assert_eq!(toks[3].for_flag.as_deref(), Some("-n"));

        assert_eq!(toks[4].role, TokenRole::Flag);
        assert_eq!(toks[4].text.as_str(), "--stat");
        assert_eq!(toks[4].subcmd.as_deref(), Some("log"));

        // Build git-log man spec
        let mut spec = CliSpec::empty_in("git log", SpecSource::Man, alloc);
        with alloc = alloc {
            spec.flags.push(make_flag(
                Some("--max-count"),
                Some("-n"),
                Some("<number>"),
                "Limit the number of commits to output",
            ));
            spec.flags.push(make_flag(
                Some("--stat"),
                None,
                None,
                "Generate a diffstat",
            ));
        }

        // Subcommand explanation from man_summary
        let sub_exp = explain_token_in(&toks[1], None, Some("Show commit logs"), None, alloc)
            .expect("subcommand explanation");
        assert_eq!(sub_exp.badge, "SUBCOMMAND");
        assert_eq!(sub_exp.title.as_str(), "git log");
        assert_eq!(sub_exp.summary.as_str(), "Show commit logs");
        assert_eq!(sub_exp.source_note.as_str(), "man git-log");

        // FlagValue explanation for `4` after `-n`
        let val_exp = explain_token_in(&toks[3], Some(&spec), None, None, alloc)
            .expect("flag value explanation");
        assert_eq!(val_exp.badge, "VALUE");
        assert_eq!(val_exp.title.as_str(), "4");
        assert_eq!(val_exp.summary.as_str(), "Argument for -n <number>");
        assert_eq!(val_exp.details.len(), 1);
        assert_eq!(val_exp.details[0].tag.as_str(), "-n");
        assert_eq!(
            val_exp.details[0].text.as_str(),
            "Limit the number of commits to output"
        );
        assert_eq!(val_exp.source_note.as_str(), "man git-log");

        // Flag explanation for `--stat`
        let flag_exp = explain_token_in(&toks[4], Some(&spec), None, None, alloc)
            .expect("stat flag explanation");
        assert_eq!(flag_exp.badge, "FLAG");
        assert_eq!(flag_exp.title.as_str(), "--stat");
        assert_eq!(flag_exp.summary.as_str(), "Generate a diffstat");
        assert_eq!(flag_exp.source_note.as_str(), "man git-log");
        toks.drop_with(alloc);
    }

    #[test]
    fn explains_combined_short_flags_and_skips_plain_args() {
        let buf = Inline::<65536>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();

        let src = "rm -rf foo";
        let toks = tokenize_command_spans(src, alloc);
        assert_eq!(toks.len(), 3);
        assert_eq!(toks[0].role, TokenRole::Command);
        assert_eq!(toks[1].role, TokenRole::Flag);
        assert_eq!(toks[1].text.as_str(), "-rf");
        assert_eq!(toks[2].role, TokenRole::Arg);
        assert_eq!(toks[2].for_flag.as_deref(), Some("-rf"));

        let mut spec = CliSpec::empty_in("rm", SpecSource::Man, alloc);
        with alloc = alloc {
            spec.flags.push(make_flag(
                Some("--recursive"),
                Some("-r"),
                None,
                "Remove directories and their contents recursively",
            ));
            spec.flags.push(make_flag(
                Some("--force"),
                Some("-f"),
                None,
                "Ignore nonexistent files and never prompt",
            ));
        }

        let exp = explain_token_in(&toks[1], Some(&spec), None, None, alloc)
            .expect("combined flag explanation");
        assert_eq!(exp.badge, "FLAG");
        assert_eq!(exp.title.as_str(), "-rf");
        assert_eq!(exp.details.len(), 2);
        assert_eq!(exp.details[0].tag.as_str(), "-r");
        assert!(exp.details[0].text.as_str().contains("recursively"));
        assert_eq!(exp.details[1].tag.as_str(), "-f");
        assert!(exp.details[1].text.as_str().contains("never prompt"));
        assert_eq!(exp.source_note.as_str(), "man rm");

        // Plain filename `foo` must return None (no noisy tooltip)
        assert!(explain_token_in(&toks[2], Some(&spec), None, None, alloc).is_none());
        toks.drop_with(alloc);
    }

    #[test]
    fn explains_inline_eq_flag_and_spec_driven_arg_value() {
        let buf = Inline::<65536>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();

        let src = "git clone --depth=1 --origin upstream https://example.com/repo";
        let toks = tokenize_command_spans(src, alloc);
        assert_eq!(toks.len(), 6);
        assert_eq!(toks[2].role, TokenRole::Flag);
        assert_eq!(toks[2].text.as_str(), "--depth=1");
        // `--depth=1` contains `=`, so next token is `--origin` (Flag), not FlagValue.
        assert_eq!(toks[3].role, TokenRole::Flag);
        assert_eq!(toks[3].text.as_str(), "--origin");
        // `--origin` is not in the hardcoded list, so `upstream` is Arg with for_flag = Some("--origin")
        assert_eq!(toks[4].role, TokenRole::Arg);
        assert_eq!(toks[4].for_flag.as_deref(), Some("--origin"));
        // URL has no preceding flag
        assert_eq!(toks[5].role, TokenRole::Arg);
        assert!(toks[5].for_flag.is_none());

        let mut spec = CliSpec::empty_in("git clone", SpecSource::Help, alloc);
        with alloc = alloc {
            spec.flags.push(make_flag(
                Some("--depth"),
                None,
                Some("<depth>"),
                "Create a shallow clone with history truncated to <depth> commits",
            ));
            spec.flags.push(make_flag(
                Some("--origin"),
                Some("-o"),
                Some("<name>"),
                "Use <name> instead of origin to track upstream",
            ));
        }

        let depth_exp = explain_token_in(&toks[2], Some(&spec), None, None, alloc)
            .expect("--depth=1 explanation");
        assert_eq!(depth_exp.badge, "FLAG");
        assert_eq!(depth_exp.title.as_str(), "--depth=1");
        assert!(depth_exp.summary.as_str().contains("shallow clone"));
        assert!(depth_exp.details.iter().any(|d| d.tag.as_str() == "value" && d.text.as_str() == "1 (<depth>)"));
        assert_eq!(depth_exp.source_note.as_str(), "git clone --help");

        // `upstream` has role Arg, but `spec` says `--origin` takes `<name>` -> explained as VALUE!
        let origin_val_exp = explain_token_in(&toks[4], Some(&spec), None, None, alloc)
            .expect("spec-driven arg value");
        assert_eq!(origin_val_exp.badge, "VALUE");
        assert_eq!(origin_val_exp.summary.as_str(), "Argument for --origin <name>");
        assert_eq!(origin_val_exp.details[0].tag.as_str(), "--origin");

        // Plain positional URL returns None
        assert!(explain_token_in(&toks[5], Some(&spec), None, None, alloc).is_none());
        toks.drop_with(alloc);
    }

    #[test]
    fn tokenizes_pipes_builtins_redirs_vars_wrappers_and_quotes() {
        let buf = Inline::<65536>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();

        let src = "ls -l | sort-by size -r";
        let toks = tokenize_command_spans(src, alloc);
        assert_eq!(toks.len(), 6);
        assert_eq!(toks[0].role, TokenRole::Command);
        assert_eq!(toks[0].cmd_base.as_str(), "ls");
        assert_eq!(toks[1].role, TokenRole::Flag);
        assert_eq!(toks[2].role, TokenRole::Operator);
        assert_eq!(toks[2].text.as_str(), "|");
        assert_eq!(toks[3].role, TokenRole::Command);
        assert_eq!(toks[3].cmd_base.as_str(), "sort-by");
        assert_eq!(toks[4].role, TokenRole::Arg);
        assert_eq!(toks[5].role, TokenRole::Flag);
        assert_eq!(toks[5].cmd_base.as_str(), "sort-by");

        let pipe_exp = explain_token_in(&toks[2], None, None, None, alloc).expect("pipe");
        assert_eq!(pipe_exp.badge, "PIPE");
        assert_eq!(pipe_exp.title.as_str(), "|");
        assert_eq!(pipe_exp.source_note.as_str(), "shell syntax");

        let builtin_exp = explain_token_in(
            &toks[3],
            None,
            None,
            Some("Sort structured table rows by column"),
            alloc,
        )
        .expect("builtin");
        assert_eq!(builtin_exp.badge, "BUILTIN");
        assert_eq!(builtin_exp.title.as_str(), "sort-by");
        assert_eq!(builtin_exp.source_note.as_str(), "blaze-sh builtin");

        // Env assignment, wrapper, path prefix, caret prefix, quotes, redir, variable
        let complex = r#"RUST_LOG=debug sudo /usr/bin/^git -C "/tmp/my \"repo\"" commit -m 'fix it' 2>&1 && echo $HOME"#;
        let ctoks = tokenize_command_spans(complex, alloc);
        for t in ctoks.iter() {
            assert_eq!(&complex[t.start..t.end], t.text.as_str());
        }
        assert_eq!(ctoks[0].role, TokenRole::Arg); // RUST_LOG=debug
        assert_eq!(ctoks[1].role, TokenRole::Command); // sudo
        assert_eq!(ctoks[1].cmd_base.as_str(), "sudo");
        assert_eq!(ctoks[2].role, TokenRole::Command); // /usr/bin/^git
        assert_eq!(ctoks[2].cmd_base.as_str(), "git");
        assert_eq!(ctoks[3].role, TokenRole::Flag); // -C
        assert_eq!(ctoks[4].role, TokenRole::FlagValue); // "/tmp/my \"repo\""
        assert_eq!(ctoks[4].for_flag.as_deref(), Some("-C"));
        assert_eq!(ctoks[5].role, TokenRole::Subcommand); // commit
        assert_eq!(ctoks[5].subcmd.as_deref(), Some("commit"));
        assert_eq!(ctoks[6].role, TokenRole::Flag); // -m
        assert_eq!(ctoks[7].role, TokenRole::FlagValue); // 'fix it'
        assert_eq!(ctoks[7].for_flag.as_deref(), Some("-m"));
        assert_eq!(ctoks[8].role, TokenRole::Redir); // 2>&1
        assert_eq!(ctoks[9].role, TokenRole::Operator); // &&
        assert_eq!(ctoks[10].role, TokenRole::Command); // echo
        assert_eq!(ctoks[11].role, TokenRole::Variable); // $HOME

        let redir_exp = explain_token_in(&ctoks[8], None, None, None, alloc).expect("redir");
        assert_eq!(redir_exp.badge, "REDIR");
        assert!(redir_exp.summary.as_str().contains("stderr"));

        let var_exp = explain_token_in(&ctoks[11], None, None, None, alloc).expect("var");
        assert_eq!(var_exp.badge, "VAR");
        assert!(var_exp.summary.as_str().contains("home directory"));
        ctoks.drop_with(alloc);
        toks.drop_with(alloc);

        let fds = tokenize_command_spans("echo >&2 3<&0 2>&10 'a&b' & git", alloc);
        assert_eq!(fds[1].text.as_str(), ">&");
        assert_eq!(fds[3].text.as_str(), "3<&");
        assert_eq!(fds[5].text.as_str(), "2>&");
        assert_eq!(fds[6].text.as_str(), "10");
        assert_eq!(fds[7].cmd_base.as_str(), "echo");
        assert_eq!(fds[8].role, TokenRole::Operator);
        assert_eq!(fds[9].role, TokenRole::Command);
        fds.drop_with(alloc);
    }

    #[test]
    fn explains_subcommand_from_spec_and_command_from_spec_only() {
        let buf = Inline::<65536>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();

        let toks = tokenize_command_spans("cargo test", alloc);
        let mut spec = CliSpec::empty_in("cargo", SpecSource::Help, alloc);
        with alloc = alloc {
            spec.subcommands.push(SubcommandSpec {
                name: String::from_str("test"),
                description: String::from_str("Execute all unit and integration tests"),
            });
        }
        let sub_exp = explain_token_in(&toks[1], Some(&spec), None, None, alloc).expect("sub");
        assert_eq!(sub_exp.badge, "SUBCOMMAND");
        assert_eq!(sub_exp.title.as_str(), "cargo test");
        assert_eq!(
            sub_exp.summary.as_str(),
            "Execute all unit and integration tests"
        );
        assert_eq!(sub_exp.source_note.as_str(), "cargo --help");

        // Unknown command with a parsed spec falls back to flag/subcommand count summary
        let custom_toks = tokenize_command_spans("mytool --fast", alloc);
        let mut custom_spec = CliSpec::empty_in("mytool", SpecSource::Fish, alloc);
        with alloc = alloc {
            custom_spec.flags.push(make_flag(
                Some("--fast"),
                None,
                None,
                "Enable fast mode",
            ));
        }
        let cmd_exp =
            explain_token_in(&custom_toks[0], Some(&custom_spec), None, None, alloc).expect("cmd");
        assert_eq!(cmd_exp.badge, "COMMAND");
        assert_eq!(cmd_exp.summary.as_str(), "Command with 1 flags");
        assert_eq!(cmd_exp.source_note.as_str(), "fish completions");
        custom_toks.drop_with(alloc);
        toks.drop_with(alloc);
    }

    #[test]
    fn handles_utf8_escapes_double_dash_wrapper_flags_and_priority() {
        let buf = Inline::<65536>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();

        // Multibyte UTF-8 + escaped space + operators + redirections + variables
        let src = r#"cat my\ café.txt > out.log || echo $in ; rm -- -file"#;
        let toks = tokenize_command_spans(src, alloc);
        for t in toks.iter() {
            assert_eq!(&src[t.start..t.end], t.text.as_str());
        }
        assert_eq!(toks[0].role, TokenRole::Command); // cat
        assert_eq!(toks[1].role, TokenRole::Arg); // my\ café.txt
        assert_eq!(toks[1].text.as_str(), r"my\ café.txt");
        assert_eq!(toks[2].role, TokenRole::Redir); // >
        assert_eq!(toks[3].role, TokenRole::Arg); // out.log
        assert_eq!(toks[4].role, TokenRole::Operator); // ||
        assert_eq!(toks[5].role, TokenRole::Command); // echo
        assert_eq!(toks[6].role, TokenRole::Variable); // $in
        assert_eq!(toks[7].role, TokenRole::Operator); // ;
        assert_eq!(toks[8].role, TokenRole::Command); // rm
        assert_eq!(toks[9].role, TokenRole::Arg); // --
        assert_eq!(toks[10].role, TokenRole::Arg); // -file (after --, not a flag!)

        // Wrapper flags before wrapped command
        let wtoks = tokenize_command_spans("sudo -u root ls -la", alloc);
        assert_eq!(wtoks[0].role, TokenRole::Command);
        assert_eq!(wtoks[0].cmd_base.as_str(), "sudo");
        assert_eq!(wtoks[1].role, TokenRole::Flag);
        assert_eq!(wtoks[1].cmd_base.as_str(), "sudo");
        assert_eq!(wtoks[2].role, TokenRole::FlagValue);
        assert_eq!(wtoks[2].cmd_base.as_str(), "sudo");
        assert_eq!(wtoks[2].for_flag.as_deref(), Some("-u"));
        assert_eq!(wtoks[3].role, TokenRole::Command);
        assert_eq!(wtoks[3].cmd_base.as_str(), "ls");
        assert_eq!(wtoks[4].role, TokenRole::Flag);
        assert_eq!(wtoks[4].cmd_base.as_str(), "ls");

        // Command precedence: builtin > man_summary > curated
        let e_builtin = explain_token_in(
            &wtoks[3],
            None,
            Some("man ls summary"),
            Some("builtin ls summary"),
            alloc,
        )
        .expect("builtin priority");
        assert_eq!(e_builtin.badge, "BUILTIN");
        assert_eq!(e_builtin.summary.as_str(), "builtin ls summary");
        assert_eq!(e_builtin.source_note.as_str(), "blaze-sh builtin");

        let e_man =
            explain_token_in(&wtoks[3], None, Some("man ls summary"), None, alloc).expect("man");
        assert_eq!(e_man.badge, "COMMAND");
        assert_eq!(e_man.summary.as_str(), "man ls summary");
        assert_eq!(e_man.source_note.as_str(), "man ls");

        let e_curated = explain_token_in(&wtoks[3], None, None, None, alloc).expect("curated");
        assert_eq!(e_curated.badge, "COMMAND");
        assert_eq!(e_curated.summary.as_str(), "List directory contents");

        // `||`, `;`, `>`, `$in` explanations
        assert!(explain_token_in(&toks[4], None, None, None, alloc)
            .expect("or")
            .summary
            .as_str()
            .contains("non-zero"));
        assert!(explain_token_in(&toks[7], None, None, None, alloc)
            .expect("semi")
            .summary
            .as_str()
            .contains("sequentially"));
        assert!(explain_token_in(&toks[2], None, None, None, alloc)
            .expect("gt")
            .summary
            .as_str()
            .contains("stdout"));
        assert!(explain_token_in(&toks[6], None, None, None, alloc)
            .expect("in")
            .summary
            .as_str()
            .contains("pipeline"));
        wtoks.drop_with(alloc);
        toks.drop_with(alloc);
    }
}
