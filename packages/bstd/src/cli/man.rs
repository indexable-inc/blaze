//! Sans-IO groff/mandoc roff man-page generator for [`crate::cli::CommandSpec`].
//!
//! Renders single man pages directly into any [`core::fmt::Write`] with zero heap allocation
//! ([`render_man_into`]), or generates the full hierarchy of root and subcommand man pages
//! (`cmd.1`, `cmd-sub.1`, `cmd-sub-leaf.1`, ...) iteratively up to [`MAX_SUBCOMMAND_DEPTH`]
//! ([`render_all_man_pages_in`]).

use core::alloc::Allocator;
use core::fmt::{self, Write as _};

use blaze_own::{AllocFailure, DropWith, Erased, LinearGuard, String, Vec, cap};

use super::{
    CommandSpec, MAX_SUBCOMMAND_DEPTH, PossibleValue, TryStringWriter, has_long, has_short,
    has_visible_possible_values,
};

/// Metadata placed into the `.TH` header and `.SH SEE ALSO` cross-references of generated man pages.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ManOptions<'a> {
    /// Manual section number or tag (typically `"1"` for user commands).
    pub section: &'a str = "1",
    /// Optional release date string (for example `"2026-11-30"`).
    pub date: &'a str = "",
    /// Optional source/package banner (for example `"blaze 0.2.0"`).
    pub source: &'a str = "",
    /// Optional manual title (for example `"Blaze User Manual"`).
    pub manual: &'a str = "",
}

impl Default for ManOptions<'_> {
    fn default() -> Self {
        Self { .. }
    }
}

/// One generated man page produced by [`render_all_man_pages_in`].
pub struct ManPage<A: Allocator> {
    /// Target filename (for example `"blaze.1"` or `"blaze-cache-gc.1"`).
    pub filename: String<A>,
    /// Complete groff/mandoc roff document text.
    pub content: String<A>,
}

impl<A: Allocator> fmt::Debug for ManPage<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ManPage")
            .field("filename", &self.filename.as_str())
            .field("content_len", &self.content.len())
            .finish()
    }
}

impl<A: Allocator> PartialEq for ManPage<A> {
    fn eq(&self, other: &Self) -> bool {
        self.filename.as_str() == other.filename.as_str()
            && self.content.as_str() == other.content.as_str()
    }
}

impl<A: Allocator> Eq for ManPage<A> {}

/// Escape arbitrary UTF-8 text for safe inclusion in roff body text.
///
/// - Escapes `\` as `\e` and `-` as `\-`.
/// - Prefixes any line starting with `.` or `'` with `\&` so groff/mandoc never interprets
///   user prose as a control request.
/// - Normalizes `\r\n` / `\r` line endings to `\n`.
pub fn escape_roff_into<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    let mut at_line_start = true;
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\r' {
            if chars.peek() == Some(&'\n') {
                let _ = chars.next();
            }
            out.write_char('\n')?;
            at_line_start = true;
            continue;
        }
        if ch == '\n' {
            out.write_char('\n')?;
            at_line_start = true;
            continue;
        }
        if at_line_start && (ch == '.' || ch == '\'') {
            out.write_str("\\&")?;
        }
        at_line_start = false;
        match ch {
            '\\' => out.write_str("\\e")?,
            '-' => out.write_str("\\-")?,
            _ => out.write_char(ch)?,
        }
    }
    Ok(())
}

/// Escape arbitrary UTF-8 text for roff into a freshly allocated [`String`] in `alloc`.
pub fn escape_roff_in<A: Allocator + Copy>(
    text: &str,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut buf = String::new_in(alloc);
    let mut writer = TryStringWriter { buf: &mut buf, err: None };
    if escape_roff_into(text, &mut writer).is_err() {
        let len = writer.buf.len();
        return Err(writer.err.unwrap_or(AllocFailure::CapacityOverflow {
            what: "bstd::cli::man::escape_roff_in",
            len,
            additional: 1,
        }));
    }
    Ok(buf)
}

/// Escape single-line roff text, collapsing newlines to spaces.
fn escape_roff_inline<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    let mut prev_space = false;
    for ch in text.chars() {
        match ch {
            '\r' | '\n' => {
                if !prev_space {
                    out.write_char(' ')?;
                    prev_space = true;
                }
            }
            '\\' => {
                out.write_str("\\e")?;
                prev_space = false;
            }
            '-' => {
                out.write_str("\\-")?;
                prev_space = false;
            }
            _ => {
                out.write_char(ch)?;
                prev_space = ch == ' ';
            }
        }
    }
    Ok(())
}

/// Escape a quoted `.TH` header argument (collapses newlines and doubles `"`).
fn escape_th_quoted<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    for ch in text.chars() {
        match ch {
            '\r' | '\n' => out.write_char(' ')?,
            '"' => out.write_str("\"\"")?,
            '\\' => out.write_str("\\e")?,
            _ => out.write_char(ch)?,
        }
    }
    Ok(())
}

fn write_upper_hyphen_path<W: fmt::Write>(path: &[&str], out: &mut W) -> fmt::Result {
    for (idx, seg) in path.iter().enumerate() {
        if idx > 0 {
            out.write_char('-')?;
        }
        for ch in seg.chars() {
            out.write_char(ch.to_ascii_uppercase())?;
        }
    }
    Ok(())
}

fn write_hyphen_path_roff<W: fmt::Write>(path: &[&str], out: &mut W) -> fmt::Result {
    for (idx, seg) in path.iter().enumerate() {
        if idx > 0 {
            out.write_str("\\-")?;
        }
        escape_roff_inline(seg, out)?;
    }
    Ok(())
}

fn write_space_path_roff<W: fmt::Write>(path: &[&str], out: &mut W) -> fmt::Result {
    for (idx, seg) in path.iter().enumerate() {
        if idx > 0 {
            out.write_char(' ')?;
        }
        escape_roff_inline(seg, out)?;
    }
    Ok(())
}

fn write_paragraphs_roff<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    let mut first_para = true;
    let mut blank_pending = false;
    for raw_line in text.split('\n') {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if line.trim().is_empty() {
            if !first_para {
                blank_pending = true;
            }
            continue;
        }
        if blank_pending {
            out.write_str(".PP\n")?;
            blank_pending = false;
        }
        first_para = false;
        escape_roff_into(line, out)?;
        out.write_char('\n')?;
    }
    Ok(())
}

fn write_possible_values_roff<W: fmt::Write>(
    values: &[PossibleValue<'_>],
    out: &mut W,
) -> fmt::Result {
    out.write_str("[\\fIpossible values: \\fR")?;
    let mut first = true;
    for pv in values {
        if pv.hidden {
            continue;
        }
        if !first {
            out.write_str(", ")?;
        }
        first = false;
        escape_roff_inline(pv.name, out)?;
    }
    out.write_char(']')
}

/// Render a groff/mandoc roff man page for `spec` at command `path` into `out`.
pub fn render_man_into<W: fmt::Write>(
    spec: &CommandSpec<'_>,
    path: &[&str],
    opts: &ManOptions<'_>,
    out: &mut W,
) -> fmt::Result {
    let fallback_path = [spec.name];
    let effective_path = if path.is_empty() { &fallback_path[..] } else { path };
    let section = if opts.section.is_empty() { "1" } else { opts.section };

    // Portable ASCII apostrophe string register (standard groff/mandoc preamble).
    out.write_str(".ie \\n(.g .ds Aq \\(aq\n")?;
    out.write_str(".el .ds Aq '\n")?;

    // .TH <TITLE> <SECTION> "<DATE>" "<SOURCE>" "<MANUAL>"
    out.write_str(".TH ")?;
    write_upper_hyphen_path(effective_path, out)?;
    out.write_char(' ')?;
    escape_th_quoted(section, out)?;
    out.write_str(" \"")?;
    escape_th_quoted(opts.date, out)?;
    out.write_str("\" \"")?;
    if !opts.source.is_empty() {
        escape_th_quoted(opts.source, out)?;
    } else if let Some(ver) = spec.version {
        escape_th_quoted(spec.name, out)?;
        out.write_char(' ')?;
        escape_th_quoted(ver, out)?;
    }
    out.write_str("\" \"")?;
    escape_th_quoted(opts.manual, out)?;
    out.write_str("\"\n")?;

    // .SH NAME
    out.write_str(".SH NAME\n")?;
    write_hyphen_path_roff(effective_path, out)?;
    if !spec.about.is_empty() {
        out.write_str(" \\- ")?;
        escape_roff_inline(spec.about, out)?;
    }
    out.write_char('\n')?;

    // .SH SYNOPSIS
    let has_visible_subcommands = spec.subcommands.iter().any(|s| !s.hidden);
    out.write_str(".SH SYNOPSIS\n")?;
    out.write_str(".B ")?;
    write_space_path_roff(effective_path, out)?;
    out.write_char('\n')?;
    if !spec.usage_args.is_empty() {
        escape_roff_inline(spec.usage_args, out)?;
        out.write_char('\n')?;
    } else {
        out.write_str("[OPTIONS]")?;
        for pos in spec.positionals {
            out.write_char(' ')?;
            if pos.required {
                out.write_char('<')?;
                escape_roff_inline(pos.name, out)?;
                out.write_char('>')?;
            } else {
                out.write_char('[')?;
                escape_roff_inline(pos.name, out)?;
                out.write_char(']')?;
            }
            if pos.multiple {
                out.write_str("...")?;
            }
        }
        if has_visible_subcommands {
            out.write_str(" [COMMAND]")?;
        }
        out.write_char('\n')?;
    }

    // .SH DESCRIPTION
    let desc = if !spec.long_about.is_empty() { spec.long_about } else { spec.about };
    if !desc.is_empty() {
        out.write_str(".SH DESCRIPTION\n")?;
        write_paragraphs_roff(desc, out)?;
    }

    // .SH OPTIONS
    let show_builtin_help = !has_long(spec, "help");
    let show_builtin_version = spec.version.is_some() && !has_long(spec, "version");
    let help_short = if has_short(spec, 'h') { None } else { Some('h') };
    let version_short = if has_short(spec, 'V') { None } else { Some('V') };

    out.write_str(".SH OPTIONS\n")?;
    for f in spec.flags {
        if f.hidden {
            continue;
        }
        out.write_str(".TP\n")?;
        if let Some(ch) = f.short {
            write!(out, "\\fB\\-{ch}\\fR, ")?;
        }
        out.write_str("\\fB\\-\\-")?;
        escape_roff_inline(f.long, out)?;
        out.write_str("\\fR\n")?;
        if !f.help.is_empty() {
            escape_roff_into(f.help, out)?;
            out.write_char('\n')?;
        }
    }
    for o in spec.opts {
        if o.hidden {
            continue;
        }
        out.write_str(".TP\n")?;
        if let Some(ch) = o.short {
            write!(out, "\\fB\\-{ch}\\fR, ")?;
        }
        out.write_str("\\fB\\-\\-")?;
        escape_roff_inline(o.long, out)?;
        out.write_str("\\fR \\fI<")?;
        escape_roff_inline(o.value_name, out)?;
        out.write_str(">\\fR\n")?;
        let mut wrote_body = false;
        if !o.help.is_empty() {
            escape_roff_into(o.help, out)?;
            wrote_body = true;
        }
        if has_visible_possible_values(o.possible_values) {
            if wrote_body {
                out.write_char(' ')?;
            }
            write_possible_values_roff(o.possible_values, out)?;
            wrote_body = true;
        }
        if let Some(def) = o.default {
            if wrote_body {
                out.write_char(' ')?;
            }
            out.write_str("[default: ")?;
            escape_roff_inline(def, out)?;
            out.write_char(']')?;
            wrote_body = true;
        }
        if let Some(env_var) = o.env {
            if wrote_body {
                out.write_char(' ')?;
            }
            out.write_str("[env: ")?;
            escape_roff_inline(env_var, out)?;
            out.write_char(']')?;
            wrote_body = true;
        }
        if o.required && o.default.is_none() {
            if wrote_body {
                out.write_char(' ')?;
            }
            out.write_str("[required]")?;
            wrote_body = true;
        }
        if wrote_body {
            out.write_char('\n')?;
        }
    }
    if show_builtin_help {
        out.write_str(".TP\n")?;
        if let Some(ch) = help_short {
            write!(out, "\\fB\\-{ch}\\fR, ")?;
        }
        out.write_str("\\fB\\-\\-help\\fR\nPrint help\n")?;
    }
    if show_builtin_version {
        out.write_str(".TP\n")?;
        if let Some(ch) = version_short {
            write!(out, "\\fB\\-{ch}\\fR, ")?;
        }
        out.write_str("\\fB\\-\\-version\\fR\nPrint version\n")?;
    }

    // .SH ARGUMENTS
    if !spec.positionals.is_empty() {
        out.write_str(".SH ARGUMENTS\n")?;
        for pos in spec.positionals {
            out.write_str(".TP\n")?;
            if pos.required {
                out.write_str("\\fI<")?;
                escape_roff_inline(pos.name, out)?;
                out.write_str(">\\fR")?;
            } else {
                out.write_str("[\\fI")?;
                escape_roff_inline(pos.name, out)?;
                out.write_str("\\fR]")?;
            }
            if pos.multiple {
                out.write_str("...")?;
            }
            out.write_char('\n')?;
            let mut wrote_body = false;
            if !pos.help.is_empty() {
                escape_roff_into(pos.help, out)?;
                wrote_body = true;
            }
            if has_visible_possible_values(pos.possible_values) {
                if wrote_body {
                    out.write_char(' ')?;
                }
                write_possible_values_roff(pos.possible_values, out)?;
                wrote_body = true;
            }
            if wrote_body {
                out.write_char('\n')?;
            }
        }
    }

    // .SH SUBCOMMANDS
    if has_visible_subcommands {
        out.write_str(".SH SUBCOMMANDS\n")?;
        for sub in spec.subcommands {
            if sub.hidden {
                continue;
            }
            out.write_str(".TP\n\\fB")?;
            write_hyphen_path_roff(effective_path, out)?;
            out.write_str("\\-")?;
            escape_roff_inline(sub.name, out)?;
            out.write_str("\\fR(")?;
            escape_roff_inline(section, out)?;
            out.write_str(")\n")?;
            let mut wrote_body = false;
            if !sub.about.is_empty() {
                escape_roff_into(sub.about, out)?;
                wrote_body = true;
            }
            if !sub.aliases.is_empty() {
                if wrote_body {
                    out.write_char(' ')?;
                }
                out.write_str("[aliases: ")?;
                for (i, alias) in sub.aliases.iter().enumerate() {
                    if i > 0 {
                        out.write_str(", ")?;
                    }
                    escape_roff_inline(alias, out)?;
                }
                out.write_char(']')?;
                wrote_body = true;
            }
            if wrote_body {
                out.write_char('\n')?;
            }
        }
    }

    // .SH EXAMPLES
    if !spec.examples.is_empty() {
        out.write_str(".SH EXAMPLES\n")?;
        out.write_str(".nf\n.RS 4\n")?;
        for ex in spec.examples {
            escape_roff_into(ex, out)?;
            out.write_char('\n')?;
        }
        out.write_str(".RE\n.fi\n")?;
    }

    // Optional footer notes.
    if !spec.after_help.is_empty() {
        out.write_str(".SH NOTES\n")?;
        write_paragraphs_roff(spec.after_help, out)?;
    }

    // .SH SEE ALSO
    let has_parent = effective_path.len() > 1;
    if has_parent || has_visible_subcommands {
        out.write_str(".SH SEE ALSO\n")?;
        let mut first = true;
        if has_parent {
            let parent_path = effective_path.get(..effective_path.len() - 1).unwrap_or(&[]);
            out.write_str("\\fB")?;
            write_hyphen_path_roff(parent_path, out)?;
            out.write_str("\\fR(")?;
            escape_roff_inline(section, out)?;
            out.write_char(')')?;
            first = false;
        }
        for sub in spec.subcommands {
            if sub.hidden {
                continue;
            }
            if !first {
                out.write_str(", ")?;
            }
            first = false;
            out.write_str("\\fB")?;
            write_hyphen_path_roff(effective_path, out)?;
            out.write_str("\\-")?;
            escape_roff_inline(sub.name, out)?;
            out.write_str("\\fR(")?;
            escape_roff_inline(section, out)?;
            out.write_char(')')?;
        }
        out.write_char('\n')?;
    }

    // .SH VERSION
    if let Some(ver) = spec.version {
        out.write_str(".SH VERSION\n")?;
        escape_roff_inline(ver, out)?;
        out.write_char('\n')?;
    }

    Ok(())
}

/// Render a roff man page for `spec` at command `path` into a freshly allocated [`String`] in `alloc`.
pub fn render_man_in<A: Allocator + Copy>(
    spec: &CommandSpec<'_>,
    path: &[&str],
    opts: &ManOptions<'_>,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut buf = String::new_in(alloc);
    let mut writer = TryStringWriter { buf: &mut buf, err: None };
    if render_man_into(spec, path, opts, &mut writer).is_err() {
        let len = writer.buf.len();
        return Err(writer.err.unwrap_or(AllocFailure::CapacityOverflow {
            what: "bstd::cli::man::render_man_in",
            len,
            additional: 1,
        }));
    }
    Ok(buf)
}

fn build_man_filename_in<A: Allocator + Copy>(
    path: &[&str],
    section: &str,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut out = String::new_in(alloc);
    for (idx, seg) in path.iter().enumerate() {
        if idx > 0 {
            out.try_push('-')?;
        }
        out.try_push_str(seg)?;
    }
    out.try_push('.')?;
    out.try_push_str(if section.is_empty() { "1" } else { section })?;
    Ok(out)
}

/// Iteratively render man pages for `root` and every reachable non-hidden subcommand up to
/// [`MAX_SUBCOMMAND_DEPTH`].
///
/// Produces `root.<section>`, `root-sub.<section>`, `root-sub-leaf.<section>`, ... in depth-first
/// declaration order.
pub fn render_all_man_pages_in<A: Allocator + Copy>(
    root: &CommandSpec<'_>,
    opts: &ManOptions<'_>,
    alloc: A,
) -> Result<Vec<ManPage<A>, A>, AllocFailure> {
    let mut pages = Vec::new_in(alloc);
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let mut path = LinearGuard::new(cap::Vec::<&str>::new(), move |v| v.drop_with(grant));
    let mut stack = LinearGuard::new(cap::Vec::<(&CommandSpec<'_>, usize)>::new(), move |v| v.drop_with(grant));

    with alloc = grant { path.try_push(root.name) }.map_err(|r| r.why)?;
    let root_filename = build_man_filename_in(path.as_slice(), opts.section, alloc)?;
    let root_content = render_man_in(root, path.as_slice(), opts, alloc)?;
    pages.try_push(ManPage { filename: root_filename, content: root_content }).map_err(|r| r.why)?;
    with alloc = grant { stack.try_push((root, 0)) }.map_err(|r| r.why)?;

    while let Some((cmd, next_idx)) = stack.pop() {
        if next_idx >= cmd.subcommands.len() {
            let _ = path.pop();
            continue;
        }
        with alloc = grant { stack.try_push((cmd, next_idx + 1)) }.map_err(|r| r.why)?;
        let Some(sub) = cmd.subcommands.get(next_idx) else {
            continue;
        };
        if sub.hidden {
            continue;
        }
        if path.len() > MAX_SUBCOMMAND_DEPTH {
            continue;
        }
        with alloc = grant { path.try_push(sub.name) }.map_err(|r| r.why)?;
        let filename = build_man_filename_in(path.as_slice(), opts.section, alloc)?;
        let content = render_man_in(sub.spec, path.as_slice(), opts, alloc)?;
        pages.try_push(ManPage { filename, content }).map_err(|r| r.why)?;
        with alloc = grant { stack.try_push((sub.spec, 0)) }.map_err(|r| r.why)?;
    }

    Ok(pages)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_sim::{Config, check};

    use super::{ManOptions, escape_roff_in, render_all_man_pages_in, render_man_in};
    use crate::cli::{CommandSpec, FlagSpec, OptSpec, PositionalSpec, PossibleValue, SubcommandSpec};

    const GC_SPEC: CommandSpec<'static> = CommandSpec {
        name: "gc",
        about: "Reclaim unreferenced cache records",
        long_about: "Remove records older than the retention window.\n\nSafe to interrupt.",
        examples: &["blaze cache gc --older-than 7", "blaze cache gc -n"],
        flags: &[
            FlagSpec { long: "dry-run", short: Some('n'), help: "Preview deletions", .. },
            FlagSpec { long: "secret", hidden: true, help: "Hidden flag", .. },
        ],
        opts: &[OptSpec {
            long: "older-than",
            short: Some('t'),
            value_name: "DAYS",
            default: Some("14"),
            env: Some("BLAZE_GC_DAYS"),
            help: "Retention threshold in days",
            ..
        }],
        ..
    };

    const CACHE_SPEC: CommandSpec<'static> = CommandSpec {
        name: "cache",
        about: "Inspect and prune local store",
        subcommands: &[SubcommandSpec {
            name: "gc",
            aliases: &["prune"],
            about: "Reclaim unreferenced records",
            spec: &GC_SPEC,
            ..
        }],
        ..
    };

    const HIDDEN_SPEC: CommandSpec<'static> = CommandSpec { name: "__complete", .. };

    const ROOT_SPEC: CommandSpec<'static> = CommandSpec {
        name: "blaze",
        about: "Fast incremental Rust compiler",
        version: Some("0.2.0"),
        after_help: "See https://blaze.dev for documentation.",
        examples: &["blaze build -p my-crate"],
        flags: &[FlagSpec { long: "verbose", short: Some('v'), help: "Verbose output", .. }],
        opts: &[OptSpec {
            long: "color",
            value_name: "WHEN",
            possible_values: &[
                PossibleValue { name: "auto", .. },
                PossibleValue { name: "always", .. },
                PossibleValue { name: "never", .. },
            ],
            default: Some("auto"),
            help: "Color output policy",
            ..
        }],
        positionals: &[PositionalSpec { name: "TARGET", help: "Optional target", .. }],
        subcommands: &[
            SubcommandSpec { name: "cache", aliases: &["c"], about: "Manage cache", spec: &CACHE_SPEC, .. },
            SubcommandSpec { name: "__complete", spec: &HIDDEN_SPEC, hidden: true, .. },
        ],
        ..
    };

    #[test]
    fn roff_escaping_handles_backslashes_dashes_leading_dots_and_quotes() {
        let h = heap();
        let escaped = escape_roff_in(".TH fake\n'macro\na\\b --flag\r\n.dot", h.alloc()).expect("esc");
        assert_eq!(escaped.as_str(), "\\&.TH fake\n\\&'macro\na\\eb \\-\\-flag\n\\&.dot");
    }

    #[test]
    fn renders_root_and_nested_man_pages_with_all_sections() {
        let h = heap();
        let opts = ManOptions {
            section: "1",
            date: "2026-11-30",
            source: "blaze 0.2.0",
            manual: "Blaze Manual",
        };
        let pages = render_all_man_pages_in(&ROOT_SPEC, &opts, h.alloc()).expect("all pages");
        assert_eq!(pages.len(), 3);
        assert_eq!(pages[0].filename.as_str(), "blaze.1");
        assert_eq!(pages[1].filename.as_str(), "blaze-cache.1");
        assert_eq!(pages[2].filename.as_str(), "blaze-cache-gc.1");

        let root = pages[0].content.as_str();
        assert!(root.contains(".ie \\n(.g .ds Aq \\(aq"));
        assert!(root.contains(".TH BLAZE 1 \"2026-11-30\" \"blaze 0.2.0\" \"Blaze Manual\""));
        assert!(root.contains(".SH NAME\nblaze \\- Fast incremental Rust compiler"));
        assert!(root.contains(".SH SYNOPSIS\n.B blaze\n[OPTIONS] [TARGET] [COMMAND]"));
        assert!(root.contains(".SH OPTIONS"));
        assert!(root.contains("[\\fIpossible values: \\fRauto, always, never]"));
        assert!(root.contains("[default: auto]"));
        assert!(root.contains("\\fB\\-h\\fR, \\fB\\-\\-help\\fR"));
        assert!(root.contains("\\fB\\-V\\fR, \\fB\\-\\-version\\fR"));
        assert!(root.contains(".SH ARGUMENTS"));
        assert!(root.contains(".SH SUBCOMMANDS"));
        assert!(root.contains("[aliases: c]"));
        assert!(!root.contains("__complete"));
        assert!(root.contains(".SH EXAMPLES"));
        assert!(root.contains(".SH SEE ALSO\n\\fBblaze\\-cache\\fR(1)"));
        assert!(root.contains(".SH VERSION\n0.2.0"));

        let gc = pages[2].content.as_str();
        assert!(gc.contains(".TH BLAZE-CACHE-GC 1 "));
        assert!(gc.contains(".SH DESCRIPTION\nRemove records older than the retention window.\n.PP\nSafe to interrupt."));
        assert!(gc.contains("[env: BLAZE_GC_DAYS]"));
        assert!(!gc.contains("secret"));
        assert!(gc.contains(".SH SEE ALSO\n\\fBblaze\\-cache\\fR(1)"));
    }

    #[test]
    fn property_escaped_roff_never_emits_unescaped_leading_dot_or_raw_dash() {
        let h = heap();
        const CHARS: &[char] = &['.', '\'', '-', '\\', 'a', ' ', '\n', '\r', 'x'];
        check(Config::cases(128), |tape| {
            let len = tape.int_in(0usize..=24, "len");
            let mut input = blaze_own::String::new_in(h.alloc());
            for _ in 0..len {
                input.push(CHARS[tape.index(CHARS.len(), "ch")]);
            }
            let out = escape_roff_in(input.as_str(), h.alloc()).expect("esc");
            for line in out.as_str().split('\n') {
                assert!(!line.starts_with('.'), "unescaped leading dot in {line:?}");
                assert!(!line.starts_with('\''), "unescaped leading quote in {line:?}");
                assert!(!line.contains('\r'), "unnormalized CR in {line:?}");
            }
            // Direct render_man_in with arbitrary about never panics.
            let spec = CommandSpec { name: "tool", about: input.as_str(), .. };
            let page = render_man_in(&spec, &["tool"], &ManOptions::default(), h.alloc()).expect("man");
            assert!(page.as_str().contains(".TH TOOL 1 "));
        });
    }
}
