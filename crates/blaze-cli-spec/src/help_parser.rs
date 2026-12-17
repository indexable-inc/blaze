//! Sans-IO parser for `--help` / `-h` output across clap, commander (`claude`), cobra (`gh`,
//! `docker`, `kubectl`), GNU (`git`, `tar`, `curl`), argparse (`python3`), and POSIX CLI tools.

use blaze_own::cap::{BTreeSet, String, Vec};
use blaze_own::{Alloc, DropWith};

use crate::{CliSpec, FlagSpec, SpecSource, SubcommandSpec};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Section {
    Unknown,
    Options,
    Commands,
}

/// Strip ANSI escape sequences (`\x1b[...m`) and backspace overstrikes (`c\bc`) into `alloc`.
pub fn strip_ansi_and_overstrike_in(raw: &str) -> String using alloc: Alloc<'_> {
    let mut out = String::new();
    let mut chars = raw.chars().peekable();
    while let Some(ch) = chars.next() {
        if matches!(ch, '\x1b' | '\u{9b}' | '\u{9d}') {
            if ch == '\u{9b}' || (ch == '\x1b' && chars.next_if_eq(&'[').is_some()) {
                for c in chars.by_ref() {
                    if ('@'..='~').contains(&c) || c == '\n' {
                        if c == '\n' {
                            out.push(c);
                        }
                        break;
                    }
                }
            } else if ch == '\u{9d}' || chars.next_if_eq(&']').is_some() {
                while let Some(c) = chars.next() {
                    if c == '\n' {
                        out.push(c);
                        break;
                    }
                    if matches!(c, '\x07' | '\u{9c}') || (c == '\x1b' && chars.next_if_eq(&'\\').is_some()) {
                        break;
                    }
                }
            }
            continue;
        }
        if ch == '\x08' {
            if let Some((start, prev)) = out.as_str().char_indices().next_back() {
                if prev != '\n' {
                    out.truncate(start);
                }
            }
            continue;
        }
        if ch == '\r' && chars.peek() == Some(&'\n') {
            continue;
        }
        out.push(if ch.is_control() && !matches!(ch, '\t' | '\n') { ' ' } else { ch });
    }
    out
}

/// Parse `--help` / `-h` output for `command` into flags and subcommands allocated in `alloc`.
pub fn parse_help_output_in<'a>(command: &str, raw: &str, alloc: Alloc<'a>) -> CliSpec<'a> {
    with alloc = alloc { parse_help(command, raw) }
}

fn parse_help<'a>(command: &str, raw: &str) -> CliSpec<'a> using alloc: Alloc<'a> {
    let clean = strip_ansi_and_overstrike_in(raw);
    let mut spec = CliSpec::empty_in(command, SpecSource::Help, alloc);
    let mut section = Section::Unknown;
    let mut lines: Vec<&str> = Vec::new();
    for l in clean.as_str().lines() {
        lines.push(l);
    }
    let mut i = 0usize;

    while let Some(&line) = lines.as_slice().get(i) {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            i += 1;
            continue;
        }

        let indent = line.len() - line.trim_start_matches([' ', '\t']).len();
        if indent <= 2 && is_section_header(trimmed) {
            let body = trimmed.trim_end_matches(':');
            if contains_ascii_ci(body, "command") {
                section = Section::Commands;
            } else if contains_ascii_ci(body, "option")
                || contains_ascii_ci(body, "flag")
                || contains_ascii_ci(body, "argument")
            {
                section = Section::Options;
            } else {
                section = Section::Unknown;
            }
            i += 1;
            continue;
        }

        if indent <= 8 && trimmed.starts_with('-') && !trimmed.starts_with("---") {
            if parse_flag_line(line, lines.as_slice(), &mut i, &mut spec.flags) {
                continue;
            }
        }

        if section == Section::Commands
            && (2..=8).contains(&indent)
            && !trimmed.starts_with('-')
        {
            if let Some(sub) = parse_subcommand_line(trimmed) {
                spec.subcommands.push(sub);
            }
        }

        i += 1;
    }

    lines.free();
    clean.free();
    deduplicate(&mut spec);
    spec
}

// Mark duplicates while keys can borrow the parsed text. Release the index
// before compacting so that discarded owners can be consumed in a single pass.
pub(crate) fn deduplicate(spec: &mut CliSpec<'_>) using alloc: Alloc<'_> {
    let mut seen = BTreeSet::new();
    let mut keep = Vec::with_capacity(spec.flags.len().max(spec.subcommands.len()).min(4096));
    for flag in spec.flags.iter() {
        let fresh = seen.insert((flag.long.is_some(), flag.primary()));
        if fresh && flag.long.is_some() {
            if let Some(short) = &flag.short {
                seen.insert((false, short.as_str()));
            }
        }
        keep.push(fresh);
    }
    seen.free();
    compact(&mut spec.flags, |i, _| keep.as_slice().get(i) == Some(&true));
    keep.clear();

    let mut names = BTreeSet::new();
    for sub in spec.subcommands.iter() {
        keep.push(names.insert(sub.name.as_str()));
    }
    names.free();
    compact(&mut spec.subcommands, |i, _| keep.as_slice().get(i) == Some(&true));
    keep.free();
}

pub(crate) fn compact<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] items: &mut Vec<T>,
    keep: impl Fn(usize, &T) -> bool,
) using alloc: Alloc<'a> {
    let mut end = 0;
    let mut i = 0;
    while let Some(item) = items.as_slice().get(i) {
        if keep(i, item) {
            // end counts kept items, so end <= i and both positions are in bounds.
            if end != i {
                items.as_mut_slice().swap(end, i);
            }
            end += 1;
        }
        i += 1;
    }
    while items.len() > end {
        let Some(discarded) = items.pop() else { break };
        discarded.drop_with(alloc);
    }
}

pub(super) fn contains_ascii_ci(haystack: &str, needle: &str) -> bool {
    let n = needle.as_bytes();
    !n.is_empty() && haystack.as_bytes().windows(n.len()).any(|w| w.eq_ignore_ascii_case(n))
}

fn is_section_header(trimmed: &str) -> bool {
    if trimmed.len() > 48 || trimmed.starts_with('-') {
        return false;
    }
    if trimmed.ends_with(':') {
        let body = trimmed.trim_end_matches(':');
        return !body.is_empty()
            && !body.contains("  ")
            && body
                .chars()
                .all(|c| c.is_ascii_alphabetic() || c == ' ' || c == '-' || c == '/');
    }
    trimmed.eq_ignore_ascii_case("options")
        || trimmed.eq_ignore_ascii_case("flags")
        || trimmed.eq_ignore_ascii_case("commands")
        || trimmed.eq_ignore_ascii_case("subcommands")
        || trimmed.eq_ignore_ascii_case("available commands")
        || trimmed.eq_ignore_ascii_case("core commands")
}

fn parse_flag_line(
    line: &str,
    lines: &[&str],
    idx: &mut usize,
    out: &mut Vec<FlagSpec>,
) -> bool using alloc: Alloc<'_> {
    let trimmed = line.trim_start();
    let base_indent = line.len() - trimmed.len();
    let (spec_part, mut desc) = split_spec_and_desc(trimmed);

    let mut consumed_next = false;
    if let Some(&next) = lines.get(*idx + 1).filter(|_| desc.is_empty()) {
        let next_trim = next.trim();
        let next_indent = next.len() - next.trim_start_matches([' ', '\t']).len();
        if !next_trim.is_empty()
            && next_indent > base_indent + 1
            && !next_trim.starts_with('-')
        {
            desc = next_trim;
            consumed_next = true;
        }
    }

    if !parse_flag_spec_chunk(spec_part, desc, out) {
        return false;
    }
    *idx += if consumed_next { 2 } else { 1 };
    true
}

pub(super) fn split_spec_and_desc(trimmed: &str) -> (&str, &str) {
    let mut angle_depth = 0usize;
    let mut bracket_depth = 0usize;
    for (i, b) in trimmed.bytes().enumerate() {
        match b {
            b'<' => angle_depth += 1,
            b'>' => angle_depth = angle_depth.saturating_sub(1),
            b'[' => bracket_depth += 1,
            b']' => bracket_depth = bracket_depth.saturating_sub(1),
            b'\t' | b' ' if i > 0 && angle_depth == 0 && bracket_depth == 0
                && !matches!(trimmed.as_bytes().get(i - 1), Some(b' ' | b'\t'))
                && (b == b'\t' || matches!(trimmed.as_bytes().get(i + 1), Some(b' ' | b'\t'))) =>
            {
                if let (Some(spec), Some(desc)) = (trimmed.get(..i), trimmed.get(i..)) {
                    if spec.ends_with(',') && desc.trim_start().starts_with('-') {
                        continue;
                    }
                    return (spec.trim_end(), desc.trim());
                }
            }
            _ => {}
        }
    }
    (trimmed, "")
}

fn parse_flag_spec_chunk(
    spec_part: &str,
    desc: &str,
    out: &mut Vec<FlagSpec>,
) -> bool using alloc: Alloc<'_> {
    if spec_part.starts_with("- ") || spec_part.starts_with("-- ") {
        return false;
    }

    let mut shorts: Vec<&str> = Vec::new();
    let mut longs: Vec<&str> = Vec::new();
    let mut value_hint: Option<&str> = None;

    let mut raw_tokens: Vec<&str> = Vec::new();
    let bytes = spec_part.as_bytes();
    let mut start = None;
    let mut depth = 0usize;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'<' | b'[' => {
                if start.is_none() {
                    start = Some(i);
                }
                depth += 1;
            }
            b'>' | b']' => {
                depth = depth.saturating_sub(1);
            }
            b' ' | b'\t' | b',' | b'/' | b'|' if depth == 0 => {
                if let Some(token) = start.take().and_then(|s| spec_part.get(s..i)) {
                    raw_tokens.push(token);
                }
            }
            _ => {
                if start.is_none() {
                    start = Some(i);
                }
            }
        }
    }
    if let Some(token) = start.and_then(|s| spec_part.get(s..)) {
        raw_tokens.push(token);
    }

    for &tok in raw_tokens.iter() {
        let tok = tok.trim_matches(|c| c == ',' || c == ';');
        if tok.is_empty() {
            continue;
        }
        if tok.starts_with("--") {
            let (flag_name, inline_val) = split_inline_value(tok);
            if is_valid_long_flag(flag_name) {
                longs.push(flag_name);
                if value_hint.is_none() && inline_val.is_some() {
                    value_hint = inline_val;
                }
            }
        } else if tok.starts_with('-') && tok.len() >= 2 {
            let (flag_name, inline_val) = split_inline_value(tok);
            if is_valid_short_flag(flag_name) {
                shorts.push(flag_name);
                if value_hint.is_none() && inline_val.is_some() {
                    value_hint = inline_val;
                }
            }
        } else if value_hint.is_none()
            && (tok.starts_with('<')
                || tok.starts_with('[')
                || tok.chars().all(|c| c.is_ascii_uppercase() || c == '_' || c == '-'))
        {
            value_hint = Some(tok);
        }
    }

    raw_tokens.free();
    let parsed = !shorts.is_empty() || !longs.is_empty();
    if longs.is_empty() {
        for &s in shorts.iter() {
            out.push(FlagSpec {
                long: None,
                short: Some(String::from_str(s)),
                value_hint: value_hint.map(|h| String::from_str(h)),
                description: collapse_spaces(desc),
            });
        }
    } else {
        for (idx, &l) in longs.iter().enumerate() {
            let short = if idx == 0 {
                shorts.first().map(|s| String::from_str(s))
            } else {
                None
            };
            out.push(FlagSpec {
                long: Some(String::from_str(l)),
                short,
                value_hint: value_hint.map(|h| String::from_str(h)),
                description: collapse_spaces(desc),
            });
        }
    }
    shorts.free();
    longs.free();
    parsed
}

pub(super) fn split_inline_value(tok: &str) -> (&str, Option<&str>) {
    if let Some((name, rest)) = tok.find(['=', '[', '<']).and_then(|pos| tok.get(..pos).zip(tok.get(pos..))) {
        let val = rest.trim_start_matches('=');
        let hint = if val.is_empty() { None } else { Some(val) };
        (name, hint)
    } else {
        (tok, None)
    }
}

fn is_valid_long_flag(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("--") else {
        return false;
    };
    !rest.is_empty()
        && rest.len() <= 64
        && rest
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
        && rest.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
}

pub(super) fn is_valid_short_flag(s: &str) -> bool {
    let Some(rest) = s.strip_prefix('-') else {
        return false;
    };
    rest.len() == 1 && rest.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '?' | '.'))
}

fn parse_subcommand_line(trimmed: &str) -> Option<SubcommandSpec> using alloc: Alloc<'_> {
    let (left, desc) = split_spec_and_desc(trimmed);
    if desc.is_empty() {
        return None;
    }
    let name = left.split([' ', ',', '|', '[']).next()?.trim();
    if name.is_empty()
        || name.len() > 32
        || name.starts_with('-')
        || !name
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-' || c == '_')
        || !name.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
    {
        return None;
    }
    Some(SubcommandSpec {
        name: String::from_str(name),
        description: collapse_spaces(desc),
    })
}

fn collapse_spaces(s: &str) -> String using alloc: Alloc<'_> {
    let mut out = String::new();
    let mut prev_ws = false;
    for ch in s.trim().chars() {
        if ch.is_whitespace() {
            if !prev_ws {
                out.push(' ');
                prev_ws = true;
            }
        } else {
            out.push(ch);
            prev_ws = false;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{parse_help_output_in, strip_ansi_and_overstrike_in};

    #[test]
    fn controls_do_not_escape_help_or_erase_a_line_boundary() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let clean = strip_ansi_and_overstrike_in("雪\x08é\x1b]0;title\x07\u{9b}31m!\0\n\x08next");
            assert_eq!(clean.as_str(), "é! \nnext");
            clean.free();
        }
    }

    #[test]
    fn attached_value_hints_end_before_the_description() {
        let alloc = blaze_own::testing::heap().alloc();
        let spec = parse_help_output_in("tool", "  -o<FILE>, --output=<FILE>\tWrite output", alloc);
        assert_eq!(spec.flags.len(), 1);
        assert_eq!(spec.flags[0].short.as_deref(), Some("-o"));
        assert_eq!(spec.flags[0].long.as_deref(), Some("--output"));
        assert_eq!(spec.flags[0].value_hint.as_deref(), Some("<FILE>"));
        assert_eq!(spec.flags[0].description.as_str(), "Write output");
    }

    #[test]
    fn parses_claude_commander_help_no_std() {
        let alloc = blaze_own::testing::heap().alloc();
        let sample = r#"
Usage: claude [options] [command] [prompt]

Options:
  --dangerously-skip-permissions        Bypass all permission checks.
  --allowedTools, --allowed-tools <tools...>
      Comma or space-separated list of tool names to allow
  -p, --print                           Print response and exit
  --bg, --background                    Start the session in the background

Commands:
  mcp                                   Configure and manage MCP servers
  doctor                                Check health of auto-updater
"#;
        let spec = parse_help_output_in("claude", sample, alloc);
        assert!(spec.flags.iter().any(|f| {
            f.long.as_deref() == Some("--dangerously-skip-permissions")
                && f.description.as_str().contains("Bypass")
        }));
        assert!(spec.flags.iter().any(|f| {
            f.long.as_deref() == Some("--allowed-tools")
                && f.description.as_str().contains("Comma or space-separated")
        }));
        assert!(spec.flags.iter().any(|f| {
            f.long.as_deref() == Some("--print")
                && f.short.as_deref() == Some("-p")
        }));
        assert!(spec.subcommands.iter().any(|s| s.name.as_str() == "mcp"));
        assert!(spec.subcommands.iter().any(|s| s.name.as_str() == "doctor"));
    }

    #[test]
    fn duplicates_keep_the_first_description_and_order() {
        let alloc = blaze_own::testing::heap().alloc();
        let text = "Options:\n  -a, --all  First\n  --all  Later\n  -a  Alias\n  -b  Second\n\
                    Commands:\n  run  First\n  run  Later\n  test  Second\n";
        let spec = parse_help_output_in("tool", text, alloc);
        assert_eq!(spec.flags.len(), 2);
        assert_eq!(spec.flags[0].description.as_str(), "First");
        assert_eq!(spec.flags[1].primary(), "-b");
        assert_eq!(spec.subcommands.len(), 2);
        assert_eq!(spec.subcommands[0].description.as_str(), "First");
        assert_eq!(spec.subcommands[1].name.as_str(), "test");
    }
}
