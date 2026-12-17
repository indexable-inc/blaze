//! Sans-IO parsers for Fish completion files (`complete -c <cmd> ...`) and BSD/GNU `man` pages.

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, replace_linear};

use crate::help_parser::{
    deduplicate, is_valid_short_flag, split_inline_value, split_spec_and_desc,
    strip_ansi_and_overstrike_in,
};
use crate::{CliSpec, FlagSpec, SpecSource, SubcommandSpec, literal_name};

/// Parse Fish `complete -c <cmd> -s <short> -l <long> -d '<desc>'` text in `alloc`.
pub fn parse_fish_completions_in<'a>(cmd: &str, src: &str, alloc: Alloc<'a>) -> CliSpec<'a> {
    with alloc = alloc { parse_fish(cmd, src) }
}

fn parse_fish<'a>(cmd: &str, src: &str) -> CliSpec<'a> using alloc: Alloc<'a> {
    let mut spec = CliSpec::empty_in(cmd, SpecSource::Fish, alloc);
    for raw_line in src.lines() {
        let line = raw_line.trim();
        if line.split_whitespace().next() != Some("complete")
            || line.chars().any(|c| c.is_control() && c != '\t')
        {
            continue;
        }
        let tokens = split_shell_words(line);
        let mut short: Option<&str> = None;
        let mut long = None;
        let mut has_command = false;
        let mut matches_command = false;
        let mut nested = false;
        let mut desc = "";
        let mut sub_arg: Option<&str> = None;
        let mut is_top_subcmd_cond = false;
        let mut incomplete = false;

        let mut words = tokens.iter().skip(1).map(|token| token.as_str());
        while let Some(option) = words.next() {
            let mut next_value = || {
                let value = words.next();
                incomplete |= value.is_none();
                value
            };
            match option {
                "-c" | "--command" => {
                    has_command = true;
                    matches_command |= next_value() == Some(cmd);
                }
                "-s" | "--short-option" => {
                    if let Some(s) = next_value().filter(|s| {
                        *s == "?" || (s.len() == 1 && s.as_bytes().first().is_some_and(u8::is_ascii_alphanumeric))
                    }) {
                        short = Some(s);
                    }
                }
                "-l" | "--long-option" | "-o" | "--old-option" => {
                    if let Some(l) = next_value().filter(|l| !l.starts_with('-') && literal_name(l)) {
                        let prefix = if matches!(option, "-o" | "--old-option") { "-" } else { "--" };
                        long = Some((prefix, l));
                    }
                }
                "-d" | "--description" => {
                    let Some(value) = next_value() else { break };
                    desc = value;
                }
                "-a" | "--arguments" => sub_arg = next_value(),
                "-n" | "--condition" => {
                    let Some(condition) = next_value() else { break };
                    nested |= condition.contains("__fish_seen_subcommand_from");
                    is_top_subcmd_cond |= condition.contains("__fish_use_subcommand");
                }
                _ => {
                    if let Some(target) = option.strip_prefix("--command=").or_else(|| option.strip_prefix("-c")) {
                        has_command = true;
                        matches_command |= target == cmd;
                    }
                }
            }
        }

        if incomplete || nested || (has_command && !matches_command) {
            tokens.drop_with_alloc_elems(alloc);
            continue;
        }
        if short.is_some() || long.is_some() {
            spec.flags.push(FlagSpec {
                long: long.map(|(prefix, name)| {
                    let mut text = String::from_str(prefix);
                    text.push_str(name);
                    text
                }),
                short: short.map(|name| {
                    let mut text = String::from_str("-");
                    text.push_str(name);
                    text
                }),
                value_hint: None,
                description: String::from_str(desc),
            });
        } else if let Some(arg) = sub_arg.filter(|arg| {
            is_top_subcmd_cond && !arg.starts_with('-') && literal_name(arg)
        }) {
            spec.subcommands.push(SubcommandSpec {
                name: String::from_str(arg),
                description: String::from_str(desc),
            });
        }
        tokens.drop_with_alloc_elems(alloc);
    }
    deduplicate(&mut spec);
    spec
}

/// Parse formatted `man` page text (stripping overstrikes) for flags into `alloc`.
pub fn parse_man_output_in<'a>(cmd: &str, raw: &str, alloc: Alloc<'a>) -> CliSpec<'a> {
    with alloc = alloc { parse_man(cmd, raw) }
}

fn parse_man<'a>(cmd: &str, raw: &str) -> CliSpec<'a> using alloc: Alloc<'a> {
    let clean = strip_ansi_and_overstrike_in(raw);
    let mut spec = CliSpec::empty_in(cmd, SpecSource::Man, alloc);
    let mut lines: Vec<&str> = Vec::new();
    for l in clean.as_str().lines() {
        lines.push(l);
    }
    let mut in_options = false;

    for (i, &line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        let indent = line.len() - line.trim_start_matches(' ').len();

        if indent == 0 && !trimmed.is_empty() && trimmed.chars().all(|c| !c.is_ascii_lowercase()) {
            in_options = matches!(
                trimmed,
                "OPTIONS" | "DESCRIPTION" | "FLAGS" | "COMMANDS" | "COMMAND-LINE OPTIONS"
            );
            continue;
        }

        if in_options && (3..=10).contains(&indent) && trimmed.starts_with('-') {
            let (flag_chunk, inline_desc) = split_spec_and_desc(trimmed);
            let desc_str = if !inline_desc.is_empty() {
                inline_desc
            } else if let Some(&next) = lines.as_slice().get(i + 1) {
                let next_indent = next.len() - next.trim_start_matches(' ').len();
                let next_trim = next.trim();
                if next_indent > indent && !next_trim.is_empty() && !next_trim.starts_with('-') {
                    next_trim
                } else {
                    ""
                }
            } else {
                ""
            };

            let mut short: Option<&str> = None;
            let mut long: Option<&str> = None;
            let mut value_hint: Option<&str> = None;

            for raw_tok in flag_chunk.split(|c: char| c == ',' || c.is_whitespace()) {
                let tok = raw_tok.trim();
                if tok.is_empty() {
                    continue;
                }
                let (flag, hint) = split_inline_value(tok);
                if let Some(name) = flag.strip_prefix("--") {
                    if !name.is_empty()
                        && !name.starts_with('-')
                        && name.len() <= 48
                        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
                        && long.is_none()
                    {
                        long = Some(flag);
                        value_hint = value_hint.or(hint);
                    }
                } else if tok.starts_with('-') {
                    if is_valid_short_flag(flag) && short.is_none() {
                        short = Some(flag);
                        value_hint = value_hint.or(hint);
                    }
                } else if value_hint.is_none()
                    && (tok.starts_with('<')
                        || tok.chars().all(|c| c.is_ascii_uppercase() || c == '_'))
                {
                    value_hint = Some(tok);
                }
            }

            if short.is_some() || long.is_some() {
                spec.flags.push(FlagSpec {
                    long: long.map(|l| String::from_str(l)),
                    short: short.map(|s| String::from_str(s)),
                    value_hint: value_hint.map(|h| String::from_str(h)),
                    description: String::from_str(desc_str),
                });
            }
        }
    }
    lines.free();
    clean.free();
    deduplicate(&mut spec);
    spec
}

/// Extract a clean one-line summary from the `NAME` section of a formatted `man` page.
///
/// Strips ANSI escapes and BSD overstrikes, locates the `NAME` / `Name` section header, joins
/// wrapped lines until the next blank line or ALL-CAPS section header, takes the text after a
/// dash separator (` - `, ` -- `, ` – `, ` — `, ` ‐ `, ` − `) if present, and truncates cleanly
/// to at most 220 UTF-8 bytes on a char boundary.
pub fn parse_man_summary_in(src: &str, alloc: Alloc<'_>) -> Option<String> {
    with alloc = alloc {
        let clean = strip_ansi_and_overstrike_in(src);
        let mut joined = String::new();
        let summary = summary_text(clean.as_str(), &mut joined)
            .map(|text| String::from_str(text));
        joined.free();
        clean.free();
        summary
    }
}

fn summary_text<'s>(clean: &str, joined: &'s mut String) -> Option<&'s str> using alloc: Alloc<'_> {
    const MAX_SUMMARY_BYTES: usize = 220;
    let mut lines = clean.lines();

    let mut name_indent = None;
    for raw_line in lines.by_ref() {
        let trimmed = raw_line.trim();
        if trimmed == "NAME" || trimmed == "Name" {
            name_indent = Some(raw_line.len() - raw_line.trim_start_matches([' ', '\t']).len());
            break;
        }
    }
    let name_indent = name_indent?;

    for raw_line in lines {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            if !joined.as_str().is_empty() {
                break;
            }
            continue;
        }
        let indent = raw_line.len() - raw_line.trim_start_matches([' ', '\t']).len();
        if is_all_caps_section_header(trimmed, indent, name_indent) {
            break;
        }
        if !joined.as_str().is_empty() {
            joined.push(' ');
        }
        push_collapsed_ws(joined, trimmed);
    }

    let full = joined.as_str().trim();
    if full.is_empty() {
        return None;
    }

    let after_sep = extract_after_dash_sep(full).trim();
    let chosen = if after_sep.is_empty() { full } else { after_sep };
    let truncated = bstd::safety::truncate_utf8(chosen, MAX_SUMMARY_BYTES).trim_end();
    if truncated.is_empty() {
        return None;
    }
    Some(truncated)
}

fn is_all_caps_section_header(trimmed: &str, indent: usize, header_indent: usize) -> bool {
    if trimmed.is_empty() || trimmed.len() > 64 {
        return false;
    }
    if trimmed.contains(" - ")
        || trimmed.contains(" -- ")
        || trimmed.contains(" \u{2013} ")
        || trimmed.contains(" \u{2014} ")
    {
        return false;
    }
    let all_caps = trimmed.chars().any(|c| c.is_ascii_uppercase())
        && trimmed
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || matches!(c, ' ' | '-' | '_'));
    all_caps && indent <= header_indent
}

fn push_collapsed_ws(out: &mut String, s: &str) using alloc: Alloc<'_> {
    let mut prev_ws = false;
    for ch in s.chars() {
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
}

fn extract_after_dash_sep(s: &str) -> &str {
    const SEPS: &[&str] = &[
        " -- ",
        " - ",
        " \u{2013} ",
        " \u{2014} ",
        " \u{2010} ",
        " \u{2212} ",
    ];
    let mut best: Option<(usize, usize, &str)> = None;
    for sep in SEPS {
        if let Some((before, after)) = s.split_once(*sep) {
            let pos = before.len();
            let take = match best {
                None => true,
                Some((best_pos, best_len, _)) => pos < best_pos || (pos == best_pos && sep.len() > best_len),
            };
            if take {
                best = Some((pos, sep.len(), after));
            }
        }
    }
    best.map_or(s, |(_, _, after)| after)
}

fn split_shell_words(line: &str) -> Vec<String> using alloc: Alloc<'_> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut quote: Option<char> = None;
    let mut started = false;
    let mut chars = line.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            let Some(next) = chars.next() else {
                cur.free();
                out.drop_with_alloc_elems(alloc);
                return Vec::new();
            };
            // Fish keeps backslashes inside quotes except before the quote,
            // another backslash, or a dollar sign inside double quotes.
            if let Some(q) = quote {
                if next != q && next != '\\' && !(q == '"' && next == '$') {
                    cur.push('\\');
                }
            }
            cur.push(next);
            started = true;
            continue;
        }
        if let Some(q) = quote {
            if ch == q {
                quote = None;
            } else {
                cur.push(ch);
            }
        } else if ch == '\'' || ch == '"' {
            quote = Some(ch);
            started = true;
        } else if ch.is_whitespace() {
            if started {
                out.push(replace_linear(&mut cur, String::new()));
                started = false;
            }
        } else if (ch == '#' && !started) || matches!(ch, ';' | '|' | '&') {
            break;
        } else {
            cur.push(ch);
            started = true;
        }
    }
    if quote.is_some() {
        cur.free();
        out.drop_with_alloc_elems(alloc);
        return Vec::new();
    }
    if started {
        out.push(cur);
    } else {
        cur.free();
    }
    out
}

#[cfg(test)]
mod tests {
    use blaze_own::cap::String;
    use blaze_own::{DropWith, Erased, Inline};

    use super::{parse_fish_completions_in, parse_man_output_in, parse_man_summary_in};
    use crate::test_support::must_some;

    #[test]
    fn fish_stops_at_command_boundaries_and_rejects_missing_values() {
        let alloc = blaze_own::testing::heap().alloc();
        let fish = "complete -c fd -l bad -d\ncomplete -c fd -l missing -n\ncomplete -c fd -l ok -d 'a;b'; complete -c other -l wrong";
        let spec = parse_fish_completions_in("fd", fish, alloc);
        assert_eq!(spec.flags.len(), 1);
        assert_eq!(spec.flags[0].long.as_deref(), Some("--ok"));
        assert_eq!(spec.flags[0].description.as_str(), "a;b");
    }

    #[test]
    fn man_tab_separates_description_from_flags() {
        let alloc = blaze_own::testing::heap().alloc();
        let spec = parse_man_output_in("tool", "OPTIONS\n    --output=FILE\tSee -x for details", alloc);
        assert_eq!(spec.flags.len(), 1);
        assert!(spec.flags[0].short.is_none());
        assert_eq!(spec.flags[0].value_hint.as_deref(), Some("FILE"));
        assert_eq!(spec.flags[0].description.as_str(), "See -x for details");
        let aliases = parse_man_output_in("tool", "OPTIONS\n    -o,\t--output=FILE\tWrite", alloc);
        assert_eq!(aliases.flags[0].short.as_deref(), Some("-o"));
        assert_eq!(aliases.flags[0].long.as_deref(), Some("--output"));
        assert_eq!(aliases.flags[0].description.as_str(), "Write");
    }

    #[test]
    fn parses_fish_and_man_no_std() {
        let buf = Inline::<32768>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();
        let fish = r#"
complete -c fd -s H -l hidden -d 'Search hidden files and directories'
complete -c fd -s I -l no-ignore -d 'Do not respect .(git|fd)ignore files'
complete -c other -l unrelated
complete --command=other -l ignored
complete --command fd -o legacy -d 'Don\'t split me' # -l comment
complete -c fd -d '' -l quiet
complete -c fd -l unfinished -d 'partial
complete -c fd -l 'two words'
complete -c fd -l 'bad;echo'
complete -c fd -n __fish_use_subcommand -a 'show|more'
"#;
        let spec = parse_fish_completions_in("fd", fish, alloc);
        assert_eq!(spec.flags.len(), 4);
        assert!(spec.subcommands.is_empty());
        assert_eq!(spec.flags[0].long.as_deref(), Some("--hidden"));
        assert_eq!(spec.flags[0].short.as_deref(), Some("-H"));
        assert_eq!(spec.flags[2].long.as_deref(), Some("-legacy"));
        assert_eq!(spec.flags[2].description.as_str(), "Don't split me");
        assert_eq!(spec.flags[3].long.as_deref(), Some("--quiet"));
        assert!(spec.flags[3].description.as_str().is_empty());

        let man = "OPTIONS\n     -a      Include directory entries whose names begin with a dot.\n     -l      List files in the long format.\n";
        let mspec = parse_man_output_in("ls", man, alloc);
        assert!(mspec.flags.iter().any(|f| f.short.as_deref() == Some("-a")));
        assert!(mspec.flags.iter().any(|f| f.short.as_deref() == Some("-l")));
    }

    #[test]
    fn parse_man_summary_bsd_overstrike_and_wrapped() {
        let buf = Inline::<32768>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();

        // BSD mandoc overstrike: bold NAME and bold command name + wrapped description.
        let bsd = concat!(
            "LS(1)                     General Commands Manual                    LS(1)\n\n",
            "N\x08NA\x08AM\x08ME\x08E\n",
            "     l\x08ls\x08s -- list directory\n",
            "     contents with metadata\n\n",
            "S\x08SY\x08YN\x08NO\x08OP\x08PS\x08SI\x08IS\x08S\n",
            "     ls [-ABCFGHILPRSTUWZadfgklmnpqrstux1] [file ...]\n",
        );
        let summary = must_some(parse_man_summary_in(bsd, alloc));
        assert_eq!(summary.as_str(), "list directory contents with metadata");
        summary.drop_with(alloc);
    }

    #[test]
    fn parse_man_summary_separators_sections_and_truncation() {
        let buf = Inline::<32768>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();

        // ANSI colored header + em-dash + immediate SYNOPSIS without blank line
        let ansi = "\x1b[1mName\x1b[0m\n     git-log \u{2014} Show commit logs\nSYNOPSIS\n     git log\n";
        let summary = must_some(parse_man_summary_in(ansi, alloc));
        assert_eq!(summary.as_str(), "Show commit logs");
        summary.drop_with(alloc);

        // En-dash separator
        let en = "NAME\n     rg \u{2013} recursively search the current directory for lines matching a pattern\n\nDESCRIPTION\n";
        let s2 = must_some(parse_man_summary_in(en, alloc));
        assert_eq!(
            s2.as_str(),
            "recursively search the current directory for lines matching a pattern"
        );
        s2.drop_with(alloc);

        // No dash separator returns full trimmed line
        let plain = "NAME\n     standalone summary line without dashes\n\nDESCRIPTION\n";
        let s3 = must_some(parse_man_summary_in(plain, alloc));
        assert_eq!(s3.as_str(), "standalone summary line without dashes");
        s3.drop_with(alloc);

        // Missing NAME section returns None
        let absent = parse_man_summary_in("SYNOPSIS\n     foo [bar]\n", alloc);
        assert!(absent.is_none());
        absent.drop_with(alloc);

        // Long UTF-8 summary truncates cleanly to <= 220 bytes on a char boundary
        let s4 = with alloc = alloc {
            let mut long_page = String::from_str("NAME\n     tool - ");
            for _ in 0..80 {
                long_page.push_str("\u{00e9}abc"); // 5 bytes each -> 400 bytes
            }
            long_page.push_str("\n\nDESCRIPTION\n");
            let summary = parse_man_summary_in(long_page.as_str(), alloc);
            long_page.free();
            must_some(summary)
        };
        assert!(s4.as_str().len() <= 220);
        assert!(s4.as_str().len() >= 215);
        s4.drop_with(alloc);
    }
}
