//! Lexical scanning, Markdown fences and source transforms for Rust doctests.

use crate::source_scan::significant_tokens;
use blaze_own::Alloc;
use blaze_own::cap::String;
use blaze_tool_rt::guarded::{Guarded, guard};
use bstd::safety::Depth;
use core::iter::Peekable;

pub fn scan_block_comment(bytes: &[u8], start: usize, mut line: u32) -> (usize, u32) {
    let mut i = start.saturating_add(2).min(bytes.len());
    let mut depth = 1usize;
    let len = bytes.len();
    while i < len && depth > 0 {
        if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            depth += 1;
            i += 2;
        } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            if bytes[i] == b'\n' {
                line = line.saturating_add(1);
            }
            i += 1;
        }
    }
    (i, line)
}

pub fn skip_ws_lines(bytes: &[u8], i: &mut usize, line: &mut u32) {
    while *i < bytes.len() && matches!(bytes[*i], b' ' | b'\t' | b'\r' | b'\n') {
        if bytes[*i] == b'\n' {
            *line = line.saturating_add(1);
        }
        *i += 1;
    }
}

pub fn try_skip_raw_string(bytes: &[u8], start: usize, mut line: u32) -> Option<(usize, u32)> {
    let len = bytes.len();
    let prefix = bytes.get(start..)?;
    let r_pos = if prefix.starts_with(b"r") {
        start
    } else if prefix.starts_with(b"br") || prefix.starts_with(b"cr") {
        start + 1
    } else {
        return None;
    };
    // Ensure `r` is not in the middle of an identifier (e.g. `bar#`).
    if start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
        return None;
    }
    let mut i = r_pos + 1;
    let mut hashes = 0usize;
    while i < len && bytes[i] == b'#' {
        hashes += 1;
        i += 1;
    }
    if i >= len || bytes[i] != b'"' {
        return None;
    }
    i += 1;
    while i < len {
        if bytes[i] == b'\n' {
            line = line.saturating_add(1);
        }
        if bytes[i] == b'"' {
            let mut h = 0usize;
            while h < hashes && i + 1 + h < len && bytes[i + 1 + h] == b'#' {
                h += 1;
            }
            if h == hashes {
                return Some((i + 1 + hashes, line));
            }
        }
        i += 1;
    }
    Some((len, line))
}

pub fn skip_quoted_string(bytes: &[u8], start: usize, mut line: u32) -> (usize, u32) {
    let mut i = start.saturating_add(1).min(bytes.len());
    let len = bytes.len();
    while i < len {
        if bytes[i] == b'"' {
            return (i + 1, line);
        }
        if bytes[i] == b'\\' {
            i += 1;
        }
        if bytes.get(i) == Some(&b'\n') {
            line = line.saturating_add(1);
        }
        i = (i + 1).min(len);
    }
    (len, line)
}

pub fn try_skip_char_literal(source: &str, start: usize, line: u32) -> Option<(usize, u32)> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    if len.saturating_sub(start) < 3 || bytes[start] != b'\'' {
        return None;
    }
    if bytes[start + 1] == b'\\' {
        // Escaped char literal like `'\''`, `'\n'`, `'\x7f'`, `'\u{1234}'`.
        // The escaped byte can itself be a quote.
        if bytes[start + 2] == b'\n' {
            return None;
        }
        let mut i = start + 3;
        while i < len && i - start < 16 {
            if bytes[i] == b'\n' {
                return None;
            }
            if bytes[i] == b'\'' {
                return Some((i + 1, line));
            }
            i += 1;
        }
        return None;
    }
    // Single UTF-8 scalar followed immediately by `'`.
    let ch = source.get(start + 1..)?.chars().next()?;
    if ch == '\n' || ch == '\'' {
        return None;
    }
    let close = start + 1 + ch.len_utf8();
    if close < len && bytes[close] == b'\'' {
        Some((close + 1, line))
    } else {
        None
    }
}

pub fn is_error_code_token(token: &str) -> bool {
    let bytes = token.as_bytes();
    bytes.len() == 5 && bytes[0] == b'E' && bytes[1..].iter().all(u8::is_ascii_digit)
}

pub fn parse_opening_fence(line: &str) -> Option<(u8, usize, &str)> {
    let bytes = line.as_bytes();
    let ch = *bytes.first()?;
    if ch != b'`' && ch != b'~' {
        return None;
    }
    let count = bytes.iter().take_while(|&&b| b == ch).count();
    if count < 3 {
        return None;
    }
    let info = &line[count..];
    // Per CommonMark, a backtick fence info string cannot contain backticks.
    if ch == b'`' && info.as_bytes().contains(&b'`') {
        return None;
    }
    Some((ch, count, info))
}

pub fn is_closing_fence(line: &str, fence_char: u8, min_len: usize) -> bool {
    let stripped = line.trim_start_matches(' ');
    if line.len() - stripped.len() > 3 {
        return false;
    }
    let bytes = stripped.as_bytes();
    let count = bytes.iter().take_while(|&&b| b == fence_char).count();
    count >= min_len && stripped.get(count..).is_some_and(|tail| tail.trim().is_empty())
}

/// Unhides `# ` (and bare `#`) lines and unescapes `##` -> `#`, while preserving `#![...]` and `#[...]`.
pub fn preprocess_hidden_lines<'a>(raw: &str) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let mut out = guard(String::new(), alloc);
    for (idx, line) in raw.split('\n').enumerate() {
        if idx > 0 {
            out.0.push('\n');
        }
        let trimmed = line.trim_start_matches([' ', '\t']);
        if let Some(rest) = trimmed.strip_prefix("##") {
            let indent = &line[..line.len() - trimmed.len()];
            out.0.push_str(indent);
            out.0.push('#');
            out.0.push_str(rest);
        } else if let Some(rest) = trimmed.strip_prefix("# ") {
            out.0.push_str(rest);
        } else if trimmed == "#" {
            // Bare `#` becomes an empty line.
        } else {
            out.0.push_str(line);
        }
    }
    out
}

/// The lexer keeps each literal and lifetime intact, including quotes in character literals.
pub fn contains_fn_main(code: &str) -> bool {
    let mut prev = ("", "");
    let mut depth = 0usize;
    for (_, _, _, token) in significant_tokens(code) {
        if depth == 0 && prev == ("fn", "main") && matches!(token, "(" | "<") {
            return true;
        }
        if matches!(token, "{" | "(" | "[") {
            depth += 1;
        } else if matches!(token, "}" | ")" | "]") {
            depth = depth.saturating_sub(1);
        }
        prev = (prev.1, token);
    }
    false
}

/// Consume one leading inner attribute, retaining the range inside its brackets.
fn next_crate_attr<'s>(
    tokens: &mut impl Iterator<Item = (blaze_lex::TokenKind, usize, usize, &'s str)>,
) -> Option<(usize, core::ops::Range<usize>)> {
    if tokens.next()?.3 != "#" || tokens.next()?.3 != "!" {
        return None;
    }
    let (_, _, body_start, "[") = tokens.next()? else { return None };
    let mut depth = 1usize;
    for (_, start, end, token) in tokens {
        if token == "[" {
            depth += 1;
        } else if token == "]" {
            depth -= 1;
            if depth == 0 {
                return Some((end, body_start..start));
            }
        }
    }
    None
}

/// Skip an unrelated meta item without exposing commas inside its token trees.
fn skip_meta_item<'s>(tokens: &mut Peekable<impl Iterator<Item = &'s str>>) -> Option<()> {
    let mut depth = 0usize;
    while let Some(&token) = tokens.peek() {
        if depth == 0 && matches!(token, "," | ")") {
            break;
        }
        if matches!(token, "(" | "[" | "{") {
            depth += 1;
        } else if matches!(token, ")" | "]" | "}") {
            depth = depth.checked_sub(1)?;
        }
        tokens.next()?;
    }
    (depth == 0).then_some(())
}

enum CfgVal {
    True,
    False,
    Unknown,
}

/// Unresolved cfg atoms stay unknown under negation. Parse and depth failures return None.
fn cfg_predicate<'s>(
    tokens: &mut Peekable<impl Iterator<Item = &'s str>>,
    depth: Depth<64>,
) -> Option<CfgVal> {
    use CfgVal::{False, True, Unknown};

    let op = *tokens.peek()?;
    if matches!(op, "," | ")") {
        return None;
    }
    if matches!(op, "true" | "false") {
        tokens.next()?;
        return Some(if op == "true" { True } else { False });
    }
    if !matches!(op, "all" | "any" | "not") {
        skip_meta_item(tokens)?;
        return Some(Unknown);
    }
    tokens.next()?;
    if tokens.next_if_eq(&"(").is_none() {
        skip_meta_item(tokens)?;
        return Some(Unknown);
    }
    let Ok(child) = depth.descend() else { return None };
    if op == "not" {
        let value = cfg_predicate(tokens, child)?;
        let _ = tokens.next_if_eq(&",");
        return (tokens.next()? == ")").then_some(match value {
            True => False,
            False => True,
            Unknown => Unknown,
        });
    }
    let all = op == "all";
    let mut value = if all { True } else { False };
    while tokens.peek() != Some(&")") {
        let term = cfg_predicate(tokens, child)?;
        value = match (value, term) {
            (True, True) => True,
            (False, False) => False,
            (Unknown, Unknown) => Unknown,
            (True, False) | (False, True) => if all { False } else { True },
            (True, Unknown) | (Unknown, True) => if all { Unknown } else { True },
            (False, Unknown) | (Unknown, False) => if all { False } else { Unknown },
        };
        if tokens.next_if_eq(&",").is_none() {
            break;
        }
    }
    (tokens.next()? == ")").then_some(value)
}

fn attribute_body<'s>(
    tokens: &mut Peekable<impl Iterator<Item = &'s str>>,
    name: &str,
    depth: Depth<64>,
) -> Option<bool> {
    if tokens.next_if_eq(&name).is_some() {
        if matches!(tokens.peek().copied(), None | Some("," | ")")) {
            return Some(true);
        }
    } else if tokens.next_if_eq(&"cfg_attr").is_some() && tokens.next_if_eq(&"(").is_some() {
        let Ok(child) = depth.descend() else { return None };
        let eval = cfg_predicate(tokens, child)?;
        let active = matches!(eval, CfgVal::True);
        let mut found = false;
        while tokens.next_if_eq(&",").is_some() && tokens.peek() != Some(&")") {
            if active && !found {
                found = attribute_body(tokens, name, child)?;
            } else {
                skip_meta_item(tokens)?;
            }
        }
        return (tokens.next()? == ")").then_some(found);
    }
    skip_meta_item(tokens)?;
    Some(false)
}

fn contains_crate_attr(code: &str, name: &str) -> bool {
    let mut tokens = significant_tokens(code);
    while let Some((_, range)) = next_crate_attr(&mut tokens) {
        let Some(body) = code.get(range) else { return false };
        let mut inner = significant_tokens(body).map(|token| token.3).peekable();
        if attribute_body(&mut inner, name, Depth::root()) == Some(true) && inner.next().is_none() {
            return true;
        }
    }
    false
}

pub fn contains_no_main_attr(code: &str) -> bool {
    contains_crate_attr(code, "no_main")
}

pub fn contains_no_std_attr(code: &str) -> bool {
    contains_crate_attr(code, "no_std")
}

/// Splits leading crate-level inner attributes (`#![...]`) from the remainder of `code`.
pub fn split_crate_attrs<'a>(code: &str) -> (Guarded<'a, String>, Guarded<'a, String>) using alloc: Alloc<'a> {
    let mut attrs = guard(String::new(), alloc);
    let mut body = guard(String::new(), alloc);
    let mut tokens = significant_tokens(code);
    let mut split = 0;
    while let Some((end, _)) = next_crate_attr(&mut tokens) {
        split = end;
    }
    let (header, rest) = code.split_at(split);
    if !header.is_empty() {
        attrs.0.push_str(header);
        attrs.0.push('\n');
    }
    body.0.push_str(rest.trim_start_matches(['\r', '\n']));
    // Wrappers append the body verbatim. Even indentation after a newline
    // can be part of a literal. Separate the following wrapper syntax once.
    if !body.0.as_str().ends_with('\n') {
        body.0.push('\n');
    }
    (attrs, body)
}

/// Heuristic for snippets without `fn main` that return `Ok(())` (so `?` works in doctests).
pub fn snippet_returns_result(body: &str) -> bool {
    let last_non_empty = body
        .lines()
        .rev()
        .map(|line| line.trim())
        .find(|l| !l.is_empty() && !l.starts_with("//"));
    matches!(
        last_non_empty,
        Some(l) if l == "Ok(())" || l.starts_with("Ok::<") || l.starts_with("Result::Ok(())")
    )
}

#[cfg(test)]
mod tests {
    use super::{
        contains_fn_main, contains_no_main_attr, contains_no_std_attr, is_closing_fence,
        is_error_code_token, parse_opening_fence, preprocess_hidden_lines, scan_block_comment,
        skip_quoted_string, split_crate_attrs, try_skip_char_literal, try_skip_raw_string,
    };

    #[test]
    fn scans_past_literals_and_nested_comments() {
        assert!(!contains_fn_main(r##"/* /* */ fn main() {} */ r#"fn main() {}"#"##));
        assert!(contains_fn_main("/* fn main */ fn main() {}"));
        assert_eq!(scan_block_comment(b"/*\n*/", 0, 5), (5, 6));
        assert_eq!(skip_quoted_string(b"", usize::MAX, 1), (0, 1));
        assert_eq!(try_skip_char_literal("", usize::MAX, 1), None);
        assert_eq!(try_skip_raw_string(b"", usize::MAX, 1), None);
    }

    #[test]
    fn main_must_be_at_crate_scope() {
        assert!(!contains_fn_main("#![no_main]\nmod inner { pub fn main() {} }"));
        assert!(!contains_fn_main("impl S { fn main() {} }"));
        assert!(!contains_fn_main("mac!(fn main() {})"));
        assert!(!contains_fn_main("mac![fn main() {}]"));
        assert!(contains_fn_main("mod inner {} pub fn main /* entry */ () {}"));
    }

    #[test]
    fn generic_main_must_be_at_crate_scope() {
        assert!(contains_fn_main("fn main<T>() {}"));
        assert!(!contains_fn_main("mod m { fn main<T>() {} }"));
    }

    #[test]
    fn char_literals_and_lifetimes_do_not_hide_main() {
        assert!(contains_fn_main(r#"const Q: char = '"'; fn main() {}"#));
        assert!(contains_fn_main(r#"let _ = ('x', '\\', '\'', '\n', '\x7f', '\u{1234}', b'"', b'\''); fn main() {}"#));
        assert!(contains_fn_main("fn f<'a>(_: &'a str, _: &'static str, _: &'_ str) {} fn main() {}"));
        assert_eq!(try_skip_char_literal(r"'\''", 0, 1), Some((4, 1)));
        assert_eq!(try_skip_char_literal("'𝄞' 'a", 0, 1), Some((6, 1)));
        assert_eq!(try_skip_char_literal("'a + 'b", 0, 1), None);
    }

    #[test]
    fn matches_only_attribute_names() {
        assert!(contains_no_main_attr("#![no_main]"));
        assert!(contains_no_main_attr("#![no_main]\nfn f() {}"));
        assert!(!contains_no_main_attr("#[ /* comment */ no_main ]"));
        assert!(!contains_no_main_attr("let _ = stringify!(#![no_main]);"));
        assert!(!contains_no_std_attr("#![no_main]\nmod inner { #![no_std] }"));
        assert!(contains_no_main_attr("#![cfg_attr(any(), no_main)]\n#![ /* a */ no_main // b\n]"));
        assert!(!contains_no_main_attr("#![cfg_attr(any(a, b), doc = \"text\", cfg_attr(c, no_main))]"));
        assert!(!contains_no_main_attr("#[other(#[no_main])]"));
        assert!(!contains_no_main_attr(r#"#![doc = "no_main"]"#));
        assert!(!contains_no_main_attr("#![cfg_attr(any(a, no_main), allow(dead_code, no_main))]"));
        assert!(!contains_no_main_attr("#![other_no_main] // #[no_main]\n/* #![no_main] */"));
        assert!(!contains_no_main_attr(r##"r#"
#![no_main]
"#"##));
        assert!(contains_no_std_attr("#![ no_std ]"));
        assert!(!contains_no_std_attr(r#"#![doc = "no_std"]"#));
    }

    #[test]
    fn cfg_attr_matches_only_active_bare_attributes() {
        assert!(contains_no_main_attr("#![cfg_attr(all(), no_main)]"));
        assert!(contains_no_main_attr("#![cfg_attr(true, no_main)]"));
        assert!(contains_no_std_attr("#![cfg_attr(all(), no_std)]"));
        assert!(contains_no_main_attr("#![cfg_attr(not(any()), doc = \"x\", cfg_attr(all(), no_main))]"));
        assert!(contains_no_main_attr("#![cfg_attr(all(all(), not(any())), no_main)]"));
        assert!(contains_no_main_attr("#![cfg_attr(any(all(), foo), allow(a, b), no_main,)]"));
        assert!(contains_no_main_attr("#![cfg_attr(not(not(all())), no_main)]"));
        assert!(contains_no_main_attr("#![cfg_attr(not(false), no_main)]"));
        assert!(contains_no_main_attr("#![cfg_attr(not(all(foo, false)), no_main)]"));
        assert!(contains_no_main_attr("#![cfg_attr(any(foo, true), no_main)]"));
        assert!(contains_no_main_attr("#![cfg_attr(all(), cfg_attr(any(), no_std), no_main)]"));
        assert!(!contains_no_main_attr("#![cfg_attr(any(), no_main)]"));
        assert!(!contains_no_main_attr("#![cfg_attr(not(all()), no_main)]"));
        assert!(!contains_no_main_attr("#![cfg_attr(foo, no_main)]"));
        assert!(!contains_no_main_attr("#![cfg_attr(not(unix), no_main)]"));
        assert!(!contains_no_main_attr("#![cfg_attr(not(foo), no_main)]"));
        assert!(!contains_no_std_attr("#![cfg_attr(not(unix), no_std)]"));
        assert!(!contains_no_main_attr(r#"#![cfg_attr(not(target_os = "linux"), no_main)]"#));
        assert!(!contains_no_main_attr("#![cfg_attr(all(all(), foo), no_main)]"));
        assert!(!contains_no_main_attr("#![cfg_attr(not(all(all(), foo)), no_main)]"));
        assert!(!contains_no_main_attr("#![cfg_attr(not(any(foo, false)), no_main)]"));
        assert!(!contains_no_main_attr("#![cfg_attr(all(), no_main(), no_main = true)]"));
        assert!(!contains_no_main_attr("#![cfg_attr(all(), cfg_attr(any(), no_main))]"));
        assert!(!contains_no_main_attr("#![cfg_attr(all(), allow(a, no_main), doc = \"no_main\")]"));
    }

    #[test]
    fn fences_and_error_codes() {
        assert_eq!(parse_opening_fence("~~~rust"), Some((b'~', 3, "rust")));
        assert!(!is_closing_fence("  ~~", b'~', 3));
        assert!(is_closing_fence("   ~~~~", b'~', 3));
        assert!(is_error_code_token("E0425"));
        assert!(!is_error_code_token("E0425x"));
    }

    #[test]
    fn hoists_inner_attributes_after_unhiding_lines() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let code = preprocess_hidden_lines("#![no_std]\n# use core::fmt;\n##[test]");
            let (attrs, body) = split_crate_attrs(code.as_str());
            assert_eq!(attrs.as_str(), "#![no_std]\n");
            assert_eq!(body.as_str(), "use core::fmt;\n#[test]\n");
            let (attrs, body) = split_crate_attrs("#![doc = stringify!([x])]\n#![\n /* ] */ no_main\n] fn f() {}");
            assert_eq!(attrs.as_str(), "#![doc = stringify!([x])]\n#![\n /* ] */ no_main\n]\n");
            assert_eq!(body.as_str(), " fn f() {}\n");
        }
    }
}
