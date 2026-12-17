//! Borrowed source tokens for the entry-file outline. Keep delimiters inside
//! comments and literals opaque, even when scanning an unfinished file.

use blaze_own::cap::BTreeSet;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_tool_rt::guarded::Scratch;
use bstd::unicode::{is_xid_continue, is_xid_start};

use crate::{ExportItem, Text};

#[derive(Clone, Copy)]
struct Token<'s> {
    text: &'s str,
    start: usize,
    line: u32,
}

#[blaze::pure]
fn tokens(src: &str, docs_only: bool) -> impl Iterator<Item = Token<'_>> + Clone {
    let mut rest = src;
    let mut line = 1u32;
    core::iter::from_fn(move || loop {
        let before = rest;
        let first = rest.chars().next()?;
        let skip = if let Some(body) = rest.strip_prefix("f\"") {
            Some(interpolated(body))
        } else {
            opaque(rest)
        };
        rest = if let Some(tail) = skip {
            tail
        } else if let Some(tail) = rest.strip_prefix("|>").or_else(|| rest.strip_prefix("..")) {
            tail
        } else if first == '_' || is_xid_start(first) || first == '\'' {
            // Keep r# and lifetime prefixes attached, so r#match and 'match
            // can never introduce a match expression.
            let name = rest.strip_prefix('\'').unwrap_or(rest);
            name.strip_prefix("r#").unwrap_or(name).trim_start_matches(is_xid_continue)
        } else {
            rest.get(first.len_utf8()..)?
        };
        let text = before.get(..before.len().checked_sub(rest.len())?)?;
        let start = src.len().checked_sub(before.len())?;
        if docs_only {
            if let Some(doc) = text.strip_prefix("//!") {
                // Preserve standalone doc lines only. Each prefix scan stops
                // at the previous newline, and a line has at most one //.
                let prefix = src.get(..start)?.rsplit('\n').next()?;
                if prefix.trim().is_empty() {
                    return Some(Token { text: doc.trim(), start, line });
                }
            }
        } else if skip.is_none() {
            return Some(Token { text, start, line });
        } else {
            for _ in text.match_indices('\n') {
                line = line.saturating_add(1);
            }
        }
    })
}

/// Share literal and comment boundaries with declaration scanning. A raw
/// string or nested block comment can contain entire lines starting in //!.
#[blaze::pure]
pub(crate) fn inner_docs(src: &str) -> impl Iterator<Item = &str> {
    let input = if src.contains("//!") { src } else { "" };
    tokens(input, true).map(|token| token.text)
}

// Return the unconsumed suffix. Every successful branch advances at least
// one scalar and all slicing boundaries come from UTF-8 string operations.
#[blaze::pure]
fn opaque(s: &str) -> Option<&str> {
    if s.starts_with(|c: char| c.is_ascii_digit()) {
        let mut tail = s.trim_start_matches(is_xid_continue);
        if let Some(frac) = tail.strip_prefix('.') {
            if frac.starts_with(|c: char| c.is_ascii_digit()) {
                tail = frac.trim_start_matches(is_xid_continue);
            }
        }
        return Some(tail);
    }
    if s.starts_with(char::is_whitespace) {
        return Some(s.trim_start());
    }
    if s.starts_with("//") {
        return Some(s.split_once('\n').map_or("", |(_, tail)| tail));
    }
    if let Some(mut body) = s.strip_prefix("/*") {
        let mut depth = 1usize;
        while depth != 0 {
            if let Some(tail) = body.strip_prefix("/*") {
                depth = depth.saturating_add(1);
                body = tail;
            } else if let Some(tail) = body.strip_prefix("*/") {
                depth -= 1;
                body = tail;
            } else {
                let mut chars = body.chars();
                if chars.next().is_none() {
                    return Some("");
                }
                body = chars.as_str();
            }
        }
        return Some(body);
    }
    let literal = s.strip_prefix(['b', 'c']).unwrap_or(s);
    if let Some(raw) = literal.strip_prefix("re").or_else(|| literal.strip_prefix('r')) {
        let quote = raw.trim_start_matches('#');
        let hashes = raw.get(..raw.len() - quote.len())?;
        let mut body = quote.strip_prefix('"')?;
        while let Some((_, tail)) = body.split_once('"') {
            if let Some(end) = tail.strip_prefix(hashes) {
                return Some(end);
            }
            body = tail;
        }
        return Some("");
    }
    let mut chars = literal.chars();
    let delimiter = chars.next()?;
    if delimiter == '\'' {
        let mut look = chars.clone();
        let first = look.next()?;
        if !s.starts_with("b'") && (first == '_' || is_xid_start(first)) && look.next() != Some('\'') {
            return None;
        }
    } else if delimiter != '"' {
        return None;
    }
    while let Some(c) = chars.next() {
        if c == delimiter {
            return Some(chars.as_str());
        }
        if c == '\\' {
            let _ = chars.next();
        }
    }
    Some("")
}

// A quoted string inside an interpolation must not end its enclosing
// f-string. Match the compiler's 128-frame bound and keep an incomplete
// suffix opaque if the nesting limit is exceeded.
#[blaze::pure]
fn interpolated(mut body: &str) -> &str {
    let mut braces = [0usize; 128];
    let mut level = 0usize;
    while let Some(depth) = braces.get_mut(level) {
        let mut chars = body.chars();
        let Some(c) = chars.next() else { break };
        let tail = chars.as_str();
        if *depth == 0 {
            body = match c {
                '"' if level == 0 => return tail,
                '"' => {
                    level -= 1;
                    tail
                }
                '\\' => {
                    let _ = chars.next();
                    chars.as_str()
                }
                '{' => {
                    if let Some(escaped) = tail.strip_prefix('{') {
                        escaped
                    } else {
                        *depth = 1;
                        tail
                    }
                }
                _ => tail,
            };
        } else if let Some(inner) = body.strip_prefix("f\"") {
            level += 1;
            body = inner;
        } else if let Some(end) = opaque(body) {
            body = end;
        } else if is_xid_continue(c) {
            body = tail.trim_start_matches(is_xid_continue);
        } else {
            if c == '{' {
                *depth = depth.saturating_add(1);
            } else if c == '}' {
                *depth -= 1;
            }
            body = tail;
        }
    }
    ""
}

/// Walk entry tokens once. Look ahead from declaration starts only, leaving bodies
/// visible to the expression index and keeping private functions out of the public API.
pub(crate) fn index_source<'a>(
    src: &str,
    exports: &mut Scratch<'a, ExportItem<'a>>,
    private_fns: &mut Scratch<'a, ExportItem<'a>>,
    terms: &mut Text<'a>,
    alloc: Alloc<'a>,
) {
    with alloc = alloc {
        let mut words = LinearGuard::new(BTreeSet::<&str>::new(), |v| v.drop_with(alloc));
        let mut stream = tokens(src, false);
        let mut previous = "";
        let mut header_end = 0;
        while let Some(token) = stream.next() {
            let word = token.text;
            if token.start >= header_end && matches!(word, "pub" | "comptime" | "fn" | "async" | "unsafe" | "const" | "extern") {
                if let Some((public, kind, name, end)) = declaration(word, stream.clone()) {
                    if let Some(signature) = src.get(token.start..end).map(str::trim_end) {
                        header_end = end;
                        let lines = u32::try_from(signature.lines().count()).unwrap_or(u32::MAX);
                        let item = ExportItem {
                            kind: Text::from_str(kind),
                            name: Text::from_str(name),
                            line: token.line,
                            end_line: token.line.saturating_add(lines.saturating_sub(1)),
                            signature: Text::from_str(signature),
                        };
                        if public {
                            exports.push(item);
                        } else {
                            private_fns.push(item);
                        }
                    }
                }
            }
            if word == "|>" {
                words.insert("|>");
            } else if previous == "." && word == "match" && stream.clone().next().map(|t| t.text) == Some("{") {
                words.insert(".match");
                words.insert("match");
            } else if word.starts_with('_') || word.chars().next().is_some_and(is_xid_start) {
                words.insert(word);
            }
            previous = word;
        }
        for word in words.iter() {
            terms.push_str(word);
            terms.push(' ');
        }
    }
}

fn declaration<'s>(
    first: &'s str,
    mut rest: impl Iterator<Item = Token<'s>> + Clone,
) -> Option<(bool, &'static str, &'s str, usize)> {
    let mut public = first == "pub";
    let mut keyword = if public { rest.next()?.text } else { first };
    if public && keyword == "(" {
        public = false;
        // Distinguish restricted visibility from a public tuple field.
        match rest.next()?.text {
            "crate" | "self" | "super" => {
                if rest.next()?.text != ")" {
                    return None;
                }
            }
            "in" => loop {
                match rest.next()?.text {
                    ")" => break,
                    "(" | "{" | "}" | ";" | "pub" => return None,
                    _ => {}
                }
            },
            _ => return None,
        }
        keyword = rest.next()?.text;
    }
    // Only function modifiers can precede fn. Bound lookahead on repeated
    // contextual keywords in incomplete source.
    for _ in 0..6 {
        if !matches!(keyword, "comptime" | "async" | "unsafe" | "extern" | "default" | "const") {
            break;
        }
        let next = rest.clone().next()?.text;
        if keyword == "const" && !matches!(next, "fn" | "unsafe" | "extern" | "comptime") {
            break;
        }
        keyword = rest.next()?.text;
    }
    if !public && keyword != "fn" {
        return None;
    }
    let kind = match keyword {
        "fn" => "fn",
        "struct" => "struct",
        "enum" => "enum",
        "union" => "union",
        "type" => "type",
        "mod" => "mod",
        "trait" => "trait",
        "const" => "const",
        "static" => "static",
        "use" => "use",
        _ => return None,
    };
    let mut name = rest.next()?;
    if kind == "static" && name.text == "mut" {
        name = rest.next()?;
    }
    if kind == "use" {
        if name.text == "{" {
            return None;
        }
        for t in rest.by_ref() {
            match t.text {
                ";" | "{" | "pub" => break,
                "*" => return None,
                ":" => {}
                _ => name = t,
            }
        }
    }
    let ident = name.text.strip_prefix("r#").unwrap_or(name.text);
    if !ident.starts_with('_') && !is_xid_start(ident.chars().next()?) {
        return None;
    }
    let mut end = name.start.checked_add(name.text.len())?;
    if kind == "fn" {
        let mut depth = 0usize;
        let mut angles = 0usize;
        let mut prev = "";
        for t in rest {
            match t.text {
                "{" if depth == 0 && angles == 0 && prev != "const" => break,
                ";" | "}" if depth == 0 => break,
                "pub" if depth == 0 => break,
                "(" | "[" | "{" => depth = depth.saturating_add(1),
                ")" | "]" | "}" => depth = depth.saturating_sub(1),
                "<" if depth == 0 => angles = angles.saturating_add(1),
                ">" if depth == 0 && prev != "-" => angles = angles.saturating_sub(1),
                _ => {}
            }
            prev = t.text;
            end = t.start.checked_add(t.text.len())?;
        }
    }
    Some((public, kind, name.text, end))
}
