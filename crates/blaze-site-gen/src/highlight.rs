//! Pure `#![no_std]` syntax highlighter for Rust, TOML, and Bash code blocks.
//!
//! Replaces `highlight.js` + `site/gen/highlight.ts` cleanly, emitting the exact `.hljs-*` CSS
//! classes styled by `doc-code` tokens plus `<span class="inlay">...</span>` for `«hint»` spans.

use blaze_own::{Alloc, String as OwnString};

use crate::html::push_escaped;
use crate::schema::CodeLang;

const RUST_KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum",
    "extern", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut",
    "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait", "type",
    "unsafe", "use", "where", "while", "using", "with", "requires", "ensures", "invariant",
    "spec", "proof", "by", "lean", "forall", "region",
];

const RUST_LITERALS: &[&str] = &["true", "false", "None", "Some", "Ok", "Err"];

const RUST_BUILTINS: &[&str] = &[
    "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32",
    "i64", "i128", "isize", "f32", "f64", "Vec", "String", "Option", "Result", "Box", "Rc",
    "Arc", "Path", "MemFs", "Fs", "Net", "Clock", "Alloc", "Db", "Dir", "Out", "ReadOnly",
    "ReadWrite", "Arena",
];

/// Highlight `code` into `out` as HTML safe to place inside `<code>...</code>`.
pub fn highlight_into<'a>(code: &str, lang: CodeLang, out: &mut OwnString<Alloc<'a>>) {
    let trimmed = dedent_bounds(code);
    match lang {
        CodeLang::Plain => write_with_inlays(trimmed, out, |chunk, dst| push_escaped(dst, chunk)),
        CodeLang::Bash => highlight_bash(trimmed, out),
        CodeLang::Toml => write_with_inlays(trimmed, out, highlight_toml_chunk),
        CodeLang::Rust => write_with_inlays(trimmed, out, highlight_rust_chunk),
    }
}

fn dedent_bounds(src: &str) -> &str {
    src.trim_matches(|c| c == '\n' || c == '\r')
}

/// Split `«hint»` editor inlay segments out of `src`, highlighting code chunks via `emit_code`
/// and wrapping hints in `<span class="inlay">`.
fn write_with_inlays<'a, F>(src: &str, out: &mut OwnString<Alloc<'a>>, mut emit_code: F)
where
    F: FnMut(&str, &mut OwnString<Alloc<'a>>),
{
    let mut rest = src;
    while let Some((before, after_open)) = rest.split_once('«') {
        if !before.is_empty() {
            emit_code(before, out);
        }
        if let Some((hint, tail)) = after_open.split_once('»') {
            out.push_str("<span class=\"inlay\">");
            push_escaped(out, hint);
            out.push_str("</span>");
            rest = tail;
        } else {
            if let Some(unclosed) = rest.strip_prefix(before) {
                emit_code(unclosed, out);
            }
            return;
        }
    }
    if !rest.is_empty() {
        emit_code(rest, out);
    }
}

fn push_span<'a>(out: &mut OwnString<Alloc<'a>>, class: &str, text: &str) {
    out.push_str("<span class=\"");
    out.push_str(class);
    out.push_str("\">");
    push_escaped(out, text);
    out.push_str("</span>");
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn highlight_rust_chunk<'a>(src: &str, out: &mut OwnString<Alloc<'a>>) {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while let Some(&b) = bytes.get(i) {
        // Line comment: `//...` or `--...` (Lean proof block comments)
        if matches!(b, b'/' | b'-') && bytes.get(i + 1) == Some(&b) {
            let start = i;
            while bytes.get(i).is_some_and(|&c| c != b'\n') {
                i += 1;
            }
            let Some(token) = src.get(start..i) else { return };
            push_span(out, "hljs-comment", token);
            continue;
        }
        // Block comment: `/* ... */`
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            let start = i;
            let Some(body) = src.get(i + 2..) else { return };
            i = match body.split_once("*/") {
                Some((_, tail)) => len - tail.len(),
                None => len,
            };
            let Some(token) = src.get(start..i) else { return };
            push_span(out, "hljs-comment", token);
            continue;
        }
        // Double-quoted string literal
        if b == b'"' {
            let start = i;
            i += 1;
            while let Some(&c) = bytes.get(i) {
                if c == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if c == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            let Some(token) = src.get(start..i) else { return };
            push_span(out, "hljs-string", token);
            continue;
        }
        // Attribute: `#[...]`
        if b == b'#' && matches!(bytes.get(i + 1).copied(), Some(b'[' | b'!')) {
            let start = i;
            while bytes.get(i).is_some_and(|&c| c != b']' && c != b'\n') {
                i += 1;
            }
            if bytes.get(i) == Some(&b']') {
                i += 1;
            }
            let Some(token) = src.get(start..i) else { return };
            push_span(out, "hljs-meta", token);
            continue;
        }
        // Number literal
        if b.is_ascii_digit() {
            let start = i;
            while bytes.get(i).is_some_and(|&c| c.is_ascii_alphanumeric() || c == b'_' || c == b'.') {
                i += 1;
            }
            let Some(token) = src.get(start..i) else { return };
            push_span(out, "hljs-number", token);
            continue;
        }
        // Identifier / keyword / type / function call
        if is_ident_start(b) {
            let start = i;
            i += 1;
            while bytes.get(i).copied().is_some_and(is_ident_continue) {
                i += 1;
            }
            let Some(word) = src.get(start..i) else { return };
            // Peek ahead for `(` to highlight function call heads
            let Some(tail) = src.get(i..) else { return };
            let is_call = matches!(tail.trim_start_matches(' ').as_bytes().first().copied(), Some(b'(' | b'!'));
            if RUST_KEYWORDS.contains(&word) {
                push_span(out, "hljs-keyword", word);
            } else if RUST_LITERALS.contains(&word) {
                push_span(out, "hljs-literal", word);
            } else if RUST_BUILTINS.contains(&word)
                || word.as_bytes().first().is_some_and(|c| c.is_ascii_uppercase())
            {
                push_span(out, "hljs-type", word);
            } else if is_call {
                push_span(out, "hljs-title function_", word);
            } else {
                push_escaped(out, word);
            }
            continue;
        }
        // UTF-8 safe single-char advance
        let Some(ch) = src.get(i..).and_then(|s| s.chars().next()) else { return };
        let mut buf = [0u8; 4];
        push_escaped(out, ch.encode_utf8(&mut buf));
        i += ch.len_utf8();
    }
}

fn highlight_toml_chunk<'a>(src: &str, out: &mut OwnString<Alloc<'a>>) {
    for (idx, line) in src.split('\n').enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        let trimmed = line.trim_start();
        let lead = line.len().saturating_sub(trimmed.len());
        let Some(indent) = line.get(..lead) else { return };
        out.push_str(indent);
        if trimmed.starts_with('#') {
            push_span(out, "hljs-comment", trimmed);
            continue;
        }
        if trimmed.starts_with('[') {
            if let Some((section, comment)) = trimmed
                .find('#')
                .and_then(|pos| Some((trimmed.get(..pos)?, trimmed.get(pos..)?)))
            {
                push_span(out, "hljs-section", section);
                push_span(out, "hljs-comment", comment);
            } else {
                push_span(out, "hljs-section", trimmed);
            }
            continue;
        }
        if let Some((key, rest)) = trimmed.split_once('=') {
            push_span(out, "hljs-attr", key);
            out.push('=');
            highlight_toml_value(rest, out);
        } else {
            push_escaped(out, trimmed);
        }
    }
}

fn highlight_toml_value<'a>(val: &str, out: &mut OwnString<Alloc<'a>>) {
    let bytes = val.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        if b == b'#' {
            let Some(token) = val.get(i..) else { return };
            push_span(out, "hljs-comment", token);
            return;
        }
        if b == b'"' {
            let start = i;
            i += 1;
            while let Some(&c) = bytes.get(i) {
                if c == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if c == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            let Some(token) = val.get(start..i) else { return };
            push_span(out, "hljs-string", token);
            continue;
        }
        let Some(ch) = val.get(i..).and_then(|s| s.chars().next()) else { return };
        let mut buf = [0u8; 4];
        push_escaped(out, ch.encode_utf8(&mut buf));
        i += ch.len_utf8();
    }
}

fn highlight_bash<'a>(src: &str, out: &mut OwnString<Alloc<'a>>) {
    for (line_idx, line) in src.split('\n').enumerate() {
        if line_idx > 0 {
            out.push('\n');
        }
        let bytes = line.as_bytes();
        let len = bytes.len();
        let mut i = 0usize;
        let mut expect_cmd = true;

        while let Some(&b) = bytes.get(i) {
            if b.is_ascii_whitespace() {
                let start = i;
                while bytes.get(i).is_some_and(u8::is_ascii_whitespace) {
                    i += 1;
                }
                let Some(token) = line.get(start..i) else { return };
                out.push_str(token);
                continue;
            }
            if b == b'#' {
                let Some(token) = line.get(i..) else { return };
                push_span(out, "hljs-comment", token);
                break;
            }
            if b == b'"' || b == b'\'' {
                let quote = b;
                let start = i;
                i += 1;
                while bytes.get(i).is_some_and(|&c| c != quote) {
                    if quote == b'"' && bytes.get(i) == Some(&b'\\') && i + 1 < len {
                        i += 2;
                        continue;
                    }
                    i += 1;
                }
                if i < len {
                    i += 1;
                }
                let Some(token) = line.get(start..i) else { return };
                push_span(out, "hljs-string", token);
                expect_cmd = false;
                continue;
            }
            if b == b'|' || b == b'&' || b == b';' || b == b'>' {
                let start = i;
                i += 1;
                if bytes.get(i) == Some(&b) {
                    i += 1;
                }
                let Some(token) = line.get(start..i) else { return };
                push_span(out, "hljs-keyword", token);
                expect_cmd = true;
                continue;
            }
            let start = i;
            while bytes.get(i).is_some_and(|&c| {
                !c.is_ascii_whitespace() && !matches!(c, b'|' | b'&' | b';' | b'>' | b'#')
            }) {
                i += 1;
            }
            let Some(word) = line.get(start..i) else { return };
            if word.starts_with('-') {
                push_span(out, "hljs-attr", word);
            } else if expect_cmd {
                push_span(out, "hljs-title function_", word);
                expect_cmd = false;
            } else {
                push_escaped(out, word);
            }
        }
    }
}
