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
    while let Some(open) = rest.find('«') {
        let before = &rest[..open];
        if !before.is_empty() {
            emit_code(before, out);
        }
        let after_open = &rest[open + '«'.len_utf8()..];
        if let Some(close) = after_open.find('»') {
            let hint = &after_open[..close];
            out.push_str("<span class=\"inlay\">");
            push_escaped(out, hint);
            out.push_str("</span>");
            rest = &after_open[close + '»'.len_utf8()..];
        } else {
            emit_code(&rest[open..], out);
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

    while i < len {
        let b = bytes[i];
        // Line comment: `//...` or `--...` (Lean proof block comments)
        if (b == b'/' && i + 1 < len && bytes[i + 1] == b'/')
            || (b == b'-' && i + 1 < len && bytes[i + 1] == b'-')
        {
            let start = i;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            push_span(out, "hljs-comment", &src[start..i]);
            continue;
        }
        // Block comment: `/* ... */`
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let start = i;
            i += 2;
            while i + 1 < len && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(len);
            push_span(out, "hljs-comment", &src[start..i]);
            continue;
        }
        // Double-quoted string literal
        if b == b'"' {
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            push_span(out, "hljs-string", &src[start..i]);
            continue;
        }
        // Attribute: `#[...]`
        if b == b'#' && i + 1 < len && (bytes[i + 1] == b'[' || bytes[i + 1] == b'!') {
            let start = i;
            while i < len && bytes[i] != b']' && bytes[i] != b'\n' {
                i += 1;
            }
            if i < len && bytes[i] == b']' {
                i += 1;
            }
            push_span(out, "hljs-meta", &src[start..i]);
            continue;
        }
        // Number literal
        if b.is_ascii_digit() {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.') {
                i += 1;
            }
            push_span(out, "hljs-number", &src[start..i]);
            continue;
        }
        // Identifier / keyword / type / function call
        if is_ident_start(b) {
            let start = i;
            i += 1;
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
            }
            let word = &src[start..i];
            // Peek ahead for `(` to highlight function call heads
            let mut look = i;
            while look < len && bytes[look] == b' ' {
                look += 1;
            }
            let is_call = look < len && (bytes[look] == b'(' || bytes[look] == b'!');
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
        let ch = src[i..].chars().next().unwrap_or(' ');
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
        out.push_str(&line[..lead]);
        if trimmed.starts_with('#') {
            push_span(out, "hljs-comment", trimmed);
            continue;
        }
        if trimmed.starts_with('[') {
            if let Some(comment_pos) = trimmed.find('#') {
                push_span(out, "hljs-section", &trimmed[..comment_pos]);
                push_span(out, "hljs-comment", &trimmed[comment_pos..]);
            } else {
                push_span(out, "hljs-section", trimmed);
            }
            continue;
        }
        if let Some(eq_pos) = trimmed.find('=') {
            let key = &trimmed[..eq_pos];
            let rest = &trimmed[eq_pos + 1..];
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
    while i < len {
        let b = bytes[i];
        if b == b'#' {
            push_span(out, "hljs-comment", &val[i..]);
            return;
        }
        if b == b'"' {
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            push_span(out, "hljs-string", &val[start..i]);
            continue;
        }
        let ch = val[i..].chars().next().unwrap_or(' ');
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

        while i < len {
            let b = bytes[i];
            if b.is_ascii_whitespace() {
                let start = i;
                while i < len && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                out.push_str(&line[start..i]);
                continue;
            }
            if b == b'#' {
                push_span(out, "hljs-comment", &line[i..]);
                break;
            }
            if b == b'"' || b == b'\'' {
                let quote = b;
                let start = i;
                i += 1;
                while i < len && bytes[i] != quote {
                    if quote == b'"' && bytes[i] == b'\\' && i + 1 < len {
                        i += 2;
                        continue;
                    }
                    i += 1;
                }
                if i < len {
                    i += 1;
                }
                push_span(out, "hljs-string", &line[start..i]);
                expect_cmd = false;
                continue;
            }
            if b == b'|' || b == b'&' || b == b';' || b == b'>' {
                let start = i;
                i += 1;
                if i < len && bytes[i] == b {
                    i += 1;
                }
                push_span(out, "hljs-keyword", &line[start..i]);
                expect_cmd = true;
                continue;
            }
            let start = i;
            while i < len
                && !bytes[i].is_ascii_whitespace()
                && !matches!(bytes[i], b'|' | b'&' | b';' | b'>' | b'#')
            {
                i += 1;
            }
            let word = &line[start..i];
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
