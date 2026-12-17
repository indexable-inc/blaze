//! Pure `#![no_std]` syntax tokenizer for `blaze-preview`: produces lightweight colored token
//! spans for Rust, TypeScript/JS, Python, Go, C/C++, Shell, Nix, TOML, JSON, YAML, SQL, Lean,
//! and Flecs with zero regexes and zero OS calls.

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith};

/// Semantic syntax token class mapped to palette colors by any UI renderer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Plain,
    Keyword,
    Function,
    Type,
    String,
    Number,
    Comment,
    Attr,
    Key,
    Punct,
}

/// One highlighted slice on a single line of code.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CodeSpan {
    pub text: String,
    pub kind: TokenKind,
}

/// One syntax-highlighted source line.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CodeLine {
    pub line_no: u32,
    pub spans: Vec<CodeSpan>,
}

impl<'a> DropWith<Alloc<'a>> for CodeSpan {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { text, .. } = self;
        text.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for CodeLine {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { spans, .. } = self;
        spans.drop_with_alloc_elems(alloc);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LangStyle {
    CStyle,
    HashComment,
    Sql,
    Lean,
}

fn lang_style(lang: &str) -> LangStyle {
    match lang {
        "Python" | "Python script" | "Shell" | "Shell script" | "Nix" | "Nix flake" | "TOML"
        | "YAML" | "Makefile" | "Justfile" | "Dockerfile" | "Clippy config" | "Rustfmt config"
        | "Cargo manifest" | "Cargo lock" | "uv lock" | "Blaze lock" | "Python proj" | "Ruby"
        | "Ruby script" | "Perl script" => LangStyle::HashComment,
        "SQL" => LangStyle::Sql,
        "Lean 4" => LangStyle::Lean,
        _ => LangStyle::CStyle,
    }
}

fn is_keyword(word: &str, lang: &str) -> bool {
    match lang {
        "Rust" => matches!(
            word,
            "fn" | "let" | "mut" | "pub" | "struct" | "enum" | "impl" | "trait" | "for" | "in"
                | "while" | "loop" | "if" | "else" | "match" | "return" | "use" | "mod" | "const"
                | "static" | "type" | "where" | "as" | "ref" | "move" | "async" | "await"
                | "unsafe" | "extern" | "crate" | "super" | "self" | "Self" | "true" | "false"
                | "break" | "continue"
        ),
        "Python" | "Python script" => matches!(
            word,
            "def" | "class" | "import" | "from" | "as" | "if" | "elif" | "else" | "for" | "in"
                | "while" | "return" | "yield" | "with" | "try" | "except" | "finally" | "raise"
                | "pass" | "break" | "continue" | "and" | "or" | "not" | "is" | "None" | "True"
                | "False" | "async" | "await" | "lambda"
        ),
        "TypeScript" | "TSX" | "JavaScript" | "JSX" | "JS script" | "Bun script" => matches!(
            word,
            "function" | "const" | "let" | "var" | "return" | "if" | "else" | "for" | "while"
                | "switch" | "case" | "break" | "continue" | "import" | "export" | "from"
                | "default" | "class" | "interface" | "type" | "enum" | "async" | "await" | "new"
                | "try" | "catch" | "throw" | "true" | "false" | "null" | "undefined" | "as"
        ),
        "Go" => matches!(
            word,
            "func" | "package" | "import" | "var" | "const" | "type" | "struct" | "interface"
                | "if" | "else" | "for" | "range" | "switch" | "case" | "return" | "go" | "defer"
                | "select" | "chan" | "map" | "true" | "false" | "nil"
        ),
        "Shell" | "Shell script" => matches!(
            word,
            "if" | "then" | "else" | "elif" | "fi" | "for" | "in" | "do" | "done" | "while"
                | "case" | "esac" | "function" | "local" | "export" | "return" | "exit" | "set"
        ),
        "Nix" | "Nix flake" => matches!(
            word,
            "let" | "in" | "with" | "inherit" | "if" | "then" | "else" | "rec" | "import"
                | "true" | "false" | "null"
        ),
        "TOML" | "YAML" | "JSON" | "JSONL" | "Cargo manifest" | "Clippy config"
        | "Rustfmt config" => matches!(word, "true" | "false" | "null"),
        _ => matches!(
            word,
            "fn" | "def" | "func" | "let" | "const" | "var" | "if" | "else" | "for" | "while"
                | "return" | "struct" | "enum" | "class" | "import" | "export" | "use" | "pub"
                | "true" | "false" | "null" | "nil"
        ),
    }
}

/// Tokenize up to `max_lines` of `src` into styled [`CodeLine`]s in `alloc`.
pub fn highlight_code(
    src: &str,
    lang: &str,
    max_lines: usize,
) -> Vec<CodeLine> using alloc: Alloc<'_> {
    let style = lang_style(lang);
    let mut out = Vec::new();
    for (idx, raw_line) in src.lines().take(max_lines.min(u32::MAX as usize)).enumerate() {
        let mut spans = Vec::new();
        tokenize_line(raw_line, lang, style, &mut spans);
        out.push(CodeLine {
            line_no: u32::try_from(idx.saturating_add(1)).unwrap_or(u32::MAX),
            spans,
        });
    }
    out
}

fn push_span(spans: &mut Vec<CodeSpan>, text: &str, kind: TokenKind) using alloc: Alloc<'_> {
    if text.is_empty() {
        return;
    }
    if let Some(last) = spans.get_mut_at(spans.len().saturating_sub(1)) {
        if last.kind == kind {
            last.text.push_str(text);
            return;
        }
    }
    spans.push(CodeSpan { text: String::from_str(text), kind });
}

fn tokenize_line(
    mut line: &str,
    lang: &str,
    style: LangStyle,
    spans: &mut Vec<CodeSpan>,
) using alloc: Alloc<'_> {
    // Leading `#` Rust attribute (`#[...]`, `#![...]`) or TOML `[section]` header.
    let trimmed = line.trim_start();
    if matches!(lang, "Rust") && (trimmed.starts_with("#[") || trimmed.starts_with("#![")) {
        push_span(spans, line, TokenKind::Attr);
        return;
    }
    if matches!(
        lang,
        "TOML" | "Cargo manifest" | "Clippy config" | "Rustfmt config" | "Cargo lock" | "uv lock"
    ) && trimmed.starts_with('[')
        && trimmed.ends_with(']')
    {
        push_span(spans, line, TokenKind::Attr);
        return;
    }

    let mut chars = line.chars();
    let mut hash_allowed = true;
    while let Some(ch) = chars.next() {
        let rest = chars.as_str();
        let is_comment = match style {
            LangStyle::CStyle => ch == '/' && rest.starts_with('/'),
            LangStyle::HashComment => ch == '#' && hash_allowed,
            LangStyle::Sql | LangStyle::Lean => ch == '-' && rest.starts_with('-'),
        };
        if is_comment {
            push_span(spans, line, TokenKind::Comment);
            return;
        }

        let kind = if ch == '"' || (ch == '\'' && !(lang == "Rust" && is_rust_lifetime(rest))) {
            let mut esc = false;
            for c in chars.by_ref() {
                if esc {
                    esc = false;
                } else if c == '\\' {
                    esc = true;
                } else if c == ch {
                    break;
                }
            }
            TokenKind::String
        } else if ch.is_ascii_digit() {
            while chars.as_str().starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.') {
                let _ = chars.next();
            }
            TokenKind::Number
        } else if ch.is_ascii_alphabetic() || ch == '_' {
            // Keep '-' in TOML keys, but don't swallow it in expressions like a-b.
            while chars.as_str().starts_with(|c: char| {
                c.is_ascii_alphanumeric() || c == '_' || (c == '-' && style == LangStyle::HashComment)
            }) {
                let _ = chars.next();
            }
            let Some(word) = line.get(..line.len().saturating_sub(chars.as_str().len())) else { break };
            let look = chars.as_str().trim_start_matches(' ').as_bytes().first().copied();
            let is_kv_key = style == LangStyle::HashComment && matches!(look, Some(b'=' | b':'));
            let is_call = matches!(look, Some(b'(' | b'!'));
            let is_primitive_ty = lang == "Rust"
                && matches!(
                    word,
                    "bool" | "char" | "str" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize"
                        | "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "f32" | "f64"
                );
            let is_pascal_type = ch.is_ascii_uppercase()
                && (word.bytes().any(|c| c.is_ascii_lowercase()) || word.len() >= 2);
            if is_keyword(word, lang) {
                TokenKind::Keyword
            } else if is_kv_key {
                TokenKind::Key
            } else if is_primitive_ty || is_pascal_type {
                TokenKind::Type
            } else if is_call {
                TokenKind::Function
            } else {
                TokenKind::Plain
            }
        } else if ch == ' ' || ch == '\t' {
            while chars.as_str().starts_with([' ', '\t']) {
                let _ = chars.next();
            }
            TokenKind::Plain
        } else if ch.is_ascii_punctuation() {
            TokenKind::Punct
        } else {
            TokenKind::Plain
        };
        let Some(token) = line.get(..line.len().saturating_sub(chars.as_str().len())) else { break };
        hash_allowed = token.ends_with(|c: char| c.is_ascii_whitespace() || c == ';');
        push_span(spans, token, kind);
        line = chars.as_str();
    }
}

fn is_rust_lifetime(rest: &str) -> bool {
    let mut bytes = rest.bytes();
    let Some(next) = bytes.next() else { return false };
    (next.is_ascii_alphabetic() || next == b'_') && bytes.next() != Some(b'\'')
}
