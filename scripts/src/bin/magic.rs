//! magic: ensures every binary record/wire magic literal (`b"BZ..."`, `b"BLZ..."`, or any
//! `const *MAGIC*` byte string literal) is defined in at most ONE non-test `.rs` file under
//! `crates/` (AGENTS.md one-concept-one-home, rule 30).
//!
//!     blaze run -q -p scripts --bin magic -- '{"command": "check"}'
//!     blaze run -q -p scripts --bin magic -- selftest

const DOC: &str = r#"magic: checks that every binary magic byte literal lives in one non-test file.

    blaze run -q -p scripts --bin magic -- '{"command": "check"}'
    blaze run -q -p scripts --bin magic -- '{"command": "check", "root": "."}'
    blaze run -q -p scripts --bin magic -- selftest

    command  check  scan crates/ non-test .rs files via blaze-lex and fail if any `b"BZ..."`,
                    `b"BLZ..."`, or `const *MAGIC*` byte string literal appears in >= 2 files
    root     checkout root (".")
"#;

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_script::{
    TempDir, fail,
    input::{self, Fields, Input, InputError},
    universal_newlines,
};

const SCRIPT: &str = "magic";
const TEST_DIRS: [&str; 4] = ["tests", "benches", "test_data", "fixtures"];
const TEST_FILES: [&str; 2] = ["tests.rs", "test.rs"];

struct Args {
    command: String,
    root: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "root"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of("command", &["check"], Some("check"))?,
            root: f.str("root", Some("."))?,
        })
    }
}

#[derive(Debug, Clone)]
struct Site {
    path: String,
    line: usize,
}

#[derive(Debug, Clone, Copy)]
struct Tok {
    kind: TokKind,
    start: usize,
    end: usize,
    line: usize,
    byte_str: Option<ByteStrKind>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    Ident,
    Literal,
    Punct,
    Other,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ByteStrKind {
    ByteStr,
    RawByteStr(u8),
}

fn is_test_path(parts: &[String]) -> bool {
    let (name, dirs) = parts
        .split_last()
        .map_or(("", &[][..]), |(name, dirs)| (name.as_str(), dirs));
    dirs.iter().any(|part| {
        TEST_DIRS.contains(&part.as_str())
            || part.ends_with("_tests")
            || part.ends_with("_test")
            || part == "testing"
    }) || TEST_FILES.contains(&name)
        || name.ends_with("_tests.rs")
        || name.ends_with("_test.rs")
        || name == "testing.rs"
}

fn rust_files(root: &Path) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    let mut todo = vec![vec!["crates".to_owned()]];
    // Bounded: each directory is listed once; symlinks to directories are not followed.
    while let Some(dir) = todo.pop() {
        let full: PathBuf = dir.iter().fold(root.to_path_buf(), |p, part| p.join(part));
        let Ok(entries) = fs::read_dir(&full) else {
            continue;
        };
        for entry in entries.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if name == "target" {
                continue;
            }
            let mut parts = dir.clone();
            parts.push(name.clone());
            let is_dir = entry.file_type().is_ok_and(|t| t.is_dir());
            if name.ends_with(".rs") {
                out.push(parts.clone());
            }
            if is_dir {
                todo.push(parts);
            }
        }
    }
    out.sort();
    out
}

fn lex_file(text: &str) -> Vec<Tok> {
    let mut toks = Vec::new();
    let mut offset = 0usize;
    let mut line = 1usize;
    for raw in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = raw.len as usize;
        let start = offset;
        let end = offset + len;
        let tok_line = line;
        for &b in &text.as_bytes()[start..end] {
            if b == b'\n' {
                line += 1;
            }
        }
        offset = end;
        match raw.kind {
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => {
                continue;
            }
            TokenKind::Ident | TokenKind::RawIdent => {
                toks.push(Tok { kind: TokKind::Ident, start, end, line: tok_line, byte_str: None });
            }
            TokenKind::Literal { kind, .. } => {
                let byte_str = match kind {
                    LiteralKind::ByteStr { terminated: true } => Some(ByteStrKind::ByteStr),
                    LiteralKind::RawByteStr { n_hashes: Some(n) } => Some(ByteStrKind::RawByteStr(n)),
                    _ => None,
                };
                toks.push(Tok { kind: TokKind::Literal, start, end, line: tok_line, byte_str });
            }
            TokenKind::Pound
            | TokenKind::OpenBracket
            | TokenKind::CloseBracket
            | TokenKind::OpenBrace
            | TokenKind::CloseBrace
            | TokenKind::OpenParen
            | TokenKind::CloseParen
            | TokenKind::Semi
            | TokenKind::Eq
            | TokenKind::Bang
            | TokenKind::Colon
            | TokenKind::Comma => {
                toks.push(Tok { kind: TokKind::Punct, start, end, line: tok_line, byte_str: None });
            }
            _ => {
                toks.push(Tok { kind: TokKind::Other, start, end, line: tok_line, byte_str: None });
            }
        }
    }
    toks
}

/// Decodes a Rust byte string literal (`b"..."` or `br#"..."#`) into its exact bytes.
fn decode_byte_str(raw: &str, kind: ByteStrKind) -> Option<Vec<u8>> {
    match kind {
        ByteStrKind::RawByteStr(hashes) => {
            let prefix = 2 + hashes as usize + 1; // br + #* + "
            let suffix = 1 + hashes as usize; // " + #*
            let inner = raw.get(prefix..raw.len().checked_sub(suffix)?)?;
            Some(inner.as_bytes().to_vec())
        }
        ByteStrKind::ByteStr => {
            let inner = raw.strip_prefix("b\"")?.strip_suffix('"')?;
            let bytes = inner.as_bytes();
            let mut out = Vec::with_capacity(bytes.len());
            let mut i = 0usize;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 1;
                    let &esc = bytes.get(i)?;
                    match esc {
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'\\' => out.push(b'\\'),
                        b'0' => out.push(0),
                        b'\'' => out.push(b'\''),
                        b'"' => out.push(b'"'),
                        b'x' => {
                            let h1 = hex_val(*bytes.get(i + 1)?)?;
                            let h2 = hex_val(*bytes.get(i + 2)?)?;
                            out.push((h1 << 4) | h2);
                            i += 2;
                        }
                        b'\n' => {
                            while bytes.get(i + 1).is_some_and(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n')) {
                                i += 1;
                            }
                        }
                        _ => return None,
                    }
                    i += 1;
                } else {
                    out.push(bytes[i]);
                    i += 1;
                }
            }
            Some(out)
        }
    }
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn closing_bracket(toks: &[Tok], text: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut j = open;
    while let Some(t) = toks.get(j) {
        if t.kind == TokKind::Punct {
            match &text[t.start..t.end] {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        return Some(j);
                    }
                }
                _ => {}
            }
        }
        j += 1;
    }
    None
}

/// Returns `true` if the outer attribute tokens in `attr_open..=attr_close` (`[ ... ]`) mark test
/// code (`#[cfg(test)]`, `#[cfg(all(test, ...))]`, `#[test]`, `#[...::test]`).
fn is_test_attr(toks: &[Tok], text: &str, attr_open: usize, attr_close: usize) -> bool {
    let slice = &toks[attr_open + 1..attr_close];
    if slice.is_empty() {
        return false;
    }
    let first = &text[slice[0].start..slice[0].end];
    if first == "test" && slice.len() == 1 {
        return true;
    }
    if slice.last().is_some_and(|t| &text[t.start..t.end] == "test")
        && slice.len() >= 3
        && slice.iter().any(|t| &text[t.start..t.end] == ":")
    {
        return true;
    }
    if first == "cfg" && slice.len() >= 4 && &text[slice[1].start..slice[1].end] == "(" {
        // Check `cfg(test)` or `cfg(all(test, ...))` (not `cfg(not(test))`).
        let mut idx = 2;
        if idx < slice.len() && &text[slice[idx].start..slice[idx].end] == "test" {
            return true;
        }
        if idx + 2 < slice.len()
            && &text[slice[idx].start..slice[idx].end] == "all"
            && &text[slice[idx + 1].start..slice[idx + 1].end] == "("
        {
            idx += 2;
            while idx < slice.len() {
                let s = &text[slice[idx].start..slice[idx].end];
                if s == "test" {
                    return true;
                }
                if s == "not" {
                    if let Some(c) = closing_bracket(toks, text, attr_open + 1 + idx + 1) {
                        idx = c.saturating_sub(attr_open + 1);
                    }
                }
                idx += 1;
            }
        }
    }
    false
}

/// Skips one item (past its `;` or matching `{ ... }`) starting at `start`.
fn skip_item(toks: &[Tok], text: &str, start: usize) -> usize {
    let mut k = start;
    // Skip any stacked outer attributes `#[...]` on the same item.
    while k + 1 < toks.len()
        && &text[toks[k].start..toks[k].end] == "#"
        && &text[toks[k + 1].start..toks[k + 1].end] == "["
    {
        let Some(end) = closing_bracket(toks, text, k + 1) else {
            return toks.len();
        };
        k = end + 1;
    }
    while k < toks.len() {
        let s = &text[toks[k].start..toks[k].end];
        if s == ";" {
            return k + 1;
        }
        if s == "{" {
            return closing_bracket(toks, text, k).map_or(toks.len(), |c| c + 1);
        }
        if s == "(" || s == "[" {
            k = closing_bracket(toks, text, k).map_or(toks.len(), |c| c + 1);
            continue;
        }
        k += 1;
    }
    toks.len()
}

fn is_blaze_magic_bytes(bytes: &[u8]) -> bool {
    bytes.len() >= 4 && (bytes.starts_with(b"BZ") || bytes.starts_with(b"BLZ"))
}

fn format_magic(bytes: &[u8]) -> String {
    let mut out = String::from("b\"");
    for &b in bytes {
        match b {
            0 => out.push_str("\\0"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            0x20..=0x7E => out.push(b as char),
            _ => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\x{b:02x}");
            }
        }
    }
    out.push('"');
    out
}

/// Scans one non-test `.rs` file for `b"BZ..."` / `b"BLZ..."` literals and `const *MAGIC*` byte
/// string literals, skipping `#[cfg(test)]` / `#[test]` items.
fn scan_file(rel_path: &str, text: &str, found: &mut BTreeMap<Vec<u8>, Vec<Site>>) {
    let toks = lex_file(text);
    let mut seen_in_file: BTreeSet<Vec<u8>> = BTreeSet::new();
    let mut record = |bytes: Vec<u8>, line: usize| {
        if seen_in_file.insert(bytes.clone()) {
            found
                .entry(bytes)
                .or_default()
                .push(Site { path: rel_path.to_owned(), line });
        }
    };

    let mut i = 0usize;
    while i < toks.len() {
        let s = &text[toks[i].start..toks[i].end];
        // Skip `#[cfg(test)]` / `#[test]` attributed items completely.
        if s == "#"
            && i + 1 < toks.len()
            && &text[toks[i + 1].start..toks[i + 1].end] == "["
            && let Some(attr_end) = closing_bracket(&toks, text, i + 1)
        {
            if is_test_attr(&toks, text, i + 1, attr_end) {
                i = skip_item(&toks, text, attr_end + 1);
                continue;
            }
            i = attr_end + 1;
            continue;
        }
        // `const *MAGIC* ... = ... b"..." ... ;`
        if toks[i].kind == TokKind::Ident
            && s == "const"
            && i + 1 < toks.len()
            && toks[i + 1].kind == TokKind::Ident
            && text[toks[i + 1].start..toks[i + 1].end].contains("MAGIC")
        {
            let mut k = i + 2;
            let mut depth = 0usize;
            let mut saw_eq = false;
            while k < toks.len() {
                let ks = &text[toks[k].start..toks[k].end];
                match ks {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth = depth.saturating_sub(1),
                    ";" if depth == 0 => break,
                    "=" if depth == 0 => saw_eq = true,
                    _ if saw_eq => {
                        if let Some(bs_kind) = toks[k].byte_str
                            && let Some(bytes) = decode_byte_str(ks, bs_kind)
                            && bytes.len() >= 4
                        {
                            record(bytes, toks[k].line);
                        }
                    }
                    _ => {}
                }
                k += 1;
            }
            i = k + 1;
            continue;
        }
        // Any `b"BZ..."` or `b"BLZ..."` byte string literal.
        if let Some(bs_kind) = toks[i].byte_str
            && let Some(bytes) = decode_byte_str(s, bs_kind)
            && is_blaze_magic_bytes(&bytes)
        {
            record(bytes, toks[i].line);
        }
        i += 1;
    }
}

fn check_tree(root: &Path) -> (usize, Vec<String>) {
    let mut found: BTreeMap<Vec<u8>, Vec<Site>> = BTreeMap::new();
    for parts in rust_files(root) {
        if is_test_path(&parts) {
            continue;
        }
        let rel = parts.join("/");
        let full = parts.iter().fold(root.to_path_buf(), |p, part| p.join(part));
        let Ok(bytes) = fs::read(&full) else {
            fail(SCRIPT, &format!("{} could not be read", full.display()));
        };
        let text = universal_newlines(String::from_utf8_lossy(&bytes).into_owned());
        scan_file(&rel, &text, &mut found);
    }

    let mut problems = Vec::new();
    for (magic, sites) in &found {
        if sites.len() >= 2 {
            let where_ = sites
                .iter()
                .map(|s| format!("{}:{}", s.path, s.line))
                .collect::<Vec<_>>()
                .join(", ");
            problems.push(format!(
                "magic {} appears in {} non-test files ({where_}): define ONE `pub const` in its owning crate and import it everywhere else",
                format_magic(magic),
                sites.len()
            ));
        }
    }
    (found.len(), problems)
}

fn selftest() {
    let tmp = TempDir::new("magic-selftest").expect("tempdir");
    let root = tmp.path();
    fs::create_dir_all(root.join("crates/a/src")).unwrap();
    fs::create_dir_all(root.join("crates/b/src")).unwrap();
    fs::create_dir_all(root.join("crates/b/tests")).unwrap();

    // Clean case: unique magics in non-test code; duplicates in tests/comments are ignored.
    fs::write(
        root.join("crates/a/src/lib.rs"),
        r#"
pub const REC_MAGIC: [u8; 4] = *b"BZAA";
pub const CUSTOM_MAGIC: [u8; 4] = *b"CUST";

#[cfg(test)]
mod tests {
    const DUP_IN_TEST: [u8; 4] = *b"BZAA";
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("crates/b/src/lib.rs"),
        r#"
// Comment mentioning b"BZAA" and b"CUST" must not count.
pub const OTHER_MAGIC: [u8; 8] = *b"BLZBB001";
"#,
    )
    .unwrap();
    fs::write(
        root.join("crates/b/tests/integ.rs"),
        r#"const TEST_MAGIC: [u8; 4] = *b"BZAA";"#,
    )
    .unwrap();

    let (count, problems) = check_tree(root);
    assert_eq!(count, 3, "expected 3 unique magics");
    assert!(problems.is_empty(), "expected 0 problems on clean tree, got {problems:?}");

    // Planted collision: duplicate `b"BZAA"` and duplicate `const *MAGIC* = *b"CUST"` in crate b.
    fs::write(
        root.join("crates/b/src/lib.rs"),
        r#"
pub const OTHER_MAGIC: [u8; 8] = *b"BLZBB001";
pub const COLLIDING: [u8; 4] = *b"BZAA";
pub const DUP_MAGIC: [u8; 4] = *b"CUST";
"#,
    )
    .unwrap();
    let (_, problems) = check_tree(root);
    assert_eq!(problems.len(), 2, "expected 2 planted magic collisions, got {problems:?}");
    assert!(problems.iter().any(|p| p.contains("b\"BZAA\"")), "{problems:?}");
    assert!(problems.iter().any(|p| p.contains("b\"CUST\"")), "{problems:?}");
    println!("{SCRIPT}: selftest ok");
}

pub(crate) fn run_cli(args: &[String]) {
    let first = args.first().map(String::as_str).unwrap_or_default();
    if first == "selftest" {
        selftest();
        return;
    }
    if first.is_empty() || first == "-h" || first == "--help" {
        eprint!("{DOC}");
        if first.is_empty() {
            std::process::exit(2);
        }
        return;
    }
    let args = input::parse::<Args>(first, SCRIPT);
    let _ = args.command.as_str();
    let root: PathBuf = fs::canonicalize(&args.root)
        .unwrap_or_else(|_| std::env::current_dir().unwrap_or_default().join(&args.root));
    if !root.join("crates").is_dir() {
        fail(SCRIPT, &format!("{} has no crates/ directory", root.display()));
    }
    let (count, problems) = check_tree(&root);
    for problem in &problems {
        println!("{SCRIPT}: {problem}");
    }
    if !problems.is_empty() {
        std::process::exit(1);
    }
    println!("{SCRIPT}: {count} unique magic headers, 0 cross-file duplicates");
}

#[allow(dead_code, reason = "entry point when built standalone; unused when included in blaze-scripts")]
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    run_cli(&args);
}
