//! Blaze-native doctest extractor and runner (Issue #2917; Rule 1, Rule 3, Rule 4).
//!
//! Zero `rustdoc`, zero `rustc`, zero silent skip:
//! - Pure `#![no_std]`-style extractor (`extract_file`, `wrap_for_check`, `wrap_for_test`,
//!   `lib_doctest_enabled`, `collect_mod_files`) parses `///`, `//!`, `/** ... */`, `/*! ... */`,
//!   and `#[doc = "..."]` / `#![doc = "..."]` fenced Rust code blocks using explicit `Alloc<'a>`.
//! - Respects `[lib] doctest = false` in `Cargo.toml`, fence attributes (`ignore`, `text` and
//!   other non-Rust languages, `no_run`, `compile_fail`, `should_panic`, `edition2015`/`2018`/
//!   `2021`/`2024`), hidden `# ` lines, `##` unescaping, `#![...]` hoisting, and automatic
//!   `fn main()` wrapping.
//! - Executes `compile_fail` and `no_run` doctests through Blaze's own check pipeline
//!   (`engine_check`) and `run` / `should_panic` doctests through Blaze's own test runner
//!   (`engine_start::command(..., Command::Test)` with `--lib` so there is no recursion).
//! - A `compile_fail` doctest that unexpectedly compiles FAILS loudly; any infrastructure refusal
//!   is reported as `NOT RUN` (failing the run) and never silently reported green (Rule 3).

use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_manifest::layout::{Entry, Layout, Need, Pass};
use blaze_ladder::{Covariant, format_covariant};
use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
use bstd::int::Int as _;
use crate::guarded::{Guarded, Scratch, format_scratch, guard};
use blaze_run::plan::{Filter, Ignored};
use blaze_run::report::Format;
use bstd::Cx;
use bstd::args::{ArgList, Args};
use bstd::fs::{Content, Dir, Durable, ReadWrite, RemoveAllOpts, WalkLimits};
use bstd::mem::Frame;
use bstd::out::Out;
use bstd::path::Path;

use crate::test_args::TestArgs;
use crate::{CliError, Command, Flags, Phases, Status};

/// Maximum number of source files walked for one library crate (Rule 18).
const MAX_CRATE_FILES: usize = 1024;

/// Edition of a doctest (from the crate's manifest or a fence attribute like `edition2021`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum DoctestEdition {
    E2015,
    E2018,
    E2021,
    E2024,
}

impl DoctestEdition {
    const fn syntax(self) -> edition::Edition {
        match self {
            Self::E2015 => edition::Edition::Edition2015,
            Self::E2018 => edition::Edition::Edition2018,
            Self::E2021 => edition::Edition::Edition2021,
            Self::E2024 => edition::Edition::Edition2024,
        }
    }

    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::E2015 => "2015",
            Self::E2018 => "2018",
            Self::E2021 => "2021",
            Self::E2024 => "2024",
        }
    }

    pub(crate) fn from_manifest(edition: &str) -> Self {
        match edition {
            "2015" => Self::E2015,
            "2018" => Self::E2018,
            "2021" => Self::E2021,
            "2024" => Self::E2024,
            _ => Self::E2024,
        }
    }
}

/// Execution mode of an extracted Rust doctest.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum DoctestKind<'a> {
    /// Compile and execute; must return normally (exit 0).
    Run,
    /// Check / compile only; must compile with 0 errors (not executed).
    NoRun,
    /// Compilation must fail and emit every error code listed on the fence.
    CompileFail { expected_codes: Covariant<'a, Vec<Covariant<'a, String>>> },
    /// Compile and execute; must panic.
    ShouldPanic,
}

/// One extracted Rust doctest from a library source file.
pub(crate) struct Doctest<'a> {
    /// Checkout-relative source file path (e.g. `"src/lib.rs"`).
    pub(crate) file: Guarded<'a, String>,
    /// 1-based source line number of the opening fence.
    pub(crate) line: u32,
    /// Byte offset of the physical comment or doc attribute holding the opening fence.
    source_at: usize,
    /// Execution mode (`Run`, `NoRun`, `CompileFail`, `ShouldPanic`).
    pub(crate) kind: DoctestKind<'a>,
    /// Fence carried `ignore` or `ignore-*`.
    pub(crate) ignore: bool,
    /// Effective edition (fence override or crate default).
    pub(crate) edition: DoctestEdition,
    /// Raw code block lines (doc-comment markers stripped, `# ` lines not yet unhidden).
    pub(crate) raw_code: Guarded<'a, String>,
    /// Preprocessed Rust code (`# ` hidden lines unhidden, `##` unescaped).
    pub(crate) code: Guarded<'a, String>,
    /// Whether the preprocessed code already defines `fn main` or `#![no_main]`.
    pub(crate) has_main: bool,
}

impl<'a> Doctest<'a> {
    /// Deterministic display name used for filtering and reporting (`<pkg>::<file>:<line>`).
    pub(crate) fn display_name(&self, package: &str, alloc: Alloc<'a>) -> Guarded<'a, String> {
        format_scratch(alloc, format_args!("{package}::{}:{}", self.file.0.as_str(), self.line))
    }
}

/// One logical doc-comment line with its 1-based source line number.
struct DocLine<'a> {
    line: u32,
    source_at: usize,
    text: Covariant<'a, String>,
}

/// One logical block of contiguous doc comments/attributes (all outer or all inner).
struct DocBlock<'a> {
    lines: Scratch<'a, DocLine<'a>>,
}

/// Counts from running (or listing) extracted doctests.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct DoctestSummary {
    pub(crate) total: u32,
    pub(crate) passed: u32,
    pub(crate) reused: u32,
    pub(crate) failed: u32,
    pub(crate) ignored: u32,
    pub(crate) not_run: u32,
    pub(crate) filtered: u32,
}

impl DoctestSummary {
    pub(crate) const fn ok(&self) -> bool {
        self.failed == 0 && self.not_run == 0
    }
}

/// Returns whether `[lib]` doctests are enabled in `manifest_toml` (`doctest = false` opts out).
pub(crate) fn lib_doctest_enabled(manifest_toml: &str) -> bool {
    let Ok(frame) = Frame::with_reserve(64 << 10, bstd::mem::Tag::Other) else {
        return true;
    };
    let erased = blaze_own::Erased::new(&frame);
    let Ok(mut layout) = blaze_manifest::layout::Layout::new("", erased.handle()) else {
        return true;
    };
    for _ in 0..16 {
        match layout.pass() {
            Ok(blaze_manifest::layout::Pass::Done(units)) => {
                return units
                    .members
                    .first()
                    .and_then(|m| m.lib.as_ref())
                    .map_or(false, |lib| lib.doctest);
            }
            Ok(blaze_manifest::layout::Pass::Need(needs)) => {
                for need in needs.iter() {
                    match need {
                        blaze_manifest::layout::Need::Manifest(path) => {
                            let text = (path.as_str() == "Cargo.toml").then_some(manifest_toml);
                            if layout.manifest(path.as_str(), text).is_err() {
                                return true;
                            }
                        }
                        blaze_manifest::layout::Need::Listing(dir) => {
                            if dir.as_str() == "src" {
                                let entries = [blaze_manifest::layout::Entry { name: "lib.rs", is_dir: false }];
                                layout.listing(dir.as_str(), Some(&entries));
                            } else if dir.as_str().is_empty() {
                                let entries = [blaze_manifest::layout::Entry { name: "src", is_dir: true }];
                                layout.listing(dir.as_str(), Some(&entries));
                            } else {
                                layout.listing(dir.as_str(), None);
                            }
                        }
                    }
                }
            }
            Err(_) => return true,
        }
    }
    true
}

/// Extracts all Rust doctests from a single Rust source file `source` at `file_path`.
pub(crate) fn extract_file<'a>(
    file_path: &str,
    source: &str,
    default_edition: DoctestEdition,
    alloc: Alloc<'a>,
) -> Scratch<'a, Doctest<'a>> {
    let blocks = collect_doc_blocks(source, alloc);
    let mut out = with alloc = alloc { Scratch::new() };
    for block in blocks.iter() {
        extract_fenced_blocks(file_path, block, default_edition, &mut out, alloc);
    }
    out
}

/// Scans `source` lexically (skipping non-doc comments, strings, raw strings, and char literals)
/// and collects contiguous doc comment / `#[doc = "..."]` blocks with exact 1-based line numbers.
fn collect_doc_blocks<'a>(source: &str, alloc: Alloc<'a>) -> Scratch<'a, DocBlock<'a>> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line: u32 = 1;
    let mut blocks = with alloc = alloc { Scratch::new() };
    // Current contiguous doc block and whether it is inner (`//!`, `/*!`, `#![doc = ...]`).
    let mut cur: Option<(bool, DocBlock<'a>)> = None;

    let flush = |cur: &mut Option<(bool, DocBlock<'a>)>, blocks: &mut Vec<DocBlock<'a>>| {
        if let Some((_, block)) = cur.take().filter(|(_, block)| !block.lines.is_empty()) {
            with alloc = alloc {
                blocks.push(block);
            }
        }
    };

    let push_doc = |cur: &mut Option<(bool, DocBlock<'a>)>,
                    blocks: &mut Vec<DocBlock<'a>>,
                    inner: bool,
                    doc_line: u32,
                    source_at: usize,
                    text: &str| {
        if cur.as_ref().map_or(false, |(cur_inner, _)| *cur_inner != inner) {
            flush(cur, blocks);
        }
        let (_, block) = cur.get_or_insert_with(|| with alloc = alloc { (inner, DocBlock { lines: Scratch::new() }) });
        with alloc = alloc {
            block.lines.push(DocLine { line: doc_line, source_at, text: Covariant::new(String::from_str(text), alloc) });
        }
    };

    while i < len {
        let b = bytes[i];
        // Horizontal whitespace between adjacent doc lines does not break a block.
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            continue;
        }
        if b == b'\n' {
            line = line.saturating_add(1);
            i += 1;
            // A blank line (another newline with only horizontal whitespace) splits doc blocks.
            let mut look = i;
            while look < len && matches!(bytes[look], b' ' | b'\t' | b'\r') {
                look += 1;
            }
            if look < len && bytes[look] == b'\n' {
                flush(&mut cur, &mut blocks);
            }
            continue;
        }

        // Line comments: `///` (not `////`), `//!`, or regular `//`.
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            let start_line = line;
            let end = bytes[i..].iter().position(|&c| c == b'\n').map_or(len, |off| i + off);
            let raw = &source[i..end];
            if let Some(rest) = raw.strip_prefix("///") {
                if !rest.starts_with('/') {
                    let body = rest.strip_suffix('\r').unwrap_or(rest);
                    let body = body.strip_prefix(' ').unwrap_or(body);
                    push_doc(&mut cur, &mut blocks, false, start_line, i, body);
                } else {
                    flush(&mut cur, &mut blocks);
                }
            } else if let Some(rest) = raw.strip_prefix("//!") {
                let body = rest.strip_suffix('\r').unwrap_or(rest);
                let body = body.strip_prefix(' ').unwrap_or(body);
                push_doc(&mut cur, &mut blocks, true, start_line, i, body);
            } else {
                flush(&mut cur, &mut blocks);
            }
            i = end;
            continue;
        }

        // Block comments: `/** ... */` (not `/***` or `/**/`), `/*! ... */`, or regular `/* ... */`.
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let start_line = line;
            let (end_idx, end_line) = scan_block_comment(bytes, i, line);
            let raw = &source[i..end_idx];
            if raw.len() >= 5 && raw.starts_with("/**") && !raw.starts_with("/***") && raw.ends_with("*/") {
                let inner_text = &raw[3..raw.len() - 2];
                push_block_comment_lines(&mut cur, &mut blocks, false, start_line, i, inner_text, alloc);
            } else if raw.len() >= 5 && raw.starts_with("/*!") && raw.ends_with("*/") {
                let inner_text = &raw[3..raw.len() - 2];
                push_block_comment_lines(&mut cur, &mut blocks, true, start_line, i, inner_text, alloc);
            } else {
                flush(&mut cur, &mut blocks);
            }
            i = end_idx;
            line = end_line;
            continue;
        }

        // Doc attribute: `#[doc = "..."]` or `#![doc = "..."]`.
        let attr = if b == b'#' { try_parse_doc_attr(source, i, line, alloc) } else { None };
        if let Some((inner, decoded, next_i, next_line)) = attr {
            let mut attr_line = line;
            for piece in decoded.as_str().split('\n') {
                let clean = piece.strip_suffix('\r').unwrap_or(piece);
                push_doc(&mut cur, &mut blocks, inner, attr_line, i, clean);
                attr_line = attr_line.saturating_add(1);
            }
            i = next_i;
            line = next_line;
            continue;
        }

        // Any non-doc token ends the current doc block.
        flush(&mut cur, &mut blocks);

        // Skip raw string literals (`r#"..."#`, `br#"..."#`, `cr#"..."#`) so inner `///` or fences are ignored.
        if let Some((next_i, next_line)) = try_skip_raw_string(bytes, i, line) {
            i = next_i;
            line = next_line;
            continue;
        }

        // Skip regular string literals (`"..."`, `b"..."`, `c"..."`).
        if b == b'"' || ((b == b'b' || b == b'c') && i + 1 < len && bytes[i + 1] == b'"') {
            let start = if b == b'"' { i } else { i + 1 };
            let (next_i, next_line) = skip_quoted_string(bytes, start, line);
            i = next_i;
            line = next_line;
            continue;
        }

        // Skip char/byte literals (`'a'`, `'\''`, `b'x'`), without eating Rust lifetimes (`'a`).
        if b == b'\'' || (b == b'b' && i + 1 < len && bytes[i + 1] == b'\'') {
            let start = if b == b'\'' { i } else { i + 1 };
            if let Some((next_i, next_line)) = try_skip_char_literal(bytes, start, line) {
                i = next_i;
                line = next_line;
                continue;
            }
        }

        i += 1;
    }

    flush(&mut cur, &mut blocks);
    blocks
}

fn scan_block_comment(bytes: &[u8], start: usize, mut line: u32) -> (usize, u32) {
    let mut i = start + 2;
    let mut depth = 1u32;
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

fn push_block_comment_lines<'a>(
    cur: &mut Option<(bool, DocBlock<'a>)>,
    blocks: &mut Vec<DocBlock<'a>>,
    inner: bool,
    start_line: u32,
    source_at: usize,
    text: &str,
    alloc: Alloc<'a>,
) {
    if cur.as_ref().map_or(false, |(cur_inner, _)| *cur_inner != inner) {
        if let Some((_, block)) = cur.take().filter(|(_, block)| !block.lines.is_empty()) {
            with alloc = alloc {
                blocks.push(block);
            }
        }
    }
    let (_, block) = cur.get_or_insert_with(|| with alloc = alloc { (inner, DocBlock { lines: Scratch::new() }) });
    let mut line_no = start_line;
    for (idx, raw) in text.split('\n').enumerate() {
        let mut s = raw.strip_suffix('\r').unwrap_or(raw);
        if idx > 0 {
            let trimmed = s.trim_start_matches([' ', '\t']);
            if let Some(after_star) = trimmed.strip_prefix('*') {
                s = after_star.strip_prefix(' ').unwrap_or(after_star);
            }
        } else {
            s = s.strip_prefix(' ').unwrap_or(s);
        }
        with alloc = alloc {
            block.lines.push(DocLine { line: line_no, source_at, text: Covariant::new(String::from_str(s), alloc) });
        }
        line_no = line_no.saturating_add(1);
    }
}

fn try_parse_doc_attr<'a>(
    source: &str,
    start: usize,
    start_line: u32,
    alloc: Alloc<'a>,
) -> Option<(bool, Covariant<'a, String>, usize, u32)> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = start + 1;
    let mut line = start_line;
    let inner = if i < len && bytes[i] == b'!' {
        i += 1;
        true
    } else {
        false
    };
    while i < len && matches!(bytes[i], b' ' | b'\t' | b'\r' | b'\n') {
        if bytes[i] == b'\n' {
            line = line.saturating_add(1);
        }
        i += 1;
    }
    if i >= len || bytes[i] != b'[' {
        return None;
    }
    i += 1;
    skip_ws_lines(bytes, &mut i, &mut line);
    if !source.get(i..)?.starts_with("doc") {
        return None;
    }
    i += 3;
    if i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        return None;
    }
    skip_ws_lines(bytes, &mut i, &mut line);
    if i >= len || bytes[i] != b'=' {
        return None;
    }
    i += 1;
    skip_ws_lines(bytes, &mut i, &mut line);

    let decoded = if i < len && bytes[i] == b'"' {
        let (text, next_i, next_line) = with alloc = alloc { parse_quoted_string_literal(source, i, line)? };
        i = next_i;
        line = next_line;
        text
    } else if i < len && bytes[i] == b'r' {
        let (text, next_i, next_line) = parse_raw_string_literal(source, i, line, alloc)?;
        i = next_i;
        line = next_line;
        text
    } else {
        return None;
    };

    skip_ws_lines(bytes, &mut i, &mut line);
    if i >= len || bytes[i] != b']' {
        return None;
    }
    i += 1;
    Some((inner, decoded, i, line))
}

fn skip_ws_lines(bytes: &[u8], i: &mut usize, line: &mut u32) {
    while *i < bytes.len() && matches!(bytes[*i], b' ' | b'\t' | b'\r' | b'\n') {
        if bytes[*i] == b'\n' {
            *line = line.saturating_add(1);
        }
        *i += 1;
    }
}

fn parse_raw_string_literal<'a>(
    source: &str,
    start: usize,
    mut line: u32,
    alloc: Alloc<'a>,
) -> Option<(Covariant<'a, String>, usize, u32)> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = start + 1;
    let mut hashes = 0usize;
    while i < len && bytes[i] == b'#' {
        hashes += 1;
        i += 1;
    }
    if i >= len || bytes[i] != b'"' {
        return None;
    }
    i += 1;
    let content_start = i;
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
                let text = Covariant::new(with alloc = alloc { String::from_str(&source[content_start..i]) }, alloc);
                return Some((text, i + 1 + hashes, line));
            }
        }
        i += 1;
    }
    None
}

fn parse_quoted_string_literal<'a>(
    source: &str,
    start: usize,
    mut line: u32,
) -> Option<(Covariant<'a, String>, usize, u32)> using alloc: Alloc<'a> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    if start >= len || bytes[start] != b'"' {
        return None;
    }
    let mut i = start + 1;
    let mut out = Covariant::new(String::new(), alloc);
    while i < len {
        let b = bytes[i];
        if b == b'"' {
            return Some((out, i + 1, line));
        }
        if b == b'\\' && i + 1 < len {
            i += 1;
            match bytes[i] {
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                b'\\' => out.push('\\'),
                b'"' => out.push('"'),
                b'\'' => out.push('\''),
                b'0' => out.push('\0'),
                b'\n' | b'\r' if bytes[i] == b'\n' || bytes.get(i + 1) == Some(&b'\n') => {
                    skip_ws_lines(bytes, &mut i, &mut line);
                    continue;
                }
                b'x' if i + 2 < len => {
                    let high = char::from(bytes[i + 1]).to_digit(16)?;
                    let low = char::from(bytes[i + 2]).to_digit(16)?;
                    if high > 7 {
                        return None;
                    }
                    out.push(char::from_u32(high * 16 + low)?);
                    i += 2;
                }
                b'u' if i + 1 < len && bytes[i + 1] == b'{' => {
                    i += 2;
                    let mut code = 0u32;
                    let mut digits = 0;
                    while i < len && bytes[i] != b'}' {
                        if bytes[i] != b'_' || digits == 0 {
                            digits += 1;
                            if digits > 6 {
                                return None;
                            }
                            code = code * 16 + char::from(bytes[i]).to_digit(16)?;
                        }
                        i += 1;
                    }
                    if digits == 0 || i == len {
                        return None;
                    }
                    out.push(char::from_u32(code)?);
                }
                _ => return None,
            }
            i += 1;
            continue;
        }
        if b == b'\n' {
            line = line.saturating_add(1);
        }
        // Advance one full UTF-8 character.
        let ch = source.get(i..)?.chars().next()?;
        out.push(ch);
        i += ch.len_utf8();
    }
    None
}

fn try_skip_raw_string(bytes: &[u8], start: usize, mut line: u32) -> Option<(usize, u32)> {
    let len = bytes.len();
    let r_pos = match *bytes.get(start)? {
        b'r' => start,
        b'b' | b'c' if start + 1 < len && bytes[start + 1] == b'r' => start + 1,
        _ => return None,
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

fn skip_quoted_string(bytes: &[u8], start: usize, mut line: u32) -> (usize, u32) {
    let mut i = start + 1;
    let len = bytes.len();
    while i < len {
        match bytes[i] {
            b'\\' => {
                if i + 1 < len && bytes[i + 1] == b'\n' {
                    line = line.saturating_add(1);
                }
                i = (i + 2).min(len);
            }
            b'"' => return (i + 1, line),
            b'\n' => {
                line = line.saturating_add(1);
                i += 1;
            }
            _ => i += 1,
        }
    }
    (len, line)
}

fn try_skip_char_literal(bytes: &[u8], start: usize, line: u32) -> Option<(usize, u32)> {
    let len = bytes.len();
    if start + 2 >= len || bytes[start] != b'\'' {
        return None;
    }
    if bytes[start + 1] == b'\\' {
        // Escaped char literal like `'\''`, `'\n'`, `'\x7f'`, `'\u{1234}'`.
        let mut i = start + 2;
        while i < len && i < start + 16 {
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
    let rest = core::str::from_utf8(&bytes[start + 1..]).ok()?;
    let ch = rest.chars().next()?;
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

/// Parsed attributes from a Markdown code fence info string.
struct FenceAttrs<'a> {
    is_rust: bool,
    kind: DoctestKind<'a>,
    ignore: bool,
    edition: Option<DoctestEdition>,
}

/// Parses a Markdown fence info string according to Rust doctest rules.
fn parse_fence_info<'a>(info: &str, alloc: Alloc<'a>) -> FenceAttrs<'a> {
    let trimmed = info.trim();
    if trimmed.is_empty() {
        return FenceAttrs { is_rust: true, kind: DoctestKind::Run, ignore: false, edition: None };
    }
    let mut is_rust = true;
    let mut ignore = false;
    let mut no_run = false;
    let mut compile_fail = false;
    let mut should_panic = false;
    let mut expected_codes = Covariant::new(Vec::new(), alloc);
    let mut edition: Option<DoctestEdition> = None;

    for token in trimmed.split(|c: char| c == ',' || c == ';' || c.is_ascii_whitespace()) {
        if token.is_empty() {
            continue;
        }
        // Rust allows `ignore-foo` or `ignore` with a reason after `-`.
        if token == "ignore" || token.starts_with("ignore-") {
            ignore = true;
            continue;
        }
        match token {
            "rust" | "allow_fail" | "standalone_crate" | "test_harness" | "custom" => {}
            "no_run" => no_run = true,
            "compile_fail" => compile_fail = true,
            "should_panic" => should_panic = true,
            "edition2015" => edition = Some(DoctestEdition::E2015),
            "edition2018" => edition = Some(DoctestEdition::E2018),
            "edition2021" => edition = Some(DoctestEdition::E2021),
            "edition2024" => edition = Some(DoctestEdition::E2024),
            other if is_error_code_token(other) => {
                with alloc = alloc {
                    expected_codes.push(Covariant::new(String::from_str(other), alloc));
                }
            }
            // Any unrecognized language/tag (e.g. `text`, `sh`, `bash`, `toml`, `json`, `c`,
            // `mermaid`, `console`, `plain`, `html`) marks this block as non-Rust.
            _ => {
                is_rust = false;
            }
        }
    }

    let kind = if compile_fail {
        DoctestKind::CompileFail { expected_codes }
    } else if no_run {
        DoctestKind::NoRun
    } else if should_panic {
        DoctestKind::ShouldPanic
    } else {
        DoctestKind::Run
    };
    FenceAttrs { is_rust, kind, ignore, edition }
}

pub(crate) fn is_error_code_token(token: &str) -> bool {
    let bytes = token.as_bytes();
    bytes.len() == 5 && bytes[0] == b'E' && bytes[1..].iter().all(u8::is_ascii_digit)
}

/// Extracts fenced Rust code blocks from a single logical `DocBlock`.
fn extract_fenced_blocks<'a>(
    file_path: &str,
    block: &DocBlock<'a>,
    default_edition: DoctestEdition,
    out: &mut Vec<Doctest<'a>>,
    alloc: Alloc<'a>,
) {
    // Strip common leading spaces across non-empty lines of the doc block (CommonMark/rustdoc).
    let common_indent = block
        .lines
        .iter()
        .filter(|l| !l.text.as_str().trim().is_empty())
        .map(|l| l.text.as_str().bytes().take_while(|&b| b == b' ').count())
        .min()
        .unwrap_or(0);

    let mut idx = 0usize;
    let total = block.lines.len();
    while idx < total {
        let raw_line = block.lines[idx].text.as_str();
        let line_text = raw_line.get(common_indent.min(raw_line.len())..).unwrap_or("");
        let stripped = line_text.trim_start_matches(' ');
        let leading = line_text.len() - stripped.len();
        // CommonMark fenced blocks allow up to 3 spaces of indentation.
        let opening = if leading <= 3 { parse_opening_fence(stripped) } else { None };
        if let Some((fence_char, fence_len, info)) = opening {
            let fence_line = block.lines[idx].line;
            let source_at = block.lines[idx].source_at;
            idx += 1;
            let mut raw_code = guard(String::new(), alloc);
            let mut closed = false;
            while idx < total {
                let inner_raw = block.lines[idx].text.as_str();
                let inner_text = inner_raw.get(common_indent.min(inner_raw.len())..).unwrap_or("");
                if is_closing_fence(inner_text, fence_char, fence_len) {
                    closed = true;
                    idx += 1;
                    break;
                }
                with alloc = alloc {
                    if !raw_code.0.is_empty() {
                        raw_code.0.push('\n');
                    }
                    raw_code.0.push_str(inner_text);
                }
                idx += 1;
            }
            if !closed && raw_code.0.is_empty() {
                continue;
            }
            let attrs = parse_fence_info(info, alloc);
            if !attrs.is_rust {
                continue;
            }
            let code = with alloc = alloc { preprocess_hidden_lines(raw_code.0.as_str()) };
            let has_main = contains_fn_main(code.0.as_str()) || contains_no_main_attr(code.0.as_str());
            with alloc = alloc {
                out.push(Doctest {
                    file: guard(String::from_str(file_path), alloc),
                    line: fence_line,
                    source_at,
                    kind: attrs.kind,
                    ignore: attrs.ignore,
                    edition: attrs.edition.unwrap_or(default_edition),
                    raw_code,
                    code,
                    has_main,
                });
            }
            continue;
        }
        idx += 1;
    }
}

fn parse_opening_fence(line: &str) -> Option<(u8, usize, &str)> {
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

fn is_closing_fence(line: &str, fence_char: u8, min_len: usize) -> bool {
    let stripped = line.trim_start_matches(' ');
    if line.len() - stripped.len() > 3 {
        return false;
    }
    let bytes = stripped.as_bytes();
    let count = bytes.iter().take_while(|&&b| b == fence_char).count();
    count >= min_len && stripped[count..].trim().is_empty()
}

/// Unhides `# ` (and bare `#`) lines and unescapes `##` -> `#`, while preserving `#![...]` and `#[...]`.
pub(crate) fn preprocess_hidden_lines<'a>(raw: &str) -> Guarded<'a, String> using alloc: Alloc<'a> {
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

/// Returns `true` if `code` already defines a `fn main` (outside comments and string literals).
pub(crate) fn contains_fn_main(code: &str) -> bool {
    let bytes = code.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        let b = bytes[i];
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i = bytes[i..].iter().position(|&c| c == b'\n').map_or(len, |off| i + off + 1);
            continue;
        }
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let (next, _) = scan_block_comment(bytes, i, 1);
            i = next;
            continue;
        }
        if let Some((next, _)) = try_skip_raw_string(bytes, i, 1) {
            i = next;
            continue;
        }
        if b == b'"' || ((b == b'b' || b == b'c') && i + 1 < len && bytes[i + 1] == b'"') {
            let start = if b == b'"' { i } else { i + 1 };
            let (next, _) = skip_quoted_string(bytes, start, 1);
            i = next;
            continue;
        }
        if b == b'f'
            && i + 2 <= len
            && &bytes[i..i + 2] == b"fn"
            && (i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_'))
            && i + 2 < len
            && bytes[i + 2].is_ascii_whitespace()
        {
            let mut j = i + 2;
            while j < len && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j + 4 <= len
                && &bytes[j..j + 4] == b"main"
                && (j + 4 == len || !(bytes[j + 4].is_ascii_alphanumeric() || bytes[j + 4] == b'_'))
            {
                let mut k = j + 4;
                while k < len && bytes[k].is_ascii_whitespace() {
                    k += 1;
                }
                if k < len && (bytes[k] == b'(' || bytes[k] == b'<') {
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

fn contains_no_main_attr(code: &str) -> bool {
    code.lines().any(|line| {
        let t = line.trim();
        t.starts_with("#![") && t.contains("no_main")
    })
}

fn contains_no_std_attr(code: &str) -> bool {
    code.lines().any(|line| {
        let t = line.trim();
        t.starts_with("#![") && t.contains("no_std")
    })
}

/// Splits leading crate-level inner attributes (`#![...]`) from the remainder of `code`.
fn split_crate_attrs<'a>(code: &str) -> (Guarded<'a, String>, Guarded<'a, String>) using alloc: Alloc<'a> {
    let mut attrs = guard(String::new(), alloc);
    let mut body = guard(String::new(), alloc);
    let mut in_header = true;
    for line in code.split('\n') {
        let trimmed = line.trim();
        if in_header && (trimmed.is_empty() || trimmed.starts_with("#![")) {
            if trimmed.starts_with("#![") {
                attrs.0.push_str(line);
                attrs.0.push('\n');
            }
        } else {
            in_header = false;
            if !body.0.is_empty() {
                body.0.push('\n');
            }
            body.0.push_str(line);
        }
    }
    // Wrappers append the body verbatim. Even indentation after a newline
    // can be part of a literal. Separate the following wrapper syntax once.
    if !body.0.as_str().ends_with('\n') {
        body.0.push('\n');
    }
    (attrs, body)
}

/// Heuristic for snippets without `fn main` that return `Ok(())` (so `?` works in doctests).
fn snippet_returns_result(body: &str) -> bool {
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

/// Wraps `doctest` into a complete standalone Rust `src/main.rs` suitable for `blaze check`
/// (`compile_fail` and `no_run` doctests), automatically adding `fn main()` when absent.
pub(crate) fn wrap_for_check<'a>(doctest: &Doctest<'_>) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let (attrs, body) = split_crate_attrs(doctest.code.0.as_str());
    let mut out = guard(String::new(), alloc);
    out.0.push_str(attrs.0.as_str());
    if doctest.has_main {
        out.0.push_str(body.0.as_str());
        return out;
    }
    let no_std = contains_no_std_attr(attrs.0.as_str());
    let ret_result = !no_std && snippet_returns_result(body.0.as_str());
    if ret_result {
        out.0.push_str("#[allow(unused)]\nfn main() -> ::core::result::Result<(), ::std::boxed::Box<dyn ::std::error::Error>> {\n");
    } else {
        out.0.push_str("#[allow(unused)]\nfn main() {\n");
    }
    out.0.push_str(body.0.as_str());
    out.0.push_str("}\n");
    out
}

/// Wraps `doctest` into a `src/lib.rs` with a single `#[test]` entry suitable for execution under
/// Blaze's own `blaze test --lib` runner (`run` and `should_panic` doctests).
pub(crate) fn wrap_for_test<'a>(doctest: &Doctest<'_>) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let (attrs, body) = split_crate_attrs(doctest.code.0.as_str());
    let should_panic = matches!(doctest.kind, DoctestKind::ShouldPanic);
    let mut out = guard(String::new(), alloc);
    out.0.push_str(attrs.0.as_str());
    if doctest.has_main {
        out.0.push_str("mod __blaze_dt {\n");
        out.0.push_str("    #[allow(unused)]\n");
        out.0.push_str(body.0.as_str());
        out.0.push_str("    #[test]\n");
        if should_panic {
            out.0.push_str("    #[should_panic]\n");
        }
        out.0.push_str(
            "    fn __blaze_doctest() {\n\
             \x20       trait __BlazeTerm { fn __check(self); }\n\
             \x20       impl __BlazeTerm for () { fn __check(self) {} }\n\
             \x20       impl<T, E: ::core::fmt::Debug> __BlazeTerm for ::core::result::Result<T, E> {\n\
             \x20           fn __check(self) {\n\
             \x20               if let ::core::result::Result::Err(e) = self {\n\
             \x20                   panic!(\"doctest returned Err({:?})\", e);\n\
             \x20               }\n\
             \x20           }\n\
             \x20       }\n\
             \x20       __BlazeTerm::__check(main());\n\
             \x20   }\n\
             }\n",
        );
        return out;
    }

    let no_std = contains_no_std_attr(attrs.0.as_str());
    let ret_result = !no_std && snippet_returns_result(body.0.as_str());
    out.0.push_str("#[test]\n");
    if should_panic {
        out.0.push_str("#[should_panic]\n");
    }
    out.0.push_str("#[allow(unused)]\nfn __blaze_doctest() {\n");
    if ret_result {
        out.0.push_str("    fn __body() -> ::core::result::Result<(), ::std::boxed::Box<dyn ::std::error::Error>> {\n");
    } else {
        out.0.push_str("    fn __body() {\n");
    }
    out.0.push_str(body.0.as_str());
    out.0.push_str("    }\n");
    if ret_result {
        out.0.push_str(
            "    if let ::core::result::Result::Err(e) = __body() {\n\
             \x20       panic!(\"doctest returned Err({:?})\", e);\n\
             \x20   }\n",
        );
    } else {
        out.0.push_str("    __body();\n");
    }
    out.0.push_str("}\n");
    out
}

/// Consume a token tree after its opening delimiter. Literals are single tokens.
fn skip_tree<'s>(words: &mut impl Iterator<Item = (&'s str, bool)>) {
    let mut depth = 1usize;
    for (word, _) in words {
        if matches!(word, "(" | "[" | "{") {
            depth += 1;
        } else if matches!(word, ")" | "]" | "}") {
            depth -= 1;
            if depth == 0 {
                break;
            }
        }
    }
}

#[derive(Debug)]
struct ExternalMod<'s, 'f> {
    name: &'s str,
    dir: &'f str,
    explicit: Option<&'f str>,
    conditional: bool,
}

fn scan_external_mods<'s, 'f, 'a>(
    source: &'s str,
    parent_dir: &'f str,
    child_dir: &'f str,
    frame: &'f Frame,
) -> Result<Scratch<'a, ExternalMod<'s, 'f>>, CliError> using alloc: Alloc<'a> {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

    // Keep literals whole and discard trivia, so neither line breaks nor semicolons
    // inside a comment, string or #[path] can split a declaration.
    u32::try_from(source.len()).map_err(|_| CliError::Text { what: "doctest module source exceeds 32-bit offsets" })?;
    let mut end = 0usize;
    let mut words = tokenize(source, FrontmatterAllowed::No, Cpu::BASELINE)
        .filter_map(|token| {
            let start = end;
            end += bstd::int::idx(token.len);
            if matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
                return None;
            }
            Some((&source[start..end], matches!(token.kind, TokenKind::Ident | TokenKind::RawIdent)))
        })
        .peekable();
    let mut out = Scratch::new();
    let mut scopes = Scratch::new();
    let mut dir = child_dir;
    let mut path_base = parent_dir;
    let mut conditional = false;
    let mut cfg_pending = false;
    let mut cfg_test_pending = false;
    let mut path_pending = None;
    while let Some((word, ident)) = words.next() {
        if word == "#" && words.peek() == Some(&("[", false)) {
            let _ = words.next();
            // Only cfg and path = "..." affect this walk. Consume longer
            // attributes in full, including any nested brackets.
            let mut attr = [""; 4];
            let mut len = 0;
            let mut depth = 1usize;
            for (part, _) in words.by_ref() {
                if part == "[" {
                    depth += 1;
                } else if part == "]" {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                if len < attr.len() {
                    attr[len] = part;
                }
                len += 1;
            }
            if len == 4 && attr == ["cfg", "(", "test", ")"] {
                cfg_test_pending = true;
            } else if attr[0] == "cfg" && attr[1] == "(" {
                cfg_pending = true;
            } else if len == 3 && attr[0] == "path" && attr[1] == "=" {
                path_pending = Some(attr[2]);
            }
            continue;
        }
        if word == "pub" {
            if words.peek() == Some(&("(", false)) {
                let _ = words.next();
                skip_tree(&mut words);
            }
            continue;
        }
        if ident && words.peek() == Some(&("!", false)) {
            let _ = words.next();
            if word == "macro_rules" && matches!(words.peek(), Some(&(_, true))) {
                let _ = words.next();
            }
            if matches!(words.peek(), Some(&("(" | "[" | "{", false))) {
                let _ = words.next();
                skip_tree(&mut words);
            }
        } else if word == "mod" {
            let Some((name, _)) = words.next() else { break };
            let name = name.strip_prefix("r#").unwrap_or(name);
            let Some((body, _)) = words.next() else { break };
            if cfg_test_pending {
                if body == "{" {
                    skip_tree(&mut words);
                }
            } else {
                let explicit = if let Some(literal) = path_pending {
                    let parsed = if literal.starts_with('r') {
                        parse_raw_string_literal(literal, 0, 1, alloc)
                    } else {
                        parse_quoted_string_literal(literal, 0, 1)
                    };
                    let (path, _, _) = parsed.filter(|(_, end, _)| *end == literal.len())
                        .ok_or(CliError::Text { what: "invalid doctest module path literal" })?;
                    Some(join_rel(path_base, path.as_str(), "", frame)?)
                } else {
                    None
                };
                if body == ";" {
                    out.push(ExternalMod { name, dir, explicit, conditional: conditional || cfg_pending });
                } else if body == "{" {
                    scopes.push((dir, path_base, conditional));
                    dir = match explicit {
                        Some(path) => path,
                        None => join_rel(dir, name, "", frame)?,
                    };
                    path_base = dir;
                    conditional |= cfg_pending;
                }
            }
        } else if word == "{" {
            scopes.push((dir, path_base, conditional));
        } else if word == "}" {
            if let Some(scope) = scopes.pop() {
                (dir, path_base, conditional) = scope;
            }
        }
        cfg_pending = false;
        cfg_test_pending = false;
        path_pending = None;
    }
    Ok(out)
}

/// Discovered library crate eligible for doctests.
#[derive(Debug)]
pub(crate) struct LibDoctestTarget<'a> {
    pub(crate) package: Covariant<'a, String>,
    pub(crate) version: Covariant<'a, String>,
    pub(crate) crate_name: Covariant<'a, String>,
    pub(crate) pkg_dir: Covariant<'a, String>,
    pub(crate) lib_root: Covariant<'a, String>,
    pub(crate) edition: DoctestEdition,
}

/// Discovers library targets for `selected_packages` (respecting `[lib] doctest = false`).
pub(crate) fn discover_lib_targets<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    selected_packages: &[&str],
    manifest_path: Option<&str>,
    frame: &Frame,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, LibDoctestTarget<'a>>, CliError> {
    let start = match manifest_path {
        Some(mp) => crate::units::manifest_start_dir(mp, frame)?,
        None => "",
    };
    let refused = |why: &dyn fmt::Display| CliError::Program(crate::ManifestRefused::of(why, frame));
    let erased = blaze_own::Erased::new(frame);
    let mut layout = Layout::new(start, erased.handle()).map_err(|e| refused(&e))?;
    let units = {
        let mut done = None;
        for _ in 0..64 {
            match layout.pass().map_err(|e| refused(&e))? {
                Pass::Done(units) => {
                    done = Some(units);
                    break;
                }
                Pass::Need(needs) => {
                    for need in needs.iter() {
                        match need {
                            Need::Manifest(path) => {
                                let mut bytes = bstd::mem::Bytes::new_in(frame, "doctest layout manifest");
                                let text: Option<&str> = match root.read_all(cx, &Path::new(path.as_str())?, &mut bytes) {
                                    Ok(_) => Some(&*frame.alloc_str(
                                        core::str::from_utf8(bytes.as_slice())
                                            .map_err(|_| CliError::Text { what: "a manifest is not UTF-8" })?,
                                    )),
                                    Err(err) if err.kind == bstd::fs::FsKind::NotFound => None,
                                    Err(err) => return Err(err.into()),
                                };
                                layout.manifest(path.as_str(), text).map_err(|e| refused(&e))?;
                            }
                            Need::Listing(dir) => {
                                let listing = crate::sweep::list_dir(cx, root, dir.as_str(), frame)?;
                                let entries = listing.as_ref().map(|listing| with alloc = erased.handle() {
                                    let mut entries = Scratch::with_capacity(listing.len());
                                    entries.extend_from_iter(listing.entries().map(|(name, is_dir)| Entry { name, is_dir }));
                                    entries
                                });
                                layout.listing(dir.as_str(), entries.as_ref().map(|rows| rows.as_slice()));
                            }
                        }
                    }
                }
            }
        }
        let Some(units) = done else {
            return Err(CliError::Text { what: "doctest layout discovery exceeded 64 passes" });
        };
        units
    };

    let mut out = with alloc = alloc { Scratch::new() };
    let mut selected = with alloc = alloc {
        let mut names = Scratch::with_capacity(selected_packages.len());
        names.extend_from_slice(selected_packages);
        names
    };
    selected.sort_unstable();
    for member in units.members.iter() {
        if !selected.is_empty() && selected.binary_search(&member.name.as_str()).is_err() {
            continue;
        }
        let Some(lib) = &member.lib else { continue };
        if !lib.doctest {
            continue;
        }
        let edition = match member.edition.syntax {
            edition::Edition::Edition2015 => DoctestEdition::E2015,
            edition::Edition::Edition2018 => DoctestEdition::E2018,
            edition::Edition::Edition2021 => DoctestEdition::E2021,
            edition::Edition::Edition2024 => DoctestEdition::E2024,
        };
        let version = member.version.as_ref().map_or("0.0.0", |v| v.as_str());
        with alloc = alloc {
            out.push(LibDoctestTarget {
                package: Covariant::new(String::from_str(member.name.as_str()), alloc),
                version: Covariant::new(String::from_str(version), alloc),
                crate_name: Covariant::new(String::from_str(lib.name.as_str()), alloc),
                pkg_dir: Covariant::new(String::from_str(member.dir.as_str()), alloc),
                lib_root: Covariant::new(String::from_str(lib.root.as_str()), alloc),
                edition,
            });
        }
    }
    out.sort_by(|a, b| a.package.as_str().cmp(b.package.as_str()));
    Ok(out)
}

/// Recursively collects a library crate's source files starting from `lib_root` by following
/// non-`#[cfg(test)]` `mod <name>;` declarations. Deterministic sorted order, bounded by `MAX_CRATE_FILES`.
pub(crate) fn collect_crate_sources<'a, 'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    lib_root: &'f str,
    frame: &'f Frame,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, (&'f str, Covariant<'a, String>)>, CliError> {
    // A path is shared by the worklist, visited set and sorted output.
    let mut visited = guard(blaze_hash::cap::Set::new(), alloc);
    let mut results = with alloc = alloc { Scratch::new() };
    let mut queue = with alloc = alloc { Scratch::new() };
    with alloc = alloc {
        queue.push((join_rel("", lib_root, "", frame)?, true, false));
    }

    // A missing candidate is normal (foo.rs or foo/mod.rs). Once queued,
    // only cfg-gated declarations may refer to absent files.
    let is_file = |candidate: &str| -> Result<bool, CliError> {
        match root.stat(cx, &Path::new(candidate)?) {
            Ok(meta) => Ok(meta.map_or(false, |m| !m.dir)),
            Err(err) if err.kind == bstd::fs::FsKind::NotFound => Ok(false),
            Err(err) => Err(err.into()),
        }
    };
    while let Some((file_rel, is_crate_or_mod_root, conditional)) = queue.pop() {
        if visited.0.contains(&file_rel) {
            continue;
        }
        if results.len() >= MAX_CRATE_FILES {
            return Err(CliError::Text { what: "doctest discovery exceeded 1024 source files in one library crate" });
        }
        let rel_path = Path::new(file_rel)?;
        let mut bytes = bstd::mem::Bytes::new_in(frame, "doctest source file");
        match root.read_all(cx, &rel_path, &mut bytes) {
            Ok(_) => {}
            Err(err) if conditional && err.kind == bstd::fs::FsKind::NotFound => continue,
            Err(err) => return Err(err.into()),
        }
        with alloc = alloc {
            let _ = visited.0.insert(file_rel);
        }
        let source = core::str::from_utf8(bytes.as_slice())
            .map_err(|_| CliError::Text { what: "a doctest source file is not UTF-8" })?;
        let parent_dir = match file_rel.rsplit_once('/') {
            Some((dir, _)) => dir,
            None => "",
        };
        let file_stem = file_rel
            .rsplit('/')
            .next()
            .unwrap_or(file_rel)
            .strip_suffix(".rs")
            .unwrap_or("");
        let child_dir = if is_crate_or_mod_root || file_stem == "mod" || file_stem == "lib" {
            parent_dir
        } else {
            join_rel(parent_dir, file_stem, "", frame)?
        };

        let mods = with alloc = alloc { scan_external_mods(source, parent_dir, child_dir, frame)? };
        for module in mods.iter() {
            let child_conditional = conditional || module.conditional;
            if let Some(joined) = module.explicit {
                let is_mod_rs = joined.ends_with("/mod.rs") || joined == "mod.rs";
                with alloc = alloc {
                    queue.push((joined, is_mod_rs, child_conditional));
                }
                continue;
            }
            let cand_file = join_rel(module.dir, module.name, ".rs", frame)?;
            if is_file(cand_file)? {
                with alloc = alloc {
                    queue.push((cand_file, false, child_conditional));
                }
                continue;
            }
            let cand_mod = join_rel(module.dir, module.name, "/mod.rs", frame)?;
            if is_file(cand_mod)? {
                with alloc = alloc {
                    queue.push((cand_mod, true, child_conditional));
                }
            }
        }
        with alloc = alloc {
            results.push((file_rel, Covariant::new(String::from_str(source), alloc)));
        }
    }
    results.sort_unstable_by_key(|row| row.0);
    Ok(results)
}

/// The directory capability is rooted at the checkout, so sibling packages are reachable.
fn join_rel<'f>(dir: &str, child: &str, suffix: &str, frame: &'f Frame) -> Result<&'f str, CliError> {
    if child.starts_with('/') {
        return Err(CliError::Text { what: "absolute doctest module path outside checkout" });
    }
    let mut path = blaze_own::text::format(frame, core::format_args!("{dir}"));
    for component in child.split('/') {
        match component {
            "" | "." => {}
            ".." => {
                if path.is_empty() {
                    return Err(CliError::Text { what: "doctest module path escapes checkout" });
                }
                let parent_len = path.rfind('/').unwrap_or(0);
                path.truncate(parent_len);
            }
            name => {
                if !path.is_empty() {
                    path.push('/');
                }
                path.push_str(name);
            }
        }
    }
    path.push_str(suffix);
    Ok(path.into_bump_str())
}

/// Computes the relative path from a nested scratch directory (of depth `depth` segments beneath the
/// checkout root) back to `pkg_dir` (which is relative to the checkout root; `""` for root pkg).
fn rel_path_to_pkg<'a>(depth: usize, pkg_dir: &str) -> Covariant<'a, String> using alloc: Alloc<'a> {
    let mut s = Covariant::new(String::new(), alloc);
    for idx in 0..depth {
        if idx > 0 {
            s.push('/');
        }
        s.push_str("..");
    }
    if !pkg_dir.is_empty() {
        if !s.is_empty() {
            s.push('/');
        }
        s.push_str(pkg_dir);
    }
    s
}

/// Checks whether a doctest display name passes the user's `TestArgs` name/skip filters.
fn matches_name_filter(name: &str, args: &TestArgs<'_, '_>) -> bool {
    let ok_filter = match args.filter {
        Filter::All => true,
        Filter::Substring(pat) => name.contains(pat),
        Filter::Exact(pat) => name == pat,
    };
    ok_filter && !args.skip.iter().any(|skip| name.contains(*skip))
}

/// Capture sink for inner in-process Blaze check/test calls (reuses `Out::with_sink_in`).
struct DoctestCaptureSink {
    buf: std::sync::Arc<std::sync::Mutex<std::vec::Vec<u8>>>,
}

impl bstd::out::OutSink for DoctestCaptureSink {
    fn write_chunk(&self, _cx: &Cx, bytes: &[u8]) -> Result<(), &'static str> {
        let mut guard = self.buf.lock().map_err(|_| "doctest capture buffer lock poisoned")?;
        const CAP: usize = 256 << 10;
        let room = CAP.saturating_sub(guard.len());
        let take = bytes.len().min(room);
        guard.extend_from_slice(&bytes[..take]);
        Ok(())
    }
}

/// RAII cleanup guard for a generated `.blaze/doctest-...` directory inside `root`,
/// operating strictly through the capability `Dir<ReadWrite>` (Rule 75, works identically on
/// native disks and `SimWorld`).
struct ScratchGuard<'c, 'a> {
    cx: &'c Cx,
    root: &'c Dir<ReadWrite>,
    frame: &'c Frame,
    path: Path,
    error: &'a mut Option<bstd::fs::WalkError<core::convert::Infallible>>,
}

impl Drop for ScratchGuard<'_, '_> {
    fn drop(&mut self) {
        let opts = RemoveAllOpts {
            limits: WalkLimits { folders: 2048, entries: 16384, depth: 32 },
            frame: self.frame,
        };
        if let Err(error) = self.root.remove_dir_all(self.cx, &self.path, opts, Durable::No) {
            *self.error = Some(error);
        }
    }
}

/// Why `doctest.rs` drops a must-handle `CliError` after reporting it (`bstd::error::ignored`).
#[derive(Clone, Copy)]
enum DoctestIgnore {
    /// Formatted into the doctest's `NOT RUN` diagnostic line, which fails the overall run.
    ReportedInNotRun,
}

impl bstd::error::Why for DoctestIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::ReportedInNotRun => "reported-in-not-run: the doctest's CliError was formatted into its NOT RUN line and counted in summary.not_run, failing the test run",
        }
    }
}

/// Outcome of executing one doctest case through Blaze's own check or test pipeline.
enum CaseVerdict {
    Passed { reused: bool },
    Failed(std::string::String),
    NotRun(std::string::String),
}

fn compile_fail_verdict(status: Status, expected: &[Covariant<'_, String>], emitted: &[std::string::String], captured: &str) -> CaseVerdict {
    if status == Status::OK {
        return if expected.is_empty() {
            CaseVerdict::Failed("compile_fail doctest compiled unexpectedly".to_owned())
        } else {
            CaseVerdict::Failed(format!("compile_fail doctest compiled unexpectedly, expected error codes {expected:?}, emitted {emitted:?}"))
        };
    }
    if status != Status::FAILED {
        let snippet: std::string::String = captured.chars().take(600).collect();
        return CaseVerdict::NotRun(format!("compile_fail doctest check ended with unexpected status {status:?}: {snippet}"));
    }
    if expected.iter().all(|code| emitted.iter().any(|actual| actual.as_str() == code.as_str())) {
        CaseVerdict::Passed { reused: false }
    } else {
        CaseVerdict::Failed(format!("compile_fail doctest expected error codes {expected:?}, emitted {emitted:?}"))
    }
}

const STAGED_PREFIX: &str = ".blaze/doctest-";

pub(crate) fn is_staged_manifest(path: Option<&str>) -> bool {
    path.and_then(|path| path.strip_prefix(STAGED_PREFIX))
        .and_then(|path| path.strip_suffix("/Cargo.toml"))
        .map_or(false, |id| id.len() == 64 && id.bytes().all(|byte| byte.is_ascii_hexdigit()))
}

fn staged_case_id(
    lib: &LibDoctestTarget<'_>,
    dt: &Doctest<'_>,
    parent: ContentId,
    parent_at: usize,
    toolchain: blaze_toolchain::ToolchainId,
    flags: &Flags<'_>,
    deadline_ms: u64,
) -> ContentId {
    let mut hash = Hasher::new("blaze doctest generated crate 1");
    hash.part(lib.package.as_bytes())
        .part(lib.version.as_bytes())
        .part(lib.crate_name.as_bytes())
        .part(lib.pkg_dir.as_bytes())
        .part(dt.file.0.as_bytes())
        .id(&parent)
        .part(&(dt.source_at - parent_at).widen_to::<u64>().to_le_bytes())
        .part(dt.raw_code.0.as_bytes())
        .part(dt.edition.as_str().as_bytes())
        .part(&toolchain.0)
        .part(&[u8::from(flags.allow_unsafe)])
        .part(&[u8::from(flags.no_reflect_patches)])
        .part(flags.target.unwrap_or("").as_bytes())
        .part(&deadline_ms.to_le_bytes());
    match &dt.kind {
        DoctestKind::Run => hash.part(&[0]),
        DoctestKind::NoRun => hash.part(&[1]),
        DoctestKind::CompileFail { expected_codes } => {
            for code in expected_codes.iter() {
                hash.part(code.as_bytes());
            }
            hash.part(&[2])
        }
        DoctestKind::ShouldPanic => hash.part(&[3]),
    };
    hash.finish()
}

fn parent_of(outline: &blaze_zir::file_items::Outline<'_>, source: &str, dt: &Doctest<'_>) -> (ContentId, usize) {
    // Outlines list enclosing entries first. Reverse order picks the innermost entry,
    // including the method or field in an impl or struct, rather than its enclosing item.
    outline.items().iter().rev()
        .find(|item| bstd::int::idx(item.range.start) <= dt.source_at && dt.source_at < bstd::int::idx(item.range.end))
        .map_or_else(
            || (ContentId::of("blaze doctest crate doc source 1", source.as_bytes()), 0),
            |item| (item.hash, bstd::int::idx(item.range.start)),
        )
}

/// Runs extracted doctests for all selected library packages in the checkout using Blaze's own
/// check (`compile_fail`, `no_run`) and test (`run`, `should_panic`) pipelines.
///
/// When `total == 0` and `!doc_only`, prints nothing so existing unit-test-only output is untouched.
#[expect(clippy::too_many_arguments, reason = "driver edge: checkout capabilities, flags, selected packages, and parsed test args")]
pub(crate) fn run_doctests_for_checkout(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &Flags<'_>,
    selected_packages: &[&str],
    doc_only: bool,
    test_selection: Option<crate::test_args::TestSelectionMode>,
) -> Result<DoctestSummary, CliError> {
    run_doctests_for_checkout_with_toolchain(
        cx, fs, env, net, host, clock, rng, out, err, phases, heap, flags, selected_packages, doc_only, test_selection, blaze_toolchain::PINNED,
    )
}

#[expect(clippy::too_many_arguments, reason = "driver edge: checkout capabilities, flags, selected packages, parsed test args, and toolchain")]
pub(crate) fn run_doctests_for_checkout_with_toolchain(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &Flags<'_>,
    selected_packages: &[&str],
    doc_only: bool,
    test_selection: Option<crate::test_args::TestSelectionMode>,
    toolchain: blaze_toolchain::ToolchainId,
) -> Result<DoctestSummary, CliError> {
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();

    let checkout_kind = crate::checkout::checkout(flags.dir, frame)?;
    let located = crate::run_package::locate(cx, fs, &checkout_kind, frame)?;
    let root = &located.root;

    let libs = discover_lib_targets(cx, root, selected_packages, located.manifest.or(flags.manifest_path), frame, alloc)?;
    let mut cases = with alloc = alloc { Scratch::new() };
    for lib in libs.iter() {
        let files = collect_crate_sources(cx, root, lib.lib_root.as_str(), frame, alloc)?;
        for &(file_rel, ref source) in files.iter() {
            let mut extracted = extract_file(file_rel, source.as_str(), lib.edition, alloc);
            if extracted.is_empty() {
                continue;
            }
            let outline = blaze_zir::file_items::outline(source.as_str(), crate::units::syntax_of(lib.edition.syntax()), alloc);
            extracted.reverse();
            while let Some(dt) = extracted.pop() {
                let (parent, parent_at) = parent_of(&outline, source.as_str(), &dt);
                with alloc = alloc {
                    cases.push((lib, dt, parent, parent_at));
                }
            }
        }
    }

    let total = u32::try_from(cases.len()).unwrap_or(u32::MAX);
    if total == 0 && !doc_only {
        return Ok(DoctestSummary::default());
    }

    let mut test_args = match crate::test_args::parse(flags.program.as_slice(), alloc) {
        Ok(args) => args,
        Err(error) => {
            err.line(cx, format_args!("blaze test: {error}")).map_err(CliError::Out)?;
            return Err(CliError::TestArgs);
        }
    };
    test_args.apply_selection(test_selection)?;

    let mut summary = DoctestSummary { total, ..DoctestSummary::default() };

    if test_args.list {
        for (lib, dt, _, _) in cases.iter() {
            let name = dt.display_name(lib.package.as_str(), alloc);
            if !matches_name_filter(name.0.as_str(), &test_args) {
                continue;
            }
            if test_args.ignored == Ignored::Only && !dt.ignore {
                continue;
            }
            match test_args.format {
                Format::Text => out.line(cx, format_args!("{}: doctest", name.0.as_str())).map_err(CliError::Out)?,
                Format::Json => out
                    .line(cx, format_args!("{{\"event\":\"listed\",\"path\":\"{}\",\"kind\":\"doctest\"}}", name.0.as_str()))
                    .map_err(CliError::Out)?,
            }
        }
        return Ok(summary);
    }

    // A named manifest can be read explicitly under .blaze without changing the enclosing
    // workspace's root listing. Hold a lock while publishing, checking and cleaning the stage
    // so another doctest command cannot remove a fixture that a nested command is still using.
    let mut lock = None;

    // Check if the active workspace's Cargo.lock exists so we can copy it into each ephemeral doctest crate.
    let active_lock = match located.manifest.or(flags.manifest_path) {
        Some(mp) => {
            let start_dir = crate::units::manifest_start_dir(mp, frame)?;
            crate::units::lock_path_for(start_dir, frame)
        }
        None => "Cargo.lock",
    };
    let mut lock_buf = bstd::mem::Bytes::new_in(frame, "doctest lockfile");
    let root_lock = match root.read_all(cx, &Path::new(active_lock)?, &mut lock_buf) {
        Ok(_) => Some(core::str::from_utf8(lock_buf.as_slice()).map_err(|why| {
            CliError::Program(crate::ManifestRefused::of(&format_args!("{active_lock}: {why}"), frame))
        })?),
        Err(error) if error.kind == bstd::fs::FsKind::NotFound => None,
        Err(error) => return Err(error.into()),
    };

    for (lib, dt, parent, parent_at) in cases.iter() {
        let name = dt.display_name(lib.package.as_str(), alloc);
        if !matches_name_filter(name.0.as_str(), &test_args) {
            summary.filtered = summary.filtered.saturating_add(1);
            continue;
        }
        match (dt.ignore, test_args.ignored) {
            (true, Ignored::Skip) => {
                summary.ignored = summary.ignored.saturating_add(1);
                continue;
            }
            (false, Ignored::Only) => {
                summary.filtered = summary.filtered.saturating_add(1);
                continue;
            }
            (false, Ignored::Skip) | (true, Ignored::Only) | (false, Ignored::Include) | (true, Ignored::Include) => {}
        }

        if lock.is_none() {
            match root.make_dir(cx, &Path::new(".blaze")?, Durable::No) {
                Ok(_) => {}
                Err(error) if error.kind == bstd::fs::FsKind::Exists => {}
                Err(error) => return Err(error.into()),
            }
            lock = Some(root.lock_exclusive(cx, &Path::new(".blaze/doctests.lock")?)?);
        }
        let deadline_ms = (test_args.deadline.0 / 1_000_000).max(1);
        let id = staged_case_id(lib, dt, *parent, *parent_at, toolchain, flags, deadline_ms);
        let case_rel = format_covariant(alloc, format_args!("{STAGED_PREFIX}{id:x}"));
        let mut cleanup_error = None;
        let guard = ScratchGuard { cx, root, frame, path: Path::new(case_rel.as_str())?, error: &mut cleanup_error };
        let verdict = execute_single_doctest(
            cx,
            fs,
            root,
            env,
            net,
            host,
            clock,
            rng,
            phases,
            heap,
            flags,
            case_rel.as_str(),
            id,
            lib,
            dt,
            root_lock,
            &test_args,
            toolchain,
            alloc,
        );

        drop(guard);
        match verdict {
            CaseVerdict::Passed { reused } => {
                summary.passed = summary.passed.saturating_add(1);
                summary.reused = summary.reused.saturating_add(u32::from(reused));
            }
            CaseVerdict::Failed(reason) => {
                summary.failed = summary.failed.saturating_add(1);
                report_case_failed(cx, out, test_args.format, name.0.as_str(), &reason)?;
            }
            CaseVerdict::NotRun(reason) => {
                summary.not_run = summary.not_run.saturating_add(1);
                report_case_not_run(cx, out, test_args.format, name.0.as_str(), &reason)?;
            }
        }
        if let Some(error) = cleanup_error {
            return Err(CliError::Program(crate::ManifestRefused::of(
                &format_args!("removing doctest stage `{case_rel}`: {error}"), frame,
            )));
        }
    }

    if let Some(lock) = lock {
        lock.unlock(cx)?;
    }
    report_summary(cx, out, test_args.format, summary)?;
    Ok(summary)
}

#[expect(clippy::too_many_arguments, reason = "single doctest execution stages one crate and invokes Blaze check or test in-process")]
fn execute_single_doctest(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    root: &Dir<ReadWrite>,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &Flags<'_>,
    case_rel: &str,
    id: ContentId,
    lib: &LibDoctestTarget<'_>,
    dt: &Doctest<'_>,
    root_lock: Option<&str>,
    test_args: &TestArgs<'_, '_>,
    toolchain: blaze_toolchain::ToolchainId,
    alloc: Alloc<'_>,
) -> CaseVerdict {
    let publish_file = |rel: &str, bytes: &[u8]| -> Result<(), std::string::String> {
        let p = Path::new(rel).map_err(|e| format!("invalid doctest path `{rel}`: {e:?}"))?;
        root.publish(cx, &p, Content::bytes(bytes), Durable::No)
            .map(|_| ())
            .map_err(|e| format!("writing `{rel}`: {e}"))
    };

    // The full digest names the stage. Its first 128 bits distinguish generated package names
    // without exceeding Cargo's package name length limit.
    let package = format_covariant(alloc, format_args!("blaze_doctest_{:032x}", id.fingerprint().0));

    let rel_pkg = with alloc = alloc { rel_path_to_pkg(2, lib.pkg_dir.as_str()) };
    let mut manifest = Covariant::new(String::new(), alloc);
    // Ephemeral doctest crates always declare the enclosing library as a dependency even when
    // a standalone snippet (e.g. `compile_fail` or self-contained example) does not reference it.
    // Allowing `blaze::unused_dependency` here prevents `compile_fail` doctests that should fail
    // for compiling cleanly from falsely passing due to `error[unused-dependency]`.
    blaze_own::text::format_into(&mut manifest, format_args!(
        "[workspace]\n\n[package]\nname = \"{package}\"\nversion = \"0.0.0\"\nedition = \"{}\"\n\n[lints.blaze]\nunused_dependency = \"allow\"\n\n[dependencies]\n{} = {{ package = \"{}\", path = \"{}\" }}\n",
        dt.edition.as_str(),
        lib.crate_name.as_str(),
        lib.package.as_str(),
        rel_pkg.as_str(),
    ));
    let manifest_rel = format_covariant(alloc, format_args!("{case_rel}/Cargo.toml"));
    if let Err(why) = publish_file(manifest_rel.as_str(), manifest.as_str().as_bytes()) {
        return CaseVerdict::NotRun(why);
    }
    let lock_rel = format_covariant(alloc, format_args!("{case_rel}/Cargo.lock"));
    let mut lock_text = Covariant::new(String::new(), alloc);
    match root_lock {
        Some(existing) => {
            with alloc = alloc { lock_text.push_str(existing); }
            if !lock_text.as_str().ends_with('\n') {
                with alloc = alloc { lock_text.push('\n'); }
            }
            blaze_own::text::format_into(&mut lock_text, format_args!(
                "\n[[package]]\nname = \"{package}\"\nversion = \"0.0.0\"\ndependencies = [\n \"{}\",\n]\n",
                lib.package.as_str(),
            ));
        }
        None => {
            blaze_own::text::format_into(&mut lock_text, format_args!(
                "version = 4\n\n[[package]]\nname = \"{package}\"\nversion = \"0.0.0\"\ndependencies = [\n \"{}\",\n]\n\n[[package]]\nname = \"{}\"\nversion = \"{}\"\n",
                lib.package.as_str(),
                lib.package.as_str(),
                lib.version.as_str(),
            ));
        }
    }
    if let Err(why) = publish_file(lock_rel.as_str(), lock_text.as_str().as_bytes()) {
        return CaseVerdict::NotRun(why);
    }

    let out_buf = std::sync::Arc::new(std::sync::Mutex::new(std::vec::Vec::new()));
    let err_buf = std::sync::Arc::new(std::sync::Mutex::new(std::vec::Vec::new()));
    let cap_out = Out::with_sink_in(
        bstd::out::Stream::Out,
        bstd::term::Tty::NotTerminal,
        DoctestCaptureSink { buf: std::sync::Arc::clone(&out_buf) },
        heap.shared(),
    );
    let cap_err = Out::with_sink_in(
        bstd::out::Stream::Err,
        bstd::term::Tty::NotTerminal,
        DoctestCaptureSink { buf: std::sync::Arc::clone(&err_buf) },
        heap.shared(),
    );

    let is_check_only = matches!(dt.kind, DoctestKind::CompileFail { .. } | DoctestKind::NoRun);
    let subcommand = if is_check_only { "check" } else { "test" };
    let mut argv = std::vec!["blaze".to_owned(), subcommand.to_owned()];
    if let Some(dir) = flags.dir {
        argv.push(dir.to_owned());
    }
    argv.push("--manifest-path".to_owned());
    argv.push(manifest_rel.as_str().to_owned());
    argv.push("--color".to_owned());
    argv.push("never".to_owned());
    if let Some(target) = flags.target {
        argv.push("--target".to_owned());
        argv.push(target.to_owned());
    }
    if flags.allow_unsafe {
        argv.push("--allow-unsafe".to_owned());
    }
    if flags.no_reflect_patches {
        argv.push("--no-reflect-patches".to_owned());
    }
    if flags.offline {
        argv.push("--offline".to_owned());
    }
    if let Some(workers) = flags.workers {
        argv.push("--workers".to_owned());
        argv.push(format!("{}", workers.get()));
    }
    if flags.power != blaze_core::cores::PowerMode::Auto {
        argv.push("--power".to_owned());
        argv.push(flags.power.as_str().to_owned());
    }
    if let Some(driver) = flags.driver {
        argv.push("--driver".to_owned());
        argv.push(match driver {
            crate::engine_ready_edit::Driver::Phases => "phases".to_owned(),
            crate::engine_ready_edit::Driver::Ready => "ready".to_owned(),
        });
    }
    let _manifest_guard = crate::units::ActiveManifestGuard::enter(Some(manifest_rel.as_str()), heap.shared());
    if is_check_only {
        let src = with alloc = alloc { wrap_for_check(dt) };
        let main_rel = format_covariant(alloc, format_args!("{case_rel}/src/main.rs"));
        if let Err(why) = publish_file(main_rel.as_str(), src.0.as_bytes()) {
            return CaseVerdict::NotRun(why);
        }
        let refs: std::vec::Vec<&str> = argv.iter().map(std::string::String::as_str).collect();
        let arg_list = ArgList::from_slices_in(refs.as_slice(), heap.shared());
        let synthetic = Args::from_list(arg_list);
        let mut emitted = std::vec::Vec::new();
        let compile_fail = matches!(&dt.kind, DoctestKind::CompileFail { .. });
        let outcome = crate::engine_check::run_with_toolchain_and_codes(
            cx, &synthetic, fs, env, net, host, clock, rng, &cap_out, &cap_err, phases, heap, toolchain,
            compile_fail.then_some(&mut emitted),
        );
        let captured = join_captured(&out_buf, &err_buf);
        match (&dt.kind, outcome) {
            (DoctestKind::CompileFail { expected_codes }, Ok(status)) => {
                compile_fail_verdict(status, expected_codes.as_slice(), &emitted, &captured)
            }
            (DoctestKind::NoRun, Ok(Status::OK)) => CaseVerdict::Passed { reused: false },
            (DoctestKind::NoRun, Ok(_)) => CaseVerdict::Failed(first_diagnostic_summary(&captured, "no_run doctest failed to compile")),
            (DoctestKind::Run | DoctestKind::ShouldPanic, Ok(_)) => {
                CaseVerdict::NotRun("internal error: runnable doctest entered check-only path".to_owned())
            }
            (DoctestKind::CompileFail { .. } | DoctestKind::NoRun | DoctestKind::Run | DoctestKind::ShouldPanic, Err(error)) => {
                let snippet: std::string::String = captured.chars().take(600).collect();
                let msg = format!("blaze check error: {error}\n{snippet}");
                bstd::error::ignored(error, DoctestIgnore::ReportedInNotRun);
                CaseVerdict::NotRun(msg)
            }
        }
    } else {
        let src = with alloc = alloc { wrap_for_test(dt) };
        let lib_rel = format_covariant(alloc, format_args!("{case_rel}/src/lib.rs"));
        if let Err(why) = publish_file(lib_rel.as_str(), src.0.as_bytes()) {
            return CaseVerdict::NotRun(why);
        }
        // `--lib` prevents recursive doctest extraction while running our generated `#[test]`.
        argv.push("--lib".to_owned());
        for grant in &flags.raw_grants {
            argv.push("--grant".to_owned());
            argv.push((*grant).to_owned());
        }
        for spec in &flags.grants_specs {
            argv.push("--grants".to_owned());
            argv.push((*spec).to_owned());
        }
        argv.push("--".to_owned());
        argv.push("--format".to_owned());
        argv.push("json".to_owned());
        if test_args.run_all() {
            argv.push("--run-all".to_owned());
        }
        if test_args.nocapture {
            argv.push("--nocapture".to_owned());
        }
        if test_args.show_output {
            argv.push("--show-output".to_owned());
        }
        argv.push("--deadline".to_owned());
        let deadline_ms = (test_args.deadline.0 / 1_000_000).max(1);
        argv.push(format!("{deadline_ms}ms"));

        let refs: std::vec::Vec<&str> = argv.iter().map(std::string::String::as_str).collect();
        let arg_list = ArgList::from_slices_in(refs.as_slice(), heap.shared());
        let synthetic = Args::from_list(arg_list);
        let outcome = crate::engine_start::command(
            cx, &synthetic, fs, env, net, host, clock, rng, &cap_out, &cap_err, phases, heap, Command::Test,
        );
        let captured = join_captured(&out_buf, &err_buf);
        match outcome {
            Ok(Status::OK) => CaseVerdict::Passed { reused: reused_pass(&captured, alloc) },
            Ok(_) => CaseVerdict::Failed(first_diagnostic_summary(&captured, "doctest execution failed")),
            Err(error) => {
                let msg = format!("blaze test error: {error}");
                bstd::error::ignored(error, DoctestIgnore::ReportedInNotRun);
                CaseVerdict::NotRun(msg)
            }
        }
    }
}

fn reused_pass(report: &str, alloc: Alloc<'_>) -> bool {
    use bstd::data::Value;
    report.lines().rev().filter(|line| line.starts_with('{')).any(|line| {
        let Ok(Value::Map(ref fields)) = bstd::json::read_in(line.as_bytes(), bstd::json::Limits::SHIPPED, alloc) else {
            return false;
        };
        matches!(fields.get("event"), Some(Value::Text(event)) if event.as_str() == "summary")
            && matches!(fields.get("reused"), Some(Value::Int(n)) if n.as_u64() == Some(1))
            && matches!(fields.get("ran"), Some(Value::Int(n)) if n.as_u64() == Some(0))
    })
}

fn join_captured(
    out_buf: &std::sync::Mutex<std::vec::Vec<u8>>,
    err_buf: &std::sync::Mutex<std::vec::Vec<u8>>,
) -> std::string::String {
    let mut text = std::string::String::new();
    if let Ok(g) = out_buf.lock() {
        text.push_str(&std::string::String::from_utf8_lossy(&g));
    }
    if let Ok(g) = err_buf.lock() {
        if !g.is_empty() && !text.is_empty() && !text.ends_with('\n') {
            text.push('\n');
        }
        text.push_str(&std::string::String::from_utf8_lossy(&g));
    }
    text
}

fn first_diagnostic_summary(captured: &str, fallback: &str) -> std::string::String {
    for line in captured.lines() {
        let t = line.trim();
        if t.contains("error") || t.contains("FAILED") || t.contains("panicked") {
            return t.to_owned();
        }
    }
    let last = captured.lines().rev().find(|l| !l.trim().is_empty());
    last.map_or_else(|| fallback.to_owned(), |l| l.trim().to_owned())
}

fn report_case_failed(cx: &Cx, out: &Out, format: Format, name: &str, reason: &str) -> Result<(), CliError> {
    match format {
        Format::Text => out.line(cx, format_args!("FAILED doctest {name}: {reason}")).map_err(CliError::Out),
        Format::Json => {
            let escaped = json_escape(reason);
            out.line(cx, format_args!("{{\"event\":\"doctest_failed\",\"path\":\"{name}\",\"reason\":\"{escaped}\"}}"))
                .map_err(CliError::Out)
        }
    }
}

fn report_case_not_run(cx: &Cx, out: &Out, format: Format, name: &str, reason: &str) -> Result<(), CliError> {
    match format {
        Format::Text => out.line(cx, format_args!("NOT RUN doctest {name}: {reason}")).map_err(CliError::Out),
        Format::Json => {
            let escaped = json_escape(reason);
            out.line(cx, format_args!("{{\"event\":\"doctest_not_run\",\"path\":\"{name}\",\"reason\":\"{escaped}\"}}"))
                .map_err(CliError::Out)
        }
    }
}

fn report_summary(cx: &Cx, out: &Out, format: Format, s: DoctestSummary) -> Result<(), CliError> {
    let ran = s.passed.saturating_sub(s.reused).saturating_add(s.failed);
    match format {
        Format::Text => {
            let verdict = if s.ok() { "ok" } else { "FAILED" };
            out.line(
                cx,
                format_args!(
                    "doctest result: {verdict}. ran {ran}: {} passed, {} failed; {} reused from kept results; {} ignored; {} not run; {} filtered out",
                    s.passed - s.reused, s.failed, s.reused, s.ignored, s.not_run, s.filtered
                ),
            )
            .map_err(CliError::Out)
        }
        Format::Json => out
            .line(
                cx,
                format_args!(
                    "{{\"event\":\"doctest_summary\",\"ok\":{},\"ran\":{ran},\"passed\":{},\"failed\":{},\"reused\":{},\"ignored\":{},\"not_run\":{},\"filtered\":{}}}",
                    s.ok(),
                    s.passed - s.reused,
                    s.failed,
                    s.reused,
                    s.ignored,
                    s.not_run,
                    s.filtered
                ),
            )
            .map_err(CliError::Out),
    }
}

fn json_escape(input: &str) -> std::string::String {
    let mut out = std::string::String::with_capacity(input.len());
    for ch in input.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                blaze_own::text::format_into(&mut out, format_args!("\\u{:04x}", u32::from(c)));
            }
            c => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, CaseVerdict, CliError, Content, DoctestEdition, DoctestKind, Durable, Frame, Path,
        Status, collect_crate_sources, compile_fail_verdict, extract_file, join_rel,
        lib_doctest_enabled, parse_fence_info, scan_external_mods, wrap_for_check, wrap_for_test,
    };

    fn heap() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn extracts_line_inner_block_and_doc_attr_fenced_blocks() {
        let src = r##"//! Crate-level docs
//! ```
//! let top = 1 + 1;
//! assert_eq!(top, 2);
//! ```

/// Function outer docs
/// ```compile_fail
/// let x: u32 = 1; // compiles, so this doctest must FAIL
/// ```
pub fn f() {}

/**
 * Block outer doc comment
 * ```no_run
 * loop {}
 * ```
 */
pub fn g() {}

/*!
 * Block inner doc comment
 * ~~~should_panic
 * panic!("boom");
 * ~~~
 */

#[doc = "Attr doc\n```edition2021\nlet a = 1;\n```"]
pub fn h() {}

// Regular comment with ```rust let fake = 1; ``` must NOT be extracted.
//// Quad-slash comment with ```rust let fake2 = 2; ``` must NOT be extracted.
/*** Triple-star block comment with ```rust let fake3 = 3; ``` must NOT be extracted. */
pub const S: &str = "/// ```\n/// let inside_string = 1;\n/// ```";
pub const R: &str = r#"/// ```\n/// let inside_raw = 1;\n/// ```"#;
"##;

        let dts = extract_file("src/lib.rs", src, DoctestEdition::E2024, heap());
        assert_eq!(dts.len(), 5, "expected 5 doctests");

        assert_eq!(dts[0].line, 2);
        assert_eq!(dts[0].kind, DoctestKind::Run);
        assert!(!dts[0].ignore);
        assert_eq!(dts[0].edition, DoctestEdition::E2024);
        assert_eq!(dts[0].code.0.as_str(), "let top = 1 + 1;\nassert_eq!(top, 2);");

        assert_eq!(dts[1].line, 8);
        assert!(matches!(&dts[1].kind, DoctestKind::CompileFail { expected_codes } if expected_codes.is_empty()));
        assert!(!dts[1].ignore);
        assert!(dts[1].code.0.as_str().contains("let x: u32 = 1;"));

        assert_eq!(dts[2].line, 15);
        assert_eq!(dts[2].kind, DoctestKind::NoRun);
        assert_eq!(dts[2].code.0.as_str(), "loop {}");

        assert_eq!(dts[3].line, 23);
        assert_eq!(dts[3].kind, DoctestKind::ShouldPanic);
        assert_eq!(dts[3].code.0.as_str(), "panic!(\"boom\");");

        assert_eq!(dts[4].line, 29);
        assert_eq!(dts[4].kind, DoctestKind::Run);
        assert_eq!(dts[4].edition, DoctestEdition::E2021);
        assert_eq!(dts[4].code.0.as_str(), "let a = 1;");
    }

    #[test]
    fn fence_attributes_handle_ignore_text_compile_fail_codes_and_editions() {
        let src = r#"
/// ```text
/// not rust code at all
/// ```
///
/// ```sh
/// echo hello
/// ```
///
/// ```ignore
/// broken_on_purpose();
/// ```
///
/// ```rust,ignore-macos,no_run
/// only_linux();
/// ```
///
/// ```compile_fail,E0308,edition2024
/// let x: u32 = "bad";
/// ```
pub fn attrs() {}
"#;
        let dts = extract_file("src/lib.rs", src, DoctestEdition::E2021, heap());
        assert_eq!(dts.len(), 3, "text and sh blocks must be skipped");

        assert!(dts[0].ignore);
        assert_eq!(dts[0].kind, DoctestKind::Run);

        assert!(dts[1].ignore);
        assert_eq!(dts[1].kind, DoctestKind::NoRun);

        assert!(!dts[2].ignore);
        assert_eq!(dts[2].edition, DoctestEdition::E2024);
        assert!(matches!(&dts[2].kind, DoctestKind::CompileFail { expected_codes }
            if expected_codes.len() == 1 && expected_codes[0].as_str() == "E0308"));
    }

    #[test]
    fn compile_fail_requires_every_listed_error_code() {
        let verdict = |info: &str, emitted: &[&str]| {
            let attrs = parse_fence_info(info, heap());
            assert!(attrs.is_rust);
            let DoctestKind::CompileFail { expected_codes } = attrs.kind else {
                panic!("expected compile_fail for {info}");
            };
            let codes: std::vec::Vec<_> = emitted.iter().map(|code| (*code).to_owned()).collect();
            compile_fail_verdict(Status::FAILED, expected_codes.as_slice(), &codes, "source text containing E0308")
        };
        assert!(matches!(verdict("compile_fail", &[]), CaseVerdict::Passed { .. }));
        assert!(matches!(verdict("compile_fail,E0308", &["E0308"]), CaseVerdict::Passed { .. }));
        assert!(matches!(verdict("compile_fail,E0308", &["E0425"]), CaseVerdict::Failed(reason)
            if reason.contains("E0308") && reason.contains("emitted") && reason.contains("E0425")));
        assert!(matches!(verdict("compile_fail,E0308", &[]), CaseVerdict::Failed(reason)
            if reason.contains("E0308") && reason.contains("emitted []")));
        let multiple = "rust,compile_fail,E0308, E0425";
        assert!(matches!(verdict(multiple, &["E0425"]), CaseVerdict::Failed(_)));
        assert!(matches!(verdict(multiple, &["E0308"]), CaseVerdict::Failed(_)));
        assert!(matches!(verdict(multiple, &["E0425", "E0277", "E0308"]), CaseVerdict::Passed { .. }));
    }

    #[test]
    fn hidden_hash_lines_and_auto_fn_main_wrapping() {
        let src = r#"
/// ```
/// #![allow(dead_code)]
/// # use core::fmt::Debug;
/// #
/// ##[allow(unused_variables)]
/// let x = 42;
/// assert_eq!(x, 42);
/// ```
///
/// ```
/// fn main() {
///     assert_eq!(2 + 2, 4);
/// }
/// ```
///
/// ```
/// let n: i32 = "7".parse()?;
/// assert_eq!(n, 7);
/// Ok(())
/// ```
pub fn wrap_cases() {}
"#;
        let alloc = heap();
        let dts = extract_file("src/lib.rs", src, DoctestEdition::E2024, alloc);
        assert_eq!(dts.len(), 3);

        // Case 1: hidden `# ` unhidden, bare `#` becomes blank, `##` unescaped to `#`, `#![...]` hoisted, wrapped in `fn main()`.
        assert!(!dts[0].has_main);
        assert!(dts[0].code.0.as_str().contains("use core::fmt::Debug;"));
        assert!(dts[0].code.0.as_str().contains("#[allow(unused_variables)]"));
        let wrapped_check = with alloc = alloc { wrap_for_check(&dts[0]) };
        let wrapped_check = wrapped_check.0.as_str();
        assert!(wrapped_check.starts_with("#![allow(dead_code)]\n"), "{wrapped_check}");
        assert!(wrapped_check.contains("fn main() {"), "{wrapped_check}");
        assert!(wrapped_check.contains("use core::fmt::Debug;"), "{wrapped_check}");

        // Case 2: explicit `fn main()` is NOT double-wrapped.
        assert!(dts[1].has_main);
        let wrapped_main = with alloc = alloc { wrap_for_check(&dts[1]) };
        let wrapped_main = wrapped_main.0.as_str();
        assert_eq!(wrapped_main.matches("fn main(").count(), 1, "{wrapped_main}");
        let wrapped_main_test = with alloc = alloc { wrap_for_test(&dts[1]) };
        let wrapped_main_test = wrapped_main_test.0.as_str();
        assert!(wrapped_main_test.contains("#[test]"), "{wrapped_main_test}");
        assert!(wrapped_main_test.contains("__BlazeTerm::__check(main())"), "{wrapped_main_test}");

        // Case 3: snippet ending with `Ok(())` gets Result-returning wrapper for `?`.
        assert!(!dts[2].has_main);
        let wrapped_res = with alloc = alloc { wrap_for_check(&dts[2]) };
        let wrapped_res = wrapped_res.0.as_str();
        assert!(wrapped_res.contains("fn main() -> ::core::result::Result<(), ::std::boxed::Box<dyn ::std::error::Error>>"), "{wrapped_res}");
    }

    #[test]
    fn wrappers_preserve_multiline_literals() {
        let src = r#"
/// ```
/// let s = "first
/// second";
/// ```
///
/// ```
/// fn main() {
///     let s = r"first
/// second";
/// }
/// ```
"#;
        let alloc = heap();
        let dts = extract_file("src/lib.rs", src, DoctestEdition::E2024, alloc);
        assert_eq!(dts.len(), 2);
        assert!(!dts[0].has_main);
        assert!(dts[1].has_main);
        for dt in dts.iter() {
            let check = with alloc = alloc { wrap_for_check(dt) };
            let run = with alloc = alloc { wrap_for_test(dt) };
            assert!(check.0.as_str().contains(dt.code.0.as_str()));
            assert!(run.0.as_str().contains(dt.code.0.as_str()));
        }
    }

    #[test]
    fn respects_cargo_toml_lib_doctest_false_opt_out() {
        let enabled_default = "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        let enabled_explicit = "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\ndoctest = true\n";
        let disabled = "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\ndoctest = false\n";

        assert!(lib_doctest_enabled(enabled_default));
        assert!(lib_doctest_enabled(enabled_explicit));
        assert!(!lib_doctest_enabled(disabled));
    }

    #[test]
    fn invalid_second_module_fails_source_discovery() {
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::mem::TASK_FRAME;
        use bstd::test::BUDGET;

        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("path")).expect("open");
        for (path, bytes) in [
            ("lib.rs", b"pub mod a; #[cfg(unix)] pub mod b;".as_slice()),
            ("a.rs", b"// valid".as_slice()),
            ("b.rs", b"\xff".as_slice()),
        ] {
            root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(bytes), Durable::No).expect("write");
        }
        let files = collect_crate_sources(&cx, &root, "lib.rs", cx.frame(), heap());
        assert!(matches!(files, Err(CliError::Text { what }) if what.contains("UTF-8")));
    }

    #[test]
    fn only_conditional_modules_may_have_missing_explicit_paths() {
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::mem::TASK_FRAME;
        use bstd::test::BUDGET;

        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("path")).expect("open");
        let source = r##"
            #[cfg(any(unix, windows))] #[path = "missing.rs"] mod absent;
            #[cfg(feature = "extras")] mod extras { #[path = "missing.rs"] mod absent; }
            #[cfg(test)] mod tests { #[path = "missing.rs"] mod hidden; }
            #[cfg(unix)] #[path = "./tmp/../\x61\u{00_62}.rs"] mod present;
            #[path = r#"./raw.rs"#] mod raw;
        "##;
        for (path, text) in [
            ("lib.rs", source),
            ("ab.rs", "// valid"),
            ("raw.rs", "// raw"),
            ("required.rs", r#"#[path = "missing.rs"] mod required; #[cfg(unix)] #[path = "missing.rs"] mod optional;"#),
        ] {
            root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        }
        let files = collect_crate_sources(&cx, &root, "lib.rs", cx.frame(), heap()).expect("discovery");
        assert_eq!(files.len(), 3);
        assert_eq!(files[0].0, "ab.rs");
        assert_eq!(files[2].0, "raw.rs");
        assert!(collect_crate_sources(&cx, &root, "required.rs", cx.frame(), heap()).is_err());
    }

    #[test]
    fn scans_external_mod_declarations_and_skips_cfg_test_mods() {
        with alloc = heap() {
            assert_external_mod_scan();
        }
    }

    fn assert_external_mod_scan() using alloc: Alloc<'_> {
        let src = r#"
pub mod alpha; pub mod delta; /* mod nope; */ // mod neither;
const TEXT: &str = "; mod fake;";
#[path = "custom/beta_impl.rs"]
mod beta;
stringify!(#[path = "missing.rs"] mod fake;);
other![{ mod fake; }];
other! { nested!([mod fake;]); mod fake; }
macro_rules! make { () => { mod fake; } }
pub(crate) mod gamma {
    fn f() { let _ = !{ true }; }
    mod inner { mod child; }
    #[path = "../sibling.rs"] mod sibling;
    mod leaf;
}
#[cfg(test)]
mod unit_tests; #[path = "a;b.rs"] pub(crate) mod last;
"#;
        let frame = Frame::new(bstd::mem::Tag::Other).expect("frame");
        let mods = scan_external_mods(src, "pkg/src", "pkg/src/file", &frame).expect("scan");
        assert_eq!(mods.len(), 7, "{mods:?}");
        assert_eq!(mods[0].name, "alpha");
        assert_eq!(mods[1].name, "delta");
        assert_eq!(mods[2].explicit, Some("pkg/src/custom/beta_impl.rs"));
        assert_eq!(mods[3].name, "child");
        assert_eq!(mods[3].dir, "pkg/src/file/gamma/inner");
        assert_eq!(mods[4].explicit, Some("pkg/src/file/sibling.rs"));
        assert_eq!(mods[5].dir, "pkg/src/file/gamma");
        assert_eq!(mods[6].explicit, Some("pkg/src/a;b.rs"));
        assert_eq!(join_rel("pkg/src", "../../shared.rs", "", &frame).expect("sibling"), "shared.rs");
        assert!(join_rel("pkg/src", "../../../escape.rs", "", &frame).is_err());
    }
}
