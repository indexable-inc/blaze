//! `blaze-preview`: `#![no_std]` `#![blaze::sans_io]` `#![forbid(unsafe_code)]` rich file
//! preview engine powering `blaze-shell`'s `y` (Yazi) file manager and hover popovers.
//!
//! Turns raw file bytes + filename into the best structured visual representation:
//! - **Tabular previews** for lockfiles (`Cargo.lock`, `uv.lock`, `blaze.lock`), CSV/TSV,
//!   JSON arrays of objects, and TOML/JSON manifests (`Cargo.toml`, `package.json`, `flake.lock`),
//! - **Rendered Markdown** (`README.md`, `AGENTS.md`, `*.md`) with headings, bullets, inline
//!   code chips, bold/italic, and syntax-highlighted code fences,
//! - **Syntax-highlighted source code** for Rust, TS/JS, Python, Go, C/C++, Nix, Shell, SQL, etc.,
//! - **Structured binary metadata** (Mach-O/ELF arch, PNG/GIF dimensions, SQLite, Parquet, Zstd).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![blaze::sans_io]
#![forbid(unsafe_code)]

pub mod highlight;
pub mod markdown;

use core::fmt;

use blaze_data::Value as DataValue;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};
use blaze_sniff::{FileCategory, SniffResult, sniff_file};

pub use blaze_html::{ColorScheme, TextAlign};
pub use crate::highlight::{CodeLine, CodeSpan, TokenKind, highlight_code};
pub use crate::markdown::{
    MdAlertKind, MdBlock, MdSpan, MdStyle, MdTable, parse_html_document, parse_markdown,
    parse_markdown_with_scheme,
};

/// Limits guarding preview parsing & rendering against huge files (rule 18: bounded progress).
#[derive(Clone, Copy, Debug)]
pub struct PreviewLimits {
    pub max_rows: usize,
    pub max_cols: usize,
    pub max_lines: usize,
    pub max_cell_chars: usize,
}

impl PreviewLimits {
    pub const SHIPPED: Self = Self {
        max_rows: 48,
        max_cols: 6,
        max_lines: 64,
        max_cell_chars: 64,
    };
}

/// Structured tabular preview (used for `uv.lock`, `Cargo.lock`, `blaze.lock`, CSV, JSON arrays).
#[blaze::linear]
pub struct PreviewTable {
    pub title: String,
    pub subtitle: String,
    pub headers: Vec<String>,
    pub rows: Vec<Vec<String>>,
    pub total_rows: usize,
}

/// Key-value section summary (used for `Cargo.toml`, `package.json`, `flake.lock`, binaries).
#[blaze::linear]
pub struct PreviewKv {
    pub title: String,
    pub subtitle: String,
    pub pairs: Vec<(String, String)>,
    /// Optional subordinate table (e.g. `[dependencies]` in `Cargo.toml` or inputs in `flake.lock`).
    pub table: Option<PreviewTable>,
}

/// Rich structured preview body returned by [`build_preview`].
#[blaze::linear]
pub enum PreviewBody {
    Table(PreviewTable),
    KeyValues(PreviewKv),
    Markdown {
        blocks: Vec<MdBlock>,
        truncated: bool,
    },
    Code {
        lang: &'static str,
        lines: Vec<CodeLine>,
        truncated: bool,
    },
    Summary {
        pairs: Vec<(String, String)>,
    },
}

/// Complete preview document combining `blaze-sniff` analysis + best display representation.
#[blaze::linear]
pub struct PreviewDoc {
    pub sniff: SniffResult,
    pub file_size: u64,
    pub body: PreviewBody,
}

impl<'a> DropWith<Alloc<'a>> for PreviewTable {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { title, subtitle, headers, rows, .. } = self;
        title.drop_with(alloc);
        subtitle.drop_with(alloc);
        headers.drop_with_alloc_elems(alloc);
        rows.drop_with_fn(alloc, |row| row.drop_with_alloc_elems(alloc));
    }
}

impl<'a> DropWith<Alloc<'a>> for PreviewKv {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { title, subtitle, pairs, table } = self;
        title.drop_with(alloc);
        subtitle.drop_with(alloc);
        pairs.drop_with_alloc_elems(alloc);
        table.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for PreviewBody {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Table(table) => table.drop_with(alloc),
            Self::KeyValues(kv) => kv.drop_with(alloc),
            Self::Markdown { blocks, .. } => blocks.drop_with_alloc_elems(alloc),
            Self::Code { lines, .. } => lines.drop_with_alloc_elems(alloc),
            Self::Summary { pairs } => pairs.drop_with_alloc_elems(alloc),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for PreviewDoc {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { body, .. } = self;
        body.drop_with(alloc);
    }
}

fn append_owned<T: for<'a> DropWith<Alloc<'a>>>(
    out: &mut Vec<T>,
    #[blaze::consumes] value: T,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    if let Err(refused) = out.try_push(value) {
        refused.value.drop_with(alloc);
        return Err(refused.why);
    }
    Ok(())
}

fn append_row(
    rows: &mut Vec<Vec<String>>,
    #[blaze::consumes] row: Vec<String>,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    if let Err(refused) = rows.try_push(row) {
        refused.value.drop_with_alloc_elems(alloc);
        return Err(refused.why);
    }
    Ok(())
}

fn append_pair(
    pairs: &mut Vec<(String, String)>,
    key: &str,
    #[blaze::consumes] value: String,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    let value = LinearGuard::new(value, |s| s.drop_with(alloc));
    let key = String::try_from_str(key)?;
    append_owned(pairs, (key, LinearGuard::dismiss(value)))
}

/// Keep the allocator's refusal across fmt::Write's opaque error boundary.
fn formatted(write: impl FnOnce(&mut dyn fmt::Write) -> fmt::Result) -> Result<String, AllocFailure>
    using alloc: Alloc<'_>
{
    struct Sink<'s, 'a> {
        text: &'s mut String,
        alloc: Alloc<'a>,
        failure: Option<AllocFailure>,
    }
    impl fmt::Write for Sink<'_, '_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            let result = with alloc = self.alloc { self.text.try_push_str(text) };
            result.map_err(|why| {
                self.failure = Some(why);
                fmt::Error
            })
        }
    }
    let mut out = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
    let mut sink = Sink { text: &mut out, alloc, failure: None };
    let result = write(&mut sink);
    if let Some(why) = sink.failure {
        return Err(why);
    }
    if result.is_err() {
        return String::try_from_str("<format error>");
    }
    Ok(LinearGuard::dismiss(out))
}

/// Build the richest structured preview for the supplied file bytes.
/// Preserve complete blocks or lines on allocation failure. If a structured
/// table or summary cannot be built, report a truncated allocation diagnostic.
pub fn build_preview(
    name: &str,
    bytes: &[u8],
    total_file_size: u64,
    limits: PreviewLimits,
) -> PreviewDoc using alloc: Alloc<'_> {
    let sniff = sniff_file(name, bytes);
    match try_build_preview(sniff, bytes, total_file_size, limits) {
        Ok(doc) => doc,
        Err(why) => PreviewDoc {
            sniff,
            file_size: total_file_size,
            body: PreviewBody::Code {
                lang: match why {
                    AllocFailure::Refused { .. } => "Allocation failed",
                    AllocFailure::CapacityOverflow { .. } => "Preview capacity exceeded",
                },
                lines: Vec::new(),
                truncated: true,
            },
        },
    }
}

fn try_build_preview(
    sniff: SniffResult,
    bytes: &[u8],
    total_file_size: u64,
    limits: PreviewLimits,
) -> Result<PreviewDoc, AllocFailure> using alloc: Alloc<'_> {
    // 1. Binary formats: crisp structured summary card from `blaze-sniff`.
    if sniff.is_binary {
        let mut pairs = LinearGuard::new(Vec::<(String, String)>::new(), |v| v.drop_with_alloc_elems(alloc));
        let kind_s = formatted(|out| sniff.format_label(out))?;
        append_pair(&mut pairs, "format", kind_s)?;
        if let Some((w, h)) = sniff.dims {
            let ds = formatted(|out| write!(out, "{w} × {h} px"))?;
            append_pair(&mut pairs, "dimensions", ds)?;
        }
        let sz = formatted(|out| write!(out, "{total_file_size} bytes"))?;
        append_pair(&mut pairs, "size", sz)?;
        return Ok(PreviewDoc {
            sniff,
            file_size: total_file_size,
            body: PreviewBody::Summary { pairs: LinearGuard::dismiss(pairs) },
        });
    }

    let truncated = u64::try_from(bytes.len()).map_or(false, |len| len < total_file_size);
    let decoded = core::str::from_utf8(bytes).or_else(|error| {
        // The reader may have stopped in the middle of a scalar.
        if truncated && error.error_len().is_none() {
            return core::str::from_utf8(bytes.get(..error.valid_up_to()).ok_or(error)?);
        }
        Err(error)
    });
    let text = match decoded {
        Ok(text) => text,
        Err(_) => {
            let mut pairs = LinearGuard::new(Vec::<(String, String)>::new(), |v| v.drop_with_alloc_elems(alloc));
            append_pair(&mut pairs, "format", String::try_from_str("Non-UTF-8 binary")?)?;
            return Ok(PreviewDoc {
                sniff,
                file_size: total_file_size,
                body: PreviewBody::Summary { pairs: LinearGuard::dismiss(pairs) },
            });
        }
    };

    // Probe one extra rendered block so the document reports omitted content.
    if matches!(sniff.label, "Markdown" | "HTML") {
        let probe = limits.max_lines.saturating_add(1);
        let parsed = if sniff.label == "HTML" {
            parse_html_document(text, ColorScheme::Dark, probe)
        } else {
            parse_markdown(text, probe)
        };
        let (mut blocks, incomplete) = match parsed {
            Ok(blocks) => (blocks, false),
            Err(prefix) => (prefix.value, true),
        };
        let more = blocks.len() > limits.max_lines;
        if more {
            blocks.pop().drop_with(alloc);
        }
        return Ok(PreviewDoc {
            sniff,
            file_size: total_file_size,
            body: PreviewBody::Markdown { blocks, truncated: truncated || incomplete || more },
        });
    }

    // 3. Lockfiles (`uv.lock`, `Cargo.lock`, `blaze.lock`) -> crisp package table!
    if matches!(sniff.label, "Cargo lock" | "uv lock" | "Blaze lock") {
        if let Some(tbl) = preview_lockfile_packages(sniff.label, text, truncated, limits)? {
            return Ok(PreviewDoc {
                sniff,
                file_size: total_file_size,
                body: PreviewBody::Table(tbl),
            });
        }
    }

    // 4. CSV / TSV -> crisp tabular preview!
    // A prefix can end inside the last field even when the row width matches.
    if matches!(sniff.label, "CSV" | "TSV") && !truncated {
        let sep = if sniff.label == "TSV" { b'\t' } else { b',' };
        if let Some(tbl) = preview_delimited(sniff.label, text, sep, limits)? {
            return Ok(PreviewDoc {
                sniff,
                file_size: total_file_size,
                body: PreviewBody::Table(tbl),
            });
        }
    }

    // 5. TOML manifests (`Cargo.toml`, `pyproject.toml`, `.clippy.toml`, `*.toml`) -> structured view!
    if matches!(
        sniff.label,
        "Cargo manifest" | "Python proj" | "TOML" | "Clippy config" | "Rustfmt config"
    ) && !truncated {
        if let Some(body) = preview_toml(sniff.label, text, limits)? {
            return Ok(PreviewDoc { sniff, file_size: total_file_size, body });
        }
    }

    // 6. JSON / `package.json` / `flake.lock` -> structured table or key-value view!
    if matches!(sniff.label, "JSON" | "Node manifest" | "TS config" | "Nix lock")
        && !truncated {
        if let Some(body) = preview_json(sniff.label, text, limits)? {
            return Ok(PreviewDoc { sniff, file_size: total_file_size, body });
        }
    }

    // 7. JSONL -> tabular rows if objects share keys!
    if sniff.label == "JSONL" && !truncated {
        if let Some(tbl) = preview_jsonl(text, limits)? {
            return Ok(PreviewDoc {
                sniff,
                file_size: total_file_size,
                body: PreviewBody::Table(tbl),
            });
        }
    }

    // 8. Syntax-highlighted code / config / text fallback!
    let (lines, more_lines) = match highlight_code(text, sniff.label, limits.max_lines) {
        Ok(lines) => {
            let more = text.lines().nth(lines.len()).is_some();
            (lines, more)
        }
        Err(prefix) => (prefix.value, true),
    };
    Ok(PreviewDoc {
        sniff,
        file_size: total_file_size,
        body: PreviewBody::Code {
            lang: if sniff.category == FileCategory::Text { "Plain text" } else { sniff.label },
            lines,
            truncated: truncated || more_lines,
        },
    })
}

/// Stream-scan `[[package]]` entries from `Cargo.lock` / `uv.lock` / `blaze.lock` (works even when
/// only a prefix of a huge lockfile was read!).
fn preview_lockfile_packages(
    label: &str,
    text: &str,
    truncated: bool,
    limits: PreviewLimits,
) -> Result<Option<PreviewTable>, AllocFailure> using alloc: Alloc<'_> {
    if limits.max_cols == 0 {
        return Ok(None);
    }
    let mut rows = LinearGuard::new(Vec::<Vec<String>>::new(), |v| {
        v.drop_with_fn(alloc, |row| row.drop_with_alloc_elems(alloc));
    });
    let mut in_pkg = false;
    let mut cur_name: Option<&str> = None;
    let mut cur_ver: Option<&str> = None;
    let mut cur_src: Option<&str> = None;
    let mut total = 0usize;

    let mut flush = |name: &mut Option<&str>,
                     ver: &mut Option<&str>,
                     src: &mut Option<&str>,
                     rows: &mut Vec<Vec<String>>| -> Result<(), AllocFailure> {
        if let Some(n) = name.take() {
            total = total.saturating_add(1);
            if rows.len() < limits.max_rows {
                let mut row = LinearGuard::new(Vec::<String>::try_with_capacity(3)?, |v| v.drop_with_alloc_elems(alloc));
                let src_short = short_source(src.unwrap_or("workspace"));
                for cell in [n, ver.unwrap_or("—"), src_short].iter().take(limits.max_cols) {
                    append_owned(&mut row, display_cell(cell, limits.max_cell_chars)?)?;
                }
                append_row(rows, LinearGuard::dismiss(row))?;
            }
        }
        *ver = None;
        *src = None;
        Ok(())
    };

    for raw in text.lines() {
        let line = raw.trim();
        if line == "[[package]]" || line == "[[crate]]" {
            if in_pkg {
                flush(&mut cur_name, &mut cur_ver, &mut cur_src, &mut rows)?;
            }
            in_pkg = true;
            continue;
        }
        if !in_pkg {
            continue;
        }
        if line.starts_with('[') && !line.starts_with("[[package]]") {
            flush(&mut cur_name, &mut cur_ver, &mut cur_src, &mut rows)?;
            in_pkg = false;
            continue;
        }
        if let Some(v) = extract_toml_str_field(line, "name") {
            cur_name = Some(v);
        } else if let Some(v) = extract_toml_str_field(line, "version") {
            cur_ver = Some(v);
        } else if let Some(v) = extract_toml_str_field(line, "source") {
            cur_src = Some(v);
        } else if line.starts_with("source = {") {
            if line.contains("pypi.org") {
                cur_src = Some("pypi");
            } else if line.contains("editable") {
                cur_src = Some("editable");
            } else if line.contains("virtual") {
                cur_src = Some("workspace");
            } else if line.contains("git") {
                cur_src = Some("git");
            }
        }
    }
    // A prefix can end before the source field, even at a line boundary.
    // Only a following section or the real EOF proves the package is complete.
    if in_pkg && !truncated {
        flush(&mut cur_name, &mut cur_ver, &mut cur_src, &mut rows)?;
    }

    if rows.is_empty() {
        return Ok(None);
    }

    let mut headers = LinearGuard::new(Vec::<String>::try_with_capacity(3)?, |v| v.drop_with_alloc_elems(alloc));
    for name in ["package", "version", "source"].iter().take(limits.max_cols) {
        append_owned(&mut headers, String::try_from_str(name)?)?;
    }
    let suffix = if truncated { " (partial)" } else { "" };
    let title = LinearGuard::new(String::try_from_str(label)?, |s| s.drop_with(alloc));
    let subtitle = formatted(|out| write!(out, "{total} packages{suffix}"))?;
    Ok(Some(PreviewTable {
        title: LinearGuard::dismiss(title),
        subtitle,
        headers: LinearGuard::dismiss(headers),
        rows: LinearGuard::dismiss(rows),
        total_rows: total,
    }))
}

fn short_source(s: &str) -> &str {
    if s.contains("crates.io") {
        "crates.io"
    } else if s.contains("pypi.org") {
        "pypi"
    } else if s.starts_with("git+") {
        "git"
    } else {
        s
    }
}

fn extract_toml_str_field<'b>(line: &'b str, key: &str) -> Option<&'b str> {
    let rest = line.strip_prefix(key)?.trim_start().strip_prefix('=')?.trim();
    let rest = rest.strip_prefix('"')?;
    Some(rest.split_once('"')?.0)
}

// Consume exactly one field. Only ASCII separators outside quotes end a field.
// An invalid record sends the whole document to the source viewer.
fn delimited_field(text: &str, sep: u8) -> Option<(&str, &str, bool, bool)> {
    let quoted = text.starts_with('"');
    let (cell, tail) = if quoted {
        let inner = text.strip_prefix('"')?;
        let mut remaining = inner;
        loop {
            let (_, after) = remaining.split_once('"')?;
            if let Some(next) = after.strip_prefix('"') {
                remaining = next;
            } else {
                let end = inner.len().checked_sub(after.len())?.checked_sub(1)?;
                break (inner.get(..end)?, after);
            }
        }
    } else {
        let end = text.bytes().position(|b| b == sep || matches!(b, b'\r' | b'\n' | b'"'))
            .unwrap_or(text.len());
        (text.get(..end)?.trim(), text.get(end..)?)
    };
    if let Some(next) = tail.strip_prefix(char::from(sep)) {
        return Some((cell, next, false, quoted));
    }
    let next = if tail.is_empty() {
        tail
    } else {
        tail.strip_prefix("\r\n").or_else(|| tail.strip_prefix('\n')).or_else(|| tail.strip_prefix('\r'))?
    };
    Some((cell, next, true, quoted))
}

fn preview_delimited(
    label: &str,
    mut text: &str,
    sep: u8,
    limits: PreviewLimits,
) -> Result<Option<PreviewTable>, AllocFailure> using alloc: Alloc<'_> {
    let mut headers = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
    let mut rows = LinearGuard::new(Vec::<Vec<String>>::new(), |v| {
        v.drop_with_fn(alloc, |row| row.drop_with_alloc_elems(alloc));
    });
    let mut total = 0usize;
    let mut width = 0usize;
    while !text.is_empty() {
        text = text.trim_start_matches(|c| c == '\r' || c == '\n');
        if text.is_empty() {
            break;
        }
        let mut row = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
        let mut columns = 0usize;
        loop {
            let Some((cell, next, end_row, quoted)) = delimited_field(text, sep) else {
                return Ok(None);
            };
            if columns < limits.max_cols && (width == 0 || total < limits.max_rows) {
                let mut value = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
                let mut chars = cell.chars();
                for _ in 0..=limits.max_cell_chars {
                    let Some(ch) = chars.next() else { break };
                    value.try_push(ch)?;
                    if quoted && ch == '"' {
                        let _ = chars.next();
                    }
                }
                clip_cell(&mut value, limits.max_cell_chars)?;
                append_owned(&mut row, LinearGuard::dismiss(value))?;
            }
            columns = columns.saturating_add(1);
            text = next;
            if end_row {
                break;
            }
        }
        if width == 0 {
            width = columns;
            if row.len() < 2 {
                return Ok(None);
            }
            blaze_own::swap_linear(&mut *headers, &mut *row);
        } else {
            if columns != width {
                return Ok(None);
            }
            if total < limits.max_rows {
                append_row(&mut rows, LinearGuard::dismiss(row))?;
            }
            total = total.saturating_add(1);
        }
    }
    if width == 0 {
        return Ok(None);
    }
    let ncols = headers.len();
    let title = LinearGuard::new(String::try_from_str(label)?, |s| s.drop_with(alloc));
    let subtitle = formatted(|out| write!(out, "{total} rows · {ncols} cols"))?;
    Ok(Some(PreviewTable {
        title: LinearGuard::dismiss(title),
        subtitle,
        headers: LinearGuard::dismiss(headers),
        rows: LinearGuard::dismiss(rows),
        total_rows: total,
    }))
}

fn preview_toml(
    label: &str,
    text: &str,
    limits: PreviewLimits,
) -> Result<Option<PreviewBody>, AllocFailure> using alloc: Alloc<'_> {
    // Borrow the parsed fields only for the duration of the document brand.
    // Only displayed cells need owned strings.
    let parsed = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::SHIPPED, alloc, |doc| {
        preview_map(
            label,
            doc.root(),
            limits,
            |item| item.is_table().then(|| {
                (item.len(), item.children().map(|child| (child.key(), child)))
            }),
            |item, width| format_toml_item(item, width),
        )
    });
    // An invalid manifest is still previewable as highlighted source.
    match parsed {
        Ok(body) => body,
        Err(error) => {
            if let blaze_toml::What::Memory(why) = error.what {
                return Err(why);
            }
            Ok(None)
        }
    }
}

fn format_toml_item(item: blaze_toml::Item<'_, '_, '_>, max_chars: usize) -> Result<String, AllocFailure> using alloc: Alloc<'_> {
    use blaze_toml::Kind;

    let value = match item.kind() {
        Kind::String => return display_cell(item.as_str().unwrap_or("<invalid TOML string>"), max_chars),
        Kind::Integer => formatted(|out| write!(out, "{}", item.as_integer().ok_or(fmt::Error)?)),
        Kind::Float => formatted(|out| write!(out, "{}", item.as_float().ok_or(fmt::Error)?)),
        Kind::Bool => String::try_from_str(match item.as_bool() {
            Some(true) => "true",
            Some(false) => "false",
            None => "<invalid TOML boolean>",
        }),
        Kind::Datetime => formatted(|out| write!(out, "{}", item.as_datetime().ok_or(fmt::Error)?)),
        Kind::Array => formatted(|out| write!(out, "[{} items]", item.len())),
        Kind::Table => {
            // TOML datetimes have the same textual representation as lowered data values.
            let field = |key: &str, prefix: &str| {
                let child = item.get(key)?;
                if let Some(text) = child.as_str() {
                    return Some(if prefix.is_empty() {
                        display_cell(text, max_chars)
                    } else {
                        display_path(text, max_chars)
                    });
                }
                child.as_datetime().map(|dt| formatted(|out| write!(out, "{prefix}{dt}")))
            };
            if let Some(text) = field("path", PATH_PREFIX).or_else(|| field("version", "")) {
                text
            } else if item.get("workspace").and_then(|child| child.as_bool()) == Some(true) {
                String::try_from_str("workspace")
            } else {
                formatted(|out| write!(out, "{{{} keys}}", item.len()))
            }
        }
    }?;
    let mut value = LinearGuard::new(value, |s| s.drop_with(alloc));
    clip_cell(&mut value, max_chars)?;
    Ok(LinearGuard::dismiss(value))
}

fn preview_json(
    label: &str,
    text: &str,
    limits: PreviewLimits,
) -> Result<Option<PreviewBody>, AllocFailure> using alloc: Alloc<'_> {
    let Ok(val) = blaze_json::read_in(text.as_bytes(), blaze_json::Limits::SHIPPED, alloc) else {
        return Ok(None);
    };
    preview_data_value(label, &val, limits)
}

fn preview_jsonl(
    text: &str,
    limits: PreviewLimits,
) -> Result<Option<PreviewTable>, AllocFailure> using alloc: Alloc<'_> {
    let mut headers = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
    let mut rows = LinearGuard::new(Vec::<Vec<String>>::new(), |v| {
        v.drop_with_fn(alloc, |row| row.drop_with_alloc_elems(alloc));
    });
    let mut total = 0usize;
    for line in text.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        let Ok(DataValue::Map(ref map)) =
            blaze_json::read_in(t.as_bytes(), blaze_json::Limits::SHIPPED, alloc)
        else {
            // Preserve the complete source when a line isn't a JSON object.
            return Ok(None);
        };
        total = total.saturating_add(1);
        if headers.is_empty() {
            for (k, _) in map.iter().take(limits.max_cols) {
                append_owned(&mut headers, String::try_from_str(k)?)?;
            }
        }
        if headers.is_empty() || map.len() < headers.len() {
            return Ok(None);
        }
        let visible = rows.len() < limits.max_rows;
        let mut row = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
        for h in headers.iter() {
            let Some(value) = map.get(h.as_str()) else { return Ok(None) };
            if visible {
                append_owned(&mut row, format_compact_value(value, limits.max_cell_chars)?)?;
            }
        }
        if visible {
            append_row(&mut rows, LinearGuard::dismiss(row))?;
        }
    }
    if headers.is_empty() || rows.is_empty() {
        return Ok(None);
    }
    let title = LinearGuard::new(String::try_from_str("JSONL")?, |s| s.drop_with(alloc));
    let subtitle = formatted(|out| write!(out, "{total} records"))?;
    Ok(Some(PreviewTable {
        title: LinearGuard::dismiss(title),
        subtitle,
        headers: LinearGuard::dismiss(headers),
        rows: LinearGuard::dismiss(rows),
        total_rows: total,
    }))
}

fn preview_data_value(
    label: &str,
    val: &DataValue<Alloc<'_>>,
    limits: PreviewLimits,
) -> Result<Option<PreviewBody>, AllocFailure> using alloc: Alloc<'_> {
    match val {
        DataValue::List(items) => {
            // Array of objects -> crisp tabular view!
            let Some(DataValue::Map(first_map)) = items.first() else { return Ok(None) };
            if !items.iter().all(|item| matches!(item, DataValue::Map(_))) {
                return Ok(None);
            }
            let mut headers = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
            for (k, _) in first_map.iter().take(limits.max_cols) {
                append_owned(&mut headers, String::try_from_str(k)?)?;
            }
            if headers.is_empty() {
                return Ok(None);
            }
            let mut rows = LinearGuard::new(Vec::<Vec<String>>::new(), |v| {
                v.drop_with_fn(alloc, |row| row.drop_with_alloc_elems(alloc));
            });
            for item in items.iter().take(limits.max_rows) {
                let DataValue::Map(m) = item else { return Ok(None) };
                let mut row = LinearGuard::new(Vec::<String>::try_with_capacity(headers.len().min(256))?, |v| {
                    v.drop_with_alloc_elems(alloc);
                });
                for h in headers.iter() {
                    let Some(value) = m.get(h.as_str()) else { return Ok(None) };
                    append_owned(&mut row, format_compact_value(value, limits.max_cell_chars)?)?;
                }
                append_row(&mut rows, LinearGuard::dismiss(row))?;
            }
            let title = LinearGuard::new(String::try_from_str(label)?, |s| s.drop_with(alloc));
            let subtitle = formatted(|out| write!(out, "{} rows", items.len()))?;
            Ok(Some(PreviewBody::Table(PreviewTable {
                title: LinearGuard::dismiss(title),
                subtitle,
                headers: LinearGuard::dismiss(headers),
                rows: LinearGuard::dismiss(rows),
                total_rows: items.len(),
            })))
        }
        DataValue::Map(_) => preview_map(
            label,
            val,
            limits,
            |value| {
                let DataValue::Map(map) = value else { return None };
                Some((map.len(), map.iter()))
            },
            |value, width| format_compact_value(value, width),
        ),
        DataValue::Null | DataValue::Bool(_) | DataValue::Int(_)
        | DataValue::Float(_) | DataValue::Text(_) | DataValue::Bytes(_) => Ok(None),
    }
}

// Both parsers expose borrowed entries in source order. Keep the layout and
// display limits independent of the representation of a field.
fn preview_map<'k, V: Copy, I: Iterator<Item = (&'k str, V)>>(
    label: &str,
    root: V,
    limits: PreviewLimits,
    fields: impl Fn(V) -> Option<(usize, I)>,
    compact: impl Fn(V, usize) -> Result<String, AllocFailure>,
) -> Result<Option<PreviewBody>, AllocFailure> using alloc: Alloc<'_> {
    let Some((count, entries)) = fields(root) else { return Ok(None) };
    let mut pairs = LinearGuard::new(Vec::<(String, String)>::new(), |v| v.drop_with_alloc_elems(alloc));
    let mut table = LinearGuard::new(None::<PreviewTable>, |t| t.drop_with(alloc));
    for (key, value) in entries {
        match (key, fields(value)) {
            ("package" | "project", Some((_, package))) => {
                for (name, field) in package.take(8) {
                    append_pair(&mut pairs, name, compact(field, limits.max_cell_chars)?)?;
                }
            }
            ("dependencies" | "dev-dependencies" | "nodes", Some((total_rows, deps)))
                if table.is_none() && limits.max_cols >= 2 =>
            {
                let title = LinearGuard::new(String::try_from_str(key)?, |s| s.drop_with(alloc));
                let subtitle = formatted(|out| write!(out, "{total_rows} entries"))?;
                let mut next = LinearGuard::new(PreviewTable {
                    title: LinearGuard::dismiss(title),
                    subtitle,
                    headers: Vec::new(),
                    rows: Vec::new(),
                    total_rows,
                }, |t| t.drop_with(alloc));
                let first = if key == "nodes" { "input" } else { "dependency" };
                append_owned(&mut next.headers, String::try_from_str(first)?)?;
                append_owned(&mut next.headers, String::try_from_str("spec")?)?;
                for (name, spec) in deps.take(limits.max_rows) {
                    let mut row = LinearGuard::new(Vec::<String>::try_with_capacity(2)?, |v| {
                        v.drop_with_alloc_elems(alloc);
                    });
                    append_owned(&mut row, display_cell(name, limits.max_cell_chars)?)?;
                    append_owned(&mut row, compact(spec, limits.max_cell_chars)?)?;
                    append_row(&mut next.rows, LinearGuard::dismiss(row))?;
                }
                replace_linear(&mut *table, Some(LinearGuard::dismiss(next))).drop_with(alloc);
            }
            (_, Some(_) | None) => {
                if pairs.len() < 16 {
                    append_pair(&mut pairs, key, compact(value, limits.max_cell_chars)?)?;
                }
            }
        }
    }
    if pairs.is_empty() && table.is_none() {
        return Ok(None);
    }
    let title = LinearGuard::new(String::try_from_str(label)?, |s| s.drop_with(alloc));
    let subtitle = formatted(|out| write!(out, "{count} fields"))?;
    Ok(Some(PreviewBody::KeyValues(PreviewKv {
        title: LinearGuard::dismiss(title),
        subtitle,
        pairs: LinearGuard::dismiss(pairs),
        table: LinearGuard::dismiss(table),
    })))
}

fn format_compact_value(val: &DataValue<Alloc<'_>>, max_chars: usize) -> Result<String, AllocFailure> using alloc: Alloc<'_> {
    let s = match val {
        DataValue::Null => String::try_from_str("null"),
        DataValue::Bool(b) => String::try_from_str(if *b { "true" } else { "false" }),
        DataValue::Int(n) => formatted(|out| write!(out, "{n}")),
        DataValue::Float(f) => formatted(|out| write!(out, "{f}")),
        DataValue::Text(t) => return display_cell(t.as_str(), max_chars),
        DataValue::Bytes(b) => formatted(|out| write!(out, "<{} bytes>", b.len())),
        DataValue::List(xs) => formatted(|out| write!(out, "[{} items]", xs.len())),
        DataValue::Map(m) => {
            if let Some(DataValue::Text(p)) = m.get("path") {
                display_path(p.as_str(), max_chars)
            } else if let Some(DataValue::Text(v)) = m.get("version") {
                return display_cell(v.as_str(), max_chars);
            } else if let Some(DataValue::Bool(true)) = m.get("workspace") {
                String::try_from_str("workspace")
            } else {
                formatted(|out| write!(out, "{{{} keys}}", m.len()))
            }
        }
    }?;
    let mut s = LinearGuard::new(s, |s| s.drop_with(alloc));
    clip_cell(&mut s, max_chars)?;
    Ok(LinearGuard::dismiss(s))
}

const PATH_PREFIX: &str = "path: ";

// Keep one extra character for clip_cell to distinguish exact fits from overflow,
// including when the width cuts through the prefix.
fn display_path(path: &str, max_chars: usize) -> Result<String, AllocFailure> using alloc: Alloc<'_> {
    let mut out = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
    for ch in PATH_PREFIX.chars().chain(path.chars()).take(max_chars.saturating_add(1)) {
        out.try_push(ch)?;
    }
    Ok(LinearGuard::dismiss(out))
}

fn display_cell(text: &str, max_chars: usize) -> Result<String, AllocFailure> using alloc: Alloc<'_> {
    if max_chars == 0 {
        return Ok(String::new());
    }
    let mut chars = text.char_indices();
    if let Some((end, _)) = chars.nth(max_chars.saturating_sub(1)) {
        if chars.next().is_some() {
            if let Some(prefix) = text.get(..end) {
                let mut s = LinearGuard::new(String::try_from_str(prefix)?, |s| s.drop_with(alloc));
                s.try_push('…')?;
                return Ok(LinearGuard::dismiss(s));
            }
        }
    }
    String::try_from_str(text)
}

fn clip_cell(s: &mut String, max_chars: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    if max_chars == 0 {
        s.truncate(0);
    } else if s.char_indices().nth(max_chars).is_some() {
        let end = s.char_indices().nth(max_chars.saturating_sub(1)).map_or(0, |(i, _)| i);
        s.truncate(end);
        s.try_push('…')?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
