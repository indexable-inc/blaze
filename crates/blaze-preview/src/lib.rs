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
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};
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

/// Bridge the context-free formatter to the current allocation capability.
fn formatted(write: impl FnOnce(&mut dyn fmt::Write) -> fmt::Result) -> String using alloc: Alloc<'_> {
    struct Sink<'s, 'a>(&'s mut String, Alloc<'a>);
    impl fmt::Write for Sink<'_, '_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            with alloc = self.1 { self.0.push_str(text) }
            Ok(())
        }
    }
    let mut out = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
    write(&mut Sink(&mut out, alloc)).expect("formatting into a growable preview string");
    LinearGuard::dismiss(out)
}

/// Build the richest structured preview for `(name, bytes, total_file_size)` in `alloc` (zero IO!).
pub fn build_preview(
    name: &str,
    bytes: &[u8],
    total_file_size: u64,
    limits: PreviewLimits,
) -> PreviewDoc using alloc: Alloc<'_> {
    let sniff = sniff_file(name, bytes);

    // 1. Binary formats: crisp structured summary card from `blaze-sniff`.
    if sniff.is_binary {
        let mut pairs = Vec::new();
        let kind_s = formatted(|out| sniff.format_label(out));
        pairs.push((String::from_str("format"), kind_s));
        if let Some((w, h)) = sniff.dims {
            let ds = formatted(|out| write!(out, "{w} × {h} px"));
            pairs.push((String::from_str("dimensions"), ds));
        }
        let sz = formatted(|out| write!(out, "{total_file_size} bytes"));
        pairs.push((String::from_str("size"), sz));
        return PreviewDoc {
            sniff,
            file_size: total_file_size,
            body: PreviewBody::Summary { pairs },
        };
    }

    let Ok(text) = core::str::from_utf8(bytes) else {
        let mut pairs = Vec::new();
        pairs.push((
            String::from_str("format"),
            String::from_str("Non-UTF-8 binary"),
        ));
        return PreviewDoc {
            sniff,
            file_size: total_file_size,
            body: PreviewBody::Summary { pairs },
        };
    };

    let truncated = (bytes.len() as u64) < total_file_size;

    // 2. Rendered Markdown (`README.md`, `AGENTS.md`, `*.md`) & standalone HTML (`*.html`, `*.htm`).
    if sniff.label == "Markdown" {
        let blocks = parse_markdown(text, limits.max_lines);
        return PreviewDoc {
            sniff,
            file_size: total_file_size,
            body: PreviewBody::Markdown { blocks, truncated },
        };
    }
    if sniff.label == "HTML" {
        let blocks = parse_html_document(text, ColorScheme::Dark, limits.max_lines);
        return PreviewDoc {
            sniff,
            file_size: total_file_size,
            body: PreviewBody::Markdown { blocks, truncated },
        };
    }

    // 3. Lockfiles (`uv.lock`, `Cargo.lock`, `blaze.lock`) -> crisp package table!
    if matches!(sniff.label, "Cargo lock" | "uv lock" | "Blaze lock")
        && let Some(tbl) = preview_lockfile_packages(sniff.label, text, limits)
    {
        return PreviewDoc {
            sniff,
            file_size: total_file_size,
            body: PreviewBody::Table(tbl),
        };
    }

    // 4. CSV / TSV -> crisp tabular preview!
    if matches!(sniff.label, "CSV" | "TSV") {
        let sep = if sniff.label == "TSV" { b'\t' } else { b',' };
        if let Some(tbl) = preview_delimited(sniff.label, text, sep, limits) {
            return PreviewDoc {
                sniff,
                file_size: total_file_size,
                body: PreviewBody::Table(tbl),
            };
        }
    }

    // 5. TOML manifests (`Cargo.toml`, `pyproject.toml`, `.clippy.toml`, `*.toml`) -> structured view!
    if matches!(
        sniff.label,
        "Cargo manifest" | "Python proj" | "TOML" | "Clippy config" | "Rustfmt config"
    ) && !truncated
        && let Some(body) = preview_toml(sniff.label, text, limits)
    {
        return PreviewDoc { sniff, file_size: total_file_size, body };
    }

    // 6. JSON / `package.json` / `flake.lock` -> structured table or key-value view!
    if matches!(sniff.label, "JSON" | "Node manifest" | "TS config" | "Nix lock")
        && !truncated
        && let Some(body) = preview_json(sniff.label, text, limits)
    {
        return PreviewDoc { sniff, file_size: total_file_size, body };
    }

    // 7. JSONL -> tabular rows if objects share keys!
    if sniff.label == "JSONL"
        && let Some(tbl) = preview_jsonl(text, limits)
    {
        return PreviewDoc {
            sniff,
            file_size: total_file_size,
            body: PreviewBody::Table(tbl),
        };
    }

    // 8. Syntax-highlighted code / config / text fallback!
    let lines = highlight_code(text, sniff.label, limits.max_lines);
    let more_lines = text.lines().nth(limits.max_lines).is_some();
    PreviewDoc {
        sniff,
        file_size: total_file_size,
        body: PreviewBody::Code {
            lang: if sniff.category == FileCategory::Text { "Plain text" } else { sniff.label },
            lines,
            truncated: truncated || more_lines,
        },
    }
}

/// Stream-scan `[[package]]` entries from `Cargo.lock` / `uv.lock` / `blaze.lock` (works even when
/// only a prefix of a huge lockfile was read!).
fn preview_lockfile_packages(
    label: &str,
    text: &str,
    limits: PreviewLimits,
) -> Option<PreviewTable> using alloc: Alloc<'_> {
    let mut rows: Vec<Vec<String>> = Vec::new();
    let mut in_pkg = false;
    let mut cur_name: Option<&str> = None;
    let mut cur_ver: Option<&str> = None;
    let mut cur_src: Option<&str> = None;
    let mut total = 0usize;

    let mut flush = |name: &mut Option<&str>,
                     ver: &mut Option<&str>,
                     src: &mut Option<&str>,
                     rows: &mut Vec<Vec<String>>| {
        if let Some(n) = name.take() {
            total += 1;
            if rows.len() < limits.max_rows {
                let mut row = Vec::with_capacity(3);
                row.push(String::from_str(n));
                row.push(String::from_str(ver.unwrap_or("—")));
                let src_short = short_source(src.unwrap_or("workspace"));
                row.push(String::from_str(src_short));
                rows.push(row);
            }
        }
        *ver = None;
        *src = None;
    };

    for raw in text.lines() {
        let line = raw.trim();
        if line == "[[package]]" || line == "[[crate]]" {
            if in_pkg {
                flush(&mut cur_name, &mut cur_ver, &mut cur_src, &mut rows);
            }
            in_pkg = true;
            continue;
        }
        if !in_pkg {
            continue;
        }
        if line.starts_with('[') && !line.starts_with("[[package]]") {
            flush(&mut cur_name, &mut cur_ver, &mut cur_src, &mut rows);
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
    if in_pkg {
        flush(&mut cur_name, &mut cur_ver, &mut cur_src, &mut rows);
    }

    if rows.is_empty() {
        rows.drop_with_fn(alloc, |row| row.drop_with_alloc_elems(alloc));
        return None;
    }

    let mut headers = Vec::with_capacity(3);
    headers.push(String::from_str("package"));
    headers.push(String::from_str("version"));
    headers.push(String::from_str("source"));
    let sub = formatted(|out| write!(out, "{total} packages"));
    Some(PreviewTable {
        title: String::from_str(label),
        subtitle: sub,
        headers,
        rows,
        total_rows: total,
    })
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
    let end = rest.find('"')?;
    Some(&rest[..end])
}

fn preview_delimited(
    label: &str,
    text: &str,
    sep: u8,
    limits: PreviewLimits,
) -> Option<PreviewTable> using alloc: Alloc<'_> {
    let mut lines = text.lines().filter(|l| !l.trim().is_empty());
    let first = lines.next()?;
    let mut headers = Vec::new();
    for col in first.split(sep as char).take(limits.max_cols) {
        headers.push(String::from_str(col.trim().trim_matches('"')));
    }
    if headers.len() < 2 {
        headers.drop_with_alloc_elems(alloc);
        return None;
    }
    let ncols = headers.len();
    let mut rows = Vec::new();
    let mut total = 0usize;
    for line in lines {
        total += 1;
        if rows.len() < limits.max_rows {
            let mut row = Vec::with_capacity(ncols);
            for cell in line.split(sep as char).take(ncols) {
                row.push(String::from_str(cell.trim().trim_matches('"')));
            }
            while row.len() < ncols {
                row.push(String::new());
            }
            rows.push(row);
        }
    }
    let sub = formatted(|out| write!(out, "{total} rows · {ncols} cols"));
    Some(PreviewTable {
        title: String::from_str(label),
        subtitle: sub,
        headers,
        rows,
        total_rows: total,
    })
}

fn preview_toml(
    label: &str,
    text: &str,
    limits: PreviewLimits,
) -> Option<PreviewBody> using alloc: Alloc<'_> {
    let val = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::SHIPPED, alloc, |doc| doc.to_value_in(alloc)).ok()?;
    preview_data_value(label, &val, limits)
}

fn preview_json(
    label: &str,
    text: &str,
    limits: PreviewLimits,
) -> Option<PreviewBody> using alloc: Alloc<'_> {
    let val = blaze_json::read_in(text.as_bytes(), blaze_json::Limits::SHIPPED, alloc).ok()?;
    preview_data_value(label, &val, limits)
}

fn preview_jsonl(
    text: &str,
    limits: PreviewLimits,
) -> Option<PreviewTable> using alloc: Alloc<'_> {
    let mut headers: Vec<String> = Vec::new();
    let mut rows: Vec<Vec<String>> = Vec::new();
    let mut total = 0usize;
    for line in text.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        let Ok(DataValue::Map(ref map)) =
            blaze_json::read_in(t.as_bytes(), blaze_json::Limits::SHIPPED, alloc)
        else {
            continue;
        };
        total += 1;
        if headers.is_empty() {
            for (k, _) in map.iter().take(limits.max_cols) {
                headers.push(String::from_str(k));
            }
        }
        if rows.len() < limits.max_rows && !headers.is_empty() {
            let mut row = Vec::with_capacity(headers.len());
            for h in headers.iter() {
                let cell = match map.get(h.as_str()) {
                    Some(v) => format_compact_value(v, limits.max_cell_chars),
                    None => String::from_str("—"),
                };
                row.push(cell);
            }
            rows.push(row);
        }
    }
    if headers.is_empty() || rows.is_empty() {
        headers.drop_with_alloc_elems(alloc);
        rows.drop_with_fn(alloc, |row| row.drop_with_alloc_elems(alloc));
        return None;
    }
    let sub = formatted(|out| write!(out, "{total} records"));
    Some(PreviewTable {
        title: String::from_str("JSONL"),
        subtitle: sub,
        headers,
        rows,
        total_rows: total,
    })
}

fn preview_data_value(
    label: &str,
    val: &DataValue<Alloc<'_>>,
    limits: PreviewLimits,
) -> Option<PreviewBody> using alloc: Alloc<'_> {
    match val {
        DataValue::List(items) => {
            // Array of objects -> crisp tabular view!
            let first_map = match items.first()? {
                DataValue::Map(m) => m,
                _ => return None,
            };
            let mut headers = Vec::new();
            for (k, _) in first_map.iter().take(limits.max_cols) {
                headers.push(String::from_str(k));
            }
            if headers.is_empty() {
                headers.drop_with_alloc_elems(alloc);
                return None;
            }
            let mut rows = Vec::new();
            for item in items.iter().take(limits.max_rows) {
                if let DataValue::Map(m) = item {
                    let mut row = Vec::with_capacity(headers.len());
                    for h in headers.iter() {
                        let cell = match m.get(h.as_str()) {
                            Some(v) => format_compact_value(v, limits.max_cell_chars),
                            None => String::from_str("—"),
                        };
                        row.push(cell);
                    }
                    rows.push(row);
                }
            }
            let sub = formatted(|out| write!(out, "{} rows", items.len()));
            Some(PreviewBody::Table(PreviewTable {
                title: String::from_str(label),
                subtitle: sub,
                headers,
                rows,
                total_rows: items.len(),
            }))
        }
        DataValue::Map(map) => {
            let mut pairs: Vec<(String, String)> = Vec::new();
            let mut table: Option<PreviewTable> = None;

            // Special-case `Cargo.toml` (`[package]` + `[dependencies]`) & `flake.lock` (`nodes`)!
            for (k, v) in map.iter() {
                match (k, v) {
                    ("package" | "project", DataValue::Map(pkg)) => {
                        for (pk, pv) in pkg.iter().take(8) {
                            pairs.push((
                                String::from_str(pk),
                                format_compact_value(pv, limits.max_cell_chars),
                            ));
                        }
                    }
                    ("dependencies" | "dev-dependencies" | "nodes", DataValue::Map(deps))
                        if table.is_none() =>
                    {
                        let mut headers = Vec::with_capacity(2);
                        headers.push(String::from_str(if k == "nodes" { "input" } else { "dependency" }));
                        headers.push(String::from_str("spec"));
                        let mut rows = Vec::new();
                        for (dk, dv) in deps.iter().take(limits.max_rows) {
                            let mut row = Vec::with_capacity(2);
                            row.push(String::from_str(dk));
                            row.push(format_compact_value(dv, limits.max_cell_chars));
                            rows.push(row);
                        }
                        let sub = formatted(|out| write!(out, "{} entries", deps.len()));
                        let next = PreviewTable {
                            title: String::from_str(k),
                            subtitle: sub,
                            headers,
                            rows,
                            total_rows: deps.len(),
                        };
                        replace_linear(&mut table, Some(next)).drop_with(alloc);
                    }
                    _ => {
                        if pairs.len() < 16 {
                            pairs.push((
                                String::from_str(k),
                                format_compact_value(v, limits.max_cell_chars),
                            ));
                        }
                    }
                }
            }
            if pairs.is_empty() && table.is_none() {
                pairs.drop_with_alloc_elems(alloc);
                table.drop_with(alloc);
                return None;
            }
            let sub = formatted(|out| write!(out, "{} fields", map.len()));
            Some(PreviewBody::KeyValues(PreviewKv {
                title: String::from_str(label),
                subtitle: sub,
                pairs,
                table,
            }))
        }
        _ => None,
    }
}

fn format_compact_value(val: &DataValue<Alloc<'_>>, max_chars: usize) -> String using alloc: Alloc<'_> {
    let mut s = match val {
        DataValue::Null => String::from_str("null"),
        DataValue::Bool(b) => String::from_str(if *b { "true" } else { "false" }),
        DataValue::Int(n) => formatted(|out| write!(out, "{}", n.as_i64().unwrap_or(0))),
        DataValue::Float(f) => formatted(|out| write!(out, "{f}")),
        DataValue::Text(t) => String::from_str(t.as_str()),
        DataValue::Bytes(b) => formatted(|out| write!(out, "<{} bytes>", b.len())),
        DataValue::List(xs) => formatted(|out| write!(out, "[{} items]", xs.len())),
        DataValue::Map(m) => {
            if let Some(DataValue::Text(p)) = m.get("path") {
                formatted(|out| write!(out, "path: {}", p.as_str()))
            } else if let Some(DataValue::Text(v)) = m.get("version") {
                String::from_str(v.as_str())
            } else if let Some(DataValue::Bool(true)) = m.get("workspace") {
                String::from_str("workspace")
            } else {
                formatted(|out| write!(out, "{{{} keys}}", m.len()))
            }
        }
    };
    if s.chars().count() > max_chars {
        let end = s.char_indices().nth(max_chars.saturating_sub(1)).map_or(0, |(i, _)| i);
        s.truncate(end);
        s.push('…');
    }
    s
}

#[cfg(test)]
mod tests;
