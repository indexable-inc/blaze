//! Pure `#![no_std]` unified Markdown + embedded HTML renderer model for `blaze-preview`:
//! parses GFM headings, soft-wrapped paragraphs, bullet/numbered lists, GFM pipe tables,
//! syntax-highlighted fenced code blocks, blockquotes, horizontal rules, images, inline
//! **bold**, *italic*, ~~strike~~, `` `code` ``, `<kbd>`, links, AND delegates embedded HTML
//! blocks/elements (`<picture>` dark/light selection, `<p align="center">`, `<h3 align="center">`,
//! `<code>`, `<a href="...">`, `<br>`, `<table>`, `<details>`, HTML comments & entities) to
//! `blaze-html` for direct GPU rendering.

use blaze_html::{
    ColorScheme, HtmlLimits, InlineStyle, RenderBlock, RenderSpan, RenderTable, TextAlign,
    decode_entities, render_html, safe_href,
};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, Refused};

use crate::append_owned;
use crate::highlight::{CodeLine, highlight_code};

/// Inline text style inside a rendered Markdown/HTML paragraph, heading, list item, or table cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MdStyle {
    Plain,
    Bold,
    Italic,
    BoldItalic,
    Code,
    Kbd,
    Strike,
    Link,
}

#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct MdSpan {
    pub text: String,
    pub style: MdStyle,
    pub href: Option<String>,
}

/// Structured GFM or HTML table inside a rendered document.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct MdTable {
    pub headers: Vec<Vec<MdSpan>>,
    pub alignments: Vec<TextAlign>,
    pub rows: Vec<Vec<Vec<MdSpan>>>,
}

/// GitHub-style callout alert kind (`> [!NOTE]`, `> [!TIP]`, `> [!IMPORTANT]`, `> [!WARNING]`, `> [!CAUTION]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MdAlertKind {
    Note,
    Tip,
    Important,
    Warning,
    Caution,
}

impl MdAlertKind {
    /// Human-readable title label shown above the alert body.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Note => "Note",
            Self::Tip => "Tip",
            Self::Important => "Important",
            Self::Warning => "Warning",
            Self::Caution => "Caution",
        }
    }
}

/// One visual block in a rendered Markdown / HTML document.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum MdBlock {
    Heading {
        level: u8,
        align: TextAlign,
        spans: Vec<MdSpan>,
    },
    Paragraph {
        align: TextAlign,
        spans: Vec<MdSpan>,
    },
    Image {
        src: String,
        alt: String,
        width: Option<u32>,
        height: Option<u32>,
        align: TextAlign,
    },
    Bullet {
        indent: u8,
        marker: String,
        spans: Vec<MdSpan>,
    },
    Quote {
        spans: Vec<MdSpan>,
    },
    Alert {
        kind: MdAlertKind,
        spans: Vec<MdSpan>,
    },
    CodeFence {
        lang: String,
        lines: Vec<CodeLine>,
    },
    Table(MdTable),
    Details {
        summary: Vec<MdSpan>,
        open: bool,
    },
    Rule,
    Blank,
}

impl<'a> DropWith<Alloc<'a>> for MdSpan {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { text, href, .. } = self;
        text.drop_with(alloc);
        href.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for MdTable {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { headers, alignments, rows } = self;
        headers.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc));
        alignments.drop_with(alloc);
        rows.drop_with_fn(alloc, |row| {
            row.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc));
        });
    }
}

impl<'a> DropWith<Alloc<'a>> for MdBlock {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Heading { spans, .. }
            | Self::Paragraph { spans, .. }
            | Self::Quote { spans }
            | Self::Alert { spans, .. }
            | Self::Details { summary: spans, .. } => spans.drop_with_alloc_elems(alloc),
            Self::Image { src, alt, .. } => (src, alt).drop_with(alloc),
            Self::Bullet { marker, spans, .. } => {
                marker.drop_with(alloc);
                spans.drop_with_alloc_elems(alloc);
            }
            Self::CodeFence { lang, lines } => {
                lang.drop_with(alloc);
                lines.drop_with_alloc_elems(alloc);
            }
            Self::Table(table) => table.drop_with(alloc),
            Self::Rule | Self::Blank => {}
        }
    }
}

/// Parse standalone HTML into unified [`MdBlock`]s (with syntax-highlighted `<pre><code>`).
/// On allocation failure, the error owns all preceding blocks.
pub fn parse_html_document(
    src: &str,
    scheme: ColorScheme,
    max_blocks: usize,
) -> Result<Vec<MdBlock>, Refused<Vec<MdBlock>>> using alloc: Alloc<'_> {
    let raw = match render_html(src, scheme, HtmlLimits::SHIPPED, max_blocks) {
        Ok(raw) => raw,
        Err(why) => return Err(Refused { value: Vec::new(), why }),
    };
    let mut out = LinearGuard::new(Vec::<MdBlock>::new(), |v| v.drop_with_alloc_elems(alloc));
    if let Err(why) = lower_html_blocks(raw, &mut out, max_blocks) {
        return Err(Refused { value: LinearGuard::dismiss(out), why });
    }
    Ok(LinearGuard::dismiss(out))
}

/// Parse up to `max_blocks` rendered Markdown + embedded HTML blocks from `src` into `alloc`.
/// Allocation errors carry the complete prefix, as in [`parse_markdown_with_scheme`].
pub fn parse_markdown(src: &str, max_blocks: usize) -> Result<Vec<MdBlock>, Refused<Vec<MdBlock>>>
    using alloc: Alloc<'_>
{
    parse_markdown_with_scheme(src, ColorScheme::Dark, max_blocks)
}

/// Parse Markdown with explicit [`ColorScheme`] for embedded `<picture>` dark/light selection.
/// On allocation failure, the error owns all preceding blocks.
/// Release either vector via `drop_with_alloc_elems` with the same allocator.
pub fn parse_markdown_with_scheme(
    src: &str,
    scheme: ColorScheme,
    max_blocks: usize,
) -> Result<Vec<MdBlock>, Refused<Vec<MdBlock>>> using alloc: Alloc<'_> {
    let mut blocks = LinearGuard::new(Vec::<MdBlock>::new(), |v| v.drop_with_alloc_elems(alloc));
    match parse_blocks(src, scheme, max_blocks, &mut blocks) {
        Ok(()) => Ok(LinearGuard::dismiss(blocks)),
        Err(why) => Err(Refused { value: LinearGuard::dismiss(blocks), why }),
    }
}

fn parse_blocks(
    src: &str,
    scheme: ColorScheme,
    max_blocks: usize,
    blocks: &mut Vec<MdBlock>,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    let mut cleaned = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
    let text = if src.contains("<!--") {
        strip_html_comments(src, &mut cleaned)?;
        cleaned.as_str()
    } else {
        src
    };
    let mut raw_lines = LinearGuard::new(Vec::<&str>::new(), |v| v.drop_with(alloc));
    for l in text.lines() {
        raw_lines.try_push(l).map_err(|e| e.why)?;
    }

    let total = raw_lines.len();
    let mut idx = 0usize;

    // Skip YAML front matter (`---` at very start of document).
    if raw_lines.first().map_or(false, |l| l.trim() == "---") {
        let mut fm_end = None;
        let mut j = 1usize;
        while j < total {
            let t = raw_lines.get(j).copied().unwrap_or("").trim();
            if t == "---" || t == "..." {
                fm_end = Some(j.saturating_add(1));
                break;
            }
            j = j.saturating_add(1);
        }
        if let Some(after) = fm_end {
            idx = after;
        }
    }

    while idx < total && blocks.len() < max_blocks {
        let raw = raw_lines.get(idx).copied().unwrap_or("");
        let trimmed = raw.trim();

        if trimmed.is_empty() {
            if !matches!(blocks.last(), None | Some(MdBlock::Blank)) {
                append_owned(blocks, MdBlock::Blank)?;
            }
            idx = idx.saturating_add(1);
            continue;
        }

        // 1. Fenced code block (` ```lang ... ``` `)
        if let Some(rest) = trimmed.strip_prefix("```") {
            let lang_label = normalize_code_lang(rest.trim());
            let mut body = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
            let mut count = 0usize;
            idx = idx.saturating_add(1);
            while idx < total {
                let code_line = raw_lines.get(idx).copied().unwrap_or("");
                idx = idx.saturating_add(1);
                if code_line.trim().starts_with("```") {
                    break;
                }
                if count < 48 {
                    if count > 0 {
                        body.try_push('\n')?;
                    }
                    body.try_push_str(code_line)?;
                    count = count.saturating_add(1);
                }
            }
            push_code_fence(blocks, lang_label, body.as_str())?;
            continue;
        }

        // 2. Embedded HTML block (`<p ...>`, `<picture>`, `<h3 align="center">`, `<table>`, etc.)
        if let Some(open_tag) = starts_html_block(trimmed) {
            let mut html_chunk = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
            let mut depth: i32 = 0;
            let mut first = true;
            while idx < total {
                let line = raw_lines.get(idx).copied().unwrap_or("");
                let lt = line.trim();
                if !first && lt.is_empty() && depth <= 0 {
                    break;
                }
                if !first {
                    html_chunk.try_push('\n')?;
                }
                html_chunk.try_push_str(line)?;
                depth = depth.saturating_add(tag_balance_delta(lt, open_tag));
                idx = idx.saturating_add(1);
                first = false;
                // Void/self-closing single-line tags (`<img ...>`, `<hr>`) or balanced block end immediately.
                if is_void_block_tag(open_tag)
                    || (depth <= 0 && find_closing_tag(lt, open_tag).is_some())
                {
                    break;
                }
            }
            let rem = max_blocks.saturating_sub(blocks.len());
            let rendered = render_html(html_chunk.as_str(), scheme, HtmlLimits::SHIPPED, rem)?;
            lower_html_blocks(rendered, blocks, max_blocks)?;
            continue;
        }

        // 3. Horizontal rule (`---`, `***`, `___`)
        if is_horizontal_rule(trimmed) {
            append_owned(blocks, MdBlock::Rule)?;
            idx = idx.saturating_add(1);
            continue;
        }

        // 4. ATX Heading (`#`..`######`)
        let hashes = trimmed.bytes().take_while(|&b| b == b'#').count();
        if (1..=6).contains(&hashes)
            && trimmed.as_bytes().get(hashes) == Some(&b' ')
        {
            let content = trimmed
                .get(hashes.saturating_add(1)..)
                .unwrap_or("")
                .trim()
                .trim_end_matches('#')
                .trim();
            append_owned(blocks, MdBlock::Heading {
                level: u8::try_from(hashes).unwrap_or(1),
                align: TextAlign::Left,
                spans: parse_inline(content)?,
            })?;
            idx = idx.saturating_add(1);
            continue;
        }

        // 5. GFM Pipe Table (`| H1 | H2 |` followed by `|---|---:|`)
        if let Some((header_cells, aligns)) = table_header(trimmed, raw_lines.get(idx.saturating_add(1)).copied())? {
            let aligns = LinearGuard::new(aligns, |v| v.drop_with(alloc));
            let headers = parse_pipe_row(header_cells)?;
            let mut table = LinearGuard::new(
                MdTable { headers, alignments: LinearGuard::dismiss(aligns), rows: Vec::new() },
                |t| t.drop_with(alloc),
            );
            idx = idx.saturating_add(2);
            while idx < total && table.rows.len() < 64 {
                let row_line = raw_lines.get(idx).copied().unwrap_or("").trim();
                if row_line.is_empty() || !row_line.contains('|') {
                    break;
                }
                let cells = parse_pipe_row(split_pipe_row(row_line)?)?;
                table.push_row(cells)?;
                idx = idx.saturating_add(1);
            }
            append_owned(blocks, MdBlock::Table(LinearGuard::dismiss(table)))?;
            continue;
        }

        // 6. Standalone Markdown image (`![alt](src)`)
        if let Some((alt, img_src)) = parse_standalone_md_image(trimmed) {
            let url = if preview_destination(img_src) { img_src } else { "#" };
            let src = LinearGuard::new(String::try_from_str(url)?, |s| s.drop_with(alloc));
            let alt = String::try_from_str(alt)?;
            append_owned(blocks, MdBlock::Image {
                src: LinearGuard::dismiss(src),
                alt,
                width: None,
                height: None,
                align: TextAlign::Left,
            })?;
            idx = idx.saturating_add(1);
            continue;
        }

        // 7. Blockquote (`> ...`) & GitHub callout alerts (`> [!NOTE]`, `> [!WARNING]`, ...)
        if let Some(first_rest) = trimmed.strip_prefix('>') {
            let first_trimmed = first_rest.trim_start();
            let (alert_kind, first_body) = match parse_github_alert_tag(first_trimmed) {
                Some((kind, rem)) => (Some(kind), rem),
                None => (None, first_trimmed),
            };
            let mut joined = LinearGuard::new(String::try_from_str(first_body)?, |s| s.drop_with(alloc));
            idx = idx.saturating_add(1);
            while idx < total {
                let nxt = raw_lines.get(idx).copied().unwrap_or("").trim();
                if let Some(rest) = nxt.strip_prefix('>') {
                    let rt = rest.trim_start();
                    if rt.is_empty() {
                        break;
                    }
                    if !joined.is_empty() {
                        joined.try_push(' ')?;
                    }
                    joined.try_push_str(rt)?;
                    idx = idx.saturating_add(1);
                } else {
                    break;
                }
            }
            let spans = parse_inline(joined.as_str())?;

            if let Some(kind) = alert_kind {
                append_owned(blocks, MdBlock::Alert { kind, spans })?;
            } else {
                append_owned(blocks, MdBlock::Quote { spans })?;
            }
            continue;
        }

        // 8. Unordered bullet (`- `, `* `, `+ `) and GFM task list checkboxes (`- [x] `, `- [ ] `)
        let leading_spaces = raw.bytes().take_while(|&b| b == b' ').count();
        if let Some(rest) = trimmed
            .strip_prefix("- ")
            .or_else(|| trimmed.strip_prefix("* "))
            .or_else(|| trimmed.strip_prefix("+ "))
        {
            let rest_t = rest.trim_start();
            let (marker_str, initial_text) = if let Some(after) =
                rest_t.strip_prefix("[x] ").or_else(|| rest_t.strip_prefix("[X] "))
            {
                ("☑", after.trim())
            } else if let Some(after) = rest_t.strip_prefix("[ ] ") {
                ("☐", after.trim())
            } else {
                ("•", rest_t.trim())
            };
            let mut body = LinearGuard::new(String::try_from_str(initial_text)?, |s| s.drop_with(alloc));
            idx = idx.saturating_add(1);
            while idx < total {
                let nxt_raw = raw_lines.get(idx).copied().unwrap_or("");
                let nxt = nxt_raw.trim();
                if nxt.is_empty() || starts_any_block(nxt) {
                    break;
                }
                // Continuation line of list item
                if !body.is_empty() {
                    body.try_push(' ')?;
                }
                body.try_push_str(nxt)?;
                idx = idx.saturating_add(1);
            }
            let indent = u8::try_from((leading_spaces / 2).min(4)).unwrap_or(0);
            let marker = LinearGuard::new(String::try_from_str(marker_str)?, |s| s.drop_with(alloc));
            let spans = parse_inline(body.as_str())?;
            append_owned(blocks, MdBlock::Bullet { indent, marker: LinearGuard::dismiss(marker), spans })?;
            continue;
        }

        // 9. Ordered list (`1. `, `2. `) with wrapped continuation lines
        let digits = trimmed.bytes().take_while(u8::is_ascii_digit).count();
        if digits > 0
            && digits <= 3
            && trimmed.get(digits..).map_or(false, |r| r.starts_with(". "))
        {
            let marker = trimmed.get(..=digits).unwrap_or("1.");
            let rest = trimmed.get(digits.saturating_add(2)..).unwrap_or("").trim();
            let mut body = LinearGuard::new(String::try_from_str(rest)?, |s| s.drop_with(alloc));
            idx = idx.saturating_add(1);
            while idx < total {
                let nxt = raw_lines.get(idx).copied().unwrap_or("").trim();
                if nxt.is_empty() || starts_any_block(nxt) {
                    break;
                }
                if !body.is_empty() {
                    body.try_push(' ')?;
                }
                body.try_push_str(nxt)?;
                idx = idx.saturating_add(1);
            }
            let indent = u8::try_from((leading_spaces / 2).min(4)).unwrap_or(0);
            let marker = LinearGuard::new(String::try_from_str(marker)?, |s| s.drop_with(alloc));
            let spans = parse_inline(body.as_str())?;
            append_owned(blocks, MdBlock::Bullet { indent, marker: LinearGuard::dismiss(marker), spans })?;
            continue;
        }

        // 10. Soft-wrapped paragraph (join consecutive prose lines cleanly, splitting on `<br>`).
        let mut para = LinearGuard::new(String::try_from_str(trimmed)?, |s| s.drop_with(alloc));
        idx = idx.saturating_add(1);
        while idx < total {
            let nxt = raw_lines.get(idx).copied().unwrap_or("").trim();
            if nxt.is_empty() || starts_any_block(nxt) {
                break;
            }
            // Don't swallow a GFM pipe table starting on the next line.
            if let Some((header_cells, alignments)) = table_header(nxt, raw_lines.get(idx.saturating_add(1)).copied())? {
                header_cells.free();
                alignments.free();
                break;
            }
            if !para.is_empty() {
                para.try_push(' ')?;
            }
            para.try_push_str(nxt)?;
            idx = idx.saturating_add(1);
        }
        emit_paragraph_with_breaks(blocks, para.as_str(), TextAlign::Left, max_blocks)?;
    }

    Ok(())
}

fn emit_paragraph_with_breaks(
    blocks: &mut Vec<MdBlock>,
    text: &str,
    align: TextAlign,
    max_blocks: usize,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    // Split on inline `<br>`, `<br/>`, `<br />` (case-insensitive).
    let mut start = 0usize;
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len && blocks.len() < max_blocks {
        if let Some(br_len) = match_br_tag(text, i) {
            let seg = text.get(start..i).unwrap_or("").trim();
            if !seg.is_empty() {
                append_owned(blocks, MdBlock::Paragraph { align, spans: parse_inline(seg)? })?;
            }
            i = i.saturating_add(br_len);
            start = i;
            continue;
        }
        i = i.saturating_add(1);
    }
    if blocks.len() < max_blocks {
        let seg = text.get(start..).unwrap_or("").trim();
        if !seg.is_empty() {
            append_owned(blocks, MdBlock::Paragraph { align, spans: parse_inline(seg)? })?;
        }
    }
    Ok(())
}

fn match_br_tag(text: &str, at: usize) -> Option<usize> {
    let rest = text.get(at..)?;
    if !rest.starts_with('<') {
        return None;
    }
    let after = rest.get(1..)?;
    if after.len() < 3 || !after.get(..2)?.eq_ignore_ascii_case("br") {
        return None;
    }
    let tail = after.get(2..)?;
    let mut k = 0usize;
    let tb = tail.as_bytes();
    while tb.get(k).copied().map_or(false, |b| b.is_ascii_whitespace()) {
        k = k.saturating_add(1);
    }
    if tb.get(k).copied() == Some(b'/') {
        k = k.saturating_add(1);
    }
    if tb.get(k).copied() == Some(b'>') {
        return Some(k.saturating_add(4));
    }
    None
}

fn strip_html_comments(src: &str, out: &mut String) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    let mut rest = src;
    while let Some(pos) = rest.find("<!--") {
        if let Some(before) = rest.get(..pos) {
            out.try_push_str(before)?;
        }
        let after = rest.get(pos.saturating_add(4)..).unwrap_or("");
        if let Some(end) = after.find("-->") {
            rest = after.get(end.saturating_add(3)..).unwrap_or("");
        } else {
            rest = "";
            break;
        }
    }
    out.try_push_str(rest)
}

// The drain visits owners in reverse. Exchange disjoint pairs without passing
// linear elements to the generic slice reverse method.
fn reverse_owners<T>(#[blaze::consumes] mut items: &mut [T]) {
    while let [first, middle @ .., last] = items {
        blaze_own::swap_linear(first, last);
        items = middle;
    }
}

fn push_code_fence(
    out: &mut Vec<MdBlock>,
    label: &str,
    code: &str,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    let lang = LinearGuard::new(String::try_from_str(label)?, |s| s.drop_with(alloc));
    let lines = match highlight_code(code, label, 48) {
        Ok(lines) => lines,
        Err(Refused { value, why }) => {
            value.drop_with_alloc_elems(alloc);
            return Err(why);
        }
    };
    append_owned(out, MdBlock::CodeFence { lang: LinearGuard::dismiss(lang), lines })
}

fn lower_html_blocks(
    #[blaze::consumes] raw: Vec<RenderBlock>,
    out: &mut Vec<MdBlock>,
    max_blocks: usize,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    // Each materialized input block produces at most one output block.
    let additional = raw.len().min(max_blocks.saturating_sub(out.len()));
    let mut raw = LinearGuard::new(raw, |v| v.drop_with_alloc_elems(alloc));
    out.try_reserve(additional)?;
    reverse_owners(raw.as_mut_slice());
    while out.len() < max_blocks {
        let Some(blk) = raw.pop() else { break };
        let block = match blk {
            RenderBlock::Heading { level, align, spans } => {
                MdBlock::Heading { level, align, spans: lower_spans(spans)? }
            }
            RenderBlock::Paragraph { align, spans } => {
                MdBlock::Paragraph { align, spans: lower_spans(spans)? }
            }
            RenderBlock::Image { src, alt, width, height, align } => {
                let alt = LinearGuard::new(alt, |s| s.drop_with(alloc));
                let src = if preview_destination(src.as_str()) {
                    src
                } else {
                    src.free();
                    String::try_from_str("#")?
                };
                MdBlock::Image { src, alt: LinearGuard::dismiss(alt), width, height, align }
            }
            RenderBlock::Bullet { indent, marker, spans } => {
                let marker = LinearGuard::new(marker, |s| s.drop_with(alloc));
                let spans = lower_spans(spans)?;
                MdBlock::Bullet { indent, marker: LinearGuard::dismiss(marker), spans }
            }
            RenderBlock::Quote { spans } => {
                MdBlock::Quote { spans: lower_spans(spans)? }
            }
            RenderBlock::CodeFence { lang, code } => {
                let lang = LinearGuard::new(lang, |s| s.drop_with(alloc));
                let code = LinearGuard::new(code, |s| s.drop_with(alloc));
                push_code_fence(out, normalize_code_lang(lang.as_str()), code.as_str())?;
                continue;
            }
            RenderBlock::Table(tbl) => {
                MdBlock::Table(lower_table(tbl)?)
            }
            RenderBlock::Details { summary, open } => {
                MdBlock::Details { summary: lower_spans(summary)?, open }
            }
            RenderBlock::Rule => MdBlock::Rule,
            RenderBlock::Blank => MdBlock::Blank,
        };
        append_owned(out, block)?;
    }
    Ok(())
}

fn lower_style(s: InlineStyle) -> MdStyle {
    if s.kbd {
        MdStyle::Kbd
    } else if s.code {
        MdStyle::Code
    } else if s.link {
        MdStyle::Link
    } else if s.strike {
        MdStyle::Strike
    } else if s.bold && s.italic {
        MdStyle::BoldItalic
    } else if s.bold {
        MdStyle::Bold
    } else if s.italic {
        MdStyle::Italic
    } else {
        MdStyle::Plain
    }
}

// Draining from the back keeps the unprocessed prefix under its original
// guard. Reverse the completed output once to restore document order.
fn lower_spans(
    #[blaze::consumes] raw: Vec<RenderSpan>,
) -> Result<Vec<MdSpan>, AllocFailure> using alloc: Alloc<'_> {
    let mut raw = LinearGuard::new(raw, |v| v.drop_with_alloc_elems(alloc));
    let mut out = LinearGuard::new(Vec::<MdSpan>::new(), |v| v.drop_with_alloc_elems(alloc));
    out.try_reserve(raw.len())?;
    while let Some(RenderSpan { text, style, href }) = raw.pop() {
        let href = if href.as_deref().map_or(false, |url| !preview_destination(url)) {
            href.drop_with(alloc);
            None
        } else {
            href
        };
        let span = MdSpan { text, style: lower_style(style), href };
        append_owned(&mut out, span)?;
    }
    reverse_owners(out.as_mut_slice());
    Ok(LinearGuard::dismiss(out))
}

fn lower_cells(
    #[blaze::consumes] cells: Vec<Vec<RenderSpan>>,
) -> Result<Vec<Vec<MdSpan>>, AllocFailure> using alloc: Alloc<'_> {
    let mut cells = LinearGuard::new(cells, |v| {
        v.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc));
    });
    let mut row = LinearGuard::new(Vec::<Vec<MdSpan>>::new(), |v| {
        v.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc));
    });
    row.try_reserve(cells.len())?;
    while let Some(cell) = cells.pop() {
        if let Err(Refused { value, why }) = row.try_push(lower_spans(cell)?) {
            value.drop_with_alloc_elems(alloc);
            return Err(why);
        }
    }
    reverse_owners(row.as_mut_slice());
    Ok(LinearGuard::dismiss(row))
}

fn lower_table(#[blaze::consumes] raw: RenderTable) -> Result<MdTable, AllocFailure>
    using alloc: Alloc<'_>
{
    let mut raw = LinearGuard::new(raw, |t| t.drop_with(alloc));
    let headers = lower_cells(blaze_own::replace_linear(&mut raw.headers, Vec::new()))?;
    let alignments = blaze_own::replace_linear(&mut raw.alignments, Vec::new());
    let mut table = LinearGuard::new(
        MdTable { headers, alignments, rows: Vec::new() },
        |t| t.drop_with(alloc),
    );
    table.rows.try_reserve(raw.rows.len())?;
    while let Some(row) = raw.rows.pop() {
        table.push_row(lower_cells(row)?)?;
    }
    reverse_owners(table.rows.as_mut_slice());
    Ok(LinearGuard::dismiss(table))
}

impl MdTable {
    fn push_row(
        &mut self,
        #[blaze::consumes] row: Vec<Vec<MdSpan>>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if let Err(Refused { value, why }) = self.rows.try_push(row) {
            value.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc));
            return Err(why);
        }
        Ok(())
    }
}

fn normalize_code_lang(lang_raw: &str) -> &str {
    match lang_raw {
        "rs" | "rust" => "Rust",
        "ts" | "typescript" => "TypeScript",
        "js" | "javascript" => "JavaScript",
        "py" | "python" => "Python",
        "sh" | "bash" | "zsh" | "shell" => "Shell",
        "toml" => "TOML",
        "json" => "JSON",
        "html" | "htm" => "HTML",
        "nix" => "Nix",
        "sql" => "SQL",
        other => other,
    }
}

fn starts_html_block(trimmed: &str) -> Option<&'static str> {
    if !trimmed.starts_with('<') || trimmed.starts_with("</") || trimmed.starts_with("<!") {
        return None;
    }
    let after = trimmed.get(1..)?;
    let name_len = after
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'-')
        .count();
    if name_len == 0 {
        return None;
    }
    let next_b = after.as_bytes().get(name_len).copied();
    if !matches!(next_b, Some(b'>' | b'/' | b' ' | b'\t')) {
        return None;
    }
    let name = after.get(..name_len)?;
    const BLOCK_TAGS: [&str; 26] = [
        "p", "div", "h1", "h2", "h3", "h4", "h5", "h6", "picture", "img", "table", "thead",
        "tbody", "tr", "ul", "ol", "li", "blockquote", "pre", "details", "summary", "hr",
        "center", "figure", "section", "article",
    ];
    for &bt in &BLOCK_TAGS {
        if name.eq_ignore_ascii_case(bt) {
            return Some(bt);
        }
    }
    None
}

fn is_void_block_tag(tag: &str) -> bool {
    tag == "img" || tag == "hr"
}

// Openers are visited in source order. Malformed tags can share the same
// closing bracket, so only search a new suffix after passing the last one.
fn next_tag_end(text: &str, at: usize, end: &mut usize) -> Option<usize> {
    if at >= *end {
        *end = text.get(at..)?.find('>').map_or(text.len(), |offset| at.saturating_add(offset));
    }
    (*end < text.len()).then_some(*end)
}

fn tag_balance_delta(line: &str, tag: &str) -> i32 {
    let bytes = line.as_bytes();
    let len = bytes.len();
    let tlen = tag.len();
    let mut delta: i32 = 0;
    let mut tag_end = 0;
    let mut i = 0usize;
    while i < len {
        if bytes.get(i).copied() == Some(b'<') {
            if bytes.get(i.saturating_add(1)).copied() == Some(b'/') {
                let ns = i.saturating_add(2);
                let ne = ns.saturating_add(tlen);
                if line.get(ns..ne).map_or(false, |s| s.eq_ignore_ascii_case(tag))
                    && bytes
                        .get(ne)
                        .copied()
                        .map_or(false, |b| b == b'>' || b.is_ascii_whitespace())
                {
                    delta = delta.saturating_sub(1);
                }
            } else {
                let ns = i.saturating_add(1);
                let ne = ns.saturating_add(tlen);
                if line.get(ns..ne).map_or(false, |s| s.eq_ignore_ascii_case(tag))
                    && bytes
                        .get(ne)
                        .copied()
                        .map_or(false, |b| b == b'>' || b == b'/' || b.is_ascii_whitespace())
                {
                    // Check if self-closing `/>` before next `>`
                    let self_close = next_tag_end(line, ne, &mut tag_end)
                        .map_or(false, |gt| gt > ne && bytes.get(gt.saturating_sub(1)) == Some(&b'/'));
                    if !self_close {
                        delta = delta.saturating_add(1);
                    }
                }
            }
        }
        i = i.saturating_add(1);
    }
    delta
}

fn is_horizontal_rule(trimmed: &str) -> bool {
    trimmed.len() >= 3
        && (trimmed.bytes().all(|b| b == b'-' || b == b' ')
            || trimmed.bytes().all(|b| b == b'*' || b == b' ')
            || trimmed.bytes().all(|b| b == b'_' || b == b' '))
        && trimmed.bytes().filter(|&b| b != b' ').count() >= 3
}

fn starts_any_block(trimmed: &str) -> bool {
    if trimmed.starts_with("```")
        || trimmed.starts_with('>')
        || trimmed.starts_with("- ")
        || trimmed.starts_with("* ")
        || trimmed.starts_with("+ ")
        || is_horizontal_rule(trimmed)
        || starts_html_block(trimmed).is_some()
        || parse_standalone_md_image(trimmed).is_some()
    {
        return true;
    }
    let hashes = trimmed.bytes().take_while(|&b| b == b'#').count();
    if (1..=6).contains(&hashes) && trimmed.as_bytes().get(hashes) == Some(&b' ') {
        return true;
    }
    let digits = trimmed.bytes().take_while(u8::is_ascii_digit).count();
    digits > 0 && digits <= 3 && trimmed.get(digits..).map_or(false, |r| r.starts_with(". "))
}

fn parse_standalone_md_image(trimmed: &str) -> Option<(&str, &str)> {
    let rest = trimmed.strip_prefix("![")?;
    let close_br = rest.find("](")?;
    let alt = rest.get(..close_br)?;
    let after = rest.get(close_br.saturating_add(2)..)?;
    if !after.ends_with(')') {
        return None;
    }
    let url_part = after.get(..after.len().saturating_sub(1))?;
    // A quoted Markdown title is separate from the destination. Don't silently
    // truncate an ambiguous destination at its first whitespace character.
    let src = match url_part.split_once(' ') {
        Some((url, title)) if title.len() >= 2
            && ((title.starts_with('"') && title.ends_with('"'))
                || (title.starts_with('\'') && title.ends_with('\''))) => url,
        Some(_) | None => url_part,
    };
    if src.is_empty() { None } else { Some((alt, src)) }
}

fn split_pipe_row<'s>(line: &'s str) -> Result<Vec<&'s str>, AllocFailure> using alloc: Alloc<'_> {
    let mut trimmed = line.trim();
    if let Some(s) = trimmed.strip_prefix('|') {
        trimmed = s;
    }
    let mut out = LinearGuard::new(Vec::<&str>::new(), |v| v.drop_with(alloc));
    let mut start = 0usize;
    let mut backslashes = 0usize;
    for (i, b) in trimmed.bytes().enumerate() {
        if b == b'\\' {
            backslashes = backslashes.saturating_add(1);
            continue;
        }
        if b == b'|' && backslashes % 2 == 0 {
            // Keep one literal backslash per pair at the end of the borrowed cell.
            let end = i.saturating_sub(backslashes / 2);
            if let Some(cell) = trimmed.get(start..end) {
                out.try_push(cell.trim()).map_err(|e| e.why)?;
            }
            start = i.saturating_add(1);
        }
        backslashes = 0;
    }
    if start < trimmed.len() {
        if let Some(cell) = trimmed.get(start..) {
            out.try_push(cell.trim()).map_err(|e| e.why)?;
        }
    } else if out.is_empty() && line.trim() == "|" {
        out.try_push("").map_err(|e| e.why)?;
    }
    Ok(LinearGuard::dismiss(out))
}

fn parse_pipe_row(
    #[blaze::consumes] cells: Vec<&str>,
) -> Result<Vec<Vec<MdSpan>>, AllocFailure> using alloc: Alloc<'_> {
    let cells = LinearGuard::new(cells, |v| v.drop_with(alloc));
    let mut row = LinearGuard::new(Vec::<Vec<MdSpan>>::new(), |v| {
        v.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc));
    });
    row.try_reserve(cells.len())?;
    for cell in cells.iter() {
        if let Err(Refused { value, why }) = row.try_push(parse_pipe_cell(cell)?) {
            value.drop_with_alloc_elems(alloc);
            return Err(why);
        }
    }
    Ok(LinearGuard::dismiss(row))
}

fn parse_pipe_cell(cell: &str) -> Result<Vec<MdSpan>, AllocFailure> using alloc: Alloc<'_> {
    if !cell.contains("\\|") {
        return parse_inline(cell);
    }
    // Decode interior pipes before parsing styles, including inline code.
    let mut decoded = LinearGuard::new(
        String::try_with_capacity(cell.len().min(4096))?,
        |s| s.drop_with(alloc),
    );
    let mut rest = cell;
    while let Some((before, after)) = rest.split_once('|') {
        let prefix = before.trim_end_matches('\\');
        let pairs = before.len().saturating_sub(prefix.len()) / 2;
        let end = prefix.len().saturating_add(pairs);
        decoded.try_push_str(before.get(..end).unwrap_or(before))?;
        decoded.try_push('|')?;
        rest = after;
    }
    decoded.try_push_str(rest)?;
    parse_inline(decoded.as_str())
}

fn table_header<'s>(
    header: &'s str,
    separator: Option<&str>,
) -> Result<Option<(Vec<&'s str>, Vec<TextAlign>)>, AllocFailure> using alloc: Alloc<'_> {
    if !header.contains('|') {
        return Ok(None);
    }
    let Some(trimmed) = separator.map(str::trim) else { return Ok(None) };
    if !trimmed.contains('-') || !trimmed.contains('|') {
        return Ok(None);
    }
    let cells = LinearGuard::new(split_pipe_row(trimmed)?, |v| v.drop_with(alloc));
    if cells.is_empty() {
        return Ok(None);
    }
    let mut aligns = LinearGuard::new(
        Vec::<TextAlign>::try_with_capacity(cells.len().min(256))?,
        |v| v.drop_with(alloc),
    );
    for &c in cells.iter() {
        if c.is_empty() {
            return Ok(None);
        }
        let left_colon = c.starts_with(':');
        let right_colon = c.ends_with(':');
        let inner = c.strip_prefix(':').unwrap_or(c);
        let inner = inner.strip_suffix(':').unwrap_or(inner);
        if inner.is_empty() || !inner.bytes().all(|b| b == b'-') {
            return Ok(None);
        }
        let align = match (left_colon, right_colon) {
            (true, true) => TextAlign::Center,
            (false, true) => TextAlign::Right,
            (true, false) | (false, false) => TextAlign::Left,
        };
        aligns.try_push(align).map_err(|e| e.why)?;
    }
    let headers = split_pipe_row(header)?;
    if headers.len() != aligns.len() {
        headers.free();
        return Ok(None);
    }
    Ok(Some((headers, LinearGuard::dismiss(aligns))))
}

// Keep source-relative assets inside the preview tree. The HTML renderer has
// already decoded attributes, while Markdown destinations can still contain
// entity syntax. Preserve ordinary query separators and fragment identifiers.
fn preview_destination(url: &str) -> bool {
    if url.is_empty() || url.len() > 8 * 1024 || safe_href(url) != url
        || url.chars().any(char::is_whitespace)
    {
        return false;
    }
    let path = url.split(['?', '#']).next().unwrap_or("");
    if path.contains('&') || path.split('/').any(|segment| segment == "..") {
        return false;
    }
    for (offset, _) in url.match_indices('%') {
        let start = offset.saturating_add(1);
        let Some(hex) = url.get(start..start.saturating_add(2)) else { return false };
        if !hex.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return false;
        }
        let Ok(byte) = u8::from_str_radix(hex, 16) else { return false };
        if byte.is_ascii_control() || (offset < path.len()
            && matches!(byte, b'%' | b'.' | b'/' | b'\\' | b':'))
        {
            return false;
        }
    }
    true
}

fn push_md_span(
    spans: &mut Vec<MdSpan>,
    text: &str,
    style: MdStyle,
    href: Option<&str>,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    if text.is_empty() {
        return Ok(());
    }
    // Both Markdown destinations and decoded inline HTML attributes arrive here.
    let href = href.filter(|url| preview_destination(url));
    if let Some(last) = spans.get_mut_at(spans.len().saturating_sub(1)) {
        if last.style == style && last.href.as_deref() == href {
            return last.text.try_push_str(text);
        }
    }
    let text = LinearGuard::new(String::try_from_str(text)?, |s| s.drop_with(alloc));
    let href = match href {
        Some(url) => Some(String::try_from_str(url)?),
        None => None,
    };
    let span = MdSpan { text: LinearGuard::dismiss(text), style, href };
    append_owned(spans, span)
}

const INLINE_TAGS: [(&str, MdStyle); 15] = [
    ("code", MdStyle::Code),
    ("samp", MdStyle::Code),
    ("kbd", MdStyle::Kbd),
    ("b", MdStyle::Bold),
    ("strong", MdStyle::Bold),
    ("i", MdStyle::Italic),
    ("em", MdStyle::Italic),
    ("s", MdStyle::Strike),
    ("del", MdStyle::Strike),
    ("strike", MdStyle::Strike),
    ("a", MdStyle::Link),
    ("span", MdStyle::Plain),
    ("sub", MdStyle::Plain),
    ("sup", MdStyle::Plain),
    ("small", MdStyle::Plain),
];

/// Parse inline Markdown (`**bold**`, `*italic*`, `~~strike~~`, `` `code` ``, `[label](url)`)
/// PLUS inline HTML (`<code>`, `<kbd>`, `<b>`/`<strong>`, `<i>`/`<em>`, `<s>`/`<del>`,
/// `<a href="...">`, HTML entities) into styled [`MdSpan`]s.
pub fn parse_inline(text: &str) -> Result<Vec<MdSpan>, AllocFailure> using alloc: Alloc<'_> {
    let mut out = LinearGuard::new(Vec::<MdSpan>::new(), |v| v.drop_with_alloc_elems(alloc));
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    // A successful scan consumes the match. A missing closer rules out every
    // later opener of its kind, even when other markup occurs in between.
    let mut links_possible = true;
    let mut missing_close = [false; INLINE_TAGS.len()];
    let mut tag_end = 0;

    while i < len {
        let b = bytes.get(i).copied().unwrap_or(0);

        // Each branch advances over complete ASCII delimiters or falls through
        // to one scalar. Keep failed searches memoized across the paragraph.
        let Some(rest) = text.get(i..) else { break };
        if b == b'<' {
            if let Some(end) = next_tag_end(text, i, &mut tag_end) {
                if let Some((span_text, style, href, advance)) =
                    try_parse_inline_html(text, i, end, &mut missing_close)
                {
                    let body = LinearGuard::new(decode_entities(span_text)?, |s| s.drop_with(alloc));
                    let link = match href {
                        Some(raw) => Some(decode_entities(raw)?),
                        None => None,
                    };
                    let link = LinearGuard::new(link, |url| url.drop_with(alloc));
                    push_md_span(&mut out, body.as_str(), style, link.as_deref())?;
                    i = i.saturating_add(advance);
                    continue;
                }
            }
        }

        if b == b'`' {
            if let Some((content, remaining)) = rest.strip_prefix('`').and_then(|s| s.split_once('`')) {
                push_md_span(&mut out, content, MdStyle::Code, None)?;
                i = len.saturating_sub(remaining.len());
                continue;
            }
        }

        if b == b'*' || b == b'~' {
            let (delimiter, style) = if rest.starts_with("**") {
                ("**", MdStyle::Bold)
            } else if b == b'~' {
                ("~~", MdStyle::Strike)
            } else {
                ("*", MdStyle::Italic)
            };
            let pair = rest.strip_prefix(delimiter).and_then(|tail| tail.split_once(delimiter));
            if let Some((content, remaining)) = pair {
                if !content.is_empty() {
                    let inner = LinearGuard::new(decode_entities(content)?, |s| s.drop_with(alloc));
                    push_md_span(&mut out, inner.as_str(), style, None)?;

                    i = len.saturating_sub(remaining.len());
                    continue;
                }
            }
        }

        if b == b'[' && links_possible {
            if let Some((raw_label, after_url)) = rest.strip_prefix('[').and_then(|s| s.split_once("](")) {
                if let Some((url, remaining)) = after_url.split_once(')') {
                    let label = LinearGuard::new(decode_entities(raw_label)?, |s| s.drop_with(alloc));
                    push_md_span(&mut out, label.as_str(), MdStyle::Link, Some(url))?;

                    i = len.saturating_sub(remaining.len());
                    continue;
                }
            }
            links_possible = false;
        }

        if b == b'&' {
            let entity = rest.bytes().take(32).position(|c| c == b';').and_then(|semi| rest.get(..=semi));
            if let Some(raw) = entity {
                let decoded = LinearGuard::new(decode_entities(raw)?, |s| s.drop_with(alloc));
                push_md_span(&mut out, decoded.as_str(), MdStyle::Plain, None)?;

                i = i.saturating_add(raw.len());
                continue;
            }
        }

        let ch_len = text
            .get(i..)
            .and_then(|s| s.chars().next())
            .map_or(1, char::len_utf8);
        let piece = text.get(i..i.saturating_add(ch_len)).unwrap_or("");
        push_md_span(&mut out, piece, MdStyle::Plain, None)?;
        i = i.saturating_add(ch_len);
    }
    Ok(LinearGuard::dismiss(out))
}

fn try_parse_inline_html<'s>(
    text: &'s str,
    at: usize,
    end: usize,
    missing_close: &mut [bool; INLINE_TAGS.len()],
) -> Option<(&'s str, MdStyle, Option<&'s str>, usize)> {
    let rest = text.get(at..)?;
    if !rest.starts_with('<') || rest.starts_with("</") || rest.starts_with("<!") {
        return None;
    }
    let gt = end.checked_sub(at)?;
    let open_inner = rest.get(1..gt)?.trim_start();
    let tag_len = open_inner
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric())
        .count();
    if tag_len == 0 {
        return None;
    }
    let tag = open_inner.get(..tag_len)?;
    let slot = INLINE_TAGS.iter().position(|(name, _)| tag.eq_ignore_ascii_case(name))?;
    let missing = missing_close.get_mut(slot)?;
    if *missing {
        return None;
    }
    let style = INLINE_TAGS.get(slot)?.1;
    let after_open = rest.get(gt.saturating_add(1)..)?;
    let Some(close_pos) = find_closing_tag(after_open, tag) else {
        *missing = true;
        return None;
    };
    let Some(close_end_rel) = after_open.get(close_pos..)?.find('>') else {
        *missing = true;
        return None;
    };
    let body = after_open.get(..close_pos)?;
    let total_advance = gt
        .saturating_add(1)
        .saturating_add(close_pos)
        .saturating_add(close_end_rel)
        .saturating_add(1);

    let href = if style == MdStyle::Link {
        extract_href(open_inner)
    } else {
        None
    };
    Some((body, style, href, total_advance))
}

fn find_closing_tag(s: &str, tag: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let len = bytes.len();
    let tlen = tag.len();
    let mut i = 0usize;
    while i < len {
        if bytes.get(i).copied() == Some(b'<')
            && bytes.get(i.saturating_add(1)).copied() == Some(b'/')
        {
            let ns = i.saturating_add(2);
            let ne = ns.saturating_add(tlen);
            if s.get(ns..ne).map_or(false, |w| w.eq_ignore_ascii_case(tag))
                && bytes
                    .get(ne)
                    .copied()
                    .map_or(false, |b| b == b'>' || b.is_ascii_whitespace())
            {
                return Some(i);
            }
        }
        i = i.saturating_add(1);
    }
    None
}

fn extract_href(open_inner: &str) -> Option<&str> {
    let lower_pos = find_ascii_ci(open_inner, "href=")?;
    let after = open_inner.get(lower_pos.saturating_add(5)..)?.trim_start();
    let val = if let Some(q) = after.strip_prefix('"') {
        q.split('"').next()?
    } else if let Some(q) = after.strip_prefix('\'') {
        q.split('\'').next()?
    } else {
        after.split_whitespace().next()?
    };
    Some(val)
}

fn parse_github_alert_tag(s: &str) -> Option<(MdAlertKind, &str)> {
    let rest = s.strip_prefix("[!")?;
    let end = rest.find(']')?;
    let tag = rest.get(..end)?.trim();
    let kind = if tag.eq_ignore_ascii_case("NOTE") {
        MdAlertKind::Note
    } else if tag.eq_ignore_ascii_case("TIP") {
        MdAlertKind::Tip
    } else if tag.eq_ignore_ascii_case("IMPORTANT") {
        MdAlertKind::Important
    } else if tag.eq_ignore_ascii_case("WARNING") {
        MdAlertKind::Warning
    } else if tag.eq_ignore_ascii_case("CAUTION") {
        MdAlertKind::Caution
    } else {
        return None;
    };
    let tail = rest.get(end.saturating_add(1)..)?.trim_start();
    Some((kind, tail))
}

fn find_ascii_ci(haystack: &str, needle: &str) -> Option<usize> {
    let h = haystack.as_bytes();
    let n = needle.as_bytes();
    if n.is_empty() || n.len() > h.len() {
        return None;
    }
    let limit = h.len().saturating_sub(n.len());
    let mut i = 0usize;
    while i <= limit {
        let mut ok = true;
        let mut j = 0usize;
        while j < n.len() {
            if !h
                .get(i.saturating_add(j))
                .copied()
                .unwrap_or(0)
                .eq_ignore_ascii_case(&n.get(j).copied().unwrap_or(0))
            {
                ok = false;
                break;
            }
            j = j.saturating_add(1);
        }
        if ok {
            return Some(i);
        }
        i = i.saturating_add(1);
    }
    None
}
