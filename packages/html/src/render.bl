//! Sans-IO HTML-to-visual-blocks renderer: lowers a [`Document`] into layout-ready
//! [`RenderBlock`]s using an explicit stack worklist (zero recursion, zero IO, bounded output).

use blaze_own::cap::{BrandedVec, String, Vec};
use blaze_own::{Alloc, AllocFailure, BrandedAlloc, DropWith, LinearGuard};

use crate::dom::{ColorScheme, Document, HtmlLimits, NodeId, NodeKind, Tag, TextAlign, parse_html};

/// Composable inline text styling flags (supports nested `<b><i>`, `<a><code>`, `<kbd>`, etc.).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InlineStyle {
    pub bold: bool,
    pub italic: bool,
    pub code: bool,
    pub kbd: bool,
    pub strike: bool,
    pub underline: bool,
    pub mark: bool,
    pub link: bool,
}

/// One styled inline span inside a rendered HTML block.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct RenderSpan {
    pub text: String,
    pub style: InlineStyle,
    /// Owned per span. Rejected targets and URLs over 8 KiB remain in the DOM only.
    pub href: Option<String>,
}

/// Structured HTML table ready for direct grid/column layout.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct RenderTable {
    pub headers: Vec<Vec<RenderSpan>>,
    pub alignments: Vec<TextAlign>,
    pub rows: Vec<Vec<Vec<RenderSpan>>>,
}

/// One layout-ready visual block emitted by [`render_document`] / [`render_html`].
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub enum RenderBlock {
    Heading {
        level: u8,
        align: TextAlign,
        spans: Vec<RenderSpan>,
    },
    Paragraph {
        align: TextAlign,
        spans: Vec<RenderSpan>,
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
        spans: Vec<RenderSpan>,
    },
    Quote {
        spans: Vec<RenderSpan>,
    },
    CodeFence {
        lang: String,
        code: String,
    },
    Table(RenderTable),
    Details {
        summary: Vec<RenderSpan>,
        open: bool,
    },
    Rule,
    Blank,
}

impl<'a> DropWith<Alloc<'a>> for RenderSpan {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.text.drop_with(alloc);
        self.href.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for RenderTable {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.headers.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc));
        self.alignments.drop_with(alloc);
        self.rows.drop_with_fn(alloc, |row| {
            row.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc));
        });
    }
}

impl<'a> DropWith<Alloc<'a>> for RenderBlock {
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Heading { spans, .. }
            | Self::Paragraph { spans, .. }
            | Self::Quote { spans }
            | Self::Details { summary: spans, .. } => spans.drop_with_alloc_elems(alloc),
            Self::Bullet { marker, spans, .. } => {
                marker.drop_with(alloc);
                spans.drop_with_alloc_elems(alloc);
            }
            Self::Image { src, alt, .. } => {
                src.drop_with(alloc);
                alt.drop_with(alloc);
            }
            Self::CodeFence { lang, code } => {
                lang.drop_with(alloc);
                code.drop_with(alloc);
            }
            Self::Table(table) => table.drop_with(alloc),
            Self::Rule | Self::Blank => {}
        }
    }
}

/// Parse HTML `src` and immediately lower it into up to `max_blocks` [`RenderBlock`]s.
pub fn render_html(
    src: &str,
    scheme: ColorScheme,
    limits: HtmlLimits,
    max_blocks: usize,
) -> Result<Vec<RenderBlock>, AllocFailure> using alloc: Alloc<'_> {
    let doc = LinearGuard::new(parse_html(src, limits)?, move |doc| doc.drop_with(alloc));
    render_document(&doc, scheme, max_blocks)
}

#[derive(Clone, Copy)]
enum ListKind {
    Unordered,
    Ordered(u32),
}

#[derive(Clone, Copy)]
enum Frame {
    Enter(NodeId),
    Exit {
        tag: Tag,
        prev_align: TextAlign,
        prev_style: InlineStyle,
        had_href: bool,
        pushed_list: bool,
        entered_quote: bool,
        entered_heading: bool,
        entered_li: bool,
        entered_p: bool,
    },
}

/// Lower an already-parsed [`Document`] into layout-ready [`RenderBlock`]s via an explicit worklist.
pub fn render_document(
    doc: &Document,
    scheme: ColorScheme,
    max_blocks: usize,
) -> Result<Vec<RenderBlock>, AllocFailure> using alloc: Alloc<'_> {
    BrandedAlloc::scope(alloc, |cx| render_document_scoped(doc, scheme, max_blocks, cx))
}

fn render_document_scoped(
    doc: &Document,
    scheme: ColorScheme,
    max_blocks: usize,
    cx: &BrandedAlloc<'_, Alloc<'_>>,
) -> Result<Vec<RenderBlock>, AllocFailure> using alloc: Alloc<'_> {
    let mut blocks = LinearGuard::new(Vec::<RenderBlock>::new(), |v| v.drop_with_alloc_elems(alloc));
    let mut cur_spans = LinearGuard::new(Vec::<RenderSpan>::new(), |v| v.drop_with_alloc_elems(alloc));
    let mut cur_align = TextAlign::Left;
    let mut cur_style = InlineStyle::default();
    let mut href_stack = LinearGuard::new(BrandedVec::<&str>::new(), |v| v.free(cx));
    let mut list_stack = LinearGuard::new(BrandedVec::<ListKind>::new(), |v| v.free(cx));
    let mut quote_depth: usize = 0;
    let mut active_heading: Option<u8> = None;
    let mut pending_li_marker: Option<(u8, Option<u32>)> = None;

    let mut work = LinearGuard::new(BrandedVec::<Frame>::new(), |v| v.free(cx));
    work.try_push(cx, Frame::Enter(NodeId::ROOT)).map_err(|e| e.why)?;

    while let Some(frame) = work.pop() {
        if blocks.len() >= max_blocks {
            break;
        }
        match frame {
            Frame::Exit {
                tag,
                prev_align,
                prev_style,
                had_href,
                pushed_list,
                entered_quote,
                entered_heading,
                entered_li,
                entered_p,
            } => {
                if entered_heading {
                    if let Some(level) = active_heading.take() {
                        flush_spans(
                            &mut blocks,
                            &mut cur_spans,
                            FlushTarget::Heading(level, cur_align),
                            max_blocks,
                        )?;
                    }
                } else if entered_li {
                    if let Some((indent, marker)) = pending_li_marker.take() {
                        flush_spans(
                            &mut blocks,
                            &mut cur_spans,
                            FlushTarget::Bullet(indent, marker),
                            max_blocks,
                        )?;
                    } else if !cur_spans.is_empty() {
                        flush_spans(
                            &mut blocks,
                            &mut cur_spans,
                            FlushTarget::Paragraph(cur_align),
                            max_blocks,
                        )?;
                    }
                } else if entered_p || matches!(tag, Tag::Div | Tag::Center | Tag::Figcaption | Tag::Dt | Tag::Dd) {
                    if !cur_spans.is_empty() {
                        let target = if quote_depth > 0 {
                            FlushTarget::Quote
                        } else if let Some((indent, marker)) = pending_li_marker.take() {
                            FlushTarget::Bullet(indent, marker)
                        } else {
                            FlushTarget::Paragraph(cur_align)
                        };
                        flush_spans(&mut blocks, &mut cur_spans, target, max_blocks)?;
                    }
                } else if entered_quote {
                    if !cur_spans.is_empty() {
                        flush_spans(&mut blocks, &mut cur_spans, FlushTarget::Quote, max_blocks)?;
                    }
                    quote_depth = quote_depth.saturating_sub(1);
                }

                if pushed_list {
                    let _ = list_stack.pop();
                }
                if had_href {
                    let _ = href_stack.pop();
                }
                cur_align = prev_align;
                cur_style = prev_style;
            }

            Frame::Enter(id) => {
                let Some(node) = doc.node(id) else {
                    continue;
                };
                match &node.kind {
                    NodeKind::Comment => {}
                    NodeKind::Document => {
                        push_children_rev(doc, id, cx, &mut work, Frame::Enter)?;
                    }
                    NodeKind::Text(text) => {
                        let href = href_stack.last().copied();
                        append_collapsed_text(&mut cur_spans, text.as_str(), cur_style, href)?;
                    }
                    NodeKind::Element { tag, .. } => {
                        let tag = *tag;
                        if tag.is_non_visual() {
                            continue;
                        }

                        // Special self-contained visual elements handled directly:
                        if tag == Tag::Br {
                            // Emit a line break inside the current block!
                            if !cur_spans.is_empty() {
                                let target = if let Some(level) = active_heading {
                                    FlushTarget::Heading(level, cur_align)
                                } else if quote_depth > 0 {
                                    FlushTarget::Quote
                                } else if let Some((indent, marker)) = pending_li_marker.take() {
                                    FlushTarget::Bullet(indent, marker)
                                } else {
                                    FlushTarget::Paragraph(cur_align)
                                };
                                flush_spans(&mut blocks, &mut cur_spans, target, max_blocks)?;
                            }
                            continue;
                        }

                        if tag == Tag::Hr {
                            flush_open(
                                &mut blocks,
                                &mut cur_spans,
                                active_heading,
                                quote_depth,
                                &mut pending_li_marker,
                                cur_align,
                                max_blocks,
                            )?;
                            if blocks.len() < max_blocks {
                                crate::push_owned(&mut blocks, RenderBlock::Rule)?;
                            }
                            continue;
                        }

                        if matches!(tag, Tag::Picture | Tag::Img) {
                            flush_open(
                                &mut blocks,
                                &mut cur_spans,
                                active_heading,
                                quote_depth,
                                &mut pending_li_marker,
                                cur_align,
                                max_blocks,
                            )?;
                            let align = doc.element_align(id).unwrap_or(cur_align);
                            if blocks.len() < max_blocks {
                                let choice = if tag == Tag::Picture {
                                    doc.resolve_picture(id, scheme)
                                } else {
                                    doc.resolve_img(id)
                                };
                                if let Some(choice) = choice {
                                    let src = LinearGuard::new(String::try_from_str(choice.src)?, |s| s.drop_with(alloc));
                                    let alt = String::try_from_str(choice.alt)?;
                                    crate::push_owned(&mut blocks, RenderBlock::Image {
                                        src: LinearGuard::dismiss(src),
                                        alt,
                                        width: choice.width,
                                        height: choice.height,
                                        align,
                                    })?;
                                }
                            }
                            continue;
                        }

                        if tag == Tag::Pre {
                            flush_open(
                                &mut blocks,
                                &mut cur_spans,
                                active_heading,
                                quote_depth,
                                &mut pending_li_marker,
                                cur_align,
                                max_blocks,
                            )?;
                            if blocks.len() < max_blocks {
                                let (lang, code) = collect_pre_code(doc, id, cx)?;
                                crate::push_owned(&mut blocks, RenderBlock::CodeFence { lang, code })?;
                            }
                            continue;
                        }

                        if tag == Tag::Table {
                            flush_open(
                                &mut blocks,
                                &mut cur_spans,
                                active_heading,
                                quote_depth,
                                &mut pending_li_marker,
                                cur_align,
                                max_blocks,
                            )?;
                            if blocks.len() < max_blocks {
                                if let Some(tbl) = collect_table(doc, id, cx)? {
                                    crate::push_owned(&mut blocks, RenderBlock::Table(tbl))?;
                                }
                            }
                            continue;
                        }

                        if tag == Tag::Summary {
                            let summary = collect_inline_spans(doc, id, cx)?;
                            if !summary.is_empty() && blocks.len() < max_blocks {
                                let open_flag = node
                                    .parent
                                    .map_or(false, |pid| doc.attr(pid, "open").is_some());
                                crate::push_owned(&mut blocks, RenderBlock::Details { summary, open: open_flag })?;
                            } else {
                                summary.drop_with_alloc_elems(alloc);
                            }
                            continue;
                        }

                        let prev_align = cur_align;
                        let prev_style = cur_style;
                        let mut had_href = false;
                        let mut pushed_list = false;
                        let mut entered_quote = false;
                        let mut entered_heading = false;
                        let mut entered_li = false;
                        let mut entered_p = false;

                        if let Some(a) = doc.element_align(id) {
                            cur_align = a;
                        }

                        if let Some(level) = tag.heading_level() {
                            flush_open(
                                &mut blocks,
                                &mut cur_spans,
                                active_heading,
                                quote_depth,
                                &mut pending_li_marker,
                                prev_align,
                                max_blocks,
                            )?;
                            active_heading = Some(level);
                            entered_heading = true;
                        } else {
                            match tag {
                                Tag::P => {
                                    flush_open(
                                        &mut blocks,
                                        &mut cur_spans,
                                        active_heading,
                                        quote_depth,
                                        &mut pending_li_marker,
                                        prev_align,
                                        max_blocks,
                                    )?;
                                    entered_p = true;
                                }
                                Tag::Div | Tag::Center | Tag::Section | Tag::Article | Tag::Header | Tag::Footer | Tag::Main | Tag::Figure | Tag::Figcaption | Tag::Details => {
                                    flush_open(
                                        &mut blocks,
                                        &mut cur_spans,
                                        active_heading,
                                        quote_depth,
                                        &mut pending_li_marker,
                                        prev_align,
                                        max_blocks,
                                    )?;
                                }
                                Tag::Blockquote => {
                                    flush_open(
                                        &mut blocks,
                                        &mut cur_spans,
                                        active_heading,
                                        quote_depth,
                                        &mut pending_li_marker,
                                        prev_align,
                                        max_blocks,
                                    )?;
                                    quote_depth = quote_depth.saturating_add(1);
                                    entered_quote = true;
                                }
                                Tag::Ul | Tag::Dl => {
                                    flush_open(
                                        &mut blocks,
                                        &mut cur_spans,
                                        active_heading,
                                        quote_depth,
                                        &mut pending_li_marker,
                                        prev_align,
                                        max_blocks,
                                    )?;
                                    list_stack.try_push(cx, ListKind::Unordered).map_err(|e| e.why)?;
                                    pushed_list = true;
                                }
                                Tag::Ol => {
                                    flush_open(
                                        &mut blocks,
                                        &mut cur_spans,
                                        active_heading,
                                        quote_depth,
                                        &mut pending_li_marker,
                                        prev_align,
                                        max_blocks,
                                    )?;
                                    let start = doc
                                        .attr(id, "start")
                                        .and_then(|s| s.trim().parse::<u32>().ok())
                                        .unwrap_or(1);
                                    list_stack.try_push(cx, ListKind::Ordered(start)).map_err(|e| e.why)?;
                                    pushed_list = true;
                                }
                                Tag::Li => {
                                    flush_open(
                                        &mut blocks,
                                        &mut cur_spans,
                                        active_heading,
                                        quote_depth,
                                        &mut pending_li_marker,
                                        prev_align,
                                        max_blocks,
                                    )?;
                                    let indent = u8::try_from(list_stack.len().saturating_sub(1))
                                        .unwrap_or(4)
                                        .min(4);
                                    let marker = match list_stack.last_mut() {
                                        Some(ListKind::Ordered(n)) => {
                                            let cur_n = *n;
                                            *n = n.saturating_add(1);
                                            Some(cur_n)
                                        }
                                        Some(ListKind::Unordered) | None => None,
                                    };
                                    pending_li_marker = Some((indent, marker));
                                    entered_li = true;
                                }
                                Tag::Dt => {
                                    cur_style.bold = true;
                                }
                                Tag::Strong | Tag::B => {
                                    cur_style.bold = true;
                                }
                                Tag::Em | Tag::I => {
                                    cur_style.italic = true;
                                }
                                Tag::Code | Tag::Samp | Tag::Var => {
                                    cur_style.code = true;
                                }
                                Tag::Kbd => {
                                    cur_style.kbd = true;
                                }
                                Tag::S | Tag::Del => {
                                    cur_style.strike = true;
                                }
                                Tag::U | Tag::Ins => {
                                    cur_style.underline = true;
                                }
                                Tag::Mark => {
                                    cur_style.mark = true;
                                }
                                Tag::A => {
                                    cur_style.link = true;
                                    if let Some(h) = doc.attr(id, "href") {
                                        href_stack.try_push(cx, h).map_err(|e| e.why)?;
                                        had_href = true;
                                    }
                                }
                                Tag::Html | Tag::Head | Tag::Title | Tag::Meta | Tag::Link | Tag::Style
                                | Tag::Script | Tag::Noscript | Tag::Template | Tag::Body | Tag::Nav
                                | Tag::Aside | Tag::Summary | Tag::Pre | Tag::Hr | Tag::Br | Tag::H1
                                | Tag::H2 | Tag::H3 | Tag::H4 | Tag::H5 | Tag::H6 | Tag::Dd
                                | Tag::Table | Tag::Thead | Tag::Tbody | Tag::Tfoot | Tag::Tr | Tag::Th
                                | Tag::Td | Tag::Caption | Tag::Picture | Tag::Source | Tag::Img
                                | Tag::Svg | Tag::Small | Tag::Sub | Tag::Sup | Tag::Span | Tag::Abbr
                                | Tag::Time | Tag::Q | Tag::Area | Tag::Base | Tag::Col | Tag::Embed
                                | Tag::Input | Tag::Param | Tag::Track | Tag::Wbr | Tag::Unknown => {}
                            }
                        }

                        work.try_push(cx, Frame::Exit {
                            tag,
                            prev_align,
                            prev_style,
                            had_href,
                            pushed_list,
                            entered_quote,
                            entered_heading,
                            entered_li,
                            entered_p,
                        }).map_err(|e| e.why)?;
                        push_children_rev(doc, id, cx, &mut work, Frame::Enter)?;
                    }
                }
            }
        }
    }

    if !cur_spans.is_empty() && blocks.len() < max_blocks {
        flush_open(
            &mut blocks,
            &mut cur_spans,
            active_heading,
            quote_depth,
            &mut pending_li_marker,
            cur_align,
            max_blocks,
        )?;
    }

    drop(work);
    drop(list_stack);
    drop(href_stack);
    Ok(LinearGuard::dismiss(blocks))
}

enum FlushTarget {
    Heading(u8, TextAlign),
    Paragraph(TextAlign),
    Bullet(u8, Option<u32>),
    Quote,
}

fn flush_open(
    blocks: &mut Vec<RenderBlock>,
    cur_spans: &mut Vec<RenderSpan>,
    active_heading: Option<u8>,
    quote_depth: usize,
    pending_li_marker: &mut Option<(u8, Option<u32>)>,
    cur_align: TextAlign,
    max_blocks: usize,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    if cur_spans.is_empty() {
        return Ok(());
    }
    let target = if let Some(level) = active_heading {
        FlushTarget::Heading(level, cur_align)
    } else if quote_depth > 0 {
        FlushTarget::Quote
    } else if let Some((indent, marker)) = pending_li_marker.take() {
        FlushTarget::Bullet(indent, marker)
    } else {
        FlushTarget::Paragraph(cur_align)
    };
    flush_spans(blocks, cur_spans, target, max_blocks)
}

fn flush_spans(
    blocks: &mut Vec<RenderBlock>,
    cur_spans: &mut Vec<RenderSpan>,
    target: FlushTarget,
    max_blocks: usize,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    trim_span_edges(cur_spans)?;
    let taken = blaze_own::replace_linear(cur_spans, Vec::new());
    if taken.is_empty() || blocks.len() >= max_blocks {
        taken.drop_with_alloc_elems(alloc);
        return Ok(());
    }
    let taken = LinearGuard::new(taken, |v| v.drop_with_alloc_elems(alloc));
    let blk = match target {
        FlushTarget::Heading(level, align) => RenderBlock::Heading { level, align, spans: LinearGuard::dismiss(taken) },
        FlushTarget::Paragraph(align) => RenderBlock::Paragraph { align, spans: LinearGuard::dismiss(taken) },
        FlushTarget::Bullet(indent, number) => {
            let marker = match number {
                Some(n) => format_ordered_marker(n)?,
                None => String::try_from_str("•")?,
            };
            RenderBlock::Bullet { indent, marker, spans: LinearGuard::dismiss(taken) }
        }
        FlushTarget::Quote => RenderBlock::Quote { spans: LinearGuard::dismiss(taken) },
    };
    crate::push_owned(blocks, blk)
}

fn trim_span_edges(spans: &mut Vec<RenderSpan>) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    // Move surviving spans forward in order, then consume the whitespace spans.
    let leading = spans.iter().take_while(|span| {
        !span.style.code && !span.style.kbd && span.text.as_str().trim_start().is_empty()
    }).count();
    if leading > 0 {
        // The prefix was counted on this same, unchanged slice.
        spans.as_mut_slice().rotate_left(leading);
        for _ in 0..leading {
            spans.pop().drop_with(alloc);
        }
    }
    if let Some(first) = spans.get_mut_at(0) {
        if !first.style.code && !first.style.kbd {
            let rest = first.text.as_str().trim_start();
            if rest.len() < first.text.len() {
                let shifted = String::try_from_str(rest)?;
                blaze_own::replace_linear(&mut first.text, shifted).drop_with(alloc);
            }
        }
    }
    // Trim trailing spaces from last span (if not code/kbd).
    while let Some(last) = spans.get_mut_at(spans.len().saturating_sub(1)) {
        if last.style.code || last.style.kbd {
            break;
        }
        let trimmed_len = last.text.as_str().trim_end().len();
        if trimmed_len == 0 {
            spans.pop().drop_with(alloc);
        } else {
            last.text.truncate(trimmed_len);
            break;
        }
    }
    Ok(())
}

fn push_children_rev<'id, T>(
    doc: &Document,
    parent: NodeId,
    cx: &BrandedAlloc<'id, Alloc<'_>>,
    work: &mut BrandedVec<'id, T>,
    frame: impl Fn(NodeId) -> T,
) -> Result<(), AllocFailure> {
    let start = work.len();
    for (cid, _) in doc.children(parent) {
        work.try_push(cx, frame(cid)).map_err(|e| e.why)?;
    }
    if let Some(children) = work.as_mut_slice().get_mut(start..) {
        children.reverse();
    }
    Ok(())
}

fn append_collapsed_text(
    spans: &mut Vec<RenderSpan>,
    raw: &str,
    style: InlineStyle,
    href: Option<&str>,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    // A single ancestor's URL can otherwise be compared and cloned for every styled run.
    let href = href.filter(|url| url.len() <= 8 * 1024 && crate::href::safe_href(url) == *url);
    let mut buf = LinearGuard::new(String::try_with_capacity(raw.len().min(4096))?, |s| s.drop_with(alloc));
    let mut prev_ws = spans
        .last()
        .map_or(false, |s| s.text.as_str().ends_with(' '));
    let at_start = spans.is_empty();

    for ch in raw.chars() {
        if ch == '\u{00A0}' {
            buf.try_push(' ')?;
            prev_ws = false;
        } else if ch.is_ascii_whitespace() {
            if !prev_ws && !(at_start && buf.is_empty()) {
                buf.try_push(' ')?;
                prev_ws = true;
            }
        } else {
            buf.try_push(ch)?;
            prev_ws = false;
        }
    }

    if buf.is_empty() {
        return Ok(());
    }
    if let Some(last) = spans.get_mut_at(spans.len().saturating_sub(1)) {
        if last.style == style && last.href.as_deref() == href {
            last.text.try_push_str(buf.as_str())?;
            return Ok(());
        }
    }
    let href = match href {
        Some(url) => Some(String::try_from_str(url)?),
        None => None,
    };
    crate::push_owned(spans, RenderSpan { text: LinearGuard::dismiss(buf), style, href })
}

fn collect_pre_code(
    doc: &Document,
    pre_id: NodeId,
    cx: &BrandedAlloc<'_, Alloc<'_>>,
) -> Result<(String, String), AllocFailure> using alloc: Alloc<'_> {
    let mut lang = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
    let mut code = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
    let mut stack = LinearGuard::new(BrandedVec::<NodeId>::new(), |v| v.free(cx));
    stack.try_push(cx, pre_id).map_err(|e| e.why)?;

    while let Some(nid) = stack.pop() {
        let Some(node) = doc.node(nid) else {
            continue;
        };
        match &node.kind {
            NodeKind::Text(t) => code.try_push_str(t.as_str())?,
            NodeKind::Element { tag, .. } => {
                if tag.is_non_visual() {
                    continue;
                }
                if *tag == Tag::Code && lang.is_empty() {
                    for word in doc.attr(nid, "class").unwrap_or("").split_whitespace() {
                        if let Some(rest) = word
                            .strip_prefix("language-")
                            .or_else(|| word.strip_prefix("lang-"))
                        {
                            lang.try_push_str(rest)?;
                            break;
                        }
                    }
                }
                push_children_rev(doc, nid, cx, &mut stack, |cid| cid)?;
            }
            NodeKind::Document | NodeKind::Comment => {}
        }
    }
    drop(stack);
    // Trim leading/trailing newline inside `<pre><code>\n...\n</code></pre>`.
    let trimmed = code.as_str().trim_matches('\n');
    if trimmed.len() == code.len() {
        return Ok((LinearGuard::dismiss(lang), LinearGuard::dismiss(code)));
    }
    let out = String::try_from_str(trimmed)?;
    Ok((LinearGuard::dismiss(lang), out))
}

fn collect_inline_spans(
    doc: &Document,
    root: NodeId,
    cx: &BrandedAlloc<'_, Alloc<'_>>,
) -> Result<Vec<RenderSpan>, AllocFailure> using alloc: Alloc<'_> {
    let mut spans = LinearGuard::new(Vec::<RenderSpan>::new(), |v| v.drop_with_alloc_elems(alloc));
    let mut style = InlineStyle::default();
    let mut href_stack = LinearGuard::new(BrandedVec::<&str>::new(), |v| v.free(cx));
    let mut stack = LinearGuard::new(
        BrandedVec::<(NodeId, bool, InlineStyle, bool)>::new(),
        |v| v.free(cx),
    );

    push_children_rev(doc, root, cx, &mut stack, |cid| (cid, true, style, false))?;

    while let Some((nid, entering, prev_style, had_href)) = stack.pop() {
        if !entering {
            style = prev_style;
            if had_href {
                let _ = href_stack.pop();
            }
            continue;
        }
        let Some(node) = doc.node(nid) else {
            continue;
        };
        match &node.kind {
            NodeKind::Text(t) => {
                let href = href_stack.last().copied();
                append_collapsed_text(&mut spans, t.as_str(), style, href)?;
            }
            NodeKind::Element { tag, .. } => {
                if tag.is_non_visual() {
                    continue;
                }
                let saved = style;
                let mut pushed_href = false;
                match *tag {
                    Tag::Strong | Tag::B => style.bold = true,
                    Tag::Em | Tag::I => style.italic = true,
                    Tag::Code | Tag::Samp | Tag::Var => style.code = true,
                    Tag::Kbd => style.kbd = true,
                    Tag::S | Tag::Del => style.strike = true,
                    Tag::U | Tag::Ins => style.underline = true,
                    Tag::Mark => style.mark = true,
                    Tag::A => {
                        style.link = true;
                        if let Some(h) = doc.attr(nid, "href") {
                            href_stack.try_push(cx, h).map_err(|e| e.why)?;
                            pushed_href = true;
                        }
                    }
                    Tag::Br => {
                        append_collapsed_text(&mut spans, " ", style, None)?;
                        continue;
                    }
                    Tag::Html | Tag::Head | Tag::Title | Tag::Meta | Tag::Link | Tag::Style
                    | Tag::Script | Tag::Noscript | Tag::Template | Tag::Body | Tag::Main
                    | Tag::Article | Tag::Section | Tag::Header | Tag::Footer | Tag::Nav
                    | Tag::Aside | Tag::Div | Tag::P | Tag::Center | Tag::Figure
                    | Tag::Figcaption | Tag::Details | Tag::Summary | Tag::Blockquote
                    | Tag::Pre | Tag::Hr | Tag::H1 | Tag::H2 | Tag::H3 | Tag::H4 | Tag::H5
                    | Tag::H6 | Tag::Ul | Tag::Ol | Tag::Li | Tag::Dl | Tag::Dt | Tag::Dd
                    | Tag::Table | Tag::Thead | Tag::Tbody | Tag::Tfoot | Tag::Tr | Tag::Th
                    | Tag::Td | Tag::Caption | Tag::Picture | Tag::Source | Tag::Img
                    | Tag::Svg | Tag::Small | Tag::Sub | Tag::Sup | Tag::Span | Tag::Abbr
                    | Tag::Time | Tag::Q | Tag::Area | Tag::Base | Tag::Col | Tag::Embed
                    | Tag::Input | Tag::Param | Tag::Track | Tag::Wbr | Tag::Unknown => {}
                }
                stack.try_push(cx, (nid, false, saved, pushed_href)).map_err(|e| e.why)?;
                push_children_rev(doc, nid, cx, &mut stack, |cid| (cid, true, style, false))?;
            }
            NodeKind::Document | NodeKind::Comment => {}
        }
    }
    drop(stack);
    drop(href_stack);
    trim_span_edges(&mut spans)?;
    Ok(LinearGuard::dismiss(spans))
}

fn collect_table(
    doc: &Document,
    table_id: NodeId,
    cx: &BrandedAlloc<'_, Alloc<'_>>,
) -> Result<Option<RenderTable>, AllocFailure> using alloc: Alloc<'_> {
    let table = RenderTable { headers: Vec::new(), alignments: Vec::new(), rows: Vec::new() };
    let mut table = LinearGuard::new(table, |t| t.drop_with(alloc));

    // Gather `<tr>` elements in document order via an explicit stack.
    let mut tr_ids = LinearGuard::new(BrandedVec::<NodeId>::new(), |v| v.free(cx));
    let mut stack = LinearGuard::new(BrandedVec::<NodeId>::new(), |v| v.free(cx));
    stack.try_push(cx, table_id).map_err(|e| e.why)?;
    while let Some(nid) = stack.pop() {
        let Some(node) = doc.node(nid) else {
            continue;
        };
        if nid != table_id {
            if let NodeKind::Element { tag, .. } = node.kind {
                if tag == Tag::Tr {
                    tr_ids.try_push(cx, nid).map_err(|e| e.why)?;
                    continue;
                }
                if tag == Tag::Table || tag.is_non_visual() {
                    continue; // Nested tables and hidden subtrees do not contribute rows.
                }
            }
        }
        push_children_rev(doc, nid, cx, &mut stack, |cid| cid)?;
    }

    drop(stack);
    for &tr_id in tr_ids.iter() {
        let mut is_header_row = doc
            .node(tr_id)
            .and_then(|n| n.parent)
            .and_then(|pid| doc.node(pid))
            .map_or(false, |p| matches!(p.kind, NodeKind::Element { tag: Tag::Thead, .. }));
        let mut cells = LinearGuard::new(Vec::<Vec<RenderSpan>>::new(), |v| {
            v.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc))
        });
        let mut cell_aligns = LinearGuard::new(Vec::<TextAlign>::new(), |v| v.drop_with(alloc));
        let mut saw_th = false;

        for (cid, cell_node) in doc.children(tr_id) {
            if let NodeKind::Element { tag: Tag::Th | Tag::Td, .. } = cell_node.kind {
                if matches!(cell_node.kind, NodeKind::Element { tag: Tag::Th, .. }) {
                    saw_th = true;
                }
                let cell = collect_inline_spans(doc, cid, cx)?;
                if let Err(e) = cells.try_push(cell) {
                    e.value.drop_with_alloc_elems(alloc);
                    return Err(e.why);
                }
                cell_aligns.try_push(doc.element_align(cid).unwrap_or(TextAlign::Left)).map_err(|e| e.why)?;
            }
        }
        if cells.is_empty() {
            continue;
        }
        if saw_th && table.headers.is_empty() && table.rows.is_empty() {
            is_header_row = true;
        }
        if is_header_row && table.headers.is_empty() {
            core::mem::swap(&mut table.headers, &mut *cells);
            core::mem::swap(&mut table.alignments, &mut *cell_aligns);
        } else {
            for &al in cell_aligns.iter().skip(table.alignments.len()) {
                table.alignments.try_push(al).map_err(|e| e.why)?;
            }
            if let Err(e) = table.rows.try_push(LinearGuard::dismiss(cells)) {
                e.value.drop_with_fn(alloc, |cell| cell.drop_with_alloc_elems(alloc));
                return Err(e.why);
            }
        }
    }

    drop(tr_ids);
    if table.headers.is_empty() && table.rows.is_empty() {
        return Ok(None);
    }
    Ok(Some(LinearGuard::dismiss(table)))
}

fn format_ordered_marker(n: u32) -> Result<String, AllocFailure> using alloc: Alloc<'_> {
    let mut digits = [0u8; 12];
    let mut idx = digits.len();
    let mut val = n;
    if val == 0 {
        idx = idx.saturating_sub(1);
        if let Some(slot) = digits.get_mut(idx) {
            *slot = b'0';
        }
    } else {
        while val > 0 && idx > 0 {
            idx = idx.saturating_sub(1);
            let rem = u8::try_from(val % 10).unwrap_or(0);
            if let Some(slot) = digits.get_mut(idx) {
                *slot = b'0'.saturating_add(rem);
            }
            val /= 10;
        }
    }
    let mut out = LinearGuard::new(String::try_with_capacity(14)?, |s| s.drop_with(alloc));
    if let Some(slice) = digits.get(idx..).and_then(|s| core::str::from_utf8(s).ok()) {
        out.try_push_str(slice)?;
    }
    out.try_push('.')?;
    Ok(LinearGuard::dismiss(out))
}
