//! Flat arena-indexed HTML5 DOM tree (`Document`) with explicit bounds, void-element
//! handling, implicit tag closing, attribute queries, alignment extraction, and dark/light
//! `<picture>` source selection.

use blaze_own::cap::{BrandedVec, String, Vec};
use blaze_own::{Alloc, AllocFailure, BrandedAlloc, DropWith, LinearGuard};

use crate::entities::decode_entities;
use crate::tokenizer::{Token, Tokenizer};

/// Newtype index into [`Document::nodes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NodeId(pub u32);

impl NodeId {
    pub const ROOT: Self = Self(0);

    #[inline]
    pub fn index(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }
}

/// Color scheme for `<picture><source media="(prefers-color-scheme: ...)">` resolution.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ColorScheme {
    #[default]
    Dark,
    Light,
}

/// Horizontal text / media alignment extracted from `align="..."`, `<center>`, or inline CSS
/// `style="text-align: ..."`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TextAlign {
    #[default]
    Left,
    Center,
    Right,
}

/// Hard bounds guaranteeing deterministic O(N) parsing with bounded memory (rule 18).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HtmlLimits {
    pub max_nodes: usize,
    /// Maximum number of simultaneously open elements, excluding the document root.
    pub max_depth: usize,
    pub max_attrs_per_tag: usize,
}

impl HtmlLimits {
    pub const SHIPPED: Self = Self {
        max_nodes: 16_384,
        max_depth: 128,
        max_attrs_per_tag: 32,
    };
}

/// Semantic HTML5 tag classification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    // Document & metadata (non-visual)
    Html,
    Head,
    Title,
    Meta,
    Link,
    Style,
    Script,
    Noscript,
    Template,
    // Block containers
    Body,
    Main,
    Article,
    Section,
    Header,
    Footer,
    Nav,
    Aside,
    Div,
    P,
    Center,
    Figure,
    Figcaption,
    Details,
    Summary,
    Blockquote,
    Pre,
    Hr,
    Br,
    // Headings
    H1,
    H2,
    H3,
    H4,
    H5,
    H6,
    // Lists
    Ul,
    Ol,
    Li,
    Dl,
    Dt,
    Dd,
    // Tables
    Table,
    Thead,
    Tbody,
    Tfoot,
    Tr,
    Th,
    Td,
    Caption,
    // Media
    Picture,
    Source,
    Img,
    Svg,
    // Inline
    A,
    Strong,
    B,
    Em,
    I,
    Code,
    Kbd,
    Samp,
    Var,
    S,
    Del,
    U,
    Ins,
    Mark,
    Small,
    Sub,
    Sup,
    Span,
    Abbr,
    Time,
    Q,
    // Void & other
    Area,
    Base,
    Col,
    Embed,
    Input,
    Param,
    Track,
    Wbr,
    Unknown,
}

impl Tag {
    /// Classify an HTML tag name (ASCII case-insensitive).
    pub fn from_name(raw: &str) -> Self {
        let mut buf = [0u8; 16];
        let bytes = raw.as_bytes();
        if bytes.len() > buf.len() {
            return Self::Unknown;
        }
        for (dst, &src) in buf.iter_mut().zip(bytes.iter()) {
            *dst = src.to_ascii_lowercase();
        }
        let lower = buf
            .get(..bytes.len())
            .and_then(|s| core::str::from_utf8(s).ok())
            .unwrap_or("");
        match lower {
            "html" => Self::Html,
            "head" => Self::Head,
            "title" => Self::Title,
            "meta" => Self::Meta,
            "link" => Self::Link,
            "style" => Self::Style,
            "script" => Self::Script,
            "noscript" => Self::Noscript,
            "template" => Self::Template,
            "body" => Self::Body,
            "main" => Self::Main,
            "article" => Self::Article,
            "section" => Self::Section,
            "header" => Self::Header,
            "footer" => Self::Footer,
            "nav" => Self::Nav,
            "aside" => Self::Aside,
            "div" => Self::Div,
            "p" => Self::P,
            "center" => Self::Center,
            "figure" => Self::Figure,
            "figcaption" => Self::Figcaption,
            "details" => Self::Details,
            "summary" => Self::Summary,
            "blockquote" => Self::Blockquote,
            "pre" => Self::Pre,
            "hr" => Self::Hr,
            "br" => Self::Br,
            "h1" => Self::H1,
            "h2" => Self::H2,
            "h3" => Self::H3,
            "h4" => Self::H4,
            "h5" => Self::H5,
            "h6" => Self::H6,
            "ul" => Self::Ul,
            "ol" => Self::Ol,
            "li" => Self::Li,
            "dl" => Self::Dl,
            "dt" => Self::Dt,
            "dd" => Self::Dd,
            "table" => Self::Table,
            "thead" => Self::Thead,
            "tbody" => Self::Tbody,
            "tfoot" => Self::Tfoot,
            "tr" => Self::Tr,
            "th" => Self::Th,
            "td" => Self::Td,
            "caption" => Self::Caption,
            "picture" => Self::Picture,
            "source" => Self::Source,
            "img" => Self::Img,
            "svg" => Self::Svg,
            "a" => Self::A,
            "strong" => Self::Strong,
            "b" => Self::B,
            "em" => Self::Em,
            "i" => Self::I,
            "code" => Self::Code,
            "kbd" => Self::Kbd,
            "samp" => Self::Samp,
            "var" => Self::Var,
            "s" | "strike" => Self::S,
            "del" => Self::Del,
            "u" => Self::U,
            "ins" => Self::Ins,
            "mark" => Self::Mark,
            "small" => Self::Small,
            "sub" => Self::Sub,
            "sup" => Self::Sup,
            "span" => Self::Span,
            "abbr" => Self::Abbr,
            "time" => Self::Time,
            "q" => Self::Q,
            "area" => Self::Area,
            "base" => Self::Base,
            "col" => Self::Col,
            "embed" => Self::Embed,
            "input" => Self::Input,
            "param" => Self::Param,
            "track" => Self::Track,
            "wbr" => Self::Wbr,
            _ => Self::Unknown,
        }
    }

    /// True for HTML5 void elements that never have children or a closing tag.
    pub const fn is_void(self) -> bool {
        matches!(
            self,
            Self::Area
                | Self::Base
                | Self::Br
                | Self::Col
                | Self::Embed
                | Self::Hr
                | Self::Img
                | Self::Input
                | Self::Link
                | Self::Meta
                | Self::Param
                | Self::Source
                | Self::Track
                | Self::Wbr
        )
    }

    /// True for non-visual elements whose subtrees are skipped during document rendering.
    pub const fn is_non_visual(self) -> bool {
        matches!(
            self,
            Self::Head | Self::Style | Self::Script | Self::Template | Self::Title | Self::Meta | Self::Link
        )
    }

    /// True for block-level tags that implicitly close an open `<p>`.
    pub const fn closes_p(self) -> bool {
        matches!(
            self,
            Self::Article
                | Self::Aside
                | Self::Blockquote
                | Self::Center
                | Self::Details
                | Self::Div
                | Self::Dl
                | Self::Figure
                | Self::Footer
                | Self::H1
                | Self::H2
                | Self::H3
                | Self::H4
                | Self::H5
                | Self::H6
                | Self::Header
                | Self::Hr
                | Self::Main
                | Self::Nav
                | Self::Ol
                | Self::P
                | Self::Pre
                | Self::Section
                | Self::Table
                | Self::Ul
        )
    }

    /// Heading level `1..=6`, if this tag is `<h1>`..`<h6>`.
    pub const fn heading_level(self) -> Option<u8> {
        if let Self::H1 = self {
            Some(1)
        } else if let Self::H2 = self {
            Some(2)
        } else if let Self::H3 = self {
            Some(3)
        } else if let Self::H4 = self {
            Some(4)
        } else if let Self::H5 = self {
            Some(5)
        } else if let Self::H6 = self {
            Some(6)
        } else {
            None
        }
    }
}

/// Decoded HTML attribute stored in [`Document::attrs`].
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct Attr {
    pub name: String,
    pub value: String,
}

/// Node payload inside [`Document::nodes`].
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub enum NodeKind {
    Document,
    Element {
        tag: Tag,
        tag_name: String,
        attr_start: u32,
        attr_len: u32,
    },
    Text(String),
    Comment,
}

/// One node in the flat sibling-linked DOM arena.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct Node {
    pub parent: Option<NodeId>,
    pub first_child: Option<NodeId>,
    pub last_child: Option<NodeId>,
    pub next_sibling: Option<NodeId>,
    pub kind: NodeKind,
}

/// Media attributes borrowed from the selected `<picture>` or `<img>`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PictureChoice<'doc> {
    pub src: &'doc str,
    pub alt: &'doc str,
    pub width: Option<u32>,
    pub height: Option<u32>,
}

/// Arena-allocated HTML5 DOM tree.
#[blaze::linear]
pub struct Document {
    pub nodes: Vec<Node>,
    pub attrs: Vec<Attr>,
    pub truncated: bool,
}

impl<'a> DropWith<Alloc<'a>> for Attr {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.value.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for NodeKind {
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Text(text) | Self::Element { tag_name: text, .. } => text.drop_with(alloc),
            Self::Document | Self::Comment => {}
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for Node {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.kind.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for Document {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.nodes.drop_with_alloc_elems(alloc);
        self.attrs.drop_with_alloc_elems(alloc);
    }
}

impl Document {
    /// Look up a node by [`NodeId`].
    #[inline]
    pub fn node(&self, id: NodeId) -> Option<&Node> {
        self.nodes.get(id.index())
    }

    // Public arenas may have reordered IDs. Parent checks prevent re-entry from the root;
    // a second cursor moving twice as fast detects sibling cycles without a visited set.
    pub(crate) fn children(&self, parent: NodeId) -> impl Iterator<Item = (NodeId, &Node)> {
        let mut next = self.node(parent).and_then(|node| node.first_child);
        let mut fast = next;
        core::iter::from_fn(move || {
            let id = next.take()?;
            let child = self.node(id)?;
            if id == NodeId::ROOT || child.parent != Some(parent) {
                return None;
            }
            next = child.next_sibling;
            for _ in 0..2 {
                fast = fast.and_then(|cid| self.node(cid)).and_then(|node| node.next_sibling);
            }
            if fast == next {
                next = None;
            }
            Some((id, child))
        })
    }

    /// Borrow all attributes of element `id`.
    pub fn element_attrs(&self, id: NodeId) -> &[Attr] {
        let Some(node) = self.node(id) else {
            return &[];
        };
        let NodeKind::Element { attr_start, attr_len, .. } = node.kind else {
            return &[];
        };
        let start = usize::try_from(attr_start).unwrap_or(0);
        let len = usize::try_from(attr_len).unwrap_or(0);
        let end = start.saturating_add(len);
        self.attrs.get(start..end).unwrap_or(&[])
    }

    /// Find attribute value by lowercase name on element `id`.
    pub fn attr(&self, id: NodeId, name: &str) -> Option<&str> {
        for a in self.element_attrs(id) {
            if a.name.as_str().eq_ignore_ascii_case(name) {
                return Some(a.value.as_str());
            }
        }
        None
    }

    /// Extract explicit text alignment from `align="..."`, `<center>`, or `style="text-align: ..."`.
    pub fn element_align(&self, id: NodeId) -> Option<TextAlign> {
        if matches!(self.node(id)?.kind, NodeKind::Element { tag: Tag::Center, .. }) {
            return Some(TextAlign::Center);
        }
        if let Some(a) = self.attr(id, "align") {
            let trimmed = a.trim();
            if trimmed.eq_ignore_ascii_case("center") {
                return Some(TextAlign::Center);
            }
            if trimmed.eq_ignore_ascii_case("right") {
                return Some(TextAlign::Right);
            }
            if trimmed.eq_ignore_ascii_case("left") {
                return Some(TextAlign::Left);
            }
        }
        if let Some(style) = self.attr(id, "style") {
            for decl in style.split(';') {
                if let Some((_, v)) = decl.split_once(':')
                    .filter(|(k, _)| k.trim().eq_ignore_ascii_case("text-align"))
                {
                    let val = v.trim();
                    if val.eq_ignore_ascii_case("center") {
                        return Some(TextAlign::Center);
                    }
                    if val.eq_ignore_ascii_case("right") {
                        return Some(TextAlign::Right);
                    }
                    if val.eq_ignore_ascii_case("left") {
                        return Some(TextAlign::Left);
                    }
                }
            }
        }
        None
    }

    /// Resolve a `<picture>` element for `scheme`, selecting a matching `<source media="..." srcset="...">`
    /// over the fallback `<img>` child while preserving `alt`, `width`, and `height`.
    pub fn resolve_picture(&self, picture_id: NodeId, scheme: ColorScheme) -> Option<PictureChoice<'_>> {
        let mut matched_src: Option<&str> = None;
        let mut fallback_img: Option<NodeId> = None;

        for (cid, child) in self.children(picture_id) {
            if let NodeKind::Element { tag, .. } = child.kind {
                if tag == Tag::Source && matched_src.is_none() {
                    let media = self.attr(cid, "media").unwrap_or("");
                    if media_matches_scheme(media, scheme) {
                        matched_src = self.attr(cid, "srcset").and_then(first_srcset_url)
                            .filter(|url| crate::href::safe_href(url) == *url);
                    }
                } else if tag == Tag::Img && fallback_img.is_none() {
                    fallback_img = Some(cid);
                }
            }
        }

        let img_id = fallback_img;
        let src = matched_src
            .or_else(|| img_id.and_then(|id| self.attr(id, "src"))
                .filter(|url| crate::href::safe_href(url) == *url))
            .unwrap_or("");
        if src.is_empty() {
            return None;
        }
        let alt = img_id.and_then(|id| self.attr(id, "alt")).unwrap_or("");
        let width = img_id.and_then(|id| self.attr(id, "width")).and_then(parse_px_dim);
        let height = img_id.and_then(|id| self.attr(id, "height")).and_then(parse_px_dim);
        Some(PictureChoice { src, alt, width, height })
    }

    /// Resolve a standalone `<img>` element into [`PictureChoice`].
    pub fn resolve_img(&self, img_id: NodeId) -> Option<PictureChoice<'_>> {
        let src = self.attr(img_id, "src")
            .filter(|url| crate::href::safe_href(url) == *url)
            .unwrap_or("");
        let alt = self.attr(img_id, "alt").unwrap_or("");
        if src.is_empty() && alt.is_empty() {
            return None;
        }
        Some(PictureChoice {
            src,
            alt,
            width: self.attr(img_id, "width").and_then(parse_px_dim),
            height: self.attr(img_id, "height").and_then(parse_px_dim),
        })
    }

    fn append_node(&mut self, parent: NodeId, #[blaze::consumes] kind: NodeKind) -> Result<Option<NodeId>, AllocFailure> using alloc: Alloc<'_> {
        let Ok(next_idx) = u32::try_from(self.nodes.len()) else {
            kind.drop_with(alloc);
            self.truncated = true;
            return Ok(None);
        };
        let new_id = NodeId(next_idx);
        crate::push_owned(&mut self.nodes, Node {
            parent: Some(parent),
            first_child: None,
            last_child: None,
            next_sibling: None,
            kind,
        })?;
        let prev_last = self.nodes.get(parent.index()).and_then(|p| p.last_child);
        if let Some(prev_id) = prev_last {
            if let Some(prev) = self.nodes.get_mut_at(prev_id.index()) {
                prev.next_sibling = Some(new_id);
            }
            if let Some(p) = self.nodes.get_mut_at(parent.index()) {
                p.last_child = Some(new_id);
            }
        } else if let Some(p) = self.nodes.get_mut_at(parent.index()) {
            p.first_child = Some(new_id);
            p.last_child = Some(new_id);
        }
        Ok(Some(new_id))
    }
}

/// Parse an HTML5 document or fragment into an arena [`Document`] using `alloc`.
/// With custom depths above the shipped limit, repeated unmatched end tags
/// may exhaust the linear ancestor search budget and mark the document truncated.
pub fn parse_html(src: &str, limits: HtmlLimits) -> Result<Document, AllocFailure> using alloc: Alloc<'_> {
    BrandedAlloc::scope(alloc, |cx| parse_html_scoped(src, limits, cx))
}

fn parse_html_scoped(
    src: &str,
    limits: HtmlLimits,
    cx: &BrandedAlloc<'_, Alloc<'_>>,
) -> Result<Document, AllocFailure> using alloc: Alloc<'_> {
    let doc = Document { nodes: Vec::new(), attrs: Vec::new(), truncated: limits.max_nodes == 0 };
    if limits.max_nodes == 0 {
        return Ok(doc);
    }
    let mut doc = LinearGuard::new(doc, |d| d.drop_with(alloc));
    crate::push_owned(&mut doc.nodes, Node {
        parent: None,
        first_child: None,
        last_child: None,
        next_sibling: None,
        kind: NodeKind::Document,
    })?;
    let mut open = LinearGuard::new(BrandedVec::<(NodeId, Tag)>::new(), |v| v.free(cx));
    open.try_push(cx, (NodeId::ROOT, Tag::Html)).map_err(|e| e.why)?;

    let mut tok = Tokenizer::new(src);
    // Successful searches pop every inspected element, so its opening tag
    // pays for the lookup. Bound repeated misses beyond the shipped depth
    // too, including case-insensitive comparisons of long custom names.
    let mut search_left = src.len();
    'tokens: while tok.position() < src.len() {
        if doc.nodes.len() >= limits.max_nodes {
            doc.truncated = true;
            break;
        }
        let Some(token) = tok.try_next_token(limits.max_attrs_per_tag)? else {
            break;
        };
        match token {
            Token::Doctype(_) | Token::Comment(_) => {}
            Token::Text(raw) => {
                if raw.is_empty() {
                    continue;
                }
                // Script and style are raw text. Title and textarea still decode references.
                let decoded = if matches!(open.last(), Some(&(_, Tag::Script | Tag::Style))) {
                    String::try_from_str(raw)?
                } else {
                    decode_entities(raw)?
                };
                let parent = open.last().map_or(NodeId::ROOT, |&(id, _)| id);
                if doc.append_node(parent, NodeKind::Text(decoded))?.is_none() {
                    break;
                }
            }
            Token::StartTag { name, attrs, self_closing } => {
                let tag = Tag::from_name(name);
                apply_implicit_closes(&mut open, tag);

                // Flattening would expose descendants of non-visual elements as siblings.
                // HTML ignores a trailing slash on hidden containers and RCDATA elements.
                // Keep their contents inside the element even for e.g. `<script/>`.
                let opens = !tag.is_void()
                    && (!self_closing || tag.is_non_visual() || name.eq_ignore_ascii_case("textarea"));
                if opens && self_closing {
                    tok.enter_text_mode(name);
                }
                // The root occupies one slot, so open.len() is the incoming element's depth.
                if opens && open.len() > limits.max_depth {
                    attrs.drop_with(alloc);
                    doc.truncated = true;
                    break;
                }
                let attrs = LinearGuard::new(attrs, |v| v.drop_with(alloc));
                let (Ok(attr_start), Ok(attr_count)) = (u32::try_from(doc.attrs.len()), u32::try_from(attrs.len())) else {
                    doc.truncated = true;
                    break;
                };
                for raw_attr in attrs.iter() {
                    let mut lname = LinearGuard::new(String::try_from_str(raw_attr.name)?, |s| s.drop_with(alloc));
                    lname.as_mut_str().make_ascii_lowercase();
                    let val = decode_entities(raw_attr.value)?;
                    crate::push_owned(&mut doc.attrs, Attr { name: LinearGuard::dismiss(lname), value: val })?;
                }
                drop(attrs);
                let mut tag_name = String::try_from_str(name)?;
                tag_name.as_mut_str().make_ascii_lowercase();

                let parent = open.last().map_or(NodeId::ROOT, |&(id, _)| id);
                let Some(new_id) = doc.append_node(
                    parent,
                    NodeKind::Element { tag, tag_name, attr_start, attr_len: attr_count },
                )? else {
                    break;
                };
                if opens {
                    open.try_push(cx, (new_id, tag)).map_err(|e| e.why)?;
                }
            }
            Token::EndTag { name } => {
                let tag = Tag::from_name(name);
                if tag.is_void() {
                    continue;
                }
                // Find the closest matching open ancestor (above the document root at index 0).
                let mut match_idx: Option<usize> = None;
                let mut idx = open.len();
                while idx > 1 {
                    idx = idx.saturating_sub(1);
                    if let Some(&(nid, open_tag)) = open.get(idx) {
                        let (matched, cost) = if tag != Tag::Unknown {
                            (open_tag == tag, 1)
                        } else if let Some(Node { kind: NodeKind::Element { tag_name, .. }, .. }) = doc.node(nid) {
                            if tag_name.len() == name.len() {
                                (tag_name.as_str().eq_ignore_ascii_case(name), name.len().saturating_add(1))
                            } else {
                                (false, 1)
                            }
                        } else {
                            (false, 1)
                        };
                        if open.len().saturating_sub(idx) > HtmlLimits::SHIPPED.max_depth {
                            let Some(left) = search_left.checked_sub(cost) else {
                                doc.truncated = true;
                                break 'tokens;
                            };
                            search_left = left;
                        }
                        if matched {
                            match_idx = Some(idx);
                            break;
                        }
                    }
                }
                if let Some(cut) = match_idx {
                    while open.len() > cut {
                        let _ = open.pop();
                    }
                }
            }
        }
    }

    drop(open);
    Ok(LinearGuard::dismiss(doc))
}

fn apply_implicit_closes(open: &mut BrandedVec<'_, (NodeId, Tag)>, incoming: Tag) {
    if incoming.closes_p() && matches!(open.last(), Some(&(_, Tag::P))) {
        let _ = open.pop();
    }
    if matches!((incoming, open.last()),
        (Tag::Li, Some(&(_, Tag::Li)))
        | (Tag::Dt | Tag::Dd, Some(&(_, Tag::Dt | Tag::Dd)))
        | (Tag::Td | Tag::Th, Some(&(_, Tag::Td | Tag::Th)))
    ) {
        let _ = open.pop();
    } else if incoming == Tag::Tr {
        while let Some(&(_, Tag::Td | Tag::Th | Tag::Tr)) = open.last() {
            let _ = open.pop();
        }
    } else if matches!(incoming, Tag::Thead | Tag::Tbody | Tag::Tfoot) {
        while let Some(&(_, Tag::Td | Tag::Th | Tag::Tr | Tag::Thead | Tag::Tbody | Tag::Tfoot)) =
            open.last()
        {
            let _ = open.pop();
        }
    }
}

fn media_matches_scheme(media: &str, scheme: ColorScheme) -> bool {
    let trimmed = media.trim();
    if trimmed.is_empty() {
        return true;
    }
    let has_dark = contains_ascii_ci(trimmed, "prefers-color-scheme")
        && contains_ascii_ci(trimmed, "dark");
    let has_light = contains_ascii_ci(trimmed, "prefers-color-scheme")
        && contains_ascii_ci(trimmed, "light");
    match scheme {
        ColorScheme::Dark => has_dark || !has_light,
        ColorScheme::Light => has_light || !has_dark,
    }
}

fn first_srcset_url(srcset: &str) -> Option<&str> {
    let first_entry = srcset.split(',').next()?.trim();
    let url = first_entry.split_whitespace().next()?.trim();
    if url.is_empty() { None } else { Some(url) }
}

fn parse_px_dim(raw: &str) -> Option<u32> {
    let trimmed = raw.trim().trim_end_matches("px").trim();
    if trimmed.is_empty() {
        return None;
    }
    let int_part = trimmed.split('.').next().unwrap_or(trimmed);
    int_part.parse::<u32>().ok().filter(|&v| v > 0)
}

fn contains_ascii_ci(haystack: &str, needle: &str) -> bool {
    let h = haystack.as_bytes();
    let n = needle.as_bytes();
    if n.is_empty() {
        return true;
    }
    if n.len() > h.len() {
        return false;
    }
    let limit = h.len().saturating_sub(n.len());
    let mut i = 0usize;
    while i <= limit {
        let mut matched = true;
        let mut j = 0usize;
        while j < n.len() {
            let hb = h.get(i.saturating_add(j)).copied().unwrap_or(0);
            let nb = n.get(j).copied().unwrap_or(0);
            if !hb.eq_ignore_ascii_case(&nb) {
                matched = false;
                break;
            }
            j = j.saturating_add(1);
        }
        if matched {
            return true;
        }
        i = i.saturating_add(1);
    }
    false
}
