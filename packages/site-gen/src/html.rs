//! Typed Blaze HTML5 builder & inline markup renderer (`#![no_std]`, zero-framework).
//!
//! Escapes all text and attribute values by construction and supports Blaze doc inline syntax:
//! `` `code` ``, `**strong**`, `*emphasis*`, `[label](url)`, `[[ref_key]]`, and `[label][ref_key]`.

#![expect(blaze::std_use, reason = "RelPath is a pure validator from Blaze's std::safety")]

use blaze_own::cap::Vec;
use blaze_own::text::format_into;
use blaze_own::{Alloc, AllocFailure, DropWith, replace_linear};
use std::safety::RelPath;

use crate::RenderBuffer;
use crate::schema::{RefEntry, Served};

/// Escape HTML text and both attribute quote delimiters into `out`.
#[inline]
pub fn push_escaped<'a>(out: &mut RenderBuffer<'a>, text: &str) {
    write_escaped(out, text);
}

/// Clean slice-based HTML escaping (preserves UTF-8 in O(n) with minimal copies).
pub fn write_escaped<'a>(out: &mut RenderBuffer<'a>, text: &str) {
    let mut start = 0;
    for (i, byte) in text.bytes().enumerate() {
        let rep = match byte {
            0 => "\u{fffd}",
            b'&' => "&amp;",
            b'<' => "&lt;",
            b'>' => "&gt;",
            b'"' => "&quot;",
            b'\'' => "&#39;",
            _ => continue,
        };
        let Some(run) = text.get(start..i) else { return };
        out.push_str(run);
        out.push_str(rep);
        start = i + 1;
    }
    if let Some(tail) = text.get(start..) {
        out.push_str(tail);
    }
}

/// Escape XML text (`&`, `<`, `>`) into `out`.
pub fn write_xml_escaped<'a>(out: &mut RenderBuffer<'a>, text: &str) {
    for ch in text.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '\0'..='\u{8}' | '\u{b}' | '\u{c}' | '\u{e}'..='\u{1f}'
            | '\u{fffe}' | '\u{ffff}' => out.push('\u{fffd}'),
            c => out.push(c),
        }
    }
}

/// Generated names are plain path segments, never percent-encoded URL syntax.
pub(crate) fn site_file(path: &str) -> bool {
    RelPath::parse(path).map_or(false, |file| {
        file.as_str().chars().all(|c| c.is_alphanumeric() || matches!(c, '/' | '-' | '_' | '.' | '~'))
    })
}

/// The mount path also prefixes single-candidate srcset values.
pub(crate) fn mount_path(base: &str) -> Option<&str> {
    if base.is_empty() || base == "/" {
        return Some("");
    }
    let base = base.strip_suffix('/').unwrap_or(base);
    if !site_file(base.strip_prefix('/')?) {
        return None;
    }
    Some(base)
}

#[test]
fn generated_names_and_mounts_use_canonical_segments() {
    assert!(site_file("rfcs/linear-types.html"));
    assert_eq!(mount_path("/blaze/"), Some("/blaze"));
    assert_eq!(mount_path("/"), Some(""));
    for bad in ["", "../a", "a/../b", "/a", "a//b", "a/.", "%2e%2e", "C:/x", "a\\b", "a\0b", "aux.txt", "a/b."] {
        assert!(!site_file(bad));
    }
    for bad in ["//", "/../x", "/a//b", "/x%2fy", "/x,y"] {
        assert_eq!(mount_path(bad), None);
    }
}

/// Resolve a site-relative href against `Served.base` (`/rfcs/x` -> `/blaze/rfcs/x`).
pub fn write_href<'a>(out: &mut RenderBuffer<'a>, served: Served, path: &str) {
    let path = crate::href::safe_href(path);
    if path.starts_with('/') {
        let Some(base) = mount_path(served.base) else {
            out.push('#');
            return;
        };
        write_escaped(out, base);
    }
    write_escaped(out, path);
}

/// Typed HTML5 writer over a fallible render buffer.
pub struct HtmlDoc<'a> {
    pub buf: RenderBuffer<'a>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<HtmlDoc<'static>>() == 40);

impl<'a> HtmlDoc<'a> {
    pub fn new_in(cap: usize, alloc: Alloc<'a>) -> Self {
        let mut buf = RenderBuffer::new_in(cap, alloc);
        buf.push_str("<!doctype html>\n");
        Self { buf }
    }

    pub fn raw(&mut self, s: &str) -> &mut Self {
        self.buf.push_str(s);
        self
    }

    pub fn text(&mut self, s: &str) -> &mut Self {
        write_escaped(&mut self.buf, s);
        self
    }

    pub fn attr(&mut self, name: &str, value: &str) -> &mut Self {
        self.buf.push(' ');
        self.buf.push_str(name);
        self.buf.push_str("=\"");
        let url = ["href", "src", "action", "formaction", "poster", "xlink:href"]
            .iter().any(|key| name.eq_ignore_ascii_case(key));
        write_escaped(&mut self.buf, if url { crate::href::safe_href(value) } else { value });
        self.buf.push('"');
        self
    }

    pub fn open(&mut self, tag: &str) -> &mut Self {
        self.buf.push('<');
        self.buf.push_str(tag);
        self
    }

    pub fn gt(&mut self) -> &mut Self {
        self.buf.push('>');
        self
    }

    pub fn close_void(&mut self) -> &mut Self {
        self.buf.push_str(" />");
        self
    }

    pub fn close(&mut self, tag: &str) -> &mut Self {
        self.buf.push_str("</");
        self.buf.push_str(tag);
        self.buf.push('>');
        self
    }

    pub fn meta(&mut self, name: &str, content: &str) -> &mut Self {
        self.open("meta").attr("name", name).attr("content", content).close_void().raw("\n")
    }

    pub fn meta_prop(&mut self, prop: &str, content: &str) -> &mut Self {
        self.open("meta").attr("property", prop).attr("content", content).close_void().raw("\n")
    }

    pub fn link_stylesheet(&mut self, served: Served, path: &str) -> &mut Self {
        self.buf.push_str("<link rel=\"stylesheet\" href=\"");
        write_href(&mut self.buf, served, path);
        self.buf.push_str("\" />\n");
        self
    }

    pub fn script_module_shim(&mut self, served: Served, shim_path: &str, wasm_path: &str) -> &mut Self {
        self.buf.push_str("<script type=\"module\" src=\"");
        write_href(&mut self.buf, served, shim_path);
        self.buf.push_str("\" data-wasm=\"");
        write_href(&mut self.buf, served, wasm_path);
        self.buf.push_str("\"></script>\n");
        self
    }

    pub fn finish(self) -> Result<RenderBuffer<'a>, AllocFailure> {
        self.buf.as_str()?;
        Ok(self.buf)
    }
}

type CitationSlot<'a> = &'a RefEntry;

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CitationSlot<'static>>() == 8);

/// Citation table accumulated while rendering one document page.
pub struct Citations<'a> {
    pub refs: &'a [RefEntry],
    pub(crate) order: Vec<CitationSlot<'a>>,
    alloc: Alloc<'a>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Citations<'static>>() == 48);

impl<'a> Citations<'a> {
    pub fn new(refs: &'a [RefEntry], alloc: Alloc<'a>) -> Self {
        Self { refs, order: Vec::new(), alloc }
    }

    pub fn cite(&mut self, key: &str) -> Result<Option<(usize, &'a RefEntry)>, AllocFailure> {
        let Some(entry) = self.refs.iter().find(|r| r.key == key) else {
            return Ok(None);
        };
        if let Some(pos) = self.order.as_slice().iter().position(|r| r.key == key) {
            return Ok(Some((pos + 1, entry)));
        }
        with alloc = self.alloc {
            self.order.try_push(entry).map_err(|r| r.why)?;
        }
        Ok(Some((self.order.len(), entry)))
    }
}

impl Drop for Citations<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.order, Vec::new()).drop_with(self.alloc);
    }
}

/// Guide siblings are site pages. Checkout files live on GitHub.
fn write_inline_href(out: &mut RenderBuffer<'_>, served: Served, href: &str) {
    let href = crate::href::safe_href(href);
    let (file, _) = href.split_once('#').unwrap_or((href, ""));
    if file.is_empty() || file.starts_with('/') || file.contains(':') {
        write_href(out, served, href);
    } else if file.ends_with(".md") && !file.contains('/') {
        write_escaped(out, file.trim_end_matches(".md"));
        write_escaped(out, &href[file.len()..]);
    } else {
        out.push_str("https://github.com/indexable-inc/blaze/");
        out.push_str(if file.ends_with('/') { "tree/main/" } else { "blob/main/" });
        let (base, tail) = if let Some(rest) = href.strip_prefix("../../../") {
            ("", rest)
        } else if let Some(rest) = href.strip_prefix("../../") {
            ("packages/", rest)
        } else if let Some(rest) = href.strip_prefix("../") {
            ("packages/site-web/", rest)
        } else {
            ("packages/site-web/guides/", href)
        };
        out.push_str(base);
        write_escaped(out, tail);
    }
}

/// Render Blaze inline markup (`` `code` ``, `**strong**`, `*em*`, `[label](href)`, `[[ref]]`,
/// `[label][ref]`) into `out`, recording any cited references in `cites`.
pub fn render_inline<'a>(
    text: &str,
    served: Served,
    cites: &mut Citations<'a>,
    out: &mut RenderBuffer<'a>,
) -> Result<(), AllocFailure> {
    render_inline_at(text, served, cites, out, 0)?;
    out.as_str().map(|_| ())
}

const MAX_INLINE_DEPTH: usize = 32;

// Searches for each delimiter start monotonically later. Cache hits as well as
// misses because a closing bracket need not introduce a valid link.
fn closing<'t>(text: &'t str, start: usize, delimiter: &str, next: &mut usize) -> Option<(&'t str, usize)> {
    if *next < start {
        *next = match text.get(start..)?.find(delimiter) {
            Some(offset) => start.checked_add(offset)?,
            None => text.len(),
        };
    }
    if *next == text.len() {
        return None;
    }
    Some((text.get(start..*next)?, (*next).checked_add(delimiter.len())?))
}

fn render_inline_at<'a>(
    text: &str,
    served: Served,
    cites: &mut Citations<'a>,
    out: &mut RenderBuffer<'a>,
    depth: usize,
) -> Result<(), AllocFailure> {
    if depth >= MAX_INLINE_DEPTH {
        write_escaped(out, text);
        return Ok(());
    }
    let mut next_double = 0;
    let mut next_bracket = 0;
    let mut next_paren = 0;
    let mut next_ref = 0;

    let mut i = 0usize;

    while let Some(rest) = text.get(i..) {
        // Inline code: `...`
        if let Some(body) = rest.strip_prefix('`') {
            if let Some((code, tail)) = body.split_once('`') {
                out.push_str("<code>");
                write_escaped(out, code);
                out.push_str("</code>");
                i = text.len() - tail.len();
                continue;
            }
        }
        // Bold: **...**
        if let Some(body) = rest.strip_prefix("**") {
            if let Some((inner, tail)) = body.split_once("**") {
                out.push_str("<strong>");
                render_inline_at(inner, served, cites, out, depth + 1)?;
                out.push_str("</strong>");
                i = text.len() - tail.len();
                continue;
            }
        }
        // Emphasis: *...*
        if let Some(body) = rest.strip_prefix('*') {
            if let Some((inner, tail)) = body.split_once('*') {
                out.push_str("<em>");
                render_inline_at(inner, served, cites, out, depth + 1)?;
                out.push_str("</em>");
                i = text.len() - tail.len();
                continue;
            }
        }
        // Inline reference: [[key]]
        if rest.starts_with("[[") {
            if let Some((key, end)) = closing(text, i + 2, "]]", &mut next_double) {
                if let Some((num, entry)) = cites.cite(key)? {
                    out.push_str("<a href=\"");
                    write_href(out, served, entry.href);
                    out.push_str("\" target=\"_blank\" rel=\"noopener noreferrer\">");
                    write_escaped(out, entry.label);
                    out.push_str("</a><sup class=\"cite\"><a href=\"#ref-");
                    write_escaped(out, entry.key);
                    out.push_str("\">[");
                    format_into(out, format_args!("{num}"));
                    out.push_str("]</a></sup>");
                } else {
                    write_escaped(out, key);
                }
                i = end;
                continue;
            }
        }
        // Link: [label](href) or [label][ref]
        if rest.starts_with('[') {
            if let Some((label, after)) = closing(text, i + 1, "]", &mut next_bracket) {
                if text.as_bytes().get(after) == Some(&b'(') {
                    if let Some((href, end)) = closing(text, after + 1, ")", &mut next_paren) {
                        let external = href.starts_with("https://") || href.starts_with("http://");
                        out.push_str("<a href=\"");
                        write_inline_href(out, served, href);
                        out.push('"');
                        if external {
                            out.push_str(" target=\"_blank\" rel=\"noopener noreferrer\"");
                        }
                        out.push('>');
                        render_inline_at(label, served, cites, out, depth + 1)?;
                        out.push_str("</a>");
                        i = end;
                        continue;
                    }
                } else if text.as_bytes().get(after) == Some(&b'[') {
                    if let Some((key, end)) = closing(text, after + 1, "]", &mut next_ref) {
                        if let Some((num, entry)) = cites.cite(key)? {
                            out.push_str("<a href=\"");
                            write_href(out, served, entry.href);
                            out.push_str("\" target=\"_blank\" rel=\"noopener noreferrer\">");
                            render_inline_at(label, served, cites, out, depth + 1)?;
                            out.push_str("</a><sup class=\"cite\"><a href=\"#ref-");
                            write_escaped(out, entry.key);
                            out.push_str("\">[");
                            format_into(out, format_args!("{num}"));
                            out.push_str("]</a></sup>");
                        } else {
                            render_inline_at(label, served, cites, out, depth + 1)?;
                        }
                        i = end;
                        continue;
                    }
                }
            }
        }
        // Plain character
        let Some(ch) = rest.chars().next() else { break };
        let mut buf = [0u8; 4];
        write_escaped(out, ch.encode_utf8(&mut buf));
        i += ch.len_utf8();
    }
    Ok(())
}

#[test]
fn failed_render_rejects_the_prefix_and_releases_it() {
    let inline = blaze_own::Inline::<32>::new();
    let heap = blaze_own::Erased::new(&inline);
    let mut doc = HtmlDoc::new_in(32, heap.handle());
    assert!(doc.buf.as_str().is_ok());
    doc.raw("this fragment exceeds the remaining space");
    let first = doc.buf.as_str().err();
    assert!(first.is_some());
    assert_eq!(inline.used(), 0);
    doc.raw("x");
    assert_eq!(doc.buf.as_str().err(), first);
    assert!(doc.finish().is_err());
    assert_eq!(inline.used(), 0);
}

#[test]
fn html_escapes_both_quotes_between_utf8_runs() {
    let inline = blaze_own::Inline::<512>::new();
    let heap = blaze_own::Erased::new(&inline);
    let mut out = RenderBuffer::new_in(0, heap.handle());
    write_escaped(&mut out, "α'\"β");
    assert_eq!(out.as_str(), Ok("α&#39;&quot;β"));
}
