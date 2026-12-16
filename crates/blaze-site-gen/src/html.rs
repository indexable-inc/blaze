//! Typed Blaze HTML5 builder & inline markup renderer (`#![no_std]`, zero-framework).
//!
//! Escapes all text and attribute values by construction and supports Blaze doc inline syntax:
//! `` `code` ``, `**strong**`, `*emphasis*`, `[label](url)`, `[[ref_key]]`, and `[label][ref_key]`.

use core::fmt::Write as _;

use blaze_own::{Alloc, String as OwnString, Vec as OwnVec};

use crate::schema::{RefEntry, Served};

/// Escape HTML special characters (`&`, `<`, `>`, `"`) into `out`.
#[inline]
pub fn push_escaped<'a>(out: &mut OwnString<Alloc<'a>>, text: &str) {
    write_escaped(out, text);
}

/// Clean slice-based HTML escaping (preserves UTF-8 in O(n) with minimal copies).
pub fn write_escaped<'a>(out: &mut OwnString<Alloc<'a>>, text: &str) {
    let bytes = text.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let rep = match bytes[i] {
            0 => "\u{fffd}",
            b'&' => "&amp;",
            b'<' => "&lt;",
            b'>' => "&gt;",
            b'"' => "&quot;",
            _ => {
                i += 1;
                continue;
            }
        };
        if start < i {
            out.push_str(&text[start..i]);
        }
        out.push_str(rep);
        i += 1;
        start = i;
    }
    if start < bytes.len() {
        out.push_str(&text[start..]);
    }
}

/// Escape XML text (`&`, `<`, `>`) into `out`.
pub fn write_xml_escaped<'a>(out: &mut OwnString<Alloc<'a>>, text: &str) {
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

/// The mount path also prefixes single-candidate srcset values.
pub(crate) fn mount_path(base: &str) -> Option<&str> {
    if base.is_empty() {
        return Some("");
    }
    if !base.starts_with('/') || crate::href::safe_href(base) != base
        || base.contains(['?', '#', ',', ' '])
    {
        return None;
    }
    Some(base.trim_end_matches('/'))
}

/// Resolve a site-relative href against `Served.base` (`/rfcs/x` -> `/blaze/rfcs/x`).
pub fn write_href<'a>(out: &mut OwnString<Alloc<'a>>, served: Served, path: &str) {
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

/// Typed zero-overhead HTML5 writer over an explicit-allocator `blaze_own::String`.
pub struct HtmlDoc<'a> {
    pub buf: OwnString<Alloc<'a>>,
}

impl<'a> HtmlDoc<'a> {
    pub fn new_in(cap: usize, alloc: Alloc<'a>) -> Self {
        let mut buf = OwnString::with_capacity_in(cap, alloc);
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

    pub fn finish(self) -> OwnString<Alloc<'a>> {
        self.buf
    }
}

/// Citation table accumulated while rendering one document page.
pub struct Citations<'a> {
    pub refs: &'a [RefEntry],
    pub order: OwnVec<&'static str, Alloc<'a>>,
}

impl<'a> Citations<'a> {
    pub fn new(refs: &'a [RefEntry], alloc: Alloc<'a>) -> Self {
        Self { refs, order: OwnVec::new_in(alloc) }
    }

    pub fn cite(&mut self, key: &'static str) -> Option<(usize, &'a RefEntry)> {
        let entry = self.refs.iter().find(|r| r.key == key)?;
        if let Some(pos) = self.order.as_slice().iter().position(|&k| k == key) {
            return Some((pos + 1, entry));
        }
        self.order.push(key);
        Some((self.order.len(), entry))
    }

    pub fn cite_str(&mut self, key: &str) -> Option<(usize, &'a RefEntry)> {
        let entry = self.refs.iter().find(|r| r.key == key)?;
        self.cite(entry.key)
    }
}

/// Render Blaze inline markup (`` `code` ``, `**strong**`, `*em*`, `[label](href)`, `[[ref]]`,
/// `[label][ref]`) into `out`, recording any cited references in `cites`.
pub fn render_inline<'a>(
    text: &str,
    served: Served,
    cites: &mut Citations<'a>,
    out: &mut OwnString<Alloc<'a>>,
) {
    render_inline_at(text, served, cites, out, 0);
}

const MAX_INLINE_DEPTH: usize = 32;

// Searches for each delimiter start monotonically later. Cache hits as well as
// misses because a closing bracket need not introduce a valid link.
fn closing(text: &str, start: usize, delimiter: &str, next: &mut usize) -> Option<usize> {
    if *next < start {
        *next = match text[start..].find(delimiter) {
            Some(offset) => start + offset,
            None => text.len(),
        };
    }
    if *next == text.len() { None } else { Some(*next - start) }
}

fn render_inline_at<'a>(
    text: &str,
    served: Served,
    cites: &mut Citations<'a>,
    out: &mut OwnString<Alloc<'a>>,
    depth: usize,
) {
    if depth >= MAX_INLINE_DEPTH {
        write_escaped(out, text);
        return;
    }
    let mut next_double = 0;
    let mut next_bracket = 0;
    let mut next_paren = 0;
    let mut next_ref = 0;
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        // Inline code: `...`
        if bytes[i] == b'`' {
            if let Some(rel_end) = text[i + 1..].find('`') {
                let code = &text[i + 1..i + 1 + rel_end];
                out.push_str("<code>");
                write_escaped(out, code);
                out.push_str("</code>");
                i += rel_end + 2;
                continue;
            }
        }
        // Bold: **...**
        if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'*' {
            if let Some(rel_end) = text[i + 2..].find("**") {
                let inner = &text[i + 2..i + 2 + rel_end];
                out.push_str("<strong>");
                render_inline_at(inner, served, cites, out, depth + 1);
                out.push_str("</strong>");
                i += rel_end + 4;
                continue;
            }
        }
        // Emphasis: *...*
        if bytes[i] == b'*' {
            if let Some(rel_end) = text[i + 1..].find('*') {
                let inner = &text[i + 1..i + 1 + rel_end];
                out.push_str("<em>");
                render_inline_at(inner, served, cites, out, depth + 1);
                out.push_str("</em>");
                i += rel_end + 2;
                continue;
            }
        }
        // Inline reference: [[key]]
        if bytes[i] == b'[' && i + 1 < len && bytes[i + 1] == b'[' {
            if let Some(rel_end) = closing(text, i + 2, "]]", &mut next_double) {
                let key = &text[i + 2..i + 2 + rel_end];
                if let Some((num, entry)) = cites.cite_str(key) {
                    out.push_str("<a href=\"");
                    write_href(out, served, entry.href);
                    out.push_str("\" target=\"_blank\" rel=\"noopener noreferrer\">");
                    write_escaped(out, entry.label);
                    out.push_str("</a><sup class=\"cite\"><a href=\"#ref-");
                    write_escaped(out, entry.key);
                    out.push_str("\">[");
                    let _ = write!(out, "{num}");
                    out.push_str("]</a></sup>");
                } else {
                    write_escaped(out, key);
                }
                i += rel_end + 4;
                continue;
            }
        }
        // Link: [label](href) or [label][ref]
        if bytes[i] == b'[' {
            if let Some(close_bracket) = closing(text, i + 1, "]", &mut next_bracket) {
                let label = &text[i + 1..i + 1 + close_bracket];
                let after = i + 2 + close_bracket;
                if after < len && bytes[after] == b'(' {
                    if let Some(close_paren) = closing(text, after + 1, ")", &mut next_paren) {
                        let href = &text[after + 1..after + 1 + close_paren];
                        let external = href.starts_with("https://") || href.starts_with("http://");
                        out.push_str("<a href=\"");
                        write_href(out, served, href);
                        out.push('"');
                        if external {
                            out.push_str(" target=\"_blank\" rel=\"noopener noreferrer\"");
                        }
                        out.push('>');
                        render_inline_at(label, served, cites, out, depth + 1);
                        out.push_str("</a>");
                        i = after + 2 + close_paren;
                        continue;
                    }
                } else if after < len && bytes[after] == b'[' {
                    if let Some(close_ref) = closing(text, after + 1, "]", &mut next_ref) {
                        let key = &text[after + 1..after + 1 + close_ref];
                        if let Some((num, entry)) = cites.cite_str(key) {
                            out.push_str("<a href=\"");
                            write_href(out, served, entry.href);
                            out.push_str("\" target=\"_blank\" rel=\"noopener noreferrer\">");
                            render_inline_at(label, served, cites, out, depth + 1);
                            out.push_str("</a><sup class=\"cite\"><a href=\"#ref-");
                            write_escaped(out, entry.key);
                            out.push_str("\">[");
                            let _ = write!(out, "{num}");
                            out.push_str("]</a></sup>");
                        } else {
                            render_inline_at(label, served, cites, out, depth + 1);
                        }
                        i = after + 2 + close_ref;
                        continue;
                    }
                }
            }
        }
        // Plain character
        let ch = text[i..].chars().next().unwrap_or(' ');
        let mut buf = [0u8; 4];
        write_escaped(out, ch.encode_utf8(&mut buf));
        i += ch.len_utf8();
    }
}
