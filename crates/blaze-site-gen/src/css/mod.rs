//! Typed Blaze CSS stylesheet builder (`#![no_std]`, zero hand-written `.css` files).
//!
//! Generates every stylesheet shipped in `site/dist/`:
//! - `site.css` (fonts + design tokens + syntax roles + docs base/blocks/shell)
//! - `blaze-home.css` (fonts + homepage & charter isometric pixel-art manual system)
//! - `explore/explore.css` (WebGPU timeline/explorer canvas chrome)
//! - `graph/graph.css` (force-directed code graph chrome)

mod docs;
mod fire;
mod guide;
mod home;
mod throughput;

use blaze_own::{Alloc, AllocFailure};
use crate::RenderBuffer;

/// One CSS `@font-face` declaration.
#[derive(Clone, Copy)]
pub struct FontFace {
    pub family: &'static str,
    pub src_woff2: &'static str,
    pub weight: &'static str,
    pub display: &'static str,
}

/// Typed CSS builder over a fallible render buffer.
pub struct CssSheet<'a> {
    buf: RenderBuffer<'a>,
}

impl<'a> CssSheet<'a> {
    pub fn new_in(cap: usize, alloc: Alloc<'a>) -> Self {
        Self { buf: RenderBuffer::new_in(cap, alloc) }
    }

    // The surrounding single quotes belong to the declaration, not the value.
    fn string_content(&mut self, value: &str) {
        for ch in value.chars() {
            match ch {
                '\'' => self.buf.push_str("\\'"),
                '\\' => self.buf.push_str("\\\\"),
                '<' => self.buf.push_str("\\3c "),
                '>' => self.buf.push_str("\\3e "),
                '\n' => self.buf.push_str("\\a "),
                '\r' => self.buf.push_str("\\d "),
                '\u{c}' => self.buf.push_str("\\c "),
                '\0' => self.buf.push('\u{fffd}'),
                c => self.buf.push(c),
            }
        }
    }

    pub fn font_face(&mut self, f: FontFace) -> &mut Self {
        self.buf.push_str("@font-face{font-family:'");
        self.string_content(f.family);
        self.buf.push_str("';src:url('");
        self.string_content(crate::href::safe_href(f.src_woff2));
        self.buf.push_str("') format('woff2');font-weight:");
        self.buf.push_str(f.weight);
        self.buf.push_str(";font-style:normal;font-display:");
        self.buf.push_str(f.display);
        self.buf.push_str("}\n");
        self
    }

    pub fn rule(&mut self, selector: &str, decls: &[(&str, &str)]) -> &mut Self {
        self.buf.push_str(selector);
        self.buf.push('{');
        for (i, &(prop, val)) in decls.iter().enumerate() {
            if i > 0 {
                self.buf.push(';');
            }
            self.buf.push_str(prop);
            self.buf.push(':');
            self.buf.push_str(val);
        }
        self.buf.push_str("}\n");
        self
    }

    pub fn at_block<F>(&mut self, header: &str, f: F) -> &mut Self
    where
        F: FnOnce(&mut Self),
    {
        self.buf.push_str(header);
        self.buf.push_str("{\n");
        f(self);
        self.buf.push_str("}\n");
        self
    }

    pub fn media<F>(&mut self, query: &str, f: F) -> &mut Self
    where
        F: FnOnce(&mut Self),
    {
        self.buf.push_str("@media ");
        self.buf.push_str(query);
        self.buf.push_str("{\n");
        f(self);
        self.buf.push_str("}\n");
        self
    }

    pub fn container<F>(&mut self, query: &str, f: F) -> &mut Self
    where
        F: FnOnce(&mut Self),
    {
        self.buf.push_str("@container ");
        self.buf.push_str(query);
        self.buf.push_str("{\n");
        f(self);
        self.buf.push_str("}\n");
        self
    }

    pub fn keyframes(&mut self, name: &str, stops: &[(&str, &[(&str, &str)])]) -> &mut Self {
        self.buf.push_str("@keyframes ");
        self.buf.push_str(name);
        self.buf.push('{');
        for &(stop, decls) in stops {
            self.buf.push_str(stop);
            self.buf.push('{');
            for (i, &(prop, val)) in decls.iter().enumerate() {
                if i > 0 {
                    self.buf.push(';');
                }
                self.buf.push_str(prop);
                self.buf.push(':');
                self.buf.push_str(val);
            }
            self.buf.push('}');
        }
        self.buf.push_str("}\n");
        self
    }

    pub fn finish(self) -> Result<RenderBuffer<'a>, AllocFailure> {
        self.buf.as_str()?;
        Ok(self.buf)
    }
}

/// Shared fire wordmark. The source pixel grid is 43 × 23.
pub(crate) fn write_wordmark(s: &mut CssSheet<'_>) {
    s.rule(".logo-mark,.logo-mark img", &[("display", "block")]);
    s.rule(".logo-mark img", &[("width", "86px"), ("height", "auto"), ("image-rendering", "pixelated")]);
}

/// Shared web fonts used by docs and homepage stylesheets.
pub(crate) fn write_fonts(s: &mut CssSheet<'_>) {
    s.font_face(FontFace {
        family: "Inter",
        src_woff2: "fonts/InterVariable-latin.woff2",
        weight: "100 900",
        display: "swap",
    });
    s.font_face(FontFace {
        family: "Berkeley Mono",
        src_woff2: "fonts/BerkeleyMono-Variable.woff2",
        weight: "100 700",
        display: "swap",
    });
    s.font_face(FontFace {
        family: "Departure Mono",
        src_woff2: "fonts/DepartureMono-Regular-subset.woff2",
        weight: "400",
        display: "swap",
    });
    s.font_face(FontFace {
        family: "Jersey 10",
        src_woff2: "fonts/Jersey10-Regular-subset.woff2",
        weight: "400",
        display: "block",
    });
    s.font_face(FontFace {
        family: "Jersey 15",
        src_woff2: "fonts/Jersey15-Regular-subset.woff2",
        weight: "400",
        display: "block",
    });
}

/// Generate `dist/site.css` (docs, RFCs, install, 404).
pub fn emit_site_css<'a>(alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, AllocFailure> {
    docs::emit_site_css(alloc)
}

/// Generate `dist/blaze-home.css` (homepage `/` and `/charter`).
pub fn emit_home_css<'a>(alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, AllocFailure> {
    home::emit_home_css(alloc)
}

/// Generate `dist/explore/explore.css` (`/explore`).
pub fn emit_explore_css<'a>(alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, AllocFailure> {
    docs::emit_explore_css(alloc)
}

/// Generate `dist/graph/graph.css` (`/graph`).
pub fn emit_graph_css<'a>(alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, AllocFailure> {
    docs::emit_graph_css(alloc)
}

#[test]
fn css_string_terminates_hex_escapes_before_digits() {
    let inline = blaze_own::Inline::<512>::new();
    let heap = blaze_own::Erased::new(&inline);
    let mut sheet = CssSheet::new_in(0, heap.handle());
    sheet.string_content("</style>9<a");
    assert_eq!(sheet.buf.as_str(), Ok(r"\3c /style\3e 9\3c a"));
}
