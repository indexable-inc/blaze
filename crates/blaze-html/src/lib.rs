//! `blaze-html`: `#![no_std]` `#![blaze::sans_io]` `#![forbid(unsafe_code)]` HTML5 tokenizer,
//! flat arena-indexed DOM, and layout-ready visual document renderer.
//!
//! Designed for both standalone `.html` documents and embedded HTML inside Markdown (`README.md`,
//! `<picture>` dark/light theme selection, `<p align="center">`, `<h3 align="center">`, `<code>`,
//! `<kbd>`, `<br>`, `<a href="...">`, `<table>`, `<details>`, `<ul>`/`<ol>`, HTML comments &
//! character entities). Every allocation goes through the caller's [`blaze_own::Alloc`], and every
//! traversal uses an explicit worklist bounded by [`HtmlLimits`]. Parsing and rendering report
//! allocation failures. The shell's streaming token and entity sinks retain infallible growth.
//!
//! Use [`blaze_own::DropWith::drop_with`] with the original allocator for owned tokens, documents,
//! and decoded strings. Picture choices borrow the document. Release rendered block vectors with `drop_with_alloc_elems`
//! so that nested spans and table cells are released too.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec};

// A failed push returns the still-owned element, outside the guarded vector.
fn push_owned<'a, T: DropWith<Alloc<'a>>>(out: &mut Vec<T>, #[blaze::consumes] value: T) -> Result<(), AllocFailure>
using alloc: Alloc<'a> {
    out.try_push(value).map_err(|refused| {
        refused.value.drop_with(alloc);
        refused.why
    })
}

pub mod dom;
pub mod entities;
mod href;
pub mod render;
pub mod tokenizer;

#[cfg(test)]
mod tests;

pub use crate::dom::{
    Attr, ColorScheme, Document, HtmlLimits, Node, NodeId, NodeKind, PictureChoice, Tag,
    TextAlign, parse_html,
};
pub use crate::entities::decode_entities;
pub use crate::href::safe_href;
pub use crate::render::{
    InlineStyle, RenderBlock, RenderSpan, RenderTable, render_document, render_html,
};
pub use crate::tokenizer::{RawAttr, Token, Tokenizer};
