// Follows `src/tools/rustfmt/src/shape.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use std::borrow::Cow;
use core::cmp::min;
use core::ops::{Add, Sub};

use crate::span::Span;

use crate::Config;
use crate::rewrite::ExceedsMaxWidthError;

#[derive(Copy, Clone, Debug)]
pub(crate) struct Indent {
    // Width of the block indent, in characters. Must be a multiple of
    // Config::tab_spaces.
    pub(crate) block_indent: usize,
    // Alignment in characters.
    pub(crate) alignment: usize,
}

const INDENT_BUFFER: &str =
    "\n                                                                                ";

impl Indent {
    pub(crate) fn new(block_indent: usize, alignment: usize) -> Indent {
        Indent {
            block_indent,
            alignment,
        }
    }

    pub(crate) fn from_width(config: &Config, width: usize) -> Indent {
        if config.hard_tabs() {
            let alignment = width % config.tab_spaces().max(1);
            Indent::new(width - alignment, alignment)
        } else {
            Indent::new(width, 0)
        }
    }

    pub(crate) fn empty() -> Indent {
        Indent::new(0, 0)
    }

    pub(crate) fn block_only(&self) -> Indent {
        Indent {
            block_indent: self.block_indent,
            alignment: 0,
        }
    }

    pub(crate) fn block_indent(mut self, config: &Config) -> Indent {
        self.block_indent = self.block_indent.saturating_add(config.tab_spaces());
        self
    }

    pub(crate) fn block_unindent(mut self, config: &Config) -> Indent {
        if self.block_indent < config.tab_spaces() {
            Indent::new(self.block_indent, 0)
        } else {
            self.block_indent -= config.tab_spaces();
            self
        }
    }

    pub(crate) fn width(&self) -> usize {
        self.block_indent.saturating_add(self.alignment)
    }

    pub(crate) fn to_string(&self, config: &Config) -> Cow<'static, str> {
        self.to_string_inner(config, 1)
    }

    pub(crate) fn to_string_with_newline(&self, config: &Config) -> Cow<'static, str> {
        self.to_string_inner(config, 0)
    }

    fn to_string_inner(&self, config: &Config, offset: usize) -> Cow<'static, str> {
        let (num_tabs, num_spaces) = if config.hard_tabs() {
            (self.block_indent / config.tab_spaces().max(1), self.alignment)
        } else {
            (0, self.width())
        };
        if num_tabs == 0 {
            if let Some(indent) = INDENT_BUFFER.get(offset..=num_spaces) {
                return Cow::Borrowed(indent);
            }
        }
        let prefix = if offset == 0 { "\n" } else { "" };
        let len = num_tabs.saturating_add(num_spaces).saturating_add(prefix.len());
        let mut indent = String::new();
        if indent.try_reserve_exact(len).is_err() {
            return Cow::Borrowed(prefix);
        }
        indent.push_str(prefix);
        for _ in 0..num_tabs {
            indent.push('\t');
        }
        for _ in 0..num_spaces {
            indent.push(' ');
        }
        Cow::Owned(indent)
    }
}

impl Add for Indent {
    type Output = Indent;

    fn add(self, rhs: Indent) -> Indent {
        Indent {
            block_indent: self.block_indent.saturating_add(rhs.block_indent),
            alignment: self.alignment.saturating_add(rhs.alignment),
        }
    }
}

impl Sub for Indent {
    type Output = Indent;

    fn sub(self, rhs: Indent) -> Indent {
        Indent::new(
            self.block_indent.saturating_sub(rhs.block_indent),
            self.alignment.saturating_sub(rhs.alignment),
        )
    }
}

impl Add<usize> for Indent {
    type Output = Indent;

    fn add(self, rhs: usize) -> Indent {
        Indent::new(self.block_indent, self.alignment.saturating_add(rhs))
    }
}

impl Sub<usize> for Indent {
    type Output = Indent;

    fn sub(self, rhs: usize) -> Indent {
        Indent::new(self.block_indent, self.alignment.saturating_sub(rhs))
    }
}

// 8096 is close enough to infinite for rustfmt.
const INFINITE_SHAPE_WIDTH: usize = 8096;

#[derive(Copy, Clone, Debug)]
pub(crate) struct Shape {
    pub(crate) width: usize,
    // The current indentation of code.
    pub(crate) indent: Indent,
    // Indentation + any already emitted text on the first line of the current
    // statement.
    pub(crate) offset: usize,
}

impl Shape {
    /// `indent` is the indentation of the first line. The next lines
    /// should begin with at least `indent` spaces (except backwards
    /// indentation). The first line should not begin with indentation.
    /// `width` is the maximum number of characters on the last line
    /// (excluding `indent`). The width of other lines is not limited by
    /// `width`.
    /// Note that in reality, we sometimes use width for lines other than the
    /// last (i.e., we are conservative).
    // .......*-------*
    //        |       |
    //        |     *-*
    //        *-----|
    // |<------------>|  max width
    // |<---->|          indent
    //        |<--->|    width
    pub(crate) fn legacy(width: usize, indent: Indent) -> Shape {
        Shape {
            width,
            indent,
            offset: indent.alignment,
        }
    }

    pub(crate) fn indented(indent: Indent, config: &Config) -> Shape {
        Shape {
            width: config.max_width().saturating_sub(indent.width()),
            indent,
            offset: indent.alignment,
        }
    }

    pub(crate) fn with_max_width(&self, config: &Config) -> Shape {
        Shape {
            width: config.max_width().saturating_sub(self.indent.width()),
            ..*self
        }
    }

    pub(crate) fn visual_indent(&self, delta: usize) -> Shape {
        let alignment = self.offset.saturating_add(delta);
        Shape {
            width: self.width,
            indent: Indent::new(self.indent.block_indent, alignment),
            offset: alignment,
        }
    }

    pub(crate) fn block_indent(&self, delta: usize) -> Shape {
        if self.indent.alignment == 0 {
            Shape {
                width: self.width,
                indent: Indent::new(self.indent.block_indent.saturating_add(delta), 0),
                offset: 0,
            }
        } else {
            Shape {
                width: self.width,
                indent: self.indent + delta,
                offset: self.indent.alignment.saturating_add(delta),
            }
        }
    }

    pub(crate) fn block_left(
        &self,
        delta: usize,
        span: Span,
    ) -> Result<Shape, ExceedsMaxWidthError> {
        self.block_indent(delta).sub_width(delta, span)
    }

    pub(crate) fn add_offset(&self, delta: usize) -> Shape {
        Shape {
            offset: self.offset.saturating_add(delta),
            ..*self
        }
    }

    pub(crate) fn block(&self) -> Shape {
        Shape {
            indent: self.indent.block_only(),
            ..*self
        }
    }

    pub(crate) fn saturating_sub_width(&self, delta: usize) -> Shape {
        Shape {
            width: self.width.saturating_sub(delta),
            ..*self
        }
    }

    pub(crate) fn sub_width(
        &self,
        delta: usize,
        span: Span,
    ) -> Result<Shape, ExceedsMaxWidthError> {
        self.sub_width_opt(delta)
            .ok_or_else(|| self.exceeds_max_width_error(span))
    }

    pub(crate) fn sub_width_opt(&self, delta: usize) -> Option<Shape> {
        self.width
            .checked_sub(delta)
            .map(|width| Shape { width, ..*self })
    }

    pub(crate) fn shrink_left(
        &self,
        delta: usize,
        span: Span,
    ) -> Result<Shape, ExceedsMaxWidthError> {
        self.shrink_left_opt(delta)
            .ok_or_else(|| self.exceeds_max_width_error(span))
    }

    pub(crate) fn shrink_left_opt(&self, delta: usize) -> Option<Shape> {
        Some(Shape {
            width: self.width.checked_sub(delta)?,
            indent: self.indent + delta,
            offset: self.offset.checked_add(delta)?,
        })
    }

    pub(crate) fn offset_left(
        &self,
        delta: usize,
        span: Span,
    ) -> Result<Shape, ExceedsMaxWidthError> {
        self.offset_left_opt(delta)
            .ok_or_else(|| self.exceeds_max_width_error(span))
    }

    pub(crate) fn offset_left_opt(&self, delta: usize) -> Option<Shape> {
        self.add_offset(delta).sub_width_opt(delta)
    }

    pub(crate) fn used_width(&self) -> usize {
        self.indent.block_indent.saturating_add(self.offset)
    }

    pub(crate) fn rhs_overhead(&self, config: &Config) -> usize {
        config
            .max_width()
            .saturating_sub(self.used_width().saturating_add(self.width))
    }

    pub(crate) fn comment(&self, config: &Config) -> Shape {
        let width = min(
            self.width,
            config.comment_width().saturating_sub(self.indent.width()),
        );
        Shape { width, ..*self }
    }

    pub(crate) fn to_string_with_newline(&self, config: &Config) -> Cow<'static, str> {
        let mut offset_indent = self.indent;
        offset_indent.alignment = self.offset;
        offset_indent.to_string_inner(config, 0)
    }

    /// Creates a `Shape` with a virtually infinite width.
    pub(crate) fn infinite_width(&self) -> Shape {
        Shape {
            width: INFINITE_SHAPE_WIDTH,
            ..*self
        }
    }

    fn exceeds_max_width_error(&self, span: Span) -> ExceedsMaxWidthError {
        ExceedsMaxWidthError {
            configured_width: self.width,
            span,
        }
    }
}
