//! Text as the terminal will draw it: source bytes and messages cut into [`Cell`]s of known
//! width, every byte that could act on the terminal turned into a visible symbol first
//! ([`escape`]), and the [`Pen`] that writes lines of cells with as few SGR sequences as the
//! styles need while counting the columns it fills.

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_text::{Put, Writes};

use super::{Caps, Colour, Form, frame_size, index_of};
use crate::frame::lex::Class;

/// How a cell is underlined.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub(crate) enum Under {
    #[default]
    None,
    Single,
    Curly,
}

/// A cell's look: an index into the terminal's own 16 colours or a 24-bit colour (the
/// literals' tint, truecolor only), weight, slant and lines.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub(crate) struct Style {
    pub(crate) fg: Option<u8>,
    /// SGR `38;2`: wins over `fg`.
    pub(crate) rgb: Option<[u8; 3]>,
    pub(crate) bold: bool,
    pub(crate) dim: bool,
    pub(crate) italic: bool,
    pub(crate) strike: bool,
    pub(crate) inverse: bool,
    pub(crate) under: Under,
    pub(crate) under_colour: Option<u8>,
}

impl Style {
    pub(crate) const PLAIN: Style = Style {
        fg: None,
        rgb: None,
        bold: false,
        dim: false,
        italic: false,
        strike: false,
        inverse: false,
        under: Under::None,
        under_colour: None,
    };
    pub(crate) const DIM: Style = Style { dim: true, ..Style::PLAIN };
    pub(crate) const BOLD: Style = Style { bold: true, ..Style::PLAIN };

    pub(crate) const fn fg(fg: u8) -> Style {
        Style { fg: Some(fg), ..Style::PLAIN }
    }
}

/// How a cell stands in a fix's preview.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Diff {
    Same,
    Removed,
    Inserted,
}

/// What a cell is marked by: nothing, a secondary span, or a finding of a level. Ordered by
/// strength: where two marks cover one cell, the stronger is drawn.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Ink {
    None,
    Secondary,
    Note,
    Warning,
    Error,
}

impl Ink {
    /// Its colour in the terminal's palette: red, yellow, cyan, and blue for the quieter one.
    pub(crate) const fn colour(self) -> Option<u8> {
        match self {
            Ink::None => None,
            Ink::Secondary => Some(4),
            Ink::Note => Some(6),
            Ink::Warning => Some(3),
            Ink::Error => Some(1),
        }
    }
}

/// What a cell draws.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Show<'t> {
    /// Text that is safe as it is: a grapheme cluster of the source or a message.
    Str(&'t str),
    /// Spaces: an expanded tab, or the one cell past a line's end a mark at its end takes.
    Spaces(u8),
    /// A visible stand-in for a byte or character that would act on the terminal.
    Esc([u8; 12], u8),
}

/// One cell of a line: what it draws, where it starts (in the line's columns), how wide it is,
/// and the source byte it stands for (`u32::MAX` for text that is no source byte).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Cell<'t> {
    pub(crate) byte: u32,
    pub(crate) col: u32,
    pub(crate) width: u32,
    pub(crate) show: Show<'t>,
    pub(crate) class: Class,
    pub(crate) diff: Diff,
    pub(crate) ink: Ink,
}

impl Cell<'_> {
    pub(crate) fn text(&self) -> &str {
        match &self.show {
            Show::Str(s) => s,
            Show::Spaces(n) => "        ".get(..usize::from(*n)).unwrap_or("        "),
            Show::Esc(bytes, len) => escape_text(bytes, *len),
        }
    }

    pub(crate) fn is_space(&self) -> bool {
        match self.show {
            Show::Str(s) => s.bytes().all(|b| b == b' '),
            Show::Spaces(_) => true,
            Show::Esc(..) => false,
        }
    }
}

/// Columns a tab advances to the next multiple of.
pub(crate) const TAB: u32 = 4;

/// A bug planted on purpose, for the controls of the tests (rule 53); `Clean` everywhere else.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    Clean,
    /// A wide character advances the column by one, not two: every mark after it is drawn one
    /// column to the left of its text.
    #[cfg_attr(not(test), expect(dead_code, reason = "planted only by the tests' controls"))]
    WideOffByOne,
    /// Names on the span's line drawn bold in the error's red: the rainbow the emphasis budget
    /// forbids.
    #[cfg_attr(not(test), expect(dead_code, reason = "planted only by the tests' controls"))]
    LoudNames,
}

/// Whether `c` is drawn as a stand-in: C0 and C1 controls, DEL, the bidirectional controls
/// (a file that reorders what it shows, "Trojan Source") and the line and paragraph
/// separators. A tab is expanded by the caller and never reaches here in source text.
pub(crate) fn needs_escape(c: char) -> bool {
    matches!(
        c,
        '\u{0}'..='\u{1f}'
            | '\u{7f}'..='\u{9f}'
            | '\u{200e}'
            | '\u{200f}'
            | '\u{202a}'..='\u{202e}'
            | '\u{2066}'..='\u{2069}'
            | '\u{061c}'
            | '\u{2028}'
            | '\u{2029}'
    )
}

/// Keep edit text reversible even when it contains literal escape sequences.
pub(crate) fn escape_edit(text: &str, mut write: impl FnMut(char)) {
    for c in text.chars() {
        if c == '`' {
            write('\\');
            write(c);
        } else if needs_escape(c) || c == '\\' {
            for escaped in c.escape_default() {
                write(escaped);
            }
        } else {
            write(c);
        }
    }
}

/// The stand-in for `c` and its width: a control picture (`␛`) where the terminal draws
/// Unicode, caret notation (`^[`) where not, and `\u{202e}` for the rest.
pub(crate) fn escape(c: char, unicode: bool) -> ([u8; 12], u8, u32) {
    let mut buf = [0u8; 12];
    let cp = u32::from(c);
    if cp < 0x20 || cp == 0x7f {
        if unicode {
            let picture = if cp == 0x7f { '\u{2421}' } else { char::from_u32(0x2400 + cp).unwrap_or('?') };
            let len = picture.encode_utf8(&mut buf).len();
            return (buf, u8::try_from(len).unwrap_or(u8::MAX), 1);
        }
        let code = if cp == 0x7f { b'?' } else { u8::try_from(cp + 0x40).unwrap_or(b'?') };
        return ([b'^', code, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 2, 2);
    }
    // `\u{` hex `}`: at most 10 bytes.
    let bits = 32 - cp.leading_zeros();
    let digits = (bits / 4 + if bits % 4 != 0 { 1 } else { 0 }).max(1);
    let hex = (0..digits).rev().map(|at| blaze_hex::digit(u8::try_from((cp >> (at * 4)) & 0xf).unwrap_or(0)));
    let bytes = b"\\u{".iter().copied().chain(hex).chain(core::iter::once(b'}'));
    for (slot, byte) in buf.iter_mut().zip(bytes) {
        *slot = byte;
    }
    let len = 4 + digits;
    (buf, u8::try_from(len).unwrap_or(u8::MAX), len)
}

fn escape_text(bytes: &[u8; 12], len: u8) -> &str {
    match bytes.get(..usize::from(len)) {
        Some(text) => core::str::from_utf8(text).unwrap_or("?"),
        None => "?",
    }
}

/// `\xNN` for a byte that is not UTF-8.
pub(crate) fn escape_byte(byte: u8) -> ([u8; 12], u8, u32) {
    let [high, low] = blaze_hex::byte_upper(byte);
    ([b'\\', b'x', high, low, 0, 0, 0, 0, 0, 0, 0, 0], 4, 4)
}

/// Cells for `bytes` (source text starting at file byte `base`, or a message when `base` is
/// `u32::MAX`), appended to `cells`, columns counted on from `col`: tabs expanded, grapheme
/// clusters one cell each at their display width, everything [`needs_escape`] names and every
/// byte that is not UTF-8 a stand-in. Returns the column after the last cell.
pub(crate) fn push_cells<'t>(
    cells: &mut Vec<Cell<'t>>,
    bytes: &'t [u8],
    base: u32,
    mut col: u32,
    class_of: &dyn Fn(u32) -> Class,
    diff: Diff,
    unicode: bool,
    plant: Plant,
) -> u32 using alloc: Alloc<'_> {
    let at_byte = |offset: usize| base.saturating_add(frame_size(offset));
    let push = |cells: &mut Vec<Cell<'t>>, col: &mut u32, byte: u32, show: Show<'t>, width: u32, class: Class| {
        cells.push(Cell { byte, col: *col, width, show, class, diff, ink: Ink::None });
        *col = col.saturating_add(match plant {
            Plant::WideOffByOne if width == 2 => 1,
            Plant::Clean | Plant::LoudNames | Plant::WideOffByOne => width,
        });
    };
    let mut offset = 0;
    for chunk in bytes.utf8_chunks() {
        for cluster in blaze_unicode::graphemes(chunk.valid()) {
            let byte = at_byte(offset);
            let class = class_of(byte);
            if cluster.chars().any(|c| c == '\t' || needs_escape(c)) {
                // Split: each character its own cell, so a control inside a cluster is seen.
                for (inner, c) in cluster.char_indices() {
                    let byte = at_byte(offset + inner);
                    if c == '\t' {
                        let width = TAB - col % TAB;
                        push(cells, &mut col, byte, Show::Spaces(u8::try_from(width).unwrap_or(u8::MAX)), width, class);
                    } else if needs_escape(c) {
                        let (buf, len, width) = escape(c, unicode);
                        push(cells, &mut col, byte, Show::Esc(buf, len), width, Class::Escape);
                    } else {
                        let Some(text) = cluster.get(inner..inner + c.len_utf8()) else { return col };
                        let width = frame_size(blaze_unicode::str_width(text));
                        push(cells, &mut col, byte, Show::Str(text), width, class);
                    }
                }
            } else {
                let width = frame_size(blaze_unicode::str_width(cluster));
                push(cells, &mut col, byte, Show::Str(cluster), width, class);
            }
            offset += cluster.len();
        }
        for &byte in chunk.invalid() {
            let (buf, len, width) = escape_byte(byte);
            push(cells, &mut col, at_byte(offset), Show::Esc(buf, len), width, Class::Escape);
            offset += 1;
        }
    }
    col
}

/// The width `text` takes once drawn safely: what [`push_cells`] would make of it.
pub(crate) fn safe_width(text: &str, unicode: bool) -> u32 {
    let mut width = 0u32;
    for cluster in blaze_unicode::graphemes(text) {
        if cluster.chars().any(needs_escape) || cluster.contains('\t') {
            for c in cluster.chars() {
                width = width.saturating_add(match c {
                    '\t' => 1,
                    c if needs_escape(c) => escape(c, unicode).2,
                    c => frame_size(blaze_unicode::char_width(c).unwrap_or(1)),
                });
            }
        } else {
            width = width.saturating_add(frame_size(blaze_unicode::str_width(cluster)));
        }
    }
    width
}

/// The frame renderer needs a text sink and an allocator for wrapped lines.
pub trait Output<'a>: Put {
    fn scratch(&self) -> Alloc<'a>;
    fn trim_space(&mut self) -> bool;
}

/// Borrow a capability string for the duration of a call to a `Put`-based renderer.
pub(super) struct Sink<'s, 'a>(pub(super) &'s mut String, pub(super) Alloc<'a>);

impl Put for Sink<'_, '_> {
    fn put_str(&mut self, text: &str) {
        with alloc = self.1 {
            self.0.push_str(text);
        }
    }
}

impl<'a> Output<'a> for Sink<'_, 'a> {
    fn scratch(&self) -> Alloc<'a> {
        self.1
    }

    fn trim_space(&mut self) -> bool {
        if !self.0.ends_with(' ') {
            return false;
        }
        self.0.truncate(self.0.len() - 1);
        true
    }
}

/// A frame sink that owns its text until the caller finishes reading it.
pub struct Buffer<'a> {
    inner: LinearGuard<(String, Alloc<'a>), for<'b> fn((String, Alloc<'b>))>,
}

impl<'a> Buffer<'a> {
    pub fn new(alloc: Alloc<'a>) -> Self {
        fn release(#[blaze::consumes] (text, alloc): (String, Alloc<'_>)) {
            text.drop_with(alloc);
        }
        let release: for<'b> fn((String, Alloc<'b>)) = release;
        Self { inner: LinearGuard::new((String::new(), alloc), release) }
    }

    pub(crate) fn from_str_in(text: &str, alloc: Alloc<'a>) -> Self {
        let mut out = Self::new(alloc);
        out.push_str(text);
        out
    }

    pub fn as_str(&self) -> &str {
        self.inner.0.as_str()
    }

    pub fn clear(&mut self) {
        self.inner.0.clear();
    }

    pub fn push_str(&mut self, text: &str) {
        with alloc = self.inner.1 {
            self.inner.0.push_str(text);
        }
    }
}

impl Clone for Buffer<'_> {
    fn clone(&self) -> Self {
        Self::from_str_in(self.as_str(), self.inner.1)
    }
}

impl PartialEq for Buffer<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for Buffer<'_> {}

impl core::fmt::Debug for Buffer<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.as_str(), f)
    }
}

impl core::fmt::Display for Buffer<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl Put for Buffer<'_> {
    fn put_str(&mut self, text: &str) {
        self.push_str(text);
    }
}

impl<'a> Output<'a> for Buffer<'a> {
    fn scratch(&self) -> Alloc<'a> {
        self.inner.1
    }

    fn trim_space(&mut self) -> bool {
        if !self.as_str().ends_with(' ') {
            return false;
        }
        let end = self.as_str().len() - 1;
        self.inner.0.truncate(end);
        true
    }
}

/// The writer of the frame's lines: styles become SGR sequences only where the terminal has
/// colour, and only where the style changes; `cols` counts what the current line fills.
pub(crate) struct Pen<'o, 'a> {
    pub(crate) out: &'o mut dyn Output<'a>,
    pub(crate) caps: Caps,
    pub(crate) cols: u32,
    now: Style,
}

#[derive(Clone, Copy)]
enum SpanWrite {
    Safe,
    Decorated,
}

impl<'o, 'a> Pen<'o, 'a> {
    pub(crate) fn new(out: &'o mut dyn Output<'a>, caps: Caps) -> Pen<'o, 'a> {
        Pen { out, caps, cols: 0, now: Style::PLAIN }
    }

    fn colour(&self) -> bool {
        self.caps.colour != Colour::None
    }

    pub(crate) fn style(&mut self, style: Style) {
        if !self.colour() || style == self.now {
            return;
        }
        self.now = style;
        self.out.str("\x1b[0");
        if style.bold {
            self.out.str(";1");
        }
        if style.dim {
            self.out.str(";2");
        }
        if style.italic {
            self.out.str(";3");
        }
        if style.inverse {
            self.out.str(";7");
        }
        if style.strike {
            self.out.str(";9");
        }
        if let Some([r, g, b]) = style.rgb {
            self.out.str(";38;2;").int(r).str(";").int(g).str(";").int(b);
        } else if let Some(fg) = style.fg {
            let code = if fg < 8 { 30 + u32::from(fg) } else { 90 + u32::from(fg - 8) };
            self.out.str(";").int(code);
        }
        match style.under {
            Under::None => {}
            Under::Curly if self.caps.curly => {
                self.out.str(";4:3");
            }
            Under::Single | Under::Curly => {
                self.out.str(";4");
            }
        }
        let underlined = style.under != Under::None;
        if let (Some(colour), true, true) = (style.under_colour, self.caps.underline_colour, underlined) {
            self.out.str(";58;5;").int(colour);
        }
        self.out.str("m");
    }

    /// `text`, already safe, `width` columns wide, in `style`.
    pub(crate) fn put(&mut self, style: Style, text: &str, width: u32) {
        self.style(style);
        self.out.str(text);
        self.cols = self.cols.saturating_add(width);
    }

    /// `text` from anywhere (a path, a label, a name): each control a stand-in.
    pub(crate) fn safe(&mut self, style: Style, text: &str) {
        self.style(style);
        for cluster in blaze_unicode::graphemes(text) {
            if !cluster.contains('\t') && !cluster.chars().any(needs_escape) {
                self.out.str(cluster);
                self.cols = self.cols.saturating_add(frame_size(blaze_unicode::str_width(cluster)));
                continue;
            }
            for c in cluster.chars() {
                if c == '\t' {
                    self.out.char(' ');
                    self.cols = self.cols.saturating_add(1);
                } else if needs_escape(c) {
                    let (buf, len, width) = escape(c, self.caps.unicode);
                    self.out.str(escape_text(&buf, len));
                    self.cols = self.cols.saturating_add(width);
                } else {
                    self.out.char(c);
                    self.cols = self.cols.saturating_add(frame_size(blaze_unicode::char_width(c).unwrap_or(1)));
                }
            }
        }
    }

    /// Inline code identifier or keyword: styled directly without literal backticks when colour
    /// is enabled, and wrapped in `` `...` `` when colour is off so plain text stays delimited.
    pub(crate) fn code(&mut self, style: Style, text: &str) {
        if self.colour() {
            self.safe(style, text);
        } else {
            self.put(Style::PLAIN, "`", 1);
            self.safe(Style::PLAIN, text);
            self.put(Style::PLAIN, "`", 1);
        }
    }

    /// Prose with paired `` `code` `` spans: in colour mode the backticks are omitted and each
    /// code span is drawn in `code` style; without colour, backticks are preserved verbatim.
    /// An unpaired trailing backtick is always drawn literally in `plain` style.
    pub(crate) fn inline_rich(&mut self, text: &str, plain: Style, code: Style) {
        self.spans(text, plain, code, SpanWrite::Safe);
    }

    fn spans(&mut self, mut text: &str, plain: Style, code: Style, mode: SpanWrite) {
        let write = |pen: &mut Self, style: Style, span: &str| match mode {
            SpanWrite::Safe => pen.safe(style, span),
            SpanWrite::Decorated => pen.decorated(style, span),
        };
        while self.colour() {
            let Some((before, after)) = text.split_once('`') else { break };
            let Some((token, rest)) = after.split_once('`') else { break };
            if !before.is_empty() {
                write(self, plain, before);
            }
            if !token.is_empty() {
                write(self, code, token);
            }
            text = rest;
        }
        if !text.is_empty() {
            write(self, plain, text);
        }
    }

    /// A command diagnostic hangs under the first word. Keep machine lines verbatim.
    pub(crate) fn prose(&mut self, text: &str, plain: Style, code: Style, padding: u32) {
        if self.caps.form == Form::Lines {
            self.spaces(padding);
            self.inline_rich(text, plain, code);
            return;
        }
        with alloc = self.out.scratch() {
            self.wrap_prose(text, plain, code, padding);
        }
    }

    fn wrap_prose(&mut self, text: &str, plain: Style, code: Style, padding: u32) using alloc: Alloc<'_> {
        let mut rendered = Buffer::new(alloc);
        Pen::new(&mut rendered, self.caps).inline_rich(text, plain, code);
        let width = usize::from(self.caps.width.max(1));
        let indent = index_of(self.cols.saturating_add(padding));
        let room = width.saturating_sub(indent);
        let rest = word_room(rendered.as_str(), room, width);
        let mut first = true;
        let first_room = if self.cols == 0 { rest } else { room };
        styled_rows(rendered.as_str(), first_room, rest, |line, cols| {
            if !first {
                self.end();
            }
            if self.cols == 0 {
                self.spaces(frame_size(indent.min(width.saturating_sub(cols))));
            } else if !line.is_empty() {
                self.spaces(padding);
            }
            first = false;
            self.put(Style::PLAIN, line, frame_size(cols));
        });
    }

    /// A fix may already contain colours. Admit only numeric SGR and strip OSC and cursor
    /// controls. Reset after the field so its style cannot reach the border or the next field.
    pub(crate) fn field(&mut self, text: &str, style: Style, code: Option<Style>) {
        if let Some(code) = code {
            self.spans(text, style, code, SpanWrite::Decorated);
        } else {
            self.decorated(style, text);
        }
    }

    fn decorated(&mut self, style: Style, text: &str) {
        for part in chunks(text) {
            if part.starts_with('\x1b') {
                if self.colour() && is_sgr(part) {
                    self.style(style);
                    self.out.str(part);
                }
            } else {
                self.safe(style, part);
            }
        }
        if self.colour() && text.contains('\x1b') {
            self.out.str("\x1b[0m");
            self.now = Style::PLAIN;
        }
    }

    /// `n` blank columns: in the style in force when it draws a space as nothing (only weight
    /// and colour of the glyph), else plain: no escape is written for nothing to see.
    pub(crate) fn spaces(&mut self, n: u32) {
        if n == 0 {
            return;
        }
        let now = self.now;
        if now.under != Under::None || now.inverse || now.strike {
            self.style(Style::PLAIN);
        }
        self.out.repeat(' ', index_of(n));
        self.cols = self.cols.saturating_add(n);
    }

    /// The end of the line: styles reset, a line feed.
    pub(crate) fn end(&mut self) {
        self.style(Style::PLAIN);
        self.out.str("\n");
        self.cols = 0;
    }
}

/// Percent-encode one OSC 8 component byte. Template punctuation and path
/// punctuation have different meanings, but controls must never pass through.
pub(crate) fn encoded(byte: u8, keep: &[u8], mut emit: impl FnMut(char)) {
    if byte.is_ascii_alphanumeric() || keep.contains(&byte) {
        emit(char::from(byte));
    } else {
        let [high, low] = blaze_hex::byte_upper(byte);
        emit('%');
        emit(char::from(high));
        emit(char::from(low));
    }
}

pub(crate) const PATH_PUNCTUATION: &[u8] = b"/-._~:";

/// Split an already-rendered line into text and terminal controls. CSI ends at its final
/// byte, OSC at the first BEL or ST. An unterminated sequence consumes the rest.
pub(crate) fn chunks(mut text: &str) -> impl Iterator<Item = &str> {
    core::iter::from_fn(move || {
        if text.is_empty() {
            return None;
        }
        let len = if let Some(params) = text.strip_prefix("\x1b[") {
            params.find(|c: char| ('@'..='~').contains(&c)).map_or(text.len(), |at| at + 3)
        } else if let Some(osc) = text.strip_prefix("\x1b]") {
            osc.char_indices()
                .find_map(|(at, c)| {
                    if c == '\x07' {
                        Some(at + 3)
                    } else if c == '\x1b' && osc.get(at..)?.starts_with("\x1b\\") {
                        Some(at + 4)
                    } else {
                        None
                    }
                })
                .unwrap_or(text.len())
        } else if text.starts_with('\x1b') {
            1
        } else {
            text.find('\x1b').unwrap_or(text.len())
        };
        let chunk = text.get(..len)?;
        text = text.get(len..)?;
        Some(chunk)
    })
}

pub(crate) fn is_sgr(part: &str) -> bool {
    part.strip_prefix("\x1b[").and_then(|p| p.strip_suffix('m')).is_some_and(|params| {
        params.bytes().all(|b| b.is_ascii_digit() || matches!(b, b';' | b':'))
    })
}

/// Visible columns of rendered text. Strip controls before clustering, even when an SGR
/// change occurs between two code points of one emoji.
pub(crate) fn columns(text: &str) -> usize using alloc: Alloc<'_> {
    measure(text, blaze_unicode::str_width)
}

/// Borrow columns from decorative margins only when a word needs them.
pub(crate) fn word_room(text: &str, preferred: usize, limit: usize) -> usize using alloc: Alloc<'_> {
    if preferred == limit {
        return preferred;
    }
    measure(text, |plain| {
        plain.split_whitespace().map(blaze_unicode::str_width).max().unwrap_or(0).clamp(preferred, limit)
    })
}

fn measure(text: &str, width: impl FnOnce(&str) -> usize) -> usize using alloc: Alloc<'_> {
    if !text.contains('\x1b') {
        return width(text);
    }
    let mut plain = String::new();
    for part in chunks(text).filter(|part| !part.starts_with('\x1b')) {
        plain.push_str(part);
    }
    let result = width(&plain);
    plain.free();
    result
}

#[derive(Clone, Copy)]
enum Wrap {
    Words,
    Verbatim,
}

/// Next row of plain text and the offset to resume at. Only prose can drop
/// separators at soft breaks.
fn row(text: &str, room: usize, wrap: Wrap) -> (usize, usize) {
    let mut width = 0;
    let mut end = 0;
    let mut gap = None;
    let mut space = false;
    for cluster in blaze_unicode::graphemes(text) {
        let blank = matches!(wrap, Wrap::Words) && cluster.chars().all(char::is_whitespace);
        if blank && !space {
            gap = Some(end);
        }
        let next = width + blaze_unicode::str_width(cluster);
        if next > room && end > 0 {
            let Some(cut) = gap else { return (end, end) };
            let Some(tail) = text.get(cut..) else { return (text.len(), text.len()) };
            let resume = text.len() - tail.trim_start().len();
            return (cut, resume);
        }
        space = blank;
        end += cluster.len();
        width = next;
    }
    (end, end)
}

/// Lay out an already-styled line once. Decorations are indexed in plain UTF-8 bytes, so
/// neither spaces inside OSC payloads nor ANSI bytes can become break points. End each
/// physical row in plain ink, replaying active styles only after the next row's prefix.
pub(crate) fn styled_rows(
    text: &str,
    first: usize,
    rest: usize,
    emit: impl FnMut(&str, usize),
) using alloc: Alloc<'_> {
    layout_rows(text, first, rest, Wrap::Words, emit);
}

/// Every space in an edit is data, including at the edges of a row.
pub(crate) fn wrap_preserving_spaces(
    text: &str,
    room: usize,
    emit: impl FnMut(&str, usize),
) using alloc: Alloc<'_> {
    layout_rows(text, room, room, Wrap::Verbatim, emit);
}

fn layout_rows(
    text: &str,
    first: usize,
    rest: usize,
    wrap: Wrap,
    mut emit: impl FnMut(&str, usize),
) using alloc: Alloc<'_> {
    let mut plain = String::new();
    let mut controls = Vec::new();
    for part in chunks(text) {
        if part.starts_with('\x1b') {
            controls.push((plain.len(), part));
        } else {
            plain.push_str(part);
        }
    }
    let mut escapes = controls.iter().copied().peekable();
    let mut active = String::new();
    let mut link = "";
    let mut line = String::new();
    let mut start = 0;
    let rest = rest.max(1);
    let mut room = first.max(1);
    // A long first prefix can leave less space than the hanging indent. Move the
    // entire first word down when it fits there instead of cutting it at the prefix.
    if (first == 0 && !plain.is_empty())
        || (room < rest
            && plain.split_whitespace().next().is_some_and(|word| (room + 1..=rest).contains(&blaze_unicode::str_width(word))))
    {
        emit("", 0);
        room = rest;
    }
    'rows: while let Some(tail) = plain.as_str().get(start..) {
        let (len, advance) = row(tail, room, wrap);
        let Some(cells) = tail.get(..len) else { break };
        let end = start + len;
        let last = start + advance == plain.len();
        line.clear();
        line.push_str(link);
        line.push_str(&active);
        // Preserve every control on its original row. Cap only replay, otherwise
        // an arbitrary SGR history or OSC payload multiplies by the row count.
        const MAX_STYLE: usize = 256;
        const MAX_LINK: usize = 4096;
        let mut replay_style = true;
        let mut at = start;
        while let Some((offset, seq)) = escapes.next_if(|&(offset, _)| offset < end || last) {
            let pos = offset.clamp(start, end);
            let Some(part) = plain.as_str().get(at..pos) else { break 'rows };
            line.push_str(part);
            line.push_str(seq);
            at = pos;
            if seq.starts_with("\x1b[") && seq.ends_with('m') {
                let reset = matches!(seq, "\x1b[m" | "\x1b[0m");
                if reset || seq.starts_with("\x1b[0;") {
                    active.clear();
                    replay_style = true;
                }
                if !reset && replay_style {
                    if active.len() + seq.len() <= MAX_STYLE {
                        active.push_str(seq);
                    } else {
                        active.clear();
                        replay_style = false;
                    }
                }
            } else if let Some((_, uri)) = seq.strip_prefix("\x1b]8;").and_then(|payload| payload.split_once(';')) {
                link = if matches!(uri, "\x07" | "\x1b\\") { "" } else { seq };
            }
        }
        let Some(part) = plain.as_str().get(at..end) else { break };
        line.push_str(part);
        if !active.is_empty() || !replay_style {
            line.push_str("\x1b[0m");
        }
        if !link.is_empty() {
            line.push_str("\x1b]8;;\x1b\\");
            if link.len() > MAX_LINK {
                link = "";
            }
        }
        if len > 0 || last {
            let cols = blaze_unicode::str_width(cells);
            if cols <= room {
                emit(&line, cols);
            } else {
                // A single grapheme can exceed even three columns (e.g. a run of
                // Hangul leading consonants). Show its exact scalars in ASCII when
                // it cannot fit intact. Never push the right rail off screen.
                line.clear();
                for c in cells.chars().flat_map(char::escape_unicode) {
                    if line.len() == room {
                        emit(&line, room);
                        room = rest;
                        line.clear();
                    }
                    line.push(c);
                }
                emit(&line, line.len());
            }
            room = rest;
        }
        if last {
            break;
        }
        start += advance;
    }
    line.free();
    active.free();
    controls.free();
    plain.free();
}

#[test]
fn wrapping_bounds_control_replay_and_honours_a_full_prefix() {
    let mut text = "\x1b[31m".repeat(100);
    text.push_str("\x1b]8;;");
    text.push_str(&"a".repeat(5000));
    text.push_str("\x07xy");
    with alloc = blaze_own::testing::heap().alloc() {
        let mut row = 0usize;
        styled_rows(&text, 0, 1, |line, cols| {
            match row {
                0 => assert_eq!((line, cols), ("", 0)),
                1 => assert!(line.ends_with("x\x1b[0m\x1b]8;;\x1b\\")),
                2 => assert_eq!((line, cols), ("y", 1)),
                3.. => panic!("extra row"),
            }
            row += 1;
        });
        assert_eq!(row, 3);
    }
}
