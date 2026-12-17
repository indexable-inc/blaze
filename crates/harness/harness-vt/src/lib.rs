//! The terminal state machine the harness runs on: blaze's own terminal core (`crates/blaze-vt`, `bstd::vt`, a
//! sans-IO port of Ghostty's) behind the few calls the daemon and the native app make. A core: no IO, every buffer in
//! the allocator handed in, the theme and the appearance handed in (nothing read from the config or the system here).
//!
//! - [`Term::feed`] parses program output; [`Term::query`] passes the reply to a reader.
//! - [`Term::resize`] resizes with reflow (the primary screen rewraps; the alternate screen does not).
//! - [`Term::rows`] reads the viewport's cells (grapheme, colours, every attribute, wide/spacer, hyperlink) with each
//!   row's dirty flag; [`Term::cursor`], [`Term::modes`], [`Term::title_in`] and [`Term::pwd_in`] the rest of the state.
//! - [`Term::vt_snapshot_in`] is the redraw sequence a fresh client feeds itself on attach.
//! - [`Term::encode_key_in`] encodes a key the way the program asked (legacy, or the kitty protocol).
//!
//! Two pieces blaze-vt does not have yet, each kept here as small as it can be and listed as a gap: the viewport's
//! place in the history ([`Term::set_scrollback`]: an offset from the live screen, read by [`Term::rows`]), and
//! whether the program chose the cursor's shape ([`Cursor::explicit`]: blaze-vt reads `CSI 0 q` and `CSI 2 q` as the
//! same steady block, so a steady block reads as "not chosen" until it keeps the configured default apart).
#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, SharedAlloc, cap, replace_linear};
use blaze_vt::input::key::{EncodeOpts, KeyEvent, OptionAsAlt, Platform};
use blaze_vt::style::{Color as VtColor, Rgb as VtRgb};
use blaze_vt::terminal::{DeviceAttributes, Effect, Opts, Terminal, Which};

pub use blaze_vt::input::{key, mouse};
pub use blaze_vt::input::key::{Action as KeyAction, Key, KittyFlags as KittyKeyFlags, Mods as KeyMods};
pub use blaze_vt::style::Underline as UnderlineStyle;
pub use blaze_vt::terminal::{Mode, MouseEvents as MouseTracking, MouseFormat};
pub use harness_ghostty_config as ghostty_config;
use harness_ghostty_config::Theme;

/// A cell's pixel size as the daemon reports it (CSI 14/16 t). It has no font, so this is a nominal 8x16.
pub const CELL_PX: (u32, u32) = (8, 16);

/// The Ghostty release whose terminal core blaze-vt answers as (blaze-vt is a port of ghostty's core): what
/// XTVERSION and TERM_PROGRAM_VERSION say. Programs (Claude Code among them) pick their Ghostty paths from it. A
/// constant: the terminal is blaze-vt, not whatever Ghostty is installed.
pub const GHOSTTY_VERSION: &str = "1.3.2";

/// What XTVERSION answers: `ghostty <version>`.
pub const XTVERSION: &str = "ghostty 1.3.2";

/// [`GHOSTTY_VERSION`].
#[must_use]
pub const fn ghostty_version() -> &'static str {
    GHOSTTY_VERSION
}

/// [`XTVERSION`].
#[must_use]
pub const fn xtversion() -> &'static str {
    XTVERSION
}

/// A colour as the program set it: unset, a palette index, or truecolor.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum Color {
    #[default]
    Default,
    Idx(u8),
    Rgb(u8, u8, u8),
}

impl From<VtColor> for Color {
    fn from(c: VtColor) -> Self {
        match c {
            VtColor::None => Self::Default,
            VtColor::Palette(i) => Self::Idx(i),
            VtColor::Rgb(VtRgb { r, g, b }) => Self::Rgb(r, g, b),
        }
    }
}

/// One cell of the grid, its text in the allocator [`Term::rows_in`] was given.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct Cell {
    /// Its whole grapheme cluster ("" for a blank or a spacer).
    pub text: cap::String,
    pub fg: Color,
    pub bg: Color,
    /// The underline's own colour (SGR 58); `Default` follows the ink.
    pub underline_color: Color,
    pub underline: UnderlineStyle,
    pub bold: bool,
    pub italic: bool,
    pub faint: bool,
    pub blink: bool,
    pub inverse: bool,
    pub invisible: bool,
    pub strikethrough: bool,
    pub overline: bool,
    /// The left half of a wide (two-column) character.
    pub wide: bool,
    /// The right half of a wide character, or the pad where one did not fit at a soft-wrapped line's end: draw nothing.
    pub spacer: bool,
    /// The OSC 8 hyperlink it is part of.
    pub link: Option<cap::String>,
}

impl<'a> DropWith<Alloc<'a>> for Cell {
    fn drop_with(self, alloc: Alloc<'a>) {
        (self.text, self.link).drop_with(alloc);
    }
}

impl Cell {
    /// A blank cell in the default style.
    #[must_use]
    pub fn blank() -> Cell {
        Cell {
            text: cap::String::new(),
            fg: Color::Default,
            bg: Color::Default,
            underline_color: Color::Default,
            underline: UnderlineStyle::None,
            bold: false,
            italic: false,
            faint: false,
            blink: false,
            inverse: false,
            invisible: false,
            strikethrough: false,
            overline: false,
            wide: false,
            spacer: false,
            link: None,
        }
    }
}

/// One viewport row.
pub struct Row<'a> {
    alloc: Alloc<'a>,
    cells: cap::Vec<Cell>,
    /// Changed since the last [`Term::clean`] (conservative: may be set when nothing changed).
    pub dirty: bool,
    /// Soft-wrapped into the next row.
    pub wrapped: bool,
}

impl Row<'_> {
    pub fn cells(&self) -> &[Cell] {
        self.cells.as_slice()
    }
}

impl Drop for Row<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.cells, cap::Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

/// Own the viewport while allowing a selected row to outlive the rest.
pub struct Rows<'a> {
    alloc: Alloc<'a>,
    rows: cap::Vec<Row<'a>>,
}

impl<'a> core::ops::Deref for Rows<'a> {
    type Target = [Row<'a>];
    fn deref(&self) -> &Self::Target {
        self.rows.as_slice()
    }
}

impl<'a> Rows<'a> {
    pub fn take(mut self, index: usize) -> Option<Row<'a>> {
        (index < self.rows.len()).then(|| self.rows.remove_shift(index))
    }
}

impl Drop for Rows<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.rows, cap::Vec::new()).drop_with(self.alloc);
    }
}

/// The cursor's shape as DECSCUSR sets it.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum CursorShape {
    #[default]
    Block,
    Underline,
    Bar,
}

/// The viewport's place in the screen and its history, in rows: `total` rows in all, the viewport `offset` rows from the
/// top of the history, `len` rows long (on the live screen, `offset + len == total`).
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Scrollbar {
    pub total: u64,
    pub offset: u64,
    pub len: u64,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Cursor {
    /// Column and row (0-based): in the active area from [`Term::cursor`], in the viewport from [`Term::rows`].
    pub x: u16,
    pub y: u16,
    /// Shown (DECTCEM, `CSI ? 25 h/l`).
    pub visible: bool,
    /// Blinks (DECSCUSR's odd styles, or `CSI ? 12 h`).
    pub blinking: bool,
    /// DECSCUSR's shape; `Block` while not `explicit`.
    pub shape: CursorShape,
    /// The program chose the shape with DECSCUSR 1-6. False at start and after `CSI 0 q` or a reset: the embedder's
    /// default cursor applies. (blaze-vt gap: a steady block, `CSI 2 q`, reads as false too; see the crate doc.)
    pub explicit: bool,
}

impl Cursor {
    /// DECSCUSR's parameter for this shape and blink (1-6), or 0 (the default) when not explicit.
    #[must_use]
    pub fn decscusr(self) -> u8 {
        let base = match self.shape {
            CursorShape::Block => 1,
            CursorShape::Underline => 3,
            CursorShape::Bar => 5,
        };
        if self.explicit { base + u8::from(!self.blinking) } else { 0 }
    }
}

/// The modes input and drawing care about.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Modes {
    pub app_cursor: bool,
    pub app_keypad: bool,
    pub bracketed_paste: bool,
    pub mouse: MouseTracking,
    pub mouse_format: MouseFormat,
    pub focus_events: bool,
    pub alt_scroll: bool,
    pub alt_screen: bool,
    pub sync_output: bool,
    pub cursor_visible: bool,
    pub kitty_flags: u8,
}

/// What the program asked of the host since the last [`Term::take_changes`].
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Changes {
    /// OSC 0/2.
    pub title: bool,
    /// OSC 7.
    pub pwd: bool,
    /// BELs rung.
    pub bells: u32,
    /// Every other effect the program asked for (clipboard, notifications, progress, prompt marks, ...), which
    /// harness does not act on: counted, so a test or a status line sees them.
    pub unhandled: u32,
}

/// Whether anything needs drawing since the last [`Term::clean`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Dirty {
    Clean,
    /// Some rows ([`Row::dirty`]).
    Partial,
    /// Everything.
    Full,
}

/// How to make a [`Term`].
#[derive(Clone, Copy)]
pub struct TermOpts<'t> {
    pub cols: u16,
    pub rows: u16,
    /// Rows of history kept, at the starting width (blaze-vt caps history in bytes: see [`Term::new`]).
    pub scrollback: usize,
    /// The default colours (OSC 4/10/11/12 answer from them).
    pub theme: &'t Theme,
    /// The appearance `CSI ? 996 n` reports.
    pub dark: bool,
}

/// Why a [`Term`] could not be made or read.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TermError {
    /// The allocator refused.
    Alloc(AllocFailure),
}

impl From<AllocFailure> for TermError {
    fn from(f: AllocFailure) -> TermError {
        TermError::Alloc(f)
    }
}

impl blaze_text::Show for TermError {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        use blaze_text::Writes;
        match self {
            TermError::Alloc(f) => {
                out.str("harness-vt: the allocator refused: ").debug(f);
            }
        }
    }
}

/// A terminal: blaze-vt's state machine plus what reading it needs.
pub struct Term {
    alloc: SharedAlloc<'static>,
    term: Terminal<'static>,
    /// Rows back from the live screen the viewport shows (0: live). blaze-vt has no viewport yet (a gap).
    back: usize,
    changes: Changes,
}

// SAFETY: Terminal stores Alloc (which erases thread safety), but Term::new
// always supplies SharedAlloc<'static>::local(). SharedAlloc invariant 4
// guarantees the same Sync allocator remains usable for growth and drop on
// any thread. Both screens, parser buffers, effects and replies use that
// handle. Options borrow only static bytes, the theme is copied, and the
// default NoPlant terminal holds no thread-affine state. raw lends only
// &Terminal and *_in allocators back outputs only, so no caller can install
// a local allocator. Moving Term transfers exclusive ownership, not Sync.
unsafe impl Send for Term {}

/// `t` as `term`'s default colours; colours a program set by OSC stay.
fn apply_theme(term: &mut Terminal<'static>, t: &Theme) {
    let rgb = |[r, g, b]: [u8; 3]| VtRgb { r, g, b };
    let c = term.colors_mut();
    c.foreground.default = Some(rgb(t.fg));
    c.background.default = Some(rgb(t.bg));
    c.cursor.default = t.cursor.map(rgb);
    c.palette.change_default(t.palette.map(rgb));
}

fn scheme(dark: bool) -> blaze_vt::terminal::ColorScheme {
    if dark { blaze_vt::terminal::ColorScheme::Dark } else { blaze_vt::terminal::ColorScheme::Light }
}

/// As Ghostty answers (termio/stream_handler.zig): CSI ? 62 ; 22 c (VT220, ANSI colour; Ghostty adds 52 only when it
/// lets programs write the clipboard, which harness does not) and CSI > 0 ; 10 ; 1 c as the snapshot test expects.
const DEVICE: DeviceAttributes<'static> = DeviceAttributes {
    primary: blaze_vt::reply::Da1 { conformance: 62, features: &[22] },
    secondary: blaze_vt::reply::Da2 { device_type: 0, firmware: 10, rom_cartridge: 1 },
    tertiary: Some(0),
};

/// Clamp a viewport to the daemon's per-axis and total cell limits before allocating pages.
#[must_use]
pub fn bounded_grid(cols: u16, rows: u16) -> (u16, u16) {
    let cols = cols.clamp(1, 2048);
    let max_rows = u16::try_from(1_048_576 / u32::from(cols)).unwrap_or(u16::MAX).min(4096);
    (cols, rows.clamp(1, max_rows))
}

impl Term {
    /// A `cols` x `rows` terminal keeping about `scrollback` rows of history. blaze-vt caps history in bytes, so the
    /// rows become `scrollback` rows of `cols` cells and their headers: after a resize the same bytes hold more or
    /// fewer rows. Dimensions follow [`bounded_grid`], with at most 10,000 history rows at creation.
    pub fn new(opts: TermOpts<'_>, alloc: SharedAlloc<'static>) -> Result<Term, TermError> {
        let (cols, rows) = bounded_grid(opts.cols, opts.rows);
        let row_bytes = usize::from(cols) * core::mem::size_of::<blaze_vt::page::Cell>()
            + core::mem::size_of::<blaze_vt::page::Row>();
        let mut vt = Opts::new(cols, rows, opts.scrollback.min(10_000).saturating_mul(row_bytes));
        vt.cell_px = Some(blaze_vt::terminal::Pixels { width: CELL_PX.0, height: CELL_PX.1 });
        vt.device = DEVICE;
        vt.xtversion = XTVERSION.as_bytes();
        let mut term = Terminal::new_in(vt, alloc.local())?;
        apply_theme(&mut term, opts.theme);
        term.set_color_scheme(Some(scheme(opts.dark)));
        Ok(Term { alloc, term, back: 0, changes: Changes::default() })
    }

    /// The blaze-vt terminal itself, for anything this API leaves out.
    #[must_use]
    pub fn raw(&self) -> &Terminal<'static> {
        &self.term
    }

    /// Takes the effects into [`Changes`].
    fn note_effects(&mut self) {
        let effects = self.term.take_effects();
        for e in effects.iter() {
            // Effect is non-exhaustive. Count unknown effects alongside known unhandled ones.
            if matches!(e, Effect::Bell) {
                self.changes.bells = self.changes.bells.saturating_add(1);
            } else if matches!(e, Effect::TitleChanged) {
                self.changes.title = true;
            } else if matches!(e, Effect::PwdChanged) {
                self.changes.pwd = true;
            } else {
                self.changes.unhandled = self.changes.unhandled.saturating_add(1);
            }
        }
    }

    /// Parse program output. Any reply it asks for is dropped (see [`Term::query`]).
    pub fn feed(&mut self, bytes: &[u8]) {
        self.term.feed(bytes);
        drop(self.term.take_replies());
        self.note_effects();
    }

    /// Parse `bytes` (normally one terminal query) and pass the reply to `read`. Set the theme and the appearance first
    /// ([`Term::set_theme`], [`Term::set_dark`]) so OSC 4/10/11 follow a theme edit or a light/dark switch.
    pub fn query<R>(&mut self, bytes: &[u8], read: impl FnOnce(&[u8]) -> R) -> R {
        drop(self.term.take_replies());
        self.term.feed(bytes);
        self.note_effects();
        read(&self.term.take_replies())
    }

    /// Make `t` the default colours (ink, ground, cursor, the 256-colour palette); colours a program set by OSC stay.
    pub fn set_theme(&mut self, t: &Theme) {
        apply_theme(&mut self.term, t);
    }

    /// The appearance `CSI ? 996 n` reports (and reports unasked under mode 2031 when it changes).
    pub fn set_dark(&mut self, dark: bool) {
        self.term.set_color_scheme(Some(scheme(dark)));
    }

    /// Resize to [`bounded_grid`] dimensions, reflowing the primary screen.
    pub fn resize(&mut self, cols: u16, rows: u16) {
        let (cols, rows) = bounded_grid(cols, rows);
        self.term.resize(cols, rows);
        drop(self.term.take_replies());
        self.note_effects();
    }

    /// Columns and rows.
    #[must_use]
    pub fn size(&self) -> (u16, u16) {
        let n = |v: usize| u16::try_from(v).unwrap_or(u16::MAX);
        (n(self.term.cols()), n(self.term.rows()))
    }

    /// The title, invalid UTF-8 replaced.
    pub fn title_in<'o>(&self, alloc: Alloc<'o>) -> Result<cap::String, TermError> {
        lossy_in(self.term.title(), alloc)
    }

    /// The working directory OSC 7 set, invalid UTF-8 replaced.
    pub fn pwd_in<'o>(&self, alloc: Alloc<'o>) -> Result<cap::String, TermError> {
        lossy_in(self.term.pwd(), alloc)
    }

    /// The title's bytes as the program set them.
    #[must_use]
    pub fn title_bytes(&self) -> &[u8] {
        self.term.title()
    }

    /// Title, pwd and bell events since the last call.
    pub fn take_changes(&mut self) -> Changes {
        core::mem::take(&mut self.changes)
    }

    #[must_use]
    pub fn mode(&self, m: Mode) -> bool {
        self.term.mode(m)
    }

    #[must_use]
    pub fn modes(&self) -> Modes {
        let m = |x| self.mode(x);
        let flags = self.term.flags();
        Modes {
            app_cursor: m(Mode::CursorKeys),
            app_keypad: m(Mode::KeypadKeys),
            bracketed_paste: m(Mode::BracketedPaste),
            mouse: flags.mouse_event,
            mouse_format: flags.mouse_format,
            focus_events: m(Mode::FocusEvent),
            alt_scroll: m(Mode::MouseAlternateScroll),
            alt_screen: self.alternate_screen(),
            sync_output: m(Mode::SynchronizedOutput),
            cursor_visible: m(Mode::CursorVisible),
            kitty_flags: self.term.screen().kitty.current().bits(),
        }
    }

    #[must_use]
    pub fn alternate_screen(&self) -> bool {
        self.term.active() == Which::Alternate
    }

    #[must_use]
    pub fn application_cursor(&self) -> bool {
        self.mode(Mode::CursorKeys)
    }

    #[must_use]
    pub fn bracketed_paste(&self) -> bool {
        self.mode(Mode::BracketedPaste)
    }

    /// Shape, blink and whether the program chose them.
    fn look(&self) -> (CursorShape, bool, bool) {
        let blinking = self.mode(Mode::CursorBlinking);
        let (shape, explicit) = match self.term.screen().cursor.shape {
            blaze_vt::screen::CursorShape::Bar => (CursorShape::Bar, true),
            blaze_vt::screen::CursorShape::Underline => (CursorShape::Underline, true),
            // GAP: blaze-vt gives `CSI 0 q` and `CSI 2 q` the same steady block, so only a blinking block is
            // known to be the program's choice.
            blaze_vt::screen::CursorShape::Block => (CursorShape::Block, blinking),
            blaze_vt::screen::CursorShape::BlockHollow => (CursorShape::Block, false),
        };
        (shape, blinking, explicit)
    }

    /// The cursor: place in the active area, visibility, and DECSCUSR shape/blink/explicitness.
    #[must_use]
    pub fn cursor(&self) -> Cursor {
        let (shape, blinking, explicit) = self.look();
        let c = &self.term.screen().cursor;
        let n = |v: usize| u16::try_from(v).unwrap_or(u16::MAX);
        Cursor { x: n(c.x), y: n(c.y), visible: self.mode(Mode::CursorVisible), blinking, shape, explicit }
    }

    /// Show `n` rows back into the history (0: the live screen), clamped to what there is.
    pub fn set_scrollback(&mut self, n: usize) {
        self.back = n.min(self.history());
    }

    /// How many rows back the viewport shows.
    #[must_use]
    pub fn scrollback(&self) -> usize {
        self.back.min(self.history())
    }

    /// Where the viewport sits in the screen and its history, in rows: what a scroller shows.
    #[must_use]
    pub fn scrollbar(&self) -> Scrollbar {
        let pages = &self.term.screen().pages;
        let total = u64::try_from(pages.total()).unwrap_or(u64::MAX);
        let rows = u64::try_from(pages.rows()).unwrap_or(u64::MAX);
        let offset = u64::try_from(pages.active_top() - self.scrollback()).unwrap_or(u64::MAX);
        Scrollbar { total, offset, len: rows }
    }

    /// Rows of history above the live screen.
    #[must_use]
    pub fn history(&self) -> usize {
        self.term.screen().pages.active_top()
    }

    /// The viewport into `alloc`: its rows of cells (with dirty flags) and the cursor, if it is within the viewport
    /// (check `visible` before drawing it).
    pub fn rows_in<'o>(&self, alloc: Alloc<'o>) -> Result<(Rows<'o>, Option<Cursor>), TermError> {
        let s = self.term.screen();
        let back = self.scrollback();
        let top = s.pages.active_top() - back;
        let nrows = s.rows();
        let (shape, blinking, explicit) = self.look();
        let n = |v: usize| u16::try_from(v).unwrap_or(u16::MAX);
        let cy = s.cursor.y + back;
        let cursor = (cy < nrows).then(|| Cursor {
            x: n(s.cursor.x),
            y: n(cy),
            visible: self.mode(Mode::CursorVisible),
            blinking,
            shape,
            explicit,
        });
        let rows = with alloc = alloc { cap::Vec::try_with_capacity(nrows) }?;
        let mut out = Rows { alloc, rows };
        for y in 0..nrows {
            let r = top + y;
            let meta = s.pages.row(r);
            let raw = s.pages.cells(r);
            let cells = with alloc = alloc { cap::Vec::try_with_capacity(raw.len()) }?;
            let mut row = Row { alloc, cells, dirty: meta.dirty || s.all_dirty, wrapped: meta.wrap };
            for &c in raw {
                let style = s.style(c.style_id());
                let wide = c.wide();
                let mut text = LinearGuard::new(cap::String::new(), |s: cap::String| s.drop_with(alloc));
                let spacer = with alloc = alloc { self.append_cell(&mut text, c, "") }?;
                let link = match s.cell_link(c) {
                    0 => None,
                    id => match s.links.get(id) {
                        Some((uri, _)) => Some(lossy_in(uri, alloc)?),
                        None => None,
                    },
                };
                let f = style.flags;
                let cell = Cell {
                    text: LinearGuard::dismiss(text),
                    fg: style.fg.into(),
                    bg: style.bg.into(),
                    underline_color: style.underline_color.into(),
                    underline: f.underline,
                    bold: f.bold,
                    italic: f.italic,
                    faint: f.faint,
                    blink: f.blink,
                    inverse: f.inverse,
                    invisible: f.invisible,
                    strikethrough: f.strikethrough,
                    overline: f.overline,
                    wide: wide == blaze_vt::page::Wide::Wide,
                    spacer,
                    link,
                };
                let pushed = with alloc = alloc { row.cells.try_push(cell) };
                if let Err(r) = pushed {
                    r.value.drop_with(alloc);
                    return Err(r.why.into());
                }
            }
            let pushed = with alloc = alloc { out.rows.try_push(row) };
            if let Err(r) = pushed {
                return Err(r.why.into());
            }
        }
        Ok((out, cursor))
    }

    /// [`Term::rows_in`] in the terminal's own allocator.
    pub fn rows(&self) -> Result<(Rows<'static>, Option<Cursor>), TermError> {
        self.rows_in(self.alloc.local())
    }

    /// Whether anything changed since the last [`Term::clean`].
    #[must_use]
    pub fn dirty(&self) -> Dirty {
        let s = self.term.screen();
        if s.all_dirty {
            return Dirty::Full;
        }
        let top = s.pages.active_top();
        if (0..s.rows()).any(|y| s.pages.row(top + y).dirty) { Dirty::Partial } else { Dirty::Clean }
    }

    /// Mark the frame and every row clean (after drawing them).
    pub fn clean(&mut self) {
        self.term.take_damage(|_| {});
    }

    /// The viewport as text into `alloc`: one line per row, trailing blanks trimmed, trailing empty lines dropped.
    pub fn text_in<'o>(&self, alloc: Alloc<'o>) -> Result<cap::String, TermError> {
        let pages = &self.term.screen().pages;
        let top = pages.active_top() - self.scrollback();
        let mut out = self.read_text((top, 0), (top + pages.rows() - 1, pages.cols()), false, alloc)?;
        let end = out.trim_end_matches('\n').len();
        out.truncate(end);
        Ok(out)
    }

    /// Text between viewport cells, with the final column exclusive. Soft wraps join without trimming spaces.
    pub fn contents_between_in<'o>(
        &self,
        (r0, c0): (u16, u16),
        (r1, c1): (u16, u16),
        alloc: Alloc<'o>,
    ) -> Result<cap::String, TermError> {
        let pages = &self.term.screen().pages;
        let top = pages.active_top() - self.scrollback();
        let start = (top + usize::from(r0), usize::from(c0));
        let end = if usize::from(r1) >= pages.rows() {
            (top + pages.rows() - 1, pages.cols())
        } else {
            (top + usize::from(r1), usize::from(c1))
        };
        self.read_text(start, end, true, alloc)
    }

    /// Inclusive selection in live screen coordinates. Negative rows address history.
    pub fn selection_text(
        &self,
        ((r0, c0), (r1, c1)): ((i64, u16), (i64, u16)),
    ) -> Result<LinearGuard<cap::String, impl FnOnce(cap::String)>, TermError> {
        let alloc = self.alloc.local();
        let guard = move |s: cap::String| s.drop_with(alloc);
        let pages = &self.term.screen().pages;
        let top = i64::try_from(pages.active_top()).unwrap_or(i64::MAX);
        let last = i64::try_from(pages.rows()).unwrap_or(i64::MAX) - 1;
        if r1 < -top || r0 > last {
            return Ok(LinearGuard::new(cap::String::new(), guard));
        }
        let page_row = |r| usize::try_from(top.saturating_add(r)).unwrap_or(0);
        let start = if r0 < -top { (0, 0) } else { (page_row(r0), usize::from(c0)) };
        let end = if r1 > last {
            (pages.total() - 1, pages.cols())
        } else {
            (page_row(r1), usize::from(c1) + 1)
        };
        Ok(LinearGuard::new(self.read_text(start, end, true, alloc)?, guard))
    }

    /// Read page cells directly. A text query needs neither styles nor hyperlink copies.
    fn read_text<'o>(
        &self,
        (r0, c0): (usize, usize),
        (r1, c1): (usize, usize),
        join_wraps: bool,
        alloc: Alloc<'o>,
    ) -> Result<cap::String, TermError> {
        let pages = &self.term.screen().pages;
        let mut out = LinearGuard::new(cap::String::new(), |s: cap::String| s.drop_with(alloc));
        for r in r0..=r1 {
            let cells = pages.cells(r);
            let to = if r == r1 { c1.min(cells.len()) } else { cells.len() };
            let from = if r == r0 { c0.min(to) } else { 0 };
            let begin = out.len();
            for &cell in cells.iter().take(to).skip(from) {
                with alloc = alloc { self.append_cell(&mut out, cell, " ") }?;
            }
            if r == r1 || !join_wraps || !pages.row(r).wrap {
                if let Some(line) = out.as_str().get(begin..) {
                    let end = begin + line.trim_end().len();
                    out.truncate(end);
                }
                if r != r1 {
                    with alloc = alloc { out.try_push('\n') }?;
                }
            }
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Append one grapheme and report whether this was a spacer cell.
    fn append_cell(
        &self,
        out: &mut cap::String,
        cell: blaze_vt::page::Cell,
        blank: &str,
    ) -> Result<bool, AllocFailure> using alloc: Alloc<'_> {
        if matches!(cell.wide(), blaze_vt::page::Wide::SpacerTail | blaze_vt::page::Wide::SpacerHead) {
            return Ok(true);
        }
        if cell.codepoint() == 0 {
            out.try_push_str(blank)?;
        } else {
            push_cp(out, cell.codepoint())?;
            for &cp in self.term.screen().graphemes(cell) {
                push_cp(out, cp)?;
            }
        }
        Ok(false)
    }

    /// Lend `read` the escape codes that rebuild this terminal's state on a fresh one of the same size: blaze-vt's canonical
    /// snapshot streams (`snapshot::capture`) joined into the one stream a client feeds itself: the primary screen
    /// with its history, styles, hyperlinks, palette, title and pwd; then, when the alternate screen is shown,
    /// `CSI ? 1049 h` and the alternate screen with the modes, cursor and pen. The snapshot's soft-wrap marks are
    /// not in any stream (a gap: a fresh client rewraps those rows as hard breaks on its next resize).
    pub fn vt_snapshot_in<R>(&self, alloc: Alloc<'_>, read: impl FnOnce(&[u8]) -> R) -> Result<R, TermError> {
        let snap = self.term.snapshot_vt(alloc)?;
        let mut out = snap.primary_vt;
        if snap.active_alt {
            out.try_extend_from_slice(b"\x1b[?1049h")?;
            if let Some(alt) = &snap.alt_vt {
                out.try_extend_from_slice(alt)?;
            }
        }
        Ok(read(&out))
    }

    /// Drop the returned buffer with `alloc`. The bytes a key event sends, encoded the way the program asked (cursor/keypad modes, kitty flags, ...).
    /// `text` is what the key typed (None for none); `unshifted` the key's character without modifiers.
    pub fn encode_key_in<'o>(
        &self,
        k: Key,
        mods: KeyMods,
        action: KeyAction,
        text: Option<&str>,
        unshifted: Option<char>,
        alloc: Alloc<'o>,
    ) -> Result<cap::Vec<u8>, TermError> {
        let event = KeyEvent {
            action,
            key: k,
            mods,
            consumed_mods: KeyMods::NONE,
            composing: false,
            utf8: text.unwrap_or_default().as_bytes(),
            unshifted_codepoint: unshifted,
        };
        let opts: EncodeOpts = self.term.input_opts(Platform::MacOs, OptionAsAlt::False);
        // Start small even for long input. Only grow after the encoder fills the buffer.
        let mut size = key::max_len(&event).min(4096);
        let mut out = LinearGuard::new(cap::Vec::new(), |v: cap::Vec<u8>| v.drop_with(alloc));
        loop {
            with alloc = alloc { out.try_resize(size, 0) }?;
            // On BufferFull discard the partial escape sequence and retry the whole key.
            match key::encode(&event, &opts, &mut out) {
                Ok(bytes) => {
                    let n = bytes.len();
                    out.truncate(n);
                    return Ok(LinearGuard::dismiss(out));
                }
                Err(_) => {
                    size = size.saturating_mul(2).max(1);
                }
            }
        }
    }
}

fn push_cp(s: &mut cap::String, cp: u32) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    s.try_push(char::from_u32(cp).unwrap_or('\u{fffd}'))
}

/// `bytes` as text in `alloc`, each invalid sequence as U+FFFD (std's `from_utf8_lossy`).
fn lossy_in<'o>(bytes: &[u8], alloc: Alloc<'o>) -> Result<cap::String, TermError> {
    let text = with alloc = alloc { cap::String::try_with_capacity(bytes.len().min(4096)) }?;
    let mut s = LinearGuard::new(text, |s: cap::String| s.drop_with(alloc));
    for chunk in bytes.utf8_chunks() {
        with alloc = alloc { s.try_push_str(chunk.valid()) }?;
        if !chunk.invalid().is_empty() {
            with alloc = alloc { s.try_push('\u{fffd}') }?;
        }
    }
    Ok(LinearGuard::dismiss(s))
}
