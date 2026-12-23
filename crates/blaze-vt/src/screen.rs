//! A screen: its rows ([`PageList`]), what their cells name out of line (interned styles,
//! grapheme codepoints, hyperlinks), the cursor, the saved cursor, the charsets, protection,
//! and the kitty keyboard flags. Ports ghostty's Screen.zig and the parts of PageList.zig a
//! terminal reaches (scroll, erase history, scroll clear, resize with and without reflow).
//!
//! Every out-of-line thing is reference-counted by the cells that name it (and the cursor, for
//! its style and hyperlink): a cell overwritten or cleared releases what it named, so nothing
//! outlives its last cell. The tables are per screen, so a row moved anywhere in its screen
//! (scroll, reflow) keeps its ids as they are.

use core::hash::{Hash, Hasher};

use blaze_own::planted::Planted;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec, replace_linear};

use crate::input::key::KittyFlags;
use crate::page::{Cell, MAX_EXT, PageList, Row, RowPrompt, SemanticContent, Wide};
use crate::plant::VtPlant;
use crate::style::{Color, Style};

/// Why the screen could not keep something, counted in [`ScreenStats`] (the screen degrades as
/// ghostty does: a style falls back to the default, a grapheme codepoint or hyperlink is
/// dropped).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    /// The allocator refused.
    Alloc(AllocFailure),
    /// 65535 distinct styles are live: a cell's style id is 16 bits.
    Styles,
    /// The extension table, grapheme arena or hyperlink payload budget is full.
    Ext,
}

impl From<AllocFailure> for Refused {
    fn from(f: AllocFailure) -> Refused {
        Refused::Alloc(f)
    }
}

/// What a screen has refused since it was made.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ScreenStats {
    pub styles_refused: u64,
    pub ext_refused: u64,
    pub alloc_failed: u64,
    /// The first allocation failure, kept for the caller.
    pub first_failure: Option<AllocFailure>,
}

impl ScreenStats {
    pub fn note(&mut self, why: Refused) {
        match why {
            Refused::Alloc(f) => {
                self.alloc_failed = self.alloc_failed.saturating_add(1);
                if self.first_failure.is_none() {
                    self.first_failure = Some(f);
                }
            }
            Refused::Styles => self.styles_refused = self.styles_refused.saturating_add(1),
            Refused::Ext => self.ext_refused = self.ext_refused.saturating_add(1),
        }
    }
}

// Screen IDs fit every supported pointer width. An unrepresentable ID misses the slice.
fn screen_index(id: u32) -> usize {
    usize::try_from(id).unwrap_or(usize::MAX)
}

/// FNV-1a over what `Hash` writes: the styles table's hash (no seed is needed: a style's bytes
/// come from SGR parameters, at most 65535 live).
fn style_hash(s: &Style) -> usize {
    let mut h = blaze_hash::Fnv1a64::new();
    s.hash(&mut h);
    // Only low bits participate in probing (at most 2^17 slots for u16 IDs).
    let [a, b, c, d, ..] = h.finish().to_le_bytes();
    screen_index(u32::from_le_bytes([a, b, c, d]))
}

#[derive(Clone, Copy)]
struct StyleEntry {
    style: Style,
    refs: u64,
}

/// Interned styles: id 0 is the default style and is never counted; every other id is held by
/// the cells (and cursors) that name it, and freed when the last lets go.
pub struct StyleSet<'a> {
    alloc: Alloc<'a>,
    entries: Vec<StyleEntry>,
    free: Vec<u16>,
    /// Open addressing, linear probing: 0 is an empty slot, else an id.
    table: Vec<u16>,
    live: usize,
}

impl Drop for StyleSet<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.entries, Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.free, Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.table, Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> StyleSet<'a> {
    pub fn new(alloc: Alloc<'a>) -> StyleSet<'a> {
        let entries = Vec::new();
        StyleSet { alloc, entries, free: Vec::new(), table: Vec::new(), live: 0 }
    }

    /// Distinct non-default styles live.
    pub fn live(&self) -> usize {
        self.live
    }

    pub fn get(&self, id: u16) -> &Style {
        match self.entries.get(usize::from(id)) {
            Some(e) if e.refs > 0 => &e.style,
            Some(_) | None => &Cursor::HOME.style,
        }
    }

    /// References held on `id`, capped at u32::MAX for the public counter.
    pub fn refs(&self, id: u16) -> u32 {
        self.entries.get(usize::from(id)).map_or(0, |e| u32::try_from(e.refs).unwrap_or(u32::MAX))
    }

    fn find(&self, style: &Style) -> Option<u16> {
        let mask = self.table.len().checked_sub(1)?;
        let mut i = style_hash(style) & mask;
        loop {
            let id = *self.table.get(i)?;
            if id == 0 {
                return None;
            }
            if self.entries.get(usize::from(id))?.style == *style {
                return Some(id);
            }
            i = (i + 1) & mask;
        }
    }

    fn place(table: &mut [u16], id: u16, style: &Style) {
        // acquire keeps the table at most half full.
        let mask = table.len().saturating_sub(1);
        let mut i = style_hash(style) & mask;
        while let Some(slot) = table.get_mut(i) {
            if *slot == 0 {
                *slot = id;
                return;
            }
            i = (i + 1) & mask;
        }
    }

    fn rehash(&mut self, size: usize) -> Result<(), AllocFailure> {
        let alloc = self.alloc;
        let table = with alloc = alloc { Vec::try_with_capacity(size)? };
        let mut table = LinearGuard::new(table, move |v| v.drop_with(alloc));
        with alloc = alloc { table.try_resize(size, 0u16)?; };
        for (id, entry) in (1..=u16::MAX).zip(self.entries.iter().skip(1)) {
            if entry.refs > 0 {
                Self::place(&mut table, id, &entry.style);
            }
        }
        replace_linear(&mut self.table, LinearGuard::dismiss(table)).drop_with(alloc);
        Ok(())
    }

    /// The id of `style` with `n` more references on it, interned if new.
    pub fn acquire(&mut self, style: &Style, n: u32) -> Result<u16, Refused> {
        if style.is_default() || n == 0 {
            return Ok(0);
        }
        if self.entries.is_empty() {
            with alloc = self.alloc {
                self.entries.try_push(StyleEntry { style: Style::default(), refs: 0 }).map_err(|r| r.why)?;
            };
        }
        if let Some(id) = self.find(style) {
            let entry = self.entries.get_mut(usize::from(id)).ok_or(Refused::Styles)?;
            entry.refs = entry.refs.checked_add(u64::from(n)).ok_or(Refused::Styles)?;
            return Ok(id);
        }
        if (self.live + 1) * 2 > self.table.len() {
            self.rehash((self.table.len() * 2).max(16))?;
        }
        let id = match self.free.pop() {
            Some(id) => {
                let entry = self.entries.get_mut(usize::from(id)).ok_or(Refused::Styles)?;
                *entry = StyleEntry { style: *style, refs: u64::from(n) };
                id
            }
            None => {
                let Ok(id) = u16::try_from(self.entries.len()) else {
                    return Err(Refused::Styles);
                };
                with alloc = self.alloc { self.free.try_reserve(self.entries.len())?; };
                let entry = StyleEntry { style: *style, refs: u64::from(n) };
                with alloc = self.alloc { self.entries.try_push(entry).map_err(|refused| refused.why)?; };
                id
            }
        };
        self.live += 1;
        Self::place(&mut self.table, id, style);
        Ok(id)
    }

    /// `n` more references on `id`.
    pub fn add(&mut self, id: u16, n: u32) {
        if let Some(e) = self.entries.get_mut(usize::from(id)) {
            if e.refs > 0 {
                e.refs = e.refs.saturating_add(u64::from(n));
            }
        }
    }

    /// `n` references let go of `id`; the last frees it.
    pub fn release(&mut self, id: u16, n: u32) {
        if id == 0 || n == 0 {
            return;
        }
        let Some(e) = self.entries.get_mut(usize::from(id)) else { return };
        let n = u64::from(n);
        if n > e.refs {
            return;
        }
        e.refs -= n;
        if e.refs > 0 {
            return;
        }
        // Remove from the table by backward shift.
        let Some(mask) = self.table.len().checked_sub(1) else { return };
        let mut i = style_hash(&e.style) & mask;
        loop {
            let Some(slot) = self.table.get_mut(i) else { return };
            if *slot == id {
                *slot = 0;
                break;
            }
            if *slot == 0 {
                return;
            }
            i = (i + 1) & mask;
        }
        let mut j = i;
        loop {
            j = (j + 1) & mask;
            let Some(&other) = self.table.get(j) else { return };
            if other == 0 {
                break;
            }
            let Some(entry) = self.entries.get(usize::from(other)) else { return };
            let k = style_hash(&entry.style) & mask;
            let movable = if i <= j { k <= i || k > j } else { k <= i && k > j };
            if movable {
                self.table.swap(i, j);
                i = j;
            }
        }
        self.live -= 1;
        with alloc = self.alloc { self.free.push(id); };
    }
}

#[derive(Clone, Copy, Default)]
struct Ext {
    occupied: bool,
    /// The hyperlink id, 0 for none.
    link: u32,
    /// The grapheme codepoints after the cell's first, in `cps`.
    start: usize,
    len: u16,
    cap: u16,
}

// A cell count alone permits gigabytes of combining marks or OSC 8 payloads.
// Budget each pool independently, in addition to the packed cell ID limit.
const MAX_GRAPHEME_SLOTS: usize = (16 << 20) / size_of::<u32>();
const MAX_LINK_BYTES: usize = 16 << 20;

/// Cells' out-of-line entries: the codepoints of a grapheme after its first, and a hyperlink
/// id. Each entry is owned by exactly one cell.
pub struct ExtTable<'a> {
    alloc: Alloc<'a>,
    entries: Vec<Ext>,
    free: Vec<u32>,
    cps: Vec<u32>,
    /// Slots of `cps` no entry uses any more.
    dead: usize,
    live: usize,
}

impl Drop for ExtTable<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.entries, Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.free, Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.cps, Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> ExtTable<'a> {
    pub fn new(alloc: Alloc<'a>) -> ExtTable<'a> {
        let entries = Vec::new();
        ExtTable { alloc, entries, free: Vec::new(), cps: Vec::new(), dead: 0, live: 0 }
    }

    pub fn live(&self) -> usize {
        self.live
    }

    fn take(&mut self, link: u32) -> Result<u32, Refused> {
        if self.entries.is_empty() {
            with alloc = self.alloc {
                self.entries.try_push(Ext::default()).map_err(|r| r.why)?;
            };
        }
        let id = match self.free.pop() {
            Some(id) => id,
            None => {
                let Ok(id) = u32::try_from(self.entries.len()) else {
                    return Err(Refused::Ext);
                };
                if id > MAX_EXT {
                    return Err(Refused::Ext);
                }
                with alloc = self.alloc { self.free.try_reserve(self.entries.len())?; };
                with alloc = self.alloc {
                    self.entries.try_push(Ext::default()).map_err(|r| r.why)?;
                };
                id
            }
        };
        let slot = self.entries.get_mut(screen_index(id)).ok_or(Refused::Ext)?;
        *slot = Ext { occupied: true, link, ..Ext::default() };
        self.live += 1;
        Ok(id)
    }

    fn give(&mut self, id: u32) {
        let Some(e) = self.entries.get_mut(screen_index(id)) else { return };
        if !e.occupied {
            return;
        }
        self.dead += usize::from(e.cap);
        *e = Ext::default();
        with alloc = self.alloc { self.free.push(id); };
        self.live -= 1;
    }

    pub fn graphemes(&self, id: u32) -> &[u32] {
        let Some(e) = self.entries.get(screen_index(id)) else { return &[] };
        self.cps.get(e.start..e.start.saturating_add(usize::from(e.len))).unwrap_or(&[])
    }

    pub fn link(&self, id: u32) -> u32 {
        self.entries.get(screen_index(id)).map_or(0, |e| e.link)
    }

    fn push_cp(&mut self, id: u32, cp: u32) -> Result<(), Refused> {
        let (occupied, len, cap) = {
            let e = self.entries.get(screen_index(id)).ok_or(Refused::Ext)?;
            (e.occupied, e.len, e.cap)
        };
        if !occupied || len == u16::MAX {
            return Err(Refused::Ext);
        }
        if len == cap {
            let new_cap = (cap.max(1)).saturating_mul(2);
            if self.cps.len().saturating_add(usize::from(new_cap)) > MAX_GRAPHEME_SLOTS
                && self.dead >= 4096.max(usize::from(new_cap))
            {
                self.compact_now()?;
            }
            let start = self.cps.len();
            if start.saturating_add(usize::from(new_cap)) > MAX_GRAPHEME_SLOTS {
                return Err(Refused::Ext);
            }
            let e = self.entries.get_mut(screen_index(id)).ok_or(Refused::Ext)?;
            let end = e.start.checked_add(usize::from(e.len)).ok_or(Refused::Ext)?;
            if end > start {
                return Err(Refused::Ext);
            }
            with alloc = self.alloc { self.cps.try_resize(start + usize::from(new_cap), 0)?; };
            self.cps.copy_within(e.start..end, start);
            self.dead += usize::from(e.cap);
            e.start = start;
            e.cap = new_cap;
        }
        let e = self.entries.get_mut(screen_index(id)).ok_or(Refused::Ext)?;
        let index = e.start.checked_add(usize::from(e.len)).ok_or(Refused::Ext)?;
        *self.cps.get_mut(index).ok_or(Refused::Ext)? = cp;
        e.len += 1;
        Ok(())
    }

    fn clear_graphemes(&mut self, id: u32) {
        let Some(e) = self.entries.get_mut(screen_index(id)) else { return };
        self.dead += usize::from(e.cap);
        e.start = 0;
        e.len = 0;
        e.cap = 0;
    }

    /// Packs `cps` when most of it is dead.
    fn compact(&mut self) -> Result<(), AllocFailure> {
        if self.dead < 4096 || self.dead * 2 < self.cps.len() {
            return Ok(());
        }
        self.compact_now()
    }

    fn compact_now(&mut self) -> Result<(), AllocFailure> {
        let alloc = self.alloc;
        let cps = with alloc = alloc { Vec::try_with_capacity(self.cps.len().saturating_sub(self.dead))? };
        let mut cps = LinearGuard::new(cps, move |v| v.drop_with(alloc));
        for e in self.entries.iter().filter(|e| e.cap != 0) {
            let len = usize::from(e.len);
            let span = self.cps.get(e.start..e.start.saturating_add(len))
                .ok_or(AllocFailure::CapacityOverflow {
                    what: "blaze_vt::screen::ExtTable::compact",
                    len: e.start,
                    additional: len,
                })?;
            with alloc = alloc { cps.try_extend_from_slice(span)?; };
        }
        // Publish offsets only after every source span has been copied.
        let mut start = 0;
        for e in self.entries.iter_mut().filter(|e| e.cap != 0) {
            e.start = start;
            e.cap = e.len;
            start += usize::from(e.len);
        }
        replace_linear(&mut self.cps, LinearGuard::dismiss(cps)).drop_with(alloc);
        self.dead = 0;
        Ok(())
    }
}

/// A hyperlink's id: the one OSC 8 gave, or one made for it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LinkId<'s> {
    Explicit(&'s [u8]),
    Implicit(u32),
}

struct Link {
    uri: Vec<u8>,
    explicit: Option<Vec<u8>>,
    implicit: u32,
    refs: u32,
}

impl DropWith<Alloc<'_>> for Link {
    fn drop_with(self, alloc: Alloc<'_>) {
        (self.uri, self.explicit).drop_with(alloc);
    }
}

/// Hyperlinks, held by the cells in them and the cursor while one is open.
pub struct LinkTable<'a> {
    alloc: Alloc<'a>,
    links: Vec<Option<Link>>,
    free: Vec<u32>,
    next_implicit: u32,
    payload_bytes: usize,
}

impl Drop for LinkTable<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.links, Vec::new()).drop_with_each(self.alloc, self.alloc);
        replace_linear(&mut self.free, Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> LinkTable<'a> {
    pub fn new(alloc: Alloc<'a>) -> LinkTable<'a> {
        let links = Vec::new();
        LinkTable { alloc, links, free: Vec::new(), next_implicit: 0, payload_bytes: 0 }
    }

    /// Live hyperlinks.
    pub fn live(&self) -> usize {
        self.links.iter().filter(|l| l.is_some()).count()
    }

    /// The link `id`'s URI and id.
    pub fn get(&self, id: u32) -> Option<(&[u8], LinkId<'_>)> {
        let l = self.links.get(screen_index(id))?.as_ref()?;
        let lid = match &l.explicit {
            Some(e) => LinkId::Explicit(e.as_slice()),
            None => LinkId::Implicit(l.implicit),
        };
        Some((l.uri.as_slice(), lid))
    }

    /// A link to `uri` with `id` (or a fresh implicit one), one reference held; an open link
    /// with the same explicit id and URI is shared.
    pub fn open(&mut self, uri: &[u8], id: Option<&[u8]>) -> Result<u32, Refused> {
        if self.links.is_empty() {
            with alloc = self.alloc {
                self.links.try_reserve(1)?;
                self.links.push(None);
            };
        }
        if let Some(want) = id {
            for (i, l) in self.links.iter_mut().enumerate() {
                if let Some(l) = l {
                    if l.uri.as_slice() == uri
                        && l.explicit.as_ref().is_some_and(|e| e.as_slice() == want)
                    {
                        let Ok(index) = u32::try_from(i) else { return Err(Refused::Ext) };
                        l.refs = l.refs.checked_add(1).ok_or(Refused::Ext)?;
                        return Ok(index);
                    }
                }
            }
        }
        let bytes = uri.len().saturating_add(id.map_or(0, |v| v.len()));
        if bytes > MAX_LINK_BYTES - self.payload_bytes
            || (self.free.is_empty() && self.links.len() > screen_index(MAX_EXT).saturating_add(1))
        {
            return Err(Refused::Ext);
        }
        let implicit = match id {
            Some(_) => self.next_implicit,
            None => self.next_implicit.checked_add(1).ok_or(Refused::Ext)?,
        };
        let alloc = self.alloc;
        let uri = with alloc = alloc { Vec::try_from_slice(uri)? };
        let mut link = LinearGuard::new(
            Link { uri, explicit: None, implicit, refs: 1 },
            move |link| link.drop_with(alloc),
        );
        if let Some(v) = id {
            let explicit = with alloc = alloc { Vec::try_from_slice(v)? };
            replace_linear(&mut link.explicit, Some(explicit)).drop_with(alloc);
        }
        let index = match self.free.pop() {
            Some(i) => {
                let slot = self.links.get_mut(screen_index(i)).ok_or(Refused::Ext)?;
                if slot.is_some() {
                    return Err(Refused::Ext);
                }
                replace_linear(slot, Some(LinearGuard::dismiss(link))).drop_with(alloc);
                i
            }
            None => {
                let Ok(index) = u32::try_from(self.links.len()) else {
                    return Err(Refused::Ext);
                };
                with alloc = alloc {
                    self.free.try_reserve(self.links.len())?;
                    self.links.try_reserve(1)?;
                    self.links.push(Some(LinearGuard::dismiss(link)));
                };
                index
            }
        };
        self.next_implicit = implicit;
        self.payload_bytes += bytes;
        Ok(index)
    }

    pub fn add(&mut self, id: u32) {
        if let Some(Some(l)) = self.links.get_mut(screen_index(id)) {
            l.refs = l.refs.saturating_add(1);
        }
    }

    pub fn release(&mut self, id: u32) {
        if id == 0 {
            return;
        }
        let Some(slot) = self.links.get_mut(screen_index(id)) else { return };
        let Some(l) = slot.as_mut() else { return };
        l.refs -= 1;
        if l.refs == 0 {
            self.payload_bytes -= l.uri.len() + l.explicit.as_ref().map_or(0, |v| v.len());
            slot.take().drop_with(self.alloc);
            with alloc = self.alloc { self.free.push(id); };
        }
    }
}

/// The four charset tables a slot can name (charsets.zig).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Charset {
    #[default]
    Utf8,
    Ascii,
    British,
    DecSpecial,
}

/// G0–G3.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Slot {
    #[default]
    G0 = 0,
    G1 = 1,
    G2 = 2,
    G3 = 3,
}

impl Slot {
    pub(crate) const fn index(self) -> usize {
        match self {
            Self::G0 => 0,
            Self::G1 => 1,
            Self::G2 => 2,
            Self::G3 => 3,
        }
    }
}

/// The designated charsets and what GL, GR and a single shift invoke (Screen.zig:199).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Charsets {
    pub sets: [Charset; 4],
    pub gl: Slot,
    pub gr: Slot,
    pub single_shift: Option<Slot>,
}

impl Default for Charsets {
    fn default() -> Charsets {
        Charsets { sets: [Charset::Utf8; 4], gl: Slot::G0, gr: Slot::G2, single_shift: None }
    }
}

/// DEC Special Graphics for 0x60–0x7E (charsets.zig `dec_special`).
const DEC_SPECIAL: [u32; 31] = [
    0x25C6, 0x2592, 0x2409, 0x240C, 0x240D, 0x240A, 0x00B0, 0x00B1, 0x2424, 0x240B, 0x2518, 0x2510,
    0x250C, 0x2514, 0x253C, 0x23BA, 0x23BB, 0x2500, 0x23BC, 0x23BD, 0x251C, 0x2524, 0x2534, 0x252C,
    0x2502, 0x2264, 0x2265, 0x03C0, 0x2260, 0x00A3, 0x00B7,
];

/// `cp` through charset `set` (Terminal.zig `printCell`, 1242): UTF-8 and ASCII as is; a
/// table charset maps a byte, and anything past 0xFF becomes a space.
pub fn map_charset(set: Charset, cp: u32) -> u32 {
    match set {
        Charset::Utf8 | Charset::Ascii => cp,
        Charset::British | Charset::DecSpecial if cp > 0xFF => u32::from(b' '),
        Charset::British if cp == 0x23 => 0xA3,
        Charset::DecSpecial if (0x60..=0x7E).contains(&cp) => {
            DEC_SPECIAL.get(screen_index(cp - 0x60)).copied().unwrap_or(cp)
        },
        Charset::British | Charset::DecSpecial => cp,
    }
}

/// The shape DECSCUSR asks the cursor to take.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum CursorShape {
    #[default]
    Block,
    Underline,
    Bar,
    BlockHollow,
}

/// The cursor (Screen.zig `Cursor`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cursor {
    pub x: usize,
    pub y: usize,
    pub pending_wrap: bool,
    pub protected: bool,
    pub style: Style,
    /// `style`'s id in the screen's set, one reference held by the cursor.
    pub style_id: u16,
    pub shape: CursorShape,
    /// The open hyperlink's id in the screen's table, 0 for none; one reference held.
    pub hyperlink: u32,
    pub semantic: SemanticContent,
    pub semantic_clear_eol: bool,
}

impl Cursor {
    const HOME: Cursor = Cursor {
        x: 0,
        y: 0,
        pending_wrap: false,
        protected: false,
        style: Style {
            fg: Color::None,
            bg: Color::None,
            underline_color: Color::None,
            flags: crate::style::Flags {
                bold: false,
                italic: false,
                faint: false,
                blink: false,
                inverse: false,
                invisible: false,
                strikethrough: false,
                overline: false,
                underline: crate::style::Underline::None,
            },
        },
        style_id: 0,
        shape: CursorShape::Block,
        hyperlink: 0,
        semantic: SemanticContent::Output,
        semantic_clear_eol: false,
    };
}

/// What DECSC saves (Screen.zig `SavedCursor`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SavedCursor {
    pub x: usize,
    pub y: usize,
    pub style: Style,
    pub protected: bool,
    pub pending_wrap: bool,
    pub origin: bool,
    pub charset: Charsets,
}

/// The last protection mode asked for: ISO (SPA) makes every erase respect protection, even
/// after EPA; DEC (DECSCA) only the selective erases (Terminal.zig:1709).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum ProtectedMode {
    #[default]
    Off,
    Iso,
    Dec,
}

/// The kitty keyboard flags stack, 8 entries, the oldest evicted when full (kitty/key.zig
/// `KeyFlagStack`). The flags themselves are the key encoder's [`KittyFlags`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct KittyFlagStack {
    flags: [KittyFlags; 8],
    idx: u8,
}

/// How `CSI = flags ; mode u` combines.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KittySet {
    Set,
    Or,
    Not,
}

impl KittyFlagStack {
    fn slot<T>([a, b, c, d, e, f, g, h]: [T; 8], idx: u8) -> T {
        match idx & 7 {
            0 => a,
            1 => b,
            2 => c,
            3 => d,
            4 => e,
            5 => f,
            6 => g,
            _ => h,
        }
    }

    pub fn current(&self) -> KittyFlags {
        Self::slot(self.flags, self.idx)
    }
    /// `CSI = v ; mode u`, `v` the protocol's integer.
    pub fn set(&mut self, mode: KittySet, v: u8) {
        let f = Self::slot(self.flags.each_mut(), self.idx);
        let cur = f.bits();
        *f = KittyFlags::from_bits(match mode {
            KittySet::Set => v,
            KittySet::Or => cur | v,
            KittySet::Not => cur & !v,
        });
    }
    /// `CSI > v u`.
    pub fn push(&mut self, v: u8) {
        self.idx = (self.idx + 1) & 7;
        *Self::slot(self.flags.each_mut(), self.idx) = KittyFlags::from_bits(v);
    }
    pub fn pop(&mut self, n: usize) {
        if n >= 8 {
            *self = KittyFlagStack::default();
            return;
        }
        for _ in 0..n {
            *Self::slot(self.flags.each_mut(), self.idx) = KittyFlags::DISABLED;
            self.idx = self.idx.wrapping_sub(1) & 7;
        }
    }
}

/// What a resize asks of a screen.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Resize {
    pub cols: usize,
    pub rows: usize,
    /// Soft-wrapped rows are rewrapped to the new width (the primary screen with DECAWM).
    pub reflow: bool,
    /// Clear the prompt the cursor is in so the shell redraws it (OSC 133, kitty `redraw`).
    pub prompt_redraw: PromptRedraw,
}

/// What [`Screen::set_semantic_content`] sets (ghostty's `cursorSetSemanticContent` union).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SemanticSet {
    Output,
    /// `clear_eol`: the next linefeed puts the cursor back to output (OSC 133 B's default).
    Input {
        clear_eol: bool,
    },
    /// A prompt; `continuation` marks the row a continuation of the prompt above.
    Prompt {
        continuation: bool,
    },
}

/// OSC 133's `redraw` option (ghostty's `osc.semantic_prompt.Redraw`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum PromptRedraw {
    False,
    #[default]
    True,
    Last,
}

/// A screen: primary or alternate.
pub struct Screen<'a, P> {
    alloc: Alloc<'a>,
    pub pages: PageList<'a, P>,
    pub styles: StyleSet<'a>,
    pub ext: ExtTable<'a>,
    pub links: LinkTable<'a>,
    pub cursor: Cursor,
    pub saved: Option<SavedCursor>,
    pub charset: Charsets,
    pub protected_mode: ProtectedMode,
    pub kitty: KittyFlagStack,
    /// The alternate screen keeps no scrollback.
    pub no_scrollback: bool,
    /// Every row needs drawing (ghostty's `dirty.clear`).
    pub all_dirty: bool,
    pub stats: ScreenStats,
    /// OSC 133 state (ghostty's `Screen.semantic_prompt`).
    pub semantic_prompt: SemanticPromptState,
    /// Pins others hold (kitty placements), moved with their cells.
    pins: TrackedPins<'a>,
    next_pin: u64,
    plant: P,
}

/// How clicks in a prompt are handled, from the last OSC 133 `A` that said
/// (ghostty's `SemanticPrompt.SemanticClick`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum PromptClick {
    #[default]
    None,
    ClickEvents(crate::osc::ClickEvents),
    Cl(crate::osc::Click),
}

/// OSC 133 state of a screen (Screen.zig:96 `SemanticPrompt`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct SemanticPromptState {
    /// A prompt was ever marked on this screen.
    pub seen: bool,
    pub click: PromptClick,
}

/// Where a pin sits through a resize: a row and column of the page list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Pin {
    r: usize,
    x: usize,
    /// Moved into the new rows already (a reflow moves each pin once).
    moved: bool,
}

/// A pin [`Screen::track_pin`] gave out: a page-list row and column. Rows leaving the front
/// move it up; a pin whose row is gone is [`LOST`] (ghostty moves such a pin to the top left).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct TrackedPin {
    id: u64,
    r: usize,
    x: usize,
}

// Snapshot restoration swaps this whole owner, keeping the buffer with its allocator.
struct TrackedPins<'a> {
    alloc: Alloc<'a>,
    items: Vec<TrackedPin>,
}

impl Drop for TrackedPins<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.items, Vec::new()).drop_with(self.alloc);
    }
}

/// A tracked pin's row once its row is gone.
const LOST: usize = usize::MAX - 1;

impl<'a, P: Planted<VtPlant>> Screen<'a, P> {
    /// A screen of `rows` × `cols` blank cells.
    pub fn new(
        cols: usize,
        rows: usize,
        page_rows: usize,
        max_scrollback_bytes: usize,
        no_scrollback: bool,
        alloc: Alloc<'a>,
        plant: P,
    ) -> Result<Screen<'a, P>, AllocFailure> {
        Ok(Screen {
            alloc,
            pages: PageList::new(cols, rows, page_rows, max_scrollback_bytes, alloc, plant)?,
            styles: StyleSet::new(alloc),
            ext: ExtTable::new(alloc),
            links: LinkTable::new(alloc),
            cursor: Cursor::HOME,
            saved: None,
            charset: Charsets::default(),
            protected_mode: ProtectedMode::Off,
            kitty: KittyFlagStack::default(),
            no_scrollback,
            all_dirty: true,
            stats: ScreenStats::default(),
            semantic_prompt: SemanticPromptState::default(),
            pins: TrackedPins { alloc, items: Vec::new() },
            next_pin: 0,
            plant,
        })
    }

    // ---- tracked pins ----------------------------------------------------------------------

    /// The snapshot has no live pins of its own. Keep the host's handles valid, with
    /// the same lost-row semantics as a reset, and do not recycle their IDs.
    pub(crate) fn inherit_lost_pins(&mut self, old: &mut Self) {
        core::mem::swap(&mut self.pins, &mut old.pins);
        self.next_pin = old.next_pin;
        for pin in self.pins.items.iter_mut() {
            pin.r = LOST;
        }
    }

    /// Tracks the cell at page-list row `r`, column `x` (ghostty's `trackPin`): the id names it
    /// until [`untrack_pin`](Self::untrack_pin).
    pub fn track_pin(&mut self, r: usize, x: usize) -> Result<u64, AllocFailure> {
        let id = self.next_pin;
        let overflow = AllocFailure::CapacityOverflow {
            what: "blaze_vt::screen::Screen::track_pin",
            len: self.pins.items.len(),
            additional: 1,
        };
        if self.pins.items.len() >= screen_index(MAX_EXT) {
            return Err(overflow);
        }
        let next = id.checked_add(1).ok_or(overflow)?;
        with alloc = self.pins.alloc {
            self.pins.items.try_push(TrackedPin { id, r, x }).map_err(|r| r.why)?;
        };
        self.next_pin = next;
        Ok(id)
    }

    pub fn untrack_pin(&mut self, id: u64) {
        if let Some(i) = self.pins.items.iter().position(|p| p.id == id) {
            self.pins.items.remove_swap(i);
        }
    }

    /// Where a tracked pin is: its page-list row and column, the top left once its row is gone.
    pub fn pin(&self, id: u64) -> Option<(usize, usize)> {
        let p = self.pins.items.iter().find(|p| p.id == id)?;
        Some(if p.r == LOST { (0, 0) } else { (p.r, p.x) })
    }

    /// Replay must distinguish an evicted row from one still at the origin.
    pub(crate) fn pin_lost(&self, id: u64) -> bool {
        !self.pins.items.iter().any(|p| p.id == id && p.r != LOST)
    }

    /// Pins tracked.
    pub fn pins_tracked(&self) -> usize {
        self.pins.items.len()
    }

    /// `n` rows left the front of the page list.
    fn pins_shift(&mut self, n: usize) {
        for p in self.pins.items.iter_mut() {
            if p.r != LOST {
                p.r = p.r.checked_sub(n).unwrap_or(LOST);
            }
        }
    }

    /// Move pins with a rectangular scroll. Rows and columns are inclusive,
    /// and rows are page-list indices. Pins in the discarded strip are lost.
    pub(crate) fn shift_pins(
        &mut self,
        top: usize,
        bottom: usize,
        left: usize,
        right: usize,
        count: usize,
        down: bool,
    ) {
        for p in self.pins.items.iter_mut() {
            if p.r >= top && p.r <= bottom && p.x >= left && p.x <= right {
                p.r = if down {
                    if count > bottom - p.r { LOST } else { p.r + count }
                } else if count > p.r - top {
                    LOST
                } else {
                    p.r - count
                };
            }
        }
    }

    pub fn cols(&self) -> usize {
        self.pages.cols()
    }

    pub fn rows(&self) -> usize {
        self.pages.rows()
    }

    /// The page-list row of active row `y`.
    pub fn r(&self, y: usize) -> usize {
        self.pages.active_top().saturating_add(y)
    }

    /// The page-list row the cursor is on.
    pub fn cursor_r(&self) -> usize {
        self.r(self.cursor.y)
    }

    pub fn cursor_cell(&self) -> Cell {
        self.pages.cell(self.cursor_r(), self.cursor.x)
    }

    pub fn cursor_row(&self) -> &Row {
        self.pages.row(self.cursor_r())
    }

    pub fn cursor_row_mut(&mut self) -> &mut Row {
        let r = self.cursor_r();
        self.pages.row_mut(r)
    }

    pub fn mark_cursor_dirty(&mut self) {
        self.cursor_row_mut().dirty = true;
    }

    /// The style `id` names in this screen.
    pub fn style(&self, id: u16) -> &Style {
        self.styles.get(id)
    }

    /// The codepoints of a cell: its first, then its grapheme's others.
    pub fn graphemes(&self, cell: Cell) -> &[u32] {
        if cell.has_grapheme() { self.ext.graphemes(cell.ext()) } else { &[] }
    }

    /// The hyperlink a cell is in, 0 for none.
    pub fn cell_link(&self, cell: Cell) -> u32 {
        if cell.has_hyperlink() { self.ext.link(cell.ext()) } else { 0 }
    }

    pub(crate) fn note(&mut self, why: Refused) {
        self.stats.note(why);
    }

    // ---- what cells name -------------------------------------------------------------------

    /// Lets go of what `cell` names.
    fn release(&mut self, cell: Cell) {
        self.styles.release(cell.style_id(), 1);
        if cell.ext() != 0 {
            if cell.has_hyperlink() {
                let link = self.ext.link(cell.ext());
                self.links.release(link);
            }
            self.ext.give(cell.ext());
        }
    }

    /// The cell an erase leaves (ghostty's `blankCell`): the cursor's background, if its style
    /// has one, else empty. Holds `n` references on the background's style.
    fn blank(&mut self, n: usize) -> Cell {
        if self.cursor.style_id == 0 || self.cursor.style.bg == Color::None || n == 0 {
            return Cell::BLANK;
        }
        let bg = Style { bg: self.cursor.style.bg, ..Style::default() };
        let Ok(n) = u32::try_from(n) else {
            self.note(Refused::Styles);
            return Cell::BLANK;
        };
        match self.styles.acquire(&bg, n) {
            Ok(id) => Cell::bg(id),
            Err(why) => {
                self.note(why);
                Cell::BLANK
            }
        }
    }

    /// Clears cells `x0..x1` of row `r` to the blank cell (ghostty's `clearCells`).
    pub fn clear_cells(&mut self, r: usize, x0: usize, x1: usize) {
        let x1 = x1.min(self.pages.cells(r).len());
        if x0 >= x1 {
            return;
        }
        let blank = self.blank(x1 - x0);
        for x in x0..x1 {
            let old = self.pages.cell(r, x);
            self.release(old);
            self.pages.set_cell(r, x, blank);
        }
        if x0 == 0 && x1 == self.cols() {
            let row = self.pages.row_mut(r);
            row.kitty_placeholder = false;
        }
    }

    /// Clears to empty cells, not the cursor's background (ghostty's page `clearCells`, a
    /// resize's and an erased row's zeroing).
    fn zero_cells(&mut self, r: usize, x0: usize, x1: usize) {
        for x in x0..x1 {
            let old = self.pages.cell(r, x);
            self.release(old);
            self.pages.set_cell(r, x, Cell::BLANK);
        }
    }

    /// Clears the unprotected cells of `x0..x1` (ghostty's `clearUnprotectedCells`).
    pub fn clear_unprotected_cells(&mut self, r: usize, x0: usize, x1: usize) {
        let x1 = x1.min(self.pages.cells(r).len());
        let mut a = x0;
        while a < x1 {
            while a < x1 && self.pages.cell(r, a).protected() {
                a += 1;
            }
            if a >= x1 {
                break;
            }
            let mut b = a + 1;
            while b < x1 && !self.pages.cell(r, b).protected() {
                b += 1;
            }
            self.clear_cells(r, a, b);
            a = b;
        }
    }

    /// Clears active rows `y0..=y1` (ghostty's `clearRows`): unprotected cells only, keeping
    /// the rows' flags, or every cell with the flags reset.
    pub fn clear_rows(&mut self, y0: usize, y1: usize, protected: bool) {
        let cols = self.cols();
        for y in y0..=y1.min(self.rows() - 1) {
            let r = self.r(y);
            if protected {
                self.clear_unprotected_cells(r, 0, cols);
            } else {
                self.clear_cells(r, 0, cols);
                self.pages.row_mut(r).reset();
            }
            self.pages.row_mut(r).dirty = true;
        }
    }

    /// Clears what would split a wide character at the boundary left of column `x` of the
    /// cursor's row (ghostty's `splitCellBoundary`, Screen.zig:1732).
    pub fn split_cell_boundary(&mut self, x: usize) {
        let cols = self.cols();
        if x > cols {
            return;
        }
        let r = self.cursor_r();
        if x == cols {
            if !self.pages.row(r).wrap {
                return;
            }
            if self.pages.cell(r, cols - 1).wide() == Wide::SpacerHead {
                self.clear_cells(r, cols - 1, cols);
            }
            return;
        }
        if (x == 0 || x == 1)
            && self.pages.row(r).wrap_continuation
            && self.pages.cell(r, 0).wide() == Wide::Wide
            && r > 0
            && self.pages.cell(r - 1, cols - 1).wide() == Wide::SpacerHead
        {
            self.clear_cells(r - 1, cols - 1, cols);
        }
        if x == 0 {
            return;
        }
        if self.pages.cell(r, x - 1).wide() == Wide::Wide {
            self.clear_cells(r, x - 1, (x + 1).min(cols));
        }
    }

    /// The cursor's row no longer soft-wraps (ghostty's `cursorResetWrap`).
    pub fn cursor_reset_wrap(&mut self) {
        self.cursor.pending_wrap = false;
        let r = self.cursor_r();
        if !self.pages.row(r).wrap {
            return;
        }
        self.pages.row_mut(r).wrap = false;
        if r + 1 < self.pages.total() {
            self.pages.row_mut(r + 1).wrap_continuation = false;
        }
        let cols = self.cols();
        if self.pages.cell(r, cols - 1).wide() == Wide::SpacerHead {
            self.clear_cells(r, cols - 1, cols);
        }
    }

    /// The cursor takes `style`.
    pub fn set_cursor_style(&mut self, style: Style) {
        let id = match self.styles.acquire(&style, 1) {
            Ok(id) => id,
            Err(why) => {
                self.note(why);
                self.styles.release(self.cursor.style_id, 1);
                self.cursor.style = Style::default();
                self.cursor.style_id = 0;
                return;
            }
        };
        self.styles.release(self.cursor.style_id, 1);
        self.cursor.style = style;
        self.cursor.style_id = id;
    }

    /// Writes `cp` (before the charset) at the cursor as a `wide` cell (ghostty's `printCell`,
    /// Terminal.zig:1242).
    pub fn print_cell(&mut self, cp: u32, wide: Wide) {
        if self.cursor.x >= self.cols() || self.cursor.y >= self.rows() {
            return;
        }
        let key = self.charset.single_shift.take().unwrap_or(self.charset.gl);
        let Some(&set) = self.charset.sets.get(key.index()) else { return };
        let c = map_charset(set, cp);
        let cols = self.cols();
        let (x, y) = (self.cursor.x, self.cursor.y);
        let r = self.r(y);
        let cell = self.pages.cell(r, x);
        if cell.wide() != wide {
            match cell.wide() {
                Wide::Narrow | Wide::SpacerHead => {}
                Wide::Wide => {
                    if x < cols - 1 {
                        self.clear_cells(r, x + 1, x + 2);
                        self.unhead_prev(r, x);
                    }
                }
                Wide::SpacerTail => {
                    if x > 0 {
                        self.clear_cells(r, x - 1, x);
                        self.unhead_prev(r, x - 1);
                    }
                }
            }
        }
        let old = self.pages.cell(r, x);
        if old.ext() != 0 {
            if old.has_hyperlink() {
                let link = self.ext.link(old.ext());
                self.links.release(link);
            }
            self.ext.give(old.ext());
        }
        let style = self.cursor.style_id;
        if old.style_id() != style {
            self.styles.release(old.style_id(), 1);
            self.styles.add(style, 1);
        } else if self.plant.has(VtPlant::StyleFreedWhileNamed) && self.styles.refs(style) > 1 {
            // An undercount, never a free on its own: a later release frees it while named.
            self.styles.release(style, 1);
        }
        let mut new = Cell::new(c, style, wide);
        new.set_protected(self.cursor.protected);
        new.set_semantic(self.cursor.semantic);
        if self.cursor.hyperlink != 0 {
            match self.ext.take(self.cursor.hyperlink) {
                Ok(id) => {
                    self.links.add(self.cursor.hyperlink);
                    new.set_ext(id);
                    new.set_hyperlink(true);
                }
                Err(why) => self.note(why),
            }
        }
        self.pages.set_cell(r, x, new);
        if c == 0x10EEEE {
            self.pages.row_mut(r).kitty_placeholder = true;
        }
    }

    /// A wide character that wrapped from the row above leaves a spacer head there; writing
    /// over its first cells drops it (Terminal.zig:1288).
    fn unhead_prev(&mut self, r: usize, glyph_x: usize) {
        if r > 0 && glyph_x == 0 {
            let cols = self.cols();
            let pr = r - 1;
            let mut head = self.pages.cell(pr, cols - 1);
            if head.wide() == Wide::SpacerHead {
                head.set_wide(Wide::Narrow);
                self.pages.set_cell(pr, cols - 1, head);
                self.pages.row_mut(pr).dirty = true;
            }
        }
    }

    /// Appends `cp` to the grapheme of cell `x` of row `r` (ghostty's `appendGrapheme`).
    pub fn append_grapheme(&mut self, r: usize, x: usize, cp: u32) {
        if x >= self.pages.cells(r).len() {
            return;
        }
        let mut cell = self.pages.cell(r, x);
        if cell.ext() == 0 {
            match self.ext.take(0) {
                Ok(id) => cell.set_ext(id),
                Err(why) => {
                    self.note(why);
                    return;
                }
            }
        }
        match self.ext.push_cp(cell.ext(), cp) {
            Ok(()) => cell.set_grapheme(true),
            Err(why) => {
                if !cell.has_grapheme() && !cell.has_hyperlink() {
                    self.ext.give(cell.ext());
                    cell.set_ext(0);
                }
                self.note(why);
            }
        }
        self.pages.set_cell(r, x, cell);
        self.pages.row_mut(r).dirty = true;
        if let Err(f) = self.ext.compact() {
            self.note(Refused::Alloc(f));
        }
    }

    /// Drops the grapheme codepoints after the first of cell `x` of row `r`, keeping its link.
    pub fn drop_graphemes(&mut self, r: usize, x: usize) {
        let mut c = self.pages.cell(r, x);
        if !c.has_grapheme() {
            return;
        }
        let id = c.ext();
        self.ext.clear_graphemes(id);
        c.set_grapheme(false);
        if !c.has_hyperlink() {
            self.ext.give(id);
            c.set_ext(0);
        }
        self.pages.set_cell(r, x, c);
    }

    /// Moves the grapheme codepoints (not the first) of cell `(r0, x0)` to cell `(r1, x1)`,
    /// replacing any marks at the destination and retaining both hyperlinks.
    pub fn move_graphemes(&mut self, r0: usize, x0: usize, r1: usize, x1: usize) {
        if x1 >= self.pages.cells(r1).len() {
            return;
        }
        let mut from = self.pages.cell(r0, x0);
        if !from.has_grapheme() || (r0 == r1 && x0 == x1) {
            return;
        }
        let mut to = self.pages.cell(r1, x1);
        let id = from.ext();
        if !self.ext.entries.get(screen_index(id)).is_some_and(|e| e.occupied)
            || (to.ext() != 0 && (to.ext() == id
                || !self.ext.entries.get(screen_index(to.ext())).is_some_and(|e| e.occupied)))
        {
            return self.note(Refused::Ext);
        }
        self.pages.row_mut(r0).dirty = true;
        self.pages.row_mut(r1).dirty = true;
        if from.has_hyperlink() {
            // Transfer the full grapheme span. Link ownership stays on each cell.
            let dest = if to.ext() == 0 {
                match self.ext.take(0) {
                    Ok(index) => index,
                    Err(why) => {
                        self.note(why);
                        return;
                    }
                }
            } else {
                self.ext.clear_graphemes(to.ext());
                to.ext()
            };
            let Some(source) = self.ext.entries.get_mut(screen_index(id)) else {
                return self.note(Refused::Ext);
            };
            let span = *source;
            *source = Ext { occupied: true, link: span.link, ..Ext::default() };
            let Some(target) = self.ext.entries.get_mut(screen_index(dest)) else {
                return self.note(Refused::Ext);
            };
            *target = Ext { link: target.link, ..span };
            from.set_grapheme(false);
            to.set_ext(dest);
            to.set_grapheme(true);
            self.pages.set_cell(r0, x0, from);
            self.pages.set_cell(r1, x1, to);
            return;
        }
        from.set_ext(0);
        from.set_grapheme(false);
        self.pages.set_cell(r0, x0, from);
        if to.ext() != 0 {
            // `to` holds a link entry: move the link into the grapheme entry.
            let link_id = self.ext.link(to.ext());
            self.ext.give(to.ext());
            let Some(entry) = self.ext.entries.get_mut(screen_index(id)) else {
                return self.note(Refused::Ext);
            };
            entry.link = link_id;
        }
        to.set_ext(id);
        to.set_grapheme(true);
        self.pages.set_cell(r1, x1, to);
    }

    // ---- scrolling -------------------------------------------------------------------------

    /// Fills page-list row `r` with the blank cell (a new row under a styled cursor).
    fn fill_blank(&mut self, r: usize) {
        let cols = self.cols();
        let blank = self.blank(cols);
        if blank != Cell::BLANK {
            for x in 0..cols {
                let old = self.pages.cell(r, x);
                self.release(old);
                self.pages.set_cell(r, x, blank);
            }
        }
    }

    /// Pushes a blank row (the page list's `grow`), first releasing what the rows a prune
    /// would drop name. Returns the rows pruned from the front.
    fn grow(&mut self) -> Option<usize> {
        let n = self.pages.grow_would_prune();
        let cols = self.cols();
        for r in 0..n {
            self.zero_cells(r, 0, cols);
        }
        match self.pages.grow() {
            Ok(g) => {
                if g.pruned > 0 {
                    self.pins_shift(g.pruned);
                }
                Some(g.pruned)
            }
            Err(f) => {
                self.note(Refused::Alloc(f));
                None
            }
        }
    }

    /// At the bottom row, scrolls the screen up one row (ghostty's `cursorDownScroll`): the
    /// top row goes into scrollback, or, with none, is dropped.
    pub fn cursor_down_scroll(&mut self) {
        if self.no_scrollback || self.grow().is_none() {
            self.cursor_scroll_region_up(self.cursor.y);
            return;
        }
        self.mark_cursor_dirty();
        let r = self.cursor_r();
        self.fill_blank(r);
    }

    /// The cursor's row and those above it scroll up one row into scrollback, the rows below
    /// stay (ghostty's `cursorScrollAbove`, Screen.zig:936).
    pub fn cursor_scroll_above(&mut self) {
        self.mark_cursor_dirty();
        if self.cursor.y == self.rows() - 1 {
            self.cursor_down_scroll();
            return;
        }
        if self.no_scrollback || self.grow().is_none() {
            self.cursor_scroll_region_up(self.cursor.y);
            return;
        }
        let r = self.cursor_r();
        let last = self.pages.total() - 1;
        self.pages.rotate_down(r, last);
        self.shift_pins(r, last, 0, self.cols() - 1, 1, true);
        for rr in r..=last {
            self.pages.row_mut(rr).dirty = true;
        }
        let cols = self.cols();
        self.clear_cells(r, 0, cols);
    }

    /// Scrolls active rows `cursor.y - limit ..= cursor.y` up one (ghostty's
    /// `cursorScrollRegionUp`): the top row is cleared and becomes the cursor's.
    pub fn cursor_scroll_region_up(&mut self, limit: usize) {
        if self.cursor.y >= self.rows() {
            return;
        }
        let cols = self.cols();
        let bottom = self.cursor_r();
        let top = bottom - limit.min(self.cursor.y);
        self.clear_cells(top, 0, cols);
        self.pages.rotate_up(top, bottom);
        // Keep the region's wrap flags (see Model::region_up). The erased
        // prompt and its placeholder cells no longer belong to this row.
        self.pages.row_mut(bottom).prompt = RowPrompt::None;
        for r in top..=bottom {
            self.pages.row_mut(r).dirty = true;
        }
        self.shift_pins(top, bottom, 0, cols - 1, 1, false);
    }

    /// Erases the scrollback (ED 3, ghostty's `eraseHistory`).
    pub fn erase_history(&mut self) {
        let n = self.pages.scrollback();
        let cols = self.cols();
        for r in 0..n {
            self.zero_cells(r, 0, cols);
        }
        self.pages.erase_front(n);
        self.pins_shift(n);
    }

    /// Pushes the active area up to its last non-empty row into scrollback (ED 22, ghostty's
    /// `scrollClear`, PageList.zig:3078). The cursor stays on its row, or goes to the top left
    /// if that row left the active area.
    pub fn scroll_clear(&mut self) {
        let rows = self.rows();
        // Trailing empty rows of the active area.
        let mut empty = 0;
        while empty < rows {
            let r = self.r(rows - 1 - empty);
            if self.pages.cells(r).iter().any(|c| !c.is_empty()) {
                break;
            }
            empty += 1;
        }
        let non_empty = rows - empty;
        let mut cursor_r = self.cursor_r();
        let mut lost = false;
        for _ in 0..non_empty {
            let pruned = if self.no_scrollback {
                self.pages.rotate_up(0, rows - 1);
                self.clear_rows(rows - 1, rows - 1, false);
                self.pins_shift(1);
                1
            } else {
                match self.grow() {
                    Some(n) => n,
                    None => break,
                }
            };
            if pruned > cursor_r {
                lost = true;
            }
            cursor_r = cursor_r.saturating_sub(pruned);
        }
        let top = self.pages.active_top();
        if lost || cursor_r < top {
            self.cursor.x = 0;
            self.cursor.y = 0;
        } else {
            self.cursor.y = cursor_r - top;
        }
        self.all_dirty = true;
        self.pages.mark_all_dirty();
    }

    // ---- reset and copy --------------------------------------------------------------------

    /// RIS for this screen (ghostty's `Screen.reset`): blank rows, no scrollback, the cursor
    /// home, nothing saved.
    pub fn reset(&mut self) {
        let total = self.pages.total();
        let cols = self.cols();
        for r in 0..total {
            self.zero_cells(r, 0, cols);
        }
        self.styles.release(self.cursor.style_id, 1);
        self.links.release(self.cursor.hyperlink);
        if let Err(f) = self.pages.reset() {
            self.note(Refused::Alloc(f));
        }
        let shape = self.cursor.shape;
        self.cursor = Cursor { shape, ..Cursor::HOME };
        self.saved = None;
        self.charset = Charsets::default();
        self.kitty = KittyFlagStack::default();
        self.protected_mode = ProtectedMode::Off;
        self.semantic_prompt = SemanticPromptState::default();
        for p in self.pins.items.iter_mut() {
            p.r = LOST;
        }
        self.all_dirty = true;
    }

    /// Takes `other`'s cursor (its position, style, flags) but not its hyperlink (ghostty's
    /// `cursorCopy` with `hyperlink = false`).
    pub fn copy_cursor(&mut self, other: &Cursor) {
        self.end_hyperlink();
        let style = other.style;
        self.cursor = Cursor {
            style_id: self.cursor.style_id,
            style: self.cursor.style,
            hyperlink: 0,
            ..*other
        };
        self.set_cursor_style(style);
        self.cursor.x = other.x.min(self.cols() - 1);
        self.cursor.y = other.y.min(self.rows() - 1);
    }

    /// Opens a hyperlink at the cursor (OSC 8).
    pub fn start_hyperlink(&mut self, uri: &[u8], id: Option<&[u8]>) {
        self.end_hyperlink();
        match self.links.open(uri, id) {
            Ok(link) => self.cursor.hyperlink = link,
            Err(why) => self.note(why),
        }
    }

    /// Closes the cursor's hyperlink.
    pub fn end_hyperlink(&mut self) {
        self.links.release(self.cursor.hyperlink);
        self.cursor.hyperlink = 0;
    }

    /// What the cursor writes from now on, and the cursor row's prompt mark (OSC 133; ghostty's
    /// `cursorSetSemanticContent`, Screen.zig:2593).
    pub fn set_semantic_content(&mut self, to: SemanticSet) {
        let (content, clear_eol) = match to {
            SemanticSet::Output => (SemanticContent::Output, false),
            SemanticSet::Input { clear_eol } => (SemanticContent::Input, clear_eol),
            SemanticSet::Prompt { continuation } => {
                self.semantic_prompt.seen = true;
                let r = self.cursor_r();
                self.pages.row_mut(r).prompt =
                    if continuation { RowPrompt::Continuation } else { RowPrompt::Prompt };
                (SemanticContent::Prompt, false)
            }
        };
        self.cursor.semantic = content;
        self.cursor.semantic_clear_eol = clear_eol;
    }

    // ---- resize ----------------------------------------------------------------------------

    /// Resizes (ghostty's `Screen.resize`, Screen.zig:1863): reflowing soft wraps when asked,
    /// keeping the cursor and the saved cursor on their cells.
    pub fn resize(&mut self, opts: Resize) {
        let opts = Resize { cols: opts.cols.max(1), rows: opts.rows.max(1), ..opts };
        if opts.cols == self.cols() && opts.rows == self.rows() {
            return;
        }
        if let Err(f) = PageList::<P>::validate_size(opts.cols, opts.rows, self.pages.page_rows()) {
            self.note(Refused::Alloc(f));
            return;
        }
        // A tall narrow screen resized to a short wide one (or vice versa)
        // may pass both endpoint checks yet require an enormous draft.
        let (cols, rows) = if opts.reflow && opts.cols < self.cols() {
            (self.cols(), opts.rows)
        } else {
            (opts.cols, self.rows())
        };
        if let Err(f) = PageList::<P>::validate_size(cols, rows, self.pages.page_rows()) {
            self.note(Refused::Alloc(f));
            return;
        }
        // The cursor, the saved cursor, then the tracked pins.
        let alloc = self.alloc;
        let mut pins = LinearGuard::new(Vec::<Pin>::new(), move |v| v.drop_with(alloc));
        let reserve = with alloc = alloc { pins.try_reserve(2 + self.pins.items.len()) };
        if let Err(f) = reserve {
            self.note(Refused::Alloc(f));
            return;
        }
        if opts.prompt_redraw != PromptRedraw::False
            && self.cursor.semantic != SemanticContent::Output
        {
            self.clear_prompt_for_redraw(opts.prompt_redraw);
        }
        with alloc = alloc {
            pins.push(Pin { r: self.cursor_r(), x: self.cursor.x, moved: false });
            pins.push(match self.saved {
                Some(sc) if sc.x < self.cols() && sc.y < self.rows() => {
                    Pin { r: self.r(sc.y), x: sc.x, moved: false }
                }
                Some(_) | None => Pin { r: usize::MAX, x: 0, moved: false },
            });
            for p in self.pins.items.iter() {
                let r = if p.r == LOST { usize::MAX } else { p.r };
                pins.push(Pin { r, x: p.x, moved: false });
            }
        };
        let pins = pins.as_mut_slice();
        let cursor_y = self.cursor.y;
        if !opts.reflow || opts.cols == self.cols() {
            self.resize_without_reflow(opts.cols, opts.rows, pins);
        } else if opts.cols > self.cols() {
            if let Err(f) = self.resize_cols(opts.cols, cursor_y, pins) {
                self.note(Refused::Alloc(f));
                return;
            }
            self.resize_without_reflow(opts.cols, opts.rows, pins);
        } else {
            let cols = self.cols();
            self.resize_without_reflow(cols, opts.rows, pins);
            if let Err(f) = self.resize_cols(opts.cols, cursor_y, pins) {
                self.note(Refused::Alloc(f));
            }
        }
        let n = if self.no_scrollback {
            self.pages.scrollback()
        } else {
            self.pages.prunable_front_rows()
        };
        if n > 0 {
            let cols = self.cols();
            let shift = n;
            for r in 0..n {
                self.zero_cells(r, 0, cols);
            }
            self.pages.erase_front(n);
            for p in pins.iter_mut() {
                if p.r != usize::MAX {
                    p.r = p.r.checked_sub(shift).unwrap_or(usize::MAX - 1);
                }
            }
        }
        let cols = self.cols();
        let total = self.pages.total();
        // The cursor from its pin, or the top left if it left the active area.
        let top = self.pages.active_top();
        let [c, saved, tracked @ ..] = pins else { return };
        if c.r != usize::MAX && c.r != usize::MAX - 1 && c.r >= top && c.r < self.pages.total() {
            self.cursor.y = c.r - top;
            self.cursor.x = c.x.min(cols - 1);
        } else {
            self.cursor.x = 0;
            self.cursor.y = 0;
            self.cursor.pending_wrap = false;
        }
        if let Some(sc) = self.saved.as_mut() {
            let p = *saved;
            if p.r != usize::MAX && p.r != usize::MAX - 1 && p.r >= top && p.r < total {
                sc.x = p.x.min(cols - 1);
                sc.y = p.r - top;
                if sc.pending_wrap && sc.x != cols - 1 {
                    sc.pending_wrap = false;
                    sc.x += 1;
                }
            } else {
                sc.x = 0;
                sc.y = 0;
                sc.pending_wrap = false;
            }
        }
        for (t, p) in self.pins.items.iter_mut().zip(tracked.iter()) {
            if p.r < total {
                t.r = p.r;
                t.x = p.x.min(cols - 1);
            } else {
                t.r = LOST;
            }
        }
        self.all_dirty = true;
        self.pages.mark_all_dirty();
    }

    /// Clears the prompt under the cursor so the shell can redraw it (Screen.zig:1915).
    fn clear_prompt_for_redraw(&mut self, how: PromptRedraw) {
        let cols = self.cols();
        let r = self.cursor_r();
        match how {
            PromptRedraw::False => {}
            PromptRedraw::Last => self.clear_cells(r, 0, cols),
            PromptRedraw::True => {
                // Up to the first row of the prompt: a row marked prompt, from the cursor up.
                let mut start = r;
                loop {
                    if self.pages.row(start).prompt == RowPrompt::Prompt {
                        break;
                    }
                    if start == 0 {
                        return;
                    }
                    start -= 1;
                    if self.pages.row(start).prompt == RowPrompt::None
                        && self.pages.row(start + 1).prompt != RowPrompt::Continuation
                    {
                        start += 1;
                        if self.pages.row(start).prompt == RowPrompt::None {
                            return;
                        }
                        break;
                    }
                }
                for rr in start..self.pages.total() {
                    self.clear_cells(rr, 0, cols);
                }
            }
        }
    }

    /// Resize with no reflow (PageList.zig:2316): columns cut or padded, rows trimmed from the
    /// blank bottom or pushed into scrollback, or added below (keeping the cursor's row when it
    /// is not at the bottom) or pulled down from scrollback.
    fn resize_without_reflow(&mut self, cols: usize, rows: usize, pins: &mut [Pin]) {
        let old_cols = self.cols();
        if cols != old_cols {
            if let Err(f) = self.rebuild_cols(cols, pins) {
                self.note(Refused::Alloc(f));
                return;
            }
            for p in pins.iter_mut() {
                if p.x >= cols {
                    p.x = cols - 1;
                }
            }
        }
        let old_rows = self.rows();
        if rows < old_rows {
            // Trim trailing blank rows first (rows with no text and no pin).
            let mut trimmed = 0;
            let want = old_rows - rows;
            while trimmed < want {
                if self.pages.total() <= 1 {
                    break;
                }
                let r = self.pages.total() - 1;
                if self.pages.cells(r).iter().any(|c| c.has_text()) {
                    break;
                }
                if pins.iter().any(|p| p.r == r) {
                    break;
                }
                let cols = self.cols();
                self.zero_cells(r, 0, cols);
                self.pages.truncate_back(1);
                trimmed += 1;
            }
            self.pages.set_rows(rows);
        } else if rows > old_rows {
            let Some(cursor) = pins.first() else { return };
            let cursor_y = cursor.r.wrapping_sub(self.pages.active_top());
            let old_total = self.pages.total();
            let count = if cursor_y < old_rows - 1 {
                rows - old_rows
            } else {
                rows.saturating_sub(old_total)
            };
            // Keep the old active area valid until every new row exists.
            for _ in 0..count {
                if let Err(f) = self.pages.grow_unpruned() {
                    self.pages.truncate_back(self.pages.total() - old_total);
                    self.note(Refused::Alloc(f));
                    return;
                }
            }
            self.pages.set_rows(rows);
        }
    }

    /// The page list rebuilt at `cols` columns, every row's cells cut or padded, flags kept.
    fn rebuild_cols(&mut self, cols: usize, pins: &mut [Pin]) -> Result<(), AllocFailure> {
        let old_cols = self.cols();
        let total = self.pages.total();
        let mut list = self.pages.empty_like(cols, self.rows());
        for _ in 0..total {
            list.grow()?;
        }
        let pruned = total - list.total();
        for p in pins.iter_mut() {
            if p.r != usize::MAX {
                p.r = p.r.checked_sub(pruned).unwrap_or(LOST);
            }
        }
        for r in 0..pruned {
            self.zero_cells(r, 0, old_cols);
        }
        for r in pruned..total {
            let mut n = cols.min(old_cols);
            let edge = self.pages.cell(r, n - 1).wide();
            if edge == Wide::Wide || edge == Wide::SpacerHead {
                n -= 1;
            }
            self.zero_cells(r, n, old_cols);
            let row = *self.pages.row(r);
            let (dst_row, dst) = list.row_and_cells_mut(r - pruned);
            for (slot, cell) in dst.iter_mut().zip(self.pages.cells(r)).take(n) {
                *slot = *cell;
            }
            copy_row_flags(dst_row, &row);
        }
        self.pages = list;
        Ok(())
    }

    /// Reflow to `cols` columns (ghostty's `resizeCols`, PageList.zig:1294).
    fn resize_cols(
        &mut self,
        cols: usize,
        cursor_y: usize,
        original: &mut [Pin],
    ) -> Result<(), AllocFailure> {
        // Keep both the old pins and ownership of every source cell until all
        // destination rows exist. An allocation failure can discard the draft.
        let missing_cursor = AllocFailure::CapacityOverflow {
            what: "blaze_vt::screen::resize_cols cursor pin",
            len: original.len(),
            additional: 1,
        };
        let alloc = self.alloc;
        let pins = with alloc = alloc { Vec::try_from_slice(original)? };
        let mut pins = LinearGuard::new(pins, move |v| v.drop_with(alloc));
        let mut dropped = LinearGuard::new(Vec::<Cell>::new(), move |v| v.drop_with(alloc));
        let mut discard = |cell: Cell| -> Result<(), AllocFailure> {
            if cell.style_id() != 0 || cell.ext() != 0 {
                with alloc = alloc { dropped.try_push(cell).map_err(|r| r.why)?; };
            }
            Ok(())
        };
        let rows = self.rows();
        // The wraps above the cursor in the active area, before.
        let (remaining, wrapped_before) = {
            let c = pins.first().ok_or(missing_cursor)?;
            let top = self.pages.active_top();
            let wrapped = if c.r >= top && c.r < self.pages.total() {
                (top..=c.r).filter(|&r| self.pages.row(r).wrap_continuation).count()
            } else {
                0
            };
            (rows.saturating_sub(cursor_y.saturating_add(1)), wrapped)
        };
        let old_cols = self.cols();
        let total = self.pages.total();
        let mut dst = Reflow {
            list: self.pages.empty_like(cols, rows),
            x: 0,
            y: 0,
            pending_wrap: false,
            new_rows: 0,
        };
        dst.list.grow_unpruned()?;
        let drop_tail = self.plant.has(VtPlant::ReflowDropsWrappedTail);
        for r in 0..total {
            let src_row = *self.pages.row(r);
            let cells_at = |s: &Self, x: usize| s.pages.cell(r, x);
            let mut cols_len = old_cols;
            if !src_row.wrap {
                while cols_len > 0 && cells_at(self, cols_len - 1).is_empty() {
                    cols_len -= 1;
                }
                if cols_len == 0 && src_row.prompt != RowPrompt::None {
                    cols_len = 1;
                }
            } else if drop_tail {
                cols_len -= 1;
            }
            // Pull trailing blank pins inward, but never onto the text.
            // A full line may already need several destination rows.
            let offset = if dst.new_rows > 0 || dst.pending_wrap { 0 } else { dst.x };
            let last = (cols - 1 - offset).max(cols_len).min(old_cols - 1);
            let (cursor, others) = pins.split_first_mut().ok_or(missing_cursor)?;
            for p in others {
                if p.r == r && !p.moved {
                    p.x = p.x.min(last);
                    cols_len = cols_len.max(p.x + 1);
                }
            }
            if cursor.r == r && !cursor.moved {
                cols_len = cols_len.max(cursor.x.min(old_cols - 1) + 1);
            }
            if cols_len == 0 {
                // Even an erased continuation can end a logical line.
                if !src_row.wrap {
                    dst.new_rows += 1;
                }
                for &cell in self.pages.cells(r) {
                    discard(cell)?;
                }
                continue;
            }
            while dst.new_rows > 0 {
                dst.scroll(pins.as_mut_slice(), &mut discard)?;
                dst.new_rows -= 1;
            }
            dst.row_mut().prompt = src_row.prompt;
            let mut x = 0;
            while x < cols_len {
                if dst.pending_wrap {
                    dst.row_mut().wrap = true;
                    dst.scroll(pins.as_mut_slice(), &mut discard)?;
                    dst.row_mut().prompt = src_row.prompt;
                    dst.row_mut().wrap_continuation = true;
                }
                let cell = self.pages.cell(r, x);
                let target = Pin { r: dst.y, x: dst.x, moved: true };
                let wrote = dst.write(cell);
                if !matches!(wrote, Wrote::Repeat) {
                    for p in pins.iter_mut() {
                        if p.r == r && p.x == x && !p.moved {
                            *p = target;
                        }
                    }
                }
                match wrote {
                    Wrote::Success => x += 1,
                    Wrote::Dropped => {
                        discard(cell)?;
                        x += 1;
                    }
                    Wrote::SkipNext => {
                        // The replacement blank retains the style only.
                        let mut removed = cell;
                        removed.set_style_id(0);
                        discard(removed)?;
                        x += 1;
                        if x < cols_len && self.pages.cell(r, x).wide() == Wide::SpacerTail {
                            for p in pins.iter_mut() {
                                if p.r == r && p.x == x && !p.moved {
                                    *p = target;
                                }
                            }
                            discard(self.pages.cell(r, x))?;
                            x += 1;
                        }
                    }
                    Wrote::Repeat => {}
                }
            }
            // What was past the trimmed end is empty, but may still name a style.
            for xx in cols_len.min(old_cols)..old_cols {
                let c = self.pages.cell(r, xx);
                discard(c)?;
            }
            if !src_row.wrap {
                dst.new_rows += 1;
            }
        }
        // Pins left on rows that wrote nothing go to the end of what was written.
        let new_total = dst.list.total();
        for p in pins.iter_mut() {
            if p.r != usize::MAX && !p.moved {
                *p = Pin { r: new_total - 1, x: p.x.min(cols - 1), moved: true };
            }
        }
        while dst.list.total() < rows {
            dst.list.grow_unpruned()?;
        }
        // Keep the rows below the cursor (PageList.zig:1450).
        let c = pins.first().ok_or(missing_cursor)?;
        let top = dst.list.active_top();
        if c.r >= top && c.r < dst.list.total() {
            let wrapped_after =
                (top..=c.r).filter(|&r| dst.list.row(r).wrap_continuation).count();
            let current = rows.saturating_sub(c.r - top + 1);
            let remaining = remaining.saturating_sub(wrapped_after.saturating_sub(wrapped_before));
            for _ in 0..remaining.saturating_sub(current) {
                // The draft can already be at the hard page limit. Recycle
                // history and shift pins just as for a wrapped text row.
                dst.scroll(pins.as_mut_slice(), &mut discard)?;
            }
        }
        self.pages = dst.list;
        for &cell in dropped.iter() {
            self.release(cell);
        }
        original.copy_from_slice(pins.as_slice());
        Ok(())
    }

    /// The text of active row `y`, trailing blanks trimmed, each cell's codepoints.
    pub fn row_text(&self, r: usize, out: &mut impl core::fmt::Write) -> core::fmt::Result {
        let cells = self.pages.cells(r);
        let Some(last) = cells.iter().rposition(|c| c.has_text()) else { return Ok(()) };
        for &c in cells.iter().take(last + 1) {
            match c.wide() {
                Wide::SpacerTail | Wide::SpacerHead => continue,
                Wide::Wide | Wide::Narrow => {}
            }
            if c.codepoint() == 0 {
                out.write_char(' ')?;
                continue;
            }
            out.write_char(char::from_u32(c.codepoint()).unwrap_or('\u{fffd}'))?;
            for &g in self.graphemes(c) {
                out.write_char(char::from_u32(g).unwrap_or('\u{fffd}'))?;
            }
        }
        Ok(())
    }

    /// The allocator the screen's tables are in.
    pub fn allocator(&self) -> Alloc<'a> {
        self.alloc
    }
}

fn copy_row_flags(dst: &mut Row, src: &Row) {
    dst.wrap = src.wrap;
    dst.wrap_continuation = src.wrap_continuation;
    dst.prompt = src.prompt;
    dst.kitty_placeholder = src.kitty_placeholder;
    dst.dirty = true;
}

/// What a reflow write did with a source cell.
enum Wrote {
    Success,
    /// Not written (a spacer the new width does not need); its references are the caller's to
    /// let go.
    Dropped,
    /// Written, and the next source cell (a spacer tail) is skipped.
    SkipNext,
    /// Not written yet: a spacer head was put first; write the same cell again.
    Repeat,
}

/// The write position of a reflow (ghostty's `ReflowCursor`).
struct Reflow<'a, P> {
    list: PageList<'a, P>,
    x: usize,
    /// The page-list row written.
    y: usize,
    pending_wrap: bool,
    new_rows: usize,
}

impl<P: Planted<VtPlant>> Reflow<'_, P> {
    fn row_mut(&mut self) -> &mut Row {
        self.list.row_mut(self.y)
    }

    fn scroll(
        &mut self,
        pins: &mut [Pin],
        discard: &mut impl FnMut(Cell) -> Result<(), AllocFailure>,
    ) -> Result<(), AllocFailure> {
        // A narrow history expanded to a wide grid can dwarf its original
        // memory cap. Recycle draft pages as we go, deferring all releases.
        let prune = self.list.grow_would_prune();
        for r in 0..prune {
            for &cell in self.list.cells(r) {
                discard(cell)?;
            }
        }
        self.list.grow()?;
        if prune > 0 {
            for p in pins.iter_mut() {
                if p.moved && p.r != LOST {
                    p.r = p.r.checked_sub(prune).unwrap_or(LOST);
                }
            }
        }
        self.y = self.list.total() - 1;
        self.x = 0;
        self.pending_wrap = false;
        Ok(())
    }

    fn forward(&mut self) {
        if self.x == self.list.cols() - 1 {
            self.pending_wrap = true;
        } else {
            self.x += 1;
        }
    }

    fn write(&mut self, cell: Cell) -> Wrote {
        let cols = self.list.cols();
        if cell.is_bg() {
            self.list.set_cell(self.y, self.x, cell);
            self.forward();
            return Wrote::Success;
        }
        match cell.wide() {
            Wide::Narrow => self.list.set_cell(self.y, self.x, cell),
            Wide::Wide => {
                if cols > 1 {
                    if self.x == cols - 1 {
                        self.list.set_cell(self.y, self.x, Cell::new(0, 0, Wide::SpacerHead));
                        self.forward();
                        return Wrote::Repeat;
                    }
                    self.list.set_cell(self.y, self.x, cell);
                } else {
                    let c = Cell::new(0, cell.style_id(), Wide::Narrow);
                    self.list.set_cell(self.y, self.x, c);
                    self.forward();
                    return Wrote::SkipNext;
                }
            }
            Wide::SpacerTail => {
                if cols > 1 {
                    self.list.set_cell(self.y, self.x, cell);
                } else {
                    return Wrote::Dropped;
                }
            }
            Wide::SpacerHead => return Wrote::Dropped,
        }
        if cell.codepoint() == 0x10EEEE {
            self.row_mut().kitty_placeholder = true;
        }
        self.forward();
        Wrote::Success
    }
}
