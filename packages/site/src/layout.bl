//! Pure `#![no_std]`, zero-recursion, zero-unsafe port of the Blaze front page's typography &
//! block layout engine (`site/client/lib/page/layout.ts`) + text selection & Cmd+F search helpers.

use core::alloc::Allocator;

use blaze_own::cap::{BrandedVec, Vec};
use blaze_own::{BrandedAlloc, DropWith, Erased, LinearGuard, String as OwnString, replace_linear};
use blaze_ui::slug::SlugFontTable;
use blaze_ui::types::Rect;

use crate::error::SiteError;
use crate::model::{Block, ChipKind, PageModel, TipKind, Word};
use crate::palette::{ImageName, RoleName, Token};

pub const NARROW: f32 = 560.0;
pub const MAX_COL_WIDTH: f32 = 640.0;
pub const PAD: f32 = 24.0;
pub const NOTE_RULE: f32 = 40.0;
pub const CHIP_X: f32 = 0.42;
pub const CHIP_Y: f32 = 0.14;
pub const UNDERLINE_AT: f32 = 3.0;

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Viewport {
    pub width: f32,
    pub height: f32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShapeKind {
    Box,
    Button,
    Chip,
    Bar,
    Rule,
    Dot,
    Underline,
    Divider,
    PartPlate,
    LinkPlate,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Shape {
    pub rect: Rect,
    pub r: f32,
    pub fill: Token,
    pub alpha: f32,
    pub ring: Option<Token>,
    pub hollow: bool,
    pub kind: ShapeKind,
    pub link: Option<u32>,
    pub part: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Pic {
    pub rect: Rect,
    pub image: ImageName,
    pub ink: Option<Token>,
    pub link: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PlacedGlyph {
    pub x: f32,
    pub y: f32,
    pub size: f32,
    pub glyph: u32,
    pub role: RoleName,
    pub link: Option<u32>,
    pub part: Option<u32>,
    pub char_idx: Option<u32>,
    /// `Some(0)` = "Copy", `Some(1)` = "Copied".
    pub button: Option<u8>,
    pub scramble: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CharBox {
    pub x0: f32,
    pub x1: f32,
    pub top: f32,
    pub bottom: f32,
    pub ch: char,
    /// Optional separator emitted before this char when copying (`'\n'` or `' '`).
    pub before: Option<char>,
    pub block: u32,
    pub item: Option<u32>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CharRange {
    pub from: usize,
    pub to: usize,
}

pub struct NoteRect<A: Allocator + Copy> {
    pub id: OwnString<A>,
    pub rect: Rect,
}

/// Complete laid-out page in CSS pixels from column top-left.
pub struct PageLayout<A: Allocator + Copy> {
    alloc: A,
    pub width: f32,
    pub height: f32,
    pub(crate) shapes: Vec<Shape>,
    pub(crate) pics: Vec<Pic>,
    pub(crate) glyphs: Vec<PlacedGlyph>,
    pub(crate) chars: Vec<CharBox>,
    pub(crate) links: Vec<Vec<Rect>>,
    pub(crate) parts: Vec<Option<Rect>>,
    pub button: Option<Rect>,
    pub command: Option<Rect>,
    pub(crate) notes: Vec<NoteRect<A>>,
}

impl<A: Allocator + Copy> Drop for PageLayout<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        let alloc = storage.handle();
        replace_linear(&mut self.shapes, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.pics, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.glyphs, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.chars, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.links, Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.parts, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.notes, Vec::new()).drop_with(alloc);
    }
}

impl<A: Allocator + Copy> PageLayout<A> {
    pub fn empty_in(alloc: A) -> Self {
        Self {
            alloc,
            width: MAX_COL_WIDTH,
            height: 800.0,
            shapes: Vec::new(),
            pics: Vec::new(),
            glyphs: Vec::new(),
            chars: Vec::new(),
            links: Vec::new(),
            parts: Vec::new(),
            button: None,
            command: None,
            notes: Vec::new(),
        }
    }

    pub fn note_rect(&self, id: &str) -> Option<Rect> {
        for n in self.notes.as_slice() {
            if n.id.as_str() == id {
                return Some(n.rect);
            }
        }
        None
    }
}

/// Laid-out floating hover card in card-local CSS pixels.
pub struct TipLayout<A: Allocator + Copy> {
    alloc: A,
    pub w: f32,
    pub h: f32,
    pub(crate) shapes: Vec<Shape>,
    pub(crate) pics: Vec<Pic>,
    pub(crate) glyphs: Vec<PlacedGlyph>,
    pub(crate) link_rects: Vec<(u32, Rect)>,
}

impl<A: Allocator + Copy> Drop for TipLayout<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        let alloc = storage.handle();
        replace_linear(&mut self.shapes, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.pics, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.glyphs, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.link_rects, Vec::new()).drop_with(alloc);
    }
}

#[derive(Clone, Copy)]
struct LayoutCtx<'a, A: Allocator + Copy> {
    narrow: bool,
    title_size: f32,
    table: &'a SlugFontTable<A>,
}

impl<'a, A: Allocator + Copy> LayoutCtx<'a, A> {
    fn new(win: Viewport, table: &'a SlugFontTable<A>) -> Self {
        let narrow = win.width <= NARROW;
        let title_size = (0.052 * win.width).clamp(32.0, 40.0);
        Self { narrow, title_size, table }
    }

    fn size(&self, role: RoleName) -> f32 {
        match role {
            RoleName::Title => self.title_size,
            RoleName::TitleMark => 0.62 * self.title_size,
            RoleName::Wordmark | RoleName::Bar | RoleName::Footer | RoleName::Backed
            | RoleName::Label | RoleName::Cmd | RoleName::CmdDim | RoleName::CmdFaint
            | RoleName::CmdPrompt | RoleName::Button | RoleName::Item | RoleName::Sub
            | RoleName::SubHead | RoleName::SubMark | RoleName::Code | RoleName::CodeArg
            | RoleName::CodeProg | RoleName::CodeMark | RoleName::CodePrompt | RoleName::Badge
            | RoleName::RsText | RoleName::RsKw | RoleName::RsFn | RoleName::RsTy
            | RoleName::RsParam | RoleName::RsMark | RoleName::RaceWho | RoleName::RaceWhoLead
            | RoleName::RaceNum | RoleName::RaceNumLead | RoleName::RaceUnit | RoleName::Sign
            | RoleName::Note | RoleName::TipTitle | RoleName::Tip | RoleName::TipCode
            | RoleName::TipPrompt => {
                let s = role.spec();
                if self.narrow {
                    s.narrow.unwrap_or(s.size)
                } else {
                    s.size
                }
            }
        }
    }

    fn metrics(&self, role: RoleName, size: f32) -> (f32, f32, f32) {
        let spec = role.spec();
        let (asc, desc) = match self.table.find_instance(spec.family, spec.wght, spec.opsz) {
            Some(inst) => (inst.ascent, inst.descent),
            None => (0.92, -0.24),
        };
        (
            gpu::math::round(asc * size),
            gpu::math::round((-desc) * size),
            spec.lead * size,
        )
    }
}

#[derive(Clone, Copy)]
struct WordBox {
    word_idx: usize,
    size: f32,
    lead: f32,
    body: f32,
    trail: f32,
    gap: f32,
    brk: bool,
    x: f32,
}

impl WordBox {
    #[inline]
    fn span(&self) -> f32 {
        self.lead + self.body + self.trail
    }
}

fn measure_boxes<A: Allocator + Copy>(
    ctx: LayoutCtx<'_, A>,
    words: &[Word<A>],
    alloc: A,
) -> Result<LinearGuard<Vec<WordBox>, impl FnOnce(Vec<WordBox>)>, SiteError> {
    let erased = Erased::new(alloc);
    let mut out = LinearGuard::new(Vec::new(), move |v| v.drop_with_fn(alloc, core::mem::drop));
    with alloc = erased.handle() {
        out.try_reserve_exact(words.len().min(crate::MAX_INITIAL_CAPACITY))?;
        for (i, w) in words.iter().enumerate() {
            let size = ctx.size(w.role);
            let prev = if i > 0 { words.get(i - 1) } else { None };
            let next = words.get(i + 1);
            let in_chip = |other: Option<&Word<A>>| -> bool {
                match (w.chip, other.and_then(|o| o.chip)) {
                    (Some(a), Some(b)) => a == b,
                    (None, None) | (None, Some(_)) | (Some(_), None) => false,
                }
            };
            let gap = w.space * size;
            let lead = if w.chip.is_some() && !in_chip(prev) { CHIP_X * size } else { 0.0 };
            let trail = if w.chip.is_some() && !in_chip(next) { CHIP_X * size } else { 0.0 };
            let brk = gap > 0.0 && next.is_some() && !in_chip(next) && w.image.is_none();
            out.try_push(WordBox { word_idx: i, size, lead, body: w.adv * size, trail, gap, brk, x: 0.0 })
                .map_err(|r| SiteError::Alloc(r.why))?;
        }
    }
    Ok(out)
}

fn place_line(line: &mut [WordBox]) -> f32 {
    let mut x = 0.0f32;
    for b in line.iter_mut() {
        b.x = x;
        x += b.span() + b.gap;
    }
    match line.last() {
        Some(last) => last.x + last.span(),
        None => 0.0,
    }
}

/// Greedy line breaking matching `layout.ts::breakLines` (never breaks inside a chip or after an inline icon).
fn break_lines(mut bs: &mut [WordBox], max_w: f32) -> impl Iterator<Item = &[WordBox]> {
    // Split the measured buffer at permitted breaks, without copying each line.
    core::iter::from_fn(move || {
        if bs.is_empty() {
            return None;
        }
        let mut len = 0;
        let mut x = 0.0f32;
        let mut gap = 0.0f32;
        for unit in bs.split_inclusive(|b| b.brk) {
            let mut uw = 0.0f32;
            for (i, b) in unit.iter().enumerate() {
                uw += b.span() + if i + 1 < unit.len() { b.gap } else { 0.0 };
            }
            if len != 0 {
                if x + gap + uw > max_w + 0.01 {
                    break;
                }
                x += gap;
            }
            len += unit.len();
            x += uw;
            gap = unit.last().map_or(0.0, |u| u.gap);
        }
        // len sums a nonempty prefix of disjoint subslices of bs.
        let (line, rest) = core::mem::take(&mut bs).split_at_mut(len);
        bs = rest;
        place_line(line);
        Some(&*line)
    })
}

/// `text-wrap: balance` bisection to quarter-pixel precision.
fn balance_width(bs: &mut [WordBox], max_w: f32) -> f32 {
    let count = break_lines(bs, max_w).count();
    if count <= 1 {
        return max_w;
    }
    let mut lo = 0.0f32;
    let mut hi = max_w;
    while hi - lo > 0.25 {
        let mid = lo + (hi - lo) * 0.5;
        // Adjacent f32 widths can be more than a quarter pixel apart.
        if !(lo < mid && mid < hi) {
            break;
        }
        if break_lines(bs, mid).count() <= count {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    hi
}

fn vertical_metrics<A: Allocator + Copy>(
    ctx: LayoutCtx<'_, A>,
    words: &[Word<A>],
    line: &[WordBox],
    base: RoleName,
    override_lh: Option<f32>,
) -> (f32, f32) {
    let s = ctx.size(base);
    let (a, d, lh) = ctx.metrics(base, s);
    let half = (override_lh.unwrap_or(lh) - a - d) * 0.5;
    let mut above = a + half;
    let mut below = d + half;
    for b in line {
        let Some(w) = words.get(b.word_idx) else { continue };
        if w.image.is_some() {
            above = above.max(w.rise * b.size);
            below = below.max(w.drop * b.size);
            continue;
        }
        let (wa, wd, wlh) = ctx.metrics(w.role, b.size);
        let h = (wlh - wa - wd) * 0.5;
        above = above.max(wa + h);
        below = below.max(wd + h);
    }
    (above, below)
}

#[derive(Clone, Copy)]
struct EmitOpts {
    final_line: bool,
    base_size: f32,
    button: Option<u8>,
    tail_to: Option<f32>,
}

struct LayoutOut<'a, A: Allocator + Copy> {
    page: PageLayout<A>,
    ctx: LayoutCtx<'a, A>,
    part_count: usize,
    block: u32,
    item: Option<u32>,
    sep: Option<char>,
}

impl<'a, A: Allocator + Copy> LayoutOut<'a, A> {
    fn new(ctx: LayoutCtx<'a, A>, link_count: usize, alloc: A) -> Result<Self, SiteError> {
        let mut page = PageLayout::empty_in(alloc);
        let storage = Erased::new(alloc);
        with alloc = storage.handle() {
            page.links.try_reserve_exact(link_count.min(crate::MAX_INITIAL_CAPACITY))?;
            for _ in 0..link_count {
                if let Err(refused) = page.links.try_push(Vec::new()) {
                    refused.value.drop_with(storage.handle());
                    return Err(SiteError::Alloc(refused.why));
                }
            }
        }
        Ok(Self {
            page,
            ctx,
            part_count: 0,
            block: 0,
            item: None,
            sep: None,
        })
    }

    fn row(&mut self, sep: char) {
        self.sep = Some(sep);
    }

    fn push_char(&mut self, x0: f32, x1: f32, top: f32, bottom: f32, ch: char) -> Result<u32, SiteError> {
        let storage = Erased::new(self.page.alloc);
        let before = if !self.page.chars.is_empty() { self.sep.take() } else { self.sep = None; None };
        let idx = u32::try_from(self.page.chars.len()).unwrap_or(0);
        with alloc = storage.handle() {
            self.page.chars.try_push(CharBox { x0, x1, top, bottom, ch, before, block: self.block, item: self.item })
        }
        .map_err(|r| SiteError::Alloc(r.why))?;
        Ok(idx)
    }

    fn emit_line(
        &mut self,
        words: &[Word<A>],
        line: &[WordBox],
        left: f32,
        top: f32,
        above: f32,
        below: f32,
        e: EmitOpts,
    ) -> Result<(), SiteError> {
        let storage = Erased::new(self.page.alloc);
        let baseline = top + above;
        let bottom = baseline + below;

        for (i, b) in line.iter().enumerate() {
            let Some(w) = words.get(b.word_idx) else { continue };
            let x = left + b.x + b.lead;
            if let Some(img) = w.image {
                let ink = if img.is_mask() {
                    let sp = w.role.spec();
                    Some(if w.link.is_some() { sp.link.map_or(sp.ink, |l| l.ink) } else { sp.ink })
                } else {
                    None
                };
                with alloc = storage.handle() {
                    self.page.pics.try_push(Pic {
                        rect: Rect::new(x, baseline - w.rise * b.size, b.body, (w.rise + w.drop) * b.size),
                        image: img,
                        ink,
                        link: w.link,
                    })
                }
                .map_err(|r| SiteError::Alloc(r.why))?;
            } else {
                let y = baseline - w.raise * e.base_size;
                for (k, ch) in w.text.as_str().chars().enumerate() {
                    let gx = x + w.xs.get(k).copied().unwrap_or(0.0) * b.size;
                    let gx1 = x + w.xs.get(k + 1).copied().unwrap_or(w.adv) * b.size;
                    let char_idx = if !w.deco && e.button.is_none() {
                        Some(self.push_char(gx, gx1, top, bottom, ch)?)
                    } else {
                        None
                    };
                    let g = w.glyphs.get(k).copied().unwrap_or(-1);
                    if g < 0 {
                        continue;
                    }
                    let ku = u32::try_from(k).unwrap_or(u32::MAX);
                    let is_scr = w.scramble.as_slice().iter().any(|&s| s == ku);
                    with alloc = storage.handle() {
                        self.page.glyphs.try_push(PlacedGlyph {
                            x: gx,
                            y,
                            size: b.size,
                            glyph: u32::try_from(g).unwrap_or(0),
                            role: w.role,
                            link: w.link,
                            part: w.part,
                            char_idx,
                            button: e.button,
                            scramble: is_scr,
                        })
                    }
                    .map_err(|r| SiteError::Alloc(r.why))?;
                }
            }
            let is_last = i + 1 == line.len();
            if b.gap > 0.0 && !w.deco && w.image.is_none() && e.button.is_none() && !(is_last && e.final_line) {
                let x0 = left + b.x + b.span();
                let x1 = if is_last { e.tail_to.unwrap_or(x0 + b.gap) } else { x0 + b.gap };
                let _ = self.push_char(x0, x1, top, bottom, ' ')?;
            }
        }

        // Chips & badges
        let mut i = 0usize;
        while i < line.len() {
            let chip = line.get(i).and_then(|b| words.get(b.word_idx)).and_then(|w| w.chip);
            let Some(cid) = chip else {
                i += 1;
                continue;
            };
            let mut j = i;
            while j + 1 < line.len()
                && line.get(j + 1).and_then(|b| words.get(b.word_idx)).and_then(|w| w.chip) == Some(cid)
            {
                j += 1;
            }
            let (Some(&bi), Some(&bj)) = (line.get(i), line.get(j)) else {
                i = j + 1;
                continue;
            };
            let mut first_b = bi;
            for k in i..=j {
                if let Some(b) = line.get(k) {
                    if let Some(w) = words.get(b.word_idx) {
                        if w.image.is_none() && !w.deco {
                            first_b = *b;
                            break;
                        }
                    }
                }
            }
            let Some(fw) = words.get(first_b.word_idx) else {
                i = j + 1;
                continue;
            };
            let (ma, md, _) = self.ctx.metrics(fw.role, first_b.size);
            let x0 = left + bi.x;
            let x1 = left + bj.x + bj.span();
            let h = ma + md + 2.0 * CHIP_Y * first_b.size;
            let is_badge = fw.chip_kind == Some(ChipKind::Badge);
            let shape = if is_badge {
                Shape {
                    rect: Rect::new(x0, baseline - ma - CHIP_Y * first_b.size, x1 - x0, h),
                    r: h * 0.5,
                    fill: Token::Bg,
                    alpha: 1.0,
                    ring: Some(Token::Line2),
                    hollow: false,
                    kind: ShapeKind::Chip,
                    link: fw.link,
                    part: None,
                }
            } else {
                Shape {
                    rect: Rect::new(x0, baseline - ma - CHIP_Y * first_b.size, x1 - x0, h),
                    r: 6.0,
                    fill: Token::STint,
                    alpha: 1.0,
                    ring: None,
                    hollow: false,
                    kind: ShapeKind::Chip,
                    link: fw.link,
                    part: None,
                }
            };
            with alloc = storage.handle() {
                self.page.shapes.try_push(shape)
            }
            .map_err(|r| SiteError::Alloc(r.why))?;
            i = j + 1;
        }

        // Link hit boxes
        let mut i = 0usize;
        while i < line.len() {
            let link = line.get(i).and_then(|b| words.get(b.word_idx)).and_then(|w| w.link);
            let Some(lid) = link else { i += 1; continue; };
            let mut j = i;
            while j + 1 < line.len()
                && line.get(j + 1).and_then(|b| words.get(b.word_idx)).and_then(|w| w.link) == Some(lid)
            {
                j += 1;
            }
            if let (Some(&bi), Some(&bj), Some(list)) = (
                line.get(i),
                line.get(j),
                self.page.links.get_mut(usize::try_from(lid).unwrap_or(usize::MAX)),
            ) {
                let r = Rect::new(left + bi.x, top, bj.x + bj.span() - bi.x, bottom - top);
                with alloc = storage.handle() {
                    list.try_push(r)
                }
                .map_err(|r| SiteError::Alloc(r.why))?;
            }
            i = j + 1;
        }

        // Link underlines
        let mut i = 0usize;
        while i < line.len() {
            let key = |idx: usize| -> Option<u32> {
                let b = line.get(idx)?;
                let w = words.get(b.word_idx)?;
                if w.image.is_none() && w.role.spec().link.map_or(false, |l| l.underline) {
                    w.link
                } else {
                    None
                }
            };
            let Some(lid) = key(i) else { i += 1; continue; };
            let mut j = i;
            while j + 1 < line.len() && key(j + 1) == Some(lid) {
                j += 1;
            }
            if let (Some(&bi), Some(&bj)) = (line.get(i), line.get(j)) {
                let x0 = left + bi.x + bi.lead;
                let x1 = left + bj.x + bj.lead + bj.body;
                with alloc = storage.handle() {
                    self.page.shapes.try_push(Shape {
                        rect: Rect::new(x0, baseline + UNDERLINE_AT, x1 - x0, 1.0),
                        r: 0.0,
                        fill: Token::Line2,
                        alpha: 1.0,
                        ring: None,
                        hollow: false,
                        kind: ShapeKind::Underline,
                        link: Some(lid),
                        part: None,
                    })
                }
                .map_err(|r| SiteError::Alloc(r.why))?;
            }
            i = j + 1;
        }

        // Hover plates for links inside Rust code chips (`Cx`, `Out`, `Dir`, `ReadOnly`)
        let mut i = 0usize;
        while i < line.len() {
            let key = |idx: usize| -> Option<u32> {
                let b = line.get(idx)?;
                let w = words.get(b.word_idx)?;
                if w.chip.is_some() && w.image.is_none() { w.link } else { None }
            };
            let Some(lid) = key(i) else { i += 1; continue; };
            let mut j = i;
            while j + 1 < line.len() && key(j + 1) == Some(lid) {
                j += 1;
            }
            if let (Some(&bi), Some(&bj)) = (line.get(i), line.get(j)) {
                if let Some(w0) = words.get(bi.word_idx) {
                    let (ma, md, _) = self.ctx.metrics(w0.role, bi.size);
                    let x0 = left + bi.x + bi.lead;
                    let x1 = left + bj.x + bj.lead + bj.body;
                    with alloc = storage.handle() {
                        self.page.shapes.try_push(Shape {
                            rect: Rect::new(x0 - 2.0, baseline - ma - 2.0, x1 - x0 + 4.0, ma + md + 4.0),
                            r: 4.0,
                            fill: Token::STint,
                            alpha: 1.0,
                            ring: Some(Token::Line2),
                            hollow: false,
                            kind: ShapeKind::LinkPlate,
                            link: Some(lid),
                            part: None,
                        })
                    }
                    .map_err(|r| SiteError::Alloc(r.why))?;
                }
            }
            i = j + 1;
        }

        // Command part hit rects + hover plates
        let mut i = 0usize;
        while i < line.len() {
            let pid_opt = line.get(i).and_then(|b| words.get(b.word_idx)).and_then(|w| w.part);
            let Some(pid) = pid_opt else { i += 1; continue; };
            let mut j = i;
            while j + 1 < line.len()
                && line.get(j + 1).and_then(|b| words.get(b.word_idx)).and_then(|w| w.part) == Some(pid)
            {
                j += 1;
            }
            if let (Some(&bi), Some(&bj)) = (line.get(i), line.get(j)) {
                if let Some(w0) = words.get(bi.word_idx) {
                    let (ma, md, _) = self.ctx.metrics(w0.role, bi.size);
                    let x0 = left + bi.x + bi.lead;
                    let x1 = left + bj.x + bj.lead + bj.body;
                    let pbox = Rect::new(x0, baseline - ma, x1 - x0, ma + md);
                    let pid_u = usize::try_from(pid).map_err(SiteError::Integer)?;
                    if pid_u >= self.part_count {
                        return Err(SiteError::InvalidModel);
                    }
                    while self.page.parts.len() <= pid_u {
                        with alloc = storage.handle() {
                            self.page.parts.try_push(None)
                        }
                        .map_err(|r| SiteError::Alloc(r.why))?;
                    }
                    if let Some(slot) = self.page.parts.get_mut(pid_u) {
                        *slot = Some(pbox);
                    }
                    with alloc = storage.handle() {
                        self.page.shapes.try_push(Shape {
                            rect: Rect::new(pbox.x - 3.0, pbox.y - 3.0, pbox.w + 6.0, pbox.h + 6.0),
                            r: 7.0,
                            fill: Token::STint,
                            alpha: 1.0,
                            ring: None,
                            hollow: false,
                            kind: ShapeKind::PartPlate,
                            link: None,
                            part: Some(pid),
                        })
                    }
                    .map_err(|r| SiteError::Alloc(r.why))?;
                }
            }
            i = j + 1;
        }

        Ok(())
    }

    fn para(
        &mut self,
        words: &[Word<A>],
        base: RoleName,
        left: f32,
        width: f32,
        top: f32,
        balanced: bool,
    ) -> Result<f32, SiteError> {
        let mut bs = measure_boxes(self.ctx, words, self.page.alloc)?;
        let max_w = if balanced { balance_width(bs.as_mut_slice(), width) } else { width };
        let mut lines = break_lines(bs.as_mut_slice(), max_w).peekable();
        let mut y = top;
        while let Some(line) = lines.next() {
            let (above, below) = vertical_metrics(self.ctx, words, line, base, None);
            self.emit_line(
                words,
                line,
                left,
                y,
                above,
                below,
                EmitOpts { final_line: lines.peek().is_none(), base_size: self.ctx.size(base), button: None, tail_to: None },
            )?;
            y += above + below;
        }
        Ok(y)
    }
}

fn layout_flex<A: Allocator + Copy>(
    out: &mut LayoutOut<'_, A>,
    words: &[Word<A>],
    left: f32,
    right: Option<f32>,
    top: f32,
    width: f32,
    gap: f32,
    wrap: bool,
    row_h: Option<f32>,
    base: RoleName,
) -> Result<f32, SiteError> {
    let alloc = out.page.alloc;
    BrandedAlloc::scope(alloc, |cx| {
        // Group consecutive words sharing a link
        let mut groups = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        let mut i = 0usize;
        while i < words.len() {
            let mut j = i + 1;
            if let Some(lid) = words.get(i).and_then(|w| w.link) {
                while j < words.len() && words.get(j).and_then(|w| w.link) == Some(lid) {
                    j += 1;
                }
            }
            groups.try_push(cx, (i, j)).map_err(|r| SiteError::Alloc(r.why))?;
            i = j;
        }

        struct FlexItem<B> {
            w_start: usize,
            w_end: usize,
            bs: B,
            w: f32,
            above: f32,
            below: f32,
        }

        let mut items = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        for &(gs, ge) in groups.as_slice() {
            let slice = words.get(gs..ge).unwrap_or(&[]);
            let mut bs = measure_boxes(out.ctx, slice, alloc)?;
            let w = place_line(bs.as_mut_slice());
            let (above, below) = vertical_metrics(out.ctx, slice, bs.as_slice(), base, None);
            items
                .try_push(cx, FlexItem { w_start: gs, w_end: ge, bs, w, above, below })
                .map_err(|r| SiteError::Alloc(r.why))?;
        }

        // Partition into rows
        let mut row_ranges = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        let mut rs = 0usize;
        let mut rx = 0.0f32;
        for (idx, it) in items.as_slice().iter().enumerate() {
            if idx > rs && wrap && rx + gap + it.w > width + 0.01 {
                row_ranges.try_push(cx, (rs, idx)).map_err(|r| SiteError::Alloc(r.why))?;
                rs = idx;
                rx = it.w;
            } else {
                if idx > rs {
                    rx += gap;
                }
                rx += it.w;
            }
        }
        if rs < items.len() {
            row_ranges.try_push(cx, (rs, items.len())).map_err(|r| SiteError::Alloc(r.why))?;
        }

        let mut y = top;
        let nr = row_ranges.len();
        for (r_idx, &(a, b)) in row_ranges.as_slice().iter().enumerate() {
            let mut max_h = 0.0f32;
            let mut total_w = 0.0f32;
            for idx in a..b {
                if let Some(it) = items.get(idx) {
                    max_h = max_h.max(it.above + it.below);
                    if idx > a {
                        total_w += gap;
                    }
                    total_w += it.w;
                }
            }
            let rh = row_h.unwrap_or(max_h);
            let mut at_x = match right {
                Some(r) => r - total_w,
                None => left,
            };
            for idx in a..b {
                let Some(it) = items.get(idx) else { continue };
                let lh = it.above + it.below;
                let next_x = at_x + it.w + gap;
                let final_line = r_idx + 1 == nr && idx + 1 == b;
                let tail_to = if final_line {
                    None
                } else if idx + 1 < b {
                    Some(next_x)
                } else {
                    Some(at_x + it.w + it.bs.last().map_or(0.0, |wb| wb.gap))
                };
                let slice = words.get(it.w_start..it.w_end).unwrap_or(&[]);
                out.emit_line(
                    slice,
                    it.bs.as_slice(),
                    at_x,
                    y + (rh - lh) * 0.5,
                    it.above,
                    it.below,
                    EmitOpts { final_line, base_size: out.ctx.size(base), button: None, tail_to },
                )?;
                at_x = next_x;
            }
            y += rh + if r_idx + 1 < nr { gap } else { 0.0 };
        }
        Ok(y)
    })
}

/// Lay out the entire front page at column `width` for viewport `win`.
pub fn layout_page<A: Allocator + Copy>(
    model: &PageModel<A>,
    width: f32,
    table: &SlugFontTable<A>,
    win: Viewport,
    alloc: A,
) -> Result<PageLayout<A>, SiteError> {
    model.validate_items(alloc)?;
    let ctx = LayoutCtx::new(win, table);
    let mut out = LayoutOut::new(ctx, model.links.len(), alloc)?;
    let storage = Erased::new(alloc);
    let cw = (width - 2.0 * PAD).max(160.0);
    let right = PAD + cw;
    let mut y = 0.0f32;
    let mut pend = 0.0f32;
    let mut button: Option<Rect> = None;
    let mut command: Option<Rect> = None;

    let mut prev_was_label = false;
    let mut prev_was_command = false;

    for (bi, block) in model.blocks.as_slice().iter().enumerate() {
        out.block = u32::try_from(bi).unwrap_or(0);
        out.item = None;
        out.row('\n');

        let cur_is_label = matches!(block, Block::Label { .. });
        let cur_is_command = matches!(block, Block::Command { .. });

        match block {
            Block::Bar { name, links, backed } => {
                let mut nbs = measure_boxes(ctx, name.as_slice(), alloc)?;
                place_line(nbs.as_mut_slice());
                let (na, nb) = vertical_metrics(ctx, name.as_slice(), nbs.as_slice(), RoleName::Wordmark, Some(72.0));
                out.emit_line(
                    name.as_slice(),
                    nbs.as_slice(),
                    PAD,
                    y,
                    na,
                    nb,
                    EmitOpts { final_line: true, base_size: ctx.size(RoleName::Wordmark), button: None, tail_to: None },
                )?;

                if ctx.narrow {
                    out.row('\n');
                    let _ = layout_flex(&mut out, links.as_slice(), PAD, Some(right), y, cw, 16.0, false, Some(72.0), RoleName::Bar)?;
                    out.row('\n');
                    let mut bbs = measure_boxes(ctx, backed.as_slice(), alloc)?;
                    place_line(bbs.as_mut_slice());
                    let (ba, bb) = vertical_metrics(ctx, backed.as_slice(), bbs.as_slice(), RoleName::Backed, None);
                    out.emit_line(
                        backed.as_slice(),
                        bbs.as_slice(),
                        PAD,
                        y + 52.0,
                        ba,
                        bb,
                        EmitOpts { final_line: true, base_size: ctx.size(RoleName::Backed), button: None, tail_to: None },
                    )?;
                } else {
                    out.row('\n');
                    let mut bbs = measure_boxes(ctx, backed.as_slice(), alloc)?;
                    place_line(bbs.as_mut_slice());
                    let (ba, bb) = vertical_metrics(ctx, backed.as_slice(), bbs.as_slice(), RoleName::Backed, None);
                    with alloc = storage.handle() {
                        out.page.shapes.try_push(Shape {
                            rect: Rect::new(88.0, y + 29.0, 1.0, 14.0),
                            r: 0.0,
                            fill: Token::Line2,
                            alpha: 1.0,
                            ring: None,
                            hollow: false,
                            kind: ShapeKind::Divider,
                            link: None,
                            part: None,
                        })
                    }
                    .map_err(|r| SiteError::Alloc(r.why))?;
                    out.emit_line(
                        backed.as_slice(),
                        bbs.as_slice(),
                        88.0 + 15.0,
                        y + (72.0 - ba - bb) * 0.5,
                        ba,
                        bb,
                        EmitOpts { final_line: true, base_size: ctx.size(RoleName::Backed), button: None, tail_to: None },
                    )?;
                    out.row('\n');
                    let _ = layout_flex(&mut out, links.as_slice(), PAD, Some(right), y, cw, 22.0, false, Some(72.0), RoleName::Bar)?;
                }
                y += 72.0;
            }
            Block::Title { words } => {
                let m = if ctx.narrow { 56.0 } else { (0.06 * win.height).clamp(32.0, 80.0) };
                y += pend.max(m);
                pend = 0.0;
                y = out.para(words.as_slice(), RoleName::Title, PAD, cw, y, true)?;
                pend = pend.max(22.0);
            }
            Block::Label { words } => {
                y += pend.max(30.0);
                pend = 0.0;
                y = out.para(words.as_slice(), RoleName::Label, PAD, cw, y, false)?;
            }
            Block::Command { words, parts, button: btn_words, copied: cpd_words, .. } => {
                out.part_count = parts.len();
                let m = if prev_was_label { 10.0 } else { 28.0 };
                y += pend.max(m);
                pend = 0.0;
                let h = if ctx.narrow { 52.0 } else { 60.0 };
                let cmd_r = Rect::new(PAD, y, cw, h);
                command = Some(cmd_r);
                with alloc = storage.handle() {
                    out.page.shapes.try_push(Shape {
                        rect: cmd_r,
                        r: 14.0,
                        fill: Token::Bg2,
                        alpha: 1.0,
                        ring: Some(Token::Line),
                        hollow: false,
                        kind: ShapeKind::Box,
                        link: None,
                        part: None,
                    })
                }
                .map_err(|r| SiteError::Alloc(r.why))?;

                let pad = if ctx.narrow { 10.0 } else { 14.0 };
                let mut l0 = measure_boxes(ctx, btn_words.as_slice(), alloc)?;
                let mut l1 = measure_boxes(ctx, cpd_words.as_slice(), alloc)?;
                let w0 = place_line(l0.as_mut_slice());
                let w1 = place_line(l1.as_mut_slice());
                let bw = w0.max(w1) + 2.0 * pad;
                let bh = if ctx.narrow { 34.0 } else { 36.0 };
                let btn_r = Rect::new(right - if ctx.narrow { 7.0 } else { 10.0 } - bw, y + (h - bh) * 0.5, bw, bh);
                button = Some(btn_r);
                with alloc = storage.handle() {
                    out.page.shapes.try_push(Shape {
                        rect: btn_r,
                        r: 9.0,
                        fill: Token::STint,
                        alpha: 1.0,
                        ring: None,
                        hollow: false,
                        kind: ShapeKind::Button,
                        link: None,
                        part: None,
                    })
                }
                .map_err(|r| SiteError::Alloc(r.why))?;

                let (a0, b0) = vertical_metrics(ctx, btn_words.as_slice(), l0.as_slice(), RoleName::Button, None);
                out.emit_line(
                    btn_words.as_slice(),
                    l0.as_slice(),
                    btn_r.x + (bw - w0) * 0.5,
                    btn_r.y + (bh - a0 - b0) * 0.5,
                    a0,
                    b0,
                    EmitOpts { final_line: true, base_size: ctx.size(RoleName::Button), button: Some(0), tail_to: None },
                )?;
                let (a1, b1) = vertical_metrics(ctx, cpd_words.as_slice(), l1.as_slice(), RoleName::Button, None);
                out.emit_line(
                    cpd_words.as_slice(),
                    l1.as_slice(),
                    btn_r.x + (bw - w1) * 0.5,
                    btn_r.y + (bh - a1 - b1) * 0.5,
                    a1,
                    b1,
                    EmitOpts { final_line: true, base_size: ctx.size(RoleName::Button), button: Some(1), tail_to: None },
                )?;

                let mut cbs = measure_boxes(ctx, words.as_slice(), alloc)?;
                place_line(cbs.as_mut_slice());
                let (ca, cb) = vertical_metrics(ctx, words.as_slice(), cbs.as_slice(), RoleName::Cmd, None);
                out.emit_line(
                    words.as_slice(),
                    cbs.as_slice(),
                    PAD + if ctx.narrow { 14.0 } else { 22.0 },
                    y + (h - ca - cb) * 0.5,
                    ca,
                    cb,
                    EmitOpts { final_line: true, base_size: ctx.size(RoleName::Cmd), button: None, tail_to: None },
                )?;
                out.part_count = 0;
                y += h;
            }
            Block::List { items } => {
                y += pend.max(if prev_was_command { 36.0 } else { 0.0 });
                pend = 0.0;
                layout_item_list(model, items.as_slice(), false, PAD, right, &mut y, &mut pend, &mut out, alloc)?;
                out.item = None;
                pend = pend.max(20.0);
            }
            Block::Soon { label, items } => {
                y += pend.max(16.0);
                pend = 0.0;
                y = out.para(label.as_slice(), RoleName::Label, PAD, cw, y, false)?;
                y += pend.max(12.0);
                pend = 0.0;
                layout_item_list(model, items.as_slice(), true, PAD, right, &mut y, &mut pend, &mut out, alloc)?;
                out.item = None;
                pend = pend.max(20.0);
            }
            Block::Sign { image, closing, words, contact } => {
                if !closing.is_empty() {
                    y += pend.max(28.0);
                    pend = 0.0;
                    out.row('\n');
                    y = out.para(closing.as_slice(), RoleName::Sub, PAD, cw, y, false)? + 6.0;
                }
                y += pend.max(14.0);
                pend = 0.0;
                let w = 202.0f32.min(cw);
                let h = w / image.aspect();
                with alloc = storage.handle() {
                    out.page.pics.try_push(Pic { rect: Rect::new(PAD - 2.0, y, w, h), image: *image, ink: Some(Token::Ink1), link: None })
                }
                .map_err(|r| SiteError::Alloc(r.why))?;
                y += h + 4.0;
                out.row('\n');
                y = out.para(words.as_slice(), RoleName::Sign, PAD, cw, y, false)?;
                if !contact.is_empty() {
                    out.row('\n');
                    y = out.para(contact.as_slice(), RoleName::Sign, PAD, cw, y + 2.0, false)?;
                }
            }
            Block::Notes { notes: block_notes } => {
                y += pend.max(64.0);
                pend = 0.0;
                with alloc = storage.handle() {
                    out.page.shapes.try_push(Shape {
                        rect: Rect::new(PAD, y, NOTE_RULE, 1.0),
                        r: 0.0,
                        fill: Token::Line2,
                        alpha: 1.0,
                        ring: None,
                        hollow: false,
                        kind: ShapeKind::Rule,
                        link: None,
                        part: None,
                    })
                }
                .map_err(|r| SiteError::Alloc(r.why))?;
                y += 15.0;
                for (ni, n) in block_notes.as_slice().iter().enumerate() {
                    if ni > 0 {
                        y += 4.0;
                    }
                    out.item = Some(u32::try_from(ni + 1).unwrap_or(1));
                    out.row('\n');
                    let ny0 = y;
                    y = out.para(n.words.as_slice(), RoleName::Note, PAD, cw, y, false)?;
                    let mut id_copy = OwnString::new_in(alloc);
                    id_copy.try_push_str(n.id.as_str())?;
                    with alloc = storage.handle() {
                        out.page.notes.try_push(NoteRect { id: id_copy, rect: Rect::new(PAD, ny0, cw, y - ny0) })
                    }
                    .map_err(|r| SiteError::Alloc(r.why))?;
                }
                out.item = None;
            }
            Block::Footer { links } => {
                y += pend.max(48.0);
                pend = 0.0;
                let base = links.first().map_or(RoleName::Bar, |w| w.role);
                y = layout_flex(&mut out, links.as_slice(), PAD, None, y, cw, 22.0, true, None, base)?;
            }
        }

        prev_was_label = cur_is_label;
        prev_was_command = cur_is_command;
    }

    y += pend + 72.0;
    out.page.width = width;
    out.page.height = gpu::math::ceil(y);
    out.page.button = button;
    out.page.command = command;
    Ok(out.page)
}

/// Iterative DFS over nested bullet list items (zero recursion!).
fn layout_item_list<A: Allocator + Copy>(
    model: &PageModel<A>,
    roots: &[usize],
    ring_top: bool,
    start_x: f32,
    right: f32,
    y: &mut f32,
    pend: &mut f32,
    out: &mut LayoutOut<'_, A>,
    alloc: A,
) -> Result<(), SiteError> {
    enum Step {
        Enter { idx: usize, level: u8, x: f32, ring: bool },
        Exit { level: u8 },
    }
    let storage = Erased::new(alloc);
    BrandedAlloc::scope(alloc, |cx| {
        let mut stack = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        let mut ri = roots.len();
        while ri > 0 {
            ri -= 1;
            if let Some(&idx) = roots.get(ri) {
                stack
                    .try_push(cx, Step::Enter { idx, level: 0, x: start_x, ring: ring_top })
                    .map_err(|r| SiteError::Alloc(r.why))?;
            }
        }

        let mut item_counter: u32 = 0;
        while let Some(step) = stack.pop() {
            match step {
                Step::Exit { level } => {
                    *pend = (*pend).max(if level == 0 { 14.0 } else { 4.0 });
                }
                Step::Enter { idx, level, x, ring } => {
                    let Some(it) = model.items_arena.get(idx) else { continue };
                    let base = if level == 0 {
                        RoleName::Item
                    } else if !it.children.is_empty() {
                        RoleName::SubHead
                    } else {
                        RoleName::Sub
                    };
                    let s = out.ctx.size(base);
                    let tx = x + 1.15 * s + 4.0;
                    *y += *pend;
                    *pend = 0.0;
                    out.item = Some(item_counter);
                    item_counter = item_counter.saturating_add(1);
                    out.row('\n');
                    let line_top = *y;

                    let dot = if level == 0 && ring {
                        Shape {
                            rect: Rect::new(tx - 0.95 * s - 0.5, line_top + 0.66 * s - 0.5, 6.0, 6.0),
                            r: 3.0,
                            fill: Token::Ink4,
                            alpha: 1.0,
                            ring: None,
                            hollow: true,
                            kind: ShapeKind::Dot,
                            link: None,
                            part: None,
                        }
                    } else if level == 0 {
                        Shape {
                            rect: Rect::new(tx - 0.95 * s, line_top + 0.66 * s, 5.0, 5.0),
                            r: 2.5,
                            fill: Token::Ink4,
                            alpha: 1.0,
                            ring: None,
                            hollow: false,
                            kind: ShapeKind::Dot,
                            link: None,
                            part: None,
                        }
                    } else if level == 1 {
                        Shape {
                            rect: Rect::new(tx - 1.05 * s, line_top + 0.6 * s, 4.0, 4.0),
                            r: 2.0,
                            fill: Token::Ink4,
                            alpha: 1.0,
                            ring: None,
                            hollow: true,
                            kind: ShapeKind::Dot,
                            link: None,
                            part: None,
                        }
                    } else {
                        Shape {
                            rect: Rect::new(tx - 1.0 * s, line_top + 0.62 * s, 4.0, 4.0),
                            r: 0.5,
                            fill: Token::Ink4,
                            alpha: 1.0,
                            ring: None,
                            hollow: false,
                            kind: ShapeKind::Dot,
                            link: None,
                            part: None,
                        }
                    };
                    with alloc = storage.handle() {
                        out.page.shapes.try_push(dot)
                    }
                    .map_err(|r| SiteError::Alloc(r.why))?;

                    *y = out.para(it.words.as_slice(), base, tx, (right - tx).max(40.0), *y, false)?;

                    // Push Exit, then children in reverse so first child pops first!
                    stack.try_push(cx, Step::Exit { level }).map_err(|r| SiteError::Alloc(r.why))?;
                    if !it.children.is_empty() {
                        *pend = (*pend).max(4.0);
                        let mut ci = it.children.len();
                        while ci > 0 {
                            ci -= 1;
                            if let Some(&ch_idx) = it.children.get(ci) {
                                stack
                                    .try_push(cx, Step::Enter {
                                        idx: ch_idx,
                                        level: level.saturating_add(1),
                                        x: tx,
                                        ring: false,
                                    })
                                    .map_err(|r| SiteError::Alloc(r.why))?;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    })
}

/// Lay out a floating hover card (`TipLayout`) matching `site/client/lib/page/layout.ts::layoutTip`.
pub fn layout_tip<A: Allocator + Copy + 'static>(
    model: &PageModel<A>,
    key: &str,
    column: f32,
    table: &SlugFontTable<A>,
    alloc: A,
) -> Result<Option<TipLayout<A>>, SiteError> {
    let Some(entry) = model.find_tip(key) else {
        return Ok(None);
    };
    let ctx = LayoutCtx::new(Viewport { width: 10_000.0, height: 0.0 }, table);
    let mut out = LayoutOut::new(ctx, model.links.len(), alloc)?;
    let storage = Erased::new(alloc);
    // Card background plate at shapes[0]
    with alloc = storage.handle() {
        out.page.shapes.try_push(Shape {
            rect: Rect::ZERO,
            r: 11.0,
            fill: Token::Bg3,
            alpha: 1.0,
            ring: Some(Token::Line2),
            hollow: false,
            kind: ShapeKind::Box,
            link: None,
            part: None,
        })
    }
    .map_err(|r| SiteError::Alloc(r.why))?;

    let max_inner = (288.0f32.min(column - 16.0) - 26.0).max(80.0);
    let inner: f32;
    let mut y = 10.0f32;

    match &entry.kind {
        TipKind::Text { title, body } => {
            let tw = match title {
                Some(tws) => {
                    let mut bs = measure_boxes(ctx, tws.as_slice(), alloc)?;
                    place_line(bs.as_mut_slice())
                }
                None => 0.0,
            };
            let mut bbs = measure_boxes(ctx, body.as_slice(), alloc)?;
            let bw = place_line(bbs.as_mut_slice());
            inner = max_inner.min(tw.max(bw));
            if let Some(tws) = title {
                y = out.para(tws.as_slice(), RoleName::TipTitle, 13.0, inner, y, true)? + 3.0;
            }
            y = out.para(body.as_slice(), RoleName::Tip, 13.0, inner, y, true)?;
        }
        TipKind::Rows { rows } => {
            let mut max_says = 0.0f32;
            let mut max_does = 0.0f32;
            for r in rows.as_slice() {
                let mut sb = measure_boxes(ctx, r.says.as_slice(), alloc)?;
                let mut db = measure_boxes(ctx, r.does.as_slice(), alloc)?;
                max_says = max_says.max(place_line(sb.as_mut_slice()));
                max_does = max_does.max(place_line(db.as_mut_slice()));
            }
            let gap = if max_says > 0.0 { 14.0 } else { 0.0 };
            inner = max_inner.min(max_says + gap + max_does);
            let dw = (inner - max_says - gap).max(20.0);

            for (ri, r) in rows.as_slice().iter().enumerate() {
                if ri > 0 {
                    y += 5.0;
                }
                let mut sb = measure_boxes(ctx, r.says.as_slice(), alloc)?;
                let mut db = measure_boxes(ctx, r.does.as_slice(), alloc)?;
                let mut sl = break_lines(sb.as_mut_slice(), max_says.max(1.0)).peekable();
                let d_bal = balance_width(db.as_mut_slice(), dw);
                let mut dl = break_lines(db.as_mut_slice(), d_bal).peekable();

                let first_s_above = sl
                    .peek()
                    .map_or(0.0, |l| vertical_metrics(ctx, r.says.as_slice(), l, RoleName::Tip, None).0);
                let first_d_above = dl
                    .peek()
                    .map_or(0.0, |l| vertical_metrics(ctx, r.does.as_slice(), l, RoleName::Tip, None).0);
                let first_above = first_s_above.max(first_d_above);

                let mut bottom = y;
                // Left column (`says`)
                let mut ly = y + first_above - first_s_above;
                while let Some(l) = sl.next() {
                    let (a, b) = vertical_metrics(ctx, r.says.as_slice(), l, RoleName::Tip, None);
                    out.emit_line(
                        r.says.as_slice(),
                        l,
                        13.0,
                        ly,
                        a,
                        b,
                        EmitOpts { final_line: sl.peek().is_none(), base_size: ctx.size(RoleName::Tip), button: None, tail_to: None },
                    )?;
                    ly += a + b;
                }
                bottom = bottom.max(ly);
                // Right column (`does`)
                let mut ry = y + first_above - first_d_above;
                while let Some(l) = dl.next() {
                    let (a, b) = vertical_metrics(ctx, r.does.as_slice(), l, RoleName::Tip, None);
                    out.emit_line(
                        r.does.as_slice(),
                        l,
                        13.0 + max_says + gap,
                        ry,
                        a,
                        b,
                        EmitOpts { final_line: dl.peek().is_none(), base_size: ctx.size(RoleName::Tip), button: None, tail_to: None },
                    )?;
                    ry += a + b;
                }
                bottom = bottom.max(ry);
                y = bottom;
            }
        }
    }

    let w = inner + 26.0;
    let h = y + 11.0;
    if let Some(card) = out.page.shapes.get_mut(0) {
        card.rect = Rect::new(0.0, 0.0, w, h);
    }
    let mut tip = TipLayout {
        alloc,
        w,
        h,
        shapes: replace_linear(&mut out.page.shapes, Vec::new()),
        pics: replace_linear(&mut out.page.pics, Vec::new()),
        glyphs: replace_linear(&mut out.page.glyphs, Vec::new()),
        link_rects: Vec::new(),
    };
    for (lid, list) in out.page.links.as_slice().iter().enumerate() {
        for &r in list.as_slice() {
            with alloc = storage.handle() {
                tip.link_rects.try_push((u32::try_from(lid).unwrap_or(0), r))
            }
            .map_err(|r| SiteError::Alloc(r.why))?;
        }
    }
    Ok(Some(tip))
}

// =============================================================================
// Selection, Copy Text, and Case-Insensitive `find_matches`
// =============================================================================

/// Case-insensitive substring search across soft-wrapped lines (matching `input.ts::findMatches`).
pub fn find_matches<A: Allocator + Copy>(
    layout: &PageLayout<A>,
    query: &str,
    alloc: A,
) -> Result<LinearGuard<Vec<CharRange>, impl FnOnce(Vec<CharRange>)>, SiteError> {
    let storage = Erased::new(alloc);
    let mut out = LinearGuard::new(Vec::new(), move |v: Vec<CharRange>| v.drop_with(Erased::new(alloc).handle()));
    visit_matches(layout, query, alloc, |range| {
        with alloc = storage.handle() { out.try_push(range) }.map_err(|r| SiteError::Alloc(r.why))
    })?;
    Ok(out)
}

pub(crate) fn visit_matches<A: Allocator + Copy>(
    layout: &PageLayout<A>,
    query: &str,
    alloc: A,
    mut emit: impl FnMut(CharRange) -> Result<(), SiteError>,
) -> Result<(), SiteError> {
    BrandedAlloc::scope(alloc, |cx| {
        let mut q_low = OwnString::new_in(alloc);
        for ch in query.chars() {
            for lc in ch.to_lowercase() {
                q_low.try_push(lc)?;
            }
        }
        if q_low.is_empty() {
            return Ok(());
        }

        let mut flat_chars = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        let mut owner = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        for (i, c) in layout.chars.as_slice().iter().enumerate() {
            if i > 0 && c.before.is_some() {
                flat_chars.try_push(cx, ' ').map_err(|r| SiteError::Alloc(r.why))?;
                owner.try_push(cx, i).map_err(|r| SiteError::Alloc(r.why))?;
            }
            let mut pushed = false;
            for lc in c.ch.to_lowercase() {
                flat_chars.try_push(cx, lc).map_err(|r| SiteError::Alloc(r.why))?;
                owner.try_push(cx, i).map_err(|r| SiteError::Alloc(r.why))?;
                pushed = true;
            }
            if !pushed {
                flat_chars.try_push(cx, c.ch).map_err(|r| SiteError::Alloc(r.why))?;
                owner.try_push(cx, i).map_err(|r| SiteError::Alloc(r.why))?;
            }
        }

        let mut needle = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        for ch in q_low.as_str().chars() {
            needle.try_push(cx, ch).map_err(|r| SiteError::Alloc(r.why))?;
        }
        let nlen = needle.len();
        let flen = flat_chars.len();
        if nlen == 0 || flen < nlen {
            return Ok(());
        }

        let mut next_start = 0usize;
        let windows = flat_chars.as_slice().windows(nlen).zip(owner.as_slice().windows(nlen));
        for (pos, (chars, indices)) in windows.enumerate() {
            if pos >= next_start && chars == needle.as_slice() {
                let (Some(&from), Some(&last)) = (indices.first(), indices.last()) else { break };
                let to = last.saturating_add(1);
                emit(CharRange { from, to })?;
                next_start = pos.saturating_add(nlen);
            }
        }
        Ok(())
    })
}

/// Copy plain text for `chars[from..to]`, inserting block newlines / wrap spaces cleanly.
pub fn copy_text<A: Allocator + Copy>(
    layout: &PageLayout<A>,
    from: usize,
    to: usize,
    out: &mut OwnString<A>,
) -> Result<(), SiteError> {
    out.clear();
    let hi = to.min(layout.chars.len());
    let lo = from.min(hi);
    for i in lo..hi {
        if let Some(c) = layout.chars.get(i) {
            if i > lo {
                if let Some(sep) = c.before {
                    out.try_push(sep)?;
                }
            }
            out.try_push(c.ch)?;
        }
    }
    Ok(())
}

/// Hit-test a stage-local CSS point `(x, y)` to the nearest character insertion index `0..=chars.len()`.
pub fn char_at_point<A: Allocator + Copy>(layout: &PageLayout<A>, x: f32, y: f32) -> usize {
    let chars = layout.chars.as_slice();
    if chars.is_empty() {
        return 0;
    }
    let mut best_idx = 0usize;
    let mut best_dist = f32::MAX;
    for (i, c) in chars.iter().enumerate() {
        let dy = if y < c.top {
            c.top - y
        } else if y > c.bottom {
            y - c.bottom
        } else {
            0.0
        };
        let cx = (c.x0 + c.x1) * 0.5;
        let dx = (x - cx).abs();
        let score = dy * 1000.0 + dx;
        if score < best_dist {
            best_dist = score;
            best_idx = if x > cx && dy == 0.0 { i + 1 } else { i };
        }
    }
    best_idx.min(chars.len())
}

/// Hit-test a stage-local CSS point `(x, y)` to the nearest character index `0..chars.len()`.
///
/// Unlike [`char_at_point`], which returns an insertion caret index (advancing to `i + 1` on the
/// right half of a glyph), this returns the index of the character actually under the point so
/// word and paragraph selection never jump to the following separator or next word.
pub fn char_index_at_point<A: Allocator + Copy>(layout: &PageLayout<A>, x: f32, y: f32) -> Option<usize> {
    let chars = layout.chars.as_slice();
    if chars.is_empty() {
        return None;
    }
    let mut best_idx = 0usize;
    let mut best_dist = f32::MAX;
    for (i, c) in chars.iter().enumerate() {
        let dy = if y < c.top {
            c.top - y
        } else if y > c.bottom {
            y - c.bottom
        } else {
            0.0
        };
        let dx = if x < c.x0 {
            c.x0 - x
        } else if x > c.x1 {
            x - c.x1
        } else {
            0.0
        };
        let score = dy * 1000.0 + dx;
        if score < best_dist {
            best_dist = score;
            best_idx = i;
        }
    }
    Some(best_idx)
}

/// Word boundary range for double-click / long-press selection around character index `idx`.
pub fn word_range<A: Allocator + Copy>(layout: &PageLayout<A>, idx: usize) -> CharRange {
    let chars = layout.chars.as_slice();
    if chars.is_empty() {
        return CharRange { from: 0, to: 0 };
    }
    let i = idx.min(chars.len() - 1);
    let Some(ci) = chars.get(i) else {
        return CharRange { from: 0, to: 0 };
    };
    let is_word = |ch: char| ch.is_alphanumeric() || ch == '_' || ch == '-';
    let kind = is_word(ci.ch);
    let blk = ci.block;
    let mut from = i;
    while from > 0 {
        let Some(cur) = chars.get(from) else { break };
        if cur.before.is_some() {
            break;
        }
        let Some(prev) = chars.get(from - 1) else { break };
        if prev.block == blk && is_word(prev.ch) == kind {
            from -= 1;
        } else {
            break;
        }
    }
    let mut to = i + 1;
    while to < chars.len() {
        let Some(next) = chars.get(to) else { break };
        if next.before.is_some() {
            break;
        }
        if next.block == blk && is_word(next.ch) == kind {
            to += 1;
        } else {
            break;
        }
    }
    CharRange { from, to }
}

/// Block/item range for triple-click selection around `idx`.
pub fn block_item_range<A: Allocator + Copy>(layout: &PageLayout<A>, idx: usize) -> CharRange {
    let chars = layout.chars.as_slice();
    if chars.is_empty() {
        return CharRange { from: 0, to: 0 };
    }
    let i = idx.min(chars.len() - 1);
    let Some(ci) = chars.get(i) else {
        return CharRange { from: 0, to: 0 };
    };
    let blk = ci.block;
    let it = ci.item;
    let mut from = i;
    while from > 0 {
        let Some(prev) = chars.get(from - 1) else { break };
        if prev.block == blk && prev.item == it {
            from -= 1;
        } else {
            break;
        }
    }
    let mut to = i + 1;
    while to < chars.len() {
        let Some(next) = chars.get(to) else { break };
        if next.block == blk && next.item == it {
            to += 1;
        } else {
            break;
        }
    }
    CharRange { from, to }
}
