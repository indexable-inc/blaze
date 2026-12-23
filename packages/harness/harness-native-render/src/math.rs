//! LaTeX math, typeset natively. RaTeX (a pure-Rust port of KaTeX's parser and TeX's layout rules, with the metrics of the
//! Computer Modern fonts KaTeX ships) turns the source into a flat list of positioned glyphs, rules and outlines in ems;
//! the painter draws them itself (paint.rs `emit_math`) with its glyph atlas and panels, so a formula is crisp at any zoom
//! and needs no web view. Nothing here touches the screen or a font: a [`Typeset`] is plain numbers, and the same source
//! always gives the same one. Ported from den-native's math.rs (den:docs/math.md has the choice of RaTeX).
//!
//! Where formulas are found in the words is markdown.rs (`$…$`, `\(…\)` inline, `$$…$$`, `\[…\]` displayed); a chat's
//! displayed formula on lines of its own, or in a ```math fence, is a row of its own (harness-native's chat.rs).
//!
//! A sans-IO core over RaTeX: [`Formulas`] is the memory of what was typeset, owned by whoever sets words (the painter,
//! the chat) and handed in; nothing is kept per thread.
use crate::numeric::to_f32;
use crate::vector::Scratch;
use blaze_hash::{Fnv1a64, HashMap};
use blaze_own::{Alloc, DropWith, Rc, cap, replace_linear};
use blaze_text::{Put, Show, Shown, Writes};
use ratex_font::katex_ttf_glyph_char;
use ratex_layout::{LayoutOptions, layout, to_display_list};
use ratex_parser::parse;
use ratex_types::{Color, DisplayItem, MathStyle, PathCommand};

/// One of the KaTeX fonts a formula's glyphs are drawn from (their files are in `fonts/katex`).
pub use ratex_font::FontId as Katex;

/// The most items a formula may typeset to: a pasted wall of symbols is shown as source rather than drawn.
const MAX_ITEMS: usize = 4000;

/// How many formulas are remembered, each by its source and whether it is displayed; the one used longest ago goes first.
const MEMO_CAP: usize = 256;

/// A step of an outline, in ems from the outline's own origin, y down.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum PathSeg {
    Move([f32; 2]),
    Line([f32; 2]),
    Quad([f32; 2], [f32; 2]),
    Cubic([f32; 2], [f32; 2], [f32; 2]),
    Close,
}

/// One mark of a formula, in ems from the formula's top-left corner, y down. `ink` is a colour the formula chose for
/// itself (`\color{red}`); none means the ink of the text it stands in.
#[derive(Clone, Debug, PartialEq)]
pub enum Item<'a> {
    /// The glyph of `ch` in `font`, its baseline origin at `at`, `em` times the formula's size (scripts are smaller).
    Glyph { font: Katex, ch: char, at: [f32; 2], em: f32, ink: Option<[f32; 4]> },
    /// A filled rectangle `[x, y, w, h]`: a fraction bar, a rule, a box's ground.
    Rule { rect: [f32; 4], ink: Option<[f32; 4]> },
    /// An outline at `at` (a radical, a tall delimiter, a stretchy arrow), filled or stroked; `key` names its shape (an
    /// FNV-1a of its steps' bits: [`shape_key`]).
    Path { at: [f32; 2], segs: Scratch<'a, PathSeg>, fill: bool, ink: Option<[f32; 4]>, key: u64 },
}

/// A formula laid out: how wide it is, and how far it reaches above and below its baseline, in ems.
#[derive(Clone, Debug, PartialEq)]
pub struct Typeset<'a> {
    pub width: f32,
    pub height: f32,
    pub depth: f32,
    pub items: Scratch<'a, Item<'a>>,
}

/// A cache key or diagnostic. Both can outlive a lookup and must drop on eviction.
pub struct FormulaText<'a> {
    text: cap::String,
    alloc: Alloc<'a>,
}

impl<'a> FormulaText<'a> {
    fn new(source: &str, alloc: Alloc<'a>) -> Self {
        Self { text: with alloc = alloc { cap::String::from_str(source) }, alloc }
    }

    pub fn as_str(&self) -> &str {
        self.text.as_str()
    }
}

impl Drop for FormulaText<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.text, cap::String::new()).drop_with(self.alloc);
    }
}

impl Clone for FormulaText<'_> {
    fn clone(&self) -> Self {
        Self::new(self.as_str(), self.alloc)
    }
}

impl core::fmt::Debug for FormulaText<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.as_str(), f)
    }
}

impl core::borrow::Borrow<str> for FormulaText<'_> {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl core::hash::Hash for FormulaText<'_> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        core::hash::Hash::hash(self.as_str(), state);
    }
}

impl PartialEq for FormulaText<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for FormulaText<'_> {}

/// Why a formula did not typeset.
#[derive(Clone, Debug, PartialEq)]
pub enum MathError<'a> {
    /// Its source is empty (or only spaces).
    Empty,
    /// The typesetter could not read it: its own words for why.
    Unreadable(FormulaText<'a>),
    /// The typesetter panicked on it (where panics do not unwind, the app stops instead).
    Panicked(FormulaText<'a>),
    /// It came out as more marks than [`MAX_ITEMS`].
    TooMany { items: usize },
    /// It came out with no width, or a size that is not a number.
    NothingToDraw,
}

impl Show for MathError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            MathError::Empty => out.str("nothing to typeset"),
            MathError::Unreadable(why) => out.str(why.as_str()),
            MathError::Panicked(why) => out.str("the typesetter panicked: ").str(why.as_str()),
            MathError::TooMany { items } => {
                out.int(*items).str(" marks, more than the ").int(MAX_ITEMS).str(" a formula may draw")
            }
            MathError::NothingToDraw => out.str("nothing to draw"),
        };
    }
}

impl core::fmt::Display for MathError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

/// One formula's outcome as the memory holds it: shared with every set of words it stands in.
pub type Formula<'a> = Result<Rc<Typeset<'a>, Alloc<'a>>, MathError<'a>>;

/// The formulas typeset so far, in its owner's allocator: for text style and for display style, each source's result
/// and when it was last asked for (a count of asks, not a time). Its owner is whoever sets words: one per thread that
/// does, handed in to [`crate::markdown::inline`].
pub struct Formulas<'a> {
    alloc: Alloc<'a>,
    now: u64,
    styles: [HashMap<FormulaText<'a>, (Formula<'a>, u64), Alloc<'a>>; 2],
}

impl<'a> Formulas<'a> {
    /// No formulas yet; every one typeset will live in `alloc`.
    #[must_use]
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self { alloc, now: 0, styles: [HashMap::new_in(alloc), HashMap::new_in(alloc)] }
    }

    /// `tex` typeset: in display style (big operators with limits above and below, fractions at full size) or in text
    /// style (what stands in a line of words). Remembered by source and style, so a reply that streams in is not
    /// typeset again for every token; past [`MEMO_CAP`] formulas the one asked for longest ago goes.
    ///
    /// # Errors
    /// The source did not parse, or was empty, or came out too large to draw ([`MathError`]).
    pub fn typeset(&mut self, tex: &str, display: bool) -> Formula<'a> {
        let tex = tex.trim();
        let [text, big] = &mut self.styles;
        let style = if display { big } else { text };
        self.now = self.now.saturating_add(1);
        let now = self.now;
        if let Some((done, used)) = style.get_mut(tex) {
            *used = now;
            return done.clone();
        }
        let alloc = self.alloc;
        let done = build(tex, display, alloc).map(|set| Rc::new_in(set, alloc));
        if self.styles.iter().map(|s| s.len()).sum::<usize>() >= MEMO_CAP {
            // The oldest: its style, and the source, copied out so the map is free to change.
            let mut oldest: Option<(u64, usize, &str)> = None;
            for (s, set) in self.styles.iter().enumerate() {
                for (k, (_, used)) in set.iter() {
                    let candidate = (*used, s, k.as_str());
                    if oldest.map_or(true, |prior| candidate < prior) {
                        oldest = Some(candidate);
                    }
                }
            }
            if let Some((_, s, k)) = oldest {
                let k = FormulaText::new(k, alloc);
                if let Some(set) = self.styles.get_mut(s) {
                    set.remove(k.as_str());
                }
            }
        }
        let [text, big] = &mut self.styles;
        let style = if display { big } else { text };
        style.insert(FormulaText::new(tex, alloc), (done.clone(), now));
        done
    }
}

/// [`Formulas::typeset`] without the memory, built in `alloc`. A typesetter that panics on a source it was never tried
/// on is an error here, not a crash of the app (where panics do not unwind, it is the same as any other).
fn build<'a>(tex: &str, display: bool, alloc: Alloc<'a>) -> Result<Typeset<'a>, MathError<'a>> {
    if tex.is_empty() {
        return Err(MathError::Empty);
    }
    // RaTeX is third-party: its tree, its list and its error's words are its own (std) types, read here and dropped.
    let run = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        let nodes = parse(tex).map_err(|e| e.message)?;
        let options = LayoutOptions { style: if display { MathStyle::Display } else { MathStyle::Text }, ..LayoutOptions::default() };
        Ok(to_display_list(&layout(&nodes, &options)))
    }));
    let list = run
        .map_err(|payload| {
            let why = if let Some(message) = payload.downcast_ref::<&str>() {
                FormulaText::new(message, alloc)
            } else if let Some(message) = payload.downcast_ref::<std::string::String>() {
                FormulaText::new(message, alloc)
            } else {
                FormulaText::new(&format!("non-text panic payload {:?}", payload.as_ref().type_id()), alloc)
            };
            MathError::Panicked(why)
        })?
        .map_err(|why: std::string::String| MathError::Unreadable(FormulaText::new(&why, alloc)))?;
    if list.items.len() > MAX_ITEMS {
        return Err(MathError::TooMany { items: list.items.len() });
    }
    let ink = |c: Color| (c != Color::BLACK).then_some([c.r, c.g, c.b, c.a]);
    let mut items = Scratch::with_capacity(list.items.len(), alloc);
    for item in &list.items {
        items.push(match item {
            DisplayItem::GlyphPath { x, y, scale, font, char_code, color } => {
                // The system's fallback fonts (CJK, emoji) are not bundled: their glyphs come out of the main font, which
                // draws nothing for a character it lacks.
                let id = Katex::parse(font)
                    .filter(|f| !matches!(f, Katex::CjkRegular | Katex::CjkFallback | Katex::EmojiFallback))
                    .unwrap_or(Katex::MainRegular);
                Item::Glyph { font: id, ch: katex_ttf_glyph_char(id, *char_code), at: [to_f32(*x), to_f32(*y)], em: to_f32(*scale), ink: ink(*color) }
            }
            DisplayItem::Line { x, y, width, thickness, color, .. } => {
                Item::Rule { rect: [to_f32(*x), to_f32(*y - *thickness * 0.5), to_f32(*width), to_f32(*thickness)], ink: ink(*color) }
            }
            DisplayItem::Rect { x, y, width, height, color } => {
                Item::Rule { rect: [to_f32(*x), to_f32(*y), to_f32(*width), to_f32(*height)], ink: ink(*color) }
            }
            DisplayItem::Path { x, y, commands, fill, color } => {
                if commands.len() > MAX_ITEMS {
                    return Err(MathError::TooMany { items: commands.len() });
                }
                let mut segs = Scratch::with_capacity(commands.len(), alloc);
                segs.extend_from_iter(commands.iter().map(seg));
                let key = shape_key(segs.as_slice());
                Item::Path { at: [to_f32(*x), to_f32(*y)], segs, fill: *fill, ink: ink(*color), key }
            }
        });
    }
    let set = Typeset { width: to_f32(list.width), height: to_f32(list.height), depth: to_f32(list.depth), items };
    if !(set.width.is_finite() && set.height.is_finite() && set.depth.is_finite()) || set.width <= 0.0 {
        return Err(MathError::NothingToDraw);
    }
    Ok(set)
}

/// An outline's name: FNV-1a over each step's kind and its points' bits, so two outlines of the same steps share one
/// (the painter caches a drawn outline by it).
#[must_use]
pub fn shape_key(segs: &[PathSeg]) -> u64 {
    let pts = |h: Fnv1a64, ps: &[[f32; 2]]| ps.iter().fold(h, |h, &[x, y]| h.u32_le(x.to_bits()).u32_le(y.to_bits()));
    segs.iter()
        .fold(Fnv1a64::new(), |h, s| match *s {
            PathSeg::Move(p) => pts(h.byte(0), &[p]),
            PathSeg::Line(p) => pts(h.byte(1), &[p]),
            PathSeg::Quad(c, p) => pts(h.byte(2), &[c, p]),
            PathSeg::Cubic(c1, c2, p) => pts(h.byte(3), &[c1, c2, p]),
            PathSeg::Close => h.byte(4),
        })
        .get()
}

fn seg(c: &PathCommand) -> PathSeg {
    match *c {
        PathCommand::MoveTo { x, y } => PathSeg::Move([to_f32(x), to_f32(y)]),
        PathCommand::LineTo { x, y } => PathSeg::Line([to_f32(x), to_f32(y)]),
        PathCommand::QuadTo { x1, y1, x, y } => PathSeg::Quad([to_f32(x1), to_f32(y1)], [to_f32(x), to_f32(y)]),
        PathCommand::CubicTo { x1, y1, x2, y2, x, y } => {
            PathSeg::Cubic([to_f32(x1), to_f32(y1)], [to_f32(x2), to_f32(y2)], [to_f32(x), to_f32(y)])
        }
        PathCommand::Close => PathSeg::Close,
    }
}

/// The file of a KaTeX font (TrueType, under the SIL Open Font License: `fonts/katex/OFL.txt`), bundled so a formula
/// looks the same on every Mac. None for the fonts RaTeX names for system fallbacks.
#[must_use]
pub fn font_file(font: Katex) -> Option<&'static [u8]> {
    Some(match font {
        Katex::AmsRegular => include_bytes!("../fonts/katex/KaTeX_AMS-Regular.ttf"),
        Katex::CaligraphicRegular => include_bytes!("../fonts/katex/KaTeX_Caligraphic-Regular.ttf"),
        Katex::FrakturRegular => include_bytes!("../fonts/katex/KaTeX_Fraktur-Regular.ttf"),
        Katex::FrakturBold => include_bytes!("../fonts/katex/KaTeX_Fraktur-Bold.ttf"),
        Katex::MainBold => include_bytes!("../fonts/katex/KaTeX_Main-Bold.ttf"),
        Katex::MainBoldItalic => include_bytes!("../fonts/katex/KaTeX_Main-BoldItalic.ttf"),
        Katex::MainItalic => include_bytes!("../fonts/katex/KaTeX_Main-Italic.ttf"),
        Katex::MainRegular => include_bytes!("../fonts/katex/KaTeX_Main-Regular.ttf"),
        Katex::MathBoldItalic => include_bytes!("../fonts/katex/KaTeX_Math-BoldItalic.ttf"),
        Katex::MathItalic => include_bytes!("../fonts/katex/KaTeX_Math-Italic.ttf"),
        Katex::SansSerifBold => include_bytes!("../fonts/katex/KaTeX_SansSerif-Bold.ttf"),
        Katex::SansSerifItalic => include_bytes!("../fonts/katex/KaTeX_SansSerif-Italic.ttf"),
        Katex::SansSerifRegular => include_bytes!("../fonts/katex/KaTeX_SansSerif-Regular.ttf"),
        Katex::ScriptRegular => include_bytes!("../fonts/katex/KaTeX_Script-Regular.ttf"),
        Katex::Size1Regular => include_bytes!("../fonts/katex/KaTeX_Size1-Regular.ttf"),
        Katex::Size2Regular => include_bytes!("../fonts/katex/KaTeX_Size2-Regular.ttf"),
        Katex::Size3Regular => include_bytes!("../fonts/katex/KaTeX_Size3-Regular.ttf"),
        Katex::Size4Regular => include_bytes!("../fonts/katex/KaTeX_Size4-Regular.ttf"),
        Katex::TypewriterRegular => include_bytes!("../fonts/katex/KaTeX_Typewriter-Regular.ttf"),
        Katex::CjkRegular | Katex::CjkFallback | Katex::EmojiFallback => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn formulas() -> Formulas<'static> {
        Formulas::new(blaze_own::testing::heap().alloc())
    }

    /// A fraction is its numerator over its denominator with a rule between: glyphs and a rule, reaching above and
    /// below the baseline.
    #[test]
    fn a_fraction_typesets_to_glyphs_over_a_rule() -> Result<(), MathError<'static>> {
        let set = formulas().typeset("\\frac{a}{b}", true)?;
        let rules = || set.items.iter().filter_map(|i| if let Item::Rule { rect, .. } = i { Some(*rect) } else { None });
        assert_eq!(rules().count(), 1, "one bar: {:?}", set.items);
        let at = |c: char| {
            set.items.iter().find_map(|i| if let Item::Glyph { ch, at, .. } = i { (*ch == c).then_some(*at) } else { None })
        };
        assert!(matches!(
            (at('a'), rules().next(), at('b')),
            (Some(a), Some(bar), Some(b)) if a[1] < bar[1] && bar[1] < b[1]
        ), "a above the bar above b (y runs down): {:?}", set.items);
        assert!(set.width > 0.0 && set.height > 0.0 && set.depth > 0.0);
        Ok(())
    }

    /// Display style sets a sum's limits above and below it, text style beside it; a stretchy arrow and tall delimiters
    /// draw outlines (a radical is glyphs from KaTeX's Size fonts and a rule, at any height).
    #[test]
    fn display_style_stacks_limits_and_a_root_draws_an_outline() -> Result<(), MathError<'static>> {
        let mut f = formulas();
        let src = "\\sum_{i=1}^{n} i";
        let (d, t) = (f.typeset(src, true)?, f.typeset(src, false)?);
        assert!(d.height + d.depth > t.height + t.depth, "stacked limits make it taller: {d:?} against {t:?}");
        for src in ["\\xrightarrow{abc}", "\\left(\\begin{matrix}a\\\\b\\\\c\\\\d\\\\e\\end{matrix}\\right)"] {
            let set = f.typeset(src, true)?;
            assert!(set.items.iter().any(|i| matches!(i, Item::Path { .. })), "{src}: {set:?}");
        }
        Ok(())
    }

    #[test]
    fn a_bad_source_is_an_error_not_a_panic() {
        let mut f = formulas();
        assert!(matches!(f.typeset("\\frac{1}{", true), Err(MathError::Unreadable(_))));
        assert_eq!(f.typeset("   ", false).err(), Some(MathError::Empty));
    }

    /// The same source is the same formula, remembered (a streaming reply asks for it every frame); the one used longest
    /// ago is forgotten first when the memory is full.
    #[test]
    fn a_formula_is_remembered_and_the_oldest_is_forgotten_first() -> Result<(), MathError<'static>> {
        use blaze_text::Writes;
        let mut f = formulas();
        let (a, b) = (f.typeset(" x^2 ", false)?, f.typeset("x^2", false)?);
        assert!(Rc::ptr_eq(&a, &b), "trimmed, then remembered");
        assert_ne!(*f.typeset("x^2", true)?, *a, "display style is another formula");
        let old = f.typeset("b", false)?;
        for i in 0..MEMO_CAP {
            let src = blaze_text::text_in(blaze_own::testing::heap().alloc(), |o| o.str("x_{").int(i).str("}"));
            f.typeset(&src, false)?;
            assert!(Rc::ptr_eq(&a, &f.typeset("x^2", false)?), "the formula in use is kept as {i} more come");
        }
        assert!(!Rc::ptr_eq(&old, &f.typeset("b", false)?), "the one not used since went");
        Ok(())
    }

    #[test]
    fn an_outline_is_named_by_its_steps() {
        let a = [PathSeg::Move([0.0, 0.0]), PathSeg::Line([1.0, 0.0]), PathSeg::Close];
        let b = [PathSeg::Move([0.0, 0.0]), PathSeg::Line([0.0, 1.0]), PathSeg::Close];
        assert_eq!(shape_key(&a), shape_key(&a.clone()));
        assert_ne!(shape_key(&a), shape_key(&b));
    }

    #[test]
    fn every_font_a_formula_can_name_has_its_file() {
        for f in [Katex::MainRegular, Katex::MathItalic, Katex::AmsRegular, Katex::Size4Regular, Katex::TypewriterRegular, Katex::FrakturBold] {
            assert!(font_file(f).is_some_and(|b| b.len() > 1000), "{f:?}");
        }
        assert!(font_file(Katex::EmojiFallback).is_none());
    }
}
