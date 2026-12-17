//! Dual-font (Apple SF Pro proportional sans + SF Mono/Berkeley Mono monospace) HiDPI glyph atlas
//! on macOS: CoreText selects and rasterizes glyphs across the type scale (`Mono`, `Ui`, `UiSmall`,
//! `Heading`) with automatic system fallback into a single 2048×2048 alpha-only texture uploaded
//! incrementally to Metal.

use std::collections::HashMap;
use core::ptr::NonNull;

use blaze_ui::shaders::GlyphInst;
use objc2_core_foundation::{CFRange, CFRetained, CFString, CGPoint, CGSize};
use objc2_core_graphics::CGContext;
use objc2_core_text::{CTFont, CTFontOrientation, CTFontUIFontType};

use crate::{count_f32, finite_f32, pixel_count};
use crate::view::{CellMetrics, FontSetId, TextFace, TextRun};

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
struct LigatureKey {
    style: u8,
    len: u8,
    bytes: [u8; 4],
}

#[inline]
fn is_ligature_op(b: u8) -> bool {
    matches!(
        b,
        b'-' | b'>' | b'<' | b'=' | b'!' | b'|' | b':' | b'&' | b'.' | b'/' | b'*' | b'~' | b'+'
            | b'?' | b'#' | b'^'
    )
}

pub const ATLAS: usize = 2048;
// Successful entries consume atlas texels. Failed lookups need their own shared bound.
const MAX_CACHED_MISSES: usize = 65_536;
const MAX_GLYPHS_PER_LAYER: usize = 1 << 20;

/// Primary monospace cell metrics in device pixels.
#[derive(Clone, Copy, Debug)]
pub struct Metrics {
    pub cell_w: usize,
    pub cell_h: usize,
    pub baseline: f64,
}

#[derive(Clone, Copy, Debug)]
struct FaceMetrics {
    h: usize,
    baseline: f64,
    space_adv: f32,
    y_nudge_px: f32,
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
struct Key {
    ch: char,
    face: TextFace,
    bold: bool,
    italic: bool,
    wide: bool,
}

/// Where a rasterized glyph sits in the atlas, in texels, plus its device-pixel advance & draw offset.
#[derive(Clone, Copy, Debug)]
pub struct Slot {
    pub x: usize,
    pub y: usize,
    pub w: usize,
    pub h: usize,
    pub advance: f32,
    pub x_off: f32,
}

struct Fonts {
    mono: [CFRetained<CTFont>; 4],
    mono_small: [CFRetained<CTFont>; 2],
    ui: [CFRetained<CTFont>; 2],
    ui_small: [CFRetained<CTFont>; 2],
    heading: CFRetained<CTFont>,
    chrome: [CFRetained<CTFont>; 2],
    metrics: Metrics,
    mono_small_m: FaceMetrics,
    mono_small_cell_w: usize,
    ui_m: FaceMetrics,
    ui_small_m: FaceMetrics,
    heading_m: FaceMetrics,
    chrome_m: FaceMetrics,
    /// Exact device-pixel CoreText advances for ASCII `32..=126` for regular and bold UI fonts.
    ui_adv_px: [f32; 95],
    ui_bold_adv_px: [f32; 95],
    /// Ratio `chrome_px / (points * scale * 0.94)`.
    chrome_ratio: f32,
    slots: HashMap<Key, Option<Slot>>,
    /// CoreText-shaped OpenType programming ligature slots (`->`, `-->`, `=>`, `!=`, `|>`, etc.).
    ligatures: HashMap<LigatureKey, Option<Slot>>,
}

/// Row packer for the one 2048×2048 alpha texture every [`Fonts`] set of a [`FontBook`] shares.
struct GlyphAtlas {
    cached_misses: usize,
    next_x: usize,
    next_y: usize,
    row_h: usize,
    /// Texels written since the last Metal texture upload: `(slot, alpha_bytes)`.
    pending: Vec<(Slot, Vec<u8>)>,
}

impl GlyphAtlas {
    fn cache_slot(&mut self, slot: Option<Slot>) -> bool {
        if slot.is_some() {
            return true;
        }
        if self.cached_misses >= MAX_CACHED_MISSES {
            return false;
        }
        self.cached_misses += 1;
        true
    }

    fn new() -> Self {
        Self { cached_misses: 0, next_x: 0, next_y: 0, row_h: 0, pending: Vec::new() }
    }

    /// Where a `w`×`h` bitmap would go, wrapping to a new row first; `None` when the atlas is full.
    /// The space is only taken by [`GlyphAtlas::take`].
    fn reserve(&self, w: usize, h: usize) -> Option<(usize, usize)> {
        if w == 0 || h == 0 || w > ATLAS || h > ATLAS {
            return None;
        }
        if w > ATLAS.saturating_sub(self.next_x) {
            let next_y = self.next_y.checked_add(self.row_h)?.checked_add(1)?;
            if h > ATLAS.saturating_sub(next_y) {
                return None;
            }
            return Some((0, next_y));
        }
        if h > ATLAS.saturating_sub(self.next_y) {
            return None;
        }
        Some((self.next_x, self.next_y))
    }

    /// Take the space [`GlyphAtlas::reserve`] returned for `slot`; its texels go on `pending`.
    fn take(&mut self, slot: Slot) {
        self.next_x = slot.x + slot.w + 1;
        self.row_h = if slot.y == self.next_y { self.row_h.max(slot.h) } else { slot.h };
        self.next_y = slot.y;
    }
}

fn pick_font(names: &[&str], px: f64) -> CFRetained<CTFont> {
    for name in names {
        let s = CFString::from_str(name);
        // SAFETY: valid font PostScript name and positive size, null transform matrix.
        let f = unsafe { CTFont::with_name(&s, px, core::ptr::null()) };
        // SAFETY: plain CoreText getter on a live `CTFont`.
        let got = unsafe { f.post_script_name() }.to_string();
        if got.eq_ignore_ascii_case(name) {
            return f;
        }
    }
    let s = CFString::from_str("Menlo-Regular");
    // SAFETY: valid fallback system font name and positive size, null matrix.
    unsafe { CTFont::with_name(&s, px, core::ptr::null()) }
}

fn pick_ui_font(px: f64, bold: bool) -> CFRetained<CTFont> {
    let ui_type = if bold {
        CTFontUIFontType::EmphasizedSystem
    } else {
        CTFontUIFontType::System
    };
    // SAFETY: valid `CTFontUIFontType` and positive size, null language string -> native Apple SF Pro.
    if let Some(f) = unsafe { CTFont::new_ui_font_for_language(ui_type, px, None) } {
        return f;
    }
    if bold {
        pick_font(&["SFProText-Semibold", "HelveticaNeue-Medium", "Helvetica-Bold"], px)
    } else {
        pick_font(&["SFProText-Regular", "HelveticaNeue", "Helvetica"], px)
    }
}

fn glyph_of(f: &CTFont, ch: char) -> Option<u16> {
    let mut units = [0u16; 2];
    let Ok(n) = isize::try_from(ch.encode_utf16(&mut units).len()) else {
        return None;
    };
    let mut glyphs = [0u16; 2];
    // SAFETY: both buffers hold two UTF-16/glyph slots; at most `n <= 2` are read/written.
    let found = unsafe {
        f.glyphs_for_characters(
            NonNull::from(&mut units).cast(),
            NonNull::from(&mut glyphs).cast(),
            n,
        )
    };
    glyphs.first().copied().filter(|&g| found && g != 0)
}

fn advance_of(f: &CTFont, g: u16) -> f64 {
    let mut gg = g;
    let mut adv = CGSize { width: 0.0, height: 0.0 };
    // SAFETY: single glyph and single advance output pointer on a live `CTFont`.
    unsafe {
        f.advances_for_glyphs(
            CTFontOrientation::Default,
            NonNull::from(&mut gg),
            &mut adv,
            1,
        );
    }
    adv.width.max(1.0).min(f64::from(count_f32(ATLAS)))
}

fn measure_face_metrics(f: &CTFont, mono_cell_h: usize, mono_baseline: f64) -> FaceMetrics {
    // SAFETY: plain metric getters on a live `CTFont`.
    let (ascent, descent, leading) = unsafe { (f.ascent(), f.descent(), f.leading()) };
    let h = pixel_count((ascent + descent + leading).ceil().max(1.0)).min(ATLAS);
    let baseline = (ascent + leading / 2.0).round();
    let space_adv = glyph_of(f, ' ')
        .map(|g| finite_f32(advance_of(f, g)))
        .unwrap_or(count_f32(h) * 0.25);
    // Align proportional UI text optically onto the primary monospace cell's vertical baseline.
    let y_nudge_px = finite_f32(mono_baseline - baseline);
    let _ = mono_cell_h;
    FaceMetrics { h, baseline, space_adv, y_nudge_px }
}

impl Fonts {
    fn new(points: f64, scale: f64) -> Fonts {
        // Keep invalid sizes out of CoreText. Larger glyphs cannot fit the atlas.
        let atlas_px = f64::from(count_f32(ATLAS));
        let px = (points * scale).max(f64::MIN_POSITIVE).min(atlas_px);
        let mono = [
            pick_font(
                &[
                    "BerkeleyMono-Regular",
                    "FiraCodeNFM-Reg",
                    "FiraCode-Regular",
                    "Lilex-Regular",
                    "JetBrainsMono-Regular",
                    "Iosevka",
                    "SFMono-Regular",
                    "Menlo-Regular",
                ],
                px,
            ),
            pick_font(
                &[
                    "BerkeleyMono-Bold",
                    "FiraCodeNFM-Bold",
                    "FiraCode-Bold",
                    "Lilex-Bold",
                    "JetBrainsMono-Bold",
                    "Iosevka-Bold",
                    "SFMono-Bold",
                    "Menlo-Bold",
                ],
                px,
            ),
            pick_font(
                &[
                    "BerkeleyMono-Oblique",
                    "FiraCodeNFM-Reg",
                    "Lilex-Regular",
                    "JetBrainsMono-Italic",
                    "Iosevka-Italic",
                    "SFMono-RegularItalic",
                    "Menlo-Italic",
                ],
                px,
            ),
            pick_font(
                &[
                    "BerkeleyMono-Bold-Oblique",
                    "FiraCodeNFM-Bold",
                    "Lilex-Bold",
                    "JetBrainsMono-BoldItalic",
                    "Iosevka-BoldItalic",
                    "SFMono-BoldItalic",
                    "Menlo-BoldItalic",
                ],
                px,
            ),
        ];
        let [f, bold_font, ..] = &mono;
        // SAFETY: plain metric getters on a live `CTFont`.
        let (ascent, descent, leading) = unsafe { (f.ascent(), f.descent(), f.leading()) };
        let g = glyph_of(f, 'M').unwrap_or(0);
        let cell_w = pixel_count(advance_of(f, g).round().max(1.0));
        let cell_h = pixel_count((ascent + descent + leading).ceil().max(1.0)).min(ATLAS);
        let baseline = (ascent + leading / 2.0).round();
        let metrics = Metrics { cell_w, cell_h, baseline };

        // Compact `0.84×` monospace of the exact same primary font family for scrollback table
        // headers, badges, and metadata pills (keeps the scrollback canvas 100% unified monospace!).
        let mono_small_px = px * 0.84;
        // SAFETY: `post_script_name` is a plain getter on a live, retained `CTFont`.
        let mono_small_reg_name = unsafe { f.post_script_name() }.to_string();
        // SAFETY: `post_script_name` is a plain getter on a live, retained `CTFont`.
        let mono_small_bold_name = unsafe { bold_font.post_script_name() }.to_string();
        let mono_small = [
            pick_font(&[mono_small_reg_name.as_str(), "SFMono-Regular", "Menlo-Regular"], mono_small_px),
            pick_font(&[mono_small_bold_name.as_str(), "SFMono-Bold", "Menlo-Bold"], mono_small_px),
        ];
        let [small_regular, _] = &mono_small;
        let mono_small_m = measure_face_metrics(small_regular, cell_h, baseline);
        let mono_small_cell_w = glyph_of(small_regular, 'M')
            .map(|gm| pixel_count(advance_of(small_regular, gm).round().max(1.0)))
            .unwrap_or_else(|| pixel_count((f64::from(count_f32(cell_w)) * 0.84).round().max(1.0)));

        // Native Apple SF Pro faces strictly for floating overlays, popovers, & window chrome!
        let ui = [pick_ui_font(px * 0.94, false), pick_ui_font(px * 0.94, true)];
        let ui_small = [pick_ui_font(px * 0.84, false), pick_ui_font(px * 0.84, true)];
        let heading = pick_ui_font(px * 1.18, true);
        // Fixed native macOS 12pt SF Pro for titlebar tabs & pane headers (never overflows on Cmd+ zoom!).
        let chrome_px = (12.0 * scale).max(f64::MIN_POSITIVE).min(atlas_px);
        let chrome = [pick_ui_font(chrome_px, false), pick_ui_font(chrome_px, true)];

        let [regular, bold] = &ui;
        let [small_ui, _] = &ui_small;
        let [chrome_regular, _] = &chrome;
        let ui_m = measure_face_metrics(regular, cell_h, baseline);
        let ui_small_m = measure_face_metrics(small_ui, cell_h, baseline);
        let heading_m = FaceMetrics {
            y_nudge_px: 0.0,
            ..measure_face_metrics(&heading, cell_h, baseline)
        };
        let chrome_m = FaceMetrics {
            y_nudge_px: 0.0,
            ..measure_face_metrics(chrome_regular, cell_h, baseline)
        };

        let mut ui_adv_px = [0.0f32; 95];
        let mut ui_bold_adv_px = [0.0f32; 95];
        for (code, (advance, bold_advance)) in (32u8..=126).zip(ui_adv_px.iter_mut().zip(&mut ui_bold_adv_px)) {
            let ch = char::from(code);
            *advance = glyph_of(regular, ch)
                .map(|g| finite_f32(advance_of(regular, g)))
                .unwrap_or(ui_m.space_adv);
            *bold_advance = glyph_of(bold, ch)
                .map(|g| finite_f32(advance_of(bold, g)))
                .unwrap_or(*advance * 1.06);
        }
        let chrome_ratio = finite_f32(chrome_px / (px * 0.94).max(1.0));

        Fonts {
            mono,
            mono_small,
            ui,
            ui_small,
            heading,
            chrome,
            metrics,
            mono_small_m,
            mono_small_cell_w,
            ui_m,
            ui_small_m,
            heading_m,
            chrome_m,
            ui_adv_px,
            ui_bold_adv_px,
            chrome_ratio,
            slots: HashMap::new(),
            ligatures: HashMap::new(),
        }
    }

    /// Logical CSS-pixel cell metrics for the layout engine, carrying exact CoreText advances.
    fn cell_metrics(&self, scale: f64) -> CellMetrics {
        let inv_scale = 1.0 / finite_f32(scale).max(1.0);
        let ui_adv = self.ui_adv_px.map(|v| v * inv_scale);
        let ui_bold_adv = self.ui_bold_adv_px.map(|v| v * inv_scale);
        CellMetrics {
            cw: count_f32(self.metrics.cell_w) * inv_scale,
            ch: count_f32(self.metrics.cell_h) * inv_scale,
            ui_adv,
            ui_bold_adv,
            chrome_ratio: self.chrome_ratio,
        }
    }

    /// Look up or CoreText-shape a 2..=4 char ASCII operator ligature (`->`, `-->`, `=>`, `!=`,
    /// `|>`, etc.). Returns `None` if the active mono font does not substitute a ligature glyph.
    fn ligature_slot(&mut self, atlas: &mut GlyphAtlas, style: u8, seq: &[u8]) -> Option<Slot> {
        if seq.len() < 2 || seq.len() > 4 {
            return None;
        }
        let mut arr = [0u8; 4];
        arr.get_mut(..seq.len())?.copy_from_slice(seq);
        let Ok(len) = u8::try_from(seq.len()) else {
            return None;
        };
        let key = LigatureKey { style, len, bytes: arr };
        if let Some(&cached) = self.ligatures.get(&key) {
            return cached;
        }
        let rastered = self.raster_ligature(atlas, style, seq);
        if atlas.cache_slot(rastered) {
            self.ligatures.insert(key, rastered);
        }
        rastered
    }

    fn raster_ligature(&mut self, atlas: &mut GlyphAtlas, style: u8, seq: &[u8]) -> Option<Slot> {
        let text = core::str::from_utf8(seq).ok()?;
        let font = self.mono.get(usize::from(style) & 3)?;

        let mut plain_gids = [0u16; 4];
        let plain_gids = plain_gids.get_mut(..seq.len())?;
        for (gid, &b) in plain_gids.iter_mut().zip(seq) {
            *gid = glyph_of(font, char::from(b))?;
        }

        let w = self.metrics.cell_w.checked_mul(seq.len())?;
        let h = self.metrics.cell_h;
        if w > ATLAS || h > ATLAS {
            return None;
        }
        let buf = crate::image_atlas::shape_and_raster_ligature_alpha(
            font,
            text,
            plain_gids,
            w,
            h,
            self.metrics.baseline,
        )?;

        let (x, y) = atlas.reserve(w, h)?;
        let slot = Slot { x, y, w, h, advance: count_f32(w), x_off: 0.0 };
        atlas.take(slot);
        atlas.pending.push((slot, buf));
        Some(slot)
    }

    /// Look up or rasterize `ch` in the given face & style; `None` for whitespace or a full atlas.
    fn slot(&mut self, atlas: &mut GlyphAtlas, key: Key) -> Option<Slot> {
        if let Some(s) = self.slots.get(&key) {
            return *s;
        }
        let s = self.raster(atlas, key);
        if atlas.cache_slot(s) {
            self.slots.insert(key, s);
        }
        s
    }

    /// Append the GPU [`GlyphInst`] quads of the visible [`TextRun`]s drawn in font set `set`,
    /// culling offscreen runs outside `[0, viewport_h]` so tall rendered documents scroll at
    /// locked 120fps.
    fn rasterize_runs(
        &mut self,
        atlas: &mut GlyphAtlas,
        runs: &[TextRun],
        set: FontSetId,
        scale: f64,
        viewport_h: f32,
        glyphs: &mut Vec<GlyphInst>,
    ) {
        let inv_atlas = 1.0 / count_f32(ATLAS);
        let inv_scale = 1.0 / finite_f32(scale).max(1.0);
        let cw = count_f32(self.metrics.cell_w) * inv_scale;
        let ch = count_f32(self.metrics.cell_h) * inv_scale;

        for run in runs {
            if run.font != set || run.y + ch * 1.6 < 0.0 || run.y > viewport_h + ch {
                continue;
            }
            let mut x = run.x;
            let (space_adv, y_nudge) = match run.face {
                TextFace::Mono => (cw, 0.0),
                TextFace::MonoSmall => (
                    count_f32(self.mono_small_cell_w) * inv_scale,
                    self.mono_small_m.y_nudge_px * inv_scale,
                ),
                TextFace::Ui => (self.ui_m.space_adv * inv_scale, self.ui_m.y_nudge_px * inv_scale),
                TextFace::UiSmall => (
                    self.ui_small_m.space_adv * inv_scale,
                    self.ui_small_m.y_nudge_px * inv_scale,
                ),
                TextFace::Heading => (
                    self.heading_m.space_adv * inv_scale,
                    self.heading_m.y_nudge_px * inv_scale,
                ),
                TextFace::Chrome => (
                    self.chrome_m.space_adv * inv_scale,
                    self.chrome_m.y_nudge_px * inv_scale,
                ),
            };
            let y = run.y + y_nudge;

            let mono = run.face == TextFace::Mono;
            let style = u8::from(run.bold) | (u8::from(run.italic) << 1);
            let mut remaining = run.text.as_str();
            while let Some(ch) = remaining.chars().next() {
                let bytes = remaining.as_bytes();
                let Some(tail) = remaining.get(ch.len_utf8()..) else { break };
                remaining = tail;
                if ch == ' ' || ch == '\t' {
                    x += space_adv;
                    continue;
                }
                if ch < ' ' {
                    continue;
                }

                // Match the longest available mono operator ligature. All consumed bytes
                // are ASCII, so skipping the suffix always lands on a UTF-8 boundary.
                let mut slot = None;
                if mono && bytes.first().copied().is_some_and(is_ligature_op) {
                    let end = bytes.iter().take(4).take_while(|&&b| is_ligature_op(b)).count();
                    for len in (2..=end).rev() {
                        let Some(seq) = bytes.get(..len) else { break };
                        let Some(rest) = remaining.get(len - 1..) else { break };
                        slot = self.ligature_slot(atlas, style, seq);
                        if slot.is_some() {
                            remaining = rest;
                            break;
                        }
                    }
                }
                let wide = mono && is_wide_char(ch);
                if slot.is_none() {
                    let key = Key { ch, face: run.face, bold: run.bold, italic: run.italic, wide };
                    slot = self.slot(atlas, key);
                }
                if let Some(s) = slot {
                    let gw = count_f32(s.w) * inv_scale;
                    let gh = count_f32(s.h) * inv_scale;
                    let draw_x = x + s.x_off * inv_scale;
                    glyphs.push(GlyphInst {
                        rect: [draw_x, y, draw_x + gw, y + gh],
                        uv: [
                            count_f32(s.x) * inv_atlas,
                            count_f32(s.y) * inv_atlas,
                            count_f32(s.x + s.w) * inv_atlas,
                            count_f32(s.y + s.h) * inv_atlas,
                        ],
                        color: run.color,
                        clip_info: [run.clip_id, 0, 0, 0],
                    });
                    if glyphs.len() >= MAX_GLYPHS_PER_LAYER {
                        return;
                    }
                    x += s.advance * inv_scale;
                } else {
                    x += if wide { cw * 2.0 } else { space_adv };
                }
            }
        }
    }

    fn raster(&mut self, atlas: &mut GlyphAtlas, key: Key) -> Option<Slot> {
        let (base_font, h, baseline) = match key.face {
            TextFace::Mono => {
                let f = self.mono.get(usize::from(key.bold) | (usize::from(key.italic) << 1))?;
                (f.clone(), self.metrics.cell_h, self.metrics.baseline)
            }
            TextFace::MonoSmall => (
                self.mono_small.get(usize::from(key.bold))?.clone(),
                self.mono_small_m.h,
                self.mono_small_m.baseline,
            ),
            TextFace::Ui => (
                self.ui.get(usize::from(key.bold))?.clone(),
                self.ui_m.h,
                self.ui_m.baseline,
            ),
            TextFace::UiSmall => (
                self.ui_small.get(usize::from(key.bold))?.clone(),
                self.ui_small_m.h,
                self.ui_small_m.baseline,
            ),
            TextFace::Heading => (self.heading.clone(), self.heading_m.h, self.heading_m.baseline),
            TextFace::Chrome => (
                self.chrome.get(usize::from(key.bold))?.clone(),
                self.chrome_m.h,
                self.chrome_m.baseline,
            ),
        };

        let (font, glyph) = match glyph_of(&base_font, key.ch) {
            Some(g) => (base_font, g),
            None => {
                let s = CFString::from_str(key.ch.encode_utf8(&mut [0; 4]));
                // SAFETY: live `CTFont` and a valid UTF-16 range inside `s`.
                let fb = unsafe {
                    base_font.for_string(&s, CFRange { location: 0, length: s.length() })
                };
                let g = glyph_of(&fb, key.ch)?;
                (fb, g)
            }
        };

        let (w, advance, pad_l) = if key.face == TextFace::Mono {
            let cw = if key.wide { self.metrics.cell_w.checked_mul(2)? } else { self.metrics.cell_w };
            (cw, count_f32(cw), 0.0f64)
        } else if key.face == TextFace::MonoSmall {
            let cw = if key.wide { self.mono_small_cell_w.checked_mul(2)? } else { self.mono_small_cell_w };
            (cw, count_f32(cw), 0.0f64)
        } else {
            let adv = advance_of(&font, glyph);
            // 2px horizontal pad on each side prevents italic/kerning overhang clipping in SF Pro!
            let pad = 2.0f64;
            let bw = pixel_count(adv.ceil()).checked_add(4)?.min(self.metrics.cell_w.checked_mul(4)?);
            (bw, finite_f32(adv), pad)
        };

        let (x, y) = atlas.reserve(w, h)?;

        let buf = crate::image_atlas::with_gray_bitmap(w, h, |ctx| {
            CGContext::set_should_antialias(Some(ctx), true);
            CGContext::set_allows_font_smoothing(Some(ctx), false);
            CGContext::set_gray_fill_color(Some(ctx), 1.0, 1.0);
            let mut g = glyph;
            // CoreGraphics origin is bottom-left; baseline sits `descent` above bottom.
            let mut at = CGPoint { x: pad_l, y: f64::from(count_f32(h)) - baseline };
            // SAFETY: one glyph and one point; `ctx` is a valid bitmap context.
            unsafe {
                font.draw_glyphs(NonNull::from(&mut g), NonNull::from(&mut at), 1, ctx);
            }
        })?;
        if buf.iter().all(|&a| a == 0) {
            return None;
        }
        let slot = Slot { x, y, w, h, advance, x_off: -finite_f32(pad_l) };
        atlas.take(slot);
        atlas.pending.push((slot, buf));
        Some(slot)
    }
}

/// Every font size on screen: the window's own set (sidebar, palette, popups outside a pane) and
/// one [`Fonts`] set per distinct pane text size, all packed into one shared glyph texture.
///
/// A set is made the first time its size is asked for. Rebuild the book (`FontBook::new`) when a
/// pane's size or the display scale changes, so sizes no pane uses any more give their texels back.
pub struct FontBook {
    scale: f64,
    /// `(points bits, set)`; index 0 is the window's set and a [`FontSetId`] is an index here.
    sets: Vec<(u64, Fonts)>,
    atlas: GlyphAtlas,
}

impl FontBook {
    /// A book for a display of backing `scale` whose window chrome is set in `window_points`.
    pub fn new(window_points: f64, scale: f64) -> Self {
        Self {
            scale,
            sets: vec![(window_points.to_bits(), Fonts::new(window_points, scale))],
            atlas: GlyphAtlas::new(),
        }
    }

    /// The id text runs carry to be drawn at `points`, making that size's set on first use.
    /// After all 256 ids are taken, new sizes render with the window's font.
    pub fn set_id(&mut self, points: f64) -> FontSetId {
        let bits = points.to_bits();
        for (id, (stored, _)) in (0u8..=u8::MAX).zip(&self.sets) {
            if *stored == bits {
                return FontSetId(id);
            }
        }
        let Ok(id) = u8::try_from(self.sets.len()) else {
            use std::io::Write;
            let _ = writeln!(std::io::stderr(), "blaze-shell: all font ids in use, using window font for {points}pt");
            return FontSetId::WINDOW;
        };
        self.sets.push((bits, Fonts::new(points, self.scale)));
        FontSetId(id)
    }

    /// Device-pixel monospace cell of text set at `points`.
    pub fn metrics(&mut self, points: f64) -> Metrics {
        let id = self.set_id(points);
        self.sets.get(usize::from(id.0)).map_or_else(
            || Fonts::new(points, self.scale).metrics,
            |(_, set)| set.metrics,
        )
    }

    /// Logical CSS-pixel cell metrics of text set at `points`, carrying exact CoreText advances.
    pub fn cell_metrics(&mut self, points: f64) -> CellMetrics {
        let id = self.set_id(points);
        self.sets.get(usize::from(id.0)).map_or_else(
            || Fonts::new(points, self.scale).cell_metrics(self.scale),
            |(_, set)| set.cell_metrics(self.scale),
        )
    }

    /// Convert visible [`TextRun`]s into GPU [`GlyphInst`] quads, each in the set its
    /// [`TextRun::font`] names. Stop at one million quads per layer.
    pub fn rasterize_runs(&mut self, runs: &[TextRun], viewport_h: f32) -> Vec<GlyphInst> {
        let mut glyphs = Vec::with_capacity(runs.len().min(256) * 12);
        for (id, (_, set)) in (0u8..=u8::MAX).zip(&mut self.sets) {
            set.rasterize_runs(
                &mut self.atlas,
                runs,
                FontSetId(id),
                self.scale,
                viewport_h,
                &mut glyphs,
            );
            if glyphs.len() >= MAX_GLYPHS_PER_LAYER {
                break;
            }
        }
        glyphs
    }

    /// Hand `upload` the texels rasterized since the last call, for the glyph texture.
    pub fn drain_pending_into(&mut self, mut upload: impl FnMut(Slot, &[u8])) {
        for (slot, texels) in self.atlas.pending.drain(..) {
            upload(slot, &texels);
        }
    }
}

fn is_wide_char(ch: char) -> bool {
    let cp = u32::from(ch);
    (0x1100..=0x115F).contains(&cp)
        || (0x2E80..=0xA4CF).contains(&cp)
        || (0xAC00..=0xD7A3).contains(&cp)
        || (0xF900..=0xFAFF).contains(&cp)
        || (0xFE10..=0xFE6F).contains(&cp)
        || (0xFF00..=0xFF60).contains(&cp)
        || (0x1F300..=0x1FAFF).contains(&cp)
}
