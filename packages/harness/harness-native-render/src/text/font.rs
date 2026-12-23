//! The fonts text is set in, as the platform has them, and all den's typesetter asks of the platform: finding one by
//! name and falling back for what it lacks, its metrics and advances, the data the typesetter shapes from, and drawing
//! a glyph or an outline into coverage. CoreText and CoreGraphics on macOS (text/font_mac.rs); fontdb, skrifa and
//! tiny-skia on Linux (text/font_linux.rs, den:docs/linux.md). Everything above this (shaping, breaking, the atlas) is the
//! same on both.
use read_fonts::model::Source;

use crate::math::PathSeg;
use crate::numeric::{to_i32, to_u32};

pub use super::font_mac::Font;

/// A font at one size: what [`super::Fonts`] holds and registers by its PostScript name and size.
pub trait FontSource: Clone + Sized {
    /// The font whose PostScript name is `name` at `size`, if it is installed (never a substitute).
    fn named(name: &str, size: f32) -> Option<Self>;
    /// The regular face of the installed family `family` (Ghostty's font-family: "Berkeley Mono") at `size`, if any.
    fn family(family: &str, size: f32) -> Option<Self>;
    /// The system's UI font at `size`, its emphasized weight when `bold`: text's font when Inter is not installed.
    fn system(size: f32, bold: bool) -> Self;
    /// The system's fixed-pitch font at `size`: code's when Berkeley Mono is not installed.
    fn fixed(size: f32) -> Self;
    /// The font in the file `bytes` at `size`, if it loads.
    fn from_data(bytes: &[u8], size: f32) -> Option<Self>;
    /// This font's family at weight 500, if it has one.
    fn medium(&self, size: f32) -> Option<Self>;
    /// This font with tabular figures, so the digits of a column of numbers line up.
    fn tabular(&self, size: f32) -> Self;
    /// This font's family slanted (and bold when `bold`), if it has such a face.
    fn italic(&self, size: f32, bold: bool) -> Option<Self>;
    /// This font at `size` set on its variation axes at `axes` (tags and values: `wght` 600), if it has them all.
    fn varied(&self, size: f32, axes: &[(u32, f32)]) -> Option<Self>;
    /// The font that sets `text` (a grapheme cluster this one lacks a glyph for) in this one's stead.
    fn fallback(&self, text: &str) -> Self;

    fn post_script_name(&self) -> String;
    fn size(&self) -> f32;
    /// Ascent, descent, cap height and x-height, points.
    fn ascent(&self) -> f32;
    fn descent(&self) -> f32;
    fn cap_height(&self) -> f32;
    fn x_height(&self) -> f32;
    /// The underline's thickness, points (the `post` table's).
    fn underline_thickness(&self) -> f32;
    /// The glyph `ch` maps to, 0 when it has none.
    fn glyph(&self, ch: char) -> u16;
    /// `glyph`'s advance as the platform sets it at this size (with its tracking), points.
    fn advance(&self, glyph: u16) -> f64;

    /// The font data the typesetter reads (and the face index in it), at no particular variation.
    fn source(&self) -> Option<(Source, u32)>;
    /// The OpenType features it was made with (tabular figures), as tags and values.
    fn features(&self) -> Vec<(u32, u32)>;
    /// The variation axes it is set at away from their defaults, as tags and values.
    fn variations(&self) -> Vec<(u32, f32)>;

    /// `glyph`'s ink box in points from its origin, `[x, y, w, h]` (y up), empty when it draws nothing.
    fn bounds(&self, glyph: u16) -> [f64; 4];
    /// Whether its glyphs are colour bitmaps (an emoji font): drawn as they are, not tinted.
    fn colour(&self) -> bool;
    /// Draw a glyph at pixels per point, as coverage or premultiplied RGBA for colour fonts.
    fn draw(&self, glyph: u16, target: RasterTarget<'_>);
}

/// Top-first bitmap with bottom-left pixel (x0, y0) relative to the origin (y up).
/// Scale is pixels per source unit on each axis, offset is the origin in pixels.
pub struct RasterTarget<'a> {
    pub buf: &'a mut [u8],
    pub w: usize,
    pub h: usize,
    pub x0: i32,
    pub y0: i32,
    pub scale: [f64; 2],
    pub offset: [f64; 2],
}

pub use super::font_mac::fill_outline;

/// A glyph or outline drawn for the atlas: `w` by `h` premultiplied RGBA pixels (a plain glyph's coverage as white), its
/// left edge `left` pixels right of the origin and its top `top` pixels over the baseline; `colour` when it is drawn as
/// it is, not tinted (an emoji).
pub struct Bitmap {
    pub left: i32,
    pub top: i32,
    pub w: u32,
    pub h: u32,
    pub colour: bool,
    pub rgba: Vec<u8>,
}

impl Bitmap {
    pub(super) const EMPTY: Self = Self { left: 0, top: 0, w: 0, h: 0, colour: false, rgba: Vec::new() };

    /// Pad ink by a pixel on each side and reject invalid or unplaceable bounds before allocation.
    pub(super) fn raster(
        [left, bottom, right, top]: [f64; 4],
        scale: [f64; 2],
        offset: [f64; 2],
        limit: u32,
        colour: bool,
        draw: impl FnOnce(RasterTarget<'_>),
    ) -> Option<Self> {
        let x0 = left.floor() - 1.0;
        let y0 = bottom.floor() - 1.0;
        let x1 = right.ceil() + 1.0;
        let y1 = top.ceil() + 1.0;
        let range = f64::from(i32::MIN)..=f64::from(i32::MAX);
        let fits = 1.0..=f64::from(limit.min(crate::draw::ATLAS_SIZE));
        if !scale.iter().all(|s| s.is_finite() && *s > 0.0)
            || ![x0, y0, x1, y1].iter().all(|v| range.contains(v))
            || !fits.contains(&(x1 - x0)) || !fits.contains(&(y1 - y0))
        {
            return None;
        }
        let (w, h) = (to_u32(x1 - x0), to_u32(y1 - y0));
        let (x0, y0) = (to_i32(x0), to_i32(y0));
        let (Ok(width), Ok(height)) = (usize::try_from(w), usize::try_from(h)) else {
            return None;
        };
        let bytes = width.checked_mul(height)?.checked_mul(if colour { 4 } else { 1 })?;
        let mut buf = vec![0u8; bytes];
        draw(RasterTarget { buf: &mut buf, w: width, h: height, x0, y0, scale, offset });
        let rgba = if colour { buf } else { buf.iter().flat_map(|&c| [c; 4]).collect() };
        Some(Self { left: x0, top: to_i32(y1), w, h, colour, rgba })
    }
}

/// `glyph` of `font` at `scale` pixels to the point, `subx` of a pixel right of the pixel grid; empty when it draws
/// nothing.
pub fn raster_glyph(font: &Font, glyph: u16, scale: f32, subx: f64) -> Bitmap {
    let [bx, by, bw, bh] = font.bounds(glyph);
    if bw <= 0.0 || bh <= 0.0 {
        return Bitmap::EMPTY;
    }
    let colour = font.colour();
    let s = f64::from(scale);
    let bounds = [bx * s + subx, by * s, (bx + bw) * s + subx, (by + bh) * s];
    Bitmap::raster(bounds, [s; 2], [subx, 0.0], crate::draw::ATLAS_SIZE, colour, |target| {
        font.draw(glyph, target)
    }).unwrap_or(Bitmap::EMPTY)
}

/// A formula's outline (`segs`, in ems from its origin, y down) at `scale` pixels to the em, `subx` of a pixel right
/// of the grid, filled (each piece on its own, so overlaps do not cancel) or stroked `stroke` ems wide.
pub fn raster_outline(segs: &[PathSeg], fill: bool, stroke: f32, scale: f32, subx: f64) -> Bitmap {
    let (mut left, mut right) = (f32::MAX, f32::MIN);
    let (mut top, mut bottom) = (f32::MAX, f32::MIN);
    for s in segs {
        let (points, n) = match *s {
            PathSeg::Move(a) | PathSeg::Line(a) => ([a; 3], 1),
            PathSeg::Quad(a, b) => ([a, b, b], 2),
            PathSeg::Cubic(a, b, c) => ([a, b, c], 3),
            PathSeg::Close => ([[0.0; 2]; 3], 0),
        };
        for &[x, y] in points.iter().take(n) {
            left = left.min(x);
            right = right.max(x);
            top = top.min(y);
            bottom = bottom.max(y);
        }
    }
    if left > right {
        return Bitmap::EMPTY;
    }
    let reach = if fill { 0.0 } else { stroke * 0.5 };
    let s = f64::from(scale);
    // Formula y increases down, bitmap y increases up.
    let bounds = [
        f64::from(left - reach) * s + subx,
        -f64::from(bottom + reach) * s,
        f64::from(right + reach) * s + subx,
        -f64::from(top - reach) * s,
    ];
    Bitmap::raster(bounds, [s; 2], [subx, 0.0], crate::draw::ATLAS_SIZE, false, |target| {
        fill_outline(segs, fill, stroke, target)
    }).unwrap_or(Bitmap::EMPTY)
}
