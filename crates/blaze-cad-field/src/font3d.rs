//! Watertight 3D vector text ([`Graph::text3d`]): an embedded `#![no_std]` DIN/Hershey-inspired
//! single-stroke vector font covering `A`–`Z` (and lowercase mapped to uppercase), `0`–`9`, and
//! common technical punctuation.
//!
//! Every stroke segment is extruded as an exact flat-topped 2D stadium (`Profile::RoundedRect`
//! with semicircular endcaps of radius `stroke / 2`) or vertical cylinder for dots, then combined
//! in a balanced union (`Solid<Outside>`). Because every stroke shares exact semicircular endcaps
//! at corners and flat `z = ±depth/2` caps, embossed and engraved labels are 100% watertight and
//! 1-Lipschitz with zero gaps, zero pinches, and zero self-intersections.

#![blaze::sans_io]

use blaze_own::planted::Planted;
use blaze_units::{Angle, Length};

use crate::error::{CadError, NodeKind, Value, positive};
use crate::graph::{CylinderOpts, ExtrudeOpts, Graph, ProfileOpts, Solid};
use crate::level::{Exact, Outside};
use crate::placement::{Axis, Placement};
use crate::plant::CadPlant;
use crate::profile::Profile;

/// Nominal glyph cell height in font grid units (`y` in `0..=14`).
const GLYPH_H: f64 = 14.0;
/// Nominal glyph width in font grid units (`x` in `0..=10`).
const GLYPH_W: f64 = 10.0;

/// One stroke segment `((x0, y0), (x1, y1))` in `[0..=10] × [0..=14]` font grid units.
/// Equal endpoints denote a circular dot of diameter `stroke`.
type Stroke = ([u8; 2], [u8; 2]);

const G_A: &[Stroke] = &[([0, 0], [5, 14]), ([5, 14], [10, 0]), ([2, 5], [8, 5])];
const G_B: &[Stroke] = &[
    ([0, 0], [0, 14]),
    ([0, 14], [7, 14]),
    ([7, 14], [9, 12]),
    ([9, 12], [9, 9]),
    ([9, 9], [7, 7]),
    ([0, 7], [7, 7]),
    ([7, 7], [10, 5]),
    ([10, 5], [10, 2]),
    ([10, 2], [7, 0]),
    ([7, 0], [0, 0]),
];
const G_C: &[Stroke] = &[
    ([10, 12], [8, 14]),
    ([8, 14], [3, 14]),
    ([3, 14], [0, 11]),
    ([0, 11], [0, 3]),
    ([0, 3], [3, 0]),
    ([3, 0], [8, 0]),
    ([8, 0], [10, 2]),
];
const G_D: &[Stroke] = &[
    ([0, 0], [0, 14]),
    ([0, 14], [6, 14]),
    ([6, 14], [10, 10]),
    ([10, 10], [10, 4]),
    ([10, 4], [6, 0]),
    ([6, 0], [0, 0]),
];
const G_E: &[Stroke] = &[([0, 0], [0, 14]), ([0, 14], [10, 14]), ([0, 7], [8, 7]), ([0, 0], [10, 0])];
const G_F: &[Stroke] = &[([0, 0], [0, 14]), ([0, 14], [10, 14]), ([0, 7], [8, 7])];
const G_G: &[Stroke] = &[
    ([10, 12], [8, 14]),
    ([8, 14], [3, 14]),
    ([3, 14], [0, 11]),
    ([0, 11], [0, 3]),
    ([0, 3], [3, 0]),
    ([3, 0], [8, 0]),
    ([8, 0], [10, 2]),
    ([10, 2], [10, 6]),
    ([10, 6], [5, 6]),
];
const G_H: &[Stroke] = &[([0, 0], [0, 14]), ([10, 0], [10, 14]), ([0, 7], [10, 7])];
const G_I: &[Stroke] = &[([2, 14], [8, 14]), ([5, 0], [5, 14]), ([2, 0], [8, 0])];
const G_J: &[Stroke] = &[
    ([2, 14], [10, 14]),
    ([7, 14], [7, 3]),
    ([7, 3], [4, 0]),
    ([4, 0], [2, 0]),
    ([2, 0], [0, 2]),
];
const G_K: &[Stroke] = &[([0, 0], [0, 14]), ([10, 14], [0, 6]), ([3, 8], [10, 0])];
const G_L: &[Stroke] = &[([0, 14], [0, 0]), ([0, 0], [10, 0])];
const G_M: &[Stroke] = &[([0, 0], [0, 14]), ([0, 14], [5, 6]), ([5, 6], [10, 14]), ([10, 14], [10, 0])];
const G_N: &[Stroke] = &[([0, 0], [0, 14]), ([0, 14], [10, 0]), ([10, 0], [10, 14])];
const G_O: &[Stroke] = &[
    ([3, 14], [7, 14]),
    ([7, 14], [10, 11]),
    ([10, 11], [10, 3]),
    ([10, 3], [7, 0]),
    ([7, 0], [3, 0]),
    ([3, 0], [0, 3]),
    ([0, 3], [0, 11]),
    ([0, 11], [3, 14]),
];
const G_P: &[Stroke] = &[
    ([0, 0], [0, 14]),
    ([0, 14], [7, 14]),
    ([7, 14], [10, 11]),
    ([10, 11], [10, 9]),
    ([10, 9], [7, 7]),
    ([7, 7], [0, 7]),
];
const G_Q: &[Stroke] = &[
    ([3, 14], [7, 14]),
    ([7, 14], [10, 11]),
    ([10, 11], [10, 3]),
    ([10, 3], [7, 0]),
    ([7, 0], [3, 0]),
    ([3, 0], [0, 3]),
    ([0, 3], [0, 11]),
    ([0, 11], [3, 14]),
    ([6, 4], [10, 0]),
];
const G_R: &[Stroke] = &[
    ([0, 0], [0, 14]),
    ([0, 14], [7, 14]),
    ([7, 14], [10, 11]),
    ([10, 11], [10, 9]),
    ([10, 9], [7, 7]),
    ([7, 7], [0, 7]),
    ([5, 7], [10, 0]),
];
const G_S: &[Stroke] = &[
    ([10, 12], [8, 14]),
    ([8, 14], [2, 14]),
    ([2, 14], [0, 12]),
    ([0, 12], [0, 9]),
    ([0, 9], [2, 7]),
    ([2, 7], [8, 7]),
    ([8, 7], [10, 5]),
    ([10, 5], [10, 2]),
    ([10, 2], [8, 0]),
    ([8, 0], [2, 0]),
    ([2, 0], [0, 2]),
];
const G_T: &[Stroke] = &[([0, 14], [10, 14]), ([5, 0], [5, 14])];
const G_U: &[Stroke] = &[
    ([0, 14], [0, 3]),
    ([0, 3], [3, 0]),
    ([3, 0], [7, 0]),
    ([7, 0], [10, 3]),
    ([10, 3], [10, 14]),
];
const G_V: &[Stroke] = &[([0, 14], [5, 0]), ([5, 0], [10, 14])];
const G_W: &[Stroke] = &[([0, 14], [2, 0]), ([2, 0], [5, 7]), ([5, 7], [8, 0]), ([8, 0], [10, 14])];
const G_X: &[Stroke] = &[([0, 14], [10, 0]), ([0, 0], [10, 14])];
const G_Y: &[Stroke] = &[([0, 14], [5, 7]), ([10, 14], [5, 7]), ([5, 7], [5, 0])];
const G_Z: &[Stroke] = &[([0, 14], [10, 14]), ([10, 14], [0, 0]), ([0, 0], [10, 0])];

const G_0: &[Stroke] = &[
    ([3, 14], [7, 14]),
    ([7, 14], [10, 11]),
    ([10, 11], [10, 3]),
    ([10, 3], [7, 0]),
    ([7, 0], [3, 0]),
    ([3, 0], [0, 3]),
    ([0, 3], [0, 11]),
    ([0, 11], [3, 14]),
    ([1, 3], [9, 11]),
];
const G_1: &[Stroke] = &[([2, 11], [5, 14]), ([5, 14], [5, 0]), ([2, 0], [8, 0])];
const G_2: &[Stroke] = &[
    ([0, 11], [3, 14]),
    ([3, 14], [7, 14]),
    ([7, 14], [10, 11]),
    ([10, 11], [10, 9]),
    ([10, 9], [0, 0]),
    ([0, 0], [10, 0]),
];
const G_3: &[Stroke] = &[
    ([0, 12], [2, 14]),
    ([2, 14], [8, 14]),
    ([8, 14], [10, 12]),
    ([10, 12], [10, 9]),
    ([10, 9], [7, 7]),
    ([4, 7], [7, 7]),
    ([7, 7], [10, 5]),
    ([10, 5], [10, 2]),
    ([10, 2], [8, 0]),
    ([8, 0], [2, 0]),
    ([2, 0], [0, 2]),
];
const G_4: &[Stroke] = &[([7, 0], [7, 14]), ([7, 14], [0, 5]), ([0, 5], [10, 5])];
const G_5: &[Stroke] = &[
    ([10, 14], [0, 14]),
    ([0, 14], [0, 8]),
    ([0, 8], [7, 8]),
    ([7, 8], [10, 6]),
    ([10, 6], [10, 2]),
    ([10, 2], [7, 0]),
    ([7, 0], [2, 0]),
    ([2, 0], [0, 2]),
];
const G_6: &[Stroke] = &[
    ([9, 12], [7, 14]),
    ([7, 14], [3, 14]),
    ([3, 14], [0, 11]),
    ([0, 11], [0, 3]),
    ([0, 3], [3, 0]),
    ([3, 0], [7, 0]),
    ([7, 0], [10, 3]),
    ([10, 3], [10, 5]),
    ([10, 5], [7, 8]),
    ([7, 8], [0, 8]),
];
const G_7: &[Stroke] = &[([0, 14], [10, 14]), ([10, 14], [3, 0])];
const G_8: &[Stroke] = &[
    ([3, 14], [7, 14]),
    ([7, 14], [10, 12]),
    ([10, 12], [10, 9]),
    ([10, 9], [7, 7]),
    ([7, 7], [3, 7]),
    ([3, 7], [0, 9]),
    ([0, 9], [0, 12]),
    ([0, 12], [3, 14]),
    ([3, 7], [0, 5]),
    ([0, 5], [0, 2]),
    ([0, 2], [3, 0]),
    ([3, 0], [7, 0]),
    ([7, 0], [10, 2]),
    ([10, 2], [10, 5]),
    ([10, 5], [7, 7]),
];
const G_9: &[Stroke] = &[
    ([10, 6], [3, 6]),
    ([3, 6], [0, 9]),
    ([0, 9], [0, 11]),
    ([0, 11], [3, 14]),
    ([3, 14], [7, 14]),
    ([7, 14], [10, 11]),
    ([10, 11], [10, 3]),
    ([10, 3], [7, 0]),
    ([7, 0], [2, 0]),
    ([2, 0], [1, 1]),
];

const G_DASH: &[Stroke] = &[([1, 7], [9, 7])];
const G_UNDER: &[Stroke] = &[([0, 0], [10, 0])];
const G_DOT: &[Stroke] = &[([5, 1], [5, 1])];
const G_COMMA: &[Stroke] = &[([5, 2], [3, 0])];
const G_COLON: &[Stroke] = &[([5, 10], [5, 10]), ([5, 3], [5, 3])];
const G_SLASH: &[Stroke] = &[([1, 0], [9, 14])];
const G_PLUS: &[Stroke] = &[([1, 7], [9, 7]), ([5, 3], [5, 11])];
const G_EQ: &[Stroke] = &[([1, 9], [9, 9]), ([1, 5], [9, 5])];
const G_HASH: &[Stroke] = &[([3, 1], [3, 13]), ([7, 1], [7, 13]), ([0, 5], [10, 5]), ([0, 9], [10, 9])];
const G_LPAREN: &[Stroke] = &[([7, 14], [3, 10]), ([3, 10], [3, 4]), ([3, 4], [7, 0])];
const G_RPAREN: &[Stroke] = &[([3, 14], [7, 10]), ([7, 10], [7, 4]), ([7, 4], [3, 0])];
const G_BANG: &[Stroke] = &[([5, 14], [5, 5]), ([5, 1], [5, 1])];
const G_QUEST: &[Stroke] = &[
    ([1, 12], [3, 14]),
    ([3, 14], [7, 14]),
    ([7, 14], [9, 12]),
    ([9, 12], [9, 9]),
    ([9, 9], [5, 7]),
    ([5, 7], [5, 5]),
    ([5, 1], [5, 1]),
];
const G_STAR: &[Stroke] = &[([5, 3], [5, 11]), ([1, 5], [9, 9]), ([1, 9], [9, 5])];
const G_PERCENT: &[Stroke] = &[([1, 0], [9, 14]), ([2, 12], [2, 12]), ([8, 2], [8, 2])];
const G_APOS: &[Stroke] = &[([5, 14], [5, 10])];
const G_AMP: &[Stroke] = &[
    ([10, 0], [1, 10]),
    ([1, 10], [1, 12]),
    ([1, 12], [3, 14]),
    ([3, 14], [6, 14]),
    ([6, 14], [8, 12]),
    ([8, 12], [8, 10]),
    ([8, 10], [0, 4]),
    ([0, 4], [0, 2]),
    ([0, 2], [2, 0]),
    ([2, 0], [6, 0]),
    ([6, 0], [10, 5]),
];

fn glyph_strokes(ch: char) -> Option<&'static [Stroke]> {
    let c = if ch.is_ascii_lowercase() {
        ch.to_ascii_uppercase()
    } else {
        ch
    };
    match c {
        ' ' => Some(&[]),
        'A' => Some(G_A),
        'B' => Some(G_B),
        'C' => Some(G_C),
        'D' => Some(G_D),
        'E' => Some(G_E),
        'F' => Some(G_F),
        'G' => Some(G_G),
        'H' => Some(G_H),
        'I' => Some(G_I),
        'J' => Some(G_J),
        'K' => Some(G_K),
        'L' => Some(G_L),
        'M' => Some(G_M),
        'N' => Some(G_N),
        'O' => Some(G_O),
        'P' => Some(G_P),
        'Q' => Some(G_Q),
        'R' => Some(G_R),
        'S' => Some(G_S),
        'T' => Some(G_T),
        'U' => Some(G_U),
        'V' => Some(G_V),
        'W' => Some(G_W),
        'X' => Some(G_X),
        'Y' => Some(G_Y),
        'Z' => Some(G_Z),
        '0' => Some(G_0),
        '1' => Some(G_1),
        '2' => Some(G_2),
        '3' => Some(G_3),
        '4' => Some(G_4),
        '5' => Some(G_5),
        '6' => Some(G_6),
        '7' => Some(G_7),
        '8' => Some(G_8),
        '9' => Some(G_9),
        '-' => Some(G_DASH),
        '_' => Some(G_UNDER),
        '.' => Some(G_DOT),
        ',' => Some(G_COMMA),
        ':' => Some(G_COLON),
        '/' => Some(G_SLASH),
        '+' => Some(G_PLUS),
        '=' => Some(G_EQ),
        '#' => Some(G_HASH),
        '(' => Some(G_LPAREN),
        ')' => Some(G_RPAREN),
        '!' => Some(G_BANG),
        '?' => Some(G_QUEST),
        '*' => Some(G_STAR),
        '%' => Some(G_PERCENT),
        '\'' => Some(G_APOS),
        '&' => Some(G_AMP),
        _ => None,
    }
}

/// Options for [`Graph::text3d`] (rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct Text3dOpts<'t, 'n> {
    /// ASCII text (`A`–`Z`, `a`–`z`, `0`–`9`, spaces, and common technical punctuation).
    pub text: &'t str,
    /// Cap height of glyphs along `y` (`> 0`).
    pub height: Length,
    /// Extrusion thickness along `z` (`[-depth/2, +depth/2]`, `> 0`).
    pub depth: Length,
    /// Stroke width (defaults to `0.14 * height` when `None`).
    pub stroke: Option<Length> = None,
    /// Inter-character spacing as a fraction of glyph width (default `0.25`).
    pub letter_spacing: f64 = 0.25,
    /// Center the label around `x = 0, y = 0` when `true`, or start at `(0, 0)` when `false`.
    pub center: bool = true,
    /// Author's name for the node (never hashed).
    pub name: Option<&'n str> = None,
}

impl<'a, P: Planted<CadPlant>> Graph<'a, P> {
    /// Extrudes watertight 3D vector text along `z` (`[-depth/2, +depth/2]`), with rounded stroke
    /// endcaps so every corner joins cleanly and embossed/engraved labels are 100% watertight.
    ///
    /// Returns [`Solid<Outside>`] (exact outside, 1-Lipschitz everywhere).
    pub fn text3d(&mut self, o: Text3dOpts<'_, '_>) -> Result<Solid<Outside>, CadError> {
        let kind = NodeKind::Text3d;
        let bad = |arg, value, accepted| CadError::argument(kind, o.name, arg, value, accepted);
        positive(kind, o.name, "height", o.height)?;
        positive(kind, o.name, "depth", o.depth)?;
        if !(o.letter_spacing >= 0.0 && o.letter_spacing.is_finite() && o.letter_spacing <= 10.0) {
            return Err(bad(
                "letter_spacing",
                Value::Ratio(o.letter_spacing),
                "a finite ratio in [0, 10]",
            ));
        }

        let stroke_len = o.stroke.unwrap_or_else(|| Length::m(o.height.as_m() * 0.14));
        if stroke_len.as_nm() < 2 {
            return Err(bad("stroke", Value::Length(stroke_len), "at least 2 nm"));
        }
        let stroke_r = Length::nm(stroke_len.as_nm() / 2);

        // Validate every character and count total stroke solids.
        let mut char_count: u32 = 0;
        let mut stroke_count: usize = 0;
        for ch in o.text.chars() {
            let Some(strokes) = glyph_strokes(ch) else {
                return Err(bad(
                    "text",
                    Value::Count(u64::from(u32::from(ch))),
                    "ASCII A-Z, a-z, 0-9, space, or punctuation -_.,:/+=#()!?*%'&",
                ));
            };
            char_count = char_count.checked_add(1).ok_or_else(|| bad("text", Value::Count(u64::from(char_count) + 1), "at most u32::MAX glyphs"))?;
            stroke_count = stroke_count.checked_add(strokes.len()).ok_or_else(|| bad("text", Value::Count(u64::MAX), "addressable stroke count"))?;
        }
        if stroke_count == 0 {
            return Err(bad("text", Value::Count(0), "at least one non-space glyph"));
        }
        let Ok(stroke_u64) = u64::try_from(stroke_count) else {
            return Err(bad("text", Value::Count(u64::MAX), "at most u64::MAX strokes"));
        };
        if stroke_u64 > u64::from(self.limits().most_copies) {
            return Err(bad(
                "text",
                Value::Count(stroke_u64),
                "total glyph strokes within Limits::most_copies",
            ));
        }

        // Scale so stroke centerlines + half-stroke fit cleanly inside `o.height`.
        let h_m = o.height.as_m();
        let s_m = stroke_len.as_m();
        let inner_h = (h_m - s_m).max(h_m * 0.25);
        let unit = inner_h / GLYPH_H;
        let glyph_w_m = GLYPH_W * unit;
        let advance_m = glyph_w_m * (1.0 + o.letter_spacing);
        let total_w_m = if char_count > 0 {
            f64::from(char_count - 1) * advance_m + glyph_w_m + s_m
        } else {
            0.0
        };

        let x_offset = if o.center { -0.5 * total_w_m + 0.5 * s_m } else { 0.5 * s_m };
        let y_offset = if o.center { -0.5 * inner_h } else { 0.5 * s_m };

        if core::alloc::Layout::array::<Solid<Exact>>(stroke_count).is_err() {
            return Err(bad("text", Value::Count(stroke_u64), "addressable stroke array"));
        }
        let mut pieces = with alloc = self.alloc() { crate::work_vec::<Solid<Exact>>(stroke_count)? };
        let mut cursor_x = x_offset;

        for ch in o.text.chars() {
            let Some(strokes) = glyph_strokes(ch) else {
                return Err(bad("text", Value::Count(u64::from(u32::from(ch))), "a supported glyph"));
            };
            for &([ax, ay], [bx, by]) in strokes {
                let x0 = cursor_x + f64::from(ax) * unit;
                let y0 = y_offset + f64::from(ay) * unit;
                let x1 = cursor_x + f64::from(bx) * unit;
                let y1 = y_offset + f64::from(by) * unit;
                let dx = x1 - x0;
                let dy = y1 - y0;
                let seg_len = blaze_math::hypot(dx, dy);
                let mx = 0.5 * (x0 + x1);
                let my = 0.5 * (y0 + y1);
                if ![mx, my, seg_len + s_m].iter().all(|x| crate::placement::fits_grid(*x * 1e9)) {
                    return Err(bad("text", Value::Count(u64::from(char_count)), "glyph coordinates and widths within the nanometre grid"));
                }

                let piece = if seg_len <= 1e-9 {
                    let cyl = self.cylinder(CylinderOpts {
                        radius: stroke_r,
                        height: o.depth,
                        name: None,
                    })?;
                    self.place(cyl, Placement::shift(Length::m(mx), Length::m(my), Length::ZERO))?
                } else {
                    let total_seg_w = Length::m(seg_len + s_m);
                    let prof = self.profile(ProfileOpts {
                        profile: Profile::RoundedRect {
                            width: total_seg_w,
                            height: stroke_len,
                            radius: stroke_r,
                        },
                        name: None,
                    })?;
                    let bar = self.extrude(prof, ExtrudeOpts { height: o.depth, name: None })?;
                    let ang = Angle::radians(blaze_math::atan2(dy, dx));
                    let rot = Placement::rotation(Axis::Z, ang);
                    let shift = Placement::shift(Length::m(mx), Length::m(my), Length::ZERO);
                    self.place(bar, shift.then_after(&rot))?
                };
                with alloc = self.alloc() { pieces.try_push(piece).map_err(|err| err.why)? };
            }
            cursor_x += advance_m;
        }

        let solid = self.union_all(&pieces)?;
        Ok(solid)
    }
}
