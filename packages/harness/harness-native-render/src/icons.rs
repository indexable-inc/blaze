//! Brand marks (icons/*.svg, Simple Icons, CC0: icons/SOURCE.txt) as Slug outlines: each SVG's path data is parsed at
//! load (M L H V C S Q T A Z, absolute and relative; arcs become cubics), packed by slug.rs into one curve buffer and one
//! band buffer that the glyph pipeline reads (gpu.rs), and drawn as an outline glyph (`GlyphInst.kind.w` 1), so a mark
//! is as crisp at every zoom as the curves are. A `ui.Icon` node (its `Mark {name}`) names one; app.rs places it.
//!
//! Sizing is optical, not by bounding box alone: a mark's scale is the geometric mean of the scale that gives its ink a
//! set spread (the root mean square distance of its covered area from its centroid) and the scale that gives its bounds
//! a set share of the box, capped so its bounds always fit; it is centred halfway between its bounds' centre and its
//! ink's centroid. A sparse starburst comes out a little smaller and a solid cube a little larger than equal bounds
//! would make them, which is what reads as one size beside the terminal glyph.
//!
//! A sans-IO core: [`Marks::new`] builds every mark into its owner's allocator (the renderer, which uploads the buffers,
//! and the painter, which places marks), with a scratch allocator for the parse.
use blaze_own::{Alloc, DropWith, cap, replace_linear};
use blaze_text::{Put, Show, Shown, Writes};

use crate::numeric::to_f32;
use crate::slug::{self, Contours, Outline, PathBuilder};
use crate::vector::{PathError, Scratch, Seg};

/// The vendored marks: name, then the SVG file (a 24 by 24 viewBox, as Simple Icons draws every mark).
const SOURCES: &[(&str, &str)] = &[
    ("claude", include_str!("../icons/claude.svg")),
    ("openai", include_str!("../icons/openai.svg")),
    ("cursor", include_str!("../icons/cursor.svg")),
    // Not a brand: the tree's disclosure chevron (an SF-like thin chevron.right, drawn here), turned open by its spring.
    ("chevron", include_str!("../icons/chevron.svg")),
];

/// The viewBox side every Simple Icons SVG uses.
const VIEW: f64 = 24.0;

/// The ink's spread (RMS radius) and the bounds' longer side as shares of the box's side, and the most of the side the
/// bounds may take.
const SPREAD: f32 = 0.27;
const FILL: f32 = 0.80;
const MAX_FILL: f32 = 0.84;

/// One mark as the buffers hold it, with its optical centre and spread (ems: the viewBox is one em, y up).
#[derive(Clone, Copy)]
pub struct Mark {
    pub bbox: [f32; 4],
    pub band: [f32; 4],
    pub gdata: [u32; 4],
    pub centroid: [f32; 2],
    pub spread: f32,
}

/// Why a vendored mark did not load: its name, and what was wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MarkError {
    pub name: &'static str,
    pub why: MarkWhy,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MarkWhy {
    /// The SVG has no `<path d="...">`.
    NoPath,
    /// Its path data does not read.
    Path(PathError),
    /// Its outline has no curves or no area.
    DrawsNothing,
}

impl Show for MarkError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("icons/").str(self.name).str(".svg");
        match self.why {
            MarkWhy::NoPath => out.str(" has no path"),
            MarkWhy::Path(e) => out.str(": ").show(&e),
            MarkWhy::DrawsNothing => out.str(" draws nothing"),
        };
    }
}

impl core::fmt::Display for MarkError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

/// Every vendored mark, parsed and packed: the buffers the glyph pipeline reads, and each mark's place in them.
pub struct Marks<'a> {
    alloc: Alloc<'a>,
    pub(crate) marks: cap::Vec<Mark>,
    pub(crate) curves: cap::Vec<[f32; 4]>,
    pub(crate) bands: cap::Vec<u32>,
}

impl Drop for Marks<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.marks, cap::Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.curves, cap::Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.bands, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> Marks<'a> {
    /// Every vendored mark, its buffers in `alloc`, parsed and packed in `scratch`.
    ///
    /// # Errors
    /// A vendored SVG that does not load, named ([`MarkError`]); the tests hold that none does.
    pub fn new(alloc: Alloc<'a>, scratch: Alloc<'_>) -> Result<Self, MarkError> {
        let mut out = Marks {
            alloc,
            marks: with alloc = alloc { cap::Vec::with_capacity(SOURCES.len()) },
            curves: cap::Vec::new(),
            bands: cap::Vec::new(),
        };
        for &(name, svg) in SOURCES {
            let fail = |why| MarkError { name, why };
            let d = path_data(svg).ok_or(fail(MarkWhy::NoPath))?;
            let contours = parse(d, scratch).map_err(|e| fail(MarkWhy::Path(e)))?;
            let o = Outline::new(contours, scratch).ok_or(fail(MarkWhy::DrawsNothing))?;
            let (centroid, spread) = ink(&o, scratch);
            let p = slug::pack_into(&o, &mut out.curves, &mut out.bands, alloc, scratch);
            if p.bbox == [0.0; 4] {
                return Err(fail(MarkWhy::DrawsNothing));
            }
            let mark = Mark { bbox: p.bbox, band: p.band, gdata: p.gdata, centroid, spread };
            with alloc = alloc { out.marks.push(mark); }
        }
        Ok(out)
    }

    /// The mark called `name`.
    #[must_use]
    pub fn mark(&self, name: &str) -> Option<&Mark> {
        SOURCES.iter().position(|(n, _)| *n == name).and_then(|i| self.marks.as_slice().get(i))
    }
}

/// Where `m` goes in the box `(x, y, side)` (points, y down): its ink box in points and in ems (top-left then
/// bottom-right, as `GlyphInst.uv` takes it).
pub fn place(m: &Mark, x: f32, y: f32, side: f32) -> ([f32; 4], [f32; 4]) {
    let [x0, y0, x1, y1] = m.bbox;
    let long = (x1 - x0).max(y1 - y0);
    let s = ((side * SPREAD / m.spread.max(1e-6)) * (side * FILL / long))
        .sqrt()
        .min(side * MAX_FILL / long);
    let [mx, my] = m.centroid;
    let (mid_x, mid_y) = (((x0 + x1) * 0.5 + mx) * 0.5, ((y0 + y1) * 0.5 + my) * 0.5);
    let (cx, cy) = (x + side * 0.5, y + side * 0.5);
    let rect = [cx + (x0 - mid_x) * s, cy - (y1 - mid_y) * s, (x1 - x0) * s, (y1 - y0) * s];
    (rect, [x0, y1, x1, y0])
}

/// The `d` of an SVG's first `<path>`.
fn path_data(svg: &str) -> Option<&str> {
    let (_, rest) = svg.split_once("<path")?;
    let (_, data) = rest.split_once(" d=\"")?;
    Some(data.split_once('"')?.0)
}

/// The covered area's centroid and RMS radius about it (ems), sampled on a grid over the bounds with the nonzero rule;
/// the edges are cut in `scratch`.
fn ink(o: &Outline<'_>, scratch: Alloc<'_>) -> ([f32; 2], f32) {
    const N: u16 = 128;
    let mut segs = Scratch::with_capacity(o.curves.len().min(4096) * 8, scratch);
    segs.extend_from_iter(o.curves.iter().flat_map(|q| (0u8..8).map(move |i| (q.at(f32::from(i) / 8.0), q.at(f32::from(i + 1) / 8.0)))));
    let [x0, y0, x1, y1] = o.bbox;
    let (dx, dy) = ((x1 - x0) / f32::from(N), (y1 - y0) / f32::from(N));
    // The covered cells' count, the sum of their centres and of their squares: the centroid and spread from sums alone.
    let (mut n, mut sx, mut sy, mut sq) = (0u32, 0.0f64, 0.0f64, 0.0f64);
    for j in 0..N {
        let py = y0 + (f32::from(j) + 0.5) * dy;
        for i in 0..N {
            let px = x0 + (f32::from(i) + 0.5) * dx;
            let mut wind = 0isize;
            for &([ax, ay], [bx, by]) in segs.iter() {
                if (ay <= py) != (by <= py) {
                    let t = (py - ay) / (by - ay);
                    if ax + t * (bx - ax) > px {
                        wind += if by > ay { 1 } else { -1 };
                    }
                }
            }
            if wind != 0 {
                n += 1;
                sx += f64::from(px);
                sy += f64::from(py);
                sq += f64::from(px) * f64::from(px) + f64::from(py) * f64::from(py);
            }
        }
    }
    let count = f64::from(n.max(1));
    let (cx, cy) = (sx / count, sy / count);
    let r2 = (sq / count - (cx * cx + cy * cy)).max(0.0);
    ([to_f32(cx), to_f32(cy)], to_f32(r2.sqrt()))
}

/// SVG path data `d` (viewBox units, y down) as closed contours of quadratics in ems (y up: the viewBox's foot is 0),
/// read by the one parser (vector.rs), all in `alloc`.
///
/// # Errors
/// The path data does not read ([`PathError`]).
pub fn parse<'a>(d: &str, alloc: Alloc<'a>) -> Result<Contours<'a>, PathError> {
    let mut pb = PathBuilder::new_in(alloc);
    let em = |[x, y]: [f64; 2]| [x / VIEW, (VIEW - y) / VIEW];
    crate::vector::read_segments(d, |s| {
        match s {
            Seg::Move(p) => pb.move_to(em(p)),
            Seg::Line(p) => pb.line_to(em(p)),
            Seg::Quad(c, p) => pb.quad_to(em(c), em(p)),
            Seg::Cubic(c1, c2, p) => pb.cubic_to(em(c1), em(c2), em(p)),
            Seg::Close => pb.close(),
        }
        Ok(())
    })?;
    Ok(pb.finish())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn area(d: &str) -> Result<f64, PathError> {
        Ok(parse(d, alloc())?.as_slice().iter().map(|c| slug::signed_area(c.as_slice())).sum::<f64>() * VIEW * VIEW)
    }

    #[test]
    fn path_data_parses_every_command_absolute_and_relative() -> Result<(), PathError> {
        // A 10 square, absolute (H V Z) and relative (h v z, packed numbers): same area either way.
        assert!((area("M2 2H12V12H2Z")?.abs() - 100.0).abs() < 1e-3);
        assert!((area("m2 2h10v10h-10z")?.abs() - 100.0).abs() < 1e-3);
        // Implicit lineto after a moveto, and numbers that run together ("-.5.5" is -0.5 then 0.5).
        assert!((area("M0 0 10 0 10 10 0 10z")?.abs() - 100.0).abs() < 1e-3);
        assert_eq!(parse("M1-.5.5 2z", alloc())?.as_slice().first().map(|row| row.len()), Some(2));
        // A circle of radius 5 from two half arcs (flags packed with no separators) comes out at pi r^2.
        let circle = area("M7 12a5 5 0 1 0 10 0a5 5 0 1 0-10 0z")?.abs();
        assert!((circle - core::f64::consts::PI * 25.0).abs() < 0.05, "{circle}");
        // S reflects the last cubic's control point; T the last quadratic's; both close up.
        assert!(parse("M0 0C1 2 3 2 4 0S7-2 8 0Q9 2 10 0T12 0Z", alloc()).is_ok());
        assert!(parse("M0 0X1 1", alloc()).is_err());
        Ok(())
    }

    #[test]
    fn every_vendored_mark_parses_and_packs() -> Result<(), MarkError> {
        assert_eq!(Marks::new(alloc(), alloc())?.marks.len(), SOURCES.len());
        Ok(())
    }
}
