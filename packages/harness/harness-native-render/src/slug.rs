//! The Slug algorithm's CPU half: glyph outlines as quadratic Béziers in em space, and their packing into the curve and
//! band buffers `glyph_fs` reads. Slug is Eric Lengyel's (JCGT 2017, "GPU-Centered Font Rendering Directly from Glyph
//! Outlines"); the patent is dedicated to the public domain and the reference shaders
//! (https://github.com/EricLengyel/Slug) are MIT or Apache-2.0, copyright 2017 Eric Lengyel, credited in
//! `harness-native-shaders::harness`. Copied from den-native's slug.rs (github.com/andrewgazelka/den) without its CPU reference
//! shader. harness feeds it the brand marks' SVG paths (icons.rs walks them into a [`PathBuilder`]).
//!
//! A sans-IO core over the caller's allocator. The same concept, in den's same buffer layout, is blaze-ui's slug.rs;
//! the two differ in how many bands a glyph is cut into (here the count that keeps the longest list short, chosen per
//! axis; there one count from the curve count) and in how a point is narrowed to `f32`. Their one home is to be a
//! small slug crate both call.
use blaze_own::{Alloc, cap::Vec, replace_linear};
use crate::vector::Scratch;
use crate::numeric::{to_f32, to_f64, to_usize};

/// Largest distance, in ems, a cubic's quadratic replacements may stray from it at the same parameter.
pub const TOLERANCE: f64 = 1.0 / 1024.0;
/// Most bands a glyph is cut into along either axis.
pub const MAX_BANDS: usize = 16;
/// Bands overlap by this much (ems) so a curve on a seam is in both.
pub const BAND_EPS: f32 = 1.0 / 1024.0;
/// Uints a band takes in the band buffer's header: its curve count, then where its list starts (from the glyph's start).
pub const BAND_HEADER: u32 = 2;
/// `float4`s a curve takes in the curve buffer: (p1, p2) then (p3, unused).
pub const CURVE_SLOTS: u32 = 2;
/// Most quadratics one cubic is cut into ([`cubic_quads`]).
pub const MAX_CUBIC_PIECES: usize = 64;

/// A quadratic Bézier in em space (y up): control points p1, p2, p3. A straight line is {p1, p2, p2}.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Quad(pub [[f32; 2]; 3]);

impl Quad {
    #[must_use]
    pub fn line(a: [f32; 2], b: [f32; 2]) -> Self {
        Self([a, b, b])
    }

    /// The control points' least and greatest coordinate on `axis` (0 x, 1 y): the curve lies between them.
    #[must_use]
    pub fn span(&self, axis: usize) -> (f32, f32) {
        let [a, b, c] = self.0.map(|p| p.get(axis).copied().unwrap_or(0.0));
        (a.min(b).min(c), a.max(b).max(c))
    }

    /// Every control point has the same coordinate on `axis`: a line along the other axis.
    #[must_use]
    pub fn flat(&self, axis: usize) -> bool {
        let [a, b, c] = self.0.map(|p| p.get(axis).copied());
        a == b && b == c
    }

    #[must_use]
    pub fn at(&self, t: f32) -> [f32; 2] {
        let s = 1.0 - t;
        let [[ax, ay], [bx, by], [cx, cy]] = self.0;
        [(ax, bx, cx), (ay, by, cy)].map(|(a, b, c)| s * s * a + 2.0 * s * t * b + t * t * c)
    }

    /// The curve's own bounds (x0, y0, x1, y1): the extremes inside the span, not the control polygon's.
    #[must_use]
    pub fn bounds(&self) -> [f32; 4] {
        let [[ax, ay], [bx, by], [cx, cy]] = self.0;
        let [(x0, x1), (y0, y1)] = [(ax, bx, cx), (ay, by, cy)].map(|(a, b, c)| {
            let (mut lo, mut hi) = (a.min(c), a.max(c));
            let denom = a - 2.0 * b + c;
            if denom != 0.0 {
                let t = (a - b) / denom;
                if t > 0.0 && t < 1.0 {
                    let s = 1.0 - t;
                    let v = s * s * a + 2.0 * s * t * b + t * t * c;
                    lo = lo.min(v);
                    hi = hi.max(v);
                }
            }
            (lo, hi)
        });
        [x0, y0, x1, y1]
    }

    fn is_point(&self) -> bool {
        let [a, b, c] = self.0;
        a == b && b == c
    }

    fn reversed(&self) -> Self {
        let [a, b, c] = self.0;
        Self([c, b, a])
    }
}

/// Twice the signed area a contour of quadratics encloses, halved (positive when it runs counter-clockwise, y up).
/// Exact: a quadratic's part of the line integral is (2/3)(p1×p2 + p2×p3) + (1/3) p1×p3.
#[must_use]
pub fn signed_area(contour: &[Quad]) -> f64 {
    let cross = |[ax, ay]: [f32; 2], [bx, by]: [f32; 2]| {
        f64::from(ax) * f64::from(by) - f64::from(ay) * f64::from(bx)
    };
    contour
        .iter()
        .map(|q| {
            let [a, b, c] = q.0;
            (2.0 / 3.0) * (cross(a, b) + cross(b, c)) + cross(a, c) / 3.0
        })
        .sum::<f64>()
        * 0.5
}

/// The quadratics standing for the cubic `c` (end to end, in order), each within `tol` of it at the same parameter,
/// given to `each` (at most [`MAX_CUBIC_PIECES`]).
///
/// One quadratic with control point (3(c1 + c2) - (c0 + c3)) / 4 stays within sqrt(3)/36 |c3 - 3 c2 + 3 c1 - c0| of
/// the cubic (the cubic's t³ term); cutting the parameter range into n equal pieces divides that by n³.
pub fn cubic_quads(c: [[f64; 2]; 4], tol: f64, mut each: impl FnMut([[f64; 2]; 3])) {
    let [[ax, ay], [bx, by], [cx, cy], [dx, dy]] = c;
    let [dx, dy] = [(ax, bx, cx, dx), (ay, by, cy, dy)].map(|(a, b, c, d)| d - 3.0 * c + 3.0 * b - a);
    let err = 3f64.sqrt() / 36.0 * dx.hypot(dy);
    let n = to_usize((err / tol).cbrt().ceil()).clamp(1, MAX_CUBIC_PIECES);
    // De Casteljau: the cubic cut at `t` into its two halves.
    let split = |[a, b, c, d]: [[f64; 2]; 4], t: f64| {
        let lerp = |[ax, ay]: [f64; 2], [bx, by]: [f64; 2]| [ax + (bx - ax) * t, ay + (by - ay) * t];
        let (ab, bc, cd) = (lerp(a, b), lerp(b, c), lerp(c, d));
        let (abc, bcd) = (lerp(ab, bc), lerp(bc, cd));
        let mid = lerp(abc, bcd);
        ([a, ab, abc, mid], [mid, bcd, cd, d])
    };
    // Each cut computed twice differs in the last bit: the next piece starts exactly where the last ended.
    let mut last_end: Option<[f64; 2]> = None;
    for i in 0..n {
        let (t0, t1) = (to_f64(i) / to_f64(n), to_f64(i + 1) / to_f64(n));
        let rest = if i == 0 { c } else { split(c, t0).1 };
        let piece = if i + 1 == n { rest } else { split(rest, (t1 - t0) / (1.0 - t0)).0 };
        let [[ax, ay], [bx, by], [cx, cy], [dx, dy]] = piece;
        let q = [(ax, bx, cx, dx), (ay, by, cy, dy)].map(|(a, b, c, d)| (3.0 * (b + c) - (a + d)) * 0.25);
        let start = last_end.unwrap_or([ax, ay]);
        last_end = Some([dx, dy]);
        each([start, q, [dx, dy]]);
    }
}

/// Nested lists share a single grant. Releasing the outer buffer alone would leak the inner lists.
pub struct Rows<'a, T> {
    alloc: Alloc<'a>,
    lists: Vec<Vec<T>>,
}

impl<'a, T> Rows<'a, T> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self { alloc, lists: Vec::new() }
    }

    pub fn as_slice(&self) -> &[Vec<T>] {
        self.lists.as_slice()
    }
}

impl<T> Drop for Rows<'_, T> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.lists, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

pub type Contours<'a> = Rows<'a, Quad>;

/// Contours of quadratics from path elements, in the builder's allocator: lines become {p1, p2, p2}, cubics split by
/// [`cubic_quads`], and every contour closes (a closing line when its last point is not its first).
pub struct PathBuilder<'a> {
    done: Contours<'a>,
    cur: Scratch<'a, Quad>,
    start: [f64; 2],
    at: [f64; 2],
}

fn narrow(p: [f64; 2]) -> [f32; 2] {
    p.map(to_f32)
}

impl<'a> PathBuilder<'a> {
    /// No contours yet; what it builds is in `alloc`.
    #[must_use]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        PathBuilder { done: Rows::new(alloc), cur: Scratch::new(alloc), start: [0.0; 2], at: [0.0; 2] }
    }

    pub fn move_to(&mut self, p: [f64; 2]) {
        self.close();
        self.start = p;
        self.at = p;
    }

    pub fn line_to(&mut self, p: [f64; 2]) {
        if p != self.at {
            self.cur.push(Quad::line(narrow(self.at), narrow(p)));
            self.at = p;
        }
    }

    pub fn quad_to(&mut self, c: [f64; 2], p: [f64; 2]) {
        self.cur.push(Quad([narrow(self.at), narrow(c), narrow(p)]));
        self.at = p;
    }

    pub fn cubic_to(&mut self, c1: [f64; 2], c2: [f64; 2], p: [f64; 2]) {
        let cur = &mut self.cur;
        cubic_quads([self.at, c1, c2, p], TOLERANCE, |q| cur.push(Quad(q.map(narrow))));
        self.at = p;
    }

    pub fn close(&mut self) {
        if !self.cur.is_empty() {
            self.line_to(self.start);
            with alloc = self.done.alloc {
                self.done.lists.reserve(1);
                self.done.lists.push(self.cur.take());
            }
        }
        self.at = self.start;
    }

    #[must_use]
    pub fn finish(mut self) -> Contours<'a> {
        self.close();
        self.done
    }
}

/// A glyph's curves in em space, wound counter-clockwise (y up) so ink is on the left of every edge: the shader's
/// emboldening relies on it.
#[derive(Clone, PartialEq)]
pub struct Outline<'a> {
    pub curves: Scratch<'a, Quad>,
    /// x0, y0, x1, y1: the curves' own bounds.
    pub bbox: [f32; 4],
}

impl<'a> Outline<'a> {
    /// The outline of `contours`, its curves in `alloc`; None when there is nothing to draw (no curves, or bounds with
    /// no area).
    #[must_use]
    pub fn new(mut contours: Contours<'_>, alloc: Alloc<'a>) -> Option<Self> {
        if contours.as_slice().iter().map(|c| signed_area(c.as_slice())).sum::<f64>() < 0.0 {
            for c in contours.lists.iter_mut() {
                c.reverse();
                for q in c.iter_mut() {
                    *q = q.reversed();
                }
            }
        }
        let mut curves = Scratch::new(alloc);
        curves.extend_from_iter(contours.as_slice().iter().flat_map(|c| c.iter().copied()).filter(|q| !q.is_point()));
        let bbox = curves
            .iter()
            .map(Quad::bounds)
            .reduce(|[x0, y0, x1, y1], [u0, v0, u1, v1]| [x0.min(u0), y0.min(v0), x1.max(u1), y1.max(v1)])?;
        let [x0, y0, x1, y1] = bbox;
        (x1 > x0 && y1 > y0).then_some(Self { curves, bbox })
    }
}

/// Where a glyph packed by [`pack_into`] is in the buffers and how its bands are cut.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Packed {
    pub bbox: [f32; 4],
    /// Band scale x, scale y, offset x, offset y: `floor(em * scale + offset)` is the band index.
    pub band: [f32; 4],
    /// Where its band header starts in the band buffer, its greatest vertical band index (cut along x), its greatest
    /// horizontal one (cut along y), 0: `GlyphInst.gdata`.
    pub gdata: [u32; 4],
}

/// The curves (by index) whose span on `axis` meets each of `n` equal bands over `lo..hi`, a band's list sorted by the
/// curves' greatest coordinate on the other axis, descending. A curve flat on `axis` (parallel to the ray) is in none.
fn assign<'s>(curves: &[Quad], axis: usize, n: usize, lo: f32, hi: f32, scratch: Alloc<'s>) -> Rows<'s, u32> {
    let thick = (hi - lo) / to_f32(n);
    let other = 1 - axis;
    let mut bands = Rows::new(scratch);
    with alloc = scratch {
        bands.lists.reserve_exact(n);
        for _ in 0..n {
            bands.lists.push(Vec::new());
        }
    }
    for (k, q) in (0u32..).zip(curves.iter()).filter(|(_, q)| !q.flat(axis)) {
        let (cl, ch) = q.span(axis);
        for (b, list) in bands.lists.iter_mut().enumerate() {
            let (bl, bh) = (lo + thick * to_f32(b), lo + thick * to_f32(b + 1));
            if ch >= bl - BAND_EPS && cl <= bh + BAND_EPS {
                with alloc = scratch { list.push(k); }
            }
        }
    }
    let extent = |index: u32| match usize::try_from(index) {
        Ok(i) => curves.get(i).map_or(f32::NEG_INFINITY, |q| q.span(other).1),
        Err(_) => f32::NEG_INFINITY,
    };
    for list in bands.lists.iter_mut() {
        list.sort_by(|&a, &b| extent(b).total_cmp(&extent(a)).then(a.cmp(&b)));
    }
    bands
}

/// The band count (up to [`MAX_BANDS`]) that keeps the longest list short, a few more bands costing less than a curve.
fn bands_along<'s>(curves: &[Quad], axis: usize, lo: f32, hi: f32, scratch: Alloc<'s>) -> Rows<'s, u32> {
    let cost = |b: &Rows<'s, u32>| b.as_slice().iter().map(|l| l.len()).max().unwrap_or(0) * 8 + b.as_slice().len();
    let mut best = assign(curves, axis, 1, lo, hi, scratch);
    for n in 2..=MAX_BANDS {
        let next = assign(curves, axis, n, lo, hi, scratch);
        if cost(&next) < cost(&best) {
            best = next;
        }
    }
    best
}

/// `o` appended to the curve buffer `curves` and the band buffer `bands` (its band lists' curve indices count from the
/// curve buffer's start); the band lists are worked out in `scratch`. If either buffer would exceed the
/// shader's 32-bit address space, leave both untouched and return empty bounds.
pub(crate) fn pack_into(
    o: &Outline<'_>,
    curves: &mut Vec<[f32; 4]>,
    bands: &mut Vec<u32>,
    output: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Packed {
    let [x0, y0, x1, y1] = o.bbox;
    let empty = Packed { bbox: [0.0; 4], band: [0.0; 4], gdata: [0; 4] };
    let (Ok(curve_base), Ok(count), Ok(band_base)) =
        (u32::try_from(curves.len()), u32::try_from(o.curves.len()), u32::try_from(bands.len()))
    else { return empty };
    if count > (u32::MAX - curve_base) / CURVE_SLOTS {
        return empty;
    }
    let horizontal = bands_along(o.curves.as_slice(), 1, y0, y1, scratch);
    let vertical = bands_along(o.curves.as_slice(), 0, x0, x1, scratch);
    let (horizontal, vertical) = (horizontal.as_slice(), vertical.as_slice());
    let (Ok(nh), Ok(nv)) = (u32::try_from(horizontal.len()), u32::try_from(vertical.len())) else { return empty };
    let lists = horizontal.iter().chain(vertical.iter());
    // Emit the complete header before the indices, rolling back on an unrepresentable offset.
    let start = bands.len();
    let mut at = BAND_HEADER * (nh + nv);
    for list in lists.clone() {
        let Ok(len) = u32::try_from(list.len()) else {
            bands.truncate(start);
            return empty;
        };
        if at > u32::MAX - band_base || len > u32::MAX - band_base - at {
            bands.truncate(start);
            return empty;
        }
        with alloc = output { bands.extend_from_slice(&[len, at]); }
        at += len;
    }
    for q in o.curves.iter() {
        let [[ax, ay], [bx, by], [cx, cy]] = q.0;
        with alloc = output {
            curves.push([ax, ay, bx, by]);
            curves.push([cx, cy, 0.0, 0.0]);
        }
    }
    for list in lists {
        with alloc = output {
            bands.extend_from_iter(list.iter().map(|&k| curve_base + CURVE_SLOTS * k));
        }
    }
    let (sx, sy) = (to_f32(nv) / (x1 - x0), to_f32(nh) / (y1 - y0));
    Packed {
        bbox: o.bbox,
        band: [sx, sy, -x0 * sx, -y0 * sy],
        gdata: [band_base, nv - 1, nh - 1, 0],
    }
}

#[cfg(test)]
#[test]
fn interrupted_path_releases_closed_and_pending_contours() {
    use blaze_own::{Erased, testing::{Counting, TestHeap}};

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let parse = |next: Option<[f64; 2]>| {
        let mut path = PathBuilder::new_in(erased.handle());
        path.line_to([1.0, 0.0]);
        path.move_to([2.0, 0.0]);
        path.line_to([3.0, 0.0]);
        // One closed contour, its outer list and the unfinished contour all own storage.
        assert_eq!(counting.live(), 3);
        path.line_to(next?);
        Some(path.finish())
    };
    assert!(parse(None).is_none());
    counting.assert_empty();
}
