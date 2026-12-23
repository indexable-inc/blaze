//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` port of `den`'s Slug
//! GPU quadratic Bézier outline font engine + zero-copy `BZG1` font table unpacker.
//!
//! Algorithm: Eric Lengyel, "GPU-Centered Font Rendering Directly from Glyph Outlines",
//! JCGT 6(2), 2017 (patent dedicated to the public domain; reference shaders MIT/Apache-2.0).
//!
//! Produces `den`'s exact storage-buffer layout:
//! - `curves`: `array<vec4<f32>>`, two `vec4<f32>`s per quadratic Bézier curve:
//!   `(p1.x, p1.y, p2.x, p2.y)` and `(p3.x, p3.y, 0.0, 0.0)`.
//! - `bands`: `array<u32>`, per glyph starting at `gdata[0]`: horizontal band `(count, list_off)`
//!   headers, vertical band `(count, list_off)` headers, then curve slot indices into `curves`
//!   sorted descending by max extent along the ray for early-exit ray termination.

use core::alloc::Allocator;

use blaze_int::idx;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, Erased, LinearGuard};

use crate::error::UiError;
use crate::types::{MAX_GPU_VALUE, f64_to_f32};
use crate::virtual_list::usize_to_f32;

/// Largest distance (ems) a cubic's quadratic replacements may stray from it at the same parameter.
pub const TOLERANCE: f64 = 1.0 / 1024.0;
/// Maximum bands a glyph is cut into along either axis.
pub const MAX_BANDS: usize = 16;
/// Band overlap epsilon (ems) so a curve on a seam belongs to both neighbors.
pub const BAND_EPS: f32 = 1.0 / 1024.0;
/// `u32` words per band header (`count`, `list_offset`).
pub const BAND_HEADER: u32 = 2;
/// `vec4<f32>` slots per quadratic Bézier curve in `curves`.
pub const CURVE_SLOTS: u32 = 2;

/// `BZG1` binary glyph table magic (`'BZG1'` little-endian).
pub const BZG1_MAGIC: u32 = 0x3147_5a42;
pub const BZG1_VERSION: u32 = 1;
pub const BZG1_HEADER_WORDS: usize = 16;
pub const BZG1_INSTANCE_WORDS: usize = 8;
pub const BZG1_DIR_WORDS: usize = 8;
pub const BZG1_NO_OUTLINE: u32 = 0xffff_ffff;

/// A quadratic Bézier curve in em space (y up): `[p1, p2, p3]`. A line is `[p1, p2, p2]`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Quad(pub [[f32; 2]; 3]);

impl Quad {
    fn valid(&self) -> bool {
        self.0.iter().flatten().all(|v| v.abs() <= MAX_GPU_VALUE)
    }

    #[inline]
    pub const fn line(a: [f32; 2], b: [f32; 2]) -> Self {
        Self([a, b, b])
    }

    #[inline]
    fn coord([x, y]: [f32; 2], axis: usize) -> f32 {
        if axis == 0 { x } else { y }
    }

    #[inline]
    pub fn span(&self, axis: usize) -> (f32, f32) {
        let [a, b, c] = self.0.map(|p| Self::coord(p, axis));
        (a.min(b).min(c), a.max(b).max(c))
    }

    #[inline]
    pub fn flat(&self, axis: usize) -> bool {
        let [a, b, c] = self.0.map(|p| Self::coord(p, axis));
        a == b && b == c
    }

    #[inline]
    pub fn at(&self, t: f32) -> [f32; 2] {
        let s = 1.0 - t;
        let [[ax, ay], [bx, by], [cx, cy]] = self.0;
        [
            s * s * ax + 2.0 * s * t * bx + t * t * cx,
            s * s * ay + 2.0 * s * t * by + t * t * cy,
        ]
    }

    /// Exact curve bounding box `[x0, y0, x1, y1]`.
    pub fn bounds(&self) -> [f32; 4] {
        let axis_bounds = |axis: usize| -> (f32, f32) {
            let [a, b, c] = self.0.map(|p| Self::coord(p, axis));
            let mut lo = a.min(c);
            let mut hi = a.max(c);
            let denom = a - 2.0 * b + c;
            if denom != 0.0 {
                let t = (a - b) / denom;
                if t > 0.0 && t < 1.0 {
                    let v = Self::coord(self.at(t), axis);
                    lo = lo.min(v);
                    hi = hi.max(v);
                }
            }
            (lo, hi)
        };
        let (x0, x1) = axis_bounds(0);
        let (y0, y1) = axis_bounds(1);
        [x0, y0, x1, y1]
    }

    #[inline]
    fn is_point(&self) -> bool {
        let [a, b, c] = self.0;
        a == b && b == c
    }

    #[inline]
    fn reversed(&self) -> Self {
        let [a, b, c] = self.0;
        Self([c, b, a])
    }
}

/// Signed area enclosed by a closed quadratic contour (positive = counter-clockwise, y up).
pub fn signed_area(contour: &[Quad]) -> f64 {
    let mut sum = 0.0f64;
    for q in contour {
        let [[ax, ay], [bx, by], [cx, cy]] = q.0.map(|p| p.map(f64::from));
        let c01 = ax * by - ay * bx;
        let c12 = bx * cy - by * cx;
        let c02 = ax * cy - ay * cx;
        sum += (2.0 / 3.0) * (c01 + c12) + c02 / 3.0;
    }
    sum * 0.5
}

/// Split cubic Bézier `c` into chained quadratic Béziers within `tol` ems.
pub fn cubic_quads<'a>(
    c: [[f64; 2]; 4],
    tol: f64,
    alloc: Alloc<'a>,
) -> Result<blaze_ecs::guarded::Guarded<'a, Vec<[[f64; 2]; 3]>>, UiError> {
    if !tol.is_finite() || tol <= 0.0 || !c.iter().flatten().all(|v| v.abs() <= f64::from(MAX_GPU_VALUE)) {
        return Err(UiError::InvalidGlyphTable);
    }
    let [[x0, y0], [x1, y1], [x2, y2], [x3, y3]] = c;
    let dx = x3 - 3.0 * x2 + 3.0 * x1 - x0;
    let dy = y3 - 3.0 * y2 + 3.0 * y1 - y0;
    // Squared worst-case deviation is |d|² / (432 n⁶). Avoid narrowing
    // the norm to f32, and refuse a tolerance beyond the subdivision budget.
    // Normalize before squaring so tiny curves cannot underflow alongside
    // their tolerance. An infinite ratio exceeds every allowed subdivision.
    let dx = dx / tol;
    let dy = dy / tol;
    let err_sq = (dx * dx + dy * dy) / 432.0;
    // Every integer cube through 64³ is exactly representable as f64.
    let n = (1u32..=64).find(|&pieces| {
        let x = f64::from(pieces);
        let limit = x * x * x;
        err_sq <= limit * limit
    }).ok_or(UiError::CapacityExceeded)?;

    let split = |p: [[f64; 2]; 4], t: f64| -> ([[f64; 2]; 4], [[f64; 2]; 4]) {
        let [a, b, c, d] = p;
        let lerp = |[ax, ay]: [f64; 2], [bx, by]: [f64; 2]| {
            [ax + (bx - ax) * t, ay + (by - ay) * t]
        };
        let ab = lerp(a, b);
        let bc = lerp(b, c);
        let cd = lerp(c, d);
        let abc = lerp(ab, bc);
        let bcd = lerp(bc, cd);
        let mid = lerp(abc, bcd);
        ([a, ab, abc, mid], [mid, bcd, cd, d])
    };

    let mut out = blaze_ecs::guarded::guard(Vec::<[[f64; 2]; 3]>::new(), alloc);
    with alloc = alloc { out.0.try_reserve_exact(idx(n)) }?;
    let mut rest = c;
    for remaining in (1..=n).rev() {
        let t = 1.0 / f64::from(remaining);
        let (piece, next_rest) = if remaining == 1 { (rest, rest) } else { split(rest, t) };
        rest = next_rest;
        let [[ax, ay], [bx, by], [cx, cy], [dx, dy]] = piece;
        let qx = (3.0 * (bx + cx) - (ax + dx)) * 0.25;
        let qy = (3.0 * (by + cy) - (ay + dy)) * 0.25;
        let p0 = out.0.last().map_or([ax, ay], |&[_, _, end]| end);
        with alloc = alloc { out.0.try_push([p0, [qx, qy], [dx, dy]]) }.map_err(|r| UiError::Alloc(r.why))?;
    }
    Ok(out)
}

fn narrow_pt(p: [f64; 2]) -> Result<[f32; 2], UiError> {
    if !p.iter().all(|v| v.abs() <= f64::from(MAX_GPU_VALUE)) {
        return Err(UiError::InvalidGlyphTable);
    }
    Ok(p.map(f64_to_f32))
}

/// Path builder converting `move/line/quad/cubic/close` into closed contours of [`Quad`]s.
pub struct PathBuilder<A: Allocator + Copy> {
    alloc: A,
    done: Vec<Vec<Quad>>,
    cur: Vec<Quad>,
    start: [f64; 2],
    at: [f64; 2],
}

impl<A: Allocator + Copy> Drop for PathBuilder<A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        let cx = storage.handle();
        while let Some(contour) = self.done.pop() {
            contour.drop_with(cx);
        }
        with alloc = cx {
            self.done.clear_and_free();
            self.cur.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> PathBuilder<A> {
    pub fn new_in(alloc: A) -> Self {
        Self {
            alloc,
            done: Vec::new(),
            cur: Vec::new(),
            start: [0.0, 0.0],
            at: [0.0, 0.0],
        }
    }

    pub fn move_to(&mut self, p: [f64; 2]) -> Result<(), UiError> {
        narrow_pt(p)?;
        self.close()?;
        self.start = p;
        self.at = p;
        Ok(())
    }

    pub fn line_to(&mut self, p: [f64; 2]) -> Result<(), UiError> {
        if p != self.at {
            let storage = Erased::new(self.alloc);
            with alloc = storage.handle() { self.cur.try_push(Quad::line(narrow_pt(self.at)?, narrow_pt(p)?)) }
                .map_err(|r| UiError::Alloc(r.why))?;
            self.at = p;
        }
        Ok(())
    }

    pub fn quad_to(&mut self, c: [f64; 2], p: [f64; 2]) -> Result<(), UiError> {
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() { self.cur.try_push(Quad([narrow_pt(self.at)?, narrow_pt(c)?, narrow_pt(p)?])) }
            .map_err(|r| UiError::Alloc(r.why))?;
        self.at = p;
        Ok(())
    }

    pub fn cubic_to(&mut self, c1: [f64; 2], c2: [f64; 2], p: [f64; 2]) -> Result<(), UiError> {
        let storage = Erased::new(self.alloc);
        let quads = cubic_quads([self.at, c1, c2, p], TOLERANCE, storage.handle())?;
        with alloc = storage.handle() { self.cur.try_reserve(quads.0.len()) }?;
        let before = self.cur.len();
        let mut pending = LinearGuard::new(&mut self.cur, |cur| cur.truncate(before));
        for &[a, b, c] in quads.0.as_slice() {
            let quad = Quad([narrow_pt(a)?, narrow_pt(b)?, narrow_pt(c)?]);
            with alloc = storage.handle() { pending.try_push(quad) }
                .map_err(|r| UiError::Alloc(r.why))?;
        }
        let _ = LinearGuard::dismiss(pending);
        self.at = p;
        Ok(())
    }

    pub fn close(&mut self) -> Result<(), UiError> {
        if !self.cur.is_empty() {
            let storage = Erased::new(self.alloc);
            with alloc = storage.handle() { self.done.try_reserve(1) }?;
            self.line_to(self.start)?;
            let finished = blaze_own::replace_linear(&mut self.cur, Vec::new());
            let pushed = with alloc = storage.handle() { self.done.try_push(finished) };
            if let Err(r) = pushed {
                let empty = blaze_own::replace_linear(&mut self.cur, r.value);
                empty.drop_with(storage.handle());
                return Err(UiError::Alloc(r.why));
            }
        }
        self.at = self.start;
        Ok(())
    }

    pub fn finish(mut self) -> Result<Option<Outline<A>>, UiError> {
        self.close()?;
        Outline::new(&mut self.done, self.alloc)
    }
}

/// A glyph's quadratic curves in em space, wound counter-clockwise (y up).
pub struct Outline<A: Allocator + Copy> {
    alloc: A,
    curves: Vec<Quad>,
    pub bbox: [f32; 4],
}

impl<A: Allocator + Copy> Drop for Outline<A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() {
            self.curves.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> Outline<A> {
    pub fn curves(&self) -> &[Quad] {
        self.curves.as_slice()
    }

    fn new(
        contours: &mut Vec<Vec<Quad>>,
        alloc: A,
    ) -> Result<Option<Self>, UiError> {
        let mut area = 0.0f64;
        for c in contours.as_slice() {
            if !c.as_slice().iter().all(Quad::valid) {
                return Err(UiError::InvalidGlyphTable);
            }
            area += signed_area(c.as_slice());
        }
        if area < 0.0 {
            for c in contours.as_mut_slice() {
                c.as_mut_slice().reverse();
                for q in c.as_mut_slice() {
                    *q = q.reversed();
                }
            }
        }
        let storage = Erased::new(alloc);
        let mut curves = Vec::new();
        let [mut x0, mut y0, mut x1, mut y1] = [f32::MAX, f32::MAX, f32::MIN, f32::MIN];
        for c in contours.as_slice() {
            for &q in c.as_slice() {
                if q.is_point() {
                    continue;
                }
                let [left, bottom, right, top] = q.bounds();
                x0 = x0.min(left);
                y0 = y0.min(bottom);
                x1 = x1.max(right);
                y1 = y1.max(top);
                if let Err(r) = with alloc = storage.handle() { curves.try_push(q) } {
                    curves.drop_with(storage.handle());
                    return Err(UiError::Alloc(r.why));
                }
            }
        }
        if curves.is_empty() || !(x1 > x0 && y1 > y0) {
            curves.drop_with(storage.handle());
            return Ok(None);
        }
        let bbox = [x0, y0, x1, y1];
        Ok(Some(Self { alloc, curves, bbox }))
    }
}

/// GPU-ready metadata for a single Slug outline glyph inside `den`-format buffers.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct SlugGlyphMeta {
    /// Em-space outline bounding box `[x0, y0, x1, y1]` (y up).
    pub bbox: [f32; 4],
    /// Band transform `[scale_x, scale_y, offset_x, offset_y]`.
    pub band_tf: [f32; 4],
    /// `[band_header_start_in_bands, max_vertical_band, max_horizontal_band, 0]`.
    pub gdata: [u32; 4],
    /// `true` when this glyph has drawable curves (false for whitespace).
    pub drawable: bool,
}

/// Pack an [`Outline`] directly into `den`-format `curves` (`[f32; 4]`) and `bands` (`u32`) buffers,
/// returning its [`SlugGlyphMeta`].
/// Both output buffers must grow and be released with the same `alloc`.
pub fn pack_outline_into<A: Allocator + Copy>(
    outline: &Outline<A>,
    curves_out: &mut Vec<[f32; 4]>,
    bands_out: &mut Vec<u32>,
    alloc: A,
) -> Result<SlugGlyphMeta, UiError> {
    let curve_base = u32::try_from(curves_out.len())?;
    let band_base = u32::try_from(bands_out.len())?;
    let count = u32::try_from(outline.curves.len())?;
    let slots = count.checked_mul(CURVE_SLOTS).ok_or(UiError::CapacityExceeded)?;
    curve_base.checked_add(slots).ok_or(UiError::CapacityExceeded)?;
    if count == 0 || !outline.curves.as_slice().iter().all(Quad::valid) {
        return Err(UiError::InvalidGlyphTable);
    }
    let n = outline.curves.as_slice().chunks(4).len().min(MAX_BANDS);
    let meta = glyph_meta(outline.bbox, n, n, band_base)?;
    let [x0, y0, x1, y1] = outline.bbox;
    // Both axes share one directory. Release each list before its directory on every exit.
    let storage = Erased::new(alloc);
    let cx = storage.handle();
    let mut bands = LinearGuard::new(Vec::<Vec<u32>>::new(), |v| v.drop_with_alloc_elems(cx));
    with alloc = cx {
        let count = n.checked_mul(2).ok_or(UiError::CapacityExceeded)?;
        bands.try_reserve(count)?;
        for _ in 0..count {
            if let Err(r) = bands.try_push(Vec::new()) {
                r.value.drop_with(cx);
                return Err(UiError::Alloc(r.why));
            }
        }
        let horizontal = bands.get_mut(..n).ok_or(UiError::InvalidGlyphTable)?;
        assign_bands(outline.curves.as_slice(), 1, horizontal, y0, y1)?;
        let vertical = bands.get_mut(n..).ok_or(UiError::InvalidGlyphTable)?;
        assign_bands(outline.curves.as_slice(), 0, vertical, x0, x1)?;
    }
    let lists = bands.as_slice().iter();
    let header = u32::try_from(bands.len())?.checked_mul(BAND_HEADER).ok_or(UiError::CapacityExceeded)?;
    let mut words = header;
    for list in lists.clone() {
        let len = u32::try_from(list.len())?;
        words = words.checked_add(len).ok_or(UiError::CapacityExceeded)?;
    }
    band_base.checked_add(words).ok_or(UiError::CapacityExceeded)?;
    // Reserve both buffers before appending any part of the glyph.
    with alloc = cx {
        curves_out.try_reserve(idx(slots))?;
        bands_out.try_reserve(idx(words))?;
        for q in outline.curves.as_slice() {
            let [[ax, ay], [bx, by], [cx, cy]] = q.0;
            curves_out
                .try_push([ax, ay, bx, by])
                .map_err(|r| UiError::Alloc(r.why))?;
            curves_out
                .try_push([cx, cy, 0.0, 0.0])
                .map_err(|r| UiError::Alloc(r.why))?;
        }
        let mut cursor = header;
        for list in lists.clone() {
            let len = u32::try_from(list.len())?;
            bands_out.try_push(len).map_err(|r| UiError::Alloc(r.why))?;
            bands_out.try_push(cursor).map_err(|r| UiError::Alloc(r.why))?;
            cursor = cursor.strict_add(len);
        }
        for list in lists {
            for &ci in list.as_slice() {
                bands_out.try_push(curve_base.strict_add(ci.strict_mul(CURVE_SLOTS))).map_err(|r| UiError::Alloc(r.why))?;
            }
        }
    }
    Ok(meta)
}

// Unrepresentable BZG1 offsets describe malformed input, distinct from output capacity.
fn glyph_offset_error(_: core::num::TryFromIntError) -> UiError {
    UiError::InvalidGlyphTable
}

fn glyph_meta(bbox: [f32; 4], nh: usize, nv: usize, base: u32) -> Result<SlugGlyphMeta, UiError> {
    let [x0, y0, x1, y1] = bbox;
    let w = x1 - x0;
    let h = y1 - y0;
    if !(1..=MAX_BANDS).contains(&nh) || !(1..=MAX_BANDS).contains(&nv)
        || !bbox.iter().all(|v| v.abs() <= MAX_GPU_VALUE)
        || !w.is_finite() || !h.is_finite() || w <= 0.0 || h <= 0.0
    {
        return Err(UiError::InvalidGlyphTable);
    }
    let sx = usize_to_f32(nv) / w.max(1e-6);
    let sy = usize_to_f32(nh) / h.max(1e-6);
    let band_tf = [sx, sy, -x0 * sx, -y0 * sy];
    if !band_tf.iter().all(|v| v.is_finite()) {
        return Err(UiError::InvalidGlyphTable);
    }
    Ok(SlugGlyphMeta {
        bbox,
        band_tf,
        gdata: [
            base,
            u32::try_from(nv.strict_sub(1)).map_err(glyph_offset_error)?,
            u32::try_from(nh.strict_sub(1)).map_err(glyph_offset_error)?,
            0,
        ],
        drawable: true,
    })
}

fn assign_bands(
    curves: &[Quad],
    axis: usize,
    bands: &mut [Vec<u32>],
    lo: f32,
    hi: f32,
) -> Result<(), UiError> using alloc: Alloc<'_> {
    let thick = (hi - lo).max(1e-6) / usize_to_f32(bands.len());
    let other = axis ^ 1;
    for (idx, q) in curves.iter().enumerate() {
        if q.flat(axis) {
            continue;
        }
        let (q_lo, q_hi) = q.span(axis);
        let ci = u32::try_from(idx)?;
        for (b, list) in bands.iter_mut().enumerate() {
            let b_lo = lo + usize_to_f32(b) * thick - BAND_EPS;
            let b_hi = lo + usize_to_f32(b.strict_add(1)) * thick + BAND_EPS;
            if q_hi >= b_lo && q_lo <= b_hi {
                list.try_push(ci).map_err(|r| UiError::Alloc(r.why))?;
            }
        }
    }
    // A band can contain every curve. Sort in place with the original
    // curve index as tie-breaker to preserve order for equal extents.
    let extent = |index: u32| {
        curves.get(idx(index)).map_or(f32::MIN, |q| q.span(other).1)
    };
    for list in bands {
        list.as_mut_slice().sort_unstable_by(|&a, &b| {
            let x = extent(a);
            let y = extent(b);
            if x == y { a.cmp(&b) } else { y.total_cmp(&x).then(a.cmp(&b)) }
        });
    }
    Ok(())
}

// =============================================================================
// BZG1 Binary Glyph Table -> `den` GPU Storage Buffer Unpacker
// =============================================================================

/// One font instance stored in a `BZG1` Slug glyph table.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct FontInstanceMeta {
    /// `0` = Inter, `1` = Berkeley Mono.
    pub family: u32,
    pub wght: u32,
    pub opsz: f32,
    pub upem: u32,
    pub ascent: f32,
    pub descent: f32,
    pub map_start: u32,
    pub map_count: u32,
}

/// Complete unpacked Slug vector font table ready to upload directly to `den`-format WebGPU buffers.
pub struct SlugFontTable<A: Allocator + Copy> {
    alloc: A,
    instances: Vec<FontInstanceMeta>,
    /// Sorted `(codepoint, glyph_id)` pairs grouped by `instance.map_start..+map_count`.
    cmap: Vec<(u32, u32)>,
    /// Per-glyph metadata indexed by `glyph_id`.
    pub(crate) glyphs: Vec<SlugGlyphMeta>,
    /// `den`-format GPU storage buffer: 2 `vec4<f32>` per curve (`[p1x,p1y,p2x,p2y]`, `[p3x,p3y,0,0]`).
    curves: Vec<[f32; 4]>,
    /// `den`-format GPU storage buffer: per-glyph band headers + curve slot lists.
    bands: Vec<u32>,
}

impl<A: Allocator + Copy> Drop for SlugFontTable<A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() {
            self.instances.clear_and_free();
            self.cmap.clear_and_free();
            self.glyphs.clear_and_free();
            self.curves.clear_and_free();
            self.bands.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> SlugFontTable<A> {
    pub fn instances(&self) -> &[FontInstanceMeta] {
        self.instances.as_slice()
    }

    pub fn cmap(&self) -> &[(u32, u32)] {
        self.cmap.as_slice()
    }

    pub fn glyphs(&self) -> &[SlugGlyphMeta] {
        self.glyphs.as_slice()
    }

    pub fn curves(&self) -> &[[f32; 4]] {
        self.curves.as_slice()
    }

    pub fn bands(&self) -> &[u32] {
        self.bands.as_slice()
    }

    pub fn empty_in(alloc: A) -> Self {
        Self {
            alloc,
            instances: Vec::new(),
            cmap: Vec::new(),
            glyphs: Vec::new(),
            curves: Vec::new(),
            bands: Vec::new(),
        }
    }

    /// Find font instance matching `(family, wght, opsz)` (0 = Inter, 1 = Berkeley Mono).
    pub fn find_instance(&self, family: u32, wght: u32, opsz: f32) -> Option<&FontInstanceMeta> {
        for inst in self.instances.as_slice() {
            if inst.family == family && inst.wght == wght && (inst.opsz - opsz).abs() <= 0.05 {
                return Some(inst);
            }
        }
        // Fallback: closest opsz for same family + wght
        let mut best: Option<(&FontInstanceMeta, f32)> = None;
        for inst in self.instances.as_slice() {
            if inst.family == family && inst.wght == wght {
                let d = (inst.opsz - opsz).abs();
                if best.map_or(true, |(_, bd)| d < bd) {
                    best = Some((inst, d));
                }
            }
        }
        best.map(|(i, _)| i).or_else(|| self.instances.first())
    }

    /// Binary search `inst`'s sorted character map for `ch`, returning `glyph_id` (or `None`).
    pub fn lookup_glyph(&self, inst: &FontInstanceMeta, ch: char) -> Option<u32> {
        let cp = u32::from(ch);
        let slice = self.cmap.as_slice().get(idx(inst.map_start)..)?.get(..idx(inst.map_count))?;
        let Ok(index) = slice.binary_search_by_key(&cp, |&(key, _)| key) else { return None };
        let glyph = slice.get(index)?.1;
        (glyph != BZG1_NO_OUTLINE).then_some(glyph)
    }

    /// Decode a `BZG1` binary glyph table (`text.<hash>.bin`) into `den`-format GPU storage buffers.
    pub fn decode_bzg1(bytes: &[u8], alloc: A) -> Result<Self, UiError> {
        if bytes.len() < BZG1_HEADER_WORDS * 4 || bytes.len() % 4 != 0 {
            return Err(UiError::InvalidGlyphTable);
        }
        let total_words = bytes.len() / 4;
        let [magic, version, inst_count, glyph_count, inst_at, map_at, dir_at, curves_at, bands_at, declared_words, ..] =
            read_words::<BZG1_HEADER_WORDS>(bytes, 0)?;
        let [inst_count, glyph_count, inst_at, map_at, dir_at, curves_at, bands_at, declared_words] =
            [inst_count, glyph_count, inst_at, map_at, dir_at, curves_at, bands_at, declared_words].map(idx);

        if magic != BZG1_MAGIC || version != BZG1_VERSION || declared_words != total_words {
            return Err(UiError::InvalidGlyphTable);
        }

        // Validate monotonically ordered sections before reserving any output.
        let section_len = |start: usize, end: usize| end.checked_sub(start).ok_or(UiError::InvalidGlyphTable);
        let instance_words = section_len(inst_at, map_at)?;
        let map_words = section_len(map_at, dir_at)?;
        let directory_words = section_len(dir_at, curves_at)?;
        let curve_words = section_len(curves_at, bands_at)?;
        let band_halves = section_len(bands_at, total_words)?.checked_mul(2).ok_or(UiError::InvalidGlyphTable)?;
        if inst_at < BZG1_HEADER_WORDS
            || inst_count > instance_words / BZG1_INSTANCE_WORDS
            || glyph_count > directory_words / BZG1_DIR_WORDS
        {
            return Err(UiError::InvalidGlyphTable);
        }

        // 1. Read font instances
        let storage = Erased::new(alloc);
        let cx = storage.handle();
        let mut table = Self::empty_in(alloc);
        let instances = &mut table.instances;
        with alloc = cx { instances.try_reserve_exact(inst_count) }?;
        let mut max_map_end: usize = 0;
        for i in 0..inst_count {
            let base = inst_at.strict_add(i.strict_mul(BZG1_INSTANCE_WORDS));
            let [family, wght, opsz, upem, ascent, descent, map_start, map_count] =
                read_words::<BZG1_INSTANCE_WORDS>(bytes, base)?;
            let end = idx(map_start).checked_add(idx(map_count)).ok_or(UiError::InvalidGlyphTable)?;
            max_map_end = max_map_end.max(end);
            let [opsz, ascent, descent] = [opsz, ascent, descent].map(f32::from_bits);
            if upem == 0 || !opsz.is_finite() || !ascent.is_finite() || !descent.is_finite() {
                return Err(UiError::InvalidGlyphTable);
            }
            with alloc = cx {
                instances.try_push(FontInstanceMeta {
                    family,
                    wght,
                    opsz,
                    upem,
                    ascent,
                    descent,
                    map_start,
                    map_count,
                })
            }.map_err(|r| UiError::Alloc(r.why))?;
        }

        // 2. Read sorted character map entries
        if max_map_end > map_words / 2 {
            return Err(UiError::InvalidGlyphTable);
        }
        let cmap = &mut table.cmap;
        with alloc = cx { cmap.try_reserve_exact(max_map_end) }?;
        // Instances can share a map. Index ordering breaks once so overlapping
        // ranges cannot force repeated scans of the same entries.
        let mut breaks = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cx));
        for m in 0..max_map_end {
            let base = map_at.strict_add(m.strict_mul(2));
            let [cp, g] = read_words::<2>(bytes, base)?;
            if char::from_u32(cp).is_none() || (g != BZG1_NO_OUTLINE && idx(g) >= glyph_count) {
                return Err(UiError::InvalidGlyphTable);
            }
            if cmap.last().map_or(false, |&(prev, _)| cp <= prev) {
                with alloc = cx { breaks.try_push(m) }.map_err(|r| UiError::Alloc(r.why))?;
            }
            with alloc = cx { cmap.try_push((cp, g)) }.map_err(|r| UiError::Alloc(r.why))?;
        }
        for inst in instances.as_slice() {
            let start = idx(inst.map_start);
            let first = breaks.as_slice().partition_point(|&m| m <= start);
            if breaks.get(first).map_or(false, |&m| m < start.strict_add(idx(inst.map_count))) {
                return Err(UiError::InvalidGlyphTable);
            }
        }

        // 3. Unpack every glyph's f16 curves + u16 bands into `den`-format f32 curves + u32 bands!
        let glyphs = &mut table.glyphs;
        let curves = &mut table.curves;
        let bands = &mut table.bands;
        with alloc = cx { glyphs.try_reserve_exact(glyph_count) }?;
        // Index directly by the u16 relative texel. A glyph stamp avoids
        // rescanning previous references or clearing the table per glyph.
        let mut rel_to_slot = LinearGuard::new(Vec::<(usize, u32)>::new(), |v| v.drop_with(cx));

        for g in 0..glyph_count {
            let d_base = dir_at.strict_add(g.strict_mul(BZG1_DIR_WORDS));
            let [curve_start, band_start, nh_nv, _, bx0, by0, bx1, by1] =
                read_words::<BZG1_DIR_WORDS>(bytes, d_base)?;
            let curve_start = idx(curve_start);
            let band_start = idx(band_start);
            let nh = idx(nh_nv & 0xffff);
            let nv = idx(nh_nv >> 16);
            let bbox = [bx0, by0, bx1, by1].map(f32::from_bits);

            if nh == 0 && nv == 0 {
                with alloc = cx { glyphs.try_push(SlugGlyphMeta::default()) }.map_err(|r| UiError::Alloc(r.why))?;
                continue;
            }

            if band_start >= band_halves {
                return Err(UiError::InvalidGlyphTable);
            }
            let den_band_start = u32::try_from(bands.len()).map_err(glyph_offset_error)?;
            let meta = glyph_meta(bbox, nh, nv, den_band_start)?;
            let total_bands = nh.strict_add(nv);
            let header_words = u32::try_from(total_bands).map_err(glyph_offset_error)?.strict_mul(BAND_HEADER);
            let remaining = section_len(band_start, band_halves)?;
            if total_bands > remaining / 2 {
                return Err(UiError::InvalidGlyphTable);
            }

            // Emit den band headers first (`count`, `offset_from_den_band_start`), then curve slot lists.
            let mut list_cursor = header_words;
            for bi in 0..total_bands {
                let cnt = u32::from(read_band_u16(bytes, bands_at, band_start.strict_add(bi.strict_mul(2)))?);
                with alloc = cx { bands.try_push(cnt) }.map_err(|r| UiError::Alloc(r.why))?;
                with alloc = cx { bands.try_push(list_cursor) }.map_err(|r| UiError::Alloc(r.why))?;
                list_cursor = list_cursor.checked_add(cnt).ok_or(UiError::InvalidGlyphTable)?;
            }

            // One output word per packed halfword. Reject aliased counts
            // that would expand a tiny input into unbounded GPU buffers.
            let end = den_band_start.checked_add(list_cursor).ok_or(UiError::InvalidGlyphTable)?;
            if idx(end) > band_halves {
                return Err(UiError::InvalidGlyphTable);
            }
            for bi in 0..total_bands {
                let cnt = usize::from(read_band_u16(bytes, bands_at, band_start.strict_add(bi.strict_mul(2)))?);
                let list_off = usize::from(read_band_u16(bytes, bands_at, band_start.strict_add(bi.strict_mul(2)).strict_add(1))?);
                if cnt != 0 && (list_off < idx(header_words) || list_off.checked_add(cnt).is_none_or(|end| end > remaining)) {
                    return Err(UiError::InvalidGlyphTable);
                }
                for k in 0..cnt {
                    let rel_t = usize::from(read_band_u16(bytes, bands_at, band_start.strict_add(list_off).strict_add(k))?);
                    while rel_to_slot.len() <= rel_t {
                        with alloc = cx { rel_to_slot.try_push((usize::MAX, 0)) }
                            .map_err(|r| UiError::Alloc(r.why))?;
                    }
                    let entry = rel_to_slot.get_mut(rel_t).ok_or(UiError::InvalidGlyphTable)?;
                    if entry.0 != g {
                        let s = u32::try_from(curves.len()).map_err(glyph_offset_error)?;
                        let t = curve_start.checked_add(rel_t).ok_or(UiError::InvalidGlyphTable)?;
                        if t >= curve_words.saturating_sub(1) / 2 {
                            return Err(UiError::InvalidGlyphTable);
                        }
                        let base = curves_at.strict_add(t.strict_mul(2));
                        let [w0, w1, w2] = read_words::<3>(bytes, base)?;
                        let (x1, y1) = unpack_2xf16(w0);
                        let (x2, y2) = unpack_2xf16(w1);
                        let (x3, y3) = unpack_2xf16(w2);
                        if ![x1, y1, x2, y2, x3, y3].iter().all(|v| v.is_finite()) {
                            return Err(UiError::InvalidGlyphTable);
                        }
                        with alloc = cx { curves.try_push([x1, y1, x2, y2]) }.map_err(|r| UiError::Alloc(r.why))?;
                        with alloc = cx { curves.try_push([x3, y3, 0.0, 0.0]) }.map_err(|r| UiError::Alloc(r.why))?;
                        *entry = (g, s);
                    }
                    with alloc = cx { bands.try_push(entry.1) }.map_err(|r| UiError::Alloc(r.why))?;
                }
            }

            with alloc = cx { glyphs.try_push(meta) }.map_err(|r| UiError::Alloc(r.why))?;
        }

        // Guarantee non-empty GPU storage buffers even for an empty table.
        if curves.is_empty() {
            with alloc = cx { curves.try_push([0.0; 4]) }.map_err(|r| UiError::Alloc(r.why))?;
        }
        if bands.is_empty() {
            with alloc = cx { bands.try_push(0) }.map_err(|r| UiError::Alloc(r.why))?;
        }

        Ok(table)
    }
}

fn read_words<const N: usize>(bytes: &[u8], word_idx: usize) -> Result<[u32; N], UiError> {
    let off = word_idx.checked_mul(4).ok_or(UiError::InvalidGlyphTable)?;
    let mut src = bytes.get(off..).ok_or(UiError::InvalidGlyphTable)?.chunks_exact(4);
    let mut words = [0; N];
    for dst in &mut words {
        let Some(&[a, b, c, d]) = src.next() else { return Err(UiError::InvalidGlyphTable) };
        *dst = u32::from_le_bytes([a, b, c, d]);
    }
    Ok(words)
}

fn read_band_u16(bytes: &[u8], bands_at: usize, half_idx: usize) -> Result<u16, UiError> {
    let off = bands_at.checked_mul(4)
        .and_then(|base| base.checked_add(half_idx.checked_mul(2)?))
        .ok_or(UiError::InvalidGlyphTable)?;
    let Some(&[lo, hi, ..]) = bytes.get(off..) else { return Err(UiError::InvalidGlyphTable) };
    Ok(u16::from_le_bytes([lo, hi]))
}

fn unpack_2xf16(word: u32) -> (f32, f32) {
    let lo = u16::try_from(word & 0xffff).unwrap_or(0);
    let hi = u16::try_from((word >> 16) & 0xffff).unwrap_or(0);
    (f16_to_f32(lo), f16_to_f32(hi))
}

/// Exact IEEE-754 binary16 -> binary32 decoder (zero `as` casts, handles normal/subnormal/zero).
pub fn f16_to_f32(h: u16) -> f32 {
    let sign = u32::from((h >> 15) & 1) << 31;
    let exp = u32::from((h >> 10) & 0x1f);
    let mant = u32::from(h & 0x03ff);
    if exp == 0 {
        if mant == 0 {
            return f32::from_bits(sign);
        }
        // Subnormal: mant * 2^-24
        let mut m = mant;
        let mut e: u32 = 127 - 14;
        while (m & 0x0400) == 0 {
            m <<= 1;
            e = e.saturating_sub(1);
        }
        m &= 0x03ff;
        return f32::from_bits(sign | (e << 23) | (m << 13));
    }
    if exp == 31 {
        let nan_bit = if mant != 0 { 0x0040_0000 } else { 0 };
        return f32::from_bits(sign | 0x7f80_0000 | nan_bit);
    }
    let exp32 = exp.strict_add(127 - 15);
    f32::from_bits(sign | (exp32 << 23) | (mant << 13))
}

// =============================================================================
// CPU Reference Port of `gpu::slug`'s `slug_render` (for unit-test verification)
// =============================================================================

#[inline]
pub fn slug_root_code_cpu(y1: f32, y2: f32, y3: f32) -> u32 {
    let mut s = 0u32;
    if y1 < 0.0 {
        s |= 1;
    }
    if y2 < 0.0 {
        s |= 2;
    }
    if y3 < 0.0 {
        s |= 4;
    }
    (0x2E74u32 >> s) & 0x0101u32
}

#[inline]
pub fn slug_solve_horiz_cpu(p12: [f32; 4], p3: [f32; 2]) -> [f32; 2] {
    let [x1, y1, x2, y2] = p12;
    let [x3, y3] = p3;
    let ax = x1 - x2 * 2.0 + x3;
    let ay = y1 - y2 * 2.0 + y3;
    let bx = x1 - x2;
    let by = y1 - y2;
    let lin = ay.abs() < 1.0 / 65536.0;
    let ra = 1.0 / if lin { 1.0 } else { ay };
    let rb = 0.5 / if by == 0.0 { 1.0 } else { by };
    let d = gpu::math::sqrt((by * by - ay * y1).max(0.0));
    let t1 = if lin { y1 * rb } else { (by - d) * ra };
    let t2 = if lin { t1 } else { (by + d) * ra };
    [(ax * t1 - bx * 2.0) * t1 + x1, (ax * t2 - bx * 2.0) * t2 + x1]
}

#[inline]
pub fn slug_solve_vert_cpu(p12: [f32; 4], p3: [f32; 2]) -> [f32; 2] {
    let [x1, y1, x2, y2] = p12;
    let [x3, y3] = p3;
    slug_solve_horiz_cpu([y1, x1, y2, x2], [y3, x3])
}

/// CPU reference implementation of `gpu::slug` rendering — evaluates exact coverage in `[0, 1]`.
/// Missing or truncated band and curve records yield zero coverage.
pub fn slug_render_cpu(
    curves: &[[f32; 4]],
    bands: &[u32],
    render: [f32; 2],
    band_tf: [f32; 4],
    gdata: [u32; 4],
    ppem: [f32; 2],
    embolden: f32,
) -> f32 {
    let [base, max_v, max_h, _] = gdata;
    let [px, py] = render;
    let [sx, sy, ox, oy] = band_tf;
    let [ppem_x, ppem_y] = ppem;
    let x = px * sx + ox;
    let y = py * sy + oy;
    if idx(max_v) >= MAX_BANDS || idx(max_h) >= MAX_BANDS || !x.is_finite() || !y.is_finite()
        || !embolden.is_finite() || !ppem.iter().all(|v| v.is_finite() && *v > 0.0)
        || !render.iter().all(|v| v.abs() <= MAX_GPU_VALUE)
    {
        return 0.0;
    }
    let bx_f = gpu::math::floor(x).clamp(0.0, usize_to_f32(idx(max_v)));
    let by_f = gpu::math::floor(y).clamp(0.0, usize_to_f32(idx(max_h)));
    let bx = f32_to_u32_small(bx_f);
    let by = f32_to_u32_small(by_f);
    let band = |index: u32| -> Option<&[u32]> {
        let table = bands.get(idx(base)..)?;
        let header = table.get(idx(index).checked_mul(2)?..)?;
        let count = idx(*header.first()?);
        let offset = idx(*header.get(1)?);
        table.get(offset..)?.get(..count)
    };
    let Some(vertical) = max_h.checked_add(1).and_then(|n| n.checked_add(bx)) else { return 0.0 };
    let (Some(hlist), Some(vlist)) = (band(by), band(vertical)) else { return 0.0 };
    let curve = |slot: u32| -> Option<([f32; 4], [f32; 2])> {
        let pair = curves.get(idx(slot)..)?;
        let a = *pair.first()?;
        let b = *pair.get(1)?;
        if !a.iter().chain(b.iter()).all(|v| v.abs() <= MAX_GPU_VALUE) {
            return None;
        }
        let [x1, y1, x2, y2] = a;
        let [x3, y3, _, _] = b;
        Some(([x1 - px, y1 - py, x2 - px, y2 - py], [x3 - px, y3 - py]))
    };

    let mut xcov = 0.0f32;
    let mut xwgt = 0.0f32;
    for &slot in hlist {
        let Some((p12, p3)) = curve(slot) else { return 0.0 };
        let [x1, y1, x2, y2] = p12;
        let [x3, y3] = p3;
        if x1.max(x2).max(x3) * ppem_x < -0.5 - embolden {
            break;
        }
        let code = slug_root_code_cpu(y1, y2, y3);
        if code != 0 {
            let [r1, r2] = slug_solve_horiz_cpu(p12, p3);
            let rx = r1 * ppem_x;
            let ry = r2 * ppem_x;
            if (code & 1) != 0 {
                let x = rx - embolden;
                xcov += (x + 0.5).clamp(0.0, 1.0);
                xwgt = xwgt.max((1.0 - x.abs() * 2.0).clamp(0.0, 1.0));
            }
            if code > 1 {
                let x = ry + embolden;
                xcov -= (x + 0.5).clamp(0.0, 1.0);
                xwgt = xwgt.max((1.0 - x.abs() * 2.0).clamp(0.0, 1.0));
            }
        }
    }

    let mut ycov = 0.0f32;
    let mut ywgt = 0.0f32;
    for &slot in vlist {
        let Some((p12, p3)) = curve(slot) else { return 0.0 };
        let [x1, y1, x2, y2] = p12;
        let [x3, y3] = p3;
        if y1.max(y2).max(y3) * ppem_y < -0.5 - embolden {
            break;
        }
        let code = slug_root_code_cpu(x1, x2, x3);
        if code != 0 {
            let [r1, r2] = slug_solve_vert_cpu(p12, p3);
            let rx = r1 * ppem_y;
            let ry = r2 * ppem_y;
            if (code & 1) != 0 {
                let y = rx + embolden;
                ycov -= (y + 0.5).clamp(0.0, 1.0);
                ywgt = ywgt.max((1.0 - y.abs() * 2.0).clamp(0.0, 1.0));
            }
            if code > 1 {
                let y = ry - embolden;
                ycov += (y + 0.5).clamp(0.0, 1.0);
                ywgt = ywgt.max((1.0 - y.abs() * 2.0).clamp(0.0, 1.0));
            }
        }
    }

    if !xcov.is_finite() || !ycov.is_finite() {
        return 0.0;
    }
    let w_cov = (xcov * xwgt + ycov * ywgt).abs() / (xwgt + ywgt).max(1.0 / 65536.0);
    w_cov.max(xcov.abs().min(ycov.abs())).clamp(0.0, 1.0)
}

fn f32_to_u32_small(v: f32) -> u32 {
    let mut r = 0u32;
    while r < 64 && f32::from(u16::try_from(r + 1).unwrap_or(64)) <= v {
        r += 1;
    }
    r
}

#[test]
fn invalid_points_and_unachievable_tolerance_are_refused() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut path = PathBuilder::new_in(alloc);
    assert_eq!(path.move_to([f64::NAN, 0.0]), Err(UiError::InvalidGlyphTable));
    assert_eq!(path.line_to([0.0, f64::MAX]), Err(UiError::InvalidGlyphTable));
    let c = [[0.0, 0.0], [1.0, 0.0], [0.0, 1.0], [1.0, 1.0]];
    assert!(matches!(cubic_quads(c, 1e-12, alloc), Err(UiError::CapacityExceeded)));
    let tiny = [[0.0, 0.0], [1e-200, 0.0], [0.0, 1e-200], [1e-200, 1e-200]];
    assert!(matches!(cubic_quads(tiny, 1e-220, alloc), Err(UiError::CapacityExceeded)));
    assert!(cubic_quads(c, TOLERANCE, alloc).is_ok());
}

#[test]
fn bzg1_checks_map_order_and_band_records_before_upload() {
    let alloc = blaze_own::testing::heap().alloc();
    // One glyph, two code points and one curve shared by both axes.
    let words: [u32; 42] = [
        BZG1_MAGIC, BZG1_VERSION, 1, 1, 16, 24, 28, 36, 39, 42, 0, 0, 0, 0, 0, 0,
        0, 400, 0, 1000, 0, 0, 0, 2,
        65, 0, 66, BZG1_NO_OUTLINE,
        0, 0, 0x0001_0001, 0, 0, 0, 1.0f32.to_bits(), 1.0f32.to_bits(),
        0, 0x3800_3800, 0x3c00_3c00,
        0x0004_0001, 0x0005_0001, 0,
    ];
    let decode = |input: &[u32; 42]| {
        let mut bytes = [0u8; 42 * 4];
        for (dst, word) in bytes.chunks_exact_mut(4).zip(input.iter()) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        SlugFontTable::decode_bzg1(&bytes, alloc)
    };
    let Ok(table) = decode(&words) else { panic!("valid BZG1 rejected") };
    let inst = &table.instances.as_slice()[0];
    assert_eq!(table.lookup_glyph(inst, 'A'), Some(0));
    assert_eq!(table.lookup_glyph(inst, 'B'), None);
    assert_eq!(table.bands.as_slice(), &[1, 4, 1, 5, 0, 0]);
    assert_eq!(table.curves.len(), 2);

    for (index, value) in [
        (2, u32::MAX), (3, u32::MAX), (4, 25), (5, 29), (6, 37), (7, 27), (8, u32::MAX),
        (18, f32::NAN.to_bits()), (19, 0), (24, 0xd800), (26, 65),
        (30, 1), (34, f32::NAN.to_bits()), (36, 0x7c00), (39, 0x0002_0001),
        (40, 0x0006_0001), (41, 1),
    ] {
        let mut invalid = words;
        invalid[index] = value;
        assert!(matches!(decode(&invalid), Err(UiError::InvalidGlyphTable)), "word {index}");
    }
}
