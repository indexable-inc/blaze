//! Spatial feature regions and fidelity zones shared by the mesher ([`crate::contour`]),
//! simplifier ([`crate::simplify`]), fidelity checker, and export preview renderer.
//!
//! Marking a keyhole, bevel edge, or mating surface with a [`FeatureRegion`] lets every stage
//! focus precision, geometry preservation, tolerance checking, and preview highlighting right on
//! that feature without blowing up triangle counts or simplification time across the rest of the
//! part.

#![blaze::sans_io]

use blaze_math::{Aabb3, Vec3};
use blaze_units::Length;

/// Exact 3D spatial region identifying a critical geometric feature (keyhole, bevel, mating
/// surface, boss, or slot) in a part's local coordinate frame.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum FeatureRegion {
    /// Axis-aligned bounding box (for example a carved keyhole solid's bounds or a mating pad).
    Box(Aabb3),
    /// Sphere centered at `center` with `radius` (ideal for bolt holes, pins, or keyhole bores).
    Ball { center: Vec3, radius: Length },
    /// Swept capsule along segment `a..=b` with `radius` (ideal for bevel edges, keyhole slots,
    /// rabbets, and French-cleat mating seams).
    Capsule { a: Vec3, b: Vec3, radius: Length },
}

fn finite(p: Vec3) -> bool {
    p.x.is_finite() && p.y.is_finite() && p.z.is_finite()
}

// Reject out-of-segment parameters before division, even for tiny segments.
fn segment_parameter(num: f64, den: f64) -> Option<f64> {
    if den.is_finite() && den != 0.0 && (den.min(0.0)..=den.max(0.0)).contains(&num) {
        Some(num / den)
    } else {
        None
    }
}

impl FeatureRegion {
    /// Zone inputs must have finite coordinates. Check capsule endpoints directly:
    /// coordinate-wise min/max can discard a NaN before the bounds are examined.
    pub(crate) fn is_valid(&self) -> bool {
        match *self {
            FeatureRegion::Box(b) => finite(b.lo) && finite(b.hi) && !b.is_empty(),
            FeatureRegion::Ball { center, radius } => finite(center) && radius >= Length::ZERO,
            FeatureRegion::Capsule { a, b, radius } => {
                let d = b - a;
                finite(a) && finite(b) && d.dot(d).is_finite() && radius >= Length::ZERO
            }
        }
    }

    /// Axis-aligned bounding box enclosing this region.
    #[inline]
    pub fn aabb(&self) -> Aabb3 {
        match *self {
            FeatureRegion::Box(b) => b,
            FeatureRegion::Ball { center, radius } => {
                let r = radius.as_m().max(0.0);
                let ext = Vec3::new(r, r, r);
                Aabb3::new(center - ext, center + ext)
            }
            FeatureRegion::Capsule { a, b, radius } => {
                let r = radius.as_m().max(0.0);
                let ext = Vec3::new(r, r, r);
                Aabb3::new(a.min(b) - ext, a.max(b) + ext)
            }
        }
    }

    /// Expand this region outward by `margin` on every side. Negative margins and radii
    /// count as zero. Radii add in whole nanometres and saturate at `i64::MAX` nm.
    #[inline]
    pub fn pad(&self, margin: Length) -> FeatureRegion {
        let margin = margin.max(Length::ZERO);
        let padded = |radius: Length| Length::nm(radius.as_nm().max(0).saturating_add(margin.as_nm()));
        match *self {
            FeatureRegion::Box(b) => {
                let ext = Vec3::splat(margin.as_m());
                FeatureRegion::Box(Aabb3::new(b.lo - ext, b.hi + ext))
            }
            FeatureRegion::Ball { center, radius } => {
                FeatureRegion::Ball { center, radius: padded(radius) }
            }
            FeatureRegion::Capsule { a, b, radius } => {
                FeatureRegion::Capsule { a, b, radius: padded(radius) }
            }
        }
    }

    /// Exact Euclidean signed distance (metres) from `p` to the region boundary: `<= 0.0` inside,
    /// `> 0.0` outside.
    #[inline]
    pub fn signed_distance(&self, p: Vec3) -> f64 {
        if !finite(p) {
            return f64::INFINITY;
        }
        match *self {
            FeatureRegion::Box(b) => {
                // Distances to planes also work for unbounded slabs, where centre ± half
                // would subtract infinities. The empty set has no nearest point.
                if b.is_empty() {
                    return f64::INFINITY;
                }
                let q = (b.lo - p).max(p - b.hi);
                let out = Vec3::new(q.x.max(0.0), q.y.max(0.0), q.z.max(0.0)).length();
                let inside = q.x.max(q.y).max(q.z).min(0.0);
                out + inside
            }
            FeatureRegion::Ball { center, radius } => {
                if !finite(center) {
                    return f64::INFINITY;
                }
                (p - center).length() - radius.as_m().max(0.0)
            }
            FeatureRegion::Capsule { a, b, radius } => {
                let ab = b - a;
                let denom = ab.dot(ab);
                if !denom.is_finite() {
                    return f64::INFINITY;
                }
                if denom == 0.0 {
                    return (p - a).length() - radius.as_m().max(0.0);
                }
                let num = (p - a).dot(ab);
                if !num.is_finite() {
                    return f64::INFINITY;
                }
                let t = num.clamp(0.0, denom) / denom;
                let closest = a + ab * t;
                (p - closest).length() - radius.as_m().max(0.0)
            }
        }
    }

    /// True when `p` lies inside or on the boundary of this region.
    #[inline]
    pub fn contains(&self, p: Vec3) -> bool {
        self.signed_distance(p) <= 0.0
    }

    /// Conservative intersection test. Capsule bounds include the expanded box's corners.
    #[inline]
    pub fn intersects_aabb(&self, box3: &Aabb3) -> bool {
        let mine = self.aabb();
        if mine.is_empty() || box3.is_empty()
            || mine.hi.x < box3.lo.x
            || mine.lo.x > box3.hi.x
            || mine.hi.y < box3.lo.y
            || mine.lo.y > box3.hi.y
            || mine.hi.z < box3.lo.z
            || mine.lo.z > box3.hi.z
        {
            return false;
        }
        match *self {
            FeatureRegion::Box(_) => true,
            FeatureRegion::Ball { center, radius } => {
                let r = radius.as_m().max(0.0);
                let clamped = clamp_point_to_aabb(center, box3);
                let d = center - clamped;
                d.dot(d) <= r * r
            }
            FeatureRegion::Capsule { a, b, radius } => {
                let r = radius.as_m().max(0.0);
                // Every Euclidean contact is also in the radius-expanded slabs, including
                // very short segments whose squared length would round to zero.
                let expanded = Aabb3::new(box3.lo - Vec3::new(r, r, r), box3.hi + Vec3::new(r, r, r));
                segment_hits_aabb(a, b, &expanded)
            }
        }
    }

    /// True when triangle `(a, b, c)` overlaps or touches this region.
    #[inline]
    pub fn intersects_triangle(&self, a: Vec3, b: Vec3, c: Vec3) -> bool {
        if !finite(a) || !finite(b) || !finite(c) {
            return false;
        }
        let tb = Aabb3::new(a.min(b).min(c), a.max(b).max(c));
        if !self.intersects_aabb(&tb) {
            return false;
        }
        match *self {
            FeatureRegion::Box(bx) => {
                // Separating axes: the three box normals were tested above. Test the
                // triangle normal and each triangle edge crossed with each box edge.
                let clipped = bx.intersect(&tb);
                let separated = |axis: Vec3| {
                    // Project relative to the supporting corners directly. Reconstructing
                    // them as centre ± half can round a touching corner out of the box.
                    let lo = clipped.lo;
                    let hi = clipped.hi;
                    let low = Vec3::new(
                        if axis.x < 0.0 { hi.x } else { lo.x },
                        if axis.y < 0.0 { hi.y } else { lo.y },
                        if axis.z < 0.0 { hi.z } else { lo.z },
                    );
                    let high = Vec3::new(
                        if axis.x < 0.0 { lo.x } else { hi.x },
                        if axis.y < 0.0 { lo.y } else { hi.y },
                        if axis.z < 0.0 { lo.z } else { hi.z },
                    );
                    [a, b, c].iter().all(|&p| (p - high).dot(axis) > 0.0)
                        || [a, b, c].iter().all(|&p| (p - low).dot(axis) < 0.0)
                };
                if separated((b - a).cross(c - a)) {
                    return false;
                }
                for e in [b - a, c - b, a - c] {
                    if separated(Vec3::new(0.0, e.z, -e.y))
                        || separated(Vec3::new(-e.z, 0.0, e.x))
                        || separated(Vec3::new(e.y, -e.x, 0.0))
                    {
                        return false;
                    }
                }
                true
            }
            FeatureRegion::Ball { center, radius } => {
                let r = radius.as_m().max(0.0);
                let cp = closest_point_on_triangle(center, a, b, c).point;
                (cp - center).dot(cp - center) <= r * r
            }
            FeatureRegion::Capsule { a: sa, b: sb, radius } => {
                let r = radius.as_m().max(0.0);
                let r2 = r * r;
                // The minimum occurs at an endpoint, a triangle vertex, an interior
                // edge/segment pair or a crossing of the triangle face. Parallel pairs
                // attain the same minimum at a boundary.
                for p in [sa, sb] {
                    let delta = closest_point_on_triangle(p, a, b, c).point - p;
                    if delta.dot(delta) <= r2 {
                        return true;
                    }
                }
                let d = sb - sa;
                for (p, q) in [(a, b), (b, c), (c, a)] {
                    if self.contains(p) {
                        return true;
                    }
                    let e = q - p;
                    let n = d.cross(e);
                    let denom = n.dot(n);
                    if let (Some(t), Some(u)) = (
                        segment_parameter((p - sa).cross(e).dot(n), denom),
                        segment_parameter((p - sa).cross(d).dot(n), denom),
                    ) {
                        let delta = (sa + d * t) - (p + e * u);
                        if delta.dot(delta) <= r2 {
                            return true;
                        }
                    }
                }
                let n = (b - a).cross(c - a);
                let denom = d.dot(n);
                let Some(t) = segment_parameter((a - sa).dot(n), denom) else {
                    return false;
                };
                let p = sa + d * t;
                (b - a).cross(p - a).dot(n) >= 0.0
                    && (c - b).cross(p - b).dot(n) >= 0.0
                    && (a - c).cross(p - c).dot(n) >= 0.0
            }
        }
    }

    /// Characteristic smallest diameter of this region (metres), useful for automatic local
    /// meshing refinement when `min_feature` is not stated explicitly.
    #[inline]
    pub fn minor_extent_m(&self) -> f64 {
        match *self {
            FeatureRegion::Box(b) => {
                let d = b.hi - b.lo;
                d.x.min(d.y).min(d.z).max(0.0)
            }
            FeatureRegion::Ball { radius, .. } | FeatureRegion::Capsule { radius, .. } => (radius.as_m() * 2.0).max(0.0),
        }
    }
}

/// How strongly the mesher and simplifier protect a spatial feature zone.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FeatureProtect {
    /// Preserve tighter error and normal tolerances and bias QEM collapse priority so non-critical
    /// areas absorb triangle-budget reduction first.
    Critical,
    /// Hard-protected: never relax this feature's error ceiling even during Phase-2 budget
    /// reduction (stops with [`crate::Stop::ErrorCeiling`] rather than sacrificing the feature).
    Pinned,
}

/// Spatial fidelity zone passed to the mesher ([`crate::MeshOpts::zones`]) and simplifier
/// ([`crate::DecimateOpts::zones`]) to preserve extra geometry around critical features.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct FeatureZone {
    pub region: FeatureRegion,
    /// Tighter geometric error target inside this region (`None` inherits part tolerance).
    pub max_error: Option<Length>,
    /// Tighter local octree feature cell ceiling inside this region (`None` derives from
    /// `max_error` when present).
    pub min_feature: Option<Length>,
    /// Tighter single-step normal-turn guard during simplification as `cos²(max_turn)` (e.g.
    /// `cos²(12°) ≈ 0.956`). `None` uses the simplifier's default guard.
    pub min_cos_sq: Option<f64>,
    /// QEM heap cost multiplier (`>= 1.0`) so non-critical faces collapse before this feature when
    /// competing for a triangle budget.
    pub cost_weight: f64,
    /// Protection policy during Phase-2 budget reduction.
    pub protect: FeatureProtect,
}

/// `cos²(12°)`: normal-turn guard for grooves and narrow channels.
const COS_SQ_12_DEG: f64 = 0.956_772_728_821_300_4;
/// `cos²(10°)`: normal-turn guard for bevels and rounded fillets.
const COS_SQ_10_DEG: f64 = 0.969_846_310_392_954_2;

impl FeatureZone {
    /// Construct a critical protection zone with sensible priority weighting (`16×` for
    /// [`FeatureProtect::Critical`], `64×` for [`FeatureProtect::Pinned`]).
    #[inline]
    pub const fn new(region: FeatureRegion, protect: FeatureProtect) -> FeatureZone {
        FeatureZone {
            region,
            max_error: None,
            min_feature: None,
            min_cos_sq: None,
            cost_weight: match protect {
                FeatureProtect::Critical => 16.0,
                FeatureProtect::Pinned => 64.0,
            },
            protect,
        }
    }

    /// Physical-dimension zone for a groove, slot, or rabbet of `width` and `depth`: resolves
    /// at least 3 cells across the width (`min_feature = width / 3`), bounds geometric error to
    /// `min(width / 8, depth / 5)`, and guards normal turns at `12°`.
    #[inline]
    pub fn for_groove(region: FeatureRegion, width: Length, depth: Length, protect: FeatureProtect) -> FeatureZone {
        let w = width.max(Length::ZERO);
        let d = depth.max(Length::ZERO);
        let mut zone = FeatureZone::new(region, protect);
        zone.min_feature = Some(w / 3.0);
        zone.max_error = Some((w / 8.0).min(d / 5.0));
        zone.min_cos_sq = Some(COS_SQ_12_DEG);
        zone
    }

    /// Physical-dimension zone for a bevel or fillet of `radius`: resolves `radius / 2` cells,
    /// bounds chord sagitta to `radius * 0.035` (~15° arc segments), and guards normal turns at
    /// `10°`.
    #[inline]
    pub fn for_bevel(region: FeatureRegion, radius: Length, protect: FeatureProtect) -> FeatureZone {
        let r = radius.max(Length::ZERO);
        let mut zone = FeatureZone::new(region, protect);
        zone.min_feature = Some(r / 2.0);
        zone.max_error = Some(r * 0.035);
        zone.min_cos_sq = Some(COS_SQ_10_DEG);
        zone
    }

    /// Physical-dimension zone for a mating seam or shadow gap (`gap` wide, `depth` deep):
    /// always [`FeatureProtect::Pinned`] so budget decimation never relaxes the seam, with
    /// `min_feature = gap / 2.5` and `max_error = min(gap / 6, depth / 4)`.
    #[inline]
    pub fn for_seam(region: FeatureRegion, gap: Length, depth: Length) -> FeatureZone {
        let g = gap.max(Length::ZERO);
        let d = depth.max(Length::ZERO);
        let mut zone = FeatureZone::new(region, FeatureProtect::Pinned);
        zone.min_feature = Some(g / 2.5);
        zone.max_error = Some((g / 6.0).min(d / 4.0));
        zone
    }

    /// Physical-dimension zone for engraved/embossed stencils or markings of `stroke_width`:
    /// resolves `stroke_width / 2` cells and bounds error to `stroke_width / 8`.
    #[inline]
    pub fn for_stencil(region: FeatureRegion, stroke_width: Length) -> FeatureZone {
        let sw = stroke_width.max(Length::ZERO);
        let mut zone = FeatureZone::new(region, FeatureProtect::Critical);
        zone.min_feature = Some(sw / 2.0);
        zone.max_error = Some(sw / 8.0);
        zone
    }
}

#[inline]
fn clamp_point_to_aabb(p: Vec3, b: &Aabb3) -> Vec3 {
    Vec3::new(p.x.clamp(b.lo.x, b.hi.x), p.y.clamp(b.lo.y, b.hi.y), p.z.clamp(b.lo.z, b.hi.z))
}

#[inline]
fn segment_hits_aabb(a: Vec3, b: Vec3, bx: &Aabb3) -> bool {
    let d = b - a;
    if !finite(d) {
        return false;
    }
    let mut tmin = 0.0f64;
    let mut tmax = 1.0f64;
    for (o, dir, lo, hi) in [(a.x, d.x, bx.lo.x, bx.hi.x), (a.y, d.y, bx.lo.y, bx.hi.y), (a.z, d.z, bx.lo.z, bx.hi.z)] {
        if dir == 0.0 {
            if o < lo || o > hi {
                return false;
            }
        } else {
            // Clip slabs to the segment before dividing by a possibly tiny direction.
            let min = dir.min(0.0);
            let max = dir.max(0.0);
            let start = (lo - o).max(min);
            let end = (hi - o).min(max);
            if start > end {
                return false;
            }
            let mut t0 = start / dir;
            let mut t1 = end / dir;
            if t0 > t1 {
                core::mem::swap(&mut t0, &mut t1);
            }
            tmin = tmin.max(t0);
            tmax = tmax.min(t1);
            if tmin > tmax {
                return false;
            }
        }
    }
    true
}

/// Voronoi region of triangle `(a, b, c)` containing the closest point to a query.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TriangleRegion {
    Face,
    VertA,
    VertB,
    VertC,
    EdgeAB,
    EdgeBC,
    EdgeCA,
}

/// Closest point on triangle `(a, b, c)` together with its non-negative barycentric coordinates
/// (`[w_a, w_b, w_c]`, summing to `1.0`) and Voronoi [`TriangleRegion`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct ClosestTrianglePoint {
    pub point: Vec3,
    pub bary: [f64; 3],
    pub region: TriangleRegion,
}

/// Exact Voronoi-region closest point on triangle `(a, b, c)` to query point `p` (Ericson,
/// *Real-Time Collision Detection*, §5.1.5). For non-finite input use the first finite
/// vertex, or return vertex `c` unchanged if none is finite.
#[inline]
pub fn closest_point_on_triangle(p: Vec3, a: Vec3, b: Vec3, c: Vec3) -> ClosestTrianglePoint {
    if !finite(a) || !finite(b) || !finite(c) || !finite(p) {
        if finite(a) {
            return ClosestTrianglePoint { point: a, bary: [1.0, 0.0, 0.0], region: TriangleRegion::VertA };
        }
        if finite(b) {
            return ClosestTrianglePoint { point: b, bary: [0.0, 1.0, 0.0], region: TriangleRegion::VertB };
        }
        return ClosestTrianglePoint { point: c, bary: [0.0, 0.0, 1.0], region: TriangleRegion::VertC };
    }
    let ab = b - a;
    let ac = c - a;
    let ap = p - a;
    let d1 = ab.dot(ap);
    let d2 = ac.dot(ap);
    if d1 <= 0.0 && d2 <= 0.0 {
        return ClosestTrianglePoint { point: a, bary: [1.0, 0.0, 0.0], region: TriangleRegion::VertA };
    }

    let bp = p - b;
    let d3 = ab.dot(bp);
    let d4 = ac.dot(bp);
    if d3 >= 0.0 && d4 <= d3 {
        return ClosestTrianglePoint { point: b, bary: [0.0, 1.0, 0.0], region: TriangleRegion::VertB };
    }

    let vc = d1 * d4 - d3 * d2;
    if vc <= 0.0 && d1 >= 0.0 && d3 <= 0.0 && d1 > d3 && (d1 - d3).is_finite() {
        let v = d1 / (d1 - d3);
        return ClosestTrianglePoint { point: a + ab * v, bary: [1.0 - v, v, 0.0], region: TriangleRegion::EdgeAB };
    }

    let cp = p - c;
    let d5 = ab.dot(cp);
    let d6 = ac.dot(cp);
    if d6 >= 0.0 && d5 <= d6 {
        return ClosestTrianglePoint { point: c, bary: [0.0, 0.0, 1.0], region: TriangleRegion::VertC };
    }

    let vb = d5 * d2 - d1 * d6;
    if vb <= 0.0 && d2 >= 0.0 && d6 <= 0.0 && d2 > d6 && (d2 - d6).is_finite() {
        let w = d2 / (d2 - d6);
        return ClosestTrianglePoint { point: a + ac * w, bary: [1.0 - w, 0.0, w], region: TriangleRegion::EdgeCA };
    }

    let va = d3 * d6 - d5 * d4;
    if va <= 0.0 && d4 >= d3 && d5 >= d6 && (d4 > d3 || d5 > d6) {
        let num = d4 - d3;
        let denom = num + (d5 - d6);
        if let Some(w) = segment_parameter(num, denom) {
            return ClosestTrianglePoint { point: b + (c - b) * w, bary: [0.0, 1.0 - w, w], region: TriangleRegion::EdgeBC };
        }
    }

    let sum = va + vb + vc;
    if !(sum > 0.0 && sum.is_finite() && va >= 0.0 && vb >= 0.0 && vc >= 0.0) {
        // The face collapsed (or its signed subareas cancelled). Its boundary is three
        // closed segments. Compare their projections instead of inventing a face hit.
        use TriangleRegion::{EdgeAB, EdgeBC, EdgeCA, VertA, VertB, VertC};
        let mut best = ClosestTrianglePoint { point: a, bary: [1.0, 0.0, 0.0], region: VertA };
        let mut distance_sq = ap.dot(ap);
        for (start, end, from, to, edge) in [
            (a, b, VertA, VertB, EdgeAB),
            (b, c, VertB, VertC, EdgeBC),
            (c, a, VertC, VertA, EdgeCA),
        ] {
            let d = end - start;
            let len_sq = d.dot(d);
            let num = (p - start).dot(d);
            if len_sq > 0.0 && len_sq.is_finite() && num.is_finite() {
                let t = num.clamp(0.0, len_sq) / len_sq;
                let point = start + d * t;
                let delta = p - point;
                let sq = delta.dot(delta);
                if sq < distance_sq {
                    distance_sq = sq;
                    let bary = if edge == EdgeAB {
                        [1.0 - t, t, 0.0]
                    } else if edge == EdgeBC {
                        [0.0, 1.0 - t, t]
                    } else {
                        [t, 0.0, 1.0 - t]
                    };
                    let region = if t == 0.0 { from } else if t == 1.0 { to } else { edge };
                    best = ClosestTrianglePoint { point, bary, region };
                }
            }
        }
        return best;
    }
    let v = vb / sum;
    let w = vc / sum;
    let u = (1.0 - v - w).max(0.0);
    ClosestTrianglePoint { point: a + ab * v + ac * w, bary: [u, v, w], region: TriangleRegion::Face }
}
