//! TYPED 2D PROFILES: what an extrusion, a revolution, a loft station and a sweep take. A
//! profile lies in its own `(x, y)` plane; its field is negative inside.
//!
//! | profile | field | how it is evaluated |
//! |---|---|---|
//! | circle, rectangle, rounded rectangle | exact | a closed form in the tape |
//! | superellipse | a bound: `(|(x/a, y/b)|_e - 1) min(a, b) / L_e`, `L_e = max(1, 2^(1/e - 1/2))` | a closed form |
//! | polygon, lines-and-arcs path | exact | one `Path2` table op: distance to the nearest segment or arc, sign by crossings |
//! | NACA 4-digit | exact for its polygon | the section flattened to `points_per_side` cosine-spaced points a side, closed trailing edge |
//! | cubic Bezier path | exact for its polygon | each cubic flattened to `steps` chords |
//!
//! Every coordinate is a [`Length`] (whole nanometres); an arc's sweep is an [`Angle`]; flattened
//! points are snapped to the nanometre, so a profile's key is integers only.

use blaze_math::Vec2;
use blaze_units::{Angle, Length};

use crate::error::{CadError, NodeKind, Value, positive};
use crate::graph::m as nm;
use crate::level::Level;
use crate::placement::snap_nm;

/// A point of a profile.
pub type Point2 = [Length; 2];

/// One piece of a lines-and-arcs path, from the previous point.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Segment {
    /// A straight line to `to`.
    Line { to: Point2 },
    /// A circular arc to `to` sweeping `sweep` (positive counterclockwise), strictly between
    /// minus and plus a whole turn.
    Arc { to: Point2, sweep: Angle },
}

/// One cubic Bezier piece, from the previous point.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Cubic {
    pub c1: Point2,
    pub c2: Point2,
    pub to: Point2,
}

/// A profile as authored. The path forms are closed: the last point joins the first.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Profile<'s> {
    Circle { radius: Length },
    Rect { width: Length, height: Length },
    RoundedRect { width: Length, height: Length, radius: Length },
    Polygon { points: &'s [Point2] },
    Path { start: Point2, segments: &'s [Segment] },
    /// `|x/a|^e + |y/b|^e = 1` with half-widths `a`, `b`; `exponent >= 1` (convex).
    Superellipse { width: Length, height: Length, exponent: f64 },
    /// NACA `mptt`: `digits = [m, p, t, t]`, the chord along `+x` from the origin.
    Naca4 { digits: [u8; 4], chord: Length, points_per_side: u32 },
    Bezier { start: Point2, segments: &'s [Cubic], steps: u32 },
}

/// The closed-form profiles, as the tape lowers them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Closed {
    Circle { r: i64 },
    /// Store full sides in nm so odd sides retain the half-nm at lowering.
    Rect { w: i64, h: i64, round: i64 },
    /// Exponent in millionths.
    Superellipse { w: i64, h: i64, e_ppm: i64 },
    /// Rows `[start, start + len)` of the graph's segment table.
    Path { start: u32, len: u32 },
}

/// One row of the segment table: a line (`b == 0`) or an arc with centre `(cx, cy)`, radius `r`
/// and bulge `b = tan(sweep / 4)`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) struct Seg {
    pub x0: f64,
    pub y0: f64,
    pub x1: f64,
    pub y1: f64,
    pub cx: f64,
    pub cy: f64,
    pub r: f64,
    pub b: f64,
}

/// Values per segment row in a tape table.
pub(crate) const SEG_WIDTH: usize = 8;

impl Seg {
    pub(crate) fn to_row(self) -> [f64; SEG_WIDTH] {
        [self.x0, self.y0, self.x1, self.y1, self.cx, self.cy, self.r, self.b]
    }

    fn line(a: [i64; 2], b: [i64; 2]) -> Seg {
        let ([x0, y0], [x1, y1]) = (a.map(nm), b.map(nm));
        Seg { x0, y0, x1, y1, cx: 0.0, cy: 0.0, r: 0.0, b: 0.0 }
    }

    fn arc(a: [i64; 2], b: [i64; 2], sweep: Angle) -> Option<Seg> {
        let ([x0, y0], [x1, y1]) = (a.map(nm), b.map(nm));
        let bulge = blaze_math::tan(sweep.as_radians() / 4.0);
        if !bulge.is_finite() || bulge.abs() < f64::MIN_POSITIVE {
            return None;
        }
        let (ex, ey) = (x1 - x0, y1 - y0);
        let c = blaze_math::sqrt(ex * ex + ey * ey);
        // The centre is the chord's midpoint plus the left normal times (c/2) cot(sweep/2),
        // and cot(sweep/2) = (1 - b^2) / (2b).
        let k = (1.0 - bulge * bulge) / (2.0 * bulge) * 0.5;
        let (cx, cy) = ((x0 + x1) * 0.5 - ey * k, (y0 + y1) * 0.5 + ex * k);
        let r = c * (1.0 + bulge * bulge) / (4.0 * bulge.abs());
        if r > 0.0 && r.is_finite() && cx.is_finite() && cy.is_finite() {
            Some(Seg { x0, y0, x1, y1, cx, cy, r, b: bulge })
        } else {
            None
        }
    }
}

/// The kinds of profile, for a digest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ProfileTag {
    Circle = 1,
    Rect = 2,
    RoundedRect = 3,
    Polygon = 4,
    Path = 5,
    Superellipse = 6,
    Naca4 = 7,
    Bezier = 8,
}

/// A profile checked and reduced to integers: what the graph keeps.
pub(crate) struct Reduced {
    pub tag: ProfileTag,
    /// The authored parameters as integers (nanometres, micro-arcseconds, counts, millionths):
    /// what the digest hashes, in order.
    pub key: [i64; 4],
    pub level: Level,
    /// Half-extents box in the profile plane, metres: `[lo_x, lo_y, hi_x, hi_y]`.
    pub bounds: [f64; 4],
}

/// Checks `p`, pushes its path rows (if any) through `push_seg` and its authored points (if any)
/// through `push_key` (each value the digest must hash beyond `Reduced::key`), and returns the
/// reduced form. `most_points` bounds a path's rows.
pub(crate) fn reduce(
    p: &Profile<'_>,
    name: Option<&str>,
    most_points: u32,
    mut push_seg: impl FnMut(Seg) -> Result<(), CadError>,
    mut push_key: impl FnMut(i64) -> Result<(), CadError>,
) -> Result<(Reduced, Option<Closed>), CadError> {
    let bad = |arg, value, accepted| CadError::argument(NodeKind::Profile, name, arg, value, accepted);
    let dimensions = |width, height| {
        let w = positive(NodeKind::Profile, name, "width", width)?;
        let h = positive(NodeKind::Profile, name, "height", height)?;
        let (hw, hh) = (nm(w) * 0.5, nm(h) * 0.5);
        Ok::<_, CadError>((w, h, [-hw, -hh, hw, hh]))
    };
    let too_many = |n: u64| bad("points", Value::Count(n), "at most Limits::most_profile_points");
    // Count actual rows, including implicit closing edges. Degenerate chords
    // may disappear after grid snapping, but a Path2 table must never be empty.
    let mut rows = 0u32;
    let mut append = |seg: Seg| {
        if seg.x0 == seg.x1 && seg.y0 == seg.y1 {
            return Ok(());
        }
        if rows == most_points {
            return Err(too_many(u64::from(rows) + 1));
        }
        push_seg(seg)?;
        rows += 1;
        Ok(())
    };
    let result: Result<(Reduced, Option<Closed>), CadError> = match *p {
        Profile::Circle { radius } => {
            let r = positive(NodeKind::Profile, name, "radius", radius)?;
            let rf = nm(r);
            Ok((
                Reduced { tag: ProfileTag::Circle, key: [r, 0, 0, 0], level: Level::Exact, bounds: [-rf, -rf, rf, rf] },
                Some(Closed::Circle { r }),
            ))
        }
        Profile::Rect { width, height } => {
            let (w, h, bounds) = dimensions(width, height)?;
            Ok((
                Reduced { tag: ProfileTag::Rect, key: [w, h, 0, 0], level: Level::Exact, bounds },
                Some(Closed::Rect { w, h, round: 0 }),
            ))
        }
        Profile::RoundedRect { width, height, radius } => {
            let (w, h, bounds) = dimensions(width, height)?;
            let r = radius.as_nm();
            if r < 0 || r > w.min(h) / 2 {
                return Err(bad("radius", Value::Length(radius), "from zero to half the smaller side"));
            }
            Ok((
                Reduced { tag: ProfileTag::RoundedRect, key: [w, h, r, 0], level: Level::Exact, bounds },
                Some(Closed::Rect { w, h, round: r }),
            ))
        }
        Profile::Superellipse { width, height, exponent } => {
            let (w, h, bounds) = dimensions(width, height)?;
            if !exponent.is_finite() || !(1.0..=1000.0).contains(&exponent) {
                return Err(bad("exponent", Value::Ratio(exponent), "from 1 (a diamond) to 1000"));
            }
            let e_ppm = crate::trunc_i64(core::f64::math::round(exponent * 1e6));
            Ok((
                Reduced { tag: ProfileTag::Superellipse, key: [w, h, e_ppm, 0], level: Level::Bound, bounds },
                Some(Closed::Superellipse { w, h, e_ppm }),
            ))
        }
        Profile::Polygon { points } => {
            if points.len() < 3 {
                return Err(bad("points", Value::Count(crate::wide(points.len())), "at least 3"));
            }
            let Ok(count) = u32::try_from(points.len()) else {
                return Err(too_many(crate::wide(points.len())));
            };
            if count > most_points {
                return Err(too_many(u64::from(count)));
            }
            let mut bounds = EMPTY2;
            for (&a, &b) in points.iter().zip(points.iter().cycle().skip(1)) {
                let (pa, pb) = (a.map(Length::as_nm), b.map(Length::as_nm));
                let [x, y] = pa;
                push_key(x)?;
                push_key(y)?;
                grow2(&mut bounds, pa);
                append(Seg::line(pa, pb))?;
            }
            let n = i64::from(count);
            Ok((Reduced { tag: ProfileTag::Polygon, key: [n, 0, 0, 0], level: Level::Exact, bounds }, None))
        }
        Profile::Path { start, segments } => {
            if segments.is_empty() {
                return Err(bad("segments", Value::Count(0), "at least 1"));
            }
            let Ok(count) = u32::try_from(segments.len()) else {
                return Err(too_many(crate::wide(segments.len())));
            };
            if count > most_points {
                return Err(too_many(u64::from(count)));
            }
            let mut at = start.map(Length::as_nm);
            let first = at;
            let mut bounds = EMPTY2;
            let [x, y] = at;
            push_key(x)?;
            push_key(y)?;
            for (i, s) in segments.iter().enumerate() {
                let last = i + 1 == segments.len();
                match *s {
                    Segment::Line { to } => {
                        let to = to.map(Length::as_nm);
                        push_key(0)?;
                        let [x, y] = to;
                        push_key(x)?;
                        push_key(y)?;
                        grow2(&mut bounds, at);
                        append(Seg::line(at, to))?;
                        at = to;
                    }
                    Segment::Arc { to, sweep } => {
                        let turn = Angle::<blaze_units::Plain>::PER_TURN;
                        let s = sweep.as_microarcsec();
                        if s == 0 || s <= -turn || s >= turn {
                            return Err(bad("sweep", Value::Angle(sweep), "strictly between minus and plus a turn, not zero"));
                        }
                        let to = to.map(Length::as_nm);
                        if to == at {
                            return Err(bad("arc end", Value::Length(Length::nm(0)), "an arc whose ends differ"));
                        }
                        push_key(1)?;
                        push_key(s)?;
                        let [x, y] = to;
                        push_key(x)?;
                        push_key(y)?;
                        let seg = Seg::arc(at, to, sweep).ok_or_else(|| {
                            bad("sweep", Value::Angle(sweep), "finite arc with distinct representable ends")
                        })?;
                        grow2(&mut bounds, at);
                        // The arc stays within its circle's box.
                        grow2f(&mut bounds, [seg.cx - seg.r, seg.cy - seg.r]);
                        grow2f(&mut bounds, [seg.cx + seg.r, seg.cy + seg.r]);
                        append(seg)?;
                        at = to;
                    }
                }
                if last && at != first {
                    grow2(&mut bounds, at);
                    append(Seg::line(at, first))?;
                }
            }
            let n = i64::from(count);
            Ok((Reduced { tag: ProfileTag::Path, key: [n, 0, 0, 0], level: Level::Exact, bounds }, None))
        }
        Profile::Naca4 { digits, chord, points_per_side } => {
            let c = positive(NodeKind::Profile, name, "chord", chord)?;
            if digits.iter().any(|d| *d > 9) {
                return Err(bad("digits", Value::Count(u64::from(digits.iter().copied().max().unwrap_or(0))), "four decimal digits"));
            }
            let [d0, d1, d2, d3] = digits;
            let t = f64::from(d2 * 10 + d3) / 100.0;
            if t == 0.0 {
                return Err(bad("thickness digits", Value::Count(0), "a thickness of 1 to 99 percent"));
            }
            if points_per_side < 4 || 2 * u64::from(points_per_side) > u64::from(most_points) {
                return Err(bad("points_per_side", Value::Count(u64::from(points_per_side)), "4 or more, twice it within Limits::most_profile_points"));
            }
            let m = f64::from(d0) / 100.0;
            let pp = f64::from(d1) / 10.0;
            let cf = nm(c);
            let n = points_per_side;
            // Upper side from the trailing edge to the leading edge, then the lower side back:
            // 2n - 1 distinct points (the leading edge once), the trailing edge closed.
            let mut prev: Option<[i64; 2]> = None;
            let mut first: Option<[i64; 2]> = None;
            let mut bounds = EMPTY2;
            for k in 0..(2 * n - 1) {
                let (i, upper) = if k < n { (n - 1 - k, true) } else { (k - n + 1, false) };
                let beta = core::f64::consts::PI * f64::from(i) / f64::from(n - 1);
                let x = ((1.0 - blaze_math::cos(beta)) * 0.5).clamp(0.0, 1.0);
                let pt = naca_point(m, pp, t, x, upper);
                let q = [snap_nm(pt.x * cf), snap_nm(pt.y * cf)];
                grow2(&mut bounds, q);
                if let Some(a) = prev {
                    append(Seg::line(a, q))?;
                }
                if first.is_none() {
                    first = Some(q);
                }
                prev = Some(q);
            }
            if let (Some(a), Some(f)) = (prev, first) {
                append(Seg::line(a, f))?;
            }
            let d = i64::from(d0) * 1000 + i64::from(d1) * 100 + i64::from(d2) * 10 + i64::from(d3);
            Ok((Reduced { tag: ProfileTag::Naca4, key: [d, c, i64::from(n), 0], level: Level::Exact, bounds }, None))
        }
        Profile::Bezier { start, segments, steps } => {
            if segments.is_empty() {
                return Err(bad("segments", Value::Count(0), "at least 1"));
            }
            let Ok(count) = u32::try_from(segments.len()) else {
                return Err(too_many(crate::wide(segments.len())));
            };
            if steps == 0 || count > most_points / steps {
                return Err(bad("steps", Value::Count(u64::from(steps)), "1 or more, segments times steps within Limits::most_profile_points"));
            }
            let mut at = start.map(Length::as_nm);
            let first = at;
            let mut bounds = EMPTY2;
            let [x, y] = at;
            push_key(x)?;
            push_key(y)?;
            let metres = |[x, y]: Point2| Vec2::new(x.as_m(), y.as_m());
            for s in segments {
                let [x, y] = at;
                let p0 = Vec2::new(nm(x), nm(y));
                let [c1, c2, p3] = [s.c1, s.c2, s.to].map(metres);
                for [x, y] in [s.c1, s.c2, s.to] {
                    push_key(x.as_nm())?;
                    push_key(y.as_nm())?;
                }
                for k in 1..=steps {
                    let t = f64::from(k) / f64::from(steps);
                    let u = 1.0 - t;
                    let p = p0 * (u * u * u) + c1 * (3.0 * u * u * t) + c2 * (3.0 * u * t * t) + p3 * (t * t * t);
                    let q = if k == steps { s.to.map(Length::as_nm) } else { [snap_nm(p.x), snap_nm(p.y)] };
                    grow2(&mut bounds, at);
                    if q != at {
                        append(Seg::line(at, q))?;
                    }
                    at = q;
                }
            }
            grow2(&mut bounds, at);
            if at != first {
                append(Seg::line(at, first))?;
            }
            let n = i64::from(count);
            Ok((Reduced { tag: ProfileTag::Bezier, key: [n, i64::from(steps), 0, 0], level: Level::Exact, bounds }, None))
        }
    };
    let reduced = result?;
    if reduced.1.is_none() && rows == 0 {
        return Err(bad("points", Value::Count(0), "a nonzero segment after snapping"));
    }
    Ok(reduced)
}

const EMPTY2: [f64; 4] = [f64::INFINITY, f64::INFINITY, f64::NEG_INFINITY, f64::NEG_INFINITY];

fn grow2(b: &mut [f64; 4], p: [i64; 2]) {
    grow2f(b, p.map(nm));
}

fn grow2f(b: &mut [f64; 4], p: [f64; 2]) {
    let [x, y] = p;
    let [x0, y0, x1, y1] = *b;
    *b = [x0.min(x), y0.min(y), x1.max(x), y1.max(y)];
}

/// A point of the unit-chord NACA 4-digit section at `x` (closed trailing edge, -0.1036).
fn naca_point(m: f64, p: f64, t: f64, x: f64, upper: bool) -> Vec2 {
    let sx = blaze_math::sqrt(x);
    let yt = 5.0 * t * (0.2969 * sx - 0.1260 * x - 0.3516 * x * x + 0.2843 * x * x * x - 0.1036 * x * x * x * x);
    let (yc, dyc) = if m == 0.0 || p == 0.0 {
        (0.0, 0.0)
    } else if x < p {
        (m / (p * p) * (2.0 * p * x - x * x), 2.0 * m / (p * p) * (p - x))
    } else {
        let q = (1.0 - p) * (1.0 - p);
        (m / q * ((1.0 - 2.0 * p) + 2.0 * p * x - x * x), 2.0 * m / q * (p - x))
    };
    let th = blaze_math::atan(dyc);
    let (s, c) = blaze_math::sin_cos(th);
    if upper { Vec2::new(x - yt * s, yc + yt * c) } else { Vec2::new(x + yt * s, yc - yt * c) }
}

/// The signed distance from `(x, y)` to the closed path of `rows` (each [`SEG_WIDTH`] values),
/// and the unit direction of its gradient. Lines and arcs; the sign is by crossings of the
/// chords, with each arc's circular segment flipping it.
pub(crate) fn path_field(rows: &[f64], x: f64, y: f64) -> (f64, f64, f64) {
    if !x.is_finite() || !y.is_finite() {
        return (f64::NAN, 0.0, 0.0);
    }
    // Path coordinates are bounded by the nm grid and arc radii by the
    // microarcsecond sweep grid (< 1e23 m). Beyond this threshold their
    // contribution is below one ulp and squared distances could overflow.
    let scale = x.abs().max(y.abs());
    if scale > 1e150 {
        let (sx, sy) = (x / scale, y / scale);
        let norm = blaze_math::sqrt(sx * sx + sy * sy);
        return ((scale * norm).min(f64::MAX), sx / norm, sy / norm);
    }
    let mut best = f64::INFINITY;
    let (mut dx, mut dy) = (0.0, 0.0);
    let mut inside = false;
    let mut consider = |d2: f64, vx: f64, vy: f64, best: &mut f64| {
        if d2 < *best {
            *best = d2;
            dx = vx;
            dy = vy;
        }
    };
    for r in rows.chunks_exact(SEG_WIDTH) {
        let &[x0, y0, x1, y1, cx, cy, rad, b] = r else {
            return (f64::NAN, 0.0, 0.0);
        };
        if (y0 > y) != (y1 > y) {
            let xi = x0 + ((y - y0) / (y1 - y0)) * (x1 - x0);
            if x < xi {
                inside = !inside;
            }
        }
        let (ex, ey) = (x1 - x0, y1 - y0);
        if b == 0.0 {
            let (px, py) = (x - x0, y - y0);
            let ee = ex * ex + ey * ey;
            let t = if ee > 0.0 { (px * ex + py * ey).clamp(0.0, ee) / ee } else { 0.0 };
            let (qx, qy) = (px - ex * t, py - ey * t);
            consider(qx * qx + qy * qy, qx, qy, &mut best);
        } else {
            let (qx, qy) = (x - cx, y - cy);
            let (ax, ay, bx, by) = if b > 0.0 { (x0 - cx, y0 - cy, x1 - cx, y1 - cy) } else { (x1 - cx, y1 - cy, x0 - cx, y0 - cy) };
            let cross = |ux: f64, uy: f64, vx: f64, vy: f64| ux * vy - uy * vx;
            let in_sector = if b.abs() <= 1.0 {
                cross(ax, ay, qx, qy) >= 0.0 && cross(qx, qy, bx, by) >= 0.0
            } else {
                !(cross(bx, by, qx, qy) > 0.0 && cross(qx, qy, ax, ay) > 0.0)
            };
            let qq = qx * qx + qy * qy;
            let ql = blaze_math::sqrt(qq);
            if in_sector && ql.is_finite() && ql > 0.0 {
                let gap = ql - rad;
                consider(gap * gap, qx / ql * gap, qy / ql * gap, &mut best);
            } else {
                consider((x - x0) * (x - x0) + (y - y0) * (y - y0), x - x0, y - y0, &mut best);
                consider((x - x1) * (x - x1) + (y - y1) * (y - y1), x - x1, y - y1, &mut best);
            }
            let side = ex * (y - y0) - ey * (x - x0);
            let bulge_side = if b > 0.0 { side < 0.0 } else { side > 0.0 };
            if qq < rad * rad && bulge_side {
                inside = !inside;
            }
        }
    }
    let d = blaze_math::sqrt(best);
    let (gx, gy) = if d.is_finite() && d > 0.0 { (dx / d, dy / d) } else { (0.0, 0.0) };
    if inside { (-d, -gx, -gy) } else { (d, gx, gy) }
}
