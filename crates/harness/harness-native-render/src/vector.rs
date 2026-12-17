//! SVG path data, the one parser: `d` (M L H V C S Q T A Z, absolute and relative; arcs become cubics) read into
//! absolute [`Seg`]s once, then flattened into polylines in output points at draw time ([`flatten`]), with as many pieces
//! as the curve needs at the scale it lands at. The brand marks (icons.rs) feed the same segments to Slug's PathBuilder;
//! a `Vector` node's fill (`PathInst`) and stroke (`LineInst`) take the flattened rings.
//!
//! A sans-IO core: the segments and rings are in the caller's allocator, and a refusal is a [`PathError`] naming the
//! byte and what was wrong there.
use blaze_own::{Alloc, Vec};
use blaze_text::{Put, Show, Shown, Writes};
use crate::numeric::to_u32;

/// One element of a path, every point absolute (user units, y down).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Seg {
    Move([f64; 2]),
    Line([f64; 2]),
    Quad([f64; 2], [f64; 2]),
    Cubic([f64; 2], [f64; 2], [f64; 2]),
    Close,
}

/// One subpath flattened: its points in output units, and whether it closes (a `Z`), which a stroke draws back to the
/// start. A fill closes every subpath.
#[derive(Clone, PartialEq)]
pub struct Ring<'a> {
    pub pts: Vec<[f32; 2], Alloc<'a>>,
    pub closed: bool,
}

impl<'a> Ring<'a> {
    /// No points, open.
    #[must_use]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Ring { pts: Vec::new_in(alloc), closed: false }
    }
}

/// Why path data does not read, and the byte it stopped at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathError {
    /// The byte of `d` the reading stopped at.
    pub at: usize,
    pub why: PathWhy,
}

/// What was wrong at [`PathError::at`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathWhy {
    /// The data's first token is not a command letter.
    NoCommandFirst,
    /// A number was wanted and what is there does not read as one.
    BadNumber,
    /// An arc's flag is not `0` or `1`.
    BadArcFlag,
    /// A letter that is no SVG path command.
    UnknownCommand { command: u8 },
    /// Input after the last command's arguments that is neither a number nor a command.
    Stray,
}

impl Show for PathError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self.why {
            PathWhy::NoCommandFirst => out.str("path data does not start with a command"),
            PathWhy::BadNumber => out.str("bad number at byte ").int(self.at),
            PathWhy::BadArcFlag => out.str("bad arc flag at byte ").int(self.at),
            PathWhy::UnknownCommand { command } => out.str("unknown command ").debug(&char::from(command)).str(" at byte ").int(self.at),
            PathWhy::Stray => out.str("stray input at byte ").int(self.at),
        };
    }
}

/// The bridge `{}` users need: the text is `Show`'s.
impl core::fmt::Display for PathError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for PathError {}

/// A tokenizer over SVG path data: commands, numbers (`-.5.5` is two), and arc flags (one digit each, `00` is two).
struct Lexer<'a> {
    s: &'a [u8],
    i: usize,
}

impl Lexer<'_> {
    fn skip(&mut self) {
        while self.s.get(self.i).is_some_and(|&b| b.is_ascii_whitespace() || b == b',') {
            self.i += 1;
        }
    }

    fn command(&mut self) -> Option<u8> {
        self.skip();
        let c = *self.s.get(self.i)?;
        c.is_ascii_alphabetic().then(|| {
            self.i += 1;
            c
        })
    }

    /// Another number follows (a command's next set of arguments).
    fn more(&mut self) -> bool {
        self.skip();
        self.s.get(self.i).is_some_and(|c| c.is_ascii_digit() || matches!(c, b'-' | b'+' | b'.'))
    }

    fn number(&mut self) -> Result<f64, PathError> {
        self.skip();
        let start = self.i;
        let at = |i: usize| self.s.get(i).copied().unwrap_or(0);
        let mut i = self.i;
        if matches!(at(i), b'-' | b'+') {
            i += 1;
        }
        let mut dot = false;
        while at(i).is_ascii_digit() || (at(i) == b'.' && !dot) {
            dot |= at(i) == b'.';
            i += 1;
        }
        if matches!(at(i), b'e' | b'E')
            && (at(i + 1).is_ascii_digit()
                || (matches!(at(i + 1), b'-' | b'+') && at(i + 2).is_ascii_digit()))
        {
            i += 2;
            while at(i).is_ascii_digit() {
                i += 1;
            }
        }
        self.i = i;
        let invalid = || PathError { at: start, why: PathWhy::BadNumber };
        let bytes = self.s.get(start..i).ok_or_else(invalid)?;
        let text = core::str::from_utf8(bytes).map_err(|_| invalid())?;
        blaze_text::parse_all::<f64>(text).map_err(|_| invalid())
    }

    fn flag(&mut self) -> Result<bool, PathError> {
        self.skip();
        let c = self.s.get(self.i).copied();
        self.i += 1;
        match c {
            Some(b'0') => Ok(false),
            Some(b'1') => Ok(true),
            Some(_) | None => Err(PathError { at: self.i - 1, why: PathWhy::BadArcFlag }),
        }
    }
}

/// SVG path data `d` as absolute segments, in `alloc`.
///
/// # Errors
/// The byte where it stops making sense, and why ([`PathError`]).
pub fn segments<'a>(d: &str, alloc: Alloc<'a>) -> Result<Vec<Seg, Alloc<'a>>, PathError> {
    let mut lx = Lexer { s: d.as_bytes(), i: 0 };
    let mut out = Vec::new_in(alloc);
    if d.trim().is_empty() {
        return Ok(out);
    }
    let (mut cur, mut start) = ([0.0f64; 2], [0.0f64; 2]);
    // The last curve's second control point (for S and T), and which kind it was.
    let mut last_c: Option<(u8, [f64; 2])> = None;
    let mut cmd = lx.command().ok_or(PathError { at: 0, why: PathWhy::NoCommandFirst })?;
    loop {
        let rel = cmd.is_ascii_lowercase();
        let up = cmd.to_ascii_uppercase();
        let [x, y] = cur;
        let [bx, by] = if rel { cur } else { [0.0, 0.0] };
        let pt = |lx: &mut Lexer<'_>| -> Result<[f64; 2], PathError> {
            Ok([bx + lx.number()?, by + lx.number()?])
        };
        let reflect = |kind: u8| match last_c {
            Some((k, [cx, cy])) if k == kind => [2.0 * x - cx, 2.0 * y - cy],
            Some(_) | None => cur,
        };
        match up {
            b'M' => {
                let p = pt(&mut lx)?;
                out.push(Seg::Move(p));
                (cur, start) = (p, p);
                last_c = None;
                // Further pairs after a moveto are linetos.
                cmd = if rel { b'l' } else { b'L' };
                if lx.more() {
                    continue;
                }
            }
            b'L' => {
                let p = pt(&mut lx)?;
                out.push(Seg::Line(p));
                cur = p;
                last_c = None;
            }
            b'H' => {
                cur = [lx.number()? + bx, y];
                out.push(Seg::Line(cur));
                last_c = None;
            }
            b'V' => {
                cur = [x, lx.number()? + by];
                out.push(Seg::Line(cur));
                last_c = None;
            }
            b'C' | b'S' => {
                let c1 = if up == b'C' { pt(&mut lx)? } else { reflect(b'C') };
                let c2 = pt(&mut lx)?;
                let p = pt(&mut lx)?;
                out.push(Seg::Cubic(c1, c2, p));
                cur = p;
                last_c = Some((b'C', c2));
            }
            b'Q' | b'T' => {
                let c = if up == b'Q' { pt(&mut lx)? } else { reflect(b'Q') };
                let p = pt(&mut lx)?;
                out.push(Seg::Quad(c, p));
                cur = p;
                last_c = Some((b'Q', c));
            }
            b'A' => {
                let (rx, ry, rot) = (lx.number()?, lx.number()?, lx.number()?);
                let (large, sweep) = (lx.flag()?, lx.flag()?);
                let p = pt(&mut lx)?;
                arc_cubics(cur, [rx, ry], rot, large, sweep, p, &mut out);
                cur = p;
                last_c = None;
            }
            b'Z' => {
                out.push(Seg::Close);
                cur = start;
                last_c = None;
            }
            _ => return Err(PathError { at: lx.i.saturating_sub(1), why: PathWhy::UnknownCommand { command: cmd } }),
        }
        if up != b'Z' && lx.more() {
            continue;
        }
        match lx.command() {
            Some(c) => cmd = c,
            None if lx.i >= lx.s.len() => break,
            None => return Err(PathError { at: lx.i, why: PathWhy::Stray }),
        }
    }
    Ok(out)
}

/// The subpaths of `segs` as polylines, in `alloc`: each point taken through `to` (user units to output points), curves
/// cut into pieces no further than `tol` output points from the curve (measured after `to`, so a curve drawn small takes
/// few). A subpath of one point is dropped; at most `max_pts` points come out in all (the rest of the path is cut, and
/// `cut` says so).
pub fn flatten<'a>(
    segs: &[Seg],
    to: impl Fn([f64; 2]) -> [f32; 2],
    tol: f32,
    max_pts: usize,
    alloc: Alloc<'a>,
) -> (Vec<Ring<'a>, Alloc<'a>>, bool) {
    let mut rings: Vec<Ring<'a>, Alloc<'a>> = Vec::new_in(alloc);
    let mut cur = Ring::new_in(alloc);
    let (mut at, mut start) = ([0.0f64; 2], [0.0f64; 2]);
    let mut total = 0usize;
    let mut cut = false;
    let tol = f64::from(tol.max(0.01));
    let end = |cur: &mut Ring<'a>, rings: &mut Vec<Ring<'a>, Alloc<'a>>| {
        if cur.pts.len() >= 2 {
            rings.push(core::mem::replace(cur, Ring::new_in(alloc)));
        } else {
            cur.pts.clear();
            cur.closed = false;
        }
    };
    let push = |cur: &mut Ring<'a>, p: [f32; 2], total: &mut usize, cut: &mut bool| {
        if *total >= max_pts {
            *cut = true;
            return;
        }
        if cur.pts.last() != Some(&p) {
            cur.pts.push(p);
            *total += 1;
        }
    };
    let dist = |[ax, ay]: [f32; 2], [bx, by]: [f32; 2]| f64::from((ax - bx).hypot(ay - by));
    for s in segs {
        match *s {
            Seg::Move(p) => {
                end(&mut cur, &mut rings);
                push(&mut cur, to(p), &mut total, &mut cut);
                (at, start) = (p, p);
            }
            Seg::Line(p) => {
                if cur.pts.is_empty() {
                    push(&mut cur, to(at), &mut total, &mut cut);
                }
                push(&mut cur, to(p), &mut total, &mut cut);
                at = p;
            }
            Seg::Quad(c, p) => {
                if cur.pts.is_empty() {
                    push(&mut cur, to(at), &mut total, &mut cut);
                }
                // A quadratic's deviation from its chord is a quarter of |p0 - 2c + p1|; n pieces divide it by n^2.
                let ([ax, ay], [cx, cy], [bx, by]) = (to(at), to(c), to(p));
                let dev = f64::from((ax - 2.0 * cx + bx).hypot(ay - 2.0 * cy + by)) * 0.25;
                let n = to_u32((dev / tol).sqrt().ceil()).clamp(1, 256);
                let ([ax, ay], [cx, cy], [px, py]) = (at, c, p);
                for i in 1..=n {
                    let t = f64::from(i) / f64::from(n);
                    let u = 1.0 - t;
                    let q = [(ax, cx, px), (ay, cy, py)].map(|(a, c, p)| u * u * a + 2.0 * u * t * c + t * t * p);
                    push(&mut cur, to(q), &mut total, &mut cut);
                }
                at = p;
            }
            Seg::Cubic(c1, c2, p) => {
                if cur.pts.is_empty() {
                    push(&mut cur, to(at), &mut total, &mut cut);
                }
                let (a, k1, k2, b) = (to(at), to(c1), to(c2), to(p));
                // The control polygon bounds the curve; its excess over the chord bounds the flattening error.
                let poly = dist(a, k1) + dist(k1, k2) + dist(k2, b);
                let dev = (poly - dist(a, b)).max(0.0);
                let n = to_u32((dev / tol).sqrt().ceil()).min(255) + 1;
                let ([ax, ay], [bx, by], [cx, cy], [px, py]) = (at, c1, c2, p);
                for i in 1..=n {
                    let t = f64::from(i) / f64::from(n);
                    let u = 1.0 - t;
                    let q = [(ax, bx, cx, px), (ay, by, cy, py)].map(|(a, b, c, p)| {
                        u * u * u * a + 3.0 * u * u * t * b + 3.0 * u * t * t * c + t * t * t * p
                    });
                    push(&mut cur, to(q), &mut total, &mut cut);
                }
                at = p;
            }
            Seg::Close => {
                cur.closed = true;
                end(&mut cur, &mut rings);
                at = start;
            }
        }
    }
    end(&mut cur, &mut rings);
    (rings, cut)
}

/// An SVG elliptical arc (endpoint form, SVG 1.1 F.6.5) from `a` to `b` as cubics (a quarter turn or less each, so four
/// at most), pushed onto `out`.
fn arc_cubics(
    a: [f64; 2],
    r: [f64; 2],
    rot_deg: f64,
    large: bool,
    sweep: bool,
    b: [f64; 2],
    out: &mut Vec<Seg, Alloc<'_>>,
) {
    let [mut rx, mut ry] = r.map(f64::abs);
    let ([ax, ay], [bx, by]) = (a, b);
    if a == b {
        return;
    }
    if rx == 0.0 || ry == 0.0 {
        out.push(Seg::Cubic(a, b, b));
        return;
    }
    let (sn, cs) = rot_deg.to_radians().sin_cos();
    let (hx, hy) = ((ax - bx) * 0.5, (ay - by) * 0.5);
    let (x1, y1) = (cs * hx + sn * hy, -sn * hx + cs * hy);
    let lam = (x1 * x1) / (rx * rx) + (y1 * y1) / (ry * ry);
    if lam > 1.0 {
        let k = lam.sqrt();
        rx *= k;
        ry *= k;
    }
    let num = (rx * rx * ry * ry - rx * rx * y1 * y1 - ry * ry * x1 * x1).max(0.0);
    let den = rx * rx * y1 * y1 + ry * ry * x1 * x1;
    let mut co = (num / den).sqrt();
    if large == sweep {
        co = -co;
    }
    let (cxp, cyp) = (co * rx * y1 / ry, -co * ry * x1 / rx);
    let (cx, cy) =
        (cs * cxp - sn * cyp + (ax + bx) * 0.5, sn * cxp + cs * cyp + (ay + by) * 0.5);
    let angle = |ux: f64, uy: f64, vx: f64, vy: f64| (ux * vy - uy * vx).atan2(ux * vx + uy * vy);
    let t1 = angle(1.0, 0.0, (x1 - cxp) / rx, (y1 - cyp) / ry);
    let mut dt = angle((x1 - cxp) / rx, (y1 - cyp) / ry, (-x1 - cxp) / rx, (-y1 - cyp) / ry);
    if !sweep && dt > 0.0 {
        dt -= core::f64::consts::TAU;
    } else if sweep && dt < 0.0 {
        dt += core::f64::consts::TAU;
    }
    let n = to_u32((dt.abs() / core::f64::consts::FRAC_PI_2).ceil()).clamp(1, 4);
    let step = dt / f64::from(n);
    let k = 4.0 / 3.0 * (step / 4.0).tan();
    // A point of the ellipse at parameter t, and its derivative.
    let at = |t: f64| {
        let (s, c) = t.sin_cos();
        [cx + rx * c * cs - ry * s * sn, cy + rx * c * sn + ry * s * cs]
    };
    let dir = |t: f64| {
        let (s, c) = t.sin_cos();
        [-rx * s * cs - ry * c * sn, -rx * s * sn + ry * c * cs]
    };
    let mut p0 = a;
    for i in 0..n {
        let (ta, tb) = (t1 + step * f64::from(i), t1 + step * f64::from(i + 1));
        let p3 = if i + 1 == n { b } else { at(tb) };
        let ([dax, day], [dbx, dby]) = (dir(ta), dir(tb));
        let ([x0, y0], [x3, y3]) = (p0, p3);
        out.push(Seg::Cubic(
            [x0 + k * dax, y0 + k * day],
            [x3 - k * dbx, y3 - k * dby],
            p3,
        ));
        p0 = p3;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    /// The area a path's flattened rings enclose (shoelace, signed by winding, summed).
    fn area(d: &str) -> f64 {
        let (rings, _) = flatten(&segments(d, alloc()).unwrap(), |p| [p[0] as f32, p[1] as f32], 0.01, 1 << 20, alloc());
        rings
            .iter()
            .map(|r| {
                (0..r.pts.len())
                    .map(|i| {
                        let (a, b) = (r.pts[i], r.pts[(i + 1) % r.pts.len()]);
                        f64::from(a[0] * b[1] - b[0] * a[1])
                    })
                    .sum::<f64>()
                    * 0.5
            })
            .sum()
    }

    #[test]
    fn path_data_flattens_to_the_area_it_encloses() {
        assert!((area("M2 2H12V12H2Z").abs() - 100.0).abs() < 1e-3);
        assert!((area("m2 2h10v10h-10z").abs() - 100.0).abs() < 1e-3);
        assert!((area("M0 0 10 0 10 10 0 10z").abs() - 100.0).abs() < 1e-3);
        // Flattening at 0.01pt loses at most tolerance x perimeter (~31 for these) of area.
        // A pie's quarter slice: a right angle at the centre and a quarter arc of radius 10.
        let quarter = area("M0,0 L10,0 A10,10 0 0 1 0,10 Z").abs();
        assert!((quarter - core::f64::consts::PI * 25.0).abs() < 0.36, "{quarter}");
        let circle = area("M7 12a5 5 0 1 0 10 0a5 5 0 1 0-10 0z").abs();
        assert!((circle - core::f64::consts::PI * 25.0).abs() < 0.32, "{circle}");
        assert!(segments("M0 0C1 2 3 2 4 0S7-2 8 0Q9 2 10 0T12 0Z", alloc()).is_ok());
        assert_eq!(
            segments("M0 0X1 1", alloc()),
            Err(PathError { at: 4, why: PathWhy::UnknownCommand { command: b'X' } })
        );
        assert!(segments("  ", alloc()).unwrap().is_empty());
    }

    #[test]
    fn an_open_path_stays_open_and_the_cap_cuts() {
        let (rings, cut) =
            flatten(&segments("M0 0 L10 0 L10 10", alloc()).unwrap(), |p| [p[0] as f32, p[1] as f32], 0.1, 100, alloc());
        assert_eq!(rings.len(), 1);
        assert!(!rings[0].closed && !cut);
        let (_, cut) =
            flatten(&segments("M0 0 L1 0 L2 0 L3 0", alloc()).unwrap(), |p| [p[0] as f32, p[1] as f32], 0.1, 2, alloc());
        assert!(cut);
    }
}
