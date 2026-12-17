//! Design and DFM checks: [`min_wall`], [`no_interference`], [`no_interference_assembly`],
//! [`fits_within`], [`overhang_check`], and [`draft_angle_check`]. Each reads `Detail::Shape`
//! tapes (a detail relief changes no verdict), returns a three-way [`Verdict`] (a check that ran
//! out of budget or could not settle says so: it never reports a pass it did not prove), and
//! carries the [`CheckKey`] its verdict is a record under.
//!
//! # What each proves
//!
//! - [`min_wall`]: THE WALL AT A SURFACE POINT `p` is the solid's extent through `p` along the
//!   inward normal: the distance from `p` along `-∇f/|∇f|` to where the ray first leaves the
//!   solid, when it leaves through a face within 60 degrees of facing `p`'s (the wall's far
//!   side). The wall is THIN at `p` when that is under `wall`. A face's wall is the plate's
//!   thickness; at a sharp convex edge or corner the normal is one face's or a direction between
//!   them, and the ray either crosses the part (a chord at least the thinner plate meeting
//!   there) or runs along the other face and leaves through it, square to the ray, or past a
//!   convex face curving away from it: no far side, no wall. So a 90-degree edge of a thick part
//!   is never thin, which a ball-fits definition gets wrong (the planted `TangentBall`), and a
//!   knife edge sharper than 60 degrees is.
//!
//!   SAMPLING. The surface is sampled on the cells of side `wall / samples_per_wall` (the
//!   SAMPLING CELLS) that the search does not clear. During octree descent, decided tape choices
//!   are simplified hierarchically (`simplify`), and child cell centres are pre-screened in
//!   8-wide SIMD (`eval_points(..., Lanes::Eight, ...)`). A cell is CLEARED when the field at its
//!   centre is farther from zero than its half diagonal (`|f| <= distance` at every level, so no
//!   boundary point is in the cell: one evaluation), or, above and below the sampling size, when
//!   an interval over it excludes zero.
//! - [`no_interference`]: `distance_between_stopping` settles the gap with early-exit bounds
//!   `stop_below = clearance` and `stop_above = clearance`, so clearly separated or colliding
//!   parts terminate in O(1) boxes; a gap whose upper end is under the clearance is a finding,
//!   one whose lower end is at or over it a pass, and anything else (the clearance inside the
//!   settled interval, or the budget spent first) is [`Verdict::Unknown`]: NEVER A PASS.
//! - [`no_interference_assembly`]: all-pairs interference check over `&[Part]` with O(1) AABB
//!   broad-phase pruning (`aabb.gap(&other_aabb) >= clearance`) and deterministic `(i, j)` pair
//!   ordering.
//! - [`fits_within`]: the part without the envelope, accelerated by hierarchical tape
//!   simplification; a point of it deeper than the tolerance is an overhang, a box search whose
//!   every cell's interval stays above minus the tolerance is a pass.
//! - [`overhang_check`]: 3D-printing DFM check — samples surface cells via the verified octree
//!   and surface projection, computes outward unit normals via `eval_grad`, and flags downward-
//!   facing faces exceeding `max_angle` from vertical (`dot(n, build_dir) < -sin(max_angle)`),
//!   excluding build-plate contact (`dot(p, build_dir) <= z_min + plate_tolerance`).
//! - [`draft_angle_check`]: injection-molding / casting DFM check — verifies side walls relative
//!   to mold `pull_dir`, reporting insufficient draft or undercut locations (`dot(n, pull_dir) <
//!   sin(min_draft)`) excluding parting-plane base contact (`dot(p, pull_dir) <= z_min +
//!   parting_tolerance`).
//!
//! # Records
//!
//! A verdict is a record under its [`CheckKey`]: the check, the digests of the shape tapes it
//! read, its arguments, search budgets and [`CHECK_SCHEMA`]. Translation preserves a single-part
//! check key. Directional checks use the build or pull direction in the part's local frame.
//! Editing a detail node changes no key (the tapes are `Detail::Shape`).

#![blaze::sans_io]

use blaze_cad_field::{
    AtLeastInside, Bound, CadPlant, Choices, CompileOpts, Detail, Digest, DistanceStopOpts, Ex, Gap, Graph, InspectError, Lanes,
    Level, Name, Points, Scratch, Solid, Tape, compile, distance_between_stopping, eval_box_with, eval_grad, eval_point, eval_points,
    simplify,
};
use blaze_math::{Aabb3, Mat3, Vec3};
use blaze_own::planted::{NoPlant, Planted};
use crate::VecGuard;
use blaze_own::{Alloc, FixedVec, Xxh64};
use blaze_text::{Put, Show, Writes};
use blaze_units::{Angle, Length};

use crate::region::{checked_m, checked_point, finite_aabb};
use crate::{DraftPlant, FitPlant, InterferencePlant, ModelError, OverhangPlant, Part, WallPlant, placed_tape};

/// The checks' record layout; bumped when a verdict's meaning or a key's fields change, or when
/// the same key can get another verdict (2: the wall is the inward chord; 3: [`min_wall`]'s
/// samples are bracketed, so places once unsettled now settle; 4: incomplete normal probes remain open;
/// 5: include search budgets, exact local directions, projection tolerance and assembly witness order;
/// 6: reject stalled subdivisions and degenerate projection steps).
pub const CHECK_SCHEMA: u32 = 6;

/// Minimum tape instruction count worth running `simplify` on during octree descent.
const MIN_SIMPLIFY_INSTRS: usize = 16;

/// Micro-arcseconds in one degree (`3600 * 10^6`).
pub(crate) const UAS_PER_DEGREE: i64 = 3_600_000_000;

/// Which check a key is of.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CheckKind {
    MinWall,
    NoInterference,
    FitsWithin,
    NoInterferenceAssembly,
    Overhang,
    DraftAngle,
}

/// The key a verdict is a record under (see the module).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CheckKey {
    pub check: CheckKind,
    /// Both bounded search digests for a pair, sorted. For one tape, its search digest and a digest of extra
    /// search parameters. For assemblies, the ordered digest of placed tapes and witness names.
    pub tapes: [Digest; 2],
    /// The arguments, nanometres, micro-arcseconds, or counts, in the check's order.
    pub args: [i64; 3],
    pub schema: u32,
}

/// Use the spare digest slot for the inputs that do not fit in three scalar arguments.
/// Each check kind has a fixed layout. Length-prefix variable-width names.
fn check_digest(feed: impl FnOnce(&mut dyn FnMut(&[u8]))) -> Digest {
    let mut lanes = [0, 1, 2, 3].map(Xxh64::new);
    feed(&mut |bytes| {
        for lane in &mut lanes {
            lane.update(bytes);
        }
    });
    let mut bytes = [0; 32];
    for (hash, word) in lanes.iter().zip(bytes.chunks_exact_mut(8)) {
        word.copy_from_slice(&hash.finish().to_le_bytes());
    }
    bytes
}

/// Why a check did not settle.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Unsettled {
    /// The box budget was spent after `boxes`.
    Budget { boxes: u64 },
    /// `cells` cells at the finest size were neither proved clear nor held a witness; `near` is
    /// the first one's centre.
    Open { cells: u64, near: [Length; 3] },
    /// The gap is settled to `[lo, hi]` and the clearance lies inside it.
    Straddles { lo: Length, hi: Length },
}

/// A check's answer.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Verdict<F> {
    /// Proved to hold.
    Pass,
    /// Proved broken, with the witness.
    Found(F),
    /// Neither proved: never to be read as a pass.
    Unknown(Unsettled),
}

impl<F> Verdict<F> {
    /// Whether the check is proved to hold.
    pub fn passed(&self) -> bool {
        matches!(self, Verdict::Pass)
    }
}

/// A check's answer with its key and its cost.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Checked<F> {
    pub verdict: Verdict<F>,
    pub key: CheckKey,
    /// Cells the search looked at (the inspector's own are not counted).
    pub boxes: u64,
    /// Surface sampling cells looked at (cleared or sampled); zero for checks without surface
    /// sampling.
    pub samples: u64,
    /// Field evaluations at points the search made (a value with its gradient counts once): the
    /// cost model's unit (see the module).
    pub points: u64,
}

/// A thin place: `at` is on the part's surface, and the part's extent through it along the
/// inward normal is `thickness`, under `wall`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct ThinWall {
    pub at: [Length; 3],
    pub thickness: Length,
    pub wall: Length,
}

/// Two parts nearer than the clearance: the gap lies in `gap` (zero when they meet).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Interference {
    pub gap: [Length; 2],
    pub clearance: Length,
}

/// A pair of parts in an assembly nearer than the clearance.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct AssemblyInterference {
    /// Indices `(first, second)` into the input `parts` slice (`first < second`).
    pub pair: [u32; 2],
    /// Names of the two parts.
    pub names: [Name; 2],
    /// The gap lies in `gap` (zero when they meet).
    pub gap: [Length; 2],
    pub clearance: Length,
}

/// A point of the part outside the envelope: `depth` is the difference's field there.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Overhang {
    pub at: [Length; 3],
    pub depth: Length,
}

/// A downward-facing surface point whose 3D-printing overhang angle from vertical exceeds
/// `max_angle`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct OverhangFace {
    /// Point on the part's surface (in the assembly / world frame).
    pub at: [Length; 3],
    /// Outward unit normal at `at` (in the assembly / world frame).
    pub normal: [f64; 3],
    /// Measured overhang angle from vertical (`0°` = vertical wall, `90°` = flat downward face).
    pub angle: Angle,
    /// Maximum overhang angle allowed by the check.
    pub max_angle: Angle,
}

/// A surface point with insufficient draft angle or an undercut relative to `pull_dir`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct DraftFace {
    /// Point on the part's surface (in the assembly / world frame).
    pub at: [Length; 3],
    /// Outward unit normal at `at` (in the assembly / world frame).
    pub normal: [f64; 3],
    /// Measured draft angle (`asin(n · pull_dir)`): positive = tapered, zero = vertical wall,
    /// negative = undercut.
    pub angle: Angle,
    /// Minimum draft angle required by the check.
    pub min_draft: Angle,
    /// True when the face slopes inward (`n · pull_dir < 0`, an undercut).
    pub undercut: bool,
}

// ---- printing for people (and language models) -------------------------------------------
//
// A finding prints as one sentence, millimetres and degrees throughout, by integer arithmetic
// from the nanometres / micro-arcseconds: never rounded through a float to be shown.

/// Write `q / scale` with up to `places` decimals, dropping trailing zeros and omitting `-` on zero.
fn put_fixed<P: Put + ?Sized>(out: &mut P, negative: bool, q: u128, scale: u128, places: u8) {
    let (whole, mut frac) = (q / scale, q % scale);
    if negative && q != 0 {
        out.put_byte(b'-');
    }
    out.int(whole);
    if frac != 0 {
        let mut digits = usize::from(places);
        while frac % 10 == 0 {
            frac /= 10;
            digits -= 1;
        }
        out.put_byte(b'.');
        out.int_zeros(frac, digits);
    }
}

/// `nm` in millimetres to `places` decimals (at most 6), halves away from zero, trailing zeros
/// dropped; no minus sign on a value that prints as zero.
pub(crate) fn put_mm<P: Put + ?Sized>(out: &mut P, nm: i64, places: u8) {
    let places = places.min(6);
    let unit = 10u128.pow(u32::from(6 - places));
    let scale = 10u128.pow(u32::from(places));
    let q = (i128::from(nm).unsigned_abs() + unit / 2) / unit;
    put_fixed(out, nm < 0, q, scale, places);
}

/// `uas` (micro-arcseconds) in degrees to `places` decimals (at most 6), halves away from zero,
/// trailing zeros dropped; no minus sign on a value that prints as zero.
pub(crate) fn put_deg<P: Put + ?Sized>(out: &mut P, uas: i64, places: u8) {
    const PER_DEG: u128 = 3_600_000_000;
    let places = places.min(6);
    let scale = 10u128.pow(u32::from(places));
    let mag = i128::from(uas).unsigned_abs();
    let q = (mag * scale + PER_DEG / 2) / PER_DEG;
    put_fixed(out, uas < 0, q, scale, places);
}

/// `(x, y, z) mm` to `places` decimals.
pub(crate) fn put_point<P: Put + ?Sized>(out: &mut P, at: &[Length; 3], places: u8) {
    out.put_byte(b'(');
    for (k, c) in at.iter().enumerate() {
        if k > 0 {
            out.put_str(", ");
        }
        put_mm(out, c.as_nm(), places);
    }
    out.put_str(") mm");
}

fn put_measurement<P: Put + ?Sized>(out: &mut P, prefix: &str, distance: Length, at: &[Length; 3]) {
    out.put_str(prefix);
    put_mm(out, distance.as_nm(), 1);
    out.put_str(" mm at ");
    put_point(out, at, 3);
}

/// "thin wall of about 4.2 mm at (295.898, 290.039, -0.586) mm"
impl Show for ThinWall {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        put_measurement(out, "thin wall of about ", self.thickness, &self.at);
    }
}

/// "gap of 1.2 to 1.21 mm, under the 5 mm clearance", or "parts meet, under the 5 mm clearance"
impl Show for Interference {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let [lo, hi] = self.gap;
        if hi.as_nm() <= 0 {
            out.put_str("parts meet");
        } else {
            out.put_str("gap of ");
            put_mm(out, lo.as_nm(), 3);
            out.put_str(" to ");
            put_mm(out, hi.as_nm(), 3);
            out.put_str(" mm");
        }
        out.put_str(", under the ");
        put_mm(out, self.clearance.as_nm(), 3);
        out.put_str(" mm clearance");
    }
}

/// "cover and deck: gap of 1.2 to 1.21 mm, under the 5 mm clearance"
impl Show for AssemblyInterference {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let [a, b] = &self.names;
        out.put_str(a.as_str());
        out.put_str(" and ");
        out.put_str(b.as_str());
        out.put_str(": ");
        Interference { gap: self.gap, clearance: self.clearance }.show(out);
    }
}

/// "sticks out of the envelope by about 3.5 mm at (1, 2, 3) mm"
impl Show for Overhang {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        put_measurement(out, "sticks out of the envelope by about ", self.depth, &self.at);
    }
}

/// "overhang of 90 deg (limit 45 deg) at (15, 0, 20) mm"
impl Show for OverhangFace {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str("overhang of ");
        put_deg(out, self.angle.as_microarcsec(), 1);
        out.put_str(" deg (limit ");
        put_deg(out, self.max_angle.as_microarcsec(), 1);
        out.put_str(" deg) at ");
        put_point(out, &self.at, 3);
    }
}

/// "undercut of -9.5 deg (need at least 2 deg draft) at (17.5, 0, 0) mm" or
/// "insufficient draft of 0 deg (need at least 2 deg) at (10, 0, 0) mm"
impl Show for DraftFace {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        if self.undercut {
            out.put_str("undercut of ");
            put_deg(out, self.angle.as_microarcsec(), 1);
            out.put_str(" deg (need at least ");
            put_deg(out, self.min_draft.as_microarcsec(), 1);
            out.put_str(" deg draft) at ");
        } else {
            out.put_str("insufficient draft of ");
            put_deg(out, self.angle.as_microarcsec(), 1);
            out.put_str(" deg (need at least ");
            put_deg(out, self.min_draft.as_microarcsec(), 1);
            out.put_str(" deg) at ");
        }
        put_point(out, &self.at, 3);
    }
}

impl Show for Unsettled {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Unsettled::Budget { boxes } => {
                out.put_str("not settled: the budget ran out after ");
                out.int(*boxes);
                out.put_str(" boxes");
            }
            Unsettled::Open { cells, near } => {
                out.put_str("not settled: ");
                out.int(*cells);
                out.put_str(" places, the first near ");
                put_point(out, near, 3);
            }
            Unsettled::Straddles { lo, hi } => {
                out.put_str("not settled: the gap is ");
                put_mm(out, lo.as_nm(), 3);
                out.put_str(" to ");
                put_mm(out, hi.as_nm(), 3);
                out.put_str(" mm, and the clearance lies inside");
            }
        }
    }
}

/// "pass", the finding's sentence, or why it is not settled.
impl<F: Show> Show for Verdict<F> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Verdict::Pass => out.put_str("pass"),
            Verdict::Found(f) => f.show(out),
            Verdict::Unknown(u) => u.show(out),
        }
    }
}

// ---- hierarchical tape simplification & SIMD helpers -------------------------------------

/// A simplified tape valid everywhere inside `region`, active while `stack.len() > stack_base`.
struct TapeFrame<'s> {
    tape: Tape<'s>,
    region: Aabb3,
    stack_base: usize,
}

#[inline]
fn contains_box(outer: &Aabb3, inner: &Aabb3) -> bool {
    outer.lo.x <= inner.lo.x
        && outer.lo.y <= inner.lo.y
        && outer.lo.z <= inner.lo.z
        && inner.hi.x <= outer.hi.x
        && inner.hi.y <= outer.hi.y
        && inner.hi.z <= outer.hi.z
}

#[inline]
fn active_tape<'a, 't>(root: &'a Tape<'t>, frames: &'a [TapeFrame<'t>]) -> &'a Tape<'t> {
    frames.last().map_or(root, |f| &f.tape)
}

/// Deepest active simplified tape whose valid `region` completely encloses `query` (or `root`).
#[inline]
fn tape_for_box<'a, 't>(root: &'a Tape<'t>, frames: &'a [TapeFrame<'t>], query: &Aabb3) -> &'a Tape<'t> {
    for f in frames.iter().rev() {
        if contains_box(&f.region, query) {
            return &f.tape;
        }
    }
    root
}

/// Simplify `cur` using `choices` decided over a region, returning `Some(sub)` only when it
/// strictly shrinks the tape.
fn try_simplify<'s>(cur: &Tape<'_>, choices: Choices<'_>, scratch: Alloc<'s>) -> Result<Option<Tape<'s>>, ModelError> {
    if cur.len() < MIN_SIMPLIFY_INSTRS || choices.decided() == 0 {
        return Ok(None);
    }
    let sub = simplify(cur, choices, scratch)?;
    if sub.len() < cur.len() { Ok(Some(sub)) } else { Ok(None) }
}

/// Evaluate the centres of `kids` (`1..=8`) in one SIMD batch (`Lanes::Eight` / `Lanes::Four` /
/// `Lanes::One`), writing results into the matching prefix of `out`.
fn batch_eval_centers(t: &Tape<'_>, kids: &[Aabb3], out: &mut [f64; 8], sc: &mut Scratch<'_>) -> Result<(), ModelError> {
    let n = kids.len();
    let mut xs = [0.0f64; 8];
    let mut ys = [0.0f64; 8];
    let mut zs = [0.0f64; 8];
    let too_many = || ModelError::Argument {
        function: "batch_eval_centers", arg: "kids", accepted: "at most eight children",
    };
    let x = xs.get_mut(..n).ok_or_else(too_many)?;
    let y = ys.get_mut(..n).ok_or_else(too_many)?;
    let z = zs.get_mut(..n).ok_or_else(too_many)?;
    let out = out.get_mut(..n).ok_or_else(too_many)?;
    for (((x, y), z), kid) in x.iter_mut().zip(y.iter_mut()).zip(z.iter_mut()).zip(kids) {
        let c = kid.center();
        *x = c.x;
        *y = c.y;
        *z = c.z;
    }
    let lanes = if n == 8 {
        Lanes::Eight
    } else if n >= 4 {
        Lanes::Four
    } else {
        Lanes::One
    };
    eval_points(t, Points { x, y, z }, out, lanes, sc)?;
    Ok(())
}

// ---- min_wall ----------------------------------------------------------------------------

/// What [`min_wall`] takes.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct MinWallOpts<'s> {
    /// The thinnest wall allowed.
    pub wall: Length,
    /// Where the tape and the box stack live.
    pub scratch: Alloc<'s>,
    /// Surface samples across one wall: the surface is sampled on cells of side
    /// `wall / samples_per_wall`, and a thin patch at least that across is found.
    pub samples_per_wall: u32 = 2,
    /// How near the surface a sample is placed, and how exactly a ray's exit is placed.
    pub tolerance: Length = Length::nm(1_000),
    /// Cells the search may look at (rule 18).
    pub most_boxes: u64 = 1 << 24,
    /// Field evaluations for one sample's bracket and ray, capped at 4096.
    /// A sample that exhausts the budget is unsettled.
    pub most_steps_per_point: u32 = 1 << 12,
}

/// Whether every wall of `part` is at least `wall` thick (see the module for the definition).
pub fn min_wall<K: AtLeastInside, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    part: &Part<K>,
    o: MinWallOpts<'_>,
) -> Result<Checked<ThinWall>, ModelError> {
    min_wall_planted(g, part, o, NoPlant)
}

/// Newton steps a sample takes before it looks for a sign bracket.
const NEWTON_STEPS: u32 = 8;
/// Halvings of a sampling cell's side a cell with no bracket is split through before it is left
/// unsettled.
const SPLIT_LEVELS: u32 = 4;
/// The ray's least step is the wall over this: a gap in the material narrower across the ray
/// can be missed.
const RAY_STEPS: f64 = 1024.0;
/// Covers the ray, Newton steps and bisections even across the full f64 exponent range.
const MAX_PROBE_STEPS: u32 = 4096;

/// The field at points, counted (the cost model's unit), with one sample's budget.
struct Probe<'a, 't, 's> {
    t: &'a Tape<'t>,
    sc: &'a mut Scratch<'s>,
    /// Every evaluation at a point the search made.
    points: u64,
    /// This sample's evaluations, and the most it may make.
    used: u32,
    most: u32,
}

impl Probe<'_, '_, '_> {
    /// The field at `p`, outside any sample's budget (a cell's centre test).
    fn point(&mut self, p: Vec3) -> Result<f64, blaze_own::AllocFailure> {
        self.points = self.points.saturating_add(1);
        eval_point(self.t, p, self.sc)
    }

    /// The field at `p` within the sample's budget; `None` once it is spent.
    fn f(&mut self, p: Vec3) -> Result<Option<f64>, ModelError> {
        if self.used >= self.most {
            return Ok(None);
        }
        self.used += 1;
        let v = self.point(p)?;
        Ok(v.is_finite().then_some(v))
    }

    /// The field and its gradient at `p` within the sample's budget.
    fn grad(&mut self, p: Vec3) -> Result<Option<(f64, Vec3)>, ModelError> {
        if self.used >= self.most {
            return Ok(None);
        }
        self.used += 1;
        self.points = self.points.saturating_add(1);
        let (v, g) = eval_grad(self.t, p, self.sc)?;
        Ok(v.is_finite().then_some((v, g)))
    }
}

/// A sample: a point within the tolerance of the surface, with the field's gradient there.
struct OnSurface {
    p: Vec3,
    g: Vec3,
}

/// What looking for a sample in a cell gave.
enum Projected {
    At(OnSurface),
    /// Newton's steps did not settle, and the centre, the steps and the corners are all of one
    /// sign.
    NoBracket,
    /// The budget was spent or a field sample was not finite.
    Spent,
}

/// What one sampling cell gave.
enum Sample {
    Thick,
    Thin { at: Vec3, thickness: f64 },
    /// No sign bracket in the cell (see [`Projected::NoBracket`]): split it.
    NoBracket,
    /// The budget was spent, or the field's gradient is zero or not finite at the sample.
    Open,
}

/// The surface crossing between `a` (field `va`) and `b` (of the other sign), narrowed by
/// bisection on the sign to the tolerance: its inside end, with the gradient there.
fn narrow(pr: &mut Probe<'_, '_, '_>, a: Vec3, va: f64, b: Vec3, tol: f64) -> Result<Projected, ModelError> {
    let (mut inn, mut out) = if va < 0.0 { (a, b) } else { (b, a) };
    while (out - inn).length() > tol {
        let mid = inn + (out - inn) * 0.5;
        if mid == inn || mid == out {
            return Ok(Projected::Spent);
        }
        let Some(vm) = pr.f(mid)? else { return Ok(Projected::Spent) };
        if vm < 0.0 {
            inn = mid;
        } else {
            out = mid;
        }
    }
    let Some((_, g)) = pr.grad(inn)? else { return Ok(Projected::Spent) };
    Ok(Projected::At(OnSurface { p: inn, g }))
}

/// A sample in `cell` (module documentation, SAMPLING). `newton_only` is the planted
/// `NoBracket`.
fn project(pr: &mut Probe<'_, '_, '_>, cell: &Aabb3, tol: f64, newton_only: bool) -> Result<Projected, ModelError> {
    let c = cell.center();
    let reach = (cell.hi - cell.lo).length();
    if !reach.is_finite() {
        return Ok(Projected::Spent);
    }
    let Some((v0, g0)) = pr.grad(c)? else { return Ok(Projected::Spent) };
    let (mut p, mut v, mut g) = (c, v0, g0);
    let step = |p: Vec3, v: f64, g: Vec3| {
        let gg = g.dot(g);
        if !gg.is_finite() || gg < f64::MIN_POSITIVE || v.abs() > f64::MAX * gg.min(1.0) {
            return None;
        }
        let q = p - g * (v / gg);
        crate::region::finite_vec3(q).then_some(q)
    };
    if newton_only {
        // PLANTED: Newton's steps alone, until the budget is spent.
        loop {
            if v.abs() <= tol {
                return Ok(Projected::At(OnSurface { p, g }));
            }
            let Some(q) = step(p, v, g) else { return Ok(Projected::Spent) };
            p = q;
            let Some((vq, gq)) = pr.grad(p)? else { return Ok(Projected::Spent) };
            (v, g) = (vq, gq);
        }
    }
    for _ in 0..NEWTON_STEPS {
        if v.abs() <= tol {
            return Ok(Projected::At(OnSurface { p, g }));
        }
        let Some(q) = step(p, v, g) else { break };
        // A step out of the cell's reach (or not finite) finds no sample of this cell.
        if !((q - c).length() <= reach) {
            break;
        }
        let Some((vq, gq)) = pr.grad(q)? else { return Ok(Projected::Spent) };
        if (vq < 0.0) != (v < 0.0) {
            return narrow(pr, p, v, q, tol);
        }
        (p, v, g) = (q, vq, gq);
    }
    if v.abs() <= tol {
        return Ok(Projected::At(OnSurface { p, g }));
    }
    for k in cell.corners() {
        let Some(vk) = pr.f(k)? else { return Ok(Projected::Spent) };
        if (vk < 0.0) != (v0 < 0.0) {
            return narrow(pr, c, v0, k, tol);
        }
    }
    Ok(Projected::NoBracket)
}

/// The wall at a sample of `cell` (module documentation): its chord along the inward normal,
/// against `wall` (metres).
fn wall_at(pr: &mut Probe<'_, '_, '_>, cell: &Aabb3, wall: f64, tol: f64, plant: impl Planted<WallPlant>) -> Result<Sample, ModelError> {
    pr.used = 0;
    let s = match project(pr, cell, tol, plant.has(WallPlant::NoBracket))? {
        Projected::At(s) => s,
        Projected::NoBracket => return Ok(Sample::NoBracket),
        Projected::Spent => return Ok(Sample::Open),
    };
    let p = s.p;
    let gl = s.g.length();
    if !(gl > f64::EPSILON && gl.is_finite()) {
        return Ok(Sample::Open);
    }
    let inward = s.g * (-1.0 / gl);
    if plant.has(WallPlant::TangentBall) {
        // PLANTED: thin where a ball of diameter `wall` tangent at `p` does not fit.
        let r = wall / 2.0;
        let Some(f) = pr.f(p + inward * r)? else { return Ok(Sample::Open) };
        let depth = -f;
        return Ok(if depth < r - tol { Sample::Thin { at: p, thickness: r + depth } } else { Sample::Thick });
    }
    // Start two tolerances in: past the surface the sample is within a tolerance of.
    let x0 = 2.0 * tol / gl.min(1.0);
    if x0 >= wall {
        return Ok(Sample::Thick);
    }
    // ONE BALL: inside, `-f` is the distance to the boundary, so the ball of that radius about
    // the ray's middle is solid; reaching both ends with a tolerance to spare, the ray stays in.
    let middle = (x0 + wall) / 2.0;
    let Some(fm) = pr.f(p + inward * middle)? else { return Ok(Sample::Open) };
    if -fm >= (wall - x0) / 2.0 + tol {
        return Ok(Sample::Thick);
    }
    // March by `|f|` (no step crosses the surface), at least `least`, until the ray leaves.
    let least = tol.max(wall / RAY_STEPS);
    let mut inside = 0.0f64;
    let mut x = x0;
    let left = loop {
        if x >= wall {
            return Ok(Sample::Thick);
        }
        let Some(f) = pr.f(p + inward * x)? else { return Ok(Sample::Open) };
        if f >= 0.0 {
            break f;
        }
        inside = x;
        x += (-f).max(least);
    };
    // Left between `inside` and `x`: on the surface already, or placed by bisection on the sign.
    let (mut a, mut b) = (inside, x);
    if left > tol {
        while b - a > tol {
            let mid = a + (b - a) / 2.0;
            if mid == a || mid == b {
                return Ok(Sample::Open);
            }
            let Some(f) = pr.f(p + inward * mid)? else { return Ok(Sample::Open) };
            if f >= 0.0 {
                b = mid;
            } else {
                a = mid;
            }
        }
    }
    if b >= wall {
        return Ok(Sample::Thick);
    }
    // A wall's far side faces the near one: the ray leaves through a face within 60 degrees of
    // facing it. One that leaves through a face it runs along (from a sharp edge, or past a
    // convex face curving away) measured no wall.
    let Some((_, gq)) = pr.grad(p + inward * b)? else { return Ok(Sample::Open) };
    let gql = gq.length();
    if !(gql > 0.0 && gql.is_finite()) {
        return Ok(Sample::Open);
    }
    Ok(if gq.dot(inward) >= 0.5 * gql { Sample::Thin { at: p, thickness: b } } else { Sample::Thick })
}

/// [`min_wall`] with a planted bug, for the tests' controls.
pub fn min_wall_planted<K: AtLeastInside, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    part: &Part<K>,
    o: MinWallOpts<'_>,
    plant: impl Planted<WallPlant>,
) -> Result<Checked<ThinWall>, ModelError> {
    if o.wall <= Length::ZERO {
        return Err(ModelError::Argument { function: "min_wall", arg: "wall", accepted: "a length above zero" });
    }
    if o.samples_per_wall == 0 {
        return Err(ModelError::Argument { function: "min_wall", arg: "samples_per_wall", accepted: "at least one" });
    }
    if o.tolerance < Length::ZERO {
        return Err(ModelError::Argument { function: "min_wall", arg: "tolerance", accepted: "a length at least zero" });
    }
    if o.most_steps_per_point == 0 {
        return Err(ModelError::Argument { function: "min_wall", arg: "most_steps_per_point", accepted: "at least one" });
    }
    let s_tape = compile(g, part.solid.id(), CompileOpts { alloc: o.scratch, detail: Detail::Shape, .. }).map_err(ModelError::Compile)?;
    let key = CheckKey {
        check: CheckKind::MinWall,
        tapes: [s_tape.search_digest(), check_digest(|h| {
            h(&o.most_boxes.to_le_bytes());
            h(&o.most_steps_per_point.to_le_bytes());
        })],
        args: [o.wall.as_nm(), i64::from(o.samples_per_wall), o.tolerance.as_nm()],
        schema: CHECK_SCHEMA,
    };
    let root = s_tape.aabb();
    if !finite_aabb(&root) {
        return Err(ModelError::Inspect(InspectError::Unbounded { what: "the part's box" }));
    }

    let wall = o.wall.as_m();
    let leaf = wall / f64::from(o.samples_per_wall);
    let tol = o.tolerance.as_m().max(1e-9);
    let margin = if plant.has(WallPlant::NoBracket) { None } else { Some(wall) };
    walk_surface(
        &s_tape, key, leaf, o.most_boxes, o.most_steps_per_point, 0, 0, &mut Scratch::new(o.scratch), o.scratch,
        margin, |_, _| false, |p| p,
        |pr, c| Ok(match wall_at(pr, c, wall, tol, plant)? {
            Sample::Thick => CellResult::Clear,
            Sample::Thin { at, thickness } => {
                CellResult::Found(ThinWall { at: checked_point(at)?, thickness: checked_m(thickness)?, wall: o.wall })
            }
            Sample::NoBracket => CellResult::Refine,
            Sample::Open => CellResult::Open,
        }),
    )
}

enum CellResult<W> {
    Clear,
    Found(W),
    Refine,
    Open,
}

/// Shared octree traversal for wall and surface-normal checks. Carry the cost of any prior
/// extent search into the box budget. A missing probe margin forces the full tape.
fn walk_surface<'s, W>(
    s_tape: &Tape<'s>,
    key: CheckKey,
    leaf: f64,
    most_boxes: u64,
    most_steps: u32,
    mut boxes: u64,
    mut points: u64,
    sc: &mut Scratch<'_>,
    scratch: Alloc<'s>,
    margin: Option<f64>,
    prune: impl Fn(&Aabb3, f64) -> bool,
    witness: impl Fn(Vec3) -> Vec3,
    mut sample: impl FnMut(&mut Probe<'_, '_, '_>, &Aabb3) -> Result<CellResult<W>, ModelError>,
) -> Result<Checked<W>, ModelError> {
    let root = s_tape.aabb();
    let floor = leaf / f64::from(1u32 << SPLIT_LEVELS);
    let mut frames: VecGuard<'_, TapeFrame<'_>> = VecGuard::new(scratch);
    let mut stack: VecGuard<'_, (Aabb3, bool)> = VecGuard::new(scratch);
    stack.try_push((root, false)).map_err(crate::push_failure("a check's box stack"))?;
    let mut samples: u64 = 0;
    let mut open: u64 = 0;
    let mut near: Option<Vec3> = None;
    let mut vals = [0.0f64; 8];

    loop {
        while frames.as_slice().last().is_some_and(|f| stack.as_slice().len() <= f.stack_base) {
            frames.pop();
        }
        let Some((c, center_tested)) = stack.pop() else { break };
        if boxes >= most_boxes {
            let boxes = boxes.saturating_add(1);
            let verdict = Verdict::Unknown(Unsettled::Budget { boxes });
            return Ok(Checked { verdict, key, boxes, samples, points });
        }
        boxes += 1;
        let side = c.longest_side();
        let sampling = side <= leaf;
        if sampling {
            samples += 1;
        }
        let reach = (c.hi - c.lo).length();
        if prune(&c, reach) {
            continue;
        }
        let cur_tape = active_tape(s_tape, frames.as_slice());
        // `|f| <= distance` at every level: a centre farther from zero than the half diagonal
        // has no boundary point in its cell.
        if !center_tested {
            points = points.saturating_add(1);
            let value = eval_point(cur_tape, c.center(), sc)?;
            if value.is_finite() && value.abs() > reach / 2.0 {
                continue;
            }
        }
        // A sampling cell straight from the search (side over `leaf / 2`) skips the interval:
        // over a cell that small it excludes what the centre test does. Larger cells and the
        // parts of a split one take it.
        if !sampling || side <= leaf / 2.0 {
            let (iv, choices) = eval_box_with(cur_tape, &c, sc, NoPlant)?;
            if iv.lo() > 0.0 || iv.hi() < 0.0 {
                continue;
            }
            if !sampling {
                let sub = if side > leaf * 2.0 { try_simplify(cur_tape, choices, scratch)? } else { None };
                if let Some(tape) = sub {
                    frames
                        .try_push(TapeFrame { tape, region: c, stack_base: stack.as_slice().len() })
                        .map_err(crate::push_failure("a check's tape stack"))?;
                }
                let child_tape = active_tape(s_tape, frames.as_slice());
                let kids = split(&c)?;
                let n = u64::try_from(kids.len()).map_err(crate::out_of_range(ModelError::Argument {
                    function: "walk_surface", arg: "kids", accepted: "a representable batch size",
                }))?;
                if most_boxes - boxes >= n {
                    batch_eval_centers(child_tape, kids.as_slice(), &mut vals, sc)?;
                    points = points.saturating_add(n);
                    for (&k, &value) in kids.iter().zip(vals.iter()) {
                        let k_sampling = k.longest_side() <= leaf;
                        if value.is_finite() && value.abs() > (k.hi - k.lo).length() / 2.0 {
                            boxes += 1;
                            if k_sampling {
                                samples += 1;
                            }
                        } else {
                            stack.try_push((k, true)).map_err(crate::push_failure("a check's box stack"))?;
                        }
                    }
                } else {
                    for k in kids.as_slice() {
                        stack.try_push((*k, false)).map_err(crate::push_failure("a check's box stack"))?;
                    }
                }
                continue;
            }
        }
        let t = match margin {
            Some(extra) => tape_for_box(s_tape, frames.as_slice(), &Aabb3::around(c.center(), Vec3::splat(reach + extra))),
            None => s_tape,
        };
        let mut pr = Probe { t, sc, points, used: 0, most: most_steps.min(MAX_PROBE_STEPS) };
        let res = sample(&mut pr, &c)?;
        points = pr.points;
        match res {
            CellResult::Clear => {}
            CellResult::Found(found) => {
                return Ok(Checked { verdict: Verdict::Found(found), key, boxes, samples, points });
            }
            CellResult::Refine if side > floor => {
                for k in split(&c)?.as_slice() {
                    stack.try_push((*k, false)).map_err(crate::push_failure("a check's box stack"))?;
                }
            }
            CellResult::Refine | CellResult::Open => {
                open += 1;
                near.get_or_insert(witness(c.center()));
            }
        }
    }
    let verdict = match near {
        Some(p) => Verdict::Unknown(Unsettled::Open { cells: open, near: checked_point(p)? }),
        None => Verdict::Pass,
    };
    Ok(Checked { verdict, key, boxes, samples, points })
}

// ---- no_interference & no_interference_assembly ------------------------------------------

/// What [`no_interference`] and [`no_interference_assembly`] take.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct InterferenceOpts<'s> {
    /// The least gap allowed; above zero (two parts that only touch have gap zero, as two that
    /// overlap do, so a clearance of zero could never fail).
    pub clearance: Length,
    /// Where the search's heap lives.
    pub scratch: Alloc<'s>,
    /// How narrow the gap is settled.
    pub tolerance: Length = Length::nm(10_000),
    /// Boxes `distance_between_stopping` may take per pair.
    pub most_boxes: u32 = 1 << 20,
}

/// Whether the solids of `a` and `b` (shape tapes in one frame, see [`crate::placed_tape`]) are
/// at least the clearance apart. Uses early-exit bounds (`stop_below` / `stop_above`) so clearly
/// separated or colliding parts settle in O(1) boxes. The tape whose field measures outside its
/// solid (level at least `Outside`) is taken as the measured one, so either order works when one
/// of them does.
pub fn no_interference(a: &Tape<'_>, b: &Tape<'_>, o: InterferenceOpts<'_>) -> Result<Checked<Interference>, ModelError> {
    no_interference_planted(a, b, o, NoPlant)
}

/// [`no_interference`] with a planted bug, for the tests' controls.
pub fn no_interference_planted(
    a: &Tape<'_>,
    b: &Tape<'_>,
    o: InterferenceOpts<'_>,
    plant: impl Planted<InterferencePlant>,
) -> Result<Checked<Interference>, ModelError> {
    if o.clearance <= Length::ZERO {
        return Err(ModelError::Argument { function: "no_interference", arg: "clearance", accepted: "a length above zero" });
    }
    if o.tolerance < Length::ZERO {
        return Err(ModelError::Argument { function: "no_interference", arg: "tolerance", accepted: "a length at least zero" });
    }
    for (arg, tape) in [("a", a), ("b", b)] {
        if tape.aabb().is_empty() {
            return Err(ModelError::EmptySolid { function: "no_interference", arg });
        }
    }
    // The field search subdivides its first operand, which must be bounded. Prefer an
    // outside distance for the second and break ties consistently under a finite budget.
    let (da, db) = (a.search_digest(), b.search_digest());
    let rank = |t: &Tape<'_>, digest: Digest| (!finite_aabb(&t.aabb()), t.level().at_least(Level::Outside), digest);
    let swap = rank(a, da) > rank(b, db);
    let (a, b) = if swap { (b, a) } else { (a, b) };
    let most_boxes = o.most_boxes.min(a.limits().most_boxes).min(b.limits().most_boxes);
    let key = CheckKey {
        check: CheckKind::NoInterference,
        tapes: if da <= db { [da, db] } else { [db, da] },
        args: [o.clearance.as_nm(), o.tolerance.as_nm(), i64::from(most_boxes)],
        schema: CHECK_SCHEMA,
    };
    let mut sc = Scratch::new(o.scratch);
    let c = o.clearance.as_m();
    let gap = distance_between_stopping(
        a,
        b,
        DistanceStopOpts { tolerance: o.tolerance.as_m(), most_boxes, stop_below: Some(c), stop_above: Some(c) },
        &mut sc,
    )
    .map_err(ModelError::Inspect)?;
    let (verdict, boxes) = match gap {
        Gap::Empty => return Err(ModelError::EmptySolid { function: "no_interference", arg: if swap { "b" } else { "a" } }),
        Gap::Settled(iv) => (
            judge(iv.lo(), iv.hi(), c, o.clearance, || Ok(Unsettled::Straddles { lo: checked_m(iv.lo())?, hi: checked_m(iv.hi())? }))?,
            0,
        ),
        Gap::BudgetSpent { so_far, boxes } => (judge(so_far.lo(), so_far.hi(), c, o.clearance, || Ok(Unsettled::Budget { boxes }))?, boxes),
    };
    let verdict = match verdict {
        Verdict::Unknown(_) if plant.has(InterferencePlant::UnknownPasses) => Verdict::Pass,
        Verdict::Pass => Verdict::Pass,
        Verdict::Found(f) => Verdict::Found(f),
        Verdict::Unknown(u) => Verdict::Unknown(u),
    };
    Ok(Checked { verdict, key, boxes, samples: 0, points: 0 })
}

fn judge(lo: f64, hi: f64, c: f64, clearance: Length, open: impl FnOnce() -> Result<Unsettled, ModelError>) -> Result<Verdict<Interference>, ModelError> {
    if !lo.is_finite() || hi.is_nan() || hi < lo {
        return Err(ModelError::Argument { function: "no_interference", arg: "gap", accepted: "an ordered interval with a finite lower bound" });
    }
    Ok(if hi < c {
        Verdict::Found(Interference { gap: [checked_m(lo)?, checked_m(hi)?], clearance })
    } else if lo >= c {
        Verdict::Pass
    } else {
        Verdict::Unknown(open()?)
    })
}

/// Median BVH with one part per node. Each slice stores its root at the midpoint.
pub(crate) struct PartNode {
    index: usize,
    bounds: Aabb3,
    subtree: Aabb3,
}

pub(crate) fn spatial_index<'a>(boxes: impl Iterator<Item = Aabb3>, alloc: Alloc<'a>) -> Result<VecGuard<'a, PartNode>, ModelError> {
    fn build(nodes: &mut [PartNode]) {
        if nodes.is_empty() {
            return;
        }
        let mut bounds = Aabb3::EMPTY;
        for node in nodes.iter() {
            bounds = bounds.union(&node.bounds);
        }
        let span = bounds.hi - bounds.lo;
        let coordinate = |v: Vec3| {
            if span.x >= span.y && span.x >= span.z { v.x } else if span.y >= span.z { v.y } else { v.z }
        };
        let mid = nodes.len() / 2;
        nodes.sort_unstable_by(|a, b| {
            coordinate(a.bounds.center()).total_cmp(&coordinate(b.bounds.center()))
                .then(a.index.cmp(&b.index))
        });
        // Each child has at most half the nodes, bounding both walks by usize::BITS.
        let (left, rest) = nodes.split_at_mut(mid);
        if let Some((root, right)) = rest.split_first_mut() {
            root.subtree = bounds;
            build(left);
            build(right);
        }
    }

    let mut nodes = VecGuard::new(alloc);
    for (index, bounds) in boxes.enumerate() {
        if bounds.is_empty() {
            return Err(ModelError::EmptySolid { function: "spatial_index", arg: "bounds" });
        }
        if !finite_aabb(&bounds) {
            return Err(ModelError::Inspect(InspectError::Unbounded { what: "spatial index bounds" }));
        }
        nodes.try_push(PartNode { index, bounds, subtree: bounds })
            .map_err(crate::push_failure("spatial index"))?;
    }
    build(nodes.as_mut_slice());
    Ok(nodes)
}

/// Visit near subtrees first so a nearest-neighbor query can tighten its search radius.
pub(crate) fn visit_parts(
    nodes: &[PartNode],
    query: &Aabb3,
    radius: &mut f64,
    visit: &mut impl FnMut(usize, &mut f64) -> Result<(), ModelError>,
) -> Result<(), ModelError> {
    let gap = |slice: &[PartNode]| slice.get(slice.len() / 2).map_or(f64::INFINITY, |n| query.gap(&n.subtree));
    let (left, rest) = nodes.split_at(nodes.len() / 2);
    let Some((root, right)) = rest.split_first() else { return Ok(()) };
    if query.gap(&root.subtree) > *radius {
        return Ok(());
    }
    let (near, far) = if gap(left) <= gap(right) { (left, right) } else { (right, left) };
    visit_parts(near, query, radius, visit)?;
    if query.gap(&root.bounds) <= *radius {
        visit(root.index, radius)?;
    }
    visit_parts(far, query, radius, visit)
}

/// All-pairs interference check over `parts` in their assembly placements, with O(1) AABB
/// broad-phase pruning (`aabb.gap(&other_aabb) >= clearance` skips separated pairs immediately)
/// and deterministic lexicographical pair ordering `(0, 1), (0, 2), ..., (n - 2, n - 1)`.
/// Returns a three-way [`Verdict<AssemblyInterference>`]: definite collision is reported first,
/// an unsettled pair never becomes a pass.
pub fn no_interference_assembly<P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    parts: &[Part],
    o: InterferenceOpts<'_>,
) -> Result<Checked<AssemblyInterference>, ModelError> {
    if o.clearance <= Length::ZERO {
        return Err(ModelError::Argument {
            function: "no_interference_assembly",
            arg: "clearance",
            accepted: "a length above zero",
        });
    }
    if o.tolerance < Length::ZERO {
        return Err(ModelError::Argument {
            function: "no_interference_assembly",
            arg: "tolerance",
            accepted: "a length at least zero",
        });
    }
    let s = o.scratch;
    let n = parts.len();
    crate::part_number(n)?;
    let mut tapes: VecGuard<'_, Tape<'_>> = VecGuard::new(s);

    for part in parts {
        let t = placed_tape(g, part, Detail::Shape, s)?;
        tapes.try_push(t).map_err(crate::push_failure("assembly interference tapes"))?;
    }

    // A finding names the first offending pair by input index and name.
    let assembly = check_digest(|h| {
        for (part, tape) in parts.iter().zip(tapes.as_slice().iter()) {
            let name = part.name.as_str().as_bytes();
            h(&tape.search_digest());
            h(&tape.limits().most_boxes.to_le_bytes());
            // The byte count fits in one byte because Name::CAP is 48.
            let [len, ..] = name.len().to_le_bytes();
            h(&[len]);
            h(name);
        }
    });
    let key = CheckKey {
        check: CheckKind::NoInterferenceAssembly,
        tapes: [assembly, [0; 32]],
        args: [o.clearance.as_nm(), o.tolerance.as_nm(), i64::from(o.most_boxes)],
        schema: CHECK_SCHEMA,
    };

    let c = o.clearance.as_m();
    let mut total_boxes: u64 = 0;
    let mut first_unknown: Option<Unsettled> = None;

    let tree = spatial_index(tapes.as_slice().iter().map(|t| t.aabb()), s)?;
    let mut candidates = VecGuard::new(s);
    for (i, (part, tape)) in parts.iter().zip(tapes.as_slice().iter()).enumerate() {
        candidates.clear();
        let mut radius = c;
        let bounds = tape.aabb();
        visit_parts(tree.as_slice(), &bounds, &mut radius, &mut |j, _| {
            if j > i {
                let other = tapes.as_slice().get(j).ok_or(ModelError::NoPart { id: crate::part_number(j)? })?;
                if bounds.gap(&other.aabb()) < c {
                    candidates.try_push(j).map_err(crate::push_failure("interference candidates"))?;
                }
            }
            Ok(())
        })?;
        candidates.as_mut_slice().sort_unstable();
        for &j in candidates.as_slice() {
            let id = crate::part_number(j)?;
            let other = tapes.as_slice().get(j).ok_or(ModelError::NoPart { id })?;
            let checked = no_interference(tape, other, o)?;
            total_boxes = total_boxes.saturating_add(checked.boxes);
            match checked.verdict {
                Verdict::Pass => {}
                Verdict::Found(f) => {
                    let found = AssemblyInterference {
                        pair: [crate::part_number(i)?, id],
                        names: [part.name, parts.get(j).ok_or(ModelError::NoPart { id })?.name],
                        gap: f.gap,
                        clearance: o.clearance,
                    };
                    return Ok(Checked { verdict: Verdict::Found(found), key, boxes: total_boxes, samples: 0, points: 0 });
                }
                Verdict::Unknown(u) => {
                    first_unknown.get_or_insert(u);
                }
            }
        }
    }

    let verdict = match first_unknown {
        Some(u) => Verdict::Unknown(u),
        None => Verdict::Pass,
    };
    Ok(Checked { verdict, key, boxes: total_boxes, samples: 0, points: 0 })
}

// ---- fits_within -------------------------------------------------------------------------

/// What [`fits_within`] takes.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct FitOpts<'s> {
    /// Where the tape and the box stack live.
    pub scratch: Alloc<'s>,
    /// How far out a point may be and still fit (also the finest cell). A face of the part flush
    /// with one of the envelope costs about its area over the tolerance squared in boxes: give
    /// the fit you need, not less.
    pub tolerance: Length = Length::nm(100_000),
    /// Box evaluations of the search (rule 18).
    pub most_boxes: u64 = 1 << 22,
}

/// Whether `part` lies within `envelope` (both in one frame) to the tolerance.
pub fn fits_within<P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    part: Solid<Bound>,
    envelope: Solid<Bound>,
    o: FitOpts<'_>,
) -> Result<Checked<Overhang>, ModelError> {
    fits_within_planted(g, part, envelope, o, NoPlant)
}

/// [`fits_within`] with a planted bug, for the tests' controls.
pub fn fits_within_planted<P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    part: Solid<Bound>,
    envelope: Solid<Bound>,
    o: FitOpts<'_>,
    plant: impl Planted<FitPlant>,
) -> Result<Checked<Overhang>, ModelError> {
    if o.tolerance <= Length::ZERO {
        return Err(ModelError::Argument { function: "fits_within", arg: "tolerance", accepted: "a length above zero" });
    }
    let out = if plant.has(FitPlant::Reversed) { g.difference(envelope, part) } else { g.difference(part, envelope) }
        .map_err(ModelError::Cad)?;
    let t = compile(g, out.id(), CompileOpts { alloc: o.scratch, detail: Detail::Shape, .. }).map_err(ModelError::Compile)?;
    let key = CheckKey {
        check: CheckKind::FitsWithin,
        tapes: [t.search_digest(), check_digest(|h| {
            h(&o.most_boxes.to_le_bytes());
        })],
        args: [o.tolerance.as_nm(), 0, 0],
        schema: CHECK_SCHEMA,
    };
    let root = t.aabb();
    if root.is_empty() {
        return Ok(Checked { verdict: Verdict::Pass, key, boxes: 0, samples: 0, points: 0 });
    }
    if !finite_aabb(&root) {
        return Err(ModelError::Inspect(InspectError::Unbounded { what: "the part's box" }));
    }
    let tol = o.tolerance.as_m();
    let mut sc = Scratch::new(o.scratch);
    let mut frames: VecGuard<'_, TapeFrame<'_>> = VecGuard::new(o.scratch);
    let mut stack: VecGuard<'_, Aabb3> = VecGuard::new(o.scratch);
    push(&mut stack, root)?;
    let mut boxes: u64 = 0;
    let mut points: u64 = 0;
    let mut open: u64 = 0;
    let mut near: Option<Vec3> = None;

    loop {
        while frames.as_slice().last().is_some_and(|f| stack.as_slice().len() <= f.stack_base) {
            frames.pop();
        }
        let Some(c) = stack.pop() else { break };
        if boxes >= o.most_boxes {
            let boxes = boxes.saturating_add(1);
            return Ok(Checked { verdict: Verdict::Unknown(Unsettled::Budget { boxes }), key, boxes, samples: 0, points });
        }
        boxes += 1;
        let cur_tape = active_tape(&t, frames.as_slice());
        let side = c.longest_side();
        let (f, choices) = eval_box_with(cur_tape, &c, &mut sc, NoPlant)?;
        if f.lo() > -tol {
            continue;
        }
        let sub = if side > tol * 2.0 { try_simplify(cur_tape, choices, o.scratch)? } else { None };
        let eval_t = sub.as_ref().unwrap_or(cur_tape);
        let centre = c.center();
        points += 1;
        let v = eval_point(eval_t, centre, &mut sc)?;
        if !v.is_finite() {
            open += 1;
            near.get_or_insert(centre);
            continue;
        }
        if v < -tol {
            let found = Overhang { at: checked_point(centre)?, depth: checked_m(-v)? };
            return Ok(Checked { verdict: Verdict::Found(found), key, boxes, samples: 0, points });
        }
        if side <= tol {
            open += 1;
            near.get_or_insert(centre);
            continue;
        }
        if let Some(tape) = sub {
            frames
                .try_push(TapeFrame { tape, region: c, stack_base: stack.as_slice().len() })
                .map_err(crate::push_failure("a check's tape stack"))?;
        }
        for k in split(&c)?.as_slice() {
            push(&mut stack, *k)?;
        }
    }
    let verdict = match near {
        Some(p) => Verdict::Unknown(Unsettled::Open { cells: open, near: checked_point(p)? }),
        None => Verdict::Pass,
    };
    Ok(Checked { verdict, key, boxes, samples: 0, points })
}

// ---- SOTA DFM checks: overhang_check & draft_angle_check ---------------------------------

#[inline]
fn box_dot(lo: Vec3, hi: Vec3, u: Vec3) -> f64 {
    (if u.x >= 0.0 { lo.x } else { hi.x }) * u.x
        + (if u.y >= 0.0 { lo.y } else { hi.y }) * u.y
        + (if u.z >= 0.0 { lo.z } else { hi.z }) * u.z
}

#[derive(Clone, Copy)]
struct MinNode {
    lb: f64,
    b: Aabb3,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<MinNode>() == 56);

impl MinNode {
    /// Order by smallest `lb`, breaking ties by smallest `side` (depth-first straight to a flat
    /// bottom face so finding `z_min` takes `O(log(H / tol))` pops instead of scanning the face).
    #[inline]
    fn better_than(&self, other: &Self) -> bool {
        self.lb < other.lb || (self.lb == other.lb && self.b.longest_side() < other.b.longest_side())
    }
}

const INVALID_HEAP: ModelError = ModelError::Argument {
    function: "min_along", arg: "heap", accepted: "a complete binary heap",
};

fn min_heap_push(h: &mut VecGuard<'_, MinNode>, node: MinNode) -> Result<(), ModelError> {
    let mut i = h.as_slice().len();
    h.try_push(node).map_err(crate::push_failure("a check's extent heap"))?;
    while i > 0 {
        let p = (i - 1) / 2;
        let parent = *h.as_slice().get(p).ok_or(INVALID_HEAP)?;
        if !node.better_than(&parent) {
            break;
        }
        *h.as_mut_slice().get_mut(i).ok_or(INVALID_HEAP)? = parent;
        i = p;
    }
    *h.as_mut_slice().get_mut(i).ok_or(INVALID_HEAP)? = node;
    Ok(())
}

fn min_heap_pop(h: &mut VecGuard<'_, MinNode>) -> Result<Option<MinNode>, ModelError> {
    let Some(last) = h.pop() else { return Ok(None) };
    let Some(&top) = h.as_slice().first() else { return Ok(Some(last)) };
    let mut i = 0;
    // Only internal nodes have children, so 2*i + 2 <= len.
    while i < h.as_slice().len() / 2 {
        let left = 2 * i + 1;
        let child = *h.as_slice().get(left).ok_or(INVALID_HEAP)?;
        let (next, best) = match h.as_slice().get(left + 1) {
            Some(&right) if right.better_than(&child) => (left + 1, right),
            Some(_) | None => (left, child),
        };
        if !best.better_than(&last) {
            break;
        }
        *h.as_mut_slice().get_mut(i).ok_or(INVALID_HEAP)? = best;
        i = next;
    }
    *h.as_mut_slice().get_mut(i).ok_or(INVALID_HEAP)? = last;
    Ok(Some(top))
}

/// Result of locating the solid's minimum extent `min_{f(p) <= 0} dot(p, u)`.
enum MinExtent {
    Found(f64),
    Empty,
    Budget,
}

/// Find the solid's minimum projection along unit vector `u` to within `tol` metres.
fn min_along(
    t: &Tape<'_>,
    root: Aabb3,
    u: Vec3,
    tol: f64,
    most_boxes: u64,
    boxes: &mut u64,
    points: &mut u64,
    sc: &mut Scratch<'_>,
    scratch: Alloc<'_>,
) -> Result<MinExtent, ModelError> {
    let mut heap: VecGuard<'_, MinNode> = VecGuard::new(scratch);
    min_heap_push(&mut heap, MinNode { lb: box_dot(root.lo, root.hi, u), b: root })?;
    let mut ub = f64::INFINITY;
    while let Some(node) = min_heap_pop(&mut heap)? {
        if ub.is_finite() && ub - node.lb <= tol {
            return Ok(MinExtent::Found(node.lb));
        }
        if node.lb >= ub {
            break;
        }
        if *boxes >= most_boxes {
            *boxes = (*boxes).saturating_add(1);
            return Ok(MinExtent::Budget);
        }
        *boxes += 1;
        let c = node.b.center();
        *points += 1;
        let value = eval_point(t, c, sc)?;
        if !value.is_finite() {
            return Err(ModelError::Argument { function: "min_along", arg: "field", accepted: "finite field samples" });
        }
        if value <= 0.0 {
            ub = ub.min(c.dot(u));
            if ub - node.lb <= tol {
                return Ok(MinExtent::Found(node.lb));
            }
        }
        let side = node.b.longest_side();
        if (ub.is_finite() && side <= tol * 0.25) || side <= 1e-9 {
            continue;
        }
        for k in split(&node.b)?.as_slice() {
            let klb = box_dot(k.lo, k.hi, u);
            if klb >= ub {
                continue;
            }
            let (iv, _) = eval_box_with(t, k, sc, NoPlant)?;
            if iv.lo() > 0.0 {
                continue;
            }
            min_heap_push(&mut heap, MinNode { lb: klb, b: *k })?;
        }
    }
    if ub.is_finite() { Ok(MinExtent::Found(ub)) } else { Ok(MinExtent::Empty) }
}

/// Recover a verified outward unit normal at surface sample `s`. Uses the AD gradient `s.g` when
/// non-zero (verifying its outward sign at distance `eps` to guard against `O(1e-16)` sign flips
/// on primitives like `Cone` that compute `±sqrt(dx^2 + dy^2)`), and falls back to central
/// differences at `eps` if AD vanished right on an exact zero of `sqrt`.
fn surface_normal(pr: &mut Probe<'_, '_, '_>, s: &OnSurface, eps: f64) -> Result<Option<Vec3>, ModelError> {
    if let Some(mut n) = s.g.normalized() {
        let Some(fp) = pr.f(s.p + n * eps)? else { return Ok(None) };
        let Some(fm) = pr.f(s.p - n * eps)? else { return Ok(None) };
        if fp < 0.0 && fm > 0.0 {
            n = -n;
        }
        return Ok(Some(n));
    }
    let mut difference = |offset: Vec3| -> Result<Option<f64>, ModelError> {
        let Some(plus) = pr.f(s.p + offset)? else { return Ok(None) };
        Ok(pr.f(s.p - offset)?.map(|minus| plus - minus))
    };
    let Some(fx) = difference(Vec3::new(eps, 0.0, 0.0))? else { return Ok(None) };
    let Some(fy) = difference(Vec3::new(0.0, eps, 0.0))? else { return Ok(None) };
    let Some(fz) = difference(Vec3::new(0.0, 0.0, eps))? else { return Ok(None) };
    Ok(Vec3::new(fx, fy, fz).normalized())
}

fn normalize_dir(dir: [f64; 3], function: &'static str, arg: &'static str) -> Result<Vec3, ModelError> {
    if !dir.iter().all(|v| v.is_finite()) {
        return Err(ModelError::Argument { function, arg, accepted: "a finite non-zero direction" });
    }
    let [x, y, z] = dir;
    let scale = x.abs().max(y.abs()).max(z.abs());
    if scale == 0.0 {
        return Err(ModelError::Argument { function, arg, accepted: "a finite non-zero direction" });
    }
    let v = Vec3::new(x / scale, y / scale, z / scale);
    v.normalized().ok_or(ModelError::Argument { function, arg, accepted: "a finite non-zero direction" })
}

/// Shared configuration for the verified surface-normal DFM checks ([`overhang_check_planted`]
/// and [`draft_angle_check_planted`]).
struct SurfaceCheck<'s> {
    function: &'static str,
    check: CheckKind,
    angle: Angle,
    dir: [f64; 3],
    dir_arg: &'static str,
    flip_eval_dir: bool,
    sample_size: Length,
    base_tolerance: Length,
    base_tol_arg: &'static str,
    tolerance: Length,
    most_boxes: u64,
    most_steps_per_point: u32,
    scratch: Alloc<'s>,
}

/// Deferred local-to-world transform for a surface violation witness.
struct SurfaceHit {
    lin: Mat3,
    shift: Vec3,
    p_local: Vec3,
    n_local: Vec3,
}

impl SurfaceHit {
    fn world(self) -> Result<([Length; 3], [f64; 3]), ModelError> {
        let at_world = self.lin.apply(self.p_local) + self.shift;
        let n_world = self.lin.apply(self.n_local).normalized().ok_or(ModelError::Argument {
            function: "surface normal", arg: "placement", accepted: "a non-singular rigid placement",
        })?;
        Ok((checked_point(at_world)?, n_world.to_array()))
    }
}

/// Validated setup, key derivation, verified octree, hierarchical tape simplification, surface
/// projection, and outward normal walk shared by [`overhang_check_planted`] and
/// [`draft_angle_check_planted`]. Excludes cells and samples within `base_tolerance` above `z_min`
/// along `local_dir`, invoking `check` on `(n_local · eval_dir, hit)` to return the first
/// violating witness face.
fn check_surface_normals<K: Ex, P: Planted<CadPlant>, W, F>(
    g: &Graph<'_, P>,
    part: &Part<K>,
    cfg: SurfaceCheck<'_>,
    mut check: F,
) -> Result<Checked<W>, ModelError>
where
    F: FnMut(f64, SurfaceHit) -> Result<Option<W>, ModelError>,
{
    if cfg.sample_size <= Length::ZERO {
        return Err(ModelError::Argument { function: cfg.function, arg: "sample_size", accepted: "a length above zero" });
    }
    if cfg.base_tolerance < Length::ZERO {
        return Err(ModelError::Argument { function: cfg.function, arg: cfg.base_tol_arg, accepted: "a length at least zero" });
    }
    if cfg.tolerance < Length::ZERO {
        return Err(ModelError::Argument { function: cfg.function, arg: "tolerance", accepted: "a length at least zero" });
    }
    if cfg.most_steps_per_point == 0 {
        return Err(ModelError::Argument { function: cfg.function, arg: "most_steps_per_point", accepted: "at least one" });
    }
    let world_dir = normalize_dir(cfg.dir, cfg.function, cfg.dir_arg)?;
    let lin = part.placement.linear();
    let shift = part.placement.shift_m();
    let local_dir = lin.transpose().apply(world_dir).normalized().ok_or(ModelError::Argument {
        function: cfg.function, arg: "placement", accepted: "a non-singular rigid placement",
    })?;

    let s_tape = compile(g, part.solid.id(), CompileOpts { alloc: cfg.scratch, detail: Detail::Shape, .. })
        .map_err(ModelError::Compile)?;
    let key = CheckKey {
        check: cfg.check,
        tapes: [s_tape.search_digest(), check_digest(|h| {
            for x in local_dir.to_array() {
                h(&x.to_le_bytes());
            }
            h(&cfg.tolerance.as_nm().to_le_bytes());
            h(&cfg.most_boxes.to_le_bytes());
            h(&cfg.most_steps_per_point.to_le_bytes());
        })],
        args: [cfg.angle.as_microarcsec(), cfg.sample_size.as_nm(), cfg.base_tolerance.as_nm()],
        schema: CHECK_SCHEMA,
    };
    let eval_dir = if cfg.flip_eval_dir { -local_dir } else { local_dir };

    let root = s_tape.aabb();
    if root.is_empty() {
        return Ok(Checked { verdict: Verdict::Pass, key, boxes: 0, samples: 0, points: 0 });
    }
    if !finite_aabb(&root) {
        return Err(ModelError::Inspect(InspectError::Unbounded { what: "the part's box" }));
    }

    let leaf = cfg.sample_size.as_m();
    let tol = cfg.tolerance.as_m().max(1e-9);
    let base_tol = cfg.base_tolerance.as_m();
    let z_tol = (base_tol * 0.25).max(tol);

    let mut sc = Scratch::new(cfg.scratch);
    let mut boxes: u64 = 0;
    let samples: u64 = 0;
    let mut points: u64 = 0;

    let z_min = match min_along(&s_tape, root, local_dir, z_tol, cfg.most_boxes, &mut boxes, &mut points, &mut sc, cfg.scratch)? {
        MinExtent::Found(z) => z,
        MinExtent::Empty => return Ok(Checked { verdict: Verdict::Pass, key, boxes, samples, points }),
        MinExtent::Budget => {
            return Ok(Checked { verdict: Verdict::Unknown(Unsettled::Budget { boxes }), key, boxes, samples, points });
        }
    };
    let base_cut = z_min + base_tol;

    let eps = (4.0 * tol).min(leaf * 0.05);
    walk_surface(
        &s_tape, key, leaf, cfg.most_boxes, cfg.most_steps_per_point, boxes, points, &mut sc, cfg.scratch,
        Some(eps),
        // Even when a planted bug flips eval_dir, exclude the base along local_dir.
        |c, reach| box_dot(c.hi, c.lo, local_dir) + reach <= base_cut,
        |p| lin.apply(p) + shift,
        |pr, c| Ok(match project(pr, c, tol, false)? {
            Projected::At(s) if s.p.dot(local_dir) <= base_cut => CellResult::Clear,
            Projected::At(s) => {
                let Some(n_local) = surface_normal(pr, &s, eps)? else {
                    return Ok(CellResult::Open);
                };
                check(n_local.dot(eval_dir), SurfaceHit { lin, shift, p_local: s.p, n_local })?
                    .map_or(CellResult::Clear, CellResult::Found)
            }
            Projected::NoBracket => CellResult::Refine,
            Projected::Spent => CellResult::Open,
        }),
    )
}

/// What [`overhang_check`] takes.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct OverhangOpts<'s> {
    /// Maximum allowed overhang angle from vertical, strictly between `0°` and `90°` (default `45°`).
    pub max_angle: Angle = Angle::microarcsec(45 * UAS_PER_DEGREE),
    /// Where the tape and the box stack live.
    pub scratch: Alloc<'s>,
    /// Upward build direction in the assembly / world frame (need not be unit length, must be
    /// non-zero; defaults to `+Z`).
    pub build_dir: [f64; 3] = [0.0, 0.0, 1.0],
    /// Surface sampling cell side length: overhang patches at least this across are found
    /// (default `2 mm`).
    pub sample_size: Length = Length::nm(2_000_000),
    /// Build-plate contact exclusion height above the part's lowest point along `build_dir`
    /// (default `0.5 mm`).
    pub plate_tolerance: Length = Length::nm(500_000),
    /// How near the surface a sample is placed.
    pub tolerance: Length = Length::nm(1_000),
    /// Cells the search may look at (rule 18).
    pub most_boxes: u64 = 1 << 24,
    /// Field evaluations for one sample's projection, capped at 4096.
    /// A sample that exhausts the budget is unsettled.
    pub most_steps_per_point: u32 = 1 << 12,
}

/// 3D-printing DFM check: verifies that no downward-facing surface of `part` (in its placement,
/// excluding build-plate contact `dot(p, build_dir) <= z_min + plate_tolerance`) exceeds
/// `max_angle` from vertical.
pub fn overhang_check<K: Ex, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    part: &Part<K>,
    o: OverhangOpts<'_>,
) -> Result<Checked<OverhangFace>, ModelError> {
    overhang_check_planted(g, part, o, NoPlant)
}

/// [`overhang_check`] with a planted bug, for the tests' controls.
pub fn overhang_check_planted<K: Ex, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    part: &Part<K>,
    o: OverhangOpts<'_>,
    plant: impl Planted<OverhangPlant>,
) -> Result<Checked<OverhangFace>, ModelError> {
    let right_angle = Angle::microarcsec(90 * UAS_PER_DEGREE);
    if o.max_angle <= Angle::ZERO || o.max_angle >= right_angle {
        return Err(ModelError::Argument {
            function: "overhang_check",
            arg: "max_angle",
            accepted: "an angle strictly between 0 and 90 degrees",
        });
    }
    let sin_max = blaze_math::sin(o.max_angle.as_radians());
    check_surface_normals(
        g,
        part,
        SurfaceCheck {
            function: "overhang_check",
            check: CheckKind::Overhang,
            angle: o.max_angle,
            dir: o.build_dir,
            dir_arg: "build_dir",
            flip_eval_dir: plant.has(OverhangPlant::FlippedBuildDir),
            sample_size: o.sample_size,
            base_tolerance: o.plate_tolerance,
            base_tol_arg: "plate_tolerance",
            tolerance: o.tolerance,
            most_boxes: o.most_boxes,
            most_steps_per_point: o.most_steps_per_point,
            scratch: o.scratch,
        },
        |d, hit| {
            if d < -sin_max - 1e-9 {
                let (at, normal) = hit.world()?;
                let angle = Angle::radians(blaze_math::asin((-d).clamp(0.0, 1.0)));
                Ok(Some(OverhangFace { at, normal, angle, max_angle: o.max_angle }))
            } else {
                Ok(None)
            }
        },
    )
}

/// What [`draft_angle_check`] takes.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct DraftOpts<'s> {
    /// Minimum required draft angle in `[0°, 90°)` (default `2°`).
    pub min_draft: Angle = Angle::microarcsec(2 * UAS_PER_DEGREE),
    /// Where the tape and the box stack live.
    pub scratch: Alloc<'s>,
    /// Mold pull direction in the assembly / world frame (need not be unit length, must be
    /// non-zero; defaults to `+Z`).
    pub pull_dir: [f64; 3] = [0.0, 0.0, 1.0],
    /// Surface sampling cell side length: insufficient-draft / undercut patches at least this
    /// across are found (default `2 mm`).
    pub sample_size: Length = Length::nm(2_000_000),
    /// Parting-plane base exclusion height above the part's lowest point along `pull_dir`
    /// (default `0.5 mm`).
    pub parting_tolerance: Length = Length::nm(500_000),
    /// How near the surface a sample is placed.
    pub tolerance: Length = Length::nm(1_000),
    /// Cells the search may look at (rule 18).
    pub most_boxes: u64 = 1 << 24,
    /// Field evaluations for one sample's projection, capped at 4096.
    /// A sample that exhausts the budget is unsettled.
    pub most_steps_per_point: u32 = 1 << 12,
}

/// Injection-molding / casting DFM check: verifies that every non-parting-plane surface of `part`
/// (in its placement, excluding base contact `dot(p, pull_dir) <= z_min + parting_tolerance`) has
/// draft angle at least `min_draft` relative to `pull_dir` (`dot(n, pull_dir) >= sin(min_draft)`),
/// flagging insufficient draft and undercuts (`dot(n, pull_dir) < 0`).
pub fn draft_angle_check<K: Ex, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    part: &Part<K>,
    o: DraftOpts<'_>,
) -> Result<Checked<DraftFace>, ModelError> {
    draft_angle_check_planted(g, part, o, NoPlant)
}

/// [`draft_angle_check`] with a planted bug, for the tests' controls.
pub fn draft_angle_check_planted<K: Ex, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    part: &Part<K>,
    o: DraftOpts<'_>,
    plant: impl Planted<DraftPlant>,
) -> Result<Checked<DraftFace>, ModelError> {
    let right_angle = Angle::microarcsec(90 * UAS_PER_DEGREE);
    if o.min_draft < Angle::ZERO || o.min_draft >= right_angle {
        return Err(ModelError::Argument {
            function: "draft_angle_check",
            arg: "min_draft",
            accepted: "an angle from 0 up to (not including) 90 degrees",
        });
    }
    let sin_min = blaze_math::sin(o.min_draft.as_radians());
    let ignore_sign = plant.has(DraftPlant::IgnoreUndercutSign);
    check_surface_normals(
        g,
        part,
        SurfaceCheck {
            function: "draft_angle_check",
            check: CheckKind::DraftAngle,
            angle: o.min_draft,
            dir: o.pull_dir,
            dir_arg: "pull_dir",
            flip_eval_dir: false,
            sample_size: o.sample_size,
            base_tolerance: o.parting_tolerance,
            base_tol_arg: "parting_tolerance",
            tolerance: o.tolerance,
            most_boxes: o.most_boxes,
            most_steps_per_point: o.most_steps_per_point,
            scratch: o.scratch,
        },
        |d_raw, hit| {
            let d = if ignore_sign { d_raw.abs() } else { d_raw };
            if d < sin_min - 1e-9 {
                let (at, normal) = hit.world()?;
                let angle = Angle::radians(blaze_math::asin(d_raw.clamp(-1.0, 1.0)));
                Ok(Some(DraftFace { at, normal, angle, min_draft: o.min_draft, undercut: d_raw < -1e-9 }))
            } else {
                Ok(None)
            }
        },
    )
}

// ---- common helpers ----------------------------------------------------------------------

fn push(stack: &mut VecGuard<'_, Aabb3>, b: Aabb3) -> Result<(), ModelError> {
    stack.try_push(b).map_err(crate::push_failure("a check's box stack"))
}

/// The cell cut at the middle of each axis at least half as long as its longest (so cells stay
/// near cubes however flat the start): two, four or eight children, in a fixed order.
fn split(b: &Aabb3) -> Result<FixedVec<Aabb3, 8>, ModelError> {
    let size = b.hi - b.lo;
    let longest = b.longest_side();
    let mid = b.center();
    let cut = [
        size.x * 2.0 >= longest && b.lo.x < mid.x && mid.x < b.hi.x,
        size.y * 2.0 >= longest && b.lo.y < mid.y && mid.y < b.hi.y,
        size.z * 2.0 >= longest && b.lo.z < mid.z && mid.z < b.hi.z,
    ];
    if !cut.iter().any(|&axis| axis) {
        return Err(ModelError::Argument {
            function: "split", arg: "bounds", accepted: "a representable interior midpoint on a long axis",
        });
    }
    let [cut_x, cut_y, cut_z] = cut;
    let mut out = FixedVec::new();
    for i in 0..8usize {
        let (x, y, z) = (i & 1 != 0, i & 2 != 0, i & 4 != 0);
        if (x && !cut_x) || (y && !cut_y) || (z && !cut_z) {
            continue;
        }
        let (mut lo, mut hi) = (b.lo, b.hi);
        if cut_x {
            if x { lo.x = mid.x } else { hi.x = mid.x }
        }
        if cut_y {
            if y { lo.y = mid.y } else { hi.y = mid.y }
        }
        if cut_z {
            if z { lo.z = mid.z } else { hi.z = mid.z }
        }
        out.push(Aabb3::new(lo, hi)).map_err(|blaze_own::Full { .. }| ModelError::Argument {
            function: "split", arg: "bounds", accepted: "at most eight children",
        })?;
    }
    Ok(out)
}

#[cfg(test)]
mod key_tests {
    use super::{InterferenceOpts, OverhangOpts, no_interference, no_interference_assembly, overhang_check};
    use blaze_cad_field::{BoxOpts, CompileOpts, Detail, Graph, GraphOpts, HalfSpaceOpts, Name, Placement, compile};
    use blaze_units::Length;
    use crate::{ModelError, Part, PartOpts, placed_tape};

    #[test]
    fn surface_key_distinguishes_direction_tolerance_and_budgets() -> Result<(), ModelError> {
        let scratch = blaze_own::testing::heap().alloc();
        let mut g = Graph::new(GraphOpts { alloc: scratch, .. });
        let solid = g.cuboid(BoxOpts { size: [Length::mm(10.0); 3], .. })?;
        let part = Part::new(&mut g, PartOpts { solid, name: "cube" })?;
        let opts = OverhangOpts { scratch, most_boxes: 1, .. };
        let key = |o| overhang_check(&g, &part, o).map(|check| check.key);
        let baseline = key(opts)?;
        assert_ne!(baseline, key(OverhangOpts { build_dir: [1e-7, 0.0, 1.0], ..opts })?);
        assert_ne!(baseline, key(OverhangOpts { tolerance: Length::nm(2_000), ..opts })?);
        assert_ne!(baseline, key(OverhangOpts { most_boxes: 2, ..opts })?);
        assert_ne!(baseline, key(OverhangOpts { most_steps_per_point: 1, ..opts })?);
        Ok(())
    }

    #[test]
    fn symmetric_pair_search_and_ordered_assembly_witnesses() -> Result<(), ModelError> {
        let scratch = blaze_own::testing::heap().alloc();
        let mut g = Graph::new(GraphOpts { alloc: scratch, .. });
        let big = g.cuboid(BoxOpts { size: [Length::mm(100.0); 3], .. })?;
        let small = g.cuboid(BoxOpts { size: [Length::mm(1.0); 3], .. })?;
        let a: Part = Part::new(&mut g, PartOpts { solid: big, name: "a" })?.weaken();
        let b: Part = Part::new(&mut g, PartOpts { solid: small, name: "b" })?
            .moved_to(Placement::shift(Length::mm(30.0), Length::ZERO, Length::ZERO)).weaken();
        let ta = placed_tape(&mut g, &a, Detail::Shape, scratch)?;
        let tb = placed_tape(&mut g, &b, Detail::Shape, scratch)?;
        let opts = InterferenceOpts { scratch, clearance: Length::mm(1.0), most_boxes: 1, .. };
        let ab = no_interference(&ta, &tb, opts)?;
        let ba = no_interference(&tb, &ta, opts)?;
        assert_eq!(ab.key, ba.key);
        assert_eq!(ab.verdict, ba.verdict);
        let half = g.half_space(HalfSpaceOpts { .. })?;
        let unbounded = compile(&g, half.id(), CompileOpts { alloc: scratch, .. })?;
        let forward = no_interference(&ta, &unbounded, opts)?;
        let reverse = no_interference(&unbounded, &ta, opts)?;
        assert_eq!(forward, reverse);
        let empty = g.empty()?;
        let te = compile(&g, empty.id(), CompileOpts { alloc: scratch, .. })?;
        assert!(matches!(no_interference(&te, &ta, opts), Err(ModelError::EmptySolid { arg: "a", .. })));
        assert!(matches!(no_interference(&ta, &te, opts), Err(ModelError::EmptySolid { arg: "b", .. })));
        let more = InterferenceOpts { most_boxes: 2, ..opts };
        assert_ne!(ab.key, no_interference(&ta, &tb, more)?.key);
        let first = no_interference_assembly(&mut g, &[a, b], opts)?;
        let reversed = no_interference_assembly(&mut g, &[b, a], opts)?;
        assert_ne!(first.key, reversed.key);
        let renamed = Part { name: Name::new("other"), ..a };
        assert_ne!(first.key, no_interference_assembly(&mut g, &[renamed, b], opts)?.key);
        Ok(())
    }
}
