//! Deterministic craftsmanship lint ([`lint_model`]) with planted-bug controls ([`LintPlant`]).
//!
//! Flags five geometric and assembly craftsmanship defects (and returns zero warnings on a clean
//! model):
//! - [`LintKind::FloatingShell`]: a part in a multi-part assembly disconnected from the main body
//!   beyond `max_float_gap`.
//! - [`LintKind::ThinWall`]: a surface region whose inward opposing-face chord thickness is below
//!   `min_wall`.
//! - [`LintKind::ExtremeAspect`]: a part whose bounding-box `max_extent / min_extent` exceeds
//!   `max_aspect_ratio`.
//! - [`LintKind::RawUnbeveledBox`]: a bare primitive `Box` with `round == 0` (sharp unbeveled box).
//! - [`LintKind::SelfOverlap`]: a pair of assembly parts with strict volumetric overlap.
//!
//! Zero `unsafe`, zero `core::fmt`, zero `as` integer casts, zero stored allocators, bounded loops.

#![blaze::sans_io]

use blaze_cad_field::{
    CadPlant, Detail, Graph, Name, Node, NodeId, RayOpts, Scratch, Shape, Tape, eval_grad, eval_point, ray,
};
use blaze_math::Vec3;
use blaze_own::planted::{NoPlant, Planted, Plants};
use crate::VecGuard;
use blaze_own::{Alloc, FixedVec};
use blaze_text::{Put, Show, Writes};
use blaze_units::Length;

use crate::check::{put_point, spatial_index, visit_parts};
use crate::region::checked_point;
use crate::place::{ContactKind, ContactOpts, contact_pair, exact_bounds, uf_find, validate_contact_opts};
use crate::{ModelError, Part, placed_tape};

/// Maximum findings stored inline in a [`LintReport`] (bounded, zero stored allocators).
pub const MAX_LINT_FINDINGS: usize = 64;

/// Planted-bug controls for [`lint_model_planted`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LintPlant {
    None,
    /// Disables `FloatingShell` detection.
    SkipFloatingShell,
    /// Disables `ThinWall` detection.
    SkipThinWall,
    /// Disables `ExtremeAspect` detection.
    SkipExtremeAspect,
    /// Disables `RawUnbeveledBox` detection.
    SkipRawUnbeveledBox,
    /// Disables `SelfOverlap` detection.
    SkipSelfOverlap,
}

impl Plants for LintPlant {}

/// Craftsmanship issue category flagged by [`lint_model`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LintKind {
    FloatingShell,
    ThinWall,
    ExtremeAspect,
    RawUnbeveledBox,
    SelfOverlap,
}

impl LintKind {
    pub const fn word(self) -> &'static str {
        match self {
            LintKind::FloatingShell => "floating shell",
            LintKind::ThinWall => "thin wall",
            LintKind::ExtremeAspect => "extreme aspect ratio",
            LintKind::RawUnbeveledBox => "raw unbeveled box",
            LintKind::SelfOverlap => "self-overlapping parts",
        }
    }
}

impl Show for LintKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.word());
    }
}

/// One craftsmanship lint finding.
#[derive(Clone, Copy, PartialEq)]
pub struct LintFinding {
    pub kind: LintKind,
    pub part: Name,
    pub other: Option<Name>,
    pub at: [Length; 3],
    /// Measured value (mm for distances/thicknesses, dimensionless ratio for aspect).
    /// A collapsed extent saturates the ratio at `f64::MAX`.
    pub measured: f64,
    /// Configured threshold that was violated.
    pub limit: f64,
}

impl Show for LintFinding {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.kind.word());
        out.put_str(" on `");
        out.put_str(self.part.as_str());
        out.put_byte(b'`');
        if let Some(other) = self.other {
            out.put_str(" / `");
            out.put_str(other.as_str());
            out.put_byte(b'`');
        }
        out.put_str(" at ");
        put_point(out, &self.at, 2);
    }
}

/// Options for [`lint_model`] (rule 83, zero stored allocators).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct LintOpts {
    /// Minimum allowed opposing-face wall thickness (default `1.0 mm`).
    pub min_wall: Length = Length::nm(1_000_000),
    /// Maximum allowed bounding-box aspect ratio `max_side / min_side` (default `25.0`).
    pub max_aspect_ratio: f64 = 25.0,
    /// Maximum gap allowed before a disconnected part is flagged as `FloatingShell` (default `0.5 mm`).
    pub max_float_gap: Length = Length::nm(500_000),
    /// Mutual interior depth threshold for `SelfOverlap` (default `0.05 mm`).
    pub overlap_tol: Length = Length::nm(50_000),
    /// Flag bare primitive `Box` parts with `round == 0` (default `true`).
    pub flag_raw_boxes: bool = true,
    /// Box budget for bounds and contact queries.
    pub most_boxes: u32 = 1 << 14,
}

/// Deterministic craftsmanship lint report (zero stored allocators).
#[derive(Clone, Copy, PartialEq)]
pub struct LintReport {
    pub findings: FixedVec<LintFinding, MAX_LINT_FINDINGS>,
    pub total_found: u32,
    pub truncated: bool,
    pub parts_checked: u32,
}

impl LintReport {
    /// Returns `true` when zero craftsmanship defects were detected.
    pub fn is_clean(&self) -> bool {
        self.total_found == 0
    }

    /// Findings slice.
    pub fn as_slice(&self) -> &[LintFinding] {
        self.findings.as_slice()
    }

    /// Number of stored findings of `kind`.
    pub fn count(&self, kind: LintKind) -> u32 {
        let mut c = 0u32;
        for f in self.findings.as_slice() {
            if f.kind == kind {
                c = c.saturating_add(1);
            }
        }
        c
    }

    fn push(&mut self, f: LintFinding) {
        self.total_found = self.total_found.saturating_add(1);
        if self.findings.push(f).is_err() {
            self.truncated = true;
        }
    }
}

impl Show for LintReport {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        if self.is_clean() {
            out.put_str("clean (0 findings across ");
            out.int(self.parts_checked);
            out.put_str(" parts)");
        } else {
            out.int(self.total_found);
            out.put_str(" lint finding(s) across ");
            out.int(self.parts_checked);
            out.put_str(" parts");
        }
    }
}

/// Inspects a part's unplaced root node (peeling any `Placed`/`Scale` wrappers down the graph)
/// to see whether it is a bare unbeveled `Shape::Box { round: 0, .. }`.
fn is_raw_unbeveled_box<P: Planted<CadPlant>>(g: &Graph<'_, P>, mut id: NodeId) -> Result<bool, ModelError> {
    for _ in 0..g.len() {
        let node = g.get_node(id).ok_or(ModelError::Argument {
            function: "lint_model", arg: "part.solid", accepted: "a valid node in this graph",
        })?;
        match *node {
            Node::Primitive { shape: Shape::Box { round: 0, .. }, .. } => return Ok(true),
            Node::Placed { inner, .. } | Node::Scale { inner, .. } => id = inner,
            Node::Primitive { .. } | Node::Empty | Node::Extrude { .. } | Node::Revolve { .. }
            | Node::Loft { .. } | Node::GuidedLoft { .. } | Node::Affine { .. } | Node::MirrorFold { .. }
            | Node::Repeat { .. } | Node::Boolean { .. } | Node::VariableBoolean { .. } | Node::Grow { .. }
            | Node::Erode { .. } | Node::VariableOffset { .. } | Node::Shell { .. } | Node::Twist { .. }
            | Node::Bend { .. } | Node::Taper { .. } | Node::Detail { .. } | Node::Redistance { .. } => return Ok(false),
        }
    }
    Err(ModelError::Argument {
        function: "lint_model", arg: "part.solid", accepted: "an acyclic chain of valid graph nodes",
    })
}

/// Probes inward opposing-face wall thickness on `tape` across a deterministic 3×3 grid on each
/// of the 6 bounding-box faces. Returns `Some((hit_pos, thickness_m))` for the thinnest opposing
/// wall found below `min_wall_m`.
fn probe_thin_wall(
    tape: &Tape<'_>,
    bounds: &blaze_math::Aabb3,
    min_wall_m: f64,
    sc: &mut Scratch<'_>,
) -> Result<Option<(Vec3, f64)>, ModelError> {
    let finite = |value: f64| {
        if value.is_finite() {
            Ok(value)
        } else {
            Err(ModelError::Argument { function: "probe_thin_wall", arg: "field", accepted: "finite samples" })
        }
    };
    let diag = finite((bounds.hi - bounds.lo).length())?;
    if diag <= 0.0 {
        return Ok(None);
    }
    let ext = bounds.hi - bounds.lo;
    let margin = (diag * 0.05).max(1e-4);
    let max_t = diag + 2.0 * margin;
    let min_step = (min_wall_m * 0.05).clamp(1e-7, 1e-4);

    let fracs: [f64; 3] = [0.25, 0.5, 0.75];
    let mut worst: Option<(Vec3, f64)> = None;

    // 6 face directions: (axis, sign)
    let faces: [(usize, f64); 6] = [
        (0, 1.0),
        (0, -1.0),
        (1, 1.0),
        (1, -1.0),
        (2, 1.0),
        (2, -1.0),
    ];

    for (axis, sign) in faces {
        let lo = bounds.lo;
        let face = |low, high| if sign > 0.0 { high + margin } else { low - margin };
        let dir = match axis {
            0 => Vec3::new(-sign, 0.0, 0.0),
            1 => Vec3::new(0.0, -sign, 0.0),
            _ => Vec3::new(0.0, 0.0, -sign),
        };

        for &fu in &fracs {
            for &fv in &fracs {
                let origin = match axis {
                    0 => Vec3::new(face(lo.x, bounds.hi.x), lo.y + ext.y * fu, lo.z + ext.z * fv),
                    1 => Vec3::new(lo.x + ext.x * fu, face(lo.y, bounds.hi.y), lo.z + ext.z * fv),
                    _ => Vec3::new(lo.x + ext.x * fu, lo.y + ext.y * fv, face(lo.z, bounds.hi.z)),
                };
                let Some(hit) = ray(
                    tape,
                    RayOpts { origin, dir, max_t, min_step, most_steps: 4096 },
                    sc,
                )
                .map_err(ModelError::Inspect)?
                else {
                    continue;
                };
                let Some(n_out) = hit.normal else {
                    continue;
                };
                let p_surf = origin + dir * finite(hit.t)?;
                let inward = -n_out;

                // March inward along `inward = -n_out` up to `min_wall_m` to see if the solid
                // exits through an opposing face (`dot(n_exit, inward) > 0.5`).
                let eps = (min_wall_m * 0.02).clamp(1e-7, 1e-5);
                let mut t = eps;
                let mut exited_at: Option<f64> = None;
                for _ in 0..512 {
                    if t >= min_wall_m {
                        break;
                    }
                    let q = p_surf + inward * t;
                    let v = finite(eval_point(tape, q, sc))?;
                    if v > 0.0 {
                        // Bisect the exit crossing inside `[t_prev, t]`.
                        let mut lo_t = (t - min_step).max(0.0);
                        let mut hi_t = t;
                        for _ in 0..24 {
                            let mid = 0.5 * (lo_t + hi_t);
                            if finite(eval_point(tape, p_surf + inward * mid, sc))? > 0.0 {
                                hi_t = mid;
                            } else {
                                lo_t = mid;
                            }
                        }
                        exited_at = Some(hi_t);
                        break;
                    }
                    let step = (-v).max(min_step);
                    t += step;
                }
                if let Some(thick) = exited_at.filter(|&t| t < min_wall_m) {
                    let exit_p = p_surf + inward * thick;
                    let (_, g_exit) = eval_grad(tape, exit_p, sc);
                    if g_exit.normalized().is_some_and(|n| n.dot(inward) > 0.5) {
                        let better = match worst {
                            None => true,
                            Some((_, prev_t)) => thick < prev_t,
                        };
                        if better {
                            worst = Some((p_surf, thick));
                        }
                    }
                }
            }
        }
    }

    Ok(worst)
}

/// Runs deterministic craftsmanship linting across `parts` in `g`.
pub fn lint_model<P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    parts: &[Part],
    o: LintOpts,
    scratch: Alloc<'_>,
) -> Result<LintReport, ModelError> {
    lint_model_planted(g, parts, o, scratch, NoPlant)
}

/// [`lint_model`] with a [`LintPlant`] seam for planted-bug test controls.
pub fn lint_model_planted<P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    parts: &[Part],
    o: LintOpts,
    scratch: Alloc<'_>,
    plant: impl Planted<LintPlant>,
) -> Result<LintReport, ModelError> {
    if o.min_wall.as_nm() <= 0 {
        return Err(ModelError::Argument {
            function: "lint_model",
            arg: "min_wall",
            accepted: "a length above zero",
        });
    }
    if !(o.max_aspect_ratio > 1.0 && o.max_aspect_ratio.is_finite()) {
        return Err(ModelError::Argument {
            function: "lint_model",
            arg: "max_aspect_ratio",
            accepted: "a finite ratio strictly above 1.0",
        });
    }
    if o.max_float_gap.as_nm() < 0 {
        return Err(ModelError::Argument {
            function: "lint_model",
            arg: "max_float_gap",
            accepted: "a length at least zero",
        });
    }

    let n = parts.len();
    let mut report = LintReport {
        findings: FixedVec::new(),
        total_found: 0,
        truncated: false,
        parts_checked: u32::try_from(n).map_err(|_| ModelError::TooManyParts { most: u32::MAX })?,
    };
    if n == 0 {
        return Ok(report);
    }

    let mut sc = Scratch::new(scratch);
    let mut tapes: VecGuard<'_, Tape<'_>> = VecGuard::new(scratch);
    let mut bounds_list: VecGuard<'_, blaze_math::Aabb3> = VecGuard::new(scratch);

    for part in parts {
        let tape = placed_tape(g, part, Detail::Shape, scratch)?;
        let b = exact_bounds(&tape, Length::nm(1_000), o.most_boxes, &mut sc)?;
        bounds_list
            .try_push(b)
            .map_err(|_| ModelError::Alloc { what: "lint bounds" })?;

        let center = if b.is_empty() {
            [Length::ZERO; 3]
        } else {
            checked_point(b.center())?
        };

        // 1. RawUnbeveledBox
        if o.flag_raw_boxes && !plant.has(LintPlant::SkipRawUnbeveledBox) && is_raw_unbeveled_box(g, part.solid.id())? {
            report.push(LintFinding {
                kind: LintKind::RawUnbeveledBox,
                part: part.name,
                other: None,
                at: center,
                measured: 0.0,
                limit: 0.0,
            });
        }

        // 2. ExtremeAspect
        if !b.is_empty() && !plant.has(LintPlant::SkipExtremeAspect) {
            let ext = b.hi - b.lo;
            let mx = ext.x.max(ext.y).max(ext.z);
            let mn = ext.x.min(ext.y).min(ext.z);
            let aspect = if mn <= 1e-12 { f64::MAX } else { (mx / mn).min(f64::MAX) };
            if aspect > o.max_aspect_ratio {
                report.push(LintFinding {
                    kind: LintKind::ExtremeAspect,
                    part: part.name,
                    other: None,
                    at: center,
                    measured: aspect,
                    limit: o.max_aspect_ratio,
                });
            }
        }

        // 3. ThinWall
        if !b.is_empty() && !plant.has(LintPlant::SkipThinWall) {
            if let Some((pos, thick_m)) = probe_thin_wall(&tape, &b, o.min_wall.as_m(), &mut sc)? {
                report.push(LintFinding {
                    kind: LintKind::ThinWall,
                    part: part.name,
                    other: None,
                    at: checked_point(pos)?,
                    measured: thick_m * 1_000.0,
                    limit: o.min_wall.as_mm(),
                });
            }
        }
        tapes.try_push(tape).map_err(|_| ModelError::Alloc { what: "lint tapes" })?;
    }

    if n < 2 {
        return Ok(report);
    }
    let opts = ContactOpts {
        contact_tol: o.max_float_gap,
        near_gap_tol: o.max_float_gap,
        overlap_tol: o.overlap_tol,
        most_boxes: o.most_boxes,
    };
    validate_contact_opts(opts)?;
    let tree = spatial_index(tapes.iter().map(|t| t.aabb()), scratch)?;
    let mut comp = VecGuard::new(scratch);
    let mut nearest = VecGuard::new(scratch);
    for i in 0..n {
        comp.try_push(i).map_err(|_| ModelError::Alloc { what: "lint components" })?;
        nearest.try_push(f64::INFINITY).map_err(|_| ModelError::Alloc { what: "lint distances" })?;
    }
    let mut pair = |a: usize, b: usize| {
        let (i, j) = (a.min(b), a.max(b));
        let first = u32::try_from(i).map_err(|_| ModelError::TooManyParts { most: u32::MAX })?;
        let second = u32::try_from(j).map_err(|_| ModelError::TooManyParts { most: u32::MAX })?;
        contact_pair(
            parts.get(i).ok_or(ModelError::NoPart { id: first })?,
            parts.get(j).ok_or(ModelError::NoPart { id: second })?,
            tapes.get(i).ok_or(ModelError::NoPart { id: first })?,
            tapes.get(j).ok_or(ModelError::NoPart { id: second })?,
            [first, second], opts, &mut sc,
        )
    };
    // Round outwards by one grid unit because contact distances are reported in nm.
    let limit = o.max_float_gap.as_m() + 1e-9;
    let mut candidates = VecGuard::new(scratch);
    let invalid_index = || ModelError::Argument {
        function: "lint_model", arg: "parts", accepted: "valid contact component indices",
    };
    for (i, tape) in tapes.iter().enumerate() {
        candidates.clear();
        let mut radius = limit;
        visit_parts(&tree, &tape.aabb(), &mut radius, &mut |j, _| {
            if j > i {
                candidates.try_push(j).map_err(|_| ModelError::Alloc { what: "lint contact candidates" })?;
            }
            Ok(())
        })?;
        candidates.as_mut_slice().sort_unstable();
        for &j in candidates.as_slice() {
            let cp = pair(i, j)?;
            let d = cp.distance.as_m();
            for index in [i, j] {
                let distance = nearest.get_mut(index).ok_or_else(invalid_index)?;
                *distance = (*distance).min(d);
            }
            if cp.distance <= o.max_float_gap {
                let a = uf_find(&mut comp, i)?;
                let b = uf_find(&mut comp, j)?;
                *comp.get_mut(a.max(b)).ok_or_else(invalid_index)? = a.min(b);
            }
            if cp.kind == ContactKind::Intersecting && !plant.has(LintPlant::SkipSelfOverlap) {
                let [part, other] = cp.names;
                report.push(LintFinding {
                    kind: LintKind::SelfOverlap,
                    part,
                    other: Some(other),
                    at: cp.closest_a,
                    measured: 0.0,
                    limit: o.overlap_tol.as_mm(),
                });
            }
        }
    }
    if !plant.has(LintPlant::SkipFloatingShell) {
        let root = uf_find(&mut comp, 0)?;
        for (i, part) in parts.iter().enumerate() {
            if uf_find(&mut comp, i)? == root {
                continue;
            }
            let mut best = *nearest.get(i).ok_or_else(invalid_index)?;
            if best > o.max_float_gap.as_m() {
                let mut radius = best + 1e-9;
                let tape = tapes.get(i).ok_or_else(invalid_index)?;
                visit_parts(&tree, &tape.aabb(), &mut radius, &mut |j, bound| {
                    if j != i {
                        best = best.min(pair(i, j)?.distance.as_m());
                        *bound = best + 1e-9;
                    }
                    Ok(())
                })?;
            }
            report.push(LintFinding {
                kind: LintKind::FloatingShell,
                part: part.name,
                other: None,
                at: checked_point(bounds_list.get(i).ok_or_else(invalid_index)?.center())?,
                measured: best * 1_000.0,
                limit: o.max_float_gap.as_mm(),
            });
        }
    }
    Ok(report)
}
