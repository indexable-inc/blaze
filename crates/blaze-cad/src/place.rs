//! Relational part placement, 4-state assembly contact graph, and 2D cross-section metrics:
//!
//! - [`exact_bounds`]: branch-and-bound exact 6-face bounding box of any field tape.
//! - [`place_on`], [`align_part`], [`align_to_part`]: relational placement moving only `Part::placement`
//!   (placement stays apart from geometry, so digests and caches survive untouched).
//! - [`contact_graph`]: all-pairs 4-state contact classification (`Intersecting`, `Contact`,
//!   `NearGap`, `Disjoint`) with exact minimum distance and closest witness points.
//! - [`section_metrics`]: 2D cross-section at height `z` returning closed `loop_count`, signed
//!   `area_mm2`, `perimeter_mm`, and `bounds_xy` via SIMD sampling + Marching Squares + Green's theorem.
//!
//! Zero `unsafe`, zero `core::fmt`, zero `as` integer casts, zero stored allocators, zero recursion.

#![blaze::sans_io]

use blaze_cad_field::{
    CadPlant, CompileOpts, Detail, Ex, Graph, InspectError, Lanes, Name, Placement, Points, Scratch, Solid, Tape, compile,
    eval_box, eval_grad, eval_point, eval_points, section, simplify,
};
use blaze_math::{Aabb3, Vec3};
use blaze_own::planted::Planted;
use blaze_own::{Alloc, Vec};
use blaze_text::{Put, Show, Writes};
use blaze_units::Length;

use crate::check::{put_mm, put_point};
use crate::{ModelError, Part, placed_tape};

/// Axis along which [`align_part`] or [`align_to_part`] shifts a part.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AlignAxis {
    X,
    Y,
    Z,
}

impl AlignAxis {
    const fn index(self) -> usize {
        match self {
            AlignAxis::X => 0,
            AlignAxis::Y => 1,
            AlignAxis::Z => 2,
        }
    }
}

/// Which face or centre of a part's exact bounding box is aligned.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AlignAnchor {
    Min,
    Center,
    Max,
}

fn finite_aabb(b: &Aabb3) -> bool {
    let lo = b.lo.to_array();
    let hi = b.hi.to_array();
    lo[0].is_finite()
        && lo[1].is_finite()
        && lo[2].is_finite()
        && hi[0].is_finite()
        && hi[1].is_finite()
        && hi[2].is_finite()
}

fn octants(b: &Aabb3) -> [Aabb3; 8] {
    let l = b.lo;
    let c = b.center();
    let h = b.hi;
    [
        Aabb3::new(Vec3::new(l.x, l.y, l.z), Vec3::new(c.x, c.y, c.z)),
        Aabb3::new(Vec3::new(c.x, l.y, l.z), Vec3::new(h.x, c.y, c.z)),
        Aabb3::new(Vec3::new(l.x, c.y, l.z), Vec3::new(c.x, h.y, c.z)),
        Aabb3::new(Vec3::new(c.x, c.y, l.z), Vec3::new(h.x, h.y, c.z)),
        Aabb3::new(Vec3::new(l.x, l.y, c.z), Vec3::new(c.x, c.y, h.z)),
        Aabb3::new(Vec3::new(c.x, l.y, c.z), Vec3::new(h.x, c.y, h.z)),
        Aabb3::new(Vec3::new(l.x, c.y, c.z), Vec3::new(c.x, h.y, h.z)),
        Aabb3::new(Vec3::new(c.x, c.y, c.z), Vec3::new(h.x, h.y, h.z)),
    ]
}

fn axis_val(v: Vec3, axis: usize) -> f64 {
    match axis {
        0 => v.x,
        1 => v.y,
        _ => v.z,
    }
}

fn with_axis(v: Vec3, axis: usize, val: f64) -> Vec3 {
    match axis {
        0 => Vec3::new(val, v.y, v.z),
        1 => Vec3::new(v.x, val, v.z),
        _ => Vec3::new(v.x, v.y, val),
    }
}

#[derive(Clone, Copy)]
struct MinEntry {
    key: f64,
    a: Aabb3,
    b: Aabb3,
}

fn min_heap_push(h: &mut Vec<MinEntry, Alloc<'_>>, entry: MinEntry) -> Result<(), ModelError> {
    h.try_push(entry).map_err(|_| ModelError::Alloc { what: "branch-and-bound heap" })?;
    let mut i = h.len().saturating_sub(1);
    while i > 0 {
        let p = (i - 1) / 2;
        let pk = h.get(p).map_or(f64::NEG_INFINITY, |e| e.key);
        let ik = h.get(i).map_or(f64::INFINITY, |e| e.key);
        if pk <= ik {
            break;
        }
        h.swap(p, i);
        i = p;
    }
    Ok(())
}

fn min_heap_pop(h: &mut Vec<MinEntry, Alloc<'_>>) -> Option<MinEntry> {
    let n = h.len();
    if n == 0 {
        return None;
    }
    h.swap(0, n - 1);
    let top = h.pop();
    let n = h.len();
    let mut i = 0usize;
    loop {
        let l = 2 * i + 1;
        let r = 2 * i + 2;
        let mut m = i;
        let mut mk = h.get(m).map_or(f64::INFINITY, |e| e.key);
        if l < n {
            let lk = h.get(l).map_or(f64::INFINITY, |e| e.key);
            if lk < mk {
                m = l;
                mk = lk;
            }
        }
        if r < n {
            let rk = h.get(r).map_or(f64::INFINITY, |e| e.key);
            if rk < mk {
                m = r;
            }
        }
        if m == i {
            break;
        }
        h.swap(i, m);
        i = m;
    }
    top
}

/// Finds the exact minimum (`find_max == false`) or maximum (`find_max == true`) coordinate of
/// `tape`'s solid along `axis` (`0=X, 1=Y, 2=Z`) to within `tol` metres via best-first
/// branch-and-bound.
fn exact_axis_extent(
    tape: &Tape<'_>,
    root: &Aabb3,
    axis: usize,
    find_max: bool,
    tol: f64,
    most_boxes: u32,
    sc: &mut Scratch<'_>,
) -> Result<Option<f64>, ModelError> {
    let alloc = sc.alloc();
    let mut heap: Vec<MinEntry, Alloc<'_>> = Vec::new_in(alloc);
    let key_of = |b: &Aabb3| -> f64 {
        if find_max { -axis_val(b.hi, axis) } else { axis_val(b.lo, axis) }
    };
    min_heap_push(&mut heap, MinEntry { key: key_of(root), a: *root, b: Aabb3::EMPTY })?;

    let mut best = if find_max { f64::NEG_INFINITY } else { f64::INFINITY };
    let mut found_any = false;
    let mut spent: u64 = 0;

    while let Some(cur) = min_heap_pop(&mut heap) {
        let bound_val = if find_max { -cur.key } else { cur.key };
        if found_any {
            let gap = if find_max { bound_val - best } else { best - bound_val };
            if gap <= tol {
                return Ok(Some(best));
            }
        }
        spent += 1;
        if spent > u64::from(most_boxes) {
            return Ok(if found_any { Some(best) } else { Some(bound_val) });
        }

        // Probe the centre and the extreme face centre (axis-aligned primitives converge in 1 step).
        let c = cur.a.center();
        let face_coord = if find_max { axis_val(cur.a.hi, axis) } else { axis_val(cur.a.lo, axis) };
        let face_pt = with_axis(c, axis, face_coord);
        for probe in [face_pt, c] {
            if eval_point(tape, probe, sc) <= 1e-12 {
                let pv = axis_val(probe, axis);
                if !found_any || (find_max && pv > best) || (!find_max && pv < best) {
                    best = pv;
                    found_any = true;
                }
            }
        }
        if found_any {
            let gap = if find_max { bound_val - best } else { best - bound_val };
            if gap <= tol {
                return Ok(Some(best));
            }
        }

        for q in octants(&cur.a) {
            let q_ext = if find_max { axis_val(q.hi, axis) } else { axis_val(q.lo, axis) };
            if found_any {
                let can_improve = if find_max { q_ext > best + tol } else { q_ext < best - tol };
                if !can_improve {
                    continue;
                }
            }
            let (iv, _) = eval_box(tape, &q, sc);
            if iv.lo() <= 0.0 {
                min_heap_push(&mut heap, MinEntry { key: key_of(&q), a: q, b: Aabb3::EMPTY })?;
            }
        }
    }

    Ok(if found_any { Some(best) } else { None })
}

/// Computes the tight exact axis-aligned bounding box of `tape` to within `tol` on every face.
pub fn exact_bounds(
    tape: &Tape<'_>,
    tol: Length,
    most_boxes: u32,
    sc: &mut Scratch<'_>,
) -> Result<Aabb3, ModelError> {
    if tol.as_nm() <= 0 {
        return Err(ModelError::Argument {
            function: "exact_bounds",
            arg: "tol",
            accepted: "a length above zero",
        });
    }
    let root = tape.aabb();
    if root.is_empty() {
        return Ok(Aabb3::EMPTY);
    }
    if !finite_aabb(&root) {
        return Err(ModelError::Inspect(InspectError::Unbounded { what: "the tape's box" }));
    }
    let tol_m = tol.as_m();
    let per_face = (most_boxes / 6).max(64);
    let mut lo = [0.0f64; 3];
    let mut hi = [0.0f64; 3];
    for axis in 0..3 {
        let Some(min_v) = exact_axis_extent(tape, &root, axis, false, tol_m, per_face, sc)? else {
            return Ok(Aabb3::EMPTY);
        };
        let Some(max_v) = exact_axis_extent(tape, &root, axis, true, tol_m, per_face, sc)? else {
            return Ok(Aabb3::EMPTY);
        };
        if let Some(slot) = lo.get_mut(axis) {
            *slot = min_v;
        }
        if let Some(slot) = hi.get_mut(axis) {
            *slot = max_v;
        }
    }
    Ok(Aabb3::new(Vec3::from_array(lo), Vec3::from_array(hi)))
}

fn part_world_bounds<K: Ex, P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    part: &Part<K>,
    scratch: Alloc<'_>,
) -> Result<Aabb3, ModelError> {
    let tape = placed_tape(g, part, Detail::Shape, scratch)?;
    let mut sc = Scratch::new(scratch);
    let b = exact_bounds(&tape, Length::nm(100), 1 << 14, &mut sc)?;
    if b.is_empty() {
        return Err(ModelError::EmptySolid { function: "part_world_bounds", arg: "part" });
    }
    Ok(b)
}

fn anchor_of(b: &Aabb3, axis: AlignAxis, anchor: AlignAnchor) -> f64 {
    let a = axis.index();
    match anchor {
        AlignAnchor::Min => axis_val(b.lo, a),
        AlignAnchor::Center => 0.5 * (axis_val(b.lo, a) + axis_val(b.hi, a)),
        AlignAnchor::Max => axis_val(b.hi, a),
    }
}

fn shift_along(axis: AlignAxis, delta: Length) -> Placement {
    match axis {
        AlignAxis::X => Placement::shift(delta, Length::ZERO, Length::ZERO),
        AlignAxis::Y => Placement::shift(Length::ZERO, delta, Length::ZERO),
        AlignAxis::Z => Placement::shift(Length::ZERO, Length::ZERO, delta),
    }
}

/// Translates `part` along `+Z` so its bottom (`min_z`) rests at `base.max_z + gap`, using exact
/// field bounds. Only `part.placement` changes; `part.solid` (geometry digest) is untouched.
pub fn place_on<K: Ex, J: Ex, P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    part: Part<K>,
    base: &Part<J>,
    gap: Length,
    scratch: Alloc<'_>,
) -> Result<Part<K>, ModelError> {
    align_to_part(g, part, base, AlignAxis::Z, AlignAnchor::Min, AlignAnchor::Max, gap, scratch)
}

/// Translates `part` along `axis` so its `anchor` (`Min`, `Center`, or `Max`) sits at `target`.
pub fn align_part<K: Ex, P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    part: Part<K>,
    axis: AlignAxis,
    anchor: AlignAnchor,
    target: Length,
    scratch: Alloc<'_>,
) -> Result<Part<K>, ModelError> {
    let pb = part_world_bounds(g, &part, scratch)?;
    let cur = anchor_of(&pb, axis, anchor);
    let delta = Length::m(target.as_m() - cur);
    let next_placement = shift_along(axis, delta).then_after(&part.placement);
    Ok(part.moved_to(next_placement))
}

/// Translates `part` along `axis` so `part`'s `part_anchor` aligns with `base`'s `base_anchor`
/// plus `gap`.
#[allow(clippy::too_many_arguments)]
pub fn align_to_part<K: Ex, J: Ex, P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    part: Part<K>,
    base: &Part<J>,
    axis: AlignAxis,
    part_anchor: AlignAnchor,
    base_anchor: AlignAnchor,
    gap: Length,
    scratch: Alloc<'_>,
) -> Result<Part<K>, ModelError> {
    let pb = part_world_bounds(g, &part, scratch)?;
    let bb = part_world_bounds(g, base, scratch)?;
    let cur = anchor_of(&pb, axis, part_anchor);
    let dst = anchor_of(&bb, axis, base_anchor) + gap.as_m();
    let delta = Length::m(dst - cur);
    let next_placement = shift_along(axis, delta).then_after(&part.placement);
    Ok(part.moved_to(next_placement))
}

// ---- 4-State Assembly Contact Graph ---------------------------------------------------------

/// Four-state spatial contact relationship between two parts in an assembly.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ContactKind {
    /// Strict volumetric overlap (`f_a < -overlap_tol && f_b < -overlap_tol`).
    Intersecting,
    /// Touching within `contact_tol` with no volumetric interpenetration.
    Contact,
    /// Separated by a narrow clearance (`contact_tol < distance <= near_gap_tol`).
    NearGap,
    /// Clearly separated (`distance > near_gap_tol`).
    Disjoint,
}

impl ContactKind {
    pub const fn word(self) -> &'static str {
        match self {
            ContactKind::Intersecting => "intersecting",
            ContactKind::Contact => "contact",
            ContactKind::NearGap => "near-gap",
            ContactKind::Disjoint => "disjoint",
        }
    }
}

impl Show for ContactKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.word());
    }
}

/// Options for [`contact_graph`] (rule 83, zero stored allocators).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct ContactOpts {
    /// Maximum separation classified as [`ContactKind::Contact`] (default `0.1 mm`).
    pub contact_tol: Length = Length::nm(100_000),
    /// Maximum separation classified as [`ContactKind::NearGap`] (default `2.0 mm`).
    pub near_gap_tol: Length = Length::nm(2_000_000),
    /// Minimum mutual interior depth classified as [`ContactKind::Intersecting`] (default `0.05 mm`).
    pub overlap_tol: Length = Length::nm(50_000),
    /// Box budget per pair search.
    pub most_boxes: u32 = 1 << 15,
}

/// Pairwise contact entry produced by [`contact_graph`].
#[derive(Clone, Copy, PartialEq)]
pub struct ContactPair {
    pub pair: [u32; 2],
    pub names: [Name; 2],
    pub kind: ContactKind,
    /// Minimum separation (`Length::ZERO` when `Intersecting` or flush `Contact`).
    pub distance: Length,
    /// Closest (or overlap witness) point on part A in world coordinates.
    pub closest_a: [Length; 3],
    /// Closest (or overlap witness) point on part B in world coordinates.
    pub closest_b: [Length; 3],
}

impl Show for ContactPair {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.names[0].as_str());
        out.put_str(" <-> ");
        out.put_str(self.names[1].as_str());
        out.put_str(": ");
        out.put_str(self.kind.word());
        out.put_str(" (");
        put_mm(out, self.distance.as_nm(), 3);
        out.put_str(" mm, a=");
        put_point(out, &self.closest_a, 2);
        out.put_str(", b=");
        put_point(out, &self.closest_b, 2);
        out.put_byte(b')');
    }
}

fn clamp_point_to_box(p: Vec3, b: &Aabb3) -> Vec3 {
    p.max(b.lo).min(b.hi)
}

/// Projects `p` toward the zero level set of `tape` via bounded gradient-descent steps (at most 6).
fn project_to_surface(tape: &Tape<'_>, mut p: Vec3, sc: &mut Scratch<'_>) -> Vec3 {
    for _ in 0..6 {
        let (v, g) = eval_grad(tape, p, sc);
        if v.abs() <= 1e-9 {
            break;
        }
        let Some(gn) = g.normalized() else {
            break;
        };
        p = p - gn * v;
    }
    p
}

/// Searches `overlap` for a strictly interior overlap witness where `max(f_a(p), f_b(p)) < -tol`.
fn find_interior_overlap(
    ta: &Tape<'_>,
    tb: &Tape<'_>,
    overlap: &Aabb3,
    tol_m: f64,
    most_boxes: u32,
    sc: &mut Scratch<'_>,
) -> Result<Option<Vec3>, ModelError> {
    if overlap.is_empty() || !finite_aabb(overlap) {
        return Ok(None);
    }
    let alloc = sc.alloc();
    let mut heap: Vec<MinEntry, Alloc<'_>> = Vec::new_in(alloc);
    let (ia, _) = eval_box(ta, overlap, sc);
    let (ib, _) = eval_box(tb, overlap, sc);
    let lb0 = ia.lo().max(ib.lo());
    if lb0 >= -tol_m {
        return Ok(None);
    }
    min_heap_push(&mut heap, MinEntry { key: lb0, a: *overlap, b: Aabb3::EMPTY })?;
    let mut spent: u64 = 0;

    while let Some(cur) = min_heap_pop(&mut heap) {
        if cur.key >= -tol_m {
            return Ok(None);
        }
        spent += 1;
        if spent > u64::from(most_boxes) {
            return Ok(None);
        }
        let c = cur.a.center();
        let va = eval_point(ta, c, sc);
        let vb = eval_point(tb, c, sc);
        if va.max(vb) < -tol_m {
            return Ok(Some(c));
        }
        for q in octants(&cur.a) {
            let (qa, _) = eval_box(ta, &q, sc);
            if qa.lo() >= -tol_m {
                continue;
            }
            let (qb, _) = eval_box(tb, &q, sc);
            let qlb = qa.lo().max(qb.lo());
            if qlb < -tol_m {
                min_heap_push(&mut heap, MinEntry { key: qlb, a: q, b: Aabb3::EMPTY })?;
            }
        }
    }
    Ok(None)
}

/// Dual-octree best-first branch-and-bound computing exact minimum distance and closest surface
/// points `(closest_a, closest_b)` between `ta` and `tb`.
fn closest_points_between(
    ta: &Tape<'_>,
    tb: &Tape<'_>,
    ba0: &Aabb3,
    bb0: &Aabb3,
    tol_m: f64,
    most_boxes: u32,
    sc: &mut Scratch<'_>,
) -> Result<(f64, Vec3, Vec3), ModelError> {
    let alloc = sc.alloc();
    let mut heap: Vec<MinEntry, Alloc<'_>> = Vec::new_in(alloc);
    let lb0 = ba0.gap(bb0);
    min_heap_push(&mut heap, MinEntry { key: lb0, a: *ba0, b: *bb0 })?;

    let mut best_d = f64::INFINITY;
    let mut best_a = ba0.center();
    let mut best_b = bb0.center();
    let mut spent: u64 = 0;

    let mut try_witness = |pa: Vec3, pb: Vec3, best_d: &mut f64, best_a: &mut Vec3, best_b: &mut Vec3, sc: &mut Scratch<'_>| {
        if eval_point(ta, pa, sc) <= 1e-6 && eval_point(tb, pb, sc) <= 1e-6 {
            let d = (pa - pb).length();
            if d < *best_d {
                *best_d = d;
                *best_a = pa;
                *best_b = pb;
            }
        }
    };

    while let Some(cur) = min_heap_pop(&mut heap) {
        if best_d.is_finite() && best_d - cur.key <= tol_m {
            return Ok((best_d, best_a, best_b));
        }
        spent += 1;
        if spent > u64::from(most_boxes) {
            let d = if best_d.is_finite() { best_d } else { cur.key };
            return Ok((d, best_a, best_b));
        }

        // Test closest points of the two boxes (exact in 1 step for touching/axis-aligned boxes!)
        // and surface-projected witnesses.
        let ca = clamp_point_to_box(cur.b.center(), &cur.a);
        let cb = clamp_point_to_box(ca, &cur.b);
        try_witness(ca, cb, &mut best_d, &mut best_a, &mut best_b, sc);

        let pa = project_to_surface(ta, ca, sc);
        let pb = project_to_surface(tb, clamp_point_to_box(pa, &cur.b), sc);
        try_witness(pa, pb, &mut best_d, &mut best_a, &mut best_b, sc);

        let pa2 = cur.a.center();
        let pb2 = cur.b.center();
        try_witness(pa2, pb2, &mut best_d, &mut best_a, &mut best_b, sc);

        if best_d.is_finite() && best_d - cur.key <= tol_m {
            return Ok((best_d, best_a, best_b));
        }

        // Split the larger of the two boxes along all 3 axes.
        let split_a = cur.a.longest_side() >= cur.b.longest_side();
        if split_a {
            for qa in octants(&cur.a) {
                let (fa, _) = eval_box(ta, &qa, sc);
                if fa.lo() > 0.0 {
                    continue;
                }
                let lb = qa.gap(&cur.b);
                if !best_d.is_finite() || lb + tol_m < best_d {
                    min_heap_push(&mut heap, MinEntry { key: lb, a: qa, b: cur.b })?;
                }
            }
        } else {
            for qb in octants(&cur.b) {
                let (fb, _) = eval_box(tb, &qb, sc);
                if fb.lo() > 0.0 {
                    continue;
                }
                let lb = cur.a.gap(&qb);
                if !best_d.is_finite() || lb + tol_m < best_d {
                    min_heap_push(&mut heap, MinEntry { key: lb, a: cur.a, b: qb })?;
                }
            }
        }
    }

    Ok((if best_d.is_finite() { best_d } else { lb0 }, best_a, best_b))
}

/// Computes the all-pairs 4-state assembly contact graph (`Intersecting`, `Contact`, `NearGap`,
/// `Disjoint`) with exact minimum distances and closest witness points for every pair `(i, j)`
/// (`i < j`) in `parts`.
pub fn contact_graph<'a, P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    parts: &[Part],
    o: ContactOpts,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<Vec<ContactPair, Alloc<'a>>, ModelError> {
    if o.contact_tol.as_nm() < 0 {
        return Err(ModelError::Argument {
            function: "contact_graph",
            arg: "contact_tol",
            accepted: "a length at least zero",
        });
    }
    if o.near_gap_tol.as_nm() < o.contact_tol.as_nm() {
        return Err(ModelError::Argument {
            function: "contact_graph",
            arg: "near_gap_tol",
            accepted: "at least contact_tol",
        });
    }
    if o.overlap_tol.as_nm() <= 0 {
        return Err(ModelError::Argument {
            function: "contact_graph",
            arg: "overlap_tol",
            accepted: "a length above zero",
        });
    }

    let n = parts.len();
    let pair_cap = n.saturating_mul(n.saturating_sub(1)) / 2;
    let mut out: Vec<ContactPair, Alloc<'a>> = Vec::try_with_capacity_in(pair_cap, alloc)
        .map_err(|_| ModelError::Alloc { what: "contact_graph pairs" })?;
    if n < 2 {
        return Ok(out);
    }

    let mut tapes: Vec<Tape<'_>, Alloc<'_>> = Vec::try_with_capacity_in(n, scratch)
        .map_err(|_| ModelError::Alloc { what: "contact_graph tapes" })?;
    for part in parts {
        let t = placed_tape(g, part, Detail::Shape, scratch)?;
        tapes
            .try_push(t)
            .map_err(|_| ModelError::Alloc { what: "contact_graph tapes" })?;
    }

    let mut sc = Scratch::new(scratch);
    let contact_m = o.contact_tol.as_m();
    let near_m = o.near_gap_tol.as_m();
    let overlap_m = o.overlap_tol.as_m();
    let dist_tol_m = (contact_m * 0.25).clamp(1e-6, 1e-4);

    for i in 0..n {
        let Some(pi) = parts.get(i) else { continue };
        let Some(ti) = tapes.get(i) else { continue };
        let bi = ti.aabb();
        for j in (i + 1)..n {
            let Some(pj) = parts.get(j) else { continue };
            let Some(tj) = tapes.get(j) else { continue };
            let bj = tj.aabb();

            let i_u32 = u32::try_from(i).unwrap_or(u32::MAX);
            let j_u32 = u32::try_from(j).unwrap_or(u32::MAX);

            // Check strict interior overlap first when bounding boxes meet.
            let overlap = bi.intersect(&bj);
            if !overlap.is_empty()
                && let Some(wp) = find_interior_overlap(ti, tj, &overlap, overlap_m, o.most_boxes / 2, &mut sc)?
            {
                let w_len = [Length::m(wp.x), Length::m(wp.y), Length::m(wp.z)];
                out.try_push(ContactPair {
                    pair: [i_u32, j_u32],
                    names: [pi.name, pj.name],
                    kind: ContactKind::Intersecting,
                    distance: Length::ZERO,
                    closest_a: w_len,
                    closest_b: w_len,
                })
                .map_err(|_| ModelError::Alloc { what: "contact_graph pairs" })?;
                continue;
            }

            let (dist_m, pa, pb) = closest_points_between(ti, tj, &bi, &bj, dist_tol_m, o.most_boxes, &mut sc)?;
            let kind = if dist_m <= contact_m {
                ContactKind::Contact
            } else if dist_m <= near_m {
                ContactKind::NearGap
            } else {
                ContactKind::Disjoint
            };
            let reported_dist = if dist_m <= 1e-7 { Length::ZERO } else { Length::m(dist_m) };
            out.try_push(ContactPair {
                pair: [i_u32, j_u32],
                names: [pi.name, pj.name],
                kind,
                distance: reported_dist,
                closest_a: [Length::m(pa.x), Length::m(pa.y), Length::m(pa.z)],
                closest_b: [Length::m(pb.x), Length::m(pb.y), Length::m(pb.z)],
            })
            .map_err(|_| ModelError::Alloc { what: "contact_graph pairs" })?;
        }
    }

    Ok(out)
}

// ---- 2D Cross-Section Metrics ---------------------------------------------------------------

/// Options for [`section_metrics`] (rule 83, zero stored allocators).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct SectionMetricsOpts {
    /// Grid sampling spacing along X and Y (smaller gives higher area/perimeter accuracy).
    pub step: Length,
    /// Detail level compiled for the slice.
    pub detail: Detail = Detail::Full,
    /// Maximum grid cells allowed (rule 18).
    pub most_cells: u64 = 1 << 20,
}

/// Quantitative 2D cross-section measurements at height `z`.
#[derive(Clone, Copy, PartialEq)]
pub struct SectionReport {
    /// Number of closed boundary contour loops (outer boundaries + interior hole loops).
    pub loop_count: u32,
    /// Total cross-sectional solid area in square millimetres.
    pub area_mm2: f64,
    /// Total contour perimeter length in millimetres.
    pub perimeter_mm: f64,
    /// Tight XY bounds `[min_x, min_y, max_x, max_y]` of the section (`[0; 4]` when empty).
    pub bounds_xy: [Length; 4],
}

impl Show for SectionReport {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str("section: ");
        out.int(self.loop_count);
        out.put_str(" loops, area=");
        out.float(self.area_mm2);
        out.put_str(" mm^2, perimeter=");
        out.float(self.perimeter_mm);
        out.put_str(" mm");
    }
}

fn edge_interp(
    edge: u8,
    x0: f64,
    y0: f64,
    step: f64,
    v00: f64,
    v10: f64,
    v11: f64,
    v01: f64,
) -> (f64, f64) {
    let frac = |a: f64, b: f64| -> f64 {
        let d = b - a;
        if d.abs() <= 1e-18 { 0.5 } else { (-a / d).clamp(0.0, 1.0) }
    };
    match edge {
        0 => (x0 + step * frac(v00, v10), y0),
        1 => (x0 + step, y0 + step * frac(v10, v11)),
        2 => (x0 + step * (1.0 - frac(v11, v01)), y0 + step),
        _ => (x0, y0 + step * (1.0 - frac(v01, v00))),
    }
}

fn edge_id(edge: u8, ix: u32, iy: u32, nx: u32, ny: u32) -> u32 {
    let horiz_count = nx.saturating_mul(ny);
    match edge {
        // Horizontal edge at (ix, iy)
        0 => iy.saturating_mul(nx).saturating_add(ix),
        // Vertical edge at (ix + 1, iy)
        1 => horiz_count
            .saturating_add(iy.saturating_mul(nx))
            .saturating_add(ix.saturating_add(1)),
        // Horizontal edge at (ix, iy + 1)
        2 => iy.saturating_add(1).saturating_mul(nx).saturating_add(ix),
        // Vertical edge at (ix, iy)
        _ => horiz_count
            .saturating_add(iy.saturating_mul(nx))
            .saturating_add(ix),
    }
}

fn uf_find(parent: &mut [u32], mut x: u32) -> u32 {
    let mut root = x;
    for _ in 0..64 {
        let idx = usize::try_from(root).unwrap_or(0);
        let p = parent.get(idx).copied().unwrap_or(root);
        if p == root {
            break;
        }
        root = p;
    }
    for _ in 0..64 {
        let idx = usize::try_from(x).unwrap_or(0);
        let p = parent.get(idx).copied().unwrap_or(root);
        if p == root {
            break;
        }
        if let Some(slot) = parent.get_mut(idx) {
            *slot = root;
        }
        x = p;
    }
    root
}

fn uf_union(parent: &mut [u32], a: u32, b: u32) {
    let ra = uf_find(parent, a);
    let rb = uf_find(parent, b);
    if ra != rb {
        let idx = usize::try_from(rb).unwrap_or(0);
        if let Some(slot) = parent.get_mut(idx) {
            *slot = ra;
        }
    }
}

/// Evaluates the 2D horizontal cross-section of `solid` at world height `z`, returning closed
/// contour loop count, exact sub-cell area (mm²), perimeter (mm), and XY bounds.
pub fn section_metrics<K: Ex, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    solid: Solid<K>,
    z: Length,
    o: SectionMetricsOpts,
    scratch: Alloc<'_>,
) -> Result<SectionReport, ModelError> {
    if o.step.as_nm() <= 0 {
        return Err(ModelError::Argument {
            function: "section_metrics",
            arg: "step",
            accepted: "a length above zero",
        });
    }
    let t3 = compile(g, solid.id(), CompileOpts { alloc: scratch, detail: o.detail, .. })
        .map_err(ModelError::Compile)?;
    let b3 = t3.aabb();
    if b3.is_empty() {
        return Ok(SectionReport {
            loop_count: 0,
            area_mm2: 0.0,
            perimeter_mm: 0.0,
            bounds_xy: [Length::ZERO; 4],
        });
    }
    if !finite_aabb(&b3) {
        return Err(ModelError::Inspect(InspectError::Unbounded { what: "the solid's box" }));
    }
    let z_m = z.as_m();
    if z_m < b3.lo.z - 1e-9 || z_m > b3.hi.z + 1e-9 {
        return Ok(SectionReport {
            loop_count: 0,
            area_mm2: 0.0,
            perimeter_mm: 0.0,
            bounds_xy: [Length::ZERO; 4],
        });
    }

    let plane = Placement::shift(Length::ZERO, Length::ZERO, z);
    let t2 = section(&t3, &plane, scratch).map_err(ModelError::Compile)?;
    let b = t2.aabb();

    let step_nm = u64::try_from(o.step.as_nm()).unwrap_or(1);
    let margin_m = 2.0 * o.step.as_m();
    let min_x = b.lo.x - margin_m;
    let max_x = b.hi.x + margin_m;
    let min_y = b.lo.y - margin_m;
    let max_y = b.hi.y + margin_m;

    let span_x_len: Length = Length::m((max_x - min_x).max(0.0));
    let span_y_len: Length = Length::m((max_y - min_y).max(0.0));
    let span_x_nm = u64::try_from(span_x_len.as_nm().max(1)).unwrap_or(1);
    let span_y_nm = u64::try_from(span_y_len.as_nm().max(1)).unwrap_or(1);
    let cells_x = span_x_nm.div_ceil(step_nm).max(1);
    let cells_y = span_y_nm.div_ceil(step_nm).max(1);
    let total_cells = cells_x.saturating_mul(cells_y);
    if total_cells > o.most_cells {
        return Err(ModelError::Argument {
            function: "section_metrics",
            arg: "step",
            accepted: "grid cell count within SectionMetricsOpts::most_cells",
        });
    }

    let nx = u32::try_from(cells_x + 1).map_err(|_| ModelError::Argument {
        function: "section_metrics",
        arg: "step",
        accepted: "grid width fits in u32",
    })?;
    let ny = u32::try_from(cells_y + 1).map_err(|_| ModelError::Argument {
        function: "section_metrics",
        arg: "step",
        accepted: "grid height fits in u32",
    })?;
    let nx_us = usize::try_from(nx).map_err(|_| ModelError::Alloc { what: "section grid width" })?;
    let ny_us = usize::try_from(ny).map_err(|_| ModelError::Alloc { what: "section grid height" })?;
    let total_samples = nx_us
        .checked_mul(ny_us)
        .ok_or(ModelError::Alloc { what: "section sample grid" })?;

    let step_m = o.step.as_m();
    let origin_x = 0.5 * (min_x + max_x) - 0.5 * f64::from(nx - 1) * step_m;
    let origin_y = 0.5 * (min_y + max_y) - 0.5 * f64::from(ny - 1) * step_m;

    let mut sc = Scratch::new(scratch);
    let slice_box = Aabb3::new(
        Vec3::new(origin_x, origin_y, 0.0),
        Vec3::new(origin_x + f64::from(nx - 1) * step_m, origin_y + f64::from(ny - 1) * step_m, 0.0),
    );
    let simplified = if t2.len() >= 16 {
        let (_, choices) = eval_box(&t2, &slice_box, &mut sc);
        if choices.decided() > 0 { Some(simplify(&t2, choices, scratch)?) } else { None }
    } else {
        None
    };
    let eval_tape = simplified.as_ref().unwrap_or(&t2);

    let mut xs: Vec<f64, Alloc<'_>> = Vec::try_with_capacity_in(nx_us, scratch)
        .map_err(|_| ModelError::Alloc { what: "section x coords" })?;
    let mut ys: Vec<f64, Alloc<'_>> = Vec::try_with_capacity_in(nx_us, scratch)
        .map_err(|_| ModelError::Alloc { what: "section y coords" })?;
    let mut zs: Vec<f64, Alloc<'_>> = Vec::try_with_capacity_in(nx_us, scratch)
        .map_err(|_| ModelError::Alloc { what: "section z coords" })?;
    for ix in 0..nx {
        xs.try_push(origin_x + f64::from(ix) * step_m)
            .map_err(|_| ModelError::Alloc { what: "section x coords" })?;
        ys.try_push(0.0).map_err(|_| ModelError::Alloc { what: "section y coords" })?;
        zs.try_push(0.0).map_err(|_| ModelError::Alloc { what: "section z coords" })?;
    }

    let mut values: Vec<f64, Alloc<'_>> = Vec::try_with_capacity_in(total_samples, scratch)
        .map_err(|_| ModelError::Alloc { what: "section sample grid" })?;
    for _ in 0..total_samples {
        values.try_push(0.0).map_err(|_| ModelError::Alloc { what: "section sample grid" })?;
    }

    for iy in 0..ny {
        let y = origin_y + f64::from(iy) * step_m;
        ys.fill(y);
        let row_start = usize::try_from(iy).unwrap_or(0).saturating_mul(nx_us);
        if let Some(row) = values.get_mut(row_start..row_start + nx_us) {
            eval_points(eval_tape, Points { x: &xs, y: &ys, z: &zs }, row, Lanes::Eight, &mut sc)?;
        }
    }

    // Union-find over grid edge IDs (`2 * nx * ny`) for exact closed-loop counting.
    let edge_table_len = total_samples
        .checked_mul(2)
        .ok_or(ModelError::Alloc { what: "section edge table" })?;
    let mut parent: Vec<u32, Alloc<'_>> = Vec::try_with_capacity_in(edge_table_len, scratch)
        .map_err(|_| ModelError::Alloc { what: "section union-find" })?;
    let mut active: Vec<u8, Alloc<'_>> = Vec::try_with_capacity_in(edge_table_len, scratch)
        .map_err(|_| ModelError::Alloc { what: "section active edges" })?;
    for k in 0..edge_table_len {
        let ku = u32::try_from(k).unwrap_or(u32::MAX);
        parent.try_push(ku).map_err(|_| ModelError::Alloc { what: "section union-find" })?;
        active.try_push(0).map_err(|_| ModelError::Alloc { what: "section active edges" })?;
    }

    let mut area_m2 = 0.0f64;
    let mut perim_m = 0.0f64;
    let mut bx0 = f64::INFINITY;
    let mut by0 = f64::INFINITY;
    let mut bx1 = f64::NEG_INFINITY;
    let mut by1 = f64::NEG_INFINITY;
    let mut any_seg = false;

    for iy in 0..(ny - 1) {
        let row0 = usize::try_from(iy).unwrap_or(0).saturating_mul(nx_us);
        let row1 = row0.saturating_add(nx_us);
        let y0 = origin_y + f64::from(iy) * step_m;
        for ix in 0..(nx - 1) {
            let ix_us = usize::try_from(ix).unwrap_or(0);
            let v00 = values.get(row0 + ix_us).copied().unwrap_or(1.0);
            let v10 = values.get(row0 + ix_us + 1).copied().unwrap_or(1.0);
            let v11 = values.get(row1 + ix_us + 1).copied().unwrap_or(1.0);
            let v01 = values.get(row1 + ix_us).copied().unwrap_or(1.0);

            let m0: u8 = if v00 <= 0.0 { 1 } else { 0 };
            let m1: u8 = if v10 <= 0.0 { 2 } else { 0 };
            let m2: u8 = if v11 <= 0.0 { 4 } else { 0 };
            let m3: u8 = if v01 <= 0.0 { 8 } else { 0 };
            let mask = m0 | m1 | m2 | m3;
            if mask == 0 || mask == 15 {
                continue;
            }

            let center_in = 0.25 * (v00 + v10 + v11 + v01) <= 0.0;
            let segs: [(u8, u8); 2] = match mask {
                1 => [(0, 3), (255, 255)],
                2 => [(1, 0), (255, 255)],
                3 => [(1, 3), (255, 255)],
                4 => [(2, 1), (255, 255)],
                5 => {
                    if center_in {
                        [(2, 3), (0, 1)]
                    } else {
                        [(0, 3), (2, 1)]
                    }
                }
                6 => [(2, 0), (255, 255)],
                7 => [(2, 3), (255, 255)],
                8 => [(3, 2), (255, 255)],
                9 => [(0, 2), (255, 255)],
                10 => {
                    if center_in {
                        [(1, 2), (3, 0)]
                    } else {
                        [(1, 0), (3, 2)]
                    }
                }
                11 => [(1, 2), (255, 255)],
                12 => [(3, 1), (255, 255)],
                13 => [(0, 1), (255, 255)],
                _ => [(3, 0), (255, 255)],
            };

            let x0 = origin_x + f64::from(ix) * step_m;
            for (ea, eb) in segs {
                if ea == 255 {
                    continue;
                }
                let p0 = edge_interp(ea, x0, y0, step_m, v00, v10, v11, v01);
                let p1 = edge_interp(eb, x0, y0, step_m, v00, v10, v11, v01);
                any_seg = true;

                perim_m += blaze_math::hypot(p1.0 - p0.0, p1.1 - p0.1);
                area_m2 += 0.5 * (p0.0 * p1.1 - p1.0 * p0.1);

                bx0 = bx0.min(p0.0).min(p1.0);
                by0 = by0.min(p0.1).min(p1.1);
                bx1 = bx1.max(p0.0).max(p1.0);
                by1 = by1.max(p0.1).max(p1.1);

                let id_a = edge_id(ea, ix, iy, nx, ny);
                let id_b = edge_id(eb, ix, iy, nx, ny);
                if let Some(slot) = active.get_mut(usize::try_from(id_a).unwrap_or(0)) {
                    *slot = 1;
                }
                if let Some(slot) = active.get_mut(usize::try_from(id_b).unwrap_or(0)) {
                    *slot = 1;
                }
                uf_union(&mut parent, id_a, id_b);
            }
        }
    }

    if !any_seg {
        return Ok(SectionReport {
            loop_count: 0,
            area_mm2: 0.0,
            perimeter_mm: 0.0,
            bounds_xy: [Length::ZERO; 4],
        });
    }

    let mut loop_count = 0u32;
    for k in 0..edge_table_len {
        if active.get(k).copied().unwrap_or(0) == 1 {
            let ku = u32::try_from(k).unwrap_or(u32::MAX);
            if uf_find(&mut parent, ku) == ku {
                loop_count = loop_count.saturating_add(1);
            }
        }
    }

    Ok(SectionReport {
        loop_count,
        area_mm2: area_m2.abs() * 1_000_000.0,
        perimeter_mm: perim_m * 1_000.0,
        bounds_xy: [Length::m(bx0), Length::m(by0), Length::m(bx1), Length::m(by1)],
    })
}
