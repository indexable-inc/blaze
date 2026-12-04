//! Composable semantic [`FaceSelector`] and [`EdgeSelector`] algebra.
//!
//! Every selector tree is zero-allocation (`Copy`), and evaluation is strictly iterative
//! (explicit worklist stack, zero recursion) and deterministic.

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::abs;
use blaze_own::cap::CompactVec;
use blaze_own::Alloc;

use crate::PolyError;
use crate::mesh::{EdgeAdjacency, FaceTag, LineageId, PolyMesh};
use crate::vec3::{dot, u32_len, push_cap, sub, unit};

/// Cartesian coordinate axis for geometric predicates.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Axis {
    X,
    Y,
    Z,
}

impl Axis {
    #[inline]
    pub fn index(self) -> usize {
        match self {
            Axis::X => 0,
            Axis::Y => 1,
            Axis::Z => 2,
        }
    }
}

/// Composable declarative predicate over polyhedral mesh faces.
#[derive(Clone, Copy)]
pub enum FaceSelector<'a> {
    /// Outward face normal pointing primarily `+Z` (`dot(n, +Z) >= cos(45 deg)`).
    Top,
    /// Outward face normal pointing primarily `-Z` (`dot(n, -Z) >= cos(45 deg)`).
    Bottom,
    /// Outward face normal primarily horizontal (`|n.z| < cos(45 deg)`).
    Sides,
    /// Outward unit face normal within `acos(tol_cos)` of `dir`.
    Normal { dir: [f64; 3], tol_cos: f64 },
    /// Faces carrying the given semantic [`FaceTag`].
    Tag(FaceTag),
    /// Faces carrying the given persistent [`LineageId`].
    Lineage(LineageId),
    /// Faces whose centroid Z coordinate is within tolerance of the mesh maximum face centroid Z.
    MaxZ,
    /// Faces whose centroid Z coordinate is within tolerance of the mesh minimum face centroid Z.
    MinZ,
    /// Faces whose centroid coordinate along `axis` is strictly greater than `val`.
    CoordGt { axis: Axis, val: f64 },
    /// Logical conjunction of two selectors.
    And(&'a FaceSelector<'a>, &'a FaceSelector<'a>),
    /// Logical disjunction of two selectors.
    Or(&'a FaceSelector<'a>, &'a FaceSelector<'a>),
    /// Logical negation of a selector.
    Not(&'a FaceSelector<'a>),
}

/// Composable declarative predicate over polyhedral mesh edges.
#[derive(Clone, Copy)]
pub enum EdgeSelector<'a> {
    /// Edges aligned primarily with the Z axis (`|dir.z| >= cos(45 deg)`).
    Vertical,
    /// Edges aligned primarily horizontally (`|dir.z| < 0.25`).
    Horizontal,
    /// Rim edges bordering the topmost (`MaxZ`) face(s) and a non-`MaxZ` face.
    TopRim,
    /// Rim edges bordering the bottommost (`MinZ`) face(s) and a non-`MinZ` face.
    BottomRim,
    /// Manifold edges whose outward-normal dihedral angle is at least `min_angle_deg` degrees.
    Sharp { min_angle_deg: f64 },
    /// Open boundary edges (`half_count == 1`).
    Boundary,
    /// Edges with at least one incident face matching the given [`FaceSelector`].
    OnFaces(FaceSelector<'a>),
    /// Manifold edges separating one face matching `A` from another face matching `B`.
    Between(FaceSelector<'a>, FaceSelector<'a>),
    /// Logical conjunction of two edge selectors.
    And(&'a EdgeSelector<'a>, &'a EdgeSelector<'a>),
    /// Logical disjunction of two edge selectors.
    Or(&'a EdgeSelector<'a>, &'a EdgeSelector<'a>),
    /// Logical negation of an edge selector.
    Not(&'a EdgeSelector<'a>),
}

const COS_45: f64 = 0.707_106_781_186_547_5;
const Z_EXTREME_EPS: f64 = 1e-7;
const DEG_TO_RAD: f64 = core::f64::consts::PI / 180.0;
const MAX_SELECTOR_DEPTH: usize = 256;

#[derive(Clone, Copy)]
enum FaceOp<'a> {
    Eval(&'a FaceSelector<'a>),
    ApplyAnd,
    ApplyOr,
    ApplyNot,
}

#[derive(Clone, Copy)]
enum EdgeOp<'a> {
    Eval(&'a EdgeSelector<'a>),
    ApplyAnd,
    ApplyOr,
    ApplyNot,
}

/// Precomputed per-mesh Z bounds of face centroids for `MaxZ`/`MinZ` predicates.
#[derive(Clone, Copy)]
struct FaceZBounds {
    min_z: f64,
    max_z: f64,
}

fn compute_face_z_bounds(mesh: &PolyMesh) -> FaceZBounds {
    let fc = mesh.face_count();
    if fc == 0 {
        return FaceZBounds { min_z: 0.0, max_z: 0.0 };
    }
    let mut min_z = f64::INFINITY;
    let mut max_z = f64::NEG_INFINITY;
    let mut f = 0u32;
    while f < fc {
        let cz = mesh.face_centroid(f)[2];
        if cz < min_z {
            min_z = cz;
        }
        if cz > max_z {
            max_z = cz;
        }
        f += 1;
    }
    FaceZBounds { min_z, max_z }
}

/// Evaluates `selector` on a single face `f` iteratively (zero recursion).
fn eval_face_single(mesh: &PolyMesh, f: u32, bounds: FaceZBounds, selector: &FaceSelector<'_>) -> Result<bool, PolyError> {
    let mut ops: [FaceOp<'_>; MAX_SELECTOR_DEPTH] = [FaceOp::ApplyNot; MAX_SELECTOR_DEPTH];
    let mut op_len = 0usize;
    let mut vals: [bool; MAX_SELECTOR_DEPTH] = [false; MAX_SELECTOR_DEPTH];
    let mut val_len = 0usize;

    ops[0] = FaceOp::Eval(selector);
    op_len += 1;

    while op_len > 0 {
        op_len -= 1;
        match ops[op_len] {
            FaceOp::Eval(sel) => match sel {
                FaceSelector::Top => {
                    let ok = match mesh.face_normal(f) {
                        Some(n) => n[2] >= COS_45,
                        None => false,
                    };
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                FaceSelector::Bottom => {
                    let ok = match mesh.face_normal(f) {
                        Some(n) => n[2] <= -COS_45,
                        None => false,
                    };
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                FaceSelector::Sides => {
                    let ok = match mesh.face_normal(f) {
                        Some(n) => abs(n[2]) < COS_45,
                        None => false,
                    };
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                FaceSelector::Normal { dir, tol_cos } => {
                    let ok = match (mesh.face_normal(f), unit(*dir)) {
                        (Some(n), Some(d)) => dot(n, d) >= *tol_cos,
                        _ => false,
                    };
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                FaceSelector::Tag(tag) => {
                    let ok = mesh.face_meta(f).tag == *tag;
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                FaceSelector::Lineage(lin) => {
                    let ok = mesh.face_meta(f).lineage == *lin;
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                FaceSelector::MaxZ => {
                    let cz = mesh.face_centroid(f)[2];
                    let ok = cz >= bounds.max_z - Z_EXTREME_EPS;
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                FaceSelector::MinZ => {
                    let cz = mesh.face_centroid(f)[2];
                    let ok = cz <= bounds.min_z + Z_EXTREME_EPS;
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                FaceSelector::CoordGt { axis, val } => {
                    let c = mesh.face_centroid(f)[axis.index()];
                    let ok = c > *val;
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                FaceSelector::And(a, b) => {
                    if op_len + 3 > MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    ops[op_len] = FaceOp::ApplyAnd;
                    ops[op_len + 1] = FaceOp::Eval(b);
                    ops[op_len + 2] = FaceOp::Eval(a);
                    op_len += 3;
                }
                FaceSelector::Or(a, b) => {
                    if op_len + 3 > MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    ops[op_len] = FaceOp::ApplyOr;
                    ops[op_len + 1] = FaceOp::Eval(b);
                    ops[op_len + 2] = FaceOp::Eval(a);
                    op_len += 3;
                }
                FaceSelector::Not(inner) => {
                    if op_len + 2 > MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    ops[op_len] = FaceOp::ApplyNot;
                    ops[op_len + 1] = FaceOp::Eval(inner);
                    op_len += 2;
                }
            },
            FaceOp::ApplyAnd => {
                let rhs = vals[val_len - 1];
                let lhs = vals[val_len - 2];
                val_len -= 1;
                vals[val_len - 1] = lhs && rhs;
            }
            FaceOp::ApplyOr => {
                let rhs = vals[val_len - 1];
                let lhs = vals[val_len - 2];
                val_len -= 1;
                vals[val_len - 1] = lhs || rhs;
            }
            FaceOp::ApplyNot => {
                vals[val_len - 1] = !vals[val_len - 1];
            }
        }
    }
    Ok(vals[0])
}

/// Evaluates `selector` on a single edge `e` iteratively (zero recursion).
fn eval_edge_single(
    mesh: &PolyMesh,
    adj: &EdgeAdjacency,
    e: u32,
    bounds: FaceZBounds,
    selector: &EdgeSelector<'_>,
) -> Result<bool, PolyError> {
    let mut ops: [EdgeOp<'_>; MAX_SELECTOR_DEPTH] = [EdgeOp::ApplyNot; MAX_SELECTOR_DEPTH];
    let mut op_len = 0usize;
    let mut vals: [bool; MAX_SELECTOR_DEPTH] = [false; MAX_SELECTOR_DEPTH];
    let mut val_len = 0usize;

    ops[0] = EdgeOp::Eval(selector);
    op_len += 1;

    let pe = adj.edge(e);
    let edge_dir = unit(sub(mesh.vertex(pe.v1), mesh.vertex(pe.v0)));
    let halves = adj.edge_halves(e);

    while op_len > 0 {
        op_len -= 1;
        match ops[op_len] {
            EdgeOp::Eval(sel) => match sel {
                EdgeSelector::Vertical => {
                    let ok = match edge_dir {
                        Some(d) => abs(d[2]) >= COS_45,
                        None => false,
                    };
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                EdgeSelector::Horizontal => {
                    let ok = match edge_dir {
                        Some(d) => abs(d[2]) < 0.25,
                        None => false,
                    };
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                EdgeSelector::TopRim => {
                    let mut has_top_max = false;
                    let mut has_other = false;
                    for h in halves {
                        let is_max_z = mesh.face_centroid(h.face)[2] >= bounds.max_z - Z_EXTREME_EPS;
                        let is_up = match mesh.face_normal(h.face) {
                            Some(n) => n[2] >= COS_45,
                            None => false,
                        };
                        if is_max_z && is_up {
                            has_top_max = true;
                        } else {
                            has_other = true;
                        }
                    }
                    let ok = has_top_max && has_other;
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                EdgeSelector::BottomRim => {
                    let mut has_bot_min = false;
                    let mut has_other = false;
                    for h in halves {
                        let is_min_z = mesh.face_centroid(h.face)[2] <= bounds.min_z + Z_EXTREME_EPS;
                        let is_down = match mesh.face_normal(h.face) {
                            Some(n) => n[2] <= -COS_45,
                            None => false,
                        };
                        if is_min_z && is_down {
                            has_bot_min = true;
                        } else {
                            has_other = true;
                        }
                    }
                    let ok = has_bot_min && has_other;
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                EdgeSelector::Sharp { min_angle_deg } => {
                    let min_rad = *min_angle_deg * DEG_TO_RAD;
                    let ok = match adj.dihedral_angle_rad(mesh, e) {
                        Some(ang) => ang + 1e-9 >= min_rad,
                        None => false,
                    };
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                EdgeSelector::Boundary => {
                    let ok = adj.is_boundary(e);
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                EdgeSelector::OnFaces(fsel) => {
                    let mut ok = false;
                    for h in halves {
                        if eval_face_single(mesh, h.face, bounds, fsel)? {
                            ok = true;
                            break;
                        }
                    }
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                EdgeSelector::Between(fa, fb) => {
                    let ok = if halves.len() == 2 {
                        let f0 = halves[0].face;
                        let f1 = halves[1].face;
                        let a0 = eval_face_single(mesh, f0, bounds, fa)?;
                        let b1 = eval_face_single(mesh, f1, bounds, fb)?;
                        let a1 = eval_face_single(mesh, f1, bounds, fa)?;
                        let b0 = eval_face_single(mesh, f0, bounds, fb)?;
                        (a0 && b1) || (a1 && b0)
                    } else {
                        false
                    };
                    if val_len >= MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    vals[val_len] = ok;
                    val_len += 1;
                }
                EdgeSelector::And(a, b) => {
                    if op_len + 3 > MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    ops[op_len] = EdgeOp::ApplyAnd;
                    ops[op_len + 1] = EdgeOp::Eval(b);
                    ops[op_len + 2] = EdgeOp::Eval(a);
                    op_len += 3;
                }
                EdgeSelector::Or(a, b) => {
                    if op_len + 3 > MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    ops[op_len] = EdgeOp::ApplyOr;
                    ops[op_len + 1] = EdgeOp::Eval(b);
                    ops[op_len + 2] = EdgeOp::Eval(a);
                    op_len += 3;
                }
                EdgeSelector::Not(inner) => {
                    if op_len + 2 > MAX_SELECTOR_DEPTH {
                        return Err(PolyError::SelectorDepthExceeded);
                    }
                    ops[op_len] = EdgeOp::ApplyNot;
                    ops[op_len + 1] = EdgeOp::Eval(inner);
                    op_len += 2;
                }
            },
            EdgeOp::ApplyAnd => {
                let rhs = vals[val_len - 1];
                let lhs = vals[val_len - 2];
                val_len -= 1;
                vals[val_len - 1] = lhs && rhs;
            }
            EdgeOp::ApplyOr => {
                let rhs = vals[val_len - 1];
                let lhs = vals[val_len - 2];
                val_len -= 1;
                vals[val_len - 1] = lhs || rhs;
            }
            EdgeOp::ApplyNot => {
                vals[val_len - 1] = !vals[val_len - 1];
            }
        }
    }
    Ok(vals[0])
}

/// Evaluates `selector` against every face in `mesh`, returning matching face indices in
/// ascending deterministic order.
pub fn select_faces(mesh: &PolyMesh, selector: &FaceSelector<'_>, alloc: Alloc<'_>) -> Result<CompactVec<u32>, PolyError> {
    let fc = mesh.face_count();
    let bounds = compute_face_z_bounds(mesh);
    with alloc = alloc {
        let mut out: CompactVec<u32> = CompactVec::try_with_capacity(idx(fc))?;
        let mut f = 0u32;
        while f < fc {
            let matched = match eval_face_single(mesh, f, bounds, selector) {
                Ok(b) => b,
                Err(e) => {
                    out.free();
                    return Err(e);
                }
            };
            if matched {
                if let Err(e) = push_cap(&mut out, f) {
                    out.free();
                    return Err(PolyError::Alloc(e));
                }
            }
            f += 1;
        }
        Ok(out)
    }
}

/// Evaluates `selector` against every edge in `adj`, returning matching undirected edge
/// indices in ascending deterministic order.
pub fn select_edges(
    mesh: &PolyMesh,
    adj: &EdgeAdjacency,
    selector: &EdgeSelector<'_>,
    alloc: Alloc<'_>,
) -> Result<CompactVec<u32>, PolyError> {
    let ec = adj.edge_count();
    let bounds = compute_face_z_bounds(mesh);
    with alloc = alloc {
        let mut out: CompactVec<u32> = CompactVec::try_with_capacity(idx(ec))?;
        let mut e = 0u32;
        while e < ec {
            let matched = match eval_edge_single(mesh, adj, e, bounds, selector) {
                Ok(b) => b,
                Err(err) => {
                    out.free();
                    return Err(err);
                }
            };
            if matched {
                if let Err(err) = push_cap(&mut out, e) {
                    out.free();
                    return Err(PolyError::Alloc(err));
                }
            }
            e += 1;
        }
        Ok(out)
    }
}

/// Returns a per-face `0`/`1` mask for `selector`.
pub(crate) fn face_mask(mesh: &PolyMesh, selector: &FaceSelector<'_>, alloc: Alloc<'_>) -> Result<CompactVec<u8>, PolyError> {
    let fc = mesh.face_count();
    let bounds = compute_face_z_bounds(mesh);
    with alloc = alloc {
        let mut mask: CompactVec<u8> = CompactVec::try_with_capacity(idx(fc))?;
        let mut f = 0u32;
        while f < fc {
            let matched = match eval_face_single(mesh, f, bounds, selector) {
                Ok(b) => b,
                Err(e) => {
                    mask.free();
                    return Err(e);
                }
            };
            if let Err(e) = push_cap(&mut mask, if matched { 1 } else { 0 }) {
                mask.free();
                return Err(PolyError::Alloc(e));
            }
            f += 1;
        }
        Ok(mask)
    }
}

/// Returns a per-edge `0`/`1` mask for `selector`.
pub(crate) fn edge_mask(
    mesh: &PolyMesh,
    adj: &EdgeAdjacency,
    selector: &EdgeSelector<'_>,
    alloc: Alloc<'_>,
) -> Result<CompactVec<u8>, PolyError> {
    let ec = adj.edge_count();
    let bounds = compute_face_z_bounds(mesh);
    with alloc = alloc {
        let mut mask: CompactVec<u8> = CompactVec::try_with_capacity(idx(ec))?;
        let mut e = 0u32;
        while e < ec {
            let matched = match eval_edge_single(mesh, adj, e, bounds, selector) {
                Ok(b) => b,
                Err(err) => {
                    mask.free();
                    return Err(err);
                }
            };
            if let Err(err) = push_cap(&mut mask, if matched { 1 } else { 0 }) {
                mask.free();
                return Err(PolyError::Alloc(err));
            }
            e += 1;
        }
        Ok(mask)
    }
}

/// Convenience helper: number of faces matched by `selector`.
pub fn count_selected_faces(mesh: &PolyMesh, selector: &FaceSelector<'_>, scratch: Alloc<'_>) -> Result<u32, PolyError> {
    let sel = select_faces(mesh, selector, scratch)?;
    let n = u32_len(sel.len());
    with alloc = scratch {
        sel.free();
    }
    Ok(n)
}
