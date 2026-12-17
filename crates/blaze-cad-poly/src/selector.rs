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
const MAX_SELECTOR_STEPS: usize = MAX_SELECTOR_DEPTH * MAX_SELECTOR_DEPTH;

#[derive(Clone, Copy)]
enum Binary {
    And,
    Or,
}

enum Expr<'a, S> {
    Value(bool),
    Binary(Binary, &'a S, &'a S),
    Not(&'a S),
}

#[derive(Clone, Copy)]
enum Op<'a, S> {
    Eval(&'a S),
    Apply(Binary),
    ApplyNot,
}

/// Both selector algebras evaluate left then right, including errors on either side.
fn evaluate<'a, S: Copy>(
    root: &'a S,
    remaining: &mut usize,
    expand: impl Fn(&'a S, &mut usize) -> Result<Expr<'a, S>, PolyError>,
) -> Result<bool, PolyError> {
    let mut ops = [Op::ApplyNot; MAX_SELECTOR_DEPTH];
    let mut vals = [false; MAX_SELECTOR_DEPTH];
    let limit = PolyError::SelectorDepthExceeded;
    *ops.first_mut().ok_or(limit)? = Op::Eval(root);
    let mut op_len = 1usize;
    let mut val_len = 0usize;
    // A shared subtree can expand exponentially despite a shallow stack.
    while op_len > 0 {
        *remaining = remaining.checked_sub(1).ok_or(limit)?;
        op_len -= 1;
        match *ops.get(op_len).ok_or(limit)? {
            Op::Eval(sel) => match expand(sel, remaining)? {
                Expr::Value(value) => {
                    *vals.get_mut(val_len).ok_or(limit)? = value;
                    val_len += 1;
                }
                Expr::Not(inner) => {
                    let [apply, arg, ..] = ops.get_mut(op_len..).ok_or(limit)? else {
                        return Err(limit);
                    };
                    *apply = Op::ApplyNot;
                    *arg = Op::Eval(inner);
                    op_len += 2;
                }
                Expr::Binary(op, a, b) => {
                    let [apply, right, left, ..] = ops.get_mut(op_len..).ok_or(limit)? else {
                        return Err(limit);
                    };
                    *apply = Op::Apply(op);
                    *right = Op::Eval(b);
                    *left = Op::Eval(a);
                    op_len += 3;
                }
            },
            Op::ApplyNot => {
                let top = vals.get_mut(..val_len).and_then(|v| v.last_mut()).ok_or(limit)?;
                *top = !*top;
            }
            Op::Apply(op) => {
                let [.., lhs, rhs] = vals.get_mut(..val_len).ok_or(limit)? else {
                    return Err(limit);
                };
                *lhs = match op {
                    Binary::And => *lhs && *rhs,
                    Binary::Or => *lhs || *rhs,
                };
                val_len -= 1;
            }
        }
    }
    let &[value] = vals.get(..val_len).ok_or(limit)? else {
        return Err(limit);
    };
    Ok(value)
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
        let [_, _, cz] = mesh.face_centroid(f);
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

impl FaceZBounds {
    fn at_max(self, z: f64) -> bool {
        z >= self.max_z - Z_EXTREME_EPS
    }

    fn at_min(self, z: f64) -> bool {
        z <= self.min_z + Z_EXTREME_EPS
    }
}

fn eval_face_single(
    mesh: &PolyMesh,
    f: u32,
    bounds: FaceZBounds,
    selector: &FaceSelector<'_>,
    remaining: &mut usize,
) -> Result<bool, PolyError> {
    evaluate(selector, remaining, |sel, _| {
        let value = match *sel {
            FaceSelector::Top => mesh.face_normal(f).is_some_and(|[_, _, z]| z >= COS_45),
            FaceSelector::Bottom => mesh.face_normal(f).is_some_and(|[_, _, z]| z <= -COS_45),
            FaceSelector::Sides => mesh.face_normal(f).is_some_and(|[_, _, z]| abs(z) < COS_45),
            FaceSelector::Normal { dir, tol_cos } => {
                if !(-1.0..=1.0).contains(&tol_cos) {
                    return Err(PolyError::InvalidParameter);
                }
                let d = unit(dir).ok_or(PolyError::InvalidParameter)?;
                mesh.face_normal(f).is_some_and(|n| dot(n, d) >= tol_cos)
            }
            FaceSelector::Tag(tag) => mesh.face_metas().get(idx(f)).ok_or(PolyError::InvalidParameter)?.tag == tag,
            FaceSelector::Lineage(lin) => {
                mesh.face_metas().get(idx(f)).ok_or(PolyError::InvalidParameter)?.lineage == lin
            }
            FaceSelector::MaxZ => {
                let [_, _, z] = mesh.face_centroid(f);
                bounds.at_max(z)
            }
            FaceSelector::MinZ => {
                let [_, _, z] = mesh.face_centroid(f);
                bounds.at_min(z)
            }
            FaceSelector::CoordGt { axis, val } => {
                if !val.is_finite() {
                    return Err(PolyError::InvalidParameter);
                }
                *mesh.face_centroid(f).get(axis.index()).ok_or(PolyError::InvalidParameter)? > val
            }
            FaceSelector::And(a, b) => return Ok(Expr::Binary(Binary::And, a, b)),
            FaceSelector::Or(a, b) => return Ok(Expr::Binary(Binary::Or, a, b)),
            FaceSelector::Not(inner) => return Ok(Expr::Not(inner)),
        };
        Ok(Expr::Value(value))
    })
}

fn eval_edge_single(
    mesh: &PolyMesh,
    adj: &EdgeAdjacency,
    e: u32,
    bounds: FaceZBounds,
    selector: &EdgeSelector<'_>,
) -> Result<bool, PolyError> {
    let pe = adj.edges().get(idx(e)).ok_or(PolyError::InvalidParameter)?;
    let a = *mesh.vertices().get(idx(pe.v0)).ok_or(PolyError::InvalidVertexIndex)?;
    let b = *mesh.vertices().get(idx(pe.v1)).ok_or(PolyError::InvalidVertexIndex)?;
    let edge_dir = unit(sub(b, a));
    let halves = adj.edge_halves(e);
    let mut remaining = MAX_SELECTOR_STEPS;
    evaluate(selector, &mut remaining, |sel, remaining| {
        let value = match *sel {
            EdgeSelector::Vertical => edge_dir.is_some_and(|[_, _, z]| abs(z) >= COS_45),
            EdgeSelector::Horizontal => edge_dir.is_some_and(|[_, _, z]| abs(z) < 0.25),
            EdgeSelector::TopRim | EdgeSelector::BottomRim => {
                let top = matches!(sel, EdgeSelector::TopRim);
                let mut has_cap = false;
                let mut has_other = false;
                for h in halves {
                    let [_, _, z] = mesh.face_centroid(h.face);
                    let normal = mesh.face_normal(h.face);
                    let cap = if top {
                        bounds.at_max(z) && normal.is_some_and(|[_, _, z]| z >= COS_45)
                    } else {
                        bounds.at_min(z) && normal.is_some_and(|[_, _, z]| z <= -COS_45)
                    };
                    has_cap |= cap;
                    has_other |= !cap;
                }
                has_cap && has_other
            }
            EdgeSelector::Sharp { min_angle_deg } => {
                if !(0.0..=180.0).contains(&min_angle_deg) {
                    return Err(PolyError::InvalidParameter);
                }
                let min_rad = min_angle_deg * DEG_TO_RAD;
                adj.dihedral_angle_rad(mesh, e).is_some_and(|ang| ang + 1e-9 >= min_rad)
            }
            EdgeSelector::Boundary => adj.is_boundary(e),
            EdgeSelector::OnFaces(fsel) => {
                let mut matched = false;
                for h in halves {
                    if eval_face_single(mesh, h.face, bounds, &fsel, remaining)? {
                        matched = true;
                        break;
                    }
                }
                matched
            }
            EdgeSelector::Between(fa, fb) => {
                if let [first, second] = halves {
                    let (f0, f1) = (first.face, second.face);
                    let a0 = eval_face_single(mesh, f0, bounds, &fa, remaining)?;
                    let b1 = eval_face_single(mesh, f1, bounds, &fb, remaining)?;
                    let a1 = eval_face_single(mesh, f1, bounds, &fa, remaining)?;
                    let b0 = eval_face_single(mesh, f0, bounds, &fb, remaining)?;
                    (a0 && b1) || (a1 && b0)
                } else {
                    false
                }
            }
            EdgeSelector::And(a, b) => return Ok(Expr::Binary(Binary::And, a, b)),
            EdgeSelector::Or(a, b) => return Ok(Expr::Binary(Binary::Or, a, b)),
            EdgeSelector::Not(inner) => return Ok(Expr::Not(inner)),
        };
        Ok(Expr::Value(value))
    })
}

fn collect_selection<T>(
    count: u32,
    alloc: Alloc<'_>,
    matches: impl Fn(u32) -> Result<bool, PolyError>,
    emit: impl Fn(u32, bool) -> Option<T>,
) -> Result<CompactVec<T>, PolyError> {
    if idx(count) > crate::mesh::MAX_MESH_ITEMS {
        return Err(PolyError::InvalidParameter);
    }
    with alloc = alloc {
        let mut out = CompactVec::try_with_capacity(idx(count))?;
        for i in 0..count {
            let matched = match matches(i) {
                Ok(value) => value,
                Err(err) => {
                    out.free();
                    return Err(err);
                }
            };
            if let Some(value) = emit(i, matched) {
                if let Err(err) = push_cap(&mut out, value) {
                    out.free();
                    return Err(PolyError::Alloc(err));
                }
            }
        }
        Ok(out)
    }
}

fn collect_faces<T>(
    mesh: &PolyMesh,
    selector: &FaceSelector<'_>,
    alloc: Alloc<'_>,
    emit: impl Fn(u32, bool) -> Option<T>,
) -> Result<CompactVec<T>, PolyError> {
    let bounds = compute_face_z_bounds(mesh);
    collect_selection(mesh.face_count(), alloc, |f| {
        let mut remaining = MAX_SELECTOR_STEPS;
        eval_face_single(mesh, f, bounds, selector, &mut remaining)
    }, emit)
}

fn collect_edges<T>(
    mesh: &PolyMesh,
    adj: &EdgeAdjacency,
    selector: &EdgeSelector<'_>,
    alloc: Alloc<'_>,
    emit: impl Fn(u32, bool) -> Option<T>,
) -> Result<CompactVec<T>, PolyError> {
    adj.validate_for(mesh)?;
    let bounds = compute_face_z_bounds(mesh);
    collect_selection(adj.edge_count(), alloc, |e| eval_edge_single(mesh, adj, e, bounds, selector), emit)
}

fn selected_index(i: u32, matched: bool) -> Option<u32> {
    matched.then_some(i)
}

fn mask_bit(_: u32, matched: bool) -> Option<u8> {
    Some(u8::from(matched))
}

/// Evaluates `selector` against every face in `mesh`, returning matching face indices in
/// ascending deterministic order.
pub fn select_faces(mesh: &PolyMesh, selector: &FaceSelector<'_>, alloc: Alloc<'_>) -> Result<CompactVec<u32>, PolyError> {
    collect_faces(mesh, selector, alloc, selected_index)
}

/// Evaluates `selector` against every edge in `adj`, returning matching undirected edge
/// indices in ascending deterministic order.
pub fn select_edges(
    mesh: &PolyMesh,
    adj: &EdgeAdjacency,
    selector: &EdgeSelector<'_>,
    alloc: Alloc<'_>,
) -> Result<CompactVec<u32>, PolyError> {
    collect_edges(mesh, adj, selector, alloc, selected_index)
}

/// Returns a per-face `0`/`1` mask for `selector`.
pub(crate) fn face_mask(mesh: &PolyMesh, selector: &FaceSelector<'_>, alloc: Alloc<'_>) -> Result<CompactVec<u8>, PolyError> {
    collect_faces(mesh, selector, alloc, mask_bit)
}

/// Returns a per-edge `0`/`1` mask for `selector`.
pub(crate) fn edge_mask(
    mesh: &PolyMesh,
    adj: &EdgeAdjacency,
    selector: &EdgeSelector<'_>,
    alloc: Alloc<'_>,
) -> Result<CompactVec<u8>, PolyError> {
    collect_edges(mesh, adj, selector, alloc, mask_bit)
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
