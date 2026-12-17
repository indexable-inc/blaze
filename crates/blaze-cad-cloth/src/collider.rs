//! Unified collision field combining:
//! 1. Deterministic BVH over arbitrary triangle meshes (`spacer.glb` body, `mag_boots.glb`,
//!    `wrist_unit.glb`, or an already-draped inner garment layer) with exact angle-weighted
//!    pseudonormals (Baerentzen & Aanaes 2005) for robust inside/outside sign classification.
//! 2. Optional smooth anatomical modesty bridge (prevents cloth from vacuum-sucking into chest
//!    cleavage, groin cleft, or buttock cleft during outer-garment draping).
//! 3. Native composition with any `blaze-cad-field::Tape` rigid CAD solid (`min(d_mesh, d_cad)`),
//!    so cloth collides directly against hard-surface Blaze-CAD equipment (holsters, plates, gear)
//!    with zero mesh conversion!

#![blaze::sans_io]

use blaze_cad_field::{Scratch, Tape, eval_grad, eval_point};
use blaze_cad_mesh::{ClosestTrianglePoint, TriangleRegion};
use blaze_int::idx;
use blaze_math::{Aabb3, Vec3, acos, sqrt};
use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec};

use crate::ipc::{contact_point_valid, triangle_hit};
use crate::{ClothError, push};

/// Result of querying the unified collision field at a 3D point `p`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct ContactQuery {
    /// Signed distance (`< 0` inside obstacle, `> 0` outside obstacle, `f64::MAX` absent or invalid).
    pub signed_dist: f64,
    /// Closest point on the obstacle surface.
    pub closest: Vec3,
    /// Unit outward normal pointing away from the obstacle interior.
    pub normal: Vec3,
}

impl ContactQuery {
    /// A finite sentinel for an empty field or an invalid query.
    fn absent(p: Vec3) -> Self {
        Self {
            signed_dist: f64::MAX,
            closest: if contact_point_valid(p) { p } else { Vec3::ZERO },
            normal: Vec3::new(0.0, 1.0, 0.0),
        }
    }
}

#[derive(Clone, Copy)]
struct BvhNode {
    bounds: Aabb3,
    /// For leaves: `count > 0`, `first` indexes into `tri_order`.
    /// For internal nodes: `count == 0`, `first` is left child index (`right = first + 1`).
    first: u32,
    count: u32,
}

const LEAF_TRIS: usize = 8;
const INVALID_BVH: ClothError = ClothError::Invalid("collider BVH index");

fn bvh_id(n: usize) -> Result<u32, ClothError> {
    crate::checked_int::<u32, _>(n, INVALID_BVH)
}

#[blaze::linear]
struct ColliderData {
    // Bounds, leaf order and normals are derived from this snapshot. Rebuild to change geometry.
    positions: Vec<Vec3>,
    triangles: Vec<[u32; 3]>,
    /// Per-vertex angle-weighted pseudonormals.
    vert_normals: Vec<Vec3>,
    /// Per-triangle face unit normals.
    face_normals: Vec<Vec3>,
    /// Ordered triangle indices referenced by BVH leaves.
    tri_order: Vec<u32>,
    nodes: Vec<BvhNode>,
}

impl DropWith<Alloc<'_>> for ColliderData {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.positions.drop_with(alloc);
        self.triangles.drop_with(alloc);
        self.vert_normals.drop_with(alloc);
        self.face_normals.drop_with(alloc);
        self.tri_order.drop_with(alloc);
        self.nodes.drop_with(alloc);
    }
}

/// Deterministic BVH triangle collider with exact closest-point + angle-weighted pseudonormal sign.
pub struct MeshCollider<'a> {
    // One teardown grant for the immutable snapshot, shared by all six columns.
    snapshot: crate::Storage<'a, ColliderData>,
    /// Optional smooth anatomical modesty bridge capsules/ellipsoids (for outer garments).
    pub modesty_enabled: bool,
    /// When `true` (used for single-sided already-draped inner cloth layers), only applies
    /// outward push within a local surface band (`<= 24 mm`) so distant vertices across open
    /// hems/cuffs never suffer sign-inversion catapulting.
    pub is_open_sheet: bool,
}

impl<'a> MeshCollider<'a> {
    /// Vertex positions used to build this BVH. Rebuild the collider to change geometry.
    pub fn positions(&self) -> &[Vec3] {
        &self.snapshot.0.positions
    }

    /// Face indices into [`Self::positions`], in input order.
    pub fn triangles(&self) -> &[[u32; 3]] {
        &self.snapshot.0.triangles
    }

    /// Build a deterministic BVH collider from `positions` and `triangles`.
    pub fn build(
        positions: &[Vec3],
        triangles: &[[u32; 3]],
        modesty_enabled: bool,
        alloc: Alloc<'a>,
    ) -> Result<Self, ClothError> {
        if triangles.len() > crate::MAX_ELEMENTS || positions.len() > crate::MAX_ELEMENTS {
            return Err(ClothError::Invalid("collider exceeds mesh size limit"));
        }
        if !positions.iter().copied().all(contact_point_valid) {
            return Err(ClothError::Invalid("collider position"));
        }
        if triangles.iter().any(|tri| tri.iter().any(|&i| idx(i) >= positions.len())) {
            return Err(ClothError::Invalid("collider triangle index"));
        }
        let mut pos_copy = crate::Scratch::new(alloc);
        pos_copy.try_extend_from_slice(positions)?;
        let mut tri_copy = crate::Scratch::new(alloc);
        tri_copy.try_extend_from_slice(triangles)?;
        let n_verts = pos_copy.len();
        let n_tris = tri_copy.len();

        let mut vert_normals = crate::Scratch::new(alloc);
        for _ in 0..n_verts {
            push(&mut vert_normals, Vec3::ZERO)?;
        }
        let mut face_normals = crate::Scratch::new(alloc);
        let mut tri_order = crate::Scratch::new(alloc);
        let mut centroids = crate::Scratch::new(alloc);
        let mut tri_boxes = crate::Scratch::new(alloc);

        for (ti, &[ia, ib, ic]) in tri_copy.as_slice().iter().enumerate() {
            let point = |i| pos_copy.as_slice().get(idx(i)).copied().ok_or(ClothError::Invalid("collider triangle index"));
            let a = point(ia)?;
            let b = point(ib)?;
            let c = point(ic)?;
            let ab = b - a;
            let ac = c - a;
            let bc = c - b;
            let cross = ab.cross(ac);
            let len = cross.length();
            let fnrm = if len > 1e-12 { cross * (1.0 / len) } else { Vec3::new(0.0, 1.0, 0.0) };
            push(&mut face_normals, fnrm)?;

            if len > 1e-12 {
                let ang_a = corner_angle(ab, ac);
                let ang_b = corner_angle(a - b, bc);
                let ang_c = corner_angle(a - c, b - c);
                for (i, angle) in [(ia, ang_a), (ib, ang_b), (ic, ang_c)] {
                    let n = vert_normals.as_mut_slice().get_mut(idx(i)).ok_or(INVALID_BVH)?;
                    *n = *n + fnrm * angle;
                }
            }
            push(&mut tri_order, bvh_id(ti)?)?;
            push(&mut centroids, (a + b + c) * (1.0 / 3.0))?;
            let lo = Vec3::new(a.x.min(b.x).min(c.x), a.y.min(b.y).min(c.y), a.z.min(b.z).min(c.z));
            let hi = Vec3::new(a.x.max(b.x).max(c.x), a.y.max(b.y).max(c.y), a.z.max(b.z).max(c.z));
            push(&mut tri_boxes, Aabb3::new(lo, hi))?;
        }
        for n in vert_normals.as_mut_slice().iter_mut() {
            let l = n.length();
            *n = if l > 1e-12 { *n * (1.0 / l) } else { Vec3::new(0.0, 1.0, 0.0) };
        }

        let mut nodes = crate::Scratch::new(alloc);
        if n_tris > 0 {
            // Iterative (non-recursive, Blaze rule 18) top-down median-split BVH construction.
            let root_box = range_bounds(tri_order.as_slice(), tri_boxes.as_slice(), 0, n_tris)?;
            push(&mut nodes, BvhNode { bounds: root_box, first: 0, count: bvh_id(n_tris)? })?;

            let mut stack = crate::Scratch::new(alloc);
            push(&mut stack, (0usize, 0usize, n_tris))?;

            // Each split creates two nonempty children. At most n_tris leaves
            // and n_tris - 1 internal nodes fit under the mesh size limit.
            for _ in 0..(2 * n_tris - 1) {
                let Some((node_idx, start, end)) = stack.pop() else { break };
                let count = end - start;
                if count <= LEAF_TRIS {
                    let leaf = nodes.as_mut_slice().get_mut(node_idx).ok_or(INVALID_BVH)?;
                    leaf.first = bvh_id(start)?;
                    leaf.count = bvh_id(count)?;
                    continue;
                }
                // Compute centroid bounds to choose longest axis deterministically.
                let mut cmin = Vec3::new(f64::INFINITY, f64::INFINITY, f64::INFINITY);
                let mut cmax = Vec3::new(f64::NEG_INFINITY, f64::NEG_INFINITY, f64::NEG_INFINITY);
                let slice = tri_order.as_mut_slice().get_mut(start..end).ok_or(INVALID_BVH)?;
                for &ti in slice.iter() {
                    let c = *centroids.as_slice().get(idx(ti)).ok_or(INVALID_BVH)?;
                    cmin = Vec3::new(cmin.x.min(c.x), cmin.y.min(c.y), cmin.z.min(c.z));
                    cmax = Vec3::new(cmax.x.max(c.x), cmax.y.max(c.y), cmax.z.max(c.z));
                }
                let ext = cmax - cmin;
                let axis = if ext.x >= ext.y && ext.x >= ext.z {
                    0
                } else if ext.y >= ext.z {
                    1
                } else {
                    2
                };
                // Every centroid in this slice was checked above.
                let component = |i| centroids.as_slice().get(idx(i)).map(|&c| axis_val(c, axis)).unwrap_or(f64::INFINITY);
                slice.sort_unstable_by(|&a, &b| component(a).total_cmp(&component(b)).then_with(|| a.cmp(&b)));
                let mid = start + count / 2;
                let left_box = range_bounds(tri_order.as_slice(), tri_boxes.as_slice(), start, mid)?;
                let right_box = range_bounds(tri_order.as_slice(), tri_boxes.as_slice(), mid, end)?;
                let left_idx = nodes.len();
                push(&mut nodes, BvhNode { bounds: left_box, first: bvh_id(start)?, count: bvh_id(mid - start)? })?;
                push(&mut nodes, BvhNode { bounds: right_box, first: bvh_id(mid)?, count: bvh_id(end - mid)? })?;
                let parent = nodes.as_mut_slice().get_mut(node_idx).ok_or(INVALID_BVH)?;
                parent.first = bvh_id(left_idx)?;
                parent.count = 0;
                push(&mut stack, (left_idx + 1, mid, end))?;
                push(&mut stack, (left_idx, start, mid))?;
            }
            if !stack.as_slice().is_empty() {
                return Err(ClothError::Invalid("collider BVH exceeded node limit"));
            }
        }

        let data = ColliderData {
            positions: pos_copy.into_vec(),
            triangles: tri_copy.into_vec(),
            vert_normals: vert_normals.into_vec(),
            face_normals: face_normals.into_vec(),
            tri_order: tri_order.into_vec(),
            nodes: nodes.into_vec(),
        };
        Ok(Self {
            snapshot: crate::owned(data, alloc),
            modesty_enabled,
            is_open_sheet: false,
        })
    }

    /// Build a deterministic BVH collider for an already-draped single-sided inner cloth layer.
    pub fn build_open_sheet(
        positions: &[Vec3],
        triangles: &[[u32; 3]],
        alloc: Alloc<'a>,
    ) -> Result<Self, ClothError> {
        let mut col = Self::build(positions, triangles, false, alloc)?;
        col.is_open_sheet = true;
        Ok(col)
    }

    // Guard leaf lookups against accidental crate-internal changes to the snapshot.
    fn triangle(&self, ti: u32) -> Option<([u32; 3], Vec3, Vec3, Vec3)> {
        let ids = *self.snapshot.0.triangles.get(idx(ti))?;
        let [i, j, k] = ids;
        let point = |id: u32| {
            let p = *self.snapshot.0.positions.get(idx(id))?;
            (contact_point_valid(p) && idx(id) < self.snapshot.0.vert_normals.len()).then_some(p)
        };
        Some((ids, point(i)?, point(j)?, point(k)?))
    }

    // Visit only candidates strictly closer than the caller's current cutoff.
    // The median split bounds the pending stack by the depth of the tree.
    fn visit_nearest(
        &self,
        p: Vec3,
        mut visit: impl FnMut(u32, [u32; 3], ClosestTrianglePoint, f64) -> Option<f64>,
    ) -> Option<()> {
        if self.snapshot.0.nodes.is_empty() {
            return Some(());
        }
        let mut stack = [0usize; 64];
        let mut sp = 1usize;
        let mut cutoff = f64::INFINITY;
        for _ in 0..self.snapshot.0.nodes.len() {
            if sp == 0 {
                break;
            }
            sp -= 1;
            let node = self.snapshot.0.nodes.get(*stack.get(sp)?)?;
            if box_dist_sq(node.bounds, p) >= cutoff {
                continue;
            }
            if node.count > 0 {
                let start = idx(node.first);
                let end = start.checked_add(idx(node.count))?;
                for &ti in self.snapshot.0.tri_order.get(start..end)? {
                    let (ids, a, b, c) = self.triangle(ti)?;
                    let hit = triangle_hit(p, a, b, c);
                    let diff = p - hit.point;
                    let d2 = diff.dot(diff);
                    if d2 < cutoff {
                        cutoff = visit(ti, ids, hit, d2)?;
                    }
                }
            } else {
                let left = idx(node.first);
                let right = left.checked_add(1)?;
                let dl = box_dist_sq(self.snapshot.0.nodes.get(left)?.bounds, p);
                let dr = box_dist_sq(self.snapshot.0.nodes.get(right)?.bounds, p);
                // Push farther child first. Visit the right child first on a tie.
                let children = if dl < dr { [(right, dr), (left, dl)] } else { [(left, dl), (right, dr)] };
                for (child, distance) in children {
                    if distance < cutoff {
                        *stack.get_mut(sp)? = child;
                        sp += 1;
                    }
                }
            }
        }
        (sp == 0).then_some(())
    }

    /// Exact closest point and angle-weighted signed distance to this mesh (plus optional modesty
    /// bridge for outer garments).
    pub fn query(&self, p: Vec3) -> ContactQuery {
        if !contact_point_valid(p) {
            return ContactQuery::absent(p);
        }
        let mut best_d2 = f64::INFINITY;
        let mut best_closest = p;
        let mut best_pseudo = Vec3::new(0.0, 1.0, 0.0);
        let complete = self.visit_nearest(p, |ti, [ia, ib, ic], hit, d2| {
            let face = *self.snapshot.0.face_normals.get(idx(ti))?;
            let normal = |id| self.snapshot.0.vert_normals.get(idx(id)).copied();
            best_pseudo = match hit.region {
                TriangleRegion::Face => face,
                TriangleRegion::VertA => normal(ia)?,
                TriangleRegion::VertB => normal(ib)?,
                TriangleRegion::VertC => normal(ic)?,
                TriangleRegion::EdgeAB => (normal(ia)? + normal(ib)?).normalized().unwrap_or(face),
                TriangleRegion::EdgeBC => (normal(ib)? + normal(ic)?).normalized().unwrap_or(face),
                TriangleRegion::EdgeCA => (normal(ic)? + normal(ia)?).normalized().unwrap_or(face),
            };
            best_d2 = d2;
            best_closest = hit.point;
            Some(d2)
        });
        if complete.is_none() {
            return ContactQuery::absent(p);
        }

        let dist = if best_d2.is_finite() { sqrt(best_d2.max(0.0)) } else { f64::MAX };
        let diff = p - best_closest;
        let dot = diff.dot(best_pseudo);
        let mut sign = if dot < 0.0 { -1.0 } else { 1.0 };
        // A point strictly outside the mesh's root AABB can never be inside the solid
        // (prevents open-top/non-watertight meshes like hollow boots from classifying vertices
        // hovering above the rim as deeply inside).
        if self.snapshot.0.nodes.first().is_some_and(|root| box_dist_sq(root.bounds, p) > 0.0) {
            sign = 1.0;
        }
        if self.is_open_sheet {
            // For an open single-sided shell (boots or already-draped inner cloth), never classify
            // points far away or behind an open border as "deep inside" — only resolve genuine
            // local surface contact (< 22 mm).
            if dist > 0.022 {
                sign = 1.0;
            }
        }
        let normal = if self.is_open_sheet {
            best_pseudo
        } else if dist > 1e-9 {
            let dir = diff * (sign / dist);
            // Blend gently with pseudonormal right near the surface to keep normals smooth.
            if dir.dot(best_pseudo) > 0.25 { dir } else { best_pseudo }
        } else {
            best_pseudo
        };
        let mut res = ContactQuery { signed_dist: sign * dist, closest: best_closest, normal };

        // Optional anatomical modesty bridge across sternum/chest & pelvis/buttock cleft so outer
        // jackets & trousers bridge naturally over concave body crevices.
        if self.modesty_enabled {
            if let Some(m) = query_modesty_bridge(p) {
                if m.signed_dist < res.signed_dist {
                    res = m;
                }
            }
        }
        res
    }

    /// Find the closest `k` triangles/vertices for skin weight transfer (`k <= 8`).
    pub fn nearest_surface_samples(&self, p: Vec3, out: &mut [(u32, Vec3, [f64; 3], f64)]) -> usize {
        let cap = out.len().min(8);
        if cap == 0 || self.snapshot.0.nodes.is_empty() || !contact_point_valid(p) {
            return 0;
        }
        let mut count = 0usize;
        let Some(samples) = out.get_mut(..cap) else { return 0 };
        let complete = self.visit_nearest(p, |ti, _, hit, d2| {
            let sample = (ti, hit.point, hit.bary, d2);
            if count < cap {
                *samples.get_mut(count)? = sample;
                count += 1;
            } else {
                // Replace the first worst sample on ties.
                let (mut worst, others) = samples.split_first_mut()?;
                for other in others {
                    if other.3 > worst.3 {
                        worst = other;
                    }
                }
                *worst = sample;
            }
            Some(if count < cap {
                f64::INFINITY
            } else {
                samples.iter().map(|s| s.3).fold(0.0, f64::max)
            })
        });
        if complete.is_none() {
            return 0;
        }
        // Sort deterministically by (d2, tri_idx).
        let Some(filled) = samples.get_mut(..count) else { return 0 };
        filled.sort_unstable_by(|a, b| a.3.total_cmp(&b.3).then_with(|| a.0.cmp(&b.0)));
        count
    }
}

/// Unified collider combining any number of [`MeshCollider`]s (body, boots, wrist unit, already-draped
/// inner cloth layers) AND any number of `blaze-cad-field::Tape` rigid CAD solids!
pub struct UnifiedCollider<'a, 'm> {
    pub meshes: &'m [&'m MeshCollider<'a>],
    /// Optional Blaze-CAD field tapes (rigid holsters, armor plates, belt hardware).
    pub cad_tapes: &'m [&'m Tape<'a>],
    /// Per-mesh extra clearance offset (e.g. `0.002` m over body, `0.004` m over inner cloth).
    pub mesh_offsets: &'m [f64],
}

impl<'a, 'm> UnifiedCollider<'a, 'm> {
    pub fn query(&self, p: Vec3, cad_scratch: &mut Scratch<'_>) -> Result<ContactQuery, AllocFailure> {
        let mut best = ContactQuery::absent(p);
        if !contact_point_valid(p) {
            return Ok(best);
        }
        for (i, m) in self.meshes.iter().enumerate() {
            let mut q = m.query(p);
            let off = self.mesh_offsets.get(i).copied().unwrap_or(0.0);
            if !(off.abs() <= 1e60) {
                return Ok(ContactQuery::absent(p));
            }
            q.signed_dist -= off;
            q.closest = q.closest + q.normal * off;
            if q.signed_dist < best.signed_dist {
                best = q;
            }
        }
        for tape in self.cad_tapes.iter() {
            let d = eval_point(tape, p, cad_scratch)?;
            if d.abs() <= 1e60 && d < best.signed_dist {
                let (_, g) = eval_grad(tape, p, cad_scratch)?;
                let n = if contact_point_valid(g) {
                    g.normalized().unwrap_or(Vec3::new(0.0, 1.0, 0.0))
                } else {
                    Vec3::new(0.0, 1.0, 0.0)
                };
                best = ContactQuery { signed_dist: d, closest: p - n * d, normal: n };
            }
        }
        Ok(best)
    }
}

/// Smooth anatomical modesty envelopes bridging concave sternum cleavage and gluteal/groin cleft
/// for realistic outer garment draping (glTF Y-up MetaHuman frame).
fn query_modesty_bridge(p: Vec3) -> Option<ContactQuery> {
    // 1. Chest/sternum bridge ellipsoid around Y = 1.24..1.42 (smooth front torso plane).
    // 2. Pelvis/hip bridge around Y = 0.86..1.05 (bridges gluteal cleft & upper thigh crease).
    let mut best: Option<ContactQuery> = None;

    // Sternum/upper chest bridge (keeps jacket & shirt bridging smoothly across the chest).
    if p.y > 1.15 && p.y < 1.47 && p.x.abs() < 0.22 {
        let c = Vec3::new(0.0, 1.32, 0.008);
        let r = Vec3::new(0.160, 0.135, 0.118);
        let q = query_ellipsoid(p, c, r);
        best = Some(q);
    }

    // Lower torso / waist / hip / front-pelvis smooth modesty envelope: $C^\infty$ smooth bridge
    // over front pelvis & gluteal cleft (front at Z = -0.142) with zero open-mesh artifacts.
    if p.y > 0.72 && p.y < 1.18 && p.x.abs() < 0.24 {
        let c = Vec3::new(0.0, 0.91, -0.012);
        let r = Vec3::new(0.162, 0.160, 0.130);
        let q = query_ellipsoid(p, c, r);
        if best.map_or(true, |b| q.signed_dist < b.signed_dist) {
            best = Some(q);
        }
    }
    best
}

fn query_ellipsoid(p: Vec3, center: Vec3, r: Vec3) -> ContactQuery {
    let q = p - center;
    let k0 = Vec3::new(q.x / r.x, q.y / r.y, q.z / r.z).length();
    let k1 = Vec3::new(q.x / (r.x * r.x), q.y / (r.y * r.y), q.z / (r.z * r.z)).length();
    let d = if k1 > 1e-12 { k0 * (k0 - 1.0) / k1 } else { -r.x.min(r.y).min(r.z) };
    let grad = Vec3::new(q.x / (r.x * r.x), q.y / (r.y * r.y), q.z / (r.z * r.z));
    let gl = grad.length();
    let normal = if gl > 1e-12 { grad * (1.0 / gl) } else { Vec3::new(0.0, 0.0, -1.0) };
    ContactQuery { signed_dist: d, closest: p - normal * d, normal }
}

#[inline]
fn corner_angle(u: Vec3, v: Vec3) -> f64 {
    let lu = u.length();
    let lv = v.length();
    if lu <= 1e-12 || lv <= 1e-12 {
        return 0.0;
    }
    let c = (u.dot(v) / (lu * lv)).clamp(-1.0, 1.0);
    acos(c)
}

#[inline]
fn axis_val(v: Vec3, axis: usize) -> f64 {
    match axis {
        0 => v.x,
        1 => v.y,
        _ => v.z,
    }
}

fn range_bounds(order: &[u32], boxes: &[Aabb3], start: usize, end: usize) -> Result<Aabb3, ClothError> {
    let (&first, rest) = order.get(start..end).and_then(|ids| ids.split_first()).ok_or(INVALID_BVH)?;
    let mut bounds = *boxes.get(idx(first)).ok_or(INVALID_BVH)?;
    for &ti in rest {
        bounds = bounds.union(boxes.get(idx(ti)).ok_or(INVALID_BVH)?);
    }
    Ok(bounds)
}

#[inline]
fn box_dist_sq(b: Aabb3, p: Vec3) -> f64 {
    let dx = if p.x < b.lo.x { b.lo.x - p.x } else if p.x > b.hi.x { p.x - b.hi.x } else { 0.0 };
    let dy = if p.y < b.lo.y { b.lo.y - p.y } else if p.y > b.hi.y { p.y - b.hi.y } else { 0.0 };
    let dz = if p.z < b.lo.z { b.lo.z - p.z } else if p.z > b.hi.z { p.z - b.hi.z } else { 0.0 };
    dx * dx + dy * dy + dz * dz
}
