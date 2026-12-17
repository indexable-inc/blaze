//! The verifier (rule 74): [`check()`] reads a mesh once and either names the first defect,
//! with the triangle, edge or vertex and its coordinates, or returns a [`Verified`].
//! Later stages take a `&Verified` and check nothing again.
//!
//! What a verified mesh is, each in the order checked:
//!
//! 1. within [`MeshLimits`]' vertex and triangle counts, and not empty;
//! 2. every coordinate finite (established by `MeshView`);
//! 3. no triangle with two corners at one position, and none whose area vector (computed in
//!    `f64` from the stored `f32`s) is exactly zero;
//! 4. no two triangles on the same three positions, in either orientation;
//! 5. closed and manifold at every edge: each edge (a pair of positions) is the side of exactly
//!    two triangles, which run along it in opposite directions (consistent orientation);
//! 6. manifold at every vertex: the triangles around each position are one fan, not two cones
//!    touching at a point;
//! 7. outward: each connected component's signed volume and the integrated total are positive.
//!
//! Topology is read on POSITIONS, not vertex ids: a vertex split for a normal or a UV seam is
//! one point of the surface, so a shaded mesh verifies as the solid it is.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure};

use crate::{MeshLimits, item, slot};
use crate::digest::MeshDigest;
use crate::geom::{P3, cross, dot, sub, tri_normal, wide};
use crate::ids::{TriId, VertexId};
use crate::measure::{components_from, signed_volume, surface_bounds};
use crate::mesh::{Mesh, MeshView};
use crate::vecs::{Dsu, V, at, edge_runs, filled, halves, len32, push, rows3, spots};

/// The verifier's options.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct CheckOpts<'s> {
    pub limits: MeshLimits,
    /// Where the verifier's scratch lives; all of it is freed before it returns.
    pub scratch: Alloc<'s>,
}

/// The first defect found, naming where.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Defect {
    TooManyVertices { vertices: u32, most: u32 },
    TooManyTriangles { triangles: u32, most: u32 },
    /// No triangle at all: nothing is a closed surface.
    Empty,
    NonFinite { vertex: VertexId, at: P3 },
    /// Two corners of one triangle at one position.
    RepeatedCorner { tri: TriId, at: [P3; 3] },
    /// A triangle whose area vector is exactly zero (its corners on one line).
    ZeroArea { tri: TriId, at: [P3; 3] },
    /// Two triangles on the same three positions.
    Duplicate { tris: [TriId; 2], at: [P3; 3] },
    /// An edge with one triangle: the surface has a hole there.
    OpenEdge { tri: TriId, at: [P3; 2] },
    /// An edge with more than two triangles (`tris` are the first two of them).
    NonManifoldEdge { tris: [TriId; 2], count: u32, at: [P3; 2] },
    /// Two triangles running the same way along their shared edge: one of them is flipped.
    Inconsistent { tris: [TriId; 2], at: [P3; 2] },
    /// A position whose triangles are `fans` separate fans.
    NonManifoldVertex { vertex: VertexId, fans: u32, at: P3 },
    /// A component (numbered by its first triangle, `tri`) whose signed volume is not positive:
    /// it faces inward.
    InsideOut { component: u32, tri: TriId, volume: f64 },
    /// The global mass integral lost the positive volume of the individual components.
    VolumeCancellation { volume: f64 },
    Alloc(AllocFailure),
}

/// What the verifier established, kept with the mesh it is about.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Proof {
    digest: MeshDigest,
    components: u32,
}

impl Proof {
    /// The digest of the mesh the proof is about.
    #[inline]
    pub fn digest(&self) -> MeshDigest {
        self.digest
    }

    /// How many connected components the surface has.
    #[inline]
    pub fn components(&self) -> u32 {
        self.components
    }
}

/// A mesh with its proof: closed, manifold, consistently and outward oriented, no degenerate or
/// duplicate triangle, every coordinate finite. Only [`check()`] certifies caller-provided geometry.
#[derive(Clone, Copy, Debug)]
pub struct Verified<'a> {
    view: MeshView<'a>,
    proof: Proof,
}

impl<'a> Verified<'a> {
    /// Recover the exact position indices used by the verifier for solid formats
    /// that require shared indices across shading and UV seams.
    pub fn spots<'s>(&self, scratch: Alloc<'s>) -> Result<crate::Spots, AllocFailure> {
        spots(self.view.positions(), scratch)
    }

    #[inline]
    pub fn view(&self) -> MeshView<'a> {
        self.view
    }

    #[inline]
    pub fn proof(&self) -> Proof {
        self.proof
    }
}

/// Keep the checked columns alive independently of the replaceable public mesh.
#[derive(Debug)]
pub(crate) struct CheckedMesh<'a> {
    mesh: Mesh<'a>,
    proof: Proof,
}

impl<'a> CheckedMesh<'a> {
    pub(crate) fn new(mut mesh: Mesh<'a>, opts: CheckOpts<'_>) -> Result<Self, Defect> {
        let proof = mesh.check_and_bind(opts)?;
        Ok(Self { mesh, proof })
    }

    pub(crate) fn copy_in(&self, alloc: Alloc<'a>) -> Result<Mesh<'a>, AllocFailure> {
        self.mesh.try_clone_in(alloc)
    }

    pub(crate) fn verified(&self) -> Verified<'_> {
        Verified { view: self.mesh.view(), proof: self.proof }
    }
}

impl Mesh<'_> {
    /// Only the mesh that owns the checked columns can supply their proof.
    pub(crate) fn bound_verification(&self) -> Option<Verified<'_>> {
        self.bound_proof().map(|proof| Verified { view: self.view(), proof })
    }
}

/// Verify `view`; see the module's documentation for what is checked, in which order.
pub fn check<'a>(view: MeshView<'a>, opts: CheckOpts<'_>) -> Result<Verified<'a>, Defect> {
    let scratch = opts.scratch;
    let (vertices, triangles) = (view.vertex_count(), view.triangle_count());
    if vertices > opts.limits.most_vertices {
        return Err(Defect::TooManyVertices { vertices, most: opts.limits.most_vertices });
    }
    if triangles > opts.limits.most_triangles {
        return Err(Defect::TooManyTriangles { triangles, most: opts.limits.most_triangles });
    }
    if triangles == 0 {
        return Err(Defect::Empty);
    }
    let spots = crate::vecs::guard(spots(view.positions(), scratch)?, scratch);
    let spot = &spots.of_vertex;
    let tris = view.triangles();
    for (t, tri) in tris.iter().enumerate() {
        let tri_id = TriId(len32(t));
        let corners = view.get_corners(tri_id).ok_or(Defect::Empty)?;
        let [a, b, c] = rows3(spot, *tri)?;
        if a == b || b == c || a == c {
            return Err(Defect::RepeatedCorner { tri: tri_id, at: corners });
        }
        let [p, q, r] = corners.map(wide);
        let n = tri_normal(p, q, r);
        if n == [0.0; 3] {
            return Err(Defect::ZeroArea { tri: tri_id, at: corners });
        }
    }
    duplicates(&view, spot, scratch)?;
    let halves = halves(tris, spot, scratch)?;
    let position = |i| view.get_position(VertexId(item(&spots.first, at(i))?)).ok_or(Defect::Empty);
    for (start, end) in edge_runs(halves.as_slice()) {
        let h = item(halves.as_slice(), start)?;
        let segment = || -> Result<[P3; 2], Defect> { Ok([position(h.lo)?, position(h.hi)?]) };
        let count = len32(end - start);
        if count == 1 {
            return Err(Defect::OpenEdge { tri: TriId(h.tri), at: segment()? });
        }
        let other = item(halves.as_slice(), start + 1)?;
        if count > 2 {
            return Err(Defect::NonManifoldEdge {
                tris: [TriId(h.tri), TriId(other.tri)],
                count,
                at: segment()?,
            });
        }
        if h.forward == other.forward {
            return Err(Defect::Inconsistent {
                tris: [TriId(h.tri), TriId(other.tri)],
                at: segment()?,
            });
        }
    }
    fans(&view, spot, &spots.first, halves.as_slice(), scratch)?;
    let components = crate::vecs::guard(components_from(halves.as_slice(), triangles, scratch)?, scratch);
    // Use each shell's own first corner as origin. A distant shell (or an unused vertex)
    // must not erase this shell's dimensions when we subtract the origin.
    let mut volumes = filled(at(components.count), (u32::MAX, 0.0f64), scratch)?;
    for (t, &component) in components.of_triangle.iter().enumerate() {
        let (first, volume) = slot(volumes.as_mut_slice(), at(component))?;
        if *first == u32::MAX {
            *first = len32(t);
        }
        let [origin, _, _] = view.get_tri(TriId(*first)).ok_or(Defect::Empty)?;
        let o = wide(view.get_position(origin).ok_or(Defect::Empty)?);
        let [a, b, cc] = view.get_corners(TriId(len32(t))).ok_or(Defect::Empty)?.map(|p| sub(wide(p), o));
        *volume += dot(a, cross(b, cc)) / 6.0;
    }
    for (component, &(first, v)) in volumes.as_slice().iter().enumerate() {
        if !v.is_finite() || v <= 0.0 {
            return Err(Defect::InsideOut { component: len32(component), tri: TriId(first), volume: v });
        }
    }
    // mass_properties divides by this exact sum, in this order and about this origin.
    let volume = signed_volume(view.positions(), tris, surface_bounds(&view).centre());
    if !volume.is_finite() || volume <= 0.0 {
        return Err(Defect::VolumeCancellation { volume });
    }
    Ok(Verified { proof: Proof { digest: MeshDigest::of(&view), components: components.count }, view })
}

/// No two triangles on one set of three positions.
fn duplicates(view: &MeshView<'_>, spot: &[u32], scratch: Alloc<'_>) -> Result<(), Defect> {
    let mut keyed: V<'_, ([u32; 3], u32)> = V::try_with_capacity_in(view.triangles().len(), scratch)?;
    for (t, tri) in view.triangles().iter().enumerate() {
        let mut s = rows3(spot, *tri)?;
        s.sort_unstable();
        push(&mut keyed, (s, len32(t)))?;
    }
    keyed.as_mut_slice().sort_unstable();
    for pair in keyed.as_slice().windows(2) {
        let [left, right] = pair else { return Err(Defect::Empty) };
        if left.0 == right.0 {
            let (a, b) = (TriId(left.1), TriId(right.1));
            let at = view.get_corners(a).ok_or(Defect::Empty)?;
            return Err(Defect::Duplicate { tris: [a, b], at });
        }
    }
    Ok(())
}

/// The corner of triangle `h.tri` at spot `lo` and the one at `hi`, as corner numbers `3t + k`.
pub(crate) fn corner_pair(h: crate::vecs::Half) -> (u32, u32) {
    let s = u32::from(h.slot);
    let next = (s + 1) % 3;
    let (at_lo, at_hi) = if h.forward { (s, next) } else { (next, s) };
    (h.tri * 3 + at_lo, h.tri * 3 + at_hi)
}

/// Each position's corners are one fan: corners of two triangles sharing an edge are joined at
/// both ends of the edge, and a position whose corners fall into more than one class is two fans.
fn fans(view: &MeshView<'_>, spot: &[u32], first: &[u32], halves: &[crate::vecs::Half], scratch: Alloc<'_>) -> Result<(), Defect> {
    let corners = view.triangle_count() * 3;
    let mut dsu = Dsu::new(corners, scratch)?;
    for (start, end) in edge_runs(halves) {
        // Every edge has exactly two halves here: the edge checks ran first.
        if end - start == 2 {
            let (a_lo, a_hi) = corner_pair(item(halves, start)?);
            let (b_lo, b_hi) = corner_pair(item(halves, start + 1)?);
            dsu.union(a_lo, b_lo);
            dsu.union(a_hi, b_hi);
        }
    }
    let mut pairs: V<'_, (u32, u32)> = V::try_with_capacity_in(at(corners), scratch)?;
    for (t, tri) in view.triangles().iter().enumerate() {
        for (k, &v) in tri.iter().enumerate() {
            let corner = len32(t * 3 + k);
            push(&mut pairs, (item(spot, at(v))?, dsu.find(corner)))?;
        }
    }
    pairs.as_mut_slice().sort_unstable();
    pairs.dedup();
    let mut roots = pairs.as_slice().iter().peekable();
    while let Some(&(id, _)) = roots.next() {
        if roots.peek().is_some_and(|next| next.0 == id) {
            let fans = len32(1 + roots.take_while(|next| next.0 == id).count());
            let vertex = VertexId(item(first, at(id))?);
            let at = view.get_position(vertex).ok_or(Defect::Empty)?;
            return Err(Defect::NonManifoldVertex { vertex, fans, at });
        }
    }
    Ok(())
}
