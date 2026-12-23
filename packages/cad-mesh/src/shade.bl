//! Normals.
//!
//! [`vertex_normals`] gives each vertex the normalised sum of its triangles' area vectors (each
//! triangle weighted by its area): smooth across every edge, for a mesh whose splits are
//! already where they should be.
//!
//! [`shade()`] puts the splits there: around each position, the corners of two triangles that share
//! an edge are one smooth group unless the edge is a crease mark, a border between parts or
//! material roles, or the angle between the two triangles' normals is more than the crease angle;
//! each group becomes a vertex whose normal is the area-weighted sum over the group. Area
//! weighting, not corner-angle weighting: an angle needs `acos`, which this crate does not use
//! (only basic operations and `sqrt`, for the same bits everywhere). The crease angle is given as
//! its cosine for the same reason: [`COS_32_DEGREES`] is the CAD exporter's default.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, cap::Vec};

use crate::check::corner_pair;
use crate::{item, slot};
use crate::geom::{D3, P3, add, dot, narrow, tri_normal, unit, wide};
use crate::ids::{VertexPair, TriId, VertexId};
use crate::mesh::{Column, Mesh, MeshVecs, MeshView, ShapeError, built};
use crate::vecs::{Dsu, V, at, edge_runs, filled, halves, len32, push, spots};

/// `cos(32°)`, rounded to the nearest `f32`: the crease angle marten's exporter splits at.
pub const COS_32_DEGREES: f32 = 0.848_048_1;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShadeError {
    /// The crease threshold must be a finite cosine in [-1, 1].
    InvalidCrease,
    /// A used vertex whose triangles' area vectors sum to zero: it has no direction.
    NoNormal { vertex: VertexId },
    /// A triangle of zero area: it has no normal to contribute or compare.
    ZeroArea { tri: TriId },
    Alloc(AllocFailure),
    /// The mesh built here did not fit together: a bug in `shade`.
    Built(ShapeError),
}

fn area_vector(view: &MeshView<'_>, tri: TriId) -> Result<D3, ShadeError> {
    let [a, b, c] = view.get_corners(tri).ok_or_else(|| ShadeError::Built(ShapeError::Length {
        column: Column::Triangles,
        len: view.triangles().len(),
        want: tri.index().saturating_add(1),
    }))?;
    Ok(tri_normal(wide(a), wide(b), wide(c)))
}

/// Smooth normals, one per vertex, in `alloc`: each the normalised sum (in `f64`, in triangle
/// order) of its triangles' area vectors. A vertex no triangle uses gets the zero vector.
pub fn vertex_normals<'a>(view: &MeshView<'_>, alloc: Alloc<'a>) -> Result<Vec<P3>, ShadeError> {
    let positions = view.positions().len();
    let mut sum = filled(positions, [0.0f64; 3], alloc)?;
    let mut used = filled(positions, false, alloc)?;
    for (t, tri) in view.triangles().iter().enumerate() {
        let n = area_vector(view, TriId(len32(t)))?;
        for &v in tri {
            let total = slot(sum.as_mut_slice(), at(v))?;
            *total = add(*total, n);
            *slot(used.as_mut_slice(), at(v))? = true;
        }
    }
    let mut out = V::try_with_capacity_in(positions, alloc)?;
    for (v, (&active, &total)) in used.as_slice().iter().zip(sum.as_slice().iter()).enumerate() {
        let n = if active {
            match unit(total) {
                Some(n) => narrow(n),
                None => return Err(ShadeError::NoNormal { vertex: VertexId(len32(v)) }),
            }
        } else {
            [0.0; 3]
        };
        push(&mut out, n)?;
    }
    Ok(out.into_vec())
}

/// The options of [`shade()`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ShadeOpts<'a, 's> {
    /// Two triangles meeting at an edge are shaded smooth across it when the cosine of the angle
    /// between their normals is at least this ([`COS_32_DEGREES`]; `-1.0` splits only at marks
    /// and borders, `1.0` at every edge between triangles not exactly coplanar).
    pub cos_crease: f32,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// `view` with its vertices split into smooth groups and each given its group's normal; see the
/// module's documentation. Tangents, UVs and colours are carried from the vertex each corner
/// came from; a vertex no triangle uses is left out. Deterministic for a fixed input: output
/// vertices are ordered by the input vertex they came from, then by their group's least corner.
pub fn shade<'a>(view: &MeshView<'_>, opts: ShadeOpts<'a, '_>) -> Result<Mesh<'a>, ShadeError> {
    if !(-1.0..=1.0).contains(&opts.cos_crease) {
        return Err(ShadeError::InvalidCrease);
    }
    let scratch = opts.scratch;
    let tris = view.triangles();
    let spots = crate::vecs::guard(spots(view.positions(), scratch)?, scratch);
    let spot = &spots.of_vertex;
    let mut face: V<'_, D3> = V::try_with_capacity_in(tris.len(), scratch)?;
    let mut unit_face: V<'_, D3> = V::try_with_capacity_in(tris.len(), scratch)?;
    for t in 0..view.triangle_count() {
        let n = area_vector(view, TriId(t))?;
        let Some(u) = unit(n) else {
            return Err(ShadeError::ZeroArea { tri: TriId(t) });
        };
        push(&mut face, n)?;
        push(&mut unit_face, u)?;
    }
    let mut marked: V<'_, (u32, u32)> = V::try_with_capacity_in(view.creases().len(), scratch)?;
    for edge in view.creases() {
        let (a, b) = (item(spot, edge.lo().index())?, item(spot, edge.hi().index())?);
        push(&mut marked, if a <= b { (a, b) } else { (b, a) })?;
    }
    marked.as_mut_slice().sort_unstable();
    let halves = halves(tris, spot, scratch)?;
    let corners = view.triangle_count() * 3;
    let mut dsu = Dsu::new(corners, scratch)?;
    let cos = f64::from(opts.cos_crease);
    for (start, end) in edge_runs(halves.as_slice()) {
        if end - start != 2 {
            continue;
        }
        let (h1, h2) = (item(halves.as_slice(), start)?, item(halves.as_slice(), start + 1)?);
        let (t1, t2) = (at(h1.tri), at(h2.tri));
        let smooth = marked.as_slice().binary_search(&(h1.lo, h1.hi)).is_err()
            && item(view.roles(), t1)? == item(view.roles(), t2)?
            && item(view.parts(), t1)? == item(view.parts(), t2)?
            && dot(item(unit_face.as_slice(), t1)?, item(unit_face.as_slice(), t2)?).clamp(-1.0, 1.0) >= cos;
        if smooth {
            let (a_lo, a_hi) = corner_pair(h1);
            let (b_lo, b_hi) = corner_pair(h2);
            dsu.union(a_lo, b_lo);
            dsu.union(a_hi, b_hi);
        }
    }
    // Each group's area-weighted normal sum, kept at the group's root corner.
    let mut sum = filled(at(corners), [0.0f64; 3], scratch)?;
    let mut keys: V<'_, (u32, u32, u32)> = V::try_with_capacity_in(at(corners), scratch)?;
    for (t, tri) in tris.iter().enumerate() {
        for (k, &v) in tri.iter().enumerate() {
            let corner = len32(t * 3 + k);
            let root = dsu.find(corner);
            let total = slot(sum.as_mut_slice(), at(root))?;
            *total = add(*total, item(face.as_slice(), t)?);
            push(&mut keys, (v, root, corner))?;
        }
    }
    keys.as_mut_slice().sort_unstable();
    let mut new_index = filled(at(corners), 0u32, scratch)?;
    let mut out: MeshVecs<'a> = MeshVecs::new(opts.alloc);
    let mut last: Option<(u32, u32)> = None;
    for &(v, root, corner) in keys.as_slice().iter() {
        if last != Some((v, root)) {
            last = Some((v, root));
            let Some(n) = unit(item(sum.as_slice(), at(root))?) else {
                return Err(ShadeError::NoNormal { vertex: VertexId(v) });
            };
            crate::vecs::append(out.alloc, &mut out.data.positions, item(view.positions(), at(v))?)?;
            crate::vecs::append(out.alloc, &mut out.data.normals, narrow(n))?;
            if let Some(t) = view.tangents() {
                crate::vecs::append(out.alloc, &mut out.data.tangents, item(t, at(v))?)?;
            }
            if let Some(uv) = view.uvs() {
                crate::vecs::append(out.alloc, &mut out.data.uvs, item(uv, at(v))?)?;
            }
            if let Some(colour) = view.colours() {
                crate::vecs::append(out.alloc, &mut out.data.colours, item(colour, at(v))?)?;
            }
        }
        *slot(new_index.as_mut_slice(), at(corner))? = len32(out.data.positions.len()) - 1;
    }
    for t in 0..tris.len() {
        let c = t * 3;
        crate::vecs::append(out.alloc, &mut out.data.triangles, [item(new_index.as_slice(), c)?, item(new_index.as_slice(), c + 1)?, item(new_index.as_slice(), c + 2)?])?;
    }
    with alloc = out.alloc { out.data.parts.try_extend_from_slice(view.parts()) }?;
    with alloc = out.alloc { out.data.roles.try_extend_from_slice(view.roles()) }?;
    // Every split copy of a marked edge stays marked.
    for h in halves.as_slice().iter() {
        if marked.as_slice().binary_search(&(h.lo, h.hi)).is_ok() {
            let (lo, hi) = corner_pair(*h);
            crate::vecs::append(out.alloc, &mut out.data.creases, VertexPair::new(VertexId(item(new_index.as_slice(), at(lo))?), VertexId(item(new_index.as_slice(), at(hi))?)))?;
        }
    }
    out.data.creases.sort_unstable();
    out.data.creases.dedup();
    built(out).map_err(ShadeError::Built)
}
