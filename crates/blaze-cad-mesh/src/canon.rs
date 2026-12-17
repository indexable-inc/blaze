//! The canonical form of a mesh: vertices sorted by all their attributes (positions, then
//! normals, tangents, UVs, colours, each float by IEEE `totalOrder`) with exactly equal vertices
//! merged, each triangle turned to start at its least vertex (keeping its orientation), the
//! triangles sorted by `(vertices, part, role)`, the creases renumbered and sorted.
//!
//! Two meshes that differ only in vertex numbering, triangle order and the corner each triangle
//! starts at have byte-equal canonical forms. The algorithms here that are deterministic only
//! for a fixed input order (simplification, levels of detail, cache and fetch order, clusters,
//! decomposition) are order-free when started from this form.

#![blaze::sans_io]

use core::cmp::Ordering;

use blaze_own::{Alloc, AllocFailure};

use crate::{item, slot};
use crate::ids::{VertexPair, VertexId};
use crate::mesh::{Mesh, MeshVecs, MeshView, ShapeError, built};
use crate::vecs::{V, at, counting, filled, len32, push};
use crate::weld::least_first;

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct CanonOpts<'a, 's> {
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CanonError {
    Alloc(AllocFailure),
    /// The mesh built here did not fit together: a bug in `canonical`.
    Built(ShapeError),
}

fn floats<const N: usize>(column: &[[f32; N]], a: usize, b: usize) -> Ordering {
    let (Some(left), Some(right)) = (column.get(a), column.get(b)) else {
        return a.cmp(&b);
    };
    for (x, y) in left.iter().zip(right) {
        let o = x.total_cmp(y);
        if o.is_ne() {
            return o;
        }
    }
    Ordering::Equal
}

/// The order of two vertices by all their attributes; `Equal` only for bit-equal vertices.
pub(crate) fn vertex_order(view: &MeshView<'_>, a: u32, b: u32) -> Ordering {
    let (a, b) = (at(a), at(b));
    let mut o = floats(view.positions(), a, b).then_with(|| floats(view.normals(), a, b));
    if let Some(t) = view.tangents() {
        o = o.then_with(|| floats(t, a, b));
    }
    if let Some(uv) = view.uvs() {
        o = o.then_with(|| floats(uv, a, b));
    }
    if let Some(c) = view.colours() {
        o = o.then_with(|| c.get(a).cmp(&c.get(b)));
    }
    o
}

/// `view` in canonical form, in `opts.alloc`.
pub fn canonical<'a>(view: &MeshView<'_>, opts: CanonOpts<'a, '_>) -> Result<Mesh<'a>, CanonError> {
    let scratch = opts.scratch;
    let mut order = counting(view.vertex_count(), scratch)?;
    order.as_mut_slice().sort_unstable_by(|&a, &b| vertex_order(view, a, b).then(a.cmp(&b)));
    let mut new_index = filled(order.len(), 0u32, scratch)?;
    let mut out: MeshVecs<'a> = MeshVecs::new(opts.alloc);
    let mut last: Option<u32> = None;
    for &v in order.as_slice().iter() {
        if last.map_or(true, |l| vertex_order(view, l, v).is_ne()) {
            last = Some(v);
            out.copy_vertex(view, VertexId(v))?;
        }
        *slot(new_index.as_mut_slice(), at(v))? = len32(out.data.positions.len()) - 1;
    }
    let mut tris: V<'_, ([u32; 3], u32, u32)> = V::try_with_capacity_in(view.triangles().len(), scratch)?;
    for (t, tri) in view.triangles().iter().enumerate() {
        let v = crate::vecs::rows3(new_index.as_slice(), *tri)?;
        let turned = least_first(v);
        push(&mut tris, (turned, item(view.parts(), t)?.0, item(view.roles(), t)?.0))?;
    }
    tris.as_mut_slice().sort_unstable();
    for &(tri, part, role) in tris.as_slice().iter() {
        crate::vecs::append(out.alloc, &mut out.data.triangles, tri)?;
        crate::vecs::append(out.alloc, &mut out.data.parts, crate::ids::PartId(part))?;
        crate::vecs::append(out.alloc, &mut out.data.roles, crate::ids::MaterialRole(role))?;
    }
    for edge in view.creases() {
        let (a, b) = (item(new_index.as_slice(), edge.lo().index())?, item(new_index.as_slice(), edge.hi().index())?);
        if a != b {
            crate::vecs::append(out.alloc, &mut out.data.creases, VertexPair::new(VertexId(a), VertexId(b)))?;
        }
    }
    out.data.creases.sort_unstable();
    out.data.creases.dedup();
    built(out).map_err(CanonError::Built)
}
