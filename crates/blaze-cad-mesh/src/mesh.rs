//! The mesh in columns: one vector per attribute, vertex columns all as long as `positions`
//! (the optional ones empty when absent), triangle columns all as long as `triangles`. A
//! [`MeshView`] is the borrowed form every algorithm reads; making one checks the shape (lengths,
//! finite attributes, indices in range, creases sorted), so algorithms can rely on those invariants.
//! Whether the surface is closed, manifold and oriented is the verifier's ([`crate::check()`]).

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec, replace_linear};

use crate::check::{CheckOpts, Defect, Proof, check};
use crate::geom::P3;
use crate::ids::{VertexPair, MaterialRole, PartId, TriId, VertexId};
use crate::item;
use crate::vecs::append;

/// A column, as an error names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Column {
    Positions,
    Normals,
    Tangents,
    Uvs,
    Colours,
    Triangles,
    Parts,
    Roles,
    Creases,
}

/// A mesh whose columns do not fit together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShapeError {
    /// NaN or infinity in a vertex attribute.
    NonFinite { column: Column, vertex: VertexId, component: usize },
    /// More entries than a 32-bit id names (`u32::MAX / 3` triangles, so every corner has one).
    TooMany { column: Column, len: usize, most: usize },
    /// A column whose length is not the one its kind needs (`want`; an optional vertex column
    /// may also be empty).
    Length { column: Column, len: usize, want: usize },
    /// A triangle's corner that names no vertex.
    IndexRange { tri: TriId, corner: u8, index: u32, vertices: u32 },
    /// A crease mark on a vertex the mesh does not have.
    CreaseRange { crease: u32, edge: VertexPair, vertices: u32 },
    /// A crease mark out of order, repeated, or from a vertex to itself: the column is a sorted
    /// set of edges.
    CreaseOrder { crease: u32, edge: VertexPair },
}

/// A mesh's columns, borrowed, as [`MeshView::new`] takes them. An optional vertex column
/// (`tangents`, `uvs`, `colours`) is empty when the mesh has none.
#[derive(Clone, Copy, Debug)]
pub struct Columns<'a> {
    pub positions: &'a [P3],
    /// One unit normal per vertex.
    pub normals: &'a [P3],
    /// `xyz` a unit tangent, `w` the handedness `+1` or `-1` (glTF's `TANGENT`).
    pub tangents: &'a [[f32; 4]],
    pub uvs: &'a [[f32; 2]],
    /// Linear RGBA, 8 bits a channel.
    pub colours: &'a [[u8; 4]],
    /// Counter-clockwise seen from outside.
    pub triangles: &'a [[u32; 3]],
    pub parts: &'a [PartId],
    pub roles: &'a [MaterialRole],
    /// Edges marked sharp by the model: a sorted set, kept by simplification and split by
    /// shading.
    pub creases: &'a [VertexPair],
}

/// A mesh, borrowed, its shape checked.
#[derive(Clone, Copy, Debug)]
pub struct MeshView<'a> {
    columns: Columns<'a>,
}

const MOST_VERTICES: usize = blaze_int::idx(u32::MAX);
const MOST_TRIANGLES: usize = blaze_int::idx(u32::MAX / 3);

impl<'a> MeshView<'a> {
    /// The columns as a view, or the first way they do not fit together.
    pub fn new(columns: Columns<'a>) -> Result<MeshView<'a>, ShapeError> {
        let n = columns.positions.len();
        let t = columns.triangles.len();
        if n > MOST_VERTICES {
            return Err(ShapeError::TooMany { column: Column::Positions, len: n, most: MOST_VERTICES });
        }
        if t > MOST_TRIANGLES {
            return Err(ShapeError::TooMany { column: Column::Triangles, len: t, most: MOST_TRIANGLES });
        }
        let need = |column: Column, len: usize, want: usize, optional: bool| -> Result<(), ShapeError> {
            if len == want || (optional && len == 0) { Ok(()) } else { Err(ShapeError::Length { column, len, want }) }
        };
        need(Column::Normals, columns.normals.len(), n, false)?;
        need(Column::Tangents, columns.tangents.len(), n, true)?;
        need(Column::Uvs, columns.uvs.len(), n, true)?;
        need(Column::Colours, columns.colours.len(), n, true)?;
        need(Column::Parts, columns.parts.len(), t, false)?;
        need(Column::Roles, columns.roles.len(), t, false)?;
        finite(Column::Positions, columns.positions)?;
        finite(Column::Normals, columns.normals)?;
        finite(Column::Tangents, columns.tangents)?;
        finite(Column::Uvs, columns.uvs)?;
        let vertices = crate::vecs::len32(n);
        for (i, tri) in columns.triangles.iter().enumerate() {
            for (corner, &index) in tri.iter().enumerate() {
                if index >= vertices {
                    return Err(ShapeError::IndexRange {
                        tri: TriId(crate::vecs::len32(i)),
                        corner: if corner == 0 { 0 } else if corner == 1 { 1 } else { 2 },
                        index,
                        vertices,
                    });
                }
            }
        }
        if columns.creases.len() > MOST_VERTICES {
            return Err(ShapeError::TooMany { column: Column::Creases, len: columns.creases.len(), most: MOST_VERTICES });
        }
        let mut last: Option<VertexPair> = None;
        for (i, &edge) in columns.creases.iter().enumerate() {
            let crease = crate::vecs::len32(i);
            if edge.hi().0 >= vertices {
                return Err(ShapeError::CreaseRange { crease, edge, vertices });
            }
            if edge.lo() == edge.hi() || last.is_some_and(|before| before >= edge) {
                return Err(ShapeError::CreaseOrder { crease, edge });
            }
            last = Some(edge);
        }
        Ok(MeshView { columns })
    }

    #[inline]
    pub fn columns(&self) -> Columns<'a> {
        self.columns
    }

    #[inline]
    pub fn positions(&self) -> &'a [P3] {
        self.columns.positions
    }

    #[inline]
    pub fn normals(&self) -> &'a [P3] {
        self.columns.normals
    }

    #[inline]
    pub fn tangents(&self) -> Option<&'a [[f32; 4]]> {
        Some(self.columns.tangents).filter(|c| !c.is_empty())
    }

    #[inline]
    pub fn uvs(&self) -> Option<&'a [[f32; 2]]> {
        Some(self.columns.uvs).filter(|c| !c.is_empty())
    }

    #[inline]
    pub fn colours(&self) -> Option<&'a [[u8; 4]]> {
        Some(self.columns.colours).filter(|c| !c.is_empty())
    }

    #[inline]
    pub fn triangles(&self) -> &'a [[u32; 3]] {
        self.columns.triangles
    }

    #[inline]
    pub fn parts(&self) -> &'a [PartId] {
        self.columns.parts
    }

    #[inline]
    pub fn roles(&self) -> &'a [MaterialRole] {
        self.columns.roles
    }

    #[inline]
    pub fn creases(&self) -> &'a [VertexPair] {
        self.columns.creases
    }

    #[inline]
    pub fn vertex_count(&self) -> u32 {
        crate::vecs::len32(self.columns.positions.len())
    }

    #[inline]
    pub fn triangle_count(&self) -> u32 {
        crate::vecs::len32(self.columns.triangles.len())
    }

    /// Resolve an external triangle id against this mesh.
    #[inline]
    pub fn get_tri(&self, t: TriId) -> Option<[VertexId; 3]> {
        let &tri = self.columns.triangles.get(t.index())?;
        Some(tri.map(VertexId))
    }

    /// Triangle `t`'s corners, or three zero ids if out of range. Use [`Self::get_tri`]
    /// for ids not known to come from this mesh.
    #[inline]
    pub fn tri(&self, t: TriId) -> [VertexId; 3] {
        self.get_tri(t).unwrap_or([VertexId(0); 3])
    }

    /// Resolve an external triangle id to positions. The view already checked all
    /// three stored indices at construction.
    #[inline]
    pub fn get_corners(&self, t: TriId) -> Option<[P3; 3]> {
        let [a, b, c] = self.get_tri(t)?;
        Some([self.get_position(a)?, self.get_position(b)?, self.get_position(c)?])
    }

    /// Visit only stored triangles, whose indices were checked against these positions by `new`.
    #[inline]
    pub(crate) fn iter_corners(&self) -> impl Iterator<Item = [P3; 3]> + 'a {
        let view = *self;
        self.columns.triangles.iter().map(move |&tri| tri.map(|v| view.position(VertexId(v))))
    }

    /// Triangle `t`'s corner positions, or three origins if out of range. Use
    /// [`Self::get_corners`] for untrusted ids.
    #[inline]
    pub fn corners(&self, t: TriId) -> [P3; 3] {
        self.get_corners(t).unwrap_or([[0.0; 3]; 3])
    }

    /// Resolve an external vertex id against this mesh.
    #[inline]
    pub fn get_position(&self, v: VertexId) -> Option<P3> {
        self.columns.positions.get(v.index()).copied()
    }

    /// Returns the origin for an out-of-range id. Use [`Self::get_position`] for untrusted ids.
    #[inline]
    pub fn position(&self, v: VertexId) -> P3 {
        self.get_position(v).unwrap_or([0.0; 3])
    }
}

fn finite<const N: usize>(column: Column, rows: &[[f32; N]]) -> Result<(), ShapeError> {
    for (i, row) in rows.iter().enumerate() {
        if let Some(component) = row.iter().position(|x| !x.is_finite()) {
            return Err(ShapeError::NonFinite { column, vertex: VertexId(crate::vecs::len32(i)), component });
        }
    }
    Ok(())
}

/// A column on loan. A decoder can grow it but cannot replace its allocation.
pub struct MeshColumnMut<'a, T> {
    data: &'a mut Vec<T>,
    alloc: Alloc<'a>,
}

impl<T> core::ops::Deref for MeshColumnMut<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.data.as_slice()
    }
}

impl<T> core::ops::DerefMut for MeshColumnMut<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.data.as_mut_slice()
    }
}

impl<T: Copy> MeshColumnMut<'_, T> {
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> {
        with alloc = self.alloc { self.data.try_reserve(additional) }
    }

    pub fn try_push(&mut self, value: T) -> Result<(), AllocFailure> {
        append(self.alloc, self.data, value)
    }
}

/// Independent mutable column borrows for streaming mesh decoders.
pub struct MeshColumnsMut<'a> {
    pub positions: MeshColumnMut<'a, P3>,
    pub normals: MeshColumnMut<'a, P3>,
    pub tangents: MeshColumnMut<'a, [f32; 4]>,
    pub uvs: MeshColumnMut<'a, [f32; 2]>,
    pub colours: MeshColumnMut<'a, [u8; 4]>,
    pub triangles: MeshColumnMut<'a, [u32; 3]>,
    pub parts: MeshColumnMut<'a, PartId>,
    pub roles: MeshColumnMut<'a, MaterialRole>,
    pub creases: MeshColumnMut<'a, VertexPair>,
}

/// A mesh's columns, owned, as [`Mesh::new`] takes them and [`Mesh::into_vecs`] gives them back.
#[derive(Debug)]
pub struct MeshVecs<'m> {
    pub(crate) alloc: Alloc<'m>,
    pub(crate) data: MeshBuffers,
}

#[derive(Debug)]
#[blaze::linear]
pub(crate) struct MeshBuffers {
    pub(crate) positions: Vec<P3>,
    pub(crate) normals: Vec<P3>,
    pub(crate) tangents: Vec<[f32; 4]>,
    pub(crate) uvs: Vec<[f32; 2]>,
    pub(crate) colours: Vec<[u8; 4]>,
    pub(crate) triangles: Vec<[u32; 3]>,
    pub(crate) parts: Vec<PartId>,
    pub(crate) roles: Vec<MaterialRole>,
    pub(crate) creases: Vec<VertexPair>,
}

impl DropWith<Alloc<'_>> for MeshBuffers {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.positions.drop_with(alloc);
        self.normals.drop_with(alloc);
        self.tangents.drop_with(alloc);
        self.uvs.drop_with(alloc);
        self.colours.drop_with(alloc);
        self.triangles.drop_with(alloc);
        self.parts.drop_with(alloc);
        self.roles.drop_with(alloc);
        self.creases.drop_with(alloc);
    }
}

impl MeshBuffers {
    fn empty() -> Self {
        Self {
            positions: Vec::new(),
            normals: Vec::new(),
            tangents: Vec::new(),
            uvs: Vec::new(),
            colours: Vec::new(),
            triangles: Vec::new(),
            parts: Vec::new(),
            roles: Vec::new(),
            creases: Vec::new(),
        }
    }
}

impl Drop for MeshVecs<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.data, MeshBuffers::empty()).drop_with(self.alloc);
    }
}

impl<'m> MeshVecs<'m> {
    /// Guard all nine columns with one capability, including partial construction.
    pub fn new(alloc: Alloc<'m>) -> Self {
        Self { alloc, data: MeshBuffers::empty() }
    }

    /// Copy borrowed columns into a single guarded owner.
    pub fn copy_from(c: Columns<'_>, alloc: Alloc<'m>) -> Result<Self, AllocFailure> {
        let mut out = Self::new(alloc);
        with alloc = alloc {
            out.data.positions.try_extend_from_slice(c.positions)?;
            out.data.normals.try_extend_from_slice(c.normals)?;
            out.data.tangents.try_extend_from_slice(c.tangents)?;
            out.data.uvs.try_extend_from_slice(c.uvs)?;
            out.data.colours.try_extend_from_slice(c.colours)?;
            out.data.triangles.try_extend_from_slice(c.triangles)?;
            out.data.parts.try_extend_from_slice(c.parts)?;
            out.data.roles.try_extend_from_slice(c.roles)?;
            out.data.creases.try_extend_from_slice(c.creases)?;
        }
        Ok(out)
    }

    pub fn roles_mut(&mut self) -> &mut [MaterialRole] {
        self.data.roles.as_mut_slice()
    }

    pub fn columns_mut(&mut self) -> MeshColumnsMut<'_> {
        let alloc = self.alloc;
        MeshColumnsMut {
            positions: MeshColumnMut { data: &mut self.data.positions, alloc },
            normals: MeshColumnMut { data: &mut self.data.normals, alloc },
            tangents: MeshColumnMut { data: &mut self.data.tangents, alloc },
            uvs: MeshColumnMut { data: &mut self.data.uvs, alloc },
            colours: MeshColumnMut { data: &mut self.data.colours, alloc },
            triangles: MeshColumnMut { data: &mut self.data.triangles, alloc },
            parts: MeshColumnMut { data: &mut self.data.parts, alloc },
            roles: MeshColumnMut { data: &mut self.data.roles, alloc },
            creases: MeshColumnMut { data: &mut self.data.creases, alloc },
        }
    }

    /// Append one complete vertex when reordering or coalescing vertices.
    pub(crate) fn copy_vertex(&mut self, view: &MeshView<'_>, vertex: VertexId) -> Result<(), AllocFailure> {
        let i = vertex.index();
        append(self.alloc, &mut self.data.positions, item(view.positions(), i)?)?;
        append(self.alloc, &mut self.data.normals, item(view.normals(), i)?)?;
        if let Some(t) = view.tangents() {
            append(self.alloc, &mut self.data.tangents, item(t, i)?)?;
        }
        if let Some(uv) = view.uvs() {
            append(self.alloc, &mut self.data.uvs, item(uv, i)?)?;
        }
        if let Some(c) = view.colours() {
            append(self.alloc, &mut self.data.colours, item(c, i)?)?;
        }
        Ok(())
    }
}

/// A mesh, owned, its shape checked: the columns in the allocator it was handed.
#[derive(Debug)]
pub struct Mesh<'m> {
    vecs: MeshVecs<'m>,
    // A proof must travel with the immutable columns even when callers swap
    // the public mesh fields of Meshed or Decimated.
    proof: Option<Proof>,
}

impl<'m> Mesh<'m> {
    /// The columns as a mesh, or the first way they do not fit together.
    pub fn new(vecs: MeshVecs<'m>) -> Result<Mesh<'m>, ShapeError> {
        MeshView::new(columns_of(&vecs))?;
        Ok(Mesh { vecs, proof: None })
    }

    pub(crate) fn check_and_bind(&mut self, opts: CheckOpts<'_>) -> Result<Proof, Defect> {
        let proof = check(self.view(), opts)?.proof();
        self.proof = Some(proof);
        Ok(proof)
    }

    pub(crate) fn bound_proof(&self) -> Option<Proof> {
        self.proof
    }

    #[inline]
    pub fn view(&self) -> MeshView<'_> {
        // Checked when the mesh was made, and a mesh's columns change only through `new`.
        MeshView { columns: columns_of(&self.vecs) }
    }

    pub fn into_vecs(self) -> MeshVecs<'m> {
        self.vecs
    }

    /// A copy in `alloc`.
    pub fn try_clone_in<'n>(&self, alloc: Alloc<'n>) -> Result<Mesh<'n>, AllocFailure> {
        Ok(Mesh { vecs: MeshVecs::copy_from(self.view().columns(), alloc)?, proof: self.proof })
    }
}

fn columns_of<'v>(v: &'v MeshVecs<'_>) -> Columns<'v> {
    Columns {
        positions: &v.data.positions,
        normals: &v.data.normals,
        tangents: &v.data.tangents,
        uvs: &v.data.uvs,
        colours: &v.data.colours,
        triangles: &v.data.triangles,
        parts: &v.data.parts,
        roles: &v.data.roles,
        creases: &v.data.creases,
    }
}

/// A mesh this crate built: a shape error there is a bug in the algorithm that built it, named
/// as such by the caller's error.
pub(crate) fn built(vecs: MeshVecs<'_>) -> Result<Mesh<'_>, ShapeError> {
    Mesh::new(vecs)
}
