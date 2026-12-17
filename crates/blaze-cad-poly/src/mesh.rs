//! `f64` N-Gon [`PolyMesh`] with persistent topological lineage, on-demand deterministic
//! half-edge/edge adjacency ([`EdgeAdjacency`]), exact topological & geometric invariants
//! ([`PolyInvariants`]), lossless triangulation into [`blaze_cad_mesh::Soup`] / [`blaze_cad_mesh::Verified`],
//! and exact-plane polyhedral primitives (`box_poly`, `cylinder_poly`, `cone_poly`,
//! `prism_poly`, `extrude_polygon_2d`).

#![blaze::sans_io]

use blaze_blake3::Hasher;
use blaze_cad_mesh::{
    CheckOpts, MaterialRole, Mesh, MeshLimits, PartId, Proof, Soup, Twins, WeldOpts, Welded, check,
    geom::{narrow, wide}, weld,
};
use blaze_int::idx;
use blaze_math::{acos, cos, sin};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, DropWith};
use blaze_units::{Area, Length, Volume};

use crate::PolyError;
use crate::vec3::{
    add, cross, dot, is_finite_p3, item, len, u32_len, plus_zero, plus_zero_p3, polygon_centroid, polygon_normal, push_cap,
    signed_area2, sub, triangulate_face_3d, triangulate_polygon_with_holes, MAX_RING_VERTICES,
};

// Bound both vertex and corner counts at insertion. Faces, edges and triangles
// each number at most one per corner, so derived buffers inherit this limit.
pub(crate) const MAX_MESH_ITEMS: usize = 1 << 22;

/// Persistent topological face lineage identifier preserved across modeling ops.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LineageId(pub u64);

/// Semantic face tag for declarative selection and downstream material/feature routing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FaceTag(pub u32);

impl FaceTag {
    pub const NONE: FaceTag = FaceTag(0);
    pub const TOP: FaceTag = FaceTag(1);
    pub const BOTTOM: FaceTag = FaceTag(2);
    pub const SIDE: FaceTag = FaceTag(3);
    pub const CAP: FaceTag = FaceTag(4);
    pub const BEVEL: FaceTag = FaceTag(5);
    pub const INSET: FaceTag = FaceTag(6);
    pub const BOOLEAN_A: FaceTag = FaceTag(7);
    pub const BOOLEAN_B: FaceTag = FaceTag(8);
}

/// Identifier of the modeling operation that created or last modified a face.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OpId(pub u32);

/// Material slot identifier attached to each polyhedral face.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MatId(pub u16);

/// Per-face topological lineage and semantic metadata.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FaceMeta {
    pub lineage: LineageId,
    pub tag: FaceTag,
    pub op: OpId,
    pub mat: MatId,
}

/// Directed half-edge belonging to a single n-gon face.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HalfEdge {
    /// Start vertex index of this half-edge along the face's CCW boundary.
    pub origin: u32,
    /// End vertex index of this half-edge along the face's CCW boundary.
    pub target: u32,
    /// Owning face index.
    pub face: u32,
    /// Corner index inside the owning face (`0..face_len`).
    pub slot: u32,
    /// Canonical undirected edge index in [`EdgeAdjacency::edges`].
    pub edge: u32,
    /// `true` iff `origin < target` (canonical forward orientation).
    pub forward: bool,
}

impl HalfEdge {
    fn matches(&self, mesh: &PolyMesh) -> bool {
        if self.face >= mesh.face_count() {
            return false;
        }
        let face = mesh.face_vertices(self.face);
        let slot = idx(self.slot);
        face.get(slot) == Some(&self.origin)
            && face.get(slot + 1).or_else(|| face.first()) == Some(&self.target)
    }

    fn endpoints(&self) -> (u32, u32) {
        (self.origin.min(self.target), self.origin.max(self.target))
    }
}

/// Undirected edge uniting all coincident half-edges between `v0 < v1`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PolyEdge {
    pub v0: u32,
    pub v1: u32,
    pub half_start: u32,
    pub half_count: u32,
}

/// Deterministic on-demand half-edge / edge adjacency built in O(E log E) by sorting.
#[blaze::linear]
pub struct EdgeAdjacency {
    edges: CompactVec<PolyEdge>,
    halves: CompactVec<HalfEdge>,
}

impl EdgeAdjacency {
    // Mesh and adjacency can be passed independently. Every original face slot
    // occurs exactly once, so matching all slots and the total proves coverage.
    pub(crate) fn validate_for(&self, mesh: &PolyMesh) -> Result<(), PolyError> {
        if self.halves.len() != mesh.face_verts.len() || !self.all_halves().iter().all(|h| h.matches(mesh)) {
            return Err(PolyError::InvalidParameter);
        }
        Ok(())
    }

    /// Number of unique undirected edges.
    #[inline]
    pub fn edge_count(&self) -> u32 {
        u32_len(self.edges.len())
    }

    /// All undirected edges in canonical `(v0, v1)` order.
    #[inline]
    pub fn edges(&self) -> &[PolyEdge] {
        self.edges.as_slice()
    }

    /// Returns an empty edge with invalid vertex IDs for an unknown index.
    #[inline]
    pub fn edge(&self, e: u32) -> PolyEdge {
        self.edges().get(idx(e)).copied().unwrap_or(PolyEdge {
            v0: u32::MAX,
            v1: u32::MAX,
            half_start: 0,
            half_count: 0,
        })
    }

    /// All half-edges incident to undirected edge `e`, or an empty slice for an unknown edge.
    #[inline]
    pub fn edge_halves(&self, e: u32) -> &[HalfEdge] {
        let Some(edge) = self.edges().get(idx(e)) else {
            return &[];
        };
        let start = idx(edge.half_start);
        // build_adjacency stores a nonempty subrange of the same halves buffer.
        let Some(end) = start.checked_add(idx(edge.half_count)) else {
            return &[];
        };
        self.all_halves().get(start..end).unwrap_or(&[])
    }

    /// All half-edges across the entire mesh (grouped by undirected edge).
    #[inline]
    pub fn all_halves(&self) -> &[HalfEdge] {
        self.halves.as_slice()
    }

    /// Binary search for the canonical undirected edge connecting `a` and `b`.
    pub fn find_edge(&self, a: u32, b: u32) -> Option<u32> {
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        match self.edges.as_slice().binary_search_by(|e| e.v0.cmp(&lo).then_with(|| e.v1.cmp(&hi))) {
            Ok(pos) => Some(u32_len(pos)),
            Err(_) => None,
        }
    }

    /// Whether edge `e` has only one incident face (open boundary edge).
    #[inline]
    pub fn is_boundary(&self, e: u32) -> bool {
        self.edge_halves(e).len() == 1
    }

    /// Dihedral angle (radians, in `[0, pi]`) between the outward unit normals of the two
    /// faces incident to a manifold edge `e`. Returns `None` if `e` is not manifold (`half_count != 2`)
    /// or either face has degenerate normal.
    pub fn dihedral_angle_rad(&self, mesh: &PolyMesh, e: u32) -> Option<f64> {
        if e >= self.edge_count() {
            return None;
        }
        let [first, second] = self.edge_halves(e) else {
            return None;
        };
        if !first.matches(mesh) || !second.matches(mesh) {
            return None;
        }
        let n0 = mesh.face_normal(first.face)?;
        let n1 = mesh.face_normal(second.face)?;
        let d = dot(n0, n1);
        if !d.is_finite() {
            return None;
        }
        Some(acos(d.clamp(-1.0, 1.0)))
    }

    /// Free all backing buffers into `alloc`.
    #[blaze::consumes]
    pub fn free(self, alloc: Alloc<'_>) {
        let Self { edges, halves } = self;
        with alloc = alloc {
            edges.free();
            halves.free();
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for EdgeAdjacency {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.free(alloc);
    }
}

/// Exact topological and geometric invariants of a [`PolyMesh`].
#[derive(Clone, Copy, PartialEq)]
pub struct PolyInvariants {
    pub vertex_count: u32,
    pub edge_count: u32,
    pub face_count: u32,
    pub triangle_count: u32,
    pub boundary_edges: u32,
    pub non_manifold_edges: u32,
    pub non_manifold_vertices: u32,
    pub inconsistent_edges: u32,
    pub connected_components: u32,
    pub is_watertight: bool,
    pub is_manifold: bool,
    pub euler_characteristic: i64,
    pub genus: Option<i64>,
    pub signed_volume: f64,
    pub surface_area: f64,
}

impl PolyInvariants {
    /// Exact polyhedral volume, or zero for a caller-supplied nonfinite value.
    #[inline]
    pub fn volume(&self) -> Volume {
        if self.signed_volume.is_finite() {
            Volume::m3(self.signed_volume)
        } else {
            Volume::ZERO
        }
    }

    /// Exact surface area, or zero for a caller-supplied nonfinite value.
    #[inline]
    pub fn area(&self) -> Area {
        if self.surface_area.is_finite() {
            Area::m2(self.surface_area)
        } else {
            Area::ZERO
        }
    }
}

/// Owned triangle-soup buffers bridging directly into [`blaze_cad_mesh::Soup`].
#[blaze::linear]
pub struct SoupBuffers {
    corners: CompactVec<[[f32; 3]; 3]>,
    parts: CompactVec<PartId>,
    roles: CompactVec<MaterialRole>,
}

impl SoupBuffers {
    /// Borrow as a [`blaze_cad_mesh::Soup`] with zero copies.
    #[inline]
    pub fn as_soup(&self) -> Soup<'_> {
        Soup {
            corners: self.corners.as_slice(),
            parts: self.parts.as_slice(),
            roles: self.roles.as_slice(),
        }
    }

    /// Number of triangles in this soup.
    #[inline]
    pub fn len(&self) -> usize {
        self.corners.len()
    }

    /// Free all backing buffers into `alloc`.
    #[blaze::consumes]
    pub fn free(self, alloc: Alloc<'_>) {
        let Self { corners, parts, roles } = self;
        with alloc = alloc {
            corners.free();
            parts.free();
            roles.free();
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for SoupBuffers {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.free(alloc);
    }
}

/// `f64` N-Gon polyhedral B-Rep mesh with persistent topological lineage and zero stored allocators.
#[blaze::linear]
pub struct PolyMesh {
    vertices: CompactVec<[f64; 3]>,
    face_verts: CompactVec<u32>,
    face_ends: CompactVec<u32>,
    face_meta: CompactVec<FaceMeta>,
    next_lineage: u64,
    next_op: u32,
}

impl PolyMesh {
    /// Creates an empty [`PolyMesh`] with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self {
            vertices: CompactVec::new(),
            face_verts: CompactVec::new(),
            face_ends: CompactVec::new(),
            face_meta: CompactVec::new(),
            next_lineage: 1,
            next_op: 1,
        }
    }

    /// Frees all buffers belonging to this mesh using `alloc`.
    #[blaze::consumes]
    pub fn free(self, alloc: Alloc<'_>) {
        let Self {
            vertices,
            face_verts,
            face_ends,
            face_meta,
            ..
        } = self;
        with alloc = alloc {
            vertices.free();
            face_verts.free();
            face_ends.free();
            face_meta.free();
        }
    }

    /// Deep-clones this mesh into `alloc`.
    pub fn clone_in(&self, alloc: Alloc<'_>) -> Result<Self, PolyError> {
        with alloc = alloc {
            let vertices = CompactVec::try_from_slice(self.vertices.as_slice())?;
            let face_verts = match CompactVec::try_from_slice(self.face_verts.as_slice()) {
                Ok(v) => v,
                Err(e) => {
                    vertices.free();
                    return Err(PolyError::Alloc(e));
                }
            };
            let face_ends = match CompactVec::try_from_slice(self.face_ends.as_slice()) {
                Ok(v) => v,
                Err(e) => {
                    vertices.free();
                    face_verts.free();
                    return Err(PolyError::Alloc(e));
                }
            };
            let face_meta = match CompactVec::try_from_slice(self.face_meta.as_slice()) {
                Ok(v) => v,
                Err(e) => {
                    vertices.free();
                    face_verts.free();
                    face_ends.free();
                    return Err(PolyError::Alloc(e));
                }
            };
            Ok(Self {
                vertices,
                face_verts,
                face_ends,
                face_meta,
                next_lineage: self.next_lineage,
                next_op: self.next_op,
            })
        }
    }

    #[inline]
    pub fn vertex_count(&self) -> u32 {
        u32_len(self.vertices.len())
    }

    #[inline]
    pub fn face_count(&self) -> u32 {
        u32_len(self.face_ends.len())
    }

    #[inline]
    pub fn vertices(&self) -> &[[f64; 3]] {
        self.vertices.as_slice()
    }

    /// Returns the origin for an unknown vertex. Use `vertices().get(...)` to detect missing IDs.
    #[inline]
    pub fn vertex(&self, v: u32) -> [f64; 3] {
        self.vertices().get(idx(v)).copied().unwrap_or([0.0; 3])
    }

    pub(crate) fn triangle_points(&self, ids: [u32; 3]) -> Result<[[f64; 3]; 3], PolyError> {
        let point = |v| self.vertices().get(idx(v)).copied().ok_or(PolyError::InvalidVertexIndex);
        let [a, b, c] = ids;
        Ok([point(a)?, point(b)?, point(c)?])
    }

    fn face_range(&self, f: u32) -> Option<core::ops::Range<u32>> {
        let ends = self.face_ends.as_slice();
        let end = *ends.get(idx(f))?;
        let start = if f == 0 { 0 } else { *ends.get(idx(f - 1))? };
        Some(start..end)
    }

    /// Returns the face's vertex IDs, or an empty slice for an unknown face.
    #[inline]
    pub fn face_vertices(&self, f: u32) -> &[u32] {
        self.face_range(f)
            .and_then(|range| self.face_verts.as_slice().get(idx(range.start)..idx(range.end)))
            .unwrap_or(&[])
    }

    /// Returns untagged metadata with zero IDs for an unknown face.
    #[inline]
    pub fn face_meta(&self, f: u32) -> FaceMeta {
        self.face_metas().get(idx(f)).copied().unwrap_or(FaceMeta {
            lineage: LineageId(0),
            tag: FaceTag::NONE,
            op: OpId(0),
            mat: MatId(0),
        })
    }

    #[inline]
    pub fn face_metas(&self) -> &[FaceMeta] {
        self.face_meta.as_slice()
    }

    #[inline]
    pub fn next_lineage_counter(&self) -> u64 {
        self.next_lineage
    }

    #[inline]
    pub fn next_op_counter(&self) -> u32 {
        self.next_op
    }

    #[inline]
    pub(crate) fn set_counters(&mut self, next_lineage: u64, next_op: u32) {
        self.next_lineage = next_lineage;
        self.next_op = next_op;
    }

    /// Allocates the next deterministic [`LineageId`].
    #[inline]
    pub fn alloc_lineage(&mut self) -> LineageId {
        let id = LineageId(self.next_lineage);
        self.next_lineage = self.next_lineage.saturating_add(1);
        id
    }

    /// Allocates the next deterministic [`OpId`].
    #[inline]
    pub fn alloc_op(&mut self) -> OpId {
        let id = OpId(self.next_op);
        self.next_op = self.next_op.saturating_add(1);
        id
    }

    /// Appends a vertex and returns its index.
    pub fn add_vertex(&mut self, p: [f64; 3], alloc: Alloc<'_>) -> Result<u32, PolyError> {
        if !is_finite_p3(p) {
            return Err(PolyError::NonFiniteCoordinate);
        }
        if self.vertices.len() >= MAX_MESH_ITEMS {
            return Err(PolyError::InvalidParameter);
        }
        let id = u32_len(self.vertices.len());
        with alloc = alloc {
            push_cap(&mut self.vertices, plus_zero_p3(p))?;
        }
        Ok(id)
    }

    /// Appends an n-gon face (`verts.len() >= 3`) with its topological metadata.
    pub fn add_face(&mut self, verts: &[u32], meta: FaceMeta, alloc: Alloc<'_>) -> Result<u32, PolyError> {
        if verts.len() < 3 {
            return Err(PolyError::DegenerateFace);
        }
        if verts.len() > MAX_RING_VERTICES || verts.len() > MAX_MESH_ITEMS - self.face_verts.len() {
            return Err(PolyError::InvalidParameter);
        }
        let vcount = self.vertex_count();
        for &v in verts {
            if v >= vcount {
                return Err(PolyError::InvalidVertexIndex);
            }
        }
        let old_faces = self.face_ends.len();
        let old_len = self.face_verts.len();
        with alloc = alloc {
            if let Err(e) = self.face_verts.try_reserve(verts.len()) {
                return Err(PolyError::Alloc(e));
            }
            for &v in verts {
                if let Err(e) = push_cap(&mut self.face_verts, v) {
                    self.face_verts.truncate(old_len);
                    return Err(PolyError::Alloc(e));
                }
            }
            let new_end = u32_len(self.face_verts.len());
            if let Err(e) = push_cap(&mut self.face_ends, new_end) {
                self.face_verts.truncate(old_len);
                return Err(PolyError::Alloc(e));
            }
            if let Err(e) = push_cap(&mut self.face_meta, meta) {
                self.face_ends.truncate(old_faces);
                self.face_verts.truncate(old_len);
                return Err(PolyError::Alloc(e));
            }
        }
        Ok(u32_len(old_faces))
    }

    /// Unit outward normal of face `f` via Newell's method.
    #[inline]
    pub fn face_normal(&self, f: u32) -> Option<[f64; 3]> {
        if f >= self.face_count() {
            return None;
        }
        polygon_normal(self.vertices.as_slice(), self.face_vertices(f))
    }

    /// Centroid of face `f`, or the origin for an empty or unknown face.
    #[inline]
    pub fn face_centroid(&self, f: u32) -> [f64; 3] {
        polygon_centroid(self.vertices.as_slice(), self.face_vertices(f))
    }

    /// Axis-aligned bounding box `(min, max)` of all vertices, or `None` if empty.
    pub fn aabb(&self) -> Option<([f64; 3], [f64; 3])> {
        let (&first, rest) = self.vertices().split_first()?;
        let mut lo = first;
        let mut hi = first;
        for p in rest {
            for ((min, max), &x) in lo.iter_mut().zip(&mut hi).zip(p) {
                *min = (*min).min(x);
                *max = (*max).max(x);
            }
        }
        Some((lo, hi))
    }

    /// Returns a translated copy of this mesh (preserving all topology, lineage, tags, and op IDs).
    pub fn translated(&self, delta: [f64; 3], alloc: Alloc<'_>) -> Result<Self, PolyError> {
        if !is_finite_p3(delta) {
            return Err(PolyError::NonFiniteCoordinate);
        }
        let mut out = self.clone_in(alloc)?;
        for p in out.vertices.as_mut_slice().iter_mut() {
            let translated = add(*p, delta);
            if !is_finite_p3(translated) {
                out.free(alloc);
                return Err(PolyError::NonFiniteCoordinate);
            }
            *p = plus_zero_p3(translated);
        }
        Ok(out)
    }

    /// Canonical BLAKE3 digest over all vertex coordinates (normalized positive zero), face
    /// index lists, and persistent lineage/tag/op/mat metadata — bit-for-bit identical across runs.
    pub fn canonical_digest(&self) -> [u8; 32] {
        let mut h = Hasher::new();
        h.update(b"blaze-cad-poly.mesh.v1");
        h.update(&self.vertex_count().to_le_bytes());
        h.update(&self.face_count().to_le_bytes());
        for &p in self.vertices.as_slice() {
            for c in p {
                h.update(&plus_zero(c).to_bits().to_le_bytes());
            }
        }
        for &e in self.face_ends.as_slice() {
            h.update(&e.to_le_bytes());
        }
        for &vi in self.face_verts.as_slice() {
            h.update(&vi.to_le_bytes());
        }
        for &m in self.face_meta.as_slice() {
            h.update(&m.lineage.0.to_le_bytes());
            h.update(&m.tag.0.to_le_bytes());
            h.update(&m.op.0.to_le_bytes());
            h.update(&m.mat.0.to_le_bytes());
        }
        h.finalize()
    }

    /// Builds deterministic on-demand half-edge / undirected edge adjacency in O(E log E).
    pub fn build_adjacency(&self, alloc: Alloc<'_>) -> Result<EdgeAdjacency, PolyError> {
        let total_corners = self.face_verts.len();
        with alloc = alloc {
            let mut halves: CompactVec<HalfEdge> = CompactVec::try_with_capacity(total_corners)?;
            for f in 0..self.face_count() {
                let fv = self.face_vertices(f);
                let targets = fv.iter().cycle().skip(1);
                for (slot, (&a, &b)) in fv.iter().zip(targets).enumerate() {
                    if a == b {
                        halves.free();
                        return Err(PolyError::DegenerateFace);
                    }
                    let forward = a < b;
                    let he = HalfEdge {
                        origin: a,
                        target: b,
                        face: f,
                        slot: u32_len(slot),
                        edge: 0,
                        forward,
                    };
                    if let Err(e) = push_cap(&mut halves, he) {
                        halves.free();
                        return Err(PolyError::Alloc(e));
                    }
                }
            }

            halves.sort_unstable_by(|a, b| {
                a.endpoints().cmp(&b.endpoints())
                    .then_with(|| a.face.cmp(&b.face))
                    .then_with(|| a.slot.cmp(&b.slot))
            });

            let mut edges: CompactVec<PolyEdge> = match CompactVec::try_with_capacity(halves.len() / 2 + 1) {
                Ok(v) => v,
                Err(e) => {
                    halves.free();
                    return Err(PolyError::Alloc(e));
                }
            };

            let mut remaining = halves.as_mut_slice().iter_mut().enumerate().peekable();
            while let Some((start, first)) = remaining.next() {
                let (lo, hi) = first.endpoints();
                let edge_id = u32_len(edges.len());
                first.edge = edge_id;
                let mut count = 1u32;
                while let Some((_, half)) = remaining.next_if(|(_, h)| h.endpoints() == (lo, hi)) {
                    half.edge = edge_id;
                    count += 1;
                }
                let pe = PolyEdge {
                    v0: lo,
                    v1: hi,
                    half_start: u32_len(start),
                    half_count: count,
                };
                if let Err(e) = push_cap(&mut edges, pe) {
                    edges.free();
                    halves.free();
                    return Err(PolyError::Alloc(e));
                }
            }

            Ok(EdgeAdjacency { edges, halves })
        }
    }

    /// Computes exact topological and geometric [`PolyInvariants`].
    pub fn invariants(&self, scratch: Alloc<'_>) -> Result<PolyInvariants, PolyError> {
        let adj = self.build_adjacency(scratch)?;
        let res = self.invariants_with_adjacency(&adj, scratch);
        adj.free(scratch);
        res
    }

    /// Computes exact [`PolyInvariants`] reusing an already-built [`EdgeAdjacency`].
    pub fn invariants_with_adjacency(&self, adj: &EdgeAdjacency, scratch: Alloc<'_>) -> Result<PolyInvariants, PolyError> {
        adj.validate_for(self)?;
        let vc = self.vertex_count();
        let fc = self.face_count();
        let ec = adj.edge_count();

        let mut boundary_edges = 0u32;
        let mut non_manifold_edges = 0u32;
        let mut inconsistent_edges = 0u32;

        let mut e = 0u32;
        while e < ec {
            let hs = adj.edge_halves(e);
            if hs.is_empty() {
                return Err(PolyError::InvalidParameter);
            } else if hs.len() == 1 {
                boundary_edges += 1;
            } else if let [first, second] = hs {
                if first.forward == second.forward {
                    inconsistent_edges += 1;
                }
            } else {
                non_manifold_edges += 1;
            }
            e += 1;
        }

        with alloc = scratch {
            let mut v_used = CompactVec::new();
            let mut parent = CompactVec::new();
            let mut links = CompactVec::new();
            let topology = (|| -> Result<(u32, u32, u32), PolyError> {
                v_used.try_reserve_exact(idx(vc))?;
                for _ in 0..vc {
                    push_cap(&mut v_used, 0u8)?;
                }
                parent.try_reserve_exact(idx(fc))?;
                for face in 0..fc {
                    push_cap(&mut parent, face)?;
                }
                links.try_reserve_exact(self.face_verts.len())?;
                for corner in 0..u32_len(self.face_verts.len()) {
                    push_cap(&mut links, corner)?;
                }

                // Match either endpoint to its corner in the cyclic face boundary.
                let corner_id = |h: &HalfEdge, vertex: u32| -> Result<u32, PolyError> {
                    let range = self.face_range(h.face).ok_or(PolyError::InvalidParameter)?;
                    // validate_for proved that the slot belongs to this bounded face.
                    let origin = range.start + h.slot;
                    Ok(if h.origin == vertex {
                        origin
                    } else if origin + 1 == range.end {
                        range.start
                    } else {
                        origin + 1
                    })
                };
                // Unite incident faces and the corresponding fans at both vertices.
                let mut components = fc;
                for edge in 0..ec {
                    let (first, rest) = adj.edge_halves(edge).split_first().ok_or(PolyError::InvalidParameter)?;
                    for h in rest {
                        if dsu_join(parent.as_mut_slice(), first.face, h.face)? {
                            components -= 1;
                        }
                        for vertex in [h.origin, h.target] {
                            dsu_join(links.as_mut_slice(), corner_id(first, vertex)?, corner_id(h, vertex)?)?;
                        }
                    }
                }

                // Each root contributes one fan to its vertex.
                let mut used = 0u32;
                let mut non_manifold = 0u32;
                for (corner, (&link, &v)) in links.as_slice().iter().zip(self.face_verts.as_slice()).enumerate() {
                    if idx(link) == corner {
                        let fans = v_used.as_mut_slice().get_mut(idx(v)).ok_or(PolyError::InvalidVertexIndex)?;
                        if *fans == 0 {
                            used += 1;
                        } else if *fans == 1 {
                            non_manifold += 1;
                        }
                        *fans = fans.saturating_add(1);
                    }
                }
                Ok((components, used, non_manifold))
            })();
            links.free();
            v_used.free();
            let (connected_components, used_vertex_count, non_manifold_vertices) = match topology {
                Ok(counts) => counts,
                Err(err) => {
                    parent.free();
                    return Err(err);
                }
            };

            // Triangulate every face to compute exact signed volume and surface area.
            let mut tris: CompactVec<[u32; 3]> = CompactVec::new();
            let mut triangle_count = 0u32;
            let mut signed_vol6 = 0.0;
            let mut area2 = 0.0;
            let verts = self.vertices.as_slice();
            let is_watertight = fc > 0 && boundary_edges == 0 && non_manifold_edges == 0 && inconsistent_edges == 0;
            for f in 0..fc {
                tris.clear();
                if let Err(err) = triangulate_face_3d(verts, self.face_vertices(f), &mut tris, scratch) {
                    tris.free();
                    parent.free();
                    return Err(err);
                }
                // Each face contributes n - 2 triangles, bounded by the total corner count.
                triangle_count += u32_len(tris.len());
                // Disjoint closed shells can lie far apart. Use a local origin for
                // each shell so their separation never enters the volume sum.
                let reference = if is_watertight {
                    let root = match dsu_find(parent.as_mut_slice(), f) {
                        Ok(root) => root,
                        Err(err) => {
                            tris.free();
                            parent.free();
                            return Err(err);
                        }
                    };
                    let Some(&point) = self.face_vertices(root).first().and_then(|&v| verts.get(idx(v))) else {
                        tris.free();
                        parent.free();
                        return Err(PolyError::InvalidVertexIndex);
                    };
                    point
                } else {
                    [0.0; 3]
                };
                for &t in tris.as_slice() {
                    let [a, b, c] = match self.triangle_points(t) {
                        Ok(points) => points,
                        Err(err) => {
                            tris.free();
                            parent.free();
                            return Err(err);
                        }
                    };
                    let normal = cross(sub(b, a), sub(c, a));
                    signed_vol6 += dot(sub(a, reference), normal);
                    area2 += len(normal);
                }
            }
            tris.free();
            parent.free();
            if !area2.is_finite() || !signed_vol6.is_finite() {
                return Err(PolyError::NonFiniteCoordinate);
            }

            let is_manifold = fc > 0 && non_manifold_edges == 0 && non_manifold_vertices == 0 && inconsistent_edges == 0;
            let euler = i64::from(used_vertex_count) - i64::from(ec) + i64::from(fc);
            let genus = if is_watertight && is_manifold {
                let two_c_minus_chi = 2 * i64::from(connected_components) - euler;
                if two_c_minus_chi % 2 == 0 {
                    Some(two_c_minus_chi / 2)
                } else {
                    None
                }
            } else {
                None
            };

            Ok(PolyInvariants {
                vertex_count: used_vertex_count,
                edge_count: ec,
                face_count: fc,
                triangle_count,
                boundary_edges,
                non_manifold_edges,
                non_manifold_vertices,
                inconsistent_edges,
                connected_components,
                is_watertight,
                is_manifold,
                euler_characteristic: euler,
                genus,
                signed_volume: signed_vol6 / 6.0,
                surface_area: area2 * 0.5,
            })
        }
    }

    /// Losslessly triangulates every n-gon face into owned [`SoupBuffers`] ready for
    /// [`blaze_cad_mesh::Soup`].
    pub fn to_soup_buffers(&self, alloc: Alloc<'_>, scratch: Alloc<'_>) -> Result<SoupBuffers, PolyError> {
        let fc = self.face_count();
        if self.face_metas().len() != idx(fc) {
            return Err(PolyError::InvalidParameter);
        }
        // Each n-gon contributes n - 2 triangles.
        let capacity = idx(fc)
            .checked_mul(2)
            .and_then(|offset| self.face_verts.len().checked_sub(offset))
            .ok_or(PolyError::InvalidParameter)?;
        with alloc = alloc {
            let mut corners: CompactVec<[[f32; 3]; 3]> = CompactVec::try_with_capacity(capacity)?;
            let mut parts: CompactVec<PartId> = match CompactVec::try_with_capacity(capacity) {
                Ok(v) => v,
                Err(e) => {
                    corners.free();
                    return Err(PolyError::Alloc(e));
                }
            };
            let mut roles: CompactVec<MaterialRole> = match CompactVec::try_with_capacity(capacity) {
                Ok(v) => v,
                Err(e) => {
                    corners.free();
                    parts.free();
                    return Err(PolyError::Alloc(e));
                }
            };

            for (f, &meta) in (0..fc).zip(self.face_metas()) {
                let mut f_tris: CompactVec<[u32; 3]> = CompactVec::new();
                if let Err(e) =
                    triangulate_face_3d(self.vertices.as_slice(), self.face_vertices(f), &mut f_tris, scratch)
                {
                    with alloc = scratch {
                        f_tris.free();
                    }
                    corners.free();
                    parts.free();
                    roles.free();
                    return Err(e);
                }
                for &t in f_tris.as_slice() {
                    let points = match self.triangle_points(t) {
                        Ok(points) => points,
                        Err(err) => {
                            with alloc = scratch {
                                f_tris.free();
                            }
                            corners.free();
                            parts.free();
                            roles.free();
                            return Err(err);
                        }
                    };
                    let tri_f32 = points.map(narrow);
                    // Finite f64 vertices can overflow f32 or round together.
                    // Rounding can also flip a thin triangle without collapsing it.
                    let error = if !tri_f32.iter().flatten().all(|x| x.is_finite()) {
                        Some(PolyError::NonFiniteCoordinate)
                    } else {
                        let [a, b, c] = tri_f32.map(wide);
                        let rounded = cross(sub(b, a), sub(c, a));
                        let [p, q, r] = points;
                        let original = cross(sub(q, p), sub(r, p));
                        (dot(rounded, original) <= 0.0).then_some(PolyError::DegenerateFace)
                    };
                    if let Some(error) = error {
                        with alloc = scratch {
                            f_tris.free();
                        }
                        corners.free();
                        parts.free();
                        roles.free();
                        return Err(error);
                    }
                    if let Err(e) = push_cap(&mut corners, tri_f32) {
                        with alloc = scratch {
                            f_tris.free();
                        }
                        corners.free();
                        parts.free();
                        roles.free();
                        return Err(PolyError::Alloc(e));
                    }
                    if let Err(e) = push_cap(&mut parts, PartId(meta.tag.0)) {
                        with alloc = scratch {
                            f_tris.free();
                        }
                        corners.free();
                        parts.free();
                        roles.free();
                        return Err(PolyError::Alloc(e));
                    }
                    if let Err(e) = push_cap(&mut roles, MaterialRole(u32::from(meta.mat.0))) {
                        with alloc = scratch {
                            f_tris.free();
                        }
                        corners.free();
                        parts.free();
                        roles.free();
                        return Err(PolyError::Alloc(e));
                    }
                }
                with alloc = scratch {
                    f_tris.free();
                }
            }
            Ok(SoupBuffers { corners, parts, roles })
        }
    }

    /// Triangulates and welds into a [`blaze_cad_mesh::Welded`] mesh via [`blaze_cad_mesh::Soup`].
    pub fn to_welded_mesh<'a>(&self, alloc: Alloc<'a>, scratch: Alloc<'_>) -> Result<Welded<'a>, PolyError> {
        let buffers = self.to_soup_buffers(scratch, scratch)?;
        let res = weld(
            buffers.as_soup(),
            WeldOpts {
                twins: Twins::Keep,
                limits: MeshLimits::SHIPPED,
                alloc,
                scratch,
            },
        );
        buffers.free(scratch);
        match res {
            Ok(welded) => Ok(welded),
            Err(e) => Err(PolyError::Weld(e)),
        }
    }

    /// Triangulates, welds via [`blaze_cad_mesh::Soup`], and runs [`blaze_cad_mesh::check`] to
    /// prove closure, manifoldness, orientation, and positive volume, returning the verified
    /// [`blaze_cad_mesh::Mesh`] and its [`Proof`].
    pub fn to_verified_mesh<'a>(&self, alloc: Alloc<'a>, scratch: Alloc<'_>) -> Result<(Mesh<'a>, Proof), PolyError> {
        let welded = self.to_welded_mesh(alloc, scratch)?;
        // Soup welding keeps only one copy of coincident triangles, even across
        // material roles. A proof of the repaired shell would hide that loss.
        if welded.duplicates != 0 {
            return Err(PolyError::NonManifoldEdge);
        }
        let proof = match check(
            welded.mesh.view(),
            CheckOpts {
                limits: MeshLimits::SHIPPED,
                scratch,
            },
        ) {
            Ok(verified) => verified.proof(),
            Err(defect) => return Err(PolyError::Verify(defect)),
        };
        Ok((welded.mesh, proof))
    }
}

impl<'a> DropWith<Alloc<'a>> for PolyMesh {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.free(alloc);
    }
}

/// Iterative union-find root lookup with path halving.
pub(crate) fn dsu_find(parent: &mut [u32], mut x: u32) -> Result<u32, PolyError> {
    // Only roots are linked, so a path visits at most parent.len() nodes.
    for _ in 0..parent.len() {
        let p = item(parent, idx(x))?;
        if p == x {
            return Ok(x);
        }
        let gp = item(parent, idx(p))?;
        *parent.get_mut(idx(x)).ok_or(PolyError::InvalidVertexIndex)? = gp;
        x = gp;
    }
    Err(PolyError::InvalidParameter)
}

/// Returns true precisely when two components were merged.
fn dsu_join(parent: &mut [u32], a: u32, b: u32) -> Result<bool, PolyError> {
    let ra = dsu_find(parent, a)?;
    let rb = dsu_find(parent, b)?;
    if ra == rb {
        return Ok(false);
    }
    *parent.get_mut(idx(ra.max(rb))).ok_or(PolyError::InvalidVertexIndex)? = ra.min(rb);
    Ok(true)
}

// ============================================================================
// Exact-plane polyhedral primitives
// ============================================================================

/// Creates an exact-plane axis-aligned box centered at the origin with dimensions `(sx, sy, sz)`.
/// Produces 8 vertices and 6 exact quad faces with outward CCW winding and semantic tags.
pub fn box_poly(sx: Length, sy: Length, sz: Length, alloc: Alloc<'_>) -> Result<PolyMesh, PolyError> {
    if !sx.is_positive() || !sy.is_positive() || !sz.is_positive() {
        return Err(PolyError::InvalidParameter);
    }
    let hx = sx.as_m() * 0.5;
    let hy = sy.as_m() * 0.5;
    let hz = sz.as_m() * 0.5;

    let mut mesh = PolyMesh::new();
    let op = mesh.alloc_op();

    let pts = [
        [-hx, -hy, -hz], // 0
        [hx, -hy, -hz],  // 1
        [hx, hy, -hz],   // 2
        [-hx, hy, -hz],  // 3
        [-hx, -hy, hz],  // 4
        [hx, -hy, hz],   // 5
        [hx, hy, hz],    // 6
        [-hx, hy, hz],   // 7
    ];
    for p in pts {
        if let Err(e) = mesh.add_vertex(p, alloc) {
            mesh.free(alloc);
            return Err(e);
        }
    }

    let faces: [([u32; 4], FaceTag); 6] = [
        ([0, 3, 2, 1], FaceTag::BOTTOM), // -Z
        ([4, 5, 6, 7], FaceTag::TOP),    // +Z
        ([0, 1, 5, 4], FaceTag::SIDE),   // -Y
        ([1, 2, 6, 5], FaceTag::SIDE),   // +X
        ([2, 3, 7, 6], FaceTag::SIDE),   // +Y
        ([3, 0, 4, 7], FaceTag::SIDE),   // -X
    ];
    for (verts, tag) in faces {
        let lineage = mesh.alloc_lineage();
        let meta = FaceMeta {
            lineage,
            tag,
            op,
            mat: MatId(0),
        };
        if let Err(e) = mesh.add_face(&verts, meta, alloc) {
            mesh.free(alloc);
            return Err(e);
        }
    }
    Ok(mesh)
}

impl PolyMesh {
    fn add_caps(&mut self, bottom: &[u32], top: &[u32], op: OpId, alloc: Alloc<'_>) -> Result<(), PolyError> {
        let bot = FaceMeta { lineage: self.alloc_lineage(), tag: FaceTag::BOTTOM, op, mat: MatId(0) };
        let upper = FaceMeta { lineage: self.alloc_lineage(), tag: FaceTag::TOP, op, mat: MatId(0) };
        let first = self.add_face(bottom, bot, alloc);
        let second = self.add_face(top, upper, alloc);
        first?;
        second?;
        Ok(())
    }

    fn add_regular_ring(&mut self, radius: f64, z: f64, sides: u32, alloc: Alloc<'_>) -> Result<(), PolyError> {
        let tau = 2.0 * core::f64::consts::PI;
        for i in 0..sides {
            let ang = tau * f64::from(i) / f64::from(sides);
            self.add_vertex([radius * cos(ang), radius * sin(ang), z], alloc)?;
        }
        Ok(())
    }

    fn add_regular_walls(&mut self, sides: u32, apex: Option<u32>, op: OpId, alloc: Alloc<'_>) -> Result<(), PolyError> {
        for k in 0..sides {
            let next = (k + 1) % sides;
            let meta = FaceMeta { lineage: self.alloc_lineage(), tag: FaceTag::SIDE, op, mat: MatId(0) };
            match apex {
                Some(tip) => self.add_face(&[k, next, tip], meta, alloc)?,
                None => self.add_face(&[k, next, sides + next, sides + k], meta, alloc)?,
            };
        }
        Ok(())
    }
}

/// Creates a regular `sides`-sided prism centered at the origin with circumradius `radius`
/// and total height `height` (`sides >= 3`). Top and bottom are true `sides`-gons.
pub fn prism_poly(radius: Length, height: Length, sides: u32, alloc: Alloc<'_>) -> Result<PolyMesh, PolyError> {
    if !radius.is_positive() || !height.is_positive() || sides < 3 || idx(sides) > MAX_RING_VERTICES {
        return Err(PolyError::InvalidParameter);
    }
    let r = radius.as_m();
    let hz = height.as_m() * 0.5;
    let mut mesh = PolyMesh::new();
    let op = mesh.alloc_op();
    with alloc = alloc {
        let mut bottom = CompactVec::new();
        let mut top = CompactVec::new();
        let result = (|| -> Result<(), PolyError> {
            mesh.add_regular_ring(r, -hz, sides, alloc)?;
            mesh.add_regular_ring(r, hz, sides, alloc)?;
            bottom.try_reserve_exact(idx(sides))?;
            top.try_reserve_exact(idx(sides))?;
            for k in 0..sides {
                push_cap(&mut bottom, sides - 1 - k)?;
                push_cap(&mut top, sides + k)?;
            }
            mesh.add_caps(bottom.as_slice(), top.as_slice(), op, alloc)
        })();
        bottom.free();
        top.free();
        if let Err(e) = result.and_then(|()| mesh.add_regular_walls(sides, None, op, alloc)) {
            mesh.free(alloc);
            return Err(e);
        }
    }
    Ok(mesh)
}

/// Creates a cylinder centered at the origin with `radius`, `height`, and `segments >= 3`.
#[inline]
pub fn cylinder_poly(radius: Length, height: Length, segments: u32, alloc: Alloc<'_>) -> Result<PolyMesh, PolyError> {
    prism_poly(radius, height, segments, alloc)
}

/// Creates a cone (`top_radius == Length::ZERO`) or frustum (`top_radius > 0`) centered in Z
/// over `[-height/2, +height/2]` with `segments >= 3`.
pub fn cone_poly(
    bottom_radius: Length,
    top_radius: Length,
    height: Length,
    segments: u32,
    alloc: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    if !bottom_radius.is_positive() || top_radius.as_nm() < 0 || !height.is_positive() || segments < 3 {
        return Err(PolyError::InvalidParameter);
    }
    if idx(segments) > MAX_RING_VERTICES {
        return Err(PolyError::InvalidParameter);
    }
    let rb = bottom_radius.as_m();
    let rt = top_radius.as_m();
    let hz = height.as_m() * 0.5;
    let mut mesh = PolyMesh::new();
    let op = mesh.alloc_op();

    // Finish each cap before allocating the next ring.
    let mut add_cap = |radius, z, tag| -> Result<(), PolyError> {
        mesh.add_regular_ring(radius, z, segments, alloc)?;
        with alloc = alloc {
            let mut ring = CompactVec::try_with_capacity(idx(segments))?;
            for k in 0..segments {
                let id = if tag == FaceTag::BOTTOM { segments - 1 - k } else { segments + k };
                if let Err(e) = push_cap(&mut ring, id) {
                    ring.free();
                    return Err(PolyError::Alloc(e));
                }
            }
            let meta = FaceMeta { lineage: mesh.alloc_lineage(), tag, op, mat: MatId(0) };
            let result = mesh.add_face(ring.as_slice(), meta, alloc);
            ring.free();
            result?;
        }
        Ok(())
    };
    let pointed = top_radius.as_nm() == 0;
    let caps = add_cap(rb, -hz, FaceTag::BOTTOM).and_then(|()| {
        if pointed { Ok(()) } else { add_cap(rt, hz, FaceTag::TOP) }
    });
    let result = caps.and_then(|()| {
        let apex = if pointed { Some(mesh.add_vertex([0.0, 0.0, hz], alloc)?) } else { None };
        mesh.add_regular_walls(segments, apex, op, alloc)
    });
    if let Err(e) = result {
        mesh.free(alloc);
        return Err(e);
    }
    Ok(mesh)
}

/// Extrudes a 2D simple polygon `outer` with zero or more interior `holes` along Z over
/// `[0.0, height]` into a watertight manifold [`PolyMesh`].
///
/// Winding of `outer` (normalized to CCW) and each hole (normalized to CW) is handled
/// automatically. When `holes` is empty, top and bottom caps are preserved as true n-gons;
/// when `holes` is non-empty, Eberly's mutually-visible hole bridging triangulates the caps
/// into exact watertight manifold triangles with quad side walls on outer and hole loops.
pub fn extrude_polygon_2d(
    outer: &[[f64; 2]],
    holes: &[&[[f64; 2]]],
    height: Length,
    alloc: Alloc<'_>,
) -> Result<PolyMesh, PolyError> {
    if !height.is_positive() {
        return Err(PolyError::InvalidParameter);
    }
    let (total_pts, cap_triangles) = crate::vec3::polygon_size(outer.len(), holes)?;
    let outer_area2 = signed_area2(outer);
    if outer_area2 == 0.0 || !outer_area2.is_finite() {
        return Err(PolyError::DegenerateFace);
    }
    let outer_ccw = outer_area2 > 0.0;
    let h = height.as_m();

    let mut mesh = PolyMesh::new();
    let op = mesh.alloc_op();

    with alloc = alloc {
        // Collect normalized 2D points + bottom/top mesh vertex indices.
        let outer_len = outer.len();
        let mut all_pts2 = CompactVec::new();
        let mut bot_ids = CompactVec::new();
        let mut top_ids = CompactVec::new();
        let mut hole_ranges = CompactVec::new();
        let mut local_tris = CompactVec::new();

        let prepared = (|| -> Result<(), PolyError> {
            all_pts2.try_reserve_exact(total_pts)?;
            bot_ids.try_reserve_exact(total_pts)?;
            top_ids.try_reserve_exact(total_pts)?;

            // Outer CCW and holes CW give the same outward quad winding on every wall.
            let mut append_loop = |points: &[[f64; 2]], forward: bool| -> Result<(), PolyError> {
                let mut remaining = points.iter();
                while let Some(&[x, y]) = if forward { remaining.next() } else { remaining.next_back() } {
                    let vb = mesh.add_vertex([x, y, 0.0], alloc)?;
                    let vt = mesh.add_vertex([x, y, h], alloc)?;
                    push_cap(&mut all_pts2, [x, y])?;
                    push_cap(&mut bot_ids, vb)?;
                    push_cap(&mut top_ids, vt)?;
                }
                Ok(())
            };
            append_loop(outer, outer_ccw)?;
            hole_ranges.try_reserve_exact(holes.len())?;
            let mut start = outer_len;
            for hole in holes {
                let area = signed_area2(hole);
                if area == 0.0 || !area.is_finite() {
                    return Err(PolyError::DegenerateFace);
                }
                append_loop(hole, area < 0.0)?;
                push_cap(&mut hole_ranges, (start, hole.len()))?;
                start += hole.len();
            }

            for (start, len) in core::iter::once((0, outer_len)).chain(hole_ranges.as_slice().iter().copied()) {
                for i in 0..len {
                    let cur = start + i;
                    let next = start + (i + 1) % len;
                    let quad = [
                        item(bot_ids.as_slice(), cur)?,
                        item(bot_ids.as_slice(), next)?,
                        item(top_ids.as_slice(), next)?,
                        item(top_ids.as_slice(), cur)?,
                    ];
                    let meta = FaceMeta { lineage: mesh.alloc_lineage(), tag: FaceTag::SIDE, op, mat: MatId(0) };
                    mesh.add_face(&quad, meta, alloc)?;
                }
            }

            if holes.is_empty() {
                let mut bot_face = CompactVec::try_with_capacity(outer_len)?;
                for &id in bot_ids.as_slice().iter().rev() {
                    if let Err(e) = push_cap(&mut bot_face, id) {
                        bot_face.free();
                        return Err(PolyError::Alloc(e));
                    }
                }
                let result = mesh.add_caps(bot_face.as_slice(), top_ids.as_slice(), op, alloc);
                bot_face.free();
                return result;
            }

            // Use local point IDs to mirror one triangulation across both caps.
            let mut local_indices = CompactVec::try_with_capacity(total_pts)?;
            for k in 0..total_pts {
                if let Err(e) = push_cap(&mut local_indices, k) {
                    local_indices.free();
                    return Err(PolyError::Alloc(e));
                }
            }
            let indices = local_indices.as_slice();
            let mut hole_slices = CompactVec::new();
            let mut self_u32 = CompactVec::new();
            let result = (|| -> Result<(), PolyError> {
                hole_slices.try_reserve_exact(holes.len())?;
                for &(start, len) in hole_ranges.as_slice() {
                    let ring = indices.get(start..start + len).ok_or(PolyError::InvalidVertexIndex)?;
                    push_cap(&mut hole_slices, ring)?;
                }
                local_tris.try_reserve_exact(cap_triangles)?;
                self_u32.try_reserve_exact(total_pts)?;
                for i in 0..total_pts {
                    push_cap(&mut self_u32, u32_len(i))?;
                }
                triangulate_polygon_with_holes(
                    all_pts2.as_slice(),
                    indices.get(..outer_len).ok_or(PolyError::InvalidVertexIndex)?,
                    hole_slices.as_slice(),
                    self_u32.as_slice(),
                    &mut local_tris,
                    alloc,
                )?;
                Ok(())
            })();
            self_u32.free();
            hole_slices.free();
            local_indices.free();
            result
        })();
        hole_ranges.free();
        all_pts2.free();

        let result = prepared.and_then(|()| {
            if !holes.is_empty() {
                let top = FaceMeta { lineage: mesh.alloc_lineage(), tag: FaceTag::TOP, op, mat: MatId(0) };
                let bot = FaceMeta { lineage: mesh.alloc_lineage(), tag: FaceTag::BOTTOM, op, mat: MatId(0) };
                let tri = |ids: &[u32], a, b, c| -> Result<[u32; 3], PolyError> {
                    Ok([item(ids, idx(a))?, item(ids, idx(b))?, item(ids, idx(c))?])
                };
                for &[a, b, c] in local_tris.as_slice() {
                    mesh.add_face(&tri(top_ids.as_slice(), a, b, c)?, top, alloc)?;
                    mesh.add_face(&tri(bot_ids.as_slice(), a, c, b)?, bot, alloc)?;
                }
            }
            Ok(())
        });
        local_tris.free();
        bot_ids.free();
        top_ids.free();
        if let Err(e) = result {
            mesh.free(alloc);
            return Err(e);
        }
    }
    Ok(mesh)
}
