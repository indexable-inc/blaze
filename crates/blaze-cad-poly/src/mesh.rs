//! `f64` N-Gon [`PolyMesh`] with persistent topological lineage, on-demand deterministic
//! half-edge/edge adjacency ([`EdgeAdjacency`]), exact topological & geometric invariants
//! ([`PolyInvariants`]), lossless triangulation into [`blaze_cad_mesh::Soup`] / [`Verified`],
//! and exact-plane polyhedral primitives (`box_poly`, `cylinder_poly`, `cone_poly`,
//! `prism_poly`, `extrude_polygon_2d`).

#![blaze::sans_io]

use blaze_blake3::Hasher;
use blaze_cad_mesh::{
    CheckOpts, Defect, MaterialRole, Mesh, MeshLimits, PartId, Proof, Soup, Twins, WeldOpts, Welded, check,
    geom::narrow, weld,
};
use blaze_int::idx;
use blaze_math::{acos, cos, sin};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, AllocFailure, DropWith};
use blaze_units::{Area, Length, Volume};

use crate::PolyError;
use crate::vec3::{
    add, cross, dot, is_finite_p3, len, u32_len, plus_zero, plus_zero_p3, polygon_centroid, polygon_normal, push_cap,
    signed_area2, sub, triangulate_face_3d, triangulate_polygon_with_holes,
};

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

    /// Edge record at index `e`.
    #[inline]
    pub fn edge(&self, e: u32) -> PolyEdge {
        self.edges[idx(e)]
    }

    /// All half-edges incident to undirected edge `e`.
    #[inline]
    pub fn edge_halves(&self, e: u32) -> &[HalfEdge] {
        let edge = self.edges[idx(e)];
        let start = idx(edge.half_start);
        let end = start + idx(edge.half_count);
        &self.halves.as_slice()[start..end]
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
        self.edges[idx(e)].half_count == 1
    }

    /// Dihedral angle (radians, in `[0, pi]`) between the outward unit normals of the two
    /// faces incident to a manifold edge `e`. Returns `None` if `e` is not manifold (`half_count != 2`)
    /// or either face has degenerate normal.
    pub fn dihedral_angle_rad(&self, mesh: &PolyMesh, e: u32) -> Option<f64> {
        let hs = self.edge_halves(e);
        if hs.len() != 2 {
            return None;
        }
        let n0 = mesh.face_normal(hs[0].face)?;
        let n1 = mesh.face_normal(hs[1].face)?;
        let d = dot(n0, n1);
        let clamped = if d < -1.0 {
            -1.0
        } else if d > 1.0 {
            1.0
        } else {
            d
        };
        Some(acos(clamped))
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
    /// Exact polyhedral volume as a typed [`Volume`].
    #[inline]
    pub fn volume(&self) -> Volume {
        Volume::m3(self.signed_volume)
    }

    /// Exact surface area as a typed [`Area`].
    #[inline]
    pub fn area(&self) -> Area {
        Area::m2(self.surface_area)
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

    #[inline]
    pub fn vertex(&self, v: u32) -> [f64; 3] {
        self.vertices[idx(v)]
    }

    #[inline]
    pub fn face_vertices(&self, f: u32) -> &[u32] {
        let fi = idx(f);
        let start = if fi == 0 { 0 } else { idx(self.face_ends[fi - 1]) };
        let end = idx(self.face_ends[fi]);
        &self.face_verts.as_slice()[start..end]
    }

    #[inline]
    pub fn face_meta(&self, f: u32) -> FaceMeta {
        self.face_meta[idx(f)]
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
        let vcount = self.vertex_count();
        for &v in verts {
            if v >= vcount {
                return Err(PolyError::InvalidVertexIndex);
            }
        }
        let fid = u32_len(self.face_ends.len());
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
                let _ = self.face_ends.pop();
                self.face_verts.truncate(old_len);
                return Err(PolyError::Alloc(e));
            }
        }
        Ok(fid)
    }

    /// Unit outward normal of face `f` via Newell's method.
    #[inline]
    pub fn face_normal(&self, f: u32) -> Option<[f64; 3]> {
        polygon_normal(self.vertices.as_slice(), self.face_vertices(f))
    }

    /// Centroid of face `f`.
    #[inline]
    pub fn face_centroid(&self, f: u32) -> [f64; 3] {
        polygon_centroid(self.vertices.as_slice(), self.face_vertices(f))
    }

    /// Axis-aligned bounding box `(min, max)` of all vertices, or `None` if empty.
    pub fn aabb(&self) -> Option<([f64; 3], [f64; 3])> {
        let verts = self.vertices.as_slice();
        if verts.is_empty() {
            return None;
        }
        let mut lo = verts[0];
        let mut hi = verts[0];
        let mut i = 1usize;
        while i < verts.len() {
            let p = verts[i];
            let mut a = 0usize;
            while a < 3 {
                if p[a] < lo[a] {
                    lo[a] = p[a];
                }
                if p[a] > hi[a] {
                    hi[a] = p[a];
                }
                a += 1;
            }
            i += 1;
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
            *p = plus_zero_p3(add(*p, delta));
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
            let fc = self.face_count();
            let mut f = 0u32;
            while f < fc {
                let fv = self.face_vertices(f);
                let n = fv.len();
                let mut slot = 0usize;
                while slot < n {
                    let a = fv[slot];
                    let b = fv[(slot + 1) % n];
                    if a != b {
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
                    slot += 1;
                }
                f += 1;
            }

            halves.sort_unstable_by(|a, b| {
                let (alo, ahi) = if a.origin < a.target { (a.origin, a.target) } else { (a.target, a.origin) };
                let (blo, bhi) = if b.origin < b.target { (b.origin, b.target) } else { (b.target, b.origin) };
                alo.cmp(&blo)
                    .then_with(|| ahi.cmp(&bhi))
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

            let hlen = halves.len();
            let mut start = 0usize;
            while start < hlen {
                let first = halves[start];
                let (lo, hi) = if first.origin < first.target {
                    (first.origin, first.target)
                } else {
                    (first.target, first.origin)
                };
                let mut end = start + 1;
                while end < hlen {
                    let cur = halves[end];
                    let (clo, chi) = if cur.origin < cur.target {
                        (cur.origin, cur.target)
                    } else {
                        (cur.target, cur.origin)
                    };
                    if clo == lo && chi == hi {
                        end += 1;
                    } else {
                        break;
                    }
                }
                let edge_id = u32_len(edges.len());
                let mut k = start;
                while k < end {
                    halves.as_mut_slice()[k].edge = edge_id;
                    k += 1;
                }
                let pe = PolyEdge {
                    v0: lo,
                    v1: hi,
                    half_start: u32_len(start),
                    half_count: u32_len(end - start),
                };
                if let Err(e) = push_cap(&mut edges, pe) {
                    edges.free();
                    halves.free();
                    return Err(PolyError::Alloc(e));
                }
                start = end;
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
        let vc = self.vertex_count();
        let fc = self.face_count();
        let ec = adj.edge_count();

        let mut boundary_edges = 0u32;
        let mut non_manifold_edges = 0u32;
        let mut inconsistent_edges = 0u32;

        let mut e = 0u32;
        while e < ec {
            let hs = adj.edge_halves(e);
            if hs.len() == 1 {
                boundary_edges += 1;
            } else if hs.len() == 2 {
                if hs[0].forward == hs[1].forward {
                    inconsistent_edges += 1;
                }
            } else {
                non_manifold_edges += 1;
            }
            e += 1;
        }

        with alloc = scratch {
            // Count used vertices & check vertex-fan manifoldness.
            let mut v_used: CompactVec<u8> = CompactVec::try_with_capacity(idx(vc))?;
            let mut vi = 0u32;
            while vi < vc {
                if let Err(err) = push_cap(&mut v_used, 0u8) {
                    v_used.free();
                    return Err(PolyError::Alloc(err));
                }
                vi += 1;
            }

            // Build vertex -> incident face-corner counts and check connected components over faces.
            let mut parent: CompactVec<u32> = match CompactVec::try_with_capacity(idx(fc)) {
                Ok(v) => v,
                Err(err) => {
                    v_used.free();
                    return Err(PolyError::Alloc(err));
                }
            };
            let mut fi = 0u32;
            while fi < fc {
                if let Err(err) = push_cap(&mut parent, fi) {
                    parent.free();
                    v_used.free();
                    return Err(PolyError::Alloc(err));
                }
                for &v in self.face_vertices(fi) {
                    v_used.as_mut_slice()[idx(v)] = 1;
                }
                fi += 1;
            }

            // Union faces sharing an edge (iterative path compression).
            let mut ei = 0u32;
            while ei < ec {
                let hs = adj.edge_halves(ei);
                if hs.len() >= 2 {
                    let f0 = hs[0].face;
                    let mut k = 1usize;
                    while k < hs.len() {
                        let fk = hs[k].face;
                        let r0 = dsu_find(parent.as_mut_slice(), f0);
                        let rk = dsu_find(parent.as_mut_slice(), fk);
                        if r0 != rk {
                            if r0 < rk {
                                parent.as_mut_slice()[idx(rk)] = r0;
                            } else {
                                parent.as_mut_slice()[idx(r0)] = rk;
                            }
                        }
                        k += 1;
                    }
                }
                ei += 1;
            }

            let mut connected_components = 0u32;
            let mut fi = 0u32;
            while fi < fc {
                if dsu_find(parent.as_mut_slice(), fi) == fi {
                    connected_components += 1;
                }
                fi += 1;
            }
            parent.free();

            let mut used_vertex_count = 0u32;
            for &u in v_used.as_slice() {
                if u != 0 {
                    used_vertex_count += 1;
                }
            }
            v_used.free();

            // Check manifold vertices: for each vertex, group its incident faces by shared
            // edges incident to that vertex. A manifold vertex has exactly 1 face fan!
            let mut non_manifold_vertices = 0u32;
            if boundary_edges == 0 && non_manifold_edges == 0 && inconsistent_edges == 0 && fc > 0 {
                // Build sorted list of (vertex, face, next_edge, prev_edge) corners.
                let mut corners: CompactVec<(u32, u32, u32, u32)> =
                    CompactVec::try_with_capacity(self.face_verts.len())?;
                let mut f = 0u32;
                while f < fc {
                    let fv = self.face_vertices(f);
                    let n = fv.len();
                    let mut slot = 0usize;
                    while slot < n {
                        let v_prev = fv[if slot == 0 { n - 1 } else { slot - 1 }];
                        let v_cur = fv[slot];
                        let v_next = fv[(slot + 1) % n];
                        let e_prev = match adj.find_edge(v_prev, v_cur) {
                            Some(id) => id,
                            None => 0,
                        };
                        let e_next = match adj.find_edge(v_cur, v_next) {
                            Some(id) => id,
                            None => 0,
                        };
                        if let Err(err) = push_cap(&mut corners, (v_cur, f, e_prev, e_next)) {
                            corners.free();
                            return Err(PolyError::Alloc(err));
                        }
                        slot += 1;
                    }
                    f += 1;
                }
                corners.sort_unstable();

                let clen = corners.len();
                let mut start = 0usize;
                while start < clen {
                    let v = corners[start].0;
                    let mut end = start + 1;
                    while end < clen && corners[end].0 == v {
                        end += 1;
                    }
                    // Walk one fan cycle starting at `start`: next corner shares `e_next` as its `e_prev`
                    // (or `e_next` with opposite orientation).
                    let deg = end - start;
                    let mut visited = 0usize;
                    let mut cur = start;
                    let mut prev_edge = corners[start].2;
                    let mut steps = 0usize;
                    while steps < deg {
                        visited += 1;
                        let out_edge = if corners[cur].2 == prev_edge {
                            corners[cur].3
                        } else {
                            corners[cur].2
                        };
                        let mut next_idx: Option<usize> = None;
                        let mut k = start;
                        while k < end {
                            if k != cur && (corners[k].2 == out_edge || corners[k].3 == out_edge) {
                                next_idx = Some(k);
                                break;
                            }
                            k += 1;
                        }
                        match next_idx {
                            Some(nk) => {
                                if nk == start {
                                    break;
                                }
                                prev_edge = out_edge;
                                cur = nk;
                            }
                            None => break,
                        }
                        steps += 1;
                    }
                    if visited != deg {
                        non_manifold_vertices += 1;
                    }
                    start = end;
                }
                corners.free();
            }

            // Triangulate every face to compute exact signed volume and surface area.
            let mut tris: CompactVec<[u32; 3]> = CompactVec::try_with_capacity(idx(fc) * 2)?;
            let mut f = 0u32;
            while f < fc {
                if let Err(err) = triangulate_face_3d(self.vertices.as_slice(), self.face_vertices(f), &mut tris, scratch)
                {
                    tris.free();
                    return Err(PolyError::Alloc(err));
                }
                f += 1;
            }

            let mut signed_vol6 = 0.0;
            let mut area2 = 0.0;
            let verts = self.vertices.as_slice();
            for &tri in tris.as_slice() {
                let a = verts[idx(tri[0])];
                let b = verts[idx(tri[1])];
                let c = verts[idx(tri[2])];
                signed_vol6 += dot(a, cross(b, c));
                area2 += len(cross(sub(b, a), sub(c, a)));
            }
            let triangle_count = u32_len(tris.len());
            tris.free();

            let is_watertight = fc > 0 && boundary_edges == 0 && non_manifold_edges == 0 && inconsistent_edges == 0;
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
        with alloc = alloc {
            let mut corners: CompactVec<[[f32; 3]; 3]> = CompactVec::try_with_capacity(idx(fc) * 2)?;
            let mut parts: CompactVec<PartId> = match CompactVec::try_with_capacity(idx(fc) * 2) {
                Ok(v) => v,
                Err(e) => {
                    corners.free();
                    return Err(PolyError::Alloc(e));
                }
            };
            let mut roles: CompactVec<MaterialRole> = match CompactVec::try_with_capacity(idx(fc) * 2) {
                Ok(v) => v,
                Err(e) => {
                    corners.free();
                    parts.free();
                    return Err(PolyError::Alloc(e));
                }
            };

            let mut f = 0u32;
            while f < fc {
                let meta = self.face_meta(f);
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
                    return Err(PolyError::Alloc(e));
                }
                for &t in f_tris.as_slice() {
                    let tri_f32 = [
                        narrow(self.vertex(t[0])),
                        narrow(self.vertex(t[1])),
                        narrow(self.vertex(t[2])),
                    ];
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
                f += 1;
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
fn dsu_find(parent: &mut [u32], mut x: u32) -> u32 {
    while parent[idx(x)] != x {
        let p = parent[idx(x)];
        let gp = parent[idx(p)];
        parent[idx(x)] = gp;
        x = gp;
    }
    x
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

/// Creates a regular `sides`-sided prism centered at the origin with circumradius `radius`
/// and total height `height` (`sides >= 3`). Top and bottom are true `sides`-gons.
pub fn prism_poly(radius: Length, height: Length, sides: u32, alloc: Alloc<'_>) -> Result<PolyMesh, PolyError> {
    if !radius.is_positive() || !height.is_positive() || sides < 3 {
        return Err(PolyError::InvalidParameter);
    }
    let r = radius.as_m();
    let hz = height.as_m() * 0.5;
    let tau = 2.0 * core::f64::consts::PI;

    let mut mesh = PolyMesh::new();
    let op = mesh.alloc_op();

    let mut i = 0u32;
    while i < sides {
        let ang = tau * f64::from(i) / f64::from(sides);
        let x = r * cos(ang);
        let y = r * sin(ang);
        if let Err(e) = mesh.add_vertex([x, y, -hz], alloc) {
            mesh.free(alloc);
            return Err(e);
        }
        i += 1;
    }
    let mut i = 0u32;
    while i < sides {
        let ang = tau * f64::from(i) / f64::from(sides);
        let x = r * cos(ang);
        let y = r * sin(ang);
        if let Err(e) = mesh.add_vertex([x, y, hz], alloc) {
            mesh.free(alloc);
            return Err(e);
        }
        i += 1;
    }

    with alloc = alloc {
        let mut bot_ring: CompactVec<u32> = match CompactVec::try_with_capacity(idx(sides)) {
            Ok(v) => v,
            Err(e) => {
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };
        let mut top_ring: CompactVec<u32> = match CompactVec::try_with_capacity(idx(sides)) {
            Ok(v) => v,
            Err(e) => {
                bot_ring.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };

        let mut k = 0u32;
        while k < sides {
            let rev = sides - 1 - k;
            if let Err(e) = push_cap(&mut bot_ring, rev) {
                bot_ring.free();
                top_ring.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
            if let Err(e) = push_cap(&mut top_ring, sides + k) {
                bot_ring.free();
                top_ring.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
            k += 1;
        }

        let bot_lin = mesh.alloc_lineage();
        let top_lin = mesh.alloc_lineage();
        let res_bot = mesh.add_face(
            bot_ring.as_slice(),
            FaceMeta {
                lineage: bot_lin,
                tag: FaceTag::BOTTOM,
                op,
                mat: MatId(0),
            },
            alloc,
        );
        let res_top = mesh.add_face(
            top_ring.as_slice(),
            FaceMeta {
                lineage: top_lin,
                tag: FaceTag::TOP,
                op,
                mat: MatId(0),
            },
            alloc,
        );
        bot_ring.free();
        top_ring.free();
        if let Err(e) = res_bot {
            mesh.free(alloc);
            return Err(e);
        }
        if let Err(e) = res_top {
            mesh.free(alloc);
            return Err(e);
        }
    }

    let mut k = 0u32;
    while k < sides {
        let next = (k + 1) % sides;
        let lin = mesh.alloc_lineage();
        let quad = [k, next, sides + next, sides + k];
        if let Err(e) = mesh.add_face(
            &quad,
            FaceMeta {
                lineage: lin,
                tag: FaceTag::SIDE,
                op,
                mat: MatId(0),
            },
            alloc,
        ) {
            mesh.free(alloc);
            return Err(e);
        }
        k += 1;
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
    let rb = bottom_radius.as_m();
    let rt = top_radius.as_m();
    let hz = height.as_m() * 0.5;
    let tau = 2.0 * core::f64::consts::PI;

    let mut mesh = PolyMesh::new();
    let op = mesh.alloc_op();

    let mut i = 0u32;
    while i < segments {
        let ang = tau * f64::from(i) / f64::from(segments);
        let x = rb * cos(ang);
        let y = rb * sin(ang);
        if let Err(e) = mesh.add_vertex([x, y, -hz], alloc) {
            mesh.free(alloc);
            return Err(e);
        }
        i += 1;
    }

    // Bottom cap (CW when viewed from +Z => outward normal -Z).
    with alloc = alloc {
        let mut bot_ring: CompactVec<u32> = match CompactVec::try_with_capacity(idx(segments)) {
            Ok(v) => v,
            Err(e) => {
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };
        let mut k = 0u32;
        while k < segments {
            if let Err(e) = push_cap(&mut bot_ring, segments - 1 - k) {
                bot_ring.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
            k += 1;
        }
        let lin = mesh.alloc_lineage();
        let res = mesh.add_face(
            bot_ring.as_slice(),
            FaceMeta {
                lineage: lin,
                tag: FaceTag::BOTTOM,
                op,
                mat: MatId(0),
            },
            alloc,
        );
        bot_ring.free();
        if let Err(e) = res {
            mesh.free(alloc);
            return Err(e);
        }
    }

    if top_radius.as_nm() == 0 {
        // Pointed apex cone.
        let apex = match mesh.add_vertex([0.0, 0.0, hz], alloc) {
            Ok(v) => v,
            Err(e) => {
                mesh.free(alloc);
                return Err(e);
            }
        };
        let mut k = 0u32;
        while k < segments {
            let next = (k + 1) % segments;
            let lin = mesh.alloc_lineage();
            if let Err(e) = mesh.add_face(
                &[k, next, apex],
                FaceMeta {
                    lineage: lin,
                    tag: FaceTag::SIDE,
                    op,
                    mat: MatId(0),
                },
                alloc,
            ) {
                mesh.free(alloc);
                return Err(e);
            }
            k += 1;
        }
    } else {
        // Frustum with top n-gon cap and quad side walls.
        let mut i = 0u32;
        while i < segments {
            let ang = tau * f64::from(i) / f64::from(segments);
            let x = rt * cos(ang);
            let y = rt * sin(ang);
            if let Err(e) = mesh.add_vertex([x, y, hz], alloc) {
                mesh.free(alloc);
                return Err(e);
            }
            i += 1;
        }
        with alloc = alloc {
            let mut top_ring: CompactVec<u32> = match CompactVec::try_with_capacity(idx(segments)) {
                Ok(v) => v,
                Err(e) => {
                    mesh.free(alloc);
                    return Err(PolyError::Alloc(e));
                }
            };
            let mut k = 0u32;
            while k < segments {
                if let Err(e) = push_cap(&mut top_ring, segments + k) {
                    top_ring.free();
                    mesh.free(alloc);
                    return Err(PolyError::Alloc(e));
                }
                k += 1;
            }
            let lin = mesh.alloc_lineage();
            let res = mesh.add_face(
                top_ring.as_slice(),
                FaceMeta {
                    lineage: lin,
                    tag: FaceTag::TOP,
                    op,
                    mat: MatId(0),
                },
                alloc,
            );
            top_ring.free();
            if let Err(e) = res {
                mesh.free(alloc);
                return Err(e);
            }
        }
        let mut k = 0u32;
        while k < segments {
            let next = (k + 1) % segments;
            let lin = mesh.alloc_lineage();
            if let Err(e) = mesh.add_face(
                &[k, next, segments + next, segments + k],
                FaceMeta {
                    lineage: lin,
                    tag: FaceTag::SIDE,
                    op,
                    mat: MatId(0),
                },
                alloc,
            ) {
                mesh.free(alloc);
                return Err(e);
            }
            k += 1;
        }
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
    if outer.len() < 3 || !height.is_positive() {
        return Err(PolyError::InvalidParameter);
    }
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
        let mut total_pts = outer.len();
        for hole in holes {
            if hole.len() < 3 {
                mesh.free(alloc);
                return Err(PolyError::InvalidParameter);
            }
            total_pts += hole.len();
        }

        let mut all_pts2: CompactVec<[f64; 2]> = match CompactVec::try_with_capacity(total_pts) {
            Ok(v) => v,
            Err(e) => {
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };
        let mut bot_ids: CompactVec<u32> = match CompactVec::try_with_capacity(total_pts) {
            Ok(v) => v,
            Err(e) => {
                all_pts2.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };
        let mut top_ids: CompactVec<u32> = match CompactVec::try_with_capacity(total_pts) {
            Ok(v) => v,
            Err(e) => {
                all_pts2.free();
                bot_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };

        // Add outer loop vertices in CCW order.
        let outer_start = 0usize;
        let outer_len = outer.len();
        let mut i = 0usize;
        while i < outer_len {
            let p = if outer_ccw { outer[i] } else { outer[outer_len - 1 - i] };
            let vb = match mesh.add_vertex([p[0], p[1], 0.0], alloc) {
                Ok(v) => v,
                Err(e) => {
                    all_pts2.free();
                    bot_ids.free();
                    top_ids.free();
                    mesh.free(alloc);
                    return Err(e);
                }
            };
            let vt = match mesh.add_vertex([p[0], p[1], h], alloc) {
                Ok(v) => v,
                Err(e) => {
                    all_pts2.free();
                    bot_ids.free();
                    top_ids.free();
                    mesh.free(alloc);
                    return Err(e);
                }
            };
            if let Err(e) = push_cap(&mut all_pts2, p)
                .and_then(|()| push_cap(&mut bot_ids, vb))
                .and_then(|()| push_cap(&mut top_ids, vt))
            {
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
            i += 1;
        }

        // Track hole loop index ranges in `all_pts2`.
        let mut hole_ranges: CompactVec<(usize, usize)> = match CompactVec::try_with_capacity(holes.len()) {
            Ok(v) => v,
            Err(e) => {
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };

        let mut hi = 0usize;
        while hi < holes.len() {
            let hole = holes[hi];
            let h_area2 = signed_area2(hole);
            if h_area2 == 0.0 || !h_area2.is_finite() {
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::DegenerateFace);
            }
            // Holes must be CW (`h_area2 < 0`).
            let hole_cw = h_area2 < 0.0;
            let start = all_pts2.len();
            let hlen = hole.len();
            let mut k = 0usize;
            while k < hlen {
                let p = if hole_cw { hole[k] } else { hole[hlen - 1 - k] };
                let vb = match mesh.add_vertex([p[0], p[1], 0.0], alloc) {
                    Ok(v) => v,
                    Err(e) => {
                        hole_ranges.free();
                        all_pts2.free();
                        bot_ids.free();
                        top_ids.free();
                        mesh.free(alloc);
                        return Err(e);
                    }
                };
                let vt = match mesh.add_vertex([p[0], p[1], h], alloc) {
                    Ok(v) => v,
                    Err(e) => {
                        hole_ranges.free();
                        all_pts2.free();
                        bot_ids.free();
                        top_ids.free();
                        mesh.free(alloc);
                        return Err(e);
                    }
                };
                if let Err(e) = push_cap(&mut all_pts2, p)
                    .and_then(|()| push_cap(&mut bot_ids, vb))
                    .and_then(|()| push_cap(&mut top_ids, vt))
                {
                    hole_ranges.free();
                    all_pts2.free();
                    bot_ids.free();
                    top_ids.free();
                    mesh.free(alloc);
                    return Err(PolyError::Alloc(e));
                }
                k += 1;
            }
            if let Err(e) = push_cap(&mut hole_ranges, (start, hlen)) {
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
            hi += 1;
        }

        // Emit outer side walls (CCW outer -> outward normal points right of outer edge).
        let mut i = 0usize;
        while i < outer_len {
            let next = (i + 1) % outer_len;
            let quad = [
                bot_ids[outer_start + i],
                bot_ids[outer_start + next],
                top_ids[outer_start + next],
                top_ids[outer_start + i],
            ];
            let lin = mesh.alloc_lineage();
            if let Err(e) = mesh.add_face(
                &quad,
                FaceMeta {
                    lineage: lin,
                    tag: FaceTag::SIDE,
                    op,
                    mat: MatId(0),
                },
                alloc,
            ) {
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(e);
            }
            i += 1;
        }

        // Emit hole side walls (CW hole -> outward normal points into the hole!).
        for &(start, hlen) in hole_ranges.as_slice() {
            let mut k = 0usize;
            while k < hlen {
                let next = (k + 1) % hlen;
                let quad = [
                    bot_ids[start + k],
                    bot_ids[start + next],
                    top_ids[start + next],
                    top_ids[start + k],
                ];
                let lin = mesh.alloc_lineage();
                if let Err(e) = mesh.add_face(
                    &quad,
                    FaceMeta {
                        lineage: lin,
                        tag: FaceTag::SIDE,
                        op,
                        mat: MatId(0),
                    },
                    alloc,
                ) {
                    hole_ranges.free();
                    all_pts2.free();
                    bot_ids.free();
                    top_ids.free();
                    mesh.free(alloc);
                    return Err(e);
                }
                k += 1;
            }
        }

        // Emit top & bottom caps.
        if holes.is_empty() {
            let mut bot_face: CompactVec<u32> = match CompactVec::try_with_capacity(outer_len) {
                Ok(v) => v,
                Err(e) => {
                    hole_ranges.free();
                    all_pts2.free();
                    bot_ids.free();
                    top_ids.free();
                    mesh.free(alloc);
                    return Err(PolyError::Alloc(e));
                }
            };
            let mut k = 0usize;
            while k < outer_len {
                if let Err(e) = push_cap(&mut bot_face, bot_ids[outer_len - 1 - k]) {
                    bot_face.free();
                    hole_ranges.free();
                    all_pts2.free();
                    bot_ids.free();
                    top_ids.free();
                    mesh.free(alloc);
                    return Err(PolyError::Alloc(e));
                }
                k += 1;
            }
            let bot_lin = mesh.alloc_lineage();
            let top_lin = mesh.alloc_lineage();
            let r_bot = mesh.add_face(
                bot_face.as_slice(),
                FaceMeta {
                    lineage: bot_lin,
                    tag: FaceTag::BOTTOM,
                    op,
                    mat: MatId(0),
                },
                alloc,
            );
            let r_top = mesh.add_face(
                &top_ids.as_slice()[0..outer_len],
                FaceMeta {
                    lineage: top_lin,
                    tag: FaceTag::TOP,
                    op,
                    mat: MatId(0),
                },
                alloc,
            );
            bot_face.free();
            hole_ranges.free();
            all_pts2.free();
            bot_ids.free();
            top_ids.free();
            if let Err(e) = r_bot {
                mesh.free(alloc);
                return Err(e);
            }
            if let Err(e) = r_top {
                mesh.free(alloc);
                return Err(e);
            }
            return Ok(mesh);
        }

        // Holes present: triangulate outer + holes via bridge connection for top, and mirror for bottom.
        let mut local_indices: CompactVec<usize> = match CompactVec::try_with_capacity(total_pts) {
            Ok(v) => v,
            Err(e) => {
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };
        let mut k = 0usize;
        while k < total_pts {
            if let Err(e) = push_cap(&mut local_indices, k) {
                local_indices.free();
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
            k += 1;
        }

        let mut hole_slices: CompactVec<&[usize]> = match CompactVec::try_with_capacity(holes.len()) {
            Ok(v) => v,
            Err(e) => {
                local_indices.free();
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };
        let li_slice = local_indices.as_slice();
        for &(start, hlen) in hole_ranges.as_slice() {
            if let Err(e) = push_cap(&mut hole_slices, &li_slice[start..start + hlen]) {
                hole_slices.free();
                local_indices.free();
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        }

        let mut local_tris: CompactVec<[u32; 3]> = match CompactVec::try_with_capacity(total_pts * 2) {
            Ok(v) => v,
            Err(e) => {
                hole_slices.free();
                local_indices.free();
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };

        // Map local indices to themselves as `u32` so we can emit both top & bottom from one triangulation.
        let mut self_u32: CompactVec<u32> = match CompactVec::try_with_capacity(total_pts) {
            Ok(v) => v,
            Err(e) => {
                local_tris.free();
                hole_slices.free();
                local_indices.free();
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
        };
        let mut idx_k = 0usize;
        while idx_k < total_pts {
            if let Err(e) = push_cap(&mut self_u32, u32_len(idx_k)) {
                self_u32.free();
                local_tris.free();
                hole_slices.free();
                local_indices.free();
                hole_ranges.free();
                all_pts2.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(PolyError::Alloc(e));
            }
            idx_k += 1;
        }

        let tri_res = triangulate_polygon_with_holes(
            all_pts2.as_slice(),
            &li_slice[0..outer_len],
            hole_slices.as_slice(),
            self_u32.as_slice(),
            &mut local_tris,
            alloc,
        );
        self_u32.free();
        hole_slices.free();
        local_indices.free();
        hole_ranges.free();
        all_pts2.free();
        if let Err(e) = tri_res {
            local_tris.free();
            bot_ids.free();
            top_ids.free();
            mesh.free(alloc);
            return Err(PolyError::Alloc(e));
        }

        let top_lin = mesh.alloc_lineage();
        let bot_lin = mesh.alloc_lineage();
        for &lt in local_tris.as_slice() {
            let t_top = [top_ids[idx(lt[0])], top_ids[idx(lt[1])], top_ids[idx(lt[2])]];
            let t_bot = [bot_ids[idx(lt[0])], bot_ids[idx(lt[2])], bot_ids[idx(lt[1])]];
            if let Err(e) = mesh.add_face(
                &t_top,
                FaceMeta {
                    lineage: top_lin,
                    tag: FaceTag::TOP,
                    op,
                    mat: MatId(0),
                },
                alloc,
            ) {
                local_tris.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(e);
            }
            if let Err(e) = mesh.add_face(
                &t_bot,
                FaceMeta {
                    lineage: bot_lin,
                    tag: FaceTag::BOTTOM,
                    op,
                    mat: MatId(0),
                },
                alloc,
            ) {
                local_tris.free();
                bot_ids.free();
                top_ids.free();
                mesh.free(alloc);
                return Err(e);
            }
        }

        local_tris.free();
        bot_ids.free();
        top_ids.free();
    }

    Ok(mesh)
}
