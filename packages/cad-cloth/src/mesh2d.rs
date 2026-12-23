//! Deterministic 2D pattern triangulator using curvilinear Coons transfinite interpolation
//! and alternating-diagonal ("Union-Jack") quad splitting.
//!
//! Why alternating-diagonal Coons meshing is ideal for woven garments:
//! 1. **Exact 1-to-1 seam matching**: opposite sides carry identical segment counts matching every
//!    [`SeamSpec`], guaranteeing watertight topological welding with zero T-junctions.
//! 2. **Warp/weft alignment**: grid edges follow the fabric's warp (`v`) and weft (`u`) grainlines.
//! 3. **Zero diagonal bias**: alternating triangle diagonals `(i + j) & 1` eliminate the asymmetric
//!    wrinkle shear bias produced by unidirectional quad splits.
//! 4. **Exact 1:1 flat-pattern UVs**: every vertex carries its exact flat 2D metric pattern coordinate
//!    `rest_uv_m`, so continuum membrane strain and ASTRA's Green-Lagrange wrinkle shader match the
//!    true physical undeformed textile with zero UV distortion.

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::{Vec2, Vec3, round};
use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec};

use crate::pattern::{PanelSpec, PatternIndex, PatternSet, SeamEaseFinding, Side};
use crate::{MAX_ELEMENTS, Scratch, Storage, owned, push, push_in};

/// Errors produced when discretizing a [`PatternSet`] into a simulatable garment mesh.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mesh2DError {
    Alloc(AllocFailure),
    SizeOverflow,
    InvalidTopology,
    InvalidInput { what: &'static str },
    EmptySide { panel: &'static str, side: Side },
    OppositeSideMismatch { panel: &'static str, side_a: Side, segs_a: u32, side_b: Side, segs_b: u32 },
    DuplicatePanel { panel: &'static str },
    InvalidEdge { panel: &'static str, edge: &'static str },
    MissingPanel { name: &'static str },
    MissingEdge { panel: &'static str, edge: &'static str },
    SeamSegmentMismatch { seam: &'static str, segs_a: u32, segs_b: u32 },
}

impl From<AllocFailure> for Mesh2DError {
    #[inline]
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

impl From<core::num::TryFromIntError> for Mesh2DError {
    fn from(_: core::num::TryFromIntError) -> Self {
        Self::SizeOverflow
    }
}

#[inline]
pub(crate) fn at<T: Copy>(column: &[T], i: usize) -> Result<T, Mesh2DError> {
    column.get(i).copied().ok_or(Mesh2DError::InvalidTopology)
}

#[inline]
pub(crate) fn at_mut<T>(column: &mut [T], i: usize) -> Result<&mut T, Mesh2DError> {
    column.get_mut(i).ok_or(Mesh2DError::InvalidTopology)
}

/// Indexing metadata for one discretized panel inside a [`ClothMesh`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PanelSlice {
    pub name: &'static str,
    pub layer: u8,
    pub fabric_idx: usize,
    pub lining_fabric_idx: Option<usize>,
    pub vert_start: u32,
    pub vert_count: u32,
    pub tri_start: u32,
    pub tri_count: u32,
    /// Number of segments along `u` (`Bottom`/`Top`) and `v` (`Left`/`Right`).
    pub nu: u32,
    pub nv: u32,
    pub flip_normal: bool,
}

impl PanelSlice {
    pub(crate) fn valid_grid(&self, n: usize) -> bool {
        if self.nu == 0 || self.nv == 0 {
            return false;
        }
        let Some(width) = self.nu.checked_add(1) else { return false };
        let Some(height) = self.nv.checked_add(1) else { return false };
        width.checked_mul(height) == Some(self.vert_count)
            && self.vert_start.checked_add(self.vert_count).is_some_and(|end| idx(end) <= n)
    }
    /// Out-of-grid or unrepresentable indices use the reserved invalid index `u32::MAX`.
    /// Grid vertex index `(i in 0..=nu, j in 0..=nv)` inside the global [`ClothMesh`] vertex arrays.
    #[inline]
    pub const fn grid_vertex(&self, i: u32, j: u32) -> u32 {
        if i > self.nu || j > self.nv {
            return u32::MAX;
        }
        self.vert_start.saturating_add(j.saturating_mul(self.nu.saturating_add(1))).saturating_add(i)
    }

    /// Global vertex index of the `k`-th vertex along `side`.
    #[inline]
    pub const fn side_vertex(&self, side: Side, k: u32) -> u32 {
        match side {
            Side::Bottom => self.grid_vertex(k, 0),
            Side::Right => self.grid_vertex(self.nu, k),
            Side::Top => self.grid_vertex(k, self.nv),
            Side::Left => self.grid_vertex(0, k),
        }
    }
}

/// One matched vertex pair along a seam joining two panel edges.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SeamPair {
    pub seam_idx: u32,
    pub a: u32,
    pub b: u32,
    pub weld: bool,
}

/// One internal stitch constraint pinning a sub-panel edge vertex `sub_vert` onto a host panel's
/// interior vertex `host_vert` with a small outward offset along the host normal (so real simulated
/// pocket flaps, collar leaves, and belt loops hang & settle dynamically under gravity!).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct InternalStitch {
    pub host_vert: u32,
    pub sub_vert: u32,
    pub normal_offset_m: f64,
}

/// One interior edge between two triangles (for Bridson/Bergou isometric dihedral bending).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct BendingHinge {
    /// Shared edge vertices `(v0, v1)`.
    pub v0: u32,
    pub v1: u32,
    /// Opposite vertices `(v2, v3)` of the two triangles `(v0, v1, v2)` and `(v1, v0, v3)`.
    pub v2: u32,
    pub v3: u32,
    /// Rest dihedral angle in radians (`0.0` for flat sheet, non-zero for folded collars/pleats).
    pub rest_angle: f64,
    /// Effective bending stiffness (`N·m`) for this hinge.
    pub stiffness: f64,
}

/// One elastic edge constraint (waistband, rib cuff, hem drawcord).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct ElasticLink {
    pub a: u32,
    pub b: u32,
    pub rest_len: f64,
}

/// Per-vertex pin/tether constraint.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct VertexPin {
    pub vertex: u32,
    pub target: Vec3,
    pub stiffness: f64,
    pub sewing_only: bool,
}

/// Complete simulatable garment mesh produced from a [`PatternSet`] for one dressing layer (or all
/// layers together).
pub struct ClothMesh<'a>(Storage<'a, ClothColumns>);

impl ClothMesh<'_> {
    pub fn get(&self) -> &ClothColumns {
        &self.0.0
    }
}

impl<'a> ClothMesh<'a> {
    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.0.1
    }

    // Keep the grant and its columns together across simulation and remeshing.
    pub(crate) fn columns_mut(&mut self) -> &mut ClothColumns {
        &mut self.0.0
    }
}

/// Vertex, triangle and constraint columns backed by one mesh allocation grant.
#[blaze::linear]
pub struct ClothColumns {
    pub panels: Vec<PanelSlice>,
    /// Current 3D vertex positions (metres, glTF Y-up).
    pub pos: Vec<Vec3>,
    /// Initial 3D pre-sewing positions (kept for tethers / diagnostics).
    pub init_pos: Vec<Vec3>,
    /// Smooth outward vertex normals (recomputed after simulation).
    pub normals: Vec<Vec3>,
    /// Exact flat 2D metric pattern coordinates `(u, v)` in metres.
    pub rest_uv_m: Vec<Vec2>,
    /// Normalized `(s, t) in [0, 1]^2` panel grid coordinates.
    pub panel_st: Vec<Vec2>,
    /// Which panel owns each vertex.
    pub vert_panel: Vec<u16>,
    /// Per-vertex inverse mass (`0.0` = hard-pinned).
    pub inv_mass: Vec<f64>,
    /// Per-vertex fabric index.
    pub vert_fabric: Vec<u16>,
    /// Canonical representative vertex index after topological seam welding (initially identity).
    pub weld_rep: Vec<u32>,
    /// Whether this vertex lies on a sewn seam (used for flat-felled seam trench relief).
    pub seam_depth_m: Vec<f64>,
    /// Whether this vertex lies on an unsewn open boundary hem/cuff/collar edge.
    pub is_open_border: Vec<bool>,
    /// Triangles indexing into `pos` (CCW viewed from outside).
    pub triangles: Vec<[u32; 3]>,
    /// Per-triangle panel index.
    pub tri_panel: Vec<u16>,
    /// Per-triangle fabric index.
    pub tri_fabric: Vec<u16>,
    /// Precomputed 2D rest-state inverse edge matrices `Dm^{-1}` (`[d00, d01, d10, d11]`) and rest area
    /// for continuum anisotropic StVK/XPBD membrane simulation.
    pub tri_dm_inv: Vec<[f64; 4]>,
    pub tri_rest_area: Vec<f64>,
    /// Matched seam vertex pairs.
    pub seam_pairs: Vec<SeamPair>,
    /// Internal stitch constraints anchoring sub-panels (flaps, folded collar leaves, belt loops)
    /// onto interior `(s, t)` lines of host panels during physics simulation.
    pub internal_stitches: Vec<InternalStitch>,
    /// Interior dihedral bending hinges (built both within panels and across welded seams).
    pub hinges: Vec<BendingHinge>,
    /// Elastic/gather edge constraints.
    pub elastics: Vec<ElasticLink>,
    /// Pinned / tethered vertices.
    pub pins: Vec<VertexPin>,
}

impl DropWith<Alloc<'_>> for ClothColumns {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.panels.drop_with(alloc);
        self.pos.drop_with(alloc);
        self.init_pos.drop_with(alloc);
        self.normals.drop_with(alloc);
        self.rest_uv_m.drop_with(alloc);
        self.panel_st.drop_with(alloc);
        self.vert_panel.drop_with(alloc);
        self.inv_mass.drop_with(alloc);
        self.vert_fabric.drop_with(alloc);
        self.weld_rep.drop_with(alloc);
        self.seam_depth_m.drop_with(alloc);
        self.is_open_border.drop_with(alloc);
        self.triangles.drop_with(alloc);
        self.tri_panel.drop_with(alloc);
        self.tri_fabric.drop_with(alloc);
        self.tri_dm_inv.drop_with(alloc);
        self.tri_rest_area.drop_with(alloc);
        self.seam_pairs.drop_with(alloc);
        self.internal_stitches.drop_with(alloc);
        self.hinges.drop_with(alloc);
        self.elastics.drop_with(alloc);
        self.pins.drop_with(alloc);
    }
}

/// Discretize all panels of `patterns` matching `layer_filter` (`None` = all layers, `Some(l)` =
/// only layer `l`) into a deterministic [`ClothMesh`].
pub fn build_cloth_mesh<'a>(
    patterns: &PatternSet<'_>,
    layer_filter: Option<u8>,
    alloc: Alloc<'a>,
) -> Result<ClothMesh<'a>, Mesh2DError> {
    let columns = ClothColumns {
        panels: Vec::new(),
        pos: Vec::new(),
        init_pos: Vec::new(),
        normals: Vec::new(),
        rest_uv_m: Vec::new(),
        panel_st: Vec::new(),
        vert_panel: Vec::new(),
        inv_mass: Vec::new(),
        vert_fabric: Vec::new(),
        weld_rep: Vec::new(),
        seam_depth_m: Vec::new(),
        is_open_border: Vec::new(),
        triangles: Vec::new(),
        tri_panel: Vec::new(),
        tri_fabric: Vec::new(),
        tri_dm_inv: Vec::new(),
        tri_rest_area: Vec::new(),
        seam_pairs: Vec::new(),
        internal_stitches: Vec::new(),
        hinges: Vec::new(),
        elastics: Vec::new(),
        pins: Vec::new(),
    };
    let mut garment = ClothMesh(owned(columns, alloc));
    let mesh = garment.columns_mut();

    // 1. Discretize every selected panel using Coons transfinite interpolation.
    let index = PatternIndex::new(patterns, alloc).map_err(|e| match e {
        SeamEaseFinding::Alloc(err) => Mesh2DError::Alloc(err),
        SeamEaseFinding::DuplicatePanel { panel } => Mesh2DError::DuplicatePanel { panel },
        SeamEaseFinding::InvalidEdge { panel, edge } => Mesh2DError::InvalidEdge { panel, edge },
        SeamEaseFinding::MissingPanel { .. } | SeamEaseFinding::MissingEdge { .. }
        | SeamEaseFinding::InvalidGeometry { .. } | SeamEaseFinding::SegmentCountMismatch { .. }
        | SeamEaseFinding::ExcessiveEase { .. } => Mesh2DError::InvalidTopology,
    })?;
    let mut selected = Scratch::new(alloc);
    for panel in patterns.get().panels.iter() {
        push(&mut selected, None)?;
        if let Some(l) = layer_filter {
            if panel.layer != l {
                continue;
            }
        }
        if panel.fabric_idx >= patterns.get().fabrics.len()
            || panel.lining_fabric_idx.is_some_and(|f| f >= patterns.get().fabrics.len() || f > usize::from(u16::MAX))
        {
            return Err(Mesh2DError::InvalidInput { what: "panel fabric" });
        }
        *selected.as_mut_slice().last_mut().ok_or(Mesh2DError::InvalidTopology)? = Some(mesh.panels.len());
        add_panel(mesh, panel, alloc)?;
    }

    // 2. Compute per-triangle continuum rest matrices Dm^{-1} and vertex lumped masses.
    compute_rest_mechanics(mesh, patterns, alloc)?;

    let resolve = |name: &'static str| index.panel(name).ok_or(Mesh2DError::MissingPanel { name });
    // Repeated references to one edge can expand independently of the grid size.
    let mut remaining = MAX_ELEMENTS;
    let mut charge = |segments: u32, endpoint: bool| -> Result<(), Mesh2DError> {
        let count = idx(segments).checked_add(usize::from(endpoint)).ok_or(Mesh2DError::SizeOverflow)?;
        remaining = remaining.checked_sub(count).ok_or(Mesh2DError::SizeOverflow)?;
        Ok(())
    };
    // 3. Resolve seams between panels present in this ClothMesh.
    for (seam_idx, seam) in patterns.get().seams.iter().enumerate() {
        let pa = resolve(seam.panel_a)?;
        let pb = resolve(seam.panel_b)?;
        let (Some(a), Some(b)) = (at(selected.as_slice(), pa)?, at(selected.as_slice(), pb)?) else { continue };
        let (pa_slice, pb_slice) = (at(&mesh.panels, a)?, at(&mesh.panels, b)?);
        let (side_a, off_a, ea) = index.edge(pa, seam.edge_a)
            .ok_or(Mesh2DError::MissingEdge { panel: seam.panel_a, edge: seam.edge_a })?;
        let (side_b, off_b, eb) = index.edge(pb, seam.edge_b)
            .ok_or(Mesh2DError::MissingEdge { panel: seam.panel_b, edge: seam.edge_b })?;
        let seam_idx = u32::try_from(seam_idx)?;
        if !seam.fold_angle_rad.is_finite() || !seam.topstitch_depth.as_m().is_finite() {
            return Err(Mesh2DError::InvalidInput { what: "seam fold or depth" });
        }
        if ea.segments != eb.segments {
            return Err(Mesh2DError::SeamSegmentMismatch {
                seam: seam.name,
                segs_a: ea.segments,
                segs_b: eb.segments,
            });
        }
        let segs = ea.segments;
        charge(segs, true)?;
        let depth_m = seam.topstitch_depth.as_m();
        for k in 0..=segs {
            let va = pa_slice.side_vertex(side_a, off_a + k);
            let kb = if seam.reversed { segs - k } else { k };
            let vb = pb_slice.side_vertex(side_b, off_b + kb);
            if va != vb {
                push_in(&mut mesh.seam_pairs, SeamPair { seam_idx, a: va, b: vb, weld: seam.weld }, alloc)?;
            }
            if depth_m > 0.0 {
                for v in [va, vb] {
                    let d = at_mut(&mut mesh.seam_depth_m, idx(v))?;
                    *d = d.max(depth_m);
                }
            }
        }
    }

    // 3b. Resolve internal stitch lines attaching sub-panels (hanging flaps, folded collar leaves,
    //     belt loops) onto interior `(s, t)` lines of host panels!
    for ispec in patterns.get().internal_seams.iter() {
        let host = resolve(ispec.host_panel)?;
        let sub = resolve(ispec.sub_panel)?;
        let (Some(h), Some(s)) = (at(selected.as_slice(), host)?, at(selected.as_slice(), sub)?) else { continue };
        let (host_slice, sub_slice) = (at(&mesh.panels, h)?, at(&mesh.panels, s)?);
        let (sub_side, sub_off, sub_edge) = index.edge(sub, ispec.sub_edge)
            .ok_or(Mesh2DError::MissingEdge { panel: ispec.sub_panel, edge: ispec.sub_edge })?;
        let segs = sub_edge.segments;
        charge(segs, true)?;
        let depth_m = ispec.topstitch_depth.as_m();
        let off_m = ispec.normal_offset.as_m();
        if !depth_m.is_finite() || !off_m.is_finite() || !ispec.fold_angle_rad.is_finite()
            || [ispec.host_s0, ispec.host_s1, ispec.host_t0, ispec.host_t1].iter()
                .any(|&v| !v.is_finite() || !(0.0..=1.0).contains(&v))
        {
            return Err(Mesh2DError::InvalidInput { what: "internal stitch coordinates" });
        }
        for k in 0..=segs {
            let f = f64::from(k) / f64::from(segs);
            let hs = (ispec.host_s0 + (ispec.host_s1 - ispec.host_s0) * f).clamp(0.0, 1.0);
            let ht = (ispec.host_t0 + (ispec.host_t1 - ispec.host_t0) * f).clamp(0.0, 1.0);
            let hi = u32::try_from(crate::trunc_i64(round(hs * f64::from(host_slice.nu))))?;
            let hj = u32::try_from(crate::trunc_i64(round(ht * f64::from(host_slice.nv))))?;
            let host_v = host_slice.grid_vertex(hi, hj);
            let sk = if ispec.reversed { segs - k } else { k };
            let sub_v = sub_slice.side_vertex(sub_side, sub_off + sk);
            push_in(&mut mesh.internal_stitches, InternalStitch { host_vert: host_v, sub_vert: sub_v, normal_offset_m: off_m }, alloc)?;
            if depth_m > 0.0 {
                for v in [host_v, sub_v] {
                    let d = at_mut(&mut mesh.seam_depth_m, idx(v))?;
                    *d = d.max(depth_m);
                }
            }
        }
    }

    // 4. Mark open (unsewn) border vertices.
    mark_open_borders(mesh)?;

    // 5. Resolve pins and elastics.
    for pin in patterns.get().pins.iter() {
        let panel = resolve(pin.panel)?;
        let Some(p) = at(selected.as_slice(), panel)? else { continue };
        let pslice = at(&mesh.panels, p)?;
        let (side, off, edge) = index.edge(panel, pin.edge)
            .ok_or(Mesh2DError::MissingEdge { panel: pin.panel, edge: pin.edge })?;
        if !(0.0..=1.0).contains(&pin.stiffness) {
            return Err(Mesh2DError::InvalidInput { what: "pin stiffness" });
        }
        charge(edge.segments, true)?;
        for k in 0..=edge.segments {
            let v = pslice.side_vertex(side, off + k);
            let target = at(&mesh.init_pos, idx(v))?;
            push_in(
                &mut mesh.pins,
                VertexPin { vertex: v, target, stiffness: pin.stiffness, sewing_only: pin.sewing_only },
                alloc,
            )?;
            if !pin.sewing_only && pin.stiffness >= 1.0 {
                *at_mut(&mut mesh.inv_mass, idx(v))? = 0.0;
            }
        }
    }

    for el in patterns.get().elastics.iter() {
        let panel = resolve(el.panel)?;
        let Some(p) = at(selected.as_slice(), panel)? else { continue };
        let pslice = at(&mesh.panels, p)?;
        let (side, off, edge) = index.edge(panel, el.edge)
            .ok_or(Mesh2DError::MissingEdge { panel: el.panel, edge: el.edge })?;
        charge(edge.segments, false)?;
        for k in 0..edge.segments {
            let a = pslice.side_vertex(side, off + k);
            let b = pslice.side_vertex(side, off + k + 1);
            let rest_len = (at(&mesh.rest_uv_m, idx(b))? - at(&mesh.rest_uv_m, idx(a))?).length() * el.rest_scale;
            if !rest_len.is_finite() || rest_len < 0.0 {
                return Err(Mesh2DError::InvalidInput { what: "elastic length" });
            }
            push_in(&mut mesh.elastics, ElasticLink { a, b, rest_len }, alloc)?;
        }
    }

    // 6. Build intra-panel isometric dihedral bending hinges (post-weld cross-seam hinges are added
    //    automatically by the solver after topological welding).
    rebuild_bending_hinges(&mut garment, patterns)?;
    recompute_normals(&mut garment)?;

    Ok(garment)
}

fn finite_point(p: Vec3) -> bool {
    p.x.is_finite() && p.y.is_finite() && p.z.is_finite()
}

fn add_panel(mesh: &mut ClothColumns, panel: &PanelSpec<'_>, alloc: Alloc<'_>) -> Result<(), Mesh2DError> {
    let nb = panel.side_segments(Side::Bottom);
    let nt = panel.side_segments(Side::Top);
    let nl = panel.side_segments(Side::Left);
    let nr = panel.side_segments(Side::Right);
    if nb == 0 {
        return Err(Mesh2DError::EmptySide { panel: panel.name, side: Side::Bottom });
    }
    if nl == 0 {
        return Err(Mesh2DError::EmptySide { panel: panel.name, side: Side::Left });
    }
    if nb != nt {
        return Err(Mesh2DError::OppositeSideMismatch {
            panel: panel.name,
            side_a: Side::Bottom,
            segs_a: nb,
            side_b: Side::Top,
            segs_b: nt,
        });
    }
    if nl != nr {
        return Err(Mesh2DError::OppositeSideMismatch {
            panel: panel.name,
            side_a: Side::Left,
            segs_a: nl,
            side_b: Side::Right,
            segs_b: nr,
        });
    }

    let nu = nb;
    let nv = nl;
    let overflow = Mesh2DError::SizeOverflow;
    let stride = nu.checked_add(1).ok_or(overflow)?;
    let vert_count = stride.checked_mul(nv.checked_add(1).ok_or(overflow)?).ok_or(overflow)?;
    let tri_count = nu.checked_mul(nv).and_then(|n| n.checked_mul(2)).ok_or(overflow)?;
    let vert_start = u32::try_from(mesh.pos.len())?;
    let tri_start = u32::try_from(mesh.triangles.len())?;
    if idx(vert_start.checked_add(vert_count).ok_or(overflow)?) > MAX_ELEMENTS
        || idx(tri_start.checked_add(tri_count).ok_or(overflow)?) > MAX_ELEMENTS
    {
        return Err(overflow);
    }
    let panel_idx = u16::try_from(mesh.panels.len())?;
    let fabric = u16::try_from(panel.fabric_idx)?;
    let b_pts = panel.sample_side(Side::Bottom, alloc)?;
    let t_pts = panel.sample_side(Side::Top, alloc)?;
    let l_pts = panel.sample_side(Side::Left, alloc)?;
    let r_pts = panel.sample_side(Side::Right, alloc)?;
    let p00 = at(b_pts.as_slice(), 0)?;
    let p10 = at(b_pts.as_slice(), idx(nu))?;
    let p01 = at(t_pts.as_slice(), 0)?;
    let p11 = at(t_pts.as_slice(), idx(nu))?;

    for j in 0..=nv {
        let t = f64::from(j) / f64::from(nv);
        let omt = 1.0 - t;
        let lj = at(l_pts.as_slice(), idx(j))?;
        let rj = at(r_pts.as_slice(), idx(j))?;
        for i in 0..=nu {
            let s = f64::from(i) / f64::from(nu);
            let oms = 1.0 - s;
            let bi = at(b_pts.as_slice(), idx(i))?;
            let ti = at(t_pts.as_slice(), idx(i))?;
            // Exact curvilinear Coons patch transfinite interpolation.
            let uv = bi * omt + ti * t + lj * oms + rj * s
                - (p00 * (oms * omt) + p10 * (s * omt) + p01 * (oms * t) + p11 * (s * t));
            if !uv.x.is_finite() || !uv.y.is_finite() {
                return Err(Mesh2DError::InvalidInput { what: "panel coordinates" });
            }
            let p3 = panel.wrap.checked_map(uv).ok_or(Mesh2DError::InvalidInput { what: "panel placement" })?;
            let vid = u32::try_from(mesh.pos.len())?;
            push_in(&mut mesh.pos, p3, alloc)?;
            push_in(&mut mesh.init_pos, p3, alloc)?;
            push_in(&mut mesh.normals, Vec3::new(0.0, 0.0, -1.0), alloc)?;
            push_in(&mut mesh.rest_uv_m, uv, alloc)?;
            push_in(&mut mesh.panel_st, Vec2::new(s, t), alloc)?;
            push_in(&mut mesh.vert_panel, panel_idx, alloc)?;
            push_in(&mut mesh.inv_mass, 1.0, alloc)?;
            push_in(&mut mesh.vert_fabric, fabric, alloc)?;
            push_in(&mut mesh.weld_rep, vid, alloc)?;
            push_in(&mut mesh.seam_depth_m, 0.0, alloc)?;
            push_in(&mut mesh.is_open_border, false, alloc)?;
        }
    }

    for j in 0..nv {
        for i in 0..nu {
            let v00 = vert_start + j * stride + i;
            let v10 = v00 + 1;
            let v01 = v00 + stride;
            let v11 = v01 + 1;
            // Alternating diagonal ("Union-Jack") eliminates anisotropic triangulation bias.
            let (t0, t1) = if ((i + j) & 1) == 0 {
                if !panel.flip_normal { ([v00, v10, v11], [v00, v11, v01]) } else { ([v00, v11, v10], [v00, v01, v11]) }
            } else {
                if !panel.flip_normal { ([v00, v10, v01], [v10, v11, v01]) } else { ([v00, v01, v10], [v10, v01, v11]) }
            };
            push_in(&mut mesh.triangles, t0, alloc)?;
            push_in(&mut mesh.tri_panel, panel_idx, alloc)?;
            push_in(&mut mesh.tri_fabric, fabric, alloc)?;
            push_in(&mut mesh.triangles, t1, alloc)?;
            push_in(&mut mesh.tri_panel, panel_idx, alloc)?;
            push_in(&mut mesh.tri_fabric, fabric, alloc)?;
        }
    }

    push_in(
        &mut mesh.panels,
        PanelSlice {
            name: panel.name,
            layer: panel.layer,
            fabric_idx: panel.fabric_idx,
            lining_fabric_idx: panel.lining_fabric_idx,
            vert_start,
            vert_count,
            tri_start,
            tri_count,
            nu,
            nv,
            flip_normal: panel.flip_normal,
        },
        alloc,
    )?;

    Ok(())
}

impl ClothColumns {
    /// Public columns can be changed independently. Recheck their common domain before indexing.
    pub(crate) fn validate_topology(&self, patterns: &PatternSet<'_>) -> Result<(), Mesh2DError> {
        let n = self.pos.len();
        let m = self.triangles.len();
        if n > MAX_ELEMENTS || m > MAX_ELEMENTS || self.seam_pairs.len() > MAX_ELEMENTS
            || self.panels.len() > usize::from(u16::MAX) + 1
        {
            return Err(Mesh2DError::SizeOverflow);
        }
        let fabrics = patterns.get().fabrics.len();
        if [self.init_pos.len(), self.normals.len(), self.rest_uv_m.len(), self.panel_st.len(),
            self.vert_panel.len(), self.inv_mass.len(), self.vert_fabric.len(), self.weld_rep.len(),
            self.seam_depth_m.len(), self.is_open_border.len()].iter().any(|&len| len != n)
            || [self.tri_panel.len(), self.tri_fabric.len(), self.tri_dm_inv.len(),
                self.tri_rest_area.len()].iter().any(|&len| len != m)
            || self.panels.iter().any(|p| !p.valid_grid(n) || p.fabric_idx >= fabrics || p.fabric_idx > usize::from(u16::MAX)
                || p.lining_fabric_idx.is_some_and(|f| f >= fabrics || f > usize::from(u16::MAX))
                || !p.tri_start.checked_add(p.tri_count).is_some_and(|end| idx(end) <= m))
            || self.vert_panel.iter().chain(self.tri_panel.iter()).any(|&p| usize::from(p) >= self.panels.len())
            || self.vert_fabric.iter().chain(self.tri_fabric.iter()).any(|&f| usize::from(f) >= fabrics)
            || self.weld_rep.iter().any(|&r| self.weld_rep.get(idx(r)) != Some(&r))
            || self.triangles.iter().any(|tri| tri.iter().any(|&v| idx(v) >= n))
            || self.seam_pairs.iter().any(|p| idx(p.a) >= n || idx(p.b) >= n
                || idx(p.seam_idx) >= patterns.get().seams.len())
        {
            return Err(Mesh2DError::InvalidTopology);
        }
        Ok(())
    }
    /// Append rest data in triangle order and return each corner's mass contribution.
    pub(crate) fn append_rest_triangle(&mut self, ti: usize, patterns: &PatternSet<'_>, alloc: Alloc<'_>) -> Result<f64, Mesh2DError> {
        let [a, b, c] = at(&self.triangles, ti)?;
        let ua = at(&self.rest_uv_m, idx(a))?;
        let ub = at(&self.rest_uv_m, idx(b))?;
        let uc = at(&self.rest_uv_m, idx(c))?;
        let d1 = ub - ua;
        let d2 = uc - ua;
        let det = d1.x * d2.y - d2.x * d1.y;
        let area = 0.5 * det.abs();
        if !det.is_finite() || det.abs() <= 1e-12 {
            return Err(Mesh2DError::InvalidInput { what: "singular rest triangle" });
        }
        let inv_det = 1.0 / det;
        let dm_inv = [d2.y * inv_det, -d2.x * inv_det, -d1.y * inv_det, d1.x * inv_det];
        let fab_idx = usize::from(at(&self.tri_fabric, ti)?);
        let density = patterns.get().fabrics.get(fab_idx).ok_or(Mesh2DError::InvalidTopology)?.density_kg_m2();
        let tri_mass = area * density;
        if !tri_mass.is_finite() || tri_mass <= 0.0 || dm_inv.iter().any(|v| !v.is_finite()) {
            return Err(Mesh2DError::InvalidInput { what: "rest mass or inverse" });
        }
        push_in(&mut self.tri_dm_inv, dm_inv, alloc)?;
        push_in(&mut self.tri_rest_area, area, alloc)?;
        Ok(tri_mass.max(1e-6) / 3.0)
    }
}

fn compute_rest_mechanics(mesh: &mut ClothColumns, patterns: &PatternSet<'_>, alloc: Alloc<'_>) -> Result<(), Mesh2DError> {
    for m in mesh.inv_mass.iter_mut() {
        *m = 0.0; // accumulate real mass first, then invert
    }
    mesh.tri_dm_inv.clear();
    mesh.tri_rest_area.clear();

    for ti in 0..mesh.triangles.len() {
        let [a, b, c] = at(&mesh.triangles, ti)?;
        let v_mass = mesh.append_rest_triangle(ti, patterns, alloc)?;
        for v in [a, b, c] {
            *at_mut(&mut mesh.inv_mass, idx(v))? += v_mass;
        }
    }

    for m in mesh.inv_mass.iter_mut() {
        if !m.is_finite() || *m <= 0.0 {
            return Err(Mesh2DError::InvalidInput { what: "vertex mass" });
        }
        *m = 1.0 / *m;
    }
    Ok(())
}

fn mark_open_borders(mesh: &mut ClothColumns) -> Result<(), Mesh2DError> {
    for flag in mesh.is_open_border.iter_mut() {
        *flag = false;
    }
    for p in mesh.panels.iter() {
        for i in 0..=p.nu {
            *at_mut(&mut mesh.is_open_border, idx(p.grid_vertex(i, 0)))? = true;
            *at_mut(&mut mesh.is_open_border, idx(p.grid_vertex(i, p.nv)))? = true;
        }
        for j in 0..=p.nv {
            *at_mut(&mut mesh.is_open_border, idx(p.grid_vertex(0, j)))? = true;
            *at_mut(&mut mesh.is_open_border, idx(p.grid_vertex(p.nu, j)))? = true;
        }
    }
    for pair in mesh.seam_pairs.iter() {
        if pair.weld {
            *at_mut(&mut mesh.is_open_border, idx(pair.a))? = false;
            *at_mut(&mut mesh.is_open_border, idx(pair.b))? = false;
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(crate) struct HalfEdge {
    pub(crate) lo: u32,
    pub(crate) hi: u32,
    pub(crate) v0: u32,
    pub(crate) v1: u32,
    pub(crate) opp: u32,
    pub(crate) tri: u32,
}

/// Collect per-triangle half-edges sorted deterministically by `(lo, hi, tri)`.
pub(crate) fn collect_half_edges<'s>(
    triangles: &[[u32; 3]],
    weld: Option<&[u32]>,
    scratch: Alloc<'s>,
) -> Result<Scratch<'s, HalfEdge>, Mesh2DError> {
    if triangles.len() > MAX_ELEMENTS {
        return Err(Mesh2DError::SizeOverflow);
    }
    let mut edges = Scratch::new(scratch);
    for (ti, &[a, b, c]) in triangles.iter().enumerate() {
        let (a, b, c) = if let Some(rep) = weld {
            let (ra, rb, rc) = (at(rep, idx(a))?, at(rep, idx(b))?, at(rep, idx(c))?);
            if ra == rb || rb == rc || rc == ra {
                continue;
            }
            (ra, rb, rc)
        } else {
            (a, b, c)
        };
        for (v0, v1, opp) in [(a, b, c), (b, c, a), (c, a, b)] {
            let (lo, hi) = if v0 < v1 { (v0, v1) } else { (v1, v0) };
            let tri = u32::try_from(ti)?;
            push(&mut edges, HalfEdge { lo, hi, v0, v1, opp, tri })?;
        }
    }
    edges.as_mut_slice().sort_unstable_by(|x, y| (x.lo, x.hi, x.tri).cmp(&(y.lo, y.hi, y.tri)));
    Ok(edges)
}

/// Yield only groups of exactly two in the sorted half-edge table.
pub(crate) fn manifold_pairs(edges: &[HalfEdge]) -> impl Iterator<Item = (HalfEdge, HalfEdge)> + '_ {
    let mut rows = edges.iter().copied().peekable();
    core::iter::from_fn(move || loop {
        let first = rows.next()?;
        let same = |edge: &HalfEdge| edge.lo == first.lo && edge.hi == first.hi;
        let Some(second) = rows.next_if(same) else { continue };
        if rows.next_if(same).is_none() {
            return Some((first, second));
        }
        while rows.next_if(same).is_some() {}
    })
}

/// Build deterministic interior dihedral bending hinges across the current `weld_rep` topology.
/// Called both before sewing (intra-panel) and immediately after topological seam welding (so
/// cloth bends smoothly across sewn seams too!).
pub fn rebuild_bending_hinges(mesh: &mut ClothMesh<'_>, patterns: &PatternSet<'_>) -> Result<(), Mesh2DError> {
    mesh.get().validate_topology(patterns)?;
    let alloc = mesh.alloc();
    let mesh = mesh.columns_mut();
    mesh.hinges.clear();

    let edges = collect_half_edges(&mesh.triangles, Some(&mesh.weld_rep), alloc)?;

    // Invert the seam membership once, preserving first-seam priority at junctions.
    let mut folds = Scratch::new(alloc);
    for pair in mesh.seam_pairs.iter() {
        let angle = patterns.get().seams.get(idx(pair.seam_idx)).ok_or(Mesh2DError::InvalidTopology)?.fold_angle_rad;
        if !angle.is_finite() {
            return Err(Mesh2DError::InvalidInput { what: "fold angle" });
        }
        if angle != 0.0 {
            push(&mut folds, (at(&mesh.weld_rep, idx(pair.a))?, pair.seam_idx))?;
        }
    }
    folds.as_mut_slice().sort_unstable();
    for (e0, e1) in manifold_pairs(edges.as_slice()) {
        if e0.opp != e1.opp {
            let fab0 = usize::from(at(&mesh.tri_fabric, idx(e0.tri))?);
            let fab1 = usize::from(at(&mesh.tri_fabric, idx(e1.tri))?);
            let k0 = patterns.get().fabrics.get(fab0).ok_or(Mesh2DError::InvalidTopology)?.bending_stiffness;
            let k1 = patterns.get().fabrics.get(fab1).ok_or(Mesh2DError::InvalidTopology)?.bending_stiffness;
            if !k0.is_finite() || !k1.is_finite() || k0 < 0.0 || k1 < 0.0 {
                return Err(Mesh2DError::InvalidInput { what: "bending stiffness" });
            }
            let stiffness = 0.5 * k0 + 0.5 * k1;
            let (v0, v1, v2, v3) = (e0.v0, e0.v1, e0.opp, e1.opp);
            let rest_angle = lookup_seam_fold_angle(folds.as_slice(), patterns, e0.lo, e0.hi)?;
            push_in(&mut mesh.hinges, BendingHinge { v0, v1, v2, v3, rest_angle, stiffness }, alloc)?;
        }
    }
    Ok(())
}

fn lookup_seam_fold_angle(folds: &[(u32, u32)], patterns: &PatternSet<'_>, lo: u32, hi: u32) -> Result<f64, Mesh2DError> {
    let start = folds.partition_point(|&(v, _)| v < lo);
    for &(v, seam) in folds.iter().skip(start) {
        if v != lo {
            break;
        }
        if folds.binary_search(&(hi, seam)).is_ok() {
            return Ok(patterns.get().seams.get(idx(seam)).ok_or(Mesh2DError::InvalidTopology)?.fold_angle_rad);
        }
    }
    Ok(0.0)
}

/// Recompute area-weighted smooth vertex normals across welded representatives.
/// Invalid topology leaves zero normals, signalling that no normal field exists.
pub fn recompute_normals(mesh: &mut ClothMesh<'_>) -> Result<(), Mesh2DError> {
    let columns = mesh.columns_mut();
    if let Err(error) = checked_normals(columns) {
        columns.normals.fill(Vec3::ZERO);
        return Err(error);
    }
    Ok(())
}

fn checked_normals(mesh: &mut ClothColumns) -> Result<(), Mesh2DError> {
    for n in mesh.normals.iter_mut() {
        *n = Vec3::ZERO;
    }
    let count = mesh.pos.len();
    if mesh.normals.len() != count || mesh.weld_rep.len() != count
        || mesh.weld_rep.iter().any(|&r| mesh.weld_rep.get(idx(r)) != Some(&r))
    {
        return Err(Mesh2DError::InvalidTopology);
    }
    for &[a, b, c] in mesh.triangles.iter() {
        let ra = idx(at(&mesh.weld_rep, idx(a))?);
        let rb = idx(at(&mesh.weld_rep, idx(b))?);
        let rc = idx(at(&mesh.weld_rep, idx(c))?);
        let pa = at(&mesh.pos, ra)?;
        let pb = at(&mesh.pos, rb)?;
        let pc = at(&mesh.pos, rc)?;
        let fnrm = (pb - pa).cross(pc - pa);
        if !finite_point(fnrm) {
            return Err(Mesh2DError::InvalidInput { what: "face normal" });
        }
        for r in [ra, rb, rc] {
            let n = at_mut(&mut mesh.normals, r)?;
            *n = *n + fnrm;
        }
    }
    for (i, &r) in mesh.weld_rep.iter().enumerate() {
        if i != idx(r) {
            continue;
        }
        let n = at_mut(&mut mesh.normals, i)?;
        let len = n.length();
        if !len.is_finite() {
            return Err(Mesh2DError::InvalidInput { what: "vertex normal" });
        }
        *n = if len > 1e-12 { *n * (1.0 / len) } else { Vec3::new(0.0, 0.0, -1.0) };
    }
    for (i, &r) in mesh.weld_rep.iter().enumerate() {
        let normal = at(&mesh.normals, idx(r))?;
        *at_mut(&mut mesh.normals, i)? = normal;
    }
    Ok(())
}

/// Sample bilinearly interpolated `(position, outward_normal, tangent_u, tangent_v)` at normalized
/// coordinates `(s, t) in [0, 1]^2` on `panel_slice` of a draped [`ClothMesh`].
/// A zero frame signals an invalid sample or a non-representable result.
pub fn sample_panel_frame(mesh: &ClothMesh<'_>, panel: &PanelSlice, s: f64, t: f64) -> (Vec3, Vec3, Vec3, Vec3) {
    let invalid = (Vec3::ZERO, Vec3::ZERO, Vec3::ZERO, Vec3::ZERO);
    if !s.is_finite() || !t.is_finite() || !panel.valid_grid(mesh.get().weld_rep.len()) {
        return invalid;
    }
    let su = (s.clamp(0.0, 1.0) * f64::from(panel.nu)).min(f64::from(panel.nu) - 1e-9).max(0.0);
    let tv = (t.clamp(0.0, 1.0) * f64::from(panel.nv)).min(f64::from(panel.nv) - 1e-9).max(0.0);
    let Ok(i) = u32::try_from(crate::trunc_i64(su)) else { return invalid };
    let Ok(j) = u32::try_from(crate::trunc_i64(tv)) else { return invalid };
    let i0 = i.min(panel.nu.saturating_sub(1));
    let j0 = j.min(panel.nv.saturating_sub(1));
    let fx = su - f64::from(i0);
    let fy = tv - f64::from(j0);

    let g = |i: u32, j: u32| -> Option<(Vec3, Vec3)> {
        let v = idx(*mesh.get().weld_rep.get(idx(panel.grid_vertex(i, j)))?);
        Some((*mesh.get().pos.get(v)?, *mesh.get().normals.get(v)?))
    };
    let Some((p00, n00)) = g(i0, j0) else { return invalid };
    let Some((p10, n10)) = g(i0 + 1, j0) else { return invalid };
    let Some((p01, n01)) = g(i0, j0 + 1) else { return invalid };
    let Some((p11, n11)) = g(i0 + 1, j0 + 1) else { return invalid };

    let p0 = p00 * (1.0 - fx) + p10 * fx;
    let p1 = p01 * (1.0 - fx) + p11 * fx;
    let pos = p0 * (1.0 - fy) + p1 * fy;

    let n0 = n00 * (1.0 - fx) + n10 * fx;
    let n1 = n01 * (1.0 - fx) + n11 * fx;
    let nrm = (n0 * (1.0 - fy) + n1 * fy).normalized().unwrap_or(Vec3::new(0.0, 0.0, -1.0));

    let du = (p10 - p00) * (1.0 - fy) + (p11 - p01) * fy;
    let dv = (p01 - p00) * (1.0 - fx) + (p11 - p10) * fx;
    // Project tangents orthogonal to smooth normal.
    let tu_raw = du - nrm * du.dot(nrm);
    let tu = tu_raw.normalized().unwrap_or(Vec3::new(1.0, 0.0, 0.0));
    let tv_raw = dv - nrm * dv.dot(nrm);
    let tv = tv_raw.normalized().unwrap_or_else(|| nrm.cross(tu).normalized().unwrap_or(Vec3::new(0.0, 1.0, 0.0)));
    if !finite_point(pos) || !finite_point(nrm) || !finite_point(tu) || !finite_point(tv) {
        return invalid;
    }
    (pos, nrm, tu, tv)
}
