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

use blaze_math::{Vec2, Vec3, round};
use blaze_own::{Alloc, AllocFailure, Vec};

use crate::pattern::{PanelSpec, PatternIndex, PatternSet, SeamEaseFinding, Side};
use crate::{MAX_ELEMENTS, push};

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

blaze_own::enum_from!(Mesh2DError { Alloc(AllocFailure) });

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
            && self.vert_start.checked_add(self.vert_count).is_some_and(|end| (end as usize) <= n)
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
pub struct ClothMesh<'a> {
    pub panels: Vec<PanelSlice, Alloc<'a>>,
    /// Current 3D vertex positions (metres, glTF Y-up).
    pub pos: Vec<Vec3, Alloc<'a>>,
    /// Initial 3D pre-sewing positions (kept for tethers / diagnostics).
    pub init_pos: Vec<Vec3, Alloc<'a>>,
    /// Smooth outward vertex normals (recomputed after simulation).
    pub normals: Vec<Vec3, Alloc<'a>>,
    /// Exact flat 2D metric pattern coordinates `(u, v)` in metres.
    pub rest_uv_m: Vec<Vec2, Alloc<'a>>,
    /// Normalized `(s, t) in [0, 1]^2` panel grid coordinates.
    pub panel_st: Vec<Vec2, Alloc<'a>>,
    /// Which panel owns each vertex.
    pub vert_panel: Vec<u16, Alloc<'a>>,
    /// Per-vertex inverse mass (`0.0` = hard-pinned).
    pub inv_mass: Vec<f64, Alloc<'a>>,
    /// Per-vertex fabric index.
    pub vert_fabric: Vec<u16, Alloc<'a>>,
    /// Canonical representative vertex index after topological seam welding (initially identity).
    pub weld_rep: Vec<u32, Alloc<'a>>,
    /// Whether this vertex lies on a sewn seam (used for flat-felled seam trench relief).
    pub seam_depth_m: Vec<f64, Alloc<'a>>,
    /// Whether this vertex lies on an unsewn open boundary hem/cuff/collar edge.
    pub is_open_border: Vec<bool, Alloc<'a>>,
    /// Triangles indexing into `pos` (CCW viewed from outside).
    pub triangles: Vec<[u32; 3], Alloc<'a>>,
    /// Per-triangle panel index.
    pub tri_panel: Vec<u16, Alloc<'a>>,
    /// Per-triangle fabric index.
    pub tri_fabric: Vec<u16, Alloc<'a>>,
    /// Precomputed 2D rest-state inverse edge matrices `Dm^{-1}` (`[d00, d01, d10, d11]`) and rest area
    /// for continuum anisotropic StVK/XPBD membrane simulation.
    pub tri_dm_inv: Vec<[f64; 4], Alloc<'a>>,
    pub tri_rest_area: Vec<f64, Alloc<'a>>,
    /// Matched seam vertex pairs.
    pub seam_pairs: Vec<SeamPair, Alloc<'a>>,
    /// Internal stitch constraints anchoring sub-panels (flaps, folded collar leaves, belt loops)
    /// onto interior `(s, t)` lines of host panels during physics simulation.
    pub internal_stitches: Vec<InternalStitch, Alloc<'a>>,
    /// Interior dihedral bending hinges (built both within panels and across welded seams).
    pub hinges: Vec<BendingHinge, Alloc<'a>>,
    /// Elastic/gather edge constraints.
    pub elastics: Vec<ElasticLink, Alloc<'a>>,
    /// Pinned / tethered vertices.
    pub pins: Vec<VertexPin, Alloc<'a>>,
}

/// Discretize all panels of `patterns` matching `layer_filter` (`None` = all layers, `Some(l)` =
/// only layer `l`) into a deterministic [`ClothMesh`].
pub fn build_cloth_mesh<'a>(
    patterns: &PatternSet<'_>,
    layer_filter: Option<u8>,
    alloc: Alloc<'a>,
) -> Result<ClothMesh<'a>, Mesh2DError> {
    let mut mesh = ClothMesh {
        panels: Vec::new_in(alloc),
        pos: Vec::new_in(alloc),
        init_pos: Vec::new_in(alloc),
        normals: Vec::new_in(alloc),
        rest_uv_m: Vec::new_in(alloc),
        panel_st: Vec::new_in(alloc),
        vert_panel: Vec::new_in(alloc),
        inv_mass: Vec::new_in(alloc),
        vert_fabric: Vec::new_in(alloc),
        weld_rep: Vec::new_in(alloc),
        seam_depth_m: Vec::new_in(alloc),
        is_open_border: Vec::new_in(alloc),
        triangles: Vec::new_in(alloc),
        tri_panel: Vec::new_in(alloc),
        tri_fabric: Vec::new_in(alloc),
        tri_dm_inv: Vec::new_in(alloc),
        tri_rest_area: Vec::new_in(alloc),
        seam_pairs: Vec::new_in(alloc),
        internal_stitches: Vec::new_in(alloc),
        hinges: Vec::new_in(alloc),
        elastics: Vec::new_in(alloc),
        pins: Vec::new_in(alloc),
    };

    // 1. Discretize every selected panel using Coons transfinite interpolation.
    let index = PatternIndex::new(patterns, alloc).map_err(|e| match e {
        SeamEaseFinding::Alloc(err) => Mesh2DError::Alloc(err),
        SeamEaseFinding::DuplicatePanel { panel } => Mesh2DError::DuplicatePanel { panel },
        SeamEaseFinding::InvalidEdge { panel, edge } => Mesh2DError::InvalidEdge { panel, edge },
        SeamEaseFinding::MissingPanel { .. } | SeamEaseFinding::MissingEdge { .. }
        | SeamEaseFinding::InvalidGeometry { .. } | SeamEaseFinding::SegmentCountMismatch { .. }
        | SeamEaseFinding::ExcessiveEase { .. } => Mesh2DError::InvalidTopology,
    })?;
    let mut selected = Vec::new_in(alloc);
    for panel in patterns.panels.iter() {
        push(&mut selected, None)?;
        if let Some(l) = layer_filter {
            if panel.layer != l {
                continue;
            }
        }
        if panel.fabric_idx >= patterns.fabrics.len()
            || panel.lining_fabric_idx.is_some_and(|f| f >= patterns.fabrics.len() || f > u16::MAX as usize)
        {
            return Err(Mesh2DError::InvalidInput { what: "panel fabric" });
        }
        let last = selected.len() - 1;
        selected[last] = Some(mesh.panels.len());
        add_panel(&mut mesh, panel, alloc)?;
    }

    // 2. Compute per-triangle continuum rest matrices Dm^{-1} and vertex lumped masses.
    compute_rest_mechanics(&mut mesh, patterns)?;

    let resolve = |name: &'static str| index.panel(name).ok_or(Mesh2DError::MissingPanel { name });
    // Repeated references to one edge can expand independently of the grid size.
    let mut remaining = MAX_ELEMENTS;
    let mut charge = |segments: u32, endpoint: bool| -> Result<(), Mesh2DError> {
        let count = (segments as usize).checked_add(usize::from(endpoint)).ok_or(Mesh2DError::SizeOverflow)?;
        remaining = remaining.checked_sub(count).ok_or(Mesh2DError::SizeOverflow)?;
        Ok(())
    };
    // 3. Resolve seams between panels present in this ClothMesh.
    for (seam_idx, seam) in patterns.seams.iter().enumerate() {
        let pa = resolve(seam.panel_a)?;
        let pb = resolve(seam.panel_b)?;
        let (Some(a), Some(b)) = (selected[pa], selected[pb]) else { continue };
        let (pa_slice, pb_slice) = (&mesh.panels[a], &mesh.panels[b]);
        let (side_a, off_a, ea) = index.edge(pa, seam.edge_a)
            .ok_or(Mesh2DError::MissingEdge { panel: seam.panel_a, edge: seam.edge_a })?;
        let (side_b, off_b, eb) = index.edge(pb, seam.edge_b)
            .ok_or(Mesh2DError::MissingEdge { panel: seam.panel_b, edge: seam.edge_b })?;
        let seam_idx = u32::try_from(seam_idx).map_err(|_| Mesh2DError::SizeOverflow)?;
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
                push(&mut mesh.seam_pairs, SeamPair { seam_idx, a: va, b: vb, weld: seam.weld })?;
            }
            if depth_m > 0.0 {
                let ia = va as usize;
                let ib = vb as usize;
                mesh.seam_depth_m[ia] = mesh.seam_depth_m[ia].max(depth_m);
                mesh.seam_depth_m[ib] = mesh.seam_depth_m[ib].max(depth_m);
            }
        }
    }

    // 3b. Resolve internal stitch lines attaching sub-panels (hanging flaps, folded collar leaves,
    //     belt loops) onto interior `(s, t)` lines of host panels!
    for ispec in patterns.internal_seams.iter() {
        let host = resolve(ispec.host_panel)?;
        let sub = resolve(ispec.sub_panel)?;
        let (Some(h), Some(s)) = (selected[host], selected[sub]) else { continue };
        let (host_slice, sub_slice) = (&mesh.panels[h], &mesh.panels[s]);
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
            let f = k as f64 / segs as f64;
            let hs = (ispec.host_s0 + (ispec.host_s1 - ispec.host_s0) * f).clamp(0.0, 1.0);
            let ht = (ispec.host_t0 + (ispec.host_t1 - ispec.host_t0) * f).clamp(0.0, 1.0);
            let hi = round(hs * host_slice.nu as f64).clamp(0.0, host_slice.nu as f64) as u32;
            let hj = round(ht * host_slice.nv as f64).clamp(0.0, host_slice.nv as f64) as u32;
            let host_v = host_slice.grid_vertex(hi, hj);
            let sk = if ispec.reversed { segs - k } else { k };
            let sub_v = sub_slice.side_vertex(sub_side, sub_off + sk);
            push(&mut mesh.internal_stitches, InternalStitch { host_vert: host_v, sub_vert: sub_v, normal_offset_m: off_m })?;
            if depth_m > 0.0 {
                mesh.seam_depth_m[host_v as usize] = mesh.seam_depth_m[host_v as usize].max(depth_m);
                mesh.seam_depth_m[sub_v as usize] = mesh.seam_depth_m[sub_v as usize].max(depth_m);
            }
        }
    }

    // 4. Mark open (unsewn) border vertices.
    mark_open_borders(&mut mesh);

    // 5. Resolve pins and elastics.
    for pin in patterns.pins.iter() {
        let panel = resolve(pin.panel)?;
        let Some(p) = selected[panel] else { continue };
        let pslice = &mesh.panels[p];
        let (side, off, edge) = index.edge(panel, pin.edge)
            .ok_or(Mesh2DError::MissingEdge { panel: pin.panel, edge: pin.edge })?;
        if !(0.0..=1.0).contains(&pin.stiffness) {
            return Err(Mesh2DError::InvalidInput { what: "pin stiffness" });
        }
        charge(edge.segments, true)?;
        for k in 0..=edge.segments {
            let v = pslice.side_vertex(side, off + k);
            let target = mesh.init_pos[v as usize];
            push(
                &mut mesh.pins,
                VertexPin { vertex: v, target, stiffness: pin.stiffness, sewing_only: pin.sewing_only },
            )?;
            if !pin.sewing_only && pin.stiffness >= 1.0 {
                mesh.inv_mass[v as usize] = 0.0;
            }
        }
    }

    for el in patterns.elastics.iter() {
        let panel = resolve(el.panel)?;
        let Some(p) = selected[panel] else { continue };
        let pslice = &mesh.panels[p];
        let (side, off, edge) = index.edge(panel, el.edge)
            .ok_or(Mesh2DError::MissingEdge { panel: el.panel, edge: el.edge })?;
        charge(edge.segments, false)?;
        for k in 0..edge.segments {
            let a = pslice.side_vertex(side, off + k);
            let b = pslice.side_vertex(side, off + k + 1);
            let rest_len = (mesh.rest_uv_m[b as usize] - mesh.rest_uv_m[a as usize]).length() * el.rest_scale;
            if !rest_len.is_finite() || rest_len < 0.0 {
                return Err(Mesh2DError::InvalidInput { what: "elastic length" });
            }
            push(&mut mesh.elastics, ElasticLink { a, b, rest_len })?;
        }
    }

    // 6. Build intra-panel isometric dihedral bending hinges (post-weld cross-seam hinges are added
    //    automatically by the solver after topological welding).
    rebuild_bending_hinges(&mut mesh, patterns)?;
    recompute_normals(&mut mesh);

    Ok(mesh)
}

fn finite_point(p: Vec3) -> bool {
    p.x.is_finite() && p.y.is_finite() && p.z.is_finite()
}

fn add_panel<'a>(mesh: &mut ClothMesh<'a>, panel: &PanelSpec<'_>, scratch: Alloc<'a>) -> Result<(), Mesh2DError> {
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
    let vert_start = u32::try_from(mesh.pos.len()).map_err(|_| overflow)?;
    let tri_start = u32::try_from(mesh.triangles.len()).map_err(|_| overflow)?;
    if vert_start.checked_add(vert_count).ok_or(overflow)? as usize > MAX_ELEMENTS
        || tri_start.checked_add(tri_count).ok_or(overflow)? as usize > MAX_ELEMENTS
    {
        return Err(overflow);
    }
    let panel_idx = u16::try_from(mesh.panels.len()).map_err(|_| overflow)?;
    let fabric = u16::try_from(panel.fabric_idx).map_err(|_| overflow)?;
    let b_pts = panel.sample_side(Side::Bottom, scratch)?;
    let t_pts = panel.sample_side(Side::Top, scratch)?;
    let l_pts = panel.sample_side(Side::Left, scratch)?;
    let r_pts = panel.sample_side(Side::Right, scratch)?;
    let p00 = b_pts[0];
    let p10 = b_pts[nu as usize];
    let p01 = t_pts[0];
    let p11 = t_pts[nu as usize];

    for j in 0..=nv {
        let t = (j as f64) / (nv as f64);
        let omt = 1.0 - t;
        let lj = l_pts[j as usize];
        let rj = r_pts[j as usize];
        for i in 0..=nu {
            let s = (i as f64) / (nu as f64);
            let oms = 1.0 - s;
            let bi = b_pts[i as usize];
            let ti = t_pts[i as usize];
            // Exact curvilinear Coons patch transfinite interpolation.
            let uv = bi * omt + ti * t + lj * oms + rj * s
                - (p00 * (oms * omt) + p10 * (s * omt) + p01 * (oms * t) + p11 * (s * t));
            if !uv.x.is_finite() || !uv.y.is_finite() {
                return Err(Mesh2DError::InvalidInput { what: "panel coordinates" });
            }
            let p3 = panel.wrap.checked_map(uv).ok_or(Mesh2DError::InvalidInput { what: "panel placement" })?;
            let vid = mesh.pos.len() as u32;
            push(&mut mesh.pos, p3)?;
            push(&mut mesh.init_pos, p3)?;
            push(&mut mesh.normals, Vec3::new(0.0, 0.0, -1.0))?;
            push(&mut mesh.rest_uv_m, uv)?;
            push(&mut mesh.panel_st, Vec2::new(s, t))?;
            push(&mut mesh.vert_panel, panel_idx)?;
            push(&mut mesh.inv_mass, 1.0)?;
            push(&mut mesh.vert_fabric, fabric)?;
            push(&mut mesh.weld_rep, vid)?;
            push(&mut mesh.seam_depth_m, 0.0)?;
            push(&mut mesh.is_open_border, false)?;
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
            push(&mut mesh.triangles, t0)?;
            push(&mut mesh.tri_panel, panel_idx)?;
            push(&mut mesh.tri_fabric, fabric)?;
            push(&mut mesh.triangles, t1)?;
            push(&mut mesh.tri_panel, panel_idx)?;
            push(&mut mesh.tri_fabric, fabric)?;
        }
    }

    push(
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
    )?;

    Ok(())
}

impl ClothMesh<'_> {
    /// Public columns can be changed independently. Recheck their common domain before indexing.
    pub(crate) fn validate_topology(&self, patterns: &PatternSet<'_>) -> Result<(), Mesh2DError> {
        let n = self.pos.len();
        let m = self.triangles.len();
        if n > MAX_ELEMENTS || m > MAX_ELEMENTS || self.seam_pairs.len() > MAX_ELEMENTS
            || self.panels.len() > usize::from(u16::MAX) + 1
        {
            return Err(Mesh2DError::SizeOverflow);
        }
        let fabrics = patterns.fabrics.len();
        if [self.init_pos.len(), self.normals.len(), self.rest_uv_m.len(), self.panel_st.len(),
            self.vert_panel.len(), self.inv_mass.len(), self.vert_fabric.len(), self.weld_rep.len(),
            self.seam_depth_m.len(), self.is_open_border.len()].iter().any(|&len| len != n)
            || [self.tri_panel.len(), self.tri_fabric.len(), self.tri_dm_inv.len(),
                self.tri_rest_area.len()].iter().any(|&len| len != m)
            || self.panels.iter().any(|p| !p.valid_grid(n) || p.fabric_idx >= fabrics || p.fabric_idx > u16::MAX as usize
                || p.lining_fabric_idx.is_some_and(|f| f >= fabrics || f > u16::MAX as usize)
                || !p.tri_start.checked_add(p.tri_count).is_some_and(|end| (end as usize) <= m))
            || self.vert_panel.iter().chain(self.tri_panel.iter()).any(|&p| p as usize >= self.panels.len())
            || self.vert_fabric.iter().chain(self.tri_fabric.iter()).any(|&f| f as usize >= fabrics)
            || self.weld_rep.iter().any(|&r| self.weld_rep.get(r as usize) != Some(&r))
            || self.triangles.iter().any(|tri| tri.iter().any(|&v| v as usize >= n))
            || self.seam_pairs.iter().any(|p| p.a as usize >= n || p.b as usize >= n
                || p.seam_idx as usize >= patterns.seams.len())
        {
            return Err(Mesh2DError::InvalidTopology);
        }
        Ok(())
    }
    /// Append rest data in triangle order and return each corner's mass contribution.
    pub(crate) fn append_rest_triangle(&mut self, ti: usize, patterns: &PatternSet<'_>) -> Result<f64, Mesh2DError> {
        let [a, b, c] = self.triangles[ti];
        let ua = self.rest_uv_m[a as usize];
        let ub = self.rest_uv_m[b as usize];
        let uc = self.rest_uv_m[c as usize];
        let d1 = ub - ua;
        let d2 = uc - ua;
        let det = d1.x * d2.y - d2.x * d1.y;
        let area = 0.5 * det.abs();
        if !det.is_finite() || det.abs() <= 1e-12 {
            return Err(Mesh2DError::InvalidInput { what: "singular rest triangle" });
        }
        let inv_det = 1.0 / det;
        let dm_inv = [d2.y * inv_det, -d2.x * inv_det, -d1.y * inv_det, d1.x * inv_det];
        let fab_idx = self.tri_fabric[ti] as usize;
        let density = patterns.fabrics.get(fab_idx).ok_or(Mesh2DError::InvalidTopology)?.density_kg_m2();
        let tri_mass = area * density;
        if !tri_mass.is_finite() || tri_mass <= 0.0 || dm_inv.iter().any(|v| !v.is_finite()) {
            return Err(Mesh2DError::InvalidInput { what: "rest mass or inverse" });
        }
        push(&mut self.tri_dm_inv, dm_inv)?;
        push(&mut self.tri_rest_area, area)?;
        Ok(tri_mass.max(1e-6) / 3.0)
    }
}

fn compute_rest_mechanics(mesh: &mut ClothMesh<'_>, patterns: &PatternSet<'_>) -> Result<(), Mesh2DError> {
    let n_verts = mesh.pos.len();
    for m in mesh.inv_mass.iter_mut() {
        *m = 0.0; // accumulate real mass first, then invert
    }
    mesh.tri_dm_inv.clear();
    mesh.tri_rest_area.clear();

    for ti in 0..mesh.triangles.len() {
        let [a, b, c] = mesh.triangles[ti];
        let v_mass = mesh.append_rest_triangle(ti, patterns)?;
        mesh.inv_mass[a as usize] += v_mass;
        mesh.inv_mass[b as usize] += v_mass;
        mesh.inv_mass[c as usize] += v_mass;
    }

    for i in 0..n_verts {
        let m = mesh.inv_mass[i];
        if !m.is_finite() || m <= 0.0 {
            return Err(Mesh2DError::InvalidInput { what: "vertex mass" });
        }
        mesh.inv_mass[i] = 1.0 / m;
    }
    Ok(())
}

fn mark_open_borders(mesh: &mut ClothMesh<'_>) {
    for flag in mesh.is_open_border.iter_mut() {
        *flag = false;
    }
    for p in mesh.panels.iter() {
        for i in 0..=p.nu {
            mesh.is_open_border[p.grid_vertex(i, 0) as usize] = true;
            mesh.is_open_border[p.grid_vertex(i, p.nv) as usize] = true;
        }
        for j in 0..=p.nv {
            mesh.is_open_border[p.grid_vertex(0, j) as usize] = true;
            mesh.is_open_border[p.grid_vertex(p.nu, j) as usize] = true;
        }
    }
    for pair in mesh.seam_pairs.iter() {
        if pair.weld {
            mesh.is_open_border[pair.a as usize] = false;
            mesh.is_open_border[pair.b as usize] = false;
        }
    }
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
) -> Result<Vec<HalfEdge, Alloc<'s>>, Mesh2DError> {
    if triangles.len() > MAX_ELEMENTS {
        return Err(Mesh2DError::SizeOverflow);
    }
    let mut edges = Vec::new_in(scratch);
    for (ti, &[a, b, c]) in triangles.iter().enumerate() {
        let (a, b, c) = if let Some(rep) = weld {
            let (ra, rb, rc) = (rep[a as usize], rep[b as usize], rep[c as usize]);
            if ra == rb || rb == rc || rc == ra {
                continue;
            }
            (ra, rb, rc)
        } else {
            (a, b, c)
        };
        for (v0, v1, opp) in [(a, b, c), (b, c, a), (c, a, b)] {
            let (lo, hi) = if v0 < v1 { (v0, v1) } else { (v1, v0) };
            push(&mut edges, HalfEdge { lo, hi, v0, v1, opp, tri: ti as u32 })?;
        }
    }
    edges.sort_unstable_by(|x, y| (x.lo, x.hi, x.tri).cmp(&(y.lo, y.hi, y.tri)));
    Ok(edges)
}

/// Build deterministic interior dihedral bending hinges across the current `weld_rep` topology.
/// Called both before sewing (intra-panel) and immediately after topological seam welding (so
/// cloth bends smoothly across sewn seams too!).
pub fn rebuild_bending_hinges(mesh: &mut ClothMesh<'_>, patterns: &PatternSet<'_>) -> Result<(), Mesh2DError> {
    mesh.validate_topology(patterns)?;
    mesh.hinges.clear();
    let alloc = *mesh.hinges.allocator();

    let edges = collect_half_edges(&mesh.triangles, Some(&mesh.weld_rep), alloc)?;

    // Invert the seam membership once, preserving first-seam priority at junctions.
    let mut folds = Vec::new_in(alloc);
    for pair in mesh.seam_pairs.iter() {
        let angle = patterns.seams[pair.seam_idx as usize].fold_angle_rad;
        if !angle.is_finite() {
            return Err(Mesh2DError::InvalidInput { what: "fold angle" });
        }
        if angle != 0.0 {
            push(&mut folds, (mesh.weld_rep[pair.a as usize], pair.seam_idx))?;
        }
    }
    folds.sort_unstable();
    let mut i = 0usize;
    while i + 1 < edges.len() {
        let e0 = edges[i];
        let e1 = edges[i + 1];
        if e0.lo == e1.lo && e0.hi == e1.hi {
            // Skip non-manifold triples if any.
            let mut end = i + 2;
            while end < edges.len() && edges[end].lo == e0.lo && edges[end].hi == e0.hi {
                end += 1;
            }
            if end == i + 2 && e0.opp != e1.opp {
                let fab0 = mesh.tri_fabric[e0.tri as usize] as usize;
                let fab1 = mesh.tri_fabric[e1.tri as usize] as usize;
                let k0 = patterns.fabrics[fab0].bending_stiffness;
                let k1 = patterns.fabrics[fab1].bending_stiffness;
                if !k0.is_finite() || !k1.is_finite() || k0 < 0.0 || k1 < 0.0 {
                    return Err(Mesh2DError::InvalidInput { what: "bending stiffness" });
                }
                let stiffness = 0.5 * k0 + 0.5 * k1;
                // Orient so (v0, v1, v2) and (v1, v0, v3) share the edge consistently.
                let (v0, v1, v2, v3) = (e0.v0, e0.v1, e0.opp, e1.opp);
                let rest_angle = lookup_seam_fold_angle(&folds, patterns, e0.lo, e0.hi);
                push(&mut mesh.hinges, BendingHinge { v0, v1, v2, v3, rest_angle, stiffness })?;
            }
            i = end;
        } else {
            i += 1;
        }
    }
    Ok(())
}

fn lookup_seam_fold_angle(folds: &[(u32, u32)], patterns: &PatternSet<'_>, lo: u32, hi: u32) -> f64 {
    let start = folds.partition_point(|&(v, _)| v < lo);
    for &(v, seam) in &folds[start..] {
        if v != lo {
            break;
        }
        if folds.binary_search(&(hi, seam)).is_ok() {
            return patterns.seams[seam as usize].fold_angle_rad;
        }
    }
    0.0
}

/// Recompute area-weighted smooth vertex normals across welded representatives.
/// Invalid topology leaves zero normals, signalling that no normal field exists.
pub fn recompute_normals(mesh: &mut ClothMesh<'_>) {
    for n in mesh.normals.iter_mut() {
        *n = Vec3::ZERO;
    }
    let count = mesh.pos.len();
    if mesh.normals.len() != count || mesh.weld_rep.len() != count
        || mesh.weld_rep.iter().any(|&r| mesh.weld_rep.get(r as usize) != Some(&r))
        || mesh.triangles.iter().any(|tri| tri.iter().any(|&v| v as usize >= count))
    {
        return;
    }
    for &[a, b, c] in mesh.triangles.iter() {
        let ra = mesh.weld_rep[a as usize] as usize;
        let rb = mesh.weld_rep[b as usize] as usize;
        let rc = mesh.weld_rep[c as usize] as usize;
        let pa = mesh.pos[ra];
        let pb = mesh.pos[rb];
        let pc = mesh.pos[rc];
        let fnrm = (pb - pa).cross(pc - pa);
        if !finite_point(fnrm) {
            mesh.normals.fill(Vec3::ZERO);
            return;
        }
        mesh.normals[ra] = mesh.normals[ra] + fnrm;
        mesh.normals[rb] = mesh.normals[rb] + fnrm;
        mesh.normals[rc] = mesh.normals[rc] + fnrm;
    }
    for i in 0..mesh.normals.len() {
        let r = mesh.weld_rep[i] as usize;
        if i != r {
            continue;
        }
        let n = mesh.normals[r];
        let len = n.length();
        if !len.is_finite() {
            mesh.normals.fill(Vec3::ZERO);
            return;
        }
        mesh.normals[i] = if len > 1e-12 { n * (1.0 / len) } else { Vec3::new(0.0, 0.0, -1.0) };
    }
    for (i, &r) in mesh.weld_rep.iter().enumerate() {
        mesh.normals[i] = mesh.normals[r as usize];
    }
}

/// Sample bilinearly interpolated `(position, outward_normal, tangent_u, tangent_v)` at normalized
/// coordinates `(s, t) in [0, 1]^2` on `panel_slice` of a draped [`ClothMesh`].
/// A zero frame signals an invalid sample or a non-representable result.
pub fn sample_panel_frame(mesh: &ClothMesh<'_>, panel: &PanelSlice, s: f64, t: f64) -> (Vec3, Vec3, Vec3, Vec3) {
    let invalid = (Vec3::ZERO, Vec3::ZERO, Vec3::ZERO, Vec3::ZERO);
    if !s.is_finite() || !t.is_finite() || !panel.valid_grid(mesh.weld_rep.len()) {
        return invalid;
    }
    let su = (s.clamp(0.0, 1.0) * (panel.nu as f64)).min((panel.nu as f64) - 1e-9).max(0.0);
    let tv = (t.clamp(0.0, 1.0) * (panel.nv as f64)).min((panel.nv as f64) - 1e-9).max(0.0);
    let i0 = (su as u32).min(panel.nu.saturating_sub(1));
    let j0 = (tv as u32).min(panel.nv.saturating_sub(1));
    let fx = su - (i0 as f64);
    let fy = tv - (j0 as f64);

    let g = |i: u32, j: u32| -> Option<(Vec3, Vec3)> {
        let v = mesh.weld_rep[panel.grid_vertex(i, j) as usize] as usize;
        Some((*mesh.pos.get(v)?, *mesh.normals.get(v)?))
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
