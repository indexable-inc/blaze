//! Post-drape Blender-free garment tailoring and assembly:
//! 1. **Flat-felled seam trench relief**: subtly indents sewn seam lines (`0.6–1.2 mm`) so
//!    hardware path-tracing catches crisp, realistic stitched seam shadows.
//! 2. **Rim-aware physical fabric solidify**: gives open collars, cuffs, plackets, and hems real
//!    physical sheet thickness (`1.2–2.2 mm`) and optional contrasting inner lining (`mat_cordura`),
//!    without creating heavy double-sided inner walls across occluded areas.
//! 3. **Parametric 3D pockets, flaps & storm plackets**: constructed directly from the single-sided
//!    draped outer panel surface via `sample_panel_frame(s, t)` along smooth outward normals —
//!    completely eliminating shrinkwrap origami!
//! 4. **Rigid CAD hardware mounting**: places snap buttons, zipper rails/pulls, and Cobra belt
//!    buckles rigidly in the draped surface tangent frame `(T, B, N)`, tagged with a single rigid
//!    anchor point so animation never stretches or shears metal hardware!

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::{Vec2, Vec3, cos, sin};
use blaze_own::{Alloc, AllocFailure, DropWith, cap};

use crate::grain::FabricGrain;
use crate::mesh2d::{ClothMesh, Mesh2DError, PanelSlice, at as column, sample_panel_frame};
use crate::pattern::{HardwareKind, HardwareMount, PatternSet, SurfacePatchSpec};
use crate::{ClothError, MAX_ELEMENTS, Scratch, at, at_mut, push, push_in};

pub(crate) fn finite_point(p: Vec3) -> bool {
    p.x.is_finite() && p.y.is_finite() && p.z.is_finite()
}

pub(crate) fn finite_uv(p: Vec2) -> bool {
    p.x.is_finite() && p.y.is_finite()
}

fn fabric_id(index: usize) -> Result<u16, Mesh2DError> {
    u16::try_from(index).map_err(Mesh2DError::from)
}

/// Semantic kind of a named garment panel or tailoring detail inside [`GarmentMesh`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PanelKind {
    PatternPiece,
    RimLining,
    SurfacePatch,
    Hardware,
}

impl PanelKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PatternPiece => "pattern_piece",
            Self::RimLining => "rim_lining",
            Self::SurfacePatch => "surface_patch",
            Self::Hardware => "hardware",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "pattern_piece" => Some(Self::PatternPiece),
            "rim_lining" => Some(Self::RimLining),
            "surface_patch" => Some(Self::SurfacePatch),
            "hardware" => Some(Self::Hardware),
            _ => None,
        }
    }
}

/// Metadata for one named garment panel or tailoring detail inside [`GarmentMesh`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PanelMeta {
    pub id: u16,
    pub name: &'static str,
    pub kind: PanelKind,
    pub layer: u8,
    pub fabric_idx: u16,
    /// Optional host pattern piece name (for pockets, flaps, rim linings, hardware) so clicking
    /// a detail jumps straight to both the patch AND its parent CAD pattern piece!
    pub host_panel: Option<&'static str>,
}

/// Final render-ready garment mesh with UVs, smooth normals, baked cloth intelligence (`COLOR_0`),
/// material roles, grain-aligned physical rest coordinates (`rest_pos_m`), named panel metadata,
/// and optional rigid skinning anchor points (for metal hardware / buckles).
///
/// `colors` RGBA8 semantics (consumed directly by ASTRA's Blaze GPU human and skin shaders):
/// - `R`: fold-ridge & seam wear / edge desaturation (`0..255`)
/// - `G`: baked cloth micro-AO (`255` = open, lower inside deep fold troughs, seams & flap undercuts)
/// - `B`: contrast topstitch thread & bar-tack mask (`0..255`)
/// - `A`: cloth live-dynamics mobility (`0` = rigid hardware/anchored, `255` = free draped hem/folds)
pub struct GarmentMesh<'a> {
    storage: crate::Storage<'a, GarmentColumns>,
}

/// All vertex, triangle and panel columns share the garment's grant.
#[blaze::linear]
pub struct GarmentColumns {
    pub triangles: cap::Vec<[u32; 3]>,
    /// Material/fabric index into the pattern's fabrics.
    pub tri_fabric: cap::Vec<u16>,
    /// Dressing layer (undershirt, trousers, jacket or trim).
    pub tri_layer: cap::Vec<u8>,
    /// Per-triangle panel ID indexing into `panels`.
    pub tri_panel: cap::Vec<u16>,
    pub positions: cap::Vec<Vec3>,
    pub normals: cap::Vec<Vec3>,
    pub uvs: cap::Vec<Vec2>,
    /// Undeformed 2D physical pattern coordinates in **metres** aligned to the fabric's
    /// `(weft, warp)` grain frame (rotated by `-grain_angle_rad` so `+x` = weft, `+y` = warp) —
    /// strictly independent of texture UVs (`uvs` / `TEXCOORD_0`)!
    pub rest_pos_m: cap::Vec<Vec2>,
    /// Baked per-vertex cloth intelligence (`COLOR_0`: `[wear, micro_ao, topstitch, mobility]`).
    pub colors: cap::Vec<[u8; 4]>,
    /// If `Some(anchor)`, skinning samples weights at `anchor` uniformly (rigid hardware);
    /// if `None`, skinning samples smoothly at the vertex's own position + Laplacian smooths.
    pub rigid_anchor: cap::Vec<Option<Vec3>>,
    /// Named garment panels, rim linings, surface patches, and hardware pieces.
    pub panels: cap::Vec<PanelMeta>,
    /// Canonical topological vertex representative (`weld_rep[v] <= v`) linking UV-split sewn seam
    /// vertices into one continuous watertight manifold across Loop subdivision, skinning, normal
    /// computation, curvature baking, PSD morph deltas, and automated seam integrity checks!
    pub weld_rep: cap::Vec<u32>,
}

impl<'a> DropWith<Alloc<'a>> for GarmentColumns {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.triangles.drop_with(alloc);
        self.tri_fabric.drop_with(alloc);
        self.tri_layer.drop_with(alloc);
        self.tri_panel.drop_with(alloc);
        self.positions.drop_with(alloc);
        self.normals.drop_with(alloc);
        self.uvs.drop_with(alloc);
        self.rest_pos_m.drop_with(alloc);
        self.colors.drop_with(alloc);
        self.rigid_anchor.drop_with(alloc);
        self.panels.drop_with(alloc);
        self.weld_rep.drop_with(alloc);
    }
}

impl<'a> GarmentMesh<'a> {
    pub fn get(&self) -> &GarmentColumns {
        &self.storage.0
    }

    pub fn new(alloc: Alloc<'a>) -> Self {
        let columns = GarmentColumns {
            positions: cap::Vec::new(),
            normals: cap::Vec::new(),
            uvs: cap::Vec::new(),
            rest_pos_m: cap::Vec::new(),
            colors: cap::Vec::new(),
            rigid_anchor: cap::Vec::new(),
            panels: cap::Vec::new(),
            weld_rep: cap::Vec::new(),
            triangles: cap::Vec::new(),
            tri_fabric: cap::Vec::new(),
            tri_layer: cap::Vec::new(),
            tri_panel: cap::Vec::new(),
        };
        Self { storage: crate::owned(columns, alloc) }
    }

    pub(crate) fn columns_mut(&mut self) -> &mut GarmentColumns {
        &mut self.storage.0
    }

    pub(crate) fn allocator(&self) -> Alloc<'a> {
        self.storage.1
    }

    pub(crate) fn reserve_vertices(&mut self, count: usize) -> Result<(), AllocFailure> {
        with alloc = self.allocator() {
            let columns = self.columns_mut();
            columns.positions.try_reserve(count)?;
            columns.normals.try_reserve(count)?;
            columns.uvs.try_reserve(count)?;
            columns.rest_pos_m.try_reserve(count)?;
            columns.colors.try_reserve(count)?;
            columns.rigid_anchor.try_reserve(count)?;
            columns.weld_rep.try_reserve(count)
        }
    }

    pub(crate) fn reserve_triangles(&mut self, count: usize, with_panels: bool) -> Result<(), AllocFailure> {
        with alloc = self.allocator() {
            let columns = self.columns_mut();
            columns.triangles.try_reserve(count)?;
            columns.tri_fabric.try_reserve(count)?;
            columns.tri_layer.try_reserve(count)?;
            if with_panels {
                columns.tri_panel.try_reserve(count)?;
            }
            Ok(())
        }
    }

    /// Empty weld metadata denotes identity. Otherwise every index resolves in one hop.
    pub(crate) fn valid_topology(&self) -> bool {
        let columns = self.get();
        let n = columns.positions.len();
        n <= MAX_ELEMENTS
            && columns.triangles.len() <= MAX_ELEMENTS
            && columns.positions.iter().all(|&p| finite_point(p))
            && (columns.weld_rep.is_empty() || (columns.weld_rep.len() == n
                && columns.weld_rep.iter().enumerate().all(|(i, &r)| {
                    idx(r) <= i && columns.weld_rep.get(idx(r)) == Some(&r)
                })))
            && columns.triangles.iter().all(|tri| tri.iter().all(|&v| idx(v) < n))
    }

    pub(crate) fn valid_panel_assignments(&self) -> bool {
        let columns = self.get();
        columns.tri_panel.len() == columns.triangles.len()
            && columns.panels.iter().enumerate().all(|(i, p)| usize::from(p.id) == i)
            && columns.tri_panel.iter().all(|&id| usize::from(id) < columns.panels.len())
    }

    fn next_vertex(&self) -> Result<u32, Mesh2DError> {
        u32::try_from(self.get().positions.len()).map_err(Mesh2DError::from)
    }

    pub(crate) fn append_vertex(
        &mut self,
        position: Vec3,
        normal: Vec3,
        (uv, rest): (Vec2, Vec2),
        color: [u8; 4],
        anchor: Option<Vec3>,
        weld: u32,
    ) -> Result<(), AllocFailure> {
        if self.get().positions.len() >= MAX_ELEMENTS {
            return Err(AllocFailure::CapacityOverflow {
                what: "garment vertex index", len: self.get().positions.len(), additional: 1,
            });
        }
        self.reserve_vertices(1)?;
        let alloc = self.allocator();
        let columns = self.columns_mut();
        push_in(&mut columns.positions, position, alloc)?;
        push_in(&mut columns.normals, normal, alloc)?;
        push_in(&mut columns.uvs, uv, alloc)?;
        push_in(&mut columns.rest_pos_m, rest, alloc)?;
        push_in(&mut columns.colors, color, alloc)?;
        push_in(&mut columns.rigid_anchor, anchor, alloc)?;
        push_in(&mut columns.weld_rep, weld, alloc)
    }

    pub(crate) fn append_triangle(
        &mut self,
        tri: [u32; 3],
        fabric: u16,
        layer: u8,
        panel: Option<u16>,
    ) -> Result<(), AllocFailure> {
        if self.get().triangles.len() >= MAX_ELEMENTS {
            return Err(AllocFailure::CapacityOverflow {
                what: "garment triangle index", len: self.get().triangles.len(), additional: 1,
            });
        }
        self.reserve_triangles(1, panel.is_some())?;
        let alloc = self.allocator();
        let columns = self.columns_mut();
        push_in(&mut columns.triangles, tri, alloc)?;
        push_in(&mut columns.tri_fabric, fabric, alloc)?;
        push_in(&mut columns.tri_layer, layer, alloc)?;
        if let Some(id) = panel {
            push_in(&mut columns.tri_panel, id, alloc)?;
        }
        Ok(())
    }

    fn append_quad(
        &mut self,
        [a, b, c, d]: [u32; 4],
        flip: bool,
        fabric: u16,
        layer: u8,
        panel: u16,
    ) -> Result<(), AllocFailure> {
        let (first, second) = if flip { ([a, c, b], [a, d, c]) } else { ([a, b, c], [a, c, d]) };
        self.append_triangle(first, fabric, layer, Some(panel))?;
        self.append_triangle(second, fabric, layer, Some(panel))
    }

    /// Register a new named panel in [`GarmentColumns::panels`] and return its assigned panel ID.
    pub fn register_panel(
        &mut self,
        name: &'static str,
        kind: PanelKind,
        layer: u8,
        fabric_idx: u16,
        host_panel: Option<&'static str>,
    ) -> Result<u16, AllocFailure> {
        let id = crate::checked_int::<u16, _>(self.get().panels.len(), AllocFailure::CapacityOverflow {
            what: "garment panel index", len: self.get().panels.len(), additional: 1,
        })?;
        let alloc = self.allocator();
        push_in(&mut self.columns_mut().panels, PanelMeta { id, name, kind, layer, fabric_idx, host_panel }, alloc)?;
        Ok(id)
    }

    #[inline]
    pub fn weld_of(&self, v: u32) -> u32 {
        self.get().weld_rep.get(idx(v)).copied().unwrap_or(v)
    }

    /// Append a draped [`ClothMesh`] with flat-felled seam trench relief, rim-aware solidify
    /// (clean physical thickness on hems/collars/cuffs), and all attached 3D surface patches
    /// (pockets, flaps, plackets) & rigid hardware mounts defined in `patterns`.
    pub fn append_draped_layer(
        &mut self,
        cloth: &ClothMesh<'_>,
        patterns: &PatternSet<'_>,
        solidify_rim_rings: u32,
        scratch: Alloc<'_>,
    ) -> Result<(), Mesh2DError> {
        cloth.get().validate_topology(patterns)?;
        let columns = self.get();
        let v = columns.positions.len();
        let t = columns.triangles.len();
        let p = columns.panels.len();
        if !self.valid_topology() || !self.valid_panel_assignments()
            || columns.normals.len() != v || columns.uvs.len() != v || columns.rest_pos_m.len() != v
            || columns.colors.len() != v || columns.rigid_anchor.len() != v || columns.weld_rep.len() != v
            || columns.tri_fabric.len() != t || columns.tri_layer.len() != t
        {
            return Err(Mesh2DError::InvalidTopology);
        }
        // An append can fail between any two column writes. Publish a complete layer or
        // restore every column to its original length, including lazily registered rims.
        let result = self.emit_layer(cloth, patterns, solidify_rim_rings, scratch).and_then(|()| {
            let columns = self.get();
            if !columns.positions.iter().skip(v).all(|&x| finite_point(x))
                || !columns.normals.iter().skip(v).all(|&x| finite_point(x))
                || !columns.uvs.iter().skip(v).all(|&x| finite_uv(x))
                || !columns.rest_pos_m.iter().skip(v).all(|&x| finite_uv(x))
                || !columns.rigid_anchor.iter().skip(v).flatten().all(|&x| finite_point(x))
            {
                return Err(Mesh2DError::InvalidInput { what: "non-finite draped layer" });
            }
            Ok(())
        });
        if result.is_err() {
            let columns = self.columns_mut();
            columns.positions.truncate(v);
            columns.normals.truncate(v);
            columns.uvs.truncate(v);
            columns.rest_pos_m.truncate(v);
            columns.colors.truncate(v);
            columns.rigid_anchor.truncate(v);
            columns.weld_rep.truncate(v);
            columns.panels.truncate(p);
            columns.triangles.truncate(t);
            columns.tri_fabric.truncate(t);
            columns.tri_layer.truncate(t);
            columns.tri_panel.truncate(t);
        }
        result
    }

    fn emit_layer(
        &mut self,
        cloth: &ClothMesh<'_>,
        patterns: &PatternSet<'_>,
        solidify_rim_rings: u32,
        scratch: Alloc<'_>,
    ) -> Result<(), Mesh2DError> {
        let drape = cloth.get();
        let n_src = drape.pos.len();
        if n_src > MAX_ELEMENTS - self.get().positions.len()
            || drape.triangles.len() > MAX_ELEMENTS - self.get().triangles.len()
            || patterns.get().panels.len() > MAX_ELEMENTS
        {
            return Err(Mesh2DError::SizeOverflow);
        }
        let base_v = self.next_vertex()?;
        if drape.weld_rep.iter().enumerate().any(|(i, &r)| idx(r) > i)
            || !drape.pos.iter().all(|&p| finite_point(p))
            || !drape.normals.iter().all(|&p| finite_point(p))
            || !drape.rest_uv_m.iter().all(|&p| finite_uv(p))
            || !drape.seam_depth_m.iter().all(|d| d.is_finite())
            || !drape.inv_mass.iter().all(|w| w.is_finite())
        {
            return Err(Mesh2DError::InvalidInput { what: "draped vertex or weld" });
        }
        let mut grains = Scratch::new(scratch);
        for spec in patterns.get().panels.iter() {
            push(&mut grains, (spec.name, spec.grain))?;
        }
        grains.as_mut_slice().sort_unstable_by_key(|&(name, _)| name);
        for pair in grains.as_slice().windows(2) {
            let &[left, right] = pair else { return Err(Mesh2DError::InvalidTopology) };
            if left.0 == right.0 {
                return Err(Mesh2DError::DuplicatePanel { panel: left.0 });
            }
        }
        let mut hosts = Scratch::new(scratch);
        for (idx, panel) in drape.panels.iter().enumerate() {
            push(&mut hosts, (panel.name, idx))?;
        }
        hosts.as_mut_slice().sort_unstable();
        for pair in hosts.as_slice().windows(2) {
            let &[left, right] = pair else { return Err(Mesh2DError::InvalidTopology) };
            if left.0 == right.0 {
                return Err(Mesh2DError::DuplicatePanel { panel: left.0 });
            }
        }
        let host = |name: &'static str| -> Result<Option<usize>, Mesh2DError> {
            match hosts.as_slice().binary_search_by(|&(key, _)| key.cmp(name)) {
                Ok(idx) => Ok(Some(column(hosts.as_slice(), idx)?.1)),
                Err(_) if grains.as_slice().binary_search_by(|&(key, _)| key.cmp(name)).is_ok() => Ok(None),
                Err(_) => Err(Mesh2DError::MissingPanel { name }),
            }
        };
        let valid_fabric = |idx: usize| idx <= usize::from(u16::MAX) && idx < patterns.get().fabrics.len();

        // Register one PatternPiece PanelMeta per PanelSlice and cache each panel's FabricGrain.
        let mut panel_id_map = Scratch::new(scratch);
        let mut panel_grains = Scratch::new(scratch);
        for pslice in drape.panels.iter() {
            let pid = self.register_panel(
                pslice.name,
                PanelKind::PatternPiece,
                pslice.layer,
                fabric_id(pslice.fabric_idx)?,
                None,
            )?;
            push(&mut panel_id_map, pid)?;
            let Ok(idx) = grains.as_slice().binary_search_by(|&(name, _)| name.cmp(pslice.name)) else {
                return Err(Mesh2DError::MissingPanel { name: pslice.name });
            };
            let grain = column(grains.as_slice(), idx)?.1;
            if !grain.grain_angle_rad.is_finite() || !grain.uv_rotation_rad.is_finite()
                || !grain.uv_scale.iter().chain(grain.uv_offset.iter()).all(|x| x.is_finite())
            {
                return Err(Mesh2DError::InvalidInput { what: "panel grain transform" });
            }
            push(&mut panel_grains, grain)?;
        }

        // 1. Copy outer surface vertices with flat-felled seam trench relief + subtle deterministic
        //    seam micro-puckering evaluated strictly on the canonical welded root `r` so UV-split
        //    left/right seam twins stay bit-for-bit coincident (`0.000 mm` gap)!
        let mut seam_depth = Scratch::new(scratch);
        seam_depth.try_extend_from_slice(&drape.seam_depth_m)?;
        for (&root, &depth) in drape.weld_rep.iter().zip(drape.seam_depth_m.iter()) {
            let slot = seam_depth.as_mut_slice().get_mut(idx(root)).ok_or(Mesh2DError::InvalidTopology)?;
            *slot = (*slot).max(depth);
        }
        for (i, &root) in drape.weld_rep.iter().enumerate() {
            let r = idx(root);
            let nrm = column(&drape.normals, r)?;
            let trench = column(seam_depth.as_slice(), r)?;
            let uv_m_pt = column(&drape.rest_uv_m, i)?;
            let uv_m_rep = column(&drape.rest_uv_m, r)?;
            // Evaluate pucker strictly from canonical root `uv_m_rep` so both sides of a sewn seam
            // displace identically (never opposite signs!).
            let pucker = if trench > 1e-5 {
                let phase = (uv_m_rep.x + uv_m_rep.y) * 390.0;
                if !phase.is_finite() {
                    return Err(Mesh2DError::InvalidInput { what: "seam pucker phase" });
                }
                0.00035 * sin(phase) - 0.00025
            } else {
                0.0
            };
            let p = column(&drape.pos, r)? - nrm * (trench - pucker);
            let fab = column(&patterns.get().fabrics, usize::from(column(&drape.vert_fabric, i)?))?;
            let uv_m = fab.uv_meters.as_m().max(1e-4);
            let grain = column(panel_grains.as_slice(), usize::from(column(&drape.vert_panel, i)?))?;
            let uv = grain.to_texture_uv(uv_m_pt, uv_m);
            let rest_grain = grain.to_grain_rest(uv_m_pt);

            let is_seam = trench > 1e-5;
            let is_open = column(&drape.is_open_border, r)? && column(&drape.is_open_border, i)?;
            let wear_u8: u8 = if is_seam || is_open { 105 } else { 20 };
            let ao_u8: u8 = if is_seam { 175 } else { 255 };
            let stitch_u8: u8 = if is_seam { 242 } else if is_open { 185 } else { 0 };
            let mob_u8: u8 = if column(&drape.inv_mass, r)? <= 0.0 { 0 } else if is_open { 220 } else { 145 };

            self.append_vertex(
                p, nrm,
                (uv, rest_grain),
                [wear_u8, ao_u8, stitch_u8, mob_u8], None, base_v + root,
            )?;
        }

        for (ti, &[a, b, c]) in drape.triangles.iter().enumerate() {
            let local_p = usize::from(column(&drape.tri_panel, ti)?);
            let layer = column(&drape.panels, local_p)?.layer;
            let pid = column(panel_id_map.as_slice(), local_p)?;
            self.append_triangle([base_v + a, base_v + b, base_v + c], column(&drape.tri_fabric, ti)?, layer, Some(pid))?;
        }

        // 2. Rim-aware solidify: build a clean physical thickness rim + shallow inner facing
        //    (only `solidify_rim_rings` grid rings inward from open hems/cuffs/collar edges!) so
        //    open edges show crisp physical thickness and contrasting inner lining with ZERO inner
        //    poke-through across the body!
        if solidify_rim_rings > 0 {
            self.append_rim_solidify(cloth, patterns, panel_grains.as_slice(), solidify_rim_rings, scratch)?;
        }

        // 3. Build 3D pockets, flaps, storm plackets cleanly from the single-sided outer surface.
        for patch in patterns.get().patches.iter() {
            // Attachments for other dressing layers are intentionally omitted.
            if let Some(idx) = host(patch.panel)? {
                if !valid_fabric(patch.fabric_idx)
                    || !valid_fabric(patch.flap_fabric_idx.unwrap_or(patch.fabric_idx))
                    || ![patch.s_min, patch.s_max, patch.t_min, patch.t_max, patch.flap_fraction,
                        patch.bottom_chamfer].iter().all(|x| (0.0..=1.0).contains(x))
                    || patch.bottom_chamfer > 0.5 || patch.s_min >= patch.s_max || patch.t_min >= patch.t_max
                {
                    return Err(Mesh2DError::InvalidInput { what: "surface patch dimensions or fabric" });
                }
                self.append_surface_patch(cloth, drape.panels.get(idx).ok_or(Mesh2DError::InvalidTopology)?, patch, patterns)?;
            }
        }

        // 4. Mount rigid hardware (snaps, zipper pull/rail, belt buckle) in draped (T, B, N) frames.
        for hw in patterns.get().hardware.iter() {
            if let Some(idx) = host(hw.panel)? {
                if !valid_fabric(hw.fabric_idx) || !hw.s.is_finite() || !hw.t.is_finite() {
                    return Err(Mesh2DError::InvalidInput { what: "hardware mount or fabric" });
                }
                self.append_hardware(cloth, drape.panels.get(idx).ok_or(Mesh2DError::InvalidTopology)?, hw)?;
            }
        }

        Ok(())
    }

    fn append_rim_solidify(
        &mut self,
        cloth: &ClothMesh<'_>,
        patterns: &PatternSet<'_>,
        panel_grains: &[FabricGrain],
        rim_rings: u32,
        scratch: Alloc<'_>,
    ) -> Result<(), Mesh2DError> {
        let drape = cloth.get();
        let n_src = drape.pos.len();
        // Compute graph distance (in edge hops) from any open border vertex via deterministic BFS.
        let mut border_dist = Scratch::new(scratch);
        let mut queue = Scratch::new(scratch);
        let mut first = Scratch::new(scratch);
        for i in 0..n_src {
            let r = idx(column(&drape.weld_rep, i)?);
            let border = column(&drape.is_open_border, i)? || column(&drape.is_open_border, r)?;
            push(&mut border_dist, if border { 0u32 } else { u32::MAX })?;
            push(&mut first, usize::MAX)?;
            if border {
                push(&mut queue, i)?;
            }
        }
        // Each incidence is linked once, and visited at most once. Even a request for
        // u32::MAX rings terminates when the connected component has been exhausted.
        let mut next = Scratch::new(scratch);
        for tri in drape.triangles.iter() {
            for &v in tri {
                let slot = next.len();
                let head = first.as_mut_slice().get_mut(idx(v)).ok_or(Mesh2DError::InvalidTopology)?;
                push(&mut next, *head)?;
                *head = slot;
            }
        }
        for cursor in 0..n_src {
            if cursor == queue.len() {
                break;
            }
            let v = column(queue.as_slice(), cursor)?;
            let d = column(border_dist.as_slice(), v)?;
            if d >= rim_rings {
                break;
            }
            let mut slot = column(first.as_slice(), v)?;
            for _ in 0..next.len() {
                if slot == usize::MAX {
                    break;
                }
                for u in column(&drape.triangles, slot / 3)? {
                    let distance = border_dist.as_mut_slice().get_mut(idx(u)).ok_or(Mesh2DError::InvalidTopology)?;
                    if *distance == u32::MAX {
                        *distance = d + 1;
                        push(&mut queue, idx(u))?;
                    }
                }
                slot = column(next.as_slice(), slot)?;
            }
        }

        // Create inner offset vertices only for vertices within `rim_rings` of an open edge.
        let mut inner_map = Scratch::new(scratch);
        for _ in 0..n_src {
            push(&mut inner_map, u32::MAX)?;
        }
        let mut outer_map = Scratch::new(scratch);
        for _ in 0..n_src {
            push(&mut outer_map, u32::MAX)?;
        }

        for (i, &distance) in border_dist.as_slice().iter().enumerate() {
            if distance != u32::MAX && distance <= rim_rings {
                let r = idx(column(&drape.weld_rep, i)?);
                let nrm = column(&drape.normals, r)?;
                let fab = column(&patterns.get().fabrics, usize::from(column(&drape.vert_fabric, i)?))?;
                let thick = fab.thickness.as_m();
                let uv_m = fab.uv_meters.as_m().max(1e-4);
                let grain = column(panel_grains, usize::from(column(&drape.vert_panel, i)?))?;
                let rest = column(&drape.rest_uv_m, i)?;
                let uv = grain.to_texture_uv(rest, uv_m);
                let rest_grain = grain.to_grain_rest(rest);
                let p_out = column(&drape.pos, r)? - nrm * column(&drape.seam_depth_m, i)?;
                // Taper inner thickness smoothly to 0 at the inner rim edge so there is no step!
                let taper = 1.0 - (f64::from(distance) / (f64::from(rim_rings) + 1.0)) * 0.35;
                let p_in = p_out - nrm * (thick * taper);

                let oi = self.next_vertex()?;
                self.append_vertex(p_out, nrm, (uv, rest_grain), [110, 235, 160, 180], None, oi)?;
                *outer_map.as_mut_slice().get_mut(i).ok_or(Mesh2DError::InvalidTopology)? = oi;

                let ii = self.next_vertex()?;
                self.append_vertex(p_in, -nrm, (uv, rest_grain), [30, 125, 0, 160], None, ii)?;
                *inner_map.as_mut_slice().get_mut(i).ok_or(Mesh2DError::InvalidTopology)? = ii;
            }
        }

        // Lazily register one RimLining PanelMeta per panel that emits rim-solidified triangles.
        let mut rim_panel_ids = Scratch::new(scratch);
        for _ in 0..drape.panels.len() {
            push(&mut rim_panel_ids, None)?;
        }

        // Emit reversed inner-facing triangles within `rim_rings` of open borders.
        for (ti, &[a, b, c]) in drape.triangles.iter().enumerate() {
            let ia = column(inner_map.as_slice(), idx(a))?;
            let ib = column(inner_map.as_slice(), idx(b))?;
            let ic = column(inner_map.as_slice(), idx(c))?;
            if ia != u32::MAX && ib != u32::MAX && ic != u32::MAX {
                let p_idx = usize::from(column(&drape.tri_panel, ti)?);
                let panel = column(&drape.panels, p_idx)?;
                let inner_fab = fabric_id(panel.lining_fabric_idx.unwrap_or(panel.fabric_idx))?;
                let rim_slot = rim_panel_ids.as_mut_slice().get_mut(p_idx).ok_or(Mesh2DError::InvalidTopology)?;
                let rim_pid = if let Some(id) = *rim_slot {
                    id
                } else {
                    let id = self.register_panel(
                        panel.name,
                        PanelKind::RimLining,
                        panel.layer,
                        inner_fab,
                        Some(panel.name),
                    )?;
                    *rim_slot = Some(id);
                    id
                };
                self.append_triangle([ia, ic, ib], inner_fab, panel.layer, Some(rim_pid))?;
            }
        }

        // Stitch open boundary edges with clean bevelled rim quads connecting outer -> inner.
        for (p_idx, panel) in drape.panels.iter().enumerate() {
            let fab = fabric_id(panel.fabric_idx)?;
            let layer = panel.layer;
            let inner_fab = fabric_id(panel.lining_fabric_idx.unwrap_or(panel.fabric_idx))?;
            // Walk all 4 borders in CCW outer order.
            let mut stitch_edge = |u: u32, v: u32, s: &mut Self| -> Result<(), Mesh2DError> {
                if !column(&drape.is_open_border, idx(u))? || !column(&drape.is_open_border, idx(v))? {
                    return Ok(());
                }
                let ou = column(outer_map.as_slice(), idx(u))?;
                let ov = column(outer_map.as_slice(), idx(v))?;
                let iu = column(inner_map.as_slice(), idx(u))?;
                let iv = column(inner_map.as_slice(), idx(v))?;
                if ou == u32::MAX || ov == u32::MAX || iu == u32::MAX || iv == u32::MAX {
                    return Ok(());
                }
                let rim_slot = rim_panel_ids.as_mut_slice().get_mut(p_idx).ok_or(Mesh2DError::InvalidTopology)?;
                let rim_pid = if let Some(id) = *rim_slot {
                    id
                } else {
                    let id = s.register_panel(
                        panel.name,
                        PanelKind::RimLining,
                        layer,
                        inner_fab,
                        Some(panel.name),
                    )?;
                    *rim_slot = Some(id);
                    id
                };
                let (oe0, oe1, ie0, ie1) = if panel.flip_normal {
                    (ov, ou, iv, iu)
                } else {
                    (ou, ov, iu, iv)
                };
                s.append_triangle([oe0, ie0, ie1], fab, layer, Some(rim_pid))?;
                s.append_triangle([oe0, ie1, oe1], fab, layer, Some(rim_pid))?;
                Ok(())
            };

            for i in 0..panel.nu {
                stitch_edge(panel.grid_vertex(i, 0), panel.grid_vertex(i + 1, 0), self)?;
                stitch_edge(panel.grid_vertex(panel.nu - i, panel.nv), panel.grid_vertex(panel.nu - i - 1, panel.nv), self)?;
            }
            for j in 0..panel.nv {
                stitch_edge(panel.grid_vertex(panel.nu, j), panel.grid_vertex(panel.nu, j + 1), self)?;
                stitch_edge(panel.grid_vertex(0, panel.nv - j), panel.grid_vertex(0, panel.nv - j - 1), self)?;
            }
        }
        Ok(())
    }

    /// Build a crisp, architectural 3D bellows pocket (with optional central vertical box-pleat,
    /// sharp folded gusset side walls, and a real detached overhanging flap casting a sharp shadow
    /// undercut gap!) OR a flat stitched storm placket / Cordura reinforcement panel — ZERO rubber
    /// pillow blobs!
    fn append_surface_patch(
        &mut self,
        cloth: &ClothMesh<'_>,
        panel: &PanelSlice,
        spec: &SurfacePatchSpec,
        patterns: &PatternSet<'_>,
    ) -> Result<(), Mesh2DError> {
        let depth_m = spec.depth.as_m();
        let crown_m = spec.crown.as_m();
        let fab_idx = fabric_id(spec.fabric_idx)?;
        let uv_m = column(&patterns.get().fabrics, spec.fabric_idx)?.uv_meters.as_m().max(1e-4);
        let body_pid = self.register_panel(spec.name, PanelKind::SurfacePatch, 3, fab_idx, Some(panel.name))?;

        // Emit crisp architectural pocket body / flat stitched panel (sharp split-normal gusset walls!).
        let body_t_max = if spec.flap_fraction > 0.01 {
            spec.t_max - (spec.t_max - spec.t_min) * (spec.flap_fraction * 0.25)
        } else {
            spec.t_max
        };
        self.emit_tailored_panel(
            cloth,
            panel,
            spec.s_min,
            spec.s_max,
            spec.t_min,
            body_t_max,
            0.0022,
            depth_m + 0.0020,
            crown_m,
            spec.bottom_chamfer,
            spec.box_pleat,
            false,
            fab_idx,
            uv_m,
            3,
            body_pid,
        )?;

        // Optional detached overhanging pocket flap with real 3.5 mm undercut shadow gap!
        if spec.flap_fraction > 0.01 {
            let flap_fab = fabric_id(spec.flap_fabric_idx.unwrap_or(spec.fabric_idx))?;
            let flap_pid = if flap_fab == fab_idx {
                body_pid
            } else {
                self.register_panel(spec.name, PanelKind::SurfacePatch, 3, flap_fab, Some(panel.name))?
            };
            let flap_uv_m = column(&patterns.get().fabrics, usize::from(flap_fab))?.uv_meters.as_m().max(1e-4);
            let flap_t_min = spec.t_max - (spec.t_max - spec.t_min) * spec.flap_fraction;
            let flap_over_s = 0.018 * (spec.s_max - spec.s_min);
            self.emit_tailored_panel(
                cloth,
                panel,
                spec.s_min - flap_over_s,
                spec.s_max + flap_over_s,
                flap_t_min,
                spec.t_max + 0.006 * (spec.t_max - spec.t_min),
                depth_m + 0.0018,
                depth_m + 0.0052,
                crown_m * 0.20,
                spec.bottom_chamfer * 1.15,
                false,
                true,
                flap_fab,
                flap_uv_m,
                3,
                flap_pid,
            )?;
        }
        Ok(())
    }

    fn emit_tailored_panel(
        &mut self,
        cloth: &ClothMesh<'_>,
        panel: &PanelSlice,
        s_min: f64,
        s_max: f64,
        t_min: f64,
        t_max: f64,
        base_lift_m: f64,
        top_lift_m: f64,
        crown_m: f64,
        bottom_chamfer: f64,
        box_pleat: bool,
        is_flap: bool,
        fabric_idx: u16,
        uv_m: f64,
        layer: u8,
        panel_id: u16,
    ) -> Result<(), Mesh2DError> {
        const NU: u32 = 12;
        const NV: u32 = 12;
        #[derive(Clone, Copy)]
        struct PatchPoint {
            top: u32,
            bottom: u32,
            top_pos: Vec3,
            bottom_pos: Vec3,
            normal: Vec3,
            uv: Vec2,
            rest: Vec2,
            flip: bool,
        }
        let empty = PatchPoint {
            top: 0, bottom: 0,
            top_pos: Vec3::ZERO, bottom_pos: Vec3::ZERO, normal: Vec3::ZERO,
            uv: Vec2::new(0.0, 0.0), rest: Vec2::new(0.0, 0.0), flip: false,
        };
        let mut grid = [[empty; idx(NU) + 1]; idx(NV) + 1];
        for j in 0..=NV {
            let fv = f64::from(j) / f64::from(NV);
            let row = grid.get_mut(idx(j)).ok_or(Mesh2DError::InvalidTopology)?;
            for i in 0..=NU {
                let fu = f64::from(i) / f64::from(NU);
                let mut su = fu;
                let sv = fv;
                if bottom_chamfer > 0.01 && fv < bottom_chamfer {
                    let inset = (bottom_chamfer - fv) * 0.85;
                    su = su.max(inset).min(1.0 - inset);
                }
                let s = (s_min + (s_max - s_min) * su).clamp(0.0, 1.0);
                let tt = (t_min + (t_max - t_min) * sv).clamp(0.0, 1.0);
                let (pos, nrm, _, _) = sample_panel_frame(cloth, panel, s, tt);
                if nrm == Vec3::ZERO {
                    return Err(Mesh2DError::InvalidInput { what: "surface patch frame" });
                }

                // Taut architectural canvas face (NOT a rubber balloon!):
                // - Subtle flat-topped bevel right at the stitched perimeter (5% inset)
                // - Optional crisp central military box-pleat channel (`fu` near 0.5)
                // - For detached flaps: hinges cleanly from the top stitch line (`fv = 1.0`) and
                //   hovers with a crisp air gap at the lower lip (`fv = 0.0`) casting a real shadow!
                let mut h_top;
                let mut h_bot = base_lift_m;
                if is_flap {
                    // Hinge smoothly from garment surface at top (`fv = 1.0`) out over pocket body!
                    let hinge = (1.0 - fv).clamp(0.0, 1.0);
                    let arch = 1.0 - (1.0 - hinge) * (1.0 - hinge) * (1.0 - hinge);
                    h_top = 0.0024 + (top_lift_m - 0.0024) * arch;
                    // Underside of flap stays 2.2 mm below outer flap surface -> real crisp hanging lip!
                    h_bot = (h_top - 0.0022).max(0.0018);
                } else {
                    // Subtle center crown (very restrained: crisp canvas, not marshmallow).
                    let bulge = sin(fu * core::f64::consts::PI) * sin(fv * core::f64::consts::PI);
                    h_top = top_lift_m + crown_m * 0.45 * bulge;
                    // Crisp stitched border tuck right on the perimeter ring (`i==0||i==NU||j==0||j==NV`).
                    if i == 0 || i == NU || j == 0 || j == NV {
                        h_top -= (top_lift_m - base_lift_m) * 0.12;
                    }
                    // Optional real military central vertical box-pleat fold!
                    if box_pleat {
                        let d_center = (fu - 0.5).abs();
                        if d_center < 0.14 {
                            let groove = 1.0 - (d_center / 0.14);
                            let crisp = groove * groove;
                            h_top -= (top_lift_m - base_lift_m) * 0.42 * crisp;
                        }
                    }
                }

                let rest_m = Vec2::new((s - s_min) * 0.45, (tt - t_min) * 0.45);
                let uv = rest_m * (1.0 / uv_m);
                let point = row.get_mut(idx(i)).ok_or(Mesh2DError::InvalidTopology)?;
                point.top_pos = pos + nrm * h_top;
                point.bottom_pos = pos + nrm * h_bot;
                point.normal = nrm;
                point.uv = uv;
                point.rest = rest_m;

                let is_perimeter = i == 0 || i == NU || j == 0 || j == NV;
                let is_stitch_ring = i == 1 || i + 1 == NU || j == 1 || j + 1 == NV;
                let in_pleat_trough = box_pleat && (fu - 0.5).abs() < 0.12;
                let under_flap_shadow = !is_flap && fv > 0.68;
                let top_wear: u8 = if is_perimeter { 155 } else if is_flap && j <= 1 { 170 } else { 45 };
                let top_ao: u8 = if in_pleat_trough { 130 } else if under_flap_shadow { 115 } else if is_perimeter { 190 } else { 250 };
                let top_stitch: u8 = if is_stitch_ring { 235 } else { 0 };

                let v_top = self.next_vertex()?;
                self.append_vertex(point.top_pos, nrm, (uv, rest_m), [top_wear, top_ao, top_stitch, 40], None, v_top)?;
                point.top = v_top;

                if is_flap || is_perimeter {
                    let v_bot = self.next_vertex()?;
                    self.append_vertex(point.bottom_pos, -nrm, (uv, rest_m), [20, 95, 0, 40], None, v_bot)?;
                    point.bottom = v_bot;
                }
            }
        }

        // Top face quads (smoothly shaded across face, crisp crease at perimeter!).
        let point = |grid: &[[PatchPoint; idx(NU) + 1]; idx(NV) + 1], j: u32, i: u32| {
            grid.get(idx(j)).and_then(|row| row.get(idx(i)))
                .copied().ok_or(Mesh2DError::InvalidTopology)
        };
        for j in 0..NV {
            for i in 0..NU {
                let a = point(&grid, j, i)?;
                let b = point(&grid, j, i + 1)?;
                let c = point(&grid, j + 1, i + 1)?;
                let d = point(&grid, j + 1, i)?;
                let flip = (b.top_pos - a.top_pos)
                    .cross(c.top_pos - a.top_pos)
                    .dot(a.normal) < 0.0;
                grid.get_mut(idx(j)).and_then(|row| row.get_mut(idx(i)))
                    .ok_or(Mesh2DError::InvalidTopology)?.flip = flip;
                self.append_quad([a.top, b.top, c.top, d.top], flip, fabric_idx, layer, panel_id)?;

                // Detached overhanging flaps have a visible underside.
                if is_flap {
                    self.append_quad([a.bottom, b.bottom, c.bottom, d.bottom], !flip, fabric_idx, layer, panel_id)?;
                }
            }
        }

        // Sharp split-normal folded gusset side walls (creates crisp 85° tailored pocket edges
        // instead of smooth marshmallow blobs!).
        let emit_crisp_wall = |a: (u32, u32), b: (u32, u32), flip: bool, s: &mut Self| -> Result<(), Mesh2DError> {
            // Follow the adjacent top quad so the wall traverses the shared edge in reverse.
            let ((j0, i0), (j1, i1)) = if flip { (b, a) } else { (a, b) };
            let p0 = point(&grid, j0, i0)?;
            let p1 = point(&grid, j1, i1)?;
            let (p_t0, p_t1) = (p0.top_pos, p1.top_pos);
            let (p_b0, p_b1) = (p0.bottom_pos, p1.bottom_pos);
            let (uv0, uv1) = (p0.uv, p1.uv);
            let (r0, r1) = (p0.rest, p1.rest);
            let wn = (p_b1 - p_b0).cross(p_t1 - p_b0).normalized().unwrap_or(Vec3::new(1.0, 0.0, 0.0));
            let base = s.next_vertex()?;
            for (k, (p, uv, rm)) in [(p_b0, uv0, r0), (p_b1, uv1, r1), (p_t1, uv1, r1), (p_t0, uv0, r0)].into_iter().enumerate() {
                // Darken base crease along stitch line (`k < 2`), subtle edge wear along fold top (`k >= 2`).
                let c = if k < 2 { [40, 120, 190, 40] } else { [145, 220, 0, 40] };
                let vi = s.next_vertex()?;
                s.append_vertex(p, wn, (uv, rm), c, None, vi)?;
            }
            s.append_quad([base, base + 1, base + 2, base + 3], false, fabric_idx, layer, panel_id)?;
            Ok(())
        };
        for i in 0..NU {
            emit_crisp_wall((0, i), (0, i + 1), point(&grid, 0, i)?.flip, self)?;
            emit_crisp_wall((NV, i + 1), (NV, i), point(&grid, NV - 1, i)?.flip, self)?;
        }
        for j in 0..NV {
            emit_crisp_wall((j, NU), (j + 1, NU), point(&grid, j, NU - 1)?.flip, self)?;
            emit_crisp_wall((j + 1, 0), (j, 0), point(&grid, j, 0)?.flip, self)?;
        }
        Ok(())
    }

    /// Mount rigid CAD hardware (snap button, zipper pull, buckle, zipper rail) cleanly in the
    /// local tangent frame `(T, B, N)` of the draped panel, with a single rigid anchor point so
    /// skinning moves it rigidly without stretching!
    fn append_hardware(
        &mut self,
        cloth: &ClothMesh<'_>,
        panel: &PanelSlice,
        hw: &HardwareMount,
    ) -> Result<(), Mesh2DError> {
        let (pos, nrm, tu, tv) = sample_panel_frame(cloth, panel, hw.s, hw.t);
        let det = tu.cross(tv).dot(nrm);
        if !det.is_finite() || det.abs() < 1e-10 {
            return Err(Mesh2DError::InvalidInput { what: "hardware frame" });
        }
        let origin = pos + nrm * hw.normal_offset.as_m();
        let fab = fabric_id(hw.fabric_idx)?;
        let anchor = Some(pos);
        let hw_pid = self.register_panel(hw.name, PanelKind::Hardware, 3, fab, Some(panel.name))?;

        match hw.kind {
            HardwareKind::SnapButton { radius, height } => {
                let r = radius.as_m();
                let h = height.as_m();
                if !r.is_finite() || !h.is_finite() || r <= 0.0 || h <= 0.0 {
                    return Err(Mesh2DError::InvalidInput { what: "snap dimensions" });
                }
                const SEGS: u32 = 12;
                let center_top = self.next_vertex()?;
                self.append_vertex(
                    origin + nrm * (h * 1.15), nrm,
                    (Vec2::new(0.5, 0.5), Vec2::new(0.0, 0.0)),
                    [80, 255, 0, 0], anchor, center_top,
                )?;

                let ring_top_start = self.next_vertex()?;
                for k in 0..SEGS {
                    let ang = f64::from(k) * core::f64::consts::TAU / f64::from(SEGS);
                    let dir = tu * cos(ang) + tv * sin(ang);
                    let vi = self.next_vertex()?;
                    self.append_vertex(
                        origin + dir * (r * 0.88) + nrm * h, (nrm + dir * 0.3).normalized().unwrap_or(nrm),
                        (Vec2::new(0.5 + 0.4 * cos(ang), 0.5 + 0.4 * sin(ang)), Vec2::new(0.0, 0.0)),
                        [140, 240, 0, 0], anchor, vi,
                    )?;
                }
                let ring_bot_start = self.next_vertex()?;
                for k in 0..SEGS {
                    let ang = f64::from(k) * core::f64::consts::TAU / f64::from(SEGS);
                    let dir = tu * cos(ang) + tv * sin(ang);
                    let vi = self.next_vertex()?;
                    self.append_vertex(
                        origin + dir * r, dir,
                        (Vec2::new(0.5 + 0.5 * cos(ang), 0.5 + 0.5 * sin(ang)), Vec2::new(0.0, 0.0)),
                        [40, 150, 0, 0], anchor, vi,
                    )?;
                }
                let flip = tu.cross(tv).dot(nrm) < 0.0;
                for k in 0..SEGS {
                    let next = (k + 1) % SEGS;
                    let (k, kn) = if flip { (next, k) } else { (k, next) };
                    let t0 = ring_top_start + k;
                    let t1 = ring_top_start + kn;
                    let b0 = ring_bot_start + k;
                    let b1 = ring_bot_start + kn;
                    self.append_triangle([center_top, t0, t1], fab, 3, Some(hw_pid))?;
                    self.append_triangle([b0, b1, t1], fab, 3, Some(hw_pid))?;
                    self.append_triangle([b0, t1, t0], fab, 3, Some(hw_pid))?;
                }
            }
            HardwareKind::ZipperPull { width, length, thickness } => {
                self.emit_oriented_box(
                    origin + nrm * (thickness.as_m() * 0.5) - tv * (length.as_m() * 0.35),
                    tu,
                    tv,
                    nrm,
                    width.as_m() * 0.5,
                    length.as_m() * 0.5,
                    thickness.as_m() * 0.5,
                    fab,
                    anchor,
                    hw_pid,
                )?;
            }
            HardwareKind::Buckle { width, height, thickness } => {
                self.emit_oriented_box(
                    origin + nrm * (thickness.as_m() * 0.5),
                    tu,
                    tv,
                    nrm,
                    width.as_m() * 0.5,
                    height.as_m() * 0.5,
                    thickness.as_m() * 0.5,
                    fab,
                    anchor,
                    hw_pid,
                )?;
            }
            HardwareKind::ZipperRail { width, length_m, thickness } => {
                self.emit_oriented_box(
                    origin + nrm * (thickness.as_m() * 0.5),
                    tu,
                    tv,
                    nrm,
                    width.as_m() * 0.5,
                    length_m * 0.5,
                    thickness.as_m() * 0.5,
                    fab,
                    anchor,
                    hw_pid,
                )?;
            }
        }
        Ok(())
    }

    fn emit_oriented_box(
        &mut self,
        center: Vec3,
        ax: Vec3,
        ay: Vec3,
        az: Vec3,
        hx: f64,
        hy: f64,
        hz: f64,
        fab: u16,
        anchor: Option<Vec3>,
        panel_id: u16,
    ) -> Result<(), Mesh2DError> {
        if ![hx, hy, hz].iter().all(|&d| d.is_finite() && d > 0.0) {
            return Err(Mesh2DError::InvalidInput { what: "hardware dimensions" });
        }
        let base = self.next_vertex()?;
        let corners = [
            [-1.0, -1.0, -1.0],
            [1.0, -1.0, -1.0],
            [1.0, 1.0, -1.0],
            [-1.0, 1.0, -1.0],
            [-1.0, -1.0, 1.0],
            [1.0, -1.0, 1.0],
            [1.0, 1.0, 1.0],
            [-1.0, 1.0, 1.0],
        ];
        for [x, y, z] in corners {
            let p = center + ax * (x * hx) + ay * (y * hy) + az * (z * hz);
            let n = (ax * x + ay * y + az * z).normalized().unwrap_or(az);
            let vi = self.next_vertex()?;
            self.append_vertex(
                p, n,
                (Vec2::new(0.5 + 0.5 * x, 0.5 + 0.5 * y), Vec2::new(0.0, 0.0)),
                [100, 235, 0, 0], anchor, vi,
            )?;
        }
        let faces = [
            [4, 5, 6, 7], // +Z front
            [0, 3, 2, 1], // -Z back
            [1, 2, 6, 5], // +X right
            [0, 4, 7, 3], // -X left
            [3, 7, 6, 2], // +Y top
            [0, 1, 5, 4], // -Y bottom
        ];
        let flip = ax.cross(ay).dot(az) < 0.0;
        for face in faces {
            self.append_quad(face.map(|offset| base + offset), flip, fab, 3, panel_id)?;
        }
        Ok(())
    }

    /// Recompute smooth area-weighted normals over the assembled garment mesh, unifying welded
    /// UV-seam vertices (`weld_rep`) so normals flow continuously across every sewn seam!
    /// An invalid topology or short normal buffer leaves the previous normals intact.
    pub fn recompute_smooth_normals(&mut self) {
        let n_verts = self.get().positions.len();
        if self.get().normals.len() != n_verts || !self.valid_topology() {
            return;
        }
        // A common scale preserves area weighting while leaving room for the squared
        // norm of up to 3 * u32::MAX accumulated cross products.
        let extent = self.get().positions.iter().fold(0.0f64, |m, p| {
            m.max(p.x.abs()).max(p.y.abs()).max(p.z.abs())
        });
        let scale = if extent > 1e70 { 1e70 / extent } else { 1.0 };
        let columns = &mut self.storage.0;
        for n in columns.normals.iter_mut() {
            *n = Vec3::ZERO;
        }
        for &[a, b, c] in columns.triangles.iter() {
            let [ra, rb, rc] = [a, b, c].map(|v| idx(columns.weld_rep.get(idx(v)).copied().unwrap_or(v)));
            let [Some(&pa), Some(&pb), Some(&pc)] = [ra, rb, rc].map(|r| columns.positions.get(r)) else {
                return;
            };
            let fnrm = (pb * scale - pa * scale).cross(pc * scale - pa * scale);
            for r in [ra, rb, rc] {
                let Some(normal) = columns.normals.get_mut(r) else { return };
                *normal = *normal + fnrm;
            }
        }
        for i in 0..n_verts {
            let r = columns.weld_rep.get(i).copied().map(idx).unwrap_or(i);
            let Some(&n) = columns.normals.get(r) else { return };
            let Some(slot) = columns.normals.get_mut(i) else { return };
            if r != i {
                *slot = n;
            } else {
                let l = n.length();
                *slot = if l.is_finite() && l > 1e-12 { n * (1.0 / l) } else { Vec3::new(0.0, 0.0, -1.0) };
            }
        }
    }

    /// Bake physical fold-ridge wear (`R`) and fold-trough micro-AO (`G`) directly from the draped
    /// mesh's signed mean curvature (`dot(p_i - p_avg, normal_i)`) across welded seam topology!
    pub fn bake_curvature_wear_and_ao(&mut self, scratch: Alloc<'_>) -> Result<(), ClothError> {
        let columns = self.get();
        let n = columns.positions.len();
        if !self.valid_topology() || columns.normals.len() != n || columns.colors.len() != n
            || columns.rigid_anchor.len() != n || !columns.normals.iter().all(|&p| finite_point(p))
        {
            return Err(ClothError::Invalid("garment curvature topology or vertex attributes"));
        }
        let mut nbr_sum = Scratch::new(scratch);
        let mut nbr_cnt = Scratch::new(scratch);
        for _ in 0..n {
            push(&mut nbr_sum, Vec3::ZERO)?;
            push(&mut nbr_cnt, 0u32)?;
        }
        for &[a, b, c] in columns.triangles.iter() {
            let [ra, rb, rc] = [a, b, c].map(|v| idx(self.weld_of(v)));
            let pa = at(&columns.positions, ra)?;
            let pb = at(&columns.positions, rb)?;
            let pc = at(&columns.positions, rc)?;
            for (root, first, second) in [(ra, pb, pc), (rb, pa, pc), (rc, pa, pb)] {
                let sum = at_mut(nbr_sum.as_mut_slice(), root)?;
                *sum = *sum + first + second;
                // At most six contributions per triangle, bounded by MAX_ELEMENTS.
                *at_mut(nbr_cnt.as_mut_slice(), root)? += 2;
            }
        }
        let mut colors = Scratch::new(scratch);
        colors.try_extend_from_slice(&columns.colors)?;
        for (i, color) in colors.as_mut_slice().iter_mut().enumerate() {
            let r = columns.weld_rep.get(i).copied().map(idx).unwrap_or(i);
            let count = at(nbr_cnt.as_slice(), r)?;
            if count == 0 || at(&columns.rigid_anchor, i)?.is_some() {
                continue;
            }
            let avg = at(nbr_sum.as_slice(), r)? * (1.0 / f64::from(count));
            let lap = at(&columns.positions, r)? - avg;
            // Positive = convex fold ridge; Negative = concave fold trough!
            let signed_h = lap.dot(at(&columns.normals, r)?);
            if !signed_h.is_finite() {
                return Err(ClothError::Invalid("garment curvature overflow"));
            }
            let [wear, ao, stitch, mobility] = *color;
            let ridge_wear = crate::checked_int::<u8, _>(
                crate::trunc_i64((signed_h * 450.0).clamp(0.0, 1.0) * 180.0),
                ClothError::Invalid("ridge wear"),
            )?;
            let trough_dark = crate::checked_int::<u8, _>(
                crate::trunc_i64((-signed_h * 520.0).clamp(0.0, 1.0) * 120.0),
                ClothError::Invalid("trough darkness"),
            )?;
            *color = [
                wear.saturating_add(ridge_wear).min(240),
                ao.saturating_sub(trough_dark).max(75),
                stitch,
                mobility,
            ];
        }
        for (dst, src) in self.columns_mut().colors.iter_mut().zip(colors.as_slice().iter()) {
            *dst = *src;
        }
        Ok(())
    }
}

/// Keep `recompute_normals` exported for callers adjusting vertex positions.
pub use crate::mesh2d::recompute_normals as refresh_cloth_normals;
