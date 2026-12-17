//! Fabric grain & physical rest dimensions strictly independent of texture UVs (`TEXCOORD_0`).
//!
//! Why physical rest coordinates (`GarmentColumns::rest_pos_m`) must be decoupled from texture UVs:
//! - Artists freely rescale, rotate, tile, or atlas texture UVs (`TEXCOORD_0`) for weave scale,
//!   camo patterns, or trim sheets without changing the physical textile's warp/weft grainline or
//!   metres-per-edge rest length.
//! - Measuring the exact 2D -> 3D deformation gradient `F = [e1, e2] * Dm^{-1}` strictly from
//!   `rest_pos_m` (aligned to `(weft, warp)` by `-grain_angle_rad`) lets Blaze distinguish where
//!   cloth pulls taut (`warp_stretch > 1.0`, e.g. front of a bent knee) from where cloth actually
//!   compresses (`principal_min < 0.96`, e.g. behind the knee), and lets [`relax_compression_zones`]
//!   gather compressed folds cleanly along `compression_dir_world` without bulk ballooning!

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::{Vec2, Vec3, cos, sin, sqrt};
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, DropWith, cap::Vec};
use blaze_units::Length;

use crate::collider::MeshCollider;
use crate::detail::{GarmentMesh, PanelKind, finite_point, finite_uv};
use crate::{ClothError, at, at_mut, push};

/// Physical fabric grainline orientation and completely independent texture UV transform.
///
/// - `grain_angle_rad`: orientation of the fabric's warp grain relative to the 2D pattern `+y`
///   axis (`0.0` = straight grain, `PI / 4` = true bias cut). Physical `rest_pos_m` rotates 2D
///   pattern coordinates by `-grain_angle_rad` so `+x` is always true weft and `+y` is always
///   true warp.
/// - `uv_scale`, `uv_rotation_rad`, `uv_offset`: artistic texture-space transform applied ONLY to
///   `GarmentColumns::uvs` (`TEXCOORD_0`), never affecting `rest_pos_m` or cloth strain!
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct FabricGrain {
    pub grain_angle_rad: f64,
    pub uv_scale: [f64; 2],
    pub uv_rotation_rad: f64,
    pub uv_offset: [f64; 2],
}

impl FabricGrain {
    /// Standard straight-grain cut (`grain_angle_rad = 0`) with 1:1 unrotated texture UVs.
    pub const STRAIGHT: Self = Self {
        grain_angle_rad: 0.0,
        uv_scale: [1.0, 1.0],
        uv_rotation_rad: 0.0,
        uv_offset: [0.0, 0.0],
    };

    /// Map flat 2D pattern coordinates `uv_m` (in metres) into true grain-aligned physical rest
    /// coordinates `(weft_m, warp_m)` by rotating by `-grain_angle_rad`.
    /// Requires finite coordinates and angle, and a representable rotated result.
    /// Layer assembly validates the inputs and rejects overflow before publishing.
    #[inline]
    pub fn to_grain_rest(&self, uv_m: Vec2) -> Vec2 {
        if self.grain_angle_rad == 0.0 {
            return uv_m;
        }
        let c = cos(self.grain_angle_rad);
        let s = sin(self.grain_angle_rad);
        Vec2::new(uv_m.x * c + uv_m.y * s, -uv_m.x * s + uv_m.y * c)
    }

    /// Map flat 2D pattern coordinates `uv_m` (in metres) into artistic texture UVs (`TEXCOORD_0`)
    /// using `uv_meters` repeat size plus independent `uv_rotation_rad`, `uv_scale`, and `uv_offset`.
    /// Requires finite coordinates and transform parameters with representable intermediate
    /// results. Repeat sizes below 0.1 mm are treated as 0.1 mm to bound the reciprocal.
    #[inline]
    pub fn to_texture_uv(&self, uv_m: Vec2, uv_meters: f64) -> Vec2 {
        let inv = 1.0 / uv_meters.max(1e-4);
        let bx = uv_m.x * inv;
        let by = uv_m.y * inv;
        let (rx, ry) = if self.uv_rotation_rad == 0.0 {
            (bx, by)
        } else {
            let c = cos(self.uv_rotation_rad);
            let s = sin(self.uv_rotation_rad);
            (bx * c - by * s, bx * s + by * c)
        };
        let [sx, sy] = self.uv_scale;
        let [ox, oy] = self.uv_offset;
        Vec2::new(rx * sx + ox, ry * sy + oy)
    }
}

impl Default for FabricGrain {
    #[inline]
    fn default() -> Self {
        Self::STRAIGHT
    }
}

/// Planted-bug control enum proving strain measurement strictly ignores `TEXCOORD_0` texture UVs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GrainPlant {
    None,
    /// Planted bug: erroneously reads `garment.get().uvs` (`TEXCOORD_0`) instead of `garment.get().rest_pos_m`.
    UseTextureUvsInsteadOfRest,
}

impl Plants for GrainPlant {}

/// Exact per-triangle continuum strain tensor telemetry measured from physical `rest_pos_m`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct TriangleStrain {
    pub tri: u32,
    pub panel_id: u16,
    /// Stretch ratio along the fabric's true warp (`+y` grain) axis (`1.0` = rest, `> 1` = taut).
    pub warp_stretch: f64,
    /// Stretch ratio along the fabric's true weft (`+x` grain) axis (`1.0` = rest, `> 1` = taut).
    pub weft_stretch: f64,
    /// Normalized in-plane bias shear `C_uv / (weft * warp)` (`0.0` = orthogonal, non-zero = shear).
    pub bias_shear: f64,
    /// Maximum principal stretch `sqrt(lambda_max)` of `C = F^T F`.
    pub principal_max: f64,
    /// Minimum principal stretch `sqrt(lambda_min)` of `C = F^T F` (`< 1.0` = compression).
    pub principal_min: f64,
    /// Deformed-to-rest surface area ratio `area_3d / area_rest_2d`.
    pub area_ratio: f64,
    /// 3D world-space unit vector along which the triangle experiences maximum compression
    /// (`normalize(F * v_min)`), indicating the fold-gathering direction.
    pub compression_dir_world: Vec3,
}

/// Per-panel aggregated cloth tension and compression summary.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PanelStrainSummary {
    pub panel_id: u16,
    pub panel_name: &'static str,
    pub triangles: u32,
    pub taut_triangles: u32,
    pub compressed_triangles: u32,
    pub max_warp_stretch: f64,
    pub min_warp_stretch: f64,
    pub min_principal_stretch: f64,
    pub mean_area_ratio: f64,
}

/// Complete garment strain report produced by [`measure_cloth_strain`].
#[blaze::linear]
pub struct StrainReport {
    pub triangles: Vec<TriangleStrain>,
    pub panels: Vec<PanelStrainSummary>,
    pub max_warp_stretch: f64,
    pub min_principal_stretch: f64,
    pub taut_count: u32,
    pub compressed_count: u32,
}

impl DropWith<Alloc<'_>> for StrainReport {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.triangles.drop_with(alloc);
        self.panels.drop_with(alloc);
    }
}

/// Options controlling compression-zone fold gathering in [`relax_compression_zones`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct KneeGatherOpts<'a, 's> {
    pub iterations: u32 = 12,
    pub taut_stiffness: f64 = 0.85,
    pub gather_damping: f64 = 0.55,
    pub fold_amplitude: Length = Length::nm(3_500_000),
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// Arbitrarily rescale, rotate, and translate texture UVs (`GarmentColumns::uvs` / `TEXCOORD_0`)
/// globally (`panel_name == None`) or for a specific named panel (`Some(name)`), without touching
/// physical grain rest coordinates (`GarmentColumns::rest_pos_m`).
pub fn set_garment_texture_uv_transform(
    garment: &mut GarmentMesh<'_>,
    panel_name: Option<&str>,
    scale: [f64; 2],
    rotation_rad: f64,
    offset: [f64; 2],
) -> Result<(), ClothError> {
    if !rotation_rad.is_finite() || !scale.iter().chain(offset.iter()).all(|x| x.is_finite()) {
        return Err(ClothError::Invalid("non-finite UV transform"));
    }
    let c = cos(rotation_rad);
    let s = sin(rotation_rad);
    let [sx, sy] = scale;
    let [ox, oy] = offset;
    let xform = |uv: Vec2| -> Vec2 {
        let rx = uv.x * c - uv.y * s;
        let ry = uv.x * s + uv.y * c;
        Vec2::new(rx * sx + ox, ry * sy + oy)
    };

    // Mark all selected vertices in one triangle pass. Validate the transformed values
    // before writing so overflow cannot leave a partially transformed panel.
    let geometry = garment.get();
    let n = geometry.uvs.len();
    let mut bits = crate::Scratch::new(garment.allocator());
    if let Some(target) = panel_name {
        if n > crate::MAX_ELEMENTS {
            return Err(ClothError::Invalid("UV selection vertex limit"));
        }
        if !garment.valid_panel_assignments() {
            return Err(ClothError::Invalid("missing UV panel assignments"));
        }
        if !geometry.panels.iter().any(|panel| panel.name == target) {
            return Err(ClothError::Invalid("unknown UV target panel"));
        }
        let words = n / 64 + usize::from(n % 64 != 0);
        for _ in 0..words {
            push(&mut bits, 0u64)?;
        }
        for (tri, &id) in geometry.triangles.iter().zip(geometry.tri_panel.iter()) {
            let panel = at(&geometry.panels, usize::from(id))?;
            if panel.name == target {
                for &index in tri {
                    let v = idx(index);
                    if v >= n {
                        return Err(ClothError::Invalid("UV vertex index"));
                    }
                    *at_mut(bits.as_mut_slice(), v >> 6)? |= 1u64 << (v & 63);
                }
            }
        }
    }
    let selected = |i: usize| -> Result<bool, ClothError> {
        Ok(panel_name.is_none() || at(bits.as_slice(), i >> 6)? & (1u64 << (i & 63)) != 0)
    };
    for (i, &uv) in geometry.uvs.iter().enumerate() {
        if selected(i)? && !finite_uv(xform(uv)) {
            return Err(ClothError::Invalid("UV transform overflow"));
        }
    }
    for (i, uv) in garment.columns_mut().uvs.iter_mut().enumerate() {
        if selected(i)? {
            *uv = xform(*uv);
        }
    }
    Ok(())
}

/// Evaluate exact 2D -> 3D triangle deformation gradient `F = [e1, e2] * Dm^{-1}` and Cauchy-Green
/// invariants `C = F^T F` for one triangle.
#[inline]
fn eval_tri_strain(
    tri: u32,
    panel_id: u16,
    pa: Vec3,
    pb: Vec3,
    pc: Vec3,
    ra: Vec2,
    rb: Vec2,
    rc: Vec2,
) -> Result<(TriangleStrain, bool), ClothError> {
    let d1 = rb - ra;
    let d2 = rc - ra;
    let det = d1.x * d2.y - d2.x * d1.y;
    if !det.is_finite() {
        return Err(ClothError::Invalid("strain rest determinant"));
    }
    if det.abs() <= 1e-14 {
        return Ok((
            TriangleStrain {
                tri,
                panel_id,
                warp_stretch: 1.0,
                weft_stretch: 1.0,
                bias_shear: 0.0,
                principal_max: 1.0,
                principal_min: 1.0,
                area_ratio: 1.0,
                compression_dir_world: Vec3::ZERO,
            },
            false,
        ));
    }

    let inv_det = 1.0 / det;
    let i00 = d2.y * inv_det;
    let i01 = -d2.x * inv_det;
    let i10 = -d1.y * inv_det;
    let i11 = d1.x * inv_det;

    let e1 = pb - pa;
    let e2 = pc - pa;

    // Columns of F = [dX/du_weft, dX/dv_warp]
    let f_u = e1 * i00 + e2 * i10;
    let f_v = e1 * i01 + e2 * i11;

    let c_uu = f_u.dot(f_u);
    let c_vv = f_v.dot(f_v);
    let c_uv = f_u.dot(f_v);

    // Bound the quadratic discriminant, determinant and eigenvector norms together.
    let trace = c_uu + c_vv;
    if !trace.is_finite() || !(trace * trace).is_finite() || !c_uv.is_finite() {
        return Err(ClothError::Invalid("strain tensor overflow"));
    }
    let weft_stretch = sqrt(c_uu.max(0.0));
    let warp_stretch = sqrt(c_vv.max(0.0));
    let denom = (weft_stretch * warp_stretch).max(1e-12);
    let bias_shear = (c_uv / denom).clamp(-1.0, 1.0);

    let diff = c_uu - c_vv;
    let disc = sqrt((diff * diff + 4.0 * c_uv * c_uv).max(0.0));
    if !disc.is_finite() {
        return Err(ClothError::Invalid("strain discriminant overflow"));
    }
    let lam_max = (0.5 * (trace + disc)).max(0.0);
    let lam_min = (0.5 * (trace - disc)).max(0.0);

    let principal_max = sqrt(lam_max);
    let principal_min = sqrt(lam_min);
    let area_ratio = sqrt((c_uu * c_vv - c_uv * c_uv).max(0.0));

    // Analytical eigenvector of C corresponding to lam_min (maximum compression direction).
    let cand0 = Vec2::new(-c_uv, c_uu - lam_min);
    let cand1 = Vec2::new(c_vv - lam_min, -c_uv);
    let n0 = cand0.dot(cand0);
    let n1 = cand1.dot(cand1);
    if !n0.is_finite() || !n1.is_finite() {
        return Err(ClothError::Invalid("strain eigenvector overflow"));
    }
    let mut v_min = if n0 >= n1 && n0 > 1e-24 {
        cand0 * (1.0 / sqrt(n0))
    } else if n1 > 1e-24 {
        cand1 * (1.0 / sqrt(n1))
    } else {
        Vec2::new(0.0, 1.0)
    };
    if v_min.y < 0.0 || (v_min.y == 0.0 && v_min.x < 0.0) {
        v_min = Vec2::new(-v_min.x, -v_min.y);
    }

    let dir_world = (f_u * v_min.x + f_v * v_min.y).normalized().unwrap_or(Vec3::ZERO);

    Ok((
        TriangleStrain {
            tri,
            panel_id,
            warp_stretch,
            weft_stretch,
            bias_shear,
            principal_max,
            principal_min,
            area_ratio,
            compression_dir_world: dir_world,
        },
        true,
    ))
}

/// Measure exact continuum fabric strain strictly from physical `GarmentColumns::rest_pos_m` (never
/// texture UVs `TEXCOORD_0`), identifying taut warp zones and compressed fold-gathering zones.
pub fn measure_cloth_strain<'a>(
    garment: &GarmentMesh<'_>,
    posed_positions: Option<&[Vec3]>,
    taut_threshold: f64,
    compress_threshold: f64,
    alloc: Alloc<'a>,
) -> Result<StrainReport, ClothError> {
    measure_cloth_strain_planted(garment, posed_positions, taut_threshold, compress_threshold, alloc, NoPlant)
}

/// Planted-bug seam entry point for [`measure_cloth_strain`].
pub fn measure_cloth_strain_planted<'a>(
    garment: &GarmentMesh<'_>,
    posed_positions: Option<&[Vec3]>,
    taut_threshold: f64,
    compress_threshold: f64,
    alloc: Alloc<'a>,
    plant: impl Planted<GrainPlant>,
) -> Result<StrainReport, ClothError> {
    let geometry = garment.get();
    let positions = posed_positions.unwrap_or(&geometry.positions);
    let use_uvs = plant.has(GrainPlant::UseTextureUvsInsteadOfRest);
    let rest_coords: &[Vec2] = if use_uvs { &geometry.uvs } else { &geometry.rest_pos_m };

    if !garment.valid_topology() || positions.len() != geometry.positions.len()
        || rest_coords.len() != positions.len() || !positions.iter().all(|&p| finite_point(p))
        || !rest_coords.iter().all(|&p| finite_uv(p))
        || !taut_threshold.is_finite() || !compress_threshold.is_finite()
        || !garment.valid_panel_assignments()
    {
        return Err(ClothError::Invalid("strain topology, coordinates or thresholds"));
    }
    let mut triangles = crate::Scratch::new(alloc);
    let mut panels = crate::Scratch::new(alloc);
    for pm in geometry.panels.iter() {
        push(
            &mut panels,
            PanelStrainSummary {
                panel_id: pm.id,
                panel_name: pm.name,
                triangles: 0,
                taut_triangles: 0,
                compressed_triangles: 0,
                max_warp_stretch: 0.0,
                min_warp_stretch: f64::INFINITY,
                min_principal_stretch: f64::INFINITY,
                mean_area_ratio: 0.0,
            },
        )?;
    }

    let mut max_warp_stretch = 0.0f64;
    let mut min_principal_stretch = f64::INFINITY;
    let mut taut_count = 0u32;
    let mut compressed_count = 0u32;

    for (ti, &[ia, ib, ic]) in geometry.triangles.iter().enumerate() {
        let a = idx(ia);
        let b = idx(ib);
        let c = idx(ic);
        let panel_id = at(&geometry.tri_panel, ti)?;
        let (st, valid) = eval_tri_strain(
            crate::checked_int::<u32, _>(ti, ClothError::Invalid("strain triangle index"))?,
            panel_id,
            at(positions, a)?,
            at(positions, b)?,
            at(positions, c)?,
            at(rest_coords, a)?,
            at(rest_coords, b)?,
            at(rest_coords, c)?,
        )?;
        push(&mut triangles, st)?;

        if !valid {
            continue;
        }

        if at(&geometry.panels, usize::from(panel_id))?.kind == PanelKind::Hardware {
            continue;
        }

        let is_taut = st.warp_stretch > taut_threshold || st.principal_max > taut_threshold;
        let is_compressed = st.principal_min < compress_threshold;

        if st.warp_stretch > max_warp_stretch {
            max_warp_stretch = st.warp_stretch;
        }
        if st.principal_min < min_principal_stretch {
            min_principal_stretch = st.principal_min;
        }
        if is_taut {
            taut_count += 1;
        }
        if is_compressed {
            compressed_count += 1;
        }

        let ps = at_mut(panels.as_mut_slice(), usize::from(panel_id))?;
        ps.triangles += 1;
        if is_taut {
            ps.taut_triangles += 1;
        }
        if is_compressed {
            ps.compressed_triangles += 1;
        }
        if st.warp_stretch > ps.max_warp_stretch {
            ps.max_warp_stretch = st.warp_stretch;
        }
        if st.warp_stretch < ps.min_warp_stretch {
            ps.min_warp_stretch = st.warp_stretch;
        }
        if st.principal_min < ps.min_principal_stretch {
            ps.min_principal_stretch = st.principal_min;
        }
        ps.mean_area_ratio += st.area_ratio;
    }

    for ps in panels.as_mut_slice().iter_mut() {
        if ps.triangles > 0 {
            ps.mean_area_ratio /= f64::from(ps.triangles);
        } else {
            ps.min_warp_stretch = 1.0;
            ps.min_principal_stretch = 1.0;
            ps.mean_area_ratio = 1.0;
        }
    }
    if !min_principal_stretch.is_finite() {
        min_principal_stretch = 1.0;
    }

    Ok(StrainReport {
        triangles: triangles.into_vec(),
        panels: panels.into_vec(),
        max_warp_stretch,
        min_principal_stretch,
        taut_count,
        compressed_count,
    })
}

/// Relax posed garment vertices using true grain-aligned `rest_pos_m` strain so taut zones (e.g.
/// front of a bent knee where `warp_stretch > 1.0`) pull cleanly tight over the joint while
/// compressed zones (`principal_min < 0.96`, e.g. behind the knee in a deep squat) gather inward
/// along `compression_dir_world` without radial ballooning or penetrating `body_collider`.
pub fn relax_compression_zones<'a>(
    garment: &GarmentMesh<'_>,
    posed_positions: &[Vec3],
    body_collider: Option<&MeshCollider<'_>>,
    opts: KneeGatherOpts<'a, '_>,
) -> Result<Vec<Vec3>, ClothError> {
    let n_verts = posed_positions.len();
    if idx(opts.iterations) > crate::MAX_ITERATIONS {
        return Err(ClothError::Invalid("compression iteration limit"));
    }
    let geometry = garment.get();
    if !garment.valid_topology() || n_verts != geometry.positions.len()
        || geometry.rest_pos_m.len() != n_verts || geometry.rigid_anchor.len() != n_verts
        || geometry.tri_layer.len() != geometry.triangles.len() || !garment.valid_panel_assignments()
        || !posed_positions.iter().all(|&p| finite_point(p))
        || !geometry.rest_pos_m.iter().all(|&p| finite_uv(p))
        || !opts.taut_stiffness.is_finite() || !opts.gather_damping.is_finite()
    {
        return Err(ClothError::Invalid("compression topology, coordinates or stiffness"));
    }
    let mut pos = crate::Scratch::new(opts.alloc);
    pos.try_extend_from_slice(posed_positions)?;
    if n_verts == 0 || geometry.triangles.is_empty() {
        return Ok(pos.into_vec());
    }

    // Build unique welded soft-cloth edges with exact 2D physical rest lengths from `rest_pos_m`.
    #[derive(Clone, Copy)]
    struct RestEdge {
        a: u32,
        b: u32,
        rest_len: f64,
    }
    let mut raw_edges = crate::Scratch::new(opts.scratch);
    let mut is_soft_root = crate::Scratch::new(opts.scratch);
    for _ in 0..n_verts {
        push(&mut is_soft_root, false)?;
    }

    for (ti, &[ia, ib, ic]) in geometry.triangles.iter().enumerate() {
        if at(&geometry.tri_layer, ti)? > 2 {
            continue;
        }
        let ra = garment.weld_of(ia);
        let rb = garment.weld_of(ib);
        let rc = garment.weld_of(ic);
        for root in [ra, rb, rc] {
            if at(&geometry.rigid_anchor, idx(root))?.is_none() {
                *at_mut(is_soft_root.as_mut_slice(), idx(root))? = true;
            }
        }
        for (u, v, ru, rv) in [(ia, ib, ra, rb), (ib, ic, rb, rc), (ic, ia, rc, ra)] {
            if ru != rv {
                let (lo, hi) = if ru < rv { (ru, rv) } else { (rv, ru) };
                let rl = (at(&geometry.rest_pos_m, idx(v))? - at(&geometry.rest_pos_m, idx(u))?).length();
                if !rl.is_finite() {
                    return Err(ClothError::Invalid("non-finite rest length"));
                }
                if rl > 1e-6 {
                    push(&mut raw_edges, (lo, hi, rl))?;
                }
            }
        }
    }
    // Multiple panel edges can weld to one pair. Fix the floating-point summation order.
    raw_edges.as_mut_slice().sort_unstable_by(|x, y| (x.0, x.1).cmp(&(y.0, y.1)).then_with(|| x.2.total_cmp(&y.2)));

    let mut edges = crate::Scratch::new(opts.scratch);
    let mut sorted = raw_edges.as_slice().iter().copied().peekable();
    while let Some((lo, hi, mut rl_sum)) = sorted.next() {
        // At most three edges per triangle and MAX_ELEMENTS triangles.
        let mut count = 1u32;
        while let Some((_, _, length)) = sorted.next_if(|&(a, b, _)| (a, b) == (lo, hi)) {
            rl_sum += length;
            count += 1;
        }
        let rl_avg = rl_sum / f64::from(count);
        if !rl_avg.is_finite() {
            return Err(ClothError::Invalid("compression rest length overflow"));
        }
        push(&mut edges, RestEdge { a: lo, b: hi, rest_len: rl_avg })?;
    }

    // Reuse the per-root accumulation buffers across relaxation passes.
    #[derive(Clone, Copy)]
    struct Gather {
        normal: Vec3,
        comp: f64,
        taut: f64,
        triangles: u32,
        direction: Vec3,
        neighbor_sum: Vec3,
        neighbors: u32,
    }
    let empty = Gather {
        normal: Vec3::ZERO,
        comp: 0.0,
        taut: 0.0,
        triangles: 0,
        direction: Vec3::ZERO,
        neighbor_sum: Vec3::ZERO,
        neighbors: 0,
    };
    let mut gathered = crate::Scratch::new(opts.scratch);
    for _ in 0..n_verts {
        push(&mut gathered, empty)?;
    }

    let taut_k = opts.taut_stiffness.clamp(0.05, 1.0);
    let gather_damp = opts.gather_damping.clamp(0.0, 0.95);
    let fold_amp_m = opts.fold_amplitude.as_m().max(0.0);
    let min_body_clear_m = 0.002;

    for _iter in 0..opts.iterations {
        gathered.as_mut_slice().fill(empty);

        // 1. Evaluate per-triangle physical strain from `rest_pos_m` and smooth normals.
        for (ti, &[ia, ib, ic]) in geometry.triangles.iter().enumerate() {
            if at(&geometry.tri_layer, ti)? > 2 {
                continue;
            }
            let ra = idx(garment.weld_of(ia));
            let rb = idx(garment.weld_of(ib));
            let rc = idx(garment.weld_of(ic));
            let pa = at(pos.as_slice(), ra)?;
            let pb = at(pos.as_slice(), rb)?;
            let pc = at(pos.as_slice(), rc)?;
            let fnrm = (pb - pa).cross(pc - pa);
            for r in [ra, rb, rc] {
                let g = at_mut(gathered.as_mut_slice(), r)?;
                g.normal = g.normal + fnrm;
            }

            let (st, valid) = eval_tri_strain(
                crate::checked_int::<u32, _>(ti, ClothError::Invalid("strain triangle index"))?,
                at(&geometry.tri_panel, ti)?,
                pa,
                pb,
                pc,
                at(&geometry.rest_pos_m, idx(ia))?,
                at(&geometry.rest_pos_m, idx(ib))?,
                at(&geometry.rest_pos_m, idx(ic))?,
            )?;
            if valid {
                let comp = (0.96 - st.principal_min).max(0.0);
                let taut = (st.warp_stretch - 1.0).max(0.0);
                for r in [ra, rb, rc] {
                    let g = at_mut(gathered.as_mut_slice(), r)?;
                    g.comp += comp;
                    g.taut += taut;
                    g.direction = g.direction + st.compression_dir_world * comp;
                    // Each of at most MAX_ELEMENTS triangles contributes at most three times.
                    g.triangles += 1;
                }
            }
        }
        for g in gathered.as_mut_slice().iter_mut() {
            let l = g.normal.length();
            if !l.is_finite() {
                return Err(ClothError::Invalid("compression normal overflow"));
            }
            g.normal = if l > 1e-12 {
                g.normal * (1.0 / l)
            } else {
                Vec3::new(0.0, 0.0, -1.0)
            };
            if g.triangles > 0 {
                let inv = 1.0 / f64::from(g.triangles);
                g.comp *= inv;
                g.taut *= inv;
            }
        }

        // 2. Anisotropic edge length pass using exact `rest_pos_m` rest lengths:
        //    - Taut edges (`d > rest_len`) pull tightly with `taut_stiffness`.
        //    - Compressed edges (`d < rest_len`) yield softly `(1 - gather_damping)` so excess
        //      fabric gathers into compact folds instead of ballooning outward!
        for e in edges.as_slice().iter() {
            let ia = idx(e.a);
            let ib = idx(e.b);
            if !at(is_soft_root.as_slice(), ia)? || !at(is_soft_root.as_slice(), ib)? {
                continue;
            }
            let pa = at(pos.as_slice(), ia)?;
            let pb = at(pos.as_slice(), ib)?;
            let diff = pb - pa;
            let d2 = diff.dot(diff);
            if !d2.is_finite() {
                return Err(ClothError::Invalid("compression edge overflow"));
            }
            if d2 <= 1e-12 {
                continue;
            }
            let d = sqrt(d2);
            let err = d - e.rest_len;
            let k = if err > 0.0 {
                0.35 * taut_k
            } else {
                0.10 * (1.0 - gather_damp)
            };
            let corr = diff * (err * k / (2.0 * d));
            *at_mut(pos.as_mut_slice(), ia)? = pa + corr;
            *at_mut(pos.as_mut_slice(), ib)? = pb - corr;
        }

        // 3. Accumulate 1-ring welded neighborhood centers for controlled compression gathering.
        for e in edges.as_slice().iter() {
            let ia = idx(e.a);
            let ib = idx(e.b);
            for (root, neighbor) in [(ia, ib), (ib, ia)] {
                let g = at_mut(gathered.as_mut_slice(), root)?;
                g.neighbor_sum = g.neighbor_sum + at(pos.as_slice(), neighbor)?;
                g.neighbors += 1;
            }
        }

        for (i, (p, g)) in pos.as_mut_slice().iter_mut().zip(gathered.as_slice().iter()).enumerate() {
            if !at(is_soft_root.as_slice(), i)? || g.neighbors == 0 {
                continue;
            }
            let avg = g.neighbor_sum * (1.0 / f64::from(g.neighbors));
            let lap = avg - *p;
            let nrm = g.normal;
            let comp = g.comp;
            let taut = g.taut;

            if comp > 1e-4 {
                // Compressed zone (e.g. behind a bent knee): damp outward radial bulk smoothly
                // toward the local crease while forming subtle compact pleats along `rest_pos_m.y`
                // bounded by `fold_amplitude`!
                let alpha = (gather_damp * (comp / 0.12).clamp(0.25, 1.0)).clamp(0.0, 0.75);
                let cdir = g.direction.normalized().unwrap_or(Vec3::ZERO);
                let comp_slide = cdir * (lap.dot(cdir) * 0.25 * alpha);
                let gather_shift = lap * (0.35 * alpha) + comp_slide;
                // Keep pleats strictly inward/compact (non-ballooning, mean <= 0 along nrm).
                let phase = at(&geometry.rest_pos_m, i)?.y * 120.0;
                if !phase.is_finite() {
                    return Err(ClothError::Invalid("compression fold phase overflow"));
                }
                let wave = 0.5 * (sin(phase) - 1.0);
                let pleat = nrm * (wave * fold_amp_m * (comp / 0.20).clamp(0.0, 1.0) * 0.15);
                *p = *p + gather_shift + pleat;
            } else if taut > 1e-4 {
                // Taut zone (e.g. front of bent knee): tangential-only smoothing preserves crisp
                // stretched profile over the patella without sagging inward.
                let lap_tang = lap - nrm * lap.dot(nrm);
                *p = *p + lap_tang * (0.18 * taut_k);
            }
        }

        if !pos.as_slice().iter().all(|&p| finite_point(p)) {
            return Err(ClothError::Invalid("compression displacement overflow"));
        }
        // 4. Hard body-clearance projection so relaxed folds NEVER penetrate the mannequin.
        if let Some(col) = body_collider {
            for (p, &soft) in pos.as_mut_slice().iter_mut().zip(is_soft_root.as_slice().iter()) {
                if !soft {
                    continue;
                }
                let q = col.query(*p);
                if q.signed_dist < min_body_clear_m {
                    *p = q.closest + q.normal * min_body_clear_m;
                    if !finite_point(*p) {
                        return Err(ClothError::Invalid("compression body projection overflow"));
                    }
                }
            }
        }

        // 5. Keep UV-split welded seam twins bit-for-bit coincident.
        for i in 0..n_verts {
            let r = idx(garment.weld_of(crate::checked_int::<u32, _>(i, ClothError::Invalid("compression vertex index"))?));
            if r != i {
                *at_mut(pos.as_mut_slice(), i)? = at(pos.as_slice(), r)?;
            }
        }
    }

    Ok(pos.into_vec())
}
