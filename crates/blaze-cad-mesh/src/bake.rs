//! Analytic SDF surface intelligence (`COLOR_0`) and tangent-space normal/mask texture baking.
//!
//! Traditional polygon pipelines spend hours cage-raycasting high-poly meshes onto low-poly
//! UV sheets to estimate curvature, ambient occlusion, cavity, and bevel normals. Because
//! `blaze-cad-field` holds the exact signed distance function and analytic gradients of the
//! solid (or whole assembled model), this module evaluates them directly with zero ray-cage
//! artifacts:
//!
//! - [`bake_sdf_surface`]: packs `[AO, Curvature, Cavity, HeightOrThickness]` into vertex
//!   `COLOR_0` (`[u8; 4]`), driving context-aware edge wear, contact darkening, and crevice
//!   grime on top of CC0 PBR materials.
//! - [`bake_sdf_normal_map`]: rasterizes a UV+tangent mesh against the exact SDF surface
//!   gradient (`eval_grad`) to produce an RGBA8 tangent-space normal map with deterministic
//!   gutter dilation.
//! - [`bake_sdf_mask_map`]: rasterizes the same `[AO, Curvature, Cavity, HeightOrThickness]`
//!   channels at full texture resolution into an RGBA8 smart-material mask texture.

#![blaze::sans_io]

use blaze_cad_field::{Scratch, Tape, eval_grad, eval_point};
use blaze_math::Vec3;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, Vec};
use blaze_units::Length;

use crate::geom::{D3, dot, round_even, scale, sub, unit, wide};
use crate::mesh::{Mesh, MeshView, ShapeError, built};
use crate::plant::BakePlant;
use crate::vecs::{V, at, filled, push};

/// A 3×4 row-major affine map from a part's local frame into the field tape's frame
/// (`world = linear * local + translation`).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct FieldTransform {
    pub linear: [[f64; 3]; 3],
    pub translation: [f64; 3],
}

impl FieldTransform {
    pub const IDENTITY: FieldTransform = FieldTransform {
        linear: [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        translation: [0.0, 0.0, 0.0],
    };

    fn validate(&self) -> Result<(), BakeError> {
        let [a, b, c] = self.linear;
        let det = dot(a, crate::geom::cross(b, c));
        if !det.is_finite() || det == 0.0 || !self.translation.iter().all(|x| x.is_finite()) {
            return Err(BakeError::InvalidParameter { arg: "local_to_field" });
        }
        Ok(())
    }

    #[inline]
    pub fn point(&self, p: D3) -> Vec3 {
        let m = self.linear;
        let t = self.translation;
        Vec3::new(
            m[0][0] * p[0] + m[0][1] * p[1] + m[0][2] * p[2] + t[0],
            m[1][0] * p[0] + m[1][1] * p[1] + m[1][2] * p[2] + t[1],
            m[2][0] * p[0] + m[2][1] * p[1] + m[2][2] * p[2] + t[2],
        )
    }

    /// Direction of a vector, with +Z for an undefined direction.
    #[inline]
    pub fn direction(&self, d: D3) -> Vec3 {
        let m = self.linear;
        let v = Vec3::new(
            m[0][0] * d[0] + m[0][1] * d[1] + m[0][2] * d[2],
            m[1][0] * d[0] + m[1][1] * d[1] + m[1][2] * d[2],
            m[2][0] * d[0] + m[2][1] * d[1] + m[2][2] * d[2],
        );
        v.normalized().unwrap_or(Vec3::new(0.0, 0.0, 1.0))
    }

    // Transform normals by the inverse transpose. Normalization removes the
    // determinant magnitude, but a reflection still needs its sign.
    fn normal_to_field(&self, n: D3) -> Result<Vec3, BakeError> {
        let [a, b, c] = self.linear;
        let bc = crate::geom::cross(b, c);
        let sign = if dot(a, bc) < 0.0 { -1.0 } else { 1.0 };
        let v = [dot(bc, n), dot(crate::geom::cross(c, a), n), dot(crate::geom::cross(a, b), n)];
        let u = unit(scale(v, sign)).ok_or(BakeError::InvalidParameter { arg: "field normal" })?;
        Ok(Vec3::new(u[0], u[1], u[2]))
    }

    /// Transform a unit normal from field space back to local space using `linear^T`
    /// (+Z for an undefined direction).
    #[inline]
    pub fn normal_to_local(&self, n_field: Vec3) -> D3 {
        self.local_unit_normal(n_field).unwrap_or([0.0, 0.0, 1.0])
    }

    fn local_unit_normal(&self, n_field: Vec3) -> Option<D3> {
        let m = self.linear;
        let v = [
            m[0][0] * n_field.x + m[1][0] * n_field.y + m[2][0] * n_field.z,
            m[0][1] * n_field.x + m[1][1] * n_field.y + m[2][1] * n_field.z,
            m[0][2] * n_field.x + m[1][2] * n_field.y + m[2][2] * n_field.z,
        ];
        unit(v)
    }
}

/// What the alpha channel of baked SDF surface masks encodes.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum SurfaceAlphaMode {
    /// Normalized vertical Z height in `[0, 1]` over the mesh's bounding box (useful for ground
    /// splash / waterline / elevation weathering).
    LocalHeight,
    /// Optical solid thickness measured inward along `-N` up to `max_thickness` (useful for
    /// thin-edge translucency and subsurface scattering).
    Thickness { max_thickness: Length },
}

/// Options for [`bake_sdf_surface`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct BakeSurfaceOpts<'a, 's> {
    /// Number of multi-scale SDF AO probes along and around the surface normal (`1..=8`).
    pub ao_steps: u8 = 5,
    /// Maximum reach of ambient occlusion probes (e.g. `Length::mm(150.0)`).
    pub ao_radius: Length,
    /// Probe step for finite-difference SDF Laplacian mean curvature (`> 0`).
    pub curvature_radius: Length,
    /// Multiplier for curvature contrast before smooth saturation (`1.0` is neutral).
    pub curvature_gain: f64 = 1.5,
    /// Short-range crevice / groove probe radius (`> 0`).
    pub cavity_radius: Length,
    /// What to pack into the alpha channel (`COLOR_0.a`).
    pub alpha_mode: SurfaceAlphaMode = SurfaceAlphaMode::LocalHeight,
    /// Transform from mesh local space into `tape`'s coordinate frame (use `IDENTITY` when
    /// baking against the part's own unplaced tape, or the part's placement when baking against
    /// the whole assembled model).
    pub local_to_field: FieldTransform = FieldTransform::IDENTITY,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// Options for [`bake_sdf_normal_map`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct BakeNormalOpts<'a, 's> {
    pub width: u32,
    pub height: u32,
    /// Number of deterministic Newton projection steps onto the exact SDF zero-set (`0..=4`).
    pub snap_steps: u8 = 2,
    /// Maximum snap distance per step (caps projection for coarsely decimated triangles).
    pub max_snap: Length,
    /// Number of 8-neighbor dilation passes to pad chart borders against mipmap seam bleeding.
    pub gutter_px: u32 = 8,
    /// Transform from mesh local space into `tape`'s coordinate frame.
    pub local_to_field: FieldTransform = FieldTransform::IDENTITY,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// Options for [`bake_sdf_mask_map`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct BakeMaskMapOpts<'a, 's> {
    pub width: u32,
    pub height: u32,
    pub ao_steps: u8 = 4,
    pub ao_radius: Length,
    pub curvature_radius: Length,
    pub curvature_gain: f64 = 1.5,
    pub cavity_radius: Length,
    pub alpha_mode: SurfaceAlphaMode = SurfaceAlphaMode::LocalHeight,
    pub gutter_px: u32 = 8,
    pub local_to_field: FieldTransform = FieldTransform::IDENTITY,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// An owned RGBA8 baked texture (row-major, top-to-bottom, 4 bytes per pixel).
#[derive(Debug)]
pub struct BakedImage<'a> {
    pub width: u32,
    pub height: u32,
    pub pixels: Vec<u8, Alloc<'a>>,
    /// Number of texels covered directly by UV triangles before gutter dilation.
    pub covered_texels: u64,
}

/// Errors returned by SDF baking routines.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BakeError {
    InvalidParameter { arg: &'static str },
    /// Texture baking requires `uvs` (and `tangents` for tangent-space normal maps).
    MissingColumn { column: &'static str },
    TooLarge { pixels: u64, most: u64 },
    Alloc(AllocFailure),
    Built(ShapeError),
}

/// Maximum pixels allowed for a baked texture (`16,384 × 16,384`, matching `blaze-cad-out`).
const MOST_PIXELS: u64 = 1 << 28;

/// Bake `[AO, Curvature, Cavity, HeightOrThickness]` into vertex `COLOR_0` (`[u8; 4]`) by
/// evaluating `tape` directly at every vertex of `view`.
pub fn bake_sdf_surface<'a>(
    view: &MeshView<'_>,
    tape: &Tape<'_>,
    opts: BakeSurfaceOpts<'a, '_>,
) -> Result<Mesh<'a>, BakeError> {
    bake_sdf_surface_planted(view, tape, opts, NoPlant)
}

/// [`bake_sdf_surface`] with a planted bug hook for oracle controls.
pub fn bake_sdf_surface_planted<'a>(
    view: &MeshView<'_>,
    tape: &Tape<'_>,
    opts: BakeSurfaceOpts<'a, '_>,
    plant: impl Planted<BakePlant>,
) -> Result<Mesh<'a>, BakeError> {
    validate_surface_params(&opts)?;

    let positions = view.positions();
    let normals = view.normals();
    let n_verts = positions.len();

    let span = vertical_span(positions);
    let mut field_sc = Scratch::new(opts.scratch);

    let mut out = crate::mesh::vecs_of(view, opts.alloc)?;
    out.colours.clear();
    out.colours.try_reserve(n_verts)?;

    for i in 0..n_verts {
        let p_local = wide(positions[i]);
        let n_local = unit(wide(normals[i])).ok_or(BakeError::InvalidParameter { arg: "vertex normal" })?;
        let rgba = sample_sdf_surface_rgba(tape, p_local, n_local, span, &opts, &mut field_sc, &plant)?;
        push(&mut out.colours, rgba)?;
    }

    built(out).map_err(BakeError::Built)
}

/// Bake a tangent-space RGBA8 normal map of `tape`'s exact analytic surface gradient onto `view`'s
/// UV layout (`[0, 1]^2`), with deterministic 8-neighbor gutter dilation.
pub fn bake_sdf_normal_map<'a>(
    view: &MeshView<'_>,
    tape: &Tape<'_>,
    opts: BakeNormalOpts<'a, '_>,
) -> Result<BakedImage<'a>, BakeError> {
    bake_sdf_normal_map_planted(view, tape, opts, NoPlant)
}

/// [`bake_sdf_normal_map`] with a planted bug hook for oracle controls.
pub fn bake_sdf_normal_map_planted<'a>(
    view: &MeshView<'_>,
    tape: &Tape<'_>,
    opts: BakeNormalOpts<'a, '_>,
    plant: impl Planted<BakePlant>,
) -> Result<BakedImage<'a>, BakeError> {
    let Some(uvs) = view.uvs() else {
        return Err(BakeError::MissingColumn { column: "uvs" });
    };
    let Some(tangents) = view.tangents() else {
        return Err(BakeError::MissingColumn { column: "tangents" });
    };
    opts.local_to_field.validate()?;
    if opts.snap_steps > 4 {
        return Err(BakeError::InvalidParameter { arg: "snap_steps" });
    }
    if !(opts.max_snap.as_m().is_finite() && opts.max_snap.as_m() >= 0.0) {
        return Err(BakeError::InvalidParameter { arg: "max_snap" });
    }
    let target = MapTarget::new(opts.width, opts.height, opts.gutter_px, opts.alloc, opts.scratch)?;
    let mut field_sc = Scratch::new(opts.scratch);
    let max_snap = opts.max_snap.as_m();
    // The background encodes a flat tangent-space normal.
    let triangle = |indices: [usize; 3]| indices.map(|i| tangents[i]);
    rasterize(view, uvs, target, [128, 128, 255, 255], &plant, triangle, |p_local, n_interp, frame, weights| {
        let [w0, w1, w2] = weights;
        let [t0, t1, t2] = frame;
        let t_raw = [
            f64::from(t0[0]) * w0 + f64::from(t1[0]) * w1 + f64::from(t2[0]) * w2,
            f64::from(t0[1]) * w0 + f64::from(t1[1]) * w1 + f64::from(t2[1]) * w2,
            f64::from(t0[2]) * w0 + f64::from(t1[2]) * w1 + f64::from(t2[2]) * w2,
        ];
        // Gram-Schmidt orthonormalize tangent against interpolated vertex normal.
        let t_vec = if let Some(t) = unit(sub(t_raw, scale(n_interp, dot(n_interp, t_raw)))) {
            t
        } else {
            // At a tangent singularity choose a deterministic perpendicular basis.
            let h = if n_interp[2].abs() < 0.9 { [0.0, 0.0, 1.0] } else { [1.0, 0.0, 0.0] };
            unit(crate::geom::cross(h, n_interp)).ok_or(BakeError::InvalidParameter { arg: "tangent basis" })?
        };
        let handed = if f64::from(t0[3]) * w0 + f64::from(t1[3]) * w1 + f64::from(t2[3]) * w2 < 0.0 {
            -1.0
        } else {
            1.0
        };
        let b_vec = scale(crate::geom::cross(n_interp, t_vec), handed);

        // Snap onto the exact SDF zero-level-set and query its analytic gradient.
        let mut p_field = opts.local_to_field.point(p_local);
        for _ in 0..opts.snap_steps {
            let (f, g) = gradient(tape, p_field, &mut field_sc)?;
            let length = g.length();
            if length <= 1e-9 {
                break;
            }
            // Bound displacement in metres even when the field is not unit-speed.
            let distance = (f / length).clamp(-max_snap, max_snap);
            p_field = p_field - g * (distance / length);
        }
        let (_, g_hi) = gradient(tape, p_field, &mut field_sc)?;
        let n_hi_local = if let Some(n_f) = g_hi.normalized() {
            opts.local_to_field.local_unit_normal(n_f).ok_or(BakeError::InvalidParameter { arg: "local normal" })?
        } else {
            // On a medial axis no unique field normal exists. Keep the mesh normal.
            n_interp
        };

        let tn = if plant.has(BakePlant::FlatNormalMap) {
            [0.0, 0.0, 1.0]
        } else {
            let raw = [dot(n_hi_local, t_vec), dot(n_hi_local, b_vec), dot(n_hi_local, n_interp)];
            unit(raw).ok_or(BakeError::InvalidParameter { arg: "tangent-space normal" })?
        };

        Ok([to_u8(tn[0] * 0.5 + 0.5)?, to_u8(tn[1] * 0.5 + 0.5)?, to_u8(tn[2] * 0.5 + 0.5)?, 255])
    })
}

/// Bake a texture-resolution RGBA8 SDF surface mask map (`[AO, Curvature, Cavity, HeightOrThickness]`)
/// onto `view`'s UV layout (`[0, 1]^2`), with deterministic gutter dilation.
pub fn bake_sdf_mask_map<'a>(
    view: &MeshView<'_>,
    tape: &Tape<'_>,
    opts: BakeMaskMapOpts<'a, '_>,
) -> Result<BakedImage<'a>, BakeError> {
    bake_sdf_mask_map_planted(view, tape, opts, NoPlant)
}

/// [`bake_sdf_mask_map`] with a planted bug hook for oracle controls.
pub fn bake_sdf_mask_map_planted<'a>(
    view: &MeshView<'_>,
    tape: &Tape<'_>,
    opts: BakeMaskMapOpts<'a, '_>,
    plant: impl Planted<BakePlant>,
) -> Result<BakedImage<'a>, BakeError> {
    let Some(uvs) = view.uvs() else {
        return Err(BakeError::MissingColumn { column: "uvs" });
    };
    bake_mask(
        view,
        tape,
        uvs,
        (opts.width, opts.height, opts.gutter_px),
        BakeSurfaceOpts {
            ao_steps: opts.ao_steps,
            ao_radius: opts.ao_radius,
            curvature_radius: opts.curvature_radius,
            curvature_gain: opts.curvature_gain,
            cavity_radius: opts.cavity_radius,
            alpha_mode: opts.alpha_mode,
            local_to_field: opts.local_to_field,
            alloc: opts.alloc,
            scratch: opts.scratch,
        },
        plant,
    )
}

fn bake_mask<'a>(
    view: &MeshView<'_>,
    tape: &Tape<'_>,
    uvs: &[[f32; 2]],
    (width, height, gutter_px): (u32, u32, u32),
    surface: BakeSurfaceOpts<'a, '_>,
    plant: impl Planted<BakePlant>,
) -> Result<BakedImage<'a>, BakeError> {
    validate_surface_params(&surface)?;
    let target = MapTarget::new(width, height, gutter_px, surface.alloc, surface.scratch)?;
    let mut field_sc = Scratch::new(surface.scratch);
    let span = vertical_span(view.positions());
    // Full AO, flat curvature, open cavity and mid height.
    rasterize(view, uvs, target, [255, 128, 255, 128], &plant, |_| (), |p, n, _, _| {
        sample_sdf_surface_rgba(tape, p, n, span, &surface, &mut field_sc, &plant)
    })
}

struct MapTarget<'a, 's> {
    width: u32,
    height: u32,
    gutter_px: u32,
    pixels: usize,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
}

impl<'a, 's> MapTarget<'a, 's> {
    fn new(width: u32, height: u32, gutter_px: u32, alloc: Alloc<'a>, scratch: Alloc<'s>) -> Result<Self, BakeError> {
        if width == 0 || height == 0 {
            return Err(BakeError::InvalidParameter { arg: "dimensions" });
        }
        // The full product of two u32s fits u64. After the cap, even four
        // bytes per texel fit isize on 32-bit hosts.
        let pixels = u64::from(width) * u64::from(height);
        if pixels > MOST_PIXELS {
            return Err(BakeError::TooLarge { pixels, most: MOST_PIXELS });
        }
        Ok(Self { width, height, gutter_px, pixels: pixels as usize, alloc, scratch })
    }
}

/// Walk covered texels in triangle order, retaining the last sample on UV overlaps.
fn rasterize<'a, T: Copy>(
    view: &MeshView<'_>,
    uvs: &[[f32; 2]],
    target: MapTarget<'a, '_>,
    background: [u8; 4],
    plant: &impl Planted<BakePlant>,
    attributes: impl Fn([usize; 3]) -> T,
    mut sample: impl FnMut(D3, D3, T, D3) -> Result<[u8; 4], BakeError>,
) -> Result<BakedImage<'a>, BakeError> {
    let MapTarget { width, height, gutter_px, pixels: n_px, alloc, scratch } = target;
    let mut pixels: Vec<u8, Alloc<'a>> = Vec::try_with_capacity_in(n_px * 4, alloc)?;
    for _ in 0..n_px {
        for byte in background {
            push(&mut pixels, byte)?;
        }
    }
    let mut mask: V<'_, u8> = filled(n_px, 0u8, scratch)?;

    let w_f = f64::from(width);
    let h_f = f64::from(height);
    let mut covered = 0u64;

    for tri in view.triangles() {
        let i0 = at(tri[0]);
        let i1 = at(tri[1]);
        let i2 = at(tri[2]);
        // glTF and the CAD surface baker both put v=0 on the first image row.
        let [uv0, uv1, uv2] = [i0, i1, i2].map(|i| [f64::from(uvs[i][0]) * w_f, f64::from(uvs[i][1]) * h_f]);

        let area = edge_fn(uv0, uv1, uv2);
        if !area.is_finite() {
            return Err(BakeError::InvalidParameter { arg: "UV area" });
        }
        if area.abs() < 1e-9 {
            continue;
        }
        let inv_area = 1.0 / area;

        // Finite UVs may tile far outside the image. Allow an empty inclusive range.
        let x_min = (uv0[0].min(uv1[0]).min(uv2[0]) - 0.5).clamp(0.0, w_f) as u32;
        let x_max = core::f64::math::ceil(uv0[0].max(uv1[0]).max(uv2[0]) + 0.5).clamp(0.0, w_f - 1.0) as u32;
        let y_min = (uv0[1].min(uv1[1]).min(uv2[1]) - 0.5).clamp(0.0, h_f) as u32;
        let y_max = core::f64::math::ceil(uv0[1].max(uv1[1]).max(uv2[1]) + 0.5).clamp(0.0, h_f - 1.0) as u32;
        if x_min > x_max || y_min > y_max {
            continue;
        }

        let p0 = wide(view.positions()[i0]);
        let p1 = wide(view.positions()[i1]);
        let p2 = wide(view.positions()[i2]);
        let n0 = wide(view.normals()[i0]);
        let n1 = wide(view.normals()[i1]);
        let n2 = wide(view.normals()[i2]);
        let data = attributes([i0, i1, i2]);

        for py in y_min..=y_max {
            let sy = f64::from(py) + 0.5;
            for px in x_min..=x_max {
                let sx = f64::from(px) + 0.5;
                let w0 = edge_fn(uv1, uv2, [sx, sy]) * inv_area;
                let w1 = edge_fn(uv2, uv0, [sx, sy]) * inv_area;
                let w2 = edge_fn(uv0, uv1, [sx, sy]) * inv_area;
                if w0 < -1e-4 || w1 < -1e-4 || w2 < -1e-4 {
                    continue;
                }
                let p_local = [
                    p0[0] * w0 + p1[0] * w1 + p2[0] * w2,
                    p0[1] * w0 + p1[1] * w1 + p2[1] * w2,
                    p0[2] * w0 + p1[2] * w1 + p2[2] * w2,
                ];
                let n_local = unit([
                    n0[0] * w0 + n1[0] * w1 + n2[0] * w2,
                    n0[1] * w0 + n1[1] * w1 + n2[1] * w2,
                    n0[2] * w0 + n1[2] * w1 + n2[2] * w2,
                ])
                .ok_or(BakeError::InvalidParameter { arg: "interpolated normal" })?;
                let rgba = sample(p_local, n_local, data, [w0, w1, w2])?;
                let idx = (py as usize) * (width as usize) + (px as usize);
                if mask[idx] == 0 {
                    mask[idx] = 1;
                    covered += 1;
                }
                let off = idx * 4;
                pixels[off..off + 4].copy_from_slice(&rgba);
            }
        }
    }

    if !plant.has(BakePlant::SkipDilation) {
        dilate_rgba8(&mut pixels, &mut mask, width, height, gutter_px, scratch)?;
    }

    Ok(BakedImage { width, height, pixels, covered_texels: covered })
}

// ---- Core SDF Sampling -------------------------------------------------------------------

fn field_point(p: Vec3) -> Result<Vec3, BakeError> {
    if p.x.is_finite() && p.y.is_finite() && p.z.is_finite() {
        Ok(p)
    } else {
        Err(BakeError::InvalidParameter { arg: "field point" })
    }
}

fn gradient(tape: &Tape<'_>, p: Vec3, sc: &mut Scratch<'_>) -> Result<(f64, Vec3), BakeError> {
    let (f, g) = eval_grad(tape, field_point(p)?, sc);
    if !f.is_finite() || !g.dot(g).is_finite() {
        return Err(BakeError::InvalidParameter { arg: "field gradient" });
    }
    Ok((f, g))
}

fn probe(tape: &Tape<'_>, p: Vec3, sc: &mut Scratch<'_>) -> Result<f64, BakeError> {
    let d = eval_point(tape, field_point(p)?, sc);
    if !d.is_finite() {
        return Err(BakeError::InvalidParameter { arg: "field distance" });
    }
    Ok(d)
}

fn sample_sdf_surface_rgba(
    tape: &Tape<'_>,
    local: D3,
    normal: D3,
    (z_min, z_span): (f64, f64),
    opts: &BakeSurfaceOpts<'_, '_>,
    sc: &mut Scratch<'_>,
    plant: &impl Planted<BakePlant>,
) -> Result<[u8; 4], BakeError> {
    let p = opts.local_to_field.point(local);
    let n = opts.local_to_field.normal_to_field(normal)?;
    let ao_radius = opts.ao_radius.as_m();
    let ao_steps = opts.ao_steps;
    // Build orthonormal tangent basis `(t, b, n)` in field space.
    let helper = if n.z.abs() < 0.9 { Vec3::new(0.0, 0.0, 1.0) } else { Vec3::new(1.0, 0.0, 0.0) };
    let t = helper.cross(n).normalized().ok_or(BakeError::InvalidParameter { arg: "surface basis" })?;
    let b = n.cross(t);

    // 1. Multi-scale SDF Ambient Occlusion (normal axis + 4 tilted hemisphere probes for true
    //    assembly-wide contact occlusion under ledges and beside adjacent parts).
    let ao = if plant.has(BakePlant::FlatAo) {
        1.0
    } else {
        let mut occ = 0.0f64;
        let mut w_sum = 0.0f64;
        let mut w = 0.5f64;
        let n_steps = f64::from(ao_steps);
        for i in 1..=ao_steps {
            let frac = f64::from(i) / n_steps;
            let h = ao_radius * frac;
            let d = probe(tape, p + n * h, sc)?;
            let deficit = ((h - d) / h).clamp(0.0, 1.0);
            occ += w * deficit;
            w_sum += w;
            w *= 0.55;
        }
        // Tilted hemisphere contact probes at ~45 deg around `n` at 0.35 * ao_radius.
        let h_tilt = ao_radius * 0.35;
        let dirs = [
            (n * 0.70710678 + t * 0.70710678),
            (n * 0.70710678 - t * 0.70710678),
            (n * 0.70710678 + b * 0.70710678),
            (n * 0.70710678 - b * 0.70710678),
        ];
        let mut tilt_occ = 0.0f64;
        for dir in dirs {
            let d = probe(tape, p + dir * h_tilt, sc)?;
            tilt_occ += ((h_tilt - d) / h_tilt).clamp(0.0, 1.0);
        }
        let normal_ao = 1.0 - (1.45 * occ / w_sum).clamp(0.0, 1.0);
        let tilt_ao = 1.0 - (0.35 * tilt_occ).clamp(0.0, 1.0);
        (0.65 * normal_ao + 0.35 * tilt_ao).clamp(0.0, 1.0)
    };

    // 2. Analytic SDF Mean Curvature via 6-point 3D stencil Laplacian:
    //    For a signed distance field (negative inside, positive outside), convex corners have
    //    average neighbor SDF > center SDF (positive curvature -> > 0.5 -> wear/chipped paint);
    //    concave crevices have average neighbor SDF < center SDF (< 0.5 -> dirt/grime).
    let curvature = if plant.has(BakePlant::ZeroCurvature) {
        0.5
    } else {
        let h = opts.curvature_radius.as_m();
        let f0 = probe(tape, p, sc)?;
        let sum = probe(tape, p + Vec3::new(h, 0.0, 0.0), sc)?
            + probe(tape, p - Vec3::new(h, 0.0, 0.0), sc)?
            + probe(tape, p + Vec3::new(0.0, h, 0.0), sc)?
            + probe(tape, p - Vec3::new(0.0, h, 0.0), sc)?
            + probe(tape, p + Vec3::new(0.0, 0.0, h), sc)?
            + probe(tape, p - Vec3::new(0.0, 0.0, h), sc)?;
        // Dimensionless mean curvature measure `h * H = (avg - f0) / h`.
        let signed = ((sum / 6.0) - f0) / h * 3.0 * opts.curvature_gain;
        if !signed.is_finite() {
            return Err(BakeError::InvalidParameter { arg: "curvature" });
        }
        let mapped = 0.5 + 0.5 * (signed / (1.0 + signed.abs()));
        mapped.clamp(0.0, 1.0)
    };

    // 3. Short-range Cavity mask (1.0 = exposed surface, 0.0 = tight concave groove / seam).
    let cavity = {
        let h = opts.cavity_radius.as_m();
        let d_n = probe(tape, p + n * h, sc)?;
        let deficit_n = ((h - d_n) / h).clamp(0.0, 1.0);
        let d_t0 = probe(tape, p + (n * 0.5 + t * 0.8660254) * h, sc)?;
        let d_t1 = probe(tape, p + (n * 0.5 - t * 0.8660254) * h, sc)?;
        let d_b0 = probe(tape, p + (n * 0.5 + b * 0.8660254) * h, sc)?;
        let d_b1 = probe(tape, p + (n * 0.5 - b * 0.8660254) * h, sc)?;
        let ring = (((h - d_t0) / h).clamp(0.0, 1.0)
            + ((h - d_t1) / h).clamp(0.0, 1.0)
            + ((h - d_b0) / h).clamp(0.0, 1.0)
            + ((h - d_b1) / h).clamp(0.0, 1.0))
            * 0.25;
        (1.0 - (0.55 * deficit_n + 0.45 * ring) * 1.6).clamp(0.0, 1.0)
    };

    // 4. Alpha channel: local height or optical thickness.
    let alpha = match opts.alpha_mode {
        SurfaceAlphaMode::LocalHeight => ((local[2] - z_min) / z_span).clamp(0.0, 1.0),
        SurfaceAlphaMode::Thickness { max_thickness } => {
            let max_t = max_thickness.as_m();
            let mut acc = 0.0f64;
            let mut w_s = 0.0f64;
            let mut wt = 0.5f64;
            for i in 1..=4u8 {
                let h = max_t * (f64::from(i) / 4.0);
                // Inside solid, `f < 0`; `-f` is distance to nearest boundary from inside.
                let d_in = -probe(tape, p - n * h, sc)?;
                let fill = (d_in / h).clamp(0.0, 1.0);
                acc += wt * fill;
                w_s += wt;
                wt *= 0.55;
            }
            (acc / w_s).clamp(0.0, 1.0)
        }
    };

    Ok([to_u8(ao)?, to_u8(curvature)?, to_u8(cavity)?, to_u8(alpha)?])
}

fn validate_surface_params(opts: &BakeSurfaceOpts<'_, '_>) -> Result<(), BakeError> {
    opts.local_to_field.validate()?;
    if opts.ao_steps == 0 || opts.ao_steps > 8 {
        return Err(BakeError::InvalidParameter { arg: "ao_steps" });
    }
    let BakeSurfaceOpts { ao_radius, curvature_radius, curvature_gain, cavity_radius, alpha_mode, .. } = *opts;
    if !(ao_radius.as_m().is_finite() && ao_radius.as_m() > 0.0) {
        return Err(BakeError::InvalidParameter { arg: "ao_radius" });
    }
    if !(curvature_radius.as_m().is_finite() && curvature_radius.as_m() > 0.0) {
        return Err(BakeError::InvalidParameter { arg: "curvature_radius" });
    }
    if !(curvature_gain.is_finite() && curvature_gain >= 0.0) {
        return Err(BakeError::InvalidParameter { arg: "curvature_gain" });
    }
    if !(cavity_radius.as_m().is_finite() && cavity_radius.as_m() > 0.0) {
        return Err(BakeError::InvalidParameter { arg: "cavity_radius" });
    }
    if let SurfaceAlphaMode::Thickness { max_thickness } = alpha_mode {
        if !(max_thickness.as_m().is_finite() && max_thickness.as_m() > 0.0) {
            return Err(BakeError::InvalidParameter { arg: "max_thickness" });
        }
    }
    Ok(())
}

fn vertical_span(positions: &[[f32; 3]]) -> (f64, f64) {
    let mut lo = f64::INFINITY;
    let mut hi = f64::NEG_INFINITY;
    for p in positions {
        let z = f64::from(p[2]);
        lo = lo.min(z);
        hi = hi.max(z);
    }
    if lo.is_finite() && hi.is_finite() {
        (lo, (hi - lo).max(1e-6))
    } else {
        (0.0, 1.0)
    }
}

#[inline]
fn edge_fn(a: [f64; 2], b: [f64; 2], c: [f64; 2]) -> f64 {
    (c[0] - a[0]) * (b[1] - a[1]) - (c[1] - a[1]) * (b[0] - a[0])
}

#[inline]
fn to_u8(v: f64) -> Result<u8, BakeError> {
    if !v.is_finite() {
        return Err(BakeError::InvalidParameter { arg: "baked channel" });
    }
    Ok(round_even(v.clamp(0.0, 1.0) * 255.0) as u8)
}

/// Deterministic 8-neighbor gutter dilation so uncovered texels adjacent to UV islands inherit
/// the average colour of their covered neighbors (preventing dark mipmap bleeding at UV seams).
fn dilate_rgba8(
    pixels: &mut [u8],
    mask: &mut [u8],
    width: u32,
    height: u32,
    passes: u32,
    scratch: Alloc<'_>,
) -> Result<(), BakeError> {
    if passes == 0 {
        return Ok(());
    }
    let w = width as usize;
    let h = height as usize;
    // 0 = unseen, 1 = available for averaging, 2 = queued. Each texel enters
    // the queue at most once. The pixel cap keeps every offset in u32.
    let mut queue: V<'_, u32> = Vec::new_in(scratch);
    for i in 0..mask.len() {
        if mask[i] == 0 && neighbours(i, w, h).any(|j| mask[j] == 1) {
            mask[i] = 2;
            push(&mut queue, crate::vecs::len32(i))?;
        }
    }
    let mut start = 0;
    for pass in 0..passes {
        let end = queue.len();
        if start == end {
            break;
        }
        // All new pixels read the previous layer. Publish their colours together.
        for &index in &queue[start..end] {
            let i = at(index);
            let mut sum = [0u32; 4];
            let mut count = 0u32;
            for j in neighbours(i, w, h) {
                if mask[j] == 1 {
                    for c in 0..4 {
                        sum[c] += u32::from(pixels[4 * j + c]);
                    }
                    count += 1;
                }
            }
            // Every queued pixel was discovered beside a published pixel.
            for c in 0..4 {
                pixels[4 * i + c] = ((sum[c] + count / 2) / count) as u8;
            }
        }
        if pass + 1 == passes {
            break;
        }
        for slot in start..end {
            let i = at(queue[slot]);
            mask[i] = 1;
            for j in neighbours(i, w, h) {
                if mask[j] == 0 {
                    mask[j] = 2;
                    push(&mut queue, crate::vecs::len32(j))?;
                }
            }
        }
        start = end;
    }
    Ok(())
}

/// MapTarget has positive dimensions with product <= 2^28.
fn neighbours(i: usize, w: usize, h: usize) -> impl Iterator<Item = usize> {
    let (x, y) = (i % w, i / w);
    (y.saturating_sub(1)..=(y + 1).min(h - 1)).flat_map(move |row| {
        (x.saturating_sub(1)..=(x + 1).min(w - 1)).map(move |col| row * w + col)
    })
}
