//! Instant deterministic studio preview renderer bridging draped garments, mannequin, and boots
//! directly into `blaze-cad-picture::render_mesh_scene` and `blaze-cad-out::png`.
//!
//! Renders real BVH ray-traced studio lighting (3-point lights, Fresnel rim, Fibonacci AO, soft
//! shadows, smooth vertex normals) in pure Rust with zero GPU or Blender dependency so garment
//! silhouettes, folds, seams, pockets, and clearance can be visually inspected in ~1 second!

#![blaze::sans_io]

use blaze_cad_mesh::geom::P3;
use blaze_cad_mesh::{Columns, MaterialRole, MeshView, PartId, ShapeError};
use blaze_cad_out::{Limits, Material, PngError, PngOpts, Transform};
use blaze_cad_picture::{
    MeshNormalSource, MeshPictureOpts, MeshScenePart, PictureError, Projection, RenderMode, Shading, StudioOpts, View, Wireframe,
    render_mesh_scene,
};
use blaze_deflate::Level;
use blaze_math::Vec3;
use blaze_own::{Alloc, AllocFailure, LinearGuard, cap};
use blaze_units::{Angle, Length};

use crate::detail::GarmentMesh;
use crate::fabric::Fabric;
use crate::{Scratch, push};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum PreviewError {
    Alloc(AllocFailure),
    MeshShape(ShapeError),
    Invalid(&'static str),
    Picture(PictureError),
    Png(PngError),
}

impl From<AllocFailure> for PreviewError {
    #[inline]
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

/// Camera angle presets for visual garment inspection (glTF Y-up, front = `-Z`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StudioAngle {
    /// Full-body front view (`-Z` looking toward `+Z`).
    FrontFull,
    /// Full-body back view (`+Z` looking toward `-Z`).
    BackFull,
    /// Upper-body 3/4 hero close-up (collar, chest pockets, shoulder drape, sleeves).
    UpperThreeQuarter,
    /// Lower-body cargo trouser & boot-break close-up.
    LowerFront,
}

/// Render a studio PNG preview of the dressed mannequin (`body` + optional `boots` + `garment`)
/// using `blaze-cad-picture::render_mesh_scene` and `blaze-cad-out::png`.
pub fn render_studio_preview_png<'a>(
    body_pos: &[Vec3],
    body_tris: &[[u32; 3]],
    boots_pos: &[Vec3],
    boots_tris: &[[u32; 3]],
    garment: &GarmentMesh<'_>,
    fabrics: &[Fabric],
    angle: StudioAngle,
    width: u32,
    height: u32,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + use<'a>>, PreviewError> {
    // The renderer allocates before the PNG writer can enforce its own limits.
    const MAX_PIXELS: u32 = 1 << 24; // 64 MiB of RGBA8 pixels
    if !width.checked_mul(height).is_some_and(|pixels| (1..=MAX_PIXELS).contains(&pixels)) {
        return Err(PreviewError::Invalid("empty or oversized preview"));
    }
    let geometry = garment.get();
    if fabrics.len() > usize::from(u16::MAX) + 1
        || [body_pos.len(), boots_pos.len(), geometry.positions.len(),
            body_tris.len(), boots_tris.len(), geometry.triangles.len()]
            .iter().any(|&len| len > crate::MAX_ELEMENTS)
    {
        return Err(PreviewError::Invalid("preview mesh or material count"));
    }
    if geometry.normals.len() != geometry.positions.len()
        || geometry.tri_fabric.len() != geometry.triangles.len()
    {
        return Err(PreviewError::Invalid("garment normal or fabric column length"));
    }
    if geometry.tri_fabric.iter().any(|&fi| usize::from(fi) >= fabrics.len()) {
        return Err(PreviewError::Invalid("garment fabric index"));
    }
    // Build combined material table: garment fabrics [0..F], mannequin skin [F], boots [F+1].
    let skin = crate::checked_int::<u32, _>(fabrics.len(), PreviewError::Invalid("fabric count"))?;
    let skin_role = MaterialRole(skin);
    let boot_role = MaterialRole(skin.checked_add(1).ok_or(PreviewError::Invalid("boot role"))?);

    let mut materials = Scratch::new(scratch);
    for fab in fabrics.iter() {
        if !fab.base_colour.iter().chain([&fab.roughness, &fab.metallic]).all(|v| (0.0..=1.0).contains(v)) {
            return Err(PreviewError::Invalid("fabric material factors"));
        }
        push(&mut materials, fab.to_out_material())?;
    }
    push(
        &mut materials,
        Material {
            name: "mannequin_skin",
            base_colour: [0.68, 0.56, 0.48, 1.0],
            metallic: 0.0,
            roughness: 0.62,
            emissive: [0.0; 3],
            emissive_strength: None,
            clearcoat: None,
            double_sided: true,
            ..
        },
    )?;
    push(
        &mut materials,
        Material {
            name: "mag_boots",
            base_colour: [0.16, 0.14, 0.12, 1.0],
            metallic: 0.15,
            roughness: 0.52,
            emissive: [0.0; 3],
            emissive_strength: None,
            clearcoat: None,
            double_sided: true,
            ..
        },
    )?;

    // Convert body mesh into blaze-cad-mesh Columns.
    let (b_p, b_n, b_t, b_parts, b_roles) = to_mesh_columns(body_pos, body_tris, skin_role, PartId(0), scratch)?;
    let (bt_p, bt_n, bt_t, bt_parts, bt_roles) = to_mesh_columns(boots_pos, boots_tris, boot_role, PartId(1), scratch)?;

    // Convert garment mesh with per-triangle fabric roles.
    let mut g_p = Scratch::new(scratch);
    let mut g_n = Scratch::new(scratch);
    for (&p, &n) in geometry.positions.iter().zip(geometry.normals.iter()) {
        push(&mut g_p, preview_point(p)?)?;
        let unit = n.normalized().ok_or(PreviewError::Invalid("garment normal"))?;
        push(&mut g_n, preview_point(unit)?)?;
    }
    let mut g_parts = Scratch::new(scratch);
    let mut g_roles = Scratch::new(scratch);
    for &fi in geometry.tri_fabric.iter() {
        push(&mut g_parts, PartId(2))?;
        push(&mut g_roles, MaterialRole(u32::from(fi)))?;
    }

    let mut scene_parts = Scratch::new(scratch);
    for (positions, normals, triangles, parts, roles) in [
        (b_p.as_slice(), b_n.as_slice(), b_t.as_slice(), b_parts.as_slice(), b_roles.as_slice()),
        (bt_p.as_slice(), bt_n.as_slice(), bt_t.as_slice(), bt_parts.as_slice(), bt_roles.as_slice()),
        (g_p.as_slice(), g_n.as_slice(), geometry.triangles.as_slice(), g_parts.as_slice(), g_roles.as_slice()),
    ] {
        if triangles.is_empty() {
            continue;
        }
        let mv = MeshView::new(Columns {
            positions,
            normals,
            tangents: &[],
            uvs: &[],
            colours: &[],
            triangles,
            parts,
            roles,
            creases: &[],
        })
        .map_err(PreviewError::MeshShape)?;
        push(&mut scene_parts, MeshScenePart { mesh: mv, parent: None, transform: Transform::IDENTITY, tint_override: None })?;
    }

    if scene_parts.as_slice().is_empty() {
        return Err(PreviewError::Invalid("empty preview scene"));
    }
    let (eye, target, fov_deg) = match angle {
        StudioAngle::FrontFull => ([0.0, 0.96, -2.65], [0.0, 0.92, 0.0], 38.0),
        StudioAngle::BackFull => ([0.0, 0.96, 2.65], [0.0, 0.92, 0.0], 38.0),
        StudioAngle::UpperThreeQuarter => ([0.52, 1.32, -1.25], [0.0, 1.24, 0.0], 34.0),
        StudioAngle::LowerFront => ([0.22, 0.56, -1.55], [0.0, 0.50, 0.0], 36.0),
    };
    let view = View {
        eye: eye.map(Length::m),
        target: target.map(Length::m),
        up: [0.0, 1.0, 0.0],
        projection: Projection::Perspective { fov: Angle::degrees(fov_deg) },
        width,
        height,
    };

    let studio = StudioOpts {
        key: 0.90,
        fill: 0.34,
        rim: 0.28,
        ambient: 0.28,
        specular: 0.22,
        shininess: 32.0,
        ao_strength: 0.55,
        ao_steps: 4,
        shadow_strength: 0.45,
        shadow_softness: 10.0,
        shadow_steps: 24,
        srgb: true,
        ..
    };
    let pic = render_mesh_scene(
        scene_parts.as_slice(),
        materials.as_slice(),
        view,
        MeshPictureOpts {
            alloc: scratch,
            scratch,
            background: [232, 234, 238, 255],
            shading: Shading::Studio(studio),
            mode: RenderMode::Shaded,
            normal_source: MeshNormalSource::Shading,
            wireframe: Wireframe::Off,
            supersample: 1,
            ..
        },
    )
    .map_err(PreviewError::Picture)?;

    pic.png(PngOpts { level: Level::Default, limits: Limits::SHIPPED, alloc, scratch })
        .map_err(PreviewError::Png)
}

fn preview_point(p: Vec3) -> Result<P3, PreviewError> {
    let point = [p.x, p.y, p.z].map(crate::narrow_f32);
    if !point.iter().all(|x| x.is_finite()) {
        return Err(PreviewError::Invalid("non-finite preview coordinate"));
    }
    Ok(point)
}

fn to_mesh_columns<'a>(
    pos: &[Vec3],
    tris: &[[u32; 3]],
    role: MaterialRole,
    part: PartId,
    alloc: Alloc<'a>,
) -> Result<
    (
        Scratch<'a, P3>,
        Scratch<'a, P3>,
        Scratch<'a, [u32; 3]>,
        Scratch<'a, PartId>,
        Scratch<'a, MaterialRole>,
    ),
    PreviewError,
> {
    let mut p_out = Scratch::new(alloc);
    let mut n_acc = Scratch::new(alloc);
    for &p in pos {
        push(&mut p_out, preview_point(p)?)?;
        push(&mut n_acc, Vec3::ZERO)?;
    }
    let mut t_out = Scratch::new(alloc);
    let mut parts = Scratch::new(alloc);
    let mut roles = Scratch::new(alloc);
    for &[a, b, c] in tris {
        let [ia, ib, ic] = [a, b, c].map(blaze_int::idx);
        let bad_vertex = PreviewError::Invalid("body or boot triangle vertex");
        let pa = *pos.get(ia).ok_or(bad_vertex)?;
        let pb = *pos.get(ib).ok_or(bad_vertex)?;
        let pc = *pos.get(ic).ok_or(bad_vertex)?;
        let fnrm = (pb - pa).cross(pc - pa);
        for i in [ia, ib, ic] {
            let normal = n_acc.as_mut_slice().get_mut(i).ok_or(bad_vertex)?;
            *normal = *normal + fnrm;
        }
        push(&mut t_out, [a, b, c])?;
        push(&mut parts, part)?;
        push(&mut roles, role)?;
    }
    let mut n_out = Scratch::new(alloc);
    for n in n_acc.as_slice().iter() {
        let l = n.length();
        if !l.is_finite() {
            return Err(PreviewError::Invalid("non-finite body or boot normal"));
        }
        let u = if l > 1e-12 { *n * (1.0 / l) } else { Vec3::new(0.0, 1.0, 0.0) };
        push(&mut n_out, preview_point(u)?)?;
    }
    Ok((p_out, n_out, t_out, parts, roles))
}
